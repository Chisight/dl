// build with: gcc dl4.c -o dl -l ncurses

#include <ncurses.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <dirent.h>
#include <unistd.h>
#include <sys/types.h>
#include <sys/ipc.h>
#include <sys/shm.h>
#include <sys/sem.h>
#include <errno.h>
#include <stdbool.h>
#include <signal.h>
#include <ctype.h>
#include <stdarg.h>
#include <regex.h>
#include <sys/inotify.h>
#include <poll.h>
#include <time.h>
#include <sys/time.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <fcntl.h>

#define VIDEO_FOLDER "/data/video/youtube"
#define CHANNELS_FILE "channels.txt"
#define FILTERS_FILE "filters.txt"
#define LOG_FILE "../dl.log"
#define MPV_OPTIONS "--autofit=2560x1440 --autosync=5 --mc=0 --vo=gpu"


#define SEM_KEY 1234   // Key for the semaphore
#define STRING_SIZE 64 // Size of the shared string
#define INPUT_BUFFER_SIZE 256
#define HOLD_SLEEP_US 100
#define MAX_LISTING_ENTRIES 100 // Maximum number of files to list
#define MAX_FILENAME_LENGTH 256
#define MAX_PATH_LENGTH sizeof(VIDEO_FOLDER)+1+MAX_FILENAME_LENGTH
#define INOTIFY_EVENT_SIZE (sizeof(struct inotify_event))
#define INOTIFY_BUFFER_SIZE (10 * (INOTIFY_EVENT_SIZE + 16)) // Adjust size as needed
#define LISTING_UPDATE_DELAY_MS 1000 // Minimum delay between listing updates (1 second)
#define BASE_DOWNLOAD_INTERVAL 60   // Average seconds between downloads (1 minute)
#define BACKLOG_DELAY_MULTIPLIER 5 // Multiplier for backlog delay
#define DDCUTIL_DELAY_MULTIPLIER 3 // Multiplier for ddcutil delay
#define TEMP_POSITION_FILE "/tmp/channels_position.txt"


// Window indices
typedef enum {
    listing,
    download,
    play,
    input, // Renamed to avoid conflict with enum name
    NUM_WINDOWS // Dummy to count windows
} window_index;

struct shared_data {
    char input_buffer[INPUT_BUFFER_SIZE];
    int input_buffer_index;
    bool hold_input_child;
    bool hold_listing_child;
    char video_list[MAX_LISTING_ENTRIES][MAX_FILENAME_LENGTH];
};


// Define a type for the child process functions
typedef void (*child_func_ptr)(struct shared_data *, int);

// Global variables for cleanup
WINDOW *frame[NUM_WINDOWS];
WINDOW *win[NUM_WINDOWS];
int shmid = -1;
int semid = -1;
struct shared_data *data = NULL;
int inotify_fd = -1;
int watch_desc = -1;
pid_t child_pids[3];

// Logging function
void log_message(const char *fmt, ...) {
    FILE *logfile = fopen(LOG_FILE, "a");
    if (logfile != NULL) {
        struct timeval tv;
        struct tm tm_info;
        char timestamp[64];

        gettimeofday(&tv, NULL);
        localtime_r(&tv.tv_sec, &tm_info);
        strftime(timestamp, sizeof(timestamp), "%Y-%m-%d %H:%M:%S", &tm_info);
        snprintf(timestamp + strlen(timestamp), sizeof(timestamp) - strlen(timestamp), ".%06ld", tv.tv_usec); // Microseconds

        fprintf(logfile, "%s: ", timestamp);

        va_list args;
        va_start(args, fmt);
        vfprintf(logfile, fmt, args);
        va_end(args);
        fprintf(logfile, "\n");
        fclose(logfile);
    } else {
        fprintf(stderr, "Error opening log file: %s\n", LOG_FILE);
    }
}

void update_status(const char *fmt, ...) {
    static int previous_length = 0;
    int status_line = 2;
    int status_col = 1;
    int start_clear = status_col;
    int current_length = 0;
    char buffer[256]; // Adjust buffer size as needed
    va_list args;

    va_start(args, fmt);
    vsnprintf(buffer, sizeof(buffer), fmt, args);
    va_end(args);

    // Strip any newline characters from the buffer
    size_t len = strlen(buffer);
    for (size_t i = 0; i < len; i++) {
        if (buffer[i] == '\n') {
            buffer[i] = '\0';
            len = i; // Effectively truncate the string
            break;
        }
    }

    int box_width, rows;
    getmaxyx(stdscr, rows, box_width);

    if (buffer[0] != '\0') {
        current_length = len;
        mvwprintw(frame[input], status_line, status_col, "%s", buffer);
        start_clear = status_col + current_length;
    } else {
        current_length = 0;
        start_clear = status_col;
    }

    for (int i = start_clear; i < status_col + previous_length; i++) {
        mvwaddch(frame[input], status_line, i, ACS_HLINE);
    }

    previous_length = current_length;
    wrefresh(frame[input]);
}

// Function to initialize the screen
void init_ncurses_screen(WINDOW *frame[], WINDOW *win[]) {
    initscr();
    cbreak();
    noecho();
    keypad(stdscr, TRUE);
    start_color();
    init_pair(1, COLOR_WHITE, 232); // True black background
    init_pair(2, COLOR_RED, 232);   // For listing background

    int rows, box_width;
    getmaxyx(stdscr, rows, box_width );
    int input_box_height = 3;
    int box_height = (rows-input_box_height + NUM_WINDOWS - 1) / (NUM_WINDOWS - 1);
    int wintops[] = {
        1,
        box_height,
        2 * (box_height) - 1,
        (box_height) * 3 - 2
    };
    for (int i = 0; i < NUM_WINDOWS; i++) {
        frame[i] = newwin(i!=input?box_height:input_box_height, box_width, wintops[i] - 1, 0);
        wbkgd(frame[i], COLOR_PAIR(1));
        box(frame[i], 0, 0);
        if (i>0) {
            mvwaddch(frame[i], 0, 0, ACS_LTEE);
            mvwaddch(frame[i], 0, box_width - 1, ACS_RTEE);
        }
        win[i] = newwin((i!=input?box_height:input_box_height) - 2, box_width - 2, wintops[i], 1);
        wbkgd(win[i], COLOR_PAIR(1));
    }
    mvwprintw(frame[input], 0, 1, "s[Enter] to save, q[Enter] to quit, [Enter] for next, [URL][Enter] to jump: ");
    keypad(win[input], TRUE);

    refresh(); //refresh must be after definitions and before wrefresh loop
    for (int i = 0; i < NUM_WINDOWS; i++) {
        wrefresh(win[i]);
        wrefresh(frame[i]);
    }
    wmove(win[input], 0, 0); //set initial cursor position.
    wrefresh(win[input]);
}

// Function to clean up resources on exit
void cleanup(int sig) {
    log_message("Cleanup initiated due to signal: %d", sig);

    endwin();

    // Terminate child processes
    for (int i = 0; i < 3; i++) {
        if (child_pids[i] > 0) {
            log_message("Sending SIGTERM to child PID: %d", child_pids[i]);
            kill(child_pids[i], SIGTERM); // Or use SIGINT
            if (waitpid(child_pids[i], NULL, 0) == -1) {
                log_message("Error waiting for child PID %d: %s", child_pids[i], strerror(errno));
            } else {
                log_message("Child PID %d terminated.", child_pids[i]);
                child_pids[i] = 0; // Reset PID
            }
        }
    }

    if (watch_desc != -1) {
        inotify_rm_watch(inotify_fd, watch_desc);
    }
    if (inotify_fd != -1) {
        close(inotify_fd);
    }
    if (data != NULL) {
        shmdt(data);
    }
    if (shmid != -1) {
        shmctl(shmid, IPC_RMID, NULL);
    }
    if (semid != -1) {
        semctl(semid, 0, IPC_RMID);
    }
    exit(0);
}

// Function to perform semaphore operations
void sem_operation(int semid, int op) {
    struct sembuf sb;
    sb.sem_num = 0;   // We are using the first semaphore in the set
    sb.sem_op = op;   // Operation: +1 (signal) or -1 (wait)
    sb.sem_flg = 0;   // No special flags
    if (semop(semid, &sb, 1) == -1) {
        log_message("semop failed: %s", strerror(errno));
        cleanup(SIGABRT);
    }
}

void input_child(struct shared_data *data, int semid) {
    int input_char;

    while (1) {
        input_char = getch();
        // Wait while on hold
        while (data->hold_input_child) {
            usleep(HOLD_SLEEP_US);
        }

        if (input_char == KEY_BACKSPACE || input_char == 127) {
            if (data->input_buffer_index > 0) {
                data->input_buffer_index--;
            }
        } else if (isprint(input_char) && data->input_buffer_index < INPUT_BUFFER_SIZE - 2) {
            // Append printable characters to the buffer
            data->input_buffer[data->input_buffer_index++] = input_char;
        } else if (input_char == '\n' && data->input_buffer_index < INPUT_BUFFER_SIZE - 1) {
            // Handle newline separately
            data->input_buffer[data->input_buffer_index++] = '\n';
        }

        // Null-terminate the input buffer and signal the semaphore
        data->input_buffer[data->input_buffer_index] = '\0';
        sem_operation(semid, 1);
    }
}

typedef struct {
    char name[MAX_FILENAME_LENGTH];
    time_t mod_time;
} FileInfo;

int compare(const void *a, const void *b) {
    FileInfo *fileA = (FileInfo *)a;
    FileInfo *fileB = (FileInfo *)b;
    return fileA->mod_time - fileB->mod_time; // Sort in ascending order (oldest first)
}

void list_files(struct shared_data *data) {
    const char *video_extensions[] = {".mp4", ".mkv", ".avi", ".mov", ".wmv", ".flv", ".webm", ".mpg", ".mpeg", NULL};
    DIR *dir;
    struct dirent *entry;
    struct stat file_stat;
    FileInfo files[MAX_LISTING_ENTRIES - 1]; // Leave room for null terminator
    int file_count = 0;

    if ((dir = opendir(VIDEO_FOLDER)) == NULL) {
        perror("opendir");
        return;
    }

    while ((entry = readdir(dir)) != NULL) {
        if (entry->d_type == DT_REG) {
            const char *filename = entry->d_name;
            const char *dot = strrchr(filename, '.');
            if (dot) {
                for (int i = 0; video_extensions[i] != NULL; i++) {
                    if (strcmp(dot, video_extensions[i]) == 0) {
                        char full_path[sizeof(VIDEO_FOLDER)+MAX_FILENAME_LENGTH+1];
                        snprintf(full_path, sizeof(full_path), "%s/%s", VIDEO_FOLDER, filename);
                        if (stat(full_path, &file_stat) == 0) {
                            if (file_count < MAX_LISTING_ENTRIES - 1) { // Ensure we don't exceed the limit
                                strcpy(files[file_count].name, filename);
                                files[file_count].mod_time = file_stat.st_mtime;
                                file_count++;
                            }
                        }
                        break; // Break after finding a match
                    }
                }
            }
        }
    }
    closedir(dir);

    // Sort files by modified time
    qsort(files, file_count, sizeof(FileInfo), compare);

    // Copy sorted filenames into data->video_list
    for (int i = 0; i < file_count; i++) {
        strncpy(data->video_list[i], files[i].name, MAX_FILENAME_LENGTH);
        data->video_list[i][MAX_FILENAME_LENGTH - 1] = '\0'; // Ensure null termination
    }

    // Null terminate the last entry
    data->video_list[file_count][0] = '\0'; // Null terminate the last entry
}

// Function to check for inotify events and set the update flag
bool check_inotify_events(int inotify_fd) {
    struct pollfd fds[1];
    fds[0].fd = inotify_fd;
    fds[0].events = POLLIN;
    char buffer[INOTIFY_BUFFER_SIZE];
    ssize_t len;
    struct inotify_event *event;
    int poll_result = poll(fds, 1, -1); // Wait indefinitely for an event
    if (poll_result > 0) {
        if (fds[0].revents & POLLIN) {
            len = read(inotify_fd, buffer, INOTIFY_BUFFER_SIZE);
            if (len > 0) {
                char *ptr = buffer;
                while (ptr < buffer + len) {
                    event = (struct inotify_event *)ptr;
                    // Log the event mask with flag descriptions
                    log_message("inotify event mask: 0x%x", event->mask);
                    if (event->mask & IN_ACCESS) log_message("  IN_ACCESS: File was accessed (e.g., read).");
                    if (event->mask & IN_MODIFY) log_message("  IN_MODIFY: File was modified (e.g., write).");
                    if (event->mask & IN_ATTRIB) log_message("  IN_ATTRIB: Metadata changed (e.g., permissions, timestamps).");
                    if (event->mask & IN_CLOSE_WRITE) log_message("  IN_CLOSE_WRITE: Writable file was closed.");
                    if (event->mask & IN_CLOSE_NOWRITE) log_message("  IN_CLOSE_NOWRITE: Unwritable file closed.");
                    if (event->mask & IN_OPEN) log_message("  IN_OPEN: File or directory was opened.");
                    if (event->mask & IN_MOVED_FROM) log_message("  IN_MOVED_FROM: File was moved from here.");
                    if (event->mask & IN_MOVED_TO) log_message("  IN_MOVED_TO: File was moved here.");
                    if (event->mask & IN_CREATE) log_message("  IN_CREATE: File/directory created in watched directory.");
                    if (event->mask & IN_DELETE) log_message("  IN_DELETE: File/directory deleted in watched directory.");
                    if (event->mask & IN_DELETE_SELF) log_message("  IN_DELETE_SELF: Watched file/directory was deleted.");
                    if (event->mask & IN_MOVE_SELF) log_message("  IN_MOVE_SELF: Watched file/directory was moved.");
                    if (event->mask & IN_UNMOUNT) log_message("  IN_UNMOUNT: Filesystem containing watched object was unmounted.");
                    if (event->mask & IN_Q_OVERFLOW) log_message("  IN_Q_OVERFLOW: Event queue overflowed.");
                    if (event->mask & IN_IGNORED) log_message("  IN_IGNORED: Watch was removed (explicitly or automatically).");
                    if (event->mask & IN_ISDIR) log_message("  IN_ISDIR: Subject of this event is a directory.");
                    if (event->mask & IN_MASK_ADD) log_message("  IN_MASK_ADD: Watch mask was added to (ORed with) existing mask.");
                    if (event->mask & IN_ONESHOT) log_message("  IN_ONESHOT: Remove watch after one event.");

                    if (event->mask & (IN_MOVED_TO | IN_MOVED_FROM | IN_CREATE | IN_DELETE)) {
                            return true;
                    }
                    ptr += INOTIFY_EVENT_SIZE + event->len;
                }
            }
        }
    } else if (poll_result == -1) {
        log_message("poll failed: %s", strerror(errno));
    }
    return false;
}

void listing_child(struct shared_data *data, int semid) {
    const char *video_extensions[] = {".mp4", ".mkv", ".avi", ".mov", ".wmv", ".flv", ".webm", ".mpg", ".mpeg", NULL};
    inotify_fd = inotify_init1(IN_NONBLOCK); //IN_NONBLOCK means fail EAGAIN if folder locked intead of waiting.
    if (inotify_fd == -1) {
        log_message("inotify_init1 failed: %s", strerror(errno));
        exit(EXIT_FAILURE);
    }
    watch_desc = inotify_add_watch(inotify_fd, VIDEO_FOLDER, IN_MOVED_TO | IN_MOVED_FROM | IN_CREATE | IN_DELETE);
    if (watch_desc == -1) {
        log_message("inotify_add_watch failed: %s", strerror(errno));
        close(inotify_fd);
        exit(EXIT_FAILURE);
    }
    while (1) {
        list_files(data);
        log_message("listing: semid is %d", semid);
        sem_operation(semid, 1); // Signal parent that the listing is updated
        check_inotify_events(inotify_fd);
    }
}

// Function to perform a random sleep with backlog and ddcutil considerations
void download_sleep(struct shared_data *data) {
    int backlog_delay = 0;
    int ddcutil_delay = 0;

    for (int i = 0; i < MAX_LISTING_ENTRIES; i++) {
        if (data->video_list[i][0] != '\0') {
            backlog_delay++;
        } else {
            break; // Stop at the first empty entry
        }
    }
    backlog_delay *= BACKLOG_DELAY_MULTIPLIER; 

    // Check ddcutil
    if (system("ddcutil detect | grep \"Model:.*U3277WB\" > /dev/null") != 0) {
        ddcutil_delay = DDCUTIL_DELAY_MULTIPLIER * BASE_DOWNLOAD_INTERVAL;
    }

    // Generate random delay
    srand(time(NULL) ^ (getpid() << 16)); // Seed with pid for more randomness in child processes
    int random_val = rand();
    int random_delay = BASE_DOWNLOAD_INTERVAL + (random_val % BASE_DOWNLOAD_INTERVAL) + backlog_delay + ddcutil_delay;

    log_message("Download child sleeping for %d seconds (backlog: %d, ddcutil: %d)", random_delay, backlog_delay, ddcutil_delay);
    sleep(random_delay);
}

// Function to read filters from filters.txt and find a match for the URL
const char *find_filter(const char *url) {
    FILE *fp = fopen(FILTERS_FILE, "r");
    if (!fp) {
        log_message("Error opening filters file: %s", FILTERS_FILE);
        return NULL;
    }
    char line[INPUT_BUFFER_SIZE];
    while (fgets(line, sizeof(line), fp)) {
        log_message("Filter read line: '%s'", line);
        line[strcspn(line, "\n")] = 0; // Remove trailing newline
        char *delimiter = strchr(line, '~');
        if (delimiter) {
            *delimiter = '\0'; // Split line into filter_url and filter_string
            if (strstr(url, line)) { // Check for URL match
                const char *filter_string = strdup(delimiter + 1); // Duplicate the filter string
                fclose(fp);
                log_message("Delimiter + 1: '%s'", delimiter + 1);
                // Additional logging to debug the filter string
                if (filter_string) {
                    log_message("Found filter '%s' for URL '%s'", filter_string, url);
                } else {
                    log_message("Failed to duplicate filter string for URL '%s'", url);
                }
                log_message("Filter string length: %zu", strlen(filter_string));
                return filter_string; // Return the duplicated string
            }
        }
    }
    fclose(fp);
    return NULL;
}

// Function to download a video using yt-dlp
pid_t download_video(const char *url) {
    pid_t pid = fork();
    if (pid == 0) { // Child process
        log_message("Download child forked for URL: %s", url);
        char yt_dlp_command[2048]; // Adjust size as needed
        const char *base_command =
            "yt-dlp -4 -f \"bestaudio[language=en]+bestvideo[height<2160][width<3840],bestaudio+bestvideo[height<2160][width<3840],614+140,270+140,best\" "
            "--check-formats --merge-output-format mp4 --download-archive downloaded.txt --embed-metadata --embed-chapters " //--sponsorblock-mark all "
            "--compat-options playlist-index --yes-playlist --sub-langs \"en.*,-live_chat\" --embed-subs --restrict-filenames "
            "--lazy-playlist --playlist-items 1-50 -o \"%(uploader)s:%(title).100B:%(id)s.mp4\" " //--proxy socks5://localhost:8123 "
            "--cookies-from-browser firefox --exec \"touch -t %(upload_date)s0000 %(filepath)q\"";
        const char *filter = find_filter(url);
        if (filter && filter[0] != '\0') {
            log_message("Filter '%s'", filter);
            snprintf(yt_dlp_command, sizeof(yt_dlp_command), "%s --match-filter %s \"%s\" >/dev/null 2>&1", base_command, filter, url);
        } else {
            snprintf(yt_dlp_command, sizeof(yt_dlp_command), "%s \"%s\" >/dev/null 2>&1", base_command, url);
        }
        free((void *)filter);
        log_message("Executing yt-dlp command: %s", yt_dlp_command);
        execl("/bin/sh", "sh", "-c", yt_dlp_command, (char *)NULL);
        perror("exec failed"); // Only reached if execl fails
        exit(1);
    } else if (pid > 0) {
        // Parent process (download_child) - doesn't need to wait
        log_message("yt-dlp process started in background for URL: %s", url);
        return pid;
    } else {
        perror("fork failed");
        log_message("Error forking for download URL: %s", url);
    }
}

// Child process responsible for reading channels and initiating downloads
void download_child(struct shared_data *data, int semid) {
    int status;
    FILE *fp = fopen(CHANNELS_FILE, "r");
    if (fp == NULL) {
        log_message("Error opening channels file: %s", CHANNELS_FILE);
        exit(1);
    }
    long last_position = 0; 
    FILE *pos_fp = fopen(TEMP_POSITION_FILE, "r"); // Read the last position from the temporary file
    if (pos_fp != NULL) {
        if (fscanf(pos_fp, "%ld", &last_position) != 1) {
            log_message("Error reading position from %s", TEMP_POSITION_FILE);
        }
        fclose(pos_fp);
    }
    char line[INPUT_BUFFER_SIZE];
    log_message("Starting download from position: %ld", last_position);
    fseek(fp, last_position, SEEK_SET);
    
    while (1) {
        // Read lines from the channels file
        while (fgets(line, sizeof(line), fp) != NULL) {
            line[strcspn(line, "\n")] = 0;
            if (line[0] == '\0' || line[0] == '#') continue; // Ignore empty lines and comments
            pid_t pid = download_video(line);
            long current_position = ftell(fp);
            FILE *pos_fp_write = fopen(TEMP_POSITION_FILE, "w");
            if (pos_fp_write != NULL) {
                fprintf(pos_fp_write, "%ld", current_position);
                fclose(pos_fp_write);
            } else {
                log_message("Error writing position to %s", TEMP_POSITION_FILE);
            }
            download_sleep(data);
            waitpid(pid, &status, 0); // Ensure prior download actually finished.
        }
        
        // If we reach the end of the file, rewind and continue
        rewind(fp);
    }
    
    fclose(fp);
}

// Function to play a video using mpv
pid_t play_video(const char *filename) {
    pid_t pid = fork();
    if (pid == 0) { // Child process
        log_message("Play child forked for file: %s", filename);
        
        // Redirect stdout and stderr to /dev/null
        int dev_null = open("/dev/null", O_WRONLY);
        if (dev_null == -1) {
            perror("Failed to open /dev/null");
            exit(1);
        }
        dup2(dev_null, STDOUT_FILENO);
        dup2(dev_null, STDERR_FILENO);
        close(dev_null);

        // Prepare the mpv command
        char mpv_command[2048]; // Adjust size as needed
        snprintf(mpv_command, sizeof(mpv_command), "mpv %s \"%s\"", MPV_OPTIONS, filename);
        
        log_message("Executing mpv command: %s", mpv_command);
        execl("/bin/sh", "sh", "-c", mpv_command, (char *)NULL);
        perror("exec failed"); // Only reached if execl fails
        exit(1);
    } else if (pid > 0) {
        // Parent process (play_child) - doesn't need to wait
        log_message("mpv process started in background for file: %s", filename);
        return pid;
    } else {
        perror("fork failed");
        log_message("Error forking for play file: %s", filename);
    }
}


// Helper function to fork and execute a child process
int fork_child(child_func_ptr func, int index) {
    pid_t pid = fork();
    if (pid == 0) {
        // Child process
        func(data, semid);
        exit(0);
    } else if (pid > 0) {
        // Parent process
        child_pids[index] = pid;
        return 0; // Success
    } else {
        // Fork failed
        log_message("fork failed for child %d: %s", index, strerror(errno));
        return -1; // Failure
    }
}

// Helper function to check if the input is a valid YouTube video identifier
bool is_valid_youtube_id(const char *str) {
    for (const char *p = str; *p != '\0'; p++) {
        if (!isalnum((unsigned char)*p) && *p != '-' && *p != '_') {
            return false;
        }
    }
    return true;
}


void init() {
    signal(SIGINT, cleanup);
    signal(SIGTERM, cleanup);
    signal(SIGHUP, cleanup);

    init_ncurses_screen(frame, win);
    // Create a shared memory segment
    shmid = shmget(IPC_PRIVATE, sizeof(struct shared_data), IPC_CREAT | 0666);
    if (shmid < 0) {
        log_message("shmget failed: %s", strerror(errno));
        cleanup(SIGABRT);
    }

    // Attach the shared memory segment
    data = (struct shared_data *)shmat(shmid, NULL, 0);
    if (data == (struct shared_data *)(-1)) {
        log_message("shmat failed: %s", strerror(errno));
        cleanup(SIGABRT);
    }

    // Initialize shared variables
    memset(data->input_buffer, 0, INPUT_BUFFER_SIZE);
    data->hold_input_child = false;
    data->hold_listing_child = false;
    data->input_buffer_index = 0;
    memset(data->video_list, 0, sizeof(data->video_list));

    // Create a semaphore
    semid = semget(SEM_KEY, 1, IPC_CREAT | 0666);
    if (semid == -1) {
        log_message("semget failed: %s", strerror(errno));
        cleanup(SIGABRT);
    }

    // Initialize the semaphore to 0
    if (semctl(semid, 0, SETVAL, 0) == -1) {
        log_message("semctl SETVAL failed: %s", strerror(errno));
        cleanup(SIGABRT);
    }

    // Array of child functions
    child_func_ptr child_functions[] = {input_child, listing_child, download_child};

    // Fork each child process using the helper function
    for (int i = 0; i < 3; i++) {
        if (fork_child(child_functions[i], i) != 0) {
            cleanup(SIGABRT); // Exit if any fork fails
            return;
        }
    }
}

int main() {
    init();
    // Parent process: read and display the input string and video listing
    while (1) {
        sem_operation(semid, -1);    // Wait for the semaphore to be signaled
        update_status(NULL);
        
        // Clear the listing window and prepare regex
        werase(win[listing]);
        regex_t regex_match;
        int re_match_result = regcomp(&regex_match, "\\.temp\\.|\\.f[0-9]{1,3}\\.", REG_EXTENDED);
        if (re_match_result != 0) {
            log_message("Failed to compile regex");
            cleanup(SIGABRT);
        }

        // Count videos and display them
        int video_count = 0;
        for (int i = 0; data->video_list[i][0] != '\0'; i++) {
            if (regexec(&regex_match, data->video_list[i], 0, NULL, 0) == 0) {
                wattron(win[listing], COLOR_PAIR(2));
                log_message("parent: listing red %s at %d", data->video_list[i], i);
                mvwprintw(win[listing], video_count, 0, "%d %s", i + 1, data->video_list[i]);
                wattroff(win[listing], COLOR_PAIR(2));
            } else {
                log_message("parent: listing white %s at %d", data->video_list[i], i);
                mvwprintw(win[listing], video_count, 0, "%d %s", i + 1, data->video_list[i]);
            }
            video_count++; // Increment the count for each video displayed
        }
        wrefresh(win[listing]);
        regfree(&regex_match);

        // Set hold while processing input
        data->hold_input_child = true;

        log_message("Parent: current_input %s", data->input_buffer);
        werase(win[input]);
        mvwprintw(win[input], 0, 0, data->input_buffer);
        wrefresh(win[input]);

        // Check for newline and process input
        char *newline_pos = strchr(data->input_buffer, '\n');
        if (newline_pos != NULL) {
            // Replace the newline with null terminator
            *newline_pos = '\0';
            log_message("Processing: %s", data->input_buffer);
            if (strcmp(data->input_buffer, "q") == 0) {
                log_message("Parent received quit command.");
                cleanup(0);
            } if (strcmp(data->input_buffer, "d") == 0) {
                update_status("Deleting %s", data->video_list[0]);
                log_message("Delete: %s", data->video_list[0]);
                if (remove(data->video_list[0]) == 0) { // Delete video
                    log_message("Deleted video: %s", data->video_list[0]);
                    update_status("Deleted video: %s", data->video_list[0]);
                } else {
                    log_message("Failed to delete video: %s", data->video_list[0]);
                    update_status("Error: Unable to delete video.");
                }
            } else if (data->input_buffer[0] == '\0') {
                if (video_count > 0) { 
                    update_status("Playing %s", data->video_list[0]);
                    log_message("Play: %s", data->video_list[0]);
                    pid_t pid = play_video(data->video_list[0]);
                } else {
                    update_status("No video found to play.");
                }
            } else if ((data->input_buffer[0] == 's' || data->input_buffer[0] == 'p' || data->input_buffer[0] == 'd') && isdigit(data->input_buffer[1])) {
                // Check for a valid command with a number following
                char *endptr;
                long index = strtol(&data->input_buffer[1], &endptr, 10) - 1; // Convert to zero-based index

                // Check if the entire number was consumed and if it's a valid index
                if (*endptr == '\0' && index >= 0 && index < video_count) {
                    if (data->input_buffer[0] == 's') {
                        update_status("Saving %s", data->video_list[index]);
                        log_message("Save: %s", data->video_list[index]);
                        char save_path[MAX_PATH_LENGTH];
                        snprintf(save_path, sizeof(save_path), "%s/save/%s", VIDEO_FOLDER, data->video_list[index]);
                        if (rename(data->video_list[index], save_path) == 0) {
                            log_message("Video moved to: %s", save_path);
                            update_status("Video moved to: %s", save_path);
                        } else {
                            log_message("Failed to move video: %s", data->video_list[index]);
                            update_status("Error: Unable to move video.");
                        }
                    } else if (data->input_buffer[0] == 'p') {
                        update_status("Playing %s", data->video_list[index]);
                        log_message("Play: %s", data->video_list[index]);
                        pid_t pid = play_video(data->video_list[index]);
                    } else if (data->input_buffer[0] == 'd') {
                        update_status("Deleting %s", data->video_list[index]);
                        log_message("Delete: %s", data->video_list[index]);
                        if (remove(data->video_list[index]) == 0) { // Delete video
                            log_message("Deleted video: %s", data->video_list[index]);
                            update_status("Deleted video: %s", data->video_list[index]);
                        } else {
                            log_message("Failed to delete video: %s", data->video_list[index]);
                            update_status("Error: Unable to delete video.");
                        }
                    }
                }
            } else {
                // Treat as a download command if it doesn't match the above criteria
                char *input_copy = strdup(data->input_buffer);
                if (input_copy != NULL) {
                    pid_t pid = download_video(input_copy);
                    update_status("Downloading: %s", input_copy);
                    free(input_copy);
                }
            }

            // Clear the input buffer index
            data->input_buffer_index = 0;
            data->input_buffer[0] = '\0'; // Clear the buffer
        }

        // Release hold
        data->hold_input_child = false;

        // **Ensure cursor is in the input window AFTER all other updates:**
        wmove(win[input], 0, strlen(data->input_buffer));
        wrefresh(win[input]);
    }

    cleanup(0); // Clean up on normal exit (though the while(1) will prevent this)
    return 0;
}

