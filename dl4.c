// build with: gcc dl6.c -o dl -l ncurses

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
#define MAX_DL_LOG_LINES 300 // Maximum number of lines for the download log
#define MAX_DL_LOG_LINE_LENGTH 200 // Maximum length of a download log line
#define MAX_PLAY_LOG_LINES 100 // Maximum number of lines for the play log
#define MAX_PLAY_LOG_LINE_LENGTH 200 // Maximum length of a play log line
#define KEY_CTRL_UP_ARROW 575
#define KEY_CTRL_DOWN_ARROW 534
#define PIPE_BUFFER_SIZE 4096 // Buffer for reading raw pipe data


// Window indices
typedef enum {
    listing,
    download,
    play,
    input, // Renamed to avoid conflict with enum name
    NUM_WINDOWS // Dummy to count windows
} window_index;

// Enum for log line types for coloring
typedef enum {
    LOG_NORMAL,
    LOG_STDERR,
    LOG_ERROR
} LogLineType;

// Struct to hold a log line and its type
typedef struct {
    char text[MAX_DL_LOG_LINE_LENGTH]; // Use the larger of the two max lengths
    LogLineType type;
} LogLine;

struct shared_data {
    char input_buffer[INPUT_BUFFER_SIZE];
    int input_buffer_index;
    bool hold_input_child;
    bool hold_listing_child;
    char video_list[MAX_LISTING_ENTRIES][MAX_FILENAME_LENGTH];
    LogLine download_log[MAX_DL_LOG_LINES];
    int download_log_count;
    int download_log_scroll_pos;
    bool user_wants_autoscroll;
    LogLine play_log[MAX_PLAY_LOG_LINES];
    int play_log_count;
    int play_log_scroll_pos;
    bool user_wants_play_autoscroll;
    char manual_download_url[INPUT_BUFFER_SIZE];
    int listing_scroll_pos;
    bool user_wants_listing_stick_to_top;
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
pid_t child_pids[3]; // Restored to 3 children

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
    init_pair(1, COLOR_WHITE, 232); // Default: White on black
    init_pair(2, COLOR_RED, 232);   // Listing temp file: Red on black
    init_pair(3, COLOR_RED, 232);   // Stderr: Red on black
    init_pair(4, COLOR_YELLOW, 232);// ERROR: "Orange" (yellow) on black

    int rows, box_width;
    getmaxyx(stdscr, rows, box_width);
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
    mvwprintw(frame[listing], 0, 1, "[Video List - UP/DOWN to scroll, HOME to jump to top]");
    mvwprintw(frame[download], 0, 1, "[yt-dlp output - CTRL+UP/DOWN to scroll, END to jump to bottom]");
    mvwprintw(frame[play], 0, 1, "[mpv output - SHIFT+UP/DOWN to scroll]");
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
        // Allow interruption by signals
        if (errno != EINTR) {
            log_message("semop failed: %s", strerror(errno));
            cleanup(SIGABRT);
        }
    }
}

void input_child(struct shared_data *data, int semid) {
    int input_char;

    while (1) {
        input_char = getch(); // Block until a key is pressed

        switch(input_char) {
            case KEY_RESIZE:
                break;
            // Listing Pane Controls
            case KEY_UP:
                if (data->listing_scroll_pos > 0) {
                    data->listing_scroll_pos--;
                    if (data->listing_scroll_pos == 0) data->user_wants_listing_stick_to_top = true;
                }
                break;
            case KEY_DOWN:
                data->listing_scroll_pos++;
                data->user_wants_listing_stick_to_top = false;
                break;
            case KEY_HOME:
                data->listing_scroll_pos = 0;
                data->user_wants_listing_stick_to_top = true;
                break;
            // Download Pane Controls
            case KEY_CTRL_UP_ARROW: case 571:
                if (data->download_log_scroll_pos > 0) {
                    data->download_log_scroll_pos--;
                    data->user_wants_autoscroll = false;
                }
                break;
            case KEY_CTRL_DOWN_ARROW: case 530:
                if (data->download_log_scroll_pos < data->download_log_count - 1) data->download_log_scroll_pos++;
                break;
            case KEY_END: case 535:
                data->download_log_scroll_pos = (data->download_log_count > 0) ? data->download_log_count - 1 : 0;
                data->user_wants_autoscroll = true;
                break;
            // Play Pane Controls
            case KEY_SR: // Shift-Up
                if (data->play_log_scroll_pos > 0) {
                    data->play_log_scroll_pos--;
                    data->user_wants_play_autoscroll = false;
                }
                break;
            case KEY_SF: // Shift-Down
                 if (data->play_log_scroll_pos < data->play_log_count - 1) data->play_log_scroll_pos++;
                break;
            // Input Buffer Controls
            case KEY_BACKSPACE: case 127:
                if (data->input_buffer_index > 0) data->input_buffer[--data->input_buffer_index] = '\0';
                break;
            case '\n':
                if (data->input_buffer_index < INPUT_BUFFER_SIZE - 1) data->input_buffer[data->input_buffer_index++] = '\n';
                data->input_buffer[data->input_buffer_index] = '\0';
                break;
            default:
                if (isprint(input_char) && data->input_buffer_index < INPUT_BUFFER_SIZE - 2) {
                    data->input_buffer[data->input_buffer_index++] = input_char;
                    data->input_buffer[data->input_buffer_index] = '\0';
                }
                break;
        }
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
                    log_message("inotify event mask: 0x%x", event->mask);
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
        line[strcspn(line, "\n")] = 0; // Remove trailing newline
        char *delimiter = strchr(line, '~');
        if (delimiter) {
            *delimiter = '\0'; // Split line into filter_url and filter_string
            if (strstr(url, line)) { // Check for URL match
                const char *filter_string = strdup(delimiter + 1); // Duplicate the filter string
                fclose(fp);
                return filter_string; // Return the duplicated string
            }
        }
    }
    fclose(fp);
    return NULL;
}

// Function to download a video using yt-dlp
// Returns PID and provides read ends of stdout and stderr pipes.
pid_t download_video(const char *url, int *stdout_read_end, int *stderr_read_end) {
    int stdout_pipe[2], stderr_pipe[2];

    if (pipe(stdout_pipe) == -1 || pipe(stderr_pipe) == -1) {
        log_message("pipe failed: %s", strerror(errno));
        return -1;
    }

    pid_t pid = fork();
    if (pid == 0) { // Child process (yt-dlp)
        log_message("Download child forked for URL: %s", url);
        close(stdout_pipe[0]); close(stderr_pipe[0]);
        dup2(stdout_pipe[1], STDOUT_FILENO);
        dup2(stderr_pipe[1], STDERR_FILENO);
        close(stdout_pipe[1]); close(stderr_pipe[1]);

        char yt_dlp_command[2048]; // Adjust size as needed
        const char *base_command =
            "yt-dlp -4 -f \"bestaudio[language=en]+bestvideo[height<2160][width<3840],bestaudio+bestvideo[height<2160][width<3840],614+140,270+140,best\" "
            "--check-formats --merge-output-format mp4 --download-archive downloaded.txt --embed-metadata --embed-chapters " //--sponsorblock-mark all "
            "--compat-options playlist-index --yes-playlist --sub-langs \"en.*,-live_chat\" --embed-subs --restrict-filenames "
            "--lazy-playlist --playlist-items 1-50 -o \"%(uploader)s:%(title).100B:%(id)s.mp4\" " // --proxy socks5://localhost:8123 "
            "--cookies-from-browser firefox --exec \"touch -t %(upload_date)s0000 %(filepath)q\"";
        const char *filter = find_filter(url);
        if (filter && filter[0] != '\0') {
            snprintf(yt_dlp_command, sizeof(yt_dlp_command), "%s --match-filter %s \"%s\"", base_command, filter, url);
        } else {
            snprintf(yt_dlp_command, sizeof(yt_dlp_command), "%s \"%s\"", base_command, url);
        }
        free((void *)filter);
        execl("/bin/sh", "sh", "-c", yt_dlp_command, (char *)NULL);
        perror("exec failed"); exit(1);
    } else if (pid > 0) { // Parent process
        close(stdout_pipe[1]); close(stderr_pipe[1]);
        *stdout_read_end = stdout_pipe[0];
        *stderr_read_end = stderr_pipe[0];
        log_message("yt-dlp process %d started for URL: %s", pid, url);
        return pid;
    } else {
        close(stdout_pipe[0]); close(stdout_pipe[1]);
        close(stderr_pipe[0]); close(stderr_pipe[1]);
        log_message("Error forking for download URL: %s", url);
        return -1;
    }
}

// Helper to add a formatted log line to the download buffer
void add_dl_log_line_to_shared_data(pid_t pid, char *buffer, LogLineType type) {
    char new_text[MAX_DL_LOG_LINE_LENGTH];
    snprintf(new_text, sizeof(new_text), "[%d] %s", pid, buffer);
    log_message("yt-dlp: %s", new_text);

    bool is_progress_line = (strncmp(buffer, "[download]", 10) == 0) && (strstr(buffer, "%") != NULL);

    if (is_progress_line) {
        for (int i = data->download_log_count - 1; i >= 0; i--) {
            int existing_pid = 0;
            if (sscanf(data->download_log[i].text, "[%d]", &existing_pid) == 1 &&
                existing_pid == pid && strstr(data->download_log[i].text, "[download]") != NULL &&
                strstr(data->download_log[i].text, "%") != NULL) {
                strcpy(data->download_log[i].text, new_text);
                data->download_log[i].type = (strncmp(buffer, "ERROR:", 6) == 0) ? LOG_ERROR : type;
                sem_operation(semid, 1); return;
            }
        }
    }

    LogLine new_line;
    strncpy(new_line.text, new_text, MAX_DL_LOG_LINE_LENGTH-1);
    new_line.text[MAX_DL_LOG_LINE_LENGTH-1] = '\0';
    new_line.type = (strncmp(buffer, "ERROR:", 6) == 0) ? LOG_ERROR : type;
    
    if (data->download_log_count < MAX_DL_LOG_LINES) {
        data->download_log_count++;
    } else {
        memmove(&data->download_log[0], &data->download_log[1], (MAX_DL_LOG_LINES - 1) * sizeof(LogLine));
        if (data->download_log_scroll_pos > 0) data->download_log_scroll_pos--;
    }
    data->download_log[data->download_log_count - 1] = new_line;
    sem_operation(semid, 1);
}

// Helper to add a formatted log line to the play buffer
void add_play_log_line_to_shared_data(pid_t pid, char *buffer, LogLineType type) {
    char new_text[MAX_PLAY_LOG_LINE_LENGTH];
    snprintf(new_text, sizeof(new_text), "[%d] %s", pid, buffer);
    log_message("mpv: %s", new_text);

    bool is_status_line = strstr(buffer, "AV:") || strstr(buffer, "(Paused)");

    if (is_status_line) {
        for (int i = data->play_log_count - 1; i >= 0; i--) {
            int existing_pid = 0;
            if (sscanf(data->play_log[i].text, "[%d]", &existing_pid) == 1 &&
                existing_pid == pid && (strstr(data->play_log[i].text, "AV:") || strstr(data->play_log[i].text, "(Paused)"))) {
                strcpy(data->play_log[i].text, new_text);
                data->play_log[i].type = type;
                sem_operation(semid, 1); return;
            }
        }
    }

    LogLine new_line;
    strncpy(new_line.text, new_text, MAX_PLAY_LOG_LINE_LENGTH-1);
    new_line.text[MAX_PLAY_LOG_LINE_LENGTH-1] = '\0';
    new_line.type = type;
    
    if (data->play_log_count < MAX_PLAY_LOG_LINES) {
        data->play_log_count++;
    } else {
        memmove(&data->play_log[0], &data->play_log[1], (MAX_PLAY_LOG_LINES - 1) * sizeof(LogLine));
        if (data->play_log_scroll_pos > 0) data->play_log_scroll_pos--;
    }
    data->play_log[data->play_log_count - 1] = new_line;
    sem_operation(semid, 1);
}

// Processes raw pipe output for yt-dlp
void process_dl_pipe_output(int fd, char *line_buffer, int *len, pid_t pid, LogLineType type) {
    char read_buffer[PIPE_BUFFER_SIZE];
    ssize_t bytes_read = read(fd, read_buffer, sizeof(read_buffer) - 1);
    if (bytes_read <= 0) return;

    if (*len + bytes_read >= PIPE_BUFFER_SIZE) { *len=0; return; }
    memcpy(line_buffer + *len, read_buffer, bytes_read);
    *len += bytes_read;
    line_buffer[*len] = '\0';

    char *newline_ptr;
    while ((newline_ptr = strchr(line_buffer, '\n')) != NULL) {
        *newline_ptr = '\0';
        char *start_of_line = line_buffer;
        char *last_cr = strrchr(start_of_line, '\r');
        if (last_cr) start_of_line = last_cr + 1;
        if (strlen(start_of_line) > 0) add_dl_log_line_to_shared_data(pid, start_of_line, type);
        
        int remaining_len = *len - (int)(newline_ptr - line_buffer + 1);
        memmove(line_buffer, newline_ptr + 1, remaining_len);
        *len = remaining_len;
        line_buffer[*len] = '\0';
    }
}

// Processes raw pipe output for mpv
void process_play_pipe_output(int fd, char *line_buffer, int *len, pid_t pid, LogLineType type) {
    char read_buffer[PIPE_BUFFER_SIZE];
    ssize_t bytes_read = read(fd, read_buffer, sizeof(read_buffer) - 1);
    if (bytes_read <= 0) return;

    if (*len + bytes_read >= PIPE_BUFFER_SIZE) { *len=0; return; }
    memcpy(line_buffer + *len, read_buffer, bytes_read);
    *len += bytes_read;
    line_buffer[*len] = '\0';

    char *newline_ptr;
    while ((newline_ptr = strchr(line_buffer, '\n')) != NULL) {
        *newline_ptr = '\0';
        char *start_of_line = line_buffer;
        char *last_cr = strrchr(start_of_line, '\r');
        if (last_cr) start_of_line = last_cr + 1;
        if (strlen(start_of_line) > 0) add_play_log_line_to_shared_data(pid, start_of_line, type);
        
        int remaining_len = *len - (int)(newline_ptr - line_buffer + 1);
        memmove(line_buffer, newline_ptr + 1, remaining_len);
        *len = remaining_len;
        line_buffer[*len] = '\0';
    }
}

// Logic to perform a download and log its output
void perform_download_and_log(struct shared_data *data, int semid, const char *url) {
    int stdout_fd, stderr_fd;
    pid_t pid = download_video(url, &stdout_fd, &stderr_fd);
    if (pid <= 0) return;

    static char stdout_line_buffer[PIPE_BUFFER_SIZE] = {0}, stderr_line_buffer[PIPE_BUFFER_SIZE] = {0};
    static int stdout_len = 0, stderr_len = 0;
    struct pollfd fds[2] = {{.fd = stdout_fd, .events = POLLIN}, {.fd = stderr_fd, .events = POLLIN}};
    
    int live_fds = 2;
    while (live_fds > 0) {
        if (poll(fds, 2, -1) > 0) {
            if (fds[0].revents & POLLIN) process_dl_pipe_output(stdout_fd, stdout_line_buffer, &stdout_len, pid, LOG_NORMAL);
            if (fds[1].revents & POLLIN) process_dl_pipe_output(stderr_fd, stderr_line_buffer, &stderr_len, pid, LOG_STDERR);
            if ((fds[0].revents & (POLLHUP|POLLERR))) { live_fds--; fds[0].fd = -1; }
            if ((fds[1].revents & (POLLHUP|POLLERR))) { live_fds--; fds[1].fd = -1; }
        } else break;
    }
    close(stdout_fd); close(stderr_fd);
    waitpid(pid, NULL, 0);
}

// Signal handler for SIGUSR1 to interrupt sleep
void sigusr1_handler(int sig) { /* Do nothing */ }

// Child process responsible for reading channels and initiating downloads
void download_child(struct shared_data *data, int semid) {
    signal(SIGUSR1, sigusr1_handler);
    FILE *fp = fopen(CHANNELS_FILE, "r");
    if (fp == NULL) { log_message("Error opening channels file: %s", CHANNELS_FILE); exit(1); }
    
    long last_position = 0; 
    FILE *pos_fp = fopen(TEMP_POSITION_FILE, "r");
    if (pos_fp != NULL) { if (fscanf(pos_fp, "%ld", &last_position) != 1) { /* handle error */ } fclose(pos_fp); }
    fseek(fp, last_position, SEEK_SET);
    
    char line[INPUT_BUFFER_SIZE];
    while (1) {
        if (data->manual_download_url[0] != '\0') {
            strcpy(line, data->manual_download_url);
            data->manual_download_url[0] = '\0';
            log_message("download_child: Received manual download for %s", line);
            perform_download_and_log(data, semid, line);
        } else if (fgets(line, sizeof(line), fp) != NULL) {
            line[strcspn(line, "\n")] = 0;
            if (line[0] == '\0' || line[0] == '#') continue;
            perform_download_and_log(data, semid, line);
            long current_position = ftell(fp);
            FILE *pos_fp_write = fopen(TEMP_POSITION_FILE, "w");
            if (pos_fp_write != NULL) { fprintf(pos_fp_write, "%ld", current_position); fclose(pos_fp_write); }
            download_sleep(data);
        } else {
            rewind(fp);
            download_sleep(data);
        }
    }
    fclose(fp);
}

// Forks a monitor process to launch and capture output from mpv
void play_video(const char *filename) {
    pid_t monitor_pid = fork();
    if (monitor_pid == 0) { // Child (monitor) process
        int stdout_pipe[2], stderr_pipe[2];
        if (pipe(stdout_pipe) == -1 || pipe(stderr_pipe) == -1) exit(1);
        
        pid_t mpv_pid = fork();
        if (mpv_pid == 0) { // Grandchild (mpv) process
            log_message("Play child %d forked for file: %s", getpid(), filename);
            close(stdout_pipe[0]); close(stderr_pipe[0]);
            dup2(stdout_pipe[1], STDOUT_FILENO); dup2(stderr_pipe[1], STDERR_FILENO);
            close(stdout_pipe[1]); close(stderr_pipe[1]);

            char mpv_command[2048];
            snprintf(mpv_command, sizeof(mpv_command), "mpv %s --term-osd-bar \"%s\"", MPV_OPTIONS, filename);
            execl("/bin/sh", "sh", "-c", mpv_command, (char *)NULL);
            exit(1);
        } else if (mpv_pid > 0) { // Monitor process continues
            close(stdout_pipe[1]); close(stderr_pipe[1]);
            static char stdout_line_buffer[PIPE_BUFFER_SIZE] = {0}, stderr_line_buffer[PIPE_BUFFER_SIZE] = {0};
            static int stdout_len = 0, stderr_len = 0;
            struct pollfd fds[2] = {{.fd = stdout_pipe[0], .events = POLLIN}, {.fd = stderr_pipe[0], .events = POLLIN}};

            int live_fds = 2;
            while (live_fds > 0) {
                if (poll(fds, 2, -1) > 0) {
                    if (fds[0].revents & POLLIN) process_play_pipe_output(stdout_pipe[0], stdout_line_buffer, &stdout_len, mpv_pid, LOG_NORMAL);
                    if (fds[1].revents & POLLIN) process_play_pipe_output(stderr_pipe[0], stderr_line_buffer, &stderr_len, mpv_pid, LOG_STDERR);
                    if ((fds[0].revents & (POLLHUP|POLLERR))) { live_fds--; fds[0].fd = -1; }
                    if ((fds[1].revents & (POLLHUP|POLLERR))) { live_fds--; fds[1].fd = -1; }
                } else break;
            }
            close(stdout_pipe[0]); close(stderr_pipe[0]);
            waitpid(mpv_pid, NULL, 0);
            exit(0); // Monitor exits when mpv is done
        }
    } else if (monitor_pid > 0) {
        log_message("mpv monitor process %d started", monitor_pid);
    } else {
        log_message("Error forking for play monitor");
    }
}

// Helper function to fork and execute a child process
int fork_child(child_func_ptr func, int index) {
    pid_t pid = fork();
    if (pid == 0) { func(data, semid); exit(0); } 
    else if (pid > 0) { child_pids[index] = pid; return 0; } 
    else { log_message("fork failed for child %d: %s", index, strerror(errno)); return -1; }
}

void init() {
    signal(SIGINT, cleanup); signal(SIGTERM, cleanup); signal(SIGHUP, cleanup);
    init_ncurses_screen(frame, win);
    shmid = shmget(IPC_PRIVATE, sizeof(struct shared_data), IPC_CREAT | 0666);
    if (shmid < 0) { cleanup(SIGABRT); }
    data = (struct shared_data *)shmat(shmid, NULL, 0);
    if (data == (struct shared_data *)(-1)) { cleanup(SIGABRT); }

    memset(data, 0, sizeof(struct shared_data));
    data->user_wants_autoscroll = true;
    data->user_wants_listing_stick_to_top = true;
    data->user_wants_play_autoscroll = true;

    semid = semget(SEM_KEY, 1, IPC_CREAT | 0666);
    if (semid == -1) { cleanup(SIGABRT); }
    if (semctl(semid, 0, SETVAL, 0) == -1) { cleanup(SIGABRT); }

    child_func_ptr child_functions[] = {input_child, listing_child, download_child};
    for (int i = 0; i < 3; i++) {
        if (fork_child(child_functions[i], i) != 0) cleanup(SIGABRT);
    }
}

// Draw all windows based on current shared data
void draw_all_windows() {
    //-- Update and draw LISTING window --//
    werase(win[listing]);
    int list_height, list_width; getmaxyx(win[listing], list_height, list_width);
    int video_count = 0;
    while(data->video_list[video_count][0] != '\0' && video_count < MAX_LISTING_ENTRIES) video_count++;
    if (data->user_wants_listing_stick_to_top) data->listing_scroll_pos = 0;
    int max_list_scroll = video_count - list_height;
    if (max_list_scroll < 0) max_list_scroll = 0;
    if (data->listing_scroll_pos > max_list_scroll) data->listing_scroll_pos = max_list_scroll;
    if (data->listing_scroll_pos < 0) data->listing_scroll_pos = 0;
    
    regex_t regex_match;
    if (regcomp(&regex_match, "\\.temp\\.|\\.f[0-9]{1,3}\\.", REG_EXTENDED) == 0) {
        for (int i = 0; i < list_height; i++) {
            int list_index = data->listing_scroll_pos + i;
            if (list_index < video_count) {
                wattron(win[listing], (regexec(&regex_match, data->video_list[list_index], 0, NULL, 0) == 0) ? COLOR_PAIR(2) : 0);
                mvwprintw(win[listing], i, 0, "%d %s", list_index + 1, data->video_list[list_index]);
                wattroff(win[listing], COLOR_PAIR(2));
            }
        }
        regfree(&regex_match);
    }
    wnoutrefresh(frame[listing]); wnoutrefresh(win[listing]);

    //-- Update and draw DOWNLOAD window --//
    werase(win[download]);
    int dl_height, dl_width; getmaxyx(win[download], dl_height, dl_width);
    if (data->download_log_scroll_pos + dl_height >= data->download_log_count) data->user_wants_autoscroll = true;
    if (data->user_wants_autoscroll) data->download_log_scroll_pos = (data->download_log_count > dl_height) ? data->download_log_count - dl_height : 0;
    int max_dl_scroll = (data->download_log_count > dl_height) ? data->download_log_count - dl_height : 0;
    if (data->download_log_scroll_pos > max_dl_scroll) data->download_log_scroll_pos = max_dl_scroll;
    if (data->download_log_scroll_pos < 0) data->download_log_scroll_pos = 0;
    
    for (int i = 0; i < dl_height; ++i) {
        int log_index = data->download_log_scroll_pos + i;
        if (log_index < data->download_log_count) {
            LogLine *line = &data->download_log[log_index];
            int color = (line->type == LOG_ERROR) ? 4 : (line->type == LOG_STDERR ? 3 : 0);
            if (color) wattron(win[download], COLOR_PAIR(color));
            mvwprintw(win[download], i, 0, "%.*s", dl_width, line->text);
            if (color) wattroff(win[download], COLOR_PAIR(color));
        }
    }
    wnoutrefresh(frame[download]); wnoutrefresh(win[download]);

    //-- Update and draw PLAY window --//
    werase(win[play]);
    int pl_height, pl_width; getmaxyx(win[play], pl_height, pl_width);
    if (data->play_log_scroll_pos + pl_height >= data->play_log_count) data->user_wants_play_autoscroll = true;
    if (data->user_wants_play_autoscroll) data->play_log_scroll_pos = (data->play_log_count > pl_height) ? data->play_log_count - pl_height : 0;
    int max_pl_scroll = (data->play_log_count > pl_height) ? data->play_log_count - pl_height : 0;
    if (data->play_log_scroll_pos > max_pl_scroll) data->play_log_scroll_pos = max_pl_scroll;
    if (data->play_log_scroll_pos < 0) data->play_log_scroll_pos = 0;
    
    for (int i = 0; i < pl_height; ++i) {
        int log_index = data->play_log_scroll_pos + i;
        if (log_index < data->play_log_count) {
            LogLine *line = &data->play_log[log_index];
            mvwprintw(win[play], i, 0, "%.*s", pl_width, line->text);
        }
    }
    wnoutrefresh(frame[play]); wnoutrefresh(win[play]);
    
    //-- Update and draw INPUT window --//
    werase(win[input]);
    mvwprintw(win[input], 0, 0, "%s", data->input_buffer);
    wmove(win[input], 0, data->input_buffer_index);
    wnoutrefresh(win[input]);
}

int main() {
    init();

    while (1) {
        sem_operation(semid, -1);

        char *newline_pos = strchr(data->input_buffer, '\n');
        if (newline_pos != NULL) {
            *newline_pos = '\0';
            log_message("Processing: %s", data->input_buffer);

            int video_count = 0;
            while(data->video_list[video_count][0] != '\0' && video_count < MAX_LISTING_ENTRIES) video_count++;

            if (strcmp(data->input_buffer, "q") == 0) { cleanup(0); }
            else if (strcmp(data->input_buffer, "d") == 0 && video_count > 0) {
                update_status("Deleting %s", data->video_list[data->listing_scroll_pos]);
                char full_path[MAX_PATH_LENGTH];
                snprintf(full_path, sizeof(full_path), "%s/%s", VIDEO_FOLDER, data->video_list[data->listing_scroll_pos]);
                if (remove(full_path) != 0) update_status("Error deleting: %s", strerror(errno));
            } else if (data->input_buffer[0] == '\0' && video_count > 0) {
                update_status("Playing %s", data->video_list[data->listing_scroll_pos]);
                char full_path[MAX_PATH_LENGTH];
                snprintf(full_path, sizeof(full_path), "%s/%s", VIDEO_FOLDER, data->video_list[data->listing_scroll_pos]);
                play_video(full_path);
            } else if ((data->input_buffer[0] == 's' || data->input_buffer[0] == 'p' || data->input_buffer[0] == 'd') && isdigit(data->input_buffer[1])) {
                char *endptr;
                long index = strtol(&data->input_buffer[1], &endptr, 10) - 1;

                if (*endptr == '\0' && index >= 0 && index < video_count) {
                    char action = data->input_buffer[0];
                    char full_path[MAX_PATH_LENGTH];
                    snprintf(full_path, sizeof(full_path), "%s/%s", VIDEO_FOLDER, data->video_list[index]);
                    if (action == 's') {
                        update_status("Saving %s", data->video_list[index]);
                        char save_path[MAX_PATH_LENGTH];
                        snprintf(save_path, sizeof(save_path), "%s/save/%s", VIDEO_FOLDER, data->video_list[index]);
                        if (rename(full_path, save_path) != 0) update_status("Error moving: %s", strerror(errno));
                    } else if (action == 'p') {
                        update_status("Playing %s", data->video_list[index]);
                        play_video(full_path);
                    } else if (action == 'd') {
                        update_status("Deleting %s", data->video_list[index]);
                        if (remove(full_path) != 0) update_status("Error deleting: %s", strerror(errno));
                    }
                }
            } else if (strlen(data->input_buffer) > 0) {
                strcpy(data->manual_download_url, data->input_buffer);
                if (child_pids[2] > 0) kill(child_pids[2], SIGUSR1);
                update_status("Requesting download: %s", data->input_buffer);
            }
            data->input_buffer_index = 0;
            data->input_buffer[0] = '\0';
        }

        draw_all_windows();
        doupdate();
    }
    cleanup(0);
    return 0;
}

