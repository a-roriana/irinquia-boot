/* Minimal C-ABI runtime for the irinquia native bootstrap.
 *
 * Everything here is deliberately small and disposable: it exists only so the
 * self-hosted compiler can be compiled and executed by the Rust bootstrapper.
 *
 * Values crossing the ABI: ints are int64_t, strings/objects are `char*`/`void*`
 * (possibly NULL), and Bool is `_Bool` (LLVM i1, ABI-lowered to i8).
 *
 * One-shot delimited continuations:
 *   - `with-alg` pushes handler closures onto a global stack with
 *     irq_handle_mark / irq_handle_add / irq_handle_restore;
 *   - `call/alg` performs by looking the innermost handler up with irq_handler,
 *     after the *generated code* saved its machine context with `_setjmp`
 *     directly at the perform site (see src/llvm.rs);
 *   - `(continue k v)` reaches irq_resume, which boxes `v`, stores it in the
 *     context and longjmps back to the perform site.
 * That is enough for single-shot handlers that resume, which is what the
 * bootstrap needs; multi-state protocol automata are not lowered yet.
 */

#include <setjmp.h>
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <dirent.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>
#include <pthread.h>

/* ------------------------------------------------------------------------- */
/* Support                                                                   */
/* ------------------------------------------------------------------------- */

static void* irq_alloc(size_t bytes) {
  void* memory = malloc(bytes ? bytes : 1);
  if (!memory) {
    fputs("irq: out of memory\n", stderr);
    exit(70);
  }
  return memory;
}

static char* irq_strdup(const char* text);
static void irq_note_len(const char* text, size_t length);

void irq_abort(const char* message) {
  fprintf(stderr, "irq: %s\n", message ? message : "aborted");
  exit(1);
}

void irq_exit(int64_t code) { exit((int)code); }

/* ------------------------------------------------------------------------- */
/* Output                                                                    */
/* ------------------------------------------------------------------------- */

void irq_print_str(const char* text) { fputs(text ? text : "", stdout); }
void irq_println(const char* text) {
  fputs(text ? text : "", stdout);
  fputc('\n', stdout);
}
void irq_print_int(int64_t value) { printf("%lld", (long long)value); }
void irq_print_bool(_Bool value) { fputs(value ? "true" : "false", stdout); }
void irq_print_newline(void) { fputc('\n', stdout); }
void irq_eprint_str(const char* text) { fputs(text ? text : "", stderr); }
void irq_eprint_int(int64_t value) { fprintf(stderr, "%lld", (long long)value); }
void irq_flush(void) { fflush(stdout); }

/* ------------------------------------------------------------------------- */
/* Host: CLI arguments                                                       */
/* ------------------------------------------------------------------------- */

static int g_argc = 0;
static char** g_argv = NULL;

void irq_init(int argc, char** argv) {
  g_argc = argc;
  g_argv = argv;
}

int64_t irq_argc(void) { return (int64_t)g_argc; }

const char* irq_argv(int64_t index) {
  if (index < 0 || index >= (int64_t)g_argc) return NULL;
  return g_argv[index];
}

/* ------------------------------------------------------------------------- */
/* Host: files                                                               */
/* ------------------------------------------------------------------------- */

char* irq_read_file(const char* path) {
  if (!path) return NULL;
  FILE* file = fopen(path, "rb");
  if (!file) return NULL;
  if (fseek(file, 0, SEEK_END) != 0) {
    fclose(file);
    return NULL;
  }
  long size = ftell(file);
  if (size < 0) {
    fclose(file);
    return NULL;
  }
  rewind(file);
  char* buffer = (char*)irq_alloc((size_t)size + 1);
  size_t read = fread(buffer, 1, (size_t)size, file);
  fclose(file);
  buffer[read] = '\0';
  irq_note_len(buffer, read);
  return buffer;
}

int64_t irq_system(const char* command) {
  if (!command) return -1;
  fflush(stdout);
  return (int64_t)system(command);
}

const char* irq_getenv(const char* name) {
  if (!name) return NULL;
  return getenv(name);
}

_Bool irq_write_file(const char* path, const char* contents) {
  if (!path) return 0;
  FILE* file = fopen(path, "wb");
  if (!file) return 0;
  const char* text = contents ? contents : "";
  size_t length = strlen(text);
  size_t written = fwrite(text, 1, length, file);
  fclose(file);
  return written == length;
}

/* ------------------------------------------------------------------------- */
/* Host: strings                                                             */
/* ------------------------------------------------------------------------- */

const char* irq_str_concat(const char* a, const char* b) {
  const char* left = a ? a : "";
  const char* right = b ? b : "";
  size_t left_len = strlen(left);
  size_t right_len = strlen(right);
  char* out = (char*)irq_alloc(left_len + right_len + 1);
  memcpy(out, left, left_len);
  memcpy(out + left_len, right, right_len + 1);
  irq_note_len(out, left_len + right_len);
  return out;
}

_Bool irq_str_eq(const char* a, const char* b) {
  if (a == b) return 1;
  if (!a || !b) return 0;
  return strcmp(a, b) == 0;
}

/* Length cache for String values.
 *
 * `String` is a plain NUL-terminated `char*` crossing the C ABI, so there is no
 * header to read: a re-computed `strlen` is the only way to know the length.
 * Every string this runtime *creates* (`irq_strdup`, `irq_str_concat`,
 * `irq_str_sub`, `irq_read_file`, ...) comes from `irq_alloc` and is never
 * freed, so its address stays valid and its bytes stay immutable for the whole
 * process.  Remembering `address -> length` therefore turns the per-character
 * loops of the lexer, the tokenizer and `std/elab` from
 * `O(bytes * strlen)` into `O(bytes)`.
 *
 * Only lengths recorded *at allocation time* are trusted.  A pointer the cache
 * does not know (an LLVM string literal, `argv`, `getenv`, or a block produced
 * by `raw-alloc`/`raw-mem*`) always re-runs `strlen`, so a caller-mutable raw
 * block keeps the old, byte-accurate semantics.  A buffer that is freed by its
 * owner (`irq_mkdir_p`'s scratch copy, `irq_list_dir_free`'s entries) is
 * allocated without registering, so a recycled address can never surface a
 * stale length.
 */
#define IRQ_LEN_INITIAL ((size_t)1 << 12)

typedef struct {
  const char* text;
  size_t length;
} IrqLenEntry;

/* Open-addressed `address -> length` table of every string this runtime
 * allocated.  Entries are never removed (arena strings are never freed) and the
 * table doubles when it is half full. */
static _Thread_local IrqLenEntry* irq_len_table;
static _Thread_local size_t irq_len_cap;
static _Thread_local size_t irq_len_used;

static size_t irq_ptr_hash(const char* text) {
  uintptr_t x = (uintptr_t)text;
  x ^= x >> 33;
  x *= (uintptr_t)0xff51afd7ed558ccdULL;
  x ^= x >> 29;
  return (size_t)x;
}

static void irq_len_grow(void) {
  size_t old_cap = irq_len_cap;
  IrqLenEntry* old = irq_len_table;
  size_t cap = old_cap ? old_cap * 2 : IRQ_LEN_INITIAL;
  IrqLenEntry* table = (IrqLenEntry*)irq_alloc(cap * sizeof(IrqLenEntry));
  memset(table, 0, cap * sizeof(IrqLenEntry));
  irq_len_table = table;
  irq_len_cap = cap;
  for (size_t i = 0; i < old_cap; i++) {
    if (!old[i].text) continue;
    size_t j = irq_ptr_hash(old[i].text) & (cap - 1);
    while (table[j].text) j = (j + 1) & (cap - 1);
    table[j] = old[i];
  }
}

/* Remember the length of a string this runtime just allocated. */
static void irq_note_len(const char* text, size_t length) {
  if (!text) return;
  if ((irq_len_used + 1) * 2 > irq_len_cap) irq_len_grow();
  size_t i = irq_ptr_hash(text) & (irq_len_cap - 1);
  while (irq_len_table[i].text && irq_len_table[i].text != text) {
    i = (i + 1) & (irq_len_cap - 1);
  }
  if (!irq_len_table[i].text) irq_len_used++;
  irq_len_table[i].text = text;
  irq_len_table[i].length = length;
}

/* The length of `text`: an exact lookup for an interned string, `strlen` for a
 * pointer the table does not know (an LLVM literal, `argv`, `getenv`, or a
 * caller-mutable `raw-alloc` block).  Only lengths recorded at allocation time
 * are trusted, so a raw block keeps byte-accurate semantics. */
static size_t irq_strlen_of(const char* text) {
  if (!text) return 0;
  if (!irq_len_cap) return strlen(text);
  size_t i = irq_ptr_hash(text) & (irq_len_cap - 1);
  for (;;) {
    if (!irq_len_table[i].text) return strlen(text);
    if (irq_len_table[i].text == text) return irq_len_table[i].length;
    i = (i + 1) & (irq_len_cap - 1);
  }
}

static char* irq_strdup(const char* text) {
  size_t length = strlen(text);
  char* copy = (char*)irq_alloc(length + 1);
  memcpy(copy, text, length + 1);
  irq_note_len(copy, length);
  return copy;
}

int64_t irq_str_len(const char* text) { return (int64_t)irq_strlen_of(text); }

int64_t irq_str_at(const char* text, int64_t index) {
  if (!text || index < 0) return 0;
  if ((size_t)index >= irq_strlen_of(text)) return 0;
  return (int64_t)(unsigned char)text[index];
}

const char* irq_str_sub(const char* text, int64_t start, int64_t length) {
  if (!text) return irq_strdup("");
  size_t size = irq_strlen_of(text);
  if (start < 0) start = 0;
  if ((size_t)start > size) start = (int64_t)size;
  if (length < 0) length = 0;
  if ((size_t)(start + length) > size) length = (int64_t)size - start;
  char* out = (char*)irq_alloc((size_t)length + 1);
  memcpy(out, text + start, (size_t)length);
  out[length] = '\0';
  irq_note_len(out, (size_t)length);
  return out;
}

int64_t irq_str_find(const char* haystack, const char* needle) {
  if (!haystack || !needle) return -1;
  const char* found = strstr(haystack, needle);
  return found ? (int64_t)(found - haystack) : -1;
}

_Bool irq_str_has(const char* haystack, const char* needle) {
  return irq_str_find(haystack, needle) >= 0;
}

const char* irq_int_to_str(int64_t value) {
  char buffer[32];
  snprintf(buffer, sizeof(buffer), "%lld", (long long)value);
  return irq_strdup(buffer);
}

const char* irq_char_to_str(int64_t code) {
  char buffer[8] = {0};
  size_t index = 0;
  unsigned long value = (unsigned long)code;
  if (value < 0x80) {
    buffer[index++] = (char)value;
  } else if (value < 0x800) {
    buffer[index++] = (char)(0xC0 | (value >> 6));
    buffer[index++] = (char)(0x80 | (value & 0x3F));
  } else if (value < 0x10000) {
    buffer[index++] = (char)(0xE0 | (value >> 12));
    buffer[index++] = (char)(0x80 | ((value >> 6) & 0x3F));
    buffer[index++] = (char)(0x80 | (value & 0x3F));
  } else {
    buffer[index++] = (char)(0xF0 | (value >> 18));
    buffer[index++] = (char)(0x80 | ((value >> 12) & 0x3F));
    buffer[index++] = (char)(0x80 | ((value >> 6) & 0x3F));
    buffer[index++] = (char)(0x80 | (value & 0x3F));
  }
  return irq_strdup(buffer);
}

/* ------------------------------------------------------------------------- */
/* Host: growable 64-bit-slot vectors                                        */
/* ------------------------------------------------------------------------- */

typedef struct {
  int64_t* items;
  int64_t len;
  int64_t cap;
} irq_vec_t;

void* irq_vec_new(void) {
  irq_vec_t* vec = (irq_vec_t*)irq_alloc(sizeof(irq_vec_t));
  vec->items = NULL;
  vec->len = 0;
  vec->cap = 0;
  return vec;
}

void irq_vec_push(void* handle, int64_t value) {
  irq_vec_t* vec = (irq_vec_t*)handle;
  if (!vec) irq_abort("vec-push! on a null vector");
  if (vec->len == vec->cap) {
    int64_t cap = vec->cap ? vec->cap * 2 : 8;
    int64_t* items = (int64_t*)irq_alloc((size_t)cap * sizeof(int64_t));
    if (vec->items) {
      memcpy(items, vec->items, (size_t)vec->len * sizeof(int64_t));
      free(vec->items);
    }
    vec->items = items;
    vec->cap = cap;
  }
  vec->items[vec->len++] = value;
}

int64_t irq_vec_len(void* handle) {
  irq_vec_t* vec = (irq_vec_t*)handle;
  return vec ? vec->len : 0;
}

int64_t irq_vec_at(void* handle, int64_t index) {
  irq_vec_t* vec = (irq_vec_t*)handle;
  if (!vec || index < 0 || index >= vec->len) irq_abort("vec-at out of bounds");
  return vec->items[index];
}

void irq_vec_set(void* handle, int64_t index, int64_t value) {
  irq_vec_t* vec = (irq_vec_t*)handle;
  if (!vec || index < 0 || index >= vec->len) irq_abort("vec-set! out of bounds");
  vec->items[index] = value;
}

void irq_vec_free(void* handle) {
  irq_vec_t* vec = (irq_vec_t*)handle;
  if (!vec) return;
  free(vec->items);
  free(vec);
}

/* ------------------------------------------------------------------------- */
/* Bootstrap: flat records (products and tagged sums) for `selfhost/`         */
/* ------------------------------------------------------------------------- */

/* A record is a heap array of 64-bit slots, so a product is its fields and a
 * sum is a leading tag slot followed by the payload of every constructor. */
int64_t irq_record_new(int64_t slots) {
  int64_t count = slots < 1 ? 1 : slots;
  int64_t* record = (int64_t*)irq_alloc((size_t)count * sizeof(int64_t));
  for (int64_t i = 0; i < count; i++) record[i] = 0;
  return (int64_t)(intptr_t)record;
}

/* ------------------------------------------------------------------------- */
/* Raw pointer primitives (`std:raw`, SH-8)                                   */
/* ------------------------------------------------------------------------- */
/* The unprivileged raw layer of `std/raw.irq` reads and writes 64-bit words
 * next to a `malloc`ed block and offsets a pointer by *bytes*; the language
 * side wraps every one of them in `#:manual-proof`. */

int64_t irq_ptr_read_i64(void* p) {
  if (!p) irq_abort("ptr-read-i64 on a null pointer");
  return *(int64_t*)p;
}

void irq_ptr_write_i64(void* p, int64_t value) {
  if (!p) irq_abort("ptr-write-i64 on a null pointer");
  *(int64_t*)p = value;
}

void* irq_ptr_offset(void* p, int64_t bytes) {
  return (void*)((char*)p + bytes);
}

int64_t irq_record_get(int64_t handle, int64_t index) {
  int64_t* record = (int64_t*)(intptr_t)handle;
  if (!record) irq_abort("record-get on a null record");
  return record[index];
}

void irq_record_set(int64_t handle, int64_t index, int64_t value) {
  int64_t* record = (int64_t*)(intptr_t)handle;
  if (!record) irq_abort("record-set on a null record");
  record[index] = value;
}

/* ------------------------------------------------------------------------- */
/* Effects: handler registry and one-shot continuations                      */
/* ------------------------------------------------------------------------- */

typedef struct irq_ctx {
  int64_t jmp[30];
  void* result;
} irq_ctx_t;

/* with-alg escape frames: a handler that returns instead of resuming leaves
 * the with-alg whose frame registered it. */
typedef struct {
  irq_ctx_t* ctx;
} irq_eframe_t;

#define IRQ_MAX_EFRAMES 256

static irq_eframe_t g_eframes[IRQ_MAX_EFRAMES];
static int64_t g_eframe_depth = 0;
static int64_t g_eframe_token = -1;

/* `fn`/`env` are adjacent so `&entry.fn` is a valid `{ typed_fn, env }`
 * closure struct, which is what the generated code loads from. */
typedef struct {
  int64_t effect;
  void* fn;
  void* env;
  int64_t eframe;
} irq_handler_entry;

#define IRQ_MAX_HANDLERS 512

static irq_handler_entry g_handlers[IRQ_MAX_HANDLERS];
static int64_t g_handler_depth = 0;

void* irq_handle_mark(void) { return (void*)(intptr_t)g_handler_depth; }

/* Push an escape frame for a `with-alg` scope; returns its index. */
int64_t irq_escape_frame(irq_ctx_t* ctx) {
  if (g_eframe_depth >= IRQ_MAX_EFRAMES) irq_abort("with-alg nesting too deep");
  g_eframes[g_eframe_depth].ctx = ctx;
  return g_eframe_depth++;
}

void irq_escape_pop(void) {
  if (g_eframe_depth > 0) g_eframe_depth--;
}

void irq_handle_add(int64_t effect, void* fn, void* env) {
  if (g_handler_depth >= IRQ_MAX_HANDLERS) irq_abort("handler stack overflow");
  g_handlers[g_handler_depth].effect = effect;
  g_handlers[g_handler_depth].fn = fn;
  g_handlers[g_handler_depth].env = env;
  g_handlers[g_handler_depth].eframe = g_eframe_depth - 1;
  g_handler_depth++;
}

void irq_handle_restore(void* mark) { g_handler_depth = (int64_t)(intptr_t)mark; }

void* irq_handler(int64_t effect) {
  for (int64_t index = g_handler_depth - 1; index >= 0; index--) {
    if (g_handlers[index].effect == effect) {
      g_eframe_token = g_handlers[index].eframe;
      return (void*)&g_handlers[index].fn;
    }
  }
  irq_abort("unhandled effect");
  return NULL;
}

/* Leave the with-alg whose handler just returned, carrying `boxed`. */
void irq_escape(void* boxed) {
  if (g_eframe_token < 0) irq_abort("handler returned outside a with-alg");
  irq_ctx_t* ctx = g_eframes[g_eframe_token].ctx;
  int64_t eframe = g_eframe_token;
  g_eframe_token = -1;
  ctx->result = boxed;
  g_eframe_depth = eframe;
  longjmp(*(jmp_buf*)&ctx->jmp[0], 1);
}

void irq_resume(irq_ctx_t* ctx, void* value) {
  if (!ctx) irq_abort("resume without a continuation");
  ctx->result = value;
  longjmp(*(jmp_buf*)&ctx->jmp[0], 1);
}

/* ------------------------------------------------------------------------- */
/* Host: filesystem                                                          */
/* ------------------------------------------------------------------------- */
/* These are deliberately small POSIX wrappers.  Names are compared as plain
 * byte strings; UTF-8 paths work because the host filesystem does.
 * `irq_list_dir` returns a handle holding the directory's entry *names* (no
 * `.`/`..`), sorted with strcmp so a build is deterministic; the caller pairs
 * a name with `irq_is_dir(path/name)` if it needs the entry kind. */

typedef struct {
  char** names;
  int64_t len;
  int64_t cap;
} irq_names_t;

_Bool irq_path_exists(const char* path) {
  if (!path) return 0;
  struct stat st;
  return stat(path, &st) == 0;
}

_Bool irq_is_dir(const char* path) {
  if (!path) return 0;
  struct stat st;
  return stat(path, &st) == 0 && S_ISDIR(st.st_mode);
}

_Bool irq_is_file(const char* path) {
  if (!path) return 0;
  struct stat st;
  return stat(path, &st) == 0 && S_ISREG(st.st_mode);
}

int64_t irq_file_mtime(const char* path) {
  if (!path) return 0;
  struct stat st;
  if (stat(path, &st) != 0) return 0;
  return (int64_t)st.st_mtime;
}

static char* irq_dirname_of(const char* path) {
  const char* slash = path ? strrchr(path, '/') : NULL;
  if (!slash) return irq_strdup(".");
  if (slash == path) return irq_strdup("/");
  size_t length = (size_t)(slash - path);
  char* out = (char*)irq_alloc(length + 1);
  memcpy(out, path, length);
  out[length] = '\0';
  return out;
}

_Bool irq_mkdir_p(const char* path) {
  if (!path || !*path) return 1;
  /* A private, mutable copy: not an interned `String`, so it must not take a
   * length-cache entry (it is truncated below and freed at the end). */
  size_t source_len = strlen(path);
  char* copy = (char*)irq_alloc(source_len + 1);
  memcpy(copy, path, source_len + 1);
  size_t length = source_len;
  while (length > 1 && copy[length - 1] == '/') copy[--length] = '\0';
  for (char* p = copy + 1; *p; p++) {
    if (*p != '/') continue;
    *p = '\0';
    if (mkdir(copy, 0777) != 0 && errno != EEXIST) {
      free(copy);
      return 0;
    }
    *p = '/';
  }
  _Bool ok = mkdir(copy, 0777) == 0 || errno == EEXIST;
  free(copy);
  return ok;
}

static _Bool irq_copy_stream(const char* from, const char* to) {
  FILE* in = fopen(from, "rb");
  if (!in) return 0;
  FILE* out = fopen(to, "wb");
  if (!out) {
    fclose(in);
    return 0;
  }
  char buffer[65536];
  _Bool ok = 1;
  for (;;) {
    size_t got = fread(buffer, 1, sizeof(buffer), in);
    if (got > 0 && fwrite(buffer, 1, got, out) != got) {
      ok = 0;
      break;
    }
    if (got < sizeof(buffer)) {
      if (ferror(in)) ok = 0;
      break;
    }
  }
  fclose(in);
  if (fclose(out) != 0) ok = 0;
  return ok;
}

_Bool irq_copy_file(const char* from, const char* to) {
  if (!from || !to) return 0;
  char* parent = irq_dirname_of(to);
  irq_mkdir_p(parent);
  free(parent);
  return irq_copy_stream(from, to);
}

/* Remove recursively, never following a symlink.  Missing paths are success. */
_Bool irq_remove_rf(const char* path) {
  if (!path || !*path) return 1;
  struct stat st;
  if (lstat(path, &st) != 0) return errno == ENOENT;
  if (!S_ISDIR(st.st_mode)) return unlink(path) == 0 || errno == ENOENT;
  DIR* dir = opendir(path);
  if (!dir) return 0;
  _Bool ok = 1;
  struct dirent* entry;
  while ((entry = readdir(dir)) != NULL) {
    if (strcmp(entry->d_name, ".") == 0 || strcmp(entry->d_name, "..") == 0)
      continue;
    size_t need = strlen(path) + strlen(entry->d_name) + 2;
    char* child = (char*)irq_alloc(need);
    snprintf(child, need, "%s/%s", path, entry->d_name);
    if (!irq_remove_rf(child)) ok = 0;
    free(child);
  }
  closedir(dir);
  if (rmdir(path) != 0 && errno != ENOENT) ok = 0;
  return ok;
}

static int irq_name_cmp(const void* a, const void* b) {
  return strcmp(*(const char* const*)a, *(const char* const*)b);
}

void* irq_list_dir(const char* path) {
  irq_names_t* out = (irq_names_t*)irq_alloc(sizeof(irq_names_t));
  out->names = NULL;
  out->len = 0;
  out->cap = 0;
  if (!path) return out;
  DIR* dir = opendir(path);
  if (!dir) return out;
  struct dirent* entry;
  while ((entry = readdir(dir)) != NULL) {
    if (strcmp(entry->d_name, ".") == 0 || strcmp(entry->d_name, "..") == 0)
      continue;
    if (out->len == out->cap) {
      int64_t cap = out->cap ? out->cap * 2 : 16;
      char** names = (char**)irq_alloc((size_t)cap * sizeof(char*));
      if (out->names) {
        memcpy(names, out->names, (size_t)out->len * sizeof(char*));
        free(out->names);
      }
      out->names = names;
      out->cap = cap;
    }
    /* the entries are freed by `irq_list_dir_free`, so they must not take a
     * length-cache entry */
    size_t name_len = strlen(entry->d_name);
    char* name_copy = (char*)irq_alloc(name_len + 1);
    memcpy(name_copy, entry->d_name, name_len + 1);
    out->names[out->len++] = name_copy;
  }
  closedir(dir);
  if (out->len > 1) qsort(out->names, (size_t)out->len, sizeof(char*), irq_name_cmp);
  return out;
}

int64_t irq_list_dir_len(void* handle) {
  irq_names_t* names = (irq_names_t*)handle;
  return names ? names->len : 0;
}

const char* irq_list_dir_at(void* handle, int64_t index) {
  irq_names_t* names = (irq_names_t*)handle;
  if (!names || index < 0 || index >= names->len) return "";
  return names->names[index];
}

void irq_list_dir_free(void* handle) {
  irq_names_t* names = (irq_names_t*)handle;
  if (!names) return;
  for (int64_t i = 0; i < names->len; i++) free(names->names[i]);
  free(names->names);
  free(names);
}

_Bool irq_setenv(const char* name, const char* value) {
  if (!name) return 0;
  return setenv(name, value ? value : "", 1) == 0;
}

/* ------------------------------------------------------------------------- */
/* Host: bounded parallel task runner                                        */
/* ------------------------------------------------------------------------- */
/* The task body is the program's optional `irq-parallel-worker` entry: a
 * top-level `(define #:abi C [(irq_parallel_worker [ctx String] [i Int]) Int]
 * ...)` in the *entry* module lowers to the unmangled C symbol
 * `irq_parallel_worker`, exactly like `main`.  A weak declaration keeps the
 * runtime linkable for every program that does not spawn parallel tasks.  A
 * non-zero task result counts as one failure; the return value is the number
 * of failed indices.  The runner shares only the immutable `ctx` pointer, so
 * tasks must write distinct files or synchronise themselves. */

__attribute__((weak)) extern int64_t irq_parallel_worker(const char* ctx, int64_t index);

typedef int64_t (*irq_par_cb)(void* env, const char* ctx, int64_t index);

typedef struct {
  int64_t next;
  int64_t n;
  int64_t failures;
  const char* ctx;
  irq_par_cb cb;
  void* env;
  pthread_mutex_t lock;
} irq_par_state_t;

static void* irq_par_worker(void* arg) {
  irq_par_state_t* state = (irq_par_state_t*)arg;
  for (;;) {
    pthread_mutex_lock(&state->lock);
    int64_t index = state->next;
    state->next++;
    pthread_mutex_unlock(&state->lock);
    if (index >= state->n) break;
    if (state->cb(state->env, state->ctx, index) != 0) {
      pthread_mutex_lock(&state->lock);
      state->failures++;
      pthread_mutex_unlock(&state->lock);
    }
  }
  return NULL;
}

static int64_t irq_par_run(int64_t n, int64_t jobs, irq_par_cb cb, void* env,
                           const char* ctx) {
  if (n <= 0) return 0;
  if (!cb) return n;
  if (jobs <= 0) jobs = 4;
  if (jobs > n) jobs = n;
  if (jobs > 64) jobs = 64;
  irq_par_state_t state;
  state.next = 0;
  state.n = n;
  state.failures = 0;
  state.ctx = ctx;
  state.cb = cb;
  state.env = env;
  pthread_mutex_init(&state.lock, NULL);
  pthread_t* threads = (pthread_t*)irq_alloc((size_t)jobs * sizeof(pthread_t));
  int64_t started = 0;
  for (int64_t i = 0; i < jobs; i++) {
    if (pthread_create(&threads[i], NULL, irq_par_worker, &state) != 0) break;
    started++;
  }
  if (started == 0) irq_par_worker(&state);
  for (int64_t i = 0; i < started; i++) pthread_join(threads[i], NULL);
  free(threads);
  int64_t failures = state.failures;
  pthread_mutex_destroy(&state.lock);
  return failures;
}

static int64_t irq_par_weak_adapter(void* env, const char* ctx, int64_t index) {
  (void)env;
  if (!irq_parallel_worker) return 1;
  return irq_parallel_worker(ctx, index);
}

/* The link-time worker used by `std/par` (`irq-parallel-worker` in the entry
 * module, defined as `irq_parallel_worker`). */
int64_t irq_par_for(int64_t n, int64_t jobs, const char* ctx) {
  return irq_par_run(n, jobs, irq_par_weak_adapter, NULL, ctx);
}

typedef struct {
  int64_t (*fn)(const char* ctx, int64_t index);
} irq_par_fn_box_t;

static int64_t irq_par_fn_adapter(void* env, const char* ctx, int64_t index) {
  irq_par_fn_box_t* box = (irq_par_fn_box_t*)env;
  return box->fn(ctx, index);
}

/* The explicit C callback form: `fn(ctx, i)`, called by up to `jobs` threads. */
int64_t irq_par_for_fn(int64_t n, int64_t jobs,
                       int64_t (*fn)(const char* ctx, int64_t index),
                       const char* ctx) {
  if (!fn) return n;
  irq_par_fn_box_t box;
  box.fn = fn;
  return irq_par_run(n, jobs, irq_par_fn_adapter, &box, ctx);
}

/* ------------------------------------------------------------------------- */
/* Program entry                                                             */
/* ------------------------------------------------------------------------- */

/* The backend emits the generated `main` wrapper under this plain C symbol. */
extern int64_t irq_root_entry(void);

int main(int argc, char** argv) {
  irq_init(argc, argv);
  int64_t status = irq_root_entry();
  fflush(stdout);
  return (int)status;
}
