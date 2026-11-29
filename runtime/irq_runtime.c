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

static char* irq_strdup(const char* text) {
  size_t length = strlen(text);
  char* copy = (char*)irq_alloc(length + 1);
  memcpy(copy, text, length + 1);
  return copy;
}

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
  return out;
}

_Bool irq_str_eq(const char* a, const char* b) {
  if (a == b) return 1;
  if (!a || !b) return 0;
  return strcmp(a, b) == 0;
}

int64_t irq_str_len(const char* text) { return text ? (int64_t)strlen(text) : 0; }

int64_t irq_str_at(const char* text, int64_t index) {
  if (!text || index < 0) return 0;
  size_t length = strlen(text);
  if ((size_t)index >= length) return 0;
  return (int64_t)(unsigned char)text[index];
}

const char* irq_str_sub(const char* text, int64_t start, int64_t length) {
  if (!text) return irq_strdup("");
  size_t size = strlen(text);
  if (start < 0) start = 0;
  if ((size_t)start > size) start = (int64_t)size;
  if (length < 0) length = 0;
  if ((size_t)(start + length) > size) length = (int64_t)size - start;
  char* out = (char*)irq_alloc((size_t)length + 1);
  memcpy(out, text + start, (size_t)length);
  out[length] = '\0';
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
