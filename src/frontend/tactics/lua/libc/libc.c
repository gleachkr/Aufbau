/* The part of a C library that Lua needs in a freestanding wasm module and
 * that has to be C. The rest is libc.zig. */
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>

/* setjmp and longjmp, over wasm exceptions. Clang (-wasm-enable-sjlj) turns
 * a call of setjmp into __wasm_setjmp, and asks at each catch, through
 * __wasm_setjmp_test, whether the jump is to a setjmp of this very call:
 * `frame` is an address in its stack frame. */

/* The tag clang's catch clauses name. */
__asm__(".globl __c_longjmp\n.hidden __c_longjmp\n.tagtype __c_longjmp i32\n__c_longjmp:\n");
#define LONGJMP_TAG 1

struct jump {
    void *env;
    int value;
};

struct jump_target {
    void *frame;
    uint32_t label;
    struct jump jump;
};

void __wasm_setjmp(void *env, uint32_t label, void *frame) {
    struct jump_target *target = env;
    target->frame = frame;
    target->label = label;
}

uint32_t __wasm_setjmp_test(void *env, void *frame) {
    struct jump_target *target = env;
    return target->frame == frame ? target->label : 0;
}

void __wasm_longjmp(void *env, int value) {
    struct jump_target *target = env;
    target->jump.env = env;
    target->jump.value = value ? value : 1;
    __builtin_wasm_throw(LONGJMP_TAG, &target->jump);
}

/* The formats Lua's core uses: "%.14g", "%lld" and "%p". */
int aufbau_format_float(char *to, size_t len, double value);
int aufbau_format_int(char *to, size_t len, long long value);
int aufbau_format_pointer(char *to, size_t len, size_t value);

int snprintf(char *to, size_t len, const char *format, ...) {
    va_list args;
    int written;
    va_start(args, format);
    switch (format[1]) {
    case '.': written = aufbau_format_float(to, len, va_arg(args, double)); break;
    case 'l': written = aufbau_format_int(to, len, va_arg(args, long long)); break;
    case 'p': written = aufbau_format_pointer(to, len, (size_t)va_arg(args, void *)); break;
    default: __builtin_trap();
    }
    va_end(args);
    return written;
}

/* There are no files. Lua's library mentions these in functions abc does not
 * offer to scripts. */
FILE *stdin, *stdout, *stderr;
int fclose(FILE *f) { return 0; }
int feof(FILE *f) { return 1; }
int ferror(FILE *f) { return 1; }
int fflush(FILE *f) { return 0; }
FILE *fopen(const char *path, const char *mode) { return 0; }
int fprintf(FILE *f, const char *format, ...) { return 0; }
size_t fread(void *to, size_t size, size_t count, FILE *f) { return 0; }
FILE *freopen(const char *path, const char *mode, FILE *f) { return 0; }
size_t fwrite(const void *from, size_t size, size_t count, FILE *f) { return 0; }
int getc(FILE *f) { return EOF; }
int ungetc(int c, FILE *f) { return EOF; }
