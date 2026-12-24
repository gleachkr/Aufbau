#pragma once
/* Clang lowers these to calls of the functions in libc.c. */
typedef struct { void *state[8]; } jmp_buf[1];
int setjmp(jmp_buf env) __attribute__((returns_twice));
void longjmp(jmp_buf env, int value) __attribute__((noreturn));
