#pragma once
#include <stddef.h>
#define EXIT_FAILURE 1
#define EXIT_SUCCESS 0
_Noreturn void abort(void);
int abs(int x);
void free(void *p);
void *realloc(void *p, size_t len);
double strtod(const char *text, char **end);
