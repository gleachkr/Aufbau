#pragma once
#include <stddef.h>
#define BUFSIZ 512
#define EOF (-1)
typedef struct FILE FILE;
extern FILE *stdin, *stdout, *stderr;
int fclose(FILE *f);
int feof(FILE *f);
int ferror(FILE *f);
int fflush(FILE *f);
FILE *fopen(const char *path, const char *mode);
int fprintf(FILE *f, const char *format, ...);
size_t fread(void *to, size_t size, size_t count, FILE *f);
FILE *freopen(const char *path, const char *mode, FILE *f);
size_t fwrite(const void *from, size_t size, size_t count, FILE *f);
int getc(FILE *f);
int snprintf(char *to, size_t len, const char *format, ...);
int ungetc(int c, FILE *f);
