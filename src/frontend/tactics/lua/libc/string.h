#pragma once
#include <stddef.h>
void *memchr(const void *s, int c, size_t len);
int memcmp(const void *a, const void *b, size_t len);
void *memcpy(void *to, const void *from, size_t len);
char *strchr(const char *s, int c);
int strcmp(const char *a, const char *b);
int strcoll(const char *a, const char *b);
char *strcpy(char *to, const char *from);
char *strerror(int number);
size_t strlen(const char *s);
int strncmp(const char *a, const char *b, size_t len);
char *strpbrk(const char *s, const char *set);
size_t strspn(const char *s, const char *set);
char *strstr(const char *s, const char *part);
