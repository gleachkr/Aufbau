#pragma once
#define HUGE_VAL __builtin_huge_val()
double floor(double x);
double fmod(double x, double y);
double frexp(double x, int *exponent);
double ldexp(double x, int exponent);
double pow(double x, double y);
