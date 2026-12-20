#include <fcntl.h>
#include <io.h>
#include <cstdio>
static int binary_input = _setmode(_fileno(stdin), _O_BINARY);
static int binary_output = _setmode(_fileno(stdout), _O_BINARY);
