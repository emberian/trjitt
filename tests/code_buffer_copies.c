/* SPDX-License-Identifier: Apache-2.0 */
/* LD_PRELOAD for tests/run_code_buffer_copies.sh. Counts appends to a byte array of more than 4 KiB that somebody else still holds: each one copies
 * the array. An emitter that keeps the code buffer alive across an append is correct, passes every proof and byte comparison, and copies the
 * program's whole code once per use. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
typedef lean_obj_res (*push_fn)(lean_obj_arg, uint8_t);
static long copies, seen;
static size_t bytes;
lean_obj_res lean_byte_array_push(lean_obj_arg a, uint8_t v) {
    static push_fn next;
    if (!next) {
        void *lib = dlopen("libleanshared.so", RTLD_NOW | RTLD_NOLOAD);
        next = lib ? (push_fn)dlsym(lib, "lean_byte_array_push") : NULL;
        if (!next) { fputs("no lean_byte_array_push\n", stderr); _exit(9); }
    }
    ++seen;
    size_t n = lean_sarray_size(a);
    if (n > 4096 && !lean_is_exclusive(a)) { ++copies; bytes += n; }
    return next(a, v);
}
__attribute__((destructor)) static void report(void) {
    const char *out = getenv("TRJITT_COPIES_OUT");
    FILE *f = out ? fopen(out, "w") : NULL;
    if (f) { fprintf(f, "%ld %ld %zu\n", copies, seen, bytes); fclose(f); }
}
