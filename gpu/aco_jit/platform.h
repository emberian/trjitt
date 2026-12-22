#ifndef ACO_PLATFORM_H
#define ACO_PLATFORM_H
/* What the quote library and its benchmark need from the OS besides C17. POSIX as it is; on Windows
   (clang with the MSVC runtime) the same names over Win32. */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef _WIN32

#include <dlfcn.h>
#include <elf.h>
#include <pthread.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

static inline void *plat_open_library(const char *posix_name, const char *windows_name) {
  (void)windows_name;
  return dlopen(posix_name, RTLD_NOW | RTLD_LOCAL);
}
static inline void *plat_symbol(void *lib, const char *name) { return dlsym(lib, name); }
static inline const char *plat_temp_dir(void) { return access("/dev/shm", W_OK) == 0 ? "/dev/shm" : "/tmp"; }
#define PLAT_SHELL_OPEN  ""
#define PLAT_SHELL_CLOSE ""
#define PLAT_NULL_DEVICE "/dev/null"
static inline FILE *plat_popen_write(const char *cmd) { return popen(cmd, "w"); }
static inline int plat_pclose(FILE *f) { return pclose(f); }

/* The whole of a file, read-only; NULL on failure */
static inline const void *plat_map_file(const char *path, size_t *len) {
  FILE *f = fopen(path, "rb");
  if (!f) return NULL;
  void *p = MAP_FAILED;
  if (fseeko(f, 0, SEEK_END) == 0 && ftello(f) > 0) {
    *len = (size_t)ftello(f);
    p = mmap(NULL, *len, PROT_READ, MAP_PRIVATE, fileno(f), 0);
  }
  fclose(f);
  return p == MAP_FAILED ? NULL : p;
}
static inline void plat_unmap(const void *p, size_t len) { munmap((void *)(uintptr_t)p, len); }

#else

#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <io.h>
#include <process.h>
#include <time.h>

#define getpid _getpid
#define unlink _unlink

static inline void *plat_open_library(const char *posix_name, const char *windows_name) {
  (void)posix_name;
  return (void *)LoadLibraryA(windows_name);
}
static inline void *plat_symbol(void *lib, const char *name) { return (void *)GetProcAddress((HMODULE)lib, name); }
static inline const char *plat_temp_dir(void) {
  const char *t = getenv("TEMP");
  return t && *t ? t : ".";
}
/* cmd.exe drops the first and the last quote of a line that starts with one */
#define PLAT_SHELL_OPEN  "\""
#define PLAT_SHELL_CLOSE "\""
#define PLAT_NULL_DEVICE "NUL"
static inline FILE *plat_popen_write(const char *cmd) { return _popen(cmd, "wb"); }
static inline int plat_pclose(FILE *f) { return _pclose(f); }

static inline const void *plat_map_file(const char *path, size_t *len) {
  HANDLE f = CreateFileA(path, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, 0, NULL), m = NULL;
  LARGE_INTEGER n = {.QuadPart = 0};
  const void *p = NULL;
  if (f == INVALID_HANDLE_VALUE) return NULL;
  if (GetFileSizeEx(f, &n) && n.QuadPart > 0) m = CreateFileMappingA(f, NULL, PAGE_READONLY, 0, 0, NULL);
  if (m) { p = MapViewOfFile(m, FILE_MAP_READ, 0, 0, 0); CloseHandle(m); }
  CloseHandle(f);
  *len = (size_t)n.QuadPart;
  return p;
}
static inline void plat_unmap(const void *p, size_t len) { (void)len; UnmapViewOfFile(p); }

#define rename(from, to) (MoveFileExA((from), (to), MOVEFILE_REPLACE_EXISTING) ? 0 : -1)

#define CLOCK_MONOTONIC 1
static inline int clock_gettime(int clock, struct timespec *t) {
  LARGE_INTEGER f, c;
  (void)clock;
  QueryPerformanceFrequency(&f);
  QueryPerformanceCounter(&c);
  t->tv_sec = (time_t)(c.QuadPart / f.QuadPart);
  t->tv_nsec = (long)(c.QuadPart % f.QuadPart * 1000000000LL / f.QuadPart);
  return 0;
}

typedef HANDLE  pthread_t;
typedef SRWLOCK pthread_mutex_t;
#define PTHREAD_MUTEX_INITIALIZER SRWLOCK_INIT
#define pthread_mutex_lock(m)   AcquireSRWLockExclusive(m)
#define pthread_mutex_unlock(m) ReleaseSRWLockExclusive(m)
typedef struct { void *(*fn)(void *); void *arg; } plat_thread_t;
static unsigned __stdcall plat_thread_main(void *v) {
  plat_thread_t t = *(plat_thread_t *)v;
  free(v);
  t.fn(t.arg);
  return 0;
}
static inline int pthread_create(pthread_t *out, const void *attr, void *(*fn)(void *), void *arg) {
  (void)attr;
  plat_thread_t *t = (plat_thread_t *)malloc(sizeof(*t));
  if (!t) return -1;
  *t = (plat_thread_t){fn, arg};
  *out = (HANDLE)_beginthreadex(NULL, 0, plat_thread_main, t, 0, NULL);
  if (*out) return 0;
  free(t);
  return -1;
}
static inline int pthread_join(pthread_t t, void **ret) {
  (void)ret;
  WaitForSingleObject(t, INFINITE);
  CloseHandle(t);
  return 0;
}

/* The part of <elf.h> the loader reads */
#define EI_CLASS 4
#define EI_DATA 5
#define EI_NIDENT 16
#define ELFMAG "\177ELF"
#define SELFMAG 4
#define ELFCLASS64 2
#define ELFDATA2LSB 1
#define ET_DYN 3
#define PT_LOAD 1
#define PF_X 1
#define SHN_UNDEF 0
#define SHT_PROGBITS 1
#define SHT_STRTAB 3
#define SHT_NOBITS 8
#define SHF_ALLOC 2
#define SHF_EXECINSTR 4
#define ELF64_R_SYM(i) ((i) >> 32)
#define ELF64_R_TYPE(i) ((i) & 0xffffffffu)
typedef struct {
  unsigned char e_ident[EI_NIDENT];
  uint16_t e_type, e_machine;
  uint32_t e_version;
  uint64_t e_entry, e_phoff, e_shoff;
  uint32_t e_flags;
  uint16_t e_ehsize, e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx;
} Elf64_Ehdr;
typedef struct { uint32_t p_type, p_flags; uint64_t p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align; } Elf64_Phdr;
typedef struct {
  uint32_t sh_name, sh_type;
  uint64_t sh_flags, sh_addr, sh_offset, sh_size;
  uint32_t sh_link, sh_info;
  uint64_t sh_addralign, sh_entsize;
} Elf64_Shdr;
typedef struct { uint32_t st_name; unsigned char st_info, st_other; uint16_t st_shndx; uint64_t st_value, st_size; } Elf64_Sym;
typedef struct { uint64_t r_offset, r_info; } Elf64_Rel;

#endif
#endif
