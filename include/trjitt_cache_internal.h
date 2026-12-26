#ifndef TRJITT_CACHE_INTERNAL_H
#define TRJITT_CACHE_INTERNAL_H

#include <stdint.h>
#include <stddef.h>
#include <string.h>

#define CABI_CACHE_SLOTS 2048U
#define CABI_CACHE_MASK (CABI_CACHE_SLOTS - 1U)
#define CABI_CACHE_MAX_LOAD (CABI_CACHE_SLOTS * 3U / 4U)

typedef struct {
    uint64_t h1, h2, len;
    const uint8_t *content;  /* `len` bytes the object was compiled from; `obj` owns them */
    uint64_t entry_pc, rodata_vaddr;
    struct CabiCodeObj *obj; /* NULL terminates a probe chain */
    uint32_t sbpf_ver;
    uint32_t mode;
    uint8_t accessed;
} CabiCacheEntry;

typedef struct {
    CabiCacheEntry entries[CABI_CACHE_SLOTS];
    uint32_t count, hand;
} CabiCache;

/* Caller holds the read or write lock. The hashes only locate candidates: an entry is returned
 * when its bytes, length and mode are the ones asked for. ELF metadata comes from the image,
 * whereas raw code needs the entry PC and version as additional keys. */
static inline const CabiCacheEntry *cabi_cache_find(
    CabiCache *cache, uint64_t h1, uint64_t h2, const uint8_t *content, uint64_t len,
    uint32_t mode, int raw, uint64_t entry_pc, uint32_t sbpf_ver
) {
    uint32_t i = (uint32_t)h1 & CABI_CACHE_MASK;
    for (;; i = (i + 1) & CABI_CACHE_MASK) {
        CabiCacheEntry *e = &cache->entries[i];
        if (!e->obj) return NULL;
        if (e->h1 == h1 && e->h2 == h2 && e->len == len && e->mode == mode &&
            (!raw || (e->entry_pc == entry_pc && e->sbpf_ver == sbpf_ver)) &&
            memcmp(e->content, content, (size_t)len) == 0) {
            /* Readers can race only with other readers on this byte, and all of them store 1.
             * A hit on an entry that is already marked stores nothing: the store would take the
             * entry's cache line away from every other core that looks the same program up. */
            if (!__atomic_load_n(&e->accessed, __ATOMIC_RELAXED))
                __atomic_store_n(&e->accessed, 1, __ATOMIC_RELAXED);
            return e;
        }
    }
}

/* Exclusive writer. A full revolution clears every reference bit, so the
 * second pass must find a victim. Shift only entries whose probe path
 * crosses the hole, comparing circular distances even across index zero. */
static inline struct CabiCodeObj *cabi_cache_evict(CabiCache *cache) {
    uint32_t hole;
    for (;;) {
        hole = cache->hand;
        cache->hand = (hole + 1) & CABI_CACHE_MASK;
        CabiCacheEntry *e = &cache->entries[hole];
        if (!e->obj) continue;
        if (!e->accessed) break;
        e->accessed = 0;
    }
    struct CabiCodeObj *victim = cache->entries[hole].obj;
    for (uint32_t i = (hole + 1) & CABI_CACHE_MASK; cache->entries[i].obj;
         i = (i + 1) & CABI_CACHE_MASK) {
        uint32_t home = (uint32_t)cache->entries[i].h1 & CABI_CACHE_MASK;
        if (((hole - home) & CABI_CACHE_MASK) < ((i - home) & CABI_CACHE_MASK)) {
            cache->entries[hole] = cache->entries[i];
            hole = i;
        }
    }
    cache->entries[hole].obj = NULL;
    cache->count--;
    return victim;
}

/* Insert after a miss under the write lock. Takes one retained reference
 * and transfers the displaced reference to the caller for deferred release. */
static inline struct CabiCodeObj *cabi_cache_insert(CabiCache *cache, CabiCacheEntry entry) {
    struct CabiCodeObj *victim = NULL;
    if (cache->count >= CABI_CACHE_MAX_LOAD) victim = cabi_cache_evict(cache);
    uint32_t i = (uint32_t)entry.h1 & CABI_CACHE_MASK;
    while (cache->entries[i].obj) i = (i + 1) & CABI_CACHE_MASK;
    entry.accessed = 1;
    cache->entries[i] = entry;
    cache->count++;
    return victim;
}

#endif
