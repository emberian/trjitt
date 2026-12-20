/* cc -std=c11 -O2 -Iinclude tests/cache_clock.c -o cache_clock && ./cache_clock */
#include "trjitt_cache_internal.h"
#include <assert.h>

struct CabiCodeObj { unsigned id; };
static CabiCache cache;
static struct CabiCodeObj objects[3 * CABI_CACHE_SLOTS];

static CabiCacheEntry item(unsigned i) {
    objects[i].id = i;
    return (CabiCacheEntry){.h1 = i, .h2 = 5, .len = 8, .obj = objects + i};
}

int main(void) {
    for (unsigned i = 0; i < CABI_CACHE_MAX_LOAD; ++i)
        assert(!cabi_cache_insert(&cache, item(i)));
    assert(cabi_cache_insert(&cache, item(CABI_CACHE_SLOTS)) == objects);
    assert(cabi_cache_find(&cache, 1, 5, 8, 0, 0, 0)->obj == objects + 1);
    assert(!cabi_cache_find(&cache, 1, 5, 8, 1, 1, 0));
    assert(!cabi_cache_find(&cache, 1, 5, 8, 1, 0, 1));
    assert(cabi_cache_insert(&cache, item(CABI_CACHE_SLOTS + 1)) == objects + 2);
    assert(cache.count == CABI_CACHE_MAX_LOAD);

    /* Interleave displaced and home entries in a wrapping cluster. */
    cache = (CabiCache){0};
    for (unsigned i = 0; i < 3 * CABI_CACHE_SLOTS; ++i) {
        CabiCacheEntry e = item(i);
        e.h1 = (i * 17 % 997) + CABI_CACHE_SLOTS - 500;
        e.h2 = i;
        struct CabiCodeObj *old = cabi_cache_insert(&cache, e);
        assert((old != NULL) == (i >= CABI_CACHE_MAX_LOAD));
        if (old) assert(!cabi_cache_find(&cache, old->id * 17 % 997 +
                                        CABI_CACHE_SLOTS - 500, old->id, 8, 0, 0, 0));
        if (i % 128 == 0 || i + 1 == 3 * CABI_CACHE_SLOTS) {
            unsigned live = 0;
            for (unsigned j = 0; j < CABI_CACHE_SLOTS; ++j) {
                CabiCacheEntry *p = cache.entries + j;
                if (!p->obj) continue;
                assert(cabi_cache_find(&cache, p->h1, p->h2, 8, 0, 0, 0) == p);
                ++live;
            }
            assert(live == cache.count);
        }
    }
}
