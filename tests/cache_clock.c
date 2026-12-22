/* cc -std=c11 -O2 -Iinclude tests/cache_clock.c -o cache_clock && ./cache_clock */
#include "trjitt_cache_internal.h"
#include <assert.h>

struct CabiCodeObj { unsigned id; };
static CabiCache cache;
static struct CabiCodeObj objects[3 * CABI_CACHE_SLOTS];

static uint8_t bytes[3 * CABI_CACHE_SLOTS][8];

static CabiCacheEntry item(unsigned i) {
    objects[i].id = i;
    memcpy(bytes[i], &i, sizeof i);
    return (CabiCacheEntry){.h1 = i, .h2 = 5, .content = bytes[i], .len = 8, .obj = objects + i};
}

/* Two programs of one length whose 128-bit hashes are equal, as an attacker would build them. */
static void colliding_contents(void) {
    static const uint8_t victim[8] = "victim!", attacker[8] = "attack!", other[8] = "another";
    cache = (CabiCache){0};
    CabiCacheEntry a = {.h1 = 77, .h2 = 9, .content = victim, .len = 8, .mode = 1, .obj = objects};
    CabiCacheEntry b = a;
    assert(!cabi_cache_insert(&cache, a));
    assert(!cabi_cache_find(&cache, 77, 9, attacker, 8, 1, 0, 0, 0));
    b.content = attacker;
    b.obj = objects + 1;
    assert(!cabi_cache_insert(&cache, b));
    assert(cabi_cache_find(&cache, 77, 9, victim, 8, 1, 0, 0, 0)->obj == objects);
    assert(cabi_cache_find(&cache, 77, 9, attacker, 8, 1, 0, 0, 0)->obj == objects + 1);
    assert(!cabi_cache_find(&cache, 77, 9, other, 8, 1, 0, 0, 0));
    assert(!cabi_cache_find(&cache, 77, 9, victim, 8, 2, 0, 0, 0));
}

int main(void) {
    for (unsigned i = 0; i < CABI_CACHE_MAX_LOAD; ++i)
        assert(!cabi_cache_insert(&cache, item(i)));
    assert(cabi_cache_insert(&cache, item(CABI_CACHE_SLOTS)) == objects);
    assert(cabi_cache_find(&cache, 1, 5, bytes[1], 8, 0, 0, 0, 0)->obj == objects + 1);
    assert(!cabi_cache_find(&cache, 1, 5, bytes[1], 8, 0, 1, 1, 0));
    assert(!cabi_cache_find(&cache, 1, 5, bytes[1], 8, 0, 1, 0, 1));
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
                                        CABI_CACHE_SLOTS - 500, old->id, bytes[old->id],
                                        8, 0, 0, 0, 0));
        if (i % 128 == 0 || i + 1 == 3 * CABI_CACHE_SLOTS) {
            unsigned live = 0;
            for (unsigned j = 0; j < CABI_CACHE_SLOTS; ++j) {
                CabiCacheEntry *p = cache.entries + j;
                if (!p->obj) continue;
                assert(cabi_cache_find(&cache, p->h1, p->h2, p->content, 8, 0, 0, 0, 0) == p);
                ++live;
            }
            assert(live == cache.count);
        }
    }
    colliding_contents();
}
