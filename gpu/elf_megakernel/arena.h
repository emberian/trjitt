// The oracle retains its own fixture representation. Only this packed form
// crosses the device boundary. Offsets count words from the bank base.
typedef struct {
  uint8_t key[32], owner[32];
  uint64_t lamports;
  uint32_t len, executable, off, capacity, reserved[2];
} AcctMeta;
_Static_assert(sizeof(AcctMeta) == 96, "device account layout");
static size_t pack_world(uint32_t *dst, const Stored *a, size_t n) {
  size_t off = n * sizeof(AcctMeta) / 4;
  for (size_t i = 0; i < n; i++) {
    if (dst) {
      AcctMeta h = {0};
      memcpy(&h, a + i, 80);
      h.off = off;
      h.capacity = h.len;
      memcpy(dst + 24 * i, &h, sizeof h);
      memcpy(dst + off, a[i].data, a[i].len);
    }
    off += (a[i].len + 3) / 4;
  }
  return off * 4;
}
static void unpack_world(Stored *dst, const uint32_t *src, size_t n,
                         size_t bytes) {
  for (size_t i = 0; i < n; i++) {
    AcctMeta h;
    memcpy(&h, src + 24 * i, sizeof h);
    CHECK(h.len <= sizeof dst[i].data);
    span(4ull * h.off, h.len, bytes);
    memcpy(dst + i, &h, 80);
    memcpy(dst[i].data, src + h.off, h.len);
  }
}
