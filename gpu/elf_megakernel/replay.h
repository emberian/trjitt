// SVMRUN04. Keep postimages on the host, separate from GPU-visible inputs.
enum { BATCH = 128, MAXREG = 1024, SPACE = 256 << 20 };
typedef struct {
  const uint8_t *p;
  size_t n;
} Bytes;
static Bytes take_bytes(Bytes *b, size_t n) {
  CHECK(n <= b->n);
  Bytes v = {b->p, n};
  b->p += n;
  b->n -= n;
  return v;
}
static uint64_t next64(Bytes *b) { return read_amount(take_bytes(b, 8).p); }
static Bytes blob(Bytes *b) {
  size_t n = next64(b);
  return take_bytes(b, n);
}
typedef struct {
  char key[64];
  uint8_t *elf;
  size_t size;
  Program info;
} Image;
typedef struct {
  char name[96];
  unsigned p, h, n, events;
  uint32_t result[5], shape[MAXREG][2];
  Bytes output[MAXREG];
  uint8_t *file;
} Capture;
static unsigned reserve_words(unsigned *used, size_t bytes) {
  CHECK(bytes <= SPACE && *used <= (SPACE - bytes) / 4);
  unsigned v = *used;
  *used += (bytes + 3) / 4;
  return v;
}
static void parse_run(Capture *c, Image *img, uint32_t *a, unsigned *used) {
  size_t size;
  c->file = read_file(c->name, &size);
  Bytes b = {c->file, size};
  CHECK(!memcmp(take_bytes(&b, 8).p, "SVMRUN04", 8));
  unsigned index = next64(&b);
  take_bytes(&b, 24);
  unsigned tx = next64(&b);
  char path[96];
  snprintf(path, sizeof path, "tx%u/run-%u.bin", tx, index);
  CHECK(!strcmp(path, c->name));
  CHECK(next64(&b) == img->info.version && next64(&b) == img->info.entry);
  take_bytes(&b, 16);
  CHECK(next64(&b) == img->info.count && next64(&b) == 1);
  Bytes elf = blob(&b);
  CHECK(elf.n == img->size && !memcmp(elf.p, img->elf, elf.n));
  CHECK(next64(&b) == 16);
  Bytes regs = take_bytes(&b, 128);
  unsigned cu = next64(&b), heap = next64(&b), stack = next64(&b);
  c->n = 2 + next64(&b);
  CHECK(c->n >= 3 && c->n <= MAXREG);
  c->h = reserve_words(used, 128 + 16 * c->n);
  uint32_t *h = a + c->h, *d = h + 32;
  h[0] = c->p;
  h[1] = cu;
  h[2] = c->n;
  memcpy(h + 10, regs.p, 88);
  unsigned cap[MAXREG];
  for (unsigned i = 0; i < c->n; i++) {
    unsigned off = 0, len = i ? heap : stack, w = 1;
    Bytes input = {0};
    if (i >= 2) {
      off = next64(&b);
      len = next64(&b);
      w = next64(&b);
      next64(&b);
      input = blob(&b);
      CHECK(input.n <= len);
    }
    cap[i] = len;
    unsigned base = reserve_words(used, len);
    memset(a + base, 0, len);
    if (input.n)
      memcpy(a + base, input.p, input.n);
    d[i * 4] = off;
    d[i * 4 + 1] = c->shape[i][0] = i < 2 ? len : input.n;
    d[i * 4 + 2] = c->shape[i][1] = w;
    d[i * 4 + 3] = base * 4;
  }
  h[3] = *used;
  c->events = next64(&b);
  for (unsigned j = 0; j < c->events; j++) {
    unsigned e = reserve_words(used, 72);
    a[e] = next64(&b);
    next64(&b);
    memcpy(a + e + 6, take_bytes(&b, 40).p, 40);
    a[e + 1] = next64(&b);
    a[e + 2] = next64(&b);
    write64((uint8_t *)(a + e + 4), next64(&b));
    a[e + 3] = next64(&b);
    next64(&b);
    unsigned edits = a[e + 17] = next64(&b);
    Bytes changes = b;
    for (unsigned k = 0; k < edits; k++) {
      next64(&b);
      blob(&b);
    }
    CHECK(next64(&b) == c->n - 2);
    a[e + 16] = 0;
    for (unsigned i = 2; i < c->n; i++) {
      uint64_t v = next64(&b);
      unsigned n = v & INT64_MAX, w = v >> 63;
      CHECK(n <= cap[i]);
      if (n != c->shape[i][0] || w != c->shape[i][1]) {
        unsigned u = reserve_words(used, 12);
        a[u] = i;
        a[u + 1] = c->shape[i][0] = n;
        a[u + 2] = c->shape[i][1] = w;
        a[e + 16]++;
      }
    }
    for (unsigned k = 0; k < edits; k++) {
      uint64_t addr = next64(&changes);
      Bytes v = blob(&changes);
      unsigned i = (addr >> 32) - 2;
      CHECK(i <= 2);
      if (i == 2)
        while (i + 1 < c->n && d[4 * i + 4] <= (unsigned)addr)
          i++;
      unsigned off = (unsigned)addr - d[4 * i];
      span(off, v.n, c->shape[i][0]);
      unsigned u = reserve_words(used, 8 + v.n);
      a[u] = d[4 * i + 3] + off;
      a[u + 1] = v.n;
      memcpy(a + u + 2, v.p, v.n);
    }
  }
  h[4] = *used;
  c->result[0] = next64(&b);
  next64(&b);
  write64((uint8_t *)(c->result + 2), next64(&b));
  c->result[1] = next64(&b);
  c->result[4] = *used;
  for (unsigned j = next64(&b); j; j--) {
    unsigned i = 2 + next64(&b);
    CHECK(i < c->n && !c->output[i].p);
    c->output[i] = blob(&b);
  }
  c->output[0] = blob(&b);
  c->output[1] = blob(&b);
  CHECK(!b.n);
  for (unsigned i = 0; i < c->n; i++)
    CHECK(!!c->output[i].p == c->shape[i][1] &&
          (!c->output[i].p || c->output[i].n == c->shape[i][0]));
}
static int check_run(const Capture *c, const uint32_t *a, int verbose) {
  const uint32_t *h = a + c->h;
  if (memcmp(h + 5, c->result, 20)) {
    if (verbose)
      fprintf(stderr,
              "%s pc=%u status=%u/%u left=%u/%u r0=%u/%u event words left=%d\n",
              c->name, h[10], h[5], c->result[0], h[6], c->result[1], h[7],
              c->result[2], (int)(h[4] - h[9]));
    return 1;
  }
  for (unsigned i = 0; i < c->n; i++) {
    const uint32_t *d = h + 32 + i * 4;
    Bytes v = c->output[i];
    const uint8_t *got = (const uint8_t *)a + d[3];
    if (memcmp(d + 1, c->shape[i], 8) || (v.n && memcmp(got, v.p, v.n))) {
      size_t k = 0;
      while (k < v.n && got[k] == v.p[k])
        k++;
      if (verbose)
        fprintf(stderr, "%s mismatch region=%u byte=%zu of %zu\n", c->name, i,
                k, v.n);
      return 1;
    }
  }
  return 0;
}
// Exercise the comparator against intentionally bad host expectations once.
// The actual golden record and the GPU output stay untouched.
static void negative_controls(const Capture *good, const uint32_t *gpu_words) {
  Capture bad = *good;
  CHECK(!check_run(&bad, gpu_words, 0));
  for (unsigned i = 0; i < 5; i++) {
    bad.result[i] ^= 1;
    CHECK(check_run(&bad, gpu_words, 0));
    bad.result[i] ^= 1;
  }
  for (unsigned i = 0; i < 3; i++) {
    if (!bad.output[i].n)
      continue;
    uint8_t *v = malloc(bad.output[i].n);
    CHECK(v);
    memcpy(v, bad.output[i].p, bad.output[i].n);
    v[bad.output[i].n - 1] ^= 1;
    bad.output[i].p = v;
    CHECK(check_run(&bad, gpu_words, 0));
    bad.output[i] = good->output[i];
    free(v);
  }
  printf("negative controls passed\n");
}
static void replay(Buffer cache, VkPipeline pipe, const char *dir) {
  CHECK(!chdir(dir));
  FILE *f = fopen("order.txt", "r");
  CHECK(f);
  Image images[255] = {0};
  unsigned count = 0, offset = 256 * sizeof(Program), total = 0, errors = 0,
           events = 0, meteora = 0;
  double gpu_ms = 0;
  Decode *tmp = calloc(1, sizeof *tmp);
  Capture *runs = calloc(BATCH, sizeof *runs);
  uint32_t *a = malloc(SPACE);
  CHECK(tmp && runs && a);
  Buffer bank = alloc_buffer(SPACE, usage, mapped);
  Buffer readback = alloc_buffer(SPACE, usage,
                                 VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                     VK_MEMORY_PROPERTY_HOST_CACHED_BIT |
                                     VK_MEMORY_PROPERTY_HOST_COHERENT_BIT);
  Buffer work =
      alloc_buffer(BATCH * 704 * 4, usage, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
  bind(0, cache);
  bind(1, bank);
  bind(2, work);
  for (;;) {
    unsigned used = BATCH, n = 0;
    while (n < BATCH && used < SPACE / 8) {
      Capture *c = &runs[n];
      memset(c, 0, sizeof *c);
      char key[64];
      if (fscanf(f, "%63s %95s", key, c->name) != 2)
        break;
      unsigned p = 0;
      while (p < count && strcmp(images[p].key, key))
        p++;
      CHECK(p < 255);
      Image *m = &images[p];
      if (p == count) {
        char path[96];
        snprintf(path, sizeof path, "elf/%s.so", key);
        strcpy(m->key, key);
        m->elf = read_file(path, &m->size);
        const char *digits =
            "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
        BIGNUM *value = BN_new();
        CHECK(value);
        BN_zero(value);
        for (char *s = key; *s; s++) {
          const char *z = strchr(digits, *s);
          CHECK(z);
          CHECK(BN_mul_word(value, 58) && BN_add_word(value, z - digits));
        }
        uint8_t pubkey[32];
        CHECK(BN_bn2binpad(value, pubkey, 32) == 32);
        BN_free(value);
        offset = upload_program(cache, count++, offset, tmp, m->elf, m->size,
                                pubkey);
        memcpy(&m->info, cache.map + 16 * p, sizeof(Program));
      }
      c->p = p;
      parse_run(c, m, a, &used);
      a[n++] = c->h;
      events += c->events;
      meteora += !strncmp(key, "dammHkt7jm", 10);
    }
    if (!n)
      break;
    memcpy(bank.map, a, used * 4);
    begin();
    vkCmdResetQueryPool(cmd, queries, 0, 2);
    stamp(0);
    dispatch(work, pipe, 0, n, 0);
    stamp(1);
    Buffer out = readback;
    out.size = 4 * used;
    copy(bank, out);
    VK(vkEndCommandBuffer(cmd));
    submit();
    uint64_t t[2];
    VK(vkGetQueryPoolResults(device, queries, 0, 2, 16, t, 8,
                             VK_QUERY_RESULT_64_BIT |
                                 VK_QUERY_RESULT_WAIT_BIT));
    gpu_ms += ((t[1] - t[0]) & stampMask) * props.limits.timestampPeriod * 1e-6;
    if (!total)
      negative_controls(runs, out.map);
    for (unsigned i = 0; i < n; i++) {
      errors += check_run(&runs[i], out.map, errors < 12);
      free(runs[i].file);
    }
    total += n;
  }
  printf("replay programs=%u cache_bytes=%u runs=%u meteora=%u events=%u "
         "mismatches=%u gpu_ms=%.3f\n",
         count, offset, total, meteora, events, errors, gpu_ms);
  CHECK(!ferror(f) && feof(f) && total && !errors);
  fclose(f);
  free(tmp);
  free(a);
  free(runs);
  for (unsigned i = 0; i < count; i++)
    free(images[i].elf);
  release(work);
  release(readback);
  release(bank);
}
