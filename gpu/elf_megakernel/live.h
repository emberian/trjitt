// A quote is an independent simulation from an identical immutable snapshot.
// No inputs from the recorded syscall stream enter this path.
static void pubkey_name(const uint8_t *key, char *out) {
  static const char alphabet[] =
      "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  BIGNUM *k = BN_bin2bn(key, 32, NULL);
  CHECK(k);
  char tmp[48];
  int i = 0;
  while (!BN_is_zero(k))
    tmp[i++] = alphabet[BN_div_word(k, 58)];
  for (int j = 0; j < 32 && !key[j]; j++)
    tmp[i++] = '1';
  while (i)
    *out++ = tmp[--i];
  *out = 0;
  BN_free(k);
}
static int compare_accounts(const uint32_t *bank, unsigned start,
                            unsigned count, Bytes row, int log) {
  for (unsigned j = 0; j < count; j++) {
    AcctMeta h;
    memcpy(&h, bank + 24 * (start + j), 96);
    Bytes desc = take_bytes(&row, 48);
    size_t len = read_amount(desc.p + 40);
    Bytes val = take_bytes(&row, len);
    if (memcmp(h.owner, desc.p, 32) || h.lamports != read_amount(desc.p + 32) ||
        h.len != len || memcmp(bank + h.off, val.p, len)) {
      size_t k = 0;
      while (k < len && k < h.len && ((uint8_t *)(bank + h.off))[k] == val.p[k])
        k++;
      if (log)
        fprintf(stderr,
                "account=%u len=%u/%zu data offset=%zu balance=%lu/%lu\n", j,
                h.len, len, k, h.lamports, read_amount(desc.p + 32));
      return 1;
    }
  }
  CHECK(!row.n);
  return 0;
}
static void live_run(Buffer cache, VkPipeline pipe, const char *file,
                     unsigned n) {
  const char *dir = getenv("RECORDS"), *quotes = getenv("QUOTES");
  CHECK(dir && (quotes || n == 1));
  size_t size;
  uint8_t *input = read_file(file, &size);
  Bytes b = {input, size};
  uint32_t hdr[5];
  memcpy(hdr, take_bytes(&b, 20).p, 20);
  unsigned programs = hdr[0], count = hdr[1], state = hdr[2], budget = hdr[3];
  CHECK(programs && programs < 254 && count <= 40 && state >= count * 96 &&
        !(state & 3));
  memcpy(cache.map + 4096, take_bytes(&b, 144).p, 144);
  Decode *tmp = calloc(1, sizeof *tmp);
  CHECK(tmp);
  unsigned offset = 32768;
  for (unsigned i = 0; i < programs; i++) {
    Bytes key = take_bytes(&b, 32);
    char name[48], path[1024];
    pubkey_name(key.p, name);
    CHECK(snprintf(path, sizeof path, "%s/elf/%s.so", dir, name) <
          (int)sizeof path);
    size_t sz;
    uint8_t *elf = read_file(path, &sz);
    offset = upload_program(cache, i, offset, tmp, elf, sz, key.p);
    free(elf);
  }
  free(tmp);
  options = (options & ~255u) | programs;
  Bytes orig = take_bytes(&b, state);
  Tx base;
  unsigned stages = b.n / sizeof(Tx);
  CHECK(stages && stages <= 64 && (stages == 1 || n == 1));
  const uint8_t *packets = b.p;
  memcpy(&base, take_bytes(&b, sizeof base).p, sizeof base);
  CHECK(b.n == (stages - 1) * sizeof(Tx) && base.n <= 40 &&
        base.len <= 4 * (62 - base.n) && base.heap >= 32768 &&
        base.heap <= 262144 && !(base.heap % 1024));
  char post[1024];
  CHECK(strlen(file) < sizeof post - 6 && strlen(file) > 4);
  strcpy(post, file);
  strcpy(post + strlen(post) - 4, ".post");
  size_t row = 0;
  uint8_t *expected;
  if (hdr[4] == 0) {
    CHECK(quotes);
    for (unsigned j = 0; j < count; j++) {
      AcctMeta h;
      memcpy(&h, orig.p + 96 * j, 96);
      row += 48 + h.len;
    }
    expected = malloc(row);
    CHECK(expected);
  } else
    expected = read_file(post, &row);
  FILE *ref = quotes ? fopen(quotes, "rb") : NULL;
  if (quotes)
    CHECK(ref && base.len == 49);
  rounds = getenv("SERVICE_ROUNDS") ? atoi(getenv("SERVICE_ROUNDS"))
           : ref                    ? (hdr[4] ? 10 : 24)
                                    : 64;
  CHECK(rounds <= 1024);
  // Identical immutable pools are physically shared by independent quotes.
  // Each writable row gets a disjoint slice. In quote mode the lengths are
  // fixed by this swap ABI; transaction mode preserves the growth reserve.
  int writable[40] = {0};
  for (unsigned j = 0; j < base.n; j++) {
    unsigned k = base.meta[j] & (WR - 1);
    CHECK(k < count);
    if (base.meta[j] & WR)
      writable[k] = 1;
  }
  AcctMeta layout_rows[40];
  memcpy(layout_rows, orig.p, count * 96);
  unsigned common = 0, stride = count * 24;
  for (unsigned j = 0; j < count; j++) {
    AcctMeta *h = layout_rows + j;
    CHECK(h->len <= h->capacity && !(h->capacity & 3));
    span(4ull * h->off, h->capacity, state);
    if (ref)
      h->capacity = (h->len + 3u) & ~3u;
    if (!ref || writable[j])
      stride += h->capacity / 4;
    else
      common += h->capacity / 4;
  }
  unsigned frame = ref ? QUOTE_FRAME : FULL_FRAME;
  unsigned tile = n < 8192 ? n : 8192;
  while (tile > 32 &&
         128 + 2ull * tile * frame * 4 > props.limits.maxStorageBufferRange)
    tile /= 2;
  unsigned slots = (tile + 31) & ~31u;
  size_t bytes = 4ull * (common + tile * (stride + TX_WORDS * stages));
  Buffer bank = alloc_buffer(bytes, usage, mapped);
  Buffer readback = alloc_buffer(bytes, usage,
                                 VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                     VK_MEMORY_PROPERTY_HOST_COHERENT_BIT |
                                     VK_MEMORY_PROPERTY_HOST_CACHED_BIT);
  Buffer work = alloc_buffer(128 + 2ull * slots * frame * 4, usage, mapped);
  bind(0, cache);
  bind(1, bank);
  bind(2, work);
  uint64_t total = 0;
  unsigned errors = 0, calls = 0;
  double ms = 0, gpu_ms = 0;
  uint32_t *pack = calloc(1, bytes);
  CHECK(pack);
  for (unsigned lo = 0; lo < n; lo += tile) {
    unsigned batch = n - lo < tile ? n - lo : tile;
    double start = now();
    unsigned arena = batch * count * 24, first = batch * stride + common;
    for (unsigned i = 0; i < batch; i++) {
      AcctMeta *accounts = (AcctMeta *)(pack + i * count * 24);
      memcpy(accounts, layout_rows, count * 96);
      for (unsigned j = 0; j < count; j++) {
        if (ref && !writable[j] && i) {
          accounts[j].off = pack[24 * j + 20];
          continue;
        }
        memcpy(pack + arena, orig.p + 4 * accounts[j].off, accounts[j].len);
        accounts[j].off = arena;
        arena += accounts[j].capacity / 4;
      }
      for (unsigned stage = 0; stage < stages; stage++) {
        Tx tx;
        memcpy(&tx, packets + stage * sizeof tx, sizeof tx);
        CHECK(tx.n <= 40 && tx.len <= 4 * (62 - tx.n) && tx.heap >= 32768 &&
              tx.heap <= 262144 && !(tx.heap % 1024));
        CHECK(tx.program < programs || tx.program == 253 || tx.program == 254);
        for (unsigned k = 0; k < tx.n; k++)
          CHECK((tx.meta[k] & (WR - 1)) < count);
        if (stage)
          tx.payer = ~1u;
        for (unsigned j = 0; j < tx.n; j++)
          tx.meta[j] += i * count;
        if (ref)
          write64(tx.data + 8, read_amount(tx.data + 8) + lo + i);
        memcpy(pack + first + TX_WORDS * (stage * batch + i), &tx, sizeof tx);
      }
    }
    CHECK(arena == first);
    memcpy(bank.map, pack, first * 4 + batch * stages * sizeof(Tx));
    begin();
    vkCmdResetQueryPool(cmd, queries, 0, 2);
    stamp(0);
    for (unsigned stage = 0; stage < stages; stage++)
      dispatch(work, pipe, first + TX_WORDS * stage * batch, batch, budget);
    stamp(1);
    copy(bank, readback);
    VK(vkEndCommandBuffer(cmd));
    submit();
    ms += now() - start;
    uint64_t t[2];
    VK(vkGetQueryPoolResults(device, queries, 0, 2, 16, t, 8,
                             VK_QUERY_RESULT_64_BIT |
                                 VK_QUERY_RESULT_WAIT_BIT));
    gpu_ms += ((t[1] - t[0]) & stampMask) * props.limits.timestampPeriod * 1e-6;
    for (unsigned i = 0; i < batch; i++) {
      Tx tx;
      memcpy(&tx,
             readback.map + first + batch * TX_WORDS * (stages - 1) +
                 TX_WORDS * i,
             sizeof tx);
      uint64_t cu = hdr[4];
      if (ref) {
        CHECK(fread(&cu, 8, 1, ref) == 1 && fread(expected, row, 1, ref) == 1);
      }
      int diff = tx.status
                     ? 0
                     : compare_accounts(readback.map, i * count, count,
                                        (Bytes){expected, row}, errors < 3);
      if (tx.status || tx.cu != cu || diff) {
        if (errors++ < 3)
          fprintf(stderr,
                  "quote=%u code=%u result=%u calls=%u prog=%u cu=%u/%lu\n",
                  lo + i, tx.status, tx.result, tx.trace & 65535,
                  tx.trace >> 16, tx.cu, cu);
      }
      total += tx.cu;
      for (unsigned stage = 0; stage < stages; stage++) {
        unsigned t = first + batch * TX_WORDS * stage + TX_WORDS * i;
        calls += readback.map[t + 7] & 65535;
        if (errors && i == 0)
          fprintf(stderr, "stage=%u status=%u cu=%u calls=%u\n", stage,
                  readback.map[t + 4], readback.map[t + 5],
                  readback.map[t + 7] & 65535);
      }
    }
    if (errors)
      break;
  }
  printf("live n=%u calls=%u cu=%lu errors=%u gpu_ms=%.3f wall_ms=%.3f "
         "swaps/s=%.1f gcu/s=%.6f vram=%.2f\n",
         n, calls, total, errors, gpu_ms, ms, n * 1000. / ms,
         total / (ms * 1e6), (cache.size + bank.size + work.size) / 1048576.);
  CHECK(!errors);
  if (ref) {
    CHECK(fgetc(ref) == EOF && !ferror(ref));
    fclose(ref);
  }
  free(pack);
  free(expected);
  free(input);
  release(work);
  release(readback);
  release(bank);
}
