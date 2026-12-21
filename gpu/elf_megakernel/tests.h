// Run the same small Rust program under all four compiler architectures.
static void test_cpi(Buffer cache, VkPipeline pipe) {
  typedef struct {
    Stored a[3];
    Tx tx;
  } Case;
  Buffer bank = alloc_buffer(sizeof(Case), usage, mapped);
  Buffer scratch = alloc_buffer(128 + 32 * SMALL_FRAME * 4, usage,
                                VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
  bind(0, cache);
  bind(1, bank);
  bind(2, scratch);
  Decode *tmp = calloc(1, sizeof *tmp);
  CHECK(tmp);
  uint8_t msg[59] = "probe", digest[32];
  memcpy(msg + 6, keys[POOLS], 32);
  memcpy(msg + 38, "ProgramDerivedAddress", 21);
  uint32_t pda[9];
  init_curve();
  find_pda(msg, sizeof msg, 5, pda);
  close_curve();
  CHECK(SHA256(msg, 5, digest));
  for (unsigned v = 0; v < 4; v++) {
    char path[80];
    snprintf(path, sizeof path, "build/v%u/depth_probe.so", v);
    size_t n;
    uint8_t *elf = read_file(path, &n);
    CHECK(((Elf64_Ehdr *)elf)->e_flags == v);
    upload_program(cache, 0, 1024, tmp, elf, n, keys[POOLS]);
    free(elf);
    const struct {
      unsigned height, trace, depth, mode, code, count, budget;
    } cases[] = {
        {5, 64, 5, 0, 0, 5, 200000},     {5, 64, 6, 0, 9, 5, 200000},
        {9, 64, 9, 0, 0, 9, 200000},     {9, 64, 10, 0, 9, 9, 200000},
        {16, 256, 16, 0, 0, 16, 200000}, {16, 8, 9, 0, 9, 8, 200000},
        {9, 64, 2, 1, 9, 1, 200000}, // missing signer
        {9, 64, 2, 2, 9, 1, 200000}, // writable escalation
        {9, 64, 1, 3, 8, 1, 200000}, // unbalanced lamports
        {9, 64, 1, 4, 8, 1, 200000}, // read-only store
        {9, 64, 1, 5, 0, 1, 200000}, // hash known-answer tests
        {9, 64, 1, 6, 0, 1, 200000}, // grow into zeroed storage
        {9, 64, 1, 7, 8, 1, 200000}, // reject oversized growth, discard write
        {9, 64, 1, 8, 0, 1, 200000}, // both directions and misaligned tails
        {9, 64, 2, 0, 1, 1, 2}       // budget expires inside a block
    };
    for (unsigned i = 0; i < sizeof cases / sizeof cases[0]; i++) {
      Case c = {0};
      memcpy(c.a[0].key, keys[POOLS], 32);
      c.a[0].executable = 1;
      memcpy(c.a[1].key, pda, 32);
      memcpy(c.a[1].owner, keys[POOLS], 32);
      c.a[1].len = 40;
      c.a[2].lamports = 50000;
      c.tx.heap = 32768;
      c.tx.n = 2;
      c.tx.len = 2;
      c.tx.payer = 2;
      c.tx.meta[1] = 1 | ((cases[i].mode == 2 || cases[i].mode == 4) ? 0 : WR);
      c.tx.data[0] = cases[i].depth;
      c.tx.data[1] = cases[i].mode;
      options = 1 | (cases[i].height << 8) | (cases[i].trace << 16);
      size_t bytes = pack_world(bank.map, c.a, 3);
      if (cases[i].mode == 6 || cases[i].mode == 7) {
        bank.map[META_WORDS + 21] = 48;
        memset((uint8_t *)bank.map + bytes, 0, 8);
        bytes += 8;
      }
      memcpy((uint8_t *)bank.map + bytes, &c.tx, sizeof(Tx));
      rounds = 2 * cases[i].height + 2;
      begin();
      dispatch(scratch, pipe, bytes / 4, 1, cases[i].budget);
      VK(vkEndCommandBuffer(cmd));
      submit();
      Case got = {0};
      unpack_world(got.a, bank.map, 3, bytes);
      memcpy(&got.tx, (uint8_t *)bank.map + bytes, sizeof(Tx));
      c.a[2].lamports -= 5000;
      if (cases[i].mode == 6) {
        c.a[1].len = 48;
        c.a[1].data[47] = 77;
      }
      if (!cases[i].code && cases[i].mode == 0) {
        c.a[1].data[0] = cases[i].depth;
        c.a[1].data[1] = digest[0];
        memcpy(c.a[1].data + 2, digest, 32);
      }
      if (got.tx.status != cases[i].code || got.tx.trace != cases[i].count ||
          (got.tx.status == 1 && got.tx.cu != cases[i].budget) ||
          memcmp(c.a, got.a, sizeof c.a)) {
        fprintf(stderr,
                "v%u case=%u status=%u calls=%u r0=%u cu=%u height=%u\n", v, i,
                got.tx.status, got.tx.trace, got.tx.result, got.tx.cu,
                got.a[1].data[0]);
        exit(3);
      }
    }
    printf("v%u recursive signed CPI / depth 5,9,16 / trace / privilege / "
           "rollback / budget / hashes / realloc / memory PASS\n",
           v);
  }
  free(tmp);
  release(scratch);
  release(bank);
}
