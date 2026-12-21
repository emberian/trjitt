// Each account retains its last writer and readers since that write.
// Deduplicate predecessors shared by several accounts using a tx stamp.
typedef struct {
  unsigned writer, head;
} Ticket;
typedef struct {
  unsigned tx, next;
} ReaderLink;
typedef struct {
  unsigned *level, *degree, *stamp, *head, *edges, *used;
} Levels;
static void edge(Levels d, unsigned i, unsigned predecessor) {
  if (!predecessor || d.stamp[predecessor - 1] == i + 1)
    return;
  unsigned j = predecessor - 1;
  if (d.head) {
    unsigned e = (*d.used)++;
    d.edges[2 * e] = i;
    d.edges[2 * e + 1] = d.head[j];
    d.head[j] = e + 1;
  }
  d.stamp[j] = i + 1;
  d.degree[i]++;
  if (d.level[i] <= d.level[j])
    d.level[i] = d.level[j] + 1;
}
static unsigned schedule(const Tx *in, unsigned n, unsigned accounts,
                         Levels d) {
  Ticket *t = calloc(accounts, sizeof *t);
  ReaderLink *reads = calloc(n * 41, sizeof *reads);
  CHECK(t && reads);
  unsigned nr = 0, waves = 0;
  for (unsigned i = 0; i < n; i++) {
    const Tx *x = in + i;
    CHECK(x->n <= 40);
    for (unsigned j = 0; j <= x->n; j++) {
      if (j == x->n && x->payer >= ~1u)
        break;
      unsigned h = j == x->n ? x->payer | WR : x->meta[j], k = h & (WR - 1);
      CHECK(k < accounts);
      unsigned q = 0;
      while (q < j && (x->meta[q] & (WR - 1)) != k)
        q++;
      if (q < j)
        continue;
      for (q = j + 1; q < x->n; q++)
        if ((x->meta[q] & (WR - 1)) == k)
          h |= x->meta[q];
      if (k == x->payer)
        h |= WR;
      edge(d, i, t[k].writer);
      if (h & WR) {
        for (unsigned r = t[k].head; r; r = reads[r - 1].next)
          edge(d, i, reads[r - 1].tx);
        t[k] = (Ticket){i + 1, 0};
      } else {
        reads[nr] = (ReaderLink){i + 1, t[k].head};
        t[k].head = ++nr;
      }
    }
    if (waves <= d.level[i])
      waves = d.level[i] + 1;
  }
  free(t);
  free(reads);
  return waves;
}

// One last-writer edge per access plus at most one release per reader.
static unsigned queue_words(unsigned n) { return 10 + n * (7 + 2 * 82); }
static unsigned make_queue(unsigned *q, unsigned first, const Tx *raw,
                           unsigned n, unsigned count, Levels d) {
  memset(q, 0, 4 * queue_words(n));
  q[0] = first;
  q[1] = n;
  unsigned used = 0;
  d.head = q + 10 + 6 * n;
  d.edges = d.head + n;
  d.used = &used;
  unsigned waves = schedule(raw, n, count, d);
  CHECK(used <= 82 * n);
  memcpy(q + 10 + 5 * n, d.degree, n * 4);
  for (unsigned i = 0; i < n; i++) {
    // The hot cache tag groups calls with similar control flow.
    unsigned group = raw[i].program == 1
                         ? 1 + (raw[i].meta[1] % WORLD == ACCOUNTS + 2)
                     : raw[i].program == 0 ? 0
                                           : 3;
    q[10 + 4 * n + i] = group;
    if (!d.degree[i])
      q[10 + group * n + q[6 + group]++] = i;
  }
  return waves;
}

// Also exercise duplicate privileges and two simultaneous readers; the
// ordinary W1 pairs alone cannot distinguish a WAR edge from a WAW edge.
static void check_dag(void) {
  Tx t[] = {{.payer = ~0u, .n = 2, .meta = {WR | 0, WR | 1}},
            {.payer = ~0u, .n = 2, .meta = {0, 1}},
            {.payer = ~0u, .n = 1, .meta = {0}},
            {.payer = ~0u, .n = 3, .meta = {0, WR | 0, WR | 1}},
            {.payer = 2, .n = 1, .meta = {1}},
            {.payer = 2, .n = 0}};
  unsigned level[6] = {0}, degree[6] = {0}, stamp[6] = {0};
  Levels d = {.level = level, .degree = degree, .stamp = stamp};
  CHECK(schedule(t, 6, 3, d) == 5);
  CHECK(!memcmp(degree, (unsigned[]){0, 1, 1, 3, 1, 1}, sizeof degree));
  CHECK(!memcmp(level, (unsigned[]){0, 1, 1, 2, 3, 4}, sizeof level));
}
