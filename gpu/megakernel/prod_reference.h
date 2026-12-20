// Shared record layout and sequential oracle. Requires CHECK and write64.
enum { ROUTER, TOKEN, DERIVE, PDA, GROUPS = 120, MAX_N = 4096 };
#define NEW 0x80000000u
typedef struct {
  uint32_t prog, src, dst, amount;
  union {
    uint32_t fail, second;
  };
  uint32_t begin, edges, tickets, seed, initial;
  union {
    uint32_t order, pool;
  };
  uint32_t oracle;
  union {
    uint32_t depth, rounds;
  };
  uint32_t kind, src2, dst2;
} Wire;
typedef struct {
  uint32_t data[64];
} Account;
// Independent SHA and Edwards decompression predicate via OpenSSL.
// Single-threaded. Prepare the field constants once per process.
static BN_CTX *ctx;
static BIGNUM *pda_prime, *pda_d;
static void init_curve(void) {
  ctx = BN_CTX_new();
  CHECK(ctx);
  BN_CTX_start(ctx);
  BIGNUM *p = pda_prime = BN_CTX_get(ctx), *d = pda_d = BN_CTX_get(ctx);
  CHECK(d && BN_set_bit(p, 255) && BN_sub_word(p, 19) &&
        BN_set_word(d, 121666) && BN_mod_inverse(d, d, p, ctx) &&
        BN_mul_word(d, 121665));
}
static void close_curve(void) {
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
}
static void find_pda(uint8_t *msg, size_t len, unsigned bump, uint32_t *out) {
  uint8_t hash[32];
  BN_CTX_start(ctx);
  BIGNUM *p = pda_prime, *d = pda_d, *y = BN_CTX_get(ctx), *u = BN_CTX_get(ctx),
         *v = BN_CTX_get(ctx);
  CHECK(v);
  for (int b = 255; b > 0; b--) {
    msg[bump] = b;
    CHECK(SHA256(msg, len, hash));
    hash[31] &= 127;
    CHECK(BN_lebin2bn(hash, 32, y) && BN_mod_sqr(y, y, p, ctx) &&
          BN_mod_sub(u, y, BN_value_one(), p, ctx) &&
          BN_mod_mul(v, y, d, p, ctx) &&
          BN_mod_sub(v, BN_value_one(), v, p, ctx) &&
          BN_mod_mul(u, u, v, p, ctx));
    int k = BN_kronecker(u, p, ctx);
    CHECK(k >= -1);
    if (k == -1) {
      CHECK(SHA256(msg, len, (unsigned char *)out));
      out[8] = b;
      break;
    }
    CHECK(b > 1);
  }
  BN_CTX_end(ctx);
}
static uint64_t balance(Account *a) {
  uint64_t x;
  memcpy(&x, a->data + 16, 8);
  return x;
}

enum {
  N = 1000,
  SLOTS = 20,
  PAIRS = 64,
  USERS = 2 * PAIRS,
  POOLS = 3 * USERS,
  PAYERS = POOLS + PAIRS,
  ACCOUNTS = PAYERS + USERS,
  ROUNDS = 94
};
enum Workload { DEPLOY, W1, ROLLBACK, W2 };
enum Kind { CLASSIC, PLAIN, FEE, TWO, SWAP, COLD };
#define INITIAL 10000000000ull
#define RESERVE 1000000000000ull
typedef struct {
  Wire tx[N];
  uint32_t extra[N]; // high word of hop 2 or swap direction
} Inputs;
typedef struct {
  uint32_t status[N], delta[37 * N];
} Receipts;
typedef struct {
  Account a[ACCOUNTS];
} State;

// Reconstruct SVMPROD1 public keys from the validator fixture seed.
#include <openssl/evp.h>
static uint8_t keys[ACCOUNTS][32], mints[3][32];
static const uint8_t router_id[32] = {
    6,   90, 251, 143, 154, 33, 24, 16, 210, 114, 117, 211, 56,  175,
    159, 7,  42,  169, 141, 59, 36, 34, 236, 226, 132, 126, 183, 128};
static void fixture_key(uint8_t *key, uint8_t tag, uint32_t i) {
  const char prefix[] = "trjitt-validator-prod-bench-v1";
  uint8_t data[sizeof prefix + 4], seed[32];
  memcpy(data, prefix, sizeof prefix - 1);
  data[sizeof prefix - 1] = tag;
  memcpy(data + sizeof prefix, &i, 4);
  CHECK(SHA256(data, sizeof data, seed));
  EVP_PKEY *p = EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, NULL, seed, 32);
  size_t n = 32;
  CHECK(p && EVP_PKEY_get_raw_public_key(p, key, &n) == 1 && n == 32);
  EVP_PKEY_free(p);
}
static void fixture_keys(void) {
  for (unsigned i = 0; i < USERS; i++) {
    fixture_key(keys[PAYERS + i], 0x81, i);
    for (unsigned m = 0; m < 3; m++)
      fixture_key(keys[m * USERS + i], 0x83 + m, i);
  }
  for (unsigned m = 0; m < 3; m++)
    fixture_key(mints[m], 0x82, m);
  for (unsigned p = 0; p < PAIRS; p++)
    fixture_key(keys[POOLS + p], 0x86, p);
}

// Match the validator's pair-major hash of every non-shared account.
// Include both payers, three token accounts each and the AMM pool.
static void producer_hash(State *s, uint8_t digest[32]) {
  static const uint8_t owners[][32] = {
      {0},
      {6,  221, 246, 225, 215, 101, 161, 147, 217, 203, 225,
       70, 206, 235, 121, 172, 28,  180, 133, 237, 95,  91,
       55, 145, 58,  140, 245, 133, 126, 255, 0,   169},
      {6,   221, 246, 225, 238, 117, 143, 222, 24,  66,  93,
       188, 228, 108, 205, 218, 182, 26,  252, 77,  131, 185,
       13,  39,  254, 189, 249, 40,  216, 161, 139, 252}};
  const unsigned lengths[] = {0, 165, 170, 182, 128};
  const uint64_t rent[] = {0, 1488440, 1513840, 1574800, 10000000};
  EVP_MD_CTX *h = EVP_MD_CTX_new();
  CHECK(h && EVP_DigestInit_ex(h, EVP_sha256(), NULL));
  for (unsigned p = 0; p < PAIRS; p++)
    for (unsigned j = 0; j < 9; j++) {
      unsigned k = j == 8 ? 4 : j % 4, user = 2 * p + j / 4;
      unsigned i = k == 4   ? POOLS + p
                   : k == 0 ? PAYERS + user
                            : (k - 1) * USERS + user;
      const uint8_t *owner = k == 4 ? router_id : owners[k == 3 ? 2 : k];
      uint64_t lamports = k ? rent[k] : balance(s->a + i);
      CHECK(EVP_DigestUpdate(h, keys[i], 32) &&
            EVP_DigestUpdate(h, owner, 32) &&
            EVP_DigestUpdate(h, &lamports, 8) &&
            EVP_DigestUpdate(h, s->a + i, lengths[k]));
    }
  CHECK(EVP_DigestFinal_ex(h, digest, NULL));
  EVP_MD_CTX_free(h);
}
static void pda_message(uint8_t msg[95], unsigned pair) {
  memcpy(msg, "amm_vault", 9);
  memcpy(msg + 9, keys[POOLS + pair], 32);
  msg[41] = 0;
  memcpy(msg + 42, router_id, 32);
  memcpy(msg + 74, "ProgramDerivedAddress", 21);
}

static void initial_state(State *state) {
  memset(state, 0, sizeof *state);
  for (unsigned i = 0; i < POOLS; i++) {
    uint8_t *a = (uint8_t *)&state->a[i];
    memcpy(a, mints[i / USERS], 32);
    memcpy(a + 32, keys[PAYERS + i % USERS], 32);
    write64(a + 64, INITIAL);
    a[108] = 1;
    if (i >= USERS) {
      a[165] = 2; // Account
      a[166] = 7; // ImmutableOwner
    }
    if (i >= 2 * USERS) {
      a[170] = 2; // TransferFeeAmount
      a[172] = 8;
    }
  }
  for (unsigned i = PAYERS; i < ACCOUNTS; i++)
    write64(state->a[i].data + 16, 100000000000ull);
  for (unsigned i = POOLS; i < PAYERS; i++) {
    uint32_t *p = state->a[i].data;
    write64(p, RESERVE);
    write64(p + 2, RESERVE);
    write64(p + 4, 30);
  }
}

static unsigned lookup(unsigned seed) { return 1 + (seed * 73u) % 999; }
static void make_inputs(Inputs *b, enum Workload work, unsigned slot,
                        unsigned entries) {
  for (unsigned i = 0; i < N; i++) {
    unsigned g = slot * N + i, pair = g % PAIRS, k = g % 20;
    unsigned kind = work == DEPLOY ? COLD
                    : work == W2   ? SWAP
                    : k < 7        ? CLASSIC
                    : k < 11       ? PLAIN
                    : k < 14       ? FEE
                                   : TWO;
    unsigned base = 2 * pair, fee = base + 2 * USERS;
    unsigned src = kind == PLAIN                 ? base + USERS
                   : kind == FEE || kind == SWAP ? fee
                                                 : base;
    Wire t = {.prog = kind >= TWO ? ROUTER : TOKEN,
              .kind = kind,
              .src = src,
              .dst = src + 1,
              .amount = 1000 + 137 * g % 50000,
              .second = 2500 + 97 * g % 40000,
              .src2 = fee,
              .dst2 = fee + 1,
              .pool = POOLS + pair,
              .seed = work == DEPLOY ? i * (entries - 1) / (N - 1) : pair,
              .oracle = UINT32_MAX,
              .rounds = ROUNDS - (g % 4 == 0)};
    b->extra[i] = work == W2 ? (g / PAIRS) % 2 : 0;
    if (work == ROLLBACK && kind == TWO) {
      // A cross-pair read races classic transfers in both directions.
      t.oracle = (base + 2) % USERS;
      if (i % 20 == 19)
        b->extra[i] = 3; // > 10^10, after a successful first hop
    }
    b->tx[i] = t;
  }
}
static uint64_t read_amount(const void *p) {
  uint64_t v;
  memcpy(&v, p, 8);
  return v;
}
static uint64_t withheld(Account *a) { return read_amount((uint8_t *)a + 174); }
static int transfer(Account *a, Account *b, uint64_t amount, int charge) {
  if (balance(a) < amount)
    return 0;
  uint64_t fee = charge ? (amount * 100 + 9999) / 10000 : 0;
  if (fee > 5000)
    fee = 5000;
  write64(a->data + 16, balance(a) - amount);
  write64(b->data + 16, balance(b) + amount - fee);
  if (charge)
    write64((uint8_t *)b + 174, withheld(b) + fee);
  return 1;
}

// Mirrors the router's virtual ticks, using true 128-bit products.
static uint64_t quote(Account *pool, Wire t, unsigned dir) {
  uint64_t p[8];
  memcpy(p, pool, sizeof p);
  uint8_t msg[95];
  pda_message(msg, t.seed);
  find_pda(msg, sizeof msg, 41, pool->data + 16);
  unsigned bump = pool->data[24];
  uint64_t x = p[0], y = p[1], rolling = t.amount, total = 0;
  for (unsigned r = 0; r < t.rounds; r++) {
    uint64_t fee = p[2] + (((x ^ y ^ r) + bump) & 31);
    uint64_t dx = rolling * (10000 - fee);
    uint64_t dy = (__uint128_t)y * dx / ((x * 10000 + dx) | 1);
    if ((r & 1) == dir) {
      x += rolling / 4 + 17;
      y -= (dy < y ? dy : y) / 4;
    } else {
      y += rolling / 4 + 19;
      x -= (dy < x ? dy : x) / 4;
    }
    uint64_t spot = (y << 20) / ((x >> 12) | 1) + dy;
    p[4] += spot;
    p[5] += p[4] < spot;
    total = (total + dy) ^ (spot & 255);
    rolling = (rolling + dy) % 32768 + 1024;
  }
  p[7] = 1000 + total % 25000;
  CHECK(dir <= 1);
  p[1 - dir] += t.amount;
  CHECK(p[dir] >= 2 * p[7]);
  p[dir] -= p[7];
  p[3] += t.amount;
  p[6]++;
  memcpy(pool, p, sizeof p);
  return p[7];
}

static void reference_block(State *state, const Inputs *b, Receipts *out) {
  Account *a = state->a;
  for (unsigned i = 0; i < N; i++) {
    Wire t = b->tx[i];
    unsigned swap = t.kind == SWAP;
    uint32_t *d = out->delta + i * (swap ? 37 : 12);
    Account *payer = a + PAYERS + t.src % USERS;
    CHECK(balance(payer) >= 5000);
    write64(payer->data + 16, balance(payer) - 5000);
    write64(d + (swap ? 35 : 10), balance(payer));
    uint64_t amount = t.amount;
    Account x = a[t.src], y = a[t.dst], pool;
    if (t.kind == COLD)
      amount += lookup(t.seed);
    if (t.oracle != UINT32_MAX && !balance(a + t.oracle)) {
      out->status[i] = 10;
      continue;
    }
    if (swap) {
      pool = a[t.pool];
      amount = quote(&pool, t, b->extra[i]);
    }
    out->status[i] = 2;
    if (!transfer(&x, &y, amount, t.kind == FEE || swap))
      continue;
    if (t.kind == TWO) {
      uint64_t second = t.second + ((uint64_t)b->extra[i] << 32);
      if (!transfer(a + t.src2, a + t.dst2, second, 1))
        continue;
      write64(d + 4, balance(&x));
      write64(d + 6, balance(&y));
    }
    a[t.src] = x;
    a[t.dst] = y;
    if (swap) {
      a[t.pool] = pool;
      memcpy(d + 10, &pool, 100);
    }
    Account *from = a + (t.kind == TWO ? t.src2 : t.src);
    write64(d, balance(from));
    write64(d + 2, balance(from + 1));
    write64(d + 8, withheld(from + 1));
    out->status[i] = 1;
  }
}

static uint64_t verify_supply(State *state, unsigned transactions) {
  uint64_t lamports = 0;
  for (unsigned i = PAYERS; i < ACCOUNTS; i++)
    lamports += balance(state->a + i);
  CHECK(lamports + 5000ull * transactions == 100000000000ull * USERS);
  uint64_t fees = 0;
  for (unsigned mint = 0; mint < 3; mint++) {
    uint64_t sum = 0;
    for (unsigned i = 0; i < USERS; i++) {
      Account *a = &state->a[mint * USERS + i];
      CHECK(balance(a) <= USERS * INITIAL && withheld(a) <= USERS * INITIAL);
      sum += balance(a) + withheld(a);
      fees += withheld(a);
    }
    CHECK(sum == USERS * INITIAL);
  }
  return fees;
}

// Golden hashes from the independent Agave TransactionBatchProcessor
// producer fixture. Only all-success, full-length streams have a golden.
static void verify_root(State *s, enum Workload work, unsigned count) {
  uint8_t digest[32];
  char hex[65];
  producer_hash(s, digest);
  for (unsigned i = 0; i < 32; i++)
    snprintf(hex + 2 * i, 3, "%02x", digest[i]);
  printf("withheld=%lu SVMPROD1_SHA256=%s\n", verify_supply(s, count * N), hex);
  if (count == SLOTS && work == W1)
    CHECK(!strcmp(
        hex,
        "90fce4e9384ced77a413f0a4d3994a5a438910269c3639466ccf78bc235f555f"));
  if (count == SLOTS && work == W2)
    CHECK(!strcmp(
        hex,
        "c0744ae486257ec06f0cbe6e3abf42091d43d9b971564a01420052ba2a2f2097"));
}
