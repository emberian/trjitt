/* The capture writer stores a snapshot once and only adds newly seen
   accounts on subsequent slots. Keep a single live accdb fork. */
static struct {
  int enabled;
  ulong slot, cap, sigs;
  fd_hash_t hash;
  fd_lthash_value_t lt;
  fd_accdb_fork_id_t fork;
  fd_exec_test_blockhash_queue_entry_t hashes[512];
  uint count;
  fd_pubkey_t stakes[2048];
  uint stake_count;
} chain;
static void before_slot(fd_exec_test_block_bank_t *b) {
  chain.enabled = getenv("SOLCAP_CHAIN") != NULL;
  if (!chain.enabled)
    return;
  if (!chain.slot) {
    chain.count = b->blockhash_queue_count;
    FD_TEST(chain.count && chain.count <= 512);
    memcpy(chain.hashes, b->blockhash_queue,
           chain.count * sizeof(*chain.hashes));
  } else {
    FD_TEST(b->parent_slot == chain.slot);
    b->capitalization = chain.cap;
    b->parent_signature_count = chain.sigs;
    memcpy(b->parent_bank_hash, &chain.hash, 32);
    memcpy(b->parent_lt_hash, &chain.lt, 2048);
    b->blockhash_queue = chain.hashes;
    b->blockhash_queue_count = chain.count;
  }
}
static void after_slot(fd_bank_t *b) {
  if (!chain.enabled)
    return;
  chain.slot = b->f.slot;
  chain.cap = b->f.capitalization;
  chain.sigs = b->f.signature_count;
  chain.hash = b->f.bank_hash;
  chain.lt = b->f.lthash;
  chain.fork = b->accdb_fork_id;
  memmove(chain.hashes, chain.hashes + 1,
          (chain.count - 1) * sizeof(*chain.hashes));
  fd_exec_test_blockhash_queue_entry_t *h = chain.hashes + chain.count - 1;
  memcpy(h->blockhash, &b->f.poh, 32);
  h->lamports_per_signature = b->f.rbh_lamports_per_sig;
}

// Serialized footer marker and T-2 validator keys from the same capture.
// Only the validator verifies the certificates and computes the bank hash.
#include "flamenco/alpenglow/fd_block_marker_serde.h"
static fd_block_marker_t marker;
static ushort version;
static uint validators;
static uchar records[FD_VOTOR_VAT_MAX][121];

static void read_marker(void) {
  FILE *f = fopen(getenv("SOLCAP_FOOTER"), "rb");
  ushort n;
  uchar raw[FD_BLOCK_MARKER_SER_MAX];
  FD_TEST(f && fread(&version, 2, 1, f) == 1 && fread(&n, 2, 1, f) == 1);
  FD_TEST(fread(&validators, 4, 1, f) == 1 && validators <= FD_VOTOR_VAT_MAX);
  FD_TEST(n <= sizeof(raw) && fread(raw, 1, n, f) == n);
  FD_TEST(!fd_block_marker_de(&marker, raw, n) &&
          marker.kind == FD_BLOCK_MARKER_KIND_FOOTER);
  FD_TEST(fread(records, 121, validators, f) == validators && fgetc(f) == EOF);
  fclose(f);
}
static uchar const *vote_key(uint i, fd_pubkey_t const *key) {
  FD_TEST(i < validators && !memcmp(records[i], key, 32));
  return records[i] + 72;
}
