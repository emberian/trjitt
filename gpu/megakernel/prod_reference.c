// Standalone oracle. Build with cc -O3 -std=c11 prod_reference.c -lcrypto
#include <openssl/bn.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CHECK(expr)                                                            \
  do {                                                                         \
    if (!(expr)) {                                                             \
      fprintf(stderr, "failed: %s\n", #expr);                                  \
      exit(1);                                                                 \
    }                                                                          \
  } while (0)
static void write64(void *p, uint64_t v) { memcpy(p, &v, 8); }
#include "prod_reference.h"

int main(void) {
  init_curve();
  fixture_keys();
  for (enum Workload w = W1; w <= W2; w++) {
    State s;
    initial_state(&s);
    for (unsigned k = 0; k < SLOTS; k++) {
      Inputs b;
      Receipts r = {0};
      make_inputs(&b, w, k, 0);
      reference_block(&s, &b, &r);
      for (unsigned i = 0; i < N; i++)
        CHECK(r.status[i] == (w == ROLLBACK && i % 20 == 19 ? 2u : 1u));
      verify_supply(&s, (k + 1) * N);
    }
    verify_root(&s, w, SLOTS);
  }
  close_curve();
  return 0;
}
