// SPDX-License-Identifier: Apache-2.0
#ifndef TRJITT_TEST_MULTI3_REGS_H
#define TRJITT_TEST_MULTI3_REGS_H
#include <stdint.h>

/* The two register-returning __multi3 implementations differ at the final move. */
static const uint64_t HIGH_IN_R1[43] = {
    0xf0082a7bull, 0x12bfull, 0x2000000267ull, 0x2000000277ull, 0x37bfull, 0x2000000767ull,
    0x2000000777ull, 0xf0001a7bull, 0x2000000177ull, 0x70bfull, 0x202full, 0x172full,
    0x35bfull, 0x2000000577ull, 0x56bfull, 0x262full, 0x69bfull, 0x790full,
    0x1000002b7ull, 0x1000008b7ull, 0x169adull, 0x8b7ull, 0x96bfull, 0x2000000667ull,
    0x7bfull, 0x670full, 0x107adull, 0x2b7ull, 0x2000000977ull, 0x2000000867ull,
    0x984full, 0xf008a079ull, 0x32full, 0xf000a079ull, 0x42full, 0x340full,
    0x152full, 0x450full, 0x850full, 0x250full, 0x70bfull, 0x51bfull,
    0x95ull,
};
enum { LAST_MOVE = 41 };
static const uint64_t HIGH_IN_R2 = 0x52bfull;

#endif
