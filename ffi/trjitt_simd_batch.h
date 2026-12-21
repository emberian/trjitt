/*
 * ffi/trjitt_simd_batch.h
 * Internal pre-decoded ISA, ELF64 structures, and SoA vector layout for the
 * 8-lane AVX-512 (`__m512i`) + 4-lane AVX2 (`__m256i`) + 4-lane Portable
 * lockstep sBPF v0..v3 batch executor.
 */
#ifndef TRJITT_FFI_SIMD_BATCH_H
#define TRJITT_FFI_SIMD_BATCH_H

#include "../include/trjitt_simd_batch.h"

/* Normalized pre-decoded instruction opcodes matching `Trjitt.Sbpf.Insn`. */
typedef enum TrjittSimdKind {
    SIMD_OP_INVALID     = 0,
    SIMD_OP_LDDW_HI     = 1,  /* 2nd slot of 16B LDDW: faults if jumped into */
    SIMD_OP_ALU64_IMM   = 2,
    SIMD_OP_ALU64_REG   = 3,
    SIMD_OP_ALU32_IMM   = 4,
    SIMD_OP_ALU32_REG   = 5,
    SIMD_OP_ENDIAN      = 6,
    SIMD_OP_LDDW        = 7,
    SIMD_OP_LDX         = 8,
    SIMD_OP_STX         = 9,
    SIMD_OP_ST_IMM      = 10,
    SIMD_OP_JA          = 11,
    SIMD_OP_JCC64_IMM   = 12,
    SIMD_OP_JCC64_REG   = 13,
    SIMD_OP_JCC32_IMM   = 14,
    SIMD_OP_JCC32_REG   = 15,
    SIMD_OP_CALL_IMM    = 16,
    SIMD_OP_CALL_SYS    = 17,
    SIMD_OP_CALL_REG    = 18,
    SIMD_OP_EXIT        = 19
} TrjittSimdKind;

/* ALU sub-operations matching `Trjitt.Sbpf.AluOp`. */
typedef enum TrjittSimdAluOp {
    SIMD_ALU_ADD   = 0,
    SIMD_ALU_SUB   = 1,
    SIMD_ALU_MUL   = 2,
    SIMD_ALU_DIV   = 3,
    SIMD_ALU_OR    = 4,
    SIMD_ALU_AND   = 5,
    SIMD_ALU_LSH   = 6,
    SIMD_ALU_RSH   = 7,
    SIMD_ALU_NEG   = 8,
    SIMD_ALU_MOD   = 9,
    SIMD_ALU_XOR   = 10,
    SIMD_ALU_MOV   = 11,
    SIMD_ALU_ARSH  = 12,
    SIMD_ALU_SDIV  = 13,
    SIMD_ALU_SMOD  = 14,
    SIMD_ALU_UHMUL = 15,
    SIMD_ALU_SHMUL = 16,
    SIMD_ALU_HOR64 = 17
} TrjittSimdAluOp;

/* Branch predicates matching `Trjitt.Sbpf.JmpCond`. */
typedef enum TrjittSimdCond {
    SIMD_COND_EQ  = 0,
    SIMD_COND_GT  = 1,
    SIMD_COND_GE  = 2,
    SIMD_COND_SET = 3,
    SIMD_COND_NE  = 4,
    SIMD_COND_SGT = 5,
    SIMD_COND_SGE = 6,
    SIMD_COND_LT  = 7,
    SIMD_COND_LE  = 8,
    SIMD_COND_SLT = 9,
    SIMD_COND_SLE = 10
} TrjittSimdCond;

/* Endian sub-kinds matching `Trjitt.Sbpf.EndianKind`. */
typedef enum TrjittSimdEndian {
    SIMD_END_LE16 = 0,
    SIMD_END_LE32 = 1,
    SIMD_END_LE64 = 2,
    SIMD_END_BE16 = 3,
    SIMD_END_BE32 = 4,
    SIMD_END_BE64 = 5
} TrjittSimdEndian;

/* 24-byte L1-friendly pre-decoded sBPF instruction slot. */
typedef struct TrjittSimdInsn {
    uint8_t  kind;       /* TrjittSimdKind */
    uint8_t  subop;      /* AluOp / JmpCond / EndianKind / MemWidth (1,2,4,8) */
    uint8_t  dst;        /* 0..10 */
    uint8_t  src;        /* 0..10 */
    int16_t  off;        /* signed memory offset or relative branch offset */
    uint16_t bb_rem;     /* remaining straight-line pure-ALU+LDX/STX instructions in basic block */
    int32_t  imm32;      /* signed 32-bit immediate */
    uint32_t hash;       /* Murmur3-32 syscall hash or call target PC */
    uint64_t imm64;      /* pre-computed 64-bit immediate (sext32, zext32, or LDDW full 64b) */
} TrjittSimdInsn;

/* Saved sBPF internal call frame (`48` bytes). */
typedef struct TrjittSimdFrame {
    uint64_t saved_r6;
    uint64_t saved_r7;
    uint64_t saved_r8;
    uint64_t saved_r9;
    uint64_t saved_r10;
    uint32_t return_pc;
    uint32_t pad;
} TrjittSimdFrame;

#define TRJITT_SIMD_MAX_CALL_DEPTH 128U

struct TrjittSimdProgram {
    TrjittSimdInsn *insns;
    uint64_t        num_slots;
    uint64_t        entry_pc;
    uint32_t        sbpf_ver;
    uint32_t        max_call_depth;
    uint32_t        stack_frame_size;
    uint32_t        enable_stack_frame_gaps;
    uint64_t        text_vaddr;
    uint64_t        rodata_vaddr;
    uint64_t        frame_bump;
    uint8_t        *rodata_owned;
    uint64_t        rodata_len;
};

#endif /* TRJITT_FFI_SIMD_BATCH_H */
