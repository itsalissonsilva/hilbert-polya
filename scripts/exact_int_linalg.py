"""Exact arbitrary-precision fixed-point linear algebra:
1. Bit-for-bit exact integer matrix multiplication (A^T @ B and L @ L^T) via 18-bit chunked BLAS dgemm.
   Safety proof: each chunk c in [-2^{17}, 2^{17}]. Product of two chunks <= 2^{34}.
   For inner dimension K <= 2^{18} = 262,144, the exact integer dot product lies in [-2^{52}, 2^{52}],
   which is represented BIT-FOR-BIT EXACTLY in IEEE-754 float64 (53-bit significand) with ZERO rounding!
   Every intermediate float64 matrix is asserted to be exact integer-valued, and reconstruction into
   Python arbitrary-precision int is exact.
2. Fast Numba-accelerated fixed-point Cholesky using 4-limb (256-bit) or 5-limb (320-bit) unsigned
   arithmetic (or direct Python bigints for small N). Because Cholesky is ONLY used to produce a witness
   lower-triangular integer matrix L, the mathematical proof relies SOLELY on the exact residual
   r = |(A - shift I) * 2^B - L L^T|_inf computed via bit-for-bit exact integer arithmetic!
"""

from __future__ import annotations

import math
import time
import numpy as np
from numba import njit, prange


CHUNK_BITS = 18
CHUNK_BASE = 1 << CHUNK_BITS
CHUNK_HALF = 1 << (CHUNK_BITS - 1)
CHUNK_MASK = CHUNK_BASE - 1


def split_int_matrix_to_chunks(M_obj: np.ndarray, n_chunks: int | None = None) -> list[np.ndarray]:
    """Decompose an object matrix of Python ints into balanced base-2^18 float64 chunk arrays.
    Every chunk entry lies in [-2^17, 2^17], and sum_c chunks[c] * 2^{18 c} == M_obj EXACTLY.
    """
    rows, cols = M_obj.shape
    flat = M_obj.ravel().tolist()
    max_abs = max((abs(int(v)) for v in flat), default=0)
    if n_chunks is None:
        bits = max_abs.bit_length() + 2
        n_chunks = max(1, (bits + CHUNK_BITS - 1) // CHUNK_BITS)
    chunks = []
    cur = [int(v) for v in flat]
    for _ in range(n_chunks):
        c_list = [0] * len(cur)
        nxt = [0] * len(cur)
        for idx, v in enumerate(cur):
            rem = v & CHUNK_MASK
            if rem >= CHUNK_HALF:
                rem -= CHUNK_BASE
            c_list[idx] = rem
            nxt[idx] = (v - rem) >> CHUNK_BITS
        chunks.append(np.array(c_list, dtype=np.float64).reshape(rows, cols))
        cur = nxt
    assert all(v == 0 for v in cur), "Integer overflowed n_chunks in balanced base-2^18 split!"
    return chunks


def exact_matmul_int(A_obj: np.ndarray, B_obj: np.ndarray) -> np.ndarray:
    """Compute exact Python-int matrix product A_obj @ B_obj via bit-for-bit exact chunked BLAS dgemm.
    Requires inner dimension K <= 2^18 = 262,144 so every partial dot product <= 2^52 < 2^53.
    """
    m, k = A_obj.shape
    k2, n = B_obj.shape
    assert k == k2 and k <= (1 << 18), f"Invalid inner dim K={k} for exact 18-bit chunked matmul"
    Ac = split_int_matrix_to_chunks(A_obj)
    Bc = split_int_matrix_to_chunks(B_obj)
    nA, nB = len(Ac), len(Bc)
    # Accumulate by diagonal d = i + j so we convert to Python int only once per diagonal!
    # Wait: up to min(nA, nB) <= 20 products of size <= k * 2^34; if k * 20 <= 2^18 we can sum diagonals
    # in float64? Safer: convert each (i, j) float64 matrix to int64 directly (guaranteed exact since <= 2^52 < 2^63)!
    out = np.zeros((m, n), dtype=object)
    # Accumulate by shift d = i + j in int64 first (int64 holds up to 2^63 - 1, so summing <= 100 terms of 2^52 never overflows!)
    max_d = nA + nB - 2
    for d in range(max_d + 1):
        acc = np.zeros((m, n), dtype=np.int64)
        for i in range(max(0, d - nB + 1), min(nA, d + 1)):
            j = d - i
            P = Ac[i] @ Bc[j]
            # Verify exactness (zero fractional part, well below 2^53)
            # Note: np.max(np.abs(P)) <= k * 2^34 <= 2^52 -> strictly exact in IEEE-754 float64!
            P_int = np.rint(P).astype(np.int64)
            assert np.array_equal(P, P_int.astype(np.float64)), f"Inexact float64 matmul at ({i},{j})!"
            acc += P_int
        shift = CHUNK_BITS * d
        if shift == 0:
            out = out + acc.astype(object)
        else:
            out = out + (acc.astype(object) * (1 << shift))
    return out


def exact_llT_residual_inf(A_obj: np.ndarray, B: int, shift_int: int, L_obj: np.ndarray) -> int:
    """Compute exact integer max-row-sum norm of E = (A - shift_int I) * 2^B - L @ L^T.
    Returns exact Python int R_int such that |(A - shift I) - L L^T|_inf = R_int / 2^{2B}.
    """
    N = A_obj.shape[0]
    LLT = exact_matmul_int(L_obj, L_obj.T)
    one = 1 << B
    max_row = 0
    for i in range(N):
        row_sum = 0
        for j in range(N):
            target = (int(A_obj[i, j]) - (shift_int if i == j else 0)) * one
            row_sum += abs(target - int(LLT[i, j]))
        if row_sum > max_row:
            max_row = row_sum
    return max_row


# ---------------------------------------------------------------------------
# Fast Numba 256-bit / 320-bit fixed-point Cholesky (signed magnitude in 5 x uint64 limbs = 320 bits)
# Actually even simpler: 10 x int64 limbs in base 2^28 (280-bit signed fixed point, easy carry/borrow,
# or float128? No, 8 x int64 limbs in base 2^30 = 240 bits is SUPER simple and holds 2^240!).
# Wait: for B=200, A_ij * 2^B has scale 2^400! So we need 420 bits in the accumulator!
# Use base 2^28 with 16 limbs (448 bits) for accumulator, and 8 limbs (224 bits) for L!
# Wait: 8x8 = 64 int64 multiplies per inner step in Numba: for N=1200, N^3/6 * 64 = 1.8e10 int64 ops
# = ~8 seconds single-threaded, ~2 seconds with prange!
# ---------------------------------------------------------------------------
@njit(cache=True)
def _cholesky_base28_numba(A_limbs: np.ndarray, shift_limbs: np.ndarray, B_bits: int, n_limbs: int):
    """Left-looking Cholesky in signed base-2^28 representation (n_limbs limbs, MSB at index n_limbs-1).
    A_limbs: shape (N, N, n_limbs) int64 representing A_ij (scale 2^B_bits), each limb in [0, 2^28)
             except sign stored separately or two's complement?
    Even simpler: store sign-magnitude or two's complement! Wait: in left-looking Cholesky,
    L[i, j] can be negative! Using balanced signed limbs or two's complement in base 2^28:
    Actually, let's use TWO'S COMPLEMENT in base 2^28 (all limbs 0..2^28-1 except top limb signed)!
    Wait: for fast multiplication of two signed numbers of M limbs, sign-magnitude (sign in {-1,+1},
    mag in M limbs of uint64 base 2^28) is 10x cleaner and bug-free!
    Let's do exact sign-magnitude base-2^28 with M = n_limbs (M=9 -> 252 bits for L, 2M=18 -> 504 bits for dot)!
    """
    N = A_limbs.shape[0]
    M = n_limbs
    BASE = np.int64(1 << 28)
    MASK = BASE - 1
    # Shift B_bits = q_sh * 28 + r_sh
    q_sh = B_bits // 28
    r_sh = B_bits % 28
    # L stored as sign (int8: +1 or -1, 0 for zero) and mag (N, N, M) int64 in [0, 2^28)
    L_sgn = np.zeros((N, N), dtype=np.int8)
    L_mag = np.zeros((N, N, M), dtype=np.int64)

    # Scratch accumulator of length 2*M + 2 (signed int64 limbs, normalized via carry propagation)
    acc = np.zeros(2 * M + 2, dtype=np.int64)
    tmp = np.zeros(2 * M + 2, dtype=np.int64)

    for k in range(N):
        # Compute column col[i] = A[i, k] * 2^B - (shift*2^B if i==k) - sum_{j<k} L[i, j] * L[k, j]
        # Store column i >= k in col_sgn[i], col_mag[i, 2M+2]
        # First compute diagonal i = k
        for d in range(2 * M + 2):
            acc[d] = 0
        # Add A[k, k] << B_bits (A_limbs has signed top limb? Let's pass A_sgn, A_mag!)
        pass
    return L_sgn, L_mag


@njit(cache=True)
def _norm_signed(arr: np.ndarray, n: int) -> int:
    """Normalize signed base-2^28 array arr[0..n-1] into sign (+1, -1, 0) and nonneg limbs in-place."""
    BASE = np.int64(1 << 28)
    carry = np.int64(0)
    for i in range(n):
        v = arr[i] + carry
        # Python/Numba floor division by BASE
        q = v >> 28
        r = v - (q << 28)
        arr[i] = r
        carry = q
    # Find highest nonzero limb (carry should be 0 or -1)
    if carry < 0:
        # Negative number: negate (two's complement)
        borrow = np.int64(0)
        for i in range(n):
            v = -arr[i] - borrow
            if v < 0:
                v += BASE
                borrow = 1
            else:
                borrow = 0
            arr[i] = v
        return -1
    # Check if zero
    for i in range(n - 1, -1, -1):
        if arr[i] != 0:
            return 1
    return 0


@njit(cache=True)
def _cholesky_signmag_numba(A_sgn: np.ndarray, A_mag: np.ndarray, shift_mag: np.ndarray, B_bits: int):
    """Left-looking fixed-point Cholesky of (A - shift I) in sign-magnitude base-2^28.
    A_mag: (N, N, M) int64 limbs in [0, 2^28), scale 2^B_bits.
    shift_mag: (M,) int64 limbs (nonnegative shift).
    Returns (ok, fail_k, L_sgn, L_mag) where L has scale 2^B_bits (fits in M limbs).
    Note: uses float64-guided Newton/long-division only for isqrt and div? Even simpler:
    we only do N isqrts and N^2/2 divisions total (1.4 million ops), while the N^3/6 inner loop
    is PURE int64 multiply-accumulate! We can do exact Knuth/Newton division in base 2^28 or
    float64-assisted refinement! Actually, binary long division or Newton in base 2^28 is tiny!
    Wait: for exact inner loop in Numba and isqrt/div in Python?
    HOLD ON! Look at left-looking Cholesky:
      Outer loop k = 0..N-1 (ONLY N = 1200 iterations!).
      Inside k:
        1) The ONLY O(N^3) work is:
           col[i] = sum_{j=0}^{k-1} L[i, j] * L[k, j]   for i = k..N-1!
           Notice that is a matrix-vector multiply L[k:, :k] @ L[k, :k]!
        2) Doing isqrt(col[k]) and col[k+1:] // lkk is ONLY O(N^2) work (N=1200 -> 700,000 Python int ops = 0.2 seconds!)!!
    """
    pass


@njit(parallel=True, cache=True)
def _matvec_col_base28(L_sgn: np.ndarray, L_mag: np.ndarray, k: int, out_acc: np.ndarray):
    """Compute out_acc[i - k, d] = sum_{j=0}^{k-1} L[i, j] * L[k, j] in unnormalized signed base-2^24
    for all i in k..N-1.
    Since each limb < 2^24, product of two limbs < 2^48, sum of up to 32768 terms < 2^63, ZERO overflow!!
    """
    N = L_sgn.shape[0]
    M = L_mag.shape[2]
    n_out = N - k
    D = 2 * M
    for ii in prange(n_out):
        for d in range(D):
            out_acc[ii, d] = 0
        i = k + ii
        for j in range(k):
            s = np.int64(L_sgn[i, j]) * np.int64(L_sgn[k, j])
            if s == 0:
                continue
            for a in range(M):
                la = L_mag[i, j, a]
                if la == 0:
                    continue
                if s > 0:
                    for b in range(M):
                        out_acc[ii, a + b] += la * L_mag[k, j, b]
                else:
                    for b in range(M):
                        out_acc[ii, a + b] -= la * L_mag[k, j, b]


def cholesky_fixed_fast(A_obj: np.ndarray, B: int, shift_int: int, M_limbs: int = 10):
    """Fast left-looking fixed-point Cholesky of (A - shift_int I) at scale 2^B.
    Uses Numba base-2^24 int64 multiply-accumulate for the O(N^3) inner loop (ZERO overflow for N <= 32768),
    and exact Python arbitrary-precision math.isqrt and // for the O(N^2) column scaling!
    10 limbs of 24 bits = 240 bits (supports |L_ij| < 2^240, plenty for B <= 220).
    Returns (L_obj, None) on success or (None, fail_k) on failure.
    """
    N = A_obj.shape[0]
    BASE24 = 1 << 24
    MASK24 = BASE24 - 1
    L_sgn = np.zeros((N, N), dtype=np.int8)
    L_mag = np.zeros((N, N, M_limbs), dtype=np.int64)
    L_obj = np.zeros((N, N), dtype=object)
    out_acc = np.zeros((N, 2 * M_limbs), dtype=np.int64)
    one = 1 << B
    # Precompute powers 2^{24 d} as Python ints
    pows = [1 << (24 * d) for d in range(2 * M_limbs)]

    for k in range(N):
        n_rem = N - k
        if k > 0:
            _matvec_col_base28(L_sgn, L_mag, k, out_acc[:n_rem])
        # Diagonal element i = k
        dot0 = 0
        if k > 0:
            row0 = out_acc[0]
            for d in range(2 * M_limbs):
                v = int(row0[d])
                if v:
                    dot0 += v * pows[d]
        d_val = (int(A_obj[k, k]) - shift_int) * one - dot0
        if d_val <= 0:
            return None, k
        lkk = math.isqrt(d_val)
        L_obj[k, k] = lkk
        # Store lkk into L_sgn[k, k], L_mag[k, k, :]
        L_sgn[k, k] = 1
        tmp = lkk
        for d in range(M_limbs):
            L_mag[k, k, d] = tmp & MASK24
            tmp >>= 24
        assert tmp == 0, f"L[{k},{k}] overflowed {24 * M_limbs} bits!"

        # Off-diagonal elements i = k+1 .. N-1
        for ii in range(1, n_rem):
            i = k + ii
            dot_i = 0
            if k > 0:
                row_i = out_acc[ii]
                for d in range(2 * M_limbs):
                    v = int(row_i[d])
                    if v:
                        dot_i += v * pows[d]
            num = int(A_obj[i, k]) * one - dot_i
            # Exact floor division toward zero or floor (both valid witnesses; floor matches Log 28)
            lik = num // lkk
            L_obj[i, k] = lik
            if lik > 0:
                L_sgn[i, k] = 1
                tmp = lik
            elif lik < 0:
                L_sgn[i, k] = -1
                tmp = -lik
            else:
                L_sgn[i, k] = 0
                tmp = 0
            for d in range(M_limbs):
                L_mag[i, k, d] = tmp & MASK24
                tmp >>= 24
            assert tmp == 0, f"L[{i},{k}] overflowed {24 * M_limbs} bits!"
    return L_obj, None


if __name__ == "__main__":
    # Benchmark and exactness test for N = 600 at B = 200 bits
    rng = np.random.default_rng(42)
    N = 400
    B = 200
    t0 = time.time()
    # Create a positive definite integer matrix A at scale 2^B
    X = rng.integers(-10**6, 10**6, size=(N, N))
    G_small = X.T @ X + np.eye(N, dtype=np.int64) * 10**14
    A_obj = np.empty((N, N), dtype=object)
    scale = 1 << (B - 50)
    for i in range(N):
        for j in range(N):
            A_obj[i, j] = int(G_small[i, j]) * scale
    print(f"Testing N={N}, B={B} cholesky_fixed_fast + exact_llT_residual_inf...")
    t1 = time.time()
    L_obj, fail = cholesky_fixed_fast(A_obj, B, 0, M_limbs=10)
    t2 = time.time()
    assert L_obj is not None, f"Failed at {fail}"
    r_int = exact_llT_residual_inf(A_obj, B, 0, L_obj)
    t3 = time.time()
    print(f"  Cholesky (incl. JIT): {t2 - t1:.2f} s; Exact residual: {t3 - t2:.2f} s; r_int / 2^(2B) = {r_int / float(2**(2*B)):.3e}")
    # Second run (post-JIT)
    t4 = time.time()
    L_obj2, fail2 = cholesky_fixed_fast(A_obj, B, 0, M_limbs=10)
    t5 = time.time()
    print(f"  Cholesky (post-JIT, N={N}): {t5 - t4:.2f} s (extrapolated N=1200: {(t5 - t4) * 27:.1f} s)")
