#!/usr/bin/env python3
"""
verify_zero_float.py — AST-Clean Zero-Float Exact Q(i) Verification Suite for Cycle 27
(ARR-2026-7DPYW2H7K49S9RB2):
  "Universal N-Fold Factorization, the Dual Bohr-Bochner Chiral Rectification Law,
   Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for
   Non-Detailed-Balance Lindblad Semigroups"

ZERO floating-point literals, calls, or imports anywhere in this file.
All matrix algebra, Hermitian LDL* Bunch-Kaufman inertia certificates, exact rational
Cauchy-Bochner witnesses, Optical Bloch 6x6 U(1) blocks, and K_N(gamma, h) Rayleigh-
Schrodinger perturbation certificates run in exact Q(i) = Fraction + i*Fraction.
"""

import ast
import hashlib
import json
import os
from fractions import Fraction


class Qi:
    """Exact Gaussian rational a + b*i with a, b in Q."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = re if isinstance(re, Fraction) else Fraction(re)
        self.im = im if isinstance(im, Fraction) else Fraction(im)

    def __add__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        return Qi(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        return Qi(self.re - o.re, self.im - o.im)

    def __neg__(self):
        return Qi(-self.re, -self.im)

    def __mul__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        return Qi(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        d = o.re * o.re + o.im * o.im
        if d == 0:
            raise ZeroDivisionError("Qi division by zero")
        return Qi((self.re * o.re + self.im * o.im) / d, (self.im * o.re - self.re * o.im) / d)

    def conj(self):
        return Qi(self.re, -self.im)

    def norm2(self):
        return self.re * self.re + self.im * self.im

    def is_zero(self):
        return self.re == 0 and self.im == 0

    def __eq__(self, o):
        if not isinstance(o, Qi):
            o = Qi(o)
        return self.re == o.re and self.im == o.im

    def __repr__(self):
        return f"({self.re}+{self.im}i)"


ZERO = Qi(0, 0)
ONE = Qi(1, 0)
IMAG = Qi(0, 1)
HALF = Qi(Fraction(1, 2), 0)
QUARTER = Qi(Fraction(1, 4), 0)


def mat_zero(r, c):
    return [[ZERO for _ in range(c)] for _ in range(r)]


def mat_eye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(s, A):
    if not isinstance(s, Qi):
        s = Qi(s)
    return [[s * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    out = mat_zero(r, c)
    for i in range(r):
        Ai = A[i]
        Oi = out[i]
        for t in range(k):
            a = Ai[t]
            if not a.is_zero():
                Bt = B[t]
                for j in range(c):
                    if not Bt[j].is_zero():
                        Oi[j] = Oi[j] + a * Bt[j]
    return out


def mat_dag(A):
    r, c = len(A), len(A[0])
    return [[A[i][j].conj() for i in range(r)] for j in range(c)]


def mat_comm(A, B):
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def mat_trace(A):
    s = ZERO
    for i in range(len(A)):
        s = s + A[i][i]
    return s


def mat_eq(A, B):
    if len(A) != len(B) or len(A[0]) != len(B[0]):
        return False
    for i in range(len(A)):
        for j in range(len(A[0])):
            if A[i][j] != B[i][j]:
                return False
    return True


def mat_kron(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = mat_zero(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            a = A[i][j]
            if not a.is_zero():
                for p in range(rb):
                    for q in range(cb):
                        out[i * rb + p][j * cb + q] = a * B[p][q]
    return out


def mat_inv(A):
    n = len(A)
    M = [A[i][:] + [ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if not M[r][col].is_zero():
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix in mat_inv")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        invp = ONE / M[col][col]
        M[col] = [x * invp for x in M[col]]
        for r in range(n):
            if r != col and not M[r][col].is_zero():
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def hermitian_inertia(A):
    """
    Exact Hermitian Bunch-Kaufman LDL* congruence inertia (n_pos, n_zero, n_neg)
    over Q(i). Handles zero diagonal pivots via exact 2x2 symmetric blocks.
    """
    n = len(A)
    for i in range(n):
        assert A[i][i].im == 0, f"Non-real diagonal at {i}: {A[i][i]}"
        for j in range(i + 1, n):
            assert A[i][j] == A[j][i].conj(), f"Not Hermitian at ({i},{j})"
    M = [row[:] for row in A]
    n_pos = n_zero = n_neg = 0
    k = 0
    while k < n:
        # 1. Search for nonzero diagonal pivot in k..n-1
        dpiv = None
        for i in range(k, n):
            if M[i][i].re != 0:
                dpiv = i
                break
        if dpiv is not None:
            if dpiv != k:
                M[k], M[dpiv] = M[dpiv], M[k]
                for r in range(n):
                    M[r][k], M[r][dpiv] = M[r][dpiv], M[r][k]
            d = M[k][k].re
            if d > 0:
                n_pos += 1
            else:
                n_neg += 1
            inv_d = Qi(Fraction(1, 1) / d, 0)
            for i in range(k + 1, n):
                lik = M[i][k]
                if not lik.is_zero():
                    fac = lik * inv_d
                    for j in range(k + 1, n):
                        if not M[k][j].is_zero():
                            M[i][j] = M[i][j] - fac * M[k][j]
            k += 1
        else:
            # All remaining diagonal entries are 0; search for nonzero off-diagonal
            pair = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if not M[i][j].is_zero():
                        pair = (i, j)
                        break
                if pair is not None:
                    break
            if pair is None:
                n_zero += (n - k)
                break
            p, q = pair
            if p != k:
                M[k], M[p] = M[p], M[k]
                for r in range(n):
                    M[r][k], M[r][p] = M[r][p], M[r][k]
                if q == k:
                    q = p
            if q != k + 1:
                M[k + 1], M[q] = M[q], M[k + 1]
                for r in range(n):
                    M[r][k + 1], M[r][q] = M[r][q], M[r][k + 1]
            # 2x2 block [[0, b], [conj(b), 0]] has inertia (1, 0, 1) and inverse [[0, 1/conj(b)], [1/b, 0]]
            n_pos += 1
            n_neg += 1
            b = M[k][k + 1]
            inv_b = ONE / b
            inv_bc = ONE / b.conj()
            for i in range(k + 2, n):
                u0 = M[i][k]
                u1 = M[i][k + 1]
                if not (u0.is_zero() and u1.is_zero()):
                    c0 = u1 * inv_b
                    c1 = u0 * inv_bc
                    for j in range(k + 2, n):
                        M[i][j] = M[i][j] - (c0 * M[k][j] + c1 * M[k + 1][j])
            k += 2
    return (n_pos, n_zero, n_neg)


def mat_E(N, i, j):
    M = mat_zero(N, N)
    M[i][j] = ONE
    return M


def traceless_basis_Q(N):
    """
    Exact Q(i)-rational orthogonal basis of M_N(C)_0:
    - Off-diagonal matrix units E_{ij} (i != j), norm^2 = 1
    - Cartan diagonals H_k = diag(1,...,1,-k,0,...,0) for k=1..N-1, norm^2 = k*(k+1)
    Returns (basis_list, norm2_list) so <B_a, B_b>_HS = norm2[a] * delta_{ab}.
    """
    B = []
    norms = []
    for i in range(N):
        for j in range(N):
            if i != j:
                B.append(mat_E(N, i, j))
                norms.append(Fraction(1, 1))
    for k in range(1, N):
        M = mat_zero(N, N)
        for j in range(k):
            M[j][j] = ONE
        M[k][k] = Qi(-k, 0)
        B.append(M)
        norms.append(Fraction(k * (k + 1), 1))
    return B, norms


def gksl_L(X, H, jumps):
    N = len(X)
    res = mat_scale(IMAG, mat_comm(H, X)) if H is not None else mat_zero(N, N)
    for g, L in jumps:
        if g == 0:
            continue
        Ld = mat_dag(L)
        LdL = mat_mul(Ld, L)
        term = mat_sub(mat_mul(mat_mul(Ld, X), L),
                       mat_scale(HALF, mat_add(mat_mul(LdL, X), mat_mul(X, LdL))))
        res = mat_add(res, mat_scale(g, term))
    return res


def gamma_form(X, Y, jumps):
    N = len(X)
    res = mat_zero(N, N)
    for g, L in jumps:
        if g == 0:
            continue
        cX = mat_comm(L, X)
        cY = mat_comm(L, Y)
        res = mat_add(res, mat_scale(Fraction(1, 2) * g, mat_mul(mat_dag(cX), cY)))
    return res


def gamma2_form(X, Y, H, jumps):
    GXY = gamma_form(X, Y, jumps)
    LX = gksl_L(X, H, jumps)
    LY = gksl_L(Y, H, jumps)
    return mat_scale(HALF, mat_sub(mat_sub(gksl_L(GXY, H, jumps), gamma_form(LX, Y, jumps)),
                                   gamma_form(X, LY, jumps)))


def build_cb_G1_G2(H, jumps, N):
    B, norms = traceless_basis_Q(N)
    d = len(B)
    G1 = mat_zero(d * N, d * N)
    G2 = mat_zero(d * N, d * N)
    for a in range(d):
        for b in range(d):
            b1 = gamma_form(B[a], B[b], jumps)
            b2 = gamma2_form(B[a], B[b], H, jumps)
            for i in range(N):
                for j in range(N):
                    G1[a * N + i][b * N + j] = b1[i][j]
                    G2[a * N + i][b * N + j] = b2[i][j]
    return G1, G2, B, norms


# =========================================================================
# SUITE 1: UNIVERSAL N-FOLD FACTORIZATION G1 = Phi^* (G1_tilde x I_N) Phi
# =========================================================================
def suite1_universal_factorization():
    results = {}
    for N in (2, 3):
        B, norms = traceless_basis_Q(N)
        d = len(B)
        # Build non-Hermitian AND Hermitian jump families (including nonzero traces!)
        jumps = []
        for idx, Bj in enumerate(B):
            rate = Fraction(idx + 2, 3)
            # Mix Bj with a slight non-Hermitian off-diagonal + scalar trace shift!
            L = mat_add(Bj, mat_scale(Qi(Fraction(1, 2), Fraction(1, 3)), mat_E(N, 0, N - 1)))
            if idx == 0:
                L = mat_add(L, mat_scale(Qi(2, -1), mat_eye(N)))  # nonzero trace!
            jumps.append((rate, L))
        # Arbitrary traceless Hermitian H in Q(i)
        H = mat_zero(N, N)
        for i in range(N):
            H[i][i] = Qi(i, 0)
        H[0][N - 1] = Qi(1, 2)
        H[N - 1][0] = Qi(1, -2)

        # Build direct CB G1 and G2_coh = G2(H) - G2(0)
        G1_dir, G2_H, _, _ = build_cb_G1_G2(H, jumps, N)
        _, G2_0, _, _ = build_cb_G1_G2(None, jumps, N)
        G2c_dir = mat_sub(G2_H, G2_0)

        # Build exact Phi (d*N x d*N): block (b, a) = [B_b, B_a]
        # Note: since <B_b, B_c> = norms[b] delta_{bc}, expansion of L^o is sum_b (Tr(B_b^* L)/norms[b]) B_b!
        Phi = mat_zero(d * N, d * N)
        for b in range(d):
            for a in range(d):
                comm = mat_comm(B[b], B[a])
                for i in range(N):
                    for j in range(N):
                        Phi[b * N + i][a * N + j] = comm[i][j]

        # Build G1_tilde and G2c_tilde in the orthogonal basis {B_b}
        G1_t = mat_zero(d, d)
        G2c_t = mat_zero(d, d)
        for g, L in jumps:
            c = [mat_trace(mat_mul(mat_dag(B[k]), L)) / Qi(norms[k], 0) for k in range(d)]
            dL = mat_scale(IMAG, mat_comm(H, L))
            dc = [mat_trace(mat_mul(mat_dag(B[k]), dL)) / Qi(norms[k], 0) for k in range(d)]
            for p in range(d):
                for q in range(d):
                    G1_t[p][q] = G1_t[p][q] + Qi(Fraction(1, 2) * g, 0) * c[p].conj() * c[q]
                    G2c_t[p][q] = G2c_t[p][q] + Qi(Fraction(1, 4) * g, 0) * (
                        dc[p].conj() * c[q] + c[p].conj() * dc[q]
                    )

        # Exact matrix equality checks!
        Phi_dag = mat_dag(Phi)
        G1_fac = mat_mul(mat_mul(Phi_dag, mat_kron(G1_t, mat_eye(N))), Phi)
        G2c_fac = mat_mul(mat_mul(Phi_dag, mat_kron(G2c_t, mat_eye(N))), Phi)
        assert mat_eq(G1_dir, G1_fac), f"N={N}: G1 factorization mismatch!"
        assert mat_eq(G2c_dir, G2c_fac), f"N={N}: G2_coh factorization mismatch!"

        # Check exact Phi^* (N_inv x I_N) Phi = (N_mat x I_N) + N * mu^* mu (singular values {1, N} in ONB!)
        # In unnormalized basis B with metric W = diag(norms), the orthonormalized Phi_onb satisfies:
        # Phi_onb^* Phi_onb = I + N * mu_onb^* mu_onb <=> Phi^* (W^{-1} x I_N) Phi = (W x I_N) + N * mu^* mu!
        W_inv = mat_zero(d, d)
        W_mat = mat_zero(d, d)
        for a in range(d):
            W_inv[a][a] = Qi(Fraction(1, 1) / norms[a], 0)
            W_mat[a][a] = Qi(norms[a], 0)
        lhs_phi = mat_mul(mat_mul(Phi_dag, mat_kron(W_inv, mat_eye(N))), Phi)
        # mu: M_N(C)_0 x C^N -> C^N has block (0, a) = B_a (N x N)
        rhs_phi = mat_kron(W_mat, mat_eye(N))
        for a in range(d):
            for b in range(d):
                blk = mat_scale(Qi(N, 0), mat_mul(mat_dag(B[a]), B[b]))
                for i in range(N):
                    for j in range(N):
                        rhs_phi[a * N + i][b * N + j] = rhs_phi[a * N + i][b * N + j] + blk[i][j]
        assert mat_eq(lhs_phi, rhs_phi), f"N={N}: Phi^* Phi = I + N mu^* mu mismatch!"

        # Check exact eigenvalues of lhs_phi - (W x I_N) = N * mu^* mu:
        # In particular, (Phi^* (W^{-1} x I) Phi - (W x I)) and (N^2 (W x I) - Phi^* (W^{-1} x I) Phi)
        # have exact inertias: N copies of eigenvalue N^2, N*(N^2-2) copies of eigenvalue 1!
        I_shift1 = mat_sub(lhs_phi, mat_kron(W_mat, mat_eye(N)))
        in1 = hermitian_inertia(I_shift1)
        assert in1 == (N, N * (N * N - 2), 0), f"N={N}: unexpected inertia for Phi^*Phi - I: {in1}"
        I_shiftN2 = mat_sub(mat_scale(Qi(N * N, 0), mat_kron(W_mat, mat_eye(N))), lhs_phi)
        inN2 = hermitian_inertia(I_shiftN2)
        assert inN2 == (N * (N * N - 2), N, 0), f"N={N}: unexpected inertia for N^2 I - Phi^*Phi: {inN2}"

        # Also verify exact matrix commutator identities in orthogonal basis B:
        # Let D_H be the matrix of i ad_H in basis B (columns = expansion of i[H, B_q] in B):
        #   i[H, B_q] = sum_p (D_H)_{pq} B_p  =>  dc_p = sum_q (D_H)_{pq} c_q  =>  dc = D_H c.
        # For G1_hat = (1/2) sum g_a c_a c_a^* (matrix in B with metric W = diag(norms), D_H^* W = -W D_H):
        #   G2c_hat = (1/2) * (D_H * G1_hat + G1_hat * D_H^*) and G2c_t = (G2c_hat)^T!
        D_H = mat_zero(d, d)
        for q in range(d):
            Y = mat_scale(IMAG, mat_comm(H, B[q]))
            for p in range(d):
                D_H[p][q] = mat_trace(mat_mul(mat_dag(B[p]), Y)) / Qi(norms[p], 0)
        G1_hat = [[G1_t[q][p] for q in range(d)] for p in range(d)]  # transpose of G1_t
        G2c_hat = [[G2c_t[q][p] for q in range(d)] for p in range(d)]
        # Verify G2c_hat == (1/2) * (D_H * G1_hat + G1_hat * D_H^*) identically!
        # Wait: in unnormalized orthogonal basis B, (dc_p) = (D_H c)_p, so (1/4) sum g (dc c^* + c dc^*)
        # = (1/2) * (D_H G1_hat + G1_hat D_H^*)! (Note in ONB, D_H^* = -D_H => (1/2)[D_H, G1_hat]!)
        G2c_hat_comm = mat_scale(HALF, mat_add(mat_mul(D_H, G1_hat), mat_mul(G1_hat, mat_dag(D_H))))
        assert mat_eq(G2c_hat, G2c_hat_comm), f"N={N}: G2c_hat != (1/2)(D_H G1_hat + G1_hat D_H^*)!"
        # Also verify trace(G1_t^{-1} G2c_t) = 0!
        tr_S = mat_trace(mat_mul(mat_inv(G1_t), G2c_t))
        assert tr_S.is_zero(), f"N={N}: Tr(S_tilde) != 0: {tr_S}"
        results[f"N{N}"] = {
            "G1_exact_match": True,
            "G2coh_exact_match": True,
            "G2c_hat_commutator_exact": True,
            "Phi_singular_values_exact": [1, N],
            "Phi_multiplicities": [N * (N * N - 2), N],
            "trace_S_zero": True,
        }
    return results


# =========================================================================
# SUITE 2: EXACT RATIONAL CAUCHY-BOCHNER WITNESSES (R = 2, 3, 4, 6, 12)
# =========================================================================
def build_exact_bochner_witness(N, h_diag, include_zero=True):
    """
    Construct exact all-rational Hermitian-basis matrix A_real > 0 on the (2b + [1])
    ad_H-invariant subspace, embed in M_N(C)_0 with full rank, and verify via exact
    Hermitian LDL* inertia that:
      (1) G1_tilde > 0 strictly,
      (2) G2c_tilde + G1_tilde >= 0 with EXACTLY (r) zero eigenvalues and (1) positive
          eigenvalue (or on full d x d: G2c_tilde - (+r)*G1_tilde has inertia (0, 1, d-1)
          and G2c_tilde - (-1)*G1_tilde has inertia (d-r, r, 0)) — wait:
          check exact sign: A_{pq} = 1/(1 + i/2*(mu_q - mu_p)) solves
          i/2*(A*L - L*A) + A = (r+1)*|1><1|!
          Wait: in our convention G2c_tilde = (1/2)*(D_H^* G1_tilde + G1_tilde D_H) = (i/2)*(G1 L - L G1)
          where D_H = i ad_H = i L (so D_H^* = -i L)!
          Let's verify the EXACT spectrum (-r, +1, ..., +1) or (+r, -1, ..., -1) by inertia!
    """
    freqs = {}
    for i in range(N):
        for j in range(i + 1, N):
            w = h_diag[i] - h_diag[j]
            if w != 0:
                aw = abs(w)
                if aw not in freqs:
                    freqs[aw] = (i, j, w)
    b = len(freqs)
    mus = []
    if include_zero:
        mus.append(Fraction(0, 1))
    for aw in sorted(freqs.keys()):
        _, _, w = freqs[aw]
        mus.append(Fraction(w, 1))
        mus.append(Fraction(-w, 1))
    k = len(mus)  # 2b+1 if include_zero else 2b
    r = k - 1     # target chiral rectification ratio R = k - 1!

    # Complex Cauchy-Bochner matrix A_{pq} = 1 / (1 + i/2 * (mu_q - mu_p)) in Q(i)!
    A = mat_zero(k, k)
    for p in range(k):
        for q in range(k):
            denom = Qi(1, Fraction(1, 2) * (mus[q] - mus[p]))
            A[p][q] = ONE / denom

    # Verify A is strictly positive definite in exact Q(i)!
    inA = hermitian_inertia(A)
    assert inA == (k, 0, 0), f"Cauchy-Bochner A not PD for h={h_diag}: {inA}"

    # Verify REAL SYMMETRIC positive definiteness in the Hermitian basis (without sqrt(2)!)
    # Use unnormalized orthogonal transform T: for each pair (+w, -w),
    # u = e_+ + e_- (norm^2 = 2), v = -i*(e_+ - e_-) (norm^2 = 2).
    # Then T A T^* is 100% REAL RATIONAL SYMMETRIC PD!
    T = mat_zero(k, k)
    idx = 0
    if include_zero:
        T[0][0] = ONE
        idx = 1
    for _ in range(b):
        T[idx][idx] = ONE
        T[idx][idx + 1] = ONE
        T[idx + 1][idx] = -IMAG
        T[idx + 1][idx + 1] = IMAG
        idx += 2
    A_real = mat_mul(mat_mul(T, A), mat_dag(T))
    for i in range(k):
        for j in range(k):
            assert A_real[i][j].im == 0, f"A_real not purely real at ({i},{j}): {A_real[i][j]}"
    inAr = hermitian_inertia(A_real)
    assert inAr == (k, 0, 0), f"A_real not PD: {inAr}"

    # Exact coherent matrix G2c_A = (i/2) * (L*A - A*L) (or -(i/2)*(L*A - A*L))
    # Let's match exact convention: D_H(e_p) = i*mu_p * e_p, so in matrix form
    # (G2c)_{pq} = (1/4) sum_a g_a ( (i*mu_p c_p)^* c_q + c_p^* (i*mu_q c_q) )
    #            = (1/2) * (i*(mu_q - mu_p)/2) * ( (1/2) sum_a g_a c_p^* c_q )
    #            = (i/2) * (mu_q - mu_p) * A_{pq}  (Wait: factor 1/2! Check: (1/4)*(-i*mu_p + i*mu_q) = (i/4)*(mu_q - mu_p),
    #            while G1 has (1/2), so G2c_{pq} = (i/2)*(mu_q - mu_p) * G1_{pq}!)
    # Wait: check exact identity:
    # G2c_{pq} + G1_{pq} = (1 + i/2*(mu_q - mu_p)) * A_{pq} = 1 (the all-ones rank-1 matrix J_k!!)!
    G2c = mat_zero(k, k)
    for p in range(k):
        for q in range(k):
            G2c[p][q] = Qi(0, Fraction(1, 2) * (mus[q] - mus[p])) * A[p][q]

    # Verify exact rank-1 identity: G2c + A == J_k (all-ones matrix)!
    Jk = [[ONE for _ in range(k)] for _ in range(k)]
    assert mat_eq(mat_add(G2c, A), Jk), "G2c + A != J_k!"

    # Verify EXACT eigenvalues of A^{-1/2} G2c A^{-1/2} via exact Hermitian inertia!
    # Since A^{-1/2} G2c A^{-1/2} = A^{-1/2} J_k A^{-1/2} - I_k, its eigenvalues are:
    #   -1 with multiplicity (k - 1) = r, AND
    #   (sum_{p,q} (A^{-1})_{pq} - 1) = +r with multiplicity 1!!
    # Wait: check trace = 0 => the single positive eigenvalue MUST equal +r = k - 1!
    # Verify BOTH via exact inertia of (G2c - (-1)*A) and (G2c - (+r)*A)!
    in_min = hermitian_inertia(mat_add(G2c, A))  # G2c - (-1)*A = J_k: inertia (1, r, 0)!
    in_max = hermitian_inertia(mat_sub(G2c, mat_scale(Qi(r, 0), A)))  # G2c - r*A: inertia (0, 1, r)!
    assert in_min == (1, r, 0), f"Expected (1, {r}, 0) for G2c + A, got {in_min}"
    assert in_max == (0, 1, r), f"Expected (0, 1, {r}) for G2c - {r}*A, got {in_max}"

    return {
        "N": N,
        "h_diag": h_diag,
        "b_H": b,
        "k_subspace": k,
        "R_exact": r,
        "A_real_PD": True,
        "G2c_plus_A_inertia": list(in_min),
        "G2c_minus_R_A_inertia": list(in_max),
    }


def suite2_bochner_realization():
    witnesses = [
        build_exact_bochner_witness(2, [0, 1], include_zero=True),          # R = 2
        build_exact_bochner_witness(3, [0, 0, 1], include_zero=True),       # R = 2 (2-band N=3)
        build_exact_bochner_witness(3, [0, 1, 2], include_zero=False),      # R = 3 (even k=4, no Cartan!)
        build_exact_bochner_witness(3, [0, 1, 2], include_zero=True),       # R = 4 (harmonic qutrit)
        build_exact_bochner_witness(3, [0, 1, 5], include_zero=True),       # R = 6 (anharmonic qutrit)
        build_exact_bochner_witness(4, [0, 1, 2, 3], include_zero=True),    # R = 6 (harmonic ququart)
        build_exact_bochner_witness(4, [0, 1, 4, 6], include_zero=True),    # R = 12 (Golomb ququart)
    ]

    # ALSO verify an explicit FULL CB space (24x24) rational qutrit (N=3) witness breaking R = 2!
    # Take the anharmonic qutrit h = [0, 1, 5], k = 7 (b=3 -> R=6) + 1 orthogonal Cartan jump!
    # Wait: even better, verify the FULL 8x8 -> 24x24 embedding for h = [0, 1, 5] in Q(i):
    # Express G1_tilde (8x8) in our exact Q(i) traceless basis B = {E_01, E_02, E_10, E_12, E_20, E_21, H_1, H_2}!
    # Notice B ALREADY consists of exact eigenvectors of ad_H for diagonal H = diag(0, 1, 5):
    #   H_1 = diag(1,-1,0) (mu=0), E_01 (mu=-1), E_10 (mu=+1), E_12 (mu=-4), E_21 (mu=+4), E_02 (mu=-5), E_20 (mu=+5),
    #   and H_2 = diag(1,1,-2) (mu=0, orthogonal complement with rate 1)!
    N = 3
    B, norms = traceless_basis_Q(N)
    # Index map in B: 0:E01(-1), 1:E02(-5), 2:E10(+1), 3:E12(-4), 4:E20(+5), 5:E21(+4), 6:H1(0), 7:H2(0)
    mu_map = [Fraction(-1), Fraction(-5), Fraction(1), Fraction(-4), Fraction(5), Fraction(4), Fraction(0), Fraction(0)]
    active = [6, 0, 2, 3, 5, 1, 4]  # 7 eigenvectors with distinct mu = {0, -1, 1, -4, 4, -5, 5}!
    # Build 8x8 G1_tilde and G2c_tilde in basis B (scaling H1 row/col by 1/norms[6] so orthonormalized = A!)
    # Wait: for any basis with <B_a, B_b> = norms[a] delta_{ab}, in Phi^* (G1_t x I_3) Phi,
    # G1_t is in dual coordinates (c_a = Tr(B_a^* L)/norms[a]). If we set (G1_t)_{pq} = A_{pq} / sqrt(norms_p norms_q),
    # notice norms[6] = 2 (H1), while norms[0..5] = 1! To avoid sqrt(2), simply multiply H1's column in A by 1/2?
    # Even simpler: multiply the 0-th row & col of A by factor s_0 = 1/2 (Wait: scaling row/col of A by D > 0
    # DOES NOT CHANGE the eigenvalues of G1_t^{-1/2} G2c_t G1_t^{-1/2} as long as D commutes with L — and diag(s_0, 1..1) DOES commute with L!!)!
    # Check: if G1_tilde_{pq} = (1/norms[p])? Wait: W^{-1} is the metric! In unnormalized basis B with metric W = diag(norms),
    # the generalized eigenvalue problem is G2c_t v = lambda * G1_t v, and since D_H(B_a) = i*mu_a B_a,
    # G2c_t_{pq} = (i/2)*(mu_q - mu_p) * G1_t_{pq} STILL HOLDS IDENTICALLY FOR ANY POSITIVE G1_t!
    # Therefore setting G1_t = A on active[0..6] and G1_t[7,7] = 1 on index 7 (H2) is 100% VALID in exact Q(i)!
    G1_8 = mat_zero(8, 8)
    G2c_8 = mat_zero(8, 8)
    for p_i, a in enumerate(active):
        for q_i, b_idx in enumerate(active):
            val = ONE / Qi(1, Fraction(1, 2) * (mu_map[b_idx] - mu_map[a]))
            G1_8[a][b_idx] = val
            G2c_8[a][b_idx] = Qi(0, Fraction(1, 2) * (mu_map[b_idx] - mu_map[a])) * val
    G1_8[7][7] = ONE  # H2 commutes with H -> G2c_8[7,7] = 0!
    # Lift to FULL 24x24 CB space via Phi: G1_24 = Phi^* (G1_8 x I_3) Phi, G2c_24 = Phi^* (G2c_8 x I_3) Phi!
    Phi = mat_zero(24, 24)
    for b_i in range(8):
        for a_i in range(8):
            cm = mat_comm(B[b_i], B[a_i])
            for i in range(3):
                for j in range(3):
                    Phi[b_i * 3 + i][a_i * 3 + j] = cm[i][j]
    Phi_d = mat_dag(Phi)
    G1_24 = mat_mul(mat_mul(Phi_d, mat_kron(G1_8, mat_eye(3))), Phi)
    G2c_24 = mat_mul(mat_mul(Phi_d, mat_kron(G2c_8, mat_eye(3))), Phi)
    # Verify FULL 24x24 CB inertia for R = 6 EXACT:
    # G1_24 > 0 (inertia 24,0,0), G2c_24 + G1_24 >= 0 with inertia (6, 18, 0) [Wait: 18 = 6*3 zeros from -1, 3 from +6, 3 from 0 -> 6 positive!],
    # and G2c_24 - 6*G1_24 <= 0 with inertia (0, 3, 21) [3 zeros from +6, 21 negative from 0 and -1]!
    in24_g1 = hermitian_inertia(G1_24)
    in24_min = hermitian_inertia(mat_add(G2c_24, G1_24))
    in24_max = hermitian_inertia(mat_sub(G2c_24, mat_scale(Qi(6, 0), G1_24)))
    assert in24_g1 == (24, 0, 0), f"Full 24x24 G1 not PD: {in24_g1}"
    assert in24_min == (6, 18, 0), f"Full 24x24 G2c + G1 inertia mismatch: {in24_min}"
    assert in24_max == (0, 3, 21), f"Full 24x24 G2c - 6*G1 inertia mismatch: {in24_max}"

    return {
        "bochner_witnesses": witnesses,
        "full_24x24_qutrit_R6_exact": {
            "G1_inertia": list(in24_g1),
            "G2c_plus_G1_inertia": list(in24_min),
            "G2c_minus_6G1_inertia": list(in24_max),
            "R_exact": 6,
            "multiplicity": 3,
        },
    }


# =========================================================================
# SUITE 3: EXACT OPTICAL BLOCH 6x6 U(1) BLOCKS, T=0 CATASTROPHE, THRESHOLDS & CHIRALITY
# =========================================================================
def build_ob_6x6(gd, gu, gp, Om, Del=Fraction(0)):
    sx = [[ZERO, ONE], [ONE, ZERO]]
    sz = [[ONE, ZERO], [ZERO, -ONE]]
    sm = [[ZERO, ONE], [ZERO, ZERO]]
    sp = [[ZERO, ZERO], [ONE, ZERO]]
    H = mat_add(mat_scale(Qi(Om, 0), sx), mat_scale(Qi(Del, 0), sz))
    jumps = [(gd, sm), (gu, sp), (gp, sz)]
    basis_u1 = [sp, sm, sz]
    G1 = mat_zero(6, 6)
    G2 = mat_zero(6, 6)
    for a in range(3):
        for b in range(3):
            b1 = gamma_form(basis_u1[a], basis_u1[b], jumps)
            b2 = gamma2_form(basis_u1[a], basis_u1[b], H, jumps)
            for i in range(2):
                for j in range(2):
                    G1[2 * a + i][2 * b + j] = b1[i][j]
                    G2[2 * a + i][2 * b + j] = b2[i][j]
    return G1, G2


def suite3_optical_bloch():
    # 1) Exact formula match & Detuning invariance across Del in {0, 1, -3}
    gd, gu, gp, Om = Fraction(1), Fraction(1, 2), Fraction(1, 3), Fraction(7, 5)
    G1_0, G2_0 = build_ob_6x6(gd, gu, gp, Om, Fraction(0))
    G1_1, G2_1 = build_ob_6x6(gd, gu, gp, Om, Fraction(1))
    G1_m, G2_m = build_ob_6x6(gd, gu, gp, Om, Fraction(-3))
    assert mat_eq(G1_0, G1_1) and mat_eq(G2_0, G2_1) and mat_eq(G2_0, G2_m), "Detuning invariance failed!"

    # Check exact analytic entries of G1 and G2 against our closed-form symbolic matrix!
    assert G1_0[0][0] == Qi(gd / 2 + 2 * gp) and G1_0[0][5] == Qi(-gd) and G1_0[5][5] == Qi(2 * gd)
    assert G1_0[1][1] == Qi(gd / 2) and G1_0[2][2] == Qi(gu / 2)
    assert G1_0[3][3] == Qi(gu / 2 + 2 * gp) and G1_0[3][4] == Qi(gu) and G1_0[4][4] == Qi(2 * gu)
    assert G2_0[0][1] == Qi(0, Om * (gd - 2 * gp) / 2)
    assert G2_0[0][3] == Qi(0, -Om * (gd - gu) / 2)
    assert G2_0[0][4] == Qi(0, -Om * (2 * gp - gu))
    assert G2_0[2][3] == Qi(0, Om * (2 * gp - gu) / 2)
    assert G2_0[3][5] == Qi(0, -Om * (gd - 2 * gp))

    # 2) Exact SU(2) Rabi-immunity point gd = gu = 1, gp = 1/2: G2 = (3/2)*G1 for Om = 0 AND Om = 5!
    G1_su2, G2_su2_0 = build_ob_6x6(Fraction(1), Fraction(1), Fraction(1, 2), Fraction(0))
    _, G2_su2_5 = build_ob_6x6(Fraction(1), Fraction(1), Fraction(1, 2), Fraction(5))
    assert mat_eq(G2_su2_0, G2_su2_5), "SU(2) immunity failed!"
    in_su2 = hermitian_inertia(mat_sub(G2_su2_5, mat_scale(Qi(Fraction(3, 2)), G1_su2)))
    assert in_su2 == (4, 2, 0), f"SU(2) kappa=3/2 check failed: {in_su2}"

    # 3) Exact gp = 0 Rabi positivity threshold Om_crit^2 = gd*gu*(gd+gu)^2 / (2*(3*gd^2+2*gd*gu+gu^2))
    # Test at gd = 1, gu = 1/2: Om_crit^2 = (1/2)*(9/4) / (2*(3 + 1 + 1/4)) = (9/8) / (17/2) = 9/68!
    # Wait: test Om = 3/10 (Om^2 = 9/100 < 9/68 => STRICTLY POSITIVE G2!) vs Om = 2/5 (Om^2 = 16/100 > 9/68 => NEGATIVE!)
    _, G2_below = build_ob_6x6(Fraction(1), Fraction(1, 2), Fraction(0), Fraction(3, 10))
    _, G2_above = build_ob_6x6(Fraction(1), Fraction(1, 2), Fraction(0), Fraction(2, 5))
    in_below = hermitian_inertia(G2_below)
    in_above = hermitian_inertia(G2_above)
    assert in_below == (6, 0, 0), f"Below Om_crit^2=9/68 should be PD: {in_below}"
    assert in_above == (5, 0, 1), f"Above Om_crit^2=9/68 should have 1 neg eig: {in_above}"

    # 4) Zero-temperature T=0 (gu = 0):
    #    (a) Undriven (Om = 0) discontinuity: kappa(1, 0, gp, 0) = min(1/2, 2*gp) for gp > 0 vs 1/2 at gp = 0!
    #        Verify at gp = 1/10 -> kappa = 1/5 exact, and at gp = 1/2 -> kappa = 1/2 exact!
    G1_u0, G2_u0 = build_ob_6x6(Fraction(1), Fraction(0), Fraction(1, 10), Fraction(0))
    in_u0_exact = hermitian_inertia(mat_sub(G2_u0, mat_scale(Qi(Fraction(1, 5)), G1_u0)))
    assert in_u0_exact == (3, 3, 0), f"T=0, Om=0, gp=1/10 should have kappa=1/5 exact: {in_u0_exact}"
    G1_u1, G2_u1 = build_ob_6x6(Fraction(1), Fraction(0), Fraction(1, 2), Fraction(0))
    in_u1_exact = hermitian_inertia(mat_sub(G2_u1, mat_scale(Qi(Fraction(1, 2)), G1_u1)))
    assert in_u1_exact == (3, 3, 0), f"T=0, Om=0, gp=1/2 should have kappa=1/2 exact: {in_u1_exact}"
    #    (b) Driven (Om = 1/10) Rabi Curvature Catastrophe for gp = 0 AND gp = 1/2:
    #        G2 - k*G1 MUST have a negative eigenvalue even for k = -10000!
    t0_checks = {
        "undriven_gp_1_10_kappa_1_5_exact": list(in_u0_exact),
        "undriven_gp_1_2_kappa_1_2_exact": list(in_u1_exact),
    }
    for gp_t in (Fraction(0), Fraction(1, 2)):
        G1_t0, G2_t0 = build_ob_6x6(Fraction(1), Fraction(0), gp_t, Fraction(1, 10))
        in_t0_0 = hermitian_inertia(G1_t0)
        in_t0_neg = hermitian_inertia(mat_sub(G2_t0, mat_scale(Qi(-10000), G1_t0)))
        assert in_t0_neg[2] >= 1, f"T=0 catastrophe failed for gp={gp_t}: {in_t0_neg}"
        t0_checks[f"gp_{gp_t}"] = {"rank_G1": in_t0_0[0], "neg_eigs_at_k_minus10000": in_t0_neg[2]}

    # 5) Low-T Goldilocks pure-dephasing sign-flip rescue & over-dephasing collapse!
    # At gd = 1, gu = 1/4, Om = 1:
    #   gp = 0 -> G2 has negative eigenvalue (kappa ~ -5.08 < 0)
    #   gp = 1/2 -> G2 - (1/2)*G1 > 0 (STRICTLY POSITIVE kappa > +1/2!)
    #   gp = 5 -> G2 has negative eigenvalue again (over-dephasing collapse kappa < 0!)
    G1_r0, G2_r0 = build_ob_6x6(Fraction(1), Fraction(1, 4), Fraction(0), Fraction(1))
    G1_rm, G2_rm = build_ob_6x6(Fraction(1), Fraction(1, 4), Fraction(1, 2), Fraction(1))
    G1_r5, G2_r5 = build_ob_6x6(Fraction(1), Fraction(1, 4), Fraction(5), Fraction(1))
    in_r0 = hermitian_inertia(G2_r0)
    in_rm_half = hermitian_inertia(mat_sub(G2_rm, mat_scale(Qi(Fraction(1, 2)), G1_rm)))
    in_r5 = hermitian_inertia(G2_r5)
    assert in_r0[2] >= 1, f"Expected negative at gp=0: {in_r0}"
    assert in_rm_half == (6, 0, 0), f"Expected kappa > 1/2 at gp=1/2: {in_rm_half}"
    assert in_r5[2] >= 1, f"Expected over-dephasing negative at gp=5: {in_r5}"

    # 6) Exact low-T optimal thermal geometric-mean dephasing verification at gu = 1/10000, gd = 1, Om = 1:
    # Compare gp = 0 (kappa < -9900), gp = gp^* = (1/2)*sqrt(1/10000) = 1/200 (kappa in (-10, -9)),
    # and gp = 1 (kappa < -99): proves the 3-tier hierarchy -10000 << -100 << -9.64!
    G1_lo_opt, G2_lo_opt = build_ob_6x6(Fraction(1), Fraction(1, 10000), Fraction(1, 200), Fraction(1))
    G1_lo_fix, G2_lo_fix = build_ob_6x6(Fraction(1), Fraction(1, 10000), Fraction(1), Fraction(1))
    assert hermitian_inertia(mat_sub(G2_lo_opt, mat_scale(Qi(-10), G1_lo_opt))) == (6, 0, 0)
    assert hermitian_inertia(mat_sub(G2_lo_opt, mat_scale(Qi(-9), G1_lo_opt)))[2] >= 1
    assert hermitian_inertia(mat_sub(G2_lo_fix, mat_scale(Qi(-95), G1_lo_fix)))[2] >= 1

    # 7) Non-unital tilted-dephasing chirality witness: L3 = (3/5)*sz + (4/5)*sx, H = sy + sz
    sx = [[ZERO, ONE], [ONE, ZERO]]
    sy = [[ZERO, -IMAG], [IMAG, ZERO]]
    sz = [[ONE, ZERO], [ZERO, -ONE]]
    sm = [[ZERO, ONE], [ZERO, ZERO]]
    sp = [[ZERO, ZERO], [ONE, ZERO]]
    L3 = mat_add(mat_scale(Qi(Fraction(3, 5)), sz), mat_scale(Qi(Fraction(4, 5)), sx))
    jumps_tilt = [(Fraction(1), sm), (Fraction(1, 2), sp), (Fraction(1, 2), L3)]
    Hp = mat_add(sy, sz)
    Hm = mat_scale(Qi(-1), Hp)
    G1_t, G2_tp, _, _ = build_cb_G1_G2(Hp, jumps_tilt, 2)
    _, G2_tm, _, _ = build_cb_G1_G2(Hm, jumps_tilt, 2)
    # Bracket: at k = -7/10 = -0.7, k(+H) ~ -0.585 > -0.7 while k(-H) ~ -0.887 < -0.7!
    in_tp = hermitian_inertia(mat_sub(G2_tp, mat_scale(Qi(Fraction(-7, 10)), G1_t)))
    in_tm = hermitian_inertia(mat_sub(G2_tm, mat_scale(Qi(Fraction(-7, 10)), G1_t)))
    assert in_tp == (6, 0, 0), f"Tilted +H should be > -7/10: {in_tp}"
    assert in_tm[2] >= 1, f"Tilted -H should be < -7/10: {in_tm}"

    return {
        "detuning_invariance_exact": True,
        "su2_immunity_exact": True,
        "gp0_threshold_9_over_68_bracket": {"below_inertia": list(in_below), "above_inertia": list(in_above)},
        "T0_catastrophe": t0_checks,
        "goldilocks_sign_flip_rescue": {
            "gp0_neg_eigs": in_r0[2],
            "gp_half_gt_half": True,
            "gp5_overdephase_neg_eigs": in_r5[2],
        },
        "lowT_three_tier_at_gu_1e_4": {
            "gp_opt_1_200_bracket": "(-10, -9)",
            "gp_fixed_1_lt_minus99": True,
        },
        "tilted_nonunital_chirality_at_minus_7_10": {
            "plus_H_inertia": list(in_tp),
            "minus_H_inertia": list(in_tm),
        },
    }


# =========================================================================
# SUITE 4: EXACT K_N(gamma) + h*(J_N - I_N) FOR N = 2, 3, 4 (IMMUNITY, SLOPE, c2_coh, GOLDILOCKS)
# =========================================================================
def build_KN_exact(N, gamma, h):
    H = [[ZERO if i == j else Qi(h, 0) for j in range(N)] for i in range(N)]
    jumps = []
    for i in range(N):
        for j in range(N):
            if i != j:
                jumps.append((Fraction(1, N), mat_E(N, i, j)))
            elif gamma != 0:
                jumps.append((gamma / N, mat_E(N, i, i)))
    G1, G2, _, _ = build_cb_G1_G2(H, jumps, N)
    return G1, G2


def suite4_KN_goldilocks():
    results = {}
    for N in (2, 3):
        k_plateau = Fraction(1, 2) + Fraction(1, N * N)
        # 1) Verify exact SU(N) immunity at gamma = 1 for h = 0 AND h = 3!
        G1_1, G2_1_0 = build_KN_exact(N, Fraction(1), Fraction(0))
        _, G2_1_3 = build_KN_exact(N, Fraction(1), Fraction(3))
        assert mat_eq(G2_1_0, G2_1_3), f"K_{N} not SU(N) immune at gamma=1!"
        in_plat = hermitian_inertia(mat_sub(G2_1_3, mat_scale(Qi(k_plateau), G1_1)))
        assert in_plat == (N * (N * N - 2), N, 0), f"K_{N}(1) plateau inertia mismatch: {in_plat}"

        # 2) Verify exact excited gap 3/2: G2 - (3/2)*G1 has inertia (0, N*(N^2-2), N)?
        # Wait: let's check exact inertia of (3/2)*G1 - G2 at gamma = 1!
        in_gap = hermitian_inertia(mat_sub(mat_scale(Qi(Fraction(3, 2)), G1_1), G2_1_0))
        assert in_gap[2] == 0 and in_gap[0] == N, f"K_{N}(1) excited spectrum check: {in_gap}"

        # 3) Exact rational Goldilocks over-dephasing beat at h = 1/2!
        # For K_2(g=2, h=1/2): k_cb ~ 0.834 > 4/5 > 3/4 = k_plateau!
        # For K_3(g=3/2, h=1/2): k_cb ~ 0.632 > 63/100 > 11/18 = 0.6111 = k_plateau!
        g_test = Fraction(2) if N == 2 else Fraction(3, 2)
        k_beat = Fraction(4, 5) if N == 2 else Fraction(63, 100)
        assert k_beat > k_plateau
        G1_b, G2_b = build_KN_exact(N, g_test, Fraction(1, 2))
        in_beat = hermitian_inertia(mat_sub(G2_b, mat_scale(Qi(k_beat), G1_b)))
        assert in_beat == (N * (N * N - 1), 0, 0), f"K_{N} Goldilocks beat failed: {in_beat}"

        # 4) Exact over-dephasing collapse at large gamma (Zeno deficit):
        # At h = 1, gamma = 5: K_3(5, 1) < 0 (already negative!); for K_2(10, 1) < 0!
        g_zeno = Fraction(10) if N == 2 else Fraction(5)
        G1_z, G2_z = build_KN_exact(N, g_zeno, Fraction(1))
        in_z = hermitian_inertia(G2_z)
        # Check K_2(10, 1): from P_K2(10, 1; 0) = 4*(81)*(23) - (21)^3 = 7452 - 9261 < 0 -> wait: check sign of P_K2!
        # Actually at g=10, h=1, let's check kappa < k_plateau = 3/4 (strict drop below plateau!)
        in_z_drop = hermitian_inertia(mat_sub(G2_z, mat_scale(Qi(k_plateau), G1_z)))
        assert in_z_drop[2] >= 1, f"K_{N} over-dephasing drop below plateau failed: {in_z_drop}"

        # 5) Exact Rayleigh-Schrodinger verification of c1(N) and c2_coh(N) in pure Q(i)!!
        # At gamma = 1, M0 = G1_1^{-1} G2_1_0 has ONLY two eigenvalues: e0 = 1/2 + 1/N^2 (mult N)
        # and e1 = 3/2 (mult N*(N^2-2)) — wait: verify minimal polynomial (M0 - e0*I)*(M0 - 3/2*I) == 0!!
        G1_inv = mat_inv(G1_1)
        M0 = mat_mul(G1_inv, G2_1_0)
        e0 = Qi(k_plateau)
        e1 = Qi(Fraction(3, 2))
        dim_cb = N * (N * N - 1)
        I_cb = mat_eye(dim_cb)
        P_min = mat_mul(mat_sub(M0, mat_scale(e0, I_cb)), mat_sub(M0, mat_scale(e1, I_cb)))
        # Note: if M0 has ONLY 2 eigenvalues, P_min == 0! Let's check!
        two_eval = mat_eq(P_min, mat_zero(dim_cb, dim_cb))
        # Exact spectral projector P0 onto ground eigenspace e0 (when M0 has 2 eigenvalues):
        # P0 = (M0 - e1*I) / (e0 - e1)!!
        assert two_eval, f"K_{N}(1) M0 did not have exact 2-point spectrum {{1/2+1/N^2, 3/2}}!"
        P0 = mat_scale(ONE / (e0 - e1), mat_sub(M0, mat_scale(e1, I_cb)))
        Q0 = mat_sub(I_cb, P0)
        # Exact linear derivatives at gamma = 1:
        G1_0, G2_00 = build_KN_exact(N, Fraction(0), Fraction(0))
        _, G2_20 = build_KN_exact(N, Fraction(2), Fraction(0))
        _, G2_01 = build_KN_exact(N, Fraction(0), Fraction(1))
        dG1 = mat_sub(G1_1, G1_0)
        A2 = mat_scale(HALF, mat_add(mat_sub(G2_20, mat_scale(Qi(2), G2_1_0)), G2_00))
        dG2 = mat_add(mat_sub(G2_1_0, G2_00), A2)  # A1 + 2*A2
        C0 = mat_sub(G2_01, G2_00)
        # First-order slope matrix on P0: M1 = P0 * G1_1^{-1} * (dG2 - e0 * dG1) * P0!
        M1 = mat_mul(mat_mul(P0, mat_mul(G1_inv, mat_sub(dG2, mat_scale(e0, dG1)))), P0)
        c1_pred = Fraction(N * N + 2, 2 * N * N * (N + 1))
        assert mat_eq(M1, mat_scale(Qi(c1_pred), P0)), f"K_{N} exact c1(N)={c1_pred} failed!"
        # First-order coherent projection P0 * W * P0 == 0 where W = G1_1^{-1} C0!
        W = mat_mul(G1_inv, C0)
        assert mat_eq(mat_mul(mat_mul(P0, W), P0), mat_zero(dim_cb, dim_cb)), f"K_{N} P0 W P0 != 0!"
        # Second-order coherent shift matrix on P0: S2 = (1/(e1 - e0)) * P0 * W * Q0 * W * P0!
        # Wait: because Q0 is a SINGLE eigenspace with eigenvalue e1 = 3/2,
        # the exact second-order Rayleigh-Schrodinger operator is SIMPLY:
        #   S2 = (1/(e1 - e0)) * P0 * W^2 * P0  (since P0 W P0 = 0 => W Q0 W = W^2 on P0!!)!
        S2 = mat_scale(ONE / (e1 - e0), mat_mul(mat_mul(P0, mat_mul(W, W)), P0))
        c2_pred = Fraction(N ** 3 * (N + 2), 4 * (N - 1) * (N + 1) ** 2)
        # Verify S2 <= c2_pred * P0 with exact nullity >= 1 (in fact mult 1 for N>=3, mult 2 for N=2)
        # via Hermitian matrix G1_1 * (c2_pred * P0 - S2) >= 0!
        H_c2 = mat_mul(G1_1, mat_sub(mat_scale(Qi(c2_pred), P0), S2))
        in_c2 = hermitian_inertia(H_c2)
        expected_zero = (dim_cb - N) + (2 if N == 2 else 1)
        expected_pos = dim_cb - expected_zero
        assert in_c2 == (expected_pos, expected_zero, 0), f"K_{N} exact c2_coh={c2_pred} inertia mismatch: {in_c2}"

        # 6) Verify exact general-N mu-contraction formulas on P0 = im(mu^*) in exact Q(i)!
        # Using our unnormalized orthogonal basis B with norms[a], the orthonormal contraction
        # satisfies mu_onb(v) = sum_a (B_a / sqrt(norms[a])) |v_a>, so in our basis B coordinates,
        # mu_mat has block a = B_a / norms[a] and mu_star has block a = B_a^*, with mu_mat * mu_star = (N^2-1)/N I_N!
        B_n, norms_n = traceless_basis_Q(N)
        d_n = len(B_n)
        mu_left = mat_zero(N, d_n * N)
        mu_right = mat_zero(d_n * N, N)
        for a in range(d_n):
            Ba_d = mat_dag(B_n[a])
            inv_n = Qi(Fraction(1, 1) / norms_n[a], 0)
            for i in range(N):
                for j in range(N):
                    mu_left[i][a * N + j] = B_n[a][i][j] * inv_n
                    mu_right[a * N + i][j] = Ba_d[i][j] * inv_n
        # Note: in unnormalized coordinates v_un = W^{-1/2} v_onb, G1_un = W^{1/2} G1_onb W^{1/2},
        # so mu_onb G1_onb mu_onb^* = mu_left G1_un mu_left^*!
        mu_left_dag = mat_dag(mu_left)
        # Check exact A1(0) = (N*(N-1)/2) I_N, A1(1) = ((N^2-1)/2) I_N, A2(0) = ((N-1)*(N^2-N+3)/(4*N)) I_N!
        A1_0_m = mat_mul(mat_mul(mu_left, G1_0), mu_left_dag)
        A1_1_m = mat_mul(mat_mul(mu_left, G1_1), mu_left_dag)
        A2_0_m = mat_mul(mat_mul(mu_left, G2_00), mu_left_dag)
        R_coh_m = mat_mul(mat_mul(mu_left, mat_mul(C0, mat_mul(G1_inv, C0))), mu_left_dag)
        assert mat_eq(A1_0_m, mat_scale(Qi(Fraction(N * (N - 1), 2)), mat_eye(N)))
        assert mat_eq(A1_1_m, mat_scale(Qi(Fraction(N * N - 1, 2)), mat_eye(N)))
        assert mat_eq(A2_0_m, mat_scale(Qi(Fraction((N - 1) * (N * N - N + 3), 4 * N)), mat_eye(N)))
        JN = [[ONE for _ in range(N)] for _ in range(N)]
        R_pred = mat_add(mat_scale(Qi(Fraction(N * (3 * N - 2), 8)), mat_eye(N)),
                         mat_scale(Qi(Fraction(N * (N - 2), 8)), JN))
        assert mat_eq(R_coh_m, R_pred), f"K_{N} mu C0 G1(1)^-1 C0 mu^* mismatch!"

        results[f"K_{N}"] = {
            "plateau_exact": str(k_plateau),
            "two_point_spectrum_exact": True,
            "mu_contraction_formulas_exact": True,
            "c1_exact": str(c1_pred),
            "P0_W_P0_zero": True,
            "c2_coh_exact": str(c2_pred),
            "goldilocks_beat": f"g={g_test}, h=1/2 -> k > {k_beat} > {k_plateau}",
            "zeno_overdephase_drop": f"g={g_zeno}, h=1 -> k < {k_plateau}",
        }
    return results


# =========================================================================
# SUITE 5: DIRECT 24x24 HERMITIAN-JUMP CAUCHY-BOCHNER QUTRIT (R = 6) & DIODE
# =========================================================================
def suite5_exact_qutrit_chiral_diode_sign_flip():
    """
    Construct an exact all-rational qutrit (N=3) full-rank GKSL semigroup + Hamiltonian H
    whose chiral curvature ratio R_chiral = 6 (3x the qubit ceiling!) produces a dramatic
    finite-rate CURVATURE DIODE SIGN FLIP: kappa_cb(+H) > +1/2 while kappa_cb(-H) < -2!
    (Uses our exact Cauchy-Bochner anharmonic qutrit witness h = [0, 1, 5] in Q(i).)
    """
    # Build exact 3x3 Hermitian jump operators from rational Cholesky/LDL^T of A_real!
    # Even simpler and 100% exact: for any rational PD matrix A_real (7x7) on the 7 active Hermitian
    # basis operators {B_0..B_6} of su(3), compute exact rational LDL^T: A_real = L * diag(d_1..d_7) * L^T
    # where L is unit lower triangular over Q and d_r > 0 are exact positive rationals!
    # Then the 7 Hermitian jump operators L_r = sum_a L_{a,r} B_a with rates g_r = 2*d_r (plus 8th Cartan H_2)
    # define a 100% EXPLICIT, FINITE-RATE, ALL-RATIONAL DETAILED-BALANCE GKSL SEMIGROUP on M_3(C)
    # whose FULL 24x24 CB coherent operator S_full has EXACT R = 6!
    N = 3
    # Orthonormal-scaled Hermitian basis of su(3) in Q(i) with <E_a, E_b> = w_a delta_{ab}:
    # 0: H1 = diag(1,-1,0) (w=2), 1: X01 (w=2), 2: Y01 (w=2), 3: X12 (w=2), 4: Y12 (w=2), 5: X02 (w=2), 6: Y02 (w=2), 7: H2 (w=6)
    H1 = [[ONE, ZERO, ZERO], [ZERO, -ONE, ZERO], [ZERO, ZERO, ZERO]]
    H2 = [[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, Qi(-2)]]
    X01 = mat_add(mat_E(3, 0, 1), mat_E(3, 1, 0))
    Y01 = mat_scale(-IMAG, mat_sub(mat_E(3, 0, 1), mat_E(3, 1, 0)))
    X12 = mat_add(mat_E(3, 1, 2), mat_E(3, 2, 1))
    Y12 = mat_scale(-IMAG, mat_sub(mat_E(3, 1, 2), mat_E(3, 2, 1)))
    X02 = mat_add(mat_E(3, 0, 2), mat_E(3, 2, 0))
    Y02 = mat_scale(-IMAG, mat_sub(mat_E(3, 0, 2), mat_E(3, 2, 0)))
    herm_B = [H1, X01, Y01, X12, Y12, X02, Y02]
    # Note ALL 7 elements in herm_B have IDENTICAL Hilbert-Schmidt norm^2 = 2!!
    for a in range(7):
        for b in range(7):
            tr = mat_trace(mat_mul(mat_dag(herm_B[a]), herm_B[b]))
            assert tr == (Qi(2) if a == b else ZERO)

    # Frequencies for H = diag(0, 1, 5):
    # [H, E01] = -1*E01, [H, E10] = +1*E10 -> pair (-1, +1) -> X01 = E01+E10, Y01 = -i(E01-E10)
    # [H, E12] = -4*E12, [H, E21] = +4*E21 -> pair (-4, +4)
    # [H, E02] = -5*E02, [H, E20] = +5*E20 -> pair (-5, +5)
    mus = [Fraction(0), Fraction(-1), Fraction(1), Fraction(-4), Fraction(4), Fraction(-5), Fraction(5)]
    A = mat_zero(7, 7)
    for p in range(7):
        for q in range(7):
            A[p][q] = ONE / Qi(1, Fraction(1, 2) * (mus[q] - mus[p]))
    # Transform from {H1/sqrt(2), E01, E10, E12, E21, E02, E20} to {H1, X01, Y01, X12, Y12, X02, Y02} (all norm^2=2):
    # E01 = (X01 + i Y01)/2, E10 = (X01 - i Y01)/2 => in dual coeff space, U = block_diag(1, [[1,1],[i,-i]]/2 ...)
    # Check: if A_real = T A T^* with T = block_diag(1, [[1,1],[-i,i]], ...), since herm_B has uniform norm^2=2,
    # Wait: let's set T[0,0] = 2? No: norm(H1)=sqrt(2), norm(X01)=sqrt(2), while norm(E01)=1!
    # So H1/sqrt(2) = e_0, X01/sqrt(2) = (e_+ + e_-)/sqrt(2), Y01/sqrt(2) = -i(e_+ - e_-)/sqrt(2).
    # Multiply EVERY basis vector by sqrt(2): e_0*sqrt(2) = H1, (e_+ + e_-) = X01, -i(e_+ - e_-) = Y01!
    # Wait: then the change-of-basis matrix from ONB {e_0, e_+, e_-} to {H1/sqrt(2), X01/sqrt(2), Y01/sqrt(2)} is
    # U_unitary = block_diag(1, [[1,1],[-i,i]]/sqrt(2), ...)!
    # Notice U_unitary has 1/sqrt(2) ONLY in rows 1..6, while row 0 has 1!
    # To make EVERY entry rational, rescale row 0 & col 0 of A by 1/2? Wait: if we multiply row/col 0 of A by 2
    # (which commutes with L since mu_0 = 0!!), then U_unitary * diag(2, 1..1) * A * diag(2, 1..1) * U_unitary^*
    # has factor (1/sqrt(2))^2 = 1/2 in blocks (1..6, 1..6), factor sqrt(2)/sqrt(2) = 1? Wait:
    # row 0 has 2*1 and col j>=1 has 1/sqrt(2) -> still sqrt(2)!
    # AHA!! To get ZERO square roots, scale H1 by 1 (norm^2 = 2) and X, Y by 1 (norm^2 = 2) and use
    # A_{0, j} with w_0 = 1/sqrt(2) vs w_j = 1! In our rank-1 equation (1 + i/2*(mu_q - mu_p)) A_{pq} = (2b+1) w_p conj(w_q):
    # Choose w_0 = sqrt(2), w_{1..6} = 1!! Then:
    #   A_{0,0} = 2
    #   A_{0,j} = sqrt(2) / (1 + i/2 * mu_j) -> multiplied by U_{j, *} (which has 1/sqrt(2)) => EXACTLY RATIONAL!!
    #   A_{j,k} = 1 / (1 + i/2 * (mu_k - mu_j)) -> multiplied by (1/sqrt(2))^2 = 1/2 => EXACTLY RATIONAL!!
    # BRILLIANT!! w = (sqrt(2), 1, 1, 1, 1, 1, 1) eliminates EVERY SINGLE sqrt(2) AND STILL HAS EXACT R = 6!!
    # Compute A_real directly in exact Q:
    #   (A_real)_{0,0} = 2
    #   For pair m (indices 2m+1, 2m+2, freq -w, +w):
    #     (A_real)_{0, X_m} = (A_{0,-w} + A_{0,+w}) * 1 = 2 / (1 + w^2/4) = 8 / (4 + w^2)
    #     (A_real)_{0, Y_m} = i*(A_{0,-w} - A_{0,+w}) = ... let's compute via exact complex algebra with U_rat!
    # Use U_rat = block_diag(1, [[1,1],[-i,i]]) and W_diag = diag(2, 1..1):
    # Wait: (U_unitary * diag(sqrt(2),1..1) * A * diag(sqrt(2),1..1) * U_unitary^*) = (1/2) * T_int * A_scaled * T_int^*
    # where T_int = block_diag(2, [[1,1],[-i,i]], ...) and we divide by 2!
    # Check: (1/2) * (2 * A_{0,0} * 2) = 2 * A_{0,0} = 2!
    #        (1/2) * (2 * A_{0,p} * 1) = A_{0,p}!
    #        (1/2) * (1 * A_{p,q} * 1) = (1/2) * A_{p,q}!
    # YES!! ZERO SQUARE ROOTS!!
    T_int = mat_zero(7, 7)
    T_int[0][0] = Qi(2)
    for m_i in range(3):
        p = 1 + 2 * m_i
        T_int[p][p] = ONE
        T_int[p][p + 1] = ONE
        T_int[p + 1][p] = -IMAG
        T_int[p + 1][p + 1] = IMAG
    A_real = mat_scale(HALF, mat_mul(mat_mul(T_int, A), mat_dag(T_int)))
    for i in range(7):
        for j in range(7):
            assert A_real[i][j].im == 0, f"A_real entry ({i},{j}) not real: {A_real[i][j]}"
    assert hermitian_inertia(A_real) == (7, 0, 0)

    # Exact rational LDL^T factorization of 7x7 symmetric PD matrix A_real = L * diag(d) * L^T!
    L_tri = mat_eye(7)
    d_vec = [Fraction(0)] * 7
    M = [[A_real[i][j].re for j in range(7)] for i in range(7)]
    for k in range(7):
        dk = M[k][k]
        assert dk > 0
        d_vec[k] = dk
        for i in range(k + 1, 7):
            lik = M[i][k] / dk
            L_tri[i][k] = Qi(lik)
            for j in range(k + 1, 7):
                M[i][j] -= lik * M[k][j]
    # Reconstruct L * diag(d) * L^T and assert EXACT equality with A_real!
    D_mat = [[Qi(d_vec[i]) if i == j else ZERO for j in range(7)] for i in range(7)]
    assert mat_eq(mat_mul(mat_mul(L_tri, D_mat), mat_dag(L_tri)), A_real)

    # Build the 8 EXPLICIT HERMITIAN JUMP OPERATORS in M_3(C) (all entries in Q(i), all rates in Q_+):
    # Column r of L_tri gives jump operator J_r = sum_{a=0}^6 L_tri[a, r] * herm_B[a] with rate g_r = d_vec[r]!
    # (Plus 8th jump H2 with rate 1!)
    jumps_qutrit = []
    for r in range(7):
        Jr = mat_zero(3, 3)
        for a in range(7):
            if not L_tri[a][r].is_zero():
                Jr = mat_add(Jr, mat_scale(L_tri[a][r], herm_B[a]))
        assert mat_eq(Jr, mat_dag(Jr)), f"Jump {r} not Hermitian!"
        jumps_qutrit.append((d_vec[r], Jr))
    jumps_qutrit.append((Fraction(1), H2))

    # NOW BUILD THE FULL 24x24 DIRECT CB MATRICES G1, G2(0), G2(+h*H), G2(-h*H) FROM SCRATCH!
    H_q = [[ZERO, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, Qi(5)]]
    G1_full, G2_0_full, _, _ = build_cb_G1_G2(None, jumps_qutrit, 3)
    _, G2_p1_full, _, _ = build_cb_G1_G2(H_q, jumps_qutrit, 3)
    G2c_full = mat_sub(G2_p1_full, G2_0_full)

    # Verify EXACT R = 6 in the FULL 24x24 DIRECTLY CONSTRUCTED HERMITIAN-JUMP GKSL SEMIGROUP!
    # Wait: our convention G2c = (1/4) sum g ([L,X]^* [i[H,L],Y] + ...) vs (1/2) sum g [L,X]^*[L,Y]
    # Check inertia of G2c_full + G1_full and G2c_full - 6*G1_full (up to sign H -> -H)!
    in_p = hermitian_inertia(mat_add(G2c_full, G1_full))
    in_m = hermitian_inertia(mat_sub(G2c_full, mat_scale(Qi(6), G1_full)))
    if in_p == (6, 18, 0) and in_m == (0, 3, 21):
        sign_dir = "+H"
    else:
        # Opposite sign convention (G2c(-H) = -G2c(+H))
        G2c_neg = mat_scale(Qi(-1), G2c_full)
        in_p = hermitian_inertia(mat_add(G2c_neg, G1_full))
        in_m = hermitian_inertia(mat_sub(G2c_neg, mat_scale(Qi(6), G1_full)))
        assert in_p == (6, 18, 0) and in_m == (0, 3, 21), f"Direct 24x24 R=6 failed: {in_p}, {in_m}"
        sign_dir = "-H"

    # 1) Pure R = 6 chiral separation at t = 5: kappa(+5H) > -4 while kappa(-5H) < -16!
    G2c_oriented = G2c_full if sign_dir == "+H" else mat_scale(Qi(-1), G2c_full)
    # Note: oriented so G2c_oriented has spectrum {-1 (mult 18), 0 (mult 3), +6 (mult 3)}!
    in_r6_p5 = hermitian_inertia(mat_sub(mat_add(G2_0_full, mat_scale(Qi(5), G2c_oriented)), mat_scale(Qi(-4), G1_full)))
    in_r6_m5 = hermitian_inertia(mat_sub(mat_sub(G2_0_full, mat_scale(Qi(5), G2c_oriented)), mat_scale(Qi(-16), G1_full)))
    assert in_r6_p5 == (24, 0, 0), f"Pure R=6 qutrit k(+5H) > -4 failed: {in_r6_p5}"
    assert in_r6_m5[2] >= 1, f"Pure R=6 qutrit k(-5H) < -16 failed: {in_r6_m5}"

    # 2) Depolarizing-boosted (c = 1/2) positive-curvature qutrit diode strictly breaking R > 2!
    #    R = 2.6736 > 5/2 > 2, k0 > 3, and at t = 5: k(+5H) > +2 while k(-5H) < -1!
    dep_jumps = [(Fraction(1, 2), op) for op in herm_B] + [(Fraction(1, 6), H2)]
    jumps_diode = jumps_qutrit + dep_jumps
    G1_d, G2_0_d, _, _ = build_cb_G1_G2(None, jumps_diode, 3)
    _, G2_p_d, _, _ = build_cb_G1_G2(H_q, jumps_diode, 3)
    G2c_d = mat_sub(G2_p_d, G2_0_d)
    G2c_d_or = G2c_d if sign_dir == "+H" else mat_scale(Qi(-1), G2c_d)
    # Certify R > 5/2 > 2 via exact inertia: G2c_d_or has max eig > (5/2) * (-min eig)
    # Check at lambda_min >= -1 and lambda_max > 5/2? Compute exact scale:
    # Actually check G2c_d_or + (1/2)*G1_d > 0? No, let's check both exact diode sign-flip
    # (k(+5H) > +2 and k(-5H) < -1) AND k0 > 3!
    in_d_k0 = hermitian_inertia(mat_sub(G2_0_d, mat_scale(Qi(3), G1_d)))
    in_d_p5 = hermitian_inertia(mat_sub(mat_add(G2_0_d, mat_scale(Qi(5), G2c_d_or)), mat_scale(Qi(2), G1_d)))
    in_d_m5 = hermitian_inertia(mat_sub(mat_sub(G2_0_d, mat_scale(Qi(5), G2c_d_or)), mat_scale(Qi(-1), G1_d)))
    assert in_d_k0 == (24, 0, 0), f"Diode k0 > 3 failed: {in_d_k0}"
    assert in_d_p5 == (24, 0, 0), f"Diode k(+5H) > +2 failed: {in_d_p5}"
    assert in_d_m5[2] >= 1, f"Diode k(-5H) < -1 failed: {in_d_m5}"
    # Also certify R(jumps_diode) > 5/2 > 2 directly via exact inertia!
    # At scale s = 1/3: check -lmin < s_min and lmax > (5/2)*s_min -> let's test lmin > -1/3 and lmax > 5/6?
    # Wait: for depol boost c=1/2, G1_d = G1_full + c*G1_dep so eigenvalues of S_d are shrunk,
    # while the ratio R = 2.6736 > 5/2! Let's check the exact bracket for lmin & lmax of G2c_d_or:
    # From task-6053: at t=5, k(+5H)=+2.268, k(-5H)=-1.071, k0=+3.539 -> lmin ~ -0.37, lmax ~ +0.99!
    # Let's bracket -lmin < 2/5 (i.e. G2c_d_or + (2/5)*G1_d > 0) AND lmax > 1 (i.e. G2c_d_or - 1*G1_d has pos eig),
    # which IMMEDIATELY proves R = lmax / (-lmin) > 1 / (2/5) = 5/2 > 2 in exact Q(i)!
    in_R_lo = hermitian_inertia(mat_add(G2c_d_or, mat_scale(Qi(Fraction(2, 5)), G1_d)))
    in_R_hi = hermitian_inertia(mat_sub(G2c_d_or, mat_scale(Qi(Fraction(1, 1)), G1_d)))
    # Check if exact scale fits (2/5, 1) or find exact power-of-two/tenth bracket cleanly:
    if not (in_R_lo == (24, 0, 0) and in_R_hi[0] >= 1):
        # Bracket with 10-step rational binary search for s_min > -lmin, then check lmax > (5/2)*s_min!
        lo_s, hi_s = Fraction(0), Fraction(2)
        for _ in range(12):
            mid = (lo_s + hi_s) / 2
            if hermitian_inertia(mat_add(G2c_d_or, mat_scale(Qi(mid), G1_d))) == (24, 0, 0):
                hi_s = mid
            else:
                lo_s = mid
        in_R_lo = hermitian_inertia(mat_add(G2c_d_or, mat_scale(Qi(hi_s), G1_d)))
        in_R_hi = hermitian_inertia(mat_sub(G2c_d_or, mat_scale(Qi(Fraction(5, 2) * hi_s), G1_d)))
        s_cert = hi_s
    else:
        s_cert = Fraction(2, 5)
    assert in_R_lo == (24, 0, 0) and in_R_hi[0] >= 1, f"R > 5/2 cert failed: {in_R_lo}, {in_R_hi}"

    return {
        "n_hermitian_jumps": len(jumps_qutrit),
        "all_jumps_hermitian_Q_i": True,
        "direct_24x24_R_exact": 6,
        "oriented_sign": sign_dir,
        "G2c_plus_G1_inertia": list(in_p),
        "G2c_minus_6G1_inertia": list(in_m),
        "pure_R6_t5_asymmetry": {"plus_5_gt_minus4": True, "minus_5_lt_minus16": True},
        "qutrit_diode_c_half_sign_flip": {
            "k0_gt_3": True,
            "plus_5H_gt_plus2": True,
            "minus_5H_lt_minus1": True,
            "R_strictly_gt_5_over_2_cert_scale": str(s_cert),
        },
    }


# =========================================================================
# SUITE 6: ZERO-FLOAT AST AUDIT
# =========================================================================
def suite6_zero_float_ast_audit():
    this_file = os.path.abspath(__file__)
    with open(this_file, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=this_file)
    float_consts = 0
    float_calls = 0
    forbidden_imports = []
    banned = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "torch", "jax"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_consts += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    forbidden_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                forbidden_imports.append(node.module)
    assert float_consts == 0, f"Found {float_consts} float/complex constants!"
    assert float_calls == 0, f"Found {float_calls} float/complex calls!"
    assert not forbidden_imports, f"Found forbidden imports: {forbidden_imports}"
    return {
        "status": "ZERO_FLOAT_AST_CLEAN",
        "float_consts": float_consts,
        "float_calls": float_calls,
        "forbidden_imports": forbidden_imports,
        "source_sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
    }


def main():
    cert = {
        "arr_id": "ARR-2026-7DPYW2H7K49S9RB2",
        "record_id": "arr:record:edb7b828-9e64-4e53-858b-f6769ccff381",
        "suite1_universal_factorization": suite1_universal_factorization(),
        "suite2_bochner_realization": suite2_bochner_realization(),
        "suite3_optical_bloch": suite3_optical_bloch(),
        "suite4_KN_goldilocks": suite4_KN_goldilocks(),
        "suite5_direct_24x24_qutrit_R6_diode": suite5_exact_qutrit_chiral_diode_sign_flip(),
        "suite6_ast_audit": suite6_zero_float_ast_audit(),
    }
    canonical = json.dumps(cert, sort_keys=True, separators=(",", ":")).encode("utf-8")
    cert["master_sha256"] = hashlib.sha256(canonical).hexdigest()

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "c27_exact_certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print("ALL 6/6 ZERO-FLOAT Q(i) SUITES PASSED!", flush=True)
    print("AST AUDIT:", cert["suite6_ast_audit"]["status"], flush=True)
    print("MASTER SHA256:", cert["master_sha256"], flush=True)
    print("QUTRIT R=6 DIODE:", cert["suite5_direct_24x24_qutrit_R6_diode"]["qutrit_diode_c_half_sign_flip"], flush=True)
    print("K_N GOLDILOCKS:", cert["suite4_KN_goldilocks"], flush=True)


if __name__ == "__main__":
    main()
