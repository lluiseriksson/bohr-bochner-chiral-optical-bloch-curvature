#!/usr/bin/env python3
"""
reproduce_numerics.py — Reproduces every floating-point benchmark and out-of-sample
numerical estimate reported in ARR-2026-7DPYW2H7K49S9RB2 (Tables 1–2, Remarks 3.2 & 4.2).
All exact theorems/witnesses are independently certified in verify/verify_zero_float.py.
"""
import os
import sys
import numpy as np
import scipy.linalg as la

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from generate_figures import k_ob, build_KN_evaluator, build_qutrit_curves


def reproduce_all():
    print("=== 1. QUTRIT DIODE BENCHMARKS (TABLE 1 & FIG. 1b) ===", flush=True)
    ts, k_pure, k_boost = build_qutrit_curves()
    idx0 = int(np.argmin(np.abs(ts - 0.0)))
    idxp5 = int(np.argmin(np.abs(ts - 5.0)))
    idxm5 = int(np.argmin(np.abs(ts + 5.0)))
    print(f"Pure R=6 qutrit: k(0)={k_pure[idx0]:.4f}, k(+5)={k_pure[idxp5]:.4f}, k(-5)={k_pure[idxm5]:.4f}", flush=True)
    print(f"Boosted c=1/2 diode: k(0)={k_boost[idx0]:.4f}, k(+5)={k_boost[idxp5]:.4f}, k(-5)={k_boost[idxm5]:.4f}", flush=True)

    print("\n=== 2. OPTICAL BLOCH BENCHMARKS (REMARK 4.2 & FIG. 2a) ===", flush=True)
    lo, hi = 0.05, 3.0
    for _ in range(40):
        m1 = lo + 0.38196601125 * (hi - lo)
        m2 = hi - 0.38196601125 * (hi - lo)
        if k_ob(1.0, 0.25, m1, 1.0) > k_ob(1.0, 0.25, m2, 1.0):
            hi = m2
        else:
            lo = m1
    gp_star = 0.5 * (lo + hi)
    print(f"gu=1/4, gd=1, Om=1: k(0)={k_ob(1.0, 0.25, 0.0, 1.0):.4f}, k(0.5)={k_ob(1.0, 0.25, 0.5, 1.0):.4f}, "
          f"peak gp_*={gp_star:.4f} -> k_*={k_ob(1.0, 0.25, gp_star, 1.0):.4f}, k(5)={k_ob(1.0, 0.25, 5.0, 1.0):.4f}", flush=True)

    print("\n=== 3. K_N(gamma, h=1/2) EXACT PEAKS FOR N = 2, 3, 4, 5 (TABLE 2 & FIG. 2b) ===", flush=True)
    for N in (2, 3, 4, 5):
        ev_k = build_KN_evaluator(N)
        lo, hi = 1.0, 4.0
        for _ in range(40):
            m1 = lo + 0.38196601125 * (hi - lo)
            m2 = hi - 0.38196601125 * (hi - lo)
            if ev_k(m1, 0.5) > ev_k(m2, 0.5):
                hi = m2
            else:
                lo = m1
        gs = 0.5 * (lo + hi)
        ks = ev_k(gs, 0.5)
        k_plat = 0.5 + 1.0 / (N * N)
        print(f"K_{N}: plateau={k_plat:.6f}, peak gamma_*={gs:.6f}, kappa_*={ks:.6f} (gain={ks - k_plat:+.6f})", flush=True)

    print("\n=== 4. WEYL-HEISENBERG N=3 NUMERICAL OPTIMIZATION (REMARK 3.2) ===", flush=True)
    w3 = np.exp(2j * np.pi / 3)
    X3 = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=complex)
    Z3 = np.diag([1.0, w3, w3**2])
    wh3 = [np.linalg.matrix_power(X3, a) @ np.linalg.matrix_power(Z3, b) / np.sqrt(3)
           for a in range(3) for b in range(3) if not (a == 0 and b == 0)]
    H_basis = []
    for i in range(3):
        for j in range(i + 1, 3):
            E1 = np.zeros((3, 3), dtype=complex); E1[i, j] = E1[j, i] = 1.0
            E2 = np.zeros((3, 3), dtype=complex); E2[i, j] = -1j; E2[j, i] = 1j
            H_basis += [E1, E2]
    H_basis += [np.diag([1., -1., 0.]), np.diag([1., 1., -2.])]
    D_basis = np.zeros((8, 8, 8), dtype=complex)
    for k, Hk in enumerate(H_basis):
        for b_i in range(8):
            Y = 1j * (Hk @ wh3[b_i] - wh3[b_i] @ Hk)
            for a_i in range(8):
                D_basis[k, a_i, b_i] = np.trace(wh3[a_i].conj().T @ Y)
    pairs3 = [(0, 1), (2, 5), (3, 7), (4, 6)]
    rng = np.random.default_rng(77)
    for sym in (True, False):
        best_R = 1.0
        for _ in range(12):
            a = rng.normal(0, 2.0, size=4 if sym else 8)
            h = rng.normal(0, 1.0, size=8)
            for t in range(1, 300):
                alpha = np.zeros(8)
                if sym:
                    for k, (i, j) in enumerate(pairs3):
                        alpha[i] = alpha[j] = a[k]
                else:
                    alpha = a.copy()
                alpha = np.clip(alpha, -10, 10)
                D = np.tensordot(h, D_basis, axes=(0, 0))
                sh = np.sinh(alpha[:, None] - alpha[None, :])
                ch = np.cosh(alpha[:, None] - alpha[None, :])
                S = 0.5 * (-sh * D + (-sh * D).conj().T)
                eigs, vecs = la.eigh(S)
                lmin, lmax = eigs[0], eigs[-1]
                if lmin >= -1e-12 or lmax <= 1e-12:
                    break
                R = lmax / (-lmin)
                if R > best_R:
                    best_R = R
                beta = 60.0 / max(lmax, -lmin)
                wmax = np.exp(np.clip(beta * (eigs - lmax), -60, 0)); wmax /= np.sum(wmax)
                wmin = np.exp(np.clip(beta * (lmin - eigs), -60, 0)); wmin /= np.sum(wmin)
                P = (vecs * (wmax / lmax + wmin / (-lmin))) @ vecs.conj().T
                gh = np.array([np.real(np.sum(P.conj() * (-sh * D_basis[k]))) for k in range(8)])
                M_ch = -ch * D
                g_alpha = np.real(np.sum(P.conj() * M_ch, axis=1) - np.sum(P.conj() * M_ch, axis=0))
                ga = np.array([g_alpha[i] + g_alpha[j] for i, j in pairs3]) if sym else g_alpha
                lr = 0.08 * (0.997**t)
                if np.linalg.norm(ga) > 1e-12:
                    a += lr * ga / np.linalg.norm(ga)
                if np.linalg.norm(gh) > 1e-12:
                    h += lr * gh / np.linalg.norm(gh); h /= np.linalg.norm(h)
        print(f"WH N=3 (symmetric={sym}): best numerical R = {best_R:.4f}", flush=True)


if __name__ == "__main__":
    reproduce_all()
