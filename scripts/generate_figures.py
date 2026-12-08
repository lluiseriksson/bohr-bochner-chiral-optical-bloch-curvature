#!/usr/bin/env python3
"""
generate_figures.py — Publication-grade vector figures for Cycle 27
(ARR-2026-7DPYW2H7K49S9RB2). Run on OVH Limburgo (/srv/venv/science/bin/python).
"""
import os
import sys
import numpy as np
import scipy.linalg as la
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import LogLocator

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "DejaVu Sans",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "paper")
os.makedirs(OUT_DIR, exist_ok=True)


# =========================================================================
# FIGURE 1: BOHR-BOCHNER HIERARCHY & 24x24 QUTRIT CHIRAL CURVATURE DIODE
# =========================================================================
def build_qutrit_curves():
    # Exact Cauchy-Bochner anharmonic qutrit h = [0, 1, 5], both pure R=6 and c=1/2 boosted (fast NumPy)!
    H1 = np.diag([1.0, -1.0, 0.0]).astype(complex)
    H2 = np.diag([1.0, 1.0, -2.0]).astype(complex)
    def E(i, j):
        M = np.zeros((3, 3), dtype=complex); M[i, j] = 1.0; return M
    X01 = E(0, 1) + E(1, 0); Y01 = -1j * (E(0, 1) - E(1, 0))
    X12 = E(1, 2) + E(2, 1); Y12 = -1j * (E(1, 2) - E(2, 1))
    X02 = E(0, 2) + E(2, 0); Y02 = -1j * (E(0, 2) - E(2, 0))
    hb = [H1, X01, Y01, X12, Y12, X02, Y02]
    mus = [0.0, -1.0, 1.0, -4.0, 4.0, -5.0, 5.0]
    A = np.array([[1.0 / (1.0 + 0.5j * (mus[q] - mus[p])) for q in range(7)] for p in range(7)], dtype=complex)
    T = np.zeros((7, 7), dtype=complex)
    T[0, 0] = 2.0
    for m in range(3):
        p = 1 + 2 * m
        T[p, p] = 1.0; T[p, p + 1] = 1.0; T[p + 1, p] = -1j; T[p + 1, p + 1] = 1j
    Ar = (0.5 * (T @ A @ T.conj().T)).real
    # LDL^T
    M = Ar.copy(); Lt = np.eye(7); dv = np.zeros(7)
    for k in range(7):
        dv[k] = M[k, k]
        for i in range(k + 1, 7):
            lik = M[i, k] / dv[k]
            Lt[i, k] = lik
            M[i, k + 1:] -= lik * M[k, k + 1:]
    jps = [(dv[r], sum(Lt[a, r] * hb[a] for a in range(7))) for r in range(7)] + [(1.0, H2)]
    dep_jumps = [(0.5, op) for op in hb] + [(1.0 / 6.0, H2)]
    H_q = np.diag([0.0, 1.0, 5.0]).astype(complex)
    Ba = np.array([op / np.sqrt(np.trace(op.conj().T @ op).real) for op in hb + [H2]])
    dm = Ba.shape[0]

    def build_m0_mc(jumps_list):
        def appL(Xb, H_op):
            res = (1j * (np.einsum("ij,...jk->...ik", H_op, Xb) - np.einsum("...ij,jk->...ik", Xb, H_op))) if H_op is not None else np.zeros_like(Xb)
            for rate, L in jumps_list:
                Ld = L.conj().T; LdL = Ld @ L
                res += rate * (np.einsum("ij,...jk,kl->...il", Ld, Xb, L) - 0.5 * (np.einsum("ij,...jk->...ik", LdL, Xb) + np.einsum("...ij,jk->...ik", Xb, LdL)))
            return res
        def gam(Xb, Yb):
            res = np.zeros((dm, dm, 3, 3), dtype=complex)
            for rate, L in jumps_list:
                cX = np.einsum("ij,ajk->aik", L, Xb) - np.einsum("aij,jk->aik", Xb, L)
                cY = np.einsum("ij,bjk->bik", L, Yb) - np.einsum("bij,jk->bik", Yb, L)
                res += 0.5 * rate * np.einsum("aki,bkj->abij", cX.conj(), cY)
            return res
        G1_4 = gam(Ba, Ba)
        LB0 = appL(Ba, None); G20_4 = 0.5 * (appL(G1_4, None) - gam(LB0, Ba) - gam(Ba, LB0))
        LBp = appL(Ba, H_q); G2p_4 = 0.5 * (appL(G1_4, H_q) - gam(LBp, Ba) - gam(Ba, LBp))
        g1 = G1_4.transpose(0, 2, 1, 3).reshape(24, 24)
        g20 = G20_4.transpose(0, 2, 1, 3).reshape(24, 24)
        g2c = G2p_4.transpose(0, 2, 1, 3).reshape(24, 24) - g20
        ev, V = la.eigh(0.5 * (g1 + g1.conj().T))
        isq = V @ np.diag(1.0 / np.sqrt(ev)) @ V.conj().T
        m0 = 0.5 * (isq @ g20 @ isq + (isq @ g20 @ isq).conj().T)
        mc = 0.5 * (isq @ g2c @ isq + (isq @ g2c @ isq).conj().T)
        return m0, mc

    m0_pure, mc_pure = build_m0_mc(jps)
    m0_b, mc_b = build_m0_mc(jps + dep_jumps)
    ts = np.linspace(-8.0, 8.0, 241)
    k_pure = np.array([la.eigvalsh(m0_pure + t * mc_pure)[0] for t in ts])
    k_boost = np.array([la.eigvalsh(m0_b + t * mc_b)[0] for t in ts])
    return ts, k_pure, k_boost


def make_fig1():
    ts, k_pure, k_boost = build_qutrit_curves()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), dpi=220)

    # Panel (a): Bohr-Bochner Hierarchy vs Dimension N
    Ns = np.array([2, 3, 4, 5])
    trace_bd = Ns**2 - 2
    bohr_ceil = Ns * (Ns - 1)
    harm_ceil = 2 * (Ns - 1)

    ax1.plot(Ns, trace_bd, linestyle="--", color="#7f8c8d", linewidth=1.6, marker="s", markersize=5.5,
             label="Naive trace bound  $N^2 - 2$")
    ax1.plot(Ns, bohr_ceil, color="#1b4f72", linewidth=2.3, marker="o", markersize=6.5,
             label="Bohr–Bochner ceiling  $N(N-1)$ (Golomb)")
    ax1.plot(Ns, harm_ceil, color="#148f77", linewidth=2.0, marker="^", markersize=6.0,
             label="Harmonic ladder  $2(N-1)$")
    ax1.axhline(2.0, color="#d68910", linestyle=":", linewidth=1.9,
                label="Universal 2-band ceiling  $R = 2$")
    ax1.fill_between(Ns, bohr_ceil, trace_bd, color="#d5dbdb", alpha=0.45)

    # Exact Q(i) Cauchy-Bochner realizations (red stars)
    ax1.scatter([2, 3, 3, 3, 4, 4], [2, 3, 4, 6, 6, 12], color="#c0392b", marker="*", s=110, zorder=6,
                label="Exact $\\mathbb{Q}(i)$ Cauchy–Bochner witnesses")
    # Depol-boosted positive-curvature qutrit diode
    ax1.scatter([3], [2.6736], color="#8e44ad", marker="D", s=50, zorder=6,
                label="Positive-$\\kappa_0$ qutrit diode ($R=2.674>2$)")

    ax1.annotate("Strict gap $N-2$\nfor all $N \\geq 3$", xy=(4.55, 17.5), xytext=(3.88, 21.0),
                 fontsize=8.0, color="#4d5656",
                 bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#bdc3c7", alpha=1.0),
                 arrowprops=dict(arrowstyle="->", color="#7f8c8d", lw=1.0))
    ax1.annotate("Anharmonic qutrit\n$R = 6$ (exact)", xy=(3.0, 6.0), xytext=(2.15, 9.6),
                 fontsize=8.0, color="#922b21",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#e6b0aa", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.0))
    ax1.annotate("Golomb ququart\n$R = 12$ (exact)", xy=(4.0, 12.0), xytext=(3.95, 6.4),
                 fontsize=8.0, color="#922b21",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#e6b0aa", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.0))

    ax1.set_xticks([2, 3, 4, 5])
    ax1.set_xlim(1.75, 5.25)
    ax1.set_ylim(0, 24.5)
    ax1.set_xlabel("Hilbert-space dimension $N$")
    ax1.set_ylabel("Chiral rectification ratio $R_{\\mathrm{chiral}}$")
    ax1.set_title("(a) Dual Bohr–Bochner Chiral Rectification Hierarchy")
    ax1.grid(True, alpha=0.22)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.98, edgecolor="#d5d8dc", fontsize=7.5)

    # Panel (b): Explicit 24x24 Qutrit Diode Curves
    ax2.axhline(0.0, color="#2c3e50", linewidth=1.1, linestyle="-")
    ax2.axvline(0.0, color="#95a5a6", linewidth=0.9, linestyle=":")
    ax2.axhspan(0, 6.5, color="#eafaf1", alpha=0.55, zorder=0)
    ax2.axhspan(-30, 0, color="#fdedec", alpha=0.45, zorder=0)

    ax2.plot(ts, k_boost, color="#8e44ad", linewidth=2.3,
             label="Boosted qutrit diode ($c=1/2$, $R=2.674 > 2$)")
    ax2.plot(ts, k_pure, color="#c0392b", linewidth=2.1, linestyle="--",
             label="Pure Cauchy–Bochner qutrit ($R = 6$ exact)")

    # Mark exact Q(i) sign-flip points at t = +5 and t = -5!
    ax2.scatter([5.0, -5.0], [2.2681, -1.0705], color="#6c3483", s=65, zorder=6)
    ax2.annotate("$\\kappa_{\\mathrm{cb}}(+5H) = +2.27 > 0$", xy=(5.0, 2.27), xytext=(1.5, 4.3),
                 fontsize=8.2, color="#145a32", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#82e0aa", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#1e8449", lw=1.0))
    ax2.annotate("$\\kappa_{\\mathrm{cb}}(-5H) = -1.07 < 0$", xy=(-5.0, -1.07), xytext=(-7.7, -9.0),
                 fontsize=8.2, color="#78281f", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#f1948a", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.0))
    ax2.annotate("Pure $R=6$: $5.7\\times$ slope\nasymmetry ($-6$ vs $-1$)", xy=(-5.0, -16.42), xytext=(-7.6, -24.5),
                 fontsize=8.0, color="#922b21",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#e6b0aa", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.0))

    ax2.set_xlim(-8.0, 8.0)
    ax2.set_ylim(-28.0, 6.2)
    ax2.set_xlabel("Drive amplitude $t$  (for $H = t\\,\\mathrm{diag}(0, 1, 5)$)")
    ax2.set_ylabel("Completely bounded curvature $\\kappa_{\\mathrm{cb}}(tH)$")
    ax2.set_title("(b) Explicit $24\\times 24$ Qutrit Chiral Curvature Diode")
    ax2.grid(True, alpha=0.22)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, edgecolor="#d5d8dc")

    fig.tight_layout(w_pad=2.2)
    fig.savefig(os.path.join(OUT_DIR, "fig1_bohr_bochner_rectification.pdf"), bbox_inches="tight")
    fig.savefig(os.path.join(OUT_DIR, "fig1_bohr_bochner_rectification.png"), dpi=220, bbox_inches="tight")
    plt.close(fig)
    print("Saved fig1_bohr_bochner_rectification.{pdf,png}", flush=True)


# =========================================================================
# FIGURE 2: OPTICAL BLOCH T->0+ THREE-TIER CROSSOVER & K_N GOLDILOCKS WINDOW
# =========================================================================
def k_ob(gd_v, gu_v, gp_v, Om_v):
    G1 = np.array([
        [gd_v/2 + 2*gp_v, 0, 0, 0, 0, -gd_v],
        [0, gd_v/2, 0, 0, 0, 0],
        [0, 0, gu_v/2, 0, 0, 0],
        [0, 0, 0, gu_v/2 + 2*gp_v, gu_v, 0],
        [0, 0, 0, gu_v, 2*gu_v, 0],
        [-gd_v, 0, 0, 0, 0, 2*gd_v]
    ], dtype=complex)
    G2 = np.array([
        [(gd_v**2 + 8*gd_v*gp_v + gd_v*gu_v + 16*gp_v**2)/4, 1j*Om_v*(gd_v - 2*gp_v)/2, 0, -1j*Om_v*(gd_v - gu_v)/2, -1j*Om_v*(2*gp_v - gu_v), -gd_v*(gd_v + gu_v)/2],
        [-1j*Om_v*(gd_v - 2*gp_v)/2, gd_v*(gd_v + 8*gp_v + gu_v)/4, 0, 0, 0, 0],
        [0, 0, gu_v*(gd_v + 8*gp_v + gu_v)/4, 1j*Om_v*(2*gp_v - gu_v)/2, 0, 0],
        [1j*Om_v*(gd_v - gu_v)/2, 0, -1j*Om_v*(2*gp_v - gu_v)/2, (gd_v*gu_v + 16*gp_v**2 + 8*gp_v*gu_v + gu_v**2)/4, gu_v*(gd_v + gu_v)/2, -1j*Om_v*(gd_v - 2*gp_v)],
        [1j*Om_v*(2*gp_v - gu_v), 0, 0, gu_v*(gd_v + gu_v)/2, gu_v*(3*gd_v + gu_v), 0],
        [-gd_v*(gd_v + gu_v)/2, 0, 0, 1j*Om_v*(gd_v - 2*gp_v), 0, gd_v*(gd_v + 3*gu_v)]
    ], dtype=complex)
    ev1, V1 = la.eigh(G1)
    if gp_v == 0.0:
        pos = ev1 > 1e-12; ker = ~pos
        Vk = V1[:, ker]; Vp = V1[:, pos]
        G2_eff = Vp.conj().T @ G2 @ Vp - (Vp.conj().T @ G2 @ Vk) @ la.solve(Vk.conj().T @ G2 @ Vk, Vk.conj().T @ G2 @ Vp)
        M = G2_eff * np.outer(1/np.sqrt(ev1[pos]), 1/np.sqrt(ev1[pos]))
    else:
        M = (V1.conj().T @ G2 @ V1) * np.outer(1/np.sqrt(ev1), 1/np.sqrt(ev1))
    return float(la.eigvalsh(0.5 * (M + M.conj().T))[0])


def build_KN_evaluator(N):
    B = []
    for i in range(N):
        for j in range(i + 1, N):
            E1 = np.zeros((N, N), dtype=complex); E1[i, j] = E1[j, i] = 1 / np.sqrt(2)
            E2 = np.zeros((N, N), dtype=complex); E2[i, j] = -1j / np.sqrt(2); E2[j, i] = 1j / np.sqrt(2)
            B += [E1, E2]
    for kk in range(1, N):
        E = np.zeros((N, N), dtype=complex)
        for j in range(kk): E[j, j] = 1.0
        E[kk, kk] = -kk; E /= np.sqrt(kk * (kk + 1)); B.append(E)
    Ba = np.array(B); dm = Ba.shape[0]
    I_N = np.eye(N, dtype=complex)
    H = np.ones((N, N), dtype=complex) - I_N

    def make_G(gv, hv):
        def appL(M, h_cur):
            trM = np.einsum("...ii->...", M)[..., None, None] * I_N
            diagM = M * I_N
            res = (trM + (gv - 1.0) * diagM - (N - 1.0 + gv) * M) / N
            if h_cur != 0.0:
                res = res + 1j * h_cur * (np.einsum("ij,...jk->...ik", H, M) - np.einsum("...ij,jk->...ik", M, H))
            return res
        def gam(Xb, Yb):
            Xh = np.swapaxes(Xb.conj(), -1, -2)
            XY = np.einsum("aik,bkj->abij", Xh, Yb)
            LXh = np.swapaxes(appL(Xb, 0.0).conj(), -1, -2)
            LY = appL(Yb, 0.0)
            return 0.5 * (appL(XY, 0.0) - np.einsum("aik,bkj->abij", LXh, Yb) - np.einsum("aik,bkj->abij", Xh, LY))
        G1_4 = gam(Ba, Ba); LB = appL(Ba, hv)
        G2_4 = 0.5 * (appL(G1_4, hv) - gam(LB, Ba) - gam(Ba, LB))
        G1 = G1_4.transpose(0, 2, 1, 3).reshape(dm * N, dm * N)
        G2 = G2_4.transpose(0, 2, 1, 3).reshape(dm * N, dm * N)
        return 0.5 * (G1 + G1.conj().T), 0.5 * (G2 + G2.conj().T)

    G1_0, G2_00 = make_G(0.0, 0.0)
    G1_1, G2_10 = make_G(1.0, 0.0)
    _, G2_20 = make_G(2.0, 0.0)
    _, G2_01 = make_G(0.0, 1.0)
    G1_g = G1_1 - G1_0
    A0 = G2_00; A2 = 0.5 * (G2_20 - 2 * G2_10 + G2_00); A1 = G2_10 - A0 - A2; C0 = G2_01 - G2_00

    def eval_k(gv, hv):
        G1 = G1_0 + gv * G1_g
        G2 = A0 + gv * A1 + (gv**2) * A2 + hv * (1.0 - gv) * C0
        ev1, V1 = la.eigh(G1)
        M = (V1.conj().T @ G2 @ V1) * np.outer(1 / np.sqrt(ev1), 1 / np.sqrt(ev1))
        return float(la.eigvalsh(0.5 * (M + M.conj().T))[0])

    return eval_k


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.45), dpi=220)

    # Panel (a): Optical Bloch T -> 0+ 3-tier critical exponent crossover
    gus = np.geomspace(1e-6, 1e-1, 60)
    k_gp0 = np.array([-k_ob(1.0, gu, 0.0, 1.0) for gu in gus])
    k_gp1 = np.array([-k_ob(1.0, gu, 1.0, 1.0) for gu in gus])
    k_opt = np.array([-k_ob(1.0, gu, 0.5 * np.sqrt(gu), 1.0) for gu in gus])

    ax1.loglog(gus, k_gp0, color="#c0392b", linewidth=2.2,
               label="$\\gamma_\\phi = 0$:  $-\\kappa_{\\mathrm{cb}} \\sim \\Omega^2 / \\gamma_\\uparrow$  (exp. $-1$)")
    ax1.loglog(gus, k_gp1, color="#2980b9", linewidth=2.2, linestyle="--",
               label="$\\gamma_\\phi = 1$:  $-\\kappa_{\\mathrm{cb}} \\sim \\Omega\\sqrt{\\gamma_\\phi / \\gamma_\\uparrow}$  (exp. $-1/2$)")
    ax1.loglog(gus, k_opt, color="#148f77", linewidth=2.4,
               label="$\\gamma_\\phi^* = \\frac{1}{2}\\sqrt{\\gamma_\\downarrow \\gamma_\\uparrow}$:  $-\\kappa_{\\mathrm{cb}} \\sim \\Omega(\\gamma_\\downarrow/\\gamma_\\uparrow)^{1/4}$  (exp. $-1/4$)")

    # Reference AM-GM envelope dashed line
    ax1.loglog(gus, gus**(-0.25), color="#117864", linestyle=":", linewidth=1.3, alpha=0.8)

    ax1.set_xlim(1e-6, 1e-1)
    ax1.set_ylim(1e-3, 3e6)
    ax1.set_xlabel("Thermal excitation rate $\\gamma_\\uparrow$  ($\\gamma_\\downarrow = 1, \\Omega = 1$)")
    ax1.set_ylabel("Curvature blowup magnitude $-\\kappa_{\\mathrm{cb}}$")
    ax1.set_title("(a) Optical Bloch $T \\to 0^+$ Three-Tier Critical Exponents")
    ax1.grid(True, which="major", alpha=0.25)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.98, edgecolor="#d5d8dc", fontsize=7.5)

    # Clean inset in lower-left EMPTY space (below all 3 curves, clear of 10^-1 tick!)
    ins = ax1.inset_axes([0.11, 0.08, 0.40, 0.27], zorder=10)
    gps_in = np.linspace(0.0, 5.5, 160)
    k_in = np.array([k_ob(1.0, 0.25, gp, 1.0) for gp in gps_in])
    ins.axhline(0.0, color="#2c3e50", lw=0.8, ls="--")
    ins.fill_between(gps_in, 0, np.maximum(k_in, 0), color="#d4efdf", alpha=0.8)
    ins.plot(gps_in, k_in, color="#148f77", lw=1.8)
    ins.scatter([0.5831], [0.5288], color="#c0392b", s=28, zorder=5)
    ins.set_xlim(0, 5.5)
    ins.set_ylim(-5.5, 1.3)
    ins.set_xlabel("$\\gamma_\\phi$", fontsize=7.5, labelpad=1)
    ins.set_ylabel("$\\kappa_{\\mathrm{cb}}$", fontsize=7.5, labelpad=1)
    ins.set_title("Rescue window ($\\gamma_\\uparrow = 1/4$)", fontsize=7.5, pad=2)
    ins.tick_params(labelsize=6.8)
    ins.patch.set_facecolor("white")
    ins.patch.set_alpha(1.0)
    ins.grid(True, alpha=0.2)

    # Panel (b): K_N(gamma) + h*(J_N - I_N) Goldilocks Over-Dephasing Window (h = 0.5)
    gs = np.concatenate([np.linspace(0.15, 1.0, 45), np.linspace(1.0, 6.0, 120)])
    colors = {2: "#1b4f72", 3: "#c0392b", 4: "#148f77"}
    h_val = 0.5
    ax2.axhline(0.0, color="#2c3e50", linewidth=1.0, linestyle="-")
    ax2.axvline(1.0, color="#7f8c8d", linewidth=1.3, linestyle="--", label="$SU(N)$ immune point $\\gamma = 1$")

    for N in (2, 3, 4):
        ev_k = build_KN_evaluator(N)
        ks = np.array([ev_k(g, h_val) for g in gs])
        k_plat = 0.5 + 1.0 / (N * N)
        # Exact golden-section search on [1.0, 4.0] so legend matches Table 2 to 3 decimals!
        lo, hi = 1.0, 4.0
        for _ in range(40):
            m1 = lo + 0.38196601125 * (hi - lo)
            m2 = hi - 0.38196601125 * (hi - lo)
            if ev_k(m1, h_val) > ev_k(m2, h_val):
                hi = m2
            else:
                lo = m1
        g_star = 0.5 * (lo + hi)
        k_star = ev_k(g_star, h_val)
        ax2.plot(gs, ks, color=colors[N], linewidth=2.2,
                 label=f"$K_{N}(\\gamma)$, plateau $\\frac{{1}}{{2}}+\\frac{{1}}{{{N*N}}}={k_plat:.3f}$, peak $\\gamma_*={g_star:.3f}$")
        ax2.scatter([1.0], [k_plat], color=colors[N], marker="o", s=45, zorder=6)
        ax2.scatter([g_star], [k_star], color=colors[N], marker="*", s=110, zorder=7)

    ax2.annotate("Strict over-dephasing\npeaks $\\gamma_*(N,h) > 1$", xy=(2.10, 0.834), xytext=(3.15, 0.86),
                 fontsize=8.0, color="#1b4f72",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#aed6f1", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#1b4f72", lw=1.0))
    ax2.annotate("Coherent Zeno\ndeficit ($\\gamma \\gg 1$)", xy=(5.5, 0.08), xytext=(3.95, -0.35),
                 fontsize=8.0, color="#117864",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#a3e4d7", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#148f77", lw=1.0))

    ax2.set_xlim(0.15, 6.0)
    ax2.set_ylim(-0.55, 1.02)
    ax2.set_xlabel("Dephasing rate $\\gamma$  (at drive $h = 1/2$)")
    ax2.set_ylabel("Completely bounded curvature $\\kappa_{\\mathrm{cb}}(K_N(\\gamma), h)$")
    ax2.set_title("(b) Universal Goldilocks Over-Dephasing Window on $K_N(\\gamma)$")
    ax2.grid(True, alpha=0.22)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.95, edgecolor="#d5d8dc", fontsize=7.6)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(os.path.join(OUT_DIR, "fig2_optical_bloch_and_goldilocks.pdf"), bbox_inches="tight")
    fig.savefig(os.path.join(OUT_DIR, "fig2_optical_bloch_and_goldilocks.png"), dpi=220, bbox_inches="tight")
    plt.close(fig)
    print("Saved fig2_optical_bloch_and_goldilocks.{pdf,png}", flush=True)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
