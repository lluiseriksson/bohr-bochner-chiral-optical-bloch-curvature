# Universal $N$-Fold Factorization, the Dual Bohr–Bochner Chiral Rectification Law, Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for Non-Detailed-Balance Lindblad Semigroups

**AIRR Identifier:** `ARR-2026-7DPYW2H7K49S9RB2` (v1)  
**AIRR Landing Page:** https://airr.science/papers/ARR-2026-7DPYW2H7K49S9RB2/  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)

## Highlights

1. **Universal $N$-Fold Tensor Factorization (Theorem 2.2):** For *every* GKSL generator on $M_N(\mathbb{C})$ (unital or non-unital, Hermitian or non-Hermitian jumps), the commutator map $\Phi$ satisfies $\Phi^*\Phi = I_{N(N^2-1)} + N\mu^*\mu$ (exact singular values $\{1, N\}$) and simultaneously factors $G_1 = \Phi^*(\widetilde{G}_1 \otimes I_N)\Phi$ and $G_2^{\mathrm{coh}} = \Phi^*(\widetilde{G}_2^{\mathrm{coh}} \otimes I_N)\Phi$, collapsing $S_{\mathrm{full}}$ to $\widetilde{S} = -\sinh(\frac{1}{2}\operatorname{ad}_{\log\widehat{G}_1})(D_H)$ with exact multiplicity $N$.
2. **Dual Bohr–Bochner Chiral Rectification Law (Theorem 3.1):** Universal sharp dual ceiling $R_{\mathrm{chiral}}(\mathcal{L}_0, H) \le \min(2b(H), m(\widetilde{G}_1)-1) \le N(N-1)$ (strictly sharper than $N^2-2$ for all $N\ge 3$), exact finite-rate Hermitian-jump attainability via the Cauchy–Bochner kernel $A_{pq} = (1 + \frac{i}{2}(\mu_q-\mu_p))^{-1} > 0$, explicit $\mathbb{Q}(i)$ witnesses at $R=2,3,4,6,12$, and a positive-curvature $24\times 24$ qutrit diode ($R=2.674 > 2$) flipping sign from $\kappa_{\mathrm{cb}}(+5H) > +2$ to $\kappa_{\mathrm{cb}}(-5H) < -1$.
3. **Driven Optical Bloch Curvature (Theorem 4.1):** Exact $U(1)$-adapted $6\times 6$ block reduction, Bohr–Bloch detuning invariance ($\partial_\Delta G_2 \equiv 0$), closed-form $\gamma_\phi=0$ Rabi threshold $\Omega_{\mathrm{crit}}^2$, discontinuous $T=0$ Rabi catastrophe ($\kappa_{\mathrm{cb}} \equiv -\infty$ for all $\Omega\neq 0, \gamma_\phi\ge 0$), and exact three-tier $T\to 0^+$ critical-exponent hierarchy ($\gamma_\uparrow^{-1}$, $\gamma_\uparrow^{-1/2}$, and $\gamma_\uparrow^{-1/4}$ attained uniquely by the AM–GM thermal geometric-mean dephasing rate $\gamma_\phi^* = \frac{1}{2}\sqrt{\gamma_\downarrow\gamma_\uparrow}$).
4. **Goldilocks Over-Dephasing Windows on $K_N(\gamma)$ (Theorem 5.1):** Exact $SU(N)$ immunity plateau $\frac{1}{2}+\frac{1}{N^2}$, exact two-point spectrum $\{\frac{1}{2}+\frac{1}{N^2}, \frac{3}{2}\}$, universal positive slope $c_1(N)=\frac{N^2+2}{2N^2(N+1)}$, second-order coherent penalty $c_2^{\mathrm{coh}}(N)=\frac{N^3(N+2)}{4(N-1)(N+1)^2}$, and strict over-dephasing optima $\gamma_*(N,h) > 1$ for all $N\ge 2$ and all $h\neq 0$.

## Dual Formal Verification

- **Layer 1 (Lean 4.36.0, zero-Mathlib `Init`-only):** `lean -DwarningAsError=true lean/BohrBochnerOpticalBlochCurvature.lean` — 30/30 theorems (`thm01`–`thm30`), 0 `sorry`, 0 warnings, 0 custom axioms.
- **Layer 2 (Zero-Float Exact $\mathbb{Q}(i)$ Python):** `python3 verify/verify_zero_float.py` — 6/6 suites PASS, `ZERO_FLOAT_AST_CLEAN`, deterministic certificate `verify/c27_exact_certificate.json` (`master_sha256 = 1aea21c7f9f1d34c1bbe6b4862c499a5dcd25330147a8e708d9ca33d5b54c046`).
- **Layer 3 (Reproducible Floating-Point Benchmarks & Figures):** `python3 scripts/reproduce_numerics.py` and `python3 scripts/generate_figures.py` reproduce every decimal estimate in Tables 1–2, Remarks 3.2 & 4.2, and Figures 1–2.
- **Pytest suite:** `pytest -q tests/test_c27.py`
