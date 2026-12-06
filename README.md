# Exact Quantum Measurement Incompatibility Geometry

**Multi-Phase Clifford Soft-Thresholding, Jordan-Lemma Universal Ratios, Second-Order Weight Transitions, Planar Polygons, and MUB Submultiplicativity**

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **Licenses:** Manuscript (`manuscript/main.tex`) under **CC-BY-4.0**; Lean 4 formalization and Python/SymPy verification code under **MIT**.

---

## Summary of Main Results

We establish five exact, non-asymptotic closed-form theorems for quantum measurement incompatibility across five canonical resource quantifiers—generalized incompatibility robustness $R_g$, compatible-noise robustness $R_{\mathrm{JM}}$, random (white-noise) robustness $R_r$, operator-norm incompatibility distance $D_{\mathrm{JM}}^\infty$, and incompatibility weight $W_{\mathrm{inc}}$:

1. **Theorem 2.1 & Corollary 2.1 (Unified Multi-Phase Clifford Soft-Thresholding Law & $(m, k)$-Compatibility Hierarchy):**
   For $m \ge 2$ anticommuting Hermitian involutions $\{P_1, \dots, P_m\}$ ($\{P_x, P_y\} = 2\delta_{xy} I$) with arbitrary nonuniform visibilities $1 \ge v_1 \ge \dots \ge v_m \ge 0$ ($\|\vec{v}\|_2 > 1$), the three quantifiers $R_g(\vec{v})$, $2 D_{\mathrm{JM}}^\infty(\vec{v})$, and $W_{\mathrm{inc}}(\vec{v})$ are the **minimal** positive roots of the single master soft-thresholding equation
   $$\sum_{x=1}^m (v_x - \tau)_+^2 = (1 + \kappa\tau)^2 \qquad (\kappa = +1 \text{ for } R_g,\ \kappa = 0 \text{ for } 2 D_{\mathrm{JM}}^\infty,\ \kappa = -1 \text{ for } W_{\mathrm{inc}}),$$
   unique positive root for $\kappa \in \{+1, 0\}$ and unique root in $(0, 1)$ for $\kappa = -1$ whenever $v_1 < 1$ (with sharp-endpoint regimes $W_{\mathrm{inc}} = v_2$ at $v_1 = 1 > v_2 > 0$ and $W_{\mathrm{inc}} = 1$ at $v_1 = v_2 = 1$), exhibiting an $m$-phase threshold decoupling where weak observables ($v_x \le \tau^*$) drop out completely, alongside $R_{\mathrm{JM}}(\vec{v}) = \frac{1}{2} R_r(\vec{v}) = \frac{\|\vec{v}\|_2 - 1}{2}$, universal strict ordering $R_g < 2 D_{\mathrm{JM}}^\infty < W_{\mathrm{inc}} \le 1$ and $R_g < R_{\mathrm{JM}} < R_r$, universal ceiling $R_g(\vec{v}) < 1$, and exact $(m, k)$-compatibility robustness truncated to $(v_1, \dots, v_k)$ (with sharp gap $R_g^{(m)} - R_g^{(k)} = \frac{2(\sqrt{m}-\sqrt{k})}{(\sqrt{m}+1)(\sqrt{k}+1)}$).

2. **Theorem 3.1 & Corollary 3.1 (All-$d$ Jordan-Lemma Universal Ratio Law & Asymmetric Sion Orthogonality):**
   For ANY two orthogonal projections $P, Q$ on $\mathbb{C}^d$ ($d \ge 2$) with maximum acute Bloch angle $\theta_{\max} := \arcsin(2\|[P, Q]\|_\infty) = \max_j \min(2\gamma_j, \pi - 2\gamma_j) \in [0, \pi/2]$ (where $\gamma_j$ are the nontrivial principal angles) and white-noise visibility $\eta \in [0, 1]$, setting $R_r := (\eta\sqrt{1 + \sin\theta_{\max}} - 1)_+$,
   $$R_g(\eta; P, Q) = (\sqrt{2} - 1) R_r, \qquad D_{\mathrm{JM}}^\infty(\eta; P, Q) = \frac{R_r}{2\sqrt{2}}, \qquad R_{\mathrm{JM}}(\eta; P, Q) = \frac{R_r}{2}.$$
   Tilted orthogonal noise strictly outperforms unit antipodal noise $t_{\mathrm{anti}}(\eta, \theta_{\max}) = \frac{R_r}{\sqrt{1+\sin\theta_{\max}}+1}$ (reducing to $\frac{R_r}{R_r+2}$ at $\eta = 1$) by the exact gap $\frac{(\sqrt{2}-1)R_r(\sqrt{2}-\sqrt{1+\sin\theta_{\max}})}{\sqrt{1+\sin\theta_{\max}}+1} > 0$ if and only if $R_r > 0$ and $\theta_{\max} < \pi/2$. For arbitrary asymmetric unbiased qubit pairs $(\vec{a}, \vec{b}) \in B_1(\mathbb{R}^3)^2$, a Sion-minimax orthogonality proof establishes $R_g(\vec{a}, \vec{b}) = \max_{r \ge 0} \frac{\sqrt{a^2 + r^2 b^2 + 2 r a b \sin\theta} - \sqrt{1+r^2}}{1 + r + \sqrt{1+r^2}}$.

3. **Theorem 4.1 (Exact All-$d$ Second-Order $C^1$ Phase Transition of Incompatibility Weight):**
   For every $d \ge 2$, every pair of binary projective measurements $(P, Q)$ with $\theta_{\max} \in (0, \pi/2]$, and $\phi := \theta_{\max}/2$, $W_{\mathrm{inc}}(\eta; P, Q)$ undergoes a second-order ($C^1$-smooth) phase transition at $\eta_c(\theta_{\max}) := \frac{1}{\cos\phi + (\sqrt{2}-1)\sin\phi}$ between Phase I ($(\sqrt{2}+1)(\eta\sqrt{1+\sin\theta_{\max}}-1)$) and Phase II ($1 - \frac{1-\eta^2}{2(1-\eta\cos\phi)}$, where the compatible component collapses to commuting observables and the dual closes via the Weierstrass perfect-square identity at $\tan(\alpha^*/2) = \frac{1-\eta\cos\phi}{\eta\sin\phi}$), with exact second-derivative jump $\Delta W''(\eta_c) = \frac{((\sqrt{2}+1)\cos\phi + \sin\phi)^3}{\sin\phi} > 0$.

4. **Theorem 5.1 (All-$m$ Planar Regular $m$-Gons, Equatorial Circle $S^1$, Bloch Sphere $S^2$, and Dimensional Separations):**
   For every $m \ge 2$ (even and odd), the planar regular $m$-gon with $\mu_m := m\sin(\frac{\pi}{2m})$ admits a $2m$-effect rank-1 parent POVM (zero ties by the exact parity obstruction $2(j-x) \not\equiv 1 \pmod{2m}$), yielding $R_g = \frac{(\eta\mu_m-1)_+}{\mu_m+1}$ (trine $m=3$: $R_g = 1/5$) and equatorial circle limit $R_g(S^1) = \frac{\pi-2}{\pi+2} < 2-\sqrt{3} = R_g(X,Y,Z)$, while the full Bloch sphere $S^2$ ($\mu_{S^2}=2$, $R_g = 1/3$) is matched identically by $4$ Clifford observables and strictly beaten by $5$ two-qubit Clifford observables.

5. **Theorem 6.1 (Arbitrary-Basis Overlap Bound, All-$d$ Two-MUB Separation, and Exact Tensor Submultiplicativity):**
   Every pair of rank-1 orthonormal bases $(\mathcal{U}, \mathcal{V})$ in $\mathbb{C}^d$ with max overlap $c = \max_{a,b}|\langle u_a|v_b\rangle|^2$ satisfies $1 + R_g(\mathcal{U}, \mathcal{V}) \ge \frac{2}{1+\sqrt{c}}$, saturated by Weyl–Heisenberg MUB pairs ($\frac{2\sqrt{d}}{\sqrt{d}+1}$), which exhibit exact separation $R_r - R_g = \frac{2}{(\sqrt{d}+1)(\sqrt{d}+2)}$ and exact multi-copy tensor-product strict submultiplicativity
   $$\bigl(1 + R_g(\mathcal{M}_{d_1})\bigr)\bigl(1 + R_g(\mathcal{M}_{d_2})\bigr) - \bigl(1 + R_g(\mathcal{M}_{d_1} \otimes \mathcal{M}_{d_2})\bigr) = \frac{2\sqrt{d_1 d_2}(\sqrt{d_1}-1)(\sqrt{d_2}-1)}{(\sqrt{d_1}+1)(\sqrt{d_2}+1)(\sqrt{d_1 d_2}+1)} > 0.$$

---

## Independent Verification Artifacts

### 1. Zero-Mathlib Lean 4.36.0 Formalization (`lean/`)
- `lean/QuantumIncompatibility.lean` & `lean/AuditAxioms.lean`: **25** standalone non-vacuous integer, constructive $\mathbb{Z}[\sqrt{2}]$ (`structure ZSqrt2`), homogenized-Pythagorean ($c^2 + s^2 = H^2$), and combinatorial theorems (`-DwarningAsError=true`, `0 sorry`, 100% audited via `#print axioms` to depend on Lean 4 core axioms only).

```bash
cd lean
lake build QuantumIncompatibility
lake env lean -DwarningAsError=true AuditAxioms.lean
```

### 2. Zero-Float Exact Symbolic & Matrix Suite (`scripts/` & `tests/`)
- `scripts/verify_quantum_incompatibility.py` & `tests/test_quantum_incompatibility.py`: **6** pytest modules (`ZERO_FLOAT_AST_CLEAN`) verifying explicit $2\times 2$, $3\times 3$, and $4\times 4$ parent POVMs and dual witnesses across Theorems 2.1–6.1.

```bash
pytest -v tests/test_quantum_incompatibility.py
```
