# Formalization of *Emergent Behaviors in Group Ring Flocks* (`arXiv:2011.07717`)

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of:

> Seung-Yeal Ha and Hansol Park, *Emergent behaviors in group ring flocks*,
> `arXiv:2011.07717v1` (`GR.tex`).

## Formalization Notes

Source paper: Seung-Yeal Ha and Hansol Park, *Emergent behaviors in group ring flocks*,
`arXiv:2011.07717v1` (`GR.tex`).

Every repair hypothesis or definition correction introduced in `Papers/arxiv_2011_07717/` is
documented below: (1) exact source location, (2) mathematical
explanation of the counterexample, (3) compiling Lean 4 disproof satisfying all remaining original
hypotheses, and (4) sharp amended theorem.

---

### Note 1 — Missing Strict Positivity Hypothesis $\kappa > 0$ in Theorem 3.1

1. **Source location**: `GR.tex`, Section 3.1, Theorem 3.1
   (lines 496–503), compared with Section 1 (Eq. (1.3), line 126: "where
   $\kappa$ is a nonnegative constant", and line 141: "for a positive coupling strength
   $\kappa > 0$") and Lemma 3.1 (line 437: $\kappa > 0$).
2. **Counterexample**: Theorem 3.1 states that for any solution $\{x^i\}_{i=1}^N$ to Eq. (1.4)
   with $\|x^i(0)\|_F = 1$ for all $i = 1, \dots, N$, one has
   $\lim_{t \to \infty} \mathrm{dist}(X(t), \mathcal{E}(\mathbb{K}[G])) = 0$, omitting the
   hypothesis $\kappa > 0$ used on line 507 of its proof to identify the zero-dissipation set of
   $\frac{dV}{dt}$ with $\mathcal{M}(\mathbb{K}[G])$. When $\kappa = 0$ (allowed by line 126), the
   right-hand side of Eq. (1.4) vanishes identically, so every constant curve $X(t) \equiv X_0$
   is a global solution. Taking $G = \mathbb{Z}_3 = \{1, g, g^2\}$, $\mathbb{K} = \mathbb{R}$,
   $N = 2$, and $X_0 = (1, g)$, both agents have unit Frobenius norm, yet
   $x^c (x^0)^\dagger - x^0 (x^c)^\dagger = \frac{1}{2}(g - g^{-1}) \neq 0$, so
   $X_0 \notin \mathcal{E}(\mathbb{R}[\mathbb{Z}_3])$. Because $\mathcal{E}(\mathbb{R}[\mathbb{Z}_3])$
   is closed and nonempty, $\mathrm{dist}(X(t), \mathcal{E}(\mathbb{R}[\mathbb{Z}_3]))$ is a
   strictly positive constant and does not converge to $0$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2011_07717.not_tendsto_infDist_equilibriumSet_of_kappa_zero` in
   `Papers/arxiv_2011_07717/AsymptoticConvergence.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2011_07717.tendsto_infDist_equilibriumSet_zero` in
   `Papers/arxiv_2011_07717/AsymptoticConvergence.lean` (adding `hκ : 0 < κ`, with joint
   non-abelian intended-domain witness `Papers.arxiv_2011_07717.permFin3_flock_convergence_witness`
   on $\mathbb{C}[S_3]$).

---

### Note 2 — Raw Piece Definitions and Disjointness in Proposition 3.2 (Eq. (3.9))

1. **Source location**: `GR.tex`, Section 3.3, Proposition 3.2
   (Eq. (3.9), lines 553–566, and unnumbered proof display at lines 645–650), compared with Cases A
   and B of its proof (lines 628–639).
2. **Counterexample**: Proposition 3.2 asserts that $\mathcal{E}(\mathbb{R}[\mathbb{Z}_3])$ is the
   disjoint union $\mathcal{E}_1 \cup \mathcal{E}_2 \cup \mathcal{E}_3$ where Eq. (3.9)
   writes:
   - $\mathcal{E}_1 := \{\{x^i\} : x^c = 0\}$,
   - $\mathcal{E}_2 := \{\{x^i\} : \langle x^i, y \rangle = 0 \text{ for some } y \neq 0\}$,
   - $\mathcal{E}_3 := \{\{x^i\} : \phi(x^c) \sslash (1, 1, 1)\}$.

   As written, both set equality and pairwise disjointness fail even when restricted to unit-norm
   ensembles ($\|x^i\|_F = 1$):
   - **Failure of set equality**: In the proof's Case B (line 637), the normal vector is
     specifically $y = (1, 1, 1) \times \phi(x^c) \neq 0$, which satisfies
     $\langle y, (1, 1, 1) \rangle = 0$. Without $\langle y, e + a + a^2 \rangle = 0$, the
     unit-norm $N = 2$ ensemble $X = (e, a)$ is orthogonal to $y = a^2 \neq 0$ (hence lies in raw
     $\mathcal{E}_2$), yet $x^c (x^0)^\dagger - x^0 (x^c)^\dagger = \frac{1}{2}(a - a^2) \neq 0$,
     so $X \notin \mathcal{E}(\mathbb{R}[\mathbb{Z}_3])$.
   - **Failure of disjointness**: Including $0 = 0 \cdot (1, 1, 1)$ in $\mathcal{E}_3$ causes
     $\mathcal{E}_1$ and $\mathcal{E}_3$ to overlap at $X_2 = (v, -v)$ for unit-norm
     $v = \frac{1}{\sqrt{2}}(e - a)$; furthermore, without excluding $\mathcal{E}_1 \cup
     \mathcal{E}_3$ from $\mathcal{E}_2$ (matching Case B's hypothesis
     $(1, 1, 1) \times \phi(x^c) \neq 0$), the synchronized unit-norm ensemble $X_1 = (u, u)$ with
     $u = \frac{1}{\sqrt{3}}(e + a + a^2)$ lies simultaneously in $\mathcal{E}_3$ and in
     $\{\{x^i\}: \exists y \neq 0,\, \langle y, e + a + a^2 \rangle = 0 \land \forall i,\,
     \langle x^i, y \rangle = 0\}$ (via $y = e - a$).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2011_07717.unit_mem_zmod3Piece2Raw_notMem_equilibriumSet`,
   `Papers.arxiv_2011_07717.equilibriumSet_zmod3_ne_raw_union`, and
   `Papers.arxiv_2011_07717.not_disjoint_zmod3Piece_without_sdiff` in
   `Papers/arxiv_2011_07717/EquilibriumClassification.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2011_07717.equilibriumSet_zmod3_eq_disjoint_union` in
   `Papers/arxiv_2011_07717/EquilibriumClassification.lean`, using
   `Papers.arxiv_2011_07717.zmod3Piece1`, `Papers.arxiv_2011_07717.zmod3Piece2` (requiring
   $\langle y, e + a + a^2 \rangle = 0$ and subtracting $\mathcal{E}_1 \cup \mathcal{E}_3$,
   matching Case B), and `Papers.arxiv_2011_07717.zmod3Piece3` (requiring $c \neq 0$, matching Case
   A's $0 \neq \phi(x^c) \sslash (1, 1, 1)$).

---

### Note 3 — Missing Equal-Norm Hypothesis in Proposition 4.2(2)

1. **Source location**: `GR.tex`, Section 4.4, definition of
   $\mathcal{C}$ (line 1015) and Proposition 4.2(2) (lines 1018–1026).
2. **Counterexample**: Line 1015 defines
   $\mathcal{C}:= \bigcap_{g \in G} \{Y \in \mathbb{R}[G]^N: y^c(A^g - A^{g^{-1}})(y^i)^T = 0\}
   \setminus \mathcal{L}$ on the ambient linear space $\mathbb{R}[G]^N$ without restricting agent
   norms, while Proposition 4.2(2) asserts that for any $\{y^i\} \in \mathcal{C}$ there exists a
   $(|G| - 2)$-dimensional sphere centered at $0_G$ containing $\{y^i\}$. On the prime-order cyclic
   group $G = \mathbb{Z}_3$ ($p = 3 \ge 3$) with $N = 2$, the ensemble
   $Y = (e - a, 2(e + a + a^2))$ belongs to $\mathcal{C}$, yet $\|y^0\|_F = \sqrt{2}$ and
   $\|y^1\|_F = \sqrt{12}$, so no sphere centered at $0_G$ can contain both agents.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2011_07717.not_exists_sphere_of_mem_circleEquilibriumSet_unequal_norm` in
   `Papers/arxiv_2011_07717/CyclicEquilibrium.lean`.
4. **Sharp amended theorems**:
   `Papers.arxiv_2011_07717.exists_sphere_of_mem_circleEquilibriumSet` (assuming equal agent norms
   `∀ i, ‖Y.ofLp i‖ = r`, under which $Y \in \mathcal{C}$ automatically forces $r > 0$ and
   $|G| \ge 3$) and its unit-sphere specialization
   `Papers.arxiv_2011_07717.exists_unit_sphere_of_mem_circleEquilibriumSet` (`∀ i, ‖Y.ofLp i‖ = 1`),
   witnessed on $\mathbb{R}[\mathbb{Z}_5]$ ($S^3 \subset H^4 \subset \mathbb{R}^5$) by
   `Papers.arxiv_2011_07717.zmod5_unit_circleEquilibriumSet_witness` in
   `Papers/arxiv_2011_07717/CyclicEquilibrium.lean`. Note that Proposition 4.2(1) requires no
   norm hypothesis and is proved unconditionally in
   `Papers.arxiv_2011_07717.exists_hyperplane_of_mem_circleEquilibriumSet`.

---

### Proof-Display Note (Non-Statement Typo)

- **Lemma 4.2 (line 969)**: The statement of Lemma 4.2
  ($\mathrm{Null}(A^g - A^{g^{-1}}) \subseteq \mathrm{Null}(A^{g^n} - A^{g^{-n}})$) is true as
  stated and proved unconditionally in `Papers.arxiv_2011_07717.skewShiftNullSpace_le_zpow` and
  `Papers.arxiv_2011_07717.skewShiftNullSpace_le_pow`. In the proof's displayed telescoping
  factorization on line 969, the right factor is printed with unit-step exponents
  $n - 1, \dots, 0, \dots, -(n - 1)$ (which telescopes against $A^g - I$, not $A^g - A^{g^{-1}}$);
  `Papers.arxiv_2011_07717.shiftMatrix_sub_mul_geom_sum` establishes the exact step-two telescoping
  matrix identity $(A^g - A^{g^{-1}}) \sum_{k=0}^{n-1} A^{g^{n - 1 - 2k}} = A^{g^n} - A^{(g^n)^{-1}}$.

## Source & Attribution

- **Title**: *Emergent behaviors in group ring flocks*
- **Author(s)**: Seung-Yeal Ha, Hansol Park
- **Copyright**: Copyright © 2020 Seung-Yeal Ha, Hansol Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.07717 (`arXiv:2011.07717`, version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers & Libraries

- **Group `⋆`-algebra**: `MonoidAlgebra 𝕂 G` over `[RCLike 𝕂]` ($\mathbb{K} =
  \mathbb{R}$ or $\mathbb{C}$) and `[Group G]`, equipped with the canonical conjugate-inversion
  involution `star x = ∑ g, star (x_g) g⁻¹` from `PaperLib.Algebra.Category.StarAlgCat.Adjunction`
  (`open scoped GroupStarAlgebra`) and basis/convolution infrastructure from
  `TauCeti.Algebra.MonoidAlgebra.{Basic,Finite}`.
- **Frobenius Hilbert geometry & ensemble space**: `MonoidAlgebra 𝕂 G` carries scoped
  `NormedAddCommGroup` and `InnerProductSpace 𝕂` instances (`⟨x, y⟩_F = tr(x* y)`), isometrically
  identified with `EuclideanSpace 𝕂 G` via `Papers.arxiv_2011_07717.frobeniusLinearIsometryEquiv`.
  The $N$-agent state space is `FlockEnsemble 𝕂 G N := PiLp 2 (fun _ : Fin N ↦ MonoidAlgebra 𝕂 G)`,
  so the ambient `L²` norm matches the ensemble Frobenius norm $\sqrt{\sum_{i=1}^N \|x^i\|_F^2}$
  and `Metric.infDist` computes $\inf_{X_{\mathrm{eq}} \in \mathcal{E}} \|X - X_{\mathrm{eq}}\|_F$.
- **Global ODE well-posedness & LaSalle invariance**: Global existence and uniqueness
  of trajectories (`Papers.arxiv_2011_07717.existsUnique_isFlockSolution`) are proved via radial
  retraction and `TauCeti.flowOfLipschitz` (`TauCeti.Dynamics.Flow.OfLipschitz`). Asymptotic
  convergence to `equilibriumSet` (`Papers.arxiv_2011_07717.tendsto_infDist_equilibriumSet_zero`)
  uses compact sphere-product trapping and `Dynamics.eq_zero_of_hasDerivWithinAt_right_le_neg` from
  `PaperLib.Optimization.Control.Passivity.LocalLaSalle`.
- **Group & matrix carriers**: Finite cyclic groups are modeled on `Multiplicative (ZMod n)`,
  direct powers of $\mathbb{Z}_2$ on `Fin n → Multiplicative (ZMod 2)`, non-abelian symmetric
  groups on `Equiv.Perm (Fin 3)`, shift matrices on `Matrix G G ℝ`, right cosets of
  `sqSubgroup g = Subgroup.zpowers (g ^ 2)` via pointwise set multiplication on `Set G` and
  `QuotientGroup.rightRel`, and nullity via `Module.finrank ℝ`.

## Module Structure & Source Correspondence

| Module | `GR.tex` Coverage | Key Results |
|:--- |:--- |:--- |
| `GroupRingModel.lean` | Section 2 (Definition 2.1, Lemma 2.1, Lemma 2.2, Eq. (2.5), Proposition 2.1, Corollary 2.1, Lemma 2.3, Proposition 2.2) & Eq. (3.2), Remark 3.1(2) | Identity trace `groupTrace`, Frobenius `InnerProductSpace`, global ODE well-posedness `existsUnique_isFlockSolution`, norm conservation `unit_norm_of_isFlockSolution`, Kuramoto phase reduction `isFlockSolution_exp_iff_kuramoto` & `exists_kuramoto_phases_of_isFlockSolution`, `MulAut G` equivariance `isFlockSolution_autExtend`, unconditional $\mathcal{E}(\mathbb{K}[G]) = \mathcal{M}(\mathbb{K}[G])$ (`equilibriumSet_eq_commutatorEquilibriumSet`). |
| `AsymptoticConvergence.lean` | Section 3.1 (Eq. (3.3), Eq. (3.4), Lemma 3.1, Remark 3.1(1), Theorem 3.1) | Order parameter `orderParameter` ($0 \le R \le 1$) and dispersion `lyapunovFunctional` ($V = 2 - 2R^2$), exact orbital derivative `hasDerivAt_lyapunovFunctional`, monotone limit `exists_tendsto_lyapunovFunctional`, $\kappa = 0$ disproof `not_tendsto_infDist_equilibriumSet_of_kappa_zero`, LaSalle convergence `tendsto_infDist_equilibriumSet_zero`, and non-abelian $\mathbb{C}[S_3]$ witness `permFin3_flock_convergence_witness`. |
| `EquilibriumClassification.lean` | Sections 3.2, 3.3, 4.1–4.3 (Proposition 3.1, Proposition 3.2, Eq. (4.2), Lemma 4.1, Remark 4.1, Theorem 4.1(1)–(2)) | Exponent-two and $\mathbb{R}[\mathbb{Z}_2^n]$ triviality (`equilibriumSet_eq_univ_of_sq_eq_one`, `equilibriumSet_zmod2_eq_univ`, `equilibriumSet_pi_zmod2_eq_univ`) vs $\mathbb{C}[\mathbb{Z}_2]$ nontriviality, $\mathbb{R}[\mathbb{Z}_3] \simeq_{\ell^2} \mathbb{R}^3$ (`zmod3CoordEquiv`), Eq. (3.9) disproofs & repaired disjoint union `equilibriumSet_zmod3_eq_disjoint_union`, shift matrices `shiftMatrix`, global disjoint branch decomposition `equilibriumSet_real_eq_disjoint_union`, right-coset constancy `skewShiftNullSpace_eq_rightCoset_const`, and Lagrange nullity `finrank_skewShiftNullSpace` / `cast_finrank_skewShiftNullSpace` + $\mathbb{R}[S_3]$ benchmark `finrank_skewShiftNullSpace_perm_fin3`. |
| `CyclicEquilibrium.lean` | Section 4.4 (Corollary 4.1, Lemma 4.2, Proposition 4.1, Remark 4.2, Proposition 4.2) | Cyclic nullity formulas $\gcd(2m, n)$ (`finrank_skewShiftNullSpace_zmod_nat`, `finrank_skewShiftNullSpace_zmod_int`) and odd-prime dichotomy (`finrank_skewShiftNullSpace_zmod_prime`), step-two telescoping `shiftMatrix_sub_mul_geom_sum` and power inclusion `skewShiftNullSpace_le_zpow`, prime-order invariance `skewShiftNullSpace_zmod_eq_of_ne_one` & `equilibriumSetOne_zmod_eq_of_ne_one`, $\mathcal{L} \sqcup \mathcal{C}$ decomposition, hyperplane containment `exists_hyperplane_of_mem_circleEquilibriumSet`, unequal-norm disproof, sphere theorems `exists_sphere_of_mem_circleEquilibriumSet` & `exists_unit_sphere_of_mem_circleEquilibriumSet`, and $\mathbb{R}[\mathbb{Z}_5]$ $S^3 \subset \mathbb{R}^4$ witness `zmod5_unit_circleEquilibriumSet_witness`. |

## Intended-Domain Non-Vacuity Witnesses

- **Non-abelian complex flock dynamics ($\mathbb{C}[S_3]$)**:
  `Papers.arxiv_2011_07717.permFin3_flock_convergence_witness` constructs the global unit-norm
  trajectory starting from non-commuting transpositions $(\mathrm{swap}(0,1), \mathrm{swap}(1,2))$ in
  $\mathbb{C}[S_3]^2$, proves it begins strictly outside $\mathcal{E}(\mathbb{C}[S_3])$ purely by
  non-commutativity, and verifies asymptotic convergence to $\mathcal{E}(\mathbb{C}[S_3])$.
- **Non-abelian skew-shift nullity ($\mathbb{R}[S_3]$)**:
  `Papers.arxiv_2011_07717.finrank_skewShiftNullSpace_perm_fin3` exhibits non-commuting elements of
  $S_3$ with distinct skew-shift nullities $6$ and $2$.
- **Prime-cyclic codimension-two sphere equilibrium ($\mathbb{R}[\mathbb{Z}_5]$)**:
  `Papers.arxiv_2011_07717.zmod5_unit_circleEquilibriumSet_witness` exhibits a unit-norm $2$-agent
  ensemble in $\mathcal{C} \subset \mathbb{R}[\mathbb{Z}_5]^2$ lying on a unit $3$-sphere $S^3$
  inside a $4$-dimensional linear hyperplane of $\mathbb{R}[\mathbb{Z}_5]$.
