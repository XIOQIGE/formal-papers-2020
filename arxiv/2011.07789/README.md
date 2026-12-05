# Fractional Impulsive Differential Hemivariational Inequalities with an Application

Complete, `sorry`-free Lean 4 formalization of:

> Yun-hua Weng, Tao Chen, Nan-jing Huang, and Donal O'Regan, *"A new class of fractional impulsive differential hemivariational inequalities with an application"*, `arXiv:2011.07789v1` (2020), <https://arxiv.org/abs/2011.07789>.

All declarations are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2011_07789` and exported through [`Papers/arxiv-2011.07789.lean`](Papers/arxiv_2011_07789/).

## Scope & Mathematical Content

This formalization covers all definitions, foundational lemmas, existence/uniqueness theorems, perturbation stability/convergence theorems, and the frictional contact application in `arXiv:2011.07789v1`:

1. **Section 2 — Preliminaries & Problem 2.1 (`Defs.lean`)**:
   - Node-guarded regularized Caputo differential (`IsFIDHVIDiffSolution`, requiring $t \ne \tau_j$), classical (`IsFIDHVIClassicalSolution`), and mild Volterra (`IsFIDHVIMildSolution`) formulations of Problem 2.1 and Definition 2.6, together with piecewise-continuous equivalence proofs (`impulsiveRegCaputo_iff_integral_of_isImpulsiveCont`, `isFIDHVIDiffSolution_iff_isFIDHVIMildSolution`, `isFIDHVIClassicalSolution_to_mild`).
   - Foundational analytical results: pseudomonotonicity of Clarke subdifferential compositions $N^* \circ \partial J \circ N$ (`clarkeComposition_pseudomonotone`, Lemma 2.1), Browder–Hess surjectivity (`browderHess_surjective`, Lemma 2.2), Caputo and impulsive Caputo integral equivalences (`caputoCauchy_iff_integral`, Lemma 2.3; `impulsiveCaputoCauchy_iff_integral`, Lemma 2.4), and the impulsive fractional Gronwall inequality with one-parameter Mittag-Leffler function $E_\kappa$ (`impulsiveGronwall_bound`, Lemma 2.5).
   - Standing hypotheses `(HA)`, `(Hf)`, `(HI)`, `(HN)`, `(HJ)`, `(Hg)`, `(HO)` and perturbation hypotheses `(HJ^*)`, `(HO^*)`.
2. **Section 3 — Existence and Uniqueness (`Existence.lean`, `ImpulsiveLoad.lean`)**:
   - Joint continuity and pointwise Lipschitz unique solvability of the stationary hemivariational inclusion directly from `(HA)`, `(HN)`, `(HJ)`, and $c_J \|N\|^2 < m_A$ (`continuousOn_loadInclusionSol`, `hemivariational_inclusion_lipschitz_pointwise`, `existsUnique_hemivariational_inclusion_pointwise`, `existsUnique_hemivariational_inclusion`, Lemma 3.1).
   - Banach fixed-point existence and uniqueness for Problem 2.1 under `(HA)`, `(Hf)`, `(HN)`, `(HJ)`, `(Hg)`, `(HO)` alone in mild (`existsUnique_fidhvi`), literal strong-`(HN)` (`existsUnique_fidhvi_of_strong`), and regularized Caputo differential (`existsUnique_fidhvi_diff`) forms (Theorem 3.1), plus the piecewise-continuous load extension (`existsUnique_fidhvi_of_impulsiveLoad`, `existsUnique_fidhvi_diff_of_impulsiveLoad`).
3. **Section 4 — Stability and Convergence (`Convergence.lean`)**:
   - Perturbed unique solvability Theorem 4.1(i) (`existsUnique_perturbed_fidhvi`, `existsUnique_perturbed_fidhvi_diff`), pointwise inclusion perturbation bound (`perturbed_inclusion_error_pointwise`), impulsive Gronwall trajectory stability (`perturbed_state_gronwall_bound`), uniform trajectory boundedness (`uniform_bound_perturbed_fidhvi`), linear-in-state trajectory convergence (`converges_perturbed_fidhvi_of_linear_trajectory_bound`, `converges_perturbed_fidhvi_of_linear_trajectory_bound_impulsive`), and Theorem 4.1(ii) (`converges_perturbed_fidhvi`).
4. **Section 5 — Frictional Contact Application (`ContactProblem.lean`, `ContactSolvability.lean`, `ContactRealization.lean`)**:
   - Canonical Sobolev displacement space $\mathcal{V} = \{v \in H^1(\Omega; \mathbb{R}^d) \mid v = 0 \text{ on } \Sigma_1\}$, compact boundary traces (`isCompactOperator_contactTrace`, `isCompactOperator_contactTraceLpL`), non-surjectivity of the trace onto infinite-dimensional $L^2(\Sigma_3; \mathbb{R}^d)$ (`not_surjective_contactTraceLpL`), Green's formula derivation (`strongContactSolution_to_variational`), and node-guarded Problems 5.1–5.3 with piecewise-continuous equivalence (`isVariationalContactSolution_iff_isAbstractContactSolution`).
   - Verification of standing and perturbation hypotheses for impulsive body forces $\bm{f}_0 \in \mathcal{IC}(Q; L^2(\Omega; \mathbb{R}^d))$ (`HypContactBodyForce`, `isImpulsiveCont_contactLoadOp`), unique solvability of the contact problem (Theorem 5.1: `existsUnique_contact_abstract`, `existsUnique_contact_variational`, `existsUnique_contact_variational_of_partition`), Problem 5.4 (`IsPerturbedAbstractContactSolution`), convergence as $\delta \to 0^+$ (Theorem 5.2: `existsUnique_perturbed_contact_abstract`, `converges_perturbed_contact_abstract`), and concrete $m = 1$ realizations on $\mathbb{R}$ and on the 2D unit disk $B(0, 1) \subset \mathbb{R}^2$ (`existsUnique_scalarModel_diff`, `witness_theorem41_scalarModel`, `existsUnique_unitDisk_contact_variational`, `witness_theorem52_unitDisk_contact`).

## Module Map

| Module | Role |
|:--- |:--- |
| [`Papers/arxiv-2011.07789.lean`](Papers/arxiv_2011_07789/) | Public umbrella module re-exporting all seven paper modules |
| [`Papers/arxiv-2011.07789/Defs.lean`](Papers/arxiv_2011_07789/Defs.lean) | Problem 2.1 formulations, Definition 2.6, Lemmas 2.1–2.5, and hypotheses `(HA)`–`(HO^*)` |
| [`Papers/arxiv-2011.07789/Existence.lean`](Papers/arxiv_2011_07789/Existence.lean) | Section 3: Lemma 3.1 and Theorem 3.1 |
| [`Papers/arxiv-2011.07789/ImpulsiveLoad.lean`](Papers/arxiv_2011_07789/ImpulsiveLoad.lean) | Impulsive-load extension of Lemma 3.1 and Theorem 3.1 for piecewise-continuous loads |
| [`Papers/arxiv-2011.07789/Convergence.lean`](Papers/arxiv_2011_07789/Convergence.lean) | Section 4: Theorem 4.1(i)–(ii) perturbation solvability and convergence |
| [`Papers/arxiv-2011.07789/ContactProblem.lean`](Papers/arxiv_2011_07789/ContactProblem.lean) | Section 5: contact spaces, compact traces, Green's formula, Problems 5.1–5.3 |
| [`Papers/arxiv-2011.07789/ContactSolvability.lean`](Papers/arxiv_2011_07789/ContactSolvability.lean) | Subsections 5.1–5.2: Theorem 5.1, Problem 5.4, Theorem 5.2 |
| [`Papers/arxiv-2011.07789/ContactRealization.lean`](Papers/arxiv_2011_07789/ContactRealization.lean) | Clamped Korn partition corollaries and concrete $m = 1$ impulsive realizations |
| `## Formalization Notes` | Scholarly notes on minor mathematical nuances and their formalization in `arXiv:2011.07789v1` |

## Formalization Notes

The notes below record the minor technical clarifications encountered while formalizing Yun-hua Weng, Tao Chen, Nan-jing Huang, and Donal O'Regan, *"A new class of fractional impulsive differential hemivariational inequalities with an application"* (`arXiv:2011.07789v1`, `main.tex`), together with their faithful treatment in `Papers/arxiv-2011.07789/`.

---

### 1. Compactness Without Surjectivity in Hypothesis `(HN)` (Section 3, line 387; Section 5, line 820)

- **Source passage**:
  - Section 3, hypothesis `(HN)`, line 387: *"The linear operator $N : Z_2 \to Y$ is compact and surjective."*
  - Section 5.1, proof of Theorem 5.1, line 820: invokes `(HN)` for the boundary trace operator $\gamma : \mathcal{V} \to L^2(\Sigma_3; \mathbb{R}^d)$.
- **Observation**:
  - On a bounded Lipschitz domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) with a boundary contact part $\Sigma_3 \subseteq \partial\Omega$ of positive $(d-1)$-dimensional surface measure, the Sobolev trace $\gamma : \mathcal{V} \to L^2(\Sigma_3; \mathbb{R}^d)$ is compact (`isCompactOperator_contactTraceLpL`), and its range lies in $H^{1/2}(\Sigma_3; \mathbb{R}^d) \subsetneq L^2(\Sigma_3; \mathbb{R}^d)$. By the open mapping theorem, a compact linear operator cannot map surjectively onto an infinite-dimensional Banach space (`not_surjective_contactTrace`, `not_surjective_contactTraceLpL`).
- **Formalization**:
  - The authors' proofs of Lemma 3.1 and Theorem 3.1 rely solely on compactness of $N$ (`HypN`), never on surjectivity. We therefore formalize Theorem 3.1 under compactness alone (`existsUnique_fidhvi`, `existsUnique_fidhvi_diff`) while also providing the literal specialization (`existsUnique_fidhvi_of_strong` under `HypNStrong` and its finite-dimensional realization `hypNStrong_scalarIdentityTrace`), so Theorem 5.1 applies seamlessly to general bounded Lipschitz domains.

---

### 2. Impulsive Body Forces $\bm{f}_0 \in \mathcal{IC}(Q; L^2(\Omega; \mathbb{R}^d))$ vs. Time Continuity in `(Hg)` (Section 3, line 400; Section 5, lines 763 & 820)

- **Source passage**:
  - Section 3, hypothesis `(Hg)`, line 400: assumes $t \mapsto g(t, z)$ is continuous on $[0, T]$ for each $z \in Z_1$.
  - Section 5.1, hypothesis $\bm{H}(\bm{f})$, line 763: assumes the volume body-force density satisfies $\bm{f}_0 \in \mathcal{IC}(Q; L^2(\Omega; \mathbb{R}^d))$ (piecewise continuous with jumps at the impulse nodes $\tau_j$), and line 820 pairs $\bm{f}_0(t)$ into the load $g(t, \bm{f}_2)$.
- **Observation**:
  - When $\bm{f}_0 \in \mathcal{IC}(Q; L^2(\Omega; \mathbb{R}^d))$ has a genuine jump at an interior impulse node $\tau_j$ (as illustrated by `unitDiskStepBodyForce` and `unitDiskStepBodyForce_jump_ne` in `ContactRealization.lean`), the induced load $t \mapsto g(t, \bm{f}_2)$ is piecewise continuous (`IsImpulsiveCont`, `isImpulsiveCont_contactLoadOp`) rather than globally continuous on $[0, T]$, so the stationary hemivariational solution $u(t) \in \mathcal{V}$ naturally lives in $\mathcal{IC}(Q; \mathcal{V})$ rather than $C(Q; \mathcal{V})$.
- **Formalization**:
  - Keeping `HypContactBodyForce g f₀ := IsImpulsiveCont g f₀` exactly as stated in $\bm{H}(\bm{f})$ (`main.tex:763`), [`ImpulsiveLoad.lean`](Papers/arxiv_2011_07789/ImpulsiveLoad.lean) extends Lemma 3.1 and Theorem 3.1 to piecewise-continuous loads (`existsUnique_fidhvi_of_impulsiveLoad`, `existsUnique_fidhvi_diff_of_impulsiveLoad`), and [`Convergence.lean`](Papers/arxiv_2011_07789/Convergence.lean) provides the corresponding perturbation limit (`converges_perturbed_fidhvi_of_linear_trajectory_bound_impulsive`), establishing Theorems 5.1 and 5.2 in full generality for impulsive body forces.

---

### 3. Trajectory-Evaluated Perturbation Modulus in Theorem 5.2(b) (Section 4, line 543; Section 5.2, lines 884–890)

- **Source passage**:
  - Section 4, hypothesis `(HJ^*)`, line 543: states a bound $\|N^* \theta - N^* \theta_\delta\|_{Z_2^*} \le V(\delta)$ uniform over $(t, y) \in [0, T] \times Z_2$.
  - Section 5.2, lines 884–890: bounds $\|\bm{\xi} - \bm{\xi}_\delta\|_{\mathcal{V}^*}$ under $\bm{H}(j^*)$ by a multiple of $\|\bm{u}\|_{\mathcal{V}}\,\overline{V}(\delta)$ (the paper's $L^1$ integral bound writes $\|\gamma\|^2\,\operatorname{meas}(\Sigma_3)\,\|\bm{u}\|\,\overline{V}(\delta)$, whereas a direct $L^1$ Cauchy–Schwarz step would incur $\sqrt{2}\,\sqrt{\operatorname{meas}(\Sigma_3)}\,\|\gamma\|$; Lean's $L^2$ proof in `converges_perturbed_contact_abstract` establishes the sharper bound $\sqrt{2}\,\|N\|^2\,\|\bm{u}_\delta(t)\|_{\mathcal{V}}\,\overline{V}(\delta)$ without any $\operatorname{meas}(\Sigma_3)$ factor).
- **Observation**:
  - Under the linear subdifferential perturbation hypothesis $\bm{H}(j^*)$, the dual error scales linearly with $\|\bm{u}_\delta(t)\|_{\mathcal{V}}$. Because `(HO^*)` (`HypOStar` / `HypContactSmallnessStar`) guarantees a uniform a priori bound $\|\bm{u}_\delta(t)\|_{\mathcal{V}} \le M_{\mathrm{sol}}$ across all $\delta > 0$ and $t \in [0, T]$ (`uniform_bound_perturbed_fidhvi`), evaluating the perturbation estimate along the solution trajectory yields the stated uniform and pointwise convergence as $\delta \to 0^+$ (`converges_perturbed_fidhvi_of_linear_trajectory_bound_impulsive`, `converges_perturbed_contact_abstract`).

---

### 4. $L^1$ Integrability at $0$ in $\bm{H}(j_\nu)$ and $\bm{H}(j_\tau)$ (Section 5, lines 736–760)

- **Source passage**:
  - Section 5, hypotheses $\bm{H}(j_\nu)$ and $\bm{H}(j_\tau)$, lines 736–760: require measurability in $x$, local Lipschitz continuity in the second argument, linear Clarke subgradient growth, and relaxed monotonicity.
- **Observation**:
  - Defining the contact superpotential functional $J(t, w) = \int_{\Sigma_3} (j_\nu(x, w_\nu(x)) + j_\tau(x, \bm{w}_\tau(x)))\,d\sigma$ as a finite Lebesgue integral on $L^2(\Sigma_3; \mathbb{R}^d)$ requires $j_\nu(\cdot, 0), j_\tau(\cdot, \bm{0}) \in L^1(\Sigma_3)$ (from which integrability at every $w \in L^2(\Sigma_3; \mathbb{R}^d)$ follows via the linear subgradient growth bound).
- **Formalization**:
  - `HypContactJNu` and `HypContactJTau` include `Integrable (fun x ↦ j_ν x 0) μ₃` and `Integrable (fun x ↦ j_τ x 0) μ₃` explicitly so `contactPotentialJ` is well-defined and finite everywhere on $L^2(\Sigma_3; \mathbb{R}^d)$.

---

### 5. $H^1$-Norm Korn Scaling in Section 5 (Section 5, lines 697–768 & 820)

- **Source passage**:
  - Section 5, lines 697–768 and 820: equips $\mathcal{V} = \{v \in H^1(\Omega; \mathbb{R}^d) \mid v = 0 \text{ on } \Sigma_1\}$ with the strain inner product $(\bm{u}, \bm{v})_{\mathcal{V}} = (\bm{\varepsilon}(\bm{u}), \bm{\varepsilon}(\bm{v}))_{\mathcal{H}}$ and sets $m_A = m_{\mathbb{A}}$ in `(HA)` and $\bm{H}(0)$.
- **Observation**:
  - In Lean, `ContactDisplacementSpace` (`MixedDirichletH1Vec`) is equipped with the standard $H^1(\Omega; \mathbb{R}^d)$ Sobolev norm, which is equivalent to the strain norm via Korn's first clamped inequality `C_korn * ‖u‖² ≤ ‖ε(u)‖²` (`exists_korn_bound_contactDisplacementSpace`, proved from connectedness of $\Omega$ and `IsContactBoundaryPartition`).
- **Formalization**:
  - Under the standard $H^1(\Omega; \mathbb{R}^d)$ norm, `contactElasticOp` satisfies `(HA)` with strong monotonicity modulus $m_A = m_{\mathbb{A}} C_{\mathrm{korn}}$ (`hypA_contactElasticOp`), and Theorems 5.1 and 5.2 invoke `HypContactSmallness` and `HypContactSmallnessStar` with $m_A = m_{\mathbb{A}} C_{\mathrm{korn}}$ and $0 < c_0$ bounding both $\|\gamma\|_{\mathcal{V} \to L^2(\Sigma_3)}$ and $\|\gamma_{\Sigma_2}\|_{\mathcal{V} \to L^2(\Sigma_2)}$.

---

### 6. Explicit Separability in Lemma 2.2 (`browderHess_surjective`, Section 2)

- **Source passage**:
  - Section 1 assumes $Y, Z_1, Z_2$ are reflexive and separable Banach spaces globally, while the standalone statement of Lemma 2.2 mentions only reflexivity of $U_0$.
- **Formalization**:
  - `browderHess_surjective` makes `[TopologicalSpace.SeparableSpace U₀]` explicit as a typeclass argument, matching the Section 1 standing assumption and satisfied automatically by `ContactDisplacementSpace` in Section 5.

## Source & Attribution

- **Title**: *A new class of fractional impulsive differential hemivariational inequalities with an application*
- **Authors / Creators**: Yun-hua Weng, Tao Chen, Nan-jing Huang, Donal O'Regan
- **Source**: `arXiv:2011.07789v1` (<https://arxiv.org/abs/2011.07789>)
- **Copyright**: Copyright © 2020 Yun-hua Weng, Tao Chen, Nan-jing Huang, Donal O'Regan
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: Provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation constitute an AI-generated adapted work translating and formalizing the mathematical definitions, theorem statements, and proofs of `arXiv:2011.07789v1`.
- **Non-Endorsement**: No endorsement of this formalization by the original authors is implied.
