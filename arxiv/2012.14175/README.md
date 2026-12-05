# Hadamard Product and Resurgence Theory (`arXiv:2012.14175v1`)

Lean 4 formalization of *Hadamard Product and Resurgence Theory* by Yong Li, David Sauzin, and Shanzhong Sun (`arXiv:2012.14175v1`, December 2020).

## Formalization Notes

All findings below refer to the compiled source `main.tex` (`arXiv:2012.14175v1`, December 2020) and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv-2012.14175/ErrataCounterexamples.lean`. Both items concern Definition 2.2 and are cleanly repaired in `Papers.arxiv_2012_14175.IsAdaptedDeformation` (`ContourDeformation.lean`) so that every downstream lemma, corollary, and Theorem A holds unconditionally.

### 1. Local vs. Global Lipschitz Regularity in Definition 2.2

- **Compiled location**: `main.tex:1400-1426` (Definition 2.2), in relation to `main.tex:1544-1547` (Lemma 3.1), `main.tex:1576-1623` (Corollary 3.2), and `main.tex:1724-1785` (Section 3.2 construction).
- **Note**: Definition 2.2 asks for a family $(\Psi_t)_{t \in I}$ of "Lipschitz homeomorphisms of $\mathbb{C}$" (globally Lipschitz on $\mathbb{C}$), whereas Lemma 3.1 (`main.tex:1546-1547`) proves that the flow maps $\Phi^{t^*, t}$ of a locally Lipschitz vector field with linear growth $|X(t, \zeta)| \le K|\zeta|$ are *locally* Lipschitz homeomorphisms of $\mathbb{C}$. On an infinite closed discrete set $A$, the vector field constructed via Corollary 3.2 and Section 3.2 need not have globally Lipschitz time-$1$ flow $\Psi_1$.
- **Counterexample (`Papers.arxiv_2012_14175.corcXPsit_counterexample_witness`, `Papers.arxiv_2012_14175.corcXPsit_literal_defdeformidga_false`)**: Take $A = \{3^k \mid k \in \mathbb{N}\}$, $B = \{1\}$ (so $a = b = 1$), $\gamma(t) = \frac{1}{2} + \frac{t}{4}$, $\varepsilon = \frac{1}{8}$, and $c(t, \zeta) = \eta(\zeta) \frac{\zeta}{\gamma(t)}$ as in Section 3.2. Every hypothesis of Corollary 3.2 is satisfied, yet $\Psi_1(3^k) = 3^k$ while $\Psi_1(3^k + \frac{1}{8}) = (3^k + \frac{1}{8}) \cdot \frac{3}{2}$ for all $k \ge 1$, so $|\Psi_1(3^k + \frac{1}{8}) - \Psi_1(3^k)| = \frac{1}{2} \cdot 3^k + \frac{3}{16} \to \infty$ across pairs at fixed distance $\frac{1}{8}$.
- **Formalization repair**: `IsAdaptedDeformation` uses `LocallyLipschitz (Ψ t)` (`∀ t : I, LocallyLipschitz (Ψ t)`), matching the regularity proved in Lemma 3.1 and sufficient for the contour deformation argument in Lemma 2.3.

### 2. Joint Continuity in $t$ in Definition 2.2

- **Compiled location**: `main.tex:1400-1426` (Definition 2.2), in relation to `main.tex:1428-1496` (Lemma 2.3).
- **Note**: Definition 2.2 specifies conditions on each slice $\Psi_t$ individually together with $\Psi_0 = \mathrm{id}_{\mathbb{C}}$, without explicitly requiring continuity in $t$ (or joint continuity of $(t, \zeta) \mapsto \Psi_t(\zeta)$ on $I \times \mathbb{C}$). However, the proof of Lemma 2.3 (`main.tex:1491-1494`) deforms $\Psi_t(C_\rho)$ continuously to $\Psi_{t'}(C_\rho)$ for $t < t'$ close enough and analytically continues $f(\zeta)$ and $g(\xi/\zeta)$ along $t \mapsto \Psi_t(\zeta)$.
- **Counterexample (`Papers.arxiv_2012_14175.contfodotg_counterexample_witness`, `Papers.arxiv_2012_14175.contfodotg_literal_defdeformidga_false`, `Papers.arxiv_2012_14175.contfodotg_singleValued_literal_defdeformidga_false`)**: Take $A = B = \{1\}$, $f(\xi) = g(\xi) = (1 - \xi)^{-1}$, constant path $\gamma(t) = \frac{1}{2}$, $\rho = \frac{3}{4}$, and $\Psi_0 = \mathrm{id}_{\mathbb{C}}$, $\Psi_t(z) = \overline{z}$ for $t \in (0, 1]$. Every $\Psi_t$ is globally $1$-Lipschitz and satisfies $\Psi_0 = \mathrm{id}_{\mathbb{C}}$, $\Psi_t(0) = 0$, $\Psi_t(1) = 1$, and $\Psi_t(\frac{1}{2}) = \frac{1}{2}$, yet complex conjugation reverses the orientation of $C_\rho$ so the deformed contour integral at $t = 1, \xi = \frac{1}{2}$ evaluates to $-2$ whereas the analytic continuation of $f \odot g$ along $\gamma$ takes the value $2$.
- **Formalization repair**: `IsAdaptedDeformation` includes `Continuous (fun p : I × ℂ ↦ Ψ p.1 p.2)`, which holds automatically for the flow maps `Φ^{0, t}` in Lemma 3.1 (`localLipFlow_continuous`) and justifies both analytic continuation along $t \mapsto \Psi_t(\zeta)$ and Cauchy invariance in Lemma 2.3.

## Source & Attribution

- **Title**: *Hadamard Product and Resurgence Theory*
- **Author(s)**: Yong Li, David Sauzin, Shanzhong Sun
- **Copyright**: Copyright © 2020 Yong Li, David Sauzin, Shanzhong Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.14175v1 (`arXiv:2012.14175v1`); arXiv math.CV (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules compile cleanly with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Every compiled definition, lemma, theorem, corollary, example, and remark in `main.tex` (`arXiv:2012.14175v1`) is formalized and proved inside `namespace Papers.arxiv_2012_14175`.

Definition 2.2 (`main.tex:1400-1426`) requires two minor formalization repairs relative to its literal wording—requiring *locally* Lipschitz homeomorphisms rather than globally Lipschitz homeomorphisms, and joint continuity on $[0, 1] \times \mathbb{C}$—which match the flow properties proved in Lemma 3.1. Both discrepancies are documented in `## Formalization Notes` and demonstrated by explicit counterexamples in `ErrataCounterexamples.lean`. Under the amended definition `IsAdaptedDeformation`, all downstream statements (Corollary 3.2, Lemma 2.3, Theorem A, and the resurgence stability corollary) hold in full; in particular, `isOmContinuable_hadamardMul` also generalizes Theorem A from nonempty to arbitrary closed discrete subsets $A, B \subseteq \mathbb{C}$.

## Module Overview

- `Papers/arxiv-2012.14175.lean` — Root export module for `Papers.arxiv_2012_14175`.
- `Papers/arxiv-2012.14175/HadamardProduct.lean` — Disc of convergence `openDiscOfConvergence`, Hadamard product circle/interval integral formulas (`hadamardMul_eq_circleIntegral`, `hadamardMul_eq_intervalIntegral`, Eq. `(1.7)`), shifted formal Borel transform (`shiftedBorelTransform`, `expOneSeries`), multiplicative relation `hadamardMul_shiftedBorelTransform`, and additive convolution identity `shiftedBorelTransform_mul_eq_integral` (Eq. `(1.6)`).
- `Papers/arxiv-2012.14175/Continuability.lean` — Closed discrete subset characterization (`isClosed_and_discreteTopology_iff_finite_inter_closedBall`, Eq. `(2.3)`), minimum nonzero modulus (`exists_min_norm_of_closed_discrete`), Lemma 2.1 (`closed_discrete_zero_union_mul`), Definition 1.1 (`IsOmContinuable`), `Ω`-resurgence (`IsOmResurgent`), and slit-plane radius lower bounds (`le_radius_of_isOmContinuable`).
- `Papers/arxiv-2012.14175/PathReduction.lean` — Section 2 reduction `continuesAlong_of_continuesAlong_c1Lip_near_zero` reducing `IsOmContinuable` to $C^1$ paths with Lipschitz derivative starting in $0 < \|\gamma(0)\| < r_{\mathrm{bound}}$.
- `Papers/arxiv-2012.14175/ContourDeformation.lean` — Repaired adapted deformation `IsAdaptedDeformation` (Definition 2.2), telescoping local-primitive Cauchy invariance `integral_eq_integral_of_close_absolutelyContinuous_loops`, and Lemma 2.3 (`hadamardMul_deformed_contour_continuation`, `continuesAlong_hadamardMul_of_isAdaptedDeformation`).
- `Papers/arxiv-2012.14175/VectorFieldFlow.lean` — Global flow `localLipFlow` and homeomorphism family `localLipFlowHomeomorph` for locally Lipschitz vector fields with linear growth (`norm_localLipFlow_le`, `locallyLipschitz_localLipFlow`, Lemma 3.1), plus Corollary 3.2 (`flow_of_localLip_c_adapted`).
- `Papers/arxiv-2012.14175/MainTheorem.lean` — Separation bounds (`exists_delta_M_of_path_avoiding`, `exists_eps_ineq`, `infDist_div_ge_of_eps`), cutoff field (`cutoffEta`, `adaptedCoeffField`, `adaptedDeformation_of_c1Lip_path`), **Theorem A** (`isOmContinuable_hadamardMul`), **resurgence corollary** (`isOmResurgent_expOne_hadamardMul`), finite-$B$ remark (`finiteBEta`, `finiteBCoeffField`, `adaptedDeformation_of_c1Lip_path_finiteB`), and positive non-vacuity witnesses.
- `Papers/arxiv-2012.14175/Examples.lean` — Section 1 examples (`negLogOneSubSeries`, `negLogDivSeries`, `dilogSeries`, `evalAt_dilogSeries_eq_integral`, `isOmContinuable_negLogOneSubSeries`, `isOmContinuable_dilogSeries`, `isOmContinuable_negLogDivSeries`), necessity of $0 \in \Omega$ (`not_isOmContinuable_singleton_one_dilogSeries`), and multi-point non-vacuity witnesses (`nonvacuity_multipoint_hadamard`).
- `Papers/arxiv-2012.14175/ErrataCounterexamples.lean` — Compiling standard-Lean-axioms counterexamples and quantified refutations for the two literal discrepancies in Definition 2.2.
