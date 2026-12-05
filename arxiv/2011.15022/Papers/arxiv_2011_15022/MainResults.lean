module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Deep Sarkar, "Boundary behaviour of
   the Span metric and its higher-order curvatures", arXiv:2011.15022 (v1),
   https://arxiv.org/abs/2011.15022v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15022.BoundaryComparability
public import Papers.arxiv_2011_15022.Localization
public import Papers.arxiv_2011_15022.ScaledConvergence

/-!
# Capstone Main Results and Doubly-Connected Annulus Instantiations

This module re-exports the boundary comparability, metric equivalence, scaled Bergman-kernel
convergence, and higher-order curvature theorems for Amar Deep Sarkar, *Boundary behaviour of the
Span metric and its higher-order curvatures* (`arXiv:2011.15022v1`), and instantiates all main
results jointly on genuine non-simply-connected $2$-connected planar annuli
$B(c, R) \setminus \overline{B}(c, r)$ ($0 < r < R$) and on the canonical annulus
`standardAnnulus = B(0, 2) \ closedBall(0, 1)` at both outer ($p = 2$) and inner ($p = 1$)
$C^2$-smooth boundary points, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_15022.standardAnnulus`: the doubly-connected planar annulus
  $B(0, 2) \setminus \overline{B}(0, 1)$, together with `isLConnectedJordanDomain_standardAnnulus`,
  `isFinitelyConnectedJordanDomain_standardAnnulus`, `not_isSimplyConnected_standardAnnulus`,
  `isC2SmoothDomain_standardAnnulus`, `isC2BoundaryPoint_standardAnnulus_two`, and
  `isC2BoundaryPoint_standardAnnulus_one`.
* `Papers.arxiv_2011_15022.annulus_joint_boundary_and_global_behaviour`: joint instantiation on
  arbitrary concentric annuli $B(c, R) \setminus \overline{B}(c, r)$ ($0 < r < R$) of outer and
  inner boundary localization, exact quadratic boundary asymptotics, local and global metric
  comparability (quasi-hyperbolic, Carathéodory, and Kobayashi), and higher-order curvature limits.
* `Papers.arxiv_2011_15022.standardAnnulus_joint_main_results`: parameter-free joint
  non-vacuity witness on `standardAnnulus` at $p_{\mathrm{out}} = 2$ and $p_{\mathrm{in}} = 1$.

## Source correspondence

* Abstract (`main.tex`, line 178), Theorem 1.1
  (, lines 283–290, 598–620), Theorem 1.2 (,
  lines 297–303, 667–669), Proposition 3.2 (,
  lines 432–437), Theorem 3.4 (, lines 522–524),
  Proposition 3.5 (, lines 623–625),
  Corollary 3.6 (, lines 642–644), and
  Corollary 3.7 (, lines 649–661).

## Formalization Notes

See `Papers.arxiv_2011_15022.BoundaryComparability` and `README.md#formalization-notes` for
the quadratic pullback exponent note on Theorem 1.1 (`arXiv:2011.15022v1`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2011_15022

/-! ### Canonical Doubly-Connected Planar Annulus and Joint Main-Theorem Instantiations -/

/-- The canonical doubly-connected planar annulus $A = B(0, 2) \setminus \overline{B}(0, 1)$. -/
@[expose] noncomputable def standardAnnulus : Set ℂ :=
  Metric.ball (0 : ℂ) 2 \ Metric.closedBall (0 : ℂ) 1

/-- Definitional unfolding of `standardAnnulus`. -/
theorem standardAnnulus_def :
    standardAnnulus = Metric.ball (0 : ℂ) 2 \ Metric.closedBall (0 : ℂ) 1 := rfl

/-- `standardAnnulus` is a $2$-connected bounded planar Jordan domain. -/
theorem isLConnectedJordanDomain_standardAnnulus :
    IsLConnectedJordanDomain 2 standardAnnulus :=
  isLConnectedJordanDomain_annulus 0 zero_lt_one one_lt_two

/-- `standardAnnulus` is a finitely connected bounded planar Jordan domain. -/
theorem isFinitelyConnectedJordanDomain_standardAnnulus :
    IsFinitelyConnectedJordanDomain standardAnnulus :=
  isFinitelyConnectedJordanDomain_annulus 0 zero_lt_one one_lt_two

/-- `standardAnnulus` is genuinely multiply connected (not simply connected). -/
theorem not_isSimplyConnected_standardAnnulus :
    ¬ IsSimplyConnected standardAnnulus :=
  not_isSimplyConnected_annulus 0 zero_lt_one one_lt_two

/-- `standardAnnulus` is a bounded $C^2$-smooth planar domain. -/
theorem isC2SmoothDomain_standardAnnulus :
    IsC2SmoothDomain standardAnnulus :=
  isC2SmoothDomain_annulus 0 zero_lt_one one_lt_two

/-- The outer boundary point $2 \in \{|z| = 2\}$ is a $C^2$-smooth boundary point of
`standardAnnulus`. -/
theorem isC2BoundaryPoint_standardAnnulus_two :
    IsC2BoundaryPoint standardAnnulus (2 : ℂ) :=
  isC2BoundaryPoint_annulus_outer zero_lt_one one_lt_two (by simp)

/-- The inner boundary point $1 \in \{|z| = 1\}$ is a $C^2$-smooth boundary point of
`standardAnnulus`. -/
theorem isC2BoundaryPoint_standardAnnulus_one :
    IsC2BoundaryPoint standardAnnulus (1 : ℂ) :=
  isC2BoundaryPoint_annulus_inner zero_lt_one one_lt_two (by simp)

/-- **Joint boundary and global behaviour on concentric doubly-connected annuli**: for every
$c \in \mathbb{C}$, $0 < r < R$, outer boundary point $p_{\mathrm{out}} \in \partial B(c, R)$, and
inner boundary point $p_{\mathrm{in}} \in \partial B(c, r)$, the $2$-connected non-simply-connected
annulus $A = B(c, R) \setminus \overline{B}(c, r)$ simultaneously satisfies boundary localization,
exact quadratic boundary asymptotics $s_A(z)\,\mathrm{dist}(z, \partial A)^2 \to 1/4$, global
uniform comparability with the quasi-hyperbolic, Carathéodory, and Kobayashi metrics, and boundary
convergence of all higher-order curvatures
$\kappa_n(z : s_A) \to -\bigl(\prod_{k=1}^{n+1} k!\bigr)^2$ at both $p_{\mathrm{out}}$ and
$p_{\mathrm{in}}$. -/
theorem annulus_joint_boundary_and_global_behaviour (c : ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {pOut pIn : ℂ}
    (hpOut : pOut ∈ Metric.sphere c R) (hpIn : pIn ∈ Metric.sphere c r) :
    let A := Metric.ball c R \ Metric.closedBall c r
    IsLConnectedJordanDomain 2 A ∧
      ¬ IsSimplyConnected A ∧
      IsC2SmoothDomain A ∧
      IsC2BoundaryPoint A pOut ∧
      IsC2BoundaryPoint A pIn ∧
      (∃ U : Set ℂ, IsOpen U ∧ pOut ∈ U ∧ IsSimplyConnected (U ∩ A) ∧
        Tendsto (fun z ↦ spanMetric (U ∩ A) z / spanMetric A z) (𝓝[A] pOut) (𝓝 1)) ∧
      (∃ U : Set ℂ, IsOpen U ∧ pIn ∈ U ∧ IsSimplyConnected (U ∩ A) ∧
        Tendsto (fun z ↦ spanMetric (U ∩ A) z / spanMetric A z) (𝓝[A] pIn) (𝓝 1)) ∧
      Tendsto (fun z ↦ spanMetric A z * (Metric.infDist z (frontier A)) ^ 2)
        (𝓝[A] pOut) (𝓝 (1 / 4)) ∧
      Tendsto (fun z ↦ spanMetric A z * (Metric.infDist z (frontier A)) ^ 2)
        (𝓝[A] pIn) (𝓝 (1 / 4)) ∧
      UniformlyComparableOn (spanMetric A)
        (fun z ↦ 1 / (Metric.infDist z (frontier A)) ^ 2) A ∧
      UniformlyComparableOn (spanMetric A)
        (fun z ↦ (Complex.caratheodoryReiffenOn A z 1) ^ 2) A ∧
      UniformlyComparableOn (spanMetric A) (fun z ↦ (Complex.kobayashiMetric A z 1) ^ 2) A ∧
      (∀ n : ℕ, Tendsto (spanHigherCurvature n A) (𝓝[A] pOut)
        (𝓝 (-(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2))) ∧
      (∀ n : ℕ, Tendsto (spanHigherCurvature n A) (𝓝[A] pIn)
        (𝓝 (-(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2))) := by
  have hL : IsLConnectedJordanDomain 2 (Metric.ball c R \ Metric.closedBall c r) :=
    isLConnectedJordanDomain_annulus c hr hrR
  have hF : IsFinitelyConnectedJordanDomain (Metric.ball c R \ Metric.closedBall c r) :=
    isFinitelyConnectedJordanDomain_annulus c hr hrR
  have hS : IsC2SmoothDomain (Metric.ball c R \ Metric.closedBall c r) :=
    isC2SmoothDomain_annulus c hr hrR
  have hOut : IsC2BoundaryPoint (Metric.ball c R \ Metric.closedBall c r) pOut :=
    isC2BoundaryPoint_annulus_outer hr hrR hpOut
  have hIn : IsC2BoundaryPoint (Metric.ball c R \ Metric.closedBall c r) pIn :=
    isC2BoundaryPoint_annulus_inner hr hrR hpIn
  have hpOut_fr : pOut ∈ frontier (Metric.ball c R \ Metric.closedBall c r) := by
    obtain ⟨_, _, hC2⟩ := isC2BoundaryPoint_iff.mp hOut
    exact hC2.2.2.1
  have hpIn_fr : pIn ∈ frontier (Metric.ball c R \ Metric.closedBall c r) := by
    obtain ⟨_, _, hC2⟩ := isC2BoundaryPoint_iff.mp hIn
    exact hC2.2.2.1
  exact ⟨hL,
    not_isSimplyConnected_annulus c hr hrR,
    hS,
    hOut,
    hIn,
    hL.exists_isSimplyConnected_tendsto_spanMetric_div hpOut_fr,
    hL.exists_isSimplyConnected_tendsto_spanMetric_div hpIn_fr,
    tendsto_spanMetric_mul_infDist_frontier_sq hF hOut,
    tendsto_spanMetric_mul_infDist_frontier_sq hF hIn,
    uniformlyComparableOn_spanMetric_inv_infDist_sq hF hS,
    uniformlyComparableOn_spanMetric_caratheodoryReiffenOn_sq hF hS,
    uniformlyComparableOn_spanMetric_kobayashiMetric_sq hF hS,
    tendsto_spanHigherCurvature_nhdsWithin hF hOut,
    tendsto_spanHigherCurvature_nhdsWithin hF hIn⟩

/-- **Concrete parameter-free joint main-theorem instantiation** on `standardAnnulus = B(0, 2) \
closedBall(0, 1)` at the outer boundary point $2 \in \partial A$ and the inner boundary point
$1 \in \partial A$. -/
theorem standardAnnulus_joint_main_results :
    IsLConnectedJordanDomain 2 standardAnnulus ∧
      ¬ IsSimplyConnected standardAnnulus ∧
      IsC2SmoothDomain standardAnnulus ∧
      IsC2BoundaryPoint standardAnnulus (2 : ℂ) ∧
      IsC2BoundaryPoint standardAnnulus (1 : ℂ) ∧
      (∃ U : Set ℂ, IsOpen U ∧ (2 : ℂ) ∈ U ∧ IsSimplyConnected (U ∩ standardAnnulus) ∧
        Tendsto (fun z ↦ spanMetric (U ∩ standardAnnulus) z / spanMetric standardAnnulus z)
          (𝓝[standardAnnulus] (2 : ℂ)) (𝓝 1)) ∧
      (∃ U : Set ℂ, IsOpen U ∧ (1 : ℂ) ∈ U ∧ IsSimplyConnected (U ∩ standardAnnulus) ∧
        Tendsto (fun z ↦ spanMetric (U ∩ standardAnnulus) z / spanMetric standardAnnulus z)
          (𝓝[standardAnnulus] (1 : ℂ)) (𝓝 1)) ∧
      Tendsto (fun z ↦ spanMetric standardAnnulus z *
          (Metric.infDist z (frontier standardAnnulus)) ^ 2)
        (𝓝[standardAnnulus] (2 : ℂ)) (𝓝 (1 / 4)) ∧
      Tendsto (fun z ↦ spanMetric standardAnnulus z *
          (Metric.infDist z (frontier standardAnnulus)) ^ 2)
        (𝓝[standardAnnulus] (1 : ℂ)) (𝓝 (1 / 4)) ∧
      UniformlyComparableOn (spanMetric standardAnnulus)
        (fun z ↦ 1 / (Metric.infDist z (frontier standardAnnulus)) ^ 2) standardAnnulus ∧
      UniformlyComparableOn (spanMetric standardAnnulus)
        (fun z ↦ (Complex.caratheodoryReiffenOn standardAnnulus z 1) ^ 2) standardAnnulus ∧
      UniformlyComparableOn (spanMetric standardAnnulus)
        (fun z ↦ (Complex.kobayashiMetric standardAnnulus z 1) ^ 2) standardAnnulus ∧
      (∀ n : ℕ, Tendsto (spanHigherCurvature n standardAnnulus) (𝓝[standardAnnulus] (2 : ℂ))
        (𝓝 (-(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2))) ∧
      (∀ n : ℕ, Tendsto (spanHigherCurvature n standardAnnulus) (𝓝[standardAnnulus] (1 : ℂ))
        (𝓝 (-(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2))) :=
  annulus_joint_boundary_and_global_behaviour 0 zero_lt_one one_lt_two (by simp) (by simp)

end Papers.arxiv_2011_15022
