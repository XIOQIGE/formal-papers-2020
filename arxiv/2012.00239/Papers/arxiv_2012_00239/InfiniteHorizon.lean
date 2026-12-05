module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi, Mohammad M. Baharloo, Amir
   G. Aghdam, "Optimal Distributed Control for Leader-Follower Networks: A Scalable Design",
   arXiv:2012.00239 (v1), https://arxiv.org/abs/2012.00239. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2012_00239.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Infinite-Horizon Distributed Optimal Control for Leader-Follower Networks

Formalization of infinite-horizon objectives, algebraic Riccati equations, Assumption 3 (literal
and repaired), stabilizing DARE existence/uniqueness, stationary optimal decentralized strategy, and
Schur-stable second-moment trajectory stability bounds for the infinite-horizon leader-follower LQR
problem of Arabneydi, Baharloo, and Aghdam (2020) under standard Lean axioms. Discrete time
stages are zero-indexed in `ℕ`.

## Main declarations

- Objectives & Tonelli bridge: `centralizedInfiniteCostENNReal`,
  `decentralizedInfiniteCostENNReal`, `centralizedInfiniteCost`, `decentralizedInfiniteCost`,
  `centralizedInfiniteCostENNReal_eq_ofReal`, `decentralizedInfiniteCostENNReal_eq_ofReal`,
  `centralizedErgodicCostENNReal`, `decentralizedErgodicCostENNReal`, `centralizedErgodicCost`,
  `decentralizedErgodicCost`.
- Algebraic Riccati equations & stationary gains: `IsPaperBreveARE`, `IsPaperBarARE`,
  `isPaperBreveARE_iff_riccatiStep`, `isPaperBarARE_iff_riccatiStep`, `infBreveGain`,
  `infBarGain`, `infBreveGain_eq_neg_lqrGain`, `infBarGain_eq_neg_lqrGain`, `barL11`, `barL12`,
  `barL21`, `barL22`.
- Assumptions, DARE solutions & stationary strategy: `IsPaperInfiniteAssumptions`,
  `IsRepairedInfiniteAssumptions`, `infBreveM`, `infBarM`, `isStabilizingDARE_infBreveM`,
  `isStabilizingDARE_infBarM`, `existsUnique_stabilizing_paperBreveARE`,
  `existsUnique_stabilizing_paperBarARE`, `infOptimalStrategy`,
  `isMeasurableDecentralized_infOptimalStrategy`, `infOptimalStrategy_sumElim_meanField_eq`,
  `infOptimalStrategy_devField_eq`.
- Trajectory stability & quadratic helpers: `quad_le_sum_abs_mul_dotProduct`,
  `meanField_add_devField_dotProduct`,
  `memLp_and_summable_of_centralizedInfiniteCostENNReal_ne_top`,
  `schur_trajectory_second_moment_bounds`, `summable_of_schur_trajectory`.
- Optimal value traces & discounted noise summability: `noiseStageTrace`, `infOptimalValue`,
  `summable_discounted_noise_of_bounded`.

## Source correspondence

From `final1.tex` (`arXiv:2012.00239v1`, Section IV):
- Discounted and ergodic objectives: `centralizedInfiniteCostENNReal`, `centralizedInfiniteCost`,
  `centralizedErgodicCostENNReal`, `centralizedErgodicCost`.
- Infinite-horizon stabilizability/detectability assumption: `IsPaperInfiniteAssumptions` (literal)
  and `IsRepairedInfiniteAssumptions` (using `(Q + P + H)^{1/2}`).
- Algebraic Riccati equations and stationary feedback gains: `IsPaperBreveARE`, `IsPaperBarARE`,
  `infBreveGain`, `infBarGain`, `barL11`–`barL22`.
- Stationary decentralized strategy: `infOptimalStrategy`.

## Formalization Notes

- The literal infinite-horizon detectability assumption states detectability of
  $(\sqrt{\beta} A, Q^{1/2})$, which differs from the deviation stage-cost weight $Q + P + H$ in
  the deviation ARE when $P + H \ne 0$; `IsPaperInfiniteAssumptions` records the literal condition
  and `IsRepairedInfiniteAssumptions` replaces $Q^{1/2}$ by $(Q + P + H)^{1/2}$.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2012_00239

section PrivateHelpers
private lemma measurable_mulVec {d₁ d₂ : Type*} [Fintype d₂] (M : Matrix d₁ d₂ ℝ) :
    Measurable (fun v : d₂ → ℝ ↦ M *ᵥ v) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simpa [mulVec, dotProduct] using Finset.measurable_fun_sum Finset.univ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j)

private lemma measurable_dotProduct {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    {f g : Ω → d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ f ω ⬝ᵥ g ω) :=
  Finset.measurable_fun_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply k).comp hf).mul ((measurable_pi_apply k).comp hg)

private lemma posSemidef_quad_nonneg {d : Type*} [Fintype d] {S : Matrix d d ℝ}
    (hS : S.PosSemidef) (v : d → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {d : Type*} [Fintype d] {S : Matrix d d ℝ}
    (hS : S.PosDef) (v : d → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma inv_smul_field {d : Type*} [Fintype d] [DecidableEq d]
    {c : ℝ} (hc : c ≠ 0) (M : Matrix d d ℝ) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hdet : IsUnit M.det
  · let : Invertible c := invertibleOfNonzero hc
    simpa [invOf_eq_inv] using Matrix.inv_smul (A := M) c hdet
  · have hdet_c : ¬ IsUnit (c • M).det := by
      intro h
      apply hdet
      rw [Matrix.det_smul, isUnit_iff_ne_zero] at h
      rw [isUnit_iff_ne_zero]
      exact fun h0 ↦ h (by simp [h0])
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      Matrix.nonsing_inv_apply_not_isUnit _ hdet_c, smul_zero]

private lemma add_dotProduct_add_le_two_mul {d : Type*} [Fintype d] (u v : d → ℝ) :
    (u + v) ⬝ᵥ (u + v) ≤ 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
  have hnn : 0 ≤ (u - v) ⬝ᵥ (u - v) := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  have h1 : (u + v) ⬝ᵥ (u + v) + (u - v) ⬝ᵥ (u - v) = 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith
end PrivateHelpers

section QuadraticHelpers
/-- Bound a quadratic form `v ⬝ᵥ (M *ᵥ v)` by the $\ell^1$-entry norm of `M` times `v ⬝ᵥ v`. -/
theorem quad_le_sum_abs_mul_dotProduct {d : Type*} [Fintype d]
    (M : Matrix d d ℝ) (v : d → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ (∑ i : d, ∑ j : d, |M i j|) * (v ⬝ᵥ v) := by
  have hsq : ∀ i : d, v i ^ 2 ≤ v ⬝ᵥ v := fun i ↦ by
    simpa only [dotProduct, sq] using
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
  have hterm : ∀ i j : d, v i * (M i j * v j) ≤ |M i j| * (v ⬝ᵥ v) := fun i j ↦ by
    have hab : v i * (M i j * v j) ≤ |M i j| * ((v i ^ 2 + v j ^ 2) / 2) := by
      have h1 : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
        nlinarith [sq_nonneg (|v i| - |v j|), abs_mul (v i) (v j), sq_abs (v i), sq_abs (v j)]
      calc v i * (M i j * v j) = M i j * (v i * v j) := by ring
        _ ≤ |M i j * (v i * v j)| := le_abs_self _
        _ = |M i j| * |v i * v j| := abs_mul _ _
        _ ≤ |M i j| * ((v i ^ 2 + v j ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h2 : (v i ^ 2 + v j ^ 2) / 2 ≤ v ⬝ᵥ v := by linarith [hsq i, hsq j]
    exact hab.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  calc v ⬝ᵥ (M *ᵥ v) = ∑ i : d, ∑ j : d, v i * (M i j * v j) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i : d, ∑ j : d, |M i j| * (v ⬝ᵥ v) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (∑ i : d, ∑ j : d, |M i j|) * (v ⬝ᵥ v) := by
        simp only [← Finset.sum_mul]

/-- Orthogonal decomposition of the average squared Euclidean norm into mean-field and deviation
components. -/
theorem meanField_add_devField_dotProduct {n : ℕ} (hn : 1 ≤ n) {d : Type*} [Fintype d]
    (v : Fin n → d → ℝ) :
    meanField v ⬝ᵥ meanField v + (n : ℝ)⁻¹ * ∑ i : Fin n, devField v i ⬝ᵥ devField v i =
      (n : ℝ)⁻¹ * ∑ i : Fin n, v i ⬝ᵥ v i := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hz : ∑ i : Fin n, devField v i = 0 := sum_devField_eq_zero hn v
  have hcross : ∑ i : Fin n, 2 * (devField v i ⬝ᵥ meanField v) = 0 := by
    rw [← Finset.mul_sum]
    have hsum : ∑ i : Fin n, devField v i ⬝ᵥ meanField v = 0 := by
      simp only [dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hzk : (∑ i : Fin n, devField v i) k = 0 := congrFun hz k
      rw [Finset.sum_apply] at hzk
      rw [← Finset.sum_mul, hzk, zero_mul]
    rw [hsum, mul_zero]
  have hexp : ∀ i : Fin n, v i ⬝ᵥ v i =
      meanField v ⬝ᵥ meanField v + devField v i ⬝ᵥ devField v i +
        2 * (devField v i ⬝ᵥ meanField v) := fun i ↦ by
    rw [← devField_add_meanField v i, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (meanField v) (devField v i)]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [hcross, add_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
end QuadraticHelpers

/-! ### 1. Infinite-horizon discounted and undiscounted ergodic objectives -/

section InfiniteHorizonObjectives
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
variable (μ : Measure Ω) (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
variable (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
variable (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
variable (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
variable (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ)

/-- Extended-nonnegative (`ℝ≥0∞`) infinite-horizon $\beta$-discounted cost of a centralized
strategy `g`. -/
noncomputable def centralizedInfiniteCostENNReal (g : CentralizedStrategy n dx du) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (β ^ t * stageCost Q0 Q P H R0 R
    (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)
    (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)
    (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)
    (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)) ∂μ

theorem centralizedInfiniteCostENNReal_def (g : CentralizedStrategy n dx du) :
    centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
      ∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (β ^ t * stageCost Q0 Q P H R0 R
        (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) g t)
        (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) g t)
        (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) g t)
        (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) g t)) ∂μ := rfl

/-- Extended-nonnegative (`ℝ≥0∞`) infinite-horizon $\beta$-discounted cost of a decentralized
strategy `g`. -/
noncomputable def decentralizedInfiniteCostENNReal (g : DecentralizedStrategy n dx du) : ℝ≥0∞ :=
  centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
    x0_init x_init w0 w g.toCentralized

@[simp, grind =]
lemma decentralizedInfiniteCostENNReal_def (g : DecentralizedStrategy n dx du) :
    decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
      centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g.toCentralized := rfl

/-- Real-valued infinite-horizon $\beta$-discounted cost $\sum_{t=0}^\infty \beta^t
\mathbb{E}[\mathrm{stageCost}_t]$ of a centralized strategy `g`. -/
noncomputable def centralizedInfiniteCost (g : CentralizedStrategy n dx du) : ℝ :=
  ∑' t : ℕ, β ^ t * ∫ ω, stageCost Q0 Q P H R0 R
    (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)
    (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)
    (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)
    (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t) ∂μ

theorem centralizedInfiniteCost_def (g : CentralizedStrategy n dx du) :
    centralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
      ∑' t : ℕ, β ^ t * ∫ ω, stageCost Q0 Q P H R0 R
        (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) g t)
        (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) g t)
        (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) g t)
        (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) g t) ∂μ := rfl

/-- Real-valued infinite-horizon $\beta$-discounted cost of a decentralized strategy `g`. -/
noncomputable def decentralizedInfiniteCost (g : DecentralizedStrategy n dx du) : ℝ :=
  centralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R
    x0_init x_init w0 w g.toCentralized

@[simp, grind =]
lemma decentralizedInfiniteCost_def (g : DecentralizedStrategy n dx du) :
    decentralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
      centralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g.toCentralized := rfl

/-- Extended-nonnegative (`ℝ≥0∞`) $\beta = 1$ ergodic average cost of a centralized strategy
`g`. -/
noncomputable def centralizedErgodicCostENNReal (g : CentralizedStrategy n dx du) : ℝ≥0∞ :=
  Filter.limsup (fun T : ℕ ↦ (ENNReal.ofReal (T : ℝ))⁻¹ *
    centralizedFiniteCostENNReal μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
      (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
      (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T g) Filter.atTop

theorem centralizedErgodicCostENNReal_def (g : CentralizedStrategy n dx du) :
    centralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
      Filter.limsup (fun T : ℕ ↦ (ENNReal.ofReal (T : ℝ))⁻¹ *
        centralizedFiniteCostENNReal μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
          (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T g) Filter.atTop := rfl

/-- Extended-nonnegative (`ℝ≥0∞`) $\beta = 1$ ergodic average cost of a decentralized strategy
`g`. -/
noncomputable def decentralizedErgodicCostENNReal (g : DecentralizedStrategy n dx du) : ℝ≥0∞ :=
  centralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
    x0_init x_init w0 w g.toCentralized

@[simp, grind =]
lemma decentralizedErgodicCostENNReal_def (g : DecentralizedStrategy n dx du) :
    decentralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
      centralizedErgodicCostENNReal μ A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g.toCentralized := rfl

/-- Real-valued $\beta = 1$ ergodic average cost of a centralized strategy `g`. -/
noncomputable def centralizedErgodicCost (g : CentralizedStrategy n dx du) : ℝ :=
  Filter.limsup (fun T : ℕ ↦ (T : ℝ)⁻¹ *
    centralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
      (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
      (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T g) Filter.atTop

theorem centralizedErgodicCost_def (g : CentralizedStrategy n dx du) :
    centralizedErgodicCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
      Filter.limsup (fun T : ℕ ↦ (T : ℝ)⁻¹ *
        centralizedFiniteCost μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
          (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T g) Filter.atTop := rfl

/-- Real-valued $\beta = 1$ ergodic average cost of a decentralized strategy `g`. -/
noncomputable def decentralizedErgodicCost (g : DecentralizedStrategy n dx du) : ℝ :=
  centralizedErgodicCost μ A0 D0 B0 A D E B Q0 Q P H R0 R
    x0_init x_init w0 w g.toCentralized

@[simp, grind =]
lemma decentralizedErgodicCost_def (g : DecentralizedStrategy n dx du) :
    decentralizedErgodicCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
      centralizedErgodicCost μ A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g.toCentralized := rfl

private noncomputable def homStageCost (g : CentralizedStrategy n dx du) (t : ℕ) (ω : Ω) : ℝ :=
  stageCost Q0 Q P H R0 R
    (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)
    (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)
    (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)
    (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)

private lemma measurable_homStageCost {g : CentralizedStrategy n dx du}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (hg : IsMeasurableCentralized g) (t : ℕ) :
    Measurable (homStageCost A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g t) := by
  have hx0 := measurable_centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) hp hg t
  have hx := measurable_centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) hp hg t
  have hu0 := measurable_centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) hp hg t
  have hu := measurable_centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) hp hg t
  change Measurable (fun ω ↦ stageCost Q0 Q P H R0 R
    (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)
    (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)
    (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t)
    (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) g t))
  simp only [stageCost_def]
  refine ((measurable_dotProduct hx0 ((measurable_mulVec Q0).comp hx0)).add
    (measurable_dotProduct hu0 ((measurable_mulVec R0).comp hu0))).add
    ((Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_).const_mul _) |>.add
    ((Finset.measurable_fun_sum Finset.univ fun i _ ↦
      Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_).const_mul _)
  · have hxi := (measurable_pi_apply i).comp hx
    have hui := (measurable_pi_apply i).comp hu
    exact ((measurable_dotProduct hxi ((measurable_mulVec Q).comp hxi)).add
      (measurable_dotProduct (hxi.sub hx0) ((measurable_mulVec P).comp (hxi.sub hx0)))).add
      (measurable_dotProduct hui ((measurable_mulVec R).comp hui))
  · have hxi := (measurable_pi_apply i).comp hx
    have hxj := (measurable_pi_apply j).comp hx
    exact measurable_dotProduct (hxi.sub hxj) ((measurable_mulVec H).comp (hxi.sub hxj))

/-- Finite discounted `ℝ≥0∞` cost forces $L^2$ actions/states at all `t : ℕ` and summability of
the discounted expected stage costs whenever `0 < β`. -/
theorem memLp_and_summable_of_centralizedInfiniteCostENNReal_ne_top {hn : 1 ≤ n} {hβ : 0 < β}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R) {g : CentralizedStrategy n dx du}
    (hg : IsMeasurableCentralized g)
    (hfin : centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g ≠ ⊤) :
    (∀ t : ℕ,
      MeasureTheory.MemLp (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
      ∀ i, MeasureTheory.MemLp (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0)
        (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω)
        (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ) ∧
    (∀ t : ℕ,
      MeasureTheory.MemLp (fun ω ↦ centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
      ∀ i, MeasureTheory.MemLp (fun ω ↦ centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0)
        (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω)
        (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ) ∧
    Summable (fun t : ℕ ↦ β ^ t * ∫ ω, stageCost Q0 Q P H R0 R
      (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g t)
      (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g t)
      (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g t)
      (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g t) ∂μ) := by
  let sc := homStageCost A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g
  have hmeas : ∀ t, AEMeasurable (fun ω ↦ ENNReal.ofReal (β ^ t * sc t ω)) μ := fun t ↦
    ((measurable_homStageCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
      hp hg t).const_mul (β ^ t)).ennreal_ofReal.aemeasurable
  rw [centralizedInfiniteCostENNReal_def] at hfin
  change (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (β ^ t * sc t ω) ∂μ) ≠ ⊤ at hfin
  rw [lintegral_tsum hmeas] at hfin
  have hterm_ne : ∀ t : ℕ, ∫⁻ ω, ENNReal.ofReal (β ^ t * sc t ω) ∂μ ≠ ⊤ := fun t ↦
    ((le_tsum (f := fun t ↦ ∫⁻ ω, ENNReal.ofReal (β ^ t * sc t ω) ∂μ) t).trans_lt
      (lt_top_iff_ne_top.mpr hfin)).ne
  have hsc_ne : ∀ t : ℕ, ∫⁻ ω, ENNReal.ofReal (sc t ω) ∂μ ≠ ⊤ := fun t ↦ by
    have hbt_pos : 0 < β ^ t := pow_pos hβ t
    have hmul : ∫⁻ ω, ENNReal.ofReal (β ^ t * sc t ω) ∂μ =
        ENNReal.ofReal (β ^ t) * ∫⁻ ω, ENNReal.ofReal (sc t ω) ∂μ := by
      simp_rw [ENNReal.ofReal_mul hbt_pos.le]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    intro htop
    have h1 := hterm_ne t
    rw [hmul, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hbt_pos).ne'] at h1
    exact h1 rfl
  have hfin_T : ∀ T : ℕ, centralizedFiniteCostENNReal μ (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
      (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) x0_init x_init w0 w T g ≠ ⊤ := fun T ↦ by
    rw [centralizedFiniteCostENNReal_def]
    change (∫⁻ ω, ∑ t ∈ Finset.range T, ENNReal.ofReal (sc t ω) ∂μ) ≠ ⊤
    rw [lintegral_finsetSum _ fun t _ ↦
      (measurable_homStageCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        hp hg t).ennreal_ofReal]
    exact ENNReal.sum_ne_top.mpr fun t _ ↦ hsc_ne t
  have hu : ∀ t : ℕ,
      MeasureTheory.MemLp (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
      ∀ i, MeasureTheory.MemLp (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0)
        (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω)
        (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ := fun t ↦
    (centralizedFiniteCostENNReal_ne_top_iff (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
      (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
      (fun _ ↦ R0) (fun _ ↦ R) hn hp (t + 1) (fun _ _ ↦ hw) hg).mp (hfin_T (t + 1)) t
      (Nat.lt_succ_self t)
  have hx : ∀ t : ℕ,
      MeasureTheory.MemLp (fun ω ↦ centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
      ∀ i, MeasureTheory.MemLp (fun ω ↦ centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0)
        (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω)
        (fun i ↦ x_init i ω) (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ := fun t ↦
    memLp_centralizedStates_of_memLp_actions (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
      (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) hp g (t + 1) (fun s _ ↦ hu s) t (Nat.le_succ t)
  refine ⟨hu, hx, ?_⟩
  have hint : ∀ t : ℕ, Integrable (sc t) μ := fun t ↦
    integrable_stageCost_of_memLp_actions (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
      (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
      (fun _ ↦ R0) (fun _ ↦ R) hp g (t + 1) (fun s _ ↦ hu s) t (Nat.lt_succ_self t)
  have hnn_sc : ∀ t ω, 0 ≤ sc t ω := fun t ω ↦ stageCost_nonneg hn hw _ _ _ _
  have hnn_int : ∀ t, 0 ≤ β ^ t * ∫ ω, sc t ω ∂μ := fun t ↦
    mul_nonneg (pow_nonneg hβ.le t) (integral_nonneg (hnn_sc t))
  have heq_lint : ∀ t, ∫⁻ ω, ENNReal.ofReal (β ^ t * sc t ω) ∂μ =
      ENNReal.ofReal (β ^ t * ∫ ω, sc t ω ∂μ) := fun t ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint t).const_mul (β ^ t))
      (ae_of_all _ fun ω ↦ mul_nonneg (pow_nonneg hβ.le t) (hnn_sc t ω)), integral_const_mul]
  simp_rw [heq_lint] at hfin
  let nn : ℕ → NNReal := fun t ↦ (β ^ t * ∫ ω, sc t ω ∂μ).toNNReal
  have heq_nn : (fun t ↦ (nn t : ℝ≥0∞)) = fun t ↦ ENNReal.ofReal (β ^ t * ∫ ω, sc t ω ∂μ) := rfl
  have hcoe : (∑' t : ℕ, (nn t : ℝ≥0∞)) ≠ ⊤ := by rw [heq_nn]; exact hfin
  exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe)).congr
    fun t ↦ Real.coe_toNNReal _ (hnn_int t)

/-- Tonelli bridge between `centralizedInfiniteCostENNReal` and `centralizedInfiniteCost` when
`0 < β` and finite. -/
theorem centralizedInfiniteCostENNReal_eq_ofReal (hn : 1 ≤ n) (hβ : 0 < β)
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R) {g : CentralizedStrategy n dx du}
    (hg : IsMeasurableCentralized g)
    (hfin : centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g ≠ ⊤) :
    centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
      ENNReal.ofReal (centralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g) := by
  obtain ⟨hu, _, hsum⟩ := memLp_and_summable_of_centralizedInfiniteCostENNReal_ne_top μ β A0 D0
    B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w (hn := hn) (hβ := hβ) hp hw hg hfin
  let sc := homStageCost A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g
  have hmeas : ∀ t, AEMeasurable (fun ω ↦ ENNReal.ofReal (β ^ t * sc t ω)) μ := fun t ↦
    ((measurable_homStageCost μ A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
      hp hg t).const_mul (β ^ t)).ennreal_ofReal.aemeasurable
  have hint : ∀ t : ℕ, Integrable (sc t) μ := fun t ↦
    integrable_stageCost_of_memLp_actions (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
      (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
      (fun _ ↦ R0) (fun _ ↦ R) hp g (t + 1) (fun s _ ↦ hu s) t (Nat.lt_succ_self t)
  have hnn_sc : ∀ t ω, 0 ≤ sc t ω := fun t ω ↦ stageCost_nonneg hn hw _ _ _ _
  have hnn_int : ∀ t, 0 ≤ β ^ t * ∫ ω, sc t ω ∂μ := fun t ↦
    mul_nonneg (pow_nonneg hβ.le t) (integral_nonneg (hnn_sc t))
  rw [centralizedInfiniteCostENNReal_def, centralizedInfiniteCost_def]
  change (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (β ^ t * sc t ω) ∂μ) =
    ENNReal.ofReal (∑' t : ℕ, β ^ t * ∫ ω, sc t ω ∂μ)
  rw [lintegral_tsum hmeas, ENNReal.ofReal_tsum_of_nonneg hnn_int hsum]
  refine tsum_congr fun t ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((hint t).const_mul (β ^ t))
    (ae_of_all _ fun ω ↦ mul_nonneg (pow_nonneg hβ.le t) (hnn_sc t ω)), integral_const_mul]

/-- Tonelli bridge between `decentralizedInfiniteCostENNReal` and `decentralizedInfiniteCost` when
`0 < β` and finite. -/
theorem decentralizedInfiniteCostENNReal_eq_ofReal (hn : 1 ≤ n) (hβ : 0 < β)
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R) {g : DecentralizedStrategy n dx du}
    (hg : IsMeasurableDecentralized g)
    (hfin : decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g ≠ ⊤) :
    decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
      ENNReal.ofReal (decentralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g) :=
  centralizedInfiniteCostENNReal_eq_ofReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init
    w0 w hn hβ hp hw hg.toCentralized hfin
end InfiniteHorizonObjectives

/-! ### 2. Algebraic Riccati equations and stationary feedback gains -/

section BarLBlocks
variable {dx du : Type*}

/-- Block $(1,1)$ projection of a $2 \times 2$ block feedback matrix `L`. -/
def barL11 (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) : Matrix du dx ℝ := L.toBlocks₁₁
/-- Block $(1,2)$ projection of a $2 \times 2$ block feedback matrix `L`. -/
def barL12 (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) : Matrix du dx ℝ := L.toBlocks₁₂
/-- Block $(2,1)$ projection of a $2 \times 2$ block feedback matrix `L`. -/
def barL21 (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) : Matrix du dx ℝ := L.toBlocks₂₁
/-- Block $(2,2)$ projection of a $2 \times 2$ block feedback matrix `L`. -/
def barL22 (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) : Matrix du dx ℝ := L.toBlocks₂₂

theorem barL11_def (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) : barL11 L = L.toBlocks₁₁ := rfl
theorem barL12_def (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) : barL12 L = L.toBlocks₁₂ := rfl
theorem barL21_def (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) : barL21 L = L.toBlocks₂₁ := rfl
theorem barL22_def (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) : barL22 L = L.toBlocks₂₂ := rfl

@[simp, grind =]
lemma barL11_apply (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) (i : du) (j : dx) :
    barL11 L i j = L (Sum.inl i) (Sum.inl j) := rfl
@[simp, grind =]
lemma barL12_apply (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) (i : du) (j : dx) :
    barL12 L i j = L (Sum.inl i) (Sum.inr j) := rfl
@[simp, grind =]
lemma barL21_apply (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) (i : du) (j : dx) :
    barL21 L i j = L (Sum.inr i) (Sum.inl j) := rfl
@[simp, grind =]
lemma barL22_apply (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) (i : du) (j : dx) :
    barL22 L i j = L (Sum.inr i) (Sum.inr j) := rfl

theorem fromBlocks_barL (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ) :
    Matrix.fromBlocks (barL11 L) (barL12 L) (barL21 L) (barL22 L) = L :=
  Matrix.fromBlocks_toBlocks L

theorem barL_mulVec_sumElim [Fintype dx] (L : Matrix (du ⊕ du) (dx ⊕ dx) ℝ)
    (x0 xbar : dx → ℝ) : L *ᵥ Sum.elim x0 xbar =
      Sum.elim (barL11 L *ᵥ x0 + barL12 L *ᵥ xbar) (barL21 L *ᵥ x0 + barL22 L *ᵥ xbar) := by
  nth_rewrite 1 [← fromBlocks_barL L]
  rw [Matrix.fromBlocks_mulVec]
  rfl
end BarLBlocks

section AlgebraicRiccatiAndGains
variable {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]

/-- Deviation-subsystem algebraic Riccati equation. -/
def IsPaperBreveARE (β : ℝ) (A : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q P H : Matrix dx dx ℝ) (R : Matrix du du ℝ) (M : Matrix dx dx ℝ) : Prop :=
  M = -(β • Aᵀ * M * B) * (Bᵀ * M * B + β⁻¹ • R)⁻¹ * (Bᵀ * M * A) +
    β • Aᵀ * M * A + (Q + P + H)

theorem isPaperBreveARE_def (β : ℝ) (A : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q P H : Matrix dx dx ℝ) (R : Matrix du du ℝ) (M : Matrix dx dx ℝ) :
    IsPaperBreveARE β A B Q P H R M =
      (M = -(β • Aᵀ * M * B) * (Bᵀ * M * B + β⁻¹ • R)⁻¹ * (Bᵀ * M * A) +
        β • Aᵀ * M * A + (Q + P + H)) := rfl

@[simp, grind =]
lemma isPaperBreveARE_iff {β : ℝ} {A : Matrix dx dx ℝ} {B : Matrix dx du ℝ}
    {Q P H : Matrix dx dx ℝ} {R : Matrix du du ℝ} {M : Matrix dx dx ℝ} :
    IsPaperBreveARE β A B Q P H R M ↔
      M = -(β • Aᵀ * M * B) * (Bᵀ * M * B + β⁻¹ • R)⁻¹ * (Bᵀ * M * A) +
        β • Aᵀ * M * A + (Q + P + H) := Iff.rfl

/-- Augmented leader/mean-field algebraic Riccati equation. -/
def IsPaperBarARE (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (M : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) : Prop :=
  let Ab := augmentedA A0 D0 E A D
  let Bb := augmentedB B0 B
  let Qb := augmentedQ Q0 Q P
  let Rb := augmentedR R0 R
  M = -(β • Abᵀ * M * Bb) * (Bbᵀ * M * Bb + β⁻¹ • Rb)⁻¹ * (Bbᵀ * M * Ab) +
    β • Abᵀ * M * Ab + Qb

theorem isPaperBarARE_def (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (M : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) :
    IsPaperBarARE β A0 D0 B0 A D E B Q0 Q P R0 R M =
      (let Ab := augmentedA A0 D0 E A D
       let Bb := augmentedB B0 B
       let Qb := augmentedQ Q0 Q P
       let Rb := augmentedR R0 R
       M = -(β • Abᵀ * M * Bb) * (Bbᵀ * M * Bb + β⁻¹ • Rb)⁻¹ * (Bbᵀ * M * Ab) +
         β • Abᵀ * M * Ab + Qb) := rfl

@[simp, grind =]
lemma isPaperBarARE_iff {β : ℝ} {A0 D0 : Matrix dx dx ℝ} {B0 : Matrix dx du ℝ}
    {A D E : Matrix dx dx ℝ} {B : Matrix dx du ℝ}
    {Q0 Q P : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    {M : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ} :
    IsPaperBarARE β A0 D0 B0 A D E B Q0 Q P R0 R M ↔
      (let Ab := augmentedA A0 D0 E A D
       let Bb := augmentedB B0 B
       let Qb := augmentedQ Q0 Q P
       let Rb := augmentedR R0 R
       M = -(β • Abᵀ * M * Bb) * (Bbᵀ * M * Bb + β⁻¹ • Rb)⁻¹ * (Bbᵀ * M * Ab) +
         β • Abᵀ * M * Ab + Qb) := Iff.rfl

private lemma riccatiStep_sqrt_smul {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₂]
    {β : ℝ} (hβ : 0 < β) (A : Matrix d₁ d₁ ℝ) (B : Matrix d₁ d₂ ℝ)
    (Q : Matrix d₁ d₁ ℝ) (R : Matrix d₂ d₂ ℝ) (M : Matrix d₁ d₁ ℝ) :
    riccatiStep (√β • A) (√β • B) Q R M =
      -(β • Aᵀ * M * B) * (Bᵀ * M * B + β⁻¹ • R)⁻¹ * (Bᵀ * M * A) +
        β • Aᵀ * M * A + Q := by
  have hsq : √β * √β = β := Real.mul_self_sqrt hβ.le
  have h1 : (√β • A)ᵀ * M * (√β • A) = β • Aᵀ * M * A := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  have h2 : (√β • A)ᵀ * M * (√β • B) = β • Aᵀ * M * B := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  have h3 : (√β • B)ᵀ * M * (√β • A) = β • (Bᵀ * M * A) := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  have h4 : lqrControlHessian (√β • B) R M = β • (Bᵀ * M * B + β⁻¹ • R) := by
    rw [lqrControlHessian_def]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, add_comm]
  rw [riccatiStep_def, h1, h2, h3, h4, inv_smul_field hβ.ne']
  have hmid : (β • Aᵀ * M * B) * (β⁻¹ • (Bᵀ * M * B + β⁻¹ • R)⁻¹) * (β • (Bᵀ * M * A)) =
      (β • Aᵀ * M * B) * (Bᵀ * M * B + β⁻¹ • R)⁻¹ * (Bᵀ * M * A) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [inv_mul_cancel₀ hβ.ne', mul_one]
  rw [hmid]
  simp only [sub_eq_add_neg, Matrix.neg_mul]
  abel

/-- Equivalence between `IsPaperBreveARE` and `Matrix.riccatiStep` at discounted matrices
`(√β • A, √β • B, Q + P + H, R)` for `0 < β`. -/
theorem isPaperBreveARE_iff_riccatiStep {β : ℝ} (hβ : 0 < β) (A : Matrix dx dx ℝ)
    (B : Matrix dx du ℝ) (Q P H : Matrix dx dx ℝ) (R : Matrix du du ℝ) (M : Matrix dx dx ℝ) :
    IsPaperBreveARE β A B Q P H R M ↔
      riccatiStep (√β • A) (√β • B) (Q + P + H) R M = M := by
  rw [isPaperBreveARE_iff, riccatiStep_sqrt_smul hβ, eq_comm]

/-- Equivalence between `IsPaperBarARE` and `Matrix.riccatiStep` at discounted augmented
matrices `(√β • augmentedA ..., √β • augmentedB ..., augmentedQ ..., augmentedR ...)` for
`0 < β`. -/
theorem isPaperBarARE_iff_riccatiStep {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ) (M : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) :
    IsPaperBarARE β A0 D0 B0 A D E B Q0 Q P R0 R M ↔
      riccatiStep (√β • augmentedA A0 D0 E A D) (√β • augmentedB B0 B)
        (augmentedQ Q0 Q P) (augmentedR R0 R) M = M := by
  rw [isPaperBarARE_iff, riccatiStep_sqrt_smul hβ, eq_comm]

/-- Stationary deviation feedback gain $\breve L$. -/
noncomputable def infBreveGain (β : ℝ) (A : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (R : Matrix du du ℝ) (M : Matrix dx dx ℝ) : Matrix du dx ℝ :=
  -(Bᵀ * M * B + β⁻¹ • R)⁻¹ * Bᵀ * M * A

theorem infBreveGain_def (β : ℝ) (A : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (R : Matrix du du ℝ) (M : Matrix dx dx ℝ) :
    infBreveGain β A B R M = -(Bᵀ * M * B + β⁻¹ • R)⁻¹ * Bᵀ * M * A := rfl

@[simp, grind =]
lemma infBreveGain_apply (β : ℝ) (A : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (R : Matrix du du ℝ) (M : Matrix dx dx ℝ) (i : du) (j : dx) :
    infBreveGain β A B R M i j = (-(Bᵀ * M * B + β⁻¹ • R)⁻¹ * Bᵀ * M * A) i j := rfl

/-- Stationary augmented leader/mean-field feedback gain $\bar L$. -/
noncomputable def infBarGain (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (R0 R : Matrix du du ℝ)
    (M : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) : Matrix (du ⊕ du) (dx ⊕ dx) ℝ :=
  let Ab := augmentedA A0 D0 E A D;
  let Bb := augmentedB B0 B;
  let Rb := augmentedR R0 R;
  -(Bbᵀ * M * Bb + β⁻¹ • Rb)⁻¹ * Bbᵀ * M * Ab

theorem infBarGain_def (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (R0 R : Matrix du du ℝ)
    (M : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) :
    infBarGain β A0 D0 B0 A D E B R0 R M =
      (let Ab := augmentedA A0 D0 E A D;
       let Bb := augmentedB B0 B;
       let Rb := augmentedR R0 R;
       -(Bbᵀ * M * Bb + β⁻¹ • Rb)⁻¹ * Bbᵀ * M * Ab) := rfl

@[simp, grind =]
lemma infBarGain_apply (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (R0 R : Matrix du du ℝ)
    (M : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) (i : du ⊕ du) (j : dx ⊕ dx) :
    infBarGain β A0 D0 B0 A D E B R0 R M i j =
      (let Ab := augmentedA A0 D0 E A D;
       let Bb := augmentedB B0 B;
       let Rb := augmentedR R0 R;
       -(Bbᵀ * M * Bb + β⁻¹ • Rb)⁻¹ * Bbᵀ * M * Ab) i j := rfl

private lemma neg_lqrGain_sqrt_smul {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₂]
    {β : ℝ} (hβ : 0 < β) (A : Matrix d₁ d₁ ℝ) (B : Matrix d₁ d₂ ℝ)
    (R : Matrix d₂ d₂ ℝ) (M : Matrix d₁ d₁ ℝ) :
    -(Bᵀ * M * B + β⁻¹ • R)⁻¹ * Bᵀ * M * A = -lqrGain (√β • A) (√β • B) R M := by
  have hsq : √β * √β = β := Real.mul_self_sqrt hβ.le
  have hS : lqrControlHessian (√β • B) R M = β • (Bᵀ * M * B + β⁻¹ • R) := by
    rw [lqrControlHessian_def]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, add_comm]
  have hBMA : (√β • B)ᵀ * M * (√β • A) = β • (Bᵀ * M * A) := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  rw [lqrGain_def, hS, inv_smul_field hβ.ne', hBMA, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_inv_cancel₀ hβ.ne', one_smul]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]

/-- Identification of `infBreveGain` with `-lqrGain (√β • A) (√β • B) R M` for `0 < β`. -/
theorem infBreveGain_eq_neg_lqrGain {β : ℝ} (hβ : 0 < β) (A : Matrix dx dx ℝ)
    (B : Matrix dx du ℝ) (R : Matrix du du ℝ) (M : Matrix dx dx ℝ) :
    infBreveGain β A B R M = -lqrGain (√β • A) (√β • B) R M :=
  neg_lqrGain_sqrt_smul hβ A B R M

/-- Identification of `infBarGain` with `-lqrGain (√β • augmentedA ...) (√β • augmentedB ...)
(augmentedR ...) M` for `0 < β`. -/
theorem infBarGain_eq_neg_lqrGain {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (R0 R : Matrix du du ℝ) (M : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ) :
    infBarGain β A0 D0 B0 A D E B R0 R M =
      -lqrGain (√β • augmentedA A0 D0 E A D) (√β • augmentedB B0 B) (augmentedR R0 R) M := by
  dsimp only [infBarGain]
  exact neg_lqrGain_sqrt_smul hβ (augmentedA A0 D0 E A D) (augmentedB B0 B) (augmentedR R0 R) M
end AlgebraicRiccatiAndGains

/-! ### 3. Infinite-horizon assumptions, DARE solutions, and optimal strategy -/

section InfiniteAssumptions
open scoped MatrixOrder
variable {dx du : Type*} [Fintype dx] [DecidableEq dx] [Fintype du]

/-- Literal infinite-horizon stabilizability and detectability assumptions using `CFC.sqrt Q` for
the deviation subsystem. -/
def IsPaperInfiniteAssumptions (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (Q0 Q P : Matrix dx dx ℝ) : Prop :=
  IsStabilizable (√β • A) (√β • B) ∧
    IsStabilizable (√β • augmentedA A0 D0 E A D) (√β • augmentedB B0 B) ∧
    IsDetectable (√β • A) (CFC.sqrt Q) ∧
    IsDetectable (√β • augmentedA A0 D0 E A D) (CFC.sqrt (augmentedQ Q0 Q P))

theorem isPaperInfiniteAssumptions_def (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (Q0 Q P : Matrix dx dx ℝ) :
    IsPaperInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P =
      (IsStabilizable (√β • A) (√β • B) ∧
        IsStabilizable (√β • augmentedA A0 D0 E A D) (√β • augmentedB B0 B) ∧
        IsDetectable (√β • A) (CFC.sqrt Q) ∧
        IsDetectable (√β • augmentedA A0 D0 E A D) (CFC.sqrt (augmentedQ Q0 Q P))) := rfl

@[simp, grind =]
lemma isPaperInfiniteAssumptions_iff {β : ℝ} {A0 D0 : Matrix dx dx ℝ} {B0 : Matrix dx du ℝ}
    {A D E : Matrix dx dx ℝ} {B : Matrix dx du ℝ} {Q0 Q P : Matrix dx dx ℝ} :
    IsPaperInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P ↔
      IsStabilizable (√β • A) (√β • B) ∧
        IsStabilizable (√β • augmentedA A0 D0 E A D) (√β • augmentedB B0 B) ∧
        IsDetectable (√β • A) (CFC.sqrt Q) ∧
        IsDetectable (√β • augmentedA A0 D0 E A D) (CFC.sqrt (augmentedQ Q0 Q P)) := Iff.rfl

/-- Repaired infinite-horizon stabilizability and detectability assumption, replacing
`CFC.sqrt Q` by `CFC.sqrt (Q + P + H)` to match the deviation stage-cost weight. -/
def IsRepairedInfiniteAssumptions (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ) : Prop :=
  IsStabilizable (√β • A) (√β • B) ∧
    IsStabilizable (√β • augmentedA A0 D0 E A D) (√β • augmentedB B0 B) ∧
    IsDetectable (√β • A) (CFC.sqrt (Q + P + H)) ∧
    IsDetectable (√β • augmentedA A0 D0 E A D) (CFC.sqrt (augmentedQ Q0 Q P))

theorem isRepairedInfiniteAssumptions_def (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ) :
    IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H =
      (IsStabilizable (√β • A) (√β • B) ∧
        IsStabilizable (√β • augmentedA A0 D0 E A D) (√β • augmentedB B0 B) ∧
        IsDetectable (√β • A) (CFC.sqrt (Q + P + H)) ∧
        IsDetectable (√β • augmentedA A0 D0 E A D) (CFC.sqrt (augmentedQ Q0 Q P))) := rfl

@[simp, grind =]
lemma isRepairedInfiniteAssumptions_iff {β : ℝ} {A0 D0 : Matrix dx dx ℝ} {B0 : Matrix dx du ℝ}
    {A D E : Matrix dx dx ℝ} {B : Matrix dx du ℝ} {Q0 Q P H : Matrix dx dx ℝ} :
    IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H ↔
      IsStabilizable (√β • A) (√β • B) ∧
        IsStabilizable (√β • augmentedA A0 D0 E A D) (√β • augmentedB B0 B) ∧
        IsDetectable (√β • A) (CFC.sqrt (Q + P + H)) ∧
        IsDetectable (√β • augmentedA A0 D0 E A D) (CFC.sqrt (augmentedQ Q0 Q P)) := Iff.rfl
end InfiniteAssumptions

section InfiniteRiccatiSolutions
variable {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]

/-- Unique stabilizing PSD solution $\breve M$ of the deviation ARE via zero-initialized Riccati
value iteration. -/
noncomputable def infBreveM (β : ℝ) (A : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q P H : Matrix dx dx ℝ) (R : Matrix du du ℝ) : Matrix dx dx ℝ :=
  loewnerLim (riccatiIter (√β • A) (√β • B) (Q + P + H) R 0)

theorem infBreveM_def (β : ℝ) (A : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q P H : Matrix dx dx ℝ) (R : Matrix du du ℝ) :
    infBreveM β A B Q P H R = loewnerLim (riccatiIter (√β • A) (√β • B) (Q + P + H) R 0) := rfl

/-- Unique stabilizing PSD solution $\bar M$ of the augmented ARE via zero-initialized Riccati
value iteration. -/
noncomputable def infBarM (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ) : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ :=
  loewnerLim (riccatiIter (√β • augmentedA A0 D0 E A D) (√β • augmentedB B0 B)
    (augmentedQ Q0 Q P) (augmentedR R0 R) 0)

theorem infBarM_def (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ) :
    infBarM β A0 D0 B0 A D E B Q0 Q P R0 R = loewnerLim (riccatiIter
      (√β • augmentedA A0 D0 E A D) (√β • augmentedB B0 B)
      (augmentedQ Q0 Q P) (augmentedR R0 R) 0) := rfl

open scoped MatrixOrder in
private lemma cfcSqrt_mul_self_of_posSemidef {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] {A : Matrix d₁ d₁ ℝ} {B : Matrix d₁ d₂ ℝ} {Q : Matrix d₁ d₁ ℝ}
    (_hStab : IsStabilizable A B) (hQ : Q.PosSemidef) :
    (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
  have hsymm : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.eq
  calc (CFC.sqrt Q)ᵀ * CFC.sqrt Q = CFC.sqrt Q * (CFC.sqrt Q)ᵀ := by rw [hsymm]
    _ = Q := hQ.sqrt_mul_transpose_sqrt

/-- `infBreveM` satisfies `Matrix.IsStabilizingDARE` for the discounted deviation system. -/
theorem isStabilizingDARE_infBreveM [DecidableEq dx] {β : ℝ} {A0 D0 : Matrix dx dx ℝ}
    {B0 : Matrix dx du ℝ} {A D E : Matrix dx dx ℝ} {B : Matrix dx du ℝ}
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H) :
    IsStabilizingDARE (√β • A) (√β • B) (Q + P + H) R (infBreveM β A B Q P H R) := by
  have hst := (isRepairedInfiniteAssumptions_iff.mp hinf).1
  rw [infBreveM_def, ← cfcSqrt_mul_self_of_posSemidef hst hw.2.2.2.2.2.2.1]
  exact isStabilizingDARE_loewnerLim_riccatiIter hw.2.2.2.2.2.2.2.2.2 hst
    (isRepairedInfiniteAssumptions_iff.mp hinf).2.2.1

/-- `infBarM` satisfies `Matrix.IsStabilizingDARE` for the discounted augmented system. -/
theorem isStabilizingDARE_infBarM [DecidableEq dx] {β : ℝ} {A0 D0 : Matrix dx dx ℝ}
    {B0 : Matrix dx du ℝ} {A D E : Matrix dx dx ℝ} {B : Matrix dx du ℝ}
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H) :
    IsStabilizingDARE (√β • augmentedA A0 D0 E A D) (√β • augmentedB B0 B)
      (augmentedQ Q0 Q P) (augmentedR R0 R) (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R) := by
  have hst := (isRepairedInfiniteAssumptions_iff.mp hinf).2.1
  rw [infBarM_def, ← cfcSqrt_mul_self_of_posSemidef hst hw.2.2.2.2.2.2.2.1]
  exact isStabilizingDARE_loewnerLim_riccatiIter hw.posDef_augmentedR hst
    (isRepairedInfiniteAssumptions_iff.mp hinf).2.2.2

/-- Existence and uniqueness of a stabilizing PSD solution to `IsPaperBreveARE`. -/
theorem existsUnique_stabilizing_paperBreveARE [DecidableEq dx] {β : ℝ} (hβ : 0 < β)
    {A0 D0 : Matrix dx dx ℝ} {B0 : Matrix dx du ℝ} {A D E : Matrix dx dx ℝ}
    {B : Matrix dx du ℝ} {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H) :
    ∃! M : Matrix dx dx ℝ, M.PosSemidef ∧ IsPaperBreveARE β A B Q P H R M ∧
      (√β • (A + B * infBreveGain β A B R M)).IsSchurStable := by
  have hst := (isRepairedInfiniteAssumptions_iff.mp hinf).1
  have hfac := cfcSqrt_mul_self_of_posSemidef hst hw.2.2.2.2.2.2.1
  have heq : ∀ M : Matrix dx dx ℝ,
      (M.PosSemidef ∧ IsPaperBreveARE β A B Q P H R M ∧
        (√β • (A + B * infBreveGain β A B R M)).IsSchurStable) ↔
      open scoped MatrixOrder in IsStabilizingDARE (√β • A) (√β • B)
        ((CFC.sqrt (Q + P + H))ᵀ * CFC.sqrt (Q + P + H)) R M := fun M ↦ by
    rw [hfac, isStabilizingDARE_iff, isPaperBreveARE_iff_riccatiStep hβ,
      infBreveGain_eq_neg_lqrGain hβ, Matrix.mul_neg, smul_add, smul_neg, Matrix.smul_mul,
      ← sub_eq_add_neg]
  simp_rw [heq]
  exact existsUnique_isStabilizingDARE hw.2.2.2.2.2.2.2.2.2 hst
    (isRepairedInfiniteAssumptions_iff.mp hinf).2.2.1

/-- Existence and uniqueness of a stabilizing PSD solution to `IsPaperBarARE`. -/
theorem existsUnique_stabilizing_paperBarARE [DecidableEq dx] {β : ℝ} (hβ : 0 < β)
    {A0 D0 : Matrix dx dx ℝ} {B0 : Matrix dx du ℝ} {A D E : Matrix dx dx ℝ}
    {B : Matrix dx du ℝ} {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H) :
    ∃! M : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ, M.PosSemidef ∧
      IsPaperBarARE β A0 D0 B0 A D E B Q0 Q P R0 R M ∧
      (√β • (augmentedA A0 D0 E A D + augmentedB B0 B *
        infBarGain β A0 D0 B0 A D E B R0 R M)).IsSchurStable := by
  have hst := (isRepairedInfiniteAssumptions_iff.mp hinf).2.1
  have hfac := cfcSqrt_mul_self_of_posSemidef hst hw.2.2.2.2.2.2.2.1
  have heq : ∀ M : Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ,
      (M.PosSemidef ∧ IsPaperBarARE β A0 D0 B0 A D E B Q0 Q P R0 R M ∧
        (√β • (augmentedA A0 D0 E A D + augmentedB B0 B *
          infBarGain β A0 D0 B0 A D E B R0 R M)).IsSchurStable) ↔
      open scoped MatrixOrder in IsStabilizingDARE
        (√β • augmentedA A0 D0 E A D) (√β • augmentedB B0 B)
        ((CFC.sqrt (augmentedQ Q0 Q P))ᵀ * CFC.sqrt (augmentedQ Q0 Q P)) (augmentedR R0 R) M :=
    fun M ↦ by
      rw [hfac, isStabilizingDARE_iff, isPaperBarARE_iff_riccatiStep hβ,
        infBarGain_eq_neg_lqrGain hβ, Matrix.mul_neg, smul_add, smul_neg, Matrix.smul_mul,
        ← sub_eq_add_neg]
  simp_rw [heq]
  exact existsUnique_isStabilizingDARE hw.posDef_augmentedR hst
    (isRepairedInfiniteAssumptions_iff.mp hinf).2.2.2

theorem isSchurStable_closedLoop_infBreveGain [DecidableEq dx] {β : ℝ} (hβ : 0 < β)
    {A0 D0 : Matrix dx dx ℝ} {B0 : Matrix dx du ℝ} {A D E : Matrix dx dx ℝ}
    {B : Matrix dx du ℝ} {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H) :
    (√β • (A + B * infBreveGain β A B R (infBreveM β A B Q P H R))).IsSchurStable := by
  have hstab := (isStabilizingDARE_iff.mp (isStabilizingDARE_infBreveM hw hinf)).2.2
  rw [infBreveGain_eq_neg_lqrGain hβ, Matrix.mul_neg, smul_add, smul_neg]
  simpa only [Matrix.smul_mul, sub_eq_add_neg] using hstab

theorem isSchurStable_closedLoop_infBarGain [DecidableEq dx] {β : ℝ} (hβ : 0 < β)
    {A0 D0 : Matrix dx dx ℝ} {B0 : Matrix dx du ℝ} {A D E : Matrix dx dx ℝ}
    {B : Matrix dx du ℝ} {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H) :
    (√β • (augmentedA A0 D0 E A D + augmentedB B0 B *
      infBarGain β A0 D0 B0 A D E B R0 R
        (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R))).IsSchurStable := by
  have hstab := (isStabilizingDARE_iff.mp (isStabilizingDARE_infBarM hw hinf)).2.2
  rw [infBarGain_eq_neg_lqrGain hβ, Matrix.mul_neg, smul_add, smul_neg]
  simpa only [Matrix.smul_mul, sub_eq_add_neg] using hstab

/-- Optimal stationary decentralized strategy for the infinite-horizon leader-follower LQR
problem. -/
noncomputable def infOptimalStrategy {n : ℕ} (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ) : DecentralizedStrategy n dx du :=
  let breveL := infBreveGain β A B R (infBreveM β A B Q P H R)
  let barL := infBarGain β A0 D0 B0 A D E B R0 R (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R)
  stationaryStrategy
    (fun x0 xbar ↦ barL11 barL *ᵥ x0 + barL12 barL *ᵥ xbar)
    (fun _ xi xbar x0 ↦ breveL *ᵥ xi + barL21 barL *ᵥ x0 + (barL22 barL - breveL) *ᵥ xbar)

theorem infOptimalStrategy_def {n : ℕ} (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ) :
    infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R =
      (let breveL := infBreveGain β A B R (infBreveM β A B Q P H R)
       let barL := infBarGain β A0 D0 B0 A D E B R0 R (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R)
       stationaryStrategy
         (fun x0 xbar ↦ barL11 barL *ᵥ x0 + barL12 barL *ᵥ xbar)
         (fun _ xi xbar x0 ↦
           breveL *ᵥ xi + barL21 barL *ᵥ x0 + (barL22 barL - breveL) *ᵥ xbar)) :=
  rfl

theorem isMeasurableDecentralized_infOptimalStrategy {n : ℕ} (β : ℝ) (A0 D0 : Matrix dx dx ℝ)
    (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ) :
    IsMeasurableDecentralized (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) := by
  rw [isMeasurableDecentralized_iff, infOptimalStrategy_def]
  refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_⟩
  · exact ((measurable_mulVec _).comp measurable_fst).add
      ((measurable_mulVec _).comp measurable_snd)
  · exact (((measurable_mulVec _).comp measurable_fst).add
      ((measurable_mulVec _).comp (measurable_snd.comp measurable_snd))).add
      ((measurable_mulVec _).comp (measurable_fst.comp measurable_snd))

theorem infOptimalStrategy_sumElim_meanField_eq {n : ℕ} (hn : 1 ≤ n) (β : ℝ)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (t : ℕ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ) :
    let g := infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R
    let barL := infBarGain β A0 D0 B0 A D E B R0 R (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R)
    Sum.elim (g.toCentralized.leader t x0 x)
        (meanField (fun i ↦ g.toCentralized.follower t i x0 x)) =
      barL *ᵥ Sum.elim x0 (meanField x) := by
  intro g barL
  have hmf : meanField (fun i ↦ g.toCentralized.follower t i x0 x) =
      barL21 barL *ᵥ x0 + barL22 barL *ᵥ meanField x := by
    let breveL := infBreveGain β A B R (infBreveM β A B Q P H R)
    let c := barL21 barL *ᵥ x0 + (barL22 barL - breveL) *ᵥ meanField x
    have hf : (fun i ↦ g.toCentralized.follower t i x0 x) =
        (fun i ↦ breveL *ᵥ x i) + (fun _ ↦ c) := by
      ext i k
      simp [g, infOptimalStrategy_def, breveL, barL, c, add_assoc]
    rw [hf, meanField_add, meanField_const hn c, meanField_mulVec]
    dsimp only [c]
    rw [sub_mulVec]
    ext k; simp; ring
  rw [barL_mulVec_sumElim, hmf]
  rfl

theorem infOptimalStrategy_devField_eq {n : ℕ} (hn : 1 ≤ n) (β : ℝ)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (t : ℕ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (i : Fin n) :
    let g := infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R
    let breveL := infBreveGain β A B R (infBreveM β A B Q P H R)
    devField (fun j ↦ g.toCentralized.follower t j x0 x) i = breveL *ᵥ devField x i := by
  intro g breveL
  let barL := infBarGain β A0 D0 B0 A D E B R0 R (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R)
  let c := barL21 barL *ᵥ x0 + (barL22 barL - breveL) *ᵥ meanField x
  have hf : (fun j ↦ g.toCentralized.follower t j x0 x) =
      (fun j ↦ breveL *ᵥ x j) + (fun _ ↦ c) := by
    ext j k
    simp [g, infOptimalStrategy_def, breveL, barL, c, add_assoc]
  rw [hf, devField_def, meanField_add, meanField_const hn c, meanField_mulVec]
  change breveL *ᵥ x i + c - (breveL *ᵥ meanField x + c) = breveL *ᵥ devField x i
  rw [add_sub_add_right_eq_sub, ← mulVec_sub, ← devField_def]
end InfiniteRiccatiSolutions

/-! ### 4. Trajectory second-moment stability and Theorem 2A (discounted optimal control) -/

section TrajectoryStabilityHelpers
private lemma sum_range_geom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, γ ^ j ≤ (1 - γ)⁻¹ := by
  rw [geom_sum_eq hγ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  simpa only [one_div] using
    div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 m)) (sub_pos.mpr hγ1).le

private lemma sum_range_sum_range_geom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (N : ℕ) :
    ∑ T ∈ Finset.range N, ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * a k ≤
      (1 - γ)⁻¹ * ∑ k ∈ Finset.range N, a k := by
  have hinner : ∀ T ∈ Finset.range N,
      ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * a k =
        ∑ k ∈ Finset.range N, (if k < T then γ ^ (T - 1 - k) * a k else 0) := fun T hT ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hk ↦ ⟨hk.trans (Finset.mem_range.mp hT), hk⟩, fun hk ↦ hk.2⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul]
  have hfilt : (Finset.range N).filter (fun T ↦ k < T) = Finset.Ico (k + 1) N := by
    ext T; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilt, Finset.sum_Ico_eq_sum_range]
  have hpow : ∑ j ∈ Finset.range (N - (k + 1)), γ ^ (k + 1 + j - 1 - k) =
      ∑ j ∈ Finset.range (N - (k + 1)), γ ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (sum_range_geom_le hγ0 hγ1 _) (ha k)

private lemma integral_mulVec_zero {Ω d₁ d₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] [Fintype d₂] (A : Matrix d₁ d₂ ℝ) {w : Ω → d₂ → ℝ}
    (hw_lp : MeasureTheory.MemLp w 2 μ) (hw_mean : ∀ j, ∫ ω, w ω j ∂μ = 0) (i : d₁) :
    ∫ ω, (A *ᵥ w ω) i ∂μ = 0 := by
  have hint : ∀ j, Integrable (fun ω ↦ A i j * w ω j) μ := fun j ↦
    ((memLp_pi_iff.mp hw_lp j).integrable one_le_two).const_mul (A i j)
  have hrow : (fun ω ↦ (A *ᵥ w ω) i) = fun ω ↦ ∑ j : d₂, A i j * w ω j := by
    ext ω; simp [mulVec, dotProduct]
  rw [hrow, integral_finsetSum Finset.univ fun j _ ↦ hint j]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hw_mean j, mul_zero]

private lemma toLp_sum {ι d : Type*} (s : Finset ι) (f : ι → d → ℝ) :
    (WithLp.toLp 2 (∑ k ∈ s, f k) : EuclideanSpace ℝ d) = ∑ k ∈ s, WithLp.toLp 2 (f k) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (WithLp.toLp 2 (f a) + ·) ih

private lemma norm_toLp_sq {d : Type*} [Fintype d] (v : d → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖ ^ 2 = v ⬝ᵥ v := by
  simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)

private lemma norm_toLp_eq_sqrt {d : Type*} [Fintype d] (v : d → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖ = √(v ⬝ᵥ v) := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 v)), norm_toLp_sq]

private lemma memLp_finsetSum_apply {Ω ι d : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype d] (s : Finset ι) {f : ι → Ω → d → ℝ}
    (hf : ∀ k ∈ s, MeasureTheory.MemLp (f k) 2 μ) :
    MeasureTheory.MemLp (fun ω ↦ ∑ k ∈ s, f k ω) 2 μ := by
  have heq : (fun ω ↦ ∑ k ∈ s, f k ω) = ∑ k ∈ s, f k := by
    ext ω j; simp only [Finset.sum_apply]
  rw [heq]; exact memLp_finsetSum' s hf

private lemma integral_noise_sum_orthog {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} {dx dx' : Type*}
    [Fintype dx] [Fintype dx'] [DecidableEq dx']
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (A_L : Matrix dx' dx' ℝ)
    (φ : ℕ → ((dx → ℝ) × (Fin n → dx → ℝ)) → dx' → ℝ) (hφ : ∀ k, Measurable (φ k))
    (w_sys : ℕ → Ω → dx' → ℝ)
    (hw_eq : ∀ k ω, w_sys k ω = φ k (primitiveSlice x0_init x_init w0 w (some k) ω))
    (hw_lp : ∀ k, MeasureTheory.MemLp (w_sys k) 2 μ)
    (hw_mean : ∀ k i, ∫ ω, w_sys k ω i ∂μ = 0) (T : ℕ) : ∀ m : ℕ,
    ∫ ω, (∑ k ∈ Finset.range m, (A_L ^ (T - 1 - k)) *ᵥ w_sys k ω) ⬝ᵥ
        (∑ k ∈ Finset.range m, (A_L ^ (T - 1 - k)) *ᵥ w_sys k ω) ∂μ =
      ∑ k ∈ Finset.range m,
        ∫ ω, ((A_L ^ (T - 1 - k)) *ᵥ w_sys k ω) ⬝ᵥ ((A_L ^ (T - 1 - k)) *ᵥ w_sys k ω) ∂μ := by
  have hm_prim : ∀ u : Option ℕ, Measurable (primitiveSlice x0_init x_init w0 w u) := fun u ↦ by
    cases u with
    | none => exact hp.1.prodMk (measurable_pi_iff.mpr fun i ↦ hp.2.1 i)
    | some t => exact (hp.2.2.1 t).prodMk (measurable_pi_iff.mpr fun i ↦ hp.2.2.2.1 t i)
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    let S : Ω → dx' → ℝ := fun ω ↦ ∑ k ∈ Finset.range m, (A_L ^ (T - 1 - k)) *ᵥ w_sys k ω
    let W : Ω → dx' → ℝ := fun ω ↦ (A_L ^ (T - 1 - m)) *ᵥ w_sys m ω
    let s : Finset (Option ℕ) := (Finset.range m).image some
    have hdisj : Disjoint s {some m} := Finset.disjoint_singleton_right.mpr (by simp [s])
    have hind := hp.2.2.2.2.1.indepFun_finset s {some m} hdisj hm_prim
    let ψL (p : s → (dx → ℝ) × (Fin n → dx → ℝ)) : dx' → ℝ :=
      ∑ k ∈ (Finset.range m).attach,
        (A_L ^ (T - 1 - k.1)) *ᵥ φ k.1 (p ⟨some k.1, Finset.mem_image_of_mem _ k.2⟩)
    have hψL : Measurable ψL := Finset.measurable_fun_sum _ fun k _ ↦
      (measurable_mulVec _).comp ((hφ k.1).comp (measurable_pi_apply _))
    let ψR (p : ({some m} : Finset (Option ℕ)) → (dx → ℝ) × (Fin n → dx → ℝ)) : dx' → ℝ :=
      (A_L ^ (T - 1 - m)) *ᵥ φ m (p ⟨some m, Finset.mem_singleton_self _⟩)
    have hψR : Measurable ψR := (measurable_mulVec _).comp ((hφ m).comp (measurable_pi_apply _))
    have hSW : ProbabilityTheory.IndepFun S W μ := by
      have hSL : S = ψL ∘ (fun ω (a : s) ↦ primitiveSlice x0_init x_init w0 w a.1 ω) := by
        ext1 ω; dsimp only [S, ψL, Function.comp_def]
        simp_rw [hw_eq]; exact (Finset.sum_attach (Finset.range m) _).symm
      have hSR : W = ψR ∘ (fun ω (a : ({some m} : Finset (Option ℕ))) ↦
          primitiveSlice x0_init x_init w0 w a.1 ω) := by
        ext1 ω; dsimp only [W, ψR, Function.comp_def]; rw [hw_eq]
      rw [hSL, hSR]; exact hind.comp hψL hψR
    have hadd := integral_add_dotProduct_mulVec_of_indepFun
      (isSymm_one : (1 : Matrix dx' dx' ℝ).IsSymm) hSW
      (memLp_finsetSum_apply _ fun k _ ↦ memLp_matrix_mulVec _ (hw_lp k))
      (memLp_matrix_mulVec _ (hw_lp m)) (fun i ↦ integral_mulVec_zero _ (hw_lp m) (hw_mean m) i)
    simp only [one_mulVec] at hadd
    have hstep_sum : ∀ ω, ∑ k ∈ Finset.range (m + 1), (A_L ^ (T - 1 - k)) *ᵥ w_sys k ω =
        S ω + W ω := fun ω ↦ Finset.sum_range_succ _ m
    calc ∫ ω, (∑ k ∈ Finset.range (m + 1), (A_L ^ (T - 1 - k)) *ᵥ w_sys k ω) ⬝ᵥ
          (∑ k ∈ Finset.range (m + 1), (A_L ^ (T - 1 - k)) *ᵥ w_sys k ω) ∂μ
        = ∫ ω, (S ω + W ω) ⬝ᵥ (S ω + W ω) ∂μ := by simp_rw [hstep_sum]
      _ = ∑ k ∈ Finset.range (m + 1),
            ∫ ω, ((A_L ^ (T - 1 - k)) *ᵥ w_sys k ω) ⬝ᵥ ((A_L ^ (T - 1 - k)) *ᵥ w_sys k ω) ∂μ := by
          rw [hadd, ih, Finset.sum_range_succ]

private lemma sum_shift_mulVec {dx' : Type*} [Fintype dx'] [DecidableEq dx']
    (A_L : Matrix dx' dx' ℝ) (f : ℕ → dx' → ℝ) (T : ℕ) :
    A_L *ᵥ (∑ k ∈ Finset.range T, (A_L ^ (T - 1 - k)) *ᵥ f k) + f T =
      ∑ k ∈ Finset.range (T + 1), (A_L ^ (T + 1 - 1 - k)) *ᵥ f k := by
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mulVec]
  congr 1
  rw [show A_L *ᵥ ∑ k ∈ Finset.range T, (A_L ^ (T - 1 - k)) *ᵥ f k =
      ∑ k ∈ Finset.range T, A_L *ᵥ ((A_L ^ (T - 1 - k)) *ᵥ f k) from map_sum A_L.mulVecLin _ _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkT : k < T := Finset.mem_range.mp hk
  rw [mulVec_mulVec, ← pow_succ', show T - 1 - k + 1 = T - k by omega]

/-- Pointwise and cumulative second-moment bounds for a Schur-stable linear trajectory driven by
deterministic drift `d` and zero-mean independent primitive-slice noise `w_sys`. -/
theorem schur_trajectory_second_moment_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} {dx dx' : Type*}
    [Fintype dx] [Fintype dx'] [DecidableEq dx']
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    {A_L : Matrix dx' dx' ℝ} (hAL : A_L.IsSchurStable) (z d w_sys : ℕ → Ω → dx' → ℝ)
    (φ : ℕ → ((dx → ℝ) × (Fin n → dx → ℝ)) → dx' → ℝ) (hφ : ∀ k, Measurable (φ k))
    (hw_eq : ∀ k ω, w_sys k ω = φ k (primitiveSlice x0_init x_init w0 w (some k) ω))
    (hz_lp : ∀ t, MeasureTheory.MemLp (z t) 2 μ) (hd_lp : ∀ t, MeasureTheory.MemLp (d t) 2 μ)
    (hw_lp : ∀ k, MeasureTheory.MemLp (w_sys k) 2 μ)
    (hw_mean : ∀ k i, ∫ ω, w_sys k ω i ∂μ = 0)
    (hstep : ∀ t ω, z (t + 1) ω = A_L *ᵥ z t ω + d t ω + w_sys t ω) :
    ∃ M > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ T : ℕ, ∫ ω, z T ω ⬝ᵥ z T ω ∂μ ≤
        4 * M ^ 2 * γ ^ T * ∫ ω, z 0 ω ⬝ᵥ z 0 ω ∂μ +
        4 * M ^ 2 * (1 - γ)⁻¹ * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * ∫ ω, d k ω ⬝ᵥ d k ω ∂μ +
        2 * M ^ 2 * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * ∫ ω, w_sys k ω ⬝ᵥ w_sys k ω ∂μ) ∧
      (∀ N : ℕ, ∑ T ∈ Finset.range N, ∫ ω, z T ω ⬝ᵥ z T ω ∂μ ≤
        4 * M ^ 2 * (1 - γ)⁻¹ * ∫ ω, z 0 ω ⬝ᵥ z 0 ω ∂μ +
        4 * M ^ 2 * (1 - γ)⁻¹ ^ 2 * ∑ k ∈ Finset.range N, ∫ ω, d k ω ⬝ᵥ d k ω ∂μ +
        2 * M ^ 2 * (1 - γ)⁻¹ * ∑ k ∈ Finset.range N, ∫ ω, w_sys k ω ⬝ᵥ w_sys k ω ∂μ) := by
  obtain ⟨M, hM, γ, ⟨hγ0, hγ1⟩, hbound⟩ := isSchurStable_iff_exists_mulVec_sqrt_bound.mp hAL
  have hsq_bound : ∀ k (x : dx' → ℝ), (A_L ^ k *ᵥ x) ⬝ᵥ (A_L ^ k *ᵥ x) ≤
      M ^ 2 * γ ^ k * (x ⬝ᵥ x) := fun k x ↦ by
    have hnn1 : 0 ≤ (A_L ^ k *ᵥ x) ⬝ᵥ (A_L ^ k *ᵥ x) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hnn2 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hbound k x) 2
    rw [Real.sq_sqrt hnn1, mul_pow, mul_pow, Real.sq_sqrt hnn2] at h1
    have hpow_le : (γ ^ k) ^ 2 ≤ γ ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg γ) (by nlinarith) k
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg M)) hnn2)
  let zd (T : ℕ) (ω : Ω) : dx' → ℝ :=
    (A_L ^ T) *ᵥ z 0 ω + ∑ k ∈ Finset.range T, (A_L ^ (T - 1 - k)) *ᵥ d k ω
  let zw (T : ℕ) (ω : Ω) : dx' → ℝ :=
    ∑ k ∈ Finset.range T, (A_L ^ (T - 1 - k)) *ᵥ w_sys k ω
  have hsplit : ∀ T ω, z T ω = zd T ω + zw T ω := fun T ω ↦ by
    induction T with
    | zero => simp [zd, zw]
    | succ T ih =>
      rw [hstep T ω, ih, mulVec_add]
      have h1 : A_L *ᵥ zd T ω + d T ω = zd (T + 1) ω := by
        dsimp only [zd]
        rw [mulVec_add, mulVec_mulVec, ← pow_succ', add_assoc, sum_shift_mulVec]
      have h2 : A_L *ᵥ zw T ω + w_sys T ω = zw (T + 1) ω := sum_shift_mulVec A_L _ T
      rw [← h1, ← h2]; abel
  have hzd_lp : ∀ T, MeasureTheory.MemLp (zd T) 2 μ := fun T ↦
    (memLp_matrix_mulVec _ (hz_lp 0)).add
      (memLp_finsetSum_apply _ fun k _ ↦ memLp_matrix_mulVec _ (hd_lp k))
  have hzw_lp : ∀ T, MeasureTheory.MemLp (zw T) 2 μ := fun T ↦
    memLp_finsetSum_apply _ fun k _ ↦ memLp_matrix_mulVec _ (hw_lp k)
  have hint_sq : ∀ {f : Ω → dx' → ℝ}, MeasureTheory.MemLp f 2 μ →
      Integrable (fun ω ↦ f ω ⬝ᵥ f ω) μ := fun hf ↦ by
    simpa only [one_mulVec] using integrable_dotProduct_mulVec_of_memLp (1 : Matrix dx' dx' ℝ) hf hf
  have hpt : ∀ T : ℕ, ∫ ω, z T ω ⬝ᵥ z T ω ∂μ ≤
      4 * M ^ 2 * γ ^ T * ∫ ω, z 0 ω ⬝ᵥ z 0 ω ∂μ +
      4 * M ^ 2 * (1 - γ)⁻¹ * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * ∫ ω, d k ω ⬝ᵥ d k ω ∂μ +
      2 * M ^ 2 * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * ∫ ω, w_sys k ω ⬝ᵥ w_sys k ω ∂μ := by
    intro T
    have hpoint : ∀ ω, zd T ω ⬝ᵥ zd T ω ≤
        2 * M ^ 2 * γ ^ T * (z 0 ω ⬝ᵥ z 0 ω) +
          2 * M ^ 2 * (1 - γ)⁻¹ * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * (d k ω ⬝ᵥ d k ω) := by
      intro ω
      have htri : √(zd T ω ⬝ᵥ zd T ω) ≤
          M * γ ^ T * √(z 0 ω ⬝ᵥ z 0 ω) +
            M * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * √(d k ω ⬝ᵥ d k ω) := by
        have h1 : ‖(WithLp.toLp 2 (zd T ω) : EuclideanSpace ℝ dx')‖ ≤
            ‖(WithLp.toLp 2 ((A_L ^ T) *ᵥ z 0 ω) : EuclideanSpace ℝ dx')‖ +
              ∑ k ∈ Finset.range T,
                ‖(WithLp.toLp 2 ((A_L ^ (T - 1 - k)) *ᵥ d k ω) : EuclideanSpace ℝ dx')‖ := by
          have heq_sum : (WithLp.toLp 2 (zd T ω) : EuclideanSpace ℝ dx') =
              WithLp.toLp 2 ((A_L ^ T) *ᵥ z 0 ω) +
                ∑ k ∈ Finset.range T, WithLp.toLp 2 ((A_L ^ (T - 1 - k)) *ᵥ d k ω) := by
            dsimp only [zd]; rw [← toLp_sum]; rfl
          rw [heq_sum]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        simp_rw [norm_toLp_eq_sqrt] at h1
        refine h1.trans (add_le_add (hbound T (z 0 ω)) ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦ by simpa only [mul_assoc] using hbound (T - 1 - k) (d k ω)
      have hsq_tri : zd T ω ⬝ᵥ zd T ω ≤ (M * γ ^ T * √(z 0 ω ⬝ᵥ z 0 ω) +
          M * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * √(d k ω ⬝ᵥ d k ω)) ^ 2 := by
        have hnn : 0 ≤ zd T ω ⬝ᵥ zd T ω := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        rw [← Real.sq_sqrt hnn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
      have hcs : (∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * √(d k ω ⬝ᵥ d k ω)) ^ 2 ≤
          (1 - γ)⁻¹ * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * (d k ω ⬝ᵥ d k ω) := by
        have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
          (fun k ↦ √(γ ^ (T - 1 - k))) (fun k ↦ √(γ ^ (T - 1 - k)) * √(d k ω ⬝ᵥ d k ω))
        have hfg : ∑ k ∈ Finset.range T, √(γ ^ (T - 1 - k)) *
            (√(γ ^ (T - 1 - k)) * √(d k ω ⬝ᵥ d k ω)) =
            ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * √(d k ω ⬝ᵥ d k ω) :=
          Finset.sum_congr rfl fun k _ ↦
            by rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hγ0.le _)]
        have hf2 : ∑ k ∈ Finset.range T, √(γ ^ (T - 1 - k)) ^ 2 = ∑ j ∈ Finset.range T, γ ^ j := by
          rw [← Finset.sum_range_reflect (fun k ↦ γ ^ k) T]
          exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (pow_nonneg hγ0.le _)
        have hg2 : ∑ k ∈ Finset.range T, (√(γ ^ (T - 1 - k)) * √(d k ω ⬝ᵥ d k ω)) ^ 2 =
            ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * (d k ω ⬝ᵥ d k ω) :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hnn_d : 0 ≤ d k ω ⬝ᵥ d k ω := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
            rw [mul_pow, Real.sq_sqrt (pow_nonneg hγ0.le _), Real.sq_sqrt hnn_d]
        rw [hfg, hf2, hg2] at hcs0
        exact hcs0.trans (mul_le_mul_of_nonneg_right (sum_range_geom_le hγ0.le hγ1 T)
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hγ0.le _)
            (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)))
      have hpow_le : (γ ^ T) ^ 2 ≤ γ ^ T := by
        rw [← pow_mul, mul_comm T 2, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg γ) (by nlinarith) T
      have hnn_z0 : 0 ≤ z 0 ω ⬝ᵥ z 0 ω := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have h2ab : (M * γ ^ T * √(z 0 ω ⬝ᵥ z 0 ω) +
          M * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * √(d k ω ⬝ᵥ d k ω)) ^ 2 ≤
          2 * (M * γ ^ T * √(z 0 ω ⬝ᵥ z 0 ω)) ^ 2 +
            2 * (M * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * √(d k ω ⬝ᵥ d k ω)) ^ 2 := by
        nlinarith [sq_nonneg (M * γ ^ T * √(z 0 ω ⬝ᵥ z 0 ω) -
          M * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * √(d k ω ⬝ᵥ d k ω))]
      calc zd T ω ⬝ᵥ zd T ω ≤ _ := hsq_tri.trans h2ab
        _ = 2 * M ^ 2 * (γ ^ T) ^ 2 * (z 0 ω ⬝ᵥ z 0 ω) +
              2 * M ^ 2 * (∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * √(d k ω ⬝ᵥ d k ω)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hnn_z0, mul_pow]; ring
        _ ≤ 2 * M ^ 2 * γ ^ T * (z 0 ω ⬝ᵥ z 0 ω) + 2 * M ^ 2 * ((1 - γ)⁻¹ *
              ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * (d k ω ⬝ᵥ d k ω)) := by
            exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le
              (by positivity)) hnn_z0) (mul_le_mul_of_nonneg_left hcs (by positivity))
        _ = _ := by ring
    have hzd_int : ∫ ω, zd T ω ⬝ᵥ zd T ω ∂μ ≤ 2 * M ^ 2 * γ ^ T * ∫ ω, z 0 ω ⬝ᵥ z 0 ω ∂μ +
        2 * M ^ 2 * (1 - γ)⁻¹ * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * ∫ ω, d k ω ⬝ᵥ d k ω ∂μ := by
      have hmono := integral_mono (hint_sq (hzd_lp T)) (((hint_sq (hz_lp 0)).const_mul _).add
        ((integrable_finsetSum _ fun k _ ↦ (hint_sq (hd_lp k)).const_mul _).const_mul _)) hpoint
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add ((hint_sq (hz_lp 0)).const_mul _)
          ((integrable_finsetSum _ fun k _ ↦ (hint_sq (hd_lp k)).const_mul _).const_mul _),
        integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun k _ ↦ (hint_sq (hd_lp k)).const_mul _] at hmono
      simpa only [integral_const_mul] using hmono
    have hzw_int : ∫ ω, zw T ω ⬝ᵥ zw T ω ∂μ ≤
        M ^ 2 * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * ∫ ω, w_sys k ω ⬝ᵥ w_sys k ω ∂μ := by
      have horth := integral_noise_sum_orthog hp A_L φ hφ w_sys hw_eq hw_lp hw_mean T T
      change ∫ ω, zw T ω ⬝ᵥ zw T ω ∂μ = _ at horth
      rw [horth, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hle := integral_mono (hint_sq (memLp_matrix_mulVec _ (hw_lp k)))
        ((hint_sq (hw_lp k)).const_mul _) (fun ω ↦ hsq_bound (T - 1 - k) (w_sys k ω))
      rw [integral_const_mul] at hle
      simpa only [mul_assoc] using hle
    have hsplit_int : ∫ ω, z T ω ⬝ᵥ z T ω ∂μ ≤
        2 * ∫ ω, zd T ω ⬝ᵥ zd T ω ∂μ + 2 * ∫ ω, zw T ω ⬝ᵥ zw T ω ∂μ := by
      have hmono := integral_mono (hint_sq (hz_lp T))
        (((hint_sq (hzd_lp T)).const_mul 2).add ((hint_sq (hzw_lp T)).const_mul 2))
        (fun ω ↦ by rw [hsplit T ω]; exact add_dotProduct_add_le_two_mul _ _)
      dsimp only [Pi.add_apply] at hmono
      rwa [integral_add ((hint_sq (hzd_lp T)).const_mul 2) ((hint_sq (hzw_lp T)).const_mul 2),
        integral_const_mul, integral_const_mul] at hmono
    linarith
  refine ⟨M, hM, γ, ⟨hγ0, hγ1⟩, hpt, fun N ↦ ?_⟩
  calc ∑ T ∈ Finset.range N, ∫ ω, z T ω ⬝ᵥ z T ω ∂μ
      ≤ ∑ T ∈ Finset.range N, (4 * M ^ 2 * γ ^ T * ∫ ω, z 0 ω ⬝ᵥ z 0 ω ∂μ +
          4 * M ^ 2 * (1 - γ)⁻¹ * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * ∫ ω, d k ω ⬝ᵥ d k ω ∂μ +
          2 * M ^ 2 * ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * ∫ ω, w_sys k ω ⬝ᵥ w_sys k ω ∂μ) :=
        Finset.sum_le_sum fun T _ ↦ hpt T
    _ = 4 * M ^ 2 * (∑ T ∈ Finset.range N, γ ^ T) * ∫ ω, z 0 ω ⬝ᵥ z 0 ω ∂μ +
          4 * M ^ 2 * (1 - γ)⁻¹ * ∑ T ∈ Finset.range N, ∑ k ∈ Finset.range T,
            γ ^ (T - 1 - k) * ∫ ω, d k ω ⬝ᵥ d k ω ∂μ + 2 * M ^ 2 * ∑ T ∈ Finset.range N,
            ∑ k ∈ Finset.range T, γ ^ (T - 1 - k) * ∫ ω, w_sys k ω ⬝ᵥ w_sys k ω ∂μ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := by
        have hz0_nn : 0 ≤ ∫ ω, z 0 ω ⬝ᵥ z 0 ω ∂μ := integral_nonneg fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have hd_nn : ∀ k, 0 ≤ ∫ ω, d k ω ⬝ᵥ d k ω ∂μ := fun k ↦ integral_nonneg fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have hw_nn : ∀ k, 0 ≤ ∫ ω, w_sys k ω ⬝ᵥ w_sys k ω ∂μ := fun k ↦ integral_nonneg fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sum_range_geom_le hγ0.le hγ1 N) (by positivity : 0 ≤ 4 * M ^ 2)) hz0_nn
        have h2 := mul_le_mul_of_nonneg_left (sum_range_sum_range_geom_le hγ0.le hγ1 _ hd_nn N)
          (by positivity : 0 ≤ 4 * M ^ 2 * (1 - γ)⁻¹)
        have h3 := mul_le_mul_of_nonneg_left (sum_range_sum_range_geom_le hγ0.le hγ1 _ hw_nn N)
          (by positivity : 0 ≤ 2 * M ^ 2)
        have heq : 4 * M ^ 2 * (1 - γ)⁻¹ * ((1 - γ)⁻¹ * ∑ k ∈ Finset.range N,
            ∫ ω, d k ω ⬝ᵥ d k ω ∂μ) = 4 * M ^ 2 * (1 - γ)⁻¹ ^ 2 *
            ∑ k ∈ Finset.range N, ∫ ω, d k ω ⬝ᵥ d k ω ∂μ := by ring
        linarith [h1, h2, h3, heq]

/-- Second-moment summability along a Schur-stable trajectory driven by square-summable drift
`d` and zero-mean independent primitive-slice noise `w_sys`. -/
theorem summable_of_schur_trajectory {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} {dx dx' : Type*}
    [Fintype dx] [Fintype dx'] [DecidableEq dx']
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    {A_L : Matrix dx' dx' ℝ} (hAL : A_L.IsSchurStable)
    (z d w_sys : ℕ → Ω → dx' → ℝ)
    (φ : ℕ → ((dx → ℝ) × (Fin n → dx → ℝ)) → dx' → ℝ) (hφ : ∀ k, Measurable (φ k))
    (hw_eq : ∀ k ω, w_sys k ω = φ k (primitiveSlice x0_init x_init w0 w (some k) ω))
    (hz_lp : ∀ t, MeasureTheory.MemLp (z t) 2 μ)
    (hd_lp : ∀ t, MeasureTheory.MemLp (d t) 2 μ)
    (hw_lp : ∀ k, MeasureTheory.MemLp (w_sys k) 2 μ)
    (hw_mean : ∀ k i, ∫ ω, w_sys k ω i ∂μ = 0)
    (hstep : ∀ t ω, z (t + 1) ω = A_L *ᵥ z t ω + d t ω + w_sys t ω)
    (hd_sum : Summable (fun k ↦ ∫ ω, d k ω ⬝ᵥ d k ω ∂μ))
    (hw_sum : Summable (fun k ↦ ∫ ω, w_sys k ω ⬝ᵥ w_sys k ω ∂μ)) :
    Summable (fun T ↦ ∫ ω, z T ω ⬝ᵥ z T ω ∂μ) := by
  obtain ⟨M, hM, γ, ⟨hγ0, hγ1⟩, _, hsum⟩ := schur_trajectory_second_moment_bounds hp hAL z d
    w_sys φ hφ hw_eq hz_lp hd_lp hw_lp hw_mean hstep
  have hz_nn : ∀ T, 0 ≤ ∫ ω, z T ω ⬝ᵥ z T ω ∂μ := fun T ↦ integral_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hd_nn : ∀ k, 0 ≤ ∫ ω, d k ω ⬝ᵥ d k ω ∂μ := fun k ↦ integral_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hw_nn : ∀ k, 0 ≤ ∫ ω, w_sys k ω ⬝ᵥ w_sys k ω ∂μ := fun k ↦ integral_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  refine summable_of_sum_range_le hz_nn (c := 4 * M ^ 2 * (1 - γ)⁻¹ * ∫ ω, z 0 ω ⬝ᵥ z 0 ω ∂μ +
    4 * M ^ 2 * (1 - γ)⁻¹ ^ 2 * ∑' k, ∫ ω, d k ω ⬝ᵥ d k ω ∂μ +
    2 * M ^ 2 * (1 - γ)⁻¹ * ∑' k, ∫ ω, w_sys k ω ⬝ᵥ w_sys k ω ∂μ) fun N ↦ ?_
  have hdN := hd_sum.sum_le_tsum (Finset.range N) (fun k _ ↦ hd_nn k)
  have hwN := hw_sum.sum_le_tsum (Finset.range N) (fun k _ ↦ hw_nn k)
  have h1 := mul_le_mul_of_nonneg_left hdN (by positivity : 0 ≤ 4 * M ^ 2 * (1 - γ)⁻¹ ^ 2)
  have h2 := mul_le_mul_of_nonneg_left hwN (by positivity : 0 ≤ 2 * M ^ 2 * (1 - γ)⁻¹)
  exact (hsum N).trans (by linarith [h1, h2])
end TrajectoryStabilityHelpers

section DiscountedOptimality
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {dx du : Type*}
variable [Fintype dx] [Fintype du] [DecidableEq du]

/-- Stagewise expected noise quadratic trace appearing in the optimal infinite-horizon value. -/
noncomputable def noiseStageTrace (μ : Measure Ω) (β : ℝ) (A0 D0 : Matrix dx dx ℝ)
    (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) (t : ℕ) : ℝ :=
  (∫ ω, Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω)) ⬝ᵥ
      (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R *ᵥ
        Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))) ∂μ) +
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, devField (fun j ↦ w t j ω) i ⬝ᵥ
      (infBreveM β A B Q P H R *ᵥ devField (fun j ↦ w t j ω) i) ∂μ

theorem noiseStageTrace_def (μ : Measure Ω) (β : ℝ) (A0 D0 : Matrix dx dx ℝ)
    (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) (t : ℕ) :
    noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t =
      (∫ ω, Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω)) ⬝ᵥ
          (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R *ᵥ
            Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))) ∂μ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, devField (fun j ↦ w t j ω) i ⬝ᵥ
          (infBreveM β A B Q P H R *ᵥ devField (fun j ↦ w t j ω) i) ∂μ := rfl

/-- Optimal infinite-horizon $\beta$-discounted value under `infOptimalStrategy`. -/
noncomputable def infOptimalValue (μ : Measure Ω) (β : ℝ) (A0 D0 : Matrix dx dx ℝ)
    (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) : ℝ :=
  (∫ ω, Sum.elim (x0_init ω) (meanField (fun i ↦ x_init i ω)) ⬝ᵥ
      (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R *ᵥ
        Sum.elim (x0_init ω) (meanField (fun i ↦ x_init i ω))) ∂μ) +
    (n : ℝ)⁻¹ * ∑ i : Fin n, (∫ ω, devField (fun j ↦ x_init j ω) i ⬝ᵥ
      (infBreveM β A B Q P H R *ᵥ devField (fun j ↦ x_init j ω) i) ∂μ) +
    ∑' t : ℕ, β ^ (t + 1) * noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t

theorem infOptimalValue_def (μ : Measure Ω) (β : ℝ) (A0 D0 : Matrix dx dx ℝ)
    (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) :
    infOptimalValue μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w =
      (∫ ω, Sum.elim (x0_init ω) (meanField (fun i ↦ x_init i ω)) ⬝ᵥ
          (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R *ᵥ
            Sum.elim (x0_init ω) (meanField (fun i ↦ x_init i ω))) ∂μ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, (∫ ω, devField (fun j ↦ x_init j ω) i ⬝ᵥ
          (infBreveM β A B Q P H R *ᵥ devField (fun j ↦ x_init j ω) i) ∂μ) +
        ∑' t : ℕ, β ^ (t + 1) * noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t := rfl

omit [DecidableEq du] in
/-- Automatic specialization: for $\beta \in (0, 1)$, uniformly bounded noise second moments
automatically imply discounted noise summability. -/
theorem summable_discounted_noise_of_bounded {μ : Measure Ω} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C) :
    Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)) := by
  obtain ⟨C, hC⟩ := hbdd
  refine Summable.of_nonneg_of_le (fun t ↦ ?_) (fun t ↦ ?_)
    ((summable_geometric_of_lt_one hβ.1.le hβ.2).mul_right C)
  · refine mul_nonneg (pow_nonneg hβ.1.le t) (add_nonneg ?_ ?_)
    · exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  · exact mul_le_mul_of_nonneg_left (hC t) (pow_nonneg hβ.1.le t)
end DiscountedOptimality

end Papers.arxiv_2012_00239
