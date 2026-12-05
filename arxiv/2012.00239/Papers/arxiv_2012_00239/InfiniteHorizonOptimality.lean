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

public import Papers.arxiv_2012_00239.InfiniteHorizon

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Infinite-Horizon Completion of Squares and Detectability Moment Bounds

Single-step and finite-horizon discounted completion-of-squares telescoping identities, closed-loop
second-moment $L^2$ membership and cost summability for the stationary distributed strategy
`infOptimalStrategy`, noise-trace bounds, and detectable Schur-stable second-moment bounds relative
to stage costs under standard Lean axioms. Discrete time stages are zero-indexed in `ℕ`.

## Main declarations

- Value quadratic & optimality gap: `infStageQuadValue`, `infStageGap`,
  `infStageQuadValue_nonneg`, `infStageGap_nonneg`, `infStageGap_eq_zero_implies_feedback`,
  `infOptimalStrategy_gap_zero`, `inf_step_completion_of_squares`,
  `inf_finite_sum_completion_of_squares`.
- Closed-loop stability & noise bounds for `infOptimalStrategy`: `memLp_infOptimalStrategy`,
  `infStageQuadValue_le_const_mul`, `noiseStageTrace_nonneg`, `noiseStageTrace_le_const_mul`,
  `summable_noiseStageTrace`, `wbar_second_moment_le`, `devw_second_moment_le`,
  `summable_infOptimalStrategy_cost`, `decentralizedInfiniteCostENNReal_infOptimalStrategy_ne_top`.
- Detectable Schur-stable second-moment bound: `schur_detectable_stageCost_bound`.

## Source correspondence

From `final1.tex` (`arXiv:2012.00239v1`, Section IV `\ref{sec:inf}`):
- Completion-of-squares telescoping and Bellman gap for Theorem 2 (`\ref{thm:inf}`):
  `infStageQuadValue`, `infStageGap`, `inf_step_completion_of_squares`,
  `inf_finite_sum_completion_of_squares`, `infOptimalStrategy_gap_zero`.
- Closed-loop $L^2$ stability and detectability stage-cost estimates underlying Theorem 2:
  `memLp_infOptimalStrategy`, `summable_infOptimalStrategy_cost`,
  `schur_detectable_stageCost_bound`.

## Formalization Notes

- Infinite-horizon optimality relies on the repaired detectability condition
  `IsRepairedInfiniteAssumptions` (using $(Q + P + H)^{1/2}$ rather than $Q^{1/2}$) together with
  finite discounted or bounded noise second moments.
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

private lemma measurable_sumElim {d₁ d₂ : Type*} :
    Measurable (fun p : (d₁ → ℝ) × (d₂ → ℝ) ↦ Sum.elim p.1 p.2) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  cases k with
  | inl k => exact (measurable_pi_apply k).comp measurable_fst
  | inr k => exact (measurable_pi_apply k).comp measurable_snd

private lemma memLp_sumElim {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] {f : Ω → d₁ → ℝ} {g : Ω → d₂ → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (fun ω ↦ Sum.elim (f ω) (g ω)) p μ := by
  rw [memLp_pi_iff]; rintro (k | k)
  · exact hf.eval k
  · exact hg.eval k

private lemma posSemidef_quad_nonneg {d : Type*} [Fintype d] {S : Matrix d d ℝ}
    (hS : S.PosSemidef) (v : d → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {d : Type*} [Fintype d] {S : Matrix d d ℝ}
    (hS : S.PosDef) (v : d → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma add_dotProduct_add_le_two_mul {d : Type*} [Fintype d] (u v : d → ℝ) :
    (u + v) ⬝ᵥ (u + v) ≤ 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
  have hnn : 0 ≤ (u - v) ⬝ᵥ (u - v) := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  have h1 : (u + v) ⬝ᵥ (u + v) + (u - v) ⬝ᵥ (u - v) = 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

private lemma mulVec_dotProduct_self_eq {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (M : Matrix d₁ d₂ ℝ) (v : d₂ → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec v Mᵀ (M *ᵥ v), vecMul_transpose]

private lemma mulVec_dotProduct_mulVec_le {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (M : Matrix d₁ d₂ ℝ) (v : d₂ → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ (∑ i : d₂, ∑ j : d₂, |(Mᵀ * M) i j|) * (v ⬝ᵥ v) := by
  rw [mulVec_dotProduct_self_eq]
  exact quad_le_sum_abs_mul_dotProduct (Mᵀ * M) v

private lemma integrable_dotProduct_self_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : Type*} [Fintype d] {f : Ω → d → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ f ω ⬝ᵥ f ω) μ := by
  classical
  simpa using integrable_dotProduct_mulVec_of_memLp (1 : Matrix d d ℝ) hf hf

private lemma mulVec_dotProduct_mul_mulVec {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (M : Matrix d₁ d₂ ℝ) (R : Matrix d₁ d₁ ℝ) (v : d₂ → ℝ) :
    (M *ᵥ v) ⬝ᵥ (R *ᵥ (M *ᵥ v)) = v ⬝ᵥ ((Mᵀ * R * M) *ᵥ v) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v Mᵀ, vecMul_transpose]

private lemma centralizedLeaderAction_eq' {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (x0_init : dx → ℝ) (x_init : Fin n → dx → ℝ) (w0 : ℕ → dx → ℝ) (w : ℕ → Fin n → dx → ℝ)
    (g : CentralizedStrategy n dx du) (t : ℕ) :
    centralizedLeaderAction A0 D0 B0 A D E B x0_init x_init w0 w g t =
      g.leader t (centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g t)
        (centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t) := rfl

private lemma centralizedFollowerAction_eq' {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    (A0 D0 : ℕ → Matrix dx dx ℝ) (B0 : ℕ → Matrix dx du ℝ)
    (A D E : ℕ → Matrix dx dx ℝ) (B : ℕ → Matrix dx du ℝ)
    (x0_init : dx → ℝ) (x_init : Fin n → dx → ℝ) (w0 : ℕ → dx → ℝ) (w : ℕ → Fin n → dx → ℝ)
    (g : CentralizedStrategy n dx du) (t : ℕ) (i : Fin n) :
    centralizedFollowerAction A0 D0 B0 A D E B x0_init x_init w0 w g t i =
      g.follower t i (centralizedLeaderState A0 D0 B0 A D E B x0_init x_init w0 w g t)
        (centralizedFollowerState A0 D0 B0 A D E B x0_init x_init w0 w g t) := rfl
end PrivateHelpers

/-! ### 1. Value quadratic form, Bellman optimality gap, and telescoping -/

section InfiniteGapAndTelescoping
variable {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]

/-- Infinite-horizon quadratic value form evaluated at `(x0, x)` using `infBarM` and `infBreveM`.
-/
noncomputable def infStageQuadValue (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ)
    (R0 R : Matrix du du ℝ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ) : ℝ :=
  Sum.elim x0 (meanField x) ⬝ᵥ
      (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R *ᵥ Sum.elim x0 (meanField x)) +
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      devField x i ⬝ᵥ (infBreveM β A B Q P H R *ᵥ devField x i)

theorem infStageQuadValue_def (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ)
    (R0 R : Matrix du du ℝ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ) :
    infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R x0 x =
      Sum.elim x0 (meanField x) ⬝ᵥ
          (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R *ᵥ Sum.elim x0 (meanField x)) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          devField x i ⬝ᵥ (infBreveM β A B Q P H R *ᵥ devField x i) := rfl

/-- Stagewise Bellman optimality gap for the infinite-horizon $\beta$-discounted problem. -/
noncomputable def infStageGap (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ)
    (R0 R : Matrix du du ℝ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ)
    (u0 : du → ℝ) (u : Fin n → du → ℝ) : ℝ :=
  let Mbar := infBarM β A0 D0 B0 A D E B Q0 Q P R0 R
  let Mbr := infBreveM β A B Q P H R
  let Lbar := infBarGain β A0 D0 B0 A D E B R0 R Mbar
  let Lbr := infBreveGain β A B R Mbr
  (Sum.elim u0 (meanField u) - Lbar *ᵥ Sum.elim x0 (meanField x)) ⬝ᵥ
    (Matrix.lqrControlHessian (√β • augmentedB B0 B) (augmentedR R0 R) Mbar *ᵥ
      (Sum.elim u0 (meanField u) - Lbar *ᵥ Sum.elim x0 (meanField x))) +
  (n : ℝ)⁻¹ * ∑ i : Fin n, (devField u i - Lbr *ᵥ devField x i) ⬝ᵥ
    (Matrix.lqrControlHessian (√β • B) R Mbr *ᵥ (devField u i - Lbr *ᵥ devField x i))

theorem infStageGap_def (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ)
    (R0 R : Matrix du du ℝ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ)
    (u0 : du → ℝ) (u : Fin n → du → ℝ) :
    infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R x0 x u0 u =
      (let Mbar := infBarM β A0 D0 B0 A D E B Q0 Q P R0 R
       let Mbr := infBreveM β A B Q P H R
       let Lbar := infBarGain β A0 D0 B0 A D E B R0 R Mbar
       let Lbr := infBreveGain β A B R Mbr
       (Sum.elim u0 (meanField u) - Lbar *ᵥ Sum.elim x0 (meanField x)) ⬝ᵥ
         (Matrix.lqrControlHessian (√β • augmentedB B0 B) (augmentedR R0 R) Mbar *ᵥ
           (Sum.elim u0 (meanField u) - Lbar *ᵥ Sum.elim x0 (meanField x))) +
       (n : ℝ)⁻¹ * ∑ i : Fin n, (devField u i - Lbr *ᵥ devField x i) ⬝ᵥ
         (Matrix.lqrControlHessian (√β • B) R Mbr *ᵥ (devField u i - Lbr *ᵥ devField x i))) :=
  rfl

theorem infStageQuadValue_nonneg [DecidableEq dx] {β : ℝ} {A0 D0 : Matrix dx dx ℝ}
    {B0 : Matrix dx du ℝ} {A D E : Matrix dx dx ℝ} {B : Matrix dx du ℝ}
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) :
    0 ≤ infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R x0 x := by
  have hMbar := (isStabilizingDARE_iff.mp (isStabilizingDARE_infBarM hw hinf)).1
  have hMbr := (isStabilizingDARE_iff.mp (isStabilizingDARE_infBreveM hw hinf)).1
  rw [infStageQuadValue_def]
  exact add_nonneg (posSemidef_quad_nonneg hMbar _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ posSemidef_quad_nonneg hMbr _))

theorem infStageGap_nonneg [DecidableEq dx] {β : ℝ} {A0 D0 : Matrix dx dx ℝ}
    {B0 : Matrix dx du ℝ} {A D E : Matrix dx dx ℝ} {B : Matrix dx du ℝ}
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) :
    0 ≤ infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R x0 x u0 u := by
  have hMbar := (isStabilizingDARE_iff.mp (isStabilizingDARE_infBarM hw hinf)).1
  have hMbr := (isStabilizingDARE_iff.mp (isStabilizingDARE_infBreveM hw hinf)).1
  have hSbar := Matrix.posDef_lqrControlHessian (√β • augmentedB B0 B) hw.posDef_augmentedR hMbar
  have hSbr := Matrix.posDef_lqrControlHessian (√β • B) hw.2.2.2.2.2.2.2.2.2 hMbr
  rw [infStageGap_def]
  exact add_nonneg (posSemidef_quad_nonneg hSbar.posSemidef _)
    (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ posSemidef_quad_nonneg hSbr.posSemidef _))

private lemma integrable_infStageQuadValue {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ)
    (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0 : Ω → dx → ℝ} {x : Ω → Fin n → dx → ℝ}
    (hx0 : MemLp x0 2 μ) (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 μ) :
    Integrable (fun ω ↦ infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R (x0 ω) (x ω)) μ := by
  simp_rw [infStageQuadValue_def]
  exact (integrable_dotProduct_mulVec_of_memLp _
      (memLp_sumElim hx0 (memLp_meanField_fun hx))
      (memLp_sumElim hx0 (memLp_meanField_fun hx))).add
    ((integrable_finsetSum Finset.univ fun i _ ↦ integrable_dotProduct_mulVec_of_memLp _
      (memLp_devField hx i) (memLp_devField hx i)).const_mul _)

private lemma integrable_infStageGap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ)
    (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0 : Ω → dx → ℝ} {x : Ω → Fin n → dx → ℝ} {u0 : Ω → du → ℝ} {u : Ω → Fin n → du → ℝ}
    (hx0 : MemLp x0 2 μ) (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 μ)
    (hu0 : MemLp u0 2 μ) (hu : ∀ i, MemLp (fun ω ↦ u ω i) 2 μ) :
    Integrable
      (fun ω ↦ infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R (x0 ω) (x ω) (u0 ω) (u ω)) μ := by
  simp_rw [infStageGap_def]
  exact (integrable_dotProduct_mulVec_of_memLp _
      ((memLp_sumElim hu0 (memLp_meanField_fun hu)).sub
        (memLp_matrix_mulVec _ (memLp_sumElim hx0 (memLp_meanField_fun hx))))
      ((memLp_sumElim hu0 (memLp_meanField_fun hu)).sub
        (memLp_matrix_mulVec _ (memLp_sumElim hx0 (memLp_meanField_fun hx))))).add
    ((integrable_finsetSum Finset.univ fun i _ ↦ integrable_dotProduct_mulVec_of_memLp _
      ((memLp_devField hu i).sub (memLp_matrix_mulVec _ (memLp_devField hx i)))
      ((memLp_devField hu i).sub (memLp_matrix_mulVec _ (memLp_devField hx i)))).const_mul _)

/-- Vanishing `infStageGap` characterizes the stationary feedback law `infOptimalStrategy`. -/
theorem infStageGap_eq_zero_implies_feedback [DecidableEq dx] (hn : 1 ≤ n)
    {β : ℝ} {A0 D0 : Matrix dx dx ℝ} {B0 : Matrix dx du ℝ}
    {A D E : Matrix dx dx ℝ} {B : Matrix dx du ℝ}
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    {x0 : dx → ℝ} {x : Fin n → dx → ℝ} {u0 : du → ℝ} {u : Fin n → du → ℝ}
    (hgap : infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R x0 x u0 u = 0) :
    let gopt := infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R
    u0 = gopt.leader 0 x0 (meanField x) ∧ ∀ i, u i = gopt.follower 0 i (x i) (meanField x) x0 := by
  intro gopt
  let Mbar := infBarM β A0 D0 B0 A D E B Q0 Q P R0 R
  let Mbr := infBreveM β A B Q P H R
  let Lbar := infBarGain β A0 D0 B0 A D E B R0 R Mbar
  let Lbr := infBreveGain β A B R Mbr
  have hMbar := (isStabilizingDARE_iff.mp (isStabilizingDARE_infBarM hw hinf)).1
  have hMbr := (isStabilizingDARE_iff.mp (isStabilizingDARE_infBreveM hw hinf)).1
  have hSbar_pd := Matrix.posDef_lqrControlHessian (√β • augmentedB B0 B) hw.posDef_augmentedR hMbar
  have hSbr_pd := Matrix.posDef_lqrControlHessian (√β • B) hw.2.2.2.2.2.2.2.2.2 hMbr
  rw [infStageGap_def] at hgap
  dsimp only at hgap
  have h1nn : 0 ≤ (Sum.elim u0 (meanField u) - Lbar *ᵥ Sum.elim x0 (meanField x)) ⬝ᵥ
      (Matrix.lqrControlHessian (√β • augmentedB B0 B) (augmentedR R0 R) Mbar *ᵥ
        (Sum.elim u0 (meanField u) - Lbar *ᵥ Sum.elim x0 (meanField x))) :=
    posSemidef_quad_nonneg hSbar_pd.posSemidef _
  have h2nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (devField u i - Lbr *ᵥ devField x i) ⬝ᵥ
      (Matrix.lqrControlHessian (√β • B) R Mbr *ᵥ (devField u i - Lbr *ᵥ devField x i)) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ posSemidef_quad_nonneg hSbr_pd.posSemidef _)
  have h1eq : (Sum.elim u0 (meanField u) - Lbar *ᵥ Sum.elim x0 (meanField x)) ⬝ᵥ
      (Matrix.lqrControlHessian (√β • augmentedB B0 B) (augmentedR R0 R) Mbar *ᵥ
        (Sum.elim u0 (meanField u) - Lbar *ᵥ Sum.elim x0 (meanField x))) = 0 := by linarith
  have h2eq : (n : ℝ)⁻¹ * ∑ i : Fin n, (devField u i - Lbr *ᵥ devField x i) ⬝ᵥ
      (Matrix.lqrControlHessian (√β • B) R Mbr *ᵥ (devField u i - Lbr *ᵥ devField x i)) = 0 := by
    linarith
  have hbar_zero : Sum.elim u0 (meanField u) = Lbar *ᵥ Sum.elim x0 (meanField x) :=
    sub_eq_zero.mp ((posDef_quad_eq_zero_iff hSbar_pd _).mp h1eq)
  have hinv_ne : (n : ℝ)⁻¹ ≠ 0 := by positivity
  have hsum_zero := (mul_eq_zero.mp h2eq).resolve_left hinv_ne
  have hdev_zero : ∀ i, devField u i = Lbr *ᵥ devField x i := fun i ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      posSemidef_quad_nonneg hSbr_pd.posSemidef _).mp hsum_zero i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((posDef_quad_eq_zero_iff hSbr_pd _).mp hi)
  rw [barL_mulVec_sumElim] at hbar_zero
  have hl : u0 = gopt.leader 0 x0 (meanField x) := by
    have h0 := congrFun hbar_zero
    ext k; exact h0 (Sum.inl k)
  have hm : meanField u = barL21 Lbar *ᵥ x0 + barL22 Lbar *ᵥ meanField x := by
    ext k; exact congrFun hbar_zero (Sum.inr k)
  refine ⟨hl, fun i ↦ ?_⟩
  have hi_rec := (devField_add_meanField u i).symm
  rw [hdev_zero i, hm, devField_def, mulVec_sub] at hi_rec
  have hfol : gopt.follower 0 i (x i) (meanField x) x0 =
      Lbr *ᵥ x i + barL21 Lbar *ᵥ x0 + (barL22 Lbar - Lbr) *ᵥ meanField x := rfl
  rw [hfol, sub_mulVec]
  ext k; have hk := congrFun hi_rec k; dsimp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; linarith

/-- The stationary strategy `infOptimalStrategy` incurs zero `infStageGap` at every stage. -/
theorem infOptimalStrategy_gap_zero (hn : 1 ≤ n) (β : ℝ) (A0 D0 : Matrix dx dx ℝ)
    (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (t : ℕ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ) :
    let gopt := infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R
    infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R x0 x
      (gopt.toCentralized.leader t x0 x)
      (fun i ↦ gopt.toCentralized.follower t i x0 x) = 0 := by
  intro gopt
  have h1 := infOptimalStrategy_sumElim_meanField_eq hn β A0 D0 B0 A D E B Q0 Q P H R0 R t x0 x
  have h2 := infOptimalStrategy_devField_eq hn β A0 D0 B0 A D E B Q0 Q P H R0 R t x0 x
  dsimp only [gopt]
  dsimp only at h1 h2
  rw [infStageGap_def]
  dsimp only
  rw [h1]
  simp_rw [h2]
  simp only [sub_self, mulVec_zero, dotProduct_zero, Finset.sum_const_zero, mul_zero, add_zero]

private lemma discounted_lqr_step_completion {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₂] {β : ℝ} (hβ : 0 < β) (A : Matrix d₁ d₁ ℝ) (B : Matrix d₁ d₂ ℝ)
    (Q : Matrix d₁ d₁ ℝ) {R : Matrix d₂ d₂ ℝ} {M : Matrix d₁ d₁ ℝ}
    (hR : R.PosDef) (hM : M.PosSemidef)
    (hdare : Matrix.riccatiStep (√β • A) (√β • B) Q R M = M)
    (x : d₁ → ℝ) (u : d₂ → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) + β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ u))) =
      x ⬝ᵥ (M *ᵥ x) +
        (u - (-Matrix.lqrGain (√β • A) (√β • B) R M) *ᵥ x) ⬝ᵥ
          (Matrix.lqrControlHessian (√β • B) R M *ᵥ
            (u - (-Matrix.lqrGain (√β • A) (√β • B) R M) *ᵥ x)) := by
  have hcomp := Matrix.lqr_step_completion_of_squares (√β • A) (√β • B) Q hR hM x u
  rw [hdare] at hcomp
  have hlin : (√β • A) *ᵥ x + (√β • B) *ᵥ u = √β • (A *ᵥ x + B *ᵥ u) := by
    rw [smul_mulVec, smul_mulVec, smul_add]
  have hquad : ((√β • A) *ᵥ x + (√β • B) *ᵥ u) ⬝ᵥ
      (M *ᵥ ((√β • A) *ᵥ x + (√β • B) *ᵥ u)) =
      β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ u))) := by
    rw [hlin, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt hβ.le]
  have hsign : u + Matrix.lqrGain (√β • A) (√β • B) R M *ᵥ x =
      u - (-Matrix.lqrGain (√β • A) (√β • B) R M) *ᵥ x := by
    rw [Matrix.neg_mulVec, sub_neg_eq_add]
  rwa [hquad, hsign] at hcomp

/-- Single-step discounted completion-of-squares identity for an arbitrary measurable centralized
strategy `g` with square-integrable actions at stage `t`. -/
theorem inf_step_completion_of_squares {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq dx] (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) (t : ℕ)
    (hu : ∀ s ≤ t,
      MemLp (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s) 2 μ ∧
      ∀ i, MemLp (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s i) 2 μ) :
    let x0s (s : ℕ) (ω : Ω) := centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s
    let xs (s : ℕ) (ω : Ω) := centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s
    let u0s (s : ℕ) (ω : Ω) := centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s
    let us (s : ℕ) (ω : Ω) := centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s
    β ^ t * (∫ ω, stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) +
      β ^ (t + 1) * (∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s (t + 1) ω) (xs (t + 1) ω) ∂μ) =
      β ^ t * (∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s t ω) (xs t ω) ∂μ) +
      β ^ (t + 1) * noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t +
      β ^ t * (∫ ω, infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) := by
  intro x0s xs u0s us
  let Mbar := infBarM β A0 D0 B0 A D E B Q0 Q P R0 R
  let Mbr := infBreveM β A B Q P H R
  have hMbar_st := isStabilizingDARE_iff.mp (isStabilizingDARE_infBarM hw hinf)
  have hMbr_st := isStabilizingDARE_iff.mp (isStabilizingDARE_infBreveM hw hinf)
  have hu_lt : ∀ s < t + 1, MemLp (u0s s) 2 μ ∧ ∀ i, MemLp (fun ω ↦ us s ω i) 2 μ :=
    fun s hs ↦ hu s (Nat.le_of_lt_succ hs)
  have hx := memLp_centralizedStates_of_memLp_actions (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) hp g (t + 1) hu_lt
  obtain ⟨hx0t, hxt⟩ := hx t (Nat.le_succ t)
  obtain ⟨hx0t1, hxt1⟩ := hx (t + 1) le_rfl
  obtain ⟨hu0t, hut⟩ := hu t le_rfl
  let Xbar (ω : Ω) := augmentedA A0 D0 E A D *ᵥ Sum.elim (x0s t ω) (meanField (xs t ω)) +
    augmentedB B0 B *ᵥ Sum.elim (u0s t ω) (meanField (us t ω))
  let Ydev (ω : Ω) (i : Fin n) := A *ᵥ devField (xs t ω) i + B *ᵥ devField (us t ω) i
  have hXbar_lp : MemLp Xbar 2 μ :=
    (memLp_matrix_mulVec _ (memLp_sumElim hx0t (memLp_meanField_fun hxt))).add
      (memLp_matrix_mulVec _ (memLp_sumElim hu0t (memLp_meanField_fun hut)))
  have hY_lp : ∀ i, MemLp (fun ω ↦ Ydev ω i) 2 μ := fun i ↦
    (memLp_matrix_mulVec _ (memLp_devField hxt i)).add
      (memLp_matrix_mulVec _ (memLp_devField hut i))
  have hz1_lp := memLp_sumElim hx0t1 (memLp_meanField_fun hxt1)
  have hdx1_lp : ∀ i, MemLp (fun ω ↦ devField (xs (t + 1) ω) i) 2 μ := fun i ↦ memLp_devField hxt1 i
  have hw_bar_lp : MemLp (fun ω ↦ Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))) 2 μ :=
    memLp_sumElim (hp.2.2.2.2.2.2.2.1 t) (memLp_meanField (hp.2.2.2.2.2.2.2.2.1 t))
  have hw_dev_lp : ∀ i, MemLp (fun ω ↦ devField (fun j ↦ w t j ω) i) 2 μ := fun i ↦
    memLp_devField (x := fun ω j ↦ w t j ω) (hp.2.2.2.2.2.2.2.2.1 t) i
  have hind := indepFun_centralizedTuple_noise (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) hp hg t
  have hbar_ind : IndepFun Xbar (fun ω ↦ Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))) μ :=
    hind.comp (((measurable_mulVec _).comp (measurable_sumElim.comp
        (measurable_fst.prodMk
          (measurable_meanField.comp (measurable_fst.comp measurable_snd))))).add
      ((measurable_mulVec _).comp (measurable_sumElim.comp
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_meanField.comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
      (measurable_sumElim.comp (measurable_fst.prodMk (measurable_meanField.comp measurable_snd)))
  have hdev_ind : ∀ i, IndepFun (fun ω ↦ Ydev ω i) (fun ω ↦ devField (fun j ↦ w t j ω) i) μ :=
    fun i ↦ hind.comp (((measurable_mulVec A).comp
        (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).sub
          (measurable_meanField.comp (measurable_fst.comp measurable_snd)))).add
      ((measurable_mulVec B).comp
        (((measurable_pi_apply i).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))).sub
          (measurable_meanField.comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
      (((measurable_pi_apply i).comp measurable_snd).sub (measurable_meanField.comp measurable_snd))
  have hwbar_mean : ∀ k, ∫ ω, Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω)) k ∂μ = 0 := by
    rintro (k | k)
    · exact hp.2.2.2.2.2.2.2.2.2.1 t k
    · exact integral_meanField_zero (hp.2.2.2.2.2.2.2.2.1 t) (hp.2.2.2.2.2.2.2.2.2.2 t) k
  have hbar_orth := integral_add_dotProduct_mulVec_of_indepFun hMbar_st.1.isHermitian.isSymm
    hbar_ind hXbar_lp hw_bar_lp hwbar_mean
  have hdev_orth : ∀ i, ∫ ω, (Ydev ω i + devField (fun j ↦ w t j ω) i) ⬝ᵥ
        (Mbr *ᵥ (Ydev ω i + devField (fun j ↦ w t j ω) i)) ∂μ =
      (∫ ω, Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i) ∂μ) +
        (∫ ω, devField (fun j ↦ w t j ω) i ⬝ᵥ
          (Mbr *ᵥ devField (fun j ↦ w t j ω) i) ∂μ) := fun i ↦
    integral_add_dotProduct_mulVec_of_indepFun hMbr_st.1.isHermitian.isSymm (hdev_ind i) (hY_lp i)
      (hw_dev_lp i) (fun k ↦
        integral_devField_zero (hp.2.2.2.2.2.2.2.2.1 t) (hp.2.2.2.2.2.2.2.2.2.2 t) i k)
  have hz1_eq : ∀ ω, Sum.elim (x0s (t + 1) ω) (meanField (xs (t + 1) ω)) =
      Xbar ω + Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω)) := fun ω ↦ by
    dsimp only [Xbar, x0s, xs, u0s, us]
    rw [centralizedLeaderState_succ, centralizedFollowerState_succ,
      sumElim_leaderStep_meanField_followerStep hn]
  have hdx1_eq : ∀ i ω, devField (xs (t + 1) ω) i =
      Ydev ω i + devField (fun j ↦ w t j ω) i := fun i ω ↦ by
    dsimp only [Ydev, xs, us]
    rw [centralizedFollowerState_succ, devField_followerStep hn]
  have hY_int : ∀ i, Integrable (fun ω ↦ Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i)) μ := fun i ↦
    integrable_dotProduct_mulVec_of_memLp _ (hY_lp i) (hY_lp i)
  have hI_val1 : (∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s (t + 1) ω) (xs (t + 1) ω) ∂μ) =
      (∫ ω, Xbar ω ⬝ᵥ (Mbar *ᵥ Xbar ω) ∂μ) +
      (∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i) ∂μ) +
      noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t := by
    simp only [infStageQuadValue_def, noiseStageTrace_def]
    rw [integral_add (integrable_dotProduct_mulVec_of_memLp _ hz1_lp hz1_lp)
        ((integrable_finsetSum Finset.univ fun i _ ↦
          integrable_dotProduct_mulVec_of_memLp _ (hdx1_lp i) (hdx1_lp i)).const_mul _)]
    have hleft : (∫ ω, Sum.elim (x0s (t + 1) ω) (meanField (xs (t + 1) ω)) ⬝ᵥ
          (Mbar *ᵥ Sum.elim (x0s (t + 1) ω) (meanField (xs (t + 1) ω))) ∂μ) =
        (∫ ω, Xbar ω ⬝ᵥ (Mbar *ᵥ Xbar ω) ∂μ) +
        ∫ ω, Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω)) ⬝ᵥ
          (Mbar *ᵥ Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))) ∂μ := by
      simp_rw [hz1_eq]; exact hbar_orth
    have hright : (∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, devField (xs (t + 1) ω) i ⬝ᵥ
            (Mbr *ᵥ devField (xs (t + 1) ω) i) ∂μ) =
        (∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i) ∂μ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, devField (fun j ↦ w t j ω) i ⬝ᵥ
            (Mbr *ᵥ devField (fun j ↦ w t j ω) i) ∂μ := by
      have hYW_int : ∀ i, Integrable (fun ω ↦
          devField (xs (t + 1) ω) i ⬝ᵥ (Mbr *ᵥ devField (xs (t + 1) ω) i)) μ := fun i ↦
        integrable_dotProduct_mulVec_of_memLp _ (hdx1_lp i) (hdx1_lp i)
      simp_rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hYW_int i,
        integral_finsetSum Finset.univ fun i _ ↦ hY_int i]
      have hterm : ∀ i, (∫ ω, devField (xs (t + 1) ω) i ⬝ᵥ
            (Mbr *ᵥ devField (xs (t + 1) ω) i) ∂μ) =
          (∫ ω, Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i) ∂μ) + ∫ ω, devField (fun j ↦ w t j ω) i ⬝ᵥ
            (Mbr *ᵥ devField (fun j ↦ w t j ω) i) ∂μ := fun i ↦ by
        simp_rw [hdx1_eq i]; exact hdev_orth i
      simp_rw [hterm, Finset.sum_add_distrib, mul_add]
    rw [hleft, hright]; ring
  have hsc_int : Integrable (fun ω ↦
      stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω)) μ :=
    integrable_stageCost_of_memLp_actions (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P)
      (fun _ ↦ H) (fun _ ↦ R0) (fun _ ↦ R) hp g (t + 1) hu_lt t (Nat.lt_succ_self t)
  have hXbar_int := integrable_dotProduct_mulVec_of_memLp Mbar hXbar_lp hXbar_lp
  have hYsum_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i)) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hY_int i).const_mul _
  have hval_t_int := integrable_infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R hx0t hxt
  have hgap_t_int := integrable_infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R hx0t hxt hu0t hut
  have hpt : ∀ ω, stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) +
        β * (Xbar ω ⬝ᵥ (Mbar *ᵥ Xbar ω)) +
        β * ((n : ℝ)⁻¹ * ∑ i : Fin n, Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i)) =
      infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R (x0s t ω) (xs t ω) +
      infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) := by
    intro ω
    have hdec := stageCost_eq_decoupled (Q0 := Q0) (R0 := R0) hn
      hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1 (x0s t ω) (xs t ω) (u0s t ω) (us t ω)
    have hcomp_bar := discounted_lqr_step_completion hβ
      (augmentedA A0 D0 E A D) (augmentedB B0 B) (augmentedQ Q0 Q P)
      hw.posDef_augmentedR hMbar_st.1 hMbar_st.2.1
      (Sum.elim (x0s t ω) (meanField (xs t ω))) (Sum.elim (u0s t ω) (meanField (us t ω)))
    rw [← infBarGain_eq_neg_lqrGain hβ] at hcomp_bar
    have hcomp_br : ∀ i : Fin n, devField (xs t ω) i ⬝ᵥ ((Q + P + H) *ᵥ devField (xs t ω) i) +
          devField (us t ω) i ⬝ᵥ (R *ᵥ devField (us t ω) i) +
          β * (Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i)) =
        devField (xs t ω) i ⬝ᵥ (Mbr *ᵥ devField (xs t ω) i) +
          (devField (us t ω) i - infBreveGain β A B R Mbr *ᵥ devField (xs t ω) i) ⬝ᵥ
            (Matrix.lqrControlHessian (√β • B) R Mbr *ᵥ
              (devField (us t ω) i - infBreveGain β A B R Mbr *ᵥ devField (xs t ω) i)) := fun i ↦ by
      have hi := discounted_lqr_step_completion hβ A B (Q + P + H)
        hw.2.2.2.2.2.2.2.2.2 hMbr_st.1 hMbr_st.2.1 (devField (xs t ω) i) (devField (us t ω) i)
      rwa [← infBreveGain_eq_neg_lqrGain hβ] at hi
    rw [hdec]
    simp only [infStageQuadValue_def, infStageGap_def]
    have hsum_comb :
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (devField (xs t ω) i ⬝ᵥ ((Q + P + H) *ᵥ devField (xs t ω) i) +
            devField (us t ω) i ⬝ᵥ (R *ᵥ devField (us t ω) i))) +
          β * ((n : ℝ)⁻¹ * ∑ i : Fin n, Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, devField (xs t ω) i ⬝ᵥ (Mbr *ᵥ devField (xs t ω) i) +
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            (devField (us t ω) i - infBreveGain β A B R Mbr *ᵥ devField (xs t ω) i) ⬝ᵥ
              (Matrix.lqrControlHessian (√β • B) R Mbr *ᵥ
                (devField (us t ω) i - infBreveGain β A B R Mbr *ᵥ devField (xs t ω) i)) := by
      have hmul : β * ((n : ℝ)⁻¹ * ∑ i : Fin n, Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i)) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, β * (Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i)) := by
        rw [mul_left_comm, Finset.mul_sum]
      rw [hmul, ← mul_add, ← Finset.sum_add_distrib]
      simp_rw [hcomp_br, Finset.sum_add_distrib, mul_add]
    linarith [hcomp_bar, hsum_comb]
  have hint_eq : (∫ ω, stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) +
        β * (∫ ω, Xbar ω ⬝ᵥ (Mbar *ᵥ Xbar ω) ∂μ) +
        β * (∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i) ∂μ) =
      (∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R (x0s t ω) (xs t ω) ∂μ) +
      (∫ ω, infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) := by
    calc (∫ ω, stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) +
          β * (∫ ω, Xbar ω ⬝ᵥ (Mbar *ᵥ Xbar ω) ∂μ) +
          β * (∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i) ∂μ)
        = (∫ ω, stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) +
            (∫ ω, β * (Xbar ω ⬝ᵥ (Mbar *ᵥ Xbar ω)) ∂μ) +
            (∫ ω, β * ((n : ℝ)⁻¹ * ∑ i : Fin n, Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i)) ∂μ) := by
          simp_rw [← integral_const_mul]
      _ = ∫ ω, stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) +
            β * (Xbar ω ⬝ᵥ (Mbar *ᵥ Xbar ω)) +
            β * ((n : ℝ)⁻¹ * ∑ i : Fin n, Ydev ω i ⬝ᵥ (Mbr *ᵥ Ydev ω i)) ∂μ := by
          rw [← integral_add hsc_int (hXbar_int.const_mul β)]
          exact (integral_add (hsc_int.add (hXbar_int.const_mul β)) (hYsum_int.const_mul β)).symm
      _ = ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R (x0s t ω) (xs t ω) +
            infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
              (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ :=
          integral_congr_ae (ae_of_all _ hpt)
      _ = (∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R (x0s t ω) (xs t ω) ∂μ) +
            (∫ ω, infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
              (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) :=
          integral_add hval_t_int hgap_t_int
  have hmul_eq := congrArg (fun z : ℝ ↦ β ^ t * z) hint_eq
  rw [hI_val1]
  have hpow : β ^ (t + 1) = β ^ t * β := pow_succ β t
  rw [hpow]
  linarith [hmul_eq]

/-- Finite-horizon telescoping identity for the discounted stage cost using `infStageQuadValue` and
`infStageGap`. -/
theorem inf_finite_sum_completion_of_squares {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq dx] (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) (T : ℕ)
    (hu : ∀ s < T,
      MemLp (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s) 2 μ ∧
      ∀ i, MemLp (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s i) 2 μ) :
    let x0s (s : ℕ) (ω : Ω) := centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s
    let xs (s : ℕ) (ω : Ω) := centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s
    let u0s (s : ℕ) (ω : Ω) := centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s
    let us (s : ℕ) (ω : Ω) := centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s
    (∑ t ∈ Finset.range T,
        β ^ t * ∫ ω, stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) +
      β ^ T * ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s T ω) (xs T ω) ∂μ =
      (∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
          (x0_init ω) (fun i ↦ x_init i ω) ∂μ) +
        (∑ t ∈ Finset.range T,
          β ^ (t + 1) * noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t) +
        (∑ t ∈ Finset.range T, β ^ t * ∫ ω, infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
          (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) := by
  intro x0s xs u0s us
  induction T with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, add_zero]
    rfl
  | succ T ih =>
    have huT : ∀ s < T, MemLp (u0s s) 2 μ ∧ ∀ i, MemLp (fun ω ↦ us s ω i) 2 μ :=
      fun s hs ↦ hu s (Nat.lt_succ_of_lt hs)
    have hstep := inf_step_completion_of_squares hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R hp hw
      hinf hg T (fun s hs ↦ hu s (Nat.lt_succ_iff.mpr hs))
    change _ + β ^ (T + 1) * ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s (T + 1) ω) (xs (T + 1) ω) ∂μ = _ at hstep
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih huT, hstep]
end InfiniteGapAndTelescoping

/-! ### 2. Closed-loop stability and detectability second-moment bounds -/

section TrajectoryStabilityAndBounds
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]

/-- Under `IsPrimitiveNoise`, all closed-loop states and actions of `infOptimalStrategy` lie in
`MemLp 2 μ` at every time step `t`. -/
theorem memLp_infOptimalStrategy [DecidableEq du] (β : ℝ) (A0 D0 : Matrix dx dx ℝ)
    (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (t : ℕ) :
    let g := infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R
    MemLp (fun ω ↦ decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
    (∀ i, MemLp (fun ω ↦ decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ) ∧
    MemLp (fun ω ↦ decentralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
    (∀ i, MemLp (fun ω ↦ decentralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ) := by
  intro g
  suffices hstates : ∀ s,
      MemLp (fun ω ↦ decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s) 2 μ ∧
      ∀ i, MemLp (fun ω ↦ decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s i) 2 μ by
    obtain ⟨hx0, hx⟩ := hstates t
    have hmean := memLp_meanField_fun hx
    refine ⟨hx0, hx, ?_, fun i ↦ ?_⟩
    · simp_rw [decentralizedLeaderAction_eq]; dsimp only [g]
      simp_rw [infOptimalStrategy_def, stationaryStrategy_leader]
      exact (memLp_matrix_mulVec _ hx0).add (memLp_matrix_mulVec _ hmean)
    · simp_rw [decentralizedFollowerAction_eq]; dsimp only [g]
      simp_rw [infOptimalStrategy_def, stationaryStrategy_follower]
      refine MemLp.add (MemLp.add (memLp_matrix_mulVec _ (hx i)) (memLp_matrix_mulVec _ hx0))
        (memLp_matrix_mulVec _ hmean)
  intro s
  induction s with
  | zero => exact ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
  | succ s ih =>
    obtain ⟨hx0, hx⟩ := ih
    have hmean := memLp_meanField_fun hx
    have hu0 : MemLp (fun ω ↦ decentralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s) 2 μ := by
      simp_rw [decentralizedLeaderAction_eq]; dsimp only [g]
      simp_rw [infOptimalStrategy_def, stationaryStrategy_leader]
      exact (memLp_matrix_mulVec _ hx0).add (memLp_matrix_mulVec _ hmean)
    have hu : ∀ i, MemLp (fun ω ↦ decentralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0)
        (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω)
        (fun i ↦ x_init i ω) (fun r ↦ w0 r ω) (fun r i ↦ w r i ω) g s i) 2 μ := fun i ↦ by
      simp_rw [decentralizedFollowerAction_eq]; dsimp only [g]
      simp_rw [infOptimalStrategy_def, stationaryStrategy_follower]
      refine MemLp.add (MemLp.add (memLp_matrix_mulVec _ (hx i)) (memLp_matrix_mulVec _ hx0))
        (memLp_matrix_mulVec _ hmean)
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [decentralizedLeaderState_def, centralizedLeaderState_succ, leaderStep_def]
      exact (((memLp_matrix_mulVec A0 hx0).add (memLp_matrix_mulVec B0 hu0)).add
        (memLp_matrix_mulVec D0 hmean)).add (hp.2.2.2.2.2.2.2.1 s)
    · simp only [decentralizedFollowerState_def, centralizedFollowerState_succ, followerStep_def]
      exact ((((memLp_matrix_mulVec A (hx i)).add (memLp_matrix_mulVec B (hu i))).add
        (memLp_matrix_mulVec D hmean)).add (memLp_matrix_mulVec E hx0)).add
        (hp.2.2.2.2.2.2.2.2.1 s i)

/-- Upper bound on `infStageQuadValue` in terms of Euclidean second norms of states. -/
theorem infStageQuadValue_le_const_mul [DecidableEq du] (hn : 1 ≤ n) (β : ℝ)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ) (x0 : dx → ℝ) (x : Fin n → dx → ℝ) :
    let K := max (∑ i : dx ⊕ dx, ∑ j : dx ⊕ dx,
        |(infBarM β A0 D0 B0 A D E B Q0 Q P R0 R) i j|)
      (∑ i : dx, ∑ j : dx, |(infBreveM β A B Q P H R) i j|)
    infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R x0 x ≤
      K * (x0 ⬝ᵥ x0 + (n : ℝ)⁻¹ * ∑ i : Fin n, x i ⬝ᵥ x i) := by
  intro K
  have hK1 : (∑ i : dx ⊕ dx, ∑ j : dx ⊕ dx,
      |(infBarM β A0 D0 B0 A D E B Q0 Q P R0 R) i j|) ≤ K := le_max_left _ _
  have hK2 : (∑ i : dx, ∑ j : dx, |(infBreveM β A B Q P H R) i j|) ≤ K := le_max_right _ _
  have hKnn : 0 ≤ K := le_trans (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    abs_nonneg _) hK1
  have h1 := (quad_le_sum_abs_mul_dotProduct (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R)
    (Sum.elim x0 (meanField x))).trans (mul_le_mul_of_nonneg_right hK1
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  have h2 : (n : ℝ)⁻¹ * ∑ i : Fin n,
      devField x i ⬝ᵥ (infBreveM β A B Q P H R *ᵥ devField x i) ≤
      K * ((n : ℝ)⁻¹ * ∑ i : Fin n, devField x i ⬝ᵥ devField x i) := by
    rw [Finset.mul_sum, mul_left_comm K, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ((quad_le_sum_abs_mul_dotProduct _ _).trans
      (mul_le_mul_of_nonneg_right hK2 (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)))
      (by positivity)
  have horth := meanField_add_devField_dotProduct hn x
  have hsum_elim : Sum.elim x0 (meanField x) ⬝ᵥ Sum.elim x0 (meanField x) =
      x0 ⬝ᵥ x0 + meanField x ⬝ᵥ meanField x := by rw [sumElim_dotProduct_sumElim]
  rw [infStageQuadValue_def]
  calc Sum.elim x0 (meanField x) ⬝ᵥ
        (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R *ᵥ Sum.elim x0 (meanField x)) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, devField x i ⬝ᵥ (infBreveM β A B Q P H R *ᵥ devField x i)
      ≤ K * (x0 ⬝ᵥ x0 + meanField x ⬝ᵥ meanField x) +
          K * ((n : ℝ)⁻¹ * ∑ i : Fin n, devField x i ⬝ᵥ devField x i) := by
        rw [hsum_elim] at h1; linarith [h1, h2]
    _ = K * (x0 ⬝ᵥ x0 + (n : ℝ)⁻¹ * ∑ i : Fin n, x i ⬝ᵥ x i) := by rw [← mul_add, add_assoc, horth]

/-- Nonnegativity of `noiseStageTrace`. -/
theorem noiseStageTrace_nonneg [DecidableEq dx] [DecidableEq du]
    {β : ℝ} {A0 D0 : Matrix dx dx ℝ} {B0 : Matrix dx du ℝ}
    {A D E : Matrix dx dx ℝ} {B : Matrix dx du ℝ}
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ) (t : ℕ) :
    0 ≤ noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t := by
  have hMbar := (isStabilizingDARE_iff.mp (isStabilizingDARE_infBarM hw hinf)).1
  have hMbr := (isStabilizingDARE_iff.mp (isStabilizingDARE_infBreveM hw hinf)).1
  rw [noiseStageTrace_def]
  exact add_nonneg (integral_nonneg fun _ ↦ posSemidef_quad_nonneg hMbar _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ posSemidef_quad_nonneg hMbr _))

/-- Upper bound on `noiseStageTrace` in terms of primitive noise second moments. -/
theorem noiseStageTrace_le_const_mul [DecidableEq du] (hn : 1 ≤ n) (β : ℝ)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (t : ℕ) :
    let K := max (∑ i : dx ⊕ dx, ∑ j : dx ⊕ dx,
        |(infBarM β A0 D0 B0 A D E B Q0 Q P R0 R) i j|)
      (∑ i : dx, ∑ j : dx, |(infBreveM β A B Q P H R) i j|)
    noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t ≤
      K * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) + (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ) := by
  intro K
  have hw0_lp := hp.2.2.2.2.2.2.2.1 t
  have hw_lp := hp.2.2.2.2.2.2.2.2.1 t
  have hwbar_lp := memLp_sumElim hw0_lp (memLp_meanField hw_lp)
  have hdw_lp : ∀ i, MemLp (fun ω ↦ devField (fun j ↦ w t j ω) i) 2 μ := fun i ↦
    memLp_devField (x := fun ω j ↦ w t j ω) hw_lp i
  have hquad_int : Integrable (fun ω ↦ infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
      (w0 t ω) (fun i ↦ w t i ω)) μ :=
    integrable_infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R hw0_lp hw_lp
  have hrhs_int : Integrable (fun ω ↦ K * (w0 t ω ⬝ᵥ w0 t ω +
      (n : ℝ)⁻¹ * ∑ i : Fin n, w t i ω ⬝ᵥ w t i ω)) μ :=
    ((integrable_dotProduct_self_of_memLp hw0_lp).add
      ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_dotProduct_self_of_memLp (hw_lp i)).const_mul _)).const_mul K
  have hmono := integral_mono hquad_int hrhs_int fun ω ↦
    infStageQuadValue_le_const_mul hn β A0 D0 B0 A D E B Q0 Q P H R0 R (w0 t ω) (fun i ↦ w t i ω)
  have hlhs : ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
        (w0 t ω) (fun i ↦ w t i ω) ∂μ =
      noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t := by
    simp_rw [infStageQuadValue_def, noiseStageTrace_def]
    rw [integral_add (integrable_dotProduct_mulVec_of_memLp _ hwbar_lp hwbar_lp)
        ((integrable_finsetSum Finset.univ fun i _ ↦
          integrable_dotProduct_mulVec_of_memLp _ (hdw_lp i) (hdw_lp i)).const_mul _),
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        integrable_dotProduct_mulVec_of_memLp _ (hdw_lp i) (hdw_lp i)]
  have hrhs : ∫ ω, K * (w0 t ω ⬝ᵥ w0 t ω + (n : ℝ)⁻¹ * ∑ i : Fin n, w t i ω ⬝ᵥ w t i ω) ∂μ =
      K * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ) := by
    rw [integral_const_mul, integral_add (integrable_dotProduct_self_of_memLp hw0_lp)
        ((integrable_finsetSum Finset.univ fun i _ ↦
          integrable_dotProduct_self_of_memLp (hw_lp i)).const_mul _),
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        integrable_dotProduct_self_of_memLp (hw_lp i)]
  rwa [hlhs, hrhs] at hmono

/-- Summability of the discounted noise-trace series `β^(t+1) * noiseStageTrace t`. -/
theorem summable_noiseStageTrace [DecidableEq dx] [DecidableEq du] (hn : 1 ≤ n)
    {β : ℝ} (hβ : 0 < β) {A0 D0 : Matrix dx dx ℝ} {B0 : Matrix dx du ℝ}
    {A D E : Matrix dx dx ℝ} {B : Matrix dx du ℝ}
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ))) :
    Summable (fun t : ℕ ↦ β ^ (t + 1) *
      noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t) := by
  let K := max (∑ i : dx ⊕ dx, ∑ j : dx ⊕ dx,
      |(infBarM β A0 D0 B0 A D E B Q0 Q P R0 R) i j|)
    (∑ i : dx, ∑ j : dx, |(infBreveM β A B Q P H R) i j|)
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg hβ.le _)
      (noiseStageTrace_nonneg hw hinf w0 w t))
    (fun t ↦ ?_) (hw_sum.mul_left (β * K))
  have hle := noiseStageTrace_le_const_mul hn β A0 D0 B0 A D E B Q0 Q P H R0 R hp t
  rw [pow_succ']
  calc β * β ^ t * noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t
      ≤ β * β ^ t * (K * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (β * K) * (β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)) := by ring

/-- Second-moment upper bound for the discounted mean-field primitive noise vector. -/
theorem wbar_second_moment_le (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (k : ℕ) :
    let wbar (ω : Ω) : dx ⊕ dx → ℝ :=
      (√β) ^ (k + 1) • Sum.elim (w0 k ω) (meanField (fun i ↦ w k i ω))
    ∫ ω, wbar ω ⬝ᵥ wbar ω ∂μ ≤ β * (β ^ k * ((∫ ω, w0 k ω ⬝ᵥ w0 k ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w k i ω ⬝ᵥ w k i ω ∂μ)) := by
  intro wbar
  have hw0_lp := hp.2.2.2.2.2.2.2.1 k
  have hw_lp := hp.2.2.2.2.2.2.2.2.1 k
  have hwb_lp : MemLp wbar 2 μ :=
    (memLp_sumElim hw0_lp (memLp_meanField hw_lp)).const_smul ((√β) ^ (k + 1))
  have hpt : ∀ ω, wbar ω ⬝ᵥ wbar ω ≤
      β ^ (k + 1) * (w0 k ω ⬝ᵥ w0 k ω + (n : ℝ)⁻¹ * ∑ i : Fin n, w k i ω ⬝ᵥ w k i ω) := by
    intro ω
    have hsq : (√β) ^ (k + 1) * (√β) ^ (k + 1) = β ^ (k + 1) := by
      rw [← mul_pow, Real.mul_self_sqrt hβ.le]
    have hdev_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
        devField (fun r ↦ w k r ω) j ⬝ᵥ devField (fun r ↦ w k r ω) j :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hmf : meanField (fun i ↦ w k i ω) ⬝ᵥ meanField (fun i ↦ w k i ω) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, w k i ω ⬝ᵥ w k i ω := by
      linarith [meanField_add_devField_dotProduct hn (fun i ↦ w k i ω), hdev_nn]
    dsimp only [wbar]
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsq,
      sumElim_dotProduct_sumElim]
    exact mul_le_mul_of_nonneg_left (by gcongr) (pow_nonneg hβ.le _)
  have hR_int : Integrable (fun ω ↦ β ^ (k + 1) * (w0 k ω ⬝ᵥ w0 k ω +
      (n : ℝ)⁻¹ * ∑ i : Fin n, w k i ω ⬝ᵥ w k i ω)) μ :=
    ((integrable_dotProduct_self_of_memLp hw0_lp).add
      ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_dotProduct_self_of_memLp (hw_lp i)).const_mul _)).const_mul _
  have hm := integral_mono (integrable_dotProduct_self_of_memLp hwb_lp) hR_int hpt
  rw [integral_const_mul, integral_add (integrable_dotProduct_self_of_memLp hw0_lp)
      ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_dotProduct_self_of_memLp (hw_lp i)).const_mul _),
    integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_dotProduct_self_of_memLp (hw_lp i)] at hm
  rwa [pow_succ', mul_assoc] at hm

/-- Second-moment upper bound for the discounted deviation primitive noise vector of agent `i`. -/
theorem devw_second_moment_le (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) (i : Fin n) (k : ℕ) :
    let devw (ω : Ω) : dx → ℝ := (√β) ^ (k + 1) • devField (fun j ↦ w k j ω) i
    ∫ ω, devw ω ⬝ᵥ devw ω ∂μ ≤ (β * (n : ℝ)) * (β ^ k * ((∫ ω, w0 k ω ⬝ᵥ w0 k ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω, w k j ω ⬝ᵥ w k j ω ∂μ)) := by
  intro devw
  have hw0_lp := hp.2.2.2.2.2.2.2.1 k
  have hw_lp := hp.2.2.2.2.2.2.2.2.1 k
  have hdw_lp : MemLp devw 2 μ :=
    (memLp_devField (x := fun ω j ↦ w k j ω) hw_lp i).const_smul ((√β) ^ (k + 1))
  have hpt : ∀ ω, devw ω ⬝ᵥ devw ω ≤ (β * (n : ℝ)) * (β ^ k * (w0 k ω ⬝ᵥ w0 k ω +
      (n : ℝ)⁻¹ * ∑ j : Fin n, w k j ω ⬝ᵥ w k j ω)) := by
    intro ω
    have hsq : (√β) ^ (k + 1) * (√β) ^ (k + 1) = β ^ (k + 1) := by
      rw [← mul_pow, Real.mul_self_sqrt hβ.le]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have horth := meanField_add_devField_dotProduct hn (fun j ↦ w k j ω)
    have hmf_nn : 0 ≤ meanField (fun j ↦ w k j ω) ⬝ᵥ meanField (fun j ↦ w k j ω) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hsum_le : (n : ℝ)⁻¹ * ∑ j : Fin n,
        devField (fun r ↦ w k r ω) j ⬝ᵥ devField (fun r ↦ w k r ω) j ≤
        (n : ℝ)⁻¹ * ∑ j : Fin n, w k j ω ⬝ᵥ w k j ω := by linarith
    have hsingle : devField (fun j ↦ w k j ω) i ⬝ᵥ devField (fun j ↦ w k j ω) i ≤
        ∑ j : Fin n, devField (fun r ↦ w k r ω) j ⬝ᵥ devField (fun r ↦ w k r ω) j :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        (Finset.mem_univ i)
    have hdev_le : devField (fun j ↦ w k j ω) i ⬝ᵥ devField (fun j ↦ w k j ω) i ≤
        (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, w k j ω ⬝ᵥ w k j ω) :=
      calc devField (fun j ↦ w k j ω) i ⬝ᵥ devField (fun j ↦ w k j ω) i
          ≤ ∑ j : Fin n, devField (fun r ↦ w k r ω) j ⬝ᵥ devField (fun r ↦ w k r ω) j := hsingle
        _ = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n,
              devField (fun r ↦ w k r ω) j ⬝ᵥ devField (fun r ↦ w k r ω) j) := by
            rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
        _ ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, w k j ω ⬝ᵥ w k j ω) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have hw0_nn : 0 ≤ w0 k ω ⬝ᵥ w0 k ω := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    dsimp only [devw]
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsq, pow_succ']
    calc β * β ^ k * (devField (fun j ↦ w k j ω) i ⬝ᵥ devField (fun j ↦ w k j ω) i)
        ≤ β * β ^ k * ((n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, w k j ω ⬝ᵥ w k j ω)) :=
          mul_le_mul_of_nonneg_left hdev_le (by positivity)
      _ ≤ β * β ^ k * ((n : ℝ) * (w0 k ω ⬝ᵥ w0 k ω +
            (n : ℝ)⁻¹ * ∑ j : Fin n, w k j ω ⬝ᵥ w k j ω)) := by gcongr; linarith
      _ = (β * (n : ℝ)) * (β ^ k * (w0 k ω ⬝ᵥ w0 k ω +
            (n : ℝ)⁻¹ * ∑ j : Fin n, w k j ω ⬝ᵥ w k j ω)) := by ring
  have hR_int : Integrable (fun ω ↦ (β * (n : ℝ)) * (β ^ k * (w0 k ω ⬝ᵥ w0 k ω +
      (n : ℝ)⁻¹ * ∑ j : Fin n, w k j ω ⬝ᵥ w k j ω))) μ :=
    (((integrable_dotProduct_self_of_memLp hw0_lp).add
      ((integrable_finsetSum Finset.univ fun j _ ↦
        integrable_dotProduct_self_of_memLp (hw_lp j)).const_mul _)).const_mul _).const_mul _
  have hm := integral_mono (integrable_dotProduct_self_of_memLp hdw_lp) hR_int hpt
  rw [integral_const_mul, integral_const_mul, integral_add
      (integrable_dotProduct_self_of_memLp hw0_lp)
      ((integrable_finsetSum Finset.univ fun j _ ↦
        integrable_dotProduct_self_of_memLp (hw_lp j)).const_mul _),
    integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
      integrable_dotProduct_self_of_memLp (hw_lp j)] at hm
  exact hm

/-- Summability of the discounted expected stage costs for `infOptimalStrategy`. -/
theorem summable_infOptimalStrategy_cost [IsProbabilityMeasure μ] [DecidableEq dx]
    [DecidableEq du] (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ))) :
    let gopt := infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R
    Summable (fun t : ℕ ↦ β ^ t * ∫ ω, stageCost Q0 Q P H R0 R
      (decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) gopt t)
      (decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) gopt t)
      (decentralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) gopt t)
      (decentralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) gopt t) ∂μ) := by
  intro gopt
  let x0s (t : ℕ) (ω : Ω) := decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
    (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t
  let xs (t : ℕ) (ω : Ω) := decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
    (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t
  let u0s (t : ℕ) (ω : Ω) := decentralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
    (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t
  let us (t : ℕ) (ω : Ω) := decentralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
    (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
    (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t
  let Lbar := infBarGain β A0 D0 B0 A D E B R0 R (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R)
  let Lbr := infBreveGain β A B R (infBreveM β A B Q P H R)
  let zbar (t : ℕ) (ω : Ω) : dx ⊕ dx → ℝ := (√β) ^ t • Sum.elim (x0s t ω) (meanField (xs t ω))
  let wbar (t : ℕ) (ω : Ω) : dx ⊕ dx → ℝ :=
    (√β) ^ (t + 1) • Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))
  have hml : ∀ t, MemLp (x0s t) 2 μ ∧ (∀ i, MemLp (fun ω ↦ xs t ω i) 2 μ) ∧
      MemLp (u0s t) 2 μ ∧ (∀ i, MemLp (fun ω ↦ us t ω i) 2 μ) := fun t ↦
    memLp_infOptimalStrategy β A0 D0 B0 A D E B Q0 Q P H R0 R hp t
  have hzbar_lp : ∀ t, MemLp (zbar t) 2 μ := fun t ↦
    (memLp_sumElim (hml t).1 (memLp_meanField_fun (hml t).2.1)).const_smul ((√β) ^ t)
  have hwbar_lp : ∀ k, MemLp (wbar k) 2 μ := fun k ↦
    (memLp_sumElim (hp.2.2.2.2.2.2.2.1 k)
      (memLp_meanField (hp.2.2.2.2.2.2.2.2.1 k))).const_smul ((√β) ^ (k + 1))
  have hwbar_mean : ∀ k i, ∫ ω, wbar k ω i ∂μ = 0 := fun k i ↦ by
    simp only [wbar, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rcases i with i | i
    · simp_rw [Sum.elim_inl]; rw [hp.2.2.2.2.2.2.2.2.2.1 k i, mul_zero]
    · simp_rw [Sum.elim_inr]
      rw [integral_meanField_zero (hp.2.2.2.2.2.2.2.2.1 k) (hp.2.2.2.2.2.2.2.2.2.2 k) i, mul_zero]
  have hz_step : ∀ t ω, zbar (t + 1) ω =
      (√β • (augmentedA A0 D0 E A D + augmentedB B0 B * Lbar)) *ᵥ zbar t ω + 0 + wbar t ω := by
    intro t ω
    have hdyn : Sum.elim (x0s (t + 1) ω) (meanField (xs (t + 1) ω)) =
        (augmentedA A0 D0 E A D + augmentedB B0 B * Lbar) *ᵥ
          Sum.elim (x0s t ω) (meanField (xs t ω)) +
        Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω)) := by
      have hact := infOptimalStrategy_sumElim_meanField_eq hn β A0 D0 B0 A D E B Q0 Q P H R0 R
        t (x0s t ω) (xs t ω)
      dsimp only [x0s, xs]
      rw [decentralizedLeaderState_def, decentralizedFollowerState_def, centralizedLeaderState_succ,
        centralizedFollowerState_succ, sumElim_leaderStep_meanField_followerStep hn]
      have hu_eq : Sum.elim (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
            (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)
          (meanField (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
            (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)) =
          Lbar *ᵥ Sum.elim (x0s t ω) (meanField (xs t ω)) := hact
      change _ = (augmentedA A0 D0 E A D + augmentedB B0 B * Lbar) *ᵥ
          Sum.elim (x0s t ω) (meanField (xs t ω)) + _
      rw [hu_eq, add_mulVec, mulVec_mulVec]; rfl
    dsimp only [zbar, wbar]
    rw [hdyn, smul_add, add_zero, pow_succ, mul_smul, smul_mulVec, mulVec_smul, smul_smul,
      smul_smul, mul_comm (√β) ((√β) ^ t)]
  have hwbar_sum : Summable (fun k ↦ ∫ ω, wbar k ω ⬝ᵥ wbar k ω ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (fun k ↦ wbar_second_moment_le hn hβ hp k) (hw_sum.mul_left β)
  have hzbar_sum : Summable (fun t ↦ ∫ ω, zbar t ω ⬝ᵥ zbar t ω ∂μ) :=
    summable_of_schur_trajectory hp (isSchurStable_closedLoop_infBarGain hβ hw hinf) zbar
      (fun _ _ ↦ 0) wbar (fun k p ↦ (√β) ^ (k + 1) • Sum.elim p.1 (meanField p.2))
      (fun k ↦ (measurable_sumElim.comp
        (measurable_fst.prodMk (measurable_meanField.comp measurable_snd))).const_smul
          ((√β) ^ (k + 1)))
      (fun k ω ↦ by cases k <;> rfl) hzbar_lp (fun _ ↦ MemLp.zero) hwbar_lp hwbar_mean hz_step
      (by simp) hwbar_sum
  have hdev_sum : ∀ i : Fin n, Summable (fun t ↦ ∫ ω, ((√β) ^ t • devField (xs t ω) i) ⬝ᵥ
      ((√β) ^ t • devField (xs t ω) i) ∂μ) := fun i ↦ by
    let devx (t : ℕ) (ω : Ω) : dx → ℝ := (√β) ^ t • devField (xs t ω) i
    let devw (t : ℕ) (ω : Ω) : dx → ℝ := (√β) ^ (t + 1) • devField (fun j ↦ w t j ω) i
    have hdx_lp : ∀ t, MemLp (devx t) 2 μ := fun t ↦
      (memLp_devField (hml t).2.1 i).const_smul ((√β) ^ t)
    have hdw_lp : ∀ k, MemLp (devw k) 2 μ := fun k ↦
      (memLp_devField (x := fun ω j ↦ w k j ω) (hp.2.2.2.2.2.2.2.2.1 k) i).const_smul
        ((√β) ^ (k + 1))
    have hdw_mean : ∀ k c, ∫ ω, devw k ω c ∂μ = 0 := fun k c ↦ by
      simp only [devw, Pi.smul_apply, smul_eq_mul, integral_const_mul]
      rw [integral_devField_zero (hp.2.2.2.2.2.2.2.2.1 k) (hp.2.2.2.2.2.2.2.2.2.2 k) i c,
        mul_zero]
    have hdx_step : ∀ t ω, devx (t + 1) ω =
        (√β • (A + B * Lbr)) *ᵥ devx t ω + 0 + devw t ω := fun t ω ↦ by
      have hdyn : devField (xs (t + 1) ω) i =
          (A + B * Lbr) *ᵥ devField (xs t ω) i + devField (fun j ↦ w t j ω) i := by
        have hact := infOptimalStrategy_devField_eq hn β A0 D0 B0 A D E B Q0 Q P H R0 R
          t (x0s t ω) (xs t ω) i
        dsimp only [x0s, xs]
        rw [decentralizedFollowerState_def, centralizedFollowerState_succ, devField_followerStep hn]
        have hu_eq : devField (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
            (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) gopt.toCentralized t) i =
            Lbr *ᵥ devField (xs t ω) i := hact
        change _ = (A + B * Lbr) *ᵥ devField (xs t ω) i + _
        rw [hu_eq, add_mulVec, mulVec_mulVec]; rfl
      dsimp only [devx, devw]
      rw [hdyn, smul_add, add_zero, pow_succ, mul_smul, smul_mulVec, mulVec_smul, smul_smul,
        smul_smul, mul_comm (√β) ((√β) ^ t)]
    have hdw_sum : Summable (fun k ↦ ∫ ω, devw k ω ⬝ᵥ devw k ω ∂μ) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        (fun k ↦ devw_second_moment_le hn hβ hp i k) (hw_sum.mul_left (β * (n : ℝ)))
    exact summable_of_schur_trajectory hp (isSchurStable_closedLoop_infBreveGain hβ hw hinf) devx
      (fun _ _ ↦ 0) devw (fun k p ↦ (√β) ^ (k + 1) • (p.2 i - meanField p.2))
      (fun k ↦ (((measurable_pi_apply i).comp measurable_snd).sub
        (measurable_meanField.comp measurable_snd)).const_smul ((√β) ^ (k + 1)))
      (fun k ω ↦ by cases k <;> rfl) hdx_lp (fun _ ↦ MemLp.zero) hdw_lp hdw_mean hdx_step
      (by simp) hdw_sum
  let Qb := augmentedQ Q0 Q P
  let Rb := augmentedR R0 R
  let K_zb := (∑ a : dx ⊕ dx, ∑ b : dx ⊕ dx, |Qb a b|) +
    (∑ a : dx ⊕ dx, ∑ b : dx ⊕ dx, |(Lbarᵀ * Rb * Lbar) a b|)
  let K_dx := (∑ a : dx, ∑ b : dx, |(Q + P + H) a b|) +
    (∑ a : dx, ∑ b : dx, |(Lbrᵀ * R * Lbr) a b|)
  let K_all := max K_zb ((n : ℝ)⁻¹ * K_dx)
  have hsum_all : Summable (fun t ↦ (∫ ω, zbar t ω ⬝ᵥ zbar t ω ∂μ) +
      ∑ i : Fin n, ∫ ω, ((√β) ^ t • devField (xs t ω) i) ⬝ᵥ
        ((√β) ^ t • devField (xs t ω) i) ∂μ) :=
    hzbar_sum.add (summable_sum fun i _ ↦ hdev_sum i)
  refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hβ.le _)
    (integral_nonneg fun _ ↦ stageCost_nonneg hn hw _ _ _ _)) (fun t ↦ ?_)
    (hsum_all.mul_left K_all)
  have hsc_int : Integrable (fun ω ↦ stageCost Q0 Q P H R0 R
      (x0s t ω) (xs t ω) (u0s t ω) (us t ω)) μ :=
    integrable_stageCost_of_memLp_actions (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
      (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
      (fun _ ↦ R0) (fun _ ↦ R) hp gopt.toCentralized (t + 1) (fun s _ ↦ ⟨(hml s).2.2.1,
        (hml s).2.2.2⟩) t (Nat.lt_succ_self t)
  have hzb_int : Integrable (fun ω ↦ zbar t ω ⬝ᵥ zbar t ω) μ :=
    integrable_dotProduct_self_of_memLp (hzbar_lp t)
  have hdx_int : ∀ i, Integrable (fun ω ↦ ((√β) ^ t • devField (xs t ω) i) ⬝ᵥ
      ((√β) ^ t • devField (xs t ω) i)) μ := fun i ↦
    integrable_dotProduct_self_of_memLp ((memLp_devField (hml t).2.1 i).const_smul ((√β) ^ t))
  have hpt : ∀ ω, β ^ t * stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ≤
      K_all * (zbar t ω ⬝ᵥ zbar t ω + ∑ i : Fin n, ((√β) ^ t • devField (xs t ω) i) ⬝ᵥ
        ((√β) ^ t • devField (xs t ω) i)) := fun ω ↦ by
    have hdec := stageCost_eq_decoupled (Q0 := Q0) (R0 := R0) hn hw.2.2.1 hw.2.2.2.1
      hw.2.2.2.2.1 hw.2.2.2.2.2.1 (x0s t ω) (xs t ω) (u0s t ω) (us t ω)
    have hact_b := infOptimalStrategy_sumElim_meanField_eq hn β A0 D0 B0 A D E B Q0 Q P H R0 R
      t (x0s t ω) (xs t ω)
    have hact_d : ∀ i, devField (us t ω) i = Lbr *ᵥ devField (xs t ω) i := fun i ↦
      infOptimalStrategy_devField_eq hn β A0 D0 B0 A D E B Q0 Q P H R0 R t (x0s t ω) (xs t ω) i
    have hbt : (√β) ^ t * (√β) ^ t = β ^ t := by rw [← mul_pow, Real.mul_self_sqrt hβ.le]
    have hzb_dot : zbar t ω ⬝ᵥ zbar t ω =
        β ^ t * (Sum.elim (x0s t ω) (meanField (xs t ω)) ⬝ᵥ
          Sum.elim (x0s t ω) (meanField (xs t ω))) := by
      dsimp only [zbar]
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hbt]
    have hdx_dot : ∀ i, ((√β) ^ t • devField (xs t ω) i) ⬝ᵥ
          ((√β) ^ t • devField (xs t ω) i) =
        β ^ t * (devField (xs t ω) i ⬝ᵥ devField (xs t ω) i) := fun i ↦ by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hbt]
    have hbar_le : Sum.elim (x0s t ω) (meanField (xs t ω)) ⬝ᵥ
          (Qb *ᵥ Sum.elim (x0s t ω) (meanField (xs t ω))) +
        Sum.elim (u0s t ω) (meanField (us t ω)) ⬝ᵥ
          (Rb *ᵥ Sum.elim (u0s t ω) (meanField (us t ω))) ≤
        K_zb * (Sum.elim (x0s t ω) (meanField (xs t ω)) ⬝ᵥ
          Sum.elim (x0s t ω) (meanField (xs t ω))) := by
      have hu_eq : Sum.elim (u0s t ω) (meanField (us t ω)) =
          Lbar *ᵥ Sum.elim (x0s t ω) (meanField (xs t ω)) := hact_b
      rw [hu_eq, mulVec_dotProduct_mul_mulVec Lbar Rb _]
      linarith [quad_le_sum_abs_mul_dotProduct Qb (Sum.elim (x0s t ω) (meanField (xs t ω))),
        quad_le_sum_abs_mul_dotProduct (Lbarᵀ * Rb * Lbar)
          (Sum.elim (x0s t ω) (meanField (xs t ω)))]
    have hdev_le : ∀ i, devField (xs t ω) i ⬝ᵥ ((Q + P + H) *ᵥ devField (xs t ω) i) +
        devField (us t ω) i ⬝ᵥ (R *ᵥ devField (us t ω) i) ≤
        K_dx * (devField (xs t ω) i ⬝ᵥ devField (xs t ω) i) := fun i ↦ by
      rw [hact_d i, mulVec_dotProduct_mul_mulVec Lbr R _]
      linarith [quad_le_sum_abs_mul_dotProduct (Q + P + H) (devField (xs t ω) i),
        quad_le_sum_abs_mul_dotProduct (Lbrᵀ * R * Lbr) (devField (xs t ω) i)]
    have hK1 : K_zb ≤ K_all := le_max_left _ _
    have hK2 : (n : ℝ)⁻¹ * K_dx ≤ K_all := le_max_right _ _
    rw [hdec]
    calc β ^ t * (Sum.elim (x0s t ω) (meanField (xs t ω)) ⬝ᵥ
            (Qb *ᵥ Sum.elim (x0s t ω) (meanField (xs t ω))) +
          Sum.elim (u0s t ω) (meanField (us t ω)) ⬝ᵥ
            (Rb *ᵥ Sum.elim (u0s t ω) (meanField (us t ω))) +
          (n : ℝ)⁻¹ * ∑ i : Fin n, (devField (xs t ω) i ⬝ᵥ ((Q + P + H) *ᵥ devField (xs t ω) i) +
            devField (us t ω) i ⬝ᵥ (R *ᵥ devField (us t ω) i)))
        ≤ β ^ t * (K_zb * (Sum.elim (x0s t ω) (meanField (xs t ω)) ⬝ᵥ
              Sum.elim (x0s t ω) (meanField (xs t ω))) +
            (n : ℝ)⁻¹ * ∑ i : Fin n, K_dx * (devField (xs t ω) i ⬝ᵥ devField (xs t ω) i)) := by
          gcongr with i _; exact hdev_le i
      _ = K_zb * (zbar t ω ⬝ᵥ zbar t ω) + ((n : ℝ)⁻¹ * K_dx) * ∑ i : Fin n,
            ((√β) ^ t • devField (xs t ω) i) ⬝ᵥ ((√β) ^ t • devField (xs t ω) i) := by
          rw [hzb_dot]; simp_rw [hdx_dot, ← Finset.mul_sum]; ring
      _ ≤ K_all * (zbar t ω ⬝ᵥ zbar t ω + ∑ i : Fin n,
            ((√β) ^ t • devField (xs t ω) i) ⬝ᵥ ((√β) ^ t • devField (xs t ω) i)) :=
          (add_le_add
            (mul_le_mul_of_nonneg_right hK1 (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
            (mul_le_mul_of_nonneg_right hK2
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))).trans_eq
            (mul_add _ _ _).symm
  have hm := integral_mono (hsc_int.const_mul (β ^ t))
    ((hzb_int.add (integrable_finsetSum Finset.univ fun i _ ↦ hdx_int i)).const_mul K_all) hpt
  rw [integral_const_mul, integral_const_mul] at hm
  change β ^ t * ∫ ω, stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ ≤
    K_all * ∫ ω, zbar t ω ⬝ᵥ zbar t ω +
      ∑ i : Fin n, ((√β) ^ t • devField (xs t ω) i) ⬝ᵥ
        ((√β) ^ t • devField (xs t ω) i) ∂μ at hm
  rw [integral_add hzb_int (integrable_finsetSum Finset.univ fun i _ ↦ hdx_int i),
    integral_finsetSum Finset.univ fun i _ ↦ hdx_int i] at hm
  exact hm

/-- Finiteness of the ENNReal discounted cost for `infOptimalStrategy`. -/
theorem decentralizedInfiniteCostENNReal_infOptimalStrategy_ne_top [IsProbabilityMeasure μ]
    [DecidableEq dx] [DecidableEq du] (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ))) :
    decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
      (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) ≠ ⊤ := by
  let gopt := infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R
  have hsum := summable_infOptimalStrategy_cost hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf
    hw_sum
  have hml : ∀ t, MemLp (fun ω ↦ decentralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t) 2 μ ∧
      ∀ i, MemLp (fun ω ↦ decentralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t i) 2 μ := fun t ↦
    ⟨(memLp_infOptimalStrategy β A0 D0 B0 A D E B Q0 Q P H R0 R hp t).2.2.1,
     (memLp_infOptimalStrategy β A0 D0 B0 A D E B Q0 Q P H R0 R hp t).2.2.2⟩
  let sc (t : ℕ) (ω : Ω) : ℝ := stageCost Q0 Q P H R0 R
    (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) gopt.toCentralized t)
    (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) gopt.toCentralized t)
    (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
      (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) gopt.toCentralized t)
    (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
      (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
      (fun s i ↦ w s i ω) gopt.toCentralized t)
  have hint : ∀ t, Integrable (sc t) μ := fun t ↦
    integrable_stageCost_of_memLp_actions (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
      (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
      (fun _ ↦ R0) (fun _ ↦ R) hp gopt.toCentralized (t + 1) (fun s _ ↦ hml s) t
      (Nat.lt_succ_self t)
  have hmeas : ∀ t : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal (β ^ t * sc t ω)) μ := fun t ↦
    ((hint t).aestronglyMeasurable.aemeasurable.const_mul (β ^ t)).ennreal_ofReal
  rw [decentralizedInfiniteCostENNReal_def, centralizedInfiniteCostENNReal_def]
  change (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (β ^ t * sc t ω) ∂μ) ≠ ⊤
  rw [lintegral_tsum hmeas]
  have heq : ∀ t, ∫⁻ ω, ENNReal.ofReal (β ^ t * sc t ω) ∂μ =
      ENNReal.ofReal (β ^ t * ∫ ω, sc t ω ∂μ) := fun t ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint t).const_mul (β ^ t))
      (ae_of_all _ fun _ ↦ mul_nonneg (pow_nonneg hβ.le _) (stageCost_nonneg hn hw _ _ _ _)),
      integral_const_mul]
  simp_rw [heq]
  exact hsum.tsum_ofReal_ne_top

section
open scoped MatrixOrder

/-- Detectable Schur-stable trajectory second-moment bound relative to stage costs and primitive
noise second moments. -/
theorem schur_detectable_stageCost_bound [IsProbabilityMeasure μ]
    {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] {β : ℝ} (hβ : 0 < β)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (A_mat : Matrix d d ℝ) (B_mat : Matrix d m ℝ)
    {Q_mat : Matrix d d ℝ} {R_mat : Matrix m m ℝ} {L_obs : Matrix d d ℝ}
    (hQ : Q_mat.PosSemidef) (hR : R_mat.PosDef)
    (hSchur : (√β • A_mat - L_obs * CFC.sqrt Q_mat).IsSchurStable)
    (z w_sys : ℕ → Ω → d → ℝ) (v : ℕ → Ω → m → ℝ) (sc : ℕ → Ω → ℝ)
    (φ : ℕ → ((dx → ℝ) × (Fin n → dx → ℝ)) → d → ℝ) (hφ : ∀ k, Measurable (φ k))
    (hw_eq : ∀ k ω, w_sys k ω = φ k (primitiveSlice x0_init x_init w0 w (some k) ω))
    (hz_lp : ∀ t, MemLp (z t) 2 μ) (hv_lp : ∀ t, MemLp (v t) 2 μ)
    (hw_lp : ∀ k, MemLp (w_sys k) 2 μ) (hw_mean : ∀ k c, ∫ ω, w_sys k ω c ∂μ = 0)
    (hdyn : ∀ t ω, z (t + 1) ω = A_mat *ᵥ z t ω + B_mat *ᵥ v t ω + w_sys t ω)
    (hsc_int : ∀ k, Integrable (sc k) μ)
    (α Cw : ℝ) (hα : 0 ≤ α)
    (hsc_le : ∀ k ω, z k ω ⬝ᵥ (Q_mat *ᵥ z k ω) + v k ω ⬝ᵥ (R_mat *ᵥ v k ω) ≤ α * sc k ω)
    (hw_le : ∀ k, ∫ ω, ((√β) ^ (k + 1) • w_sys k ω) ⬝ᵥ ((√β) ^ (k + 1) • w_sys k ω) ∂μ ≤
      Cw * (β ^ k * ((∫ ω, w0 k ω ⬝ᵥ w0 k ω ∂μ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w k i ω ⬝ᵥ w k i ω ∂μ))) (hCw : 0 ≤ Cw) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ N : ℕ,
      ∑ T ∈ Finset.range N, β ^ T * ∫ ω, z T ω ⬝ᵥ z T ω ∂μ ≤
        C0 + C1 * (∑ k ∈ Finset.range N, β ^ k * ∫ ω, sc k ω ∂μ) +
        C2 * (∑ k ∈ Finset.range N, β ^ k * ((∫ ω, w0 k ω ⬝ᵥ w0 k ω ∂μ) +
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w k i ω ⬝ᵥ w k i ω ∂μ)) := by
  classical
  obtain ⟨cR, hcR, hcoercR⟩ := exists_pos_mul_dotProduct_le_of_posDef hR
  let C_mat := CFC.sqrt Q_mat
  have hC_sq : C_matᵀ * C_mat = Q_mat := by
    have hsymm : C_matᵀ = C_mat := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q_mat)).isHermitian.eq
    calc C_matᵀ * C_mat = C_mat * C_matᵀ := by rw [hsymm]
      _ = Q_mat := hQ.sqrt_mul_transpose_sqrt
  let zs (t : ℕ) (ω : Ω) : d → ℝ := (√β) ^ t • z t ω
  let ds (t : ℕ) (ω : Ω) : d → ℝ :=
    L_obs *ᵥ ((√β) ^ t • (C_mat *ᵥ z t ω)) + (√β) ^ (t + 1) • (B_mat *ᵥ v t ω)
  let ws (t : ℕ) (ω : Ω) : d → ℝ := (√β) ^ (t + 1) • w_sys t ω
  have hzs_lp : ∀ t, MemLp (zs t) 2 μ := fun t ↦ (hz_lp t).const_smul ((√β) ^ t)
  have hds_lp : ∀ t, MemLp (ds t) 2 μ := fun t ↦
    (memLp_matrix_mulVec L_obs ((memLp_matrix_mulVec C_mat (hz_lp t)).const_smul ((√β) ^ t))).add
      ((memLp_matrix_mulVec B_mat (hv_lp t)).const_smul ((√β) ^ (t + 1)))
  have hws_lp : ∀ k, MemLp (ws k) 2 μ := fun k ↦ (hw_lp k).const_smul ((√β) ^ (k + 1))
  have hws_mean : ∀ k c, ∫ ω, ws k ω c ∂μ = 0 := fun k c ↦ by
    simp only [ws, Pi.smul_apply, smul_eq_mul, integral_const_mul, hw_mean k c, mul_zero]
  have hstep : ∀ t ω, zs (t + 1) ω =
      (√β • A_mat - L_obs * C_mat) *ᵥ zs t ω + ds t ω + ws t ω := fun t ω ↦ by
    have hLC : (L_obs * C_mat) *ᵥ zs t ω = L_obs *ᵥ ((√β) ^ t • (C_mat *ᵥ z t ω)) := by
      dsimp only [zs]; rw [mulVec_smul, ← mulVec_mulVec, ← mulVec_smul]
    have hA : (√β • A_mat - L_obs * C_mat) *ᵥ zs t ω +
          L_obs *ᵥ ((√β) ^ t • (C_mat *ᵥ z t ω)) =
        (√β) ^ (t + 1) • (A_mat *ᵥ z t ω) := by
      dsimp only [zs] at hLC ⊢
      rw [sub_mulVec, hLC, sub_add_cancel, mulVec_smul, smul_mulVec, smul_smul, ← pow_succ]
    calc zs (t + 1) ω
        = (√β) ^ (t + 1) • (A_mat *ᵥ z t ω) + (√β) ^ (t + 1) • (B_mat *ᵥ v t ω) + ws t ω := by
          dsimp only [zs, ws]; rw [hdyn t ω, smul_add, smul_add]
      _ = (√β • A_mat - L_obs * C_mat) *ᵥ zs t ω + ds t ω + ws t ω := by
          dsimp only [ds]; rw [← hA]; abel
  obtain ⟨M, _, γ, ⟨hγ0, hγ1⟩, _, hschur⟩ := schur_trajectory_second_moment_bounds hp hSchur zs ds
    ws (fun k p ↦ (√β) ^ (k + 1) • φ k p) (fun k ↦ (hφ k).const_smul ((√β) ^ (k + 1)))
    (fun k ω ↦ by simp only [ws, hw_eq k ω]) hzs_lp hds_lp hws_lp hws_mean hstep
  let KL := ∑ a : d, ∑ b : d, |(L_obsᵀ * L_obs) a b|
  let KB := ∑ a : m, ∑ b : m, |(B_matᵀ * B_mat) a b|
  let Kd := α * max (2 * KL) (2 * β * KB * cR⁻¹)
  have hK_nn : 0 ≤ max (2 * KL) (2 * β * KB * cR⁻¹) := le_trans (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (le_max_left _ _)
  have hd_le : ∀ k, ∫ ω, ds k ω ⬝ᵥ ds k ω ∂μ ≤ Kd * (β ^ k * ∫ ω, sc k ω ∂μ) := fun k ↦ by
    have hpt : ∀ ω, ds k ω ⬝ᵥ ds k ω ≤ Kd * (β ^ k * sc k ω) := fun ω ↦ by
      have hbt : (√β) ^ k * (√β) ^ k = β ^ k := by rw [← mul_pow, Real.mul_self_sqrt hβ.le]
      have hbt1 : (√β) ^ (k + 1) * (√β) ^ (k + 1) = β * β ^ k := by
        rw [← mul_pow, Real.mul_self_sqrt hβ.le, pow_succ']
      have h1 : (L_obs *ᵥ ((√β) ^ k • (C_mat *ᵥ z k ω))) ⬝ᵥ
            (L_obs *ᵥ ((√β) ^ k • (C_mat *ᵥ z k ω))) ≤
          KL * (β ^ k * (z k ω ⬝ᵥ (Q_mat *ᵥ z k ω))) := by
        refine (mulVec_dotProduct_mulVec_le L_obs _).trans_eq ?_
        dsimp only [KL]
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← mul_assoc ((√β) ^ k), hbt, mulVec_dotProduct_self_eq, hC_sq]
      have h2 : ((√β) ^ (k + 1) • (B_mat *ᵥ v k ω)) ⬝ᵥ
            ((√β) ^ (k + 1) • (B_mat *ᵥ v k ω)) ≤
          (β * KB * cR⁻¹) * (β ^ k * (v k ω ⬝ᵥ (R_mat *ᵥ v k ω))) := by
        have hv : v k ω ⬝ᵥ v k ω ≤ cR⁻¹ * (v k ω ⬝ᵥ (R_mat *ᵥ v k ω)) := by
          calc v k ω ⬝ᵥ v k ω = cR⁻¹ * (cR * (v k ω ⬝ᵥ v k ω)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hcR.ne', one_mul]
            _ ≤ cR⁻¹ * (v k ω ⬝ᵥ (R_mat *ᵥ v k ω)) :=
                mul_le_mul_of_nonneg_left (hcoercR _) (by positivity)
        have hm : (B_mat *ᵥ v k ω) ⬝ᵥ (B_mat *ᵥ v k ω) ≤
            KB * (cR⁻¹ * (v k ω ⬝ᵥ (R_mat *ᵥ v k ω))) :=
          (mulVec_dotProduct_mulVec_le B_mat _).trans (mul_le_mul_of_nonneg_left hv
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hbt1]
        calc β * β ^ k * ((B_mat *ᵥ v k ω) ⬝ᵥ (B_mat *ᵥ v k ω))
            ≤ β * β ^ k * (KB * (cR⁻¹ * (v k ω ⬝ᵥ (R_mat *ᵥ v k ω)))) :=
              mul_le_mul_of_nonneg_left hm (by positivity)
          _ = (β * KB * cR⁻¹) * (β ^ k * (v k ω ⬝ᵥ (R_mat *ᵥ v k ω))) := by ring
      have hq_nn : 0 ≤ z k ω ⬝ᵥ (Q_mat *ᵥ z k ω) := posSemidef_quad_nonneg hQ _
      have hr_nn : 0 ≤ v k ω ⬝ᵥ (R_mat *ᵥ v k ω) := posSemidef_quad_nonneg hR.posSemidef _
      let K_i := max (2 * KL) (2 * β * KB * cR⁻¹)
      have h1_le : 2 * (KL * (β ^ k * (z k ω ⬝ᵥ (Q_mat *ᵥ z k ω)))) ≤
          K_i * (β ^ k * (z k ω ⬝ᵥ (Q_mat *ᵥ z k ω))) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hβ.le _) hq_nn)
        dsimp only [K_i]; exact le_max_left _ _
      have h2_le : 2 * ((β * KB * cR⁻¹) * (β ^ k * (v k ω ⬝ᵥ (R_mat *ᵥ v k ω)))) ≤
          K_i * (β ^ k * (v k ω ⬝ᵥ (R_mat *ᵥ v k ω))) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hβ.le _) hr_nn)
        dsimp only [K_i]; linarith [le_max_right (2 * KL) (2 * β * KB * cR⁻¹)]
      calc ds k ω ⬝ᵥ ds k ω
          ≤ 2 * ((L_obs *ᵥ ((√β) ^ k • (C_mat *ᵥ z k ω))) ⬝ᵥ
                (L_obs *ᵥ ((√β) ^ k • (C_mat *ᵥ z k ω)))) +
              2 * (((√β) ^ (k + 1) • (B_mat *ᵥ v k ω)) ⬝ᵥ
                ((√β) ^ (k + 1) • (B_mat *ᵥ v k ω))) := add_dotProduct_add_le_two_mul _ _
        _ ≤ 2 * (KL * (β ^ k * (z k ω ⬝ᵥ (Q_mat *ᵥ z k ω)))) +
              2 * ((β * KB * cR⁻¹) * (β ^ k * (v k ω ⬝ᵥ (R_mat *ᵥ v k ω)))) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ K_i * (β ^ k * (z k ω ⬝ᵥ (Q_mat *ᵥ z k ω))) +
              K_i * (β ^ k * (v k ω ⬝ᵥ (R_mat *ᵥ v k ω))) := add_le_add h1_le h2_le
        _ ≤ Kd * (β ^ k * sc k ω) := by
            have hsc_b := mul_le_mul_of_nonneg_left (hsc_le k ω) (pow_nonneg hβ.le k)
            calc K_i * (β ^ k * (z k ω ⬝ᵥ (Q_mat *ᵥ z k ω))) +
                  K_i * (β ^ k * (v k ω ⬝ᵥ (R_mat *ᵥ v k ω)))
                = K_i * (β ^ k * (z k ω ⬝ᵥ (Q_mat *ᵥ z k ω) + v k ω ⬝ᵥ (R_mat *ᵥ v k ω))) := by
                  ring
              _ ≤ K_i * (β ^ k * (α * sc k ω)) := mul_le_mul_of_nonneg_left hsc_b hK_nn
              _ = Kd * (β ^ k * sc k ω) := by dsimp only [Kd, K_i]; ring
    have hm := integral_mono (integrable_dotProduct_self_of_memLp (hds_lp k))
      (((hsc_int k).const_mul (β ^ k)).const_mul Kd) hpt
    rwa [integral_const_mul, integral_const_mul] at hm
  refine ⟨4 * M ^ 2 * (1 - γ)⁻¹ * ∫ ω, zs 0 ω ⬝ᵥ zs 0 ω ∂μ,
      4 * M ^ 2 * (1 - γ)⁻¹ ^ 2 * Kd, 2 * M ^ 2 * (1 - γ)⁻¹ * Cw,
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _),
      mul_nonneg (by positivity) (mul_nonneg hα hK_nn), by positivity, fun N ↦ ?_⟩
  have hzeq : ∀ T, β ^ T * ∫ ω, z T ω ⬝ᵥ z T ω ∂μ = ∫ ω, zs T ω ⬝ᵥ zs T ω ∂μ := fun T ↦ by
    have hsq : ∀ ω, zs T ω ⬝ᵥ zs T ω = β ^ T * (z T ω ⬝ᵥ z T ω) := fun ω ↦ by
      dsimp only [zs]; rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← mul_pow, Real.mul_self_sqrt hβ.le]
    simp_rw [hsq, integral_const_mul]
  have hsum_d : ∑ k ∈ Finset.range N, ∫ ω, ds k ω ⬝ᵥ ds k ω ∂μ ≤
      Kd * ∑ k ∈ Finset.range N, β ^ k * ∫ ω, sc k ω ∂μ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hd_le k
  have hsum_w : ∑ k ∈ Finset.range N, ∫ ω, ws k ω ⬝ᵥ ws k ω ∂μ ≤
      Cw * ∑ k ∈ Finset.range N, β ^ k * ((∫ ω, w0 k ω ⬝ᵥ w0 k ω ∂μ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w k i ω ⬝ᵥ w k i ω ∂μ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hw_le k
  simp_rw [hzeq]
  calc ∑ T ∈ Finset.range N, ∫ ω, zs T ω ⬝ᵥ zs T ω ∂μ
      ≤ 4 * M ^ 2 * (1 - γ)⁻¹ * ∫ ω, zs 0 ω ⬝ᵥ zs 0 ω ∂μ +
          4 * M ^ 2 * (1 - γ)⁻¹ ^ 2 * ∑ k ∈ Finset.range N, ∫ ω, ds k ω ⬝ᵥ ds k ω ∂μ +
          2 * M ^ 2 * (1 - γ)⁻¹ * ∑ k ∈ Finset.range N, ∫ ω, ws k ω ⬝ᵥ ws k ω ∂μ :=
        hschur N
    _ ≤ _ := by
        have ha := mul_le_mul_of_nonneg_left hsum_d (by positivity : 0 ≤ 4 * M ^ 2 * (1 - γ)⁻¹ ^ 2)
        have hb := mul_le_mul_of_nonneg_left hsum_w (by positivity : 0 ≤ 2 * M ^ 2 * (1 - γ)⁻¹)
        linarith
end

end TrajectoryStabilityAndBounds

end Papers.arxiv_2012_00239
