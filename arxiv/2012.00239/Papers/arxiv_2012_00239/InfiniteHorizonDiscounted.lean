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

public import Papers.arxiv_2012_00239.InfiniteHorizonOptimality

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Infinite-Horizon Discounted and Summable-Noise Optimal Control

Complete optimality and almost-everywhere trajectory uniqueness for the stationary distributed
feedback strategy `infOptimalStrategy` of Arabneydi, Baharloo, and Aghdam (2020) in the discounted
and summable-noise regime ($0 < \beta$) under standard Lean axioms. Discrete time stages are
zero-indexed in `ℕ`.

## Main declarations

- Detectability moment bounds & transversality: `sum_range_discounted_infStageQuadValue_le`,
  `summable_discounted_infStageQuadValue`, `tendsto_discounted_infStageQuadValue_zero`.
- Infinite-horizon value & completion of squares: `infOptimalValue_nonneg`,
  `centralizedInfiniteCost_eq_completion_of_squares`,
  `decentralizedInfiniteCost_infOptimalStrategy`,
  `decentralizedInfiniteCostENNReal_infOptimalStrategy`.
- Optimality over centralized & decentralized strategies: `infOptimalStrategy_le_centralized_real`,
  `infOptimalStrategy_le_centralized`, `infOptimalStrategy_le_decentralized`,
  `infOptimalStrategy_le_decentralized_real`, and bounded-noise specializations
  `decentralizedInfiniteCost_infOptimalStrategy_of_bounded`,
  `decentralizedInfiniteCostENNReal_infOptimalStrategy_of_bounded`,
  `infOptimalStrategy_le_centralized_of_bounded`, `infOptimalStrategy_le_decentralized_of_bounded`
  for $\beta \in (0, 1)$.
- Almost-everywhere uniqueness along trajectories: `centralizedInfiniteCostENNReal_eq_optimal_iff`,
  `decentralizedInfiniteCostENNReal_eq_optimal_iff`, `infOptimal_state_ae_eq_of_cost_eq`.

## Source correspondence

From `final1.tex` (`arXiv:2012.00239v1`, Section IV `\ref{sec:inf}`):
- Theorem 2 (`\ref{thm:inf}`), discounted / summable-noise regime ($0 < \beta$):
  `centralizedInfiniteCost_eq_completion_of_squares`,
  `decentralizedInfiniteCost_infOptimalStrategy`,
  `decentralizedInfiniteCostENNReal_infOptimalStrategy`, `infOptimalStrategy_le_centralized`,
  `infOptimalStrategy_le_decentralized`, `centralizedInfiniteCostENNReal_eq_optimal_iff`,
  `decentralizedInfiniteCostENNReal_eq_optimal_iff`, `infOptimal_state_ae_eq_of_cost_eq`.

## Formalization Notes

- Infinite-horizon optimality requires the repaired detectability condition
  `IsRepairedInfiniteAssumptions` (using $(Q + P + H)^{1/2}$ instead of $Q^{1/2}$) and summable
  discounted noise second moments (which holds automatically for $\beta \in (0, 1)$ under uniformly
  bounded noise second moments).
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2012_00239

section PrivateDiscountedHelpers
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

private lemma integrable_dotProduct_self_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : Type*} [Fintype d] {f : Ω → d → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ f ω ⬝ᵥ f ω) μ := by
  classical
  simpa using integrable_dotProduct_mulVec_of_memLp (1 : Matrix d d ℝ) hf hf

private lemma integrable_infStageQuadValue' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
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

private lemma integrable_infStageGap' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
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

private lemma integral_infStageQuadValue_init {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]
    (β : ℝ) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ)
    (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w) :
    ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0_init ω) (fun i ↦ x_init i ω) ∂μ =
      (∫ ω, Sum.elim (x0_init ω) (meanField (fun i ↦ x_init i ω)) ⬝ᵥ
          (infBarM β A0 D0 B0 A D E B Q0 Q P R0 R *ᵥ
            Sum.elim (x0_init ω) (meanField (fun i ↦ x_init i ω))) ∂μ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, devField (fun j ↦ x_init j ω) i ⬝ᵥ
          (infBreveM β A B Q P H R *ᵥ devField (fun j ↦ x_init j ω) i) ∂μ := by
  have hx0_lp := hp.2.2.2.2.2.1
  have hx_lp := hp.2.2.2.2.2.2.1
  have hbar_lp := memLp_sumElim hx0_lp (memLp_meanField hx_lp)
  have hdev_lp : ∀ i, MemLp (fun ω ↦ devField (fun j ↦ x_init j ω) i) 2 μ := fun i ↦
    memLp_devField (x := fun ω j ↦ x_init j ω) hx_lp i
  simp_rw [infStageQuadValue_def]
  rw [integral_add (integrable_dotProduct_mulVec_of_memLp _ hbar_lp hbar_lp)
      ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_dotProduct_mulVec_of_memLp _ (hdev_lp i) (hdev_lp i)).const_mul _),
    integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_dotProduct_mulVec_of_memLp _ (hdev_lp i) (hdev_lp i)]

private lemma state_ae_eq_of_action_ae_eq_inf {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {dx du : Type*} [Fintype dx] [Fintype du] {μ : Measure Ω}
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ)
    (g₁ g₂ : CentralizedStrategy n dx du)
    (hact : ∀ t : ℕ,
      (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₁ t) =ᵐ[μ]
        (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₂ t) ∧
      ∀ i,
        (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₁ t i) =ᵐ[μ]
          (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₂ t i)) :
    ∀ t : ℕ,
      (fun ω ↦ centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₁ t) =ᵐ[μ]
        (fun ω ↦ centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₂ t) ∧
      ∀ i,
        (fun ω ↦ centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₁ t i) =ᵐ[μ]
          (fun ω ↦ centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g₂ t i) := by
  intro t
  induction t with
  | zero => exact ⟨ae_of_all _ fun _ ↦ rfl, fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨hx0, hx⟩ := ih
    obtain ⟨hu0, hu⟩ := hact t
    refine ⟨?_, fun i ↦ ?_⟩
    · filter_upwards [hx0, ae_all_iff.mpr hx, hu0] with ω hωx0 hωx hωu0
      have hωxf : centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
          (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g₁ t =
          centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g₂ t := funext hωx
      simp only [centralizedLeaderState_succ, leaderStep_def, hωx0, hωxf, hωu0]
    · filter_upwards [hx0, ae_all_iff.mpr hx, ae_all_iff.mpr hu] with ω hωx0 hωx hωu
      have hωxf : centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
          (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g₁ t =
          centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g₂ t := funext hωx
      have hωuf : centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
          (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g₁ t =
          centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g₂ t := funext hωu
      simp only [centralizedFollowerState_succ, followerStep_def, hωx0, hωxf, hωuf]

private lemma stageCost_ge_augmented {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hn : 1 ≤ n) (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) :
    Sum.elim x0 (meanField x) ⬝ᵥ (augmentedQ Q0 Q P *ᵥ Sum.elim x0 (meanField x)) +
        Sum.elim u0 (meanField u) ⬝ᵥ (augmentedR R0 R *ᵥ Sum.elim u0 (meanField u)) ≤
      1 * stageCost Q0 Q P H R0 R x0 x u0 u := by
  rw [one_mul, stageCost_eq_decoupled (Q0 := Q0) (R0 := R0) hn
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1]
  refine le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_))
  exact add_nonneg (posSemidef_quad_nonneg hw.2.2.2.2.2.2.1 _)
    (posSemidef_quad_nonneg hw.2.2.2.2.2.2.2.2.2.posSemidef _)

private lemma stageCost_ge_dev {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du]
    {Q0 Q P H : Matrix dx dx ℝ} {R0 R : Matrix du du ℝ}
    (hn : 1 ≤ n) (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (x0 : dx → ℝ) (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) (i : Fin n) :
    devField x i ⬝ᵥ ((Q + P + H) *ᵥ devField x i) + devField u i ⬝ᵥ (R *ᵥ devField u i) ≤
      (n : ℝ) * stageCost Q0 Q P H R0 R x0 x u0 u := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [stageCost_eq_decoupled (Q0 := Q0) (R0 := R0) hn
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1]
  have haug_nn : 0 ≤ Sum.elim x0 (meanField x) ⬝ᵥ
      (augmentedQ Q0 Q P *ᵥ Sum.elim x0 (meanField x)) +
      Sum.elim u0 (meanField u) ⬝ᵥ (augmentedR R0 R *ᵥ Sum.elim u0 (meanField u)) :=
    add_nonneg (posSemidef_quad_nonneg hw.2.2.2.2.2.2.2.1 _)
      (posSemidef_quad_nonneg hw.posDef_augmentedR.posSemidef _)
  have hsingle : devField x i ⬝ᵥ ((Q + P + H) *ᵥ devField x i) +
        devField u i ⬝ᵥ (R *ᵥ devField u i) ≤
      ∑ j : Fin n, (devField x j ⬝ᵥ ((Q + P + H) *ᵥ devField x j) +
        devField u j ⬝ᵥ (R *ᵥ devField u j)) :=
    Finset.single_le_sum (fun j _ ↦ add_nonneg (posSemidef_quad_nonneg hw.2.2.2.2.2.2.1 _)
      (posSemidef_quad_nonneg hw.2.2.2.2.2.2.2.2.2.posSemidef _)) (Finset.mem_univ i)
  calc devField x i ⬝ᵥ ((Q + P + H) *ᵥ devField x i) +
        devField u i ⬝ᵥ (R *ᵥ devField u i)
      ≤ ∑ j : Fin n, (devField x j ⬝ᵥ ((Q + P + H) *ᵥ devField x j) +
          devField u j ⬝ᵥ (R *ᵥ devField u j)) := hsingle
    _ = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, (devField x j ⬝ᵥ ((Q + P + H) *ᵥ devField x j) +
          devField u j ⬝ᵥ (R *ᵥ devField u j))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    _ ≤ (n : ℝ) * (_ + (n : ℝ)⁻¹ * ∑ j : Fin n, _) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left haug_nn) (by positivity)

private lemma centralized_ae_eq_of_gap_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du] {β : ℝ}
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    {g : CentralizedStrategy n dx du}
    (hgap_ae : ∀ t : ℕ, ∀ᵐ ω ∂μ,
      centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) g t =
        (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R).leader 0
          (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
            (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
            (fun s i ↦ w s i ω) g t)
          (meanField (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)) ∧
        ∀ i, centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i =
          (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R).follower 0 i
            (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
              (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i)
            (meanField (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
              (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t))
            (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
              (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
              (fun s i ↦ w s i ω) g t)) :
    ∀ t : ℕ,
      (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =ᵐ[μ]
        (fun ω ↦ decentralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
          (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) t) ∧
      ∀ i,
        (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) =ᵐ[μ]
          (fun ω ↦ decentralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
            (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) t i) := by
  let gopt := infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R
  have hstep_act : ∀ t : ℕ,
      (fun ω ↦ centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =ᵐ[μ]
        (fun ω ↦ decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t) →
      (∀ i, (fun ω ↦ centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) =ᵐ[μ]
        (fun ω ↦ decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t i)) →
      (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =ᵐ[μ]
        (fun ω ↦ decentralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t) ∧
      ∀ i, (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) =ᵐ[μ]
        (fun ω ↦ decentralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t i) := by
    intro t hx0t hxt
    have hgap := hgap_ae t
    have hxt_all := ae_all_iff.mpr hxt
    refine ⟨?_, fun i ↦ ?_⟩
    · filter_upwards [hgap, hx0t, hxt_all] with ω hω hωx0 hωx
      rw [hω.1, decentralizedLeaderAction_eq]
      have hωxf : centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
          (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g t =
          decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) gopt t := funext hωx
      have hstat : gopt.leader 0 = gopt.leader t := by
        dsimp only [gopt]; rw [infOptimalStrategy_def]; rfl
      rw [hωx0, hωxf, hstat]
    · filter_upwards [hgap, hx0t, hxt_all] with ω hω hωx0 hωx
      rw [hω.2 i, decentralizedFollowerAction_eq]
      have hωxf : centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
          (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g t =
          decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) gopt t := funext hωx
      have hstat : gopt.follower 0 = gopt.follower t := by
        dsimp only [gopt]; rw [infOptimalStrategy_def]; rfl
      rw [hωx i, hωx0, hωxf, hstat]
  suffices hfull : ∀ t : ℕ,
      ((fun ω ↦ centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =ᵐ[μ]
        (fun ω ↦ decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t) ∧
        ∀ i, (fun ω ↦ centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) =ᵐ[μ]
        (fun ω ↦ decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t i)) ∧
      ((fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =ᵐ[μ]
        (fun ω ↦ decentralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t) ∧
        ∀ i, (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) =ᵐ[μ]
        (fun ω ↦ decentralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt t i))
      from fun t ↦ (hfull t).2
  intro t
  induction t with
  | zero =>
    have hx0 : (fun ω ↦ centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g 0) =ᵐ[μ]
      (fun ω ↦ decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) gopt 0) :=
      ae_of_all _ fun _ ↦ by
        simp only [decentralizedLeaderState_def, centralizedLeaderState_zero]
    have hx : ∀ i, (fun ω ↦ centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g 0 i) =ᵐ[μ]
      (fun ω ↦ decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) gopt 0 i) :=
      fun _ ↦ ae_of_all _ fun _ ↦ by
        simp only [decentralizedFollowerState_def, centralizedFollowerState_zero]
    exact ⟨⟨hx0, hx⟩, hstep_act 0 hx0 hx⟩
  | succ t ih =>
    obtain ⟨⟨hx0t, hxt⟩, ⟨hu0t, hut⟩⟩ := ih
    have hx0 : (fun ω ↦ centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g (t + 1)) =ᵐ[μ]
      (fun ω ↦ decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) gopt (t + 1)) := by
      filter_upwards [hx0t, ae_all_iff.mpr hxt, hu0t] with ω hωx0 hωx hωu0
      have hωxf : centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
          (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g t =
          decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) gopt t := funext hωx
      simp only [decentralizedLeaderState_def, decentralizedFollowerState_def,
        decentralizedLeaderAction_def] at hωx0 hωxf hωu0 ⊢
      simp only [centralizedLeaderState_succ, leaderStep_def, hωx0, hωxf, hωu0]
    have hx : ∀ i, (fun ω ↦ centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
        (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g (t + 1) i) =ᵐ[μ]
      (fun ω ↦ decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
        (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) gopt (t + 1) i) := fun i ↦ by
      filter_upwards [hx0t, ae_all_iff.mpr hxt, ae_all_iff.mpr hut] with ω hωx0 hωx hωu
      have hωxf : centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
          (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g t =
          decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) gopt t := funext hωx
      have hωuf : centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
          (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) g t =
          centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun j ↦ x_init j ω)
            (fun s ↦ w0 s ω) (fun s j ↦ w s j ω) gopt.toCentralized t := by
        funext j; rw [hωu j, decentralizedFollowerAction_def]
      simp only [decentralizedFollowerState_def, decentralizedLeaderState_def] at hωx0 hωxf ⊢
      simp only [centralizedFollowerState_succ, followerStep_def, hωx0, hωxf, hωuf]
    exact ⟨⟨hx0, hx⟩, hstep_act (t + 1) hx0 hx⟩
end PrivateDiscountedHelpers

/-! ### 1. Detectability moment bounds and transversality -/

section Transversality
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ} {dx du : Type*} [Fintype dx] [DecidableEq dx] [Fintype du] [DecidableEq du]

/-- Cumulative discounted `infStageQuadValue` bound for any centralized strategy with
`MemLp 2` actions up to horizon `N`, derived from detectability via
`schur_detectable_stageCost_bound`. -/
theorem sum_range_discounted_infStageQuadValue_le (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    {g : CentralizedStrategy n dx du}
    (hu : ∀ t : ℕ,
      MemLp (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
        (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) 2 μ ∧
      ∀ i, MemLp (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
        (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
        (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) 2 μ) :
    let x0s (t : ℕ) (ω : Ω) := centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
    let xs (t : ℕ) (ω : Ω) := centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
    let u0s (t : ℕ) (ω : Ω) := centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
    let us (t : ℕ) (ω : Ω) := centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
    ∃ D0_c D1_c D2_c : ℝ, 0 ≤ D0_c ∧ 0 ≤ D1_c ∧ 0 ≤ D2_c ∧ ∀ N : ℕ,
      ∑ T ∈ Finset.range N, β ^ T * ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s T ω) (xs T ω) ∂μ ≤
        D0_c + D1_c * (∑ k ∈ Finset.range N, β ^ k * ∫ ω,
            stageCost Q0 Q P H R0 R (x0s k ω) (xs k ω) (u0s k ω) (us k ω) ∂μ) +
          D2_c * (∑ k ∈ Finset.range N, β ^ k * ((∫ ω, w0 k ω ⬝ᵥ w0 k ω ∂μ) +
            (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w k i ω ⬝ᵥ w k i ω ∂μ)) := by
  intro x0s xs u0s us
  have hx : ∀ t : ℕ, MemLp (x0s t) 2 μ ∧ ∀ i, MemLp (fun ω ↦ xs t ω i) 2 μ := fun t ↦
    memLp_centralizedStates_of_memLp_actions (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) hp g (t + 1) (fun s _ ↦ hu s) t
      (Nat.le_succ t)
  let sc (k : ℕ) (ω : Ω) : ℝ :=
    stageCost Q0 Q P H R0 R (x0s k ω) (xs k ω) (u0s k ω) (us k ω)
  have hsc_int : ∀ k, Integrable (sc k) μ := fun k ↦
    integrable_stageCost_of_memLp_actions (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
      (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (fun _ ↦ Q0) (fun _ ↦ Q) (fun _ ↦ P) (fun _ ↦ H)
      (fun _ ↦ R0) (fun _ ↦ R) hp g (k + 1) (fun s _ ↦ hu s) k (Nat.lt_succ_self k)
  obtain ⟨Lbar_obs, hLbar_schur⟩ := isDetectable_iff.mp hinf.2.2.2
  let zbar (t : ℕ) (ω : Ω) : dx ⊕ dx → ℝ := Sum.elim (x0s t ω) (meanField (xs t ω))
  let ubar (t : ℕ) (ω : Ω) : du ⊕ du → ℝ := Sum.elim (u0s t ω) (meanField (us t ω))
  let wbar (t : ℕ) (ω : Ω) : dx ⊕ dx → ℝ := Sum.elim (w0 t ω) (meanField (fun i ↦ w t i ω))
  have hbar_dyn : ∀ t ω, zbar (t + 1) ω =
      augmentedA A0 D0 E A D *ᵥ zbar t ω + augmentedB B0 B *ᵥ ubar t ω + wbar t ω := fun t ω ↦ by
    dsimp only [zbar, ubar, wbar, x0s, xs, u0s, us]
    rw [centralizedLeaderState_succ, centralizedFollowerState_succ,
      sumElim_leaderStep_meanField_followerStep hn]
  have hwbar_mean : ∀ k c, ∫ ω, wbar k ω c ∂μ = 0 := fun k c ↦ by
    rcases c with c | c
    · exact hp.2.2.2.2.2.2.2.2.2.1 k c
    · exact integral_meanField_zero (hp.2.2.2.2.2.2.2.2.1 k) (hp.2.2.2.2.2.2.2.2.2.2 k) c
  obtain ⟨C0b, C1b, C2b, hC0b, hC1b, hC2b, hbar_bd⟩ := schur_detectable_stageCost_bound hβ hp
    (augmentedA A0 D0 E A D) (augmentedB B0 B) hw.2.2.2.2.2.2.2.1 hw.posDef_augmentedR
    hLbar_schur zbar wbar ubar sc (fun _ p ↦ Sum.elim p.1 (meanField p.2))
    (fun _ ↦ measurable_sumElim.comp (measurable_fst.prodMk
      (measurable_meanField.comp measurable_snd)))
    (fun _ _ ↦ rfl) (fun t ↦ memLp_sumElim (hx t).1 (memLp_meanField_fun (hx t).2))
    (fun t ↦ memLp_sumElim (hu t).1 (memLp_meanField_fun (hu t).2))
    (fun k ↦ memLp_sumElim (hp.2.2.2.2.2.2.2.1 k) (memLp_meanField (hp.2.2.2.2.2.2.2.2.1 k)))
    hwbar_mean hbar_dyn hsc_int 1 β zero_le_one
    (fun k ω ↦ stageCost_ge_augmented hn hw (x0s k ω) (xs k ω) (u0s k ω) (us k ω))
    (wbar_second_moment_le hn hβ hp) hβ.le
  obtain ⟨Ldev_obs, hLdev_schur⟩ := isDetectable_iff.mp hinf.2.2.1
  have hdev_exists : ∀ i : Fin n, ∃ C0i C1i C2i : ℝ, 0 ≤ C0i ∧ 0 ≤ C1i ∧ 0 ≤ C2i ∧
      ∀ N : ℕ,
        ∑ T ∈ Finset.range N, β ^ T * ∫ ω, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i ∂μ ≤
          C0i + C1i * (∑ k ∈ Finset.range N, β ^ k * ∫ ω, sc k ω ∂μ) +
            C2i * (∑ k ∈ Finset.range N, β ^ k * ((∫ ω, w0 k ω ⬝ᵥ w0 k ω ∂μ) +
              (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω, w k j ω ⬝ᵥ w k j ω ∂μ)) := fun i ↦ by
    refine schur_detectable_stageCost_bound hβ hp A B hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2
      hLdev_schur (fun t ω ↦ devField (xs t ω) i)
      (fun k ω ↦ devField (fun j ↦ w k j ω) i) (fun t ω ↦ devField (us t ω) i) sc
      (fun _ p ↦ p.2 i - meanField p.2)
      (fun _ ↦ ((measurable_pi_apply i).comp measurable_snd).sub
        (measurable_meanField.comp measurable_snd))
      (fun _ _ ↦ rfl) (fun t ↦ memLp_devField (hx t).2 i) (fun t ↦ memLp_devField (hu t).2 i)
      (fun k ↦ memLp_devField (x := fun ω j ↦ w k j ω) (hp.2.2.2.2.2.2.2.2.1 k) i)
      (fun k c ↦ integral_devField_zero (hp.2.2.2.2.2.2.2.2.1 k)
        (hp.2.2.2.2.2.2.2.2.2.2 k) i c)
      (fun t ω ↦ by
        dsimp only [xs, us]
        rw [centralizedFollowerState_succ, devField_followerStep hn])
      hsc_int (n : ℝ) (β * (n : ℝ)) (by positivity)
      (fun k ω ↦ stageCost_ge_dev hn hw (x0s k ω) (xs k ω) (u0s k ω) (us k ω) i)
      (devw_second_moment_le hn hβ hp i) (by positivity)
  choose C0i C1i C2i hC0i hC1i hC2i hdev_bd using hdev_exists
  let K := max (∑ i : dx ⊕ dx, ∑ j : dx ⊕ dx,
      |(infBarM β A0 D0 B0 A D E B Q0 Q P R0 R) i j|)
    (∑ i : dx, ∑ j : dx, |(infBreveM β A B Q P H R) i j|)
  have hKnn : 0 ≤ K := le_trans (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    abs_nonneg _) (le_max_left _ _)
  refine ⟨K * (C0b + (n : ℝ)⁻¹ * ∑ i : Fin n, C0i i),
      K * (C1b + (n : ℝ)⁻¹ * ∑ i : Fin n, C1i i),
      K * (C2b + (n : ℝ)⁻¹ * ∑ i : Fin n, C2i i),
      mul_nonneg hKnn (add_nonneg hC0b (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ hC0i i))),
      mul_nonneg hKnn (add_nonneg hC1b (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ hC1i i))),
      mul_nonneg hKnn (add_nonneg hC2b (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ hC2i i))),
      fun N ↦ ?_⟩
  have hquad_T : ∀ T : ℕ, ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s T ω) (xs T ω) ∂μ ≤
      K * ((∫ ω, zbar T ω ⬝ᵥ zbar T ω ∂μ) + (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ ω, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i ∂μ) := fun T ↦ by
    have hz_int : Integrable (fun ω ↦ zbar T ω ⬝ᵥ zbar T ω) μ :=
      integrable_dotProduct_self_of_memLp (memLp_sumElim (hx T).1 (memLp_meanField_fun (hx T).2))
    have hd_int : ∀ i, Integrable (fun ω ↦ devField (xs T ω) i ⬝ᵥ devField (xs T ω) i) μ :=
      fun i ↦ integrable_dotProduct_self_of_memLp (memLp_devField (hx T).2 i)
    have hrhs_int : Integrable (fun ω ↦ K * (zbar T ω ⬝ᵥ zbar T ω +
        (n : ℝ)⁻¹ * ∑ i : Fin n, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i)) μ :=
      (hz_int.add ((integrable_finsetSum Finset.univ fun i _ ↦ hd_int i).const_mul _)).const_mul K
    have hmono := integral_mono
      (integrable_infStageQuadValue' β A0 D0 B0 A D E B Q0 Q P H R0 R (hx T).1 (hx T).2)
      hrhs_int fun ω ↦ by
        refine (infStageQuadValue_le_const_mul hn β A0 D0 B0 A D E B Q0 Q P H R0 R
          (x0s T ω) (xs T ω)).trans_eq ?_
        rw [← meanField_add_devField_dotProduct hn (xs T ω), ← add_assoc,
          ← sumElim_dotProduct_sumElim]
    rw [integral_const_mul, integral_add hz_int ((integrable_finsetSum Finset.univ
        fun i _ ↦ hd_int i).const_mul _),
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hd_int i] at hmono
    exact hmono
  have hsum_quad : ∑ T ∈ Finset.range N, β ^ T * ∫ ω,
        infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R (x0s T ω) (xs T ω) ∂μ ≤
      K * ((∑ T ∈ Finset.range N, β ^ T * ∫ ω, zbar T ω ⬝ᵥ zbar T ω ∂μ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ T ∈ Finset.range N,
          β ^ T * ∫ ω, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i ∂μ) := by
    calc ∑ T ∈ Finset.range N, β ^ T * ∫ ω,
          infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R (x0s T ω) (xs T ω) ∂μ
        ≤ ∑ T ∈ Finset.range N, β ^ T * (K * ((∫ ω, zbar T ω ⬝ᵥ zbar T ω ∂μ) +
            (n : ℝ)⁻¹ * ∑ i : Fin n,
              ∫ ω, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i ∂μ)) :=
          Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left (hquad_T T) (pow_nonneg hβ.le _)
      _ = K * ((∑ T ∈ Finset.range N, β ^ T * ∫ ω, zbar T ω ⬝ᵥ zbar T ω ∂μ) +
            (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ T ∈ Finset.range N,
              β ^ T * ∫ ω, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i ∂μ) := by
          have hterm : ∀ T, β ^ T * (K * ((∫ ω, zbar T ω ⬝ᵥ zbar T ω ∂μ) +
                (n : ℝ)⁻¹ * ∑ i : Fin n,
                  ∫ ω, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i ∂μ)) =
              K * (β ^ T * ∫ ω, zbar T ω ⬝ᵥ zbar T ω ∂μ) +
                ∑ i : Fin n, (K * (n : ℝ)⁻¹) *
                  (β ^ T * ∫ ω, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i ∂μ) := fun T ↦ by
            rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring)
          rw [Finset.sum_congr rfl fun T _ ↦ hterm T, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          ring
  let S_sc := ∑ k ∈ Finset.range N, β ^ k * ∫ ω, sc k ω ∂μ
  let S_w := ∑ k ∈ Finset.range N, β ^ k * ((∫ ω, w0 k ω ⬝ᵥ w0 k ω ∂μ) +
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w k i ω ⬝ᵥ w k i ω ∂μ)
  have hdev_sum_bd : (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ T ∈ Finset.range N,
        β ^ T * ∫ ω, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i ∂μ) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (C0i i + C1i i * S_sc + C2i i * S_w) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdev_bd i N) (by positivity)
  have hcomb : (∑ T ∈ Finset.range N, β ^ T * ∫ ω, zbar T ω ⬝ᵥ zbar T ω ∂μ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ T ∈ Finset.range N,
          β ^ T * ∫ ω, devField (xs T ω) i ⬝ᵥ devField (xs T ω) i ∂μ) ≤
      (C0b + (n : ℝ)⁻¹ * ∑ i : Fin n, C0i i) +
        (C1b + (n : ℝ)⁻¹ * ∑ i : Fin n, C1i i) * S_sc +
        (C2b + (n : ℝ)⁻¹ * ∑ i : Fin n, C2i i) * S_w := by
    have hrew : (n : ℝ)⁻¹ * ∑ i : Fin n, (C0i i + C1i i * S_sc + C2i i * S_w) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, C0i i + ((n : ℝ)⁻¹ * ∑ i : Fin n, C1i i) * S_sc +
          ((n : ℝ)⁻¹ * ∑ i : Fin n, C2i i) * S_w := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_add]
      ring
    linarith [hbar_bd N, hdev_sum_bd, hrew]
  exact hsum_quad.trans ((mul_le_mul_of_nonneg_left hcomb hKnn).trans_eq (by ring))

/-- Summability of the discounted expected `infStageQuadValue` for any finite-cost measurable
centralized strategy under summable discounted primitive noise moments. -/
theorem summable_discounted_infStageQuadValue (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (hfin : centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g ≠ ⊤) :
    Summable (fun T : ℕ ↦ β ^ T * ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
      (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g T)
      (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g T) ∂μ) := by
  obtain ⟨hu, _, hsc_sum⟩ := memLp_and_summable_of_centralizedInfiniteCostENNReal_ne_top μ β A0 D0
    B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w (hn := hn) (hβ := hβ) hp hw hg hfin
  obtain ⟨D0_c, D1_c, D2_c, _, hD1, hD2, hbd⟩ :=
    sum_range_discounted_infStageQuadValue_le hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R
      hp hw hinf hu
  have hquad_nn : ∀ T : ℕ, 0 ≤ β ^ T * ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
      (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g T)
      (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g T) ∂μ := fun T ↦
    mul_nonneg (pow_nonneg hβ.le _) (integral_nonneg fun _ ↦ infStageQuadValue_nonneg hw hinf _ _)
  have hsc_nn : ∀ k : ℕ, 0 ≤ β ^ k * ∫ ω, stageCost Q0 Q P H R0 R
      (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g k)
      (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g k)
      (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g k)
      (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g k) ∂μ := fun k ↦
    mul_nonneg (pow_nonneg hβ.le _) (integral_nonneg fun _ ↦ stageCost_nonneg hn hw _ _ _ _)
  have hw_nn : ∀ k : ℕ, 0 ≤ β ^ k * ((∫ ω, w0 k ω ⬝ᵥ w0 k ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w k i ω ⬝ᵥ w k i ω ∂μ) := fun k ↦
    mul_nonneg (pow_nonneg hβ.le _) (add_nonneg
      (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)))
  refine summable_of_sum_range_le hquad_nn (c := D0_c + D1_c * (∑' k : ℕ, β ^ k * ∫ ω,
        stageCost Q0 Q P H R0 R
          (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
            (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
            (fun s i ↦ w s i ω) g k)
          (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g k)
          (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
            (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
            (fun s i ↦ w s i ω) g k)
          (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g k) ∂μ) +
      D2_c * ∑' k : ℕ, β ^ k * ((∫ ω, w0 k ω ⬝ᵥ w0 k ω ∂μ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w k i ω ⬝ᵥ w k i ω ∂μ)) fun N ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (hsc_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hsc_nn k)
    hD1
  have h2 := mul_le_mul_of_nonneg_left (hw_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hw_nn k)
    hD2
  exact (hbd N).trans (by linarith [h1, h2])

/-- Transversality condition: the discounted expected `infStageQuadValue` converges to `0` for
every finite-cost measurable centralized strategy under summable discounted noise moments. -/
theorem tendsto_discounted_infStageQuadValue_zero (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (hfin : centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g ≠ ⊤) :
    Tendsto (fun T : ℕ ↦ β ^ T * ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
      (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g T)
      (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) g T) ∂μ) atTop (𝓝 0) :=
  (summable_discounted_infStageQuadValue hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf hw_sum
    hg hfin).tendsto_atTop_zero
end Transversality

/-! ### 2. Infinite-horizon discounted optimality and almost-everywhere uniqueness (Theorem 2A) -/

section DiscountedOptimalityAndUniqueness
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ} {dx du : Type*} [Fintype dx] [DecidableEq dx] [Fintype du] [DecidableEq du]

omit [IsProbabilityMeasure μ] in
/-- Nonnegativity of the infinite-horizon optimal value `infOptimalValue`. -/
theorem infOptimalValue_nonneg {β : ℝ} (hβ : 0 < β) (A0 D0 : Matrix dx dx ℝ)
    (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    (x0_init : Ω → dx → ℝ) (x_init : Fin n → Ω → dx → ℝ)
    (w0 : ℕ → Ω → dx → ℝ) (w : ℕ → Fin n → Ω → dx → ℝ)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H) :
    0 ≤ infOptimalValue μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w := by
  have hMbar := (isStabilizingDARE_iff.mp (isStabilizingDARE_infBarM hw hinf)).1
  have hMbr := (isStabilizingDARE_iff.mp (isStabilizingDARE_infBreveM hw hinf)).1
  rw [infOptimalValue_def]
  refine add_nonneg (add_nonneg (integral_nonneg fun _ ↦ posSemidef_quad_nonneg hMbar _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ posSemidef_quad_nonneg hMbr _))) ?_
  exact tsum_nonneg fun _ ↦
    mul_nonneg (pow_nonneg hβ.le _) (noiseStageTrace_nonneg hw hinf w0 w _)

/-- Infinite-horizon completion-of-squares decomposition for any finite-cost measurable centralized
strategy under summable discounted primitive noise moments. -/
theorem centralizedInfiniteCost_eq_completion_of_squares (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (hfin : centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g ≠ ⊤) :
    let x0s (t : ℕ) (ω : Ω) := centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
    let xs (t : ℕ) (ω : Ω) := centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
    let u0s (t : ℕ) (ω : Ω) := centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
    let us (t : ℕ) (ω : Ω) := centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
      (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
      (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t
    Summable (fun t : ℕ ↦ β ^ t * ∫ ω, infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) ∧
      centralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
        infOptimalValue μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w +
          ∑' t : ℕ, β ^ t * ∫ ω, infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
            (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ := by
  intro x0s xs u0s us
  obtain ⟨hu, _, hsc_sum⟩ := memLp_and_summable_of_centralizedInfiniteCostENNReal_ne_top μ β A0 D0
    B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w (hn := hn) (hβ := hβ) hp hw hg hfin
  have htr_sum := summable_discounted_infStageQuadValue hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R
    hp hw hinf hw_sum hg hfin
  have htr_lim := tendsto_discounted_infStageQuadValue_zero hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R
    hp hw hinf hw_sum hg hfin
  have hns_sum := summable_noiseStageTrace hn hβ hp hw hinf hw_sum
  have hsc_nn : ∀ t : ℕ, 0 ≤ β ^ t * ∫ ω,
      stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ := fun t ↦
    mul_nonneg (pow_nonneg hβ.le _) (integral_nonneg fun _ ↦ stageCost_nonneg hn hw _ _ _ _)
  have hgap_nn : ∀ t : ℕ, 0 ≤ β ^ t * ∫ ω,
      infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ :=
    fun t ↦ mul_nonneg (pow_nonneg hβ.le _)
      (integral_nonneg fun _ ↦ infStageGap_nonneg hw hinf _ _ _ _)
  have hns_nn : ∀ t : ℕ, 0 ≤ β ^ (t + 1) *
      noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t := fun t ↦
    mul_nonneg (pow_nonneg hβ.le _) (noiseStageTrace_nonneg hw hinf w0 w t)
  have hv0_nn : 0 ≤ ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
      (x0_init ω) (fun i ↦ x_init i ω) ∂μ :=
    integral_nonneg fun _ ↦ infStageQuadValue_nonneg hw hinf _ _
  have hquad_nn : ∀ T : ℕ, 0 ≤ β ^ T * ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
      (x0s T ω) (xs T ω) ∂μ := fun T ↦
    mul_nonneg (pow_nonneg hβ.le _) (integral_nonneg fun _ ↦ infStageQuadValue_nonneg hw hinf _ _)
  have htel : ∀ T : ℕ,
      (∑ t ∈ Finset.range T,
          β ^ t * ∫ ω, stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) +
        β ^ T * ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
          (x0s T ω) (xs T ω) ∂μ =
      (∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
          (x0_init ω) (fun i ↦ x_init i ω) ∂μ) +
        (∑ t ∈ Finset.range T,
          β ^ (t + 1) * noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t) +
        (∑ t ∈ Finset.range T, β ^ t * ∫ ω, infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
          (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) := fun T ↦
    inf_finite_sum_completion_of_squares hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf hg T
      (fun s _ ↦ hu s)
  have hquad_le_tsum : ∀ T : ℕ,
      β ^ T * ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s T ω) (xs T ω) ∂μ ≤
      ∑' k : ℕ, β ^ k * ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
        (x0s k ω) (xs k ω) ∂μ := fun T ↦
    htr_sum.le_tsum T (fun k _ ↦ hquad_nn k)
  have hgap_sum : Summable (fun t : ℕ ↦ β ^ t * ∫ ω, infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
      (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) := by
    refine summable_of_sum_range_le hgap_nn
      (c := (∑' t : ℕ, β ^ t * ∫ ω,
            stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) +
          ∑' k : ℕ, β ^ k * ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
            (x0s k ω) (xs k ω) ∂μ) fun T ↦ ?_
    have h1 := hsc_sum.sum_le_tsum (Finset.range T) (fun t _ ↦ hsc_nn t)
    have h2 := hquad_le_tsum T
    have h3 : 0 ≤ ∑ t ∈ Finset.range T,
        β ^ (t + 1) * noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t :=
      Finset.sum_nonneg fun t _ ↦ hns_nn t
    linarith [htel T]
  refine ⟨hgap_sum, ?_⟩
  have hlhs : Tendsto (fun T : ℕ ↦
      (∑ t ∈ Finset.range T,
          β ^ t * ∫ ω, stageCost Q0 Q P H R0 R (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ) +
        β ^ T * ∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
          (x0s T ω) (xs T ω) ∂μ) atTop
      (𝓝 (centralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R
          x0_init x_init w0 w g + 0)) := by
    rw [centralizedInfiniteCost_def]
    exact hsc_sum.hasSum.tendsto_sum_nat.add htr_lim
  have hrhs : Tendsto (fun T : ℕ ↦
      (∫ ω, infStageQuadValue β A0 D0 B0 A D E B Q0 Q P H R0 R
          (x0_init ω) (fun i ↦ x_init i ω) ∂μ) +
        (∑ t ∈ Finset.range T,
          β ^ (t + 1) * noiseStageTrace μ β A0 D0 B0 A D E B Q0 Q P H R0 R w0 w t) +
        (∑ t ∈ Finset.range T, β ^ t * ∫ ω, infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
          (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ)) atTop
      (𝓝 (infOptimalValue μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w +
        ∑' t : ℕ, β ^ t * ∫ ω, infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
          (x0s t ω) (xs t ω) (u0s t ω) (us t ω) ∂μ)) := by
    rw [infOptimalValue_def, ← integral_infStageQuadValue_init β A0 D0 B0 A D E B Q0 Q P H R0 R hp]
    exact (tendsto_const_nhds.add hns_sum.hasSum.tendsto_sum_nat).add
      hgap_sum.hasSum.tendsto_sum_nat
  have heq := tendsto_nhds_unique (hlhs.congr fun T ↦ htel T) hrhs
  simpa only [add_zero] using heq

/-- Exact $\mathbb{R}$-valued infinite-horizon discounted cost of `infOptimalStrategy`. -/
theorem decentralizedInfiniteCost_infOptimalStrategy (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ))) :
    decentralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) =
      infOptimalValue μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w := by
  let gopt := infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R
  have hgopt : IsMeasurableCentralized gopt.toCentralized :=
    (isMeasurableDecentralized_infOptimalStrategy β A0 D0 B0 A D E B Q0 Q P H R0 R).toCentralized
  have hfin := decentralizedInfiniteCostENNReal_infOptimalStrategy_ne_top hn hβ A0 D0 B0 A D E B
    Q0 Q P H R0 R hp hw hinf hw_sum
  obtain ⟨_, hdec⟩ := centralizedInfiniteCost_eq_completion_of_squares hn hβ A0 D0 B0 A D E B
    Q0 Q P H R0 R hp hw hinf hw_sum hgopt hfin
  have hzero : ∀ t : ℕ, ∫ ω, infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
      (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) gopt.toCentralized t)
      (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) gopt.toCentralized t)
      (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) gopt.toCentralized t)
      (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
        (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
        (fun s i ↦ w s i ω) gopt.toCentralized t) ∂μ = 0 := fun t ↦ by
    have hpt : ∀ ω, infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
        (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) gopt.toCentralized t)
        (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) gopt.toCentralized t)
        (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) gopt.toCentralized t)
        (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
          (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
          (fun s i ↦ w s i ω) gopt.toCentralized t) = 0 := fun ω ↦
      infOptimalStrategy_gap_zero hn β A0 D0 B0 A D E B Q0 Q P H R0 R t _ _
    simp only [hpt, integral_zero]
  rw [decentralizedInfiniteCost_def]
  change centralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
      gopt.toCentralized = _
  rw [hdec]
  simp only [hzero, mul_zero, tsum_zero, add_zero]

/-- Exact `ℝ≥0∞`-valued infinite-horizon discounted cost of `infOptimalStrategy`. -/
theorem decentralizedInfiniteCostENNReal_infOptimalStrategy (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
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
        (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) =
      ENNReal.ofReal (infOptimalValue μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w) := by
  rw [decentralizedInfiniteCostENNReal_eq_ofReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init
      w0 w hn hβ hp hw
      (isMeasurableDecentralized_infOptimalStrategy β A0 D0 B0 A D E B Q0 Q P H R0 R)
      (decentralizedInfiniteCostENNReal_infOptimalStrategy_ne_top hn hβ A0 D0 B0 A D E B Q0 Q P H
        R0 R hp hw hinf hw_sum),
    decentralizedInfiniteCost_infOptimalStrategy hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf
      hw_sum]

/-- Optimality of `infOptimalStrategy` over all finite-cost measurable centralized strategies
(in `ℝ`). -/
theorem infOptimalStrategy_le_centralized_real (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (hfin : centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g ≠ ⊤) :
    decentralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) ≤
      centralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g := by
  rw [decentralizedInfiniteCost_infOptimalStrategy hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf
      hw_sum,
    (centralizedInfiniteCost_eq_completion_of_squares hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R hp hw
      hinf hw_sum hg hfin).2]
  exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦
    mul_nonneg (pow_nonneg hβ.le _) (integral_nonneg fun _ ↦ infStageGap_nonneg hw hinf _ _ _ _))

/-- Optimality of `infOptimalStrategy` over all measurable centralized strategies (in `ℝ≥0∞`). -/
theorem infOptimalStrategy_le_centralized (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) :
    decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) ≤
      centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g := by
  by_cases hfin : centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g = ⊤
  · rw [hfin]; exact le_top
  · rw [decentralizedInfiniteCostENNReal_infOptimalStrategy hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R
        hp hw hinf hw_sum,
      centralizedInfiniteCostENNReal_eq_ofReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init
        w0 w hn hβ hp hw hg hfin,
      ← decentralizedInfiniteCost_infOptimalStrategy hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R hp hw
        hinf hw_sum]
    exact ENNReal.ofReal_le_ofReal (infOptimalStrategy_le_centralized_real hn hβ A0 D0 B0 A D E B
      Q0 Q P H R0 R hp hw hinf hw_sum hg hfin)

/-- Optimality of `infOptimalStrategy` over all measurable decentralized strategies (in `ℝ≥0∞`).
-/
theorem infOptimalStrategy_le_decentralized (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)))
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g) :
    decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) ≤
      decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g :=
  infOptimalStrategy_le_centralized hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf hw_sum
    hg.toCentralized

/-- Optimality of `infOptimalStrategy` over all finite-cost measurable decentralized strategies
(in `ℝ`). -/
theorem infOptimalStrategy_le_decentralized_real (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)))
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g)
    (hfin : decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
      x0_init x_init w0 w g ≠ ⊤) :
    decentralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) ≤
      decentralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g :=
  infOptimalStrategy_le_centralized_real hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf hw_sum
    hg.toCentralized hfin

/-- Automatic bounded-noise specialization for `β ∈ (0, 1)`: exact $\mathbb{R}$-valued optimal
cost of `infOptimalStrategy`. -/
theorem decentralizedInfiniteCost_infOptimalStrategy_of_bounded (hn : 1 ≤ n) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ)
    (R0 R : Matrix du du ℝ) {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C) :
    decentralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) =
      infOptimalValue μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w :=
  decentralizedInfiniteCost_infOptimalStrategy hn hβ.1 A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf
    (summable_discounted_noise_of_bounded hβ hbdd)

/-- Automatic bounded-noise specialization for `β ∈ (0, 1)`: exact `ℝ≥0∞`-valued optimal cost of
`infOptimalStrategy`. -/
theorem decentralizedInfiniteCostENNReal_infOptimalStrategy_of_bounded (hn : 1 ≤ n) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ)
    (R0 R : Matrix du du ℝ) {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C) :
    decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) =
      ENNReal.ofReal (infOptimalValue μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w) :=
  decentralizedInfiniteCostENNReal_infOptimalStrategy hn hβ.1 A0 D0 B0 A D E B Q0 Q P H R0 R hp hw
    hinf (summable_discounted_noise_of_bounded hβ hbdd)

/-- Automatic bounded-noise specialization for `β ∈ (0, 1)`: optimality over all measurable
centralized strategies (in `ℝ≥0∞`). -/
theorem infOptimalStrategy_le_centralized_of_bounded (hn : 1 ≤ n) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ)
    (R0 R : Matrix du du ℝ) {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C)
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) :
    decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) ≤
      centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g :=
  infOptimalStrategy_le_centralized hn hβ.1 A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf
    (summable_discounted_noise_of_bounded hβ hbdd) hg

/-- Automatic bounded-noise specialization for `β ∈ (0, 1)`: optimality over all measurable
decentralized strategies (in `ℝ≥0∞`). -/
theorem infOptimalStrategy_le_decentralized_of_bounded (hn : 1 ≤ n) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ)
    (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ) (Q0 Q P H : Matrix dx dx ℝ)
    (R0 R : Matrix du du ℝ) {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hbdd : ∃ C : ℝ, ∀ t : ℕ, (∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ ≤ C)
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g) :
    decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) ≤
      decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g :=
  infOptimalStrategy_le_decentralized hn hβ.1 A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf
    (summable_discounted_noise_of_bounded hβ hbdd) hg

/-- **Almost-everywhere uniqueness along infinite-horizon trajectories over centralized
strategies**: a measurable centralized strategy `g` achieves the optimal discounted cost if and
only if its leader and follower closed-loop control actions agree `=ᵐ[μ]` with those of
`infOptimalStrategy` at every stage `t : ℕ`. -/
theorem centralizedInfiniteCostENNReal_eq_optimal_iff (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g) :
    centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
        decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
          (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) ↔
      ∀ t : ℕ,
        (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =ᵐ[μ]
          (fun ω ↦ decentralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
            (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) t) ∧
        ∀ i,
          (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
              (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) =ᵐ[μ]
            (fun ω ↦ decentralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
              (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
              (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) t i) := by
  let gopt := infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R
  constructor
  · intro heq
    have hfin_opt := decentralizedInfiniteCostENNReal_infOptimalStrategy_ne_top hn hβ A0 D0 B0
      A D E B Q0 Q P H R0 R hp hw hinf hw_sum
    have hfin : centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g ≠ ⊤ := by rw [heq]; exact hfin_opt
    have hreal_eq : centralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g =
        infOptimalValue μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w := by
      rw [centralizedInfiniteCostENNReal_eq_ofReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
          x0_init x_init w0 w hn hβ hp hw hg hfin,
        decentralizedInfiniteCostENNReal_infOptimalStrategy hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R
          hp hw hinf hw_sum] at heq
      have hnn1 : 0 ≤ centralizedInfiniteCost μ β A0 D0 B0 A D E B Q0 Q P H R0 R
          x0_init x_init w0 w g := by
        rw [centralizedInfiniteCost_def]
        exact tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hβ.le t)
          (integral_nonneg fun _ ↦ stageCost_nonneg hn hw _ _ _ _)
      exact (ENNReal.ofReal_eq_ofReal_iff hnn1
        (infOptimalValue_nonneg hβ A0 D0 B0 A D E B Q0 Q P H R0 R
          x0_init x_init w0 w hw hinf)).mp heq
    obtain ⟨hgap_sum, hdec⟩ := centralizedInfiniteCost_eq_completion_of_squares hn hβ A0 D0 B0
      A D E B Q0 Q P H R0 R hp hw hinf hw_sum hg hfin
    rw [hreal_eq] at hdec
    let gap (t : ℕ) (ω : Ω) : ℝ := infStageGap β A0 D0 B0 A D E B Q0 Q P H R0 R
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
    have htsum_zero : ∑' t : ℕ, β ^ t * ∫ ω, gap t ω ∂μ = 0 := add_eq_left.mp hdec.symm
    have hterm_nn : ∀ t : ℕ, 0 ≤ β ^ t * ∫ ω, gap t ω ∂μ := fun t ↦
      mul_nonneg (pow_nonneg hβ.le _) (integral_nonneg fun _ ↦ infStageGap_nonneg hw hinf _ _ _ _)
    have hterm_zero : ∀ t : ℕ, β ^ t * ∫ ω, gap t ω ∂μ = 0 := fun t ↦
      le_antisymm (htsum_zero ▸ hgap_sum.le_tsum t fun _ _ ↦ hterm_nn _) (hterm_nn t)
    obtain ⟨hu, hx, _⟩ := memLp_and_summable_of_centralizedInfiniteCostENNReal_ne_top μ β A0 D0 B0
      A D E B Q0 Q P H R0 R x0_init x_init w0 w (hn := hn) (hβ := hβ) hp hw hg hfin
    refine centralized_ae_eq_of_gap_ae A0 D0 B0 A D E B Q0 Q P H R0 R fun t ↦ ?_
    have hint_zero : ∫ ω, gap t ω ∂μ = 0 :=
      (mul_eq_zero.mp (hterm_zero t)).resolve_left (pow_pos hβ t).ne'
    have hgap_int := integrable_infStageGap' β A0 D0 B0 A D E B Q0 Q P H R0 R
      (hx t).1 (hx t).2 (hu t).1 (hu t).2
    have hae0 := (integral_eq_zero_iff_of_nonneg
      (fun ω ↦ infStageGap_nonneg hw hinf _ _ _ _) hgap_int).mp hint_zero
    filter_upwards [hae0] with ω hω
    exact infStageGap_eq_zero_implies_feedback hn hw hinf hω
  · intro hact
    have hact' : ∀ t : ℕ,
        (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =ᵐ[μ]
          (fun ω ↦ centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t) ∧
        ∀ i,
          (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
              (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) =ᵐ[μ]
            (fun ω ↦ centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
              (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t i) := fun t ↦ by
      simpa only [decentralizedLeaderAction_def, decentralizedFollowerAction_def] using hact t
    have hst := state_ae_eq_of_action_ae_eq_inf A0 D0 B0 A D E B x0_init x_init w0 w
      g gopt.toCentralized hact'
    have hstage_ae : ∀ t : ℕ,
        (fun ω ↦ ENNReal.ofReal (β ^ t * stageCost Q0 Q P H R0 R
          (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
            (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
            (fun s i ↦ w s i ω) g t)
          (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t)
          (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
            (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
            (fun s i ↦ w s i ω) g t)
          (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t))) =ᵐ[μ]
        (fun ω ↦ ENNReal.ofReal (β ^ t * stageCost Q0 Q P H R0 R
          (centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
            (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
            (fun s i ↦ w s i ω) gopt.toCentralized t)
          (centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t)
          (centralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A) (fun _ ↦ D)
            (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω) (fun s ↦ w0 s ω)
            (fun s i ↦ w s i ω) gopt.toCentralized t)
          (centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t))) := fun t ↦ by
      obtain ⟨hx0, hx⟩ := hst t
      obtain ⟨hu0, hu⟩ := hact' t
      filter_upwards [hx0, ae_all_iff.mpr hx, hu0, ae_all_iff.mpr hu] with ω hωx0 hωx hωu0 hωu
      have hωxf : centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t =
          centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t := funext hωx
      have hωuf : centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t =
          centralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) gopt.toCentralized t := funext hωu
      rw [hωx0, hωxf, hωu0, hωuf]
    rw [decentralizedInfiniteCostENNReal_def, centralizedInfiniteCostENNReal_def,
      centralizedInfiniteCostENNReal_def]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hstage_ae] with ω hω
    exact tsum_congr hω

/-- **Almost-everywhere uniqueness along infinite-horizon trajectories over decentralized
strategies**: a measurable decentralized strategy `g` achieves the optimal discounted cost if and
only if its closed-loop control actions agree `=ᵐ[μ]` with those of `infOptimalStrategy` at every
stage `t : ℕ`. -/
theorem decentralizedInfiniteCostENNReal_eq_optimal_iff (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)))
    {g : DecentralizedStrategy n dx du} (hg : IsMeasurableDecentralized g) :
    decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w g =
        decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
          (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) ↔
      ∀ t : ℕ,
        (fun ω ↦ decentralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =ᵐ[μ]
          (fun ω ↦ decentralizedLeaderAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
            (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) t) ∧
        ∀ i,
          (fun ω ↦ decentralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
              (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) =ᵐ[μ]
            (fun ω ↦ decentralizedFollowerAction (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0)
              (fun _ ↦ A) (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
              (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
              (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) t i) :=
  centralizedInfiniteCostENNReal_eq_optimal_iff hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R hp hw hinf
    hw_sum hg.toCentralized

/-- If a measurable centralized strategy `g` achieves the optimal infinite-horizon discounted cost,
then its closed-loop leader and follower states agree `=ᵐ[μ]` with those of `infOptimalStrategy`
for all `t : ℕ`. -/
theorem infOptimal_state_ae_eq_of_cost_eq (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β)
    (A0 D0 : Matrix dx dx ℝ) (B0 : Matrix dx du ℝ) (A D E : Matrix dx dx ℝ) (B : Matrix dx du ℝ)
    (Q0 Q P H : Matrix dx dx ℝ) (R0 R : Matrix du du ℝ)
    {x0_init : Ω → dx → ℝ} {x_init : Fin n → Ω → dx → ℝ}
    {w0 : ℕ → Ω → dx → ℝ} {w : ℕ → Fin n → Ω → dx → ℝ}
    (hp : IsPrimitiveNoise μ x0_init x_init w0 w)
    (hw : IsPositiveStageWeights Q0 Q P H R0 R)
    (hinf : IsRepairedInfiniteAssumptions β A0 D0 B0 A D E B Q0 Q P H)
    (hw_sum : Summable (fun t : ℕ ↦ β ^ t * ((∫ ω, w0 t ω ⬝ᵥ w0 t ω ∂μ) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, w t i ω ⬝ᵥ w t i ω ∂μ)))
    {g : CentralizedStrategy n dx du} (hg : IsMeasurableCentralized g)
    (heq : centralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R
        x0_init x_init w0 w g =
      decentralizedInfiniteCostENNReal μ β A0 D0 B0 A D E B Q0 Q P H R0 R x0_init x_init w0 w
        (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R)) :
    ∀ t : ℕ,
      (fun ω ↦ centralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t) =ᵐ[μ]
        (fun ω ↦ decentralizedLeaderState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
          (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
          (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
          (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) t) ∧
      ∀ i,
        (fun ω ↦ centralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω) g t i) =ᵐ[μ]
          (fun ω ↦ decentralizedFollowerState (fun _ ↦ A0) (fun _ ↦ D0) (fun _ ↦ B0) (fun _ ↦ A)
            (fun _ ↦ D) (fun _ ↦ E) (fun _ ↦ B) (x0_init ω) (fun i ↦ x_init i ω)
            (fun s ↦ w0 s ω) (fun s i ↦ w s i ω)
            (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R) t i) := by
  have hact := (centralizedInfiniteCostENNReal_eq_optimal_iff hn hβ A0 D0 B0 A D E B Q0 Q P H R0 R
    hp hw hinf hw_sum hg).mp heq
  exact state_ae_eq_of_action_ae_eq_inf A0 D0 B0 A D E B x0_init x_init w0 w g
    (infOptimalStrategy (n := n) β A0 D0 B0 A D E B Q0 Q P H R0 R).toCentralized
    fun t ↦ by simpa only [decentralizedLeaderAction_def, decentralizedFollowerAction_def]
      using hact t
end DiscountedOptimalityAndUniqueness

end Papers.arxiv_2012_00239
