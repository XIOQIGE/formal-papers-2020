module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranvir Rana, Sreeram Kannan, David Tse,
   Pramod Viswanath, "Free2Shard: Adaptive-adversary-resistant sharding via Dynamic Self
   Allocation", arXiv:2005.09610 (v1), https://arxiv.org/abs/2005.09610. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09610.Defs
public import Papers.arxiv_2005_09610.StrategySpace
public import Papers.arxiv_2005_09610.StochasticProcess
public import Papers.arxiv_2005_09610.DistributedProcess
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Moments.Azuma

/-!
# Blackwell Potential Bounds, Martingale Differences, and Azuma Concentration for `F2S-dist`

Blackwell potential step bounds (uniform and support-restricted), adapted martingale difference
decomposition, telescoping trajectory bounds, and Azuma–Hoeffding tail bounds from Section 3.4
and Appendix B.3 of `arXiv:2005.09610v1`, under standard Lean axioms.

## Main declarations

- `dot_projTargetSet_shortfall`, `distSq_step_bound`, `distSq_step_bound_of_support`:
  hyperplane identity, `(max h (1 - h))^2 * K` step bound, and sharp `h^2 * K + S.card` bound.
- `stepCondExp`, `stepMartDiff`, `weightedMartDiff`, `weightedMartDiff_stronglyMeasurable`,
  `abs_stepMartDiff_ae_le`, `abs_weightedMartDiff_ae_le`, `weightedMartDiff_condExp_ae_zero`:
  adapted bounded martingale difference sequence along `distTrajMeasure`.
- `trajDistSq_le_add_sum_weightedMartDiff`, `trajDistSq_ae_le_h_sq_add_s_div_T`,
  `azuma_weightedMartDiff_half_tail_le`, `azuma_weightedMartDiff_tail_le`: telescoping bounds and
  Azuma–Hoeffding tail bounds at `δ / 2` and `δ`.

## Source correspondence & formalization notes

- `proofs.tex:163-218`, `dynamicSA.tex:205-211, 234-244`: `distSq_step_bound` repairs
  `proofs.tex:192` (`‖r(t + 1) - π_{C_h}(t)‖^2 ≤ h^2 * K`) to `(max h (1 - h))^2 * K`, and
  `distSq_step_bound_of_support` / `trajDistSq_ae_le_h_sq_add_s_div_T` give the sharp
  top-`s` bound `h^2 * K + s`.
-/

public section

namespace Papers.arxiv_2005_09610

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ProbabilityTheory

/-! ### Deterministic Blackwell Step Bounds -/

/-- Orthogonal hyperplane identity: `∑ i, u_i * (π_{C_h}(r̄))_i = h * ∑ i, u_i`. -/
theorem dot_projTargetSet_shortfall {K : ℕ} {h : ℝ} (hh : h ≤ 1) {rbar : Fin K → ℝ} :
    ∑ i : Fin K, shortfallVec h rbar i * projTargetSet K h (WithLp.toLp 2 rbar) i =
      h * ∑ i : Fin K, shortfallVec h rbar i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shortfallVec_apply, projTargetSet_apply]
  rcases lt_or_ge (rbar i) h with hlt | hge
  · rw [max_eq_left hlt.le, min_eq_right hh, mul_comm]
  · rw [max_eq_right (sub_nonpos.mpr hge), zero_mul, mul_zero]

private lemma coord_shortfall_step_bound_of_bound {h rbar r B : ℝ} {t : ℕ}
    (hh0 : 0 ≤ h) (hr : 0 ≤ r) (hhr : (h - r) ^ 2 ≤ B) (hhB : h ^ 2 ≤ B)
    {rbar_next : ℝ} (hnext : ((t + 1 : ℕ) : ℝ) * rbar_next = (t : ℝ) * rbar + r) :
    ((t + 1 : ℝ) ^ 2) * (max (h - rbar_next) 0) ^ 2 -
        (t : ℝ) ^ 2 * (max (h - rbar) 0) ^ 2 ≤
      B + 2 * (t : ℝ) * (h * max (h - rbar) 0 - max (h - rbar) 0 * r) := by
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hnext_scaled : ((t : ℝ) + 1) * (h - rbar_next) = (t : ℝ) * (h - rbar) + (h - r) := by
    have hnext' : ((t : ℝ) + 1) * rbar_next = (t : ℝ) * rbar + r := by exact_mod_cast hnext
    rw [mul_sub, hnext']; ring
  have hsq_next : ((t + 1 : ℝ) ^ 2) * (max (h - rbar_next) 0) ^ 2 =
      (max ((t : ℝ) * (h - rbar) + (h - r)) 0) ^ 2 := by
    rw [← mul_pow, mul_max_of_nonneg _ _ ht1_pos.le, mul_zero, hnext_scaled]
  rw [hsq_next]
  rcases le_or_gt rbar h with hle | hgt
  · rw [max_eq_left (sub_nonneg.mpr hle)]
    have hle_sq : (max ((t : ℝ) * (h - rbar) + (h - r)) 0) ^ 2 ≤
        ((t : ℝ) * (h - rbar) + (h - r)) ^ 2 := by
      rcases le_total ((t : ℝ) * (h - rbar) + (h - r)) 0 with hneg | hpos
      · rw [max_eq_right hneg, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left hpos]
    calc
      (max ((t : ℝ) * (h - rbar) + (h - r)) 0) ^ 2 - (t : ℝ) ^ 2 * (h - rbar) ^ 2
        ≤ ((t : ℝ) * (h - rbar) + (h - r)) ^ 2 - (t : ℝ) ^ 2 * (h - rbar) ^ 2 := by linarith
      _ = (h - r) ^ 2 + 2 * (t : ℝ) * (h * (h - rbar) - (h - rbar) * r) := by ring
      _ ≤ B + 2 * (t : ℝ) * (h * (h - rbar) - (h - rbar) * r) := by linarith
  · rw [max_eq_right (sub_nonpos.mpr hgt.le)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      zero_mul, sub_self, add_zero]
    have harg_le : (t : ℝ) * (h - rbar) + (h - r) ≤ h := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg t) (sub_nonpos.mpr hgt.le)]
    exact (pow_le_pow_left₀ (le_max_right _ _) (max_le harg_le hh0) 2).trans hhB

private lemma distSq_step_bound_of_coord {K t : ℕ} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    {rbar r rbar_next B : Fin K → ℝ} (hrbar1 : ∀ i, rbar i ≤ 1)
    (hr0 : ∀ i, 0 ≤ r i) (hhr : ∀ i, (h - r i) ^ 2 ≤ B i) (hhB : ∀ i, h ^ 2 ≤ B i)
    (hrnext1 : ∀ i, rbar_next i ≤ 1)
    (hnext : ∀ i, ((t + 1 : ℕ) : ℝ) * rbar_next i = (t : ℝ) * rbar i + r i) :
    ((t + 1 : ℝ) ^ 2) * distSqTargetSet K h rbar_next -
        (t : ℝ) ^ 2 * distSqTargetSet K h rbar ≤
      (∑ i : Fin K, B i) +
        2 * (t : ℝ) *
          (h * ∑ i : Fin K, shortfallVec h rbar i -
            ∑ i : Fin K, shortfallVec h rbar i * r i) := by
  rw [distSqTargetSet_eq_sum_sq_shortfall hh1 hrnext1,
    distSqTargetSet_eq_sum_sq_shortfall hh1 hrbar1]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, shortfallVec_apply]
  exact (Finset.sum_le_sum fun i _ ↦
    coord_shortfall_step_bound_of_bound hh0 (hr0 i) (hhr i) (hhB i) (hnext i)).trans_eq
    (Finset.sum_add_distrib ..)

/-- Repaired one-step Blackwell potential inequality:
`(t + 1)^2 * distSqTargetSet K h r̄_next - t^2 * distSqTargetSet K h r̄`
is bounded by `(max h (1 - h))^2 * K + 2 * t * (h * ∑ i, u_i - ∑ i, u_i * r_i)`. -/
theorem distSq_step_bound {K t : ℕ} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    {rbar r rbar_next : Fin K → ℝ} (hrbar1 : ∀ i, rbar i ≤ 1)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hrnext1 : ∀ i, rbar_next i ≤ 1)
    (hnext : ∀ i, ((t + 1 : ℕ) : ℝ) * rbar_next i = (t : ℝ) * rbar i + r i) :
    ((t + 1 : ℝ) ^ 2) * distSqTargetSet K h rbar_next -
        (t : ℝ) ^ 2 * distSqTargetSet K h rbar ≤
      (max h (1 - h)) ^ 2 * (K : ℝ) +
        2 * (t : ℝ) *
          (h * ∑ i : Fin K, shortfallVec h rbar i -
            ∑ i : Fin K, shortfallVec h rbar i * r i) := by
  refine (distSq_step_bound_of_coord hh0 hh1 hrbar1 hr0 (fun i ↦ ?_)
    (fun _ ↦ pow_le_pow_left₀ hh0 (le_max_left h (1 - h)) 2) hrnext1 hnext).trans_eq ?_
  · refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (le_max_of_le_left hh0), abs_le]
    exact ⟨by linarith [le_max_right h (1 - h), hr1 i], by linarith [le_max_left h (1 - h), hr0 i]⟩
  · simp [Finset.sum_const, nsmul_eq_mul, mul_comm (K : ℝ)]

/-- Sharp support-restricted one-step Blackwell potential inequality: when `r` is supported on
`S : Finset (Fin K)`, the leading error term improves from `(max h (1 - h))^2 * K` to
`h^2 * K + S.card`. -/
theorem distSq_step_bound_of_support {K t : ℕ} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (S : Finset (Fin K)) {rbar r rbar_next : Fin K → ℝ} (hrbar1 : ∀ i, rbar i ≤ 1)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hr_supp : ∀ i ∉ S, r i = 0)
    (hrnext1 : ∀ i, rbar_next i ≤ 1)
    (hnext : ∀ i, ((t + 1 : ℕ) : ℝ) * rbar_next i = (t : ℝ) * rbar i + r i) :
    ((t + 1 : ℝ) ^ 2) * distSqTargetSet K h rbar_next -
        (t : ℝ) ^ 2 * distSqTargetSet K h rbar ≤
      h ^ 2 * (K : ℝ) + (S.card : ℝ) +
        2 * (t : ℝ) *
          (h * ∑ i : Fin K, shortfallVec h rbar i -
            ∑ i : Fin K, shortfallVec h rbar i * r i) := by
  refine (distSq_step_bound_of_coord hh0 hh1 hrbar1 hr0
    (B := fun i ↦ h ^ 2 + if i ∈ S then 1 else 0)
    (fun i ↦ ?_) (fun i ↦ ?_) hrnext1 hnext).trans_eq ?_
  · by_cases hi : i ∈ S
    · have h1 : (h - r i) ^ 2 ≤ 1 := by
        rw [← one_pow 2]; refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg zero_le_one, abs_le]
        exact ⟨by linarith [hh0, hr1 i], by linarith [hh1, hr0 i]⟩
      rw [ite_eq_left_iff.mpr fun nh ↦ absurd hi nh]
      linarith [sq_nonneg h]
    · rw [hr_supp i hi, sub_zero, ite_eq_right_iff.mpr fun hh ↦ absurd hh hi, add_zero]
  · split_ifs <;> linarith
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_comm (K : ℝ) (h ^ 2), ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ### Martingale Difference Decomposition Along `distTrajMeasure` -/

private noncomputable def stepRoundInnerFromPair {K : ℕ} (n : ℕ) (γ h : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (t : ℕ)
    (x : Π i : Finset.Iic t, DistState K i) (k : DistState K (t + 1)) : ℝ :=
  ∑ i : Fin K,
    trajShortfall n γ h a t x i *
      honestFrac (shardEmpPower n γ k) (a.choose t (trajHist n γ a t x) (shardEmpPower n γ k)) i

private noncomputable def stepCondExpFromPrefix {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) (t : ℕ)
    (x : Π i : Finset.Iic t, DistState K i) : ℝ :=
  ∫ k : Option (Fin K) → ℕ, stepRoundInnerFromPair n γ h a t x k
    ∂(distKernel s n hs hsK hγ hq h a t x)

/-- One-step conditional expectation `E[∑ i, u_i(t) * r_i(t) | ℱ_t]` along trajectory `ω`. -/
noncomputable def stepCondExp {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) (t : ℕ)
    (ω : Π i : ℕ, DistState K i) : ℝ :=
  stepCondExpFromPrefix s n hs hsK hγ hq h a t (frestrictLe t ω)

theorem stepCondExp_def {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) (t : ℕ)
    (ω : Π i : ℕ, DistState K i) :
    stepCondExp s n hs hsK hγ hq h a t ω =
      ∫ k : Option (Fin K) → ℕ,
        (∑ i : Fin K,
          shortfallVec h (trajAvgFracFull n γ a ω t) i *
            honestFrac (shardEmpPower n γ k)
              (a.choose t (trajHist n γ a t (frestrictLe t ω)) (shardEmpPower n γ k)) i)
        ∂(shardCountMeasure n hγ (trajAlloc s n γ q h a t (frestrictLe t ω))
          (isSubHonestAlloc_trajAlloc s n hs hsK hγ hq a t (frestrictLe t ω))) := by
  unfold stepCondExp stepCondExpFromPrefix
  rw [distKernel_apply]
  congr 1 with k
  simp only [stepRoundInnerFromPair, trajShortfall_frestrictLe_eq]

/-- Martingale difference `Y_t = E[u_t · r_t | ℱ_t] - u_t · r_t` at round `t`. -/
noncomputable def stepMartDiff {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) (t : ℕ)
    (ω : Π i : ℕ, DistState K i) : ℝ :=
  stepCondExp s n hs hsK hγ hq h a t ω -
    ∑ i : Fin K, shortfallVec h (trajAvgFracFull n γ a ω t) i * trajRoundFrac n γ a ω t i

theorem stepMartDiff_def {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) (t : ℕ)
    (ω : Π i : ℕ, DistState K i) :
    stepMartDiff s n hs hsK hγ hq h a t ω =
      stepCondExp s n hs hsK hγ hq h a t ω -
        ∑ i : Fin K,
          shortfallVec h (trajAvgFracFull n γ a ω t) i * trajRoundFrac n γ a ω t i := by
  unfold stepMartDiff; rfl

/-- Weighted martingale difference `D_t = (2 / T) * (t / T) * Y_t` (zero for `t ≥ T`). -/
noncomputable def weightedMartDiff {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β)
    (T t : ℕ) (ω : Π i : ℕ, DistState K i) : ℝ :=
  if t < T then (2 / (T : ℝ)) * ((t : ℝ) / (T : ℝ)) *
    stepMartDiff s n hs hsK hγ hq h a t ω else 0

theorem weightedMartDiff_def {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β)
    (T t : ℕ) (ω : Π i : ℕ, DistState K i) :
    weightedMartDiff s n hs hsK hγ hq h a T t ω =
      if t < T then (2 / (T : ℝ)) * ((t : ℝ) / (T : ℝ)) *
        stepMartDiff s n hs hsK hγ hq h a t ω else 0 := by
  unfold weightedMartDiff; rfl

private lemma stepMartDiff_eq_fromPrefix {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) (t : ℕ)
    (ω : Π i : ℕ, DistState K i) :
    stepMartDiff s n hs hsK hγ hq h a t ω =
      stepCondExpFromPrefix s n hs hsK hγ hq h a t (frestrictLe t ω) -
        stepRoundInnerFromPair n γ h a t (frestrictLe t ω) (ω (t + 1)) := by
  rw [stepMartDiff_def]; congr 1
  dsimp only [stepRoundInnerFromPair]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trajShortfall_frestrictLe_eq, trajRoundFrac_apply, trajAdvAlloc_def, trajEmpPower_def]

private lemma stronglyMeasurable_comap_frestrictLe {K : ℕ} {t : ℕ}
    (g : (Π i : Finset.Iic t, DistState K i) → ℝ) :
    StronglyMeasurable[MeasureTheory.Filtration.piLE t] (fun ω ↦ g (frestrictLe t ω)) := by
  rw [MeasureTheory.Filtration.piLE_eq_comap_frestrictLe]
  exact ((measurable_of_countable g).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

/-- `weightedMartDiff s n ... T t` is adapted to `Filtration.piLE (t + 1)`. -/
theorem weightedMartDiff_stronglyMeasurable {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) (T t : ℕ) :
    StronglyMeasurable[MeasureTheory.Filtration.piLE (t + 1)]
      (weightedMartDiff s n hs hsK hγ hq h a T t) := by
  let g : (Π i : Finset.Iic (t + 1), DistState K i) → ℝ := fun x ↦
    if t < T then (2 / (T : ℝ)) * ((t : ℝ) / (T : ℝ)) *
      (stepCondExpFromPrefix s n hs hsK hγ hq h a t (frestrictLe₂ (Nat.le_succ t) x) -
        stepRoundInnerFromPair n γ h a t (frestrictLe₂ (Nat.le_succ t) x)
          (x ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩)) else 0
  have heq : weightedMartDiff s n hs hsK hγ hq h a T t = fun ω ↦ g (frestrictLe (t + 1) ω) := by
    ext ω; rw [weightedMartDiff_def, stepMartDiff_eq_fromPrefix]; rfl
  rw [heq]; exact stronglyMeasurable_comap_frestrictLe g

private lemma stepRoundInner_le_of_topSSet {K s n : ℕ} {γ h β : ℝ}
    (hγ : 0 ≤ γ) (hh : 0 ≤ h) (a : RandAdvStrategy K β) (t : ℕ)
    (x : Π i : Finset.Iic t, DistState K i) {k : Option (Fin K) → ℕ}
    (hk : ∀ i : Fin K, i ∉ topSSet s (trajShortfall n γ h a t x) → k (some i) = 0) :
    0 ≤ stepRoundInnerFromPair n γ h a t x k ∧
      stepRoundInnerFromPair n γ h a t x k ≤ h * (s : ℝ) := by
  let u := trajShortfall n γ h a t x
  let g := shardEmpPower n γ k
  let b := a.choose t (trajHist n γ a t x) g
  have hb : IsSubAdvAlloc K β b := a.valid t _ _
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by
    dsimp only [u]; rw [trajShortfall_apply]; exact shortfallVec_nonneg h _ i
  have hu_le : ∀ i, u i ≤ h := fun i ↦ by
    dsimp only [u]; rw [trajShortfall_apply, shortfallVec_apply]
    exact max_le (by linarith [trajAvgFrac_nonneg n hγ a t x i]) hh
  have hterm_zero : ∀ i ∉ topSSet s u, u i * honestFrac g b i = 0 := fun i hi ↦ by
    have hgi : g i = 0 := by simp [g, shardEmpPower_apply, hk i hi]
    rw [honestFrac_zero_left hgi, mul_zero]
  have hterm_le : ∀ i ∈ topSSet s u, u i * honestFrac g b i ≤ h := fun i _ ↦
    (mul_le_of_le_one_right (hu_nn i)
      (honestFrac_le_one (shardEmpPower_nonneg n hγ k i) (hb.nonneg i))).trans (hu_le i)
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu_nn i)
    (honestFrac_nonneg (shardEmpPower_nonneg n hγ k i) (hb.nonneg i)), ?_⟩
  dsimp only [stepRoundInnerFromPair]
  rw [← Finset.sum_subset (Finset.subset_univ (topSSet s u)) fun i _ hi ↦ hterm_zero i hi]
  calc
    ∑ i ∈ topSSet s u, u i * honestFrac g b i
      ≤ ∑ _i ∈ topSSet s u, h := Finset.sum_le_sum fun i hi ↦ hterm_le i hi
    _ = ((topSSet s u).card : ℝ) * h := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (s : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (topSSet_card_le s u)) hh
    _ = h * (s : ℝ) := mul_comm _ _

private lemma stepCondExpFromPrefix_bounds {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (hh : 0 ≤ h) (a : RandAdvStrategy K β)
    (t : ℕ) (x : Π i : Finset.Iic t, DistState K i) :
    0 ≤ stepCondExpFromPrefix s n hs hsK hγ hq h a t x ∧
      stepCondExpFromPrefix s n hs hsK hγ hq h a t x ≤ h * (s : ℝ) := by
  dsimp only [stepCondExpFromPrefix]; rw [distKernel_apply]
  let hg := isSubHonestAlloc_trajAlloc s n hs hsK hγ hq (h := h) a t x
  have hprob : IsProbabilityMeasure (shardCountMeasure n hγ (trajAlloc s n γ q h a t x) hg) :=
    isProbabilityMeasure_shardCountMeasure n hγ _ hg
  have hae : ∀ᵐ k ∂(shardCountMeasure n hγ (trajAlloc s n γ q h a t x) hg),
      0 ≤ stepRoundInnerFromPair n γ h a t x k ∧
        stepRoundInnerFromPair n γ h a t x k ≤ h * (s : ℝ) := by
    have h0 := ae_shardCountMeasure_eq_zero (n := n) hγ (topSSet s (trajShortfall n γ h a t x))
      hg fun i hi ↦ by rw [trajAlloc_def]; exact f2sDistAlloc_eq_zero_of_not_mem γ q hi
    filter_upwards [h0] with k hk
    exact stepRoundInner_le_of_topSSet hγ.le hh a t x hk
  have hint := integrable_shardCountMeasure n hγ (trajAlloc s n γ q h a t x) hg
    (fun k ↦ stepRoundInnerFromPair n γ h a t x k)
  refine ⟨integral_nonneg_of_ae (hae.mono fun _ hω ↦ hω.1), ?_⟩
  have hle := integral_mono_ae hint (integrable_const (h * (s : ℝ))) (hae.mono fun _ hω ↦ hω.2)
  rw [integral_const, Measure.real_def, hprob.measure_univ, ENNReal.toReal_one, one_smul] at hle
  exact hle

/-- Almost surely under `distTrajMeasure`, `|stepMartDiff ... t ω| ≤ h * s`. -/
theorem abs_stepMartDiff_ae_le {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) {h : ℝ} (hh : 0 ≤ h)
    (a : RandAdvStrategy K β) (t : ℕ) :
    ∀ᵐ ω ∂(distTrajMeasure s n hs hsK hγ hq h a),
      |stepMartDiff s n hs hsK hγ hq h a t ω| ≤ h * (s : ℝ) := by
  filter_upwards [ae_not_mem_topSSet_eq_zero s n hs hsK hγ hq h a] with ω hω
  rw [stepMartDiff_eq_fromPrefix]
  have h1 := stepCondExpFromPrefix_bounds s n hs hsK hγ hq h hh a t (frestrictLe t ω)
  have h2 := stepRoundInner_le_of_topSSet hγ.le hh a t (frestrictLe t ω) (hω t)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Almost surely under `distTrajMeasure`, `|weightedMartDiff ... T t ω| ≤ 2 * h * s / T`. -/
theorem abs_weightedMartDiff_ae_le {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) {h : ℝ} (hh : 0 ≤ h)
    (a : RandAdvStrategy K β) (T t : ℕ) :
    ∀ᵐ ω ∂(distTrajMeasure s n hs hsK hγ hq h a),
      |weightedMartDiff s n hs hsK hγ hq h a T t ω| ≤ 2 * h * (s : ℝ) / (T : ℝ) := by
  filter_upwards [abs_stepMartDiff_ae_le s n hs hsK hγ hq hh a t] with ω hω
  rw [weightedMartDiff_def]
  split_ifs with ht
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le t) ht)
    have hw_nn : 0 ≤ (2 / (T : ℝ)) * ((t : ℝ) / (T : ℝ)) := by positivity
    have hw_le : (2 / (T : ℝ)) * ((t : ℝ) / (T : ℝ)) ≤ 2 / (T : ℝ) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left ((div_le_one hT_pos).mpr (Nat.cast_le.mpr ht.le))
          (by positivity)
    rw [abs_mul, abs_of_nonneg hw_nn]
    calc
      (2 / (T : ℝ)) * ((t : ℝ) / (T : ℝ)) * |stepMartDiff s n hs hsK hγ hq h a t ω|
        ≤ (2 / (T : ℝ)) * (h * (s : ℝ)) := mul_le_mul hw_le hω (abs_nonneg _) (by positivity)
      _ = 2 * h * (s : ℝ) / (T : ℝ) := by ring
  · rw [abs_zero]; positivity

/-- Martingale difference property: `E[weightedMartDiff ... T t | ℱ_t] = 0` almost surely under
`distTrajMeasure`. -/
theorem weightedMartDiff_condExp_ae_zero {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) {h : ℝ} (hh : 0 ≤ h)
    (a : RandAdvStrategy K β) (T t : ℕ) :
    (distTrajMeasure s n hs hsK hγ hq h a)[weightedMartDiff s n hs hsK hγ hq h a T t |
      MeasureTheory.Filtration.piLE t] =ᵐ[distTrajMeasure s n hs hsK hγ hq h a] 0 := by
  let μ := distTrajMeasure s n hs hsK hγ hq h a
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_distTrajMeasure s n hs hsK hγ hq h a
  have hmarkov : ∀ t', IsMarkovKernel (distKernel s n hs hsK hγ hq h a t') := fun t' ↦
    ⟨fun _x ↦ by rw [distKernel_apply]; exact isProbabilityMeasure_shardCountMeasure n hγ _ _⟩
  by_cases ht : t < T
  · let w : ℝ := (2 / (T : ℝ)) * ((t : ℝ) / (T : ℝ))
    have hsm : StronglyMeasurable (weightedMartDiff s n hs hsK hγ hq h a T t) :=
      (weightedMartDiff_stronglyMeasurable s n hs hsK hγ hq h a T t).mono
        (MeasureTheory.Filtration.piLE.le (t + 1))
    have hint : Integrable (weightedMartDiff s n hs hsK hγ hq h a T t) μ :=
      Integrable.of_bound hsm.aestronglyMeasurable (2 * h * (s : ℝ) / (T : ℝ))
        (abs_weightedMartDiff_ae_le s n hs hsK hγ hq hh a T t)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (MeasureTheory.Filtration.piLE.le t) hint
      (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_)
      aestronglyMeasurable_zero).symm
    simp only [integral_zero]
    rw [MeasureTheory.Filtration.piLE_eq_comap_frestrictLe] at hA
    obtain ⟨B, hB_meas, rfl⟩ := hA
    let φ : (Π i : Finset.Iic t, DistState K i) × DistState K (t + 1) → ℝ := fun p ↦
      w * (stepCondExpFromPrefix s n hs hsK hγ hq h a t p.1 -
        stepRoundInnerFromPair n γ h a t p.1 p.2)
    let proj : (Π i : ℕ, DistState K i) →
        (Π i : Finset.Iic t, DistState K i) × DistState K (t + 1) :=
      fun ω ↦ (frestrictLe t ω, ω (t + 1))
    have hproj_meas : Measurable proj := by fun_prop
    have hcomp : weightedMartDiff s n hs hsK hγ hq h a T t = φ ∘ proj := by
      ext ω
      rw [weightedMartDiff_def, ite_eq_left_iff.mpr fun nh ↦ absurd ht nh,
        stepMartDiff_eq_fromPrefix]; rfl
    have hpre : frestrictLe t ⁻¹' B = proj ⁻¹' (B ×ˢ Set.univ) := by ext ω; simp [proj]
    have hφ_meas : Measurable φ := measurable_of_countable φ
    have hdirac_prob : IsProbabilityMeasure
        (@Measure.dirac (DistState K 0) (instMeasurableSpaceDistState K 0) PUnit.unit) :=
      @Measure.dirac.isProbabilityMeasure (DistState K 0) (instMeasurableSpaceDistState K 0)
        PUnit.unit
    have hmap_eq : (μ.map (frestrictLe t)) ⊗ₘ distKernel s n hs hsK hγ hq h a t =
        μ.map proj := by
      dsimp only [μ]; rw [distTrajMeasure_def]
      exact ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    have hφ_int : Integrable φ
        ((μ.map (frestrictLe t)) ⊗ₘ distKernel s n hs hsK hγ hq h a t) := by
      rw [hmap_eq]
      refine (integrable_map_measure hφ_meas.aestronglyMeasurable hproj_meas.aemeasurable).mpr ?_
      rwa [← hcomp]
    have hcomp_app : ∀ ω, weightedMartDiff s n hs hsK hγ hq h a T t ω = φ (proj ω) :=
      fun ω ↦ congrFun hcomp ω
    rw [hpre]
    simp_rw [hcomp_app]
    rw [← setIntegral_map (hB_meas.prod MeasurableSet.univ)
        hφ_meas.aestronglyMeasurable hproj_meas.aemeasurable,
      ← hmap_eq, Measure.setIntegral_compProd hB_meas MeasurableSet.univ hφ_int.integrableOn]
    refine (setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_).symm
    rw [setIntegral_univ]
    have hinner_int : Integrable (fun k ↦ stepRoundInnerFromPair n γ h a t x k)
        (distKernel s n hs hsK hγ hq h a t x) := by
      rw [distKernel_apply]; exact integrable_shardCountMeasure n hγ _ _ (E := ℝ) _
    have hce : stepCondExpFromPrefix s n hs hsK hγ hq h a t x =
        ∫ k, stepRoundInnerFromPair n γ h a t x k ∂(distKernel s n hs hsK hγ hq h a t x) := rfl
    change ∫ k, w * (stepCondExpFromPrefix s n hs hsK hγ hq h a t x -
        stepRoundInnerFromPair n γ h a t x k) ∂(distKernel s n hs hsK hγ hq h a t x) = 0
    rw [integral_const_mul, integral_sub (integrable_const _) hinner_int, integral_const]
    have hprob_x : IsProbabilityMeasure (distKernel s n hs hsK hγ hq h a t x) := by
      rw [distKernel_apply]; exact isProbabilityMeasure_shardCountMeasure n hγ _ _
    simp only [Measure.real_def, hprob_x.measure_univ, ENNReal.toReal_one, one_smul, ← hce]
    ring
  · have hzero : weightedMartDiff s n hs hsK hγ hq h a T t = 0 := by
      ext ω; rw [weightedMartDiff_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' ht]; rfl
    rw [hzero, condExp_zero]

/-! ### Telescoping Distance Bounds and Azuma–Hoeffding Tail Concentration -/

private lemma two_mul_t_shortfall_le_weightedMartDiff {K s n T : ℕ}
    (hs : 0 < s) (hsK : s ≤ K) (hn : 0 < n) (hT : 0 < T)
    {γ β q c h : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hγβ : γ + β ≤ 1) (hq : 0 ≤ q)
    (hc0 : 0 < c) (hc1 : c < 1) (hh_rep : h ≤ hRepaired K s n γ q c)
    (a : RandAdvStrategy K β) (ω : Π i : ℕ, DistState K i) {t : ℕ} (hlt : t < T) :
    2 * (t : ℝ) *
        (h * ∑ i : Fin K, shortfallVec h (trajAvgFracFull n γ a ω t) i -
          ∑ i : Fin K, shortfallVec h (trajAvgFracFull n γ a ω t) i * trajRoundFrac n γ a ω t i) ≤
      (T : ℝ) ^ 2 * weightedMartDiff s n hs hsK hγ hq h a T t ω := by
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let u := shortfallVec h (trajAvgFracFull n γ a ω t)
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ shortfallVec_nonneg h _ i
  let adv : (Option (Fin K) → ℕ) → (Fin K → ℝ) :=
    fun k ↦ a.choose t (trajHist n γ a t (frestrictLe t ω)) (shardEmpPower n γ k)
  have hssi := stochastic_strategy_space_ineq hs hsK hn hγ hβ hγβ hq hc0 hc1 hu_nn
    (isSubHonestAlloc_f2sDistAlloc hs hsK hγ hq hu_nn) adv (fun k ↦ a.valid t _ _)
  have hssi_rw : hRepaired K s n γ q c * (∑ i : Fin K, u i) ≤
      stepCondExp s n hs hsK hγ hq h a t ω := by
    rw [stepCondExp_def]; convert hssi using 3
    rw [trajAlloc_def, trajShortfall_frestrictLe_eq]
  have hh_ssi : h * (∑ i : Fin K, u i) ≤ stepCondExp s n hs hsK hγ hq h a t ω :=
    (mul_le_mul_of_nonneg_right hh_rep (Finset.sum_nonneg fun i _ ↦ hu_nn i)).trans hssi_rw
  have hmart : h * (∑ i : Fin K, u i) - ∑ i : Fin K, u i * trajRoundFrac n γ a ω t i ≤
      stepMartDiff s n hs hsK hγ hq h a t ω := by rw [stepMartDiff_def]; linarith
  have hw_eq : (T : ℝ) ^ 2 * weightedMartDiff s n hs hsK hγ hq h a T t ω =
      2 * (t : ℝ) * stepMartDiff s n hs hsK hγ hq h a t ω := by
    rw [weightedMartDiff_def, ite_eq_left_iff.mpr fun nh ↦ absurd hlt nh]
    field_simp [hTr.ne']
  rw [hw_eq]
  exact mul_le_mul_of_nonneg_left hmart (by positivity : 0 ≤ 2 * (t : ℝ))

private lemma trajDistSq_le_of_step_const {K s n T : ℕ} (hT : 0 < T)
    {γ q h β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (hs : 0 < s) (hsK : s ≤ K)
    (a : RandAdvStrategy K β) (ω : Π i : ℕ, DistState K i) (C : ℝ)
    (hstep : ∀ t ∈ Finset.range T,
      ((t + 1 : ℝ) ^ 2) * trajDistSq n γ h a ω (t + 1) -
          (t : ℝ) ^ 2 * trajDistSq n γ h a ω t ≤
        C + (T : ℝ) ^ 2 * weightedMartDiff s n hs hsK hγ hq h a T t ω) :
    trajDistSq n γ h a ω T ≤
      C / (T : ℝ) + ∑ t ∈ Finset.range T, weightedMartDiff s n hs hsK hγ hq h a T t ω := by
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum := Finset.sum_le_sum hstep
  have htel : ∑ t ∈ Finset.range T, (((t + 1 : ℝ) ^ 2) * trajDistSq n γ h a ω (t + 1) -
      (t : ℝ) ^ 2 * trajDistSq n γ h a ω t) = (T : ℝ) ^ 2 * trajDistSq n γ h a ω T := by
    have h' := Finset.sum_range_sub (fun t ↦ (t : ℝ) ^ 2 * trajDistSq n γ h a ω t) T
    simp only [Nat.cast_add, Nat.cast_one] at h'
    simpa [Nat.cast_zero, zero_pow two_ne_zero, zero_mul, sub_zero] using h'
  rw [htel, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ (T : ℝ) ^ 2)
  rwa [show ((T : ℝ) ^ 2 * trajDistSq n γ h a ω T) / (T : ℝ) ^ 2 = trajDistSq n γ h a ω T by
      field_simp [hTr.ne'],
    show ((T : ℝ) * C + (T : ℝ) ^ 2 *
        ∑ t ∈ Finset.range T, weightedMartDiff s n hs hsK hγ hq h a T t ω) / (T : ℝ) ^ 2 =
      C / (T : ℝ) + ∑ t ∈ Finset.range T, weightedMartDiff s n hs hsK hγ hq h a T t ω by
      field_simp [hTr.ne']] at hdiv

/-- Telescoping Blackwell distance inequality along every trajectory:
`trajDistSq ω T ≤ (max h (1 - h))^2 * K / T + ∑ t ∈ range T, weightedMartDiff ... T t ω`. -/
theorem trajDistSq_le_add_sum_weightedMartDiff {K s n T : ℕ}
    (hs : 0 < s) (hsK : s ≤ K) (hn : 0 < n) (hT : 0 < T)
    {γ β q c h : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hγβ : γ + β ≤ 1) (hq : 0 ≤ q)
    (hc0 : 0 < c) (hc1 : c < 1) (hh0 : 0 ≤ h) (hh_rep : h ≤ hRepaired K s n γ q c)
    (a : RandAdvStrategy K β) (ω : Π i : ℕ, DistState K i) :
    trajDistSq n γ h a ω T ≤
      (max h (1 - h)) ^ 2 * (K : ℝ) / (T : ℝ) +
        ∑ t ∈ Finset.range T, weightedMartDiff s n hs hsK hγ hq h a T t ω := by
  have hh1 : h ≤ 1 := hh_rep.trans
    ((hRepaired_le_target hs hsK hγ hq hc0.le hc1.le).trans (by linarith))
  refine trajDistSq_le_of_step_const hT hγ hq hs hsK a ω ((max h (1 - h)) ^ 2 * (K : ℝ))
    fun t ht ↦ ?_
  rw [trajDistSq_def, trajDistSq_def]
  have hdet := distSq_step_bound hh0 hh1
    (trajAvgFracFull_le_one n hγ.le a ω t)
    (trajRoundFrac_nonneg n hγ.le a ω t) (trajRoundFrac_le_one n hγ.le a ω t)
    (trajAvgFracFull_le_one n hγ.le a ω (t + 1)) (trajAvgFracFull_succ_rec n γ a ω t)
  have hmart := two_mul_t_shortfall_le_weightedMartDiff hs hsK hn hT hγ hβ hγβ hq hc0 hc1
    hh_rep a ω (Finset.mem_range.mp ht)
  linarith

/-- Sharp almost-sure telescoping Blackwell distance inequality using the top-`s` support
restriction: `trajDistSq ω T ≤ h^2 * K / T + s / T + ∑ t ∈ range T, weightedMartDiff ...`. -/
theorem trajDistSq_ae_le_h_sq_add_s_div_T {K s n T : ℕ}
    (hs : 0 < s) (hsK : s ≤ K) (hn : 0 < n) (hT : 0 < T)
    {γ β q c h : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hγβ : γ + β ≤ 1) (hq : 0 ≤ q)
    (hc0 : 0 < c) (hc1 : c < 1) (hh0 : 0 ≤ h) (hh_rep : h ≤ hRepaired K s n γ q c)
    (a : RandAdvStrategy K β) :
    ∀ᵐ ω ∂(distTrajMeasure s n hs hsK hγ hq h a),
      trajDistSq n γ h a ω T ≤
        h ^ 2 * (K : ℝ) / (T : ℝ) + (s : ℝ) / (T : ℝ) +
          ∑ t ∈ Finset.range T, weightedMartDiff s n hs hsK hγ hq h a T t ω := by
  have hh1 : h ≤ 1 := hh_rep.trans
    ((hRepaired_le_target hs hsK hγ hq hc0.le hc1.le).trans (by linarith))
  filter_upwards [ae_not_mem_topSSet_eq_zero s n hs hsK hγ hq h a] with ω hω
  rw [show h ^ 2 * (K : ℝ) / (T : ℝ) + (s : ℝ) / (T : ℝ) =
    (h ^ 2 * (K : ℝ) + (s : ℝ)) / (T : ℝ) by ring]
  refine trajDistSq_le_of_step_const hT hγ hq hs hsK a ω (h ^ 2 * (K : ℝ) + (s : ℝ))
    fun t ht ↦ ?_
  rw [trajDistSq_def, trajDistSq_def]
  let S := topSSet s (shortfallVec h (trajAvgFracFull n γ a ω t))
  have hsupp : ∀ i ∉ S, trajRoundFrac n γ a ω t i = 0 := by
    intro i hi
    have hnot : i ∉ topSSet s (trajShortfall n γ h a t (frestrictLe t ω)) := by
      rwa [trajShortfall_frestrictLe_eq]
    have hcount0 : ω (t + 1) (some i) = 0 := hω t i hnot
    have hpow0 : trajEmpPower n γ ω t i = 0 :=
      (trajEmpPower_apply n γ ω t i).trans
        ((shardEmpPower_apply n γ (ω (t + 1)) i).trans (by rw [hcount0]; simp))
    rw [trajRoundFrac_apply, honestFrac_zero_left hpow0]
  have hdet := distSq_step_bound_of_support hh0 hh1 S
    (trajAvgFracFull_le_one n hγ.le a ω t)
    (trajRoundFrac_nonneg n hγ.le a ω t) (trajRoundFrac_le_one n hγ.le a ω t)
    hsupp (trajAvgFracFull_le_one n hγ.le a ω (t + 1)) (trajAvgFracFull_succ_rec n γ a ω t)
  have hScard : (S.card : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (topSSet_card_le s _)
  have hmart := two_mul_t_shortfall_le_weightedMartDiff hs hsK hn hT hγ hβ hγβ hq hc0 hc1
    hh_rep a ω (Finset.mem_range.mp ht)
  linarith

private lemma azuma_hoeffding_ge_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : MeasureTheory.Filtration ℕ m₀}
    {D : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (h_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t))
    (hc : ∀ t, 0 ≤ c t) (h_bound : ∀ t, ∀ᵐ ω ∂P, |D t ω| ≤ c t)
    (h_mart : ∀ t, P[D t | ℱ t] =ᵐ[P] 0) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ∑ t ∈ Finset.range n, D t ω} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ t ∈ Finset.range n, c t ^ 2)) := by
  let Y : ℕ → Ω → ℝ := fun | 0 => fun _ ↦ 0 | t + 1 => D t
  let b : ℕ → NNReal := fun | 0 => 0 | t + 1 => NNReal.mk (c t) (hc t)
  have hY_adapt : StronglyAdapted ℱ Y := by
    rintro (_ | t) <;> [exact stronglyMeasurable_const; exact h_adapted t]
  have hsum_Y : ∀ ω, ∑ i ∈ Finset.range (n + 1), Y i ω = ∑ t ∈ Finset.range n, D t ω :=
    fun ω ↦ by rw [Finset.sum_range_succ']; simp [Y]
  have hsum_b : ∑ i ∈ Finset.range (n + 1), (b i : ℝ) ^ 2 = ∑ t ∈ Finset.range n, c t ^ 2 := by
    rw [Finset.sum_range_succ']; simp [b]
  have h := TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences
    (μ := P) (Y := Y) (b := b) hY_adapt (n + 1)
    (fun i _ ↦ by
      cases i with
      | zero => exact ae_of_all _ fun _ ↦ by simp [Y, b]
      | succ k => exact h_bound k)
    (by simp [Y]) (fun i _ ↦ h_mart i) hε
  simpa only [hsum_Y, hsum_b] using h

/-- Azuma–Hoeffding half-tail bound (`δ / 2`) on the weighted martingale difference sum
(`0 < h`, `0 < δ ≤ 1`). -/
theorem azuma_weightedMartDiff_half_tail_le {K s n T : ℕ}
    (hs : 0 < s) (hsK : s ≤ K) (hT : 0 < T)
    {γ q h β δ : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (hh : 0 < h)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (a : RandAdvStrategy K β) :
    (distTrajMeasure s n hs hsK hγ hq h a).real
      {ω | 2 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)) ≤
        ∑ t ∈ Finset.range T, weightedMartDiff s n hs hsK hγ hq h a T t ω} ≤ δ / 2 := by
  let μ := distTrajMeasure s n hs hsK hγ hq h a
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_distTrajMeasure s n hs hsK hγ hq h a
  let c : ℕ → ℝ := fun _ ↦ 2 * h * (s : ℝ) / (T : ℝ)
  let ε : ℝ := 2 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ))
  have hsr : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have haz := azuma_hoeffding_ge_le
    (P := μ) (ℱ := MeasureTheory.Filtration.piLE)
    (D := weightedMartDiff s n hs hsK hγ hq h a T) (c := c)
    (fun t ↦ weightedMartDiff_stronglyMeasurable s n hs hsK hγ hq h a T t)
    (fun _ ↦ by dsimp [c]; positivity)
    (fun t ↦ abs_weightedMartDiff_ae_le s n hs hsK hγ hq hh.le a T t)
    (fun t ↦ weightedMartDiff_condExp_ae_zero s n hs hsK hγ hq hh.le a T t)
    (ε := ε) T (by dsimp [ε]; positivity)
  have hsum_c : 2 * ∑ t ∈ Finset.range T, c t ^ 2 = 8 * h ^ 2 * (s : ℝ) ^ 2 / (T : ℝ) := by
    simp only [c, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hTr.ne']; ring
  have hε_sq : ε ^ 2 = 8 * h ^ 2 * (s : ℝ) ^ 2 * Real.log (2 / δ) / (T : ℝ) := by
    dsimp [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hexp_eq : -ε ^ 2 / (2 * ∑ t ∈ Finset.range T, c t ^ 2) = -Real.log (2 / δ) := by
    rw [hsum_c, hε_sq]; field_simp [hh.ne', hsr.ne', hTr.ne']
  calc
    μ.real {ω | ε ≤ ∑ t ∈ Finset.range T, weightedMartDiff s n hs hsK hγ hq h a T t ω}
      ≤ Real.exp (-ε ^ 2 / (2 * ∑ t ∈ Finset.range T, c t ^ 2)) := haz
    _ = Real.exp (-Real.log (2 / δ)) := by rw [hexp_eq]
    _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]

/-- Azuma–Hoeffding tail bound on the weighted martingale difference sum (`0 < h`, `0 < δ ≤ 1`).
-/
theorem azuma_weightedMartDiff_tail_le {K s n T : ℕ}
    (hs : 0 < s) (hsK : s ≤ K) (hT : 0 < T)
    {γ q h β δ : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (hh : 0 < h)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (a : RandAdvStrategy K β) :
    (distTrajMeasure s n hs hsK hγ hq h a).real
      {ω | 4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)) ≤
        ∑ t ∈ Finset.range T, weightedMartDiff s n hs hsK hγ hq h a T t ω} ≤ δ := by
  let μ := distTrajMeasure s n hs hsK hγ hq h a
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_distTrajMeasure s n hs hsK hγ hq h a
  have hsub :
      {ω | 4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)) ≤
        ∑ t ∈ Finset.range T, weightedMartDiff s n hs hsK hγ hq h a T t ω} ⊆
      {ω | 2 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)) ≤
        ∑ t ∈ Finset.range T, weightedMartDiff s n hs hsK hγ hq h a T t ω} := fun ω hω ↦ by
    have hnn : 0 ≤ h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)) := by positivity
    exact (by linarith : 2 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)) ≤
      4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ))).trans hω
  exact ((measureReal_mono hsub (measure_ne_top μ _)).trans
    (azuma_weightedMartDiff_half_tail_le hs hsK hT hγ hq hh hδ0 hδ1 a)).trans (by linarith)

end Papers.arxiv_2005_09610
