module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Gaitonde, Eva Tardos, "Virtues of
   Patience in Strategic Queuing Systems", arXiv:2011.10205 (v1),
   https://arxiv.org/abs/2011.10205. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10205.WindowDecrease

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ConditionalProbability

/-!
# Uniform Overshoot Tails, Moments, and Weighted Group Lower Bounds

This module establishes uniform geometric and exponential tail bounds and uniform `L^r` moment
bounds for the future-arrival overshoot process `queueOvershoot`, and proves the weighted group
age lower bounds for both initial and separated priority groups (Proposition 4.3) in
`arXiv:2011.10205v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_10205.measureReal_queueOvershoot_gt_le`,
  `Papers.arxiv_2011_10205.measureReal_queueOvershoot_gt_le_exp`,
  `Papers.arxiv_2011_10205.measureReal_queueOvershoot_gt_eq_zero_of_lam_eq_one`,
  `Papers.arxiv_2011_10205.integrable_rpow_queueOvershoot`,
  `Papers.arxiv_2011_10205.exists_uniform_rpow_moment_bound_queueOvershoot`: uniform geometric and
  exponential tail bounds and uniform `L^r` integrability/moment bounds on `queueOvershoot`.
* `Papers.arxiv_2011_10205.queueAge_weighted_sum_S1_lower_bound`,
  `Papers.arxiv_2011_10205.queueAge_weighted_sum_firstGroup_lower_bound`: initial-window weighted
  group age lower bounds starting from `t = 0`.
* `Papers.arxiv_2011_10205.queueAge_weighted_sum_sep_lower_bound_cond`,
  `Papers.arxiv_2011_10205.queueAge_weighted_sum_sep_lower_bound`,
  `Papers.arxiv_2011_10205.queueAge_weighted_sum_group_lower_bound_fullGroups`,
  `Papers.arxiv_2011_10205.queueAge_weighted_sum_group_lower_bound_algGroups`: conditional and
  unconditional separated-group weighted age lower bounds and specializations to `fullGroups` and
  `algGroups`.

## Source correspondence

* Weighted group age lower bounds (`arXiv:2011.10205v1`, Proposition 4.3):
  `queueAge_weighted_sum_S1_lower_bound`, `queueAge_weighted_sum_firstGroup_lower_bound`,
  `queueAge_weighted_sum_sep_lower_bound_cond`, `queueAge_weighted_sum_sep_lower_bound`,
  `queueAge_weighted_sum_group_lower_bound_fullGroups`,
  `queueAge_weighted_sum_group_lower_bound_algGroups`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2011_10205

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Uniform tail and `L^r` moment bounds for `queueOvershoot` -/

private lemma queueOvershoot_gt_implies_exists_gap {n m : ℕ} {t : ℕ} {ω : QueueSampleSpace n m}
    {i : Fin n} {x : ℝ} (hx : 0 ≤ x) (hgt : x < queueOvershoot t ω i) :
    ∃ k < t, Nat.floor x + 1 + k < queueStepGap (t - 1 - k) i ω := by
  have ht_pos : 0 < t := by
    by_contra h; obtain rfl : t = 0 := by omega
    rw [queueOvershoot_zero] at hgt; linarith
  let S : Finset ℕ := (Finset.range t).filter fun s ↦ queueOvershoot s ω i < 1
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ht_pos, by rw [queueOvershoot_zero]; norm_num⟩⟩
  let s : ℕ := S.max' hS_ne
  rcases Finset.mem_filter.mp (Finset.max'_mem S hS_ne) with ⟨hs_range, hs_lt1⟩
  have hs_lt : s < t := Finset.mem_range.mp hs_range
  have hge1 : ∀ r, s < r → r < t → 1 ≤ queueOvershoot r ω i := by
    intro r hsr hrt; by_contra hlt; push Not at hlt
    have hr_le : r ≤ s := Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrt, hlt⟩)
    omega
  have hlin : ∀ j : ℕ, s + 1 + j ≤ t →
      queueOvershoot (s + 1 + j) ω i = queueOvershoot (s + 1) ω i - (j : ℝ) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hstep := queueOvershoot_succ_of_one_le (hge1 (s + 1 + j) (by omega) (by omega))
      rw [show s + 1 + (j + 1) = (s + 1 + j) + 1 by omega, hstep, ih (by omega)]; push_cast; ring
  let k : ℕ := t - 1 - s
  have hsk : s + 1 + k = t := by omega
  have hts : t - 1 - k = s := by omega
  have hov_t : queueOvershoot t ω i = queueOvershoot (s + 1) ω i - (k : ℝ) := by
    rw [← hsk]; exact hlin k hsk.le
  have hov_s1_pos : 0 < queueOvershoot (s + 1) ω i := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have hov_s1_eq : queueOvershoot (s + 1) ω i =
      (queueTimestamp (s + 1) ω i : ℝ) - ((s + 1 : ℕ) : ℝ) := by
    rw [queueOvershoot_def] at hov_s1_pos ⊢
    exact max_eq_right ((lt_max_iff.mp hov_s1_pos).resolve_left (lt_irrefl 0)).le
  have hts_s_le : queueTimestamp s ω i ≤ (s : ℤ) := by
    rw [queueOvershoot_def] at hs_lt1
    have hdiff : (queueTimestamp s ω i : ℝ) - (s : ℝ) < 1 := (le_max_right 0 _).trans_lt hs_lt1
    have hlt_z : queueTimestamp s ω i < (s : ℤ) + 1 := by
      exact_mod_cast (by linarith : (queueTimestamp s ω i : ℝ) < (s : ℝ) + 1)
    omega
  have hts_s1_le : queueTimestamp (s + 1) ω i ≤ (s : ℤ) + (queueStepGap s i ω : ℤ) := by
    rw [queueTimestamp_succ]; split_ifs <;> omega
  have hov_s1_le : queueOvershoot (s + 1) ω i ≤ (queueStepGap s i ω : ℝ) - 1 := by
    rw [hov_s1_eq]
    have hcast : (queueTimestamp (s + 1) ω i : ℝ) ≤ (s : ℝ) + (queueStepGap s i ω : ℝ) := by
      exact_mod_cast hts_s1_le
    push_cast; linarith
  have hcast_lt : ((Nat.floor x + 1 + k : ℕ) : ℝ) < (queueStepGap s i ω : ℝ) := by
    push_cast; linarith [Nat.floor_le hx]
  exact ⟨k, by omega, hts.symm ▸ (Nat.cast_lt.mp hcast_lt)⟩

private lemma projIcc_ne_zero_of_pos {x : ℝ} (hx : 0 < x) :
    Set.projIcc 0 1 zero_le_one x ≠ 0 := by
  intro h; have hval : (Set.projIcc 0 1 zero_le_one x : ℝ) = 0 := congrArg Subtype.val h
  rw [Set.coe_projIcc] at hval
  have hpos : (0 : ℝ) < max 0 (min 1 x) := lt_max_of_lt_right (lt_min zero_lt_one hx)
  linarith

private lemma coe_projIcc_eq_self {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (Set.projIcc 0 1 zero_le_one x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx₀, hx₁⟩)

private lemma measureReal_queueOvershoot_gt_le_succ {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) {lam : Fin n → ℝ} {i : Fin n}
    (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1) (t : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (queueMeasure p μ lam).real {ω | x < queueOvershoot t ω i} ≤
      (lam i)⁻¹ * (1 - lam i) ^ (Nat.floor x + 1) := by
  let P := queueMeasure p μ lam
  have hsub : {ω | x < queueOvershoot t ω i} ⊆
      ⋃ k ∈ Finset.range t,
        {ω : QueueSampleSpace n m | Nat.floor x + 1 + k < queueStepGap (t - 1 - k) i ω} := by
    intro ω hω
    obtain ⟨k, hk, hgap⟩ := queueOvershoot_gt_implies_exists_gap hx hω
    exact Set.mem_biUnion (Finset.mem_range.mpr hk) hgap
  have htail : ∀ k ∈ Finset.range t,
      P.real {ω : QueueSampleSpace n m | Nat.floor x + 1 + k < queueStepGap (t - 1 - k) i ω} =
        (1 - lam i) ^ (Nat.floor x + 1 + k) := fun k _ ↦ by
    have hm_gap : Measurable (@queueStepGap n m (t - 1 - k) i) := by
      rw [queueStepGap_def]; fun_prop
    have hpre : {ω : QueueSampleSpace n m |
        Nat.floor x + 1 + k < queueStepGap (t - 1 - k) i ω} =
        (@queueStepGap n m (t - 1 - k) i) ⁻¹' Set.Ioi (Nat.floor x + 1 + k) := rfl
    rw [hpre, ← map_measureReal_apply hm_gap measurableSet_Ioi,
      (hasLaw_queueStepGap p μ lam (t - 1 - k) i).map_eq,
      shiftedGeometricMeasure_real_Ioi (projIcc_ne_zero_of_pos hlam_pos),
      coe_projIcc_eq_self hlam_pos.le hlam_le]
  have hgeom : ∑ k ∈ Finset.range t, (1 - lam i) ^ k ≤ (lam i)⁻¹ := by
    rw [geom_sum_eq (by linarith : (1 - lam i : ℝ) ≠ 1)]
    have hpow_nn : 0 ≤ (1 - lam i) ^ t := pow_nonneg (sub_nonneg.mpr hlam_le) t
    have hrew : ((1 - lam i) ^ t - 1) / (1 - lam i - 1) = (1 - (1 - lam i) ^ t) / lam i := by
      field_simp [hlam_pos.ne']; ring
    rw [hrew, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hlam_pos.le) (by linarith)
  calc P.real {ω | x < queueOvershoot t ω i}
      ≤ P.real (⋃ k ∈ Finset.range t,
          {ω : QueueSampleSpace n m | Nat.floor x + 1 + k < queueStepGap (t - 1 - k) i ω}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ k ∈ Finset.range t, P.real {ω : QueueSampleSpace n m |
          Nat.floor x + 1 + k < queueStepGap (t - 1 - k) i ω} :=
        measureReal_biUnion_finset_le _ _
    _ = (1 - lam i) ^ (Nat.floor x + 1) * ∑ k ∈ Finset.range t, (1 - lam i) ^ k := by
        rw [Finset.sum_congr rfl htail, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ pow_add _ _ _
    _ ≤ (1 - lam i) ^ (Nat.floor x + 1) * (lam i)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (pow_nonneg (sub_nonneg.mpr hlam_le) _)
    _ = (lam i)⁻¹ * (1 - lam i) ^ (Nat.floor x + 1) := mul_comm _ _

/-- Uniform geometric tail bound on `queueOvershoot t ω i` across all time steps `t : ℕ`. -/
theorem measureReal_queueOvershoot_gt_le {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    {lam : Fin n → ℝ} {i : Fin n} (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1)
    (t : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (queueMeasure p μ lam).real {ω | x < queueOvershoot t ω i} ≤
      (lam i)⁻¹ * (1 - lam i) ^ Nat.floor x := by
  refine (measureReal_queueOvershoot_gt_le_succ p μ hlam_pos hlam_le t hx).trans ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hlam_le) _) (by linarith))
    (inv_nonneg.mpr hlam_pos.le)

/-- Uniform exponential tail bound on `queueOvershoot t ω i` for all `0 < lam i ≤ 1`, `0 ≤ x`,
and `t : ℕ`. -/
theorem measureReal_queueOvershoot_gt_le_exp {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    {lam : Fin n → ℝ} {i : Fin n} (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1)
    (t : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (queueMeasure p μ lam).real {ω | x < queueOvershoot t ω i} ≤
      (lam i)⁻¹ * Real.exp (-lam i * x) := by
  refine (measureReal_queueOvershoot_gt_le_succ p μ hlam_pos hlam_le t hx).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlam_pos.le)
  have h1 : (1 - lam i) ^ (Nat.floor x + 1) ≤ (Real.exp (-lam i)) ^ (Nat.floor x + 1) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hlam_le) (by linarith [Real.add_one_le_exp (-lam i)]) _
  have h2 : x < ((Nat.floor x + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
  exact h1.trans ((Real.exp_nat_mul (-lam i) _).symm.le.trans (Real.exp_le_exp.mpr (by nlinarith)))

/-- When `lam i = 1`, `queueOvershoot t ω i` vanishes almost surely (`P.real {x < overshoot} = 0`
for every `x ≥ 0`). -/
theorem measureReal_queueOvershoot_gt_eq_zero_of_lam_eq_one {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) {lam : Fin n → ℝ} {i : Fin n} (hlam_one : lam i = 1)
    (t : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (queueMeasure p μ lam).real {ω | x < queueOvershoot t ω i} = 0 := by
  have hle := measureReal_queueOvershoot_gt_le_succ p μ (hlam_one ▸ zero_lt_one)
    (hlam_one ▸ le_rfl) t hx
  rw [hlam_one, sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero] at hle
  exact le_antisymm hle measureReal_nonneg

private lemma summable_rpow_mul_exp_neg {a : ℝ} (ha : 0 < a) (r : ℝ) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ r * Real.exp (-a * (k : ℝ))) := by
  let q : ℕ := Nat.ceil r
  let C : ℝ := (q.factorial : ℝ) / (a / 2) ^ q * Real.exp (a / 2)
  have hgeom : Summable (fun k : ℕ ↦ C * (Real.exp (-(a / 2))) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
  have hrpow_le : ((k + 1 : ℕ) : ℝ) ^ r ≤ ((k + 1 : ℕ) : ℝ) ^ q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) (Nat.le_ceil r)
  have hfact := Real.pow_div_factorial_le_exp ((a / 2) * ((k + 1 : ℕ) : ℝ)) (by positivity) q
  rw [mul_pow, mul_div_assoc] at hfact
  have haq_pos : 0 < (a / 2) ^ q := pow_pos (by positivity) q
  have hfact_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have hpow_le : ((k + 1 : ℕ) : ℝ) ^ q ≤
      ((q.factorial : ℝ) / (a / 2) ^ q) * Real.exp ((a / 2) * ((k + 1 : ℕ) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hfact (div_nonneg hfact_pos.le haq_pos.le)
    have hlhs : ((q.factorial : ℝ) / (a / 2) ^ q) *
        ((a / 2) ^ q * (((k + 1 : ℕ) : ℝ) ^ q / (q.factorial : ℝ))) = ((k + 1 : ℕ) : ℝ) ^ q := by
      field_simp [haq_pos.ne', hfact_pos.ne']
    linarith
  have hexp_eq : Real.exp ((a / 2) * ((k + 1 : ℕ) : ℝ)) * Real.exp (-a * (k : ℝ)) =
      Real.exp (a / 2) * (Real.exp (-(a / 2))) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  calc ((k + 1 : ℕ) : ℝ) ^ r * Real.exp (-a * (k : ℝ))
      ≤ ((k + 1 : ℕ) : ℝ) ^ q * Real.exp (-a * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hrpow_le (Real.exp_nonneg _)
    _ ≤ (((q.factorial : ℝ) / (a / 2) ^ q) * Real.exp ((a / 2) * ((k + 1 : ℕ) : ℝ))) *
          Real.exp (-a * (k : ℝ)) := mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
    _ = C * (Real.exp (-(a / 2))) ^ k := by dsimp only [C]; rw [mul_assoc, hexp_eq]; ring

private lemma lintegral_rpow_queueOvershoot_le {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    {lam : Fin n → ℝ} {i : Fin n} (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((queueOvershoot t ω i) ^ r) ∂(queueMeasure p μ lam) ≤
      ENNReal.ofReal (∑' k : ℕ, (lam i)⁻¹ *
        (((k + 1 : ℕ) : ℝ) ^ r * Real.exp (-lam i * (k : ℝ)))) := by
  let P := queueMeasure p μ lam
  let X : QueueSampleSpace n m → ℝ := fun ω ↦ queueOvershoot t ω i
  have hX_meas : Measurable X := ((continuous_apply i).comp_stronglyMeasurable
    ((stronglyAdapted_queueOvershoot n m t).mono ((queueFiltration n m).le t))).measurable
  let A : ℕ → Set (QueueSampleSpace n m) := fun k ↦
    if k = 0 then {ω | X ω ≤ 1} else {ω | (k : ℝ) < X ω ∧ X ω ≤ ((k + 1 : ℕ) : ℝ)}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦ by
    dsimp only [A]; split_ifs
    · exact measurableSet_le hX_meas measurable_const
    · exact (measurableSet_lt measurable_const hX_meas).inter
        (measurableSet_le hX_meas measurable_const)
  have hptw : ∀ ω, ENNReal.ofReal ((X ω) ^ r) ≤
      ∑' k : ℕ, (A k).indicator (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r)) ω := fun ω ↦ by
    let c : ℕ := Nat.ceil (X ω)
    let f_ind : ℕ → ℝ≥0∞ := fun k ↦
      (A k).indicator (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r)) ω
    by_cases hc : c ≤ 1
    · have hle1 : X ω ≤ 1 := (Nat.le_ceil (X ω)).trans (by exact_mod_cast hc)
      have hmem : ω ∈ A 0 := by simpa [A] using hle1
      have hpow : (X ω) ^ r ≤ ((0 + 1 : ℕ) : ℝ) ^ r := by
        simpa using Real.rpow_le_rpow (queueOvershoot_nonneg t ω i) hle1 hr
      calc ENNReal.ofReal ((X ω) ^ r) ≤ ENNReal.ofReal (((0 + 1 : ℕ) : ℝ) ^ r) :=
            ENNReal.ofReal_le_ofReal hpow
        _ = f_ind 0 := (Set.indicator_of_mem hmem
            (fun _ ↦ ENNReal.ofReal (((0 + 1 : ℕ) : ℝ) ^ r))).symm
        _ ≤ ∑' k : ℕ, f_ind k := le_tsum f_ind 0
    · let k : ℕ := c - 1
      have hk_ne : k ≠ 0 := by omega
      have hlt : (k : ℝ) < X ω := by
        by_contra hle; push Not at hle; have := Nat.ceil_le.mpr hle; omega
      have hle : X ω ≤ ((k + 1 : ℕ) : ℝ) := by rw [show k + 1 = c by omega]; exact Nat.le_ceil (X ω)
      have hmem : ω ∈ A k := by
        simp only [A, ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne, mem_ofPred]; exact ⟨hlt, hle⟩
      calc ENNReal.ofReal ((X ω) ^ r) ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r) :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (queueOvershoot_nonneg t ω i) hle hr)
        _ = f_ind k := (Set.indicator_of_mem hmem
            (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r))).symm
        _ ≤ ∑' j : ℕ, f_ind j := le_tsum f_ind k
  have hP_Ak : ∀ k : ℕ, P (A k) ≤ ENNReal.ofReal ((lam i)⁻¹ * Real.exp (-lam i * (k : ℝ))) := by
    intro k; by_cases hk : k = 0
    · subst hk
      have h1 : (1 : ℝ) ≤ (lam i)⁻¹ := (one_le_inv₀ hlam_pos).mpr hlam_le
      exact prob_le_one.trans (ENNReal.ofReal_one.symm.trans_le
        (ENNReal.ofReal_le_ofReal (by simp [h1])))
    · have hsub : A k ⊆ {ω | (k : ℝ) < queueOvershoot t ω i} := fun ω hω ↦ by
        simp only [A, ite_eq_right_iff.mpr fun h ↦ absurd h hk, mem_ofPred] at hω; exact hω.1
      calc P (A k) ≤ P {ω | (k : ℝ) < queueOvershoot t ω i} := measure_mono hsub
        _ = ENNReal.ofReal (P.real {ω | (k : ℝ) < queueOvershoot t ω i}) :=
            (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        _ ≤ ENNReal.ofReal ((lam i)⁻¹ * Real.exp (-lam i * (k : ℝ))) :=
            ENNReal.ofReal_le_ofReal
              (measureReal_queueOvershoot_gt_le_exp p μ hlam_pos hlam_le t (Nat.cast_nonneg k))
  have hsum := (summable_rpow_mul_exp_neg hlam_pos r).mul_left (lam i)⁻¹
  calc ∫⁻ ω, ENNReal.ofReal ((X ω) ^ r) ∂P
      ≤ ∫⁻ ω, ∑' k : ℕ, (A k).indicator
          (fun _ ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r)) ω ∂P := lintegral_mono hptw
    _ = ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r) * P (A k) := by
        rw [lintegral_tsum fun k ↦ (measurable_const.indicator (hA_meas k)).aemeasurable]
        exact tsum_congr fun k ↦ lintegral_indicator_const (hA_meas k) _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ r) *
          ENNReal.ofReal ((lam i)⁻¹ * Real.exp (-lam i * (k : ℝ))) :=
        tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left (hP_Ak k) zero_le
    _ = ENNReal.ofReal (∑' k : ℕ, (lam i)⁻¹ *
          (((k + 1 : ℕ) : ℝ) ^ r * Real.exp (-lam i * (k : ℝ)))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
        refine tsum_congr fun k ↦ ?_; rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

/-- Every nonnegative real power `(queueOvershoot t ω i) ^ r` is integrable under
`queueMeasure p μ lam` whenever `0 < lam i ≤ 1`. -/
theorem integrable_rpow_queueOvershoot {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    {lam : Fin n → ℝ} {i : Fin n} (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (t : ℕ) :
    Integrable (fun ω ↦ (queueOvershoot t ω i) ^ r) (queueMeasure p μ lam) := by
  have hX_meas : Measurable (fun ω : QueueSampleSpace n m ↦ queueOvershoot t ω i) :=
    ((continuous_apply i).comp_stronglyMeasurable
      ((stronglyAdapted_queueOvershoot n m t).mono ((queueFiltration n m).le t))).measurable
  refine ⟨(hX_meas.pow_const r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun ω : QueueSampleSpace n m ↦ ‖(queueOvershoot t ω i) ^ r‖ₑ) =
      fun ω : QueueSampleSpace n m ↦ ENNReal.ofReal ((queueOvershoot t ω i) ^ r) := by
    ext ω; rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (queueOvershoot_nonneg t ω i) r)]
  rw [heq]
  exact (lintegral_rpow_queueOvershoot_le p μ hlam_pos hlam_le hr t).trans_lt ENNReal.ofReal_lt_top

/-- Uniform `L^r` integrability and moment bound on `queueOvershoot t ω i` across all `t : ℕ`. -/
theorem exists_uniform_rpow_moment_bound_queueOvershoot {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) {lam : Fin n → ℝ} {i : Fin n} (hlam_pos : 0 < lam i) (hlam_le : lam i ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ C > 0, ∀ t : ℕ,
      Integrable (fun ω ↦ (queueOvershoot t ω i) ^ r) (queueMeasure p μ lam) ∧
        ∫ ω, (queueOvershoot t ω i) ^ r ∂(queueMeasure p μ lam) ≤ C := by
  let S_val : ℝ := ∑' k : ℕ, (lam i)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ r * Real.exp (-lam i * (k : ℝ)))
  have hS_nn : 0 ≤ S_val := tsum_nonneg fun _ ↦ by positivity
  refine ⟨S_val + 1, by linarith, fun t ↦ ?_⟩
  have hint := integrable_rpow_queueOvershoot p μ hlam_pos hlam_le hr t
  refine ⟨hint, ?_⟩
  have hnn : ∀ ω : QueueSampleSpace n m, 0 ≤ (queueOvershoot t ω i) ^ r := fun ω ↦
    Real.rpow_nonneg (queueOvershoot_nonneg t ω i) r
  have hle_lint := lintegral_rpow_queueOvershoot_le p μ hlam_pos hlam_le hr t
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)] at hle_lint
  linarith [(ENNReal.ofReal_le_ofReal_iff hS_nn).mp hle_lint]

/-! ### Deterministic algebraic lower bound and shared Witt helper -/

private lemma weighted_queueAge_add_sub_ge {n m : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (S : Finset (Fin n)) (t w : ℕ) (ω : QueueSampleSpace n m) :
    (w : ℝ) * arrivalSum lam S -
        (∑ k ∈ Finset.range w, ∑ i ∈ S, queueStepCleared (t + k) ω i) -
        (∑ i ∈ S, lam i * ∑ k ∈ Finset.range w,
          queueStepCleared (t + k) ω i * ((queueStepGap (t + k) i ω : ℝ) - (lam i)⁻¹)) -
        (∑ i ∈ S, lam i * queueOvershoot t ω i) ≤
      (∑ i ∈ S, lam i * queueAge (t + w) ω i) - (∑ i ∈ S, lam i * queueAge t ω i) := by
  have hper_i : ∀ i ∈ S,
      lam i * (w : ℝ) - (∑ k ∈ Finset.range w, queueStepCleared (t + k) ω i) -
          lam i * (∑ k ∈ Finset.range w,
            queueStepCleared (t + k) ω i * ((queueStepGap (t + k) i ω : ℝ) - (lam i)⁻¹)) -
          lam i * queueOvershoot t ω i ≤
        lam i * queueAge (t + w) ω i - lam i * queueAge t ω i := fun i _ ↦ by
    have hdiff := queueAge_add_sub t w ω i
    have hov_nn : 0 ≤ lam i * queueOvershoot (t + w) ω i :=
      mul_nonneg (hlam_pos i).le (queueOvershoot_nonneg (t + w) ω i)
    have hgap_split : lam i * (∑ k ∈ Finset.range w,
          queueStepCleared (t + k) ω i * (queueStepGap (t + k) i ω : ℝ)) =
        (∑ k ∈ Finset.range w, queueStepCleared (t + k) ω i) +
          lam i * (∑ k ∈ Finset.range w,
            queueStepCleared (t + k) ω i * ((queueStepGap (t + k) i ω : ℝ) - (lam i)⁻¹)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [(hlam_pos i).ne']; ring
    have hmul : lam i * queueAge (t + w) ω i - lam i * queueAge t ω i =
        lam i * (queueAge (t + w) ω i - queueAge t ω i) := by ring
    rw [hmul, hdiff]; linarith
  have hsum := Finset.sum_le_sum hper_i
  simp only [Finset.sum_sub_distrib] at hsum
  rw [← Finset.sum_mul, ← arrivalSum_apply, Finset.sum_comm] at hsum
  linarith

private lemma cond_witt_cleared_gap_upper_tail {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    {lam : Fin n → ℝ} {S : Finset (Fin n)} (hS : S.Nonempty) (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1)
    {α : ℝ} (hα : 0 < α) {t w : ℕ} (hw : 0 < w)
    {E₀ : Set (QueueSampleSpace n m)} (hE₀_meas : MeasurableSet[queueFiltration n m t] E₀)
    (hE₀_ne : queueMeasure p μ lam E₀ ≠ 0) {i : Fin n} (hi : i ∈ S) :
    (queueMeasure p μ lam).real (E₀ ∩ {ω | α * (w : ℝ) ≤ ∑ k ∈ Finset.range w,
        queueStepCleared (t + k) ω i * ((queueStepGap (t + k) i ω : ℝ) - (lam i)⁻¹)}) ≤
      Real.exp (-(S.inf' hS fun q ↦ (α / 4) * min (α * (lam q) ^ 2) (lam q)) * (w : ℝ)) *
        (queueMeasure p μ lam).real E₀ := by
  have hw_pos : 0 < (w : ℝ) := Nat.cast_pos.mpr hw
  rw [measureReal_inter_eq_cond_mul _ ((queueFiltration n m).le t E₀ hE₀_meas)]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  have hraw := measureReal_sum_queueStepCleared_mul_sub_ge_cond_le p μ lam
    (hlam i).1 (hlam i).2 t w hE₀_meas hE₀_ne (δ := α * (w : ℝ)) (by positivity)
  refine hraw.trans (Real.exp_le_exp.mpr ?_)
  have hdiv : α * (w : ℝ) / ((w : ℝ) / (lam i) ^ 2) = α * (lam i) ^ 2 := by
    field_simp [hw_pos.ne', (hlam i).1.ne']
  rw [hdiv]
  have hle := Finset.inf'_le (fun q ↦ (α / 4) * min (α * (lam q) ^ 2) (lam q)) hi
  nlinarith

/-! ### Initial-window weighted group lower bound (`t = 0`, Proposition 4.3) -/

private lemma ae_sum_queueStepCleared_eq_zero_of_expectedCleared_eq_zero {n m : ℕ}
    (p : StrategyProfile n m) {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1) {S : Finset (Fin n)}
    (hzero : expectedCleared p μ ∅ S = 0) (k : ℕ) :
    ∀ᵐ ω ∂(queueMeasure p μ lam), ∑ i ∈ S, queueStepCleared k ω i = 0 := by
  let P := queueMeasure p μ lam
  have hint := integrable_sum_queueStepCleared p μ lam k S
  have hnn : 0 ≤ fun ω : QueueSampleSpace n m ↦ ∑ i ∈ S, queueStepCleared k ω i :=
    fun ω ↦ Finset.sum_nonneg fun i _ ↦ queueStepCleared_nonneg k ω i
  have hce := condExp_sum_queueStepCleared_le_expectedCleared_empty p μ lam hμ k S
  rw [hzero] at hce
  have hint_le : ∫ ω, (∑ i ∈ S, queueStepCleared k ω i) ∂P ≤ 0 := by
    rw [← integral_condExp ((queueFiltration n m).le k)]
    exact (integral_mono_ae integrable_condExp (integrable_const 0) hce).trans_eq (by simp)
  exact (integral_eq_zero_iff_of_nonneg hnn hint).mp (le_antisymm hint_le (integral_nonneg hnn))

/-- **Initial-window weighted group lower bound (Proposition 4.3, `t = 0`):**
for any nonempty queue subset `S` and `ε > 0`, there exist `A, B > 0` independent of `w` such that
`∑_{i ∈ S} λ_i T^i_w ≥ (1 - (1 + ε) f(S | ∅)) w λ(S)` holds with probability at least
`1 - A exp (-B w)`. Handles both `clearRatio p μ lam ∅ S = 0` and `> 0`. -/
theorem queueAge_weighted_sum_S1_lower_bound {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1) (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1)
    {S : Finset (Fin n)} (hS : S.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ A > 0, ∃ B > 0, ∀ w : ℕ,
      (queueMeasure p μ lam).real
          {ω | ∑ i ∈ S, lam i * queueAge w ω i <
            (1 - (1 + ε) * clearRatio p μ lam ∅ S) * (w : ℝ) * arrivalSum lam S} ≤
        A * Real.exp (-B * (w : ℝ)) := by
  let P := queueMeasure p μ lam
  let f_val : ℝ := clearRatio p μ lam ∅ S
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ (hlam i).1
  have hS_pos : 0 < arrivalSum lam S := arrivalSum_pos hlam_pos hS
  have hf_nn : 0 ≤ f_val := clearRatio_nonneg p (fun j ↦ (hμ j).1) (fun i ↦ (hlam i).1.le) ∅ S
  have hexp_eq : expectedCleared p μ ∅ S = f_val * arrivalSum lam S := by
    dsimp only [f_val]; rw [clearRatio_apply, div_mul_cancel₀ _ hS_pos.ne']
  rcases hf_nn.eq_or_lt with hf0 | hf_pos
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun w ↦ ?_⟩
    have hzero_exp : expectedCleared p μ ∅ S = 0 := by rw [hexp_eq, ← hf0, zero_mul]
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range w, ∑ i ∈ S, queueStepCleared k ω i = 0 := by
      rw [Finset.eventually_all]
      exact fun k _ ↦ ae_sum_queueStepCleared_eq_zero_of_expectedCleared_eq_zero p hμ hzero_exp k
    have hnull : P {ω | ∑ i ∈ S, lam i * queueAge w ω i <
        (1 - (1 + ε) * f_val) * (w : ℝ) * arrivalSum lam S} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hall)
      intro hgood
      have hclr_zero : ∀ k ∈ Finset.range w, ∀ i ∈ S, queueStepCleared k ω i = 0 := fun k hk i hi ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ queueStepCleared_nonneg k ω j).mp
          (hgood k hk) i hi
      have hge := weighted_queueAge_add_sub_ge hlam_pos S 0 w ω
      simp only [zero_add, queueAge_zero, mul_zero, Finset.sum_const_zero, sub_zero,
        queueOvershoot_zero] at hge
      have hsum1 : ∑ k ∈ Finset.range w, ∑ i ∈ S, queueStepCleared k ω i = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hgood k hk
      have hsum2 : ∑ i ∈ S, lam i * ∑ k ∈ Finset.range w,
          queueStepCleared k ω i * ((queueStepGap k i ω : ℝ) - (lam i)⁻¹) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.sum_eq_zero fun k hk ↦ by rw [hclr_zero k hk i hi, zero_mul], mul_zero]
      rw [hsum1, hsum2, sub_zero, sub_zero] at hge
      rw [← hf0, mul_zero, sub_zero, one_mul] at hω
      linarith [mem_ofPred.mp hω]
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
  · have hM_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    let α : ℝ := (ε / 2) * f_val
    have hα_pos : 0 < α := by positivity
    let c_az : ℝ := 2 * (α * arrivalSum lam S) ^ 2 / (S.card : ℝ) ^ 2
    let c_w : ℝ := S.inf' hS fun q ↦ (α / 4) * min (α * (lam q) ^ 2) (lam q)
    have hc_w_pos : 0 < c_w := (Finset.lt_inf'_iff hS).mpr fun q _ ↦
      mul_pos (by positivity) (lt_min (by have := (hlam q).1; positivity) (hlam q).1)
    let A : ℝ := 1 + (S.card : ℝ)
    let B : ℝ := min c_az c_w
    refine ⟨A, by positivity, B, lt_min (by positivity) hc_w_pos, fun w ↦ ?_⟩
    by_cases hw : w = 0
    · subst hw
      have hempty : {ω : QueueSampleSpace n m | ∑ i ∈ S, lam i * queueAge 0 ω i <
          (1 - (1 + ε) * f_val) * (0 : ℕ) * arrivalSum lam S} = ∅ := by
        ext ω; simp [queueAge_zero]
      rw [hempty, measureReal_empty]; positivity
    · have hw_nat : 0 < w := Nat.pos_of_ne_zero hw
      have hw_pos : 0 < (w : ℝ) := Nat.cast_pos.mpr hw_nat
      let B_az : Set (QueueSampleSpace n m) :=
        {ω | (w : ℝ) * expectedCleared p μ ∅ S + α * arrivalSum lam S * (w : ℝ) ≤
          ∑ k ∈ Finset.range w, ∑ i ∈ S, queueStepCleared k ω i}
      let B_witt : Fin n → Set (QueueSampleSpace n m) := fun i ↦
        {ω | α * (w : ℝ) ≤ ∑ k ∈ Finset.range w,
          queueStepCleared k ω i * ((queueStepGap k i ω : ℝ) - (lam i)⁻¹)}
      have hsub : {ω | ∑ i ∈ S, lam i * queueAge w ω i <
          (1 - (1 + ε) * f_val) * (w : ℝ) * arrivalSum lam S} ⊆
          B_az ∪ ⋃ i ∈ S, B_witt i := by
        intro ω hω; by_contra hnot
        rw [Set.mem_union, Set.mem_iUnion₂] at hnot; push Not at hnot
        rcases hnot with ⟨hn_az, hn_witt⟩
        have hclr_lt : ∑ k ∈ Finset.range w, ∑ i ∈ S, queueStepCleared k ω i <
            (w : ℝ) * expectedCleared p μ ∅ S + α * arrivalSum lam S * (w : ℝ) := not_le.mp hn_az
        have hgap_le : ∑ i ∈ S, lam i * ∑ k ∈ Finset.range w,
            queueStepCleared k ω i * ((queueStepGap k i ω : ℝ) - (lam i)⁻¹) ≤
            α * (w : ℝ) * arrivalSum lam S := by
          rw [arrivalSum_apply, Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [mul_comm (α * (w : ℝ)) (lam i)]
          exact mul_le_mul_of_nonneg_left (not_le.mp (hn_witt i hi)).le (hlam i).1.le
        have hge := weighted_queueAge_add_sub_ge hlam_pos S 0 w ω
        simp only [zero_add, queueAge_zero, mul_zero, Finset.sum_const_zero, sub_zero,
          queueOvershoot_zero] at hge
        have hcalc : (1 - (1 + ε) * f_val) * (w : ℝ) * arrivalSum lam S =
            (w : ℝ) * arrivalSum lam S -
              ((w : ℝ) * expectedCleared p μ ∅ S + α * arrivalSum lam S * (w : ℝ)) -
              α * (w : ℝ) * arrivalSum lam S := by rw [hexp_eq]; dsimp only [α]; ring
        linarith [mem_ofPred.mp hω]
      have haz_bd : P.real B_az ≤ Real.exp (-c_az * (w : ℝ)) := by
        have hraw := measureReal_sum_ge_of_condExp_le (P := P) (ℱ := queueFiltration n m)
          (X := fun k ω ↦ ∑ i ∈ S, queueStepCleared k ω i) (w := w)
          (M := (S.card : ℝ)) (μ_val := expectedCleared p μ ∅ S) (u := α * arrivalSum lam S * w)
          hM_pos (by positivity)
          (fun k _ ↦ Finset.stronglyMeasurable_fun_sum S fun i _ ↦
            stronglyMeasurable_queueStepCleared_coord k i)
          (fun k _ ↦ Filter.Eventually.of_forall fun ω ↦
            ⟨Finset.sum_nonneg fun i _ ↦ queueStepCleared_nonneg k ω i,
              (Finset.sum_le_sum fun i _ ↦ queueStepCleared_le_one k ω i).trans_eq (by simp)⟩)
          (fun k _ ↦ condExp_sum_queueStepCleared_le_expectedCleared_empty p μ lam hμ k S)
        refine hraw.trans_eq (congrArg Real.exp ?_)
        dsimp only [c_az]; field_simp [hw_pos.ne', hM_pos.ne']
      have hwitt_bd : ∀ i ∈ S, P.real (B_witt i) ≤ Real.exp (-c_w * (w : ℝ)) := fun i hi ↦ by
        simpa only [zero_add, Set.univ_inter, probReal_univ, mul_one] using
          cond_witt_cleared_gap_upper_tail p μ hS hlam hα_pos hw_nat
            (t := 0) (E₀ := Set.univ) MeasurableSet.univ (by simp) hi
      calc P.real {ω | ∑ i ∈ S, lam i * queueAge w ω i <
            (1 - (1 + ε) * f_val) * (w : ℝ) * arrivalSum lam S}
          ≤ P.real (B_az ∪ ⋃ i ∈ S, B_witt i) := measureReal_mono hsub (measure_ne_top P _)
        _ ≤ P.real B_az + ∑ i ∈ S, P.real (B_witt i) :=
            (measureReal_union_le B_az _).trans
              (add_le_add le_rfl (measureReal_biUnion_finset_le S B_witt))
        _ ≤ Real.exp (-c_az * (w : ℝ)) + (S.card : ℝ) * Real.exp (-c_w * (w : ℝ)) := by
            simpa using add_le_add haz_bd (Finset.sum_le_sum hwitt_bd)
        _ ≤ Real.exp (-B * (w : ℝ)) + (S.card : ℝ) * Real.exp (-B * (w : ℝ)) :=
            add_le_add (Real.exp_le_exp.mpr (by nlinarith [min_le_left c_az c_w]))
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith [min_le_right c_az c_w])) (Nat.cast_nonneg _))
        _ = A * Real.exp (-B * (w : ℝ)) := by dsimp only [A]; ring

/-- Specialization of `queueAge_weighted_sum_S1_lower_bound` to the first bottleneck group
`S₁ = nextBottleneckSet p μ lam ∅ Finset.univ` (Proposition 4.3). -/
theorem queueAge_weighted_sum_firstGroup_lower_bound {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    let S₁ := nextBottleneckSet p μ lam ∅ Finset.univ
    ∃ A > 0, ∃ B > 0, ∀ w : ℕ,
      (queueMeasure p μ lam).real
          {ω | ∑ i ∈ S₁, lam i * queueAge w ω i <
            (1 - (1 + ε) * clearRatio p μ lam ∅ S₁) * (w : ℝ) * arrivalSum lam S₁} ≤
        A * Real.exp (-B * (w : ℝ)) :=
  queueAge_weighted_sum_S1_lower_bound p
    (fun j ↦ ⟨hvalid.μ_nonneg j, hvalid.μ_le_one j⟩)
    (fun i ↦ ⟨hvalid.lam_pos i, (hvalid.lam_lt_one i).le⟩)
    (nextBottleneckSet_nonempty p μ lam ∅ ⟨⟨0, hn⟩, Finset.mem_univ _⟩) hε

/-! ### Separated-group weighted age lower bounds (Proposition 4.3) -/

private lemma prioritySeparation_along_window_of_gap_bound {n m : ℕ} {lam : Fin n → ℝ}
    {U S : Finset (Fin n)} (hU : U.Nonempty) (hS : S.Nonempty)
    {lam_min : ℝ} (hlam_min_pos : 0 < lam_min) (hlam_min_le : ∀ u ∈ U, lam_min ≤ lam u)
    {t w : ℕ} (hw : 0 < w) {ω : QueueSampleSpace n m}
    (hsep : 2 * (w : ℝ) / lam_min ≤
      U.inf' hU (fun u ↦ queueAge t ω u) - S.sup' hS (fun i ↦ queueAge t ω i))
    (hgap : ∀ u ∈ U, ∑ r ∈ Finset.range w, (queueStepGap (t + r) u ω : ℝ) <
      (3 / 2 : ℝ) * (w : ℝ) / lam u) :
    ∀ k < w,
      (∀ u ∈ U, queueTimestamp (t + k) ω u ≤ ((t + k : ℕ) : ℤ)) ∧
        ∀ u ∈ U, ∀ i ∈ S, queueTimestamp (t + k) ω u < queueTimestamp (t + k) ω i := by
  have hw_pos : 0 < (w : ℝ) := Nat.cast_pos.mpr hw
  have hsup_nn : 0 ≤ S.sup' hS (fun i ↦ queueAge t ω i) := by
    obtain ⟨i₀, hi₀⟩ := hS
    exact (queueAge_nonneg t ω i₀).trans (Finset.le_sup' (fun i ↦ queueAge t ω i) hi₀)
  intro k hk
  have hts_u_bound : ∀ u ∈ U, (queueTimestamp (t + k) ω u : ℝ) <
      (t : ℝ) - S.sup' hS (fun i ↦ queueAge t ω i) - (1 / 2 : ℝ) * (w : ℝ) / lam_min := by
    intro u hu
    have hu_age_ge : 2 * (w : ℝ) / lam_min + S.sup' hS (fun i ↦ queueAge t ω i) ≤
        queueAge t ω u := by linarith [Finset.inf'_le (fun u' ↦ queueAge t ω u') hu]
    have hu_age_pos : 0 < queueAge t ω u := by
      have : 0 < 2 * (w : ℝ) / lam_min := by positivity
      linarith
    have hu_age_eq : queueAge t ω u = (t : ℝ) - (queueTimestamp t ω u : ℝ) := by
      rw [queueAge_def] at hu_age_pos ⊢
      exact max_eq_right ((lt_max_iff.mp hu_age_pos).resolve_left (lt_irrefl 0)).le
    have hts_inc : (queueTimestamp (t + k) ω u : ℝ) - (queueTimestamp t ω u : ℝ) ≤
        ∑ r ∈ Finset.range w, (queueStepGap (t + r) u ω : ℝ) := by
      rw [queueTimestamp_add_sub]
      exact (Finset.sum_le_sum fun r _ ↦ mul_le_of_le_one_left (Nat.cast_nonneg _)
        (queueStepCleared_le_one (t + r) ω u)).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hk.le) fun _ _ _ ↦ Nat.cast_nonneg _)
    have hgap_u : ∑ r ∈ Finset.range w, (queueStepGap (t + r) u ω : ℝ) <
        (3 / 2 : ℝ) * (w : ℝ) / lam_min := (hgap u hu).trans_le
      (div_le_div_of_nonneg_left (by positivity) hlam_min_pos (hlam_min_le u hu))
    have hhalf_eq : 2 * (w : ℝ) / lam_min - (3 / 2 : ℝ) * (w : ℝ) / lam_min =
        (1 / 2 : ℝ) * (w : ℝ) / lam_min := by ring
    linarith
  have hpos : 0 < (1 / 2 : ℝ) * (w : ℝ) / lam_min := by positivity
  refine ⟨fun u hu ↦ ?_, fun u hu i hi ↦ ?_⟩
  · have htk : (t : ℝ) ≤ ((t + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right t k
    have hlt_z : queueTimestamp (t + k) ω u < ((t + k : ℕ) : ℤ) := by
      exact_mod_cast (by linarith [hts_u_bound u hu] :
        (queueTimestamp (t + k) ω u : ℝ) < ((t + k : ℕ) : ℝ))
    omega
  · have hi_sup : (t : ℝ) - (queueTimestamp t ω i : ℝ) ≤ S.sup' hS (fun i' ↦ queueAge t ω i') :=
      (le_max_right 0 _).trans
        (by rw [← queueAge_def]; exact Finset.le_sup' (fun i' ↦ queueAge t ω i') hi)
    have hi_mono : (queueTimestamp t ω i : ℝ) ≤ (queueTimestamp (t + k) ω i : ℝ) := by
      have hm := evalTimestamp_mono 0 queueRoute queueCoin (fun s ω' q ↦ queueStepGap s q ω')
        (Nat.le_add_right t k) ω i
      rw [← queueTimestamp_def] at hm; exact_mod_cast hm
    exact_mod_cast (by linarith [hts_u_bound u hu] :
      (queueTimestamp (t + k) ω u : ℝ) < (queueTimestamp (t + k) ω i : ℝ))

/-- **Conditioned separated-group weighted age lower bound (Proposition 4.3):**
for nonempty `U, S` with `0 < lam_min ≤ lam u` (`u ∈ U`) and overshoot budget
`δ_o < ε * clearRatio p μ lam U S`, there exist `A, B > 0` independent of `t, w, E₀` such
that for every `ℱ t`-measurable `E₀` enforcing
`2 w / lam_min ≤ min_{u ∈ U} T^u_t - max_{i ∈ S} T^i_t` and `queueOvershoot t ω i ≤ δ_o * w`
(`i ∈ S`), the weighted age increment failure probability on `E₀` is at most
`A * exp (-B * w) * P.real E₀`. -/
theorem queueAge_weighted_sum_sep_lower_bound_cond {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1) (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1)
    {U S : Finset (Fin n)} (hU : U.Nonempty) (hS : S.Nonempty)
    {lam_min : ℝ} (hlam_min_pos : 0 < lam_min) (hlam_min_le : ∀ u ∈ U, lam_min ≤ lam u)
    {ε δ_o : ℝ} (hδ_o_lt : δ_o < ε * clearRatio p μ lam U S) :
    ∃ A > 0, ∃ B > 0, ∀ (t w : ℕ) (E₀ : Set (QueueSampleSpace n m)),
      MeasurableSet[queueFiltration n m t] E₀ →
      (∀ ω ∈ E₀,
        2 * (w : ℝ) / lam_min ≤
          U.inf' hU (fun u ↦ queueAge t ω u) - S.sup' hS (fun i ↦ queueAge t ω i) ∧
        ∀ i ∈ S, queueOvershoot t ω i ≤ δ_o * (w : ℝ)) →
      (queueMeasure p μ lam).real
          (E₀ ∩ {ω | (∑ i ∈ S, lam i * queueAge (t + w) ω i) -
              (∑ i ∈ S, lam i * queueAge t ω i) <
            (1 - (1 + ε) * clearRatio p μ lam U S) * (w : ℝ) * arrivalSum lam S}) ≤
        A * Real.exp (-B * (w : ℝ)) * (queueMeasure p μ lam).real E₀ := by
  let P := queueMeasure p μ lam
  let f_val : ℝ := clearRatio p μ lam U S
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ (hlam i).1
  have hS_pos : 0 < arrivalSum lam S := arrivalSum_pos hlam_pos hS
  have hexp_eq : expectedCleared p μ U S = f_val * arrivalSum lam S := by
    dsimp only [f_val]; rw [clearRatio_apply, div_mul_cancel₀ _ hS_pos.ne']
  have hM_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  let α : ℝ := (ε * f_val - δ_o) / 2
  have hα_pos : 0 < α := half_pos (sub_pos.mpr hδ_o_lt)
  let c_az : ℝ := 2 * (α * arrivalSum lam S) ^ 2 / (S.card : ℝ) ^ 2
  let c_w : ℝ := S.inf' hS fun q ↦ (α / 4) * min (α * (lam q) ^ 2) (lam q)
  have hc_w_pos : 0 < c_w := (Finset.lt_inf'_iff hS).mpr fun q _ ↦
    mul_pos (by positivity) (lt_min (by have := (hlam q).1; positivity) (hlam q).1)
  let A : ℝ := 1 + (S.card : ℝ) + 6 * (n : ℝ)
  let B : ℝ := min c_az (min c_w (1 / 144 : ℝ))
  refine ⟨A, by positivity, B, lt_min (by positivity) (lt_min hc_w_pos (by norm_num)),
    fun t w E₀ hE₀_meas hE₀_cond ↦ ?_⟩
  have hE₀_mΩ : MeasurableSet E₀ := (queueFiltration n m).le t E₀ hE₀_meas
  by_cases hw : w = 0
  · subst hw
    have hempty : {ω : QueueSampleSpace n m | (∑ i ∈ S, lam i * queueAge (t + 0) ω i) -
        (∑ i ∈ S, lam i * queueAge t ω i) <
        (1 - (1 + ε) * f_val) * (0 : ℕ) * arrivalSum lam S} = ∅ := by ext ω; simp
    rw [hempty, Set.inter_empty, measureReal_empty]
    exact mul_nonneg (by positivity) measureReal_nonneg
  · by_cases hE₀_ne : P E₀ = 0
    · change P.real _ ≤ A * Real.exp (-B * (w : ℝ)) * P.real E₀
      simp only [measureReal_def, hE₀_ne, ENNReal.toReal_zero, mul_zero,
        measure_mono_null Set.inter_subset_left hE₀_ne, le_rfl]
    · have hw_nat : 0 < w := Nat.pos_of_ne_zero hw
      have hw_pos : 0 < (w : ℝ) := Nat.cast_pos.mpr hw_nat
      let sepAt : ℕ → Set (QueueSampleSpace n m) := fun k ↦
        {ω | (∀ u ∈ U, queueTimestamp (t + k) ω u ≤ ((t + k : ℕ) : ℤ)) ∧
          ∀ u ∈ U, ∀ i ∈ S, queueTimestamp (t + k) ω u < queueTimestamp (t + k) ω i}
      let X : ℕ → QueueSampleSpace n m → ℝ := fun k ω ↦
        (sepAt k).indicator (fun ω' ↦ ∑ i ∈ S, queueStepCleared (t + k) ω' i) ω
      let B_az : Set (QueueSampleSpace n m) :=
        {ω | (w : ℝ) * expectedCleared p μ U S + α * arrivalSum lam S * (w : ℝ) ≤
          ∑ k ∈ Finset.range w, X k ω}
      let B_witt : Fin n → Set (QueueSampleSpace n m) := fun i ↦
        {ω | α * (w : ℝ) ≤ ∑ k ∈ Finset.range w,
          queueStepCleared (t + k) ω i * ((queueStepGap (t + k) i ω : ℝ) - (lam i)⁻¹)}
      let B_gap : Set (QueueSampleSpace n m) :=
        {ω | ∃ i : Fin n, ∃ k ≤ w, (1 / 2 : ℝ) * (w : ℝ) / lam i ≤
          |(∑ j : Fin w with j.1 < k, (queueStepGap (t + j.1) i ω : ℝ)) - (k : ℝ) / lam i|}
      have hsub : E₀ ∩ {ω | (∑ i ∈ S, lam i * queueAge (t + w) ω i) -
            (∑ i ∈ S, lam i * queueAge t ω i) <
          (1 - (1 + ε) * f_val) * (w : ℝ) * arrivalSum lam S} ⊆
          (E₀ ∩ B_az) ∪ ((E₀ ∩ B_gap) ∪ ⋃ i ∈ S, (E₀ ∩ B_witt i)) := by
        intro ω ⟨hωE₀, hωbad⟩; by_contra hnot
        rw [Set.mem_union, Set.mem_union, Set.mem_iUnion₂] at hnot; push Not at hnot
        rcases hnot with ⟨hn_az, hn_gap, hn_witt⟩
        have hgap_good : ∀ u ∈ U, ∑ r ∈ Finset.range w, (queueStepGap (t + r) u ω : ℝ) <
            (3 / 2 : ℝ) * (w : ℝ) / lam u := fun u _ ↦ by
          have hnot_bg : ω ∉ B_gap := fun h ↦ hn_gap ⟨hωE₀, h⟩
          simp only [B_gap, mem_ofPred, not_exists] at hnot_bg
          have hspec := not_le.mp fun hle ↦ hnot_bg u w ⟨le_rfl, hle⟩
          rw [Finset.filter_true_of_mem (fun j _ ↦ j.2),
            Fin.sum_univ_eq_sum_range (fun r ↦ (queueStepGap (t + r) u ω : ℝ))] at hspec
          have hsum_frac : (w : ℝ) / lam u + (1 / 2 : ℝ) * (w : ℝ) / lam u =
              (3 / 2 : ℝ) * (w : ℝ) / lam u := by ring
          linarith [(abs_lt.mp hspec).2]
        have hsep_all := prioritySeparation_along_window_of_gap_bound hU hS
          hlam_min_pos hlam_min_le hw_nat (hE₀_cond ω hωE₀).1 hgap_good
        have hX_eq : ∑ k ∈ Finset.range w, X k ω =
            ∑ k ∈ Finset.range w, ∑ i ∈ S, queueStepCleared (t + k) ω i :=
          Finset.sum_congr rfl fun k hk ↦
            Set.indicator_of_mem (hsep_all k (Finset.mem_range.mp hk)) _
        have hclr_lt : ∑ k ∈ Finset.range w, ∑ i ∈ S, queueStepCleared (t + k) ω i <
            (w : ℝ) * expectedCleared p μ U S + α * arrivalSum lam S * (w : ℝ) := by
          rw [← hX_eq]; exact not_le.mp fun h ↦ hn_az ⟨hωE₀, h⟩
        have hgap_le : ∑ i ∈ S, lam i * ∑ k ∈ Finset.range w,
            queueStepCleared (t + k) ω i * ((queueStepGap (t + k) i ω : ℝ) - (lam i)⁻¹) ≤
            α * (w : ℝ) * arrivalSum lam S := by
          rw [arrivalSum_apply, Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [mul_comm (α * (w : ℝ)) (lam i)]
          exact mul_le_mul_of_nonneg_left
            (not_le.mp fun h ↦ hn_witt i hi ⟨hωE₀, h⟩).le (hlam i).1.le
        have hov_le : ∑ i ∈ S, lam i * queueOvershoot t ω i ≤ δ_o * (w : ℝ) * arrivalSum lam S := by
          rw [arrivalSum_apply, Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [mul_comm (δ_o * (w : ℝ)) (lam i)]
          exact mul_le_mul_of_nonneg_left ((hE₀_cond ω hωE₀).2 i hi) (hlam i).1.le
        have hge := weighted_queueAge_add_sub_ge hlam_pos S t w ω
        have hcalc : (1 - (1 + ε) * f_val) * (w : ℝ) * arrivalSum lam S =
            (w : ℝ) * arrivalSum lam S -
              ((w : ℝ) * expectedCleared p μ U S + α * arrivalSum lam S * (w : ℝ)) -
              α * (w : ℝ) * arrivalSum lam S - δ_o * (w : ℝ) * arrivalSum lam S := by
          rw [hexp_eq]; dsimp only [α]; ring
        linarith [mem_ofPred.mp hωbad]
      have haz_bd : P.real (E₀ ∩ B_az) ≤ Real.exp (-c_az * (w : ℝ)) * P.real E₀ := by
        have hraw := measureReal_inter_sum_ge_of_condExp_le (P := P) (ℱ := queueFiltration n m)
          (X := X) (t₀ := t) (w := w) (M := (S.card : ℝ)) (μ_val := expectedCleared p μ U S)
          (u := α * arrivalSum lam S * w) hE₀_meas hM_pos (by positivity)
          (fun k _ ↦ (Finset.stronglyMeasurable_fun_sum S fun i _ ↦
            stronglyMeasurable_queueStepCleared_coord (t + k) i).indicator
              ((queueFiltration n m).mono (Nat.le_succ (t + k)) _
                (measurableSet_prioritySeparationEvent (t + k) U S)))
          (fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ by
            dsimp only [X]; by_cases hmem : ω ∈ sepAt k
            · rw [Set.indicator_of_mem hmem]
              exact ⟨Finset.sum_nonneg fun i _ ↦ queueStepCleared_nonneg (t + k) ω i,
                (Finset.sum_le_sum fun i _ ↦ queueStepCleared_le_one (t + k) ω i).trans_eq
                  (by simp)⟩
            · rw [Set.indicator_of_notMem hmem]; exact ⟨le_rfl, Nat.cast_nonneg _⟩)
          (fun k _ ↦ by
            have hind := condExp_indicator (integrable_sum_queueStepCleared p μ lam (t + k) S)
              (measurableSet_prioritySeparationEvent (t + k) U S)
            filter_upwards [hind,
              condExp_sum_queueStepCleared_le_expectedCleared p μ lam hμ (t + k) U S] with ω h1 h2
            change P[(sepAt k).indicator (fun ω' ↦ ∑ i ∈ S, queueStepCleared (t + k) ω' i) |
              queueFiltration n m (t + k)] ω ≤ expectedCleared p μ U S
            rw [h1]; by_cases hmem : ω ∈ sepAt k
            · rw [Set.indicator_of_mem hmem]; exact h2 hmem
            · rw [Set.indicator_of_notMem hmem]
              exact expectedCleared_nonneg p (fun j ↦ (hμ j).1) U S)
        refine hraw.trans_eq (congrArg (· * P.real E₀) (congrArg Real.exp ?_))
        dsimp only [c_az]; field_simp [hw_pos.ne', hM_pos.ne']
      have hgap_bd : P.real (E₀ ∩ B_gap) ≤
          6 * (n : ℝ) * Real.exp (-(1 / 144 : ℝ) * (w : ℝ)) * P.real E₀ := by
        rw [measureReal_inter_eq_cond_mul P hE₀_mΩ]
        refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        refine (measureReal_exists_abs_sum_queueStepGap_cond_le p μ lam hlam t w hE₀_meas hE₀_ne
          (ε := (1 / 2 : ℝ)) (by norm_num)).trans_eq ?_; congr 2; ring
      have hwitt_bd : ∀ i ∈ S, P.real (E₀ ∩ B_witt i) ≤
          Real.exp (-c_w * (w : ℝ)) * P.real E₀ := fun i hi ↦
        cond_witt_cleared_gap_upper_tail p μ hS hlam hα_pos hw_nat hE₀_meas hE₀_ne hi
      have hB_az : Real.exp (-c_az * (w : ℝ)) ≤ Real.exp (-B * (w : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_left c_az (min c_w (1 / 144 : ℝ))])
      have hB_w : Real.exp (-c_w * (w : ℝ)) ≤ Real.exp (-B * (w : ℝ)) := Real.exp_le_exp.mpr
        (by nlinarith [(min_le_right c_az (min c_w (1 / 144 : ℝ))).trans (min_le_left _ _)])
      have hB_gap : Real.exp (-(1 / 144 : ℝ) * (w : ℝ)) ≤ Real.exp (-B * (w : ℝ)) :=
        Real.exp_le_exp.mpr
          (by nlinarith [(min_le_right c_az (min c_w (1 / 144 : ℝ))).trans (min_le_right _ _)])
      calc P.real (E₀ ∩ {ω | (∑ i ∈ S, lam i * queueAge (t + w) ω i) -
              (∑ i ∈ S, lam i * queueAge t ω i) <
            (1 - (1 + ε) * f_val) * (w : ℝ) * arrivalSum lam S})
          ≤ P.real ((E₀ ∩ B_az) ∪ ((E₀ ∩ B_gap) ∪ ⋃ i ∈ S, (E₀ ∩ B_witt i))) :=
            measureReal_mono hsub (measure_ne_top P _)
        _ ≤ P.real (E₀ ∩ B_az) + (P.real (E₀ ∩ B_gap) + ∑ i ∈ S, P.real (E₀ ∩ B_witt i)) :=
            (measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
              (add_le_add le_rfl (measureReal_biUnion_finset_le S _))))
        _ ≤ (Real.exp (-c_az * (w : ℝ)) + 6 * (n : ℝ) * Real.exp (-(1 / 144 : ℝ) * (w : ℝ)) +
              (S.card : ℝ) * Real.exp (-c_w * (w : ℝ))) * P.real E₀ := by
            have := add_le_add haz_bd (add_le_add hgap_bd (Finset.sum_le_sum hwitt_bd))
            simp only [Finset.sum_const, nsmul_eq_mul] at this; linarith
        _ ≤ A * Real.exp (-B * (w : ℝ)) * P.real E₀ := by
            have hcoeff : Real.exp (-c_az * (w : ℝ)) +
                6 * (n : ℝ) * Real.exp (-(1 / 144 : ℝ) * (w : ℝ)) +
                (S.card : ℝ) * Real.exp (-c_w * (w : ℝ)) ≤ A * Real.exp (-B * (w : ℝ)) := by
              have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg S.card
              dsimp only [A]; nlinarith
            exact mul_le_mul_of_nonneg_right hcoeff measureReal_nonneg

/-- **Unconditional separated-group weighted age lower bound (Proposition 4.3):**
for nonempty `U, S` with `0 < lam_min ≤ lam u` (`u ∈ U`), `0 < clearRatio p μ lam U S`, and
`ε > 0`, there exist `A, B > 0` independent of `t, w` such that the joint probability of priority
separation `2 w / lam_min ≤ min_{u ∈ U} T^u_t - max_{i ∈ S} T^i_t` and weighted age increment
failure is at most `A * exp (-B * w)`. -/
theorem queueAge_weighted_sum_sep_lower_bound {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1) (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1)
    {U S : Finset (Fin n)} (hU : U.Nonempty) (hS : S.Nonempty)
    {lam_min : ℝ} (hlam_min_pos : 0 < lam_min) (hlam_min_le : ∀ u ∈ U, lam_min ≤ lam u)
    (hf_pos : 0 < clearRatio p μ lam U S) {ε : ℝ} (hε : 0 < ε) :
    ∃ A > 0, ∃ B > 0, ∀ t w : ℕ,
      (queueMeasure p μ lam).real
          ({ω | 2 * (w : ℝ) / lam_min ≤
              U.inf' hU (fun u ↦ queueAge t ω u) - S.sup' hS (fun i ↦ queueAge t ω i)} ∩
            {ω | (∑ i ∈ S, lam i * queueAge (t + w) ω i) -
                (∑ i ∈ S, lam i * queueAge t ω i) <
              (1 - (1 + ε) * clearRatio p μ lam U S) * (w : ℝ) * arrivalSum lam S}) ≤
        A * Real.exp (-B * (w : ℝ)) := by
  let P := queueMeasure p μ lam
  let f_val : ℝ := clearRatio p μ lam U S
  let δ_o : ℝ := ε * f_val / 3
  have hδ_o_pos : 0 < δ_o := by positivity
  obtain ⟨A₁, hA₁, B₁, hB₁, hcond⟩ := queueAge_weighted_sum_sep_lower_bound_cond p hμ hlam hU hS
    hlam_min_pos hlam_min_le (ε := ε) (δ_o := δ_o)
    (by dsimp only [δ_o]; linarith [mul_pos hε hf_pos])
  let lam_S_min : ℝ := S.inf' hS lam
  have hlam_S_min_pos : 0 < lam_S_min := (Finset.lt_inf'_iff hS).mpr fun i _ ↦ (hlam i).1
  let B₂ : ℝ := lam_S_min * δ_o
  let A₂ : ℝ := ∑ i ∈ S, (lam i)⁻¹
  have hA₂_nn : 0 ≤ A₂ := Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hlam i).1.le
  let A : ℝ := A₁ + A₂
  let B : ℝ := min B₁ B₂
  refine ⟨A, by linarith, B, lt_min hB₁ (mul_pos hlam_S_min_pos hδ_o_pos), fun t w ↦ ?_⟩
  let sepEvent : Set (QueueSampleSpace n m) :=
    {ω | 2 * (w : ℝ) / lam_min ≤
      U.inf' hU (fun u ↦ queueAge t ω u) - S.sup' hS (fun i ↦ queueAge t ω i)}
  let badEvent : Set (QueueSampleSpace n m) :=
    {ω | (∑ i ∈ S, lam i * queueAge (t + w) ω i) - (∑ i ∈ S, lam i * queueAge t ω i) <
      (1 - (1 + ε) * f_val) * (w : ℝ) * arrivalSum lam S}
  let E₀ : Set (QueueSampleSpace n m) :=
    sepEvent ∩ {ω | ∀ i ∈ S, queueOvershoot t ω i ≤ δ_o * (w : ℝ)}
  let ovBad : Set (QueueSampleSpace n m) :=
    ⋃ i ∈ S, {ω | δ_o * (w : ℝ) < queueOvershoot t ω i}
  have hE₀_meas : MeasurableSet[queueFiltration n m t] E₀ :=
    measurableSet_queueFiltration_of_eq_on_history fun ω₁ ω₂ h ↦ by
      have hts := queueTimestamp_congr_history h
      have hage : queueAge t ω₁ = queueAge t ω₂ := by
        ext q; rw [queueAge_def, queueAge_def, hts]
      have hov : queueOvershoot t ω₁ = queueOvershoot t ω₂ := by
        ext q; rw [queueOvershoot_def, queueOvershoot_def, hts]
      simp only [E₀, sepEvent, Set.mem_inter_iff, mem_ofPred, hage, hov]
  have hsub : sepEvent ∩ badEvent ⊆ (E₀ ∩ badEvent) ∪ ovBad := fun ω ⟨hωsep, hωbad⟩ ↦ by
    by_cases hov : ∀ i ∈ S, queueOvershoot t ω i ≤ δ_o * (w : ℝ)
    · exact Or.inl ⟨⟨hωsep, hov⟩, hωbad⟩
    · push Not at hov; rcases hov with ⟨i, hiS, hgt⟩; exact Or.inr (Set.mem_biUnion hiS hgt)
  have h1 : P.real (E₀ ∩ badEvent) ≤ A₁ * Real.exp (-B₁ * (w : ℝ)) :=
    (hcond t w E₀ hE₀_meas fun _ h ↦ h).trans (mul_le_of_le_one_right (by positivity)
      ((measureReal_mono (Set.subset_univ E₀) (measure_ne_top P _)).trans_eq probReal_univ))
  have h2 : P.real ovBad ≤ A₂ * Real.exp (-B₂ * (w : ℝ)) := by
    calc P.real ovBad
        ≤ ∑ i ∈ S, P.real {ω | δ_o * (w : ℝ) < queueOvershoot t ω i} :=
          measureReal_biUnion_finset_le S _
      _ ≤ ∑ i ∈ S, (lam i)⁻¹ * Real.exp (-lam i * (δ_o * (w : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦
            measureReal_queueOvershoot_gt_le_exp p μ (hlam i).1 (hlam i).2 t (by positivity)
      _ ≤ ∑ i ∈ S, (lam i)⁻¹ * Real.exp (-B₂ * (w : ℝ)) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by
              have := Finset.inf'_le lam hi; have : 0 ≤ δ_o * (w : ℝ) := by positivity
              dsimp only [B₂]; nlinarith))
            (inv_nonneg.mpr (hlam i).1.le)
      _ = A₂ * Real.exp (-B₂ * (w : ℝ)) := by rw [← Finset.sum_mul]
  calc P.real (sepEvent ∩ badEvent)
      ≤ P.real (E₀ ∩ badEvent) + P.real ovBad :=
        (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    _ ≤ A₁ * Real.exp (-B₁ * (w : ℝ)) + A₂ * Real.exp (-B₂ * (w : ℝ)) := add_le_add h1 h2
    _ ≤ A₁ * Real.exp (-B * (w : ℝ)) + A₂ * Real.exp (-B * (w : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [min_le_left B₁ B₂]))
            hA₁.le)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [min_le_right B₁ B₂]))
            hA₂_nn)
    _ = A * Real.exp (-B * (w : ℝ)) := by dsimp only [A]; ring

/-! ### Group specializations for `fullGroups` and `algGroups` (Proposition 4.3) -/

private lemma subset_prefixUnion_of_lt {n : ℕ} (gs : List (Finset (Fin n)))
    {j k : ℕ} (hjk : j < k) (hk : k ≤ gs.length) : gs[j] ⊆ prefixUnion gs k := by
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero _)
  | succ k ih =>
    rw [prefixUnion_succ gs (Nat.lt_of_succ_le hk)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
    · exact (ih hlt (Nat.le_of_succ_le hk)).trans Finset.subset_union_left
    · exact Finset.subset_union_right

/-- Every group in `fullGroups p μ lam` is nonempty. -/
theorem fullGroups_getElem_nonempty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {k : ℕ} (hk : k < (fullGroups p μ lam).length) :
    (fullGroups p μ lam)[k].Nonempty :=
  (mem_fullBottleneckPartition_nonempty_subset p μ lam ∅ Finset.univ _
    (fullGroups_apply p μ lam ▸ List.getElem_mem hk)).1

/-- The prefix union `prefixUnion (fullGroups p μ lam) (s + 1)` is nonempty whenever
`s + 1 < (fullGroups p μ lam).length`. -/
theorem prefixUnion_fullGroups_nonempty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {s : ℕ} (hs : s + 1 < (fullGroups p μ lam).length) :
    (prefixUnion (fullGroups p μ lam) (s + 1)).Nonempty :=
  (fullGroups_getElem_nonempty p μ lam (Nat.lt_of_succ_lt hs)).mono
    (subset_prefixUnion_of_lt (fullGroups p μ lam) (Nat.lt_succ_self s) hs.le)

/-- Every group in `algGroups p μ lam` is nonempty. -/
theorem algGroups_getElem_nonempty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {k : ℕ} (hk : k < (algGroups p μ lam).length) :
    (algGroups p μ lam)[k].Nonempty :=
  (mem_algPartition_nonempty_subset p μ lam ∅ Finset.univ _
    (algGroups_apply p μ lam ▸ List.getElem_mem hk)).1

/-- The prefix union `prefixUnion (algGroups p μ lam) (s + 1)` is nonempty whenever
`s + 1 < (algGroups p μ lam).length`. -/
theorem prefixUnion_algGroups_nonempty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {s : ℕ} (hs : s + 1 < (algGroups p μ lam).length) :
    (prefixUnion (algGroups p μ lam) (s + 1)).Nonempty :=
  (algGroups_getElem_nonempty p μ lam (Nat.lt_of_succ_lt hs)).mono
    (subset_prefixUnion_of_lt (algGroups p μ lam) (Nat.lt_succ_self s) hs.le)

/-- Existence of a group in `fullGroups p μ lam` implies `0 < n`. -/
theorem pos_of_lt_fullGroups_length {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {k : ℕ} (hk : k < (fullGroups p μ lam).length) : 0 < n := by
  obtain ⟨i, _⟩ := fullGroups_getElem_nonempty p μ lam hk; exact i.pos

/-- Existence of a group in `algGroups p μ lam` implies `0 < n`. -/
theorem pos_of_lt_algGroups_length {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {k : ℕ} (hk : k < (algGroups p μ lam).length) : 0 < n := by
  obtain ⟨i, _⟩ := algGroups_getElem_nonempty p μ lam hk; exact i.pos

private lemma groupClearRatio_pos_and_lam_min_le {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    (gs : List (Finset (Fin n))) {s : ℕ} (hs : s + 1 < gs.length) (hn : 0 < n)
    (hstrict : groupClearRatio p μ lam gs s < groupClearRatio p μ lam gs (s + 1)) :
    groupClearRatio p μ lam gs (s + 1) =
        clearRatio p μ lam (prefixUnion gs (s + 1)) gs[s + 1] ∧
      0 < clearRatio p μ lam (prefixUnion gs (s + 1)) gs[s + 1] ∧
      ∀ u ∈ prefixUnion gs (s + 1), lam ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ lam u := by
  have hratio_eq := groupClearRatio_of_lt p μ lam gs hs
  have h0_le : 0 ≤ groupClearRatio p μ lam gs s := by
    rw [groupClearRatio_def]
    exact clearRatio_nonneg p (fun j ↦ hvalid.μ_nonneg j) (fun i ↦ (hvalid.lam_pos i).le) _ _
  refine ⟨hratio_eq, hratio_eq ▸ h0_le.trans_lt hstrict, fun u _ ↦
    hvalid.antitone_lam (show u ≤ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ by change u.1 ≤ n - 1; omega)⟩

/-- **Weighted group lower bound (Proposition 4.3, `fullGroups` form):**
for any `s + 1 < (fullGroups p μ lam).length` and `ε > 0` under valid system parameters, there
exist `A, B > 0` independent of `t, w` such that the joint probability of `2 w / λ_n` separation
between `U_{s+1}` and `S_{s+2}` and weighted age increment failure on `S_{s+2}` is at most
`A * exp (-B * w)`. -/
theorem queueAge_weighted_sum_group_lower_bound_fullGroups {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {s : ℕ} (hs : s + 1 < (fullGroups p μ lam).length) {ε : ℝ} (hε : 0 < ε) :
    have hn : 0 < n := pos_of_lt_fullGroups_length p μ lam hs
    have hU : (prefixUnion (fullGroups p μ lam) (s + 1)).Nonempty :=
      prefixUnion_fullGroups_nonempty p μ lam hs
    have hS : (fullGroups p μ lam)[s + 1].Nonempty := fullGroups_getElem_nonempty p μ lam hs
    ∃ A > 0, ∃ B > 0, ∀ t w : ℕ,
      let U := prefixUnion (fullGroups p μ lam) (s + 1)
      let S := (fullGroups p μ lam)[s + 1]
      let f_val := groupClearRatio p μ lam (fullGroups p μ lam) (s + 1)
      (queueMeasure p μ lam).real
          ({ω | 2 * (w : ℝ) / lam ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
              U.inf' hU (fun u ↦ queueAge t ω u) - S.sup' hS (fun i ↦ queueAge t ω i)} ∩
            {ω | (∑ i ∈ S, lam i * queueAge (t + w) ω i) -
                (∑ i ∈ S, lam i * queueAge t ω i) <
              (1 - (1 + ε) * f_val) * (w : ℝ) * arrivalSum lam S}) ≤
        A * Real.exp (-B * (w : ℝ)) := by
  have hn := pos_of_lt_fullGroups_length p μ lam hs
  rcases groupClearRatio_pos_and_lam_min_le p hvalid (fullGroups p μ lam) hs hn
      (groupClearRatio_fullGroups_lt_succ p (fun j ↦ hvalid.μ_nonneg j)
        (fun i ↦ hvalid.lam_pos i) hs) with ⟨hratio_eq, hf_pos, hmin_le⟩
  simpa only [← hratio_eq] using queueAge_weighted_sum_sep_lower_bound p
    (fun j ↦ ⟨hvalid.μ_nonneg j, hvalid.μ_le_one j⟩)
    (fun i ↦ ⟨hvalid.lam_pos i, (hvalid.lam_lt_one i).le⟩)
    (prefixUnion_fullGroups_nonempty p μ lam hs) (fullGroups_getElem_nonempty p μ lam hs)
    (hvalid.lam_pos ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) hmin_le hf_pos hε

/-- **Weighted group lower bound (Proposition 4.3, `algGroups` form):**
for any `s + 1 < (algGroups p μ lam).length` and `ε > 0` under valid system parameters, there
exist `A, B > 0` independent of `t, w` such that the joint probability of `2 w / λ_n` separation
between `U_{s+1}` and `S_{s+2}` and weighted age increment failure on `S_{s+2}` is at most
`A * exp (-B * w)`. -/
theorem queueAge_weighted_sum_group_lower_bound_algGroups {n m : ℕ} (p : StrategyProfile n m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {s : ℕ} (hs : s + 1 < (algGroups p μ lam).length) {ε : ℝ} (hε : 0 < ε) :
    have hn : 0 < n := pos_of_lt_algGroups_length p μ lam hs
    have hU : (prefixUnion (algGroups p μ lam) (s + 1)).Nonempty :=
      prefixUnion_algGroups_nonempty p μ lam hs
    have hS : (algGroups p μ lam)[s + 1].Nonempty := algGroups_getElem_nonempty p μ lam hs
    ∃ A > 0, ∃ B > 0, ∀ t w : ℕ,
      let U := prefixUnion (algGroups p μ lam) (s + 1)
      let S := (algGroups p μ lam)[s + 1]
      let f_val := groupClearRatio p μ lam (algGroups p μ lam) (s + 1)
      (queueMeasure p μ lam).real
          ({ω | 2 * (w : ℝ) / lam ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
              U.inf' hU (fun u ↦ queueAge t ω u) - S.sup' hS (fun i ↦ queueAge t ω i)} ∩
            {ω | (∑ i ∈ S, lam i * queueAge (t + w) ω i) -
                (∑ i ∈ S, lam i * queueAge t ω i) <
              (1 - (1 + ε) * f_val) * (w : ℝ) * arrivalSum lam S}) ≤
        A * Real.exp (-B * (w : ℝ)) := by
  have hn := pos_of_lt_algGroups_length p μ lam hs
  rcases groupClearRatio_pos_and_lam_min_le p hvalid (algGroups p μ lam) hs hn
      (groupClearRatio_algGroups_lt_succ p (fun j ↦ hvalid.μ_nonneg j)
        (fun i ↦ hvalid.lam_pos i) hs) with ⟨hratio_eq, hf_pos, hmin_le⟩
  simpa only [← hratio_eq] using queueAge_weighted_sum_sep_lower_bound p
    (fun j ↦ ⟨hvalid.μ_nonneg j, hvalid.μ_le_one j⟩)
    (fun i ↦ ⟨hvalid.lam_pos i, (hvalid.lam_lt_one i).le⟩)
    (prefixUnion_algGroups_nonempty p μ lam hs) (algGroups_getElem_nonempty p μ lam hs)
    (hvalid.lam_pos ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) hmin_le hf_pos hε

end Papers.arxiv_2011_10205
