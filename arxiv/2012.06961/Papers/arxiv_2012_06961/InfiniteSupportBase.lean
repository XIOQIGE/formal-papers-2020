module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2012_06961.Model

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Common Lower-Bound Instance, Infinite-Support Measure, and Probabilistic Tools

Constructs the canonical 1-resource linear lower-bound instance on `Θ = Set.Icc (0 : ℝ) 1`
satisfying `AssumptionOne` (with `q = 1`) and `ZeroActionNonneg`, the horizon-independent
infinite-support stationary distribution `infSuppMeasure`, the history concatenation map
`splitMerge`, Chebyshev/Berry–Esseen tail bounds, and pointwise offline-exchange regret bounds.

## Main declarations

* Canonical 1-resource linear instance: `lowerX`, `lowerF`, `lowerG`, `halfCap`,
  `lowerBound_assumptionOne`, `lowerBound_zeroActionNonneg`.
* Horizon-independent infinite-support distribution: `infSuppAtom`, `infSuppWeight`,
  `infSuppMeasure`, `isProbabilityMeasure_infSuppMeasure`, `infinite_atoms_infSuppMeasure`.
* History split-merge and probability bounds: `splitMerge`, `splitMerge_def`, `splitMerge_lt`,
  `splitMerge_ge`, `measurable_splitMerge`, `measurePreserving_splitMerge`,
  `binomial_chebyshev_bound`, `cdf_gaussianReal_pos`, `bernoulli_berryEsseen_tail`.
* Pointwise offline-exchange lower bounds: `offlineRegret_ge_of_high_demand`,
  `offlineRegret_ge_of_low_demand`.

## Source correspondence

Supports Section 3.2 (Proposition `\ref{prop:infinitesupportlower}`), Section 4.1
(Theorem `\ref{newlowertheorem}`), and Section 5.1 (Proposition `\ref{worstCase}`,
Theorem `\ref{lowertheorem}`) of `arXiv:2012.06961`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Common 1-Resource Linear Lower-Bound Instance -/

/-- One-dimensional action set `X = {x ∈ ℝ¹ | 0 ≤ x₀ ≤ 1}` for the lower-bound instances. -/
def lowerX : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
lemma lowerX_def : lowerX = {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} := by rfl
@[simp] lemma mem_lowerX_iff {x : Fin 1 → ℝ} : x ∈ lowerX ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := Iff.rfl

/-- Linear reward function `f(x; θ) = θ * x₀` on `Θ = [0, 1]`. -/
def lowerF (x : Fin 1 → ℝ) (θ : Set.Icc (0 : ℝ) 1) : ℝ := θ.1 * x 0
lemma lowerF_def (x : Fin 1 → ℝ) (θ : Set.Icc (0 : ℝ) 1) : lowerF x θ = θ.1 * x 0 := by rfl

/-- Unit resource consumption `g(x; θ) = (x₀)` for the 1-resource lower-bound instances. -/
def lowerG (x : Fin 1 → ℝ) (_θ : Set.Icc (0 : ℝ) 1) (_i : Fin 1) : ℝ := x 0
lemma lowerG_def (x : Fin 1 → ℝ) (θ : Set.Icc (0 : ℝ) 1) (i : Fin 1) : lowerG x θ i = x 0 := by rfl

/-- Half-horizon integer capacity vector `c = (⌊T / 2⌋)` for the 1-resource instances. -/
def halfCap (T : ℕ) : Fin 1 → ℝ := fun _ ↦ ((T / 2 : ℕ) : ℝ)
lemma halfCap_def (T : ℕ) : halfCap T = fun _ ↦ ((T / 2 : ℕ) : ℝ) := by rfl
lemma halfCap_nonneg (T : ℕ) (i : Fin 1) : 0 ≤ halfCap T i := Nat.cast_nonneg _

private lemma lowerX_eq_pi : lowerX = Set.univ.pi (fun _ : Fin 1 ↦ Icc (0 : ℝ) 1) := by
  ext x; simp only [mem_lowerX_iff, Set.mem_pi, mem_univ, forall_true_left, mem_Icc,
    Fin.forall_fin_one]

/-- The common 1-resource linear instance satisfies `AssumptionOne` with ratio constant `q = 1`. -/
theorem lowerBound_assumptionOne : AssumptionOne lowerX lowerF lowerG 1 where
  compact_X := lowerX_eq_pi ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  convex_X := lowerX_eq_pi ▸ convex_pi fun _ _ ↦ convex_Icc 0 1
  zero_mem_X := by simp
  cont_f _ := (continuous_const.mul (continuous_apply 0)).continuousOn
  cont_g _ _ := (continuous_apply 0).continuousOn
  dist_eq_rho θ₁ θ₂ := by
    rw [Subtype.dist_eq, Real.dist_eq, rhoDist_def]
    have hpt (x : Fin 1 → ℝ) : pointSupDiff lowerF lowerG θ₁ θ₂ x = |θ₁.1 - θ₂.1| * |x 0| := by
      rw [pointSupDiff_def]
      have hsup : (Finset.univ.sup fun i : Fin 1 ↦ ‖lowerG x θ₁ i - lowerG x θ₂ i‖₊) = 0 := by
        simp [lowerG_def]
      rw [hsup, NNReal.coe_zero, max_eq_left (abs_nonneg _), lowerF_def, lowerF_def, ← sub_mul,
        abs_mul]
    have hgreat : IsGreatest (pointSupDiff lowerF lowerG θ₁ θ₂ '' lowerX) |θ₁.1 - θ₂.1| := by
      refine ⟨⟨fun _ ↦ 1, by simp, by simp [hpt]⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [hpt x, abs_of_nonneg hx.1]; exact mul_le_of_le_one_right (abs_nonneg _) hx.2
    exact hgreat.csSup_eq.symm
  abs_f_le_one x hx θ := by
    rw [lowerF_def, abs_of_nonneg (mul_nonneg θ.2.1 hx.1)]; nlinarith [θ.2.1, θ.2.2, hx.1, hx.2]
  g_nonneg _ hx _ _ := hx.1
  g_le_one _ hx _ _ := hx.2
  g_zero _ _ := rfl
  q_pos := zero_lt_one
  f_le_q_mul_g _ hx θ _ _ := by
    rw [lowerF_def, lowerG_def, one_mul]; exact mul_le_of_le_one_left hx.1 θ.2.2
  concave_f _ := ⟨lowerX_eq_pi ▸ convex_pi fun _ _ ↦ convex_Icc 0 1, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [lowerF_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩
  convex_g _ _ := ⟨lowerX_eq_pi ▸ convex_pi fun _ _ ↦ convex_Icc 0 1, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [lowerG_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩

/-- The zero action yields reward `0 ≥ 0` in the lower-bound instance. -/
theorem lowerBound_zeroActionNonneg : ZeroActionNonneg lowerF :=
  zeroActionNonneg_iff.mpr fun _ ↦ by simp [lowerF_def]

/-! ### 2. Horizon-Independent Infinite-Support Stationary Distribution -/

/-- Support atoms `r_0 = 1/2` and `r_j = 1/2 + 1 / (2 (j + 1))` (`j ≥ 1`) in `[0, 1]`. -/
noncomputable def infSuppAtom (j : ℕ) : Set.Icc (0 : ℝ) 1 :=
  if j = 0 then ⟨1 / 2, by norm_num⟩
  else ⟨1 / 2 + 1 / (2 * ((j : ℝ) + 1)), by
    have hle : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) j]
    constructor <;> linarith [div_pos one_pos (show (0 : ℝ) < 2 * ((j : ℝ) + 1) by positivity)]⟩

lemma infSuppAtom_zero : (infSuppAtom 0).1 = 1 / 2 := by simp [infSuppAtom]

lemma infSuppAtom_of_ne_zero {j : ℕ} (hj : j ≠ 0) :
    (infSuppAtom j).1 = 1 / 2 + 1 / (2 * ((j : ℝ) + 1)) := by simp [infSuppAtom, hj]

/-- The support sequence `infSuppAtom` is strictly injective. -/
theorem infSuppAtom_injective : Function.Injective infSuppAtom := by
  intro i j hij
  have hval : (infSuppAtom i).1 = (infSuppAtom j).1 := congrArg Subtype.val hij
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · rw [hi, hj]
  · rw [hi, infSuppAtom_zero, infSuppAtom_of_ne_zero hj] at hval
    linarith [div_pos one_pos (show (0 : ℝ) < 2 * ((j : ℝ) + 1) by positivity)]
  · rw [hj, infSuppAtom_zero, infSuppAtom_of_ne_zero hi] at hval
    linarith [div_pos one_pos (show (0 : ℝ) < 2 * ((i : ℝ) + 1) by positivity)]
  · rw [infSuppAtom_of_ne_zero hi, infSuppAtom_of_ne_zero hj] at hval
    have hdiv : 1 / (2 * ((i : ℝ) + 1)) = 1 / (2 * ((j : ℝ) + 1)) := by linarith
    rw [one_div, one_div, inv_inj] at hdiv
    exact Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ))

/-- Atom probabilities `w_0 = 1/2` and `w_j = 2^{-(j+1)}` (`j ≥ 1`). -/
noncomputable def infSuppWeight (j : ℕ) : ℝ := if j = 0 then 1 / 2 else (1 / 2 : ℝ) ^ (j + 1)

lemma infSuppWeight_zero : infSuppWeight 0 = 1 / 2 := by simp [infSuppWeight]

lemma infSuppWeight_of_ne_zero {j : ℕ} (hj : j ≠ 0) :
    infSuppWeight j = (1 / 2 : ℝ) ^ (j + 1) := by simp [infSuppWeight, hj]

lemma infSuppWeight_pos (j : ℕ) : 0 < infSuppWeight j := by
  by_cases hj : j = 0
  · subst hj; rw [infSuppWeight_zero]; norm_num
  · rw [infSuppWeight_of_ne_zero hj]; positivity

private lemma hasSum_infSuppWeight : HasSum infSuppWeight 1 := by
  have htail : HasSum (fun n : ℕ ↦ infSuppWeight (n + 1)) (1 / 2) := by
    have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
      have h := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      norm_num at h; exact h
    convert hgeom.mul_left (1 / 4 : ℝ) using 1
    · ext n; rw [infSuppWeight_of_ne_zero (Nat.succ_ne_zero n), pow_succ, pow_succ]; ring
    · norm_num
  have h0 : HasSum infSuppWeight (infSuppWeight 0 + 1 / 2) :=
    (hasSum_nat_add_iff' 1).mp (by simpa using htail)
  rw [infSuppWeight_zero] at h0; norm_num at h0; exact h0

/-- Horizon-independent stationary discrete distribution with infinite support on `[0, 1]`. -/
noncomputable def infSuppMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.sum fun j : ℕ ↦ ENNReal.ofReal (infSuppWeight j) • Measure.dirac (infSuppAtom j)

lemma infSuppMeasure_def : infSuppMeasure =
    Measure.sum fun j : ℕ ↦ ENNReal.ofReal (infSuppWeight j) • Measure.dirac (infSuppAtom j) := by
  rfl

/-- `infSuppMeasure` is a probability measure on `[0, 1]`. -/
theorem isProbabilityMeasure_infSuppMeasure : IsProbabilityMeasure infSuppMeasure := by
  constructor
  rw [infSuppMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (infSuppWeight_pos j).le)
    hasSum_infSuppWeight.summable, hasSum_infSuppWeight.tsum_eq, ENNReal.ofReal_one]

lemma infSuppMeasure_singleton_atom (j : ℕ) :
    infSuppMeasure {infSuppAtom j} = ENNReal.ofReal (infSuppWeight j) := by
  rw [infSuppMeasure_def, Measure.sum_apply _ (MeasurableSet.singleton _), tsum_eq_single j]
  · simp
  · intro i hij
    simp [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton _),
      show infSuppAtom i ≠ infSuppAtom j from fun h ↦ hij (infSuppAtom_injective h)]

/-- `infSuppMeasure` assigns strictly positive mass to infinitely many distinct atoms. -/
theorem infinite_atoms_infSuppMeasure :
    Set.Infinite {θ : Set.Icc (0 : ℝ) 1 | 0 < infSuppMeasure {θ}} := by
  refine (Set.infinite_range_of_injective infSuppAtom_injective).mono ?_
  rintro _ ⟨j, rfl⟩
  simp [infSuppMeasure_singleton_atom, ENNReal.ofReal_pos.mpr (infSuppWeight_pos j)]

lemma infSuppMeasure_range_atom : infSuppMeasure (Set.range infSuppAtom) = 1 := by
  have hmeas : MeasurableSet (Set.range infSuppAtom) :=
    (Set.countable_range infSuppAtom).measurableSet
  rw [infSuppMeasure_def, Measure.sum_apply _ hmeas]
  have hterm (j : ℕ) :
      (ENNReal.ofReal (infSuppWeight j) • Measure.dirac (infSuppAtom j)) (Set.range infSuppAtom) =
        ENNReal.ofReal (infSuppWeight j) := by
    simp [smul_apply, Measure.dirac_apply' _ hmeas, Set.mem_range_self j]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (infSuppWeight_pos j).le)
    hasSum_infSuppWeight.summable, hasSum_infSuppWeight.tsum_eq, ENNReal.ofReal_one]

/-! ### 3. History Concatenation (`splitMerge`), Chebyshev, and Berry–Esseen Helpers -/

/-- Concatenates first-half and second-half histories into a full `Fin T` history. -/
def splitMerge {M N₂ T : ℕ} {Θ : Type*} (hMN : M + N₂ = T)
    (p : (Fin M → Θ) × (Fin N₂ → Θ)) (t : Fin T) : Θ :=
  if h : t.1 < M then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - M, by omega⟩

lemma splitMerge_def {M N₂ T : ℕ} {Θ : Type*} (hMN : M + N₂ = T)
    (p : (Fin M → Θ) × (Fin N₂ → Θ)) (t : Fin T) :
    splitMerge hMN p t =
      if h : t.1 < M then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - M, by omega⟩ := by
  unfold splitMerge; rfl

lemma splitMerge_lt {M N₂ T : ℕ} {Θ : Type*} (hMN : M + N₂ = T)
    (p : (Fin M → Θ) × (Fin N₂ → Θ)) {t : Fin T} (ht : t.1 < M) :
    splitMerge hMN p t = p.1 ⟨t.1, ht⟩ := by
  unfold splitMerge; split_ifs; rfl

lemma splitMerge_ge {M N₂ T : ℕ} {Θ : Type*} (hMN : M + N₂ = T)
    (p : (Fin M → Θ) × (Fin N₂ → Θ)) {t : Fin T} (ht : ¬ t.1 < M) :
    splitMerge hMN p t = p.2 ⟨t.1 - M, by omega⟩ := by
  unfold splitMerge; split_ifs; rfl

lemma measurable_splitMerge {M N₂ T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (hMN : M + N₂ = T) : Measurable (splitMerge (Θ := Θ) hMN) :=
  Measurable.of_eval fun t ↦ by
    by_cases h : t.1 < M
    · have heq : (fun p : (Fin M → Θ) × (Fin N₂ → Θ) ↦ splitMerge hMN p t) =
          fun p ↦ p.1 ⟨t.1, h⟩ := funext fun p ↦ splitMerge_lt hMN p h
      rw [heq]
      exact (measurable_pi_apply (⟨t.1, h⟩ : Fin M)).comp measurable_fst
    · have heq : (fun p : (Fin M → Θ) × (Fin N₂ → Θ) ↦ splitMerge hMN p t) =
          fun p ↦ p.2 ⟨t.1 - M, by omega⟩ := funext fun p ↦ splitMerge_ge hMN p h
      rw [heq]
      exact (measurable_pi_apply (⟨t.1 - M, by omega⟩ : Fin N₂)).comp measurable_snd

lemma measurePreserving_splitMerge {M N₂ T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (hMN : M + N₂ = T) :
    MeasurePreserving (splitMerge (Θ := Θ) hMN)
      ((Measure.pi fun _ : Fin M ↦ μ).prod (Measure.pi fun _ : Fin N₂ ↦ μ))
      (Measure.pi fun _ : Fin T ↦ μ) := by
  refine ⟨measurable_splitMerge hMN, symm (Measure.pi_eq fun s hs ↦ ?_)⟩
  rw [Measure.map_apply (measurable_splitMerge hMN) (MeasurableSet.univ_pi hs)]
  let s₁ : Fin M → Set Θ := fun i ↦ s ⟨i.1, by omega⟩
  let s₂ : Fin N₂ → Set Θ := fun j ↦ s ⟨M + j.1, by omega⟩
  have hpre : splitMerge hMN ⁻¹' Set.univ.pi s = (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
    ext ⟨h₁, h₂⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod, s₁, s₂]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨h1, h2⟩ t ↦ ?_⟩
    · have hi := h ⟨i.1, by omega⟩
      rwa [splitMerge_lt hMN (h₁, h₂) i.2] at hi
    · have hj := h ⟨M + j.1, by omega⟩
      have hnot : ¬ (M + j.1 < M) := by omega
      rw [splitMerge_ge hMN (h₁, h₂) hnot] at hj
      simpa only [show M + j.1 - M = j.1 by omega] using hj
    · by_cases ht : t.1 < M
      · rw [splitMerge_lt hMN (h₁, h₂) ht]; exact h1 ⟨t.1, ht⟩
      · rw [splitMerge_ge hMN (h₁, h₂) ht]
        simpa [show (⟨M + (t.1 - M), by omega⟩ : Fin T) = t from Fin.ext (by dsimp; omega)]
          using h2 ⟨t.1 - M, by omega⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  subst hMN; rw [Fin.prod_univ_add]; rfl

private lemma integral_eval_pi {n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] (i : Fin n) {g : Θ → ℝ} (hg : Measurable g) :
    ∫ h : Fin n → Θ, g (h i) ∂(Measure.pi fun _ : Fin n ↦ μ) = ∫ θ, g θ ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
  have h := integral_map (μ := Measure.pi fun _ : Fin n ↦ μ) (φ := Function.eval i)
    (measurable_pi_apply i).aemeasurable (f := g)
    (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)
  rw [hmp.map_eq] at h; exact h.symm

private lemma integral_indicator_sub_zero {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] {S : Set Θ} (hS : MeasurableSet S) :
    ∫ θ, (S.indicator (1 : Θ → ℝ) θ - μ.real S) ∂μ = 0 := by
  have hI : Integrable (S.indicator (1 : Θ → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hS
  rw [integral_sub hI (integrable_const _), integral_indicator_one hS, integral_const,
    probReal_univ, one_smul, sub_self]

private lemma integral_indicator_sub_sq {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] {S : Set Θ} (hS : MeasurableSet S) :
    ∫ θ, (S.indicator (1 : Θ → ℝ) θ - μ.real S) ^ 2 ∂μ = μ.real S * (1 - μ.real S) := by
  let p : ℝ := μ.real S
  have hI_int : Integrable (S.indicator (1 : Θ → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hS
  have hsq : (fun θ ↦ (S.indicator (1 : Θ → ℝ) θ - p) ^ 2) =
      fun θ ↦ (1 - 2 * p) * S.indicator (1 : Θ → ℝ) θ + p ^ 2 := by
    ext θ
    by_cases hθ : θ ∈ S
    · simp only [Set.indicator_of_mem hθ, Pi.one_apply]; ring
    · simp only [Set.indicator_of_notMem hθ]; ring
  rw [hsq, integral_add (hI_int.const_mul _) (integrable_const _), integral_const_mul,
    integral_indicator_one hS, integral_const, probReal_univ, one_smul]
  ring

lemma binomial_chebyshev_bound {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] {S : Set Θ} (hS : MeasurableSet S) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin M ↦ μ).real
        {h : Fin M → Θ | ε ≤ |∑ i : Fin M, S.indicator (1 : Θ → ℝ) (h i) -
          (M : ℝ) * μ.real S|} ≤
      (M : ℝ) * μ.real S * (1 - μ.real S) / ε ^ 2 := by
  let P : Measure (Fin M → Θ) := Measure.pi fun _ : Fin M ↦ μ
  let p : ℝ := μ.real S
  let Y : Fin M → (Fin M → Θ) → ℝ := fun i h ↦ S.indicator (1 : Θ → ℝ) (h i) - p
  have hY_meas (i : Fin M) : Measurable (Y i) :=
    ((measurable_const.indicator hS).comp (measurable_pi_apply i)).sub measurable_const
  have hY_bdd (i : Fin M) (h : Fin M → Θ) : |Y i h| ≤ 1 := by
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : p ≤ 1 := (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
    dsimp only [Y]
    by_cases hi : h i ∈ S
    · simp only [Set.indicator_of_mem hi, Pi.one_apply]; rw [abs_le]; constructor <;> linarith
    · simp only [Set.indicator_of_notMem hi]; rw [abs_le]; constructor <;> linarith
  have hY_mean (i : Fin M) : ∫ h, Y i h ∂P = 0 := by
    rw [integral_eval_pi μ i (g := fun θ ↦ S.indicator (1 : Θ → ℝ) θ - p)
      ((measurable_const.indicator hS).sub measurable_const)]
    exact integral_indicator_sub_zero μ hS
  have hY_sq (i : Fin M) : ∫ h, Y i h ^ 2 ∂P = p * (1 - p) := by
    rw [integral_eval_pi μ i (g := fun θ ↦ (S.indicator (1 : Θ → ℝ) θ - p) ^ 2)
      (((measurable_const.indicator hS).sub measurable_const).pow_const 2)]
    exact integral_indicator_sub_sq μ hS
  have hind : iIndepFun Y P :=
    iIndepFun_pi (μ := fun _ : Fin M ↦ μ) (X := fun _ θ ↦ S.indicator (1 : Θ → ℝ) θ - p)
      (fun _ ↦ ((measurable_const.indicator hS).sub measurable_const).aemeasurable)
  have hY_mul_int (i j : Fin M) : Integrable (fun h ↦ Y i h * Y j h) P :=
    Integrable.of_bound ((hY_meas i).mul (hY_meas j)).aestronglyMeasurable 1
      (Eventually.of_forall fun h ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hY_bdd i h, hY_bdd j h, abs_nonneg (Y i h), abs_nonneg (Y j h)])
  have hsum_eq (h : Fin M → Θ) :
      ∑ i : Fin M, S.indicator (1 : Θ → ℝ) (h i) - (M : ℝ) * p = ∑ i : Fin M, Y i h := by
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hvar_sum : ∫ h, (∑ i : Fin M, Y i h) ^ 2 ∂P = (M : ℝ) * p * (1 - p) := by
    have hexpand : (fun h ↦ (∑ i : Fin M, Y i h) ^ 2) =
        fun h ↦ ∑ i : Fin M, ∑ j : Fin M, Y i h * Y j h := by
      ext h; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hexpand, integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hY_mul_int i j)]
    have hinner (i : Fin M) : ∫ h, (∑ j : Fin M, Y i h * Y j h) ∂P = p * (1 - p) := by
      rw [integral_finsetSum Finset.univ (fun j _ ↦ hY_mul_int i j), Finset.sum_eq_single i]
      · simpa only [sq] using hY_sq i
      · intro j _ hji
        have hcross := (hind.indepFun hji.symm).integral_mul_eq_mul_integral
          (hY_meas i).aestronglyMeasurable (hY_meas j).aestronglyMeasurable
        simpa [Pi.mul_apply, hY_mean i, hY_mean j] using hcross
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let E : Set (Fin M → Θ) := {h | ε ≤ |∑ i : Fin M, Y i h|}
  have hsum_meas : Measurable fun h ↦ ∑ i : Fin M, Y i h :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hY_meas i
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hsum_meas)
  have hsq_int : Integrable (fun h ↦ (∑ i : Fin M, Y i h) ^ 2) P := by
    refine Integrable.of_bound (hsum_meas.pow_const 2).aestronglyMeasurable ((M : ℝ) ^ 2)
      (Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (∑ i : Fin M, Y i h)]
    have habs : |∑ i : Fin M, Y i h| ≤ (M : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hY_bdd i h).trans_eq (by simp))
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hmarkov : ε ^ 2 * P.real E ≤ ∫ h, (∑ i : Fin M, Y i h) ^ 2 ∂P := by
    calc ε ^ 2 * P.real E = ∫ _h in E, ε ^ 2 ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ h in E, (∑ i : Fin M, Y i h) ^ 2 ∂P := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top P E))
            hsq_int.integrableOn hE_meas fun h hh ↦ ?_
          rw [← sq_abs (∑ i : Fin M, Y i h)]
          exact pow_le_pow_left₀ hε.le hh 2
      _ ≤ ∫ h, (∑ i : Fin M, Y i h) ^ 2 ∂P :=
          setIntegral_le_integral hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hE_eq : {h : Fin M → Θ | ε ≤ |∑ i : Fin M, S.indicator (1 : Θ → ℝ) (h i) -
      (M : ℝ) * μ.real S|} = E := by
    ext h; simp only [Set.mem_ofPred_eq, E, p, hsum_eq]
  rw [hE_eq, le_div_iff₀ (sq_pos_of_pos hε), mul_comm (P.real E)]
  exact hmarkov.trans_eq hvar_sum

lemma cdf_gaussianReal_pos (x : ℝ) : 0 < cdf (gaussianReal 0 1) x := by
  rw [cdf_eq_real]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h0
  have hv0 : volume (Iic x) = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  have h1 : (1 : ℝ≥0∞) ≤ volume (Iic x) := by
    calc (1 : ℝ≥0∞) = volume (Icc (x - 1) x) := by simp [Real.volume_Icc]
      _ ≤ volume (Iic x) := measure_mono fun _ hy ↦ hy.2
  rw [hv0] at h1
  exact one_ne_zero (le_zero_iff.mp h1)

lemma bernoulli_berryEsseen_tail {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] {S : Set Θ} (hS : MeasurableSet S)
    (hp_lo : (1 / 4 : ℝ) ≤ μ.real S) (hp_hi : μ.real S ≤ 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : |s| = 1) (x : ℝ) :
    cdf (gaussianReal 0 1) x - 729 / √(n : ℝ) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        {h : Fin n → Θ | (√((n : ℝ) * (μ.real S * (1 - μ.real S))))⁻¹ *
          ∑ j : Fin n, s * (S.indicator (1 : Θ → ℝ) (h j) - μ.real S) ≤ x} := by
  let P : Measure (Fin n → Θ) := Measure.pi fun _ : Fin n ↦ μ
  let p : ℝ := μ.real S
  let X : ℕ → (Fin n → Θ) → ℝ := fun j h ↦
    if hj : j < n then s * (S.indicator (1 : Θ → ℝ) (h ⟨j, hj⟩) - p) else 0
  have hX_meas (j : ℕ) (hj : j < n) : Measurable (X j) := by
    have heq : X j = fun h ↦ s * (S.indicator (1 : Θ → ℝ) (h ⟨j, hj⟩) - p) := by
      ext h; simp [X, hj]
    rw [heq]
    exact measurable_const.mul
      (((measurable_const.indicator hS).comp (measurable_pi_apply (⟨j, hj⟩ : Fin n))).sub
        measurable_const)
  have hX_bdd (j : ℕ) (h : Fin n → Θ) : |X j h| ≤ 1 := by
    dsimp only [X]
    split_ifs with hj
    · rw [abs_mul, hs, one_mul]
      by_cases hmem : h ⟨j, hj⟩ ∈ S
      · simp only [Set.indicator_of_mem hmem, Pi.one_apply]; rw [abs_le]; constructor <;> linarith
      · simp only [Set.indicator_of_notMem hmem]; rw [abs_le]; constructor <;> linarith
    · simp
  have hind_fin : iIndepFun (fun i : Fin n ↦ fun h : Fin n → Θ ↦
      s * (S.indicator (1 : Θ → ℝ) (h i) - p)) P :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ μ)
      (X := fun _ θ ↦ s * (S.indicator (1 : Θ → ℝ) θ - p))
      (fun _ ↦ (measurable_const.mul
        ((measurable_const.indicator hS).sub measurable_const)).aemeasurable)
  let gIdx : Finset.range n → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
  have hind : iIndepFun ((Finset.range n).restrict X) P := by
    refine (hind_fin.precomp (g := gIdx)
      (fun a b hab ↦ Subtype.ext (congrArg Fin.val hab))).congr
      fun j ↦ Eventually.of_forall fun h ↦ ?_
    have hj : j.1 < n := Finset.mem_range.mp j.2
    simp [Finset.restrict, X, gIdx, hj]
  have hint3 (j : ℕ) (hj : j < n) : Integrable (fun h ↦ |X j h| ^ 3) P :=
    Integrable.of_bound
      ((continuous_abs.measurable.comp (hX_meas j hj)).pow_const 3).aestronglyMeasurable
      1 (Eventually.of_forall fun h ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact pow_le_one₀ (abs_nonneg _) (hX_bdd j h))
  have hmean (j : ℕ) (hj : j < n) : ∫ h, X j h ∂P = 0 := by
    have heq : (fun h ↦ X j h) = fun h ↦
        (fun θ ↦ s * (S.indicator (1 : Θ → ℝ) θ - p)) (h ⟨j, hj⟩) := by
      ext h; simp [X, hj]
    rw [heq, integral_eval_pi μ (⟨j, hj⟩ : Fin n)
      (g := fun θ ↦ s * (S.indicator (1 : Θ → ℝ) θ - p))
      (measurable_const.mul ((measurable_const.indicator hS).sub measurable_const)),
      integral_const_mul, integral_indicator_sub_zero μ hS, mul_zero]
  have hs_sq : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  have hsq (j : ℕ) (hj : j < n) : ∫ h, X j h ^ 2 ∂P = p * (1 - p) := by
    have heq : (fun h ↦ X j h ^ 2) = fun h ↦
        (fun θ ↦ (S.indicator (1 : Θ → ℝ) θ - p) ^ 2) (h ⟨j, hj⟩) := by
      ext h; simp [X, hj, mul_pow, hs_sq]
    rw [heq, integral_eval_pi μ (⟨j, hj⟩ : Fin n)
      (g := fun θ ↦ (S.indicator (1 : Θ → ℝ) θ - p) ^ 2)
      (((measurable_const.indicator hS).sub measurable_const).pow_const 2)]
    exact integral_indicator_sub_sq μ hS
  have hsum_var : ∑ j ∈ Finset.range n, ∫ h, X j h ^ 2 ∂P = (n : ℝ) * (p * (1 - p)) := by
    rw [Finset.sum_congr rfl fun j hj ↦ hsq j (Finset.mem_range.mp hj),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hvp_ge : (3 / 16 : ℝ) ≤ p * (1 - p) := by nlinarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_ge : (n : ℝ) / 9 ≤ (n : ℝ) * (p * (1 - p)) := by nlinarith
  have hB_pos : 0 < ∑ j ∈ Finset.range n, ∫ h, X j h ^ 2 ∂P := by rw [hsum_var]; positivity
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    (fun j hj ↦ (hX_meas j hj).aemeasurable) hind hint3 hmean hB_pos x
  have hsum_X (h : Fin n → Θ) :
      ∑ j ∈ Finset.range n, X j h = ∑ j : Fin n, s * (S.indicator (1 : Θ → ℝ) (h j) - p) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X j h)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [X, j.2]
  have hcube_le : ∑ j ∈ Finset.range n, ∫ h, |X j h| ^ 3 ∂P ≤ (n : ℝ) := by
    calc ∑ j ∈ Finset.range n, ∫ h, |X j h| ^ 3 ∂P
        ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun j hj ↦ by
          simpa using integral_mono (hint3 j (Finset.mem_range.mp hj)) (integrable_const (1 : ℝ))
            fun h ↦ pow_le_one₀ (abs_nonneg _) (hX_bdd j h)
      _ = (n : ℝ) := by simp
  let B : ℝ := (n : ℝ) * (p * (1 - p))
  have hB_pos' : 0 < B := by positivity
  have hsqrtB_ge : √(n : ℝ) / 3 ≤ √B := by
    calc √(n : ℝ) / 3 = √((n : ℝ) / 9) := by
          rw [Real.sqrt_div (Nat.cast_nonneg n), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ ≤ √B := Real.sqrt_le_sqrt hB_ge
  have hrpow_le : B ^ (-(3 / 2 : ℝ)) ≤ 27 / ((n : ℝ) * √(n : ℝ)) := by
    have hpow : B ^ (-(3 / 2 : ℝ)) = ((√B) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hB_pos'.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul hB_pos'.le]; norm_num
    rw [hpow, show 27 / ((n : ℝ) * √(n : ℝ)) = ((√(n : ℝ) / 3) ^ 3)⁻¹ by
      have h3 : (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) := by
        calc (√(n : ℝ)) ^ 3 = (√(n : ℝ)) ^ 2 * √(n : ℝ) := by ring
          _ = (n : ℝ) * √(n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
      rw [div_pow, h3, inv_div]; norm_num]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hsqrtB_ge 3)
  have herr_le :
      27 * B ^ (-(3 / 2 : ℝ)) * (∑ j ∈ Finset.range n, ∫ h, |X j h| ^ 3 ∂P) ≤
        729 / √(n : ℝ) := by
    calc 27 * B ^ (-(3 / 2 : ℝ)) * (∑ j ∈ Finset.range n, ∫ h, |X j h| ^ 3 ∂P)
        ≤ 27 * (27 / ((n : ℝ) * √(n : ℝ))) * (n : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)) hcube_le
            (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)
            (by positivity)
      _ = 729 / √(n : ℝ) := by field_simp [hn_pos.ne']; ring
  rw [hsum_var] at hbe; simp_rw [hsum_X] at hbe
  linarith [(abs_le.mp hbe).1, herr_le]

/-! ### 4. Pointwise Offline-Exchange Regret Lower Bounds -/

lemma offlineRegret_ge_of_high_demand {T cVal : ℕ} {H : Fin T → Set.Icc (0 : ℝ) 1}
    {xs : Fin T → Fin 1 → ℝ}
    (hxs : offlineFeasible lowerX lowerG (fun _ ↦ (cVal : ℝ)) H xs)
    {T₁ T₂ T₃ : Finset (Fin T)}
    (hcov : T₁ ∪ T₂ ∪ T₃ = Finset.univ)
    (hd12 : Disjoint T₁ T₂) (hd13 : Disjoint T₁ T₃) (hd23 : Disjoint T₂ T₃)
    {r₁ r₂ r₃ : ℝ} (hr3 : 0 ≤ r₃) (hr32 : r₃ ≤ r₂) (hr21 : r₂ ≤ r₁)
    (hH1 : ∀ t ∈ T₁, r₁ ≤ (H t).1) (hH2 : ∀ t ∈ T₂, (H t).1 = r₂)
    (hH3 : ∀ t ∈ T₃, (H t).1 ≤ r₃)
    (hcard : (cVal : ℝ) ≤ (T₁.card : ℝ)) :
    (r₁ - r₂) * ∑ t ∈ T₂, xs t 0 ≤
      offlineOptVal lowerX lowerF lowerG (fun _ ↦ (cVal : ℝ)) H - policyReward lowerF H xs := by
  classical
  have hd123 : Disjoint (T₁ ∪ T₂) T₃ := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  let u₁ : ℝ := ∑ t ∈ T₁, xs t 0
  let u₂ : ℝ := ∑ t ∈ T₂, xs t 0
  let u₃ : ℝ := ∑ t ∈ T₃, xs t 0
  have hu2_nn : 0 ≤ u₂ := Finset.sum_nonneg fun t _ ↦ (hxs.mem_X t).1
  have hu3_nn : 0 ≤ u₃ := Finset.sum_nonneg fun t _ ↦ (hxs.mem_X t).1
  have hsum_u : u₁ + u₂ + u₃ ≤ (cVal : ℝ) := by
    have hcap := hxs.sum_g_le 0
    simp only [lowerG_def] at hcap
    rwa [← hcov, Finset.sum_union hd123, Finset.sum_union hd12] at hcap
  let S₁ : ℝ := ∑ t ∈ T₁, (1 - xs t 0)
  have hS1_eq : S₁ = (T₁.card : ℝ) - u₁ := by
    simp only [S₁, u₁, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hS1 : S₁ = 0
  · have hu2_zero : u₂ = 0 := by linarith
    rw [show (∑ t ∈ T₂, xs t 0) = u₂ from rfl, hu2_zero, mul_zero]
    exact sub_nonneg.mpr (offlineOptVal_ge_of_feasible lowerBound_assumptionOne hxs)
  · have hS1_pos : 0 < S₁ := lt_of_le_of_ne
      (Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (hxs.mem_X t).2) (Ne.symm hS1)
    let lam : ℝ := ((cVal : ℝ) - u₁) / S₁
    have hlam_nn : 0 ≤ lam := div_nonneg (by linarith) hS1_pos.le
    have hlam_le : lam ≤ 1 := (div_le_one hS1_pos).mpr (by linarith)
    let y : Fin T → Fin 1 → ℝ := fun t _ ↦ if t ∈ T₁ then xs t 0 + lam * (1 - xs t 0) else 0
    have hy_feas : offlineFeasible lowerX lowerG (fun _ ↦ (cVal : ℝ)) H y := by
      refine offlineFeasible_iff.mpr ⟨fun t ↦ ?_, fun _ ↦ ?_⟩
      · dsimp only [y]; split_ifs
        · have hx0 := (hxs.mem_X t).1; have hx1 := (hxs.mem_X t).2
          exact ⟨by nlinarith, by nlinarith⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · simp only [lowerG_def, y]
        rw [← hcov, Finset.sum_union hd123, Finset.sum_union hd12]
        have h1 : ∑ t ∈ T₁, (if t ∈ T₁ then xs t 0 + lam * (1 - xs t 0) else 0) =
            u₁ + lam * S₁ := by
          calc ∑ t ∈ T₁, (if t ∈ T₁ then xs t 0 + lam * (1 - xs t 0) else 0)
              = ∑ t ∈ T₁, (xs t 0 + lam * (1 - xs t 0)) :=
                Finset.sum_congr rfl fun t ht ↦ by simp only [ht, ↓reduceIte]
            _ = u₁ + lam * S₁ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h2 : ∑ t ∈ T₂, (if t ∈ T₁ then xs t 0 + lam * (1 - xs t 0) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht ↦ by simp [Finset.disjoint_right.mp hd12 ht]
        have h3 : ∑ t ∈ T₃, (if t ∈ T₁ then xs t 0 + lam * (1 - xs t 0) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht ↦ by simp [Finset.disjoint_right.mp hd13 ht]
        rw [h1, h2, h3, add_zero, add_zero, div_mul_cancel₀ _ hS1_pos.ne']; linarith
    have hdiff : policyReward lowerF H y - policyReward lowerF H xs =
        (∑ t ∈ T₁, (H t).1 * (lam * (1 - xs t 0))) -
          (∑ t ∈ T₂, (H t).1 * xs t 0) - ∑ t ∈ T₃, (H t).1 * xs t 0 := by
      simp only [policyReward_def, lowerF_def, y]
      rw [← hcov, Finset.sum_union hd123, Finset.sum_union hd12,
        Finset.sum_union hd123, Finset.sum_union hd12]
      have h1 : (∑ t ∈ T₁, (H t).1 * (if t ∈ T₁ then xs t 0 + lam * (1 - xs t 0) else 0)) -
          ∑ t ∈ T₁, (H t).1 * xs t 0 = ∑ t ∈ T₁, (H t).1 * (lam * (1 - xs t 0)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t ht ↦ by simp only [ht, ↓reduceIte]; ring
      have h2 : ∑ t ∈ T₂, (H t).1 * (if t ∈ T₁ then xs t 0 + lam * (1 - xs t 0) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by simp [Finset.disjoint_right.mp hd12 ht]
      have h3 : ∑ t ∈ T₃, (H t).1 * (if t ∈ T₁ then xs t 0 + lam * (1 - xs t 0) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by simp [Finset.disjoint_right.mp hd13 ht]
      rw [h2, h3]; linarith
    have hterm1 : r₁ * (u₂ + u₃) ≤ ∑ t ∈ T₁, (H t).1 * (lam * (1 - xs t 0)) := by
      calc r₁ * (u₂ + u₃) ≤ r₁ * ((cVal : ℝ) - u₁) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = r₁ * (lam * S₁) := by rw [div_mul_cancel₀ _ hS1_pos.ne']
        _ = ∑ t ∈ T₁, r₁ * (lam * (1 - xs t 0)) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ ∑ t ∈ T₁, (H t).1 * (lam * (1 - xs t 0)) :=
            Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (hH1 t ht)
              (mul_nonneg hlam_nn (sub_nonneg.mpr (hxs.mem_X t).2))
    have hterm2 : ∑ t ∈ T₂, (H t).1 * xs t 0 = r₂ * u₂ := by
      rw [Finset.sum_congr rfl fun t ht ↦ by rw [hH2 t ht], ← Finset.mul_sum]
    have hterm3 : ∑ t ∈ T₃, (H t).1 * xs t 0 ≤ r₃ * u₃ :=
      (Finset.sum_le_sum fun t ht ↦
        mul_le_mul_of_nonneg_right (hH3 t ht) (hxs.mem_X t).1).trans_eq (Finset.mul_sum _ _ _).symm
    have hopt := offlineOptVal_ge_of_feasible lowerBound_assumptionOne hy_feas
    nlinarith

lemma offlineRegret_ge_of_low_demand {T cVal : ℕ} {H : Fin T → Set.Icc (0 : ℝ) 1}
    {xs : Fin T → Fin 1 → ℝ}
    (hxs : offlineFeasible lowerX lowerG (fun _ ↦ (cVal : ℝ)) H xs)
    {T₁ T₂ T₃ : Finset (Fin T)}
    (hcov : T₁ ∪ T₂ ∪ T₃ = Finset.univ)
    (hd12 : Disjoint T₁ T₂) (hd13 : Disjoint T₁ T₃) (hd23 : Disjoint T₂ T₃)
    {r₁ r₂ r₃ : ℝ} (hr3 : 0 ≤ r₃) (hr32 : r₃ ≤ r₂) (hr21 : r₂ ≤ r₁)
    (hH1 : ∀ t ∈ T₁, r₁ ≤ (H t).1) (hH2 : ∀ t ∈ T₂, (H t).1 = r₂)
    (hH3 : ∀ t ∈ T₃, (H t).1 ≤ r₃)
    (hcard : (T₁.card : ℝ) + (T₂.card : ℝ) ≤ (cVal : ℝ)) :
    (r₂ - r₃) * ((T₂.card : ℝ) - ∑ t ∈ T₂, xs t 0) ≤
      offlineOptVal lowerX lowerF lowerG (fun _ ↦ (cVal : ℝ)) H - policyReward lowerF H xs := by
  classical
  have hd123 : Disjoint (T₁ ∪ T₂) T₃ := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  let u₁ : ℝ := ∑ t ∈ T₁, xs t 0
  let u₂ : ℝ := ∑ t ∈ T₂, xs t 0
  let u₃ : ℝ := ∑ t ∈ T₃, xs t 0
  have hu3_nn : 0 ≤ u₃ := Finset.sum_nonneg fun t _ ↦ (hxs.mem_X t).1
  have hu1_le : u₁ ≤ (T₁.card : ℝ) :=
    (Finset.sum_le_sum fun t _ ↦ (hxs.mem_X t).2).trans_eq (by simp)
  have hu2_le : u₂ ≤ (T₂.card : ℝ) :=
    (Finset.sum_le_sum fun t _ ↦ (hxs.mem_X t).2).trans_eq (by simp)
  have hsum_u : u₁ + u₂ + u₃ ≤ (cVal : ℝ) := by
    have hcap := hxs.sum_g_le 0
    simp only [lowerG_def] at hcap
    rwa [← hcov, Finset.sum_union hd123, Finset.sum_union hd12] at hcap
  let rem : ℝ := (cVal : ℝ) - (T₁.card : ℝ) - (T₂.card : ℝ)
  have hrem_nn : 0 ≤ rem := by linarith
  let mu : ℝ := if u₃ = 0 then 0 else min 1 (rem / u₃)
  have hmu_nn : 0 ≤ mu := by
    dsimp only [mu]; split_ifs
    · exact le_rfl
    · exact le_min zero_le_one (div_nonneg hrem_nn hu3_nn)
  have hmu_le : mu ≤ 1 := by
    dsimp only [mu]; split_ifs
    · exact zero_le_one
    · exact min_le_left _ _
  have hmu_u3_le : mu * u₃ ≤ rem := by
    dsimp only [mu]; split_ifs with h0
    · simp [h0, hrem_nn]
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hu3_nn).trans_eq (div_mul_cancel₀ _ h0)
  have hone_sub_mu_u3 : (1 - mu) * u₃ ≤ ((T₁.card : ℝ) - u₁) + ((T₂.card : ℝ) - u₂) := by
    dsimp only [mu]; split_ifs with h0
    · rw [h0, mul_zero]; linarith
    · rcases le_total 1 (rem / u₃) with hle | hge
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hge, sub_mul, one_mul, div_mul_cancel₀ _ h0]; linarith
  let y : Fin T → Fin 1 → ℝ := fun t _ ↦ if t ∈ T₁ ∪ T₂ then 1 else mu * xs t 0
  have hy_feas : offlineFeasible lowerX lowerG (fun _ ↦ (cVal : ℝ)) H y := by
    refine offlineFeasible_iff.mpr ⟨fun t ↦ ?_, fun _ ↦ ?_⟩
    · dsimp only [y]; split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨mul_nonneg hmu_nn (hxs.mem_X t).1,
          by nlinarith [(hxs.mem_X t).1, (hxs.mem_X t).2]⟩
    · simp only [lowerG_def, y]
      rw [← hcov, Finset.sum_union hd123, Finset.sum_union hd12]
      have h1 : ∑ t ∈ T₁, (if t ∈ T₁ ∪ T₂ then (1 : ℝ) else mu * xs t 0) = (T₁.card : ℝ) := by
        calc ∑ t ∈ T₁, (if t ∈ T₁ ∪ T₂ then (1 : ℝ) else mu * xs t 0)
            = ∑ _t ∈ T₁, (1 : ℝ) :=
              Finset.sum_congr rfl fun t ht ↦ by simp only [Finset.mem_union_left T₂ ht, ↓reduceIte]
          _ = (T₁.card : ℝ) := by simp
      have h2 : ∑ t ∈ T₂, (if t ∈ T₁ ∪ T₂ then (1 : ℝ) else mu * xs t 0) = (T₂.card : ℝ) := by
        calc ∑ t ∈ T₂, (if t ∈ T₁ ∪ T₂ then (1 : ℝ) else mu * xs t 0)
            = ∑ _t ∈ T₂, (1 : ℝ) :=
              Finset.sum_congr rfl fun t ht ↦ by
                simp only [Finset.mem_union_right T₁ ht, ↓reduceIte]
          _ = (T₂.card : ℝ) := by simp
      have h3 : ∑ t ∈ T₃, (if t ∈ T₁ ∪ T₂ then (1 : ℝ) else mu * xs t 0) = mu * u₃ := by
        calc ∑ t ∈ T₃, (if t ∈ T₁ ∪ T₂ then (1 : ℝ) else mu * xs t 0)
            = ∑ t ∈ T₃, (mu * xs t 0) :=
              Finset.sum_congr rfl fun t ht ↦ by
                simp only [Finset.disjoint_right.mp hd123 ht, ↓reduceIte]
          _ = mu * u₃ := (Finset.mul_sum T₃ (fun t ↦ xs t 0) mu).symm
      rw [h1, h2, h3]; linarith
  have hdiff : policyReward lowerF H y - policyReward lowerF H xs =
      (∑ t ∈ T₁, (H t).1 * (1 - xs t 0)) + (∑ t ∈ T₂, (H t).1 * (1 - xs t 0)) -
        ∑ t ∈ T₃, (H t).1 * ((1 - mu) * xs t 0) := by
    simp only [policyReward_def, lowerF_def, y]
    rw [← hcov, Finset.sum_union hd123, Finset.sum_union hd12,
      Finset.sum_union hd123, Finset.sum_union hd12]
    have h1 : (∑ t ∈ T₁, (H t).1 * (if t ∈ T₁ ∪ T₂ then (1 : ℝ) else mu * xs t 0)) -
        ∑ t ∈ T₁, (H t).1 * xs t 0 = ∑ t ∈ T₁, (H t).1 * (1 - xs t 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t ht ↦ by
        simp only [Finset.mem_union_left T₂ ht, ↓reduceIte]; ring
    have h2 : (∑ t ∈ T₂, (H t).1 * (if t ∈ T₁ ∪ T₂ then (1 : ℝ) else mu * xs t 0)) -
        ∑ t ∈ T₂, (H t).1 * xs t 0 = ∑ t ∈ T₂, (H t).1 * (1 - xs t 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t ht ↦ by
        simp only [Finset.mem_union_right T₁ ht, ↓reduceIte]; ring
    have h3 : (∑ t ∈ T₃, (H t).1 * xs t 0) -
        ∑ t ∈ T₃, (H t).1 * (if t ∈ T₁ ∪ T₂ then (1 : ℝ) else mu * xs t 0) =
        ∑ t ∈ T₃, (H t).1 * ((1 - mu) * xs t 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t ht ↦ by
        simp only [Finset.disjoint_right.mp hd123 ht, ↓reduceIte]; ring
    linarith
  have hterm1 : r₁ * ((T₁.card : ℝ) - u₁) ≤ ∑ t ∈ T₁, (H t).1 * (1 - xs t 0) := by
    calc r₁ * ((T₁.card : ℝ) - u₁) = ∑ t ∈ T₁, r₁ * (1 - xs t 0) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ t ∈ T₁, (H t).1 * (1 - xs t 0) :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (hH1 t ht)
            (sub_nonneg.mpr (hxs.mem_X t).2)
  have hterm2 : ∑ t ∈ T₂, (H t).1 * (1 - xs t 0) = r₂ * ((T₂.card : ℝ) - u₂) := by
    rw [Finset.sum_congr rfl fun t ht ↦ by rw [hH2 t ht], ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hterm3 : ∑ t ∈ T₃, (H t).1 * ((1 - mu) * xs t 0) ≤
      r₃ * (((T₁.card : ℝ) - u₁) + ((T₂.card : ℝ) - u₂)) := by
    calc ∑ t ∈ T₃, (H t).1 * ((1 - mu) * xs t 0)
        ≤ ∑ t ∈ T₃, r₃ * ((1 - mu) * xs t 0) :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (hH3 t ht)
            (mul_nonneg (sub_nonneg.mpr hmu_le) (hxs.mem_X t).1)
      _ = r₃ * ((1 - mu) * u₃) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ r₃ * (((T₁.card : ℝ) - u₁) + ((T₂.card : ℝ) - u₂)) :=
          mul_le_mul_of_nonneg_left hone_sub_mu_u3 hr3
  have hopt := offlineOptVal_ge_of_feasible lowerBound_assumptionOne hy_feas
  nlinarith

end Papers.arxiv_2012_06961
