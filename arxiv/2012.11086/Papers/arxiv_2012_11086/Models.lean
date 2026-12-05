module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman, Conall Kelly, and Alexandra Rodkina, "Stabilization of cycles with stochastic
prediction-based and target-oriented control", arXiv:2012.11086 (v1),
https://arxiv.org/abs/2012.11086. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Symmetric Bernoulli Noise, Parameter Regimes, and Population Models

This module constructs the canonical symmetric Bernoulli ($\pm 1$) i.i.d. noise sequence on the
infinite product probability space `ℕ → Bool`, derives the explicit parameter-regime inequalities
for target-oriented control (TOC) and prediction-based control (PBC), and formalizes the Ricker,
logistic, and Maynard Smith population maps along with their equilibria, 2-cycles, derivatives,
and worked parameter examples.

## Main declarations

* `Papers.arxiv_2012_11086.symBernoulliMeasure`,
  `Papers.arxiv_2012_11086.symBernoulliProdMeasure`,
  `Papers.arxiv_2012_11086.symBernoulliSeq`: canonical symmetric $\pm 1$ Bernoulli distribution and
  i.i.d. product sequence on `ℕ → Bool`, together with expectation formulas, measurability,
  independence, identical distribution, and boundedness.
* `Papers.arxiv_2012_11086.toc_det_regime_bound`, `Papers.arxiv_2012_11086.toc_det_regime_strict`,
  `Papers.arxiv_2012_11086.toc_bernoulli_cond_of_sq_mem_Ioo`,
  `Papers.arxiv_2012_11086.toc_bernoulli_cond_of_sqrt_bounds`: deterministic and Bernoulli TOC
  stabilization parameter ranges.
* `Papers.arxiv_2012_11086.pbcBernoulliLower`, `Papers.arxiv_2012_11086.pbcBernoulliUpper`,
  `Papers.arxiv_2012_11086.pbc_det_fails_of_gt_one`,
  `Papers.arxiv_2012_11086.pbc_bernoulli_cond_of_sq_mem_Ioo`,
  `Papers.arxiv_2012_11086.tendsto_pbcBernoulliLower_one`,
  `Papers.arxiv_2012_11086.tendsto_pbcBernoulliLower_of_gt_one`,
  `exists_alpha_pbcBernoulliLower_lt_one`: Bernoulli PBC stabilization bounds
  and asymptotic analysis of the lower noise threshold $l_{\mathrm{low}}$.
* `Papers.arxiv_2012_11086.rickerMap`, `Papers.arxiv_2012_11086.logisticMap`,
  `Papers.arxiv_2012_11086.maynardSmithMap`, `Papers.arxiv_2012_11086.rickerPBCDet`: Ricker,
  logistic, Maynard Smith, and deterministic PBC-controlled Ricker maps, together with equilibrium,
  2-cycle, derivative, and active-noise parameter verifications.

## Source correspondence

Formalizes material from `BravKellRodk_for_arxiv.tex` (`arXiv:2012.11086v1`):
* Remark II.12 (Eqs. (24)–(25)): `toc_det_regime_bound`, `toc_det_regime_strict`,
  `toc_bernoulli_cond_of_sq_mem_Ioo`, `toc_bernoulli_cond_of_sqrt_bounds`.
* Remark II.17: `pbcBernoulliLower`, `pbcBernoulliUpper`, `pbc_det_fails_of_gt_one`,
  `pbc_bernoulli_cond_of_sq_mem_Ioo`, `pbcBernoulliLower_zero_one`,
  `pbcBernoulliLower_two_zero_one`, `pbcBernoulliUpper_two_zero_one`,
  `pbcBernoulliLower_one_eq`, `tendsto_pbcBernoulliLower_one`,
  `tendsto_pbcBernoulliLower_of_gt_one`, `exists_alpha_pbcBernoulliLower_lt_one`.
* Remark II.19: `pbc_max_dominant_branch`, `remark_2pbc_ricker_k1`, `remark_2pbc_ricker_k2`.
* Remark II.20: `rickerPBCDet`, `hasDerivAt_rickerPBCDet`,
  `rickerPBCDet_deriv_one_gt_neg_one_iff`.
* Section III (Eqs. (38)–(40), Examples III.1–III.5): `rickerMap`, `logisticMap`,
  `maynardSmithMap`, `maynardSmithMap_two`, `maynardSmithMap_four`,
  `hasDerivAt_maynardSmithMap_two`, `maynardSmith_bernoulli_stab_param`, `logisticMap_zero`,
  `logisticMap_fixed`, `logisticMap_twoCycle`.

## Formalization notes

No source adjustments are needed in this module; see `Papers/arxiv-2012.11086/README.md`
(`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.«arxiv_2012_11086»

/-! ### 1. Symmetric Bernoulli ($\pm 1$) Noise on a Product Probability Space -/

/-- Symmetric probability measure on `Bool` assigning mass `1 / 2` to `true` and `false`. -/
noncomputable def symBernoulliMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

/-- Unfolding lemma for `symBernoulliMeasure`. -/
theorem symBernoulliMeasure_def :
    symBernoulliMeasure =
      (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false := by
  rw [symBernoulliMeasure]

/-- Symmetric Rademacher random variable on `Bool` taking values `1` on `true` and `-1` on
`false`. -/
def symBernoulliRV (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Unfolding lemma for `symBernoulliRV`. -/
theorem symBernoulliRV_def (b : Bool) : symBernoulliRV b = if b then 1 else -1 := by
  rw [symBernoulliRV]

@[simp]
theorem symBernoulliRV_true : symBernoulliRV true = 1 := by
  simp [symBernoulliRV]

@[simp]
theorem symBernoulliRV_false : symBernoulliRV false = -1 := by
  simp [symBernoulliRV]

/-- `symBernoulliMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureSymBernoulliMeasure :
    IsProbabilityMeasure symBernoulliMeasure where
  measure_univ := by
    rw [symBernoulliMeasure]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- Infinite product probability measure on `ℕ → Bool` with symmetric Bernoulli marginals. -/
noncomputable def symBernoulliProdMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ symBernoulliMeasure)

/-- Unfolding lemma for `symBernoulliProdMeasure`. -/
theorem symBernoulliProdMeasure_def :
    symBernoulliProdMeasure = Measure.infinitePi (fun _ : ℕ ↦ symBernoulliMeasure) := by
  rw [symBernoulliProdMeasure]

/-- `symBernoulliProdMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureSymBernoulliProdMeasure :
    IsProbabilityMeasure symBernoulliProdMeasure := by
  rw [symBernoulliProdMeasure]
  infer_instance

/-- The `n`-th coordinate symmetric Bernoulli ($\pm 1$) random variable on `ℕ → Bool`. -/
def symBernoulliSeq (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  symBernoulliRV (ω n)

/-- Unfolding lemma for `symBernoulliSeq`. -/
theorem symBernoulliSeq_def (n : ℕ) (ω : ℕ → Bool) :
    symBernoulliSeq n ω = symBernoulliRV (ω n) := by
  rw [symBernoulliSeq]

/-- Expectation of `h ∘ symBernoulliRV` under `symBernoulliMeasure`. -/
theorem integral_symBernoulli (h : ℝ → ℝ) :
    ∫ b, h (symBernoulliRV b) ∂symBernoulliMeasure = (h 1 + h (-1)) / 2 := by
  rw [symBernoulliMeasure]
  have h1 : Integrable (fun b ↦ h (symBernoulliRV b)) ((1 / 2 : ENNReal) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable (fun b ↦ h (symBernoulliRV b)) ((1 / 2 : ENNReal) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, symBernoulliRV_true, symBernoulliRV_false]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Expectation of `h ∘ symBernoulliSeq n` under `symBernoulliProdMeasure`. -/
theorem integral_symBernoulliSeq (n : ℕ) (h : ℝ → ℝ) :
    ∫ ω, h (symBernoulliSeq n ω) ∂symBernoulliProdMeasure = (h 1 + h (-1)) / 2 := by
  have hmp : MeasurePreserving (Function.eval n) symBernoulliProdMeasure symBernoulliMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ symBernoulliMeasure) n
  have heq : ∫ ω, h (symBernoulliSeq n ω) ∂symBernoulliProdMeasure =
      ∫ b, h (symBernoulliRV b) ∂symBernoulliMeasure := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
    · rfl
    · exact (measurable_of_countable (fun b ↦ h (symBernoulliRV b))).aestronglyMeasurable
  rw [heq, integral_symBernoulli]

/-- Expectation of `Real.log |a + b * ξ_n|` for symmetric Bernoulli noise `ξ_n`, assuming
`a + b ≠ 0` and `a - b ≠ 0`. -/
theorem integral_log_abs_symBernoulliSeq (n : ℕ) {a b : ℝ} (h1 : a + b ≠ 0) (h2 : a - b ≠ 0) :
    ∫ ω, Real.log |a + b * symBernoulliSeq n ω| ∂symBernoulliProdMeasure =
      Real.log |a ^ 2 - b ^ 2| / 2 := by
  rw [integral_symBernoulliSeq n (fun x ↦ Real.log |a + b * x|)]
  have hprod : |a + b * 1| * |a + b * (-1)| = |a ^ 2 - b ^ 2| := by
    rw [← abs_mul]
    congr 1
    ring
  have ha1 : |a + b * 1| ≠ 0 := abs_ne_zero.mpr (by simpa [mul_one] using h1)
  have ha2 : |a + b * (-1)| ≠ 0 := abs_ne_zero.mpr (by
    rw [show a + b * (-1) = a - b by ring]
    exact h2)
  rw [← Real.log_mul ha1 ha2, hprod]

/-- Each coordinate `symBernoulliSeq n` is measurable. -/
theorem symBernoulliSeq_measurable (n : ℕ) : Measurable (symBernoulliSeq n) :=
  (measurable_of_countable symBernoulliRV).comp (measurable_pi_apply n)

/-- The sequence `symBernoulliSeq` is mutually independent under `symBernoulliProdMeasure`. -/
theorem symBernoulliSeq_iIndepFun :
    ProbabilityTheory.iIndepFun symBernoulliSeq symBernoulliProdMeasure :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ symBernoulliMeasure)
    (X := fun _ ↦ symBernoulliRV) (fun _ ↦ measurable_of_countable symBernoulliRV)

/-- Any two coordinates `symBernoulliSeq n` and `symBernoulliSeq m` are identically distributed
under `symBernoulliProdMeasure`. -/
theorem symBernoulliSeq_identDistrib (n m : ℕ) :
    ProbabilityTheory.IdentDistrib (symBernoulliSeq n) (symBernoulliSeq m)
      symBernoulliProdMeasure symBernoulliProdMeasure := by
  have hlaw : ∀ k : ℕ,
      Measure.map (symBernoulliSeq k) symBernoulliProdMeasure =
        Measure.map symBernoulliRV symBernoulliMeasure := by
    intro k
    have hcomp : symBernoulliSeq k = symBernoulliRV ∘ (fun ω : ℕ → Bool ↦ ω k) := rfl
    rw [hcomp, ← Measure.map_map (measurable_of_countable symBernoulliRV) (measurable_pi_apply k),
      symBernoulliProdMeasure, Measure.infinitePi_map_eval]
  exact ⟨(symBernoulliSeq_measurable n).aemeasurable,
    (symBernoulliSeq_measurable m).aemeasurable, by rw [hlaw n, hlaw m]⟩

/-- The symmetric Bernoulli sequence is bounded in absolute value by `1`. -/
theorem symBernoulliSeq_abs_le_one (n : ℕ) (ω : ℕ → Bool) :
    |symBernoulliSeq n ω| ≤ 1 := by
  rw [symBernoulliSeq]
  cases ω n <;> simp

/-! ### 2. TOC Parameter Ranges and Bernoulli Stabilization Conditions -/

/-- Deterministic TOC parameter range: if `l ≤ min (1 - α) (α - 1 + L^(-k))`, then
`1 - α + l ≤ L^(-k)`. -/
theorem toc_det_regime_bound {L α l : ℝ} {k : ℕ}
    (hl : l ≤ min (1 - α) (α - 1 + L ^ (-(k : ℤ)))) :
    1 - α + l ≤ L ^ (-(k : ℤ)) := by
  linarith [(le_min_iff.mp hl).2]

/-- Deterministic TOC parameter range with full Remark bounds: if `1 ≤ L`, `1 ≤ k`,
`α ∈ (1 - L^(-k), 1)`, and `0 ≤ l ≤ min (1 - α) (α - 1 + L^(-k))`, then
`1 - α + l ∈ Set.Icc 0 (L ^ (-(k : ℤ)))`, `0 < L ^ (-(k : ℤ)) ≤ 1`, and `α + l ≤ 1`. -/
theorem toc_det_regime_mem_Icc {L α l : ℝ} {k : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k)
    (hα : α ∈ Set.Ioo (1 - L ^ (-(k : ℤ))) 1) (hl0 : 0 ≤ l)
    (hl : l ≤ min (1 - α) (α - 1 + L ^ (-(k : ℤ)))) :
    1 - α + l ∈ Set.Icc (0 : ℝ) (L ^ (-(k : ℤ))) ∧
      L ^ (-(k : ℤ)) ∈ Set.Ioc (0 : ℝ) 1 ∧ α + l ≤ 1 ∧ 0 < (k : ℝ) := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hLk_pos : 0 < L ^ (-(k : ℤ)) := zpow_pos hLpos _
  have hLk_le : L ^ (-(k : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨⟨by linarith [hα.2, hl0], by linarith [(le_min_iff.mp hl).2]⟩,
    ⟨hLk_pos, hLk_le⟩, by linarith [(le_min_iff.mp hl).1], hk_pos⟩

/-- Strict deterministic TOC contraction bound: if `1 ≤ L`, `1 ≤ k`, and
`l < α - 1 + L^(-k)`, then `L * (1 - α + l) * L^(k - 1) < 1`. -/
theorem toc_det_regime_strict {L α l : ℝ} {k : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k)
    (hl : l < α - 1 + L ^ (-(k : ℤ))) :
    L * (1 - α + l) * L ^ (k - 1) < 1 := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hLk_pos : 0 < L ^ k := pow_pos hLpos k
  have h1 : 1 - α + l < L ^ (-(k : ℤ)) := by linarith
  have hmul : L * (1 - α + l) * L ^ (k - 1) = (1 - α + l) * L ^ k := by
    have hk_eq : 1 + (k - 1) = k := Nat.add_sub_of_le hk
    calc
      L * (1 - α + l) * L ^ (k - 1) = (1 - α + l) * (L ^ 1 * L ^ (k - 1)) := by ring
      _ = (1 - α + l) * L ^ (1 + (k - 1)) := by rw [← pow_add]
      _ = (1 - α + l) * L ^ k := by rw [hk_eq]
  rw [hmul]
  have h2 : (1 - α + l) * L ^ k < L ^ (-(k : ℤ)) * L ^ k :=
    mul_lt_mul_of_pos_right h1 hLk_pos
  have h3 : L ^ (-(k : ℤ)) * L ^ k = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (ne_of_gt hLk_pos)]
  linarith

/-- Bernoulli TOC logarithmic stabilization inequality in squared noise intensity `l ^ 2`:
if `(1 - α)^2 - L^(-2k) < l^2 < (1 - α)^2 + L^(-2k)` and `(1 - α)^2 - l^2 ≠ 0`, then
`-(Real.log |(1 - α)^2 - l^2| / 2) > k * Real.log L`. -/
theorem toc_bernoulli_cond_of_sq_mem_Ioo {L α l : ℝ} {k : ℕ}
    (hlo : (1 - α) ^ 2 - L ^ (-(2 * k : ℤ)) < l ^ 2)
    (hhi : l ^ 2 < (1 - α) ^ 2 + L ^ (-(2 * k : ℤ)))
    (hne : (1 - α) ^ 2 - l ^ 2 ≠ 0) :
    -(Real.log |(1 - α) ^ 2 - l ^ 2| / 2) > (k : ℝ) * Real.log L := by
  have habs : |(1 - α) ^ 2 - l ^ 2| < L ^ (-(2 * k : ℤ)) :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlog : Real.log |(1 - α) ^ 2 - l ^ 2| < Real.log (L ^ (-(2 * k : ℤ))) :=
    Real.log_lt_log (abs_pos.mpr hne) habs
  rw [Real.log_zpow] at hlog
  push_cast at hlog
  linarith

/-- Square-root form of the Bernoulli TOC stabilization condition: if `0 < L`, `0 ≤ l`,
`l ≠ |1 - α|`, and `√((1 - α)^2 - L^(-2k)) < l < √((1 - α)^2 + L^(-2k))`, then
`-(Real.log |(1 - α)^2 - l^2| / 2) > k * Real.log L`. -/
theorem toc_bernoulli_cond_of_sqrt_bounds {L α l : ℝ} {k : ℕ} (hL : 0 < L)
    (hl0 : 0 ≤ l) (hne : l ≠ |1 - α|)
    (hlo : Real.sqrt ((1 - α) ^ 2 - L ^ (-(2 * k : ℤ))) < l)
    (hhi : l < Real.sqrt ((1 - α) ^ 2 + L ^ (-(2 * k : ℤ)))) :
    -(Real.log |(1 - α) ^ 2 - l ^ 2| / 2) > (k : ℝ) * Real.log L := by
  have hLpow_pos : 0 < L ^ (-(2 * k : ℤ)) := zpow_pos hL _
  have hsq_lo : (1 - α) ^ 2 - L ^ (-(2 * k : ℤ)) < l ^ 2 := by
    by_cases hneg : (1 - α) ^ 2 - L ^ (-(2 * k : ℤ)) < 0
    · linarith [sq_nonneg l]
    · push Not at hneg
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((1 - α) ^ 2 - L ^ (-(2 * k : ℤ)))]) hlo
      rwa [Real.sq_sqrt hneg] at hsq
  have hsq_hi : l ^ 2 < (1 - α) ^ 2 + L ^ (-(2 * k : ℤ)) := by
    have hnonneg : 0 ≤ (1 - α) ^ 2 + L ^ (-(2 * k : ℤ)) := by
      linarith [sq_nonneg (1 - α), hLpow_pos]
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((1 - α) ^ 2 + L ^ (-(2 * k : ℤ)))]) hhi
    rwa [Real.sq_sqrt hnonneg] at hsq
  have hne_sq : (1 - α) ^ 2 - l ^ 2 ≠ 0 := by
    intro hzero
    have hsq_eq : l ^ 2 = (1 - α) ^ 2 := by linarith
    have habs_eq : |l| = |1 - α| := (sq_eq_sq_iff_abs_eq_abs l (1 - α)).mp hsq_eq
    rw [abs_of_nonneg hl0] at habs_eq
    exact hne habs_eq
  exact toc_bernoulli_cond_of_sq_mem_Ioo hsq_lo hsq_hi hne_sq

/-! ### 3. PBC Linear-Expansion Bernoulli Bounds and Asymptotic Analysis -/

/-- Lower threshold $l_{\mathrm{low}}$ for $l^2$ in the symmetric Bernoulli PBC stabilization
condition. -/
noncomputable def pbcBernoulliLower (A α : ℝ) (k : ℕ) : ℝ :=
  (((1 - α) * A + α) ^ 2 - A ^ (-(2 * (k - 1) : ℤ))) / (1 - A) ^ 2

/-- Unfolding lemma for `pbcBernoulliLower`. -/
theorem pbcBernoulliLower_def (A α : ℝ) (k : ℕ) :
    pbcBernoulliLower A α k =
      (((1 - α) * A + α) ^ 2 - A ^ (-(2 * (k - 1) : ℤ))) / (1 - A) ^ 2 := by
  rw [pbcBernoulliLower]

/-- Upper threshold for $l^2$ in the symmetric Bernoulli PBC stabilization condition. -/
noncomputable def pbcBernoulliUpper (A α : ℝ) (k : ℕ) : ℝ :=
  (((1 - α) * A + α) ^ 2 + A ^ (-(2 * (k - 1) : ℤ))) / (1 - A) ^ 2

/-- Unfolding lemma for `pbcBernoulliUpper`. -/
theorem pbcBernoulliUpper_def (A α : ℝ) (k : ℕ) :
    pbcBernoulliUpper A α k =
      (((1 - α) * A + α) ^ 2 + A ^ (-(2 * (k - 1) : ℤ))) / (1 - A) ^ 2 := by
  rw [pbcBernoulliUpper]

/-- Deterministic PBC fails to satisfy the linear-expansion stabilization inequality whenever
`1 < A`, `α < 1`, and `1 ≤ k`. -/
theorem pbc_det_fails_of_gt_one {A α : ℝ} {k : ℕ} (hA : 1 < A) (hα1 : α < 1) (hk : 1 ≤ k) :
    -Real.log |(1 - α) * A + α| ≤ ((k : ℝ) - 1) * Real.log |A| := by
  have h1 : 1 < (1 - α) * A + α := by nlinarith
  have hpos : 0 < (1 - α) * A + α := by linarith
  have hlog1 : 0 < Real.log |(1 - α) * A + α| := by
    rw [abs_of_pos hpos]
    exact Real.log_pos h1
  have hlogA : 0 < Real.log |A| := by
    rw [abs_of_pos (by linarith)]
    exact Real.log_pos hA
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hprod : 0 ≤ ((k : ℝ) - 1) * Real.log |A| := mul_nonneg hk1 (le_of_lt hlogA)
  linarith

/-- Symmetric Bernoulli PBC linear-expansion stabilization inequality when `l ^ 2` lies strictly
between `pbcBernoulliLower A α k` and `pbcBernoulliUpper A α k`. -/
theorem pbc_bernoulli_cond_of_sq_mem_Ioo {A α l : ℝ} {k : ℕ} (hA1 : A ≠ 1)
    (hlo : pbcBernoulliLower A α k < l ^ 2)
    (hhi : l ^ 2 < pbcBernoulliUpper A α k)
    (hne : ((1 - α) * A + α) ^ 2 - (1 - A) ^ 2 * l ^ 2 ≠ 0) :
    -(Real.log |((1 - α) * A + α) ^ 2 - (1 - A) ^ 2 * l ^ 2| / 2) >
      ((k : ℝ) - 1) * Real.log |A| := by
  have hden : 0 < (1 - A) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hA1.symm)
  rw [pbcBernoulliLower, div_lt_iff₀ hden] at hlo
  rw [pbcBernoulliUpper, lt_div_iff₀ hden] at hhi
  have hpow_eq : A ^ (-(2 * ((k : ℤ) - 1))) = |A| ^ (-(2 * ((k : ℤ) - 1))) := by
    calc
      A ^ (-(2 * ((k : ℤ) - 1))) = (A ^ (2 : ℤ)) ^ (-((k : ℤ) - 1)) := by
        rw [← zpow_mul]; congr 1; ring
      _ = (|A| ^ (2 : ℤ)) ^ (-((k : ℤ) - 1)) := by
        rw [zpow_ofNat, zpow_ofNat, sq_abs]
      _ = |A| ^ (-(2 * ((k : ℤ) - 1))) := by
        rw [← zpow_mul]; congr 1; ring
  have habs : |((1 - α) * A + α) ^ 2 - (1 - A) ^ 2 * l ^ 2| < |A| ^ (-(2 * ((k : ℤ) - 1))) := by
    rw [← hpow_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlog : Real.log |((1 - α) * A + α) ^ 2 - (1 - A) ^ 2 * l ^ 2| <
      Real.log (|A| ^ (-(2 * ((k : ℤ) - 1)))) :=
    Real.log_lt_log (abs_pos.mpr hne) habs
  rw [Real.log_zpow] at hlog
  push_cast at hlog
  linarith

/-- Explicit formula for `pbcBernoulliLower A 0 1` when `A ≠ 1`. -/
theorem pbcBernoulliLower_zero_one {A : ℝ} (hA : A ≠ 1) :
    pbcBernoulliLower A 0 1 = 1 + 2 / (A - 1) := by
  have h1 : 1 - A ≠ 0 := sub_ne_zero.mpr hA.symm
  have h2 : A - 1 ≠ 0 := sub_ne_zero.mpr hA
  rw [pbcBernoulliLower]
  have hpow : A ^ (-(2 * ((1 : ℕ) - 1) : ℤ)) = 1 := by norm_num
  rw [hpow]
  field_simp [h1, h2]
  ring

/-- For `1 < A`, the unforced (`α = 0`) single-step (`k = 1`) lower bound exceeds `1`. -/
theorem one_lt_pbcBernoulliLower_zero_one {A : ℝ} (hA : 1 < A) :
    1 < pbcBernoulliLower A 0 1 := by
  rw [pbcBernoulliLower_zero_one (ne_of_gt hA)]
  have hpos : 0 < 2 / (A - 1) := div_pos two_pos (sub_pos.mpr hA)
  linarith

/-- Worked example value: `pbcBernoulliLower 2 0 1 = 3`. -/
theorem pbcBernoulliLower_two_zero_one : pbcBernoulliLower 2 0 1 = 3 := by
  rw [pbcBernoulliLower]
  norm_num

/-- Worked example value: `pbcBernoulliUpper 2 0 1 = 5`. -/
theorem pbcBernoulliUpper_two_zero_one : pbcBernoulliUpper 2 0 1 = 5 := by
  rw [pbcBernoulliUpper]
  norm_num

/-- Simplified single-step (`k = 1`) formula for `pbcBernoulliLower A α 1` when `A ≠ 1`. -/
theorem pbcBernoulliLower_one_eq {A : ℝ} (hA : A ≠ 1) (α : ℝ) :
    pbcBernoulliLower A α 1 = (1 - α) * ((1 - α) * (A - 1) + 2) / (A - 1) := by
  have h1 : 1 - A ≠ 0 := sub_ne_zero.mpr hA.symm
  have h2 : A - 1 ≠ 0 := sub_ne_zero.mpr hA
  rw [pbcBernoulliLower]
  have hpow : A ^ (-(2 * ((1 : ℕ) - 1) : ℤ)) = 1 := by norm_num
  rw [hpow]
  field_simp [h1, h2]
  ring

/-- For `k = 1` and `A ≠ 1`, `pbcBernoulliLower A α 1 → 0` as `α → 1`. -/
theorem tendsto_pbcBernoulliLower_one {A : ℝ} (hA : A ≠ 1) :
    Tendsto (fun α ↦ pbcBernoulliLower A α 1) (𝓝 1) (𝓝 0) := by
  have hfun : (fun α ↦ pbcBernoulliLower A α 1) =
      fun α ↦ (1 - α) * ((1 - α) * (A - 1) + 2) / (A - 1) :=
    funext (pbcBernoulliLower_one_eq hA)
  rw [hfun]
  have hcont : Continuous (fun α : ℝ ↦ (1 - α) * ((1 - α) * (A - 1) + 2) / (A - 1)) := by
    fun_prop
  have hlim := hcont.tendsto 1
  simpa using hlim

/-- For any `A : ℝ` and `k : ℕ`, `pbcBernoulliLower A α k` converges to
`(1 - A ^ (-(2 * (k - 1)))) / (1 - A) ^ 2` as `α → 1`. -/
theorem tendsto_pbcBernoulliLower_of_gt_one (A : ℝ) (k : ℕ) :
    Tendsto (fun α ↦ pbcBernoulliLower A α k) (𝓝 1)
      (𝓝 ((1 - A ^ (-(2 * (k - 1) : ℤ))) / (1 - A) ^ 2)) := by
  have hcont : Continuous (fun α : ℝ ↦ pbcBernoulliLower A α k) := by
    unfold pbcBernoulliLower
    fun_prop
  have hlim := hcont.tendsto 1
  simpa [pbcBernoulliLower] using hlim

/-- For `2 < A` and any `k : ℕ`, there exists `α ∈ (0, 1)` such that
`pbcBernoulliLower A α k < 1`. -/
theorem exists_alpha_pbcBernoulliLower_lt_one {A : ℝ} {k : ℕ} (hA : 2 < A) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, pbcBernoulliLower A α k < 1 := by
  have hApos : 0 < A := by linarith
  have hlim := tendsto_pbcBernoulliLower_of_gt_one A k
  have hval_lt : (1 - A ^ (-(2 * (k - 1) : ℤ))) / (1 - A) ^ 2 < 1 := by
    have hpow_pos : 0 < A ^ (-(2 * (k - 1) : ℤ)) := zpow_pos hApos _
    have hden_gt : 1 < (1 - A) ^ 2 := by nlinarith
    have hden_pos : 0 < (1 - A) ^ 2 := by linarith
    rw [div_lt_one hden_pos]
    linarith
  have hev : ∀ᶠ α in 𝓝 (1 : ℝ), pbcBernoulliLower A α k < 1 :=
    hlim.eventually (gt_mem_nhds hval_lt)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδltε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδlehalf : δ ≤ 1 / 2 := min_le_right _ _
  refine ⟨1 - δ, ⟨by linarith, by linarith⟩, hball ?_⟩
  rw [Real.dist_eq]
  have habs : |(1 - δ) - 1| = δ := by
    rw [show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδpos]
  linarith

/-! ### 4. Population Models, Derivatives, and Worked Examples -/

/-- The Ricker population map $f_1(x) = x e^{r(1 - x)}$. -/
noncomputable def rickerMap (r x : ℝ) : ℝ :=
  x * Real.exp (r * (1 - x))

/-- Unfolding lemma for `rickerMap`. -/
theorem rickerMap_def (r x : ℝ) : rickerMap r x = x * Real.exp (r * (1 - x)) := by
  rw [rickerMap]

/-- The logistic population map $f_2(x) = r x (1 - x)$. -/
def logisticMap (r x : ℝ) : ℝ :=
  r * x * (1 - x)

/-- Unfolding lemma for `logisticMap`. -/
theorem logisticMap_def (r x : ℝ) : logisticMap r x = r * x * (1 - x) := by
  rw [logisticMap]

/-- The Maynard Smith population map $f_3(x) = 3 x / (2 + (x - 3)^2)$. -/
noncomputable def maynardSmithMap (x : ℝ) : ℝ :=
  3 * x / (2 + (x - 3) ^ 2)

/-- Unfolding lemma for `maynardSmithMap`. -/
theorem maynardSmithMap_def (x : ℝ) : maynardSmithMap x = 3 * x / (2 + (x - 3) ^ 2) := by
  rw [maynardSmithMap]

/-- `x = 1` is an equilibrium of the Ricker map for every `r`. -/
@[simp]
theorem rickerMap_one (r : ℝ) : rickerMap r 1 = 1 := by
  simp [rickerMap]

/-- The Ricker map preserves nonnegativity. -/
theorem rickerMap_nonneg (r : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rickerMap r x :=
  mul_nonneg hx (le_of_lt (Real.exp_pos _))

/-- Derivative of the Ricker map at any point `x`. -/
theorem hasDerivAt_rickerMap (r x : ℝ) :
    HasDerivAt (rickerMap r) ((1 - r * x) * Real.exp (r * (1 - x))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ r * (1 - t)) (-r) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    simpa [mul_neg, mul_one] using hsub.const_mul r
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (r * (1 - t)))
      (-r * Real.exp (r * (1 - x))) x := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (r * (1 - x))).comp x hlin
  have hmul := (hasDerivAt_id x).mul hexp
  have hfun : (id * fun t : ℝ ↦ Real.exp (r * (1 - t))) = rickerMap r := by
    ext t
    exact (rickerMap_def r t).symm
  rw [hfun] at hmul
  dsimp only [id_eq] at hmul
  convert hmul using 1
  ring

/-- Derivative of the Ricker map at its positive equilibrium `x = 1`. -/
theorem hasDerivAt_rickerMap_one (r : ℝ) :
    HasDerivAt (rickerMap r) (1 - r) 1 := by
  simpa using hasDerivAt_rickerMap r 1

/-- Deterministic single-step PBC-controlled Ricker map
$f_\alpha(x) = (1 - \alpha) f_1(x) + \alpha x$. -/
noncomputable def rickerPBCDet (r α x : ℝ) : ℝ :=
  (1 - α) * rickerMap r x + α * x

/-- Unfolding lemma for `rickerPBCDet`. -/
theorem rickerPBCDet_def (r α x : ℝ) :
    rickerPBCDet r α x = (1 - α) * rickerMap r x + α * x := by
  rw [rickerPBCDet]

/-- Derivative of the deterministic PBC-controlled Ricker map at any point `x`. -/
theorem hasDerivAt_rickerPBCDet (r α x : ℝ) :
    HasDerivAt (rickerPBCDet r α)
      ((1 - α) * (1 - r * x) * Real.exp (r * (1 - x)) + α) x := by
  have h1 := (hasDerivAt_rickerMap r x).const_mul (1 - α)
  have h2 : HasDerivAt (fun t : ℝ ↦ α * t) α x := by
    simpa using (hasDerivAt_id x).const_mul α
  have hadd := h1.add h2
  have hfun : ((fun y : ℝ ↦ (1 - α) * rickerMap r y) + fun t : ℝ ↦ α * t) =
      rickerPBCDet r α := by
    ext t
    exact (rickerPBCDet_def r α t).symm
  rw [hfun] at hadd
  convert hadd using 1
  ring

/-- Local stability threshold at `K = 1` for the deterministic PBC-controlled Ricker map:
for `0 < r`, `(1 - α) * (1 - r) + α > -1 ↔ α > (r - 2) / r`. -/
theorem rickerPBCDet_deriv_one_gt_neg_one_iff {r α : ℝ} (hr : 0 < r) :
    (1 - α) * (1 - r) + α > -1 ↔ α > (r - 2) / r := by
  rw [gt_iff_lt, gt_iff_lt, div_lt_iff₀ hr]
  constructor <;> intro h <;> linarith

/-- Dominant branch inequality for the max-type PBC condition: if `0 < L`, `0 ≤ l`,
`α + l < 1 - (1 + L)⁻¹`, and `|v| ≤ 1`, then `α + l * v ≤ (1 - α - l * v) * L`. -/
theorem pbc_max_dominant_branch {L α l v : ℝ} (hL : 0 < L) (hl : 0 ≤ l)
    (hαl : α + l < 1 - (1 + L)⁻¹) (hv : |v| ≤ 1) :
    α + l * v ≤ (1 - α - l * v) * L := by
  have h1L : 0 < 1 + L := by linarith
  have hlv : l * v ≤ l := by
    have hv1 : v ≤ 1 := (abs_le.mp hv).2
    nlinarith
  have hmul : (α + l) * (1 + L) < L := by
    have h1 : (α + l) * (1 + L) < (1 - (1 + L)⁻¹) * (1 + L) :=
      mul_lt_mul_of_pos_right hαl h1L
    have h2 : (1 - (1 + L)⁻¹) * (1 + L) = L := by
      field_simp [ne_of_gt h1L]
      ring
    linarith
  have hstep : (α + l * v) * (1 + L) ≤ (α + l) * (1 + L) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h1L)
  nlinarith

/-- Analytical verification of the `k = 1` active-noise Ricker PBC example (`L = 3 / 2`,
`α = 3 / 10`, `l = 6 / 25`): deterministic criterion fails, while the max-type Bernoulli
stabilization inequality holds strictly. -/
theorem remark_2pbc_ricker_k1 :
    let L : ℝ := 3 / 2
    let α : ℝ := 3 / 10
    let l : ℝ := 6 / 25
    let k : ℕ := 1
    ¬ (α > 1 - L⁻¹) ∧
      -(∫ ω, max (Real.log |α + l * symBernoulliSeq 1 ω|)
          (Real.log (|1 - α - l * symBernoulliSeq 1 ω| * L)) ∂symBernoulliProdMeasure) >
        ((k : ℝ) - 1) * Real.log L := by
  dsimp only
  constructor
  · norm_num
  · rw [integral_symBernoulliSeq 1 (fun x ↦
      max (Real.log |(3 / 10 : ℝ) + (6 / 25) * x|)
        (Real.log (|1 - (3 / 10 : ℝ) - (6 / 25) * x| * (3 / 2))))]
    have hmax1 :
        max (Real.log |(3 / 10 : ℝ) + (6 / 25) * 1|)
          (Real.log (|1 - (3 / 10 : ℝ) - (6 / 25) * 1| * (3 / 2))) =
        Real.log (69 / 100) := by
      have ha : |(3 / 10 : ℝ) + (6 / 25) * 1| = 27 / 50 := by norm_num
      have hb : |1 - (3 / 10 : ℝ) - (6 / 25) * 1| * (3 / 2) = 69 / 100 := by norm_num
      rw [ha, hb, max_eq_right]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have hmax2 :
        max (Real.log |(3 / 10 : ℝ) + (6 / 25) * (-1)|)
          (Real.log (|1 - (3 / 10 : ℝ) - (6 / 25) * (-1)| * (3 / 2))) =
        Real.log (141 / 100) := by
      have ha : |(3 / 10 : ℝ) + (6 / 25) * (-1)| = 3 / 50 := by norm_num
      have hb : |1 - (3 / 10 : ℝ) - (6 / 25) * (-1)| * (3 / 2) = 141 / 100 := by norm_num
      rw [ha, hb, max_eq_right]
      exact Real.log_le_log (by norm_num) (by norm_num)
    rw [hmax1, hmax2, ← Real.log_mul (by norm_num) (by norm_num)]
    have hprod : (69 / 100 : ℝ) * (141 / 100) < 1 := by norm_num
    have hlogneg : Real.log ((69 / 100 : ℝ) * (141 / 100)) < 0 :=
      Real.log_neg (by norm_num) hprod
    norm_num
    linarith

/-- Analytical verification of the `k = 2` pulsed active-noise Ricker PBC example (`L = 6 / 5`,
`α = 7 / 25`, `l = 27 / 100`): deterministic pulsed criterion fails, while the max-type Bernoulli
stabilization inequality holds strictly. -/
theorem remark_2pbc_ricker_k2 :
    let L : ℝ := 6 / 5
    let α : ℝ := 7 / 25
    let l : ℝ := 27 / 100
    let k : ℕ := 2
    ¬ (1 - L ^ (-(2 : ℤ)) < α) ∧
      -(∫ ω, max (Real.log |α + l * symBernoulliSeq 1 ω|)
          (Real.log (|1 - α - l * symBernoulliSeq 1 ω| * L)) ∂symBernoulliProdMeasure) >
        ((k : ℝ) - 1) * Real.log L := by
  dsimp only
  constructor
  · norm_num
  · rw [integral_symBernoulliSeq 1 (fun x ↦
      max (Real.log |(7 / 25 : ℝ) + (27 / 100) * x|)
        (Real.log (|1 - (7 / 25 : ℝ) - (27 / 100) * x| * (6 / 5))))]
    have hmax1 :
        max (Real.log |(7 / 25 : ℝ) + (27 / 100) * 1|)
          (Real.log (|1 - (7 / 25 : ℝ) - (27 / 100) * 1| * (6 / 5))) =
        Real.log (11 / 20) := by
      have ha : |(7 / 25 : ℝ) + (27 / 100) * 1| = 11 / 20 := by norm_num
      have hb : |1 - (7 / 25 : ℝ) - (27 / 100) * 1| * (6 / 5) = 27 / 50 := by norm_num
      rw [ha, hb, max_eq_left]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have hmax2 :
        max (Real.log |(7 / 25 : ℝ) + (27 / 100) * (-1)|)
          (Real.log (|1 - (7 / 25 : ℝ) - (27 / 100) * (-1)| * (6 / 5))) =
        Real.log (297 / 250) := by
      have ha : |(7 / 25 : ℝ) + (27 / 100) * (-1)| = 1 / 100 := by norm_num
      have hb : |1 - (7 / 25 : ℝ) - (27 / 100) * (-1)| * (6 / 5) = 297 / 250 := by norm_num
      rw [ha, hb, max_eq_right]
      exact Real.log_le_log (by norm_num) (by norm_num)
    rw [hmax1, hmax2, ← Real.log_mul (by norm_num) (by norm_num)]
    have htarget :
        Real.log ((11 / 20 : ℝ) * (297 / 250)) < Real.log ((6 / 5 : ℝ) ^ (-(2 : ℤ))) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_zpow] at htarget
    norm_num at htarget ⊢
    linarith

/-- `x = 2` is a positive equilibrium of the Maynard Smith map. -/
theorem maynardSmithMap_two : maynardSmithMap 2 = 2 := by
  rw [maynardSmithMap]
  norm_num

/-- `x = 4` is a positive equilibrium of the Maynard Smith map. -/
theorem maynardSmithMap_four : maynardSmithMap 4 = 4 := by
  rw [maynardSmithMap]
  norm_num

/-- The derivative of the Maynard Smith map at `x = 2` equals `7 / 3`. -/
theorem hasDerivAt_maynardSmithMap_two : HasDerivAt maynardSmithMap (7 / 3) 2 := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 2 := by
    simpa using (hasDerivAt_id (2 : ℝ)).const_mul 3
  have hden : HasDerivAt (fun x : ℝ ↦ 2 + (x - 3) ^ 2) (-2) 2 := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - 3) 1 2 := by
      simpa using (hasDerivAt_id (2 : ℝ)).sub_const (3 : ℝ)
    have hsq : HasDerivAt (fun x : ℝ ↦ (x - 3) ^ 2) (2 * (2 - 3) ^ 1 * 1) 2 :=
      hsub.pow 2
    have hadd := hsq.const_add (2 : ℝ)
    convert hadd using 1
    norm_num
  have hdiv := hnum.div hden (by norm_num)
  have hfun : ((fun x : ℝ ↦ 3 * x) / fun x : ℝ ↦ 2 + (x - 3) ^ 2) = maynardSmithMap := by
    ext x
    exact (maynardSmithMap_def x).symm
  rw [hfun] at hdiv
  convert hdiv using 1
  norm_num

/-- For the Maynard Smith equilibrium slope `A = 7 / 3` with `α = 4 / 5` and `l = 6 / 5`, the
squared noise intensity lies strictly inside the single-step Bernoulli PBC stabilization
interval. -/
theorem maynardSmith_bernoulli_stab_param :
    let A : ℝ := 7 / 3
    let α : ℝ := 4 / 5
    let l : ℝ := 6 / 5
    pbcBernoulliLower A α 1 < l ^ 2 ∧ l ^ 2 < pbcBernoulliUpper A α 1 := by
  dsimp only
  rw [pbcBernoulliLower, pbcBernoulliUpper]
  norm_num

/-- `x = 0` is a fixed point of the logistic map. -/
@[simp]
theorem logisticMap_zero (r : ℝ) : logisticMap r 0 = 0 := by
  simp [logisticMap]

/-- For `r ≠ 0`, `x = (r - 1) / r` is a fixed point of the logistic map. -/
theorem logisticMap_fixed {r : ℝ} (hr : r ≠ 0) :
    logisticMap r ((r - 1) / r) = (r - 1) / r := by
  rw [logisticMap]
  field_simp [hr]
  ring

/-- For `3 < r`, the logistic map possesses a genuine 2-cycle `{K₁, K₂}` with
`K₁ = (r + 1 - √((r - 3)(r + 1))) / (2r)` and `K₂ = (r + 1 + √((r - 3)(r + 1))) / (2r)`. -/
theorem logisticMap_twoCycle {r : ℝ} (hr : 3 < r) :
    let s : ℝ := Real.sqrt ((r - 3) * (r + 1))
    let K₁ : ℝ := (r + 1 - s) / (2 * r)
    let K₂ : ℝ := (r + 1 + s) / (2 * r)
    logisticMap r K₁ = K₂ ∧ logisticMap r K₂ = K₁ ∧ K₁ ≠ K₂ := by
  dsimp only
  have hr0 : r ≠ 0 := by linarith
  have hdisc_pos : 0 < (r - 3) * (r + 1) := by nlinarith
  have hs_pos : 0 < Real.sqrt ((r - 3) * (r + 1)) := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : (Real.sqrt ((r - 3) * (r + 1))) ^ 2 = (r - 3) * (r + 1) :=
    Real.sq_sqrt (le_of_lt hdisc_pos)
  refine ⟨?_, ?_, ?_⟩
  · rw [logisticMap]
    field_simp [hr0]
    have hcomm : (r + 1) * (r - 3) = (r - 3) * (r + 1) := mul_comm _ _
    rw [hcomm]
    nlinarith [hs_sq]
  · rw [logisticMap]
    field_simp [hr0]
    have hcomm : (r + 1) * (r - 3) = (r - 3) * (r + 1) := mul_comm _ _
    rw [hcomm]
    nlinarith [hs_sq]
  · intro heq
    have hmul : (r + 1 - Real.sqrt ((r - 3) * (r + 1))) =
        (r + 1 + Real.sqrt ((r - 3) * (r + 1))) := by
      have h2r : 2 * r ≠ 0 := by linarith
      exact (div_left_inj₀ h2r).mp heq
    linarith

end Papers.«arxiv_2012_11086»
