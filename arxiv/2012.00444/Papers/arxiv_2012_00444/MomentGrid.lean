module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlene K. H. Kim, Adityanand Guntuboyina,
   "Minimax bounds for estimating multivariate Gaussian location mixtures", arXiv:2012.00444,
   https://arxiv.org/abs/2012.00444. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00444.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Pareto-Like Lattice Mixing Measure for the Moment Lower Bound

Construction and moment/normalization analysis of the discrete lattice mixing measure `G` on
`EuclideanSpace ℝ (Fin d)` used in the Assouad minimax lower bound over the $p$-th moment
mixing-measure class $\mathcal{G}_2(p, K)$ (`arXiv:2012.00444v1`, Section 3.4).

## Main declarations

- **Lattice parameters, points, weights, and measure**:
  `Papers.«arxiv-2012.00444».momentGridC`,
  `Papers.«arxiv-2012.00444».momentGridM`,
  `Papers.«arxiv-2012.00444».momentGridK0`,
  `Papers.«arxiv-2012.00444».momentGridCoord`,
  `Papers.«arxiv-2012.00444».momentGridPt`,
  `Papers.«arxiv-2012.00444».momentGridWeight`,
  `Papers.«arxiv-2012.00444».momentGridNormConst`, and
  `Papers.«arxiv-2012.00444».momentGridMeasure`.
- **Normalizing constant and $p$-th moment bounds (`\eqref{claim3}`)**:
  `Papers.«arxiv-2012.00444».momentGrid_inner_sum_le`,
  `Papers.«arxiv-2012.00444».half_lt_momentGridNormConst`,
  `Papers.«arxiv-2012.00444».momentGridNormConst_lt_one`, and
  `Papers.«arxiv-2012.00444».momentGridMeasure_mem_momentMixingMeasures`.
- **Sample-size threshold and atom lower bound**:
  `Papers.«arxiv-2012.00444».exists_threshold_momentGrid` and
  `Papers.«arxiv-2012.00444».momentGridMeasure_atom_lb`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`, Section 3.4,
lines 1099–1155 and 1250–1323):
- Grid definitions (`S`, `M`, `C_{d,p}`, `k_0`, `a_i`, `G`, `C_{n,d,p}`, `\eqref{Gdef}`,
  `\eqref{cdp}`): `momentGridC`, `momentGridM`, `momentGridK0`, `momentGridCoord`,
  `momentGridPt`, `momentGridWeight`, `momentGridNormConst`, `momentGridMeasure`.
- Inductive tail bound (`\eqref{Ad}`, `\eqref{trivialeq}`) and `1/2 < C_{n,d,p} < 1`:
  `momentGrid_inner_sum_le`, `half_lt_momentGridNormConst`, `momentGridNormConst_lt_one`.
- Uniform $p$-th moment bound `G ∈ \mathcal{G}_2(p, K)` (`\eqref{claim3}`, `\eqref{eq2}`–
  `\eqref{eq4}`): `momentGridMeasure_mem_momentMixingMeasures`.
- Threshold existence and atom probability lower bound `G{a_i} > (2n)^{-1}`:
  `exists_threshold_momentGrid`, `momentGridMeasure_atom_lb`.

## Formalization notes

See `README.md#formalization-notes` for two repairs to the proof of `\eqref{claim3}` in
Section 3.4:
1. For `0 < p < 1`, reducing to `p ≥ 1` via `∫ ‖u‖^p dG ≤ ∫ ‖u‖ dG` (`main.tex:1274`) does not
   work because `G` depends on `p` (with exponent `-(p+d)`) and `∫ ‖u‖ dG` diverges as `n → ∞`
   when `0 < p < 1`; we bound `‖u‖^p ≤ max(d^(p-1), 1) ∑ u_i^p` directly for all `p > 0`.
2. In the harmonic-logarithmic sum bound (`main.tex:1292`), `∫_1^{k_0} (x M log x)^{-1} dx`
   diverges at `x = 1`; we peel off the initial indices `0 ≤ l ≤ 3` (`1 ≤ ℓ ≤ 4`) and integrate on
   `[3, k_0 - 1]`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2012_00444

/-! ### 1. Grid Constants, Coordinates, Points, Weights, and Mixing Measure -/

section GridDefinitions

/-- Dimension- and moment-dependent scale constant
`C_{d,p} = √(8 * (2 * d / (p + d) + 1))`. -/
noncomputable def momentGridC (d : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (8 * (2 * (d : ℝ) / (p + d) + 1))

/-- Definitional unfolding of `momentGridC`. -/
lemma momentGridC_def (d : ℕ) (p : ℝ) :
    momentGridC d p = Real.sqrt (8 * (2 * (d : ℝ) / (p + d) + 1)) := by rfl

/-- When `0 < p`, `momentGridC d p` is at least `2`. -/
lemma two_le_momentGridC (d : ℕ) {p : ℝ} (hp : 0 < p) : 2 ≤ momentGridC d p := by
  rw [momentGridC_def]
  have hdiv : 0 ≤ 2 * (d : ℝ) / (p + d) := by positivity
  calc (2 : ℝ) = Real.sqrt (2 ^ (2 : ℕ)) := (Real.sqrt_sq zero_le_two).symm
    _ ≤ Real.sqrt (8 * (2 * (d : ℝ) / (p + d) + 1)) := Real.sqrt_le_sqrt (by norm_num; linarith)

/-- When `0 < p`, `momentGridC d p` is strictly positive. -/
lemma momentGridC_pos (d : ℕ) {p : ℝ} (hp : 0 < p) : 0 < momentGridC d p :=
  lt_of_lt_of_le (by norm_num) (two_le_momentGridC d hp)

/-- When `0 < p`, `momentGridC d p ≤ √24`. -/
lemma momentGridC_le_sqrt_24 (d : ℕ) {p : ℝ} (hp : 0 < p) :
    momentGridC d p ≤ Real.sqrt 24 := by
  rw [momentGridC_def]
  refine Real.sqrt_le_sqrt ?_
  have hdiv : (d : ℝ) / (p + d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hmul : 2 * (d : ℝ) / (p + d) ≤ 2 := by
    calc 2 * (d : ℝ) / (p + d) = 2 * ((d : ℝ) / (p + d)) := by ring
      _ ≤ 2 * 1 := by linarith
      _ = 2 := by ring
  linarith

/-- Grid spacing parameter `M = C_{d,p} * √(log n)`. -/
noncomputable def momentGridM (d n : ℕ) (p : ℝ) : ℝ :=
  momentGridC d p * Real.sqrt (Real.log n)

/-- Definitional unfolding of `momentGridM`. -/
lemma momentGridM_def (d n : ℕ) (p : ℝ) :
    momentGridM d n p = momentGridC d p * Real.sqrt (Real.log n) := by rfl

/-- `momentGridM d n p` is always nonnegative. -/
lemma momentGridM_nonneg (d n : ℕ) (p : ℝ) : 0 ≤ momentGridM d n p :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- When `0 < p` and `2 ≤ n`, `momentGridM d n p` is strictly positive. -/
lemma momentGridM_pos (d : ℕ) {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    0 < momentGridM d n p := by
  rw [momentGridM_def]
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact mul_pos (momentGridC_pos d hp) (Real.sqrt_pos.mpr hlog)

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 ≤ (n : ℝ) :=
    (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hn3
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp

/-- When `0 < p` and `3 ≤ n`, `2 ≤ momentGridM d n p`. -/
lemma two_le_momentGridM (d : ℕ) {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 0 < p) :
    2 ≤ momentGridM d n p := by
  rw [momentGridM_def]
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
    simpa using Real.sqrt_le_sqrt (one_le_log_of_three_le hn)
  calc (2 : ℝ) = 2 * 1 := by ring
    _ ≤ momentGridC d p * Real.sqrt (Real.log (n : ℝ)) :=
        mul_le_mul (two_le_momentGridC d hp) hsqrt1 zero_le_one
          (le_trans zero_le_two (two_le_momentGridC d hp))

/-- Per-coordinate grid size `k_0 = ⌊40^(-1/2) * n^(1/(p+d)) * (log n)^(-3/2)⌋`. -/
noncomputable def momentGridK0 (d n : ℕ) (p : ℝ) : ℕ :=
  Nat.floor (Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + d)) * (Real.log n) ^ (-(3 / 2 : ℝ)))

/-- Definitional unfolding of `momentGridK0`. -/
lemma momentGridK0_def (d n : ℕ) (p : ℝ) :
    momentGridK0 d n p =
      Nat.floor (Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + d)) * (Real.log n) ^ (-(3 / 2 : ℝ))) := by
  rfl

/-- Real upper bound `(k_0 : ℝ) ≤ 40^(-1/2) * n^(1/(p+d)) * (log n)^(-3/2)`. -/
lemma momentGridK0_le (d n : ℕ) (p : ℝ) :
    (momentGridK0 d n p : ℝ) ≤
      Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + d)) * (Real.log n) ^ (-(3 / 2 : ℝ)) := by
  rw [momentGridK0_def]
  refine Nat.floor_le ?_
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  positivity

/-- The `l`-th grid coordinate `1 + l * M * log((l + 1) * exp 1)` (0-indexed so `l = 0` gives
`1`, matching `1 + (ℓ - 1) * M * log(ℓ * e)` for `1 ≤ ℓ ≤ k_0`). -/
noncomputable def momentGridCoord (d n : ℕ) (p : ℝ) (l : ℕ) : ℝ :=
  1 + (l : ℝ) * momentGridM d n p * Real.log (((l : ℝ) + 1) * Real.exp 1)

/-- Definitional unfolding of `momentGridCoord`. -/
lemma momentGridCoord_def (d n : ℕ) (p : ℝ) (l : ℕ) :
    momentGridCoord d n p l =
      1 + (l : ℝ) * momentGridM d n p * Real.log (((l : ℝ) + 1) * Real.exp 1) := by rfl

/-- At `l = 0`, `momentGridCoord d n p 0 = 1`. -/
@[simp, grind =]
lemma momentGridCoord_zero (d n : ℕ) (p : ℝ) : momentGridCoord d n p 0 = 1 := by
  simp [momentGridCoord_def]

private lemma one_le_log_succ_mul_exp (l : ℕ) :
    1 ≤ Real.log (((l : ℝ) + 1) * Real.exp 1) := by
  have h1 : Real.exp 1 ≤ ((l : ℝ) + 1) * Real.exp 1 := by
    have hl : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
    nlinarith [Real.exp_pos 1]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (((l : ℝ) + 1) * Real.exp 1) := Real.log_le_log (Real.exp_pos 1) h1

/-- Linear lower bound `1 + l * M ≤ momentGridCoord d n p l`. -/
lemma one_add_mul_le_momentGridCoord (d n : ℕ) (p : ℝ) (l : ℕ) :
    1 + (l : ℝ) * momentGridM d n p ≤ momentGridCoord d n p l := by
  rw [momentGridCoord_def]
  have hM : 0 ≤ (l : ℝ) * momentGridM d n p :=
    mul_nonneg (Nat.cast_nonneg l) (momentGridM_nonneg d n p)
  linarith [mul_le_mul_of_nonneg_left (one_le_log_succ_mul_exp l) hM]

/-- Every grid coordinate is at least `1`. -/
lemma one_le_momentGridCoord (d n : ℕ) (p : ℝ) (l : ℕ) :
    1 ≤ momentGridCoord d n p l := by
  have hM : 0 ≤ (l : ℝ) * momentGridM d n p :=
    mul_nonneg (Nat.cast_nonneg l) (momentGridM_nonneg d n p)
  linarith [one_add_mul_le_momentGridCoord d n p l]

/-- When `0 < momentGridM d n p`, `l ↦ momentGridCoord d n p l` is strictly increasing. -/
lemma momentGridCoord_strictMono {d n : ℕ} {p : ℝ} (hM : 0 < momentGridM d n p) :
    StrictMono (momentGridCoord d n p) := by
  intro a b hab
  rw [momentGridCoord_def, momentGridCoord_def]
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hlog_a : 0 < Real.log (((a : ℝ) + 1) * Real.exp 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_succ_mul_exp a)
  have hlog_le : Real.log (((a : ℝ) + 1) * Real.exp 1) ≤
      Real.log (((b : ℝ) + 1) * Real.exp 1) := by
    refine Real.log_le_log (by positivity) ?_
    nlinarith [Real.exp_pos 1]
  have hmul : (a : ℝ) * Real.log (((a : ℝ) + 1) * Real.exp 1) <
      (b : ℝ) * Real.log (((b : ℝ) + 1) * Real.exp 1) := by
    calc (a : ℝ) * Real.log (((a : ℝ) + 1) * Real.exp 1)
        ≤ (a : ℝ) * Real.log (((b : ℝ) + 1) * Real.exp 1) :=
          mul_le_mul_of_nonneg_left hlog_le ha0
      _ < (b : ℝ) * Real.log (((b : ℝ) + 1) * Real.exp 1) :=
          mul_lt_mul_of_pos_right hab' (lt_of_lt_of_le hlog_a hlog_le)
  have hmulM := mul_lt_mul_of_pos_left hmul hM
  linarith

/-- The lattice point in `S^d ⊆ EuclideanSpace ℝ (Fin d)` indexed by
`ℓ : Fin d → Fin (momentGridK0 d n p)`. -/
noncomputable def momentGridPt (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ momentGridCoord d n p (ℓ i)

/-- Definitional unfolding of `momentGridPt`. -/
lemma momentGridPt_def (d n : ℕ) (p : ℝ) (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    momentGridPt d n p ℓ = WithLp.toLp 2 fun i : Fin d ↦ momentGridCoord d n p (ℓ i) := by rfl

/-- Coordinate evaluation of `momentGridPt`. -/
@[simp, grind =]
lemma momentGridPt_apply (d n : ℕ) (p : ℝ) (ℓ : Fin d → Fin (momentGridK0 d n p)) (i : Fin d) :
    momentGridPt d n p ℓ i = momentGridCoord d n p (ℓ i) := by rfl

/-- Every coordinate of `momentGridPt d n p ℓ` is at least `1`. -/
lemma one_le_momentGridPt (d n : ℕ) (p : ℝ) (ℓ : Fin d → Fin (momentGridK0 d n p)) (i : Fin d) :
    1 ≤ momentGridPt d n p ℓ i :=
  one_le_momentGridCoord d n p (ℓ i)

/-- When `0 < momentGridM d n p`, `momentGridPt d n p` is injective. -/
lemma momentGridPt_injective {d n : ℕ} {p : ℝ} (hM : 0 < momentGridM d n p) :
    Function.Injective (momentGridPt d n p) := by
  intro ℓ₁ ℓ₂ heq
  ext i
  have hi : momentGridCoord d n p (ℓ₁ i) = momentGridCoord d n p (ℓ₂ i) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) heq
  exact (momentGridCoord_strictMono hM).injective hi

private lemma momentGridM_le_coord_sub {d n : ℕ} {p : ℝ} (hM : 0 < momentGridM d n p)
    {a b : ℕ} (hab : a < b) :
    momentGridM d n p ≤ momentGridCoord d n p b - momentGridCoord d n p a := by
  rw [momentGridCoord_def, momentGridCoord_def]
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have hlog_b : 1 ≤ Real.log (((b : ℝ) + 1) * Real.exp 1) := one_le_log_succ_mul_exp b
  have hlog_le : Real.log (((a : ℝ) + 1) * Real.exp 1) ≤
      Real.log (((b : ℝ) + 1) * Real.exp 1) := by
    refine Real.log_le_log (by positivity) ?_
    nlinarith [Real.exp_pos 1]
  have h1 := mul_le_mul_of_nonneg_left hlog_le ha0
  have h2 := mul_le_mul_of_nonneg_right hab1 (le_trans zero_le_one hlog_b)
  have h3 : (1 : ℝ) ≤ (b : ℝ) * Real.log (((b : ℝ) + 1) * Real.exp 1) -
      (a : ℝ) * Real.log (((a : ℝ) + 1) * Real.exp 1) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hM.le
  linarith

/-- Distinct lattice points in `S^d` are separated in Euclidean distance by at least `M`. -/
lemma momentGridM_le_norm_sub_momentGridPt {d n : ℕ} {p : ℝ} (hM : 0 < momentGridM d n p)
    {ℓ₁ ℓ₂ : Fin d → Fin (momentGridK0 d n p)} (hne : ℓ₁ ≠ ℓ₂) :
    momentGridM d n p ≤ ‖momentGridPt d n p ℓ₁ - momentGridPt d n p ℓ₂‖ := by
  have hex : ∃ i : Fin d, ℓ₁ i ≠ ℓ₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hcoord : momentGridM d n p ≤ |momentGridPt d n p ℓ₁ i - momentGridPt d n p ℓ₂ i| := by
    simp only [momentGridPt_apply]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have hsub := momentGridM_le_coord_sub hM hlt
      rw [abs_sub_comm, abs_of_nonneg (le_trans hM.le hsub)]
      exact hsub
    · have hsub := momentGridM_le_coord_sub hM hgt
      rw [abs_of_nonneg (le_trans hM.le hsub)]
      exact hsub
  calc momentGridM d n p
      ≤ |momentGridPt d n p ℓ₁ i - momentGridPt d n p ℓ₂ i| := hcoord
    _ = ‖(momentGridPt d n p ℓ₁ - momentGridPt d n p ℓ₂) i‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖momentGridPt d n p ℓ₁ - momentGridPt d n p ℓ₂‖ :=
        PiLp.norm_apply_le (momentGridPt d n p ℓ₁ - momentGridPt d n p ℓ₂) i

/-- Unnormalized Pareto-like lattice weight
`(1 + ∑ i, (u_i - 1)) ^ (-(p + d))` (`\eqref{Gdef}`). -/
noncomputable def momentGridWeight (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) : ℝ :=
  (1 + ∑ i : Fin d, (momentGridPt d n p ℓ i - 1)) ^ (-(p + d))

/-- Definitional unfolding of `momentGridWeight`. -/
lemma momentGridWeight_def (d n : ℕ) (p : ℝ) (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    momentGridWeight d n p ℓ =
      (1 + ∑ i : Fin d, (momentGridPt d n p ℓ i - 1)) ^ (-(p + d)) := by rfl

private lemma one_le_momentGridBase (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    1 ≤ 1 + ∑ i : Fin d, (momentGridPt d n p ℓ i - 1) := by
  have hsum : 0 ≤ ∑ i : Fin d, (momentGridPt d n p ℓ i - 1) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (one_le_momentGridPt d n p ℓ i)
  linarith

/-- Every lattice weight `momentGridWeight d n p ℓ` is strictly positive. -/
lemma momentGridWeight_pos (d n : ℕ) (p : ℝ) (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    0 < momentGridWeight d n p ℓ := by
  rw [momentGridWeight_def]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_momentGridBase d n p ℓ)) _

/-- When `0 ≤ p + d`, every lattice weight satisfies `momentGridWeight d n p ℓ ≤ 1`. -/
lemma momentGridWeight_le_one (d n : ℕ) {p : ℝ} (hpd : 0 ≤ p + d)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    momentGridWeight d n p ℓ ≤ 1 := by
  rw [momentGridWeight_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_momentGridBase d n p ℓ) (neg_nonpos.mpr hpd)

/-- At the origin index `fun _ ↦ ⟨0, hk0⟩`, `momentGridWeight` equals `1`. -/
lemma momentGridWeight_zero (d n : ℕ) (p : ℝ) (hk0 : 0 < momentGridK0 d n p) :
    momentGridWeight d n p (fun _ : Fin d ↦ (⟨0, hk0⟩ : Fin (momentGridK0 d n p))) = 1 := by
  simp [momentGridWeight_def]

/-- Normalizing constant `C_{n,d,p} = (∑ ℓ, momentGridWeight d n p ℓ)⁻¹` (`\eqref{cdp}`). -/
noncomputable def momentGridNormConst (d n : ℕ) (p : ℝ) : ℝ :=
  (∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentGridWeight d n p ℓ)⁻¹

/-- Definitional unfolding of `momentGridNormConst`. -/
lemma momentGridNormConst_def (d n : ℕ) (p : ℝ) :
    momentGridNormConst d n p =
      (∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentGridWeight d n p ℓ)⁻¹ := by rfl

private lemma one_le_sum_momentGridWeight (d n : ℕ) (p : ℝ) (hk0 : 1 ≤ momentGridK0 d n p) :
    1 ≤ ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentGridWeight d n p ℓ := by
  have hk0' : 0 < momentGridK0 d n p := hk0
  let ℓ₀ : Fin d → Fin (momentGridK0 d n p) := fun _ ↦ ⟨0, hk0'⟩
  calc (1 : ℝ) = momentGridWeight d n p ℓ₀ := (momentGridWeight_zero d n p hk0').symm
    _ ≤ ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentGridWeight d n p ℓ :=
        Finset.single_le_sum (fun ℓ _ ↦ (momentGridWeight_pos d n p ℓ).le) (Finset.mem_univ ℓ₀)

/-- When `1 ≤ momentGridK0 d n p`, `momentGridNormConst d n p` is strictly positive. -/
lemma momentGridNormConst_pos (d n : ℕ) (p : ℝ) (hk0 : 1 ≤ momentGridK0 d n p) :
    0 < momentGridNormConst d n p := by
  rw [momentGridNormConst_def]
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_sum_momentGridWeight d n p hk0))

/-- When `1 ≤ d` and `2 ≤ momentGridK0 d n p`, `momentGridNormConst d n p < 1` (`\eqref{cdp}`). -/
theorem momentGridNormConst_lt_one {d n : ℕ} (hd : 1 ≤ d) (p : ℝ)
    (hk0 : 2 ≤ momentGridK0 d n p) :
    momentGridNormConst d n p < 1 := by
  rw [momentGridNormConst_def]
  have hk0' : 0 < momentGridK0 d n p := by omega
  let ℓ₀ : Fin d → Fin (momentGridK0 d n p) := fun _ ↦ ⟨0, hk0'⟩
  let ℓ₁ : Fin d → Fin (momentGridK0 d n p) := fun _ ↦ ⟨1, by omega⟩
  have hne : ℓ₀ ≠ ℓ₁ := by
    intro heq
    have h0 := congrArg (fun f : Fin d → Fin (momentGridK0 d n p) ↦ (f ⟨0, hd⟩).val) heq
    simp [ℓ₀, ℓ₁] at h0
  have hsum_gt : 1 < ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentGridWeight d n p ℓ := by
    calc (1 : ℝ) < momentGridWeight d n p ℓ₀ + momentGridWeight d n p ℓ₁ := by
          rw [momentGridWeight_zero d n p hk0']
          linarith [momentGridWeight_pos d n p ℓ₁]
      _ = ∑ ℓ ∈ ({ℓ₀, ℓ₁} : Finset _), momentGridWeight d n p ℓ := (Finset.sum_pair hne).symm
      _ ≤ ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentGridWeight d n p ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ℓ _ _ ↦
            (momentGridWeight_pos d n p ℓ).le
  exact inv_lt_one_of_one_lt₀ hsum_gt

/-- The discrete Pareto-like lattice probability measure `G` on `EuclideanSpace ℝ (Fin d)`
supported on `S^d` (`\eqref{Gdef}`). -/
noncomputable def momentGridMeasure (d n : ℕ) (p : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
    ENNReal.ofReal (momentGridNormConst d n p * momentGridWeight d n p ℓ) •
      Measure.dirac (momentGridPt d n p ℓ)

/-- Definitional unfolding of `momentGridMeasure`. -/
lemma momentGridMeasure_def (d n : ℕ) (p : ℝ) :
    momentGridMeasure d n p =
      ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        ENNReal.ofReal (momentGridNormConst d n p * momentGridWeight d n p ℓ) •
          Measure.dirac (momentGridPt d n p ℓ) := by rfl

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ ℓ ∈ s, μ ℓ) A = ∑ ℓ ∈ s, μ ℓ A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_measure_of {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ} (h : ∀ ℓ ∈ s, Integrable f (μ ℓ)) :
    Integrable f (∑ ℓ ∈ s, μ ℓ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact integrable_add_measure.mpr ⟨h a (Finset.mem_insert_self a s),
        ih fun ℓ hℓ ↦ h ℓ (Finset.mem_insert_of_mem hℓ)⟩

private lemma integral_finset_sum_measure_of {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ} (h : ∀ ℓ ∈ s, Integrable f (μ ℓ)) :
    ∫ x, f x ∂(∑ ℓ ∈ s, μ ℓ) = ∑ ℓ ∈ s, ∫ x, f x ∂(μ ℓ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha,
        integral_add_measure (h a (Finset.mem_insert_self a s))
          (integrable_finset_sum_measure_of s μ fun ℓ hℓ ↦ h ℓ (Finset.mem_insert_of_mem hℓ)),
        Finset.sum_insert ha, ih fun ℓ hℓ ↦ h ℓ (Finset.mem_insert_of_mem hℓ)]

/-- Whenever `1 ≤ momentGridK0 d n p`, `momentGridMeasure d n p` is a probability measure. -/
theorem momentGridMeasure_isProbabilityMeasure (d n : ℕ) (p : ℝ)
    (hk0 : 1 ≤ momentGridK0 d n p) :
    IsProbabilityMeasure (momentGridMeasure d n p) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [momentGridMeasure_def, finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  have hnonneg : ∀ ℓ ∈ (Finset.univ : Finset (Fin d → Fin (momentGridK0 d n p))),
      0 ≤ momentGridNormConst d n p * momentGridWeight d n p ℓ := fun ℓ _ ↦
    mul_nonneg (momentGridNormConst_pos d n p hk0).le (momentGridWeight_pos d n p ℓ).le
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ← Finset.mul_sum, momentGridNormConst_def]
  have hsum_ne : (∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentGridWeight d n p ℓ) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_sum_momentGridWeight d n p hk0)).ne'
  rw [inv_mul_cancel₀ hsum_ne, ENNReal.ofReal_one]

/-- When `0 < momentGridM d n p`, the mass assigned by `momentGridMeasure d n p` to the
singleton `{momentGridPt d n p ℓ}` equals `ENNReal.ofReal (C_{n,d,p} * weight ℓ)`. -/
lemma momentGridMeasure_apply_singleton {d n : ℕ} {p : ℝ} (hM : 0 < momentGridM d n p)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    momentGridMeasure d n p {momentGridPt d n p ℓ} =
      ENNReal.ofReal (momentGridNormConst d n p * momentGridWeight d n p ℓ) := by
  rw [momentGridMeasure_def, finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
  rw [Finset.sum_eq_single ℓ]
  · simp
  · intro ℓ' _ hne
    have hnot : momentGridPt d n p ℓ' ∉ ({momentGridPt d n p ℓ} : Set _) := by
      simp only [Set.mem_singleton_iff]
      exact fun h ↦ hne ((momentGridPt_injective hM) h)
    simp [Set.indicator_of_notMem hnot]
  · intro hnot
    exact absurd (Finset.mem_univ ℓ) hnot

/-- Integration against `momentGridMeasure d n p` reduces to a finite weighted sum over
`Fin d → Fin (momentGridK0 d n p)`. -/
theorem integral_momentGridMeasure (d n : ℕ) (p : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin d), f u ∂(momentGridMeasure d n p) =
      ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        (momentGridNormConst d n p * momentGridWeight d n p ℓ) * f (momentGridPt d n p ℓ) := by
  have hint : ∀ ℓ ∈ (Finset.univ : Finset (Fin d → Fin (momentGridK0 d n p))),
      Integrable f
        (ENNReal.ofReal (momentGridNormConst d n p * momentGridWeight d n p ℓ) •
          Measure.dirac (momentGridPt d n p ℓ)) := fun ℓ _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [momentGridMeasure_def, integral_finset_sum_measure_of _ _ hint]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal]
  exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun ℓ' _ ↦
    (momentGridWeight_pos d n p ℓ').le)) (momentGridWeight_pos d n p ℓ).le

end GridDefinitions

/-! ### 2. Inductive Tail-Weight Estimate and Normalizing Constant Lower Bound -/

section NormConstLowerBound

private noncomputable def innerWeightSum (d n : ℕ) (p : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, q, a => a ^ (-q)
  | m + 1, q, a =>
      ∑ l : Fin (momentGridK0 d n p),
        innerWeightSum d n p m (q + 1) (a + (momentGridCoord d n p l - 1))

private lemma innerWeightSum_eq_sum (d n : ℕ) (p : ℝ) :
    ∀ (m : ℕ) (q a : ℝ),
      innerWeightSum d n p m q a =
        ∑ ℓ : Fin m → Fin (momentGridK0 d n p),
          (a + ∑ j : Fin m, (momentGridCoord d n p (ℓ j) - 1)) ^ (-(q + (m : ℝ)))
  | 0, q, a => by simp [innerWeightSum]
  | m + 1, q, a => by
      rw [innerWeightSum]
      have hsplit := (Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin (momentGridK0 d n p)).sum_comp
        (fun ℓ : Fin (m + 1) → Fin (momentGridK0 d n p) ↦
          (a + ∑ j : Fin (m + 1), (momentGridCoord d n p (ℓ j) - 1)) ^
            (-(q + ((m + 1 : ℕ) : ℝ))))
      rw [← hsplit, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [innerWeightSum_eq_sum d n p m (q + 1) (a + (momentGridCoord d n p l - 1))]
      refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
      simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Nat.cast_add, Nat.cast_one]
      congr 1 <;> ring

private lemma oneD_rpow_sum_le {d n : ℕ} {p q b : ℝ}
    (hk0 : 1 ≤ momentGridK0 d n p) (hM : 0 < momentGridM d n p)
    (hq : 0 < q) (hb : 1 ≤ b) :
    ∑ l : Fin (momentGridK0 d n p), (b + (momentGridCoord d n p l - 1)) ^ (-(q + 1)) ≤
      b ^ (-q) * (1 + (momentGridM d n p * q)⁻¹) := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  obtain ⟨m, hm⟩ : ∃ m : ℕ, momentGridK0 d n p = m + 1 := ⟨momentGridK0 d n p - 1, by omega⟩
  rw [hm]
  have hstep1 : ∑ l : Fin (m + 1), (b + (momentGridCoord d n p l - 1)) ^ (-(q + 1)) ≤
      ∑ l : Fin (m + 1), (b + (l : ℝ) * momentGridM d n p) ^ (-(q + 1)) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hbase_le : b + (l : ℝ) * momentGridM d n p ≤ b + (momentGridCoord d n p l - 1) := by
      linarith [one_add_mul_le_momentGridCoord d n p l]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by linarith)
  have hstep2 : ∑ l : Fin (m + 1), (b + (l : ℝ) * momentGridM d n p) ^ (-(q + 1)) =
      b ^ (-(q + 1)) + ∑ l : Fin m, (b + ((l : ℝ) + 1) * momentGridM d n p) ^ (-(q + 1)) := by
    rw [Fin.sum_univ_succ]
    simp
  have hcont_fn : ∀ (u v : ℝ), 0 ≤ u → u ≤ v →
      ContinuousOn (fun x : ℝ ↦ (b + x * momentGridM d n p) ^ (-(q + 1))) (Set.uIcc u v) := by
    intro u v hu huv
    refine ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl ?_
    rw [Set.uIcc_of_le huv] at hx
    have : 0 < b + x * momentGridM d n p := by linarith [mul_nonneg (le_trans hu hx.1) hM.le]
    exact this.ne'
  have hpiece : ∀ l : Fin m,
      (b + ((l : ℝ) + 1) * momentGridM d n p) ^ (-(q + 1)) ≤
        ∫ x in (l : ℝ)..((l : ℝ) + 1), (b + x * momentGridM d n p) ^ (-(q + 1)) := by
    intro l
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      continuousOn_const.intervalIntegrable
      (hcont_fn (l : ℝ) ((l : ℝ) + 1) hl0 (by linarith)).intervalIntegrable
      fun x hx ↦ by
        have hx0 : 0 ≤ x := le_trans hl0 hx.1
        have hx_pos : 0 < b + x * momentGridM d n p := by positivity
        have hx_le : b + x * momentGridM d n p ≤ b + ((l : ℝ) + 1) * momentGridM d n p := by
          nlinarith [hx.2]
        exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le (by linarith)
    simpa using hint_le
  have hsum_int : ∑ l : Fin m,
      ∫ x in (l : ℝ)..((l : ℝ) + 1), (b + x * momentGridM d n p) ^ (-(q + 1)) =
      ∫ x in (0 : ℝ)..(m : ℝ), (b + x * momentGridM d n p) ^ (-(q + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ∫ x in (k : ℝ)..((k : ℝ) + 1), (b + x * momentGridM d n p) ^ (-(q + 1)))]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := m)
      (f := fun x : ℝ ↦ (b + x * momentGridM d n p) ^ (-(q + 1)))
      (a := fun k : ℕ ↦ (k : ℝ))
      (fun k _ ↦ by
        push_cast
        exact (hcont_fn (k : ℝ) ((k : ℝ) + 1) (Nat.cast_nonneg k) (by linarith)).intervalIntegrable)
    simpa using hadj
  have hftc : ∫ x in (0 : ℝ)..(m : ℝ), (b + x * momentGridM d n p) ^ (-(q + 1)) =
      (momentGridM d n p * q)⁻¹ * (b ^ (-q) - (b + (m : ℝ) * momentGridM d n p) ^ (-q)) := by
    let F : ℝ → ℝ := fun x ↦ -((momentGridM d n p * q)⁻¹ * (b + x * momentGridM d n p) ^ (-q))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (m : ℝ),
        HasDerivAt F ((b + x * momentGridM d n p) ^ (-(q + 1))) x := by
      intro x hx
      rw [Set.uIcc_of_le (Nat.cast_nonneg m)] at hx
      have hbx : 0 < b + x * momentGridM d n p := by linarith [mul_nonneg hx.1 hM.le]
      have hlin : HasDerivAt (fun t : ℝ ↦ b + t * momentGridM d n p) (momentGridM d n p) x := by
        simpa using ((hasDerivAt_id x).mul_const (momentGridM d n p)).const_add b
      have hrpow := hlin.rpow_const (p := -q) (Or.inl hbx.ne')
      have hF := (hrpow.const_mul (momentGridM d n p * q)⁻¹).neg
      convert hF using 1
      have hexp : -q - 1 = -(q + 1) := by ring
      rw [hexp]
      field_simp [hM.ne', hq.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_fn 0 (m : ℝ) le_rfl (Nat.cast_nonneg m)).intervalIntegrable]
    dsimp only [F]
    simp only [zero_mul, add_zero]
    ring
  have hint_bound :
      ∫ x in (0 : ℝ)..(m : ℝ), (b + x * momentGridM d n p) ^ (-(q + 1)) ≤
        b ^ (-q) * (momentGridM d n p * q)⁻¹ := by
    rw [hftc]
    have hrem_pos : 0 < (b + (m : ℝ) * momentGridM d n p) ^ (-q) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hinv_pos : 0 < (momentGridM d n p * q)⁻¹ := by positivity
    nlinarith
  have hb_term : b ^ (-(q + 1)) ≤ b ^ (-q) :=
    Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  calc ∑ l : Fin (m + 1), (b + (momentGridCoord d n p l - 1)) ^ (-(q + 1))
      ≤ b ^ (-(q + 1)) + ∑ l : Fin m, (b + ((l : ℝ) + 1) * momentGridM d n p) ^ (-(q + 1)) :=
        hstep1.trans_eq hstep2
    _ ≤ b ^ (-(q + 1)) +
          ∑ l : Fin m, ∫ x in (l : ℝ)..((l : ℝ) + 1), (b + x * momentGridM d n p) ^ (-(q + 1)) :=
        add_le_add_right (Finset.sum_le_sum fun l _ ↦ hpiece l) _
    _ = b ^ (-(q + 1)) + ∫ x in (0 : ℝ)..(m : ℝ), (b + x * momentGridM d n p) ^ (-(q + 1)) := by
        rw [hsum_int]
    _ ≤ b ^ (-q) + b ^ (-q) * (momentGridM d n p * q)⁻¹ := add_le_add hb_term hint_bound
    _ = b ^ (-q) * (1 + (momentGridM d n p * q)⁻¹) := by ring

private lemma innerWeightSum_le {d n : ℕ} {p : ℝ}
    (hk0 : 1 ≤ momentGridK0 d n p) (hM : 0 < momentGridM d n p) :
    ∀ (m : ℕ) {q a : ℝ}, 0 < q → 1 ≤ a →
      innerWeightSum d n p m q a ≤
        a ^ (-q) * ∏ j : Fin m, (1 + (momentGridM d n p * (q + (j : ℝ)))⁻¹)
  | 0, q, a, _, _ => by simp [innerWeightSum]
  | m + 1, q, a, hq, ha => by
      rw [innerWeightSum]
      have hprod_nonneg : 0 ≤ ∏ j : Fin m, (1 + (momentGridM d n p * (q + 1 + (j : ℝ)))⁻¹) :=
        Finset.prod_nonneg fun j _ ↦ by positivity
      calc ∑ l : Fin (momentGridK0 d n p),
              innerWeightSum d n p m (q + 1) (a + (momentGridCoord d n p l - 1))
          ≤ ∑ l : Fin (momentGridK0 d n p),
              (a + (momentGridCoord d n p l - 1)) ^ (-(q + 1)) *
                ∏ j : Fin m, (1 + (momentGridM d n p * (q + 1 + (j : ℝ)))⁻¹) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            exact innerWeightSum_le hk0 hM m (by linarith)
              (by linarith [one_le_momentGridCoord d n p l])
        _ = (∑ l : Fin (momentGridK0 d n p),
              (a + (momentGridCoord d n p l - 1)) ^ (-(q + 1))) *
              ∏ j : Fin m, (1 + (momentGridM d n p * (q + 1 + (j : ℝ)))⁻¹) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (a ^ (-q) * (1 + (momentGridM d n p * q)⁻¹)) *
              ∏ j : Fin m, (1 + (momentGridM d n p * (q + 1 + (j : ℝ)))⁻¹) :=
            mul_le_mul_of_nonneg_right (oneD_rpow_sum_le hk0 hM hq ha) hprod_nonneg
        _ = a ^ (-q) * ∏ j : Fin (m + 1), (1 + (momentGridM d n p * (q + (j : ℝ)))⁻¹) := by
            rw [Fin.prod_univ_succ]
            simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Nat.cast_add,
              Nat.cast_one]
            have hprod_eq : ∏ j : Fin m, (1 + (momentGridM d n p * (q + 1 + (j : ℝ)))⁻¹) =
                ∏ j : Fin m, (1 + (momentGridM d n p * (q + ((j : ℝ) + 1)))⁻¹) :=
              Finset.prod_congr rfl fun j _ ↦ by ring_nf
            rw [hprod_eq]
            ring

/-- Inductive coordinate tail bound (`\eqref{Ad}` / `\eqref{trivialeq}`): for `1 ≤ d`, holding the
first coordinate fixed at `l₀` and summing over the remaining `d - 1` coordinates yields at most
`(coord l₀) ^ (-(p + 1)) * ∏ j : Fin (d - 1), (1 + (M * (p + 1 + j))⁻¹)`. -/
theorem momentGrid_inner_sum_le {d n : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hk0 : 1 ≤ momentGridK0 d n p) (hM : 0 < momentGridM d n p)
    (l₀ : Fin (momentGridK0 d n p)) :
    ∑ ℓ' : Fin (d - 1) → Fin (momentGridK0 d n p),
      (momentGridCoord d n p l₀ +
        ∑ j : Fin (d - 1), (momentGridCoord d n p (ℓ' j) - 1)) ^ (-(p + d)) ≤
      (momentGridCoord d n p l₀) ^ (-(p + 1)) *
        ∏ j : Fin (d - 1), (1 + (momentGridM d n p * (p + 1 + (j : ℝ)))⁻¹) := by
  have heq : (∑ ℓ' : Fin (d - 1) → Fin (momentGridK0 d n p),
      (momentGridCoord d n p l₀ +
        ∑ j : Fin (d - 1), (momentGridCoord d n p (ℓ' j) - 1)) ^ (-(p + d))) =
      innerWeightSum d n p (d - 1) (p + 1) (momentGridCoord d n p l₀) := by
    rw [innerWeightSum_eq_sum]
    refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    rw [Nat.cast_sub hd, Nat.cast_one]
    congr 1
    ring
  rw [heq]
  exact innerWeightSum_le hk0 hM (d - 1) (by linarith) (one_le_momentGridCoord d n p l₀)

private lemma one_add_pow_le_bern {x : ℝ} {d : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) ^ d ≤ 1 + ((2 : ℝ) ^ d - 1) * x := by
  induction d with
  | zero => simp
  | succ k ih =>
      have hsq : x ^ 2 ≤ x := by nlinarith
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := by ring
        _ ≤ (1 + ((2 : ℝ) ^ k - 1) * x) * (1 + x) :=
            mul_le_mul_of_nonneg_right ih (by linarith)
        _ = 1 + (2 : ℝ) ^ k * x + ((2 : ℝ) ^ k - 1) * x ^ 2 := by ring
        _ ≤ 1 + (2 : ℝ) ^ k * x + ((2 : ℝ) ^ k - 1) * x := by nlinarith
        _ = 1 + ((2 : ℝ) ^ (k + 1) - 1) * x := by ring

private lemma prod_one_add_inv_lt_two {m d : ℕ} (hmd : m ≤ d) {M p q : ℝ}
    (hM : 0 < M) (hp : 0 < p) (hMp : (2 : ℝ) ^ d ≤ M * p)
    (hshift : ∀ j : Fin m, p ≤ q + (j : ℝ)) :
    ∏ j : Fin m, (1 + (M * (q + (j : ℝ)))⁻¹) < 2 := by
  have hmp_pos : 0 < M * p := mul_pos hM hp
  have hle_pow : ∏ j : Fin m, (1 + (M * (q + (j : ℝ)))⁻¹) ≤ (1 + (M * p)⁻¹) ^ d := by
    calc ∏ j : Fin m, (1 + (M * (q + (j : ℝ)))⁻¹)
        ≤ ∏ _j : Fin m, (1 + (M * p)⁻¹) := by
          refine Finset.prod_le_prod₀
            (fun j _ ↦ add_nonneg zero_le_one
              (inv_nonneg.mpr (mul_nonneg hM.le (le_trans hp.le (hshift j)))))
            fun j _ ↦ ?_
          have hle : M * p ≤ M * (q + (j : ℝ)) := mul_le_mul_of_nonneg_left (hshift j) hM.le
          linarith [inv_anti₀ hmp_pos hle]
      _ = (1 + (M * p)⁻¹) ^ m := by simp
      _ ≤ (1 + (M * p)⁻¹) ^ d :=
          pow_le_pow_right₀ (le_add_of_nonneg_right (inv_nonneg.mpr hmp_pos.le)) hmd
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have h2d_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hmp_ge : (1 : ℝ) ≤ M * p := le_trans h2d_ge hMp
  have hinv_le : (M * p)⁻¹ ≤ ((2 : ℝ) ^ d)⁻¹ := inv_anti₀ h2d_pos hMp
  have hxd : ((2 : ℝ) ^ d - 1) * (M * p)⁻¹ < 1 := by
    calc ((2 : ℝ) ^ d - 1) * (M * p)⁻¹
        ≤ ((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ d)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (by linarith)
      _ = 1 - ((2 : ℝ) ^ d)⁻¹ := by
          rw [sub_mul, mul_inv_cancel₀ h2d_pos.ne', one_mul]
      _ < 1 := by linarith [inv_pos.mpr h2d_pos]
  calc ∏ j : Fin m, (1 + (M * (q + (j : ℝ)))⁻¹)
      ≤ (1 + (M * p)⁻¹) ^ d := hle_pow
    _ ≤ 1 + ((2 : ℝ) ^ d - 1) * (M * p)⁻¹ :=
        one_add_pow_le_bern (by positivity) (inv_le_one_of_one_le₀ hmp_ge)
    _ < 2 := by linarith

/-- When `(2 : ℝ) ^ d ≤ momentGridM d n p * p`, the normalizing constant satisfies
`1 / 2 < momentGridNormConst d n p` (`\eqref{claim3}`). -/
theorem half_lt_momentGridNormConst (d n : ℕ) {p : ℝ} (hp : 0 < p)
    (hk0 : 1 ≤ momentGridK0 d n p) (hM : 0 < momentGridM d n p)
    (hMp : (2 : ℝ) ^ d ≤ momentGridM d n p * p) :
    1 / 2 < momentGridNormConst d n p := by
  rw [momentGridNormConst_def]
  have hsum_eq : ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentGridWeight d n p ℓ =
      innerWeightSum d n p d p 1 := by
    rw [innerWeightSum_eq_sum]
    simp [momentGridWeight_def, momentGridPt_def]
  have hsum_lt : ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentGridWeight d n p ℓ < 2 := by
    rw [hsum_eq]
    have hind := innerWeightSum_le hk0 hM d hp le_rfl
    rw [Real.one_rpow, one_mul] at hind
    exact hind.trans_lt (prod_one_add_inv_lt_two le_rfl hM hp hMp fun j ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) j])
  have hsum_pos : 0 < ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentGridWeight d n p ℓ :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_momentGridWeight d n p hk0)
  calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div 2
    _ < (∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentGridWeight d n p ℓ)⁻¹ :=
        inv_strictAnti₀ hsum_pos hsum_lt

end NormConstLowerBound

/-! ### 3. One-Dimensional Harmonic-Logarithmic Sum and $p$-th Moment Bound -/

section MomentBound

private lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))

private lemma one_lt_log_four : 1 < Real.log 4 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by rw [h4, Real.log_pow]; norm_num
  linarith [one_lt_log_four]

private lemma inv_coord_small_cases {d n : ℕ} {p : ℝ} (hM : 1 ≤ momentGridM d n p) :
    (momentGridCoord d n p 0)⁻¹ + (momentGridCoord d n p 1)⁻¹ +
      (momentGridCoord d n p 2)⁻¹ + (momentGridCoord d n p 3)⁻¹ ≤ 2 := by
  have h0 : (momentGridCoord d n p 0)⁻¹ = 1 := by simp
  have h1 : (momentGridCoord d n p 1)⁻¹ ≤ 2 / 5 := by
    have hlog : 3 / 2 ≤ Real.log (2 * Real.exp 1) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
      linarith [half_lt_log_two]
    have hc : 5 / 2 ≤ momentGridCoord d n p 1 := by
      rw [momentGridCoord_def]
      norm_num
      nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have h2 : (momentGridCoord d n p 2)⁻¹ ≤ 1 / 5 := by
    have hlog : 2 ≤ Real.log (3 * Real.exp 1) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
      linarith [one_lt_log_three]
    have hc : 5 ≤ momentGridCoord d n p 2 := by
      rw [momentGridCoord_def]
      norm_num
      nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have h3 : (momentGridCoord d n p 3)⁻¹ ≤ 1 / 7 := by
    have hlog : 2 ≤ Real.log (4 * Real.exp 1) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
      linarith [one_lt_log_four]
    have hc : 7 ≤ momentGridCoord d n p 3 := by
      rw [momentGridCoord_def]
      norm_num
      nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Repaired harmonic-logarithmic sum bound (`main.tex:1290–1294`): peeling off `0 ≤ l ≤ 3`
before integrating `(x * M * log x)⁻¹` on `[3, k_0 - 1]` avoids the singularity at `x = 1` and
gives `∑_{l < k_0} (coord l)⁻¹ ≤ 3`. -/
private lemma oneD_inv_coord_sum_le_three {d n : ℕ} {p : ℝ}
    (hk0 : 3 ≤ momentGridK0 d n p) (hM : 1 ≤ momentGridM d n p)
    (hloglog : Real.log (Real.log (momentGridK0 d n p : ℝ)) ≤ momentGridM d n p) :
    ∑ l : Fin (momentGridK0 d n p), (momentGridCoord d n p l)⁻¹ ≤ 3 := by
  have hM_pos : 0 < momentGridM d n p := lt_of_lt_of_le zero_lt_one hM
  rcases eq_or_lt_of_le hk0 with hk3 | hk4
  · rw [← hk3, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have h1 : (momentGridCoord d n p 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_momentGridCoord d n p 1)
    have h2 : (momentGridCoord d n p 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_momentGridCoord d n p 2)
    simp only [momentGridCoord_zero, inv_one]
    linarith
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, momentGridK0 d n p = m + 4 := ⟨momentGridK0 d n p - 4, by omega⟩
    have hcont_fn : ∀ (u v : ℝ), 3 ≤ u → u ≤ v →
        ContinuousOn (fun x : ℝ ↦ (x * momentGridM d n p * Real.log x)⁻¹) (Set.uIcc u v) := by
      intro u v hu huv
      have hlog_fn : ContinuousOn Real.log (Set.uIcc u v) :=
        Real.continuousOn_log.mono fun x hx ↦ by
          rw [Set.uIcc_of_le huv] at hx
          exact Set.mem_compl_singleton_iff.mpr (by linarith [hx.1])
      refine ContinuousOn.inv₀
        ((continuousOn_id.mul continuousOn_const).mul hlog_fn) fun x hx ↦ ?_
      rw [Set.uIcc_of_le huv] at hx
      have hx3 : (3 : ℝ) ≤ x := le_trans hu hx.1
      have hlogx : 0 < Real.log x := lt_of_lt_of_le (lt_trans zero_lt_one one_lt_log_three)
        (Real.log_le_log (by norm_num) hx3)
      positivity
    have hsplit : ∑ l : Fin (momentGridK0 d n p), (momentGridCoord d n p l)⁻¹ =
        (momentGridCoord d n p 0)⁻¹ + (momentGridCoord d n p 1)⁻¹ +
          (momentGridCoord d n p 2)⁻¹ + (momentGridCoord d n p 3)⁻¹ +
          ∑ l : Fin m, (momentGridCoord d n p (l + 4))⁻¹ := by
      rw [hm, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      ring
    have hpiece : ∀ l : Fin m,
        (momentGridCoord d n p (l + 4))⁻¹ ≤
          ∫ x in ((l : ℝ) + 3)..((l : ℝ) + 4), (x * momentGridM d n p * Real.log x)⁻¹ := by
      intro l
      have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      have hint_le := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
        continuousOn_const.intervalIntegrable
        (hcont_fn ((l : ℝ) + 3) ((l : ℝ) + 4) (by linarith) (by linarith)).intervalIntegrable
        fun x hx ↦ by
          have hx3 : (3 : ℝ) ≤ x := by linarith [hx.1]
          have hlogx : 0 < Real.log x := lt_of_lt_of_le (lt_trans zero_lt_one one_lt_log_three)
            (Real.log_le_log (by norm_num) hx3)
          have hlog_le : Real.log x ≤ Real.log ((((l + 4 : ℕ) : ℝ) + 1) * Real.exp 1) := by
            refine Real.log_le_log (by linarith) ?_
            have h1 : x ≤ ((l + 4 : ℕ) : ℝ) + 1 := by push_cast; linarith [hx.2]
            nlinarith [Real.one_le_exp zero_le_one]
          have hbase_le : x * momentGridM d n p * Real.log x ≤ momentGridCoord d n p (l + 4) := by
            rw [momentGridCoord_def]
            have hxl : x ≤ ((l + 4 : ℕ) : ℝ) := by push_cast; exact hx.2
            have h1 := mul_le_mul hxl hlog_le hlogx.le (by positivity)
            have h2 := mul_le_mul_of_nonneg_left h1 hM_pos.le
            linarith
          exact inv_anti₀ (by positivity) hbase_le
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((l : ℝ) + 4) - ((l : ℝ) + 3) = 1 by ring, one_mul] at hint_le
      exact hint_le
    have hsum_int : ∑ l : Fin m,
        ∫ x in ((l : ℝ) + 3)..((l : ℝ) + 4), (x * momentGridM d n p * Real.log x)⁻¹ =
        ∫ x in (3 : ℝ)..((m : ℝ) + 3), (x * momentGridM d n p * Real.log x)⁻¹ := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        ∫ x in ((k : ℝ) + 3)..((k : ℝ) + 4), (x * momentGridM d n p * Real.log x)⁻¹)]
      have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := m)
        (f := fun x : ℝ ↦ (x * momentGridM d n p * Real.log x)⁻¹)
        (a := fun k : ℕ ↦ (k : ℝ) + 3)
        (fun k _ ↦ by
          push_cast
          exact (hcont_fn ((k : ℝ) + 3) ((k : ℝ) + 1 + 3)
            (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)).intervalIntegrable)
      simpa [add_assoc, show (1 : ℝ) + 3 = 4 by norm_num] using hadj
    have hftc : ∫ x in (3 : ℝ)..((m : ℝ) + 3), (x * momentGridM d n p * Real.log x)⁻¹ =
        (momentGridM d n p)⁻¹ *
          (Real.log (Real.log ((m : ℝ) + 3)) - Real.log (Real.log 3)) := by
      let G : ℝ → ℝ := fun x ↦ (momentGridM d n p)⁻¹ * Real.log (Real.log x)
      have hderiv : ∀ x ∈ Set.uIcc (3 : ℝ) ((m : ℝ) + 3),
          HasDerivAt G ((x * momentGridM d n p * Real.log x)⁻¹) x := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) m])] at hx
        have hx_pos : 0 < x := by linarith [hx.1]
        have hlogx : 0 < Real.log x := lt_of_lt_of_le (lt_trans zero_lt_one one_lt_log_three)
          (Real.log_le_log (by norm_num) hx.1)
        have hdG := ((Real.hasDerivAt_log hlogx.ne').comp x
          (Real.hasDerivAt_log hx_pos.ne')).const_mul (momentGridM d n p)⁻¹
        refine hdG.congr_deriv ?_
        rw [mul_inv, mul_inv]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_fn 3 ((m : ℝ) + 3) le_rfl
          (by linarith [Nat.cast_nonneg (α := ℝ) m])).intervalIntegrable]
      dsimp only [G]
      ring
    have hlog3_nonneg : 0 ≤ Real.log (Real.log 3) := Real.log_nonneg one_lt_log_three.le
    have hlog_m3 : Real.log (Real.log ((m : ℝ) + 3)) ≤
        Real.log (Real.log (momentGridK0 d n p : ℝ)) := by
      have hm3_le : (m : ℝ) + 3 ≤ (momentGridK0 d n p : ℝ) := by rw [hm]; push_cast; linarith
      have hlog_m3_pos : 0 < Real.log ((m : ℝ) + 3) :=
        lt_of_lt_of_le (lt_trans zero_lt_one one_lt_log_three)
          (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
      exact Real.log_le_log hlog_m3_pos (Real.log_le_log (by positivity) hm3_le)
    have hint_le_one :
        ∫ x in (3 : ℝ)..((m : ℝ) + 3), (x * momentGridM d n p * Real.log x)⁻¹ ≤ 1 := by
      rw [hftc]
      calc (momentGridM d n p)⁻¹ *
              (Real.log (Real.log ((m : ℝ) + 3)) - Real.log (Real.log 3))
          ≤ (momentGridM d n p)⁻¹ * momentGridM d n p :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    calc ∑ l : Fin (momentGridK0 d n p), (momentGridCoord d n p l)⁻¹
        ≤ 2 + ∑ l : Fin m,
            ∫ x in ((l : ℝ) + 3)..((l : ℝ) + 4), (x * momentGridM d n p * Real.log x)⁻¹ := by
          rw [hsplit]
          exact add_le_add (inv_coord_small_cases hM) (Finset.sum_le_sum fun l _ ↦ hpiece l)
      _ = 2 + ∫ x in (3 : ℝ)..((m : ℝ) + 3), (x * momentGridM d n p * Real.log x)⁻¹ := by
          rw [hsum_int]
      _ ≤ 2 + 1 := add_le_add_right hint_le_one 2
      _ = 3 := by norm_num

private lemma sum_sq_le_sq_sum {d : ℕ} {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) :
    ∑ i : Fin d, (u i) ^ 2 ≤ (∑ i : Fin d, u i) ^ 2 := by
  have hdiff : 0 ≤ (∑ i : Fin d, u i) ^ 2 - ∑ i : Fin d, (u i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hi : (u i) ^ 2 ≤ ∑ j : Fin d, u i * u j := by
      calc (u i) ^ 2 = u i * u i := sq (u i)
        _ ≤ ∑ j : Fin d, u i * u j :=
            Finset.single_le_sum (fun j _ ↦ mul_nonneg (hu i) (hu j)) (Finset.mem_univ i)
    linarith
  linarith

private lemma sum_rpow_le_max_sum_rpow {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (∑ i : Fin d, u i) ^ p ≤ max ((d : ℝ) ^ (p - 1)) 1 * ∑ i : Fin d, (u i) ^ p := by
  rcases le_or_gt 1 p with hp1 | hp1
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow (s := Finset.univ)
      (w := fun _ : Fin d ↦ (d : ℝ)⁻¹) (z := u) (fun _ _ ↦ by positivity)
      (by simp [Finset.card_univ, mul_inv_cancel₀ hd_pos.ne']) (fun i _ ↦ hu i) hp1
    simp only [← Finset.mul_sum] at hjensen
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ ↦ hu i),
      Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le] at hjensen
    have h2 : (∑ i : Fin d, u i) ^ p ≤ (d : ℝ) ^ (p - 1) * ∑ i : Fin d, (u i) ^ p := by
      have hmul := mul_le_mul_of_nonneg_left hjensen (Real.rpow_pos_of_pos hd_pos p).le
      calc (∑ i : Fin d, u i) ^ p
          = ((d : ℝ) ^ p * (d : ℝ) ^ (-p)) * (∑ i : Fin d, u i) ^ p := by
            rw [← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ = (d : ℝ) ^ p * ((d : ℝ) ^ (-p) * (∑ i : Fin d, u i) ^ p) := by ring
        _ ≤ (d : ℝ) ^ p * ((d : ℝ)⁻¹ * ∑ i : Fin d, (u i) ^ p) := hmul
        _ = ((d : ℝ) ^ p * (d : ℝ) ^ (-(1 : ℝ))) * ∑ i : Fin d, (u i) ^ p := by
            rw [Real.rpow_neg_one]; ring
        _ = (d : ℝ) ^ (p - 1) * ∑ i : Fin d, (u i) ^ p := by
            rw [← Real.rpow_add hd_pos, sub_eq_add_neg]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) p))
  · by_cases hS : ∑ i : Fin d, u i = 0
    · rw [hS, Real.zero_rpow hp.ne']
      exact mul_nonneg (le_trans zero_le_one (le_max_right _ _))
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) p)
    · have hS_pos : 0 < ∑ i : Fin d, u i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hu i) (Ne.symm hS)
      have hsum_le : ∑ i : Fin d, u i ≤
          (∑ i : Fin d, (u i) ^ p) * (∑ j : Fin d, u j) ^ (1 - p) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hui := Finset.single_le_sum (fun j _ ↦ hu j) (Finset.mem_univ i)
        calc u i = (u i) ^ (p + (1 - p)) := by simp
          _ = (u i) ^ p * (u i) ^ (1 - p) := Real.rpow_add' (hu i) (by norm_num)
          _ ≤ (u i) ^ p * (∑ j : Fin d, u j) ^ (1 - p) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hu i) hui (by linarith))
                (Real.rpow_nonneg (hu i) p)
      have h1 : (∑ i : Fin d, u i) ^ p ≤ ∑ i : Fin d, (u i) ^ p := by
        have hpos1p : 0 < (∑ j : Fin d, u j) ^ (1 - p) := Real.rpow_pos_of_pos hS_pos (1 - p)
        calc (∑ i : Fin d, u i) ^ p
            = (∑ i : Fin d, u i) ^ (1 + (-(1 - p))) := by congr 1; ring
          _ = (∑ i : Fin d, u i) * ((∑ j : Fin d, u j) ^ (1 - p))⁻¹ := by
              rw [Real.rpow_add hS_pos, Real.rpow_one, Real.rpow_neg hS_pos.le]
          _ ≤ ∑ i : Fin d, (u i) ^ p := (mul_inv_le_iff₀ hpos1p).mpr hsum_le
      calc (∑ i : Fin d, u i) ^ p
          ≤ ∑ i : Fin d, (u i) ^ p := h1
        _ = 1 * ∑ i : Fin d, (u i) ^ p := (one_mul _).symm
        _ ≤ max ((d : ℝ) ^ (p - 1)) 1 * ∑ i : Fin d, (u i) ^ p :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) p)

private lemma norm_rpow_le_max_sum_rpow {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ i, 0 ≤ u i) :
    ‖u‖ ^ p ≤ max ((d : ℝ) ^ (p - 1)) 1 * ∑ i : Fin d, (u i) ^ p := by
  have h1 : ‖u‖ ^ p = (‖u‖ ^ 2) ^ (p / 2) := by
    rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u)]
    congr 1; ring
  have h2 : (‖u‖ ^ 2) ^ (p / 2) ≤ (∑ i : Fin d, u i) ^ p := by
    rw [EuclideanSpace.real_norm_sq_eq u]
    calc (∑ i : Fin d, (u i) ^ 2) ^ (p / 2)
        ≤ ((∑ i : Fin d, u i) ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i))
            (sum_sq_le_sq_sum hu) (by positivity)
      _ = (∑ i : Fin d, u i) ^ p := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ hu i)]
          congr 1; ring
  exact h1.symm ▸ h2.trans (sum_rpow_le_max_sum_rpow hd hp hu)

/-- Repaired `\eqref{claim3}` moment membership: for all `p > 0` (including `0 < p < 1`),
`momentGridMeasure d n p ∈ momentMixingMeasures d p ((6 * max (d ^ p) d) ^ (1 / p))`. -/
theorem momentGridMeasure_mem_momentMixingMeasures {d n : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hk0 : 3 ≤ momentGridK0 d n p) (hM : 1 ≤ momentGridM d n p)
    (hloglog : Real.log (Real.log (momentGridK0 d n p : ℝ)) ≤ momentGridM d n p)
    (hMp : (2 : ℝ) ^ d ≤ momentGridM d n p * p) :
    momentGridMeasure d n p ∈
      momentMixingMeasures d p ((6 * max ((d : ℝ) ^ p) (d : ℝ)) ^ (1 / p)) := by
  have hk0_pos : 1 ≤ momentGridK0 d n p := by omega
  have hM_pos : 0 < momentGridM d n p := lt_of_lt_of_le zero_lt_one hM
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p)
      (momentGridMeasure d n p) := by
    rw [momentGridMeasure_def]
    exact integrable_finset_sum_measure_of _ _ fun ℓ _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [mem_momentMixingMeasures_iff]
  refine ⟨momentGridMeasure_isProbabilityMeasure d n p hk0_pos, hint, ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let hd0 : Fin d := ⟨0, hd⟩
  have hsymm : ∀ i : Fin d,
      (∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        momentGridWeight d n p ℓ * (momentGridPt d n p ℓ i) ^ p) =
      ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        momentGridWeight d n p ℓ * (momentGridPt d n p ℓ hd0) ^ p := by
    intro i
    let σ : Equiv.Perm (Fin d) := Equiv.swap i hd0
    refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ : Fin d ↦ Fin (momentGridK0 d n p)) σ)
      _ _ fun ℓ ↦ ?_
    have hw : momentGridWeight d n p
        (Equiv.piCongrLeft' (fun _ : Fin d ↦ Fin (momentGridK0 d n p)) σ ℓ) =
        momentGridWeight d n p ℓ := by
      simp only [momentGridWeight_def, momentGridPt_def, PiLp.toLp_apply]
      congr 2
      exact Equiv.sum_comp σ fun j : Fin d ↦ momentGridCoord d n p (ℓ j) - 1
    have hc : momentGridPt d n p
        (Equiv.piCongrLeft' (fun _ : Fin d ↦ Fin (momentGridK0 d n p)) σ ℓ) hd0 =
        momentGridPt d n p ℓ i := by simp [momentGridPt_def, σ]
    rw [hw, hc]
  have h1d_split :
      (∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        momentGridWeight d n p ℓ * (momentGridPt d n p ℓ hd0) ^ p) ≤
      (∑ l₀ : Fin (momentGridK0 d n p), (momentGridCoord d n p l₀)⁻¹) *
        ∏ j : Fin (d - 1), (1 + (momentGridM d n p * (p + 1 + (j : ℝ)))⁻¹) := by
    have hd_succ : (d - 1) + 1 = d := Nat.sub_add_cancel hd
    let e : (Fin (momentGridK0 d n p) × (Fin (d - 1) → Fin (momentGridK0 d n p))) ≃
        (Fin d → Fin (momentGridK0 d n p)) :=
      (Fin.consEquiv fun _ : Fin ((d - 1) + 1) ↦ Fin (momentGridK0 d n p)).trans
        (Equiv.piCongrLeft' (fun _ : Fin ((d - 1) + 1) ↦ Fin (momentGridK0 d n p))
          (finCongr hd_succ))
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_le_sum fun l₀ _ ↦ ?_
    have hcoord_pos : 0 < momentGridCoord d n p l₀ :=
      lt_of_lt_of_le zero_lt_one (one_le_momentGridCoord d n p l₀)
    have hterm_eq : ∀ ℓ' : Fin (d - 1) → Fin (momentGridK0 d n p),
        momentGridWeight d n p (e (l₀, ℓ')) * (momentGridPt d n p (e (l₀, ℓ')) hd0) ^ p =
        (momentGridCoord d n p l₀ +
          ∑ j : Fin (d - 1), (momentGridCoord d n p (ℓ' j) - 1)) ^ (-(p + d)) *
          (momentGridCoord d n p l₀) ^ p := by
      intro ℓ'
      let ℓ₀ : Fin ((d - 1) + 1) → Fin (momentGridK0 d n p) := Fin.cons l₀ ℓ'
      have h0_eq : e (l₀, ℓ') hd0 = l₀ := by
        simp [e, Equiv.piCongrLeft'_apply, hd0]
      have hsum_eq : (1 + ∑ i : Fin d, (momentGridPt d n p (e (l₀, ℓ')) i - 1)) =
          momentGridCoord d n p l₀ +
            ∑ j : Fin (d - 1), (momentGridCoord d n p (ℓ' j) - 1) := by
        have hsum_congr : ∑ i : Fin d, (momentGridPt d n p (e (l₀, ℓ')) i - 1) =
            ∑ i : Fin ((d - 1) + 1), (momentGridCoord d n p (ℓ₀ i) - 1) := by
          refine (Equiv.sum_comp (finCongr hd_succ)
            (fun i : Fin d ↦ momentGridPt d n p (e (l₀, ℓ')) i - 1)).symm.trans ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [e, ℓ₀, Equiv.piCongrLeft'_apply]
        rw [hsum_congr, Fin.sum_univ_succ]
        simp only [ℓ₀, Fin.cons_zero, Fin.cons_succ]
        ring
      rw [momentGridWeight_def, momentGridPt_apply, h0_eq, hsum_eq]
    simp_rw [hterm_eq, ← Finset.sum_mul]
    calc (∑ ℓ' : Fin (d - 1) → Fin (momentGridK0 d n p),
            (momentGridCoord d n p l₀ +
              ∑ j : Fin (d - 1), (momentGridCoord d n p (ℓ' j) - 1)) ^ (-(p + d))) *
            (momentGridCoord d n p l₀) ^ p
        ≤ ((momentGridCoord d n p l₀) ^ (-(p + 1)) *
            ∏ j : Fin (d - 1), (1 + (momentGridM d n p * (p + 1 + (j : ℝ)))⁻¹)) *
            (momentGridCoord d n p l₀) ^ p :=
          mul_le_mul_of_nonneg_right (momentGrid_inner_sum_le hd hp hk0_pos hM_pos l₀)
            (Real.rpow_nonneg hcoord_pos.le p)
      _ = ((momentGridCoord d n p l₀) ^ (-(p + 1)) * (momentGridCoord d n p l₀) ^ p) *
            ∏ j : Fin (d - 1), (1 + (momentGridM d n p * (p + 1 + (j : ℝ)))⁻¹) := by ring
      _ = (momentGridCoord d n p l₀)⁻¹ *
            ∏ j : Fin (d - 1), (1 + (momentGridM d n p * (p + 1 + (j : ℝ)))⁻¹) := by
          rw [← Real.rpow_add hcoord_pos, show -(p + 1) + p = -(1 : ℝ) by ring,
            Real.rpow_neg_one]
  have hprod_le_two :
      ∏ j : Fin (d - 1), (1 + (momentGridM d n p * (p + 1 + (j : ℝ)))⁻¹) ≤ 2 :=
    (prod_one_add_inv_lt_two (Nat.sub_le d 1) hM_pos hp hMp fun j ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) j]).le
  have h1d_le_six :
      (∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        momentGridWeight d n p ℓ * (momentGridPt d n p ℓ hd0) ^ p) ≤ 6 := by
    calc (∑ ℓ : Fin d → Fin (momentGridK0 d n p),
            momentGridWeight d n p ℓ * (momentGridPt d n p ℓ hd0) ^ p)
        ≤ (∑ l₀ : Fin (momentGridK0 d n p), (momentGridCoord d n p l₀)⁻¹) *
            ∏ j : Fin (d - 1), (1 + (momentGridM d n p * (p + 1 + (j : ℝ)))⁻¹) := h1d_split
      _ ≤ 3 * 2 := mul_le_mul (oneD_inv_coord_sum_le_three hk0 hM hloglog) hprod_le_two
          (Finset.prod_nonneg fun j _ ↦ by positivity) (by norm_num)
      _ = 6 := by norm_num
  have hnormConst_le : momentGridNormConst d n p ≤ 1 := by
    rw [momentGridNormConst_def]
    exact inv_le_one_of_one_le₀ (one_le_sum_momentGridWeight d n p hk0_pos)
  have hint_eq : ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ p ∂(momentGridMeasure d n p) =
      momentGridNormConst d n p *
        ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
          momentGridWeight d n p ℓ * ‖momentGridPt d n p ℓ‖ ^ p := by
    rw [integral_momentGridMeasure, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hsum_nonneg : 0 ≤ ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
      momentGridWeight d n p ℓ * ‖momentGridPt d n p ℓ‖ ^ p :=
    Finset.sum_nonneg fun ℓ _ ↦
      mul_nonneg (momentGridWeight_pos d n p ℓ).le (Real.rpow_nonneg (norm_nonneg _) p)
  have hmax_eq : max ((d : ℝ) ^ (p - 1)) 1 * (d : ℝ) = max ((d : ℝ) ^ p) (d : ℝ) := by
    rw [max_mul_of_nonneg _ _ hd_pos.le, one_mul]
    congr 1
    calc (d : ℝ) ^ (p - 1) * (d : ℝ)
        = (d : ℝ) ^ (p - 1) * (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (d : ℝ) ^ (p - 1 + 1) := (Real.rpow_add hd_pos _ _).symm
      _ = (d : ℝ) ^ p := by ring_nf
  have hint_le : ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ p ∂(momentGridMeasure d n p) ≤
      6 * max ((d : ℝ) ^ p) (d : ℝ) := by
    calc ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ p ∂(momentGridMeasure d n p)
        = momentGridNormConst d n p *
            ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
              momentGridWeight d n p ℓ * ‖momentGridPt d n p ℓ‖ ^ p := hint_eq
      _ ≤ 1 * ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
            momentGridWeight d n p ℓ * ‖momentGridPt d n p ℓ‖ ^ p :=
          mul_le_mul_of_nonneg_right hnormConst_le hsum_nonneg
      _ ≤ max ((d : ℝ) ^ (p - 1)) 1 * (d : ℝ) *
            ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
              momentGridWeight d n p ℓ * (momentGridPt d n p ℓ hd0) ^ p := by
          rw [one_mul]
          have hsum_i :
              (∑ i : Fin d, ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
                momentGridWeight d n p ℓ * (momentGridPt d n p ℓ i) ^ p) =
              ∑ _i : Fin d, ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
                momentGridWeight d n p ℓ * (momentGridPt d n p ℓ hd0) ^ p :=
            Finset.sum_congr rfl fun i _ ↦ hsymm i
          calc ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
                  momentGridWeight d n p ℓ * ‖momentGridPt d n p ℓ‖ ^ p
              ≤ ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
                  momentGridWeight d n p ℓ *
                    (max ((d : ℝ) ^ (p - 1)) 1 * ∑ i : Fin d, (momentGridPt d n p ℓ i) ^ p) :=
                Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
                  (norm_rpow_le_max_sum_rpow hd hp fun i ↦
                    le_trans zero_le_one (one_le_momentGridPt d n p ℓ i))
                  (momentGridWeight_pos d n p ℓ).le
            _ = max ((d : ℝ) ^ (p - 1)) 1 *
                  ∑ i : Fin d, ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
                    momentGridWeight d n p ℓ * (momentGridPt d n p ℓ i) ^ p := by
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ = max ((d : ℝ) ^ (p - 1)) 1 * (d : ℝ) *
                  ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
                    momentGridWeight d n p ℓ * (momentGridPt d n p ℓ hd0) ^ p := by
                rw [hsum_i]
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
      _ = max ((d : ℝ) ^ p) (d : ℝ) *
            ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
              momentGridWeight d n p ℓ * (momentGridPt d n p ℓ hd0) ^ p := by rw [hmax_eq]
      _ ≤ max ((d : ℝ) ^ p) (d : ℝ) * 6 :=
          mul_le_mul_of_nonneg_left h1d_le_six (le_trans hd_pos.le (le_max_right _ _))
      _ = 6 * max ((d : ℝ) ^ p) (d : ℝ) := by ring
  exact Real.rpow_le_rpow
    (integral_nonneg fun u ↦ Real.rpow_nonneg (norm_nonneg u) p) hint_le (by positivity)

/-- Specialization of `momentGridMeasure_mem_momentMixingMeasures` for `1 ≤ p`, yielding
`momentGridMeasure d n p ∈ momentMixingMeasures d p (6 ^ (1 / p) * d)`. -/
theorem momentGridMeasure_mem_momentMixingMeasures_of_one_le {d n : ℕ} (hd : 1 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) (hk0 : 3 ≤ momentGridK0 d n p) (hM : 1 ≤ momentGridM d n p)
    (hloglog : Real.log (Real.log (momentGridK0 d n p : ℝ)) ≤ momentGridM d n p)
    (hMp : (2 : ℝ) ^ d ≤ momentGridM d n p * p) :
    momentGridMeasure d n p ∈ momentMixingMeasures d p ((6 : ℝ) ^ (1 / p) * (d : ℝ)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hmem := momentGridMeasure_mem_momentMixingMeasures hd hp_pos hk0 hM hloglog hMp
  have hdp : (d : ℝ) ≤ (d : ℝ) ^ p := by
    calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (d : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le hd_ge1 hp
  have hK : (6 * max ((d : ℝ) ^ p) (d : ℝ)) ^ (1 / p) = (6 : ℝ) ^ (1 / p) * (d : ℝ) := by
    rw [max_eq_left hdp, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rwa [hK] at hmem

/-- Specialization of `momentGridMeasure_mem_momentMixingMeasures` for `0 < p ≤ 1`, yielding
`momentGridMeasure d n p ∈ momentMixingMeasures d p ((6 * d) ^ (1 / p))`. -/
theorem momentGridMeasure_mem_momentMixingMeasures_of_le_one {d n : ℕ} (hd : 1 ≤ d)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hk0 : 3 ≤ momentGridK0 d n p)
    (hM : 1 ≤ momentGridM d n p)
    (hloglog : Real.log (Real.log (momentGridK0 d n p : ℝ)) ≤ momentGridM d n p)
    (hMp : (2 : ℝ) ^ d ≤ momentGridM d n p * p) :
    momentGridMeasure d n p ∈ momentMixingMeasures d p ((6 * (d : ℝ)) ^ (1 / p)) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hmem := momentGridMeasure_mem_momentMixingMeasures hd hp hk0 hM hloglog hMp
  rwa [max_eq_right (Real.rpow_le_self_of_one_le hd_ge1 hp1)] at hmem

end MomentBound

/-! ### 4. Sample-Size Threshold Existence and Atom Lower Bound -/

section ThresholdAndAtomLowerBound

/-- For every `1 ≤ d` and `0 < p`, there exists `N₀ ≥ 2` such that for all `n ≥ N₀`, the grid
size `k₀ ≥ 3` and the standing scale inequalities `log log k₀ ≤ M`, `2^d ≤ M * p`, and `1 ≤ M`
hold simultaneously. -/
theorem exists_threshold_momentGrid {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      3 ≤ momentGridK0 d n p ∧
        Real.log (Real.log (momentGridK0 d n p : ℝ)) ≤ momentGridM d n p ∧
        (2 : ℝ) ^ d ≤ momentGridM d n p * p ∧
        1 ≤ momentGridM d n p := by
  have hpd_pos : 0 < p + (d : ℝ) := by positivity
  have ha_pos : 0 < 1 / (p + (d : ℝ)) := one_div_pos.mpr hpd_pos
  have ha_le1 : 1 / (p + (d : ℝ)) ≤ 1 := by
    rw [div_le_one hpd_pos]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have htendsto_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htendsto_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htendsto_nat
  have htendsto_M : Tendsto (fun n : ℕ ↦ momentGridM d n p) atTop atTop := by
    simpa [momentGridM_def] using
      (Real.tendsto_sqrt_atTop.comp htendsto_log).const_mul_atTop (momentGridC_pos d hp)
  have htendsto_k0_real :
      Tendsto (fun n : ℕ ↦
        Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + d)) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)))
        atTop atTop := by
    have h0 : Tendsto (fun x : ℝ ↦
        Real.log x ^ (3 / 2 : ℝ) / x ^ (1 / (p + (d : ℝ)))) atTop (nhds 0) :=
      (isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ) ha_pos).tendsto_div_nhds_zero
    have h0_pos : Tendsto (fun x : ℝ ↦
        Real.log x ^ (3 / 2 : ℝ) / x ^ (1 / (p + (d : ℝ)))) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hlogx : 0 < Real.log x := Real.log_pos hx
      exact Set.mem_Ioi.mpr (by positivity)
    have hlim_x : Tendsto (fun x : ℝ ↦
        x ^ (1 / (p + (d : ℝ))) / Real.log x ^ (3 / 2 : ℝ)) atTop atTop := by
      have hinv : Tendsto (fun x : ℝ ↦
          (Real.log x ^ (3 / 2 : ℝ) / x ^ (1 / (p + (d : ℝ))))⁻¹) atTop atTop :=
        h0_pos.inv_tendsto_nhdsGT_zero
      simpa only [inv_div] using hinv
    have hlim_n : Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (1 / (p + (d : ℝ))) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) atTop atTop := by
      refine Tendsto.congr' ?_ (hlim_x.comp htendsto_nat)
      filter_upwards [htendsto_nat.eventually (eventually_gt_atTop (1 : ℝ))] with n hn
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn
      simp [Function.comp_apply, div_eq_mul_inv, Real.rpow_neg hlog_pos.le]
    have h40_pos : (0 : ℝ) < Real.sqrt 40⁻¹ := Real.sqrt_pos.mpr (by norm_num)
    simpa [mul_assoc] using hlim_n.const_mul_atTop h40_pos
  have hev_all : ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧ 3 ≤ momentGridK0 d n p ∧
        Real.log (Real.log (momentGridK0 d n p : ℝ)) ≤ momentGridM d n p ∧
        (2 : ℝ) ^ d ≤ momentGridM d n p * p ∧
        1 ≤ momentGridM d n p := by
    filter_upwards [eventually_ge_atTop 3,
      htendsto_k0_real.eventually (eventually_ge_atTop (3 : ℝ)),
      htendsto_M.eventually (eventually_ge_atTop 1),
      (htendsto_M.atTop_mul_const hp).eventually (eventually_ge_atTop ((2 : ℝ) ^ d))]
      with n hn3 hk0_real hM1 hMp
    have hk0 : 3 ≤ momentGridK0 d n p := Nat.le_floor hk0_real
    refine ⟨hn3, hk0, ?_, hMp, hM1⟩
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
    have hk0_le_n : (momentGridK0 d n p : ℝ) ≤ (n : ℝ) := by
      have h1 : Real.sqrt 40⁻¹ ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
      have h2 : (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlogn_ge1 (by norm_num)
      have h3 : (n : ℝ) ^ (1 / (p + (d : ℝ))) ≤ (n : ℝ) :=
        Real.rpow_le_self_of_one_le (by linarith) ha_le1
      calc (momentGridK0 d n p : ℝ)
          ≤ Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + d)) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) :=
            momentGridK0_le d n p
        _ ≤ 1 * (n : ℝ) * 1 := mul_le_mul (mul_le_mul h1 h3 (by positivity) zero_le_one)
            h2 (by positivity) (by positivity)
        _ = (n : ℝ) := by ring
    have hk0_ge3 : (3 : ℝ) ≤ (momentGridK0 d n p : ℝ) := by exact_mod_cast hk0
    have hlog_k0_pos : 0 < Real.log (momentGridK0 d n p : ℝ) :=
      lt_of_lt_of_le (lt_trans zero_lt_one one_lt_log_three)
        (Real.log_le_log (by norm_num) hk0_ge3)
    have hloglog_le : Real.log (Real.log (momentGridK0 d n p : ℝ)) ≤
        Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log hlog_k0_pos (Real.log_le_log (by positivity) hk0_le_n)
    have hlog_le_2sqrt : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
      have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
      have hsq : Real.log (n : ℝ) = (Real.sqrt (Real.log (n : ℝ))) ^ (2 : ℕ) :=
        (Real.sq_sqrt (by linarith)).symm
      conv_lhs => rw [hsq]
      rw [Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have h2sqrt_le_M : 2 * Real.sqrt (Real.log (n : ℝ)) ≤ momentGridM d n p := by
      rw [momentGridM_def]
      exact mul_le_mul_of_nonneg_right (two_le_momentGridC d hp) (Real.sqrt_nonneg _)
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  exact ⟨N₀, by have := (hN₀ N₀ le_rfl).1; omega, fun n hn ↦ (hN₀ n hn).2⟩

/-- Every atom of `momentGridMeasure d n p` has probability strictly greater than `(2 * n)⁻¹`
(`main.tex:1153`), ensuring `δ_i = (2 * n * G{a_i})^(-1/2) < 1`. -/
theorem momentGridMeasure_atom_lb {d n : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hn : 3 ≤ n) (hk0 : 1 ≤ momentGridK0 d n p)
    (hC : 1 / 2 < momentGridNormConst d n p)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    ((n : ℝ) * 2)⁻¹ < momentGridNormConst d n p * momentGridWeight d n p ℓ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpd_pos : 0 < p + (d : ℝ) := by positivity
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn_ge1
  have hM_ge2 : 2 ≤ momentGridM d n p := two_le_momentGridM d hn hp
  have hk0_ge1 : (1 : ℝ) ≤ (momentGridK0 d n p : ℝ) := by exact_mod_cast hk0
  have hlog_k0e_ge1 : 1 ≤ Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) :=
          Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_pos 1])
  have hlog_k0e_le : Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) ≤
      (1 / (p + (d : ℝ))) * Real.log (n : ℝ) := by
    have h40e : Real.sqrt 40⁻¹ * Real.exp 1 ≤ 1 := by
      have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hsqrt40 : (3 : ℝ) ≤ Real.sqrt 40 := by
        calc (3 : ℝ) = Real.sqrt (3 ^ (2 : ℕ)) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt 40 := Real.sqrt_le_sqrt (by norm_num)
      have hinv : Real.sqrt 40⁻¹ ≤ (3 : ℝ)⁻¹ := by
        rw [Real.sqrt_inv]; exact inv_anti₀ (by norm_num) hsqrt40
      nlinarith [Real.exp_pos 1]
    have hlog_neg : (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogn_ge1 (by norm_num)
    have hprod_le : (momentGridK0 d n p : ℝ) * Real.exp 1 ≤ (n : ℝ) ^ (1 / (p + (d : ℝ))) := by
      calc (momentGridK0 d n p : ℝ) * Real.exp 1
          ≤ (Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + d)) *
              (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) * Real.exp 1 :=
            mul_le_mul_of_nonneg_right (momentGridK0_le d n p) (Real.exp_pos 1).le
        _ = (Real.sqrt 40⁻¹ * Real.exp 1) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) *
              (n : ℝ) ^ (1 / (p + (d : ℝ))) := by ring
        _ ≤ 1 * 1 * (n : ℝ) ^ (1 / (p + (d : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h40e hlog_neg (by positivity) zero_le_one) (by positivity)
        _ = (n : ℝ) ^ (1 / (p + (d : ℝ))) := by ring
    calc Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1)
        ≤ Real.log ((n : ℝ) ^ (1 / (p + (d : ℝ)))) := Real.log_le_log (by positivity) hprod_le
      _ = (1 / (p + (d : ℝ))) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
  have hd0' : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbase_le : 1 + ∑ i : Fin d, (momentGridPt d n p ℓ i - 1) ≤
      (n : ℝ) ^ (1 / (p + (d : ℝ))) := by
    have hcoord_le : ∀ i : Fin d, momentGridPt d n p ℓ i - 1 ≤
        ((momentGridK0 d n p : ℝ) - 1) * momentGridM d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) := by
      intro i
      rw [momentGridPt_apply, momentGridCoord_def]
      have hlt' : (ℓ i : ℝ) + 1 ≤ (momentGridK0 d n p : ℝ) := by
        have : (ℓ i).val + 1 ≤ momentGridK0 d n p := (ℓ i).isLt
        exact_mod_cast this
      have hlog_le : Real.log (((ℓ i : ℝ) + 1) * Real.exp 1) ≤
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) :=
        Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])
      have h1 := mul_le_mul (by linarith : (ℓ i : ℝ) ≤ (momentGridK0 d n p : ℝ) - 1) hlog_le
        (le_trans zero_le_one (one_le_log_succ_mul_exp (ℓ i))) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ momentGridM d n p)
      linarith
    have hsum_le : 1 + ∑ i : Fin d, (momentGridPt d n p ℓ i - 1) ≤
        1 + (d : ℝ) * (((momentGridK0 d n p : ℝ) - 1) * momentGridM d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1)) := by
      have hs := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦ hcoord_le i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      linarith
    have h1_absorbs :
        1 + (d : ℝ) * (((momentGridK0 d n p : ℝ) - 1) * momentGridM d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1)) ≤
        (d : ℝ) * (momentGridK0 d n p : ℝ) * momentGridM d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) := by
      have hM1 : (1 : ℝ) ≤ momentGridM d n p := by linarith
      have hdm : (1 : ℝ) ≤ (d : ℝ) * momentGridM d n p := one_le_mul_of_one_le_of_one_le hd1 hM1
      have hterm : (1 : ℝ) ≤ (d : ℝ) * momentGridM d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) :=
        one_le_mul_of_one_le_of_one_le hdm hlog_k0e_ge1
      have hsub_eq : (d : ℝ) * (((momentGridK0 d n p : ℝ) - 1) * momentGridM d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1)) =
        (d : ℝ) * (momentGridK0 d n p : ℝ) * momentGridM d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) -
        (d : ℝ) * momentGridM d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) := by ring
      linarith
    have hlog_cancel : (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) *
        Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlogn_pos]
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log (n : ℝ))]
      rw [← Real.rpow_add hlogn_pos, show -(3 / 2 : ℝ) + 1 / 2 + 1 = 0 by ring, Real.rpow_zero]
    have hprod_bound :
        (d : ℝ) * (momentGridK0 d n p : ℝ) * momentGridM d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) ≤
        ((d : ℝ) / (p + (d : ℝ)) * momentGridC d p * Real.sqrt 40⁻¹) *
          (n : ℝ) ^ (1 / (p + (d : ℝ))) := by
      have ha := mul_le_mul_of_nonneg_left (momentGridK0_le d n p) hd0'
      have hb : (d : ℝ) * (momentGridK0 d n p : ℝ) * momentGridM d n p ≤
          (d : ℝ) * (Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + d)) *
            (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) *
            (momentGridC d p * Real.sqrt (Real.log (n : ℝ))) := by
        rw [← momentGridM_def]
        exact mul_le_mul_of_nonneg_right ha (by linarith)
      calc (d : ℝ) * (momentGridK0 d n p : ℝ) * momentGridM d n p *
              Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1)
          ≤ (d : ℝ) * (Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + d)) *
              (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) *
              (momentGridC d p * Real.sqrt (Real.log (n : ℝ))) *
              ((1 / (p + (d : ℝ))) * Real.log (n : ℝ)) :=
            mul_le_mul hb hlog_k0e_le (le_trans zero_le_one hlog_k0e_ge1)
              (by have := momentGridC_pos d hp; positivity)
        _ = ((d : ℝ) / (p + (d : ℝ)) * momentGridC d p * Real.sqrt 40⁻¹) *
              (n : ℝ) ^ (1 / (p + (d : ℝ))) *
              ((Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) *
                Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ)) := by ring
        _ = ((d : ℝ) / (p + (d : ℝ)) * momentGridC d p * Real.sqrt 40⁻¹) *
              (n : ℝ) ^ (1 / (p + (d : ℝ))) := by rw [hlog_cancel, mul_one]
    have hconst_le : (d : ℝ) / (p + (d : ℝ)) * momentGridC d p * Real.sqrt 40⁻¹ ≤ 1 := by
      have hdiv_le : (d : ℝ) / (p + (d : ℝ)) ≤ 1 := by rw [div_le_one hpd_pos]; linarith
      have h24_40 : Real.sqrt 24 * Real.sqrt 40⁻¹ ≤ 1 := by
        rw [← Real.sqrt_mul (by norm_num), Real.sqrt_le_one]; norm_num
      calc (d : ℝ) / (p + (d : ℝ)) * momentGridC d p * Real.sqrt 40⁻¹
          ≤ 1 * Real.sqrt 24 * Real.sqrt 40⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hdiv_le (momentGridC_le_sqrt_24 d hp)
                (momentGridC_pos d hp).le zero_le_one) (Real.sqrt_nonneg _)
        _ = Real.sqrt 24 * Real.sqrt 40⁻¹ := by ring
        _ ≤ 1 := h24_40
    calc 1 + ∑ i : Fin d, (momentGridPt d n p ℓ i - 1)
        ≤ (d : ℝ) * (momentGridK0 d n p : ℝ) * momentGridM d n p *
            Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) := hsum_le.trans h1_absorbs
      _ ≤ ((d : ℝ) / (p + (d : ℝ)) * momentGridC d p * Real.sqrt 40⁻¹) *
            (n : ℝ) ^ (1 / (p + (d : ℝ))) := hprod_bound
      _ ≤ 1 * (n : ℝ) ^ (1 / (p + (d : ℝ))) :=
          mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (n : ℝ) ^ (1 / (p + (d : ℝ))) := one_mul _
  have hw_ge : (n : ℝ)⁻¹ ≤ momentGridWeight d n p ℓ := by
    rw [momentGridWeight_def]
    have hpow := Real.rpow_le_rpow_of_nonpos
      (lt_of_lt_of_le zero_lt_one (one_le_momentGridBase d n p ℓ))
      hbase_le (neg_nonpos.mpr hpd_pos.le)
    have hn_inv : ((n : ℝ) ^ (1 / (p + (d : ℝ)))) ^ (-(p + (d : ℝ))) = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_mul hn_pos.le, mul_neg, one_div_mul_cancel hpd_pos.ne', Real.rpow_neg_one]
    linarith
  calc ((n : ℝ) * 2)⁻¹ = (1 / 2) * (n : ℝ)⁻¹ := by ring
    _ ≤ (1 / 2) * momentGridWeight d n p ℓ := mul_le_mul_of_nonneg_left hw_ge (by norm_num)
    _ < momentGridNormConst d n p * momentGridWeight d n p ℓ :=
        mul_lt_mul_of_pos_right hC (momentGridWeight_pos d n p ℓ)

end ThresholdAndAtomLowerBound

end Papers.arxiv_2012_00444
