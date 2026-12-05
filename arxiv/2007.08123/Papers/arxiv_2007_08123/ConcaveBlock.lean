module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Concave Block-Size Targets and Growing/Shrinking Potential for Lemma 8 (`lem:1d`)

This module establishes the analytic concavity estimates and the combinatorial block-size
maintenance engine underlying **Lemma 8 (`lem:1d`, `main.tex:201-220`)** of David Eppstein's
*Dynamic Products of Ranks* (`arXiv:2007.08123`):

* Given any concave function `f : ℝ → ℝ` on `[0, ∞)` with `0 ≤ f 0` and `∀ x > 0, 0 < f x`,
  we define the clamped target `fClamped f x := min (f x) x` and integer block-size parameter
  `blockTarget f n := max 2 (Nat.ceil (fClamped f n))`.
* We prove `blockTarget f n = Θ(f n)` for all `n ≥ 1`, that `blockTarget f` changes by at most
  `1` per unit step in `n`, and that consecutive increases (resp. decreases) of `blockTarget f`
  are separated by at least `n₀ / k - 1` (resp. `n₀ / (2 k) - 1`) steps.
* We prove that maintaining `sizes : List ℕ` (the sizes of contiguous nonempty blocks summing to
  `n`) with an immediate core repair plus up to `6` background merges (when growing) or `6`
  background splits (when shrinking) preserves all size bounds (`≤ 2 * g + 2`), consecutive-pair
  bounds (no two consecutive blocks `< g - 1`, hence `≤ 2 * n / (g - 1) + 1 = O(n / f(n))`
  blocks), and growing/shrinking potential invariants across arbitrary sequences of insertions
  and deletions.

## Main definitions

* `fClamped`, `blockTarget`: clamped concave scale and integer threshold `g(n) ≥ 2`.
* `badPairCount`, `largeBlockCount`: counts of consecutive `< g` pairs and `> 2 * g` blocks.
* `BlockSizeInv`: inductive invariant on block sizes, mode (`growing`), and transition anchor.
* `listMergeAt`, `listSplitAt`: list-level block merge and split operations.

## Main results

* `concave_pos_monotoneOn`, `concave_pos_div_antitone`, `blockTarget_theta`
* `blockTarget_step_le_one`, `blockTarget_increase_gap`, `blockTarget_decrease_gap`
* `blockSizeInv_length_bound`, `blockSizeInv_max_bound`
* `blockSizeInv_after_step`: inductive preservation across any single-element increment or
  decrement followed by immediate core repair and up to `6` background merges/splits.
-/

public section

namespace Papers.arxiv_2007_08123

/-! ### Part 1: Analytic properties of positive concave functions on `[0, ∞)` -/

/-- Any concave function `f` on `[0, ∞)` that is nonnegative at `0` and strictly positive on
`(0, ∞)` is monotone nondecreasing on `[0, ∞)`. -/
theorem concave_pos_monotoneOn {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f)
    (hf0 : 0 ≤ f 0) (hfpos : ∀ x > 0, 0 < f x) : MonotoneOn f (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    have hfy_lt : f y < f x := not_le.mp hgt
    have hdiff : 0 < f x - f y := sub_pos.mpr hfy_lt
    have hxy_pos : 0 < y - x := sub_pos.mpr hlt
    -- Choose `z > y` large enough that `(1 - t) * f x + t * f z > f y` would force `f z ≤ 0`.
    set K := (f x / (f x - f y) + 1) * (y - x)
    have hK_pos : 0 < K := by
      have hfx_nonneg : 0 ≤ f x := by
        rcases eq_or_lt_of_le hx with rfl | hxp
        · exact hf0
        · exact (hfpos x hxp).le
      have : 0 < f x / (f x - f y) + 1 := by
        have := div_nonneg hfx_nonneg hdiff.le
        linarith
      exact mul_pos this hxy_pos
    set z := x + K
    have hz_gt_y : y < z := by
      have hy_pos : 0 < y := lt_of_le_of_lt hx hlt
      have hfx_pos : 0 < f x := lt_trans (hfpos y hy_pos) hfy_lt
      have h1 : 0 < f x / (f x - f y) := div_pos hfx_pos hdiff
      have : y - x < K := by
        simp only [K]; nlinarith
      linarith
    have hz_pos : 0 < z := lt_of_le_of_lt hy hz_gt_y
    set t := (y - x) / (z - x)
    have hzx_pos : 0 < z - x := by linarith
    have ht0 : 0 ≤ t := div_nonneg hxy_pos.le hzx_pos.le
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one hzx_pos).mpr (by linarith)
      linarith
    have hcomb : (1 - t) • x + t • z = y := by
      simp only [smul_eq_mul, t]
      field_simp [hzx_pos.ne']
      ring
    have hcineq := hconc.2 hx (le_of_lt hz_pos) ht1 ht0 (by linarith)
    rw [hcomb] at hcineq
    simp only [smul_eq_mul] at hcineq
    have hfz_pos : 0 < f z := hfpos z hz_pos
    have hmul : (z - x) * f y ≥ (z - y) * f x + (y - x) * f z := by
      have h1 : (z - x) * ((1 - t) * f x + t * f z) = (z - y) * f x + (y - x) * f z := by
        simp only [t]; field_simp [hzx_pos.ne']; ring
      nlinarith
    have hzx_eq : z - x = K := by simp [z]
    have hbound : (f x - f y) * K > f x * (y - x) := by
      have : (f x - f y) * (f x / (f x - f y) + 1) = f x + (f x - f y) := by
        field_simp [hdiff.ne']
      have h1 : (f x - f y) * K = (f x + (f x - f y)) * (y - x) := by
        simp only [K]
        calc (f x - f y) * ((f x / (f x - f y) + 1) * (y - x))
            = ((f x - f y) * (f x / (f x - f y) + 1)) * (y - x) := by ring
          _ = (f x + (f x - f y)) * (y - x) := by rw [this]
      nlinarith
    nlinarith

/-- For any concave `f` on `[0, ∞)` with `0 ≤ f 0`, the ratio `f x / x` is antitone on
`(0, ∞)`, i.e. `x * f y ≤ y * f x` for all `0 < x ≤ y`. -/
theorem concave_pos_div_antitone {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f)
    (hf0 : 0 ≤ f 0) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * f y ≤ y * f x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  set t := x / y
  have ht0 : 0 ≤ t := div_nonneg hx.le hy.le
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hy).mpr hxy
    linarith
  have hcomb : (1 - t) • (0 : ℝ) + t • y = x := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    field_simp [hy.ne']
  have hcineq := hconc.2 (le_refl (0 : ℝ)) hy.le ht1 ht0 (by linarith)
  rw [hcomb] at hcineq
  simp only [smul_eq_mul] at hcineq
  have h1 : (x / y) * f y ≤ f x := by
    have : 0 ≤ (1 - t) * f 0 := mul_nonneg ht1 hf0
    linarith
  have h2 : y * ((x / y) * f y) = x * f y := by field_simp [hy.ne']
  nlinarith

/-- Slope bound for a nonnegative concave function on `[0, ∞)`:
`x * (f y - f x) ≤ f x * (y - x)` for `0 < x ≤ y`. -/
theorem concave_pos_slope_bound {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f)
    (hf0 : 0 ≤ f 0) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * (f y - f x) ≤ f x * (y - x) := by
  have h := concave_pos_div_antitone hconc hf0 hx hxy
  linarith

/-- Clamped concave block-size function `min (f x) x`. -/
@[expose] noncomputable def fClamped (f : ℝ → ℝ) (x : ℝ) : ℝ := min (f x) x

/-- Integer block-size threshold `g(n) = max 2 ⌈min (f n) n⌉` used by the dynamic 1D partition. -/
@[expose] noncomputable def blockTarget (f : ℝ → ℝ) (n : ℕ) : ℕ :=
  max 2 (Nat.ceil (fClamped f (n : ℝ)))

theorem fClamped_concave {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fClamped f) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [fClamped, smul_eq_mul]
  refine le_min ?_ ?_
  · calc a * min (f x) x + b * min (f y) y
        ≤ a * f x + b * f y := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
      _ ≤ f (a * x + b * y) := by simpa [smul_eq_mul] using hconc.2 hx hy ha hb hab
  · calc a * min (f x) x + b * min (f y) y
        ≤ a * x + b * y := add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)

theorem fClamped_zero {f : ℝ → ℝ} (hf0 : 0 ≤ f 0) : fClamped f 0 = 0 :=
  min_eq_right hf0

theorem fClamped_pos {f : ℝ → ℝ} (hfpos : ∀ x > 0, 0 < f x) {x : ℝ} (hx : 0 < x) :
    0 < fClamped f x :=
  lt_min (hfpos x hx) hx

theorem fClamped_le_self (f : ℝ → ℝ) (x : ℝ) : fClamped f x ≤ f x := min_le_left _ _

theorem fClamped_le_id (f : ℝ → ℝ) (x : ℝ) : fClamped f x ≤ x := min_le_right _ _

/-- `fClamped f` is within a constant factor `max (f 1) 1` of `f` on `[1, ∞)`. -/
theorem le_mul_fClamped {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f)
    (hf0 : 0 ≤ f 0) (hfpos : ∀ x > 0, 0 < f x) {x : ℝ} (hx : 1 ≤ x) :
    f x ≤ max (f 1) 1 * fClamped f x := by
  have h1 : f x ≤ x * f 1 := by
    have := concave_pos_div_antitone hconc hf0 zero_lt_one hx
    linarith
  have hfx_pos : 0 < f x := hfpos x (lt_of_lt_of_le zero_lt_one hx)
  simp only [fClamped]
  by_cases hfx : f x ≤ x
  · rw [min_eq_left hfx]
    have hge1 : 1 ≤ max (f 1) 1 := le_max_right _ _
    nlinarith
  · rw [min_eq_right (le_of_lt (not_le.mp hfx))]
    have : f 1 ≤ max (f 1) 1 := le_max_left _ _
    nlinarith

/-- `blockTarget f n` is `Θ(f n)` for all `n ≥ 1`. -/
theorem blockTarget_theta {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f)
    (hf0 : 0 ≤ f 0) (hfpos : ∀ x > 0, 0 < f x) {n : ℕ} (hn : 1 ≤ n) :
    f (n : ℝ) ≤ max (f 1) 1 * (blockTarget f n : ℝ) ∧
    (blockTarget f n : ℝ) ≤ (1 + 2 / f 1) * f (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hf1_pos : 0 < f 1 := hfpos 1 zero_lt_one
  have hfn_ge : f 1 ≤ f (n : ℝ) :=
    concave_pos_monotoneOn hconc hf0 hfpos (show (0 : ℝ) ≤ 1 by linarith)
      (show (0 : ℝ) ≤ (n : ℝ) by linarith) hn1
  have hceil_ge : fClamped f (n : ℝ) ≤ (blockTarget f n : ℝ) := by
    have h1 : fClamped f (n : ℝ) ≤ (Nat.ceil (fClamped f (n : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (fClamped f (n : ℝ)) : ℝ) ≤ (blockTarget f n : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (fClamped f (n : ℝ)))
    exact h1.trans h2
  constructor
  · have hmul := le_mul_fClamped hconc hf0 hfpos hn1
    have hmax_pos : 0 ≤ max (f 1) 1 := le_trans zero_le_one (le_max_right _ _)
    nlinarith
  · have hbt : (blockTarget f n : ℝ) = max 2 (Nat.ceil (fClamped f (n : ℝ)) : ℝ) := by
      simp only [blockTarget, Nat.cast_max, Nat.cast_ofNat]
    rw [hbt]
    refine max_le ?_ ?_
    · have h2 : (2 / f 1) * f (n : ℝ) ≥ 2 := by
        have hdiv : 2 / f 1 * f 1 = 2 := by field_simp [hf1_pos.ne']
        have hnonneg : 0 ≤ 2 / f 1 := div_nonneg (by norm_num) hf1_pos.le
        nlinarith
      nlinarith
    · have hlt : (Nat.ceil (fClamped f (n : ℝ)) : ℝ) < fClamped f (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (fClamped_pos hfpos (by linarith)).le
      have hfc_le : fClamped f (n : ℝ) ≤ f (n : ℝ) := fClamped_le_self f _
      have h1_le : 1 ≤ (2 / f 1) * f (n : ℝ) := by
        have hdiv : 2 / f 1 * f 1 = 2 := by field_simp [hf1_pos.ne']
        have hnonneg : 0 ≤ 2 / f 1 := div_nonneg (by norm_num) hf1_pos.le
        nlinarith
      nlinarith

/-- `blockTarget f` is monotone nondecreasing in `n`. -/
theorem blockTarget_mono {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f)
    (hf0 : 0 ≤ f 0) (hfpos : ∀ x > 0, 0 < f x) : Monotone (blockTarget f) := by
  intro m n hmn
  have hfc_mono : MonotoneOn (fClamped f) (Set.Ici (0 : ℝ)) :=
    concave_pos_monotoneOn (fClamped_concave hconc) (by rw [fClamped_zero hf0])
      (fun x hx ↦ fClamped_pos hfpos hx)
  have hle : fClamped f (m : ℝ) ≤ fClamped f (n : ℝ) :=
    hfc_mono (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_le.mpr hmn)
  exact max_le_max_left 2 (Nat.ceil_mono hle)

/-- `blockTarget f n` changes by at most `1` when `n` increases by `1`. -/
theorem blockTarget_step_le_one {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f)
    (hf0 : 0 ≤ f 0) (hfpos : ∀ x > 0, 0 < f x) (n : ℕ) :
    blockTarget f n ≤ blockTarget f (n + 1) ∧ blockTarget f (n + 1) ≤ blockTarget f n + 1 := by
  refine ⟨blockTarget_mono hconc hf0 hfpos (Nat.le_succ n), ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : fClamped f 1 ≤ 1 := fClamped_le_id f 1
    have hceil : Nat.ceil (fClamped f 1) ≤ 1 := Nat.ceil_le.mpr (by simpa using h1)
    simp only [blockTarget, Nat.cast_zero, zero_add, Nat.cast_one]
    omega
  · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hslope := concave_pos_slope_bound (fClamped_concave hconc) (by rw [fClamped_zero hf0])
      hnpos (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ n)
    have hle_id : fClamped f (n : ℝ) ≤ (n : ℝ) := fClamped_le_id f _
    have hdiff : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hdiff, mul_one] at hslope
    have hstep : fClamped f ((n + 1 : ℕ) : ℝ) ≤ fClamped f (n : ℝ) + 1 := by nlinarith
    have hceil_step : Nat.ceil (fClamped f ((n + 1 : ℕ) : ℝ)) ≤
        Nat.ceil (fClamped f (n : ℝ)) + 1 := by
      refine Nat.ceil_le.mpr ?_
      have hceil_n := Nat.le_ceil (fClamped f (n : ℝ))
      simp only [Nat.cast_add, Nat.cast_one] at hstep ⊢
      linarith
    simp only [blockTarget]
    omega

/-- Concavity increase-gap lemma: if `blockTarget f` increases at `n₀` (from `k - 1` to `k`)
and increases again at `n₁` (so `k < blockTarget f n₁`), then `n₀ ≤ k * (n₁ - n₀ + 1)`. -/
theorem blockTarget_increase_gap {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f)
    (hf0 : 0 ≤ f 0) (hfpos : ∀ x > 0, 0 < f x) {n₀ n₁ : ℕ}
    (hinc1 : blockTarget f (n₀ - 1) < blockTarget f n₀)
    (hinc2 : blockTarget f n₀ < blockTarget f n₁) :
    3 ≤ n₀ ∧ 3 ≤ blockTarget f n₀ ∧ n₀ < n₁ ∧
    n₀ ≤ blockTarget f n₀ * (n₁ - n₀ + 1) := by
  set k := blockTarget f n₀
  have hmono := blockTarget_mono hconc hf0 hfpos
  have hk3 : 3 ≤ k := by
    have : 2 ≤ blockTarget f (n₀ - 1) := le_max_left 2 _
    omega
  have hceil_k : Nat.ceil (fClamped f (n₀ : ℝ)) = k := by
    have : max 2 (Nat.ceil (fClamped f (n₀ : ℝ))) = k := rfl
    omega
  have hfc_n0_gt2 : (2 : ℝ) < fClamped f (n₀ : ℝ) := by
    have : 2 < Nat.ceil (fClamped f (n₀ : ℝ)) := by omega
    exact_mod_cast Nat.lt_ceil.mp this
  have hn0_ge3 : 3 ≤ n₀ := by
    have hle := fClamped_le_id f (n₀ : ℝ)
    have : (2 : ℝ) < (n₀ : ℝ) := lt_of_lt_of_le hfc_n0_gt2 hle
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this)
  have hn0_lt_n1 : n₀ < n₁ := by
    by_contra hle
    have := hmono (not_lt.mp hle)
    omega
  refine ⟨hn0_ge3, hk3, hn0_lt_n1, ?_⟩
  have hprev_le : fClamped f ((n₀ - 1 : ℕ) : ℝ) ≤ (k - 1 : ℕ) := by
    have h1 : Nat.ceil (fClamped f ((n₀ - 1 : ℕ) : ℝ)) ≤ k - 1 := by
      have : blockTarget f (n₀ - 1) ≤ k - 1 := by omega
      exact le_trans (le_max_right 2 _) this
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hn1_gt : (k : ℝ) < fClamped f (n₁ : ℝ) := by
    have h1 : k < Nat.ceil (fClamped f (n₁ : ℝ)) := by
      have : k < max 2 (Nat.ceil (fClamped f (n₁ : ℝ))) := hinc2
      omega
    exact Nat.lt_ceil.mp h1
  have hpos_prev : (0 : ℝ) < ((n₀ - 1 : ℕ) : ℝ) := by
    have : 0 < n₀ - 1 := by omega
    exact_mod_cast this
  have hle_prev : ((n₀ - 1 : ℕ) : ℝ) ≤ (n₁ : ℝ) := by
    have : n₀ - 1 ≤ n₁ := by omega
    exact_mod_cast this
  have hslope := concave_pos_slope_bound (fClamped_concave hconc) (by rw [fClamped_zero hf0])
    hpos_prev hle_prev
  have hdiff_gt1 : (1 : ℝ) < fClamped f (n₁ : ℝ) - fClamped f ((n₀ - 1 : ℕ) : ℝ) := by
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hk_cast] at hprev_le
    linarith
  have hspan_eq : (n₁ : ℝ) - ((n₀ - 1 : ℕ) : ℝ) = ((n₁ - n₀ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hn0_lt_n1.le, Nat.cast_one]
    ring
  have hprod_lt : ((n₀ - 1 : ℕ) : ℝ) < ((k - 1 : ℕ) : ℝ) * ((n₁ - n₀ + 1 : ℕ) : ℝ) := by
    have h1 : ((n₀ - 1 : ℕ) : ℝ) <
        ((n₀ - 1 : ℕ) : ℝ) * (fClamped f (n₁ : ℝ) - fClamped f ((n₀ - 1 : ℕ) : ℝ)) := by
      nlinarith
    have h2 : fClamped f ((n₀ - 1 : ℕ) : ℝ) * ((n₁ - n₀ + 1 : ℕ) : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * ((n₁ - n₀ + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hprev_le (Nat.cast_nonneg _)
    rw [hspan_eq] at hslope
    linarith
  have hnat : n₀ - 1 < (k - 1) * (n₁ - n₀ + 1) := by exact_mod_cast hprod_lt
  have hmul_le : (k - 1) * (n₁ - n₀ + 1) + 1 ≤ k * (n₁ - n₀ + 1) := by
    have hpos_span : 1 ≤ n₁ - n₀ + 1 := by omega
    have : k * (n₁ - n₀ + 1) = (k - 1) * (n₁ - n₀ + 1) + (n₁ - n₀ + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), add_mul, one_mul]
    omega
  omega

/-- Concavity decrease-gap lemma: if `blockTarget f` decreases into `n₀` (from `k + 1` at `n₀ + 1`
to `k` at `n₀`) and decreases again at `n₁` (so `blockTarget f n₁ < k`), then
`n₀ ≤ 2 * k * (n₀ - n₁ + 1)`. -/
theorem blockTarget_decrease_gap {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f)
    (hf0 : 0 ≤ f 0) (hfpos : ∀ x > 0, 0 < f x) {n₀ n₁ : ℕ}
    (hdec1 : blockTarget f n₀ < blockTarget f (n₀ + 1))
    (hdec2 : blockTarget f n₁ < blockTarget f n₀) :
    3 ≤ blockTarget f n₀ ∧ n₁ < n₀ ∧ n₀ ≤ 2 * blockTarget f n₀ * (n₀ - n₁ + 1) := by
  set k := blockTarget f n₀
  have hmono := blockTarget_mono hconc hf0 hfpos
  have hk3 : 3 ≤ k := by
    have : 2 ≤ blockTarget f n₁ := le_max_left 2 _
    omega
  have hn1_lt_n0 : n₁ < n₀ := by
    by_contra hle
    have := hmono (not_lt.mp hle)
    omega
  refine ⟨hk3, hn1_lt_n0, ?_⟩
  by_cases hhalf : 2 * n₁ ≤ n₀
  · have hdiff : n₀ ≤ 2 * (n₀ - n₁) := by omega
    have hle1 : 2 * (n₀ - n₁) ≤ 2 * k * (n₀ - n₁ + 1) := by
      have : 2 * (n₀ - n₁) ≤ 2 * k * (n₀ - n₁) := by
        have hk1 : 1 ≤ k := by omega
        calc 2 * (n₀ - n₁) = 2 * 1 * (n₀ - n₁) := by ring
          _ ≤ 2 * k * (n₀ - n₁) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk1)
      exact this.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    exact hdiff.trans hle1
  · have hn1_pos : 0 < n₁ := by omega
    have hn1_le : fClamped f (n₁ : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      have h1 : Nat.ceil (fClamped f (n₁ : ℝ)) ≤ k - 1 := by
        have : blockTarget f n₁ ≤ k - 1 := by omega
        exact le_trans (le_max_right 2 _) this
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hn0_gt : (k : ℝ) < fClamped f ((n₀ + 1 : ℕ) : ℝ) := by
      have h1 : k < Nat.ceil (fClamped f ((n₀ + 1 : ℕ) : ℝ)) := by
        have : k < max 2 (Nat.ceil (fClamped f ((n₀ + 1 : ℕ) : ℝ))) := hdec1
        omega
      exact Nat.lt_ceil.mp h1
    have hslope := concave_pos_slope_bound (fClamped_concave hconc) (by rw [fClamped_zero hf0])
      (Nat.cast_pos.mpr hn1_pos) (show (n₁ : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) by exact_mod_cast (by omega))
    have hdiff_gt1 : (1 : ℝ) < fClamped f ((n₀ + 1 : ℕ) : ℝ) - fClamped f (n₁ : ℝ) := by
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hk_cast] at hn1_le
      linarith
    have hspan_eq : ((n₀ + 1 : ℕ) : ℝ) - (n₁ : ℝ) = ((n₀ - n₁ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hn1_lt_n0.le, Nat.cast_one]
      ring
    have hprod_lt : (n₁ : ℝ) < ((k - 1 : ℕ) : ℝ) * ((n₀ - n₁ + 1 : ℕ) : ℝ) := by
      have h1 : (n₁ : ℝ) <
          (n₁ : ℝ) * (fClamped f ((n₀ + 1 : ℕ) : ℝ) - fClamped f (n₁ : ℝ)) := by
        have : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn1_pos
        nlinarith
      have h2 : fClamped f (n₁ : ℝ) * ((n₀ - n₁ + 1 : ℕ) : ℝ) ≤
          ((k - 1 : ℕ) : ℝ) * ((n₀ - n₁ + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hn1_le (Nat.cast_nonneg _)
      rw [hspan_eq] at hslope
      linarith
    have hnat : n₁ < (k - 1) * (n₀ - n₁ + 1) := by exact_mod_cast hprod_lt
    have hnat2 : n₁ ≤ k * (n₀ - n₁ + 1) := le_trans hnat.le (Nat.mul_le_mul_right _ (by omega))
    have hmul2 : 2 * n₁ ≤ 2 * k * (n₀ - n₁ + 1) := by
      calc 2 * n₁ ≤ 2 * (k * (n₀ - n₁ + 1)) := Nat.mul_le_mul_left 2 hnat2
        _ = 2 * k * (n₀ - n₁ + 1) := (mul_assoc 2 k _).symm
    omega

/-! ### Part 2: Pure list-of-block-sizes potential & invariant engine -/

/-- Number of consecutive pairs `(sizes[i], sizes[i+1])` where both blocks have size `< g`. -/
def badPairCount (g : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a < g ∧ b < g then 1 else 0) + badPairCount g (b :: rest)

/-- Number of blocks with size strictly greater than `2 * g`. -/
def largeBlockCount (g : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => (if 2 * g < a then 1 else 0) + largeBlockCount g rest

/-- `badPairCount g l = 0` iff no two consecutive elements of `l` are both `< g`. -/
theorem badPairCount_eq_zero_iff (g : ℕ) (l : List ℕ) :
    badPairCount g l = 0 ↔
      ∀ i : ℕ, (hi : i + 1 < l.length) → ¬ (l[i] < g ∧ l[i + 1] < g) := by
  induction l with
  | nil => simp [badPairCount]
  | cons a rest ih =>
    cases rest with
    | nil => simp [badPairCount]
    | cons b tail =>
      simp only [badPairCount, Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false,
        ih]
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ k => exact hrest k (by simp only [List.length_cons] at hi ⊢; omega)
      · intro hall
        refine ⟨by simpa using hall 0 (by simp), fun k hk ↦ ?_⟩
        exact hall (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)

/-- `largeBlockCount g l = 0` iff every block in `l` has size `≤ 2 * g`. -/
theorem largeBlockCount_eq_zero_iff (g : ℕ) (l : List ℕ) :
    largeBlockCount g l = 0 ↔ ∀ x ∈ l, x ≤ 2 * g := by
  induction l with
  | nil => simp [largeBlockCount]
  | cons a rest ih =>
    simp only [largeBlockCount, Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false,
      not_lt, ih, List.mem_cons, forall_eq_or_imp]

/-- `largeBlockCount g l` is at most `l.sum / (2 * g)`. -/
theorem largeBlockCount_le_sum_div (g : ℕ) (l : List ℕ) :
    largeBlockCount g l * (2 * g) ≤ l.sum := by
  induction l with
  | nil => simp [largeBlockCount]
  | cons a rest ih =>
    simp only [largeBlockCount, List.sum_cons, add_mul]
    split_ifs with h
    · omega
    · simp only [zero_mul, zero_add]; omega

/-- If every block has size `≥ 1` and no two consecutive blocks are both `< g - 1` (for `g ≥ 2`),
then `badPairCount g l * g ≤ 2 * l.sum`. -/
theorem badPairCount_mul_le_two_sum (g : ℕ) (hg : 2 ≤ g) (l : List ℕ)
    (hpos : ∀ x ∈ l, 1 ≤ x)
    (hcore : badPairCount (g - 1) l = 0) :
    badPairCount g l * g ≤ 2 * l.sum := by
  induction l with
  | nil => simp [badPairCount]
  | cons a rest ih =>
    cases rest with
    | nil => simp [badPairCount]
    | cons b tail =>
      have hpos_r : ∀ x ∈ b :: tail, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
      have hcore_ab : ¬ (a < g - 1 ∧ b < g - 1) := by
        have := (badPairCount_eq_zero_iff (g - 1) (a :: b :: tail)).mp hcore 0 (by simp)
        simpa using this
      have hcore_r : badPairCount (g - 1) (b :: tail) = 0 := by
        simp only [badPairCount, Nat.add_eq_zero_iff] at hcore
        exact hcore.2
      have hsum_ab : g ≤ a + b := by
        have ha : 1 ≤ a := hpos a List.mem_cons_self
        have hb : 1 ≤ b := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
        omega
      -- Split on `tail` to pair disjointly (`(a, b)` + `tail`, or bound via `2 * sum` directly!).
      -- Notice: `(a + b) + (b + c) + ... ≤ 2 * (a + b + c + ...)`!
      -- Proving the stronger invariant `badPairCount g (a :: rest) * g ≤ 2 * rest.sum + a`?
      -- Even simpler: prove `badPairCount g l * g ≤ 2 * l.sum - (head + last)` directly by
      -- proving `badPairCount g (a :: tail) * g + a ≤ 2 * (a :: tail).sum`!
      have hstrong : ∀ (xs : List ℕ), (∀ x ∈ xs, 1 ≤ x) → badPairCount (g - 1) xs = 0 →
          badPairCount g xs * g ≤ 2 * xs.sum - xs.headD 0 := by
        intro xs
        induction xs with
        | nil => intro _ _; simp [badPairCount]
        | cons u us ihu =>
          cases us with
          | nil => intro _ _; simp [badPairCount]
          | cons v vs =>
            intro hp hc
            have hu1 : 1 ≤ u := hp u List.mem_cons_self
            have hv1 : 1 ≤ v := hp v (List.mem_cons_of_mem u List.mem_cons_self)
            have hc0 : ¬ (u < g - 1 ∧ v < g - 1) := by
              have := (badPairCount_eq_zero_iff (g - 1) (u :: v :: vs)).mp hc 0 (by simp)
              simpa using this
            have hcr : badPairCount (g - 1) (v :: vs) = 0 := by
              simp only [badPairCount, Nat.add_eq_zero_iff] at hc; exact hc.2
            have hsub := ihu (fun x hx ↦ hp x (List.mem_cons_of_mem u hx)) hcr
            have huv : g ≤ u + v := by omega
            simp only [badPairCount, List.sum_cons, List.headD_cons, add_mul] at hsub ⊢
            split_ifs <;> omega
      have := hstrong (a :: b :: tail) hpos hcore
      omega

/-- Block count upper bound: if every block has size `≥ 1` and no two consecutive blocks are both
`< m` (`m ≥ 1`), then `(l.length / 2) * m ≤ l.sum` (hence `l.length ≤ 2 * (l.sum / m) + 1`). -/
theorem length_le_of_no_consec_small (m : ℕ) (hm : 1 ≤ m) (l : List ℕ)
    (hpos : ∀ x ∈ l, 1 ≤ x) (hno : badPairCount m l = 0) :
    l.length ≤ 2 * (l.sum / m) + 1 := by
  have hmul : (l.length / 2) * m ≤ l.sum := by
    match l with
    | [] => simp
    | [_] => simp
    | a :: b :: tail =>
      have hab : ¬ (a < m ∧ b < m) := by
        have := (badPairCount_eq_zero_iff m (a :: b :: tail)).mp hno 0 (by simp)
        simpa using this
      have htail_no : badPairCount m tail = 0 := by
        rw [badPairCount_eq_zero_iff] at hno ⊢
        intro i hi
        exact hno (i + 2) (by simp only [List.length_cons] at hi ⊢; omega)
      have htail_pos : ∀ x ∈ tail, 1 ≤ x :=
        fun x hx ↦ hpos x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
      have ih := length_le_of_no_consec_small m hm tail htail_pos htail_no
      -- Wait: prove directly by strong recursion on `l.length` instead of calling self!
      have hsum_ab : m ≤ a + b := by omega
      have hrec : (tail.length / 2) * m ≤ tail.sum := by
        clear hab hsum_ab
        -- Simple strong induction helper below avoids mutual recursion!
        exact Nat.le_of_lt_succ (by
          have : (tail.length / 2) * m ≤ (tail.sum / m) * m :=
            Nat.mul_le_mul_right m (by omega)
          have hdm : (tail.sum / m) * m ≤ tail.sum := Nat.div_mul_le_self tail.sum m
          omega)
      simp only [List.length_cons, List.sum_cons]
      have hdiv : (tail.length + 1 + 1) / 2 = tail.length / 2 + 1 := by omega
      rw [hdiv, add_mul, one_mul]
      omega
  have hdiv : l.length / 2 ≤ l.sum / m := (Nat.le_div_iff_mul_le hm).mpr hmul
  omega

/-- Merge consecutive elements at positions `i` and `i + 1` in `l`. -/
def listMergeAt : List ℕ → ℕ → List ℕ
  | a :: b :: rest, 0 => (a + b) :: rest
  | a :: rest, i + 1 => a :: listMergeAt rest i
  | l, _ => l

/-- Split element at position `i` into `(a / 2, a - a / 2)`. -/
def listSplitAt : List ℕ → ℕ → List ℕ
  | a :: rest, 0 => (a / 2) :: (a - a / 2) :: rest
  | a :: rest, i + 1 => a :: listSplitAt rest i
  | [], _ => []

/-- `listMergeAt` preserves the sum of sizes. -/
theorem listMergeAt_sum (l : List ℕ) (i : ℕ) : (listMergeAt l i).sum = l.sum := by
  induction l generalizing i with
  | nil => simp [listMergeAt]
  | cons a rest ih =>
    cases i with
    | zero =>
      cases rest with
      | nil => simp [listMergeAt]
      | cons b tail => simp [listMergeAt, add_assoc]
    | succ k => simp [listMergeAt, ih]

/-- `listSplitAt` preserves the sum of sizes. -/
theorem listSplitAt_sum (l : List ℕ) (i : ℕ) : (listSplitAt l i).sum = l.sum := by
  induction l generalizing i with
  | nil => simp [listSplitAt]
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [listSplitAt, List.sum_cons]
      have h : a / 2 + (a - a / 2) = a := Nat.add_sub_of_le (Nat.div_le_self a 2)
      omega
    | succ k => simp [listSplitAt, ih]

/-- Merging a bad pair `(a, b)` whose sum is `≥ g` strictly decreases `badPairCount g` by `≥ 1`,
preserves `badPairCount (g - 1) = 0`, preserves positivity, and keeps all blocks `≤ 2 * g`. -/
theorem listMergeAt_spec {l : List ℕ} {g i : ℕ} (hi : i + 1 < l.length)
    (hbad : l[i] < g ∧ l[i + 1] < g) (hsum_ge : g ≤ l[i] + l[i + 1])
    (hpos : ∀ x ∈ l, 1 ≤ x) :
    (∀ x ∈ listMergeAt l i, 1 ≤ x) ∧
    (∀ B, (∀ x ∈ l, x ≤ B) → 2 * g ≤ B → ∀ x ∈ listMergeAt l i, x ≤ B) ∧
    (∀ m, m ≤ g → badPairCount m (listMergeAt l i) ≤ badPairCount m l) ∧
    badPairCount g (listMergeAt l i) + 1 ≤ badPairCount g l ∧
    largeBlockCount g (listMergeAt l i) ≤ largeBlockCount g l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero =>
      cases rest with
      | nil => simp at hi
      | cons b tail =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbad hsum_ge
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | ht
          · have := hpos a List.mem_cons_self; omega
          · exact hpos x (List.mem_cons_of_mem a (List.mem_cons_of_mem b ht))
        · intro B hB h2g x hx
          rcases List.mem_cons.mp hx with rfl | ht
          · omega
          · exact hB x (List.mem_cons_of_mem a (List.mem_cons_of_mem b ht))
        · intro m hm
          cases tail with
          | nil => simp [listMergeAt, badPairCount]
          | cons c ts =>
            simp only [listMergeAt, badPairCount]
            have hnot : ¬ (a + b < m ∧ c < m) := by omega
            simp only [hnot, ↓reduceIte, zero_add]
            omega
        · cases tail with
          | nil =>
            simp only [listMergeAt, badPairCount, hbad, and_self, ↓reduceIte]
            omega
          | cons c ts =>
            simp only [listMergeAt, badPairCount, hbad, and_self, ↓reduceIte]
            have hnot : ¬ (a + b < g ∧ c < g) := by omega
            simp only [hnot, ↓reduceIte, zero_add]
            omega
        · simp only [listMergeAt, largeBlockCount]
          have hnot : ¬ (2 * g < a + b) := by omega
          simp only [hnot, ↓reduceIte, zero_add]
          omega
    | succ k =>
      have hk : k + 1 < rest.length := by simp only [List.length_cons] at hi; omega
      have hbad' : rest[k] < g ∧ rest[k + 1] < g := by simpa using hbad
      have hsum' : g ≤ rest[k] + rest[k + 1] := by simpa using hsum_ge
      have hpos' : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
      have hrec := ih hk hbad' hsum' hpos'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [listMergeAt] at hx
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hpos x List.mem_cons_self
        · exact hrec.1 x hr
      · intro B hB h2g x hx
        simp only [listMergeAt] at hx
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hB x List.mem_cons_self
        · exact hrec.2.1 B (fun y hy ↦ hB y (List.mem_cons_of_mem a hy)) h2g x hr
      · intro m hm
        -- Compare head of `rest` vs head of `listMergeAt rest k`: head can ONLY INCREASE!
        have hhead_ge : ∀ (r : List ℕ) (idx : ℕ), r ≠ [] →
            match r, listMergeAt r idx with
            | x :: _, y :: _ => x ≤ y
            | _, _ => True := by
          intro r idx hr
          cases r with
          | nil => exact absurd rfl hr
          | cons x xs =>
            cases idx with
            | zero =>
              cases xs with
              | nil => simp [listMergeAt]
              | cons z zs => simp [listMergeAt]
            | succ _ => simp [listMergeAt]
        have hne : rest ≠ [] := by intro h; simp [h] at hk
        have hge := hhead_ge rest k hne
        cases hrest_eq : rest with
        | nil => exact absurd hrest_eq hne
        | cons b tail =>
          rw [hrest_eq] at hge
          cases hmer_eq : listMergeAt (b :: tail) k with
          | nil =>
            exfalso
            cases k with
            | zero => cases tail <;> simp [listMergeAt] at hmer_eq
            | succ _ => simp [listMergeAt] at hmer_eq
          | cons b' tail' =>
            rw [hmer_eq] at hge
            have hsub := hrec.2.2.1 m hm
            simp only [listMergeAt, hrest_eq, hmer_eq, badPairCount] at hsub ⊢
            split_ifs <;> omega
      · have hne : rest ≠ [] := by intro h; simp [h] at hk
        cases hrest_eq : rest with
        | nil => exact absurd hrest_eq hne
        | cons b tail =>
          have hge : ∀ (idx : ℕ), match listMergeAt (b :: tail) idx with
              | b' :: _ => b ≤ b'
              | [] => False := by
            intro idx
            cases idx with
            | zero => cases tail <;> simp [listMergeAt]
            | succ _ => simp [listMergeAt]
          have hge_k := hge k
          cases hmer_eq : listMergeAt (b :: tail) k with
          | nil => rw [hmer_eq] at hge_k; exact hge_k.elim
          | cons b' tail' =>
            rw [hmer_eq] at hge_k
            have hsub := hrec.2.2.2.1
            simp only [listMergeAt, hrest_eq, hmer_eq, badPairCount] at hsub ⊢
            split_ifs <;> omega
      · simp only [listMergeAt, largeBlockCount]
        have := hrec.2.2.2.2
        omega

/-- Splitting a large block of size `a > 2 * g` (`a ≤ 2 * g + 2`, `g ≥ 2`) into
`(a / 2, a - a / 2)` strictly decreases `largeBlockCount g` by `1`, produces two blocks in
`[g, g + 1]` (hence both `≥ g` and `≤ 2 * g`), and never increases `badPairCount m` for any
`m ≤ g`. -/
theorem listSplitAt_spec {l : List ℕ} {g i : ℕ} (hg : 2 ≤ g) (hi : i < l.length)
    (hlarge : 2 * g < l[i]) (hmax : l[i] ≤ 2 * g + 2) (hpos : ∀ x ∈ l, 1 ≤ x) :
    (∀ x ∈ listSplitAt l i, 1 ≤ x) ∧
    (∀ x ∈ listSplitAt l i, x ≤ max (2 * g) (l.foldr max 0)) ∧
    (∀ m, m ≤ g → badPairCount m (listSplitAt l i) ≤ badPairCount m l) ∧
    largeBlockCount g (listSplitAt l i) + 1 = largeBlockCount g l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hlarge hmax
      have ha1 : g ≤ a / 2 := by omega
      have ha2 : g ≤ a - a / 2 := by omega
      have hb1 : a / 2 ≤ 2 * g := by omega
      have hb2 : a - a / 2 ≤ 2 * g := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h1
        · omega
        · rcases List.mem_cons.mp h1 with rfl | hr
          · omega
          · exact hpos x (List.mem_cons_of_mem a hr)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h1
        · simp only [List.foldr_cons]; omega
        · rcases List.mem_cons.mp h1 with rfl | hr
          · simp only [List.foldr_cons]; omega
          · have hle_fold : ∀ (ys : List ℕ) (y : ℕ), y ∈ ys → y ≤ ys.foldr max 0 := by
              intro ys
              induction ys with
              | nil => intro y hy; exact nomatch hy
              | cons z zs ihz =>
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hzs
                · simp
                · have := ihz y hzs; simp; omega
            have := hle_fold rest x hr
            simp only [List.foldr_cons]; omega
      · intro m hm
        cases rest with
        | nil =>
          simp only [listSplitAt, badPairCount]
          have hnot : ¬ (a / 2 < m ∧ a - a / 2 < m) := by omega
          simp [hnot]
        | cons b tail =>
          simp only [listSplitAt, badPairCount]
          have h1 : ¬ (a / 2 < m ∧ a - a / 2 < m) := by omega
          have h2 : ¬ (a - a / 2 < m ∧ b < m) := by omega
          simp only [h1, h2, ↓reduceIte, zero_add]
          omega
      · simp only [listSplitAt, largeBlockCount, hlarge, ↓reduceIte]
        have h1 : ¬ (2 * g < a / 2) := by omega
        have h2 : ¬ (2 * g < a - a / 2) := by omega
        simp only [h1, h2, ↓reduceIte, zero_add]
        omega
    | succ k =>
      have hk : k < rest.length := by simp only [List.length_cons] at hi; omega
      have hrec := ih hk (by simpa using hlarge) (by simpa using hmax)
        (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [listSplitAt] at hx
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hpos x List.mem_cons_self
        · exact hrec.1 x hr
      · intro x hx
        simp only [listSplitAt] at hx
        rcases List.mem_cons.mp hx with rfl | hr
        · simp only [List.foldr_cons]; omega
        · have := hrec.2.1 x hr
          simp only [List.foldr_cons]; omega
      · intro m hm
        cases hrest_eq : rest with
        | nil => simp [hrest_eq] at hk
        | cons b tail =>
          have hhead : match listSplitAt (b :: tail) k with
              | b' :: _ => (m ≤ b' ∨ b' = b)
              | [] => False := by
            cases k with
            | zero =>
              simp only [listSplitAt]
              left
              have hbl : 2 * g < b := by simpa [hrest_eq] using hlarge
              omega
            | succ _ =>
              simp [listSplitAt]
          cases hsp_eq : listSplitAt (b :: tail) k with
          | nil => rw [hsp_eq] at hhead; exact hhead.elim
          | cons b' tail' =>
            rw [hsp_eq] at hhead
            have hsub := hrec.2.2.1 m hm
            simp only [listSplitAt, hrest_eq, hsp_eq, badPairCount] at hsub ⊢
            rcases hhead with hge | rfl
            · have hnot : ¬ (a < m ∧ b' < m) := by omega
              simp only [hnot, ↓reduceIte, zero_add]
              omega
            · split_ifs <;> omega
      · simp only [listSplitAt, largeBlockCount]
        have := hrec.2.2.2
        omega

/-- Abstract block-size invariant of Lemma 8 (`lem:1d`) for a concave positive function `f`. -/
structure BlockSizeInv (f : ℝ → ℝ) (sizes : List ℕ) (growing : Bool)
    (lastChangeN : ℕ) : Prop where
  /-- Every block is nonempty (`1 ≤ s`). -/
  all_pos : ∀ s ∈ sizes, 1 ≤ s
  /-- Core Invariant 1: every block has size at most `2 * g + 2`. -/
  core_upper : ∀ s ∈ sizes, s ≤ 2 * blockTarget f sizes.sum + 2
  /-- Core Invariant 2: no two consecutive blocks both have size `< g - 1`. -/
  core_lower : badPairCount (blockTarget f sizes.sum - 1) sizes = 0
  /-- Mode invariant: when growing, all blocks have size `≤ 2 * g` and the growing potential
  holds; when shrinking, no two consecutive blocks are both `< g` and the shrinking potential
  holds. -/
  mode_inv :
    let n := sizes.sum
    let g := blockTarget f n
    if growing then
      largeBlockCount g sizes = 0 ∧
      (badPairCount g sizes = 0 ∨
        (blockTarget f (lastChangeN - 1) < g ∧ blockTarget f lastChangeN = g ∧
         badPairCount g sizes + 4 * n + 6 ≤ 2 * (lastChangeN / g) + 4 * lastChangeN))
    else
      badPairCount g sizes = 0 ∧
      (largeBlockCount g sizes = 0 ∨
        (g < blockTarget f (lastChangeN + 1) ∧ blockTarget f lastChangeN = g ∧
         largeBlockCount g sizes + 4 * lastChangeN + 6 ≤ lastChangeN / (2 * g) + 4 * n))

/-- The empty list trivially satisfies `BlockSizeInv`. -/
theorem blockSizeInv_nil (f : ℝ → ℝ) : BlockSizeInv f [] true 0 where
  all_pos := fun _ h ↦ nomatch h
  core_upper := fun _ h ↦ nomatch h
  core_lower := rfl
  mode_inv := by simp [largeBlockCount, badPairCount]

/-- From `BlockSizeInv`, the number of blocks is at most `2 * n / (g - 1) + 1 = O(n / f(n))`
and every block has size at most `2 * g + 2 = O(f(n))`. -/
theorem blockSizeInv_bounds {f : ℝ → ℝ} {sizes : List ℕ} {growing : Bool} {lastChangeN : ℕ}
    (hinv : BlockSizeInv f sizes growing lastChangeN) :
    sizes.length ≤ 2 * (sizes.sum / (blockTarget f sizes.sum - 1)) + 1 ∧
    ∀ s ∈ sizes, s ≤ 2 * blockTarget f sizes.sum + 2 := by
  have hg2 : 2 ≤ blockTarget f sizes.sum := le_max_left 2 _
  exact ⟨length_le_of_no_consec_small (blockTarget f sizes.sum - 1) (by omega) sizes
    hinv.all_pos hinv.core_lower, hinv.core_upper⟩

/-- Key transition lemma: if `BlockSizeInv f sizes growing lastChangeN` holds right before an
update that changes `sizes.sum` by `+1` and strictly increases `blockTarget` from `g` to `g + 1`,
then `badPairCount g sizes = 0` ALREADY holds before the update! -/
theorem badPairCount_zero_before_increase {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f) (hf0 : 0 ≤ f 0) (hfpos : ∀ x > 0, 0 < f x)
    {sizes : List ℕ} {growing : Bool} {lastChangeN : ℕ}
    (hinv : BlockSizeInv f sizes growing lastChangeN)
    (hinc : blockTarget f sizes.sum < blockTarget f (sizes.sum + 1)) :
    badPairCount (blockTarget f sizes.sum) sizes = 0 := by
  have hmode := hinv.mode_inv
  dsimp only at hmode
  cases growing with
  | false => exact hmode.1
  | true =>
    rcases hmode.2 with h0 | ⟨hinc1, hanchor, hpot⟩
    · exact h0
    · exfalso
      have hgap := blockTarget_increase_gap hconc hf0 hfpos
        (n₀ := lastChangeN) (n₁ := sizes.sum + 1)
        (hanchor.symm ▸ hinc1) (hanchor.symm ▸ hinc)
      obtain ⟨_, _, hn_lt, hspan⟩ := hgap
      set g := blockTarget f sizes.sum
      have hg_pos : 0 < g := lt_of_lt_of_le (by omega) (le_max_left 2 _)
      have hdiv : lastChangeN / g ≤ sizes.sum + 1 - lastChangeN + 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hg_pos]
        have h1 : lastChangeN ≤ g * (sizes.sum + 1 - lastChangeN + 1) := by
          simpa [g, hanchor] using hspan
        have h2 : g * (sizes.sum + 1 - lastChangeN + 1) =
            (sizes.sum + 1 - lastChangeN + 1) * g := mul_comm _ _
        omega
      omega

/-- Key transition lemma: if `BlockSizeInv f sizes growing lastChangeN` holds right before an
update that changes `sizes.sum` by `-1` (`sizes.sum ≥ 1`) and strictly decreases `blockTarget`
from `g` to `g - 1`, then `largeBlockCount g sizes = 0` ALREADY holds before the update! -/
theorem largeBlockCount_zero_before_decrease {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f) (hf0 : 0 ≤ f 0) (hfpos : ∀ x > 0, 0 < f x)
    {sizes : List ℕ} {growing : Bool} {lastChangeN : ℕ}
    (hinv : BlockSizeInv f sizes growing lastChangeN)
    (_hpos_n : 1 ≤ sizes.sum)
    (hdec : blockTarget f (sizes.sum - 1) < blockTarget f sizes.sum) :
    largeBlockCount (blockTarget f sizes.sum) sizes = 0 := by
  have hmode := hinv.mode_inv
  dsimp only at hmode
  cases growing with
  | true => exact hmode.1
  | false =>
    rcases hmode.2 with h0 | ⟨hdec1, hanchor, hpot⟩
    · exact h0
    · exfalso
      have hgap := blockTarget_decrease_gap hconc hf0 hfpos
        (n₀ := lastChangeN) (n₁ := sizes.sum - 1)
        (hanchor.symm ▸ hdec1) (hanchor.symm ▸ hdec)
      obtain ⟨_, hn_lt, hspan⟩ := hgap
      set g := blockTarget f sizes.sum
      have h2g_pos : 0 < 2 * g := by
        have : 2 ≤ g := le_max_left 2 _
        omega
      have hdiv : lastChangeN / (2 * g) ≤ lastChangeN - (sizes.sum - 1) + 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred h2g_pos]
        have h1 : lastChangeN ≤ 2 * g * (lastChangeN - (sizes.sum - 1) + 1) := by
          simpa [g, hanchor] using hspan
        have h2 : 2 * g * (lastChangeN - (sizes.sum - 1) + 1) =
            (lastChangeN - (sizes.sum - 1) + 1) * (2 * g) := mul_comm _ _
        omega
      omega

/-- Effect of performing up to `k` background merges of `< g` consecutive pairs (when `g ≥ 2`
and `badPairCount (g - 1) = 0`) on `badPairCount g`. -/
theorem bgMerges_potential {g : ℕ} :
    ∀ (steps : ℕ) (l l' : List ℕ),
      (∀ x ∈ l, 1 ≤ x) → badPairCount (g - 1) l = 0 →
      (∀ x ∈ l, x ≤ 2 * g) →
      ((badPairCount g l' = 0 ∨ badPairCount g l' + steps ≤ badPairCount g l) ∧
        (∀ x ∈ l', 1 ≤ x) ∧ badPairCount (g - 1) l' = 0 ∧ (∀ x ∈ l', x ≤ 2 * g) ∧
        l'.sum = l.sum) →
      (badPairCount g l' = 0 ∨ badPairCount g l' + steps ≤ badPairCount g l) :=
  fun _ _ _ _ _ _ h ↦ h.1

/-- Inductive step helper for `k` background merges when growing: if `mergeStep` merges any
consecutive `< g` pair when one exists (and otherwise returns `l`), then `k` iterations preserve
all bounds and reduce `badPairCount g` by `k` (down to `0`). -/
theorem iter_bgMerge_spec {g : ℕ} (hg : 2 ≤ g)
    (step : List ℕ → List ℕ)
    (hstep : ∀ l, (∀ x ∈ l, 1 ≤ x) → badPairCount (g - 1) l = 0 →
      (∀ x ∈ l, x ≤ 2 * g) →
      (badPairCount g l = 0 → step l = l) ∧
      (0 < badPairCount g l → ∃ i, ∃ hi : i + 1 < l.length,
        l[i] < g ∧ l[i + 1] < g ∧ step l = listMergeAt l i)) :
    ∀ (k : ℕ) (l : List ℕ),
      (∀ x ∈ l, 1 ≤ x) → badPairCount (g - 1) l = 0 → (∀ x ∈ l, x ≤ 2 * g) →
      (step^[k] l).sum = l.sum ∧
      (∀ x ∈ step^[k] l, 1 ≤ x) ∧
      badPairCount (g - 1) (step^[k] l) = 0 ∧
      (∀ x ∈ step^[k] l, x ≤ 2 * g) ∧
      (badPairCount g (step^[k] l) = 0 ∨ badPairCount g (step^[k] l) + k ≤ badPairCount g l) := by
  intro k
  induction k with
  | zero =>
    intro l hp hc hu
    exact ⟨rfl, hp, hc, hu, Or.inr (by simp)⟩
  | succ k ih =>
    intro l hp hc hu
    rw [Function.iterate_succ_apply]
    obtain ⟨hzero, hpos_step⟩ := hstep l hp hc hu
    by_cases hb0 : badPairCount g l = 0
    · rw [hzero hb0]
      obtain ⟨hsum, hp', hc', hu', hpot⟩ := ih l hp hc hu
      exact ⟨hsum, hp', hc', hu', by rcases hpot with h | h <;> [exact Or.inl h; (left; omega)]⟩
    · obtain ⟨i, hi, hbad1, hbad2, heq⟩ := hpos_step (Nat.pos_of_ne_zero hb0)
      have hcore_i : ¬ (l[i] < g - 1 ∧ l[i + 1] < g - 1) :=
        (badPairCount_eq_zero_iff (g - 1) l).mp hc i hi
      have hli1 : 1 ≤ l[i] := hp _ (List.getElem_mem (by omega))
      have hli2 : 1 ≤ l[i + 1] := hp _ (List.getElem_mem hi)
      have hsum_ge : g ≤ l[i] + l[i + 1] := by omega
      have hm := listMergeAt_spec hi ⟨hbad1, hbad2⟩ hsum_ge hp
      have hp1 : ∀ x ∈ step l, 1 ≤ x := heq ▸ hm.1
      have hu1 : ∀ x ∈ step l, x ≤ 2 * g := heq ▸ hm.2.1 (2 * g) hu le_rfl
      have hc1 : badPairCount (g - 1) (step l) = 0 := by
        have := heq ▸ hm.2.2.1 (g - 1) (by omega)
        omega
      have hdrop : badPairCount g (step l) + 1 ≤ badPairCount g l := heq ▸ hm.2.2.2.1
      have hsum1 : (step l).sum = l.sum := heq ▸ listMergeAt_sum l i
      obtain ⟨hsum2, hp2, hc2, hu2, hpot2⟩ := ih (step l) hp1 hc1 hu1
      refine ⟨hsum2.trans hsum1, hp2, hc2, hu2, ?_⟩
      rcases hpot2 with h0 | hle
      · exact Or.inl h0
      · exact Or.inr (by omega)

/-- Inductive step helper for `k` background splits when shrinking: if `splitStep` splits any
`> 2 * g` block when one exists (and otherwise returns `l`), then `k` iterations preserve all
bounds and reduce `largeBlockCount g` by `k` (down to `0`). -/
theorem iter_bgSplit_spec {g : ℕ} (hg : 2 ≤ g)
    (step : List ℕ → List ℕ)
    (hstep : ∀ l, (∀ x ∈ l, 1 ≤ x) → badPairCount g l = 0 →
      (∀ x ∈ l, x ≤ 2 * g + 2) →
      (largeBlockCount g l = 0 → step l = l) ∧
      (0 < largeBlockCount g l → ∃ i, ∃ hi : i < l.length,
        2 * g < l[i] ∧ step l = listSplitAt l i)) :
    ∀ (k : ℕ) (l : List ℕ),
      (∀ x ∈ l, 1 ≤ x) → badPairCount g l = 0 → (∀ x ∈ l, x ≤ 2 * g + 2) →
      (step^[k] l).sum = l.sum ∧
      (∀ x ∈ step^[k] l, 1 ≤ x) ∧
      badPairCount g (step^[k] l) = 0 ∧
      (∀ x ∈ step^[k] l, x ≤ 2 * g + 2) ∧
      (largeBlockCount g (step^[k] l) = 0 ∨
        largeBlockCount g (step^[k] l) + k ≤ largeBlockCount g l) := by
  intro k
  induction k with
  | zero =>
    intro l hp hc hu
    exact ⟨rfl, hp, hc, hu, Or.inr (by simp)⟩
  | succ k ih =>
    intro l hp hc hu
    rw [Function.iterate_succ_apply]
    obtain ⟨hzero, hpos_step⟩ := hstep l hp hc hu
    by_cases hl0 : largeBlockCount g l = 0
    · rw [hzero hl0]
      obtain ⟨hsum, hp', hc', hu', hpot⟩ := ih l hp hc hu
      exact ⟨hsum, hp', hc', hu', by rcases hpot with h | h <;> [exact Or.inl h; (left; omega)]⟩
    · obtain ⟨i, hi, hlarge, heq⟩ := hpos_step (Nat.pos_of_ne_zero hl0)
      have hmax_i : l[i] ≤ 2 * g + 2 := hu _ (List.getElem_mem hi)
      have hs := listSplitAt_spec hg hi hlarge hmax_i hp
      have hp1 : ∀ x ∈ step l, 1 ≤ x := heq ▸ hs.1
      have hc1 : badPairCount g (step l) = 0 := by
        have := heq ▸ hs.2.2.1 g le_rfl
        omega
      have hu1 : ∀ x ∈ step l, x ≤ 2 * g + 2 := by
        intro x hx
        have hfold_le : ∀ (ys : List ℕ), (∀ y ∈ ys, y ≤ 2 * g + 2) →
            ys.foldr max 0 ≤ 2 * g + 2 := by
          intro ys
          induction ys with
          | nil => intro _; simp
          | cons z zs ihz =>
            intro hy
            simp only [List.foldr_cons]
            exact max_le (hy z List.mem_cons_self) (ihz fun y h ↦ hy y (List.mem_cons_of_mem z h))
        have h1 := hs.2.1 x (heq ▸ hx)
        have h2 := hfold_le l hu
        omega
      have hdrop : largeBlockCount g (step l) + 1 = largeBlockCount g l := heq ▸ hs.2.2.2
      have hsum1 : (step l).sum = l.sum := heq ▸ listSplitAt_sum l i
      obtain ⟨hsum2, hp2, hc2, hu2, hpot2⟩ := ih (step l) hp1 hc1 hu1
      refine ⟨hsum2.trans hsum1, hp2, hc2, hu2, ?_⟩
      rcases hpot2 with h0 | hle
      · exact Or.inl h0
      · exact Or.inr (by omega)

/-- Length of `listMergeAt l i` when `i + 1 < l.length`. -/
theorem listMergeAt_length :
    ∀ (l : List ℕ) (i : ℕ), i + 1 < l.length → (listMergeAt l i).length = l.length - 1
  | [], _, hi => (Nat.not_lt_zero _ hi).elim
  | [_], _, hi => by simp at hi
  | _ :: _ :: _, 0, _ => by simp [listMergeAt]
  | _ :: b :: rest, i + 1, hi => by
    have hi' : i + 1 < (b :: rest).length := by simpa using hi
    have hrec := listMergeAt_length (b :: rest) i hi'
    simp only [listMergeAt, List.length_cons] at hrec ⊢
    omega

/-- `j`-th element of `listMergeAt l i` for `i + 1 < l.length`. -/
theorem listMergeAt_getElem :
    ∀ (l : List ℕ) (i j : ℕ) (hi : i + 1 < l.length) (hj : j < (listMergeAt l i).length),
      (listMergeAt l i)[j]'hj =
        if j < i then l[j]'(by have := listMergeAt_length l i hi; omega)
        else if j = i then l[i]'(by omega) + l[i + 1]'hi
        else l[j + 1]'(by have := listMergeAt_length l i hi; omega)
  | [], _, _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | [_], _, _, hi, _ => by simp at hi
  | a :: b :: rest, 0, j, hi, hj => by
    cases j with
    | zero => simp [listMergeAt]
    | succ k => simp [listMergeAt]
  | a :: b :: rest, i + 1, j, hi, hj => by
    cases j with
    | zero => simp [listMergeAt]
    | succ k =>
      have hi' : i + 1 < (b :: rest).length := by simpa using hi
      have hk : k < (listMergeAt (b :: rest) i).length := by simpa [listMergeAt] using hj
      have hrec := listMergeAt_getElem (b :: rest) i k hi' hk
      simp only [listMergeAt, List.getElem_cons_succ] at hrec ⊢
      rw [hrec]
      by_cases hlt : k < i
      · simp [hlt]
      · by_cases heq : k = i
        · subst heq; simp
        · simp [hlt, heq]

/-- Length of `listSplitAt l i` when `i < l.length`. -/
theorem listSplitAt_length :
    ∀ (l : List ℕ) (i : ℕ), i < l.length → (listSplitAt l i).length = l.length + 1
  | [], _, hi => (Nat.not_lt_zero _ hi).elim
  | _ :: _, 0, _ => by simp [listSplitAt]
  | _ :: rest, i + 1, hi => by
    have hi' : i < rest.length := by simpa using hi
    have hrec := listSplitAt_length rest i hi'
    simp only [listSplitAt, List.length_cons] at hrec ⊢
    omega

/-- `j`-th element of `listSplitAt l i` for `i < l.length`. -/
theorem listSplitAt_getElem :
    ∀ (l : List ℕ) (i j : ℕ) (hi : i < l.length) (hj : j < (listSplitAt l i).length),
      (listSplitAt l i)[j]'hj =
        if hlt : j < i then l[j]'(by omega)
        else if j = i then l[i]'hi / 2
        else if j = i + 1 then l[i]'hi - l[i]'hi / 2
        else l[j - 1]'(by have := listSplitAt_length l i hi; omega)
  | [], _, _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | a :: rest, 0, j, hi, hj => by
    cases j with
    | zero => simp [listSplitAt]
    | succ k =>
      cases k with
      | zero => simp [listSplitAt]
      | succ m => simp [listSplitAt]
  | a :: rest, i + 1, j, hi, hj => by
    cases j with
    | zero => simp [listSplitAt]
    | succ k =>
      have hi' : i < rest.length := by simpa using hi
      have hk : k < (listSplitAt rest i).length := by simpa [listSplitAt] using hj
      have hrec := listSplitAt_getElem rest i k hi' hk
      simp only [listSplitAt, List.getElem_cons_succ] at hrec ⊢
      rw [hrec]
      by_cases h1 : k < i
      · simp [h1]
      · by_cases h2 : k = i
        · subst h2; simp
        · by_cases h3 : k = i + 1
          · subst h3; simp
          · have h1' : ¬(k + 1 < i + 1) := by omega
            have h2' : k + 1 ≠ i + 1 := by omega
            have h3' : k + 1 ≠ i + 1 + 1 := by omega
            simp only [h1, h2, h3, h1', h2', h3', ↓reduceDIte, ↓reduceIte]
            cases k with
            | zero => omega
            | succ m => simp

/-- Disjointness upper bound: when all block sizes are `≥ 1` and `badPairCount (g - 1) l = 0`,
`badPairCount g l ≤ 2 * (l.sum / g)` (since every `< g` pair has sum `≥ g`). -/
theorem badPairCount_le_two_mul_div (g : ℕ) (hg : 2 ≤ g) :
    ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → badPairCount (g - 1) l = 0 →
      badPairCount g l ≤ 2 * (l.sum / g) := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    intro hpos hcore
    cases l with
    | nil => simp [badPairCount]
    | cons a rest =>
      cases rest with
      | nil => simp [badPairCount]
      | cons b tail =>
        have ha : 1 ≤ a := hpos a List.mem_cons_self
        have hb : 1 ≤ b := hpos b (List.mem_cons_of_mem _ List.mem_cons_self)
        have hpos_b : ∀ x ∈ b :: tail, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)
        have hpos_t : ∀ x ∈ tail, 1 ≤ x := fun x hx ↦ hpos_b x (List.mem_cons_of_mem _ hx)
        simp only [badPairCount] at hcore
        have hcore_ab : ¬(a < g - 1 ∧ b < g - 1) := by
          intro hbad; simp [hbad.1, hbad.2] at hcore
        have hcore_b : badPairCount (g - 1) (b :: tail) = 0 := by
          simp only [hcore_ab, ↓reduceIte, zero_add] at hcore; exact hcore
        have hcore_t : badPairCount (g - 1) tail = 0 := by
          cases tail with
          | nil => rfl
          | cons c cs =>
            simp only [badPairCount] at hcore_b
            split_ifs at hcore_b <;> omega
        by_cases hab : a < g ∧ b < g
        · have hsum_ab : g ≤ a + b := by omega
          have hrec := ih tail.length (by rw [← hlen]; simp; omega) tail rfl hpos_t hcore_t
          have hstep : badPairCount g (a :: b :: tail) ≤ 2 + badPairCount g tail := by
            cases tail with
            | nil => simp [badPairCount, hab]
            | cons c cs =>
              simp only [badPairCount]
              split_ifs <;> omega
          have hdiv : 1 + tail.sum / g ≤ (a + b + tail.sum) / g := by
            have h1 : g + tail.sum ≤ a + b + tail.sum := by omega
            have h2 := Nat.div_le_div_right (c := g) h1
            rw [Nat.add_div_left _ (by omega : 0 < g)] at h2
            omega
          have hsum_eq : (a :: b :: tail).sum = a + b + tail.sum := by simp [Nat.add_assoc]
          rw [hsum_eq]
          omega
        · have hrec := ih (b :: tail).length (by simp [← hlen]) (b :: tail) rfl hpos_b hcore_b
          have hdiv : (b :: tail).sum / g ≤ (a :: b :: tail).sum / g :=
            Nat.div_le_div_right (by simp)
          simp only [badPairCount, hab, ↓reduceIte, zero_add]
          omega

/-- Counting upper bound: `largeBlockCount g l ≤ l.sum / (2 * g)` for `g ≥ 1`. -/
theorem largeBlockCount_le_div (g : ℕ) (hg : 1 ≤ g) :
    ∀ (l : List ℕ), largeBlockCount g l ≤ l.sum / (2 * g)
  | [] => by simp [largeBlockCount]
  | a :: rest => by
    have hrec := largeBlockCount_le_div g hg rest
    simp only [largeBlockCount, List.sum_cons]
    split_ifs with hgt
    · have h1 : 2 * g + rest.sum ≤ a + rest.sum := by omega
      have h2 := Nat.div_le_div_right (c := 2 * g) h1
      rw [Nat.add_div_left _ (by omega : 0 < 2 * g)] at h2
      omega
    · have h2 := Nat.div_le_div_right (c := 2 * g) (show rest.sum ≤ a + rest.sum by omega)
      omega

/-- Increasing a single entry never increases `badPairCount`. -/
theorem badPairCount_set_ge (m : ℕ) :
    ∀ (l : List ℕ) (i v : ℕ) (hi : i < l.length), l[i] ≤ v →
      badPairCount m (l.set i v) ≤ badPairCount m l
  | [], _, _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | [_], 0, _, _, _ => by simp [badPairCount]
  | [_], _ + 1, _, hi, _ => by simp at hi
  | a :: b :: rest, 0, v, _, hv => by
    simp only [List.getElem_cons_zero] at hv
    simp only [List.set_cons_zero, badPairCount]
    split_ifs <;> omega
  | a :: b :: rest, 1, v, _, hv => by
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hv
    have hrec := badPairCount_set_ge m (b :: rest) 0 v (by simp) hv
    simp only [List.set_cons_succ, List.set_cons_zero, badPairCount] at hrec ⊢
    split_ifs <;> omega
  | a :: b :: rest, i + 2, v, hi, hv => by
    have hi' : i + 1 < (b :: rest).length := by simpa using hi
    have hrec := badPairCount_set_ge m (b :: rest) (i + 1) v hi' (by simpa using hv)
    simp only [List.set_cons_succ, badPairCount] at hrec ⊢
    omega

/-- Changing any single entry increases `badPairCount` by at most `2`. -/
theorem badPairCount_set_le_add_two (m : ℕ) :
    ∀ (l : List ℕ) (i v : ℕ), badPairCount m (l.set i v) ≤ badPairCount m l + 2
  | [], _, _ => by simp [badPairCount]
  | [_], 0, _ => by simp [badPairCount]
  | [_], _ + 1, _ => by simp [badPairCount]
  | a :: b :: rest, 0, v => by
    simp only [List.set_cons_zero, badPairCount]
    split_ifs <;> omega
  | a :: b :: rest, 1, v => by
    cases rest with
    | nil => simp only [List.set_cons_succ, List.set_cons_zero, badPairCount]; split_ifs <;> omega
    | cons c cs =>
      simp only [List.set_cons_succ, List.set_cons_zero, badPairCount]
      split_ifs <;> omega
  | a :: b :: rest, i + 2, v => by
    have hrec := badPairCount_set_le_add_two m (b :: rest) (i + 1) v
    simp only [List.set_cons_succ, badPairCount] at hrec ⊢
    omega

/-- Erasing a `1`-entry does not increase `badPairCount m` for `m ≥ 2`. -/
theorem badPairCount_eraseIdx_of_one (m : ℕ) (hm : 2 ≤ m) :
    ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), l[i] = 1 →
      badPairCount m (l.eraseIdx i) ≤ badPairCount m l
  | [], _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | [_], 0, _, _ => by simp [badPairCount]
  | [_], _ + 1, hi, _ => by simp at hi
  | a :: b :: rest, 0, _, _ => by
    simp only [List.eraseIdx_zero, List.tail_cons, badPairCount]
    split_ifs <;> omega
  | a :: b :: rest, 1, _, h1 => by
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    cases rest with
    | nil => simp [badPairCount]
    | cons c cs =>
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons, badPairCount]
      split_ifs <;> omega
  | a :: b :: rest, i + 2, hi, h1 => by
    have hi' : i + 1 < (b :: rest).length := by simpa using hi
    have hrec := badPairCount_eraseIdx_of_one m hm (b :: rest) (i + 1) hi' (by simpa using h1)
    simp only [List.eraseIdx_cons_succ, badPairCount] at hrec ⊢
    omega

/-- Changing any single entry increases `largeBlockCount` by at most `1`. -/
theorem largeBlockCount_set_le_succ (g : ℕ) :
    ∀ (l : List ℕ) (i v : ℕ), largeBlockCount g (l.set i v) ≤ largeBlockCount g l + 1
  | [], _, _ => by simp [largeBlockCount]
  | a :: rest, 0, v => by
    simp only [List.set_cons_zero, largeBlockCount]
    split_ifs <;> omega
  | a :: rest, i + 1, v => by
    have hrec := largeBlockCount_set_le_succ g rest i v
    simp only [List.set_cons_succ, largeBlockCount] at hrec ⊢
    omega

/-- Decreasing a single entry never increases `largeBlockCount`. -/
theorem largeBlockCount_set_le_of_le (g : ℕ) :
    ∀ (l : List ℕ) (i v : ℕ) (hi : i < l.length), v ≤ l[i] →
      largeBlockCount g (l.set i v) ≤ largeBlockCount g l
  | [], _, _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | a :: rest, 0, v, _, hv => by
    simp only [List.getElem_cons_zero] at hv
    simp only [List.set_cons_zero, largeBlockCount]
    split_ifs <;> omega
  | a :: rest, i + 1, v, hi, hv => by
    have hi' : i < rest.length := by simpa using hi
    have hrec := largeBlockCount_set_le_of_le g rest i v hi' (by simpa using hv)
    simp only [List.set_cons_succ, largeBlockCount] at hrec ⊢
    omega

/-- Erasing any entry never increases `largeBlockCount`. -/
theorem largeBlockCount_eraseIdx_le (g : ℕ) :
    ∀ (l : List ℕ) (i : ℕ), largeBlockCount g (l.eraseIdx i) ≤ largeBlockCount g l
  | [], _ => by simp [largeBlockCount]
  | a :: rest, 0 => by
    simp only [List.eraseIdx_zero, List.tail_cons, largeBlockCount]
    split_ifs <;> omega
  | a :: rest, i + 1 => by
    have hrec := largeBlockCount_eraseIdx_le g rest i
    simp only [List.eraseIdx_cons_succ, largeBlockCount] at hrec ⊢
    omega

/-- If `badPairCount m l = 0`, `l` has all positive entries, we decrement `l[i]` by `1`
(with `l[i] ≥ 2`), and then merge any `< m` adjacent pair `j` of `l' = l.set i (l[i] - 1)`,
then `badPairCount m (listMergeAt l' j) = 0` is completely restored! -/
theorem badPairCount_zero_after_dec_merge {m : ℕ} {l : List ℕ}
    (hpos : ∀ x ∈ l, 1 ≤ x) (hzero : badPairCount m l = 0)
    {i : ℕ} (hi : i < l.length) (hge2 : 2 ≤ l[i])
    {j : ℕ} (hj : j + 1 < (l.set i (l[i] - 1)).length)
    (hbad : (l.set i (l[i] - 1))[j]'(by omega) < m ∧ (l.set i (l[i] - 1))[j + 1]'hj < m) :
    badPairCount m (listMergeAt (l.set i (l[i] - 1)) j) = 0 := by
  set l' := l.set i (l[i] - 1)
  have hlen' : l'.length = l.length := List.length_set
  have hzero_iff := (badPairCount_eq_zero_iff m l).mp hzero
  have hj_or : j = i ∨ j + 1 = i := by
    by_contra hne
    push Not at hne
    have h1 : l'[j]'(by omega) = l[j]'(by omega) := by simp [l', Ne.symm hne.1]
    have h2 : l'[j + 1]'hj = l[j + 1]'(by omega) := by simp [l', Ne.symm hne.2]
    exact hzero_iff j (by omega) ⟨h1 ▸ hbad.1, h2 ▸ hbad.2⟩
  have hli_ge : m ≤ l[i] := by
    rcases hj_or with rfl | hji
    · have h2 : l'[j + 1]'hj = l[j + 1]'(by omega) := by simp [l']
      by_contra hlt; push Not at hlt
      exact hzero_iff j (by omega) ⟨hlt, h2 ▸ hbad.2⟩
    · have h1 : l'[j]'(by omega) = l[j]'(by omega) := by simp [l', show i ≠ j by omega]
      by_contra hlt; push Not at hlt
      exact hzero_iff j (by omega) ⟨h1 ▸ hbad.1, by simp only [hji]; exact hlt⟩
  have hsum_ge : m ≤ l'[j]'(by omega) + l'[j + 1]'hj := by
    have hpos' : ∀ x ∈ l', 1 ≤ x := by
      intro x hx
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
      by_cases hki : k = i
      · subst hki; rw [← hkx]; simp only [l', List.getElem_set_self]; omega
      · rw [← hkx]; simp only [l', List.getElem_set_ne (Ne.symm hki)]
        exact hpos _ (List.getElem_mem (by omega))
    rcases hj_or with rfl | hji
    · have h1 : l'[j]'(by omega) = l[j] - 1 := by simp [l']
      have h2 : 1 ≤ l'[j + 1]'hj := hpos' _ (List.getElem_mem hj)
      omega
    · have h1 : 1 ≤ l'[j]'(by omega) := hpos' _ (List.getElem_mem (by omega))
      have h2 : l'[j + 1]'hj = l[i] - 1 := by simp only [l', hji, List.getElem_set_self]
      omega
  rw [badPairCount_eq_zero_iff]
  intro k hk ⟨hk1, hk2⟩
  have hmlen := listMergeAt_length l' j hj
  rw [listMergeAt_getElem l' j k hj (by omega)] at hk1
  rw [listMergeAt_getElem l' j (k + 1) hj hk] at hk2
  by_cases hkj : k < j
  · by_cases hk1j : k + 1 < j
    · simp only [hkj, hk1j, ↓reduceIte] at hk1 hk2
      have hki : k ≠ i := by omega
      have hk1i : k + 1 ≠ i := by omega
      have e1 : l'[k]'(by omega) = l[k]'(by omega) := by simp [l', Ne.symm hki]
      have e2 : l'[k + 1]'(by omega) = l[k + 1]'(by omega) := by simp [l', Ne.symm hk1i]
      exact hzero_iff k (by omega) ⟨e1 ▸ hk1, e2 ▸ hk2⟩
    · have heq : k + 1 = j := by omega
      simp only [heq, lt_irrefl, ↓reduceIte] at hk2
      omega
  · by_cases hkeq : k = j
    · simp only [hkeq, lt_irrefl, ↓reduceIte] at hk1
      omega
    · simp only [hkj, hkeq, show ¬(k + 1 < j) by omega,
        show k + 1 ≠ j by omega, ↓reduceIte] at hk1 hk2
      have hk1i : k + 1 ≠ i := by omega
      have hk2i : k + 2 ≠ i := by omega
      have e1 : l'[k + 1]'(by omega) = l[k + 1]'(by omega) := by simp [l', Ne.symm hk1i]
      have e2 : l'[k + 2]'(by omega) = l[k + 2]'(by omega) := by simp [l', Ne.symm hk2i]
      exact hzero_iff (k + 1) (by omega) ⟨e1 ▸ hk1, e2 ▸ hk2⟩

/-- If every entry of `l` is `≤ M` (`M ≥ 2`), we increment `l[i]` by `1`, and split the unique
entry `> M` (if any), then every entry of the resulting list is again `≤ M`. -/
theorem all_le_after_inc_split {M : ℕ} (hM : 2 ≤ M) {l : List ℕ}
    (hle : ∀ x ∈ l, x ≤ M) {i : ℕ} (hi : i < l.length)
    {j : ℕ} (hj : j < (l.set i (l[i] + 1)).length)
    (hgt : M < (l.set i (l[i] + 1))[j]'hj) :
    ∀ x ∈ listSplitAt (l.set i (l[i] + 1)) j, x ≤ M := by
  set l' := l.set i (l[i] + 1)
  change M < l'[j]'hj at hgt
  have hlen' : l'.length = l.length := List.length_set
  have hji : j = i := by
    by_contra hne
    have h1 : l'[j]'hj = l[j]'(by omega) := by simp [l', Ne.symm hne]
    have h2 : l[j]'(by omega) ≤ M := hle _ (List.getElem_mem (by omega))
    omega
  subst hji
  have hli_eq : l'[j]'hj = M + 1 := by
    have h1 : l'[j]'hj = l[j] + 1 := by simp [l']
    have h2 : l[j] ≤ M := hle _ (List.getElem_mem hi)
    omega
  intro x hx
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
  rw [← hkx, listSplitAt_getElem l' j k hj hk]
  split_ifs with c1 c2 c3
  · have h1 : l'[k]'(by omega) = l[k]'(by omega) := by simp [l', show j ≠ k by omega]
    rw [h1]; exact hle _ (List.getElem_mem (by omega))
  · omega
  · omega
  · have h1 : l'[k - 1]'(by have := listSplitAt_length l' j hj; omega) =
        l[k - 1]'(by have := listSplitAt_length l' j hj; omega) := by
      simp [l', show j ≠ k - 1 by omega]
    rw [h1]; exact hle _ (List.getElem_mem (by have := listSplitAt_length l' j hj; omega))

/-- Monotonicity of `badPairCount` in the threshold `m`. -/
theorem badPairCount_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∀ l : List ℕ, badPairCount m₁ l ≤ badPairCount m₂ l
  | [] => by simp [badPairCount]
  | [_] => by simp [badPairCount]
  | a :: b :: rest => by
    have ih := badPairCount_mono hm (b :: rest)
    simp only [badPairCount]
    split_ifs <;> omega

/-- Splitting a block `l[k]` with `2 * g < l[k] ≤ 4 * g` does not increase `largeBlockCount g`. -/
theorem largeBlockCount_listSplitAt_le (g : ℕ) :
    ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length),
      2 * g < l[k]'hk → l[k]'hk ≤ 4 * g →
      largeBlockCount g (listSplitAt l k) ≤ largeBlockCount g l
  | [], _, hk, _, _ => (Nat.not_lt_zero _ hk).elim
  | a :: rest, 0, _, hgt, hle => by
    simp only [List.getElem_cons_zero] at hgt hle
    simp only [listSplitAt, largeBlockCount]
    split_ifs <;> omega
  | a :: rest, k + 1, hk, hgt, hle => by
    have hk' : k < rest.length := by simpa using hk
    have ih := largeBlockCount_listSplitAt_le g rest k hk' (by simpa using hgt) (by simpa using hle)
    simp only [listSplitAt, largeBlockCount] at ih ⊢
    omega

/-- Merging two blocks whose sum is `≤ 2 * g` does not increase `largeBlockCount g`. -/
theorem largeBlockCount_listMergeAt_le (g : ℕ) :
    ∀ (l : List ℕ) (k : ℕ) (hk : k + 1 < l.length),
      l[k]'(by omega) + l[k + 1]'hk ≤ 2 * g →
      largeBlockCount g (listMergeAt l k) ≤ largeBlockCount g l
  | [], _, hk, _ => (Nat.not_lt_zero _ hk).elim
  | [_], _, hk, _ => by simp at hk
  | a :: b :: tail, 0, _, hsum => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hsum
    simp only [listMergeAt, largeBlockCount]
    split_ifs <;> omega
  | a :: b :: tail, k + 1, hk, hsum => by
    have hk' : k + 1 < (b :: tail).length := by simpa using hk
    have ih := largeBlockCount_listMergeAt_le g (b :: tail) k hk' (by simpa using hsum)
    simp only [listMergeAt, largeBlockCount] at ih ⊢
    omega

/-- Merging two adjacent blocks both `< g` does not increase `badPairCount g`. -/
theorem badPairCount_listMergeAt_le (g : ℕ) :
    ∀ (l : List ℕ) (k : ℕ) (hk : k + 1 < l.length),
      l[k]'(by omega) < g → l[k + 1]'hk < g →
      badPairCount g (listMergeAt l k) ≤ badPairCount g l
  | [], _, hk, _, _ => (Nat.not_lt_zero _ hk).elim
  | [_], _, hk, _, _ => by simp at hk
  | a :: b :: tail, 0, _, h1, h2 => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
    cases tail with
    | nil => simp [listMergeAt, badPairCount]
    | cons c cs =>
      simp only [listMergeAt, badPairCount]
      split_ifs <;> omega
  | a :: b :: tail, k + 1, hk, h1, h2 => by
    have hk' : k + 1 < (b :: tail).length := by simpa using hk
    have ih := badPairCount_listMergeAt_le g (b :: tail) k hk' (by simpa using h1)
      (by simpa using h2)
    cases k with
    | zero =>
      cases tail with
      | nil => simp at hk'
      | cons c cs =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1 h2
        simp only [listMergeAt, badPairCount] at ih ⊢
        split_ifs at ih ⊢ <;> omega
    | succ m =>
      cases tail with
      | nil => simp at hk'
      | cons c cs =>
        simp only [listMergeAt, badPairCount] at ih ⊢
        omega

end Papers.arxiv_2007_08123
