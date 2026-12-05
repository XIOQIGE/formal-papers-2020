module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. B. Paris, "On some F\'ejer-type
   trigonometric sums", arXiv:2012.01423, https://arxiv.org/abs/2012.01423. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01423.Defs
public import PaperLib.Analysis.SpecialFunctions.SineIntegral

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Alternating Taylor Bounds and the Fejér–Jackson Inequality

Alternating Maclaurin polynomial bounds for $\sin$, $\cos$, and $\mathrm{Si}$ together with
the derivative factorization and Fejér–Jackson positivity theorem for the classical Fejér sine
partial sums $s_n(x)$ in R. B. Paris, *On some F\'ejer-type trigonometric sums*
(`arXiv:2012.01423v1`). All declarations live strictly in `namespace Papers.arxiv_2012_01423`
under standard Lean axioms.

## Main declarations

* **Alternating Taylor bounds**: `taylorSin`, `taylorCos`, `taylorSineIntegral`, `taylorSin_def`,
  `taylorCos_def`, `taylorSineIntegral_def`, `taylorSin_zero`, `taylorSin_apply_zero`,
  `taylorCos_zero`, `taylorCos_one`, `taylorCos_apply_zero`, `cos_le_taylorCos_odd`,
  `sin_le_taylorSin_odd`, `taylorCos_even_le_cos`, `taylorSin_even_le_sin`,
  `taylorSineIntegral_even_le_sineIntegral`, `sineIntegral_le_taylorSineIntegral_odd`.
* **Derivative factorization and Fejér–Jackson**:
  `deriv_fejerSineSum_mul_sin_half`, `exists_isMinOn_fejerSineSum_succ`, `fejerSineSum_pos`,
  `fejerSineSum_nonneg_of_mem_Icc`.

## Source correspondence

* `FejerSums.tex` (`arXiv:2012.01423v1`):
  - §1 `\label{e11}` (line 76): `fejerSineSum_pos`, `fejerSineSum_nonneg_of_mem_Icc`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_01423

open Filter MeasureTheory Set Real intervalIntegral
open scoped Topology Real Nat

/-! ### Alternating Taylor polynomials for `sin`, `cos`, and `Si` -/

/-- Alternating Maclaurin partial sum of order `N` for `sin`. -/
def taylorSin (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)

/-- Alternating Maclaurin partial sum of order `N` for `cos`. -/
def taylorCos (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k)! : ℝ)

/-- Alternating Maclaurin partial sum of order `N` for `Real.sineIntegral`. -/
def taylorSineIntegral (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * (k : ℝ) + 1) * ((2 * k + 1)! : ℝ))

/-- Unfolds `taylorSin`. -/
theorem taylorSin_def (N : ℕ) (t : ℝ) :
    taylorSin N t = ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) :=
  by rfl

/-- Unfolds `taylorCos`. -/
theorem taylorCos_def (N : ℕ) (t : ℝ) :
    taylorCos N t = ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k)! : ℝ) := by rfl

/-- Unfolds `taylorSineIntegral`. -/
theorem taylorSineIntegral_def (N : ℕ) (x : ℝ) :
    taylorSineIntegral N x =
      ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * (k : ℝ) + 1) * ((2 * k + 1)! : ℝ)) := by rfl

@[simp] theorem taylorSin_zero (t : ℝ) : taylorSin 0 t = 0 := by simp [taylorSin_def]
@[simp] theorem taylorSin_apply_zero (N : ℕ) : taylorSin N 0 = 0 := by
  simp [taylorSin_def, zero_pow (Nat.succ_ne_zero _)]
@[simp] theorem taylorCos_zero (t : ℝ) : taylorCos 0 t = 0 := by simp [taylorCos_def]
@[simp] theorem taylorCos_one (t : ℝ) : taylorCos 1 t = 1 := by simp [taylorCos_def]
@[simp] theorem taylorCos_apply_zero (N : ℕ) : taylorCos (N + 1) 0 = 1 := by
  rw [taylorCos_def, Finset.sum_range_succ']
  simp [Nat.mul_succ, zero_pow (Nat.succ_ne_zero _)]

private lemma hasDerivAt_taylorSin (N : ℕ) (t : ℝ) :
    HasDerivAt (taylorSin N) (taylorCos N t) t := by
  rw [show taylorSin N = fun u ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) from funext (taylorSin_def N)]
  rw [taylorCos_def]
  have hd : ∀ k ∈ Finset.range N, HasDerivAt
      (fun u : ℝ ↦ (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1)! : ℝ))
      ((-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k)! : ℝ)) t := fun k _ ↦ by
    have hf0 : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow := (hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k) |>.div_const
      ((2 * k + 1)! : ℝ)
    refine hpow.congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, Nat.add_sub_cancel]
    have hne : ((2 * k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hf0, hne]
  simpa using HasDerivAt.fun_sum hd

private lemma hasDerivAt_taylorCos_succ (N : ℕ) (t : ℝ) :
    HasDerivAt (taylorCos (N + 1)) (-taylorSin N t) t := by
  have heq : taylorCos (N + 1) = fun u : ℝ ↦
      1 + ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ (k + 1) * u ^ (2 * k + 2) / ((2 * k + 2)! : ℝ) := by
    funext u
    rw [taylorCos_def, Finset.sum_range_succ', add_comm]
    simp [Nat.mul_succ]
  rw [heq, taylorSin_def, ← Finset.sum_neg_distrib]
  have hd : ∀ k ∈ Finset.range N, HasDerivAt
      (fun u : ℝ ↦ (-1 : ℝ) ^ (k + 1) * u ^ (2 * k + 2) / ((2 * k + 2)! : ℝ))
      (-((-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1)! : ℝ))) t := fun k _ ↦ by
    have hf0 : ((2 * k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow := (hasDerivAt_pow (2 * k + 2) t).const_mul ((-1 : ℝ) ^ (k + 1)) |>.div_const
      ((2 * k + 2)! : ℝ)
    refine hpow.congr_deriv ?_
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add_one, pow_succ, Nat.add_sub_cancel]
    have hne : ((2 * k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hf0, hne]
  exact (HasDerivAt.fun_sum hd).const_add 1

private lemma le_of_deriv_le_on {f g f' g' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ u, HasDerivAt f (f' u) u) (hg : ∀ u, HasDerivAt g (g' u) u)
    (hf'_cont : Continuous f') (hg'_cont : Continuous g')
    (h0 : f 0 = g 0) (hle : ∀ u, 0 ≤ u → f' u ≤ g' u) : f t ≤ g t := by
  have hint1 : IntervalIntegrable f' volume 0 t := hf'_cont.intervalIntegrable 0 t
  have hint2 : IntervalIntegrable g' volume 0 t := hg'_cont.intervalIntegrable 0 t
  have hft : f t - f 0 = ∫ u in (0 : ℝ)..t, f' u :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hf u) hint1).symm
  have hgt : g t - g 0 = ∫ u in (0 : ℝ)..t, g' u :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg u) hint2).symm
  have him : ∫ u in (0 : ℝ)..t, f' u ≤ ∫ u in (0 : ℝ)..t, g' u :=
    intervalIntegral.integral_mono_on ht hint1 hint2 fun u hu ↦ hle u hu.1
  linarith

private lemma continuous_taylorSin (N : ℕ) : Continuous (taylorSin N) := by
  rw [show taylorSin N = fun u ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) from funext (taylorSin_def N)]
  fun_prop

private lemma continuous_taylorCos (N : ℕ) : Continuous (taylorCos N) := by
  rw [show taylorCos N = fun u ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k)! : ℝ) from funext (taylorCos_def N)]
  fun_prop

private lemma taylor_alt_bounds (m : ℕ) :
    ∀ t : ℝ, 0 ≤ t → cos t ≤ taylorCos (2 * m + 1) t ∧ sin t ≤ taylorSin (2 * m + 1) t ∧
      taylorCos (2 * m + 2) t ≤ cos t ∧ taylorSin (2 * m + 2) t ≤ sin t := by
  induction m with
  | zero =>
    intro t ht
    have h1 : cos t ≤ taylorCos 1 t := by rw [taylorCos_one]; exact cos_le_one t
    have h2 : ∀ u, 0 ≤ u → sin u ≤ taylorSin 1 u := fun u hu ↦
      le_of_deriv_le_on hu hasDerivAt_sin (hasDerivAt_taylorSin 1) continuous_cos
        (continuous_taylorCos 1) (by simp) (fun v _ ↦ by rw [taylorCos_one]; exact cos_le_one v)
    have h3 : ∀ u, 0 ≤ u → taylorCos 2 u ≤ cos u := fun u hu ↦
      le_of_deriv_le_on hu (hasDerivAt_taylorCos_succ 1) hasDerivAt_cos
        (continuous_taylorSin 1).neg continuous_sin.neg (by simp)
        fun v hv ↦ neg_le_neg (h2 v hv)
    have h4 : taylorSin 2 t ≤ sin t :=
      le_of_deriv_le_on ht (hasDerivAt_taylorSin 2) hasDerivAt_sin (continuous_taylorCos 2)
        continuous_cos (by simp) h3
    exact ⟨h1, h2 t ht, h3 t ht, h4⟩
  | succ m ih =>
    have h1 : ∀ u, 0 ≤ u → cos u ≤ taylorCos (2 * (m + 1) + 1) u := fun u hu ↦
      le_of_deriv_le_on hu hasDerivAt_cos (hasDerivAt_taylorCos_succ (2 * m + 2))
        continuous_sin.neg (continuous_taylorSin (2 * m + 2)).neg
        (by simp) fun v hv ↦ neg_le_neg (ih v hv).2.2.2
    have h2 : ∀ u, 0 ≤ u → sin u ≤ taylorSin (2 * (m + 1) + 1) u := fun u hu ↦
      le_of_deriv_le_on hu hasDerivAt_sin (hasDerivAt_taylorSin (2 * (m + 1) + 1))
        continuous_cos (continuous_taylorCos _) (by simp) h1
    have h3 : ∀ u, 0 ≤ u → taylorCos (2 * (m + 1) + 2) u ≤ cos u := fun u hu ↦
      le_of_deriv_le_on hu (hasDerivAt_taylorCos_succ (2 * (m + 1) + 1)) hasDerivAt_cos
        (continuous_taylorSin _).neg continuous_sin.neg (by simp)
        fun v hv ↦ neg_le_neg (h2 v hv)
    have h4 : ∀ u, 0 ≤ u → taylorSin (2 * (m + 1) + 2) u ≤ sin u := fun u hu ↦
      le_of_deriv_le_on hu (hasDerivAt_taylorSin (2 * (m + 1) + 2)) hasDerivAt_sin
        (continuous_taylorCos _) continuous_cos (by simp) h3
    intro t ht
    exact ⟨h1 t ht, h2 t ht, h3 t ht, h4 t ht⟩

/-- Upper Maclaurin bound $\cos t \le \mathrm{taylorCos}(2m + 1, t)$ for $0 \le t$. -/
theorem cos_le_taylorCos_odd (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cos t ≤ taylorCos (2 * m + 1) t := (taylor_alt_bounds m t ht).1

/-- Upper Maclaurin bound $\sin t \le \mathrm{taylorSin}(2m + 1, t)$ for $0 \le t$. -/
theorem sin_le_taylorSin_odd (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    sin t ≤ taylorSin (2 * m + 1) t := (taylor_alt_bounds m t ht).2.1

/-- Lower Maclaurin bound $\mathrm{taylorCos}(2m + 2, t) \le \cos t$ for $0 \le t$. -/
theorem taylorCos_even_le_cos (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    taylorCos (2 * m + 2) t ≤ cos t := (taylor_alt_bounds m t ht).2.2.1

/-- Lower Maclaurin bound $\mathrm{taylorSin}(2m + 2, t) \le \sin t$ for $0 \le t$. -/
theorem taylorSin_even_le_sin (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    taylorSin (2 * m + 2) t ≤ sin t := (taylor_alt_bounds m t ht).2.2.2

private def taylorSinc (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k + 1)! : ℝ)

private lemma continuous_taylorSinc (N : ℕ) : Continuous (taylorSinc N) := by
  have heq : taylorSinc N = fun t ↦
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k + 1)! : ℝ) := rfl
  rw [heq]
  fun_prop

private lemma taylorSinc_eq_div {N : ℕ} {t : ℝ} (ht : t ≠ 0) :
    taylorSinc N t = taylorSin N t / t := by
  rw [taylorSinc, taylorSin_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ]
  field_simp [ht]

private lemma taylorSinc_succ_zero (N : ℕ) : taylorSinc (N + 1) 0 = 1 := by
  rw [taylorSinc, Finset.sum_range_succ']
  simp [Nat.mul_succ, zero_pow (Nat.succ_ne_zero _)]

private lemma integral_taylorSinc (N : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, taylorSinc N t = taylorSineIntegral N x := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (taylorSineIntegral N) (taylorSinc N t) t :=
    fun t _ ↦ by
      rw [show taylorSineIntegral N = fun u ↦ ∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * (k : ℝ) + 1) * ((2 * k + 1)! : ℝ))
          from funext (taylorSineIntegral_def N)]
      have hterm : ∀ k ∈ Finset.range N, HasDerivAt
          (fun u : ℝ ↦
            (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * (k : ℝ) + 1) * ((2 * k + 1)! : ℝ)))
          ((-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k + 1)! : ℝ)) t := fun k _ ↦ by
        have h2k0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        have hf0 : ((2 * k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpow := (hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k) |>.div_const
          ((2 * (k : ℝ) + 1) * ((2 * k + 1)! : ℝ))
        refine hpow.congr_deriv ?_
        have h2k : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
        rw [Nat.add_sub_cancel, h2k]
        field_simp [h2k0, hf0]
      simpa [taylorSinc] using HasDerivAt.fun_sum hterm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_taylorSinc N).intervalIntegrable 0 x)
  have h0 : taylorSineIntegral N 0 = 0 := by
    simp [taylorSineIntegral_def, zero_pow (Nat.succ_ne_zero _)]
  linarith

/-- Lower Maclaurin bound for `Real.sineIntegral` on $[0, \infty)$. -/
theorem taylorSineIntegral_even_le_sineIntegral (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    taylorSineIntegral (2 * m + 2) x ≤ Real.sineIntegral x := by
  rw [Real.sineIntegral_def, ← integral_taylorSinc (2 * m + 2) x]
  refine intervalIntegral.integral_mono_on hx
    ((continuous_taylorSinc _).intervalIntegrable 0 x)
    (continuous_sinc.intervalIntegrable 0 x) fun t ht ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, taylorSinc_succ_zero, sinc_zero]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
    rw [taylorSinc_eq_div ht0, sinc_of_ne_zero ht0]
    exact div_le_div_of_nonneg_right (taylorSin_even_le_sin m ht.1) ht_pos.le

/-- Upper Maclaurin bound for `Real.sineIntegral` on $[0, \infty)$. -/
theorem sineIntegral_le_taylorSineIntegral_odd (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.sineIntegral x ≤ taylorSineIntegral (2 * m + 1) x := by
  rw [Real.sineIntegral_def, ← integral_taylorSinc (2 * m + 1) x]
  refine intervalIntegral.integral_mono_on hx
    (continuous_sinc.intervalIntegrable 0 x)
    ((continuous_taylorSinc _).intervalIntegrable 0 x) fun t ht ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [show 2 * m + 1 = (2 * m) + 1 by ring, taylorSinc_succ_zero, sinc_zero]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
    rw [taylorSinc_eq_div ht0, sinc_of_ne_zero ht0]
    exact div_le_div_of_nonneg_right (sin_le_taylorSin_odd m ht.1) ht_pos.le

/-! ### Derivative factorization and Fejér–Jackson inequality -/

/-- Derivative factorization
$s_n'(x)\sin(x/2) = \cos\bigl(\tfrac{n+1}{2}x\bigr)\sin\bigl(\tfrac{n}{2}x\bigr)$. -/
theorem deriv_fejerSineSum_mul_sin_half (n : ℕ) (x : ℝ) :
    deriv (fejerSineSum n) x * sin (x / 2) = cos ((n + 1 : ℝ) * x / 2) * sin (n * x / 2) := by
  induction n with
  | zero =>
    have h0 : fejerSineSum 0 = fun _ ↦ 0 := funext fun _ ↦ fejerSineSum_zero _
    simp [h0]
  | succ n ih =>
    rw [deriv_fejerSineSum, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), add_mul,
      ← deriv_fejerSineSum, ih, Nat.cast_add_one]
    set a : ℝ := (n + 1 : ℝ) * x / 2
    set b : ℝ := x / 2
    have h1 : ((n : ℝ) * x / 2) = a - b := by dsimp [a, b]; ring
    have h2 : (((n : ℝ) + 1) * x) = 2 * a := by dsimp [a]; ring
    have h3 : (((n : ℝ) + 1 + 1) * x / 2) = a + b := by dsimp [a, b]; ring
    rw [h1, h2, h3, sin_sub, cos_two_mul, cos_add]
    have hsc : cos a ^ 2 = 1 - sin a ^ 2 := cos_sq' a
    linear_combination (sin b) * hsc

private lemma exists_lt_neg_of_hasDerivAt_zero_neg {g : ℝ → ℝ} {x₀ b d : ℝ}
    (hx₀b : x₀ < b) (hg0 : g x₀ = 0) (hd : HasDerivAt g d x₀) (hd_neg : d < 0) :
    ∃ c ∈ Ioo x₀ b, ∀ x ∈ Ioo x₀ c, g x < 0 := by
  have hslope : Tendsto (slope g x₀) (𝓝[>] x₀) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE x₀)
  have hev : ∀ᶠ x in 𝓝[>] x₀, slope g x₀ x < 0 := hslope.eventually (Iio_mem_nhds hd_neg)
  obtain ⟨u, hux₀, hu⟩ := (nhdsGT_basis x₀).eventually_iff.mp hev
  refine ⟨min u ((x₀ + b) / 2), ⟨lt_min hux₀ (by linarith), min_lt_iff.mpr (.inr (by linarith))⟩,
    fun x hx ↦ ?_⟩
  have hsl : slope g x₀ x < 0 := hu ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  rw [slope_def_field, hg0, sub_zero, div_neg_iff] at hsl
  rcases hsl with ⟨_, hden⟩ | ⟨hnum, _⟩
  · linarith [hx.1]
  · exact hnum

private lemma hasDerivAt_fejerCritFactor (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cos ((n + 1 : ℝ) * t / 2) * sin (n * t / 2))
      (-(((n + 1 : ℝ) / 2) * sin ((n + 1 : ℝ) * x / 2) * sin (n * x / 2)) +
        ((n : ℝ) / 2) * cos ((n + 1 : ℝ) * x / 2) * cos (n * x / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ cos ((n + 1 : ℝ) * t / 2))
      (-sin ((n + 1 : ℝ) * x / 2) * ((n + 1 : ℝ) / 2)) x := by
    have ha : HasDerivAt (fun t : ℝ ↦ (n + 1 : ℝ) * t / 2) ((n + 1 : ℝ) / 2) x := by
      simpa using ((hasDerivAt_id' x).const_mul (n + 1 : ℝ)).div_const 2
    exact (hasDerivAt_cos _).comp x ha
  have h2 : HasDerivAt (fun t : ℝ ↦ sin ((n : ℝ) * t / 2))
      (cos ((n : ℝ) * x / 2) * ((n : ℝ) / 2)) x := by
    have ha : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t / 2) ((n : ℝ) / 2) x := by
      simpa using ((hasDerivAt_id' x).const_mul (n : ℝ)).div_const 2
    exact (hasDerivAt_sin _).comp x ha
  exact (h1.mul h2).congr_deriv (by ring)

/-- Any interior minimizer $x_0 \in [a, b] \subset (0, \pi)$ of $s_{n+1}$ satisfies
$\sin((n+1)x_0) = 0$, hence $s_{n+1}(x_0) = s_n(x_0)$. -/
theorem exists_isMinOn_fejerSineSum_succ {n : ℕ} {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hbpi : b < π) :
    ∃ x₀ ∈ Icc a b, (∀ x ∈ Icc a b, fejerSineSum (n + 1) x₀ ≤ fejerSineSum (n + 1) x) ∧
      (x₀ = a ∨ x₀ = b ∨ fejerSineSum (n + 1) x₀ = fejerSineSum n x₀) := by
  obtain ⟨x₀, hx₀_mem, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (continuous_fejerSineSum (n + 1)).continuousOn
  refine ⟨x₀, hx₀_mem, fun x hx ↦ hmin hx, ?_⟩
  by_cases ha : x₀ = a
  · exact .inl ha
  by_cases hb : x₀ = b
  · exact .inr (.inl hb)
  refine .inr (.inr ?_)
  have hx₀_Ioo : x₀ ∈ Ioo a b := ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm ha),
    lt_of_le_of_ne hx₀_mem.2 hb⟩
  have hx₀_pi : x₀ ∈ Ioo 0 π := ⟨ha0.trans hx₀_Ioo.1, hx₀_Ioo.2.trans hbpi⟩
  have hderiv0 : deriv (fejerSineSum (n + 1)) x₀ = 0 :=
    (hmin.isLocalMin (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)).deriv_eq_zero
  have hfac := deriv_fejerSineSum_mul_sin_half (n + 1) x₀
  rw [hderiv0, zero_mul] at hfac
  rcases mul_eq_zero.mp hfac.symm with hcos | hsin
  · exfalso
    let g : ℝ → ℝ := fun t ↦
      cos (((n + 1 : ℕ) + 1 : ℝ) * t / 2) * sin (((n + 1 : ℕ) : ℝ) * t / 2)
    have hcos' : cos (((n + 1 : ℕ) : ℝ) * x₀ / 2 + x₀ / 2) = 0 := by
      convert hcos using 2; ring
    have hg0 : g x₀ = 0 := by simp only [g, hcos, zero_mul]
    have hd := hasDerivAt_fejerCritFactor (n + 1) x₀
    have hsin_eq : sin (((n + 1 : ℕ) : ℝ) * x₀ / 2) =
        sin (((n + 1 : ℕ) + 1 : ℝ) * x₀ / 2) * cos (x₀ / 2) := by
      have harg : (((n + 1 : ℕ) : ℝ) * x₀ / 2) =
          (((n + 1 : ℕ) + 1 : ℝ) * x₀ / 2) - x₀ / 2 := by ring
      rw [harg, sin_sub, show (((n + 1 : ℕ) + 1 : ℝ) * x₀ / 2) =
          ((n + 1 : ℕ) : ℝ) * x₀ / 2 + x₀ / 2 by ring, hcos', zero_mul, sub_zero]
    have hsq : sin (((n + 1 : ℕ) + 1 : ℝ) * x₀ / 2) ^ 2 = 1 := by
      have h := sin_sq_add_cos_sq (((n + 1 : ℕ) + 1 : ℝ) * x₀ / 2)
      rw [hcos, zero_pow two_ne_zero, add_zero] at h
      exact h
    have hd_val : -((((n + 1 : ℕ) + 1 : ℝ) / 2) *
          sin (((n + 1 : ℕ) + 1 : ℝ) * x₀ / 2) * sin (((n + 1 : ℕ) : ℝ) * x₀ / 2)) +
          (((n + 1 : ℕ) : ℝ) / 2) * cos (((n + 1 : ℕ) + 1 : ℝ) * x₀ / 2) *
            cos (((n + 1 : ℕ) : ℝ) * x₀ / 2) =
        -((((n + 1 : ℕ) : ℝ) + 1) / 2) * cos (x₀ / 2) := by
      rw [hcos, mul_zero, zero_mul, add_zero, hsin_eq]
      linear_combination -((((n + 1 : ℕ) : ℝ) + 1) / 2 * cos (x₀ / 2)) * hsq
    have hd_neg : -((((n + 1 : ℕ) : ℝ) + 1) / 2) * cos (x₀ / 2) < 0 := by
      have hcos_pos : 0 < cos (x₀ / 2) :=
        cos_pos_of_mem_Ioo ⟨by linarith [hx₀_pi.1, pi_pos], by linarith [hx₀_pi.2]⟩
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hcos_pos
    obtain ⟨c, hc, hg_neg⟩ := exists_lt_neg_of_hasDerivAt_zero_neg hx₀_Ioo.2 hg0
      (hd.congr_deriv hd_val) hd_neg
    have hanti : StrictAntiOn (fejerSineSum (n + 1)) (Icc x₀ c) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x₀ c)
        (continuous_fejerSineSum (n + 1)).continuousOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_pi : x ∈ Ioo 0 π := ⟨hx₀_pi.1.trans hx.1, (hx.2.trans hc.2).trans hbpi⟩
      have hsin_pos : 0 < sin (x / 2) :=
        sin_pos_of_mem_Ioo ⟨by linarith [hx_pi.1], by linarith [hx_pi.2, pi_pos]⟩
      have hmul : deriv (fejerSineSum (n + 1)) x * sin (x / 2) < 0 := by
        rw [deriv_fejerSineSum_mul_sin_half]
        exact hg_neg x hx
      exact (mul_neg_iff.mp hmul).elim (fun h ↦ absurd h.2 hsin_pos.asymm) (fun h ↦ h.1)
    have hlt := hanti (left_mem_Icc.mpr hc.1.le) (right_mem_Icc.mpr hc.1.le) hc.1
    exact hlt.not_ge (hmin ⟨hx₀_mem.1.trans hc.1.le, hc.2.le⟩)
  · have hsin_full : sin (((n : ℝ) + 1) * x₀) = 0 := by
      rw [← Nat.cast_add_one,
        show ((n + 1 : ℕ) : ℝ) * x₀ = 2 * (((n + 1 : ℕ) : ℝ) * x₀ / 2) by ring,
        sin_two_mul, hsin, mul_zero, zero_mul]
    rw [fejerSineSum_succ, hsin_full, zero_div, add_zero]

private lemma fejerSineSum_pos_left (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ π / (n + 2)) :
    0 < fejerSineSum (n + 1) x := by
  have hmono : StrictMonoOn (fejerSineSum (n + 1)) (Icc 0 (π / (n + 2))) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / (n + 2)))
      (continuous_fejerSineSum (n + 1)).continuousOn fun y hy ↦ ?_
    rw [interior_Icc] at hy
    have hy_pi : y < π := hy.2.trans_le (div_le_self pi_pos.le (by linarith))
    have hs1 : 0 < sin (y / 2) :=
      sin_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy_pi, pi_pos]⟩
    have hc : 0 < cos (((n + 1 : ℕ) + 1 : ℝ) * y / 2) := by
      refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : 0 < ((n + 1 : ℕ) + 1 : ℝ) * y / 2 := by positivity [hy.1]
        linarith [pi_pos]
      · rw [div_lt_div_iff_of_pos_right two_pos, ← lt_div_iff₀' (by positivity)]
        convert hy.2 using 2; push_cast; ring
    have hs2 : 0 < sin (((n + 1 : ℕ) : ℝ) * y / 2) := by
      refine sin_pos_of_mem_Ioo ⟨by positivity [hy.1], ?_⟩
      have hle : ((n + 1 : ℕ) : ℝ) * y / 2 ≤ ((n + 1 : ℕ) + 1 : ℝ) * y / 2 := by
        gcongr
        · exact hy.1.le
        · linarith
      have hlt : ((n + 1 : ℕ) + 1 : ℝ) * y / 2 < π / 2 := by
        rw [div_lt_div_iff_of_pos_right two_pos, ← lt_div_iff₀' (by positivity)]
        convert hy.2 using 2; push_cast; ring
      linarith [pi_pos]
    have hmul : 0 < deriv (fejerSineSum (n + 1)) y * sin (y / 2) := by
      rw [deriv_fejerSineSum_mul_sin_half]
      exact mul_pos hc hs2
    exact (mul_pos_iff.mp hmul).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 hs1.asymm)
  simpa using hmono (left_mem_Icc.mpr (by positivity)) ⟨hx0.le, hx1⟩ hx0

private lemma fejerSineSum_pos_right (n : ℕ) {x : ℝ}
    (hx0 : π - π / (n + 2) ≤ x) (hx1 : x < π) : 0 < fejerSineSum (n + 1) x := by
  have hanti : StrictAntiOn (fejerSineSum (n + 1)) (Icc (π - π / (n + 2)) π) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (π - π / (n + 2)) π)
      (continuous_fejerSineSum (n + 1)).continuousOn fun y hy ↦ ?_
    rw [interior_Icc] at hy
    set u : ℝ := π - y
    have hu0 : 0 < u := sub_pos.mpr hy.2
    have hu1 : u < π / (n + 2) := by dsimp [u]; linarith [hy.1]
    have hup : ((n : ℝ) + 2) * u < π := (lt_div_iff₀' (by positivity)).mp hu1
    have hy0 : 0 < y := by
      have : π / (n + 2) ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le two_pos (by linarith)
      linarith [hy.1, pi_pos]
    have hs_half : 0 < sin (y / 2) :=
      sin_pos_of_mem_Ioo ⟨by positivity, by linarith [hy.2, pi_pos]⟩
    have hneg_prod :
        cos (((n + 1 : ℕ) + 1 : ℝ) * y / 2) * sin (((n + 1 : ℕ) : ℝ) * y / 2) < 0 := by
      rcases Nat.even_or_odd' (n + 1) with ⟨k, hk | hk⟩
      · have hn_eq : ((n + 1 : ℕ) : ℝ) = 2 * k := by exact_mod_cast hk
        have harg1 : (((n + 1 : ℕ) + 1 : ℝ) * y / 2) =
            (k : ℝ) * π + (π / 2 - (2 * k + 1) * u / 2) := by
          dsimp [u]; rw [hn_eq]; ring
        have harg2 : (((n + 1 : ℕ) : ℝ) * y / 2) = (k : ℝ) * π - k * u := by
          dsimp [u]; rw [hn_eq]; ring
        have hcos_eq : cos ((k : ℝ) * π + (π / 2 - (2 * k + 1) * u / 2)) =
            (-1 : ℝ) ^ k * sin ((2 * k + 1) * u / 2) := by
          rw [cos_add, cos_nat_mul_pi, sin_nat_mul_pi, zero_mul, sub_zero, cos_pi_div_two_sub]
        have hsin_eq : sin ((k : ℝ) * π - k * u) = -((-1 : ℝ) ^ k * sin (k * u)) := by
          rw [sin_sub, sin_nat_mul_pi, zero_mul, zero_sub, cos_nat_mul_pi]
        rw [harg1, harg2, hcos_eq, hsin_eq]
        have hsq1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hrew : (-1 : ℝ) ^ k * sin ((2 * k + 1) * u / 2) *
            -((-1 : ℝ) ^ k * sin (k * u)) =
            -(((-1 : ℝ) ^ k) ^ 2 * (sin ((2 * k + 1) * u / 2) * sin (k * u))) := by ring
        rw [hrew, hsq1, one_mul, neg_lt_zero]
        have h2k : (2 * (k : ℝ) + 1) * u / 2 < π := by
          have : (2 * (k : ℝ) + 1) = (n : ℝ) + 2 := by
            have : (n : ℝ) + 1 = 2 * k := by exact_mod_cast hk
            linarith
          rw [this]; linarith
        have hk_pos : 0 < (k : ℝ) := by
          have : 0 < k := by omega
          exact_mod_cast this
        have hku : (k : ℝ) * u < π := by
          have : (k : ℝ) ≤ (n : ℝ) + 2 := by
            have : (n : ℝ) + 1 = 2 * k := by exact_mod_cast hk
            linarith
          nlinarith
        exact mul_pos (sin_pos_of_mem_Ioo ⟨by positivity, h2k⟩)
          (sin_pos_of_mem_Ioo ⟨by positivity, hku⟩)
      · have hn_eq : ((n + 1 : ℕ) : ℝ) = 2 * k + 1 := by exact_mod_cast hk
        have harg1 : (((n + 1 : ℕ) + 1 : ℝ) * y / 2) =
            ((k + 1 : ℕ) : ℝ) * π - (k + 1) * u := by
          dsimp [u]; rw [hn_eq]; push_cast; ring
        have harg2 : (((n + 1 : ℕ) : ℝ) * y / 2) =
            (k : ℝ) * π + (π / 2 - (2 * k + 1) * u / 2) := by
          dsimp [u]; rw [hn_eq]; ring
        have hcos_eq : cos (((k + 1 : ℕ) : ℝ) * π - (k + 1) * u) =
            -((-1 : ℝ) ^ k * cos ((k + 1) * u)) := by
          rw [cos_sub, cos_nat_mul_pi, sin_nat_mul_pi, zero_mul, add_zero, pow_succ]
          ring
        have hsin_eq : sin ((k : ℝ) * π + (π / 2 - (2 * k + 1) * u / 2)) =
            (-1 : ℝ) ^ k * cos ((2 * k + 1) * u / 2) := by
          rw [sin_add, sin_nat_mul_pi, zero_mul, zero_add, cos_nat_mul_pi, sin_pi_div_two_sub]
        rw [harg1, harg2, hcos_eq, hsin_eq]
        have hsq1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hrew : -((-1 : ℝ) ^ k * cos ((k + 1) * u)) *
            ((-1 : ℝ) ^ k * cos ((2 * k + 1) * u / 2)) =
            -(((-1 : ℝ) ^ k) ^ 2 * (cos ((k + 1) * u) * cos ((2 * k + 1) * u / 2))) := by ring
        rw [hrew, hsq1, one_mul, neg_lt_zero]
        have hk1 : (k + 1 : ℝ) * u < π / 2 := by
          have : (2 * ((k : ℝ) + 1)) = (n : ℝ) + 2 := by
            have : (n : ℝ) + 1 = 2 * k + 1 := by exact_mod_cast hk
            linarith
          nlinarith
        have h2k : (2 * (k : ℝ) + 1) * u / 2 < π / 2 := by
          have : (2 * (k : ℝ) + 1) ≤ (n : ℝ) + 2 := by
            have : (n : ℝ) + 1 = 2 * k + 1 := by exact_mod_cast hk
            linarith
          nlinarith
        have hpos1 : 0 < ((k : ℝ) + 1) * u := by positivity
        have hpos2 : 0 < (2 * (k : ℝ) + 1) * u / 2 := by positivity
        exact mul_pos
          (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hpos1], hk1⟩)
          (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hpos2], h2k⟩)
    have hmul : deriv (fejerSineSum (n + 1)) y * sin (y / 2) < 0 := by
      rw [deriv_fejerSineSum_mul_sin_half]
      exact hneg_prod
    exact (mul_neg_iff.mp hmul).elim (fun h ↦ absurd h.2 hs_half.asymm) (fun h ↦ h.1)
  have hle : π - π / (n + 2) ≤ π := sub_le_self π (by positivity)
  have hlt := hanti ⟨hx0, hx1.le⟩ (right_mem_Icc.mpr hle) hx1
  rwa [fejerSineSum_pi] at hlt

/-- **Fejér–Jackson inequality**: for $n \ge 1$ and $x \in (0, \pi)$,
$s_n(x) > 0$. -/
theorem fejerSineSum_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    0 < fejerSineSum n x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m generalizing x with
  | zero =>
    rw [zero_add, fejerSineSum_one]
    exact sin_pos_of_mem_Ioo hx
  | succ m ih =>
    set a : ℝ := π / (2 * (m + 3))
    set b : ℝ := π - π / (2 * (m + 3))
    have ha0 : 0 < a := by dsimp [a]; positivity [pi_pos]
    have ha1 : a ≤ π / (((m + 1 : ℕ) : ℝ) + 2) := by
      dsimp [a]
      rw [show (((m + 1 : ℕ) : ℝ) + 2) = (m : ℝ) + 3 by push_cast; ring]
      gcongr
      linarith
    have hb1 : π - π / (((m + 1 : ℕ) : ℝ) + 2) ≤ b := by
      dsimp [b]
      rw [show (((m + 1 : ℕ) : ℝ) + 2) = (m : ℝ) + 3 by push_cast; ring]
      gcongr
      linarith
    have hab : a ≤ b := by
      dsimp [a, b]
      have : π / (2 * ((m : ℝ) + 3)) ≤ π / 6 :=
        div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
      linarith [pi_pos]
    have hbpi : b < π := by dsimp [b]; linarith [ha0]
    rcases le_or_gt x a with hxa | hax
    · exact fejerSineSum_pos_left (m + 1) hx.1 (hxa.trans ha1)
    rcases le_or_gt b x with hbx | hxb
    · exact fejerSineSum_pos_right (m + 1) (hb1.trans hbx) hx.2
    obtain ⟨x₀, hx₀_mem, hmin, hcase⟩ :=
      exists_isMinOn_fejerSineSum_succ (n := m + 1) ha0 hab hbpi
    have hle := hmin x ⟨hax.le, hxb.le⟩
    rcases hcase with rfl | rfl | heq
    · exact (fejerSineSum_pos_left (m + 1) ha0 ha1).trans_le hle
    · exact (fejerSineSum_pos_right (m + 1) hb1 hbpi).trans_le hle
    · exact ((ih ⟨ha0.trans_le hx₀_mem.1, hx₀_mem.2.trans_lt hbpi⟩).trans_eq
        heq.symm).trans_le hle

/-- Nonnegativity of `fejerSineSum n` on the closed interval $[0, \pi]$. -/
theorem fejerSineSum_nonneg_of_mem_Icc (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 π) :
    0 ≤ fejerSineSum n x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  rcases eq_or_lt_of_le hx.2 with rfl | hxpi
  · simp
  exact (fejerSineSum_pos (Nat.pos_of_ne_zero hn) ⟨hx0, hxpi⟩).le

end Papers.arxiv_2012_01423

end
