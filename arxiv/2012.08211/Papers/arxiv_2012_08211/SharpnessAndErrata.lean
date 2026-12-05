module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Wright, "The H and J functionals in
   the theory of complete exponential sums", arXiv:2012.08211v1, https://arxiv.org/abs/2012.08211v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08211.Basic
public import Papers.arxiv_2012_08211.SublevelMeasure
public import Papers.arxiv_2012_08211.UnivariateFirst

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.Analysis.Fourier.ZMod

/-!
# Section 5 Cubic Sharpness, Low-Degree Complete Sums, and Verified Errata

Formalizes Section 5 (sharpness of Theorem 1.2, L532–570), Section 1 `d = 1, 2` evaluations
(L106–118), and verified formalization-note counterexamples (#2, #3a, #3b, #4) of
`arXiv:2012.08211v1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2012_08211

open MeasureTheory Polynomial Set
open scoped NNReal ENNReal

section Helpers
variable {p : ℕ} [Fact p.Prime]

private lemma one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma p_pos : (0 : ℝ) < p := zero_lt_one.trans one_lt_p
private lemma p_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
private lemma neZero_p_pow (q : ℕ) [Fact q.Prime] (k : ℕ) : NeZero (q ^ k) :=
  ⟨pow_ne_zero k (Fact.out : q.Prime).ne_zero⟩
private lemma norm_p_zpow (m : ℤ) : ‖(p : ℚ_[p]) ^ m‖ = (p : ℝ) ^ (-m) := by
  rw [norm_zpow, Padic.norm_p, inv_zpow, zpow_neg]
private lemma norm_int_eq_one_of_not_dvd {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) : ‖(c : ℚ_[p])‖ = 1 :=
  le_antisymm (Padic.norm_int_le_one c) (le_of_not_gt (mt Padic.norm_intCast_lt_one_iff.mp hc))
private lemma norm_three_eq_one (hp3 : 3 < p) : ‖(3 : ℚ_[p])‖ = 1 :=
  mod_cast norm_int_eq_one_of_not_dvd (p := p) (c := 3) fun h ↦ by
    have := Int.le_of_dvd (by norm_num) h; omega
private lemma zpow_rpow_eq {x : ℝ} (hx : 0 < x) (a : ℤ) (b : ℝ) :
    (x ^ a) ^ b = x ^ ((a : ℝ) * b) := by rw [← Real.rpow_intCast, ← Real.rpow_mul hx.le]
private lemma p_rpow_le_zpow {a : ℝ} {b : ℤ} (h : a ≤ b) : (p : ℝ) ^ a ≤ (p : ℝ) ^ b :=
  Real.rpow_intCast (p : ℝ) b ▸ Real.rpow_le_rpow_of_exponent_le (one_lt_p (p := p)).le h
private lemma p_rpow_lt_zpow {a : ℝ} {b : ℤ} (h : a < b) : (p : ℝ) ^ a < (p : ℝ) ^ b :=
  Real.rpow_intCast (p : ℝ) b ▸ Real.rpow_lt_rpow_of_exponent_lt (one_lt_p (p := p)) h
private lemma p_zpow_lt_rpow {a : ℤ} {b : ℝ} (h : (a : ℝ) < b) : (p : ℝ) ^ a < (p : ℝ) ^ b :=
  Real.rpow_intCast (p : ℝ) a ▸ Real.rpow_lt_rpow_of_exponent_lt (one_lt_p (p := p)) h
private lemma eq_of_sq_eq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by simpa [Real.sqrt_sq hx, Real.sqrt_sq hy] using congr_arg Real.sqrt h
private lemma norm_add_eq_left_of_lt {x y : ℚ_[p]} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [Padic.add_eq_max_of_ne h.ne', max_eq_left h.le]
private lemma sum_range_exp_eq_zmod {N : ℕ} [NeZero N] (g : ℤ → ℤ) (gZ : ZMod N → ZMod N)
    (hg : ∀ t : ℕ, gZ (t : ZMod N) = (g (t : ℤ) : ZMod N)) :
    (∑ t ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * ((g (t : ℤ) : ℤ) : ℂ) / (N : ℂ))) =
      ∑ x : ZMod N, (ZMod.stdAddChar (gZ x) : ℂ) :=
  Finset.sum_bij (fun (t : ℕ) _ ↦ (t : ZMod N)) (fun _ _ ↦ Finset.mem_univ _)
    (fun x hx y hy hxy ↦ by
      rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp hx),
        ← ZMod.val_natCast_of_lt (Finset.mem_range.mp hy), hxy])
    (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩)
    fun t _ ↦ by rw [hg t, ZMod.stdAddChar_coe]
private lemma norm_cubic_deriv_unit {a₀ b₀ : ℤ}
    (hns : ∀ s : ZMod p, (3 : ZMod p) * (a₀ : ZMod p) * s ^ 2 + (b₀ : ZMod p) ≠ 0)
    {s₀ : ℚ_[p]} (hs₀ : ‖s₀‖ = 1) :
    ‖(3 : ℚ_[p]) * (a₀ : ℚ_[p]) * s₀ ^ 2 + (b₀ : ℚ_[p])‖ = 1 := by
  let sZ : ℤ_[p] := Padic.lift s₀ hs₀.le
  let w : ℤ_[p] := ((3 * a₀ : ℤ) : ℤ_[p]) * sZ ^ 2 + (b₀ : ℤ_[p])
  have hw_coe : (w : ℚ_[p]) = (3 : ℚ_[p]) * (a₀ : ℚ_[p]) * s₀ ^ 2 + (b₀ : ℚ_[p]) := by
    simp only [w, sZ, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_intCast, PadicInt.coe_lift]; push_cast; rfl
  rw [← hw_coe]; refine le_antisymm w.2 (le_of_not_gt fun hlt ↦ ?_)
  have hle_p : ‖w‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
    rw [PadicInt.norm_def]; rcases eq_or_ne (w : ℚ_[p]) 0 with h0 | h0
    · rw [h0, norm_zero]; exact (zpow_pos (p_pos (p := p)) _).le
    · rw [Padic.norm_eq_zpow_neg_valuation h0] at hlt ⊢; rw [← zpow_zero (p : ℝ)] at hlt
      have := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp hlt
      exact zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega)
  obtain ⟨q, hq⟩ : (p : ℤ_[p]) ∣ w := by
    simpa [pow_one, Ideal.mem_span_singleton] using
      (PadicInt.norm_le_pow_iff_mem_span_pow w 1).mp (by simpa using hle_p)
  have h0 : PadicInt.toZMod w = 0 := by rw [hq, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  simp only [w, map_add, map_mul, map_pow, map_intCast] at h0
  push_cast at h0; exact hns (PadicInt.toZMod sZ) h0
private lemma hasseDeriv_C_mul_X_pow {k n : ℕ} (a : ℚ_[p]) :
    (C a * X ^ n : ℚ_[p][X]).hasseDeriv k = C ((n.choose k : ℚ_[p]) * a) * X ^ (n - k) := by
  rw [← smul_eq_C_mul, LinearMap.map_smul, ← monomial_one_right_eq_X_pow, hasseDeriv_monomial,
    ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_smul, mul_comm, smul_eq_C_mul, mul_one]
private lemma cubic_natDegree {a b : ℚ_[p]} (ha : a ≠ 0) :
    (C a * X ^ 3 + C b * X : ℚ_[p][X]).natDegree = 3 := by
  have h1 : (C a * X ^ 3 : ℚ_[p][X]).natDegree = 3 := natDegree_C_mul_X_pow 3 a ha
  rw [natDegree_add_eq_left_of_natDegree_lt
    (h1.symm ▸ (natDegree_C_mul_le b X).trans_lt (by simp)), h1]
private lemma cubic_deriv (a b : ℚ_[p]) :
    (C a * X ^ 3 + C b * X : ℚ_[p][X]).derivative = C (3 * a) * X ^ 2 + C b := by
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    derivative_X, mul_one, map_mul, Nat.cast_ofNat]; ring
private lemma cubic_hasseDeriv_two (a b : ℚ_[p]) :
    (C a * X ^ 3 + C b * X : ℚ_[p][X]).hasseDeriv 2 = C (3 * a) * X := by
  rw [map_add, hasseDeriv_C_mul_X_pow, ← pow_one X, hasseDeriv_C_mul_X_pow]; norm_num [Nat.choose]
private lemma cubic_hasseDeriv_three (a b : ℚ_[p]) :
    (C a * X ^ 3 + C b * X : ℚ_[p][X]).hasseDeriv 3 = C a := by
  rw [map_add, hasseDeriv_C_mul_X_pow, ← pow_one X, hasseDeriv_C_mul_X_pow]; norm_num [Nat.choose]
private lemma sum_stdAddChar_mul {N : ℕ} [NeZero N] (c : ZMod N) :
    ∑ y : ZMod N, (ZMod.stdAddChar (c * y) : ℂ) = if c = 0 then (N : ℂ) else 0 := by
  split_ifs with hc
  · simp [hc, ZMod.card]
  · have hshift : ZMod.stdAddChar c * ∑ y : ZMod N, (ZMod.stdAddChar (c * y) : ℂ) =
        ∑ y : ZMod N, (ZMod.stdAddChar (c * y) : ℂ) := by
      rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun y ↦ ?_
      simp [mul_add, AddChar.map_add_eq_mul, mul_comm]
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self] :
      ((ZMod.stdAddChar c : ℂ) - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr
        ((ZMod.stdAddChar (N := N)).map_zero_eq_one ▸ ZMod.injective_stdAddChar.ne hc))
private lemma star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have hnorm : ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := ZMod.stdAddChar_apply a ▸ Circle.norm_coe _
  have h1 : starRingEnd ℂ (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  exact mul_right_cancel₀ (norm_ne_zero_iff.mp (hnorm.symm ▸ one_ne_zero))
    (h1.trans (by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]))
private lemma cubic_ab_norms (hp3 : 3 < p) (r : ℕ) {a₀ b₀ : ℤ}
    (ha₀ : ¬ (p : ℤ) ∣ a₀) (hb₀ : ¬ (p : ℤ) ∣ b₀) :
    let a : ℚ_[p] := (a₀ : ℚ_[p]) * (p : ℚ_[p]) ^ (-(3 * (r : ℤ) - 2))
    let b : ℚ_[p] := (b₀ : ℚ_[p]) * (p : ℚ_[p]) ^ (-(r : ℤ))
    ‖a‖ = (p : ℝ) ^ (3 * (r : ℤ) - 2) ∧ ‖b‖ = (p : ℝ) ^ (r : ℤ) ∧
      ‖(3 : ℚ_[p]) * a‖ = (p : ℝ) ^ (3 * (r : ℤ) - 2) := by
  intro a b
  have ha : ‖a‖ = (p : ℝ) ^ (3 * (r : ℤ) - 2) := by
    simp only [a, norm_mul, norm_int_eq_one_of_not_dvd ha₀, one_mul, norm_p_zpow, neg_neg]
  exact ⟨ha, by simp only [b, norm_mul, norm_int_eq_one_of_not_dvd hb₀, one_mul, norm_p_zpow,
    neg_neg], by rw [norm_mul, norm_three_eq_one hp3, one_mul, ha]⟩
end Helpers

section CubicSharpness
variable {p : ℕ} [Fact p.Prime]

/-- For every prime `p > 3`, there exist integers `a₀, b₀` not divisible by `p` such that the
congruence `3 a₀ s² + b₀ ≡ 0 (mod p)` has no solution in `ZMod p` (Section 5, L537–538). -/
theorem exists_cubic_sharpness_coeffs (hp3 : 3 < p) :
    ∃ a₀ b₀ : ℤ, ¬ (p : ℤ) ∣ a₀ ∧ ¬ (p : ℤ) ∣ b₀ ∧
      ∀ s : ZMod p, (3 : ZMod p) * (a₀ : ZMod p) * s ^ 2 + (b₀ : ZMod p) ≠ 0 := by
  let f : ZMod p → ZMod p := fun s ↦ -(3 : ZMod p) * s ^ 2
  have hns : ¬ Function.Surjective f := fun hs ↦ (fun h ↦ by
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      simpa [one_add_one_eq_two] using (by linear_combination h : (1 : ZMod p) + 1 = 0)
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2); omega)
    (Finite.injective_iff_surjective.mpr hs (by simp [f] : f 1 = f (-1)))
  rw [Function.Surjective] at hns; push Not at hns; obtain ⟨y, hy⟩ := hns
  have hy0 : y ≠ 0 := fun h0 ↦ hy 0 (by simp [f, h0])
  refine ⟨1, (y.val : ℤ), fun h ↦ (Fact.out : p.Prime).not_dvd_one (Int.ofNat_dvd.mp h),
    fun hd ↦ hy0 (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd),
    fun s hs ↦ hy s (by
      rw [Int.cast_one, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val] at hs
      linear_combination -hs)⟩

private lemma cubic_unit_eval (hp3 : 3 < p) {r : ℕ} (hr : 1 ≤ r) {a₀ b₀ : ℤ}
    (ha₀ : ¬ (p : ℤ) ∣ a₀) (hb₀ : ¬ (p : ℤ) ∣ b₀)
    (hns : ∀ s : ZMod p, (3 : ZMod p) * (a₀ : ZMod p) * s ^ 2 + (b₀ : ZMod p) ≠ 0)
    {s₀ : ℚ_[p]} (hs₀ : ‖s₀‖ = 1) :
    let a : ℚ_[p] := (a₀ : ℚ_[p]) * (p : ℚ_[p]) ^ (-(3 * (r : ℤ) - 2))
    let b : ℚ_[p] := (b₀ : ℚ_[p]) * (p : ℚ_[p]) ^ (-(r : ℤ))
    let P : ℚ_[p][X] := C a * X ^ 3 + C b * X
    let t : ℚ_[p] := (p : ℚ_[p]) ^ ((r : ℤ) - 1) * s₀
    t ∈ padicIntSet p ∧ univarH P t = (p : ℝ) ^ (r : ℤ) ∧
      ‖P.derivative.eval t‖ = (p : ℝ) ^ (r : ℤ) ∧ univarJ P t = (p : ℝ) ^ ((r : ℝ) - 1 / 2) ∧
      ‖(P.hasseDeriv 2).eval t‖ = (p : ℝ) ^ (2 * (r : ℤ) - 1) ∧
      ∀ k ∈ Finset.Icc 1 3,
        ‖(P.hasseDeriv k).eval t‖ ≤ (p : ℝ) ^ ((k : ℤ) * (r : ℤ) - ((k : ℤ) - 1)) := by
  intro a b P t
  obtain ⟨ha_norm, -, h3a_norm⟩ := cubic_ab_norms (p := p) hp3 r ha₀ hb₀
  have hdeg : P.natDegree = 3 :=
    cubic_natDegree (norm_pos_iff.mp (ha_norm ▸ zpow_pos (p_pos (p := p)) _))
  have ht_norm : ‖t‖ = (p : ℝ) ^ (-(r : ℤ) + 1) := by
    simp only [t, norm_mul, hs₀, mul_one, norm_p_zpow]; congr 1; ring
  have hd1 : ‖P.derivative.eval t‖ = (p : ℝ) ^ (r : ℤ) := by
    have hpow : (p : ℚ_[p]) ^ (-(3 * (r : ℤ) - 2)) * ((p : ℚ_[p]) ^ ((r : ℤ) - 1)) ^ 2 =
        (p : ℚ_[p]) ^ (-(r : ℤ)) := by
      rw [← zpow_natCast ((p : ℚ_[p]) ^ _), ← zpow_mul, ← zpow_add₀ (p_ne (p := p))]
      congr 1; push_cast; ring
    have heval : P.derivative.eval t =
        (p : ℚ_[p]) ^ (-(r : ℤ)) * ((3 : ℚ_[p]) * (a₀ : ℚ_[p]) * s₀ ^ 2 + (b₀ : ℚ_[p])) := by
      rw [cubic_deriv, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_C]
      dsimp only [a, b, t]; linear_combination (3 : ℚ_[p]) * (a₀ : ℚ_[p]) * s₀ ^ 2 * hpow
    rw [heval, norm_mul, norm_p_zpow, neg_neg, norm_cubic_deriv_unit hns hs₀, mul_one]
  have hd2 : ‖(P.hasseDeriv 2).eval t‖ = (p : ℝ) ^ (2 * (r : ℤ) - 1) := by
    rw [cubic_hasseDeriv_two, eval_mul, eval_C, eval_X, norm_mul, h3a_norm, ht_norm,
      ← zpow_add₀ (p_pos (p := p)).ne']; congr 1; ring
  have hd3 : ‖(P.hasseDeriv 3).eval t‖ = (p : ℝ) ^ (3 * (r : ℤ) - 2) := by
    rw [cubic_hasseDeriv_three, eval_C, ha_norm]
  have hd2_rpow : ‖(P.hasseDeriv 2).eval t‖ ^ ((2 : ℝ)⁻¹) = (p : ℝ) ^ ((r : ℝ) - 1 / 2) := by
    rw [hd2, zpow_rpow_eq (p_pos (p := p))]; congr 1; push_cast; ring
  have hJ : univarJ P t = (p : ℝ) ^ ((r : ℝ) - 1 / 2) := le_antisymm
    ((univarJ_le_iff (Real.rpow_pos_of_pos (p_pos (p := p)) _).le).mpr fun k hk ↦ by
      rw [hdeg, Finset.mem_Icc] at hk; rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
      · simpa using hd2_rpow.le
      · rw [hd3, zpow_rpow_eq (p_pos (p := p))]
        exact Real.rpow_le_rpow_of_exponent_le (one_lt_p (p := p)).le (by push_cast; linarith))
    (hd2_rpow ▸ hasseDeriv_rpow_le_univarJ P t le_rfl)
  refine ⟨mem_padicIntSet_iff.mpr
      (ht_norm.symm ▸ zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega)),
    by rw [univarH_eq_max_deriv_univarJ, hd1, hJ]; exact max_eq_left (p_rpow_le_zpow (by
      push_cast; linarith)), hd1, hJ, hd2, fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk; rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · simp [hd1]
  · rw [hd2]; exact le_of_eq (by congr 1)
  · rw [hd3]; exact le_of_eq (by congr 1)

/-- Section 5 Claim (L540–559): for `P(X) = a X³ + b X` with
`a = a₀ p^{-(3r-2)}` and `b = b₀ p^{-r}` (`3 a₀ s² + b₀ ≠ 0` mod `p`), `univarHInf P = p^r`,
and every unit `s₀` gives a point `t = p^{r-1} s₀ ∈ ℤ_p` attaining `univarH P t = p^r`,
`‖P'(t)‖ = p^r`, `univarJ P t = p^{r - 1/2}`, `‖(P.hasseDeriv 2)(t)‖ = p^{2r - 1}`, and
`‖(P.hasseDeriv k)(t)‖ ≤ p^{kr - (k - 1)}` for `1 ≤ k ≤ 3`. -/
theorem section5_cubic_sharpness_claim (hp3 : 3 < p) {r : ℕ} (hr : 1 ≤ r)
    {a₀ b₀ : ℤ} (ha₀ : ¬ (p : ℤ) ∣ a₀) (hb₀ : ¬ (p : ℤ) ∣ b₀)
    (hns : ∀ s : ZMod p, (3 : ZMod p) * (a₀ : ZMod p) * s ^ 2 + (b₀ : ZMod p) ≠ 0) :
    let a : ℚ_[p] := (a₀ : ℚ_[p]) * (p : ℚ_[p]) ^ (-(3 * (r : ℤ) - 2))
    let b : ℚ_[p] := (b₀ : ℚ_[p]) * (p : ℚ_[p]) ^ (-(r : ℤ))
    let P : ℚ_[p][X] := C a * X ^ 3 + C b * X
    univarHInf P = (p : ℝ) ^ (r : ℤ) ∧
      ∀ s₀ : ℚ_[p], ‖s₀‖ = 1 →
        let t : ℚ_[p] := (p : ℚ_[p]) ^ ((r : ℤ) - 1) * s₀
        t ∈ padicIntSet p ∧ univarH P t = (p : ℝ) ^ (r : ℤ) ∧
          ‖P.derivative.eval t‖ = (p : ℝ) ^ (r : ℤ) ∧ univarJ P t = (p : ℝ) ^ ((r : ℝ) - 1 / 2) ∧
          ‖(P.hasseDeriv 2).eval t‖ = (p : ℝ) ^ (2 * (r : ℤ) - 1) ∧
          ∀ k ∈ Finset.Icc 1 3,
            ‖(P.hasseDeriv k).eval t‖ ≤ (p : ℝ) ^ ((k : ℤ) * (r : ℤ) - ((k : ℤ) - 1)) := by
  intro a b P
  obtain ⟨-, hb_norm, h3a_norm⟩ := cubic_ab_norms (p := p) hp3 r ha₀ hb₀
  refine ⟨le_antisymm ?_ ?_, fun s₀ hs₀ ↦ cubic_unit_eval hp3 hr ha₀ hb₀ hns hs₀⟩
  · obtain ⟨ht_int, hHt, -, -, -, -⟩ := cubic_unit_eval (p := p) hp3 hr ha₀ hb₀ hns norm_one
    exact (univarHInf_le ht_int).trans_eq hHt
  · obtain ⟨z, -, hz_eq⟩ := exists_mem_padicIntSet_univarH_eq_univarHInf P
    rw [← hz_eq, univarH_eq_max_deriv_univarJ]; refine le_max_of_le_left ?_
    rw [cubic_deriv, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_C]
    by_cases heq : ‖(3 : ℚ_[p]) * a * z ^ 2‖ = ‖b‖
    · have hz_norm : ‖z‖ = (p : ℝ) ^ (-(r : ℤ) + 1) :=
        eq_of_sq_eq_nonneg (norm_nonneg z) (zpow_pos (p_pos (p := p)) _).le (by
          rw [norm_mul, norm_pow, h3a_norm, hb_norm] at heq
          refine mul_left_cancel₀ (zpow_pos (p_pos (p := p)) _).ne' (heq.trans ?_)
          rw [← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul, ← zpow_add₀ (p_pos (p := p)).ne']
          congr 1; push_cast; ring)
      let s₀ : ℚ_[p] := (p : ℚ_[p]) ^ (-(r : ℤ) + 1) * z
      have hs₀ : ‖s₀‖ = 1 := by
        simp only [s₀, norm_mul, norm_p_zpow, hz_norm, ← zpow_add₀ (p_pos (p := p)).ne']
        rw [show -(-(r : ℤ) + 1) + (-(r : ℤ) + 1) = 0 by ring, zpow_zero]
      obtain ⟨-, -, hd1, -, -, -⟩ := cubic_unit_eval (p := p) hp3 hr ha₀ hb₀ hns hs₀
      rw [show (p : ℚ_[p]) ^ ((r : ℤ) - 1) * s₀ = z by simp only [s₀, ← mul_assoc,
          ← zpow_add₀ (p_ne (p := p)), show (r : ℤ) - 1 + (-(r : ℤ) + 1) = 0 by ring, zpow_zero,
          one_mul], cubic_deriv, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_C] at hd1
      exact hd1.ge
    · rw [Padic.add_eq_max_of_ne heq, hb_norm]; exact le_max_right _ _

/-- Section 5 exact oscillatory integral evaluation (L561–570):
`I_P = p^{-r} ∑_{x : ZMod p} stdAddChar (a₀ x³ + b₀ x)`. -/
theorem section5_cubic_oscInt_eval [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (hp3 : 3 < p) {r : ℕ} (hr : 1 ≤ r) {a₀ : ℤ} (ha₀ : ¬ (p : ℤ) ∣ a₀) (b₀ : ℤ) :
    let a : ℚ_[p] := (a₀ : ℚ_[p]) * (p : ℚ_[p]) ^ (-(3 * (r : ℤ) - 2))
    let b : ℚ_[p] := (b₀ : ℚ_[p]) * (p : ℚ_[p]) ^ (-(r : ℤ))
    let P : ℚ_[p][X] := C a * X ^ 3 + C b * X
    univarOscIntFull P =
      (p : ℂ) ^ (-(r : ℤ)) *
        ∑ x : ZMod p, (ZMod.stdAddChar ((a₀ : ZMod p) * x ^ 3 + (b₀ : ZMod p) * x) : ℂ) := by
  intro a b P
  have ha_norm : ‖a‖ = (p : ℝ) ^ (3 * (r : ℤ) - 2) := by
    simp only [a, norm_mul, norm_int_eq_one_of_not_dvd ha₀, one_mul, norm_p_zpow, neg_neg]
  have hb_norm_le : ‖b‖ ≤ (p : ℝ) ^ (r : ℤ) := by
    simp only [b, norm_mul, norm_p_zpow, neg_neg]
    exact mul_le_of_le_one_left (zpow_pos (p_pos (p := p)) _).le (Padic.norm_int_le_one b₀)
  have hdeg : P.natDegree = 3 :=
    cubic_natDegree (norm_pos_iff.mp (ha_norm ▸ zpow_pos (p_pos (p := p)) _))
  have h3a_norm : ‖(3 : ℚ_[p]) * a‖ = (p : ℝ) ^ (3 * (r : ℤ) - 2) := by
    rw [norm_mul, norm_three_eq_one hp3, one_mul, ha_norm]
  have hint : IntegrableOn (fun z : ℚ_[p] ↦ padicAddChar p (P.eval z))
      (padicIntSet p) (TauCeti.localAddHaar ℚ_[p]) :=
    (continuous_padicAddChar.comp P.continuous).continuousOn.integrableOn_compact
      isCompact_padicIntSet
  let B_in : Set ℚ_[p] := padicBall p 0 ((p : ℝ) ^ (-((r - 1 : ℕ) : ℤ)))
  let S : ℕ → Set ℚ_[p] := fun s ↦ {z : ℚ_[p] | ‖z‖ = (p : ℝ) ^ (-(s : ℤ))}
  have hB_in_sub : B_in ⊆ padicIntSet p := fun z hz ↦ mem_padicIntSet_iff.mpr <|
    (sub_zero z ▸ mem_padicBall_iff.mp hz).trans
      (zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega))
  have hS_sub : ∀ s : ℕ, S s ⊆ padicIntSet p := fun s z hz ↦ mem_padicIntSet_iff.mpr
    ((show ‖z‖ = (p : ℝ) ^ (-(s : ℤ)) from hz).symm ▸
      zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega))
  have hB_out : padicIntSet p \ B_in = ⋃ s ∈ Finset.range (r - 1), S s := by
    ext z; simp only [mem_sdiff, mem_padicIntSet_iff, B_in, mem_padicBall_iff, sub_zero,
      mem_iUnion, Finset.mem_range, S, mem_ofPred_eq]; constructor
    · rintro ⟨hz1, hz_gt⟩; push Not at hz_gt
      have hz0 : z ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hz_gt; linarith [zpow_pos (p_pos (p := p)) (-((r - 1 : ℕ) : ℤ))]
      rw [Padic.norm_eq_zpow_neg_valuation hz0] at hz1 hz_gt; rw [← zpow_zero (p : ℝ)] at hz1
      have hv0 := (zpow_le_zpow_iff_right₀ (one_lt_p (p := p))).mp hz1
      have hv_lt := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp hz_gt
      exact ⟨z.valuation.toNat, by omega,
        by rw [Padic.norm_eq_zpow_neg_valuation hz0]; congr 1; omega⟩
    · rintro ⟨s, hs, hzs⟩
      exact ⟨hzs.symm ▸ zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega),
        not_le.mpr (hzs.symm ▸ zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by omega))⟩
  have hS_zero : ∀ s ∈ Finset.range (r - 1),
      ∫ z in S s, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) = 0 := by
    intro s hs; rw [Finset.mem_range] at hs; classical
    let m : ℕ := 3 * r - 3 - 2 * s
    let F := (Finset.range (p ^ m)).filter (fun x : ℕ ↦ ‖(x : ℚ_[p])‖ = (p : ℝ) ^ (-(s : ℤ)))
    have hball_eq : ∀ {z₀ w : ℚ_[p]}, ‖z₀‖ = (p : ℝ) ^ (-(s : ℤ)) →
        w ∈ padicBall p z₀ ((p : ℝ) ^ (-(m : ℤ))) → ‖w‖ = (p : ℝ) ^ (-(s : ℤ)) := by
      intro z₀ w hz₀ hw
      have hlt : ‖w - z₀‖ < ‖z₀‖ := (mem_padicBall_iff.mp hw).trans_lt
        (hz₀.symm ▸ zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by omega))
      rw [show w = z₀ + (w - z₀) by ring, norm_add_eq_left_of_lt hlt, hz₀]
    have hS_split : S s = ⋃ x ∈ F, padicBall p (x : ℚ_[p]) ((p : ℝ) ^ (-(m : ℤ))) := by
      ext z; simp only [S, F, mem_iUnion, Finset.mem_filter, Finset.mem_range, mem_ofPred_eq]
      refine ⟨fun hz ↦ ?_, fun ⟨_, ⟨_, hx_norm⟩, hzx⟩ ↦ hball_eq hx_norm hzx⟩
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp
        (padicIntSet_eq_biUnion_padicBall (p := p) m ▸ hS_sub s hz)
      exact ⟨x, ⟨Finset.mem_range.mp hx, hball_eq hz
        (by simpa [mem_padicBall_iff, norm_sub_rev] using hzx)⟩, hzx⟩
    rw [hS_split, MeasureTheory.integral_biUnion_finset F (fun _ _ ↦ measurableSet_padicBall _ _)
      ((pairwiseDisjoint_padicBall_range m).subset (fun _ hx ↦ (Finset.mem_filter.mp hx).1))
      (fun _ hx ↦ hint.mono_set (padicIntSet_eq_biUnion_padicBall (p := p) m ▸
        subset_biUnion_of_mem (u := fun y : ℕ ↦ padicBall p (y : ℚ_[p]) ((p : ℝ) ^ (-(m : ℤ))))
          (Finset.mem_filter.mp hx).1))]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx_norm : ‖(x : ℚ_[p])‖ = (p : ℝ) ^ (-(s : ℤ)) := (Finset.mem_filter.mp hx).2
    refine univar_ball_integral_zero_of_lt P (Nat.lt_succ_self m) ?_ ?_
    · rw [univarJ_le_iff (zpow_pos (p_pos (p := p)) _).le]; intro k hk
      rw [hdeg, Finset.mem_Icc] at hk; rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
      · rw [cubic_hasseDeriv_two, eval_mul, eval_C, eval_X, norm_mul, h3a_norm, hx_norm,
          ← zpow_add₀ (p_pos (p := p)).ne', zpow_rpow_eq (p_pos (p := p))]
        exact p_rpow_le_zpow (by
          have hR : ((3 * (r : ℤ) - 2 + -(s : ℤ) : ℤ) : ℝ) ≤ ((2 * (m : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast (by omega : 3 * (r : ℤ) - 2 + -(s : ℤ) ≤ 2 * (m : ℤ))
          push_cast at hR ⊢; linarith)
      · rw [cubic_hasseDeriv_three, eval_C, ha_norm, zpow_rpow_eq (p_pos (p := p))]
        exact p_rpow_le_zpow (by
          have hR : ((3 * (r : ℤ) - 2 : ℤ) : ℝ) ≤ ((3 * (m : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast (by omega : 3 * (r : ℤ) - 2 ≤ 3 * (m : ℤ))
          push_cast at hR ⊢; linarith)
    · rw [cubic_deriv, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_C]
      have hterm : ‖(3 : ℚ_[p]) * a * (x : ℚ_[p]) ^ 2‖ = (p : ℝ) ^ ((m + 1 : ℕ) : ℤ) := by
        rw [norm_mul, norm_pow, h3a_norm, hx_norm, ← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul,
          ← zpow_add₀ (p_pos (p := p)).ne']; congr 1; push_cast; omega
      rw [norm_add_eq_left_of_lt (hb_norm_le.trans_lt
        (hterm.symm ▸ zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by omega))), hterm]
  rw [univarOscIntFull_def, ← Set.union_sdiff_cancel hB_in_sub,
    setIntegral_union disjoint_sdiff_self_right
      (measurableSet_padicIntSet.diff (measurableSet_padicBall _ _))
      (hint.mono_set hB_in_sub) (hint.mono_set sdiff_subset), hB_out,
    MeasureTheory.integral_biUnion_finset (Finset.range (r - 1))
      (fun _ _ ↦ (isClosed_eq continuous_norm continuous_const).measurableSet)
      (fun _ _ _ _ _ ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        have := (zpow_right_strictMono₀ (one_lt_p (p := p))).injective (h₁.symm.trans h₂); omega)
      (fun s _ ↦ hint.mono_set (hS_sub s)), Finset.sum_eq_zero hS_zero, add_zero,
    setIntegral_padicBall_zpow]
  let Q : ℤ[X] := C a₀ * X ^ 3 + C b₀ * X
  have hPeval : ∀ u : ℚ_[p], P.eval (0 + (p : ℚ_[p]) ^ (r - 1) * u) =
      (((p : ℚ_[p]) ^ (-((1 : ℕ) : ℤ))) • Q.map (Int.castRingHom ℚ_[p])).eval u := fun u ↦ by
    have hpow3 : (p : ℚ_[p]) ^ (-(3 * (r : ℤ) - 2)) * ((p : ℚ_[p]) ^ (r - 1)) ^ 3 =
        (p : ℚ_[p]) ^ (-(1 : ℤ)) := by
      rw [← zpow_natCast (p : ℚ_[p]), ← zpow_natCast ((p : ℚ_[p]) ^ _), ← zpow_mul,
        ← zpow_add₀ (p_ne (p := p))]; congr 1; omega
    have hpow1 : (p : ℚ_[p]) ^ (-(r : ℤ)) * (p : ℚ_[p]) ^ (r - 1) = (p : ℚ_[p]) ^ (-(1 : ℤ)) := by
      rw [← zpow_natCast (p : ℚ_[p]), ← zpow_add₀ (p_ne (p := p))]; congr 1; omega
    rw [show Q.map (Int.castRingHom ℚ_[p]) = C (a₀ : ℚ_[p]) * X ^ 3 + C (b₀ : ℚ_[p]) * X by
      simp [Q]]
    simp only [zero_add, P, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_smul, smul_eq_mul,
      Nat.cast_one]; dsimp only [a, b]
    linear_combination (a₀ : ℚ_[p]) * u ^ 3 * hpow3 + (b₀ : ℚ_[p]) * u * hpow1
  simp_rw [hPeval]
  rw [← univarOscIntFull_def, ← completeExpSum_eq_univarOscIntFull 1 Q, completeExpSum_def,
    Complex.real_smul, pow_one, pow_one, ← mul_assoc,
    show (((p : ℝ) ^ (-((r - 1 : ℕ) : ℤ)) : ℝ) : ℂ) * ((p : ℂ))⁻¹ = (p : ℂ) ^ (-(r : ℤ)) by
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      push_cast; rw [← zpow_neg_one (p : ℂ), ← zpow_add₀ hpC]; congr 1; omega]
  congr 1; have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact sum_range_exp_eq_zmod (N := p) (fun t ↦ Q.eval t)
    (fun x ↦ (a₀ : ZMod p) * x ^ 3 + (b₀ : ZMod p) * x) fun t ↦ by simp [Q]
end CubicSharpness

section LowDegreeCompleteExpSums
variable {p : ℕ} [Fact p.Prime]

/-- Section 1 degree `d = 1` illustration (L106–109): for `f(X) = b X` (`b ≠ 0`), shifting by
`c = b` gives `f - C b * X = 0`, `S_m(f - C b * X) = 1`, `J_{p^{-m} f} = 0`, and
`‖S_m(f - C b * X)‖ = (max 1 J_{p^{-m} f})⁻¹`. -/
theorem completeExpSum_deg_one (m : ℕ) {b : ℤ} (hb : b ≠ 0) :
    let f : ℤ[X] := C b * X
    let P : ℚ_[p][X] := ((p : ℚ_[p]) ^ (-(m : ℤ))) • f.map (Int.castRingHom ℚ_[p])
    f.natDegree = 1 ∧ f - C b * X = 0 ∧ completeExpSum p m (f - C b * X) = 1 ∧
      univarJInf P = 0 ∧ ‖completeExpSum p m (f - C b * X)‖ = (max 1 (univarJInf P))⁻¹ := by
  intro f P; have hdeg_f : f.natDegree = 1 := natDegree_C_mul_X b hb
  have hsum : completeExpSum p m (f - C b * X) = 1 := by
    rw [sub_self, completeExpSum_def]
    simp [pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0)]
  have hJ0 : univarJInf P = 0 := by
    obtain ⟨z, -, hz⟩ := exists_mem_padicIntSet_univarJ_eq_univarJInf P
    have hP_deg : P.natDegree ≤ 1 :=
      (natDegree_smul_le _ _).trans (natDegree_map_le.trans hdeg_f.le)
    exact hz ▸ le_antisymm
      ((univarJ_le_iff le_rfl).mpr fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
      (univarJ_nonneg P z)
  exact ⟨hdeg_f, sub_self _, hsum, hJ0, by rw [hsum, hJ0]; norm_num⟩

private lemma quad_gauss_sq (hp2 : 2 < p) {m k : ℕ} [NeZero (p ^ m)] [NeZero (p ^ k)]
    (hkm : k ≤ m) {b u : ℤ} (hu : b = (p : ℤ) ^ k * u) (hu_ndvd : ¬ (p : ℤ) ∣ u) (e : ℤ) :
    let S : ℂ := ∑ x : ZMod (p ^ m),
      (ZMod.stdAddChar ((b : ZMod (p ^ m)) * x ^ 2 + (e : ZMod (p ^ m)) * x) : ℂ)
    S * starRingEnd ℂ S = ((p ^ m : ℕ) : ℂ) *
      if (e : ZMod (p ^ k)) = 0 then ((p ^ k : ℕ) : ℂ) else 0 := by
  let r : ℕ := m - k; have hkr : k + r = m := Nat.add_sub_of_le hkm
  have := neZero_p_pow p r; have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hm_eq : (p : ℤ) ^ m = (p : ℤ) ^ k * (p : ℤ) ^ r := by rw [← pow_add, hkr]
  intro S
  have hS_sq : S * starRingEnd ℂ S = ∑ h : ZMod (p ^ m),
      (ZMod.stdAddChar ((b : ZMod (p ^ m)) * h ^ 2 + (e : ZMod (p ^ m)) * h) : ℂ) *
        if (2 : ZMod (p ^ m)) * (b : ZMod (p ^ m)) * h = 0 then ((p ^ m : ℕ) : ℂ) else 0 := by
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    trans ∑ h : ZMod (p ^ m), ∑ y : ZMod (p ^ m),
        (ZMod.stdAddChar ((b : ZMod (p ^ m)) * h ^ 2 + (e : ZMod (p ^ m)) * h) : ℂ) *
          (ZMod.stdAddChar (((2 : ZMod (p ^ m)) * (b : ZMod (p ^ m)) * h) * y) : ℂ)
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦
        Fintype.sum_equiv (Equiv.addLeft y).symm _ _ fun x ↦ ?_
      rw [star_stdAddChar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; simp only [Equiv.addLeft_symm_apply]; ring
    · exact Finset.sum_congr rfl fun h _ ↦ by rw [← Finset.mul_sum, sum_stdAddChar_mul]
  have hzero_iff : ∀ h : ZMod (p ^ m),
      (2 : ZMod (p ^ m)) * (b : ZMod (p ^ m)) * h = 0 ↔ p ^ r ∣ h.val := fun h ↦ by
    rw [show (2 : ZMod (p ^ m)) * (b : ZMod (p ^ m)) * h =
          (((2 * b * (h.val : ℤ) : ℤ) : ZMod (p ^ m))) by push_cast; rw [ZMod.natCast_zmod_val],
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, hm_eq, hu,
      show 2 * ((p : ℤ) ^ k * u) * (h.val : ℤ) = (p : ℤ) ^ k * ((2 * u) * (h.val : ℤ)) by ring,
      mul_dvd_mul_iff_left (pow_ne_zero k (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
    have hcop : Nat.Coprime (p ^ r) (2 * u).natAbs :=
      Nat.Coprime.pow_left r ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd ↦ by
        rcases (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_or_dvd
            (Int.natCast_dvd.mpr hd) with h2 | hu'
        · have := Int.le_of_dvd (by norm_num) h2; omega
        · exact hu_ndvd hu')
    refine ⟨fun hd ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨2 * u * (q : ℤ), by
      have hqZ : (h.val : ℤ) = (p : ℤ) ^ r * q := by exact_mod_cast hq
      rw [hqZ]; ring⟩⟩
    have h1 := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    exact hcop.dvd_of_dvd_mul_left h1
  classical
  rw [hS_sq, ← sum_stdAddChar_mul (N := p ^ k) (e : ZMod (p ^ k))]
  trans ((p ^ m : ℕ) : ℂ) * ∑ h ∈ Finset.univ.filter (fun h : ZMod (p ^ m) ↦ p ^ r ∣ h.val),
      (ZMod.stdAddChar ((b : ZMod (p ^ m)) * h ^ 2 + (e : ZMod (p ^ m)) * h) : ℂ)
  · rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hh : p ^ r ∣ h.val
    · rw [ite_eq_left_iff.mpr (absurd hh), ite_eq_left_iff.mpr (absurd ((hzero_iff h).mpr hh)),
        mul_comm]
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hh,
        ite_eq_right_iff.mpr fun h0 ↦ absurd ((hzero_iff h).mp h0) hh, mul_zero]
  · congr 1
    refine Finset.sum_bij (fun (h : ZMod (p ^ m)) _ ↦ ((h.val / p ^ r : ℕ) : ZMod (p ^ k)))
      (fun _ _ ↦ Finset.mem_univ _) (fun h₁ hh₁ h₂ hh₂ heq ↦ ?_) (fun t _ ↦ ?_) (fun h hh ↦ ?_)
    · have hq : ∀ h : ZMod (p ^ m), h.val / p ^ r < p ^ k := fun h ↦ by
        rw [Nat.div_lt_iff_lt_mul hpr, ← pow_add, hkr]; exact h.val_lt
      exact ZMod.val_injective (p ^ m) (by
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hh₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hh₂).2,
          ← ZMod.val_natCast_of_lt (hq h₁), ← ZMod.val_natCast_of_lt (hq h₂), heq])
    · have hlt : p ^ r * t.val < p ^ m := by
        rw [← hkr, pow_add, mul_comm (p ^ k)]; exact Nat.mul_lt_mul_of_pos_left t.val_lt hpr
      exact ⟨((p ^ r * t.val : ℕ) : ZMod (p ^ m)), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hlt]; exact dvd_mul_right _ _⟩, by
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hpr, ZMod.natCast_zmod_val]⟩
    · set q : ℕ := h.val / p ^ r
      have hh_eq : h = ((p ^ r * q : ℕ) : ZMod (p ^ m)) := by
        rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hh).2, ZMod.natCast_zmod_val]
      have hbh2 : (b : ZMod (p ^ m)) * h ^ 2 = 0 := by
        rw [show (b : ZMod (p ^ m)) * h ^ 2 =
            (((b * ((p : ℤ) ^ r * q) ^ 2 : ℤ) : ZMod (p ^ m))) by rw [hh_eq]; push_cast; rfl,
          ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, hm_eq, hu]
        exact ⟨(p : ℤ) ^ r * u * (q : ℤ) ^ 2, by ring⟩
      have hstd : ∀ {N : ℕ} [NeZero N], N = p ^ k * p ^ r →
          ZMod.stdAddChar (((p ^ r : ℕ) * (e * (q : ℤ)) : ℤ) : ZMod N) =
            ZMod.stdAddChar ((e * (q : ℤ) : ℤ) : ZMod (p ^ k)) := by
        rintro N _ rfl; exact ZMod.stdAddChar_intCast_natCast_mul (e * (q : ℤ))
      rw [hbh2, zero_add, show (e : ZMod (p ^ m)) * h =
          (((p ^ r : ℕ) * (e * (q : ℤ)) : ℤ) : ZMod (p ^ m)) by rw [hh_eq]; push_cast; ring,
        show (e : ZMod (p ^ k)) * (q : ZMod (p ^ k)) = ((e * (q : ℤ) : ℤ) : ZMod (p ^ k)) by
          push_cast; rfl, hstd (by rw [← pow_add, hkr])]

/-- Section 1 degree `d = 2` exact evaluation (L110–118) for odd primes `p > 2`: for
`f(X) = b X² + e X` (`b ≠ 0`) with `k = (b : ℚ_[p]).valuation.toNat` (`‖(b : ℚ_[p])‖ = p^{-k}`),
`J_{p^{-m} f} = p^{(m - k)/2}` and `‖S_m(f)‖ = (max 1 J_{p^{-m} f})⁻¹` when `p ^ min m k ∣ e`
(and `0` otherwise). -/
theorem norm_completeExpSum_deg_two (hp2 : 2 < p) (m : ℕ) {b : ℤ} (hb : b ≠ 0) (e : ℤ) :
    let f : ℤ[X] := C b * X ^ 2 + C e * X
    let k : ℕ := ((b : ℚ_[p]).valuation).toNat
    let J : ℝ := univarJInf (((p : ℚ_[p]) ^ (-(m : ℤ))) • f.map (Int.castRingHom ℚ_[p]))
    ‖(b : ℚ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)) ∧ J = (p : ℝ) ^ (((m : ℝ) - (k : ℝ)) / 2) ∧
      ‖completeExpSum p m f‖ = (if (p : ℤ) ^ min m k ∣ e then (max 1 J)⁻¹ else 0) ∧
      ((p : ℤ) ^ min m k ∣ e → m ≤ k → ‖completeExpSum p m f‖ = 1) ∧
      ((p : ℤ) ^ min m k ∣ e → k ≤ m →
        ‖completeExpSum p m f‖ = (p : ℝ) ^ (-(((m - k : ℕ) : ℝ) / 2))) := by
  intro f k J; have hb_ne : (b : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hb_norm : ‖(b : ℚ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation hb_ne,
      Int.toNat_of_nonneg (by rw [Padic.valuation_intCast]; exact Nat.cast_nonneg _)]
  obtain ⟨u, hu⟩ : (p : ℤ) ^ k ∣ b := by
    simpa [Nat.cast_pow] using (Padic.norm_int_le_pow_iff_dvd (p := p) b k).mp hb_norm.le
  have hu_ndvd : ¬ (p : ℤ) ∣ u := fun ⟨w, hw⟩ ↦ by
    have hle := (Padic.norm_int_le_pow_iff_dvd (p := p) b (k + 1)).mpr
      ⟨w, by rw [hu, hw, pow_succ]; ring⟩
    rw [hb_norm] at hle; have := (zpow_le_zpow_iff_right₀ (one_lt_p (p := p))).mp hle; omega
  set P : ℚ_[p][X] := ((p : ℚ_[p]) ^ (-(m : ℤ))) • f.map (Int.castRingHom ℚ_[p])
  have hJ_val : J = (p : ℝ) ^ (((m : ℝ) - (k : ℝ)) / 2) := by
    have hP_eq : P = C ((p : ℚ_[p]) ^ (-(m : ℤ)) * (b : ℚ_[p])) * X ^ 2 +
        C ((p : ℚ_[p]) ^ (-(m : ℤ)) * (e : ℚ_[p])) * X := by
      simp [P, f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        smul_add, ← smul_eq_C_mul]
    have hP_deg : P.natDegree = 2 := by
      have h1 : (C ((p : ℚ_[p]) ^ (-(m : ℤ)) * (b : ℚ_[p])) * X ^ 2).natDegree = 2 :=
        natDegree_C_mul_X_pow 2 _ (mul_ne_zero (zpow_ne_zero _ (p_ne (p := p))) hb_ne)
      rw [hP_eq, natDegree_add_eq_left_of_natDegree_lt
        (h1.symm ▸ (natDegree_C_mul_le _ _).trans_lt (by simp)), h1]
    have hP_h2 : P.hasseDeriv 2 = C ((p : ℚ_[p]) ^ (-(m : ℤ)) * (b : ℚ_[p])) := by
      rw [hP_eq, map_add, hasseDeriv_C_mul_X_pow, ← pow_one X, hasseDeriv_C_mul_X_pow]
      norm_num [Nat.choose]
    obtain ⟨z, -, hz⟩ := exists_mem_padicIntSet_univarJ_eq_univarJInf P
    have hJz : univarJ P z = ‖(P.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹) := le_antisymm
      ((univarJ_le_iff (Real.rpow_nonneg (norm_nonneg _) _)).mpr fun j hj ↦ by
        rw [hP_deg, Finset.mem_Icc] at hj; rw [show j = 2 by omega]; norm_num)
      (hasseDeriv_rpow_le_univarJ P z le_rfl)
    change univarJInf P = _
    rw [← hz, hJz, hP_h2, eval_C, norm_mul, norm_p_zpow, neg_neg, hb_norm,
      ← zpow_add₀ (p_pos (p := p)).ne', zpow_rpow_eq (p_pos (p := p))]; congr 1; push_cast; ring
  have hmax_le : m ≤ k → (max 1 J)⁻¹ = 1 := fun hmk ↦ by
    rw [hJ_val, max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (one_lt_p (p := p)).le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr hmk)) (by norm_num))),
      inv_one]
  have hmax_ge : k ≤ m → (max 1 J)⁻¹ = (p : ℝ) ^ (-(((m - k : ℕ) : ℝ) / 2)) := fun hkm ↦ by
    rw [hJ_val, show ((m : ℝ) - (k : ℝ)) / 2 = ((m - k : ℕ) : ℝ) / 2 by rw [Nat.cast_sub hkm],
      max_eq_right (Real.one_le_rpow (one_lt_p (p := p)).le (by positivity)),
      ← Real.rpow_neg (p_pos (p := p)).le]
  have := neZero_p_pow p m
  let S : ℂ := ∑ x : ZMod (p ^ m),
    (ZMod.stdAddChar ((b : ZMod (p ^ m)) * x ^ 2 + (e : ZMod (p ^ m)) * x) : ℂ)
  have hnorm_sum : ‖completeExpSum p m f‖ = ((p : ℝ) ^ m)⁻¹ * ‖S‖ := by
    have hsum : completeExpSum p m f = ((p : ℂ) ^ m)⁻¹ * S := by
      rw [completeExpSum_def]; congr 1
      simpa [Nat.cast_pow] using sum_range_exp_eq_zmod (N := p ^ m) (fun t ↦ f.eval t)
        (fun x ↦ (b : ZMod (p ^ m)) * x ^ 2 + (e : ZMod (p ^ m)) * x) fun t ↦ by simp [f]
    rw [hsum, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hmain : ‖completeExpSum p m f‖ = if (p : ℤ) ^ min m k ∣ e then (max 1 J)⁻¹ else 0 := by
    by_cases hmk : m ≤ k
    · have hbm : (b : ZMod (p ^ m)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
        exact (pow_dvd_pow (p : ℤ) hmk).trans ⟨u, hu⟩
      have he_iff : (e : ZMod (p ^ m)) = 0 ↔ (p : ℤ) ^ min m k ∣ e := by
        rw [min_eq_left hmk, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
      have hS_lin : S = if (p : ℤ) ^ min m k ∣ e then ((p ^ m : ℕ) : ℂ) else 0 := by
        simpa [S, hbm, he_iff] using sum_stdAddChar_mul (N := p ^ m) (e : ZMod (p ^ m))
      rw [hnorm_sum, hS_lin, hmax_le hmk]; split_ifs
      · rw [Complex.norm_natCast, Nat.cast_pow,
          inv_mul_cancel₀ (pow_ne_zero m (p_pos (p := p)).ne')]
      · simp
    · have hkm : k ≤ m := by omega
      have := neZero_p_pow p k; have hS_sq2 := quad_gauss_sq (p := p) hp2 hkm hu hu_ndvd e
      have hnorm_sq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have he_iff : (e : ZMod (p ^ k)) = 0 ↔ (p : ℤ) ^ min m k ∣ e := by
        rw [min_eq_right hkm, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
      rw [hmax_ge hkm]; split_ifs with he_dvd
      · have hS_sq_real : ‖S‖ ^ 2 = (p : ℝ) ^ m * (p : ℝ) ^ k := by
          simp only [he_iff.mpr he_dvd, ↓reduceIte] at hS_sq2
          exact Complex.ofReal_injective (by rw [hnorm_sq, hS_sq2]; push_cast; rfl)
        have hrhs : ((p : ℝ) ^ (-(((m - k : ℕ) : ℝ) / 2))) ^ 2 =
            (p : ℝ) ^ (-((m - k : ℕ) : ℤ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (p_pos (p := p)).le,
            show -(((m - k : ℕ) : ℝ) / 2) * (2 : ℕ) = ((-((m - k : ℕ) : ℤ) : ℤ) : ℝ) by
              push_cast; ring, Real.rpow_intCast]
        exact eq_of_sq_eq_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos (p_pos (p := p)) _).le (by
          rw [hrhs, hnorm_sum, mul_pow, inv_pow, hS_sq_real, ← zpow_natCast (p : ℝ),
            ← zpow_natCast (p : ℝ), ← zpow_natCast ((p : ℝ) ^ (m : ℤ)), ← zpow_mul, ← zpow_neg,
            ← zpow_add₀ (p_pos (p := p)).ne', ← zpow_add₀ (p_pos (p := p)).ne']; congr 1; omega)
      · simp only [mt he_iff.mp he_dvd, ↓reduceIte, mul_zero] at hS_sq2
        have hS0 : ‖S‖ ^ 2 = 0 := Complex.ofReal_injective (by rw [hnorm_sq, hS_sq2]; simp)
        rw [hnorm_sum, (by nlinarith [norm_nonneg S] : ‖S‖ = 0), mul_zero]
  exact ⟨hb_norm, hJ_val, hmain, fun hd hmk ↦ by simp [hmain, hd, hmax_le hmk],
    fun hd hkm ↦ by simp [hmain, hd, hmax_ge hkm]⟩
end LowDegreeCompleteExpSums

section VerifiedErrata
variable {p : ℕ} [Fact p.Prime]

/-- Verified Erratum #2 (eq. (2), L99): the extra `p^{-m}` factor on the RHS
fails for `f(X) = X²` at every odd prime `p > 2`, every `K : ℝ`, and every `a ≠ 0, c : ℤ`. -/
theorem erratum2_exp_sum_below_counterexample (hp2 : 2 < p) (K : ℝ) {a : ℤ} (ha : a ≠ 0)
    (c : ℤ) :
    let f : ℤ[X] := X ^ 2
    ∃ m : ℕ,
      K * (p : ℝ) ^ (-(m : ℤ)) *
        (max 1 (univarJInf (((p : ℚ_[p]) ^ (-(m : ℤ))) •
          (a • (f - C c * X)).map (Int.castRingHom ℚ_[p]))))⁻¹ <
        ‖completeExpSum p m (a • (f - C c * X))‖ := by
  intro f; let k : ℕ := ((a : ℚ_[p]).valuation).toNat
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt K; let m : ℕ := max k m₀
  have hm_gt : K < (p : ℝ) ^ m := by
    have h1 : (m : ℝ) < (p : ℝ) ^ m := by
      exact_mod_cast Nat.lt_pow_self (Fact.out : p.Prime).one_lt (n := m)
    have h2 : (m₀ : ℝ) ≤ m := by exact_mod_cast le_max_right k m₀
    linarith
  have hpoly : a • (f - C c * X) = C a * X ^ 2 + C (-(a * c)) * X := by
    rw [smul_eq_C_mul]; simp only [f, map_neg, map_mul]; ring
  obtain ⟨ha_norm, -, hmain, -, -⟩ := norm_completeExpSum_deg_two (p := p) hp2 m ha (-(a * c))
  have hdvd : (p : ℤ) ^ min m k ∣ -(a * c) := (pow_dvd_pow (p : ℤ) (min_le_right m k)).trans
    ((by simpa [Nat.cast_pow] using (Padic.norm_int_le_pow_iff_dvd (p := p) a k).mp ha_norm.le :
      (p : ℤ) ^ k ∣ a).trans (dvd_neg.mpr (dvd_mul_right a c)))
  refine ⟨m, ?_⟩
  rw [hpoly, hmain, ite_eq_left_iff.mpr (absurd hdvd)]
  have hK_lt : K * (p : ℝ) ^ (-(m : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_one (pow_pos (p_pos (p := p)) m)]
    exact hm_gt
  have hinv_pos : 0 < (max 1 (univarJInf (((p : ℚ_[p]) ^ (-(m : ℤ))) •
      (C a * X ^ 2 + C (-(a * c)) * X).map (Int.castRingHom ℚ_[p]))))⁻¹ :=
    inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  simpa [one_mul] using mul_lt_mul_of_pos_right hK_lt hinv_pos

/-- Verified Erratum #3a (Sections 11–12, L1855 & L1903): on the Section 5 cubic (`p > 3`,
`r ≥ 1`), the non-power-of-`p` threshold `H = p^{r - 1/4}` satisfies `p^{r - 1} < H ≤ p^r`,
`H` is not an integer power of `p`, and `univarOscInt P H = univarOscIntFull P`. -/
theorem erratum3a_non_pow_H_counterexample [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (hp3 : 3 < p) {r : ℕ} (hr : 1 ≤ r) {a₀ b₀ : ℤ}
    (ha₀ : ¬ (p : ℤ) ∣ a₀) (hb₀ : ¬ (p : ℤ) ∣ b₀)
    (hns : ∀ s : ZMod p, (3 : ZMod p) * (a₀ : ZMod p) * s ^ 2 + (b₀ : ZMod p) ≠ 0) :
    let a : ℚ_[p] := (a₀ : ℚ_[p]) * (p : ℚ_[p]) ^ (-(3 * (r : ℤ) - 2))
    let b : ℚ_[p] := (b₀ : ℚ_[p]) * (p : ℚ_[p]) ^ (-(r : ℤ))
    let P : ℚ_[p][X] := C a * X ^ 3 + C b * X
    let H : ℝ := (p : ℝ) ^ ((r : ℝ) - 1 / 4)
    (p : ℝ) ^ ((r : ℤ) - 1) < H ∧ H ≤ (p : ℝ) ^ (r : ℤ) ∧
      (¬ ∃ s : ℤ, H = (p : ℝ) ^ s) ∧ univarOscInt P H = univarOscIntFull P := by
  intro a b P H
  have hlt1 : (p : ℝ) ^ ((r : ℤ) - 1) < H := p_zpow_lt_rpow (by push_cast; linarith)
  have hlt2 : H < (p : ℝ) ^ (r : ℤ) := p_rpow_lt_zpow (by push_cast; linarith)
  obtain ⟨hHinf, -⟩ := section5_cubic_sharpness_claim (p := p) hp3 hr ha₀ hb₀ hns
  refine ⟨hlt1, hlt2.le, fun ⟨s, hs⟩ ↦ by
      have := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp (hs ▸ hlt1)
      have := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp (hs ▸ hlt2); omega, ?_⟩
  rw [univarOscInt_def, univarOscIntFull_def,
    show {z ∈ padicIntSet p | H ≤ univarH P z} = padicIntSet p from Set.ext fun z ↦
      ⟨(·.1), fun hz ↦ ⟨hz, hlt2.le.trans (hHinf.symm.trans_le (univarHInf_le hz))⟩⟩]

/-- Verified Erratum #3b (Section 13, L1968 & L2023): shifting the Section 5 cubic by `1`
(`r ≥ 2`, `p > 3`) produces `P` with `P(0) = 0`, `deg P = 3`, `∃ j ≥ 2, 1 < ‖P.coeff j‖`,
empty inner piece `ℱ'' = {z ∈ univarFStar P (p^r) r | ‖z‖ < p^{-r+2}} = ∅`, and `p - 1`
points `z_w = 1 + p^{r-1} w` (`1 ≤ w < p`) with `‖z_w‖ ≥ p^{-r+2}` whose pairwise disjoint
`p^{-r}`-balls all lie inside `univarFStar P (p^r) r` (refuting `# ℱ' ≲_d 1`). -/
theorem erratum3b_FPrime_card_counterexample (hp3 : 3 < p) {r : ℕ} (hr : 2 ≤ r)
    {a₀ b₀ : ℤ} (ha₀ : ¬ (p : ℤ) ∣ a₀) (hb₀ : ¬ (p : ℤ) ∣ b₀)
    (hns : ∀ s : ZMod p, (3 : ZMod p) * (a₀ : ZMod p) * s ^ 2 + (b₀ : ZMod p) ≠ 0) :
    let a : ℚ_[p] := (a₀ : ℚ_[p]) * (p : ℚ_[p]) ^ (-(3 * (r : ℤ) - 2))
    let b : ℚ_[p] := (b₀ : ℚ_[p]) * (p : ℚ_[p]) ^ (-(r : ℤ))
    let P : ℚ_[p][X] := C a * (X - 1) ^ 3 + C b * (X - 1) - C (a * (-1) ^ 3 + b * (-1))
    let zPt : ℕ → ℚ_[p] := fun w ↦ 1 + (p : ℚ_[p]) ^ (r - 1) * (w : ℚ_[p])
    P.coeff 0 = 0 ∧ P.natDegree = 3 ∧ (∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖) ∧
      {z ∈ univarFStar P ((p : ℝ) ^ (r : ℤ)) r | ‖z‖ < (p : ℝ) ^ (-(r : ℤ) + 2)} = ∅ ∧
      (∀ w ∈ Finset.Ico 1 p,
        zPt w ∈ univarFStar P ((p : ℝ) ^ (r : ℤ)) r ∧
          (p : ℝ) ^ (-(r : ℤ) + 2) ≤ ‖zPt w‖ ∧
          padicBall p (zPt w) ((p : ℝ) ^ (-(r : ℤ))) ⊆ univarFStar P ((p : ℝ) ^ (r : ℤ)) r) ∧
      Set.PairwiseDisjoint (Finset.Ico 1 p : Set ℕ)
        (fun w ↦ padicBall p (zPt w) ((p : ℝ) ^ (-(r : ℤ)))) := by
  intro a b P zPt; let P₀ : ℚ_[p][X] := C a * X ^ 3 + C b * X
  obtain ⟨ha_norm, hb_norm, h3a_norm⟩ := cubic_ab_norms (p := p) hp3 r ha₀ hb₀
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha_norm ▸ zpow_pos (p_pos (p := p)) _)
  have hP_exp : P = C a * X ^ 3 + C (-(3 * a)) * X ^ 2 + C (3 * a + b) * X := by
    simp only [P, map_add, map_neg, map_mul, map_pow, map_one, map_ofNat]; ring
  have hcoeff : P.coeff 0 = 0 ∧ P.coeff 1 = 3 * a + b ∧ P.coeff 2 = -(3 * a) ∧ P.coeff 3 = a := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [hP_exp]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]; norm_num)
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hcoeff
  have hdeg : P.natDegree = 3 := by
    have h1 : (C a * X ^ 3 : ℚ_[p][X]).natDegree = 3 := natDegree_C_mul_X_pow 3 a ha0
    have h2 : (C (-(3 * a)) * X ^ 2 + C (3 * a + b) * X : ℚ_[p][X]).natDegree < 3 :=
      (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt (by simp))
        ((natDegree_C_mul_le _ _).trans_lt (by simp)))
    rw [hP_exp, add_assoc, natDegree_add_eq_left_of_natDegree_lt (h1.symm ▸ h2), h1]
  have hP_d1 : ∀ z, P.derivative.eval z = P₀.derivative.eval (z - 1) := fun z ↦ by
    rw [hP_exp, cubic_deriv]
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
      derivative_X, mul_one, eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring
  have hP_d2 : ∀ z, (P.hasseDeriv 2).eval z = (P₀.hasseDeriv 2).eval (z - 1) := fun z ↦ by
    rw [hP_exp, map_add, map_add, hasseDeriv_C_mul_X_pow, hasseDeriv_C_mul_X_pow, ← pow_one X,
      hasseDeriv_C_mul_X_pow, cubic_hasseDeriv_two]; norm_num [Nat.choose]; ring
  have hP_d3 : ∀ z, (P.hasseDeriv 3).eval z = (P₀.hasseDeriv 3).eval (z - 1) := fun z ↦ by
    rw [hP_exp, map_add, map_add, hasseDeriv_C_mul_X_pow, hasseDeriv_C_mul_X_pow, ← pow_one X,
      hasseDeriv_C_mul_X_pow, cubic_hasseDeriv_three]; norm_num [Nat.choose]
  have hP_J : ∀ z, univarJ P z = univarJ P₀ (z - 1) := fun z ↦ le_antisymm
    ((univarJ_le_iff (univarJ_nonneg _ _)).mpr fun k hk ↦ by
      rw [hdeg, Finset.mem_Icc] at hk; rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
      · exact hP_d2 z ▸ hasseDeriv_rpow_le_univarJ P₀ (z - 1) le_rfl
      · exact hP_d3 z ▸ hasseDeriv_rpow_le_univarJ P₀ (z - 1) (by norm_num))
    ((univarJ_le_iff (univarJ_nonneg _ _)).mpr fun k hk ↦ by
      rw [cubic_natDegree ha0, Finset.mem_Icc] at hk
      rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
      · exact (hP_d2 z).symm ▸ hasseDeriv_rpow_le_univarJ P z le_rfl
      · exact (hP_d3 z).symm ▸ hasseDeriv_rpow_le_univarJ P z (by norm_num))
  have hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖ :=
    ⟨3, by norm_num, by rw [hc3, ha_norm]; exact one_lt_zpow₀ (one_lt_p (p := p)) (by omega)⟩
  have hmaxIdx : maxGaussIndex P = 3 := by
    have hgauss : padicGaussNorm P = (p : ℝ) ^ (3 * (r : ℤ) - 2) := le_antisymm (by
      rw [padicGaussNorm_def, Finset.sup'_le_iff]; intro j hj; rw [hdeg, Finset.mem_range] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · rw [hc0, norm_zero]; exact (zpow_pos (p_pos (p := p)) _).le
      · rw [hc1, norm_add_eq_left_of_lt
          (by rw [hb_norm, h3a_norm]; exact zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by omega)),
          h3a_norm]
      · rw [hc2, norm_neg, h3a_norm]
      · rw [hc3, ha_norm]) ((by rw [hc3, ha_norm] : ‖P.coeff 3‖ = _) ▸
        norm_coeff_le_padicGaussNorm P 3)
    classical
    refine le_antisymm (hdeg ▸ maxGaussIndex_le_natDegree P) (by
      rw [maxGaussIndex_def]; exact Finset.le_max' _ 3 (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by rw [hdeg]; omega), by rw [hc3, ha_norm, hgauss]⟩))
  refine ⟨hc0, hdeg, hgt, ?_, ?_, ?_⟩
  · refine eq_empty_iff_forall_notMem.mpr fun z ⟨hzF, hz_lt⟩ ↦ ?_
    have hz1 : ‖z‖ < 1 :=
      hz_lt.trans_le (zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega))
    have hzm1 : ‖z - 1‖ = 1 := by
      rw [show z - 1 = (-1) + z by ring, norm_add_eq_left_of_lt (by simpa using hz1), norm_neg,
        norm_one]
    have hd_norm : ‖P.derivative.eval z‖ = (p : ℝ) ^ (3 * (r : ℤ) - 2) := by
      rw [hP_d1, cubic_deriv, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_C]
      have ht1 : ‖(3 : ℚ_[p]) * a * (z - 1) ^ 2‖ = (p : ℝ) ^ (3 * (r : ℤ) - 2) := by
        rw [norm_mul, norm_pow, h3a_norm, hzm1, one_pow, mul_one]
      rw [norm_add_eq_left_of_lt
        (by rw [hb_norm, ht1]; exact zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by omega)), ht1]
    have hle : (p : ℝ) ^ (3 * (r : ℤ) - 2) ≤ (p : ℝ) ^ (r : ℤ) :=
      hd_norm ▸ (mem_univarDiagSet_iff.mp (mem_univarFStar_iff.mp hzF).1).2.2.2.1
    have := (zpow_le_zpow_iff_right₀ (one_lt_p (p := p))).mp hle; omega
  · intro w hw; obtain ⟨hw1, hwp⟩ := Finset.mem_Ico.mp hw
    have hw_norm : ‖(w : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hwp))
    have hzw_sub : zPt w - 1 = (p : ℚ_[p]) ^ ((r : ℤ) - 1) * (w : ℚ_[p]) := by
      simp only [zPt, add_sub_cancel_left]; congr 1; rw [← zpow_natCast]; congr 1; omega
    obtain ⟨-, hHt, hd1t, hJt, hd2t, -⟩ :=
      cubic_unit_eval (p := p) hp3 (by omega : 1 ≤ r) ha₀ hb₀ hns hw_norm
    have hzw_norm : ‖zPt w‖ = 1 := by
      simpa [zPt] using norm_add_eq_left_of_lt (x := (1 : ℚ_[p])) (by
        rw [norm_one, norm_mul, norm_pow, Padic.norm_p, hw_norm, mul_one, inv_pow, ← zpow_natCast,
          ← zpow_neg]; exact zpow_lt_one_of_neg₀ (one_lt_p (p := p)) (by omega))
    have hd1 : ‖P.derivative.eval (zPt w)‖ = (p : ℝ) ^ (r : ℤ) := hP_d1 _ ▸ hzw_sub ▸ hd1t
    have hd2 : ‖(P.hasseDeriv 2).eval (zPt w)‖ = (p : ℝ) ^ (2 * (r : ℤ) - 1) :=
      hP_d2 _ ▸ hzw_sub ▸ hd2t
    have hd3 : ‖(P.hasseDeriv 3).eval (zPt w)‖ = (p : ℝ) ^ (3 * (r : ℤ) - 2) := by
      rw [hP_d3, cubic_hasseDeriv_three, eval_C, ha_norm]
    have hz_in : zPt w ∈ univarFStar P ((p : ℝ) ^ (r : ℤ)) r := by
      rw [mem_univarFStar_iff, mem_univarDiagSet_iff]
      refine ⟨⟨by rw [mem_padicIntSet_iff, hzw_norm],
          by rw [hP_J, hzw_sub, hJt]; exact p_zpow_lt_rpow (by push_cast; linarith),
          by rw [hP_J, hzw_sub, hJt]; exact p_rpow_le_zpow (by push_cast; linarith),
          hd1.le, by rw [univarH_eq_max_deriv_univarJ, hP_d1, hP_J,
            ← univarH_eq_max_deriv_univarJ, hzw_sub, hHt]⟩, ?_, ?_, ?_⟩
      · intro k hk3 hkn; rw [hmaxIdx] at hkn
        rw [show k = 3 by omega, hd3, hd2, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num,
          zpow_rpow_eq (p_pos (p := p)), zpow_rpow_eq (p_pos (p := p))]
        exact Real.rpow_lt_rpow_of_exponent_lt (one_lt_p (p := p)) (by push_cast; linarith)
      · rw [hd2, hd1, zpow_rpow_eq (p_pos (p := p))]
        exact p_rpow_lt_zpow (by push_cast; linarith)
      · intro k hk2 hkn; rw [hmaxIdx] at hkn; rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
        · rw [hd2, show (2 - 1 : ℕ) = 1 from rfl, hasseDeriv_one', hd1,
            ← zpow_add₀ (p_pos (p := p)).ne']
          exact zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by omega)
        · rw [hd3, show (3 - 1 : ℕ) = 2 from rfl, hd2, ← zpow_add₀ (p_pos (p := p)).ne']
          exact zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by omega)
    exact ⟨hz_in, hzw_norm.symm ▸ zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega),
      fun z hz ↦ (univarFStar_hasseDeriv_const_on_ball (by omega) hc0 hgt hz_in hz).2⟩
  · intro w₁ hw₁ w₂ hw₂ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
    obtain ⟨hw₁1, hw₁p⟩ := Finset.mem_Ico.mp hw₁; obtain ⟨hw₂1, hw₂p⟩ := Finset.mem_Ico.mp hw₂
    have hndvd : ¬ (p : ℤ) ∣ ((w₁ : ℤ) - (w₂ : ℤ)) := fun hd ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := Int.le_of_dvd (by omega : (0 : ℤ) < (w₂ : ℤ) - (w₁ : ℤ)) (dvd_sub_comm.mp hd)
        omega
      · have := Int.le_of_dvd (by omega : (0 : ℤ) < (w₁ : ℤ) - (w₂ : ℤ)) hd; omega
    have hle : ‖zPt w₁ - zPt w₂‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := by
      rw [show zPt w₁ - zPt w₂ = (z - zPt w₂) + (-(z - zPt w₁)) by ring]
      exact (Padic.nonarchimedean _ _).trans
        (max_le (mem_padicBall_iff.mp hz₂) (by rw [norm_neg]; exact mem_padicBall_iff.mp hz₁))
    rw [show zPt w₁ - zPt w₂ = (p : ℚ_[p]) ^ (r - 1) * (((w₁ : ℤ) - (w₂ : ℤ) : ℤ) : ℚ_[p]) by
        simp only [zPt]; push_cast; ring, norm_mul, norm_int_eq_one_of_not_dvd hndvd, mul_one,
      norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg] at hle
    have := (zpow_le_zpow_iff_right₀ (one_lt_p (p := p))).mp hle; omega

/-- Verified Erratum #4 (Section 1, L110–118): for any odd prime `p > 2`, the quadratic
`f(X) = p X² + X` (`k = 1 = m`) has `univarJInf (p⁻¹ • f) = 1` and `(max 1 J)⁻¹ = 1`, yet
`‖completeExpSum p 1 f‖ = 0` because `p ^ min 1 1 ∤ 1`. -/
theorem erratum4_deg_two_linear_counterexample (hp2 : 2 < p) :
    let f : ℤ[X] := C (p : ℤ) * X ^ 2 + C 1 * X
    let J : ℝ := univarJInf (((p : ℚ_[p]) ^ (-(1 : ℤ))) • f.map (Int.castRingHom ℚ_[p]))
    f.natDegree = 2 ∧ ‖((p : ℤ) : ℚ_[p])‖ = (p : ℝ)⁻¹ ∧ J = 1 ∧
      (max 1 J)⁻¹ = 1 ∧ ‖completeExpSum p 1 f‖ = 0 := by
  intro f J
  have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨hb_norm, hJ_eq, hmain, -, -⟩ := norm_completeExpSum_deg_two (p := p) hp2 1 hpz 1
  have hk1 : (((p : ℤ) : ℚ_[p]).valuation).toNat = 1 := by
    rw [Int.cast_natCast, Padic.valuation_p]; rfl
  have hJ1 : J = 1 := by
    dsimp [J, f]
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, hJ_eq, hk1]
    norm_num
  have hndvd : ¬ (p : ℤ) ^ min 1 (((p : ℤ) : ℚ_[p]).valuation).toNat ∣ (1 : ℤ) := by
    rw [hk1, min_self, pow_one]; intro hd
    have := Int.le_of_dvd one_pos hd; omega
  have hdeg : f.natDegree = 2 := by
    have h1 : (C (p : ℤ) * X ^ 2 : ℤ[X]).natDegree = 2 := natDegree_C_mul_X_pow 2 (p : ℤ) hpz
    have h2 : (C (1 : ℤ) * X : ℤ[X]).natDegree < 2 := (natDegree_C_mul_le _ _).trans_lt (by simp)
    rw [natDegree_add_eq_left_of_natDegree_lt (h1.symm ▸ h2), h1]
  refine ⟨hdeg, by rw [hb_norm, hk1]; simp, hJ1, by simp [hJ1], ?_⟩
  rw [hmain, ite_eq_right_iff.mpr fun h ↦ absurd h hndvd]
end VerifiedErrata
end Papers.arxiv_2012_08211
end
