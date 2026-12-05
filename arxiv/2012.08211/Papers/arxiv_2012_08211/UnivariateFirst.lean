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

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Univariate Decomposition and Reduction to the Ordered Derivative Chain

Formalizes the univariate specialization of Lemma 10.1 and Lemma 10.2, the tail
reduction `I_P(H) = I^{s_*} + O_d(H^{-1})`, the Hensel covering of `F_0, ..., F_{n-3}, F'_{n-2}`
in Sections 11 and 12 of `arXiv:2012.08211v1`, and the derivative bounds and local constancy on
`univarFStar` (`F''_{n-2}`), under standard Lean axioms.

## Source note

In `arXiv:2012.08211v1`, Section 12 writes the full monotone chain
`|P^{(n)}/n!|^{1/n} < ⋯ < |P''/2|^{1/2}` on `F_{n-2}`, whereas the partition `F_0, ..., F_{n-2}`
only enforces `|P^{(k)}/k!|^{1/k} < |P''/2|^{1/2}` for `3 ≤ k ≤ n`. Combining this strict maximum
condition with the adjacent-ratio bound `|P^{(k)}/k!| < p^{s_*} |P^{(k-1)}/(k-1)!|` (`2 ≤ k ≤ n`)
in `univarFStar` makes both the Section 11–12 Hensel ball covering and every derivative bound and
local constancy property of Section 12 hold unconditionally for `p > d`.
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

private lemma norm_natCast_le_one (m : ℕ) : ‖(m : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (m : ℤ)

private lemma norm_factorial_eq_one {k : ℕ} (hk : k < p) : ‖(k.factorial : ℚ_[p])‖ = 1 :=
  inv_eq_one.mp (inv_norm_factorial_padic_eq_one_of_lt_prime (p := p) hk)

private lemma norm_nat_eq_one {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) : ‖(k : ℚ_[p])‖ = 1 := by
  have h1 := norm_factorial_eq_one (p := p) hkp
  have h2 := norm_factorial_eq_one (p := p) (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hkp)
  have hfac : k.factorial = k * (k - 1).factorial := by
    cases k with | zero => omega | succ m => simp [Nat.factorial_succ]
  rw [hfac, Nat.cast_mul, norm_mul, h2, mul_one] at h1; exact h1

private lemma norm_iterate_deriv_eq_hasse {P : ℚ_[p][X]} {k : ℕ} (hk : k < p) (z : ℚ_[p]) :
    ‖(derivative^[k] P).eval z‖ = ‖(P.hasseDeriv k).eval z‖ := by
  rw [← hasseDeriv_eval_mul_factorial, norm_mul, norm_factorial_eq_one hk, mul_one]

private lemma padic_norm_le_zpow_of_lt_succ {x : ℚ_[p]} {m : ℤ}
    (hx : ‖x‖ < (p : ℝ) ^ (m + 1)) : ‖x‖ ≤ (p : ℝ) ^ m := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero]; exact (zpow_pos (p_pos (p := p)) m).le
  · rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
    have := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp hx
    exact zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega)

private lemma padic_zpow_le_norm_of_pred_lt {x : ℚ_[p]} {m : ℤ}
    (hx : (p : ℝ) ^ (m - 1) < ‖x‖) : (p : ℝ) ^ m ≤ ‖x‖ := by
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [norm_zero] at hx; linarith [zpow_pos (p_pos (p := p)) (m - 1)]
  rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
  have := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp hx
  exact zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega)

private lemma inv_norm_nat_le (N : ℕ) (hN : 1 ≤ N) : ‖(N : ℚ_[p])‖⁻¹ ≤ (N : ℝ) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hp : p.Prime := Fact.out
    by_cases hdvd : p ∣ N
    · obtain ⟨m, rfl⟩ := hdvd
      have hm1 : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | h
        · simp at hN
        · omega
      have ihm := ih m (lt_mul_of_one_lt_left hm1 hp.one_lt) hm1
      push_cast; rw [norm_mul, Padic.norm_p, mul_inv, inv_inv]
      exact mul_le_mul_of_nonneg_left ihm (Nat.cast_nonneg p)
    · rw [Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hdvd), inv_one]
      exact_mod_cast hN

private lemma hasseDeriv_eval_taylor (P : ℚ_[p][X]) (k : ℕ) (z₀ h : ℚ_[p]) :
    (P.hasseDeriv k).eval (z₀ + h) =
      ∑ l ∈ Finset.range (P.natDegree + 1),
        (((k + l).choose l : ℕ) : ℚ_[p]) * (P.hasseDeriv (k + l)).eval z₀ * h ^ l := by
  have hdeg : (taylor z₀ (P.hasseDeriv k)).natDegree < P.natDegree + 1 := by
    rw [natDegree_taylor]
    exact Nat.lt_succ_of_le ((natDegree_hasseDeriv_le P k).trans (Nat.sub_le _ _))
  rw [add_comm z₀ h, ← taylor_eval, eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [taylor_coeff]
  have hcomp := DFunLike.congr_fun (hasseDeriv_comp (R := ℚ_[p]) l k) P
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
  rw [hcomp, nsmul_eq_mul, eval_mul, eval_natCast, add_comm l k]

private lemma norm_hasseDeriv_le_univarJ_pow (P : ℚ_[p][X]) (z : ℚ_[p]) {m : ℕ} (hm : 2 ≤ m) :
    ‖(P.hasseDeriv m).eval z‖ ≤ univarJ P z ^ m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    (hasseDeriv_rpow_le_univarJ P z hm) (Nat.cast_nonneg m)
  rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hm0, Real.rpow_one,
    Real.rpow_natCast] at h2

private lemma univarJ_mul_zpow_le_one {P : ℚ_[p][X]} {s : ℤ} {z₀ : ℚ_[p]}
    (hJle : univarJ P z₀ ≤ (p : ℝ) ^ s) : univarJ P z₀ * (p : ℝ) ^ (-s) ≤ 1 :=
  (mul_le_mul_of_nonneg_right hJle (zpow_pos (p_pos (p := p)) (-s)).le).trans_eq
    (by rw [← zpow_add₀ (p_pos (p := p)).ne', add_neg_cancel, zpow_zero])

private lemma univarJ_le_of_ball {P : ℚ_[p][X]} {s : ℤ} {z₀ t : ℚ_[p]}
    (hJle : univarJ P z₀ ≤ (p : ℝ) ^ s) (ht : ‖t - z₀‖ ≤ (p : ℝ) ^ (-s)) :
    univarJ P t ≤ univarJ P z₀ := by
  rw [univarJ_le_iff (univarJ_nonneg P z₀)]
  intro k hk; have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hJ0 := univarJ_nonneg P z₀; have hp0 := (zpow_pos (p_pos (p := p)) (-s)).le
  have hpow : ‖(P.hasseDeriv k).eval t‖ ≤ univarJ P z₀ ^ k := by
    rw [show t = z₀ + (t - z₀) by ring, hasseDeriv_eval_taylor]
    refine norm_sum_padic_le _ _ (pow_nonneg hJ0 k) fun l _ ↦ ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 := mul_le_of_le_one_left (norm_nonneg ((P.hasseDeriv (k + l)).eval z₀))
      (norm_natCast_le_one (p := p) ((k + l).choose l))
    have h2 : ‖(P.hasseDeriv (k + l)).eval z₀‖ * ‖t - z₀‖ ^ l ≤
        univarJ P z₀ ^ (k + l) * ((p : ℝ) ^ (-s)) ^ l :=
      mul_le_mul (norm_hasseDeriv_le_univarJ_pow P z₀ (by omega))
        (pow_le_pow_left₀ (norm_nonneg _) ht l) (pow_nonneg (norm_nonneg _) l) (pow_nonneg hJ0 _)
    refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) l)).trans (h2.trans ?_)
    rw [pow_add, mul_assoc, ← mul_pow]
    exact mul_le_of_le_one_right (pow_nonneg hJ0 k)
      (pow_le_one₀ (mul_nonneg hJ0 hp0) (univarJ_mul_zpow_le_one hJle))
  have h1 := Real.rpow_le_rpow (norm_nonneg _) hpow (inv_nonneg.mpr hk_pos.le)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hJ0, mul_inv_cancel₀ hk_pos.ne', Real.rpow_one] at h1

private lemma deriv_le_univarH_of_ball {P : ℚ_[p][X]} {s : ℤ} {z₀ t : ℚ_[p]}
    (hJle : univarJ P z₀ ≤ (p : ℝ) ^ s) (ht : ‖t - z₀‖ ≤ (p : ℝ) ^ (-s)) :
    ‖P.derivative.eval t‖ ≤ univarH P z₀ := by
  have hJ0 := univarJ_nonneg P z₀; have hp0 := (zpow_pos (p_pos (p := p)) (-s)).le
  rw [show t = z₀ + (t - z₀) by ring, ← hasseDeriv_one, hasseDeriv_eval_taylor,
    Finset.sum_range_succ']
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
    hasseDeriv_one]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · refine norm_sum_padic_le _ _ (univarH_nonneg P z₀) fun l _ ↦ ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 := mul_le_of_le_one_left (norm_nonneg ((P.hasseDeriv (1 + (l + 1))).eval z₀))
      (norm_natCast_le_one (p := p) ((1 + (l + 1)).choose (l + 1)))
    have h2 : ‖(P.hasseDeriv (1 + (l + 1))).eval z₀‖ * ‖t - z₀‖ ^ (l + 1) ≤
        univarJ P z₀ ^ (1 + (l + 1)) * ((p : ℝ) ^ (-s)) ^ (l + 1) :=
      mul_le_mul (norm_hasseDeriv_le_univarJ_pow P z₀ (by omega))
        (pow_le_pow_left₀ (norm_nonneg _) ht _) (pow_nonneg (norm_nonneg _) _) (pow_nonneg hJ0 _)
    refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) _)).trans (h2.trans ?_)
    rw [pow_add, pow_one, mul_assoc, ← mul_pow]
    exact (mul_le_of_le_one_right hJ0
      (pow_le_one₀ (mul_nonneg hJ0 hp0) (univarJ_mul_zpow_le_one hJle))).trans
      (univarJ_le_univarH P z₀)
  · simpa [hasseDeriv_one] using hasseDeriv_rpow_le_univarH P z₀ le_rfl

private lemma norm_choose_mul_pow_le {P : ℚ_[p][X]} {z : ℚ_[p]} (hz : z ∈ padicIntSet p)
    (a b m n : ℕ) :
    ‖((a.choose b : ℕ) : ℚ_[p]) * P.coeff m * z ^ n‖ ≤ ‖P.coeff m‖ := by
  rw [norm_mul, norm_mul, norm_pow]
  have h1 := mul_le_of_le_one_left (norm_nonneg (P.coeff m))
    (norm_natCast_le_one (p := p) (a.choose b))
  have h2 := mul_le_of_le_one_right (norm_nonneg (P.coeff m))
    (pow_le_one₀ (norm_nonneg z) (mem_padicIntSet_iff.mp hz) (n := n))
  exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg z) n)).trans h2

end Helpers

section UnivariateDecomposition

variable {p : ℕ} [Fact p.Prime]

/-- 1D specialization of Lemma 10.1: `univarJ` and `univarH` are constant on every closed
`p`-adic ball of radius `p ^ (-s)` around a point where `univarJ P z₀ ≤ p ^ s`. -/
theorem univar_ball_constancy (P : ℚ_[p][X]) {s : ℤ} {z₀ t : ℚ_[p]}
    (hJle : univarJ P z₀ ≤ (p : ℝ) ^ s) (ht : t ∈ padicBall p z₀ ((p : ℝ) ^ (-s))) :
    univarJ P t = univarJ P z₀ ∧ univarH P t = univarH P z₀ := by
  have htz : ‖t - z₀‖ ≤ (p : ℝ) ^ (-s) := mem_padicBall_iff.mp ht
  have hzt : ‖z₀ - t‖ ≤ (p : ℝ) ^ (-s) := by rwa [norm_sub_rev]
  have hJ1 := univarJ_le_of_ball hJle htz
  have hJ2 := univarJ_le_of_ball (hJ1.trans hJle) hzt
  refine ⟨le_antisymm hJ1 hJ2, le_antisymm ?_ ?_⟩
  · rw [univarH_eq_max_deriv_univarJ]
    exact max_le (deriv_le_univarH_of_ball hJle htz) (hJ1.trans (univarJ_le_univarH P z₀))
  · rw [univarH_eq_max_deriv_univarJ]
    exact max_le (deriv_le_univarH_of_ball (hJ1.trans hJle) hzt)
      (hJ2.trans (univarJ_le_univarH P t))

/-- 1D specialization of Lemma 10.2: if `s < v`, `univarJ P z₀ ≤ p ^ s`, and
`‖P'(z₀)‖ = p ^ v`, then the oscillatory integral over `B_{p^{-s}}(z₀)` vanishes. -/
theorem univar_ball_integral_zero_of_lt [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (P : ℚ_[p][X]) {s v : ℕ} (hsv : s < v) {z₀ : ℚ_[p]}
    (hJle : univarJ P z₀ ≤ (p : ℝ) ^ (s : ℤ))
    (hderiv : ‖P.derivative.eval z₀‖ = (p : ℝ) ^ (v : ℤ)) :
    ∫ z in padicBall p z₀ ((p : ℝ) ^ (-(s : ℤ))),
      padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) = 0 := by
  rw [setIntegral_padicBall_zpow]
  suffices h0 : ∫ u in padicIntSet p, padicAddChar p (P.eval (z₀ + (p : ℚ_[p]) ^ s * u))
      ∂(TauCeti.localAddHaar ℚ_[p]) = 0 by rw [h0, smul_zero]
  have hcongr : EqOn (fun u : ℚ_[p] ↦ padicAddChar p (P.eval (z₀ + (p : ℚ_[p]) ^ s * u)))
      (fun u : ℚ_[p] ↦ padicAddChar p (P.eval z₀) *
        padicAddChar p ((P.derivative.eval z₀ * (p : ℚ_[p]) ^ s) * u))
      (padicIntSet p) := by
    intro u hu; have hu1 := mem_padicIntSet_iff.mp hu
    have hrem : ‖P.eval (z₀ + (p : ℚ_[p]) ^ s * u) -
        (P.eval z₀ + (P.derivative.eval z₀ * (p : ℚ_[p]) ^ s) * u)‖ ≤ 1 := by
      have ht := hasseDeriv_eval_taylor P 0 z₀ ((p : ℚ_[p]) ^ s * u)
      simp only [hasseDeriv_zero, LinearMap.id_apply, zero_add, Nat.choose_self, Nat.cast_one,
        one_mul] at ht
      rcases eq_or_ne P.natDegree 0 with hdeg | hdeg
      · have hd0 : P.derivative = 0 := eq_C_of_natDegree_eq_zero hdeg ▸ derivative_C
        rw [ht, hdeg, Finset.sum_range_one]; simp [hd0]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
        rw [ht, hm, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [zero_add, hasseDeriv_zero, LinearMap.id_apply, hasseDeriv_one, pow_zero,
          pow_one, mul_one]
        rw [show ∑ x ∈ Finset.range m, (P.hasseDeriv (x + 1 + 1)).eval z₀ *
              ((p : ℚ_[p]) ^ s * u) ^ (x + 1 + 1) +
            P.derivative.eval z₀ * ((p : ℚ_[p]) ^ s * u) + P.eval z₀ -
            (P.eval z₀ + P.derivative.eval z₀ * (p : ℚ_[p]) ^ s * u) =
            ∑ x ∈ Finset.range m, (P.hasseDeriv (x + 2)).eval z₀ *
              ((p : ℚ_[p]) ^ s * u) ^ (x + 2) by ring]
        refine norm_sum_padic_le _ _ zero_le_one fun x _ ↦ ?_
        rw [norm_mul, norm_pow, norm_mul, norm_pow, Padic.norm_p]
        have hpsu : (p : ℝ)⁻¹ ^ s * ‖u‖ ≤ (p : ℝ) ^ (-(s : ℤ)) := by
          rw [zpow_neg, zpow_natCast, ← inv_pow]
          exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr (p_pos (p := p)).le) s) hu1
        have hnn : 0 ≤ (p : ℝ)⁻¹ ^ s * ‖u‖ :=
          mul_nonneg (pow_nonneg (inv_nonneg.mpr (p_pos (p := p)).le) s) (norm_nonneg u)
        refine (mul_le_mul (norm_hasseDeriv_le_univarJ_pow P z₀ (by omega : 2 ≤ x + 2))
          (pow_le_pow_left₀ hnn hpsu (x + 2)) (pow_nonneg hnn _)
          (pow_nonneg (univarJ_nonneg P z₀) _)).trans ?_
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg (univarJ_nonneg P z₀) (zpow_pos (p_pos (p := p)) _).le)
          (univarJ_mul_zpow_le_one hJle)
    dsimp only; rw [padicAddChar_eq_of_norm_sub_le_one hrem, AddChar.map_add_eq_mul]
  rw [setIntegral_congr_fun measurableSet_padicIntSet hcongr, integral_const_mul,
    integral_padicAddChar_mul_padicIntSet]
  have hgt : 1 < ‖P.derivative.eval z₀ * (p : ℚ_[p]) ^ s‖ := by
    rw [norm_mul, hderiv, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ (p_pos (p := p)).ne']
    exact one_lt_zpow₀ (one_lt_p (p := p)) (by omega)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt), mul_zero]

/-- 1D specialization of the Section 10 level-set bound: the Haar measure of the
diagonal level set at scale `s` is at most `d ^ 2 * sublevelConst d * p ^ (-s + 1)`. -/
theorem univar_level_set_measure_le [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {d s : ℕ} (P : ℚ_[p][X]) (hdeg : P.natDegree ≤ d) :
    (TauCeti.localAddHaar ℚ_[p]).real
        {z ∈ padicIntSet p | (p : ℝ) ^ ((s : ℤ) - 1) < univarJ P z ∧
          univarJ P z ≤ (p : ℝ) ^ (s : ℤ) ∧ ‖P.derivative.eval z‖ ≤ (p : ℝ) ^ (s : ℤ)} ≤
      (d : ℝ) ^ 2 * sublevelConst d * (p : ℝ) ^ (-(s : ℤ) + 1) := by
  set S : Set ℚ_[p] := {z ∈ padicIntSet p | (p : ℝ) ^ ((s : ℤ) - 1) < univarJ P z ∧
    univarJ P z ≤ (p : ℝ) ^ (s : ℤ) ∧ ‖P.derivative.eval z‖ ≤ (p : ℝ) ^ (s : ℤ)}
  let Piece : ℕ → Set ℚ_[p] := fun k ↦
    {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ‖P.derivative.eval z‖ ≤ (p : ℝ) ^ (s : ℤ) ∧
      ‖(k : ℚ_[p])‖ * (p : ℝ) ^ ((k : ℤ) * (s : ℤ) - ((k : ℤ) - 1)) ≤
        ‖(P.derivative.hasseDeriv (k - 1)).eval z‖}
  have hsub : S ⊆ ⋃ k ∈ Finset.Icc 2 P.natDegree, Piece k := by
    rintro z ⟨hz1, hJgt, _, hdle⟩
    have hex : ∃ k ∈ Finset.Icc 2 P.natDegree,
        (p : ℝ) ^ ((s : ℤ) - 1) < ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) := by
      by_contra h; push Not at h
      linarith [(univarJ_le_iff (zpow_pos (p_pos (p := p)) ((s : ℤ) - 1)).le).mpr h]
    obtain ⟨k, hk, hkg⟩ := hex; have hk2 := (Finset.mem_Icc.mp hk).1
    refine mem_iUnion₂.mpr ⟨k, hk, mem_padicIntSet_iff.mp hz1, hdle, ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hpow := Real.rpow_lt_rpow (zpow_pos (p_pos (p := p)) _).le hkg hk_pos
    rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hk_pos.ne', Real.rpow_one,
      ← Real.rpow_intCast, ← Real.rpow_mul (p_pos (p := p)).le,
      show (((s : ℤ) - 1 : ℤ) : ℝ) * (k : ℝ) = (((k : ℤ) * (s : ℤ) - (k : ℤ) : ℤ) : ℝ) by
        push_cast; ring, Real.rpow_intCast] at hpow
    have hge := padic_zpow_le_norm_of_pred_lt (m := (k : ℤ) * (s : ℤ) - ((k : ℤ) - 1))
      (by convert hpow using 2; omega)
    have hcomp := DFunLike.congr_fun (hasseDeriv_comp (R := ℚ_[p]) (k - 1) 1) P
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hasseDeriv_one] at hcomp
    have hchoose : (k - 1 + 1).choose (k - 1) = k := by
      rw [Nat.choose_succ_self_right]; omega
    rw [hchoose, show k - 1 + 1 = k by omega, nsmul_eq_mul] at hcomp
    have heval := congr_arg (Polynomial.eval z) hcomp
    simp only [eval_mul, eval_natCast] at heval
    rw [heval, norm_mul]; exact mul_le_mul_of_nonneg_left hge (norm_nonneg _)
  have hpiece : ∀ k ∈ Finset.Icc 2 P.natDegree,
      (TauCeti.localAddHaar ℚ_[p]).real (Piece k) ≤
        (d : ℝ) * sublevelConst d * (p : ℝ) ^ (-(s : ℤ) + 1) := by
    intro k hk; obtain ⟨hk2, hkd⟩ := Finset.mem_Icc.mp hk
    have hk_ne : (k : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hA : 0 < ‖(k : ℚ_[p])‖ * (p : ℝ) ^ ((k : ℤ) * (s : ℤ) - ((k : ℤ) - 1)) :=
      mul_pos (norm_pos_iff.mpr hk_ne) (zpow_pos (p_pos (p := p)) _)
    refine (measure_sublevel_real_thresholds (show 1 ≤ k - 1 by omega) P.derivative
      ((natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hdeg)) hA
      (zpow_pos (p_pos (p := p)) _)).trans ?_
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : (p : ℝ) ^ (s : ℤ) /
        (‖(k : ℚ_[p])‖ * (p : ℝ) ^ ((k : ℤ) * (s : ℤ) - ((k : ℤ) - 1))) =
        ‖(k : ℚ_[p])‖⁻¹ * (p : ℝ) ^ ((-(s : ℤ) + 1) * ((k - 1 : ℕ) : ℤ)) := by
      have hzk : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [div_eq_mul_inv, mul_inv, ← zpow_neg, mul_left_comm, ← zpow_add₀ (p_pos (p := p)).ne',
        hzk]; congr 2; ring
    rw [hdiv, Real.mul_rpow (inv_nonneg.mpr (norm_nonneg _)) (zpow_pos (p_pos (p := p)) _).le,
      ← Real.rpow_intCast, ← Real.rpow_mul (p_pos (p := p)).le,
      show (((-(s : ℤ) + 1) * ((k - 1 : ℕ) : ℤ) : ℤ) : ℝ) * (((k - 1 : ℕ) : ℝ)⁻¹) =
        ((-(s : ℤ) + 1 : ℤ) : ℝ) by push_cast; field_simp [hkm1_pos.ne'], Real.rpow_intCast,
      ← mul_assoc]
    have hk_inv_ge : 1 ≤ ‖(k : ℚ_[p])‖⁻¹ :=
      (one_le_inv₀ (norm_pos_iff.mpr hk_ne)).mpr (norm_natCast_le_one k)
    have hrpow : ‖(k : ℚ_[p])‖⁻¹ ^ (((k - 1 : ℕ) : ℝ)⁻¹) ≤ (d : ℝ) :=
      ((Real.rpow_le_rpow_of_exponent_le hk_inv_ge
        (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k - 1)))).trans_eq
        (Real.rpow_one _)).trans ((inv_norm_nat_le k (by omega)).trans
        (by exact_mod_cast hkd.trans hdeg))
    refine mul_le_mul_of_nonneg_right ?_ (zpow_pos (p_pos (p := p)) _).le
    rw [mul_comm (d : ℝ)]; exact mul_le_mul_of_nonneg_left hrpow (sublevelConst_pos d).le
  have hfin_u : ∀ k ∈ Finset.Icc 2 P.natDegree, TauCeti.localAddHaar ℚ_[p] (Piece k) < ∞ :=
    fun k _ ↦ lt_of_le_of_lt (measure_mono fun _ hz ↦ mem_padicIntSet_iff.mpr hz.1)
      (by simp [localAddHaar_padicIntSet])
  have hμ := (measureReal_mono hsub
    (measure_biUnion_lt_top (Finset.finite_toSet _) hfin_u).ne).trans
    (measureReal_biUnion_finset_le _ _)
  have hcard : ((Finset.Icc 2 P.natDegree).card : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (by simp; omega : (Finset.Icc 2 P.natDegree).card ≤ d)
  calc (TauCeti.localAddHaar ℚ_[p]).real S
      ≤ ∑ k ∈ Finset.Icc 2 P.natDegree, (d : ℝ) * sublevelConst d * (p : ℝ) ^ (-(s : ℤ) + 1) :=
        hμ.trans (Finset.sum_le_sum hpiece)
    _ = ((Finset.Icc 2 P.natDegree).card : ℝ) *
          ((d : ℝ) * sublevelConst d * (p : ℝ) ^ (-(s : ℤ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * ((d : ℝ) * sublevelConst d * (p : ℝ) ^ (-(s : ℤ) + 1)) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg (Nat.cast_nonneg d)
          (sublevelConst_pos d).le) (zpow_pos (p_pos (p := p)) _).le)
    _ = (d : ℝ) ^ 2 * sublevelConst d * (p : ℝ) ^ (-(s : ℤ) + 1) := by ring

/-- The diagonal level set `E'_{s}` at integer scale `s`: points in `ℤ_p` with
`p^{s-1} < J_P(z) ≤ p^s`, `‖P'(z)‖ ≤ p^s`, and `H ≤ H_P(z)`. -/
def univarDiagSet (P : ℚ_[p][X]) (H : ℝ) (s : ℕ) : Set ℚ_[p] :=
  {z ∈ padicIntSet p | (p : ℝ) ^ ((s : ℤ) - 1) < univarJ P z ∧
    univarJ P z ≤ (p : ℝ) ^ (s : ℤ) ∧ ‖P.derivative.eval z‖ ≤ (p : ℝ) ^ (s : ℤ) ∧
    H ≤ univarH P z}

/-- Defining formula for `univarDiagSet`. -/
theorem univarDiagSet_def (P : ℚ_[p][X]) (H : ℝ) (s : ℕ) :
    univarDiagSet P H s =
      {z ∈ padicIntSet p | (p : ℝ) ^ ((s : ℤ) - 1) < univarJ P z ∧
        univarJ P z ≤ (p : ℝ) ^ (s : ℤ) ∧ ‖P.derivative.eval z‖ ≤ (p : ℝ) ^ (s : ℤ) ∧
        H ≤ univarH P z} := by rfl

/-- Membership characterization for `univarDiagSet`. -/
@[simp, grind =]
theorem mem_univarDiagSet_iff {P : ℚ_[p][X]} {H : ℝ} {s : ℕ} {z : ℚ_[p]} :
    z ∈ univarDiagSet P H s ↔
      z ∈ padicIntSet p ∧ (p : ℝ) ^ ((s : ℤ) - 1) < univarJ P z ∧
        univarJ P z ≤ (p : ℝ) ^ (s : ℤ) ∧ ‖P.derivative.eval z‖ ≤ (p : ℝ) ^ (s : ℤ) ∧
        H ≤ univarH P z := by rfl

private lemma univarJ_le_padicGaussNormPlus (P : ℚ_[p][X]) {z : ℚ_[p]} (hz : z ∈ padicIntSet p) :
    univarJ P z ≤ padicGaussNormPlus P := by
  rw [univarJ_le_iff (padicGaussNormPlus_pos P).le]; intro k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 1 ≤ k)
  have hle : ‖(P.hasseDeriv k).eval z‖ ≤ padicGaussNormPlus P := by
    have h := norm_eval_hasseDeriv_le_padicGaussNorm P k
      (Padic.lift z (mem_padicIntSet_iff.mp hz))
    rw [PadicInt.coe_lift] at h; exact h.trans (padicGaussNorm_le_padicGaussNormPlus P)
  exact (Real.rpow_le_rpow (norm_nonneg _) hle (inv_nonneg.mpr (zero_le_one.trans hk1))).trans
    ((Real.rpow_le_rpow_of_exponent_le (one_le_padicGaussNormPlus P)
      (inv_le_one_of_one_le₀ hk1)).trans_eq (Real.rpow_one _))

/-- `univarDiagSet P H s` is empty once `p ^ (s - 1) ≥ padicGaussNormPlus P`. -/
theorem univarDiagSet_eq_empty_of_le (P : ℚ_[p][X]) (H : ℝ) {s : ℕ}
    (hs : padicGaussNormPlus P ≤ (p : ℝ) ^ ((s : ℤ) - 1)) :
    univarDiagSet P H s = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    linarith [univarJ_le_padicGaussNormPlus P hz.1, hz.2.1]

private lemma one_lt_univarJ_of_exists_gt_one {P : ℚ_[p][X]}
    (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖) {z : ℚ_[p]} (hz : z ∈ padicIntSet p) :
    1 < univarJ P z := by
  classical
  let S := (Finset.range (P.natDegree + 1)).filter fun j ↦ 2 ≤ j ∧ 1 < ‖P.coeff j‖
  have hSne : S.Nonempty := by
    obtain ⟨j, hj2, hj1⟩ := hgt
    have hj_ne : P.coeff j ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hj1; linarith
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hj_ne)), hj2, hj1⟩⟩
  let m := S.max' hSne
  have hm2 : 2 ≤ m := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2.1
  have hm1 : 1 < ‖P.coeff m‖ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2.2
  have hm_gt : ∀ j, m < j → ‖P.coeff j‖ ≤ 1 := fun j hmj ↦ by
    by_cases hj : j ≤ P.natDegree
    · by_contra hlt; push Not at hlt
      exact absurd (Finset.le_max' S j (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), by omega, hlt⟩)) (not_le.mpr hmj)
    · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hj), norm_zero]; exact zero_le_one
  have hhasse : ‖(P.hasseDeriv m).eval z‖ = ‖P.coeff m‖ := by
    have hdeg : (P.hasseDeriv m).natDegree < P.natDegree + 1 :=
      Nat.lt_succ_of_le ((natDegree_hasseDeriv_le P m).trans (Nat.sub_le _ _))
    rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ']
    simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
      mul_one]
    have hrem : ‖∑ i ∈ Finset.range P.natDegree,
        (((i + 1 + m).choose m : ℕ) : ℚ_[p]) * P.coeff (i + 1 + m) * z ^ (i + 1)‖ <
        ‖P.coeff m‖ :=
      norm_sum_padic_lt _ _ (zero_lt_one.trans hm1) fun i _ ↦
        (norm_choose_mul_pow_le hz _ _ _ _).trans_lt ((hm_gt (i + 1 + m) (by omega)).trans_lt hm1)
    rw [add_comm, Padic.add_eq_max_of_ne hrem.ne', max_eq_left hrem.le]
  exact (hhasse.symm ▸ Real.one_lt_rpow hm1 (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))).trans_le
    (hasseDeriv_rpow_le_univarJ P z hm2)

/-- Reduction of `univarOscInt P H` to the diagonal level set at scale `t` (`p^{t-1} < H ≤ p^t`)
up to `O_d(H^{-1})` (Section 11, `main.tex` L1487–1492). -/
theorem univar_oscInt_reduction_to_sStar [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {d t : ℕ} (P : ℚ_[p][X]) (hdeg : P.natDegree ≤ d) {H : ℝ} (ht1 : 1 ≤ t)
    (ht_lt : (p : ℝ) ^ ((t : ℤ) - 1) < H) (ht_le : H ≤ (p : ℝ) ^ (t : ℤ))
    (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖) :
    ‖univarOscInt P H -
        ∫ z in univarDiagSet P H t, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p])‖ ≤
      (2 * (d : ℝ) ^ 2 * sublevelConst d) * H⁻¹ := by
  have hH_pos : 0 < H := (zpow_pos (p_pos (p := p)) _).trans ht_lt
  obtain ⟨M, hMt, hMp⟩ : ∃ M : ℕ, t ≤ M ∧ padicGaussNormPlus P ≤ (p : ℝ) ^ ((M : ℤ) - 1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (padicGaussNormPlus P) / Real.log (p : ℝ))
    let M := max t (k + 1); refine ⟨M, le_max_left _ _, ?_⟩
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (one_lt_p (p := p))
    have hkm : (k : ℝ) ≤ (((M : ℤ) - 1 : ℤ) : ℝ) := by
      have : (k : ℤ) ≤ (M : ℤ) - 1 := by omega
      exact_mod_cast this
    have hexp := (Real.exp_lt_exp.mpr (((div_lt_iff₀ hlogp).mp hk).trans_le
      (mul_le_mul_of_nonneg_right hkm hlogp.le))).le
    rwa [Real.exp_log (padicGaussNormPlus_pos P), mul_comm,
      ← Real.rpow_def_of_pos (p_pos (p := p)), Real.rpow_intCast] at hexp
  set S_H : Set ℚ_[p] := {z ∈ padicIntSet p | H ≤ univarH P z}
  let E : ℕ → Set ℚ_[p] := fun s ↦
    {z ∈ padicIntSet p | (p : ℝ) ^ ((s : ℤ) - 1) < univarJ P z ∧
      univarJ P z ≤ (p : ℝ) ^ (s : ℤ) ∧ H ≤ univarH P z}
  let E_off : ℕ → Set ℚ_[p] := fun s ↦ {z ∈ E s | (p : ℝ) ^ (s : ℤ) < ‖P.derivative.eval z‖}
  have hE_meas : ∀ s : ℕ, MeasurableSet (E s) := fun s ↦
    measurableSet_padicIntSet.inter
      ((isOpen_lt continuous_const (continuous_univarJ P)).measurableSet.inter
        ((isClosed_le (continuous_univarJ P) continuous_const).measurableSet.inter
          (isClosed_le continuous_const (continuous_univarH P)).measurableSet))
  have hE_off_meas : ∀ s : ℕ, MeasurableSet (E_off s) := fun s ↦
    (hE_meas s).inter (isOpen_lt continuous_const
      (continuous_norm.comp P.derivative.continuous)).measurableSet
  have hSH_eq : S_H = ⋃ s ∈ Finset.Icc 1 M, E s := by
    ext z; simp only [S_H, E, mem_iUnion, Finset.mem_Icc, mem_ofPred_eq]
    refine ⟨fun ⟨hz, hH⟩ ↦ ?_, fun ⟨_, _, hz, _, _, hH⟩ ↦ ⟨hz, hH⟩⟩
    have hJ1 := one_lt_univarJ_of_exists_gt_one hgt hz
    have hJM : univarJ P z ≤ (p : ℝ) ^ (M : ℤ) :=
      (univarJ_le_padicGaussNormPlus P hz).trans (hMp.trans
        (zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega)))
    classical
    have hex : ∃ s : ℕ, 1 ≤ s ∧ univarJ P z ≤ (p : ℝ) ^ (s : ℤ) := ⟨M, by omega, hJM⟩
    set s := Nat.find hex
    obtain ⟨hs1, hsle⟩ := Nat.find_spec hex
    have hsM : s ≤ M := Nat.find_min' hex ⟨by omega, hJM⟩
    have hsgt : (p : ℝ) ^ ((s : ℤ) - 1) < univarJ P z := by
      rcases eq_or_lt_of_le (show 1 ≤ s from hs1) with h1 | h1
      · rw [← h1]; simpa using hJ1
      · by_contra hle; push Not at hle
        exact Nat.find_min hex (show s - 1 < s by omega)
          ⟨by omega, by rwa [show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega]⟩
    exact ⟨s, ⟨hs1, hsM⟩, hz, hsgt, hsle, hH⟩
  have hE_disj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) E := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z hza hzb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · linarith [hza.2.2.1, hzb.2.1,
        zpow_le_zpow_right₀ (one_lt_p (p := p)).le (show (a : ℤ) ≤ (b : ℤ) - 1 by omega)]
    · linarith [hzb.2.2.1, hza.2.1,
        zpow_le_zpow_right₀ (one_lt_p (p := p)).le (show (b : ℤ) ≤ (a : ℤ) - 1 by omega)]
  have hint : IntegrableOn (fun z : ℚ_[p] ↦ padicAddChar p (P.eval z))
      (padicIntSet p) (TauCeti.localAddHaar ℚ_[p]) :=
    (continuous_padicAddChar.comp P.continuous).continuousOn.integrableOn_compact
      isCompact_padicIntSet
  have hE_off_zero : ∀ s : ℕ,
      ∫ z in E_off s, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) = 0 := by
    intro s; classical
    let F := (Finset.range (p ^ s)).filter (fun x : ℕ ↦ (x : ℚ_[p]) ∈ E_off s)
    have hball_mem : ∀ {z₀ w : ℚ_[p]}, z₀ ∈ E_off s →
        w ∈ padicBall p z₀ ((p : ℝ) ^ (-(s : ℤ))) → w ∈ padicIntSet p → w ∈ E_off s := by
      intro z₀ w hz₀ hw hw_int
      obtain ⟨hJeq, hHeq⟩ := univar_ball_constancy P hz₀.1.2.2.1 hw
      refine ⟨⟨hw_int, hJeq.symm ▸ hz₀.1.2.1, hJeq.symm ▸ hz₀.1.2.2.1,
        hHeq.symm ▸ hz₀.1.2.2.2⟩, ?_⟩
      have hHz₀ : univarH P z₀ = ‖P.derivative.eval z₀‖ := by
        rw [univarH_eq_max_deriv_univarJ, max_eq_left (hz₀.1.2.2.1.trans hz₀.2.le)]
      have hlt : univarJ P w < univarH P w := by linarith [hJeq, hHeq, hHz₀, hz₀.1.2.2.1, hz₀.2]
      have hHw : univarH P w = ‖P.derivative.eval w‖ := by
        rw [univarH_eq_max_deriv_univarJ] at hlt ⊢
        exact max_eq_left (by contrapose! hlt; exact (max_eq_right hlt.le).le)
      linarith [hHeq, hHz₀, hHw, hz₀.2]
    have hsplit : E_off s = ⋃ x ∈ F, padicBall p (x : ℚ_[p]) ((p : ℝ) ^ (-(s : ℤ))) := by
      ext z; simp only [F, mem_iUnion, Finset.mem_filter, Finset.mem_range]; constructor
      · intro hz
        obtain ⟨x, hx, hzx⟩ :=
          mem_iUnion₂.mp (padicIntSet_eq_biUnion_padicBall (p := p) s ▸ hz.1.1)
        have hx_int : (x : ℚ_[p]) ∈ padicIntSet p := by
          simpa [mem_padicIntSet_iff] using Padic.norm_int_le_one (p := p) (x : ℤ)
        exact ⟨x, ⟨Finset.mem_range.mp hx, hball_mem hz
          (by simpa [mem_padicBall_iff, norm_sub_rev] using hzx) hx_int⟩, hzx⟩
      · rintro ⟨x, ⟨hx_lt, hx_mem⟩, hzx⟩
        exact hball_mem hx_mem hzx (padicIntSet_eq_biUnion_padicBall (p := p) s ▸
          mem_iUnion₂.mpr ⟨x, Finset.mem_range.mpr hx_lt, hzx⟩)
    rw [hsplit, MeasureTheory.integral_biUnion_finset F (fun _ _ ↦ measurableSet_padicBall _ _)
      ((pairwiseDisjoint_padicBall_range s).subset (fun _ hx ↦ (Finset.mem_filter.mp hx).1))
      (fun x hx ↦ hint.mono_set (padicIntSet_eq_biUnion_padicBall (p := p) s ▸
        subset_biUnion_of_mem (u := fun y : ℕ ↦ padicBall p (y : ℚ_[p]) ((p : ℝ) ^ (-(s : ℤ))))
          (Finset.mem_filter.mp hx).1))]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx_off := (Finset.mem_filter.mp hx).2
    have hd_gt : (p : ℝ) ^ (s : ℤ) < ‖P.derivative.eval (x : ℚ_[p])‖ := hx_off.2
    have hd_ne : P.derivative.eval (x : ℚ_[p]) ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hd_gt; linarith [zpow_pos (p_pos (p := p)) (s : ℤ)]
    have hval_lt : (P.derivative.eval (x : ℚ_[p])).valuation < -(s : ℤ) := by
      have h := hx_off.2; rw [Padic.norm_eq_zpow_neg_valuation hd_ne] at h
      have := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp h; omega
    let v := (-(P.derivative.eval (x : ℚ_[p])).valuation).toNat
    exact univar_ball_integral_zero_of_lt P (by omega : s < v) hx_off.1.2.2.1
      (by rw [Padic.norm_eq_zpow_neg_valuation hd_ne]; congr 1; omega)
  have hE_eq : ∀ s : ℕ,
      ∫ z in E s, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) =
        ∫ z in univarDiagSet P H s, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) := by
    intro s
    have hunion : E s = univarDiagSet P H s ∪ E_off s := by
      ext z; simp only [E, univarDiagSet, E_off, mem_union, mem_ofPred_eq]; constructor
      · intro h
        by_cases hd : ‖P.derivative.eval z‖ ≤ (p : ℝ) ^ (s : ℤ)
        · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, hd, h.2.2.2⟩
        · exact Or.inr ⟨h, not_le.mp hd⟩
      · rintro (⟨h1, h2, h3, _, h5⟩ | ⟨h, _⟩)
        · exact ⟨h1, h2, h3, h5⟩
        · exact h
    have hdisj : Disjoint (univarDiagSet P H s) (E_off s) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.2.2.1, h2.2]
    rw [hunion, setIntegral_union hdisj (hE_off_meas s)
      (hint.mono_set (fun _ h ↦ h.1)) (hint.mono_set (fun _ h ↦ h.1.1)), hE_off_zero s, add_zero]
  have hlt_empty : ∀ s, s < t → univarDiagSet P H s = ∅ := fun s hst ↦
    eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have hHle : univarH P z ≤ (p : ℝ) ^ (s : ℤ) :=
        univarH_eq_max_deriv_univarJ P z ▸ max_le hz.2.2.2.1 hz.2.2.1
      linarith [hz.2.2.2.2,
        zpow_le_zpow_right₀ (one_lt_p (p := p)).le (show (s : ℤ) ≤ (t : ℤ) - 1 by omega)]
  have hsub_sum : univarOscInt P H -
      ∫ z in univarDiagSet P H t, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) =
      ∑ s ∈ Finset.Icc (t + 1) M,
        ∫ z in univarDiagSet P H s, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) := by
    rw [univarOscInt_def, show {z ∈ padicIntSet p | H ≤ univarH P z} = S_H from rfl, hSH_eq,
      MeasureTheory.integral_biUnion_finset (Finset.Icc 1 M) (fun s _ ↦ hE_meas s) hE_disj
        (fun s _ ↦ hint.mono_set (fun _ h ↦ h.1)),
      Finset.sum_congr rfl fun s _ ↦ hE_eq s]
    have hsplit : Finset.Icc 1 M = Finset.Ico 1 t ∪ ({t} ∪ Finset.Icc (t + 1) M) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
      omega
    have hd1 : Disjoint (Finset.Ico 1 t) ({t} ∪ Finset.Icc (t + 1) M) :=
      Finset.disjoint_left.mpr fun s hs ↦ by simp only [Finset.mem_Ico, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_Icc] at hs ⊢; omega
    have hd2 : Disjoint ({t} : Finset ℕ) (Finset.Icc (t + 1) M) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
    have hzero_lt : ∑ s ∈ Finset.Ico 1 t,
        ∫ z in univarDiagSet P H s, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by rw [hlt_empty s (Finset.mem_Ico.mp hs).2, setIntegral_empty]
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton,
      hzero_lt, zero_add, add_sub_cancel_left]
  rw [hsub_sum]
  have hterm_le : ∀ s ∈ Finset.Icc (t + 1) M,
      ‖∫ z in univarDiagSet P H s, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p])‖ ≤
        (d : ℝ) ^ 2 * sublevelConst d * (p : ℝ) ^ (-(s : ℤ) + 1) := fun s _ ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_padicAddChar, setIntegral_const, smul_eq_mul, mul_one]
    let T_s : Set ℚ_[p] := {z ∈ padicIntSet p | (p : ℝ) ^ ((s : ℤ) - 1) < univarJ P z ∧
      univarJ P z ≤ (p : ℝ) ^ (s : ℤ) ∧ ‖P.derivative.eval z‖ ≤ (p : ℝ) ^ (s : ℤ)}
    have hsub_T : univarDiagSet P H s ⊆ T_s := fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    have hfin_T : TauCeti.localAddHaar ℚ_[p] T_s ≠ ∞ :=
      ne_top_of_le_ne_top (by simp [localAddHaar_padicIntSet]) (measure_mono fun _ h ↦ h.1)
    exact (measureReal_mono hsub_T hfin_T).trans (univar_level_set_measure_le P hdeg)
  have hgeom : ∑ s ∈ Finset.Icc (t + 1) M, (p : ℝ) ^ (-(s : ℤ) + 1) ≤
      2 * (p : ℝ) ^ (-(t : ℤ)) := by
    have hbij : ∑ s ∈ Finset.Icc (t + 1) M, (p : ℝ) ^ (-(s : ℤ) + 1) =
        (p : ℝ) ^ (-(t : ℤ)) * ∑ j ∈ Finset.range (M - t), ((p : ℝ)⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ ↦ s - (t + 1)) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hs; omega
      · intro a ha b hb hab
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
      · intro j hj
        exact ⟨j + t + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
          by omega⟩
      · intro s hs
        have := (Finset.mem_Icc.mp hs).1
        rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (p_pos (p := p)).ne']; congr 1; omega
    rw [hbij, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (zpow_pos (p_pos (p := p)) _).le
    have hinv_le : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).two_le)
    rw [geom_sum_eq (inv_lt_one_of_one_lt₀ (one_lt_p (p := p))).ne,
      show ((p : ℝ)⁻¹ ^ (M - t) - 1) / ((p : ℝ)⁻¹ - 1) =
        (1 - (p : ℝ)⁻¹ ^ (M - t)) * (1 - (p : ℝ)⁻¹)⁻¹ by
          rw [show (p : ℝ)⁻¹ ^ (M - t) - 1 = -(1 - (p : ℝ)⁻¹ ^ (M - t)) by ring,
            show (p : ℝ)⁻¹ - 1 = -(1 - (p : ℝ)⁻¹) by ring, neg_div_neg_eq, div_eq_mul_inv]]
    exact (mul_le_of_le_one_left (inv_nonneg.mpr (by linarith))
      (sub_le_self 1 (pow_nonneg (inv_nonneg.mpr (p_pos (p := p)).le) _))).trans
      ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith))
  have hinv_le : (p : ℝ) ^ (-(t : ℤ)) ≤ H⁻¹ := by
    rw [zpow_neg, zpow_natCast]; exact inv_anti₀ hH_pos (by simpa [zpow_natCast] using ht_le)
  have hC0 : 0 ≤ (d : ℝ) ^ 2 * sublevelConst d :=
    mul_nonneg (sq_nonneg _) (sublevelConst_pos d).le
  have htail_le := hgeom.trans (mul_le_mul_of_nonneg_left hinv_le (by norm_num))
  calc ‖∑ s ∈ Finset.Icc (t + 1) M,
          ∫ z in univarDiagSet P H s, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p])‖
      ≤ ∑ s ∈ Finset.Icc (t + 1) M, (d : ℝ) ^ 2 * sublevelConst d * (p : ℝ) ^ (-(s : ℤ) + 1) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
    _ = (d : ℝ) ^ 2 * sublevelConst d *
          ∑ s ∈ Finset.Icc (t + 1) M, (p : ℝ) ^ (-(s : ℤ) + 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ (d : ℝ) ^ 2 * sublevelConst d * (2 * H⁻¹) := mul_le_mul_of_nonneg_left htail_le hC0
    _ = (2 * (d : ℝ) ^ 2 * sublevelConst d) * H⁻¹ := by ring

end UnivariateDecomposition

section HenselCovering

variable {p : ℕ} [Fact p.Prime]

private lemma gaussMaxSet_nonempty (P : ℚ_[p][X]) :
    ((Finset.range (P.natDegree + 1)).filter
      fun j ↦ ‖P.coeff j‖ = padicGaussNorm P).Nonempty := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun j ↦ ‖P.coeff j‖)
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax.symm.trans (padicGaussNorm_def P).symm⟩⟩

/-- Largest index `j ≤ P.natDegree` attaining `‖P.coeff j‖ = padicGaussNorm P`. -/
def maxGaussIndex (P : ℚ_[p][X]) : ℕ := by
  classical
  exact ((Finset.range (P.natDegree + 1)).filter
    fun j ↦ ‖P.coeff j‖ = padicGaussNorm P).max' (gaussMaxSet_nonempty P)

/-- Defining formula for `maxGaussIndex`. -/
theorem maxGaussIndex_def (P : ℚ_[p][X]) :
    maxGaussIndex P = by
      classical
      exact ((Finset.range (P.natDegree + 1)).filter
        fun j ↦ ‖P.coeff j‖ = padicGaussNorm P).max' (by
          obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
            (fun j ↦ ‖P.coeff j‖)
          exact ⟨j, Finset.mem_filter.mpr
            ⟨hj, hmax.symm.trans (padicGaussNorm_def P).symm⟩⟩) := by
  rfl

theorem maxGaussIndex_le_natDegree (P : ℚ_[p][X]) : maxGaussIndex P ≤ P.natDegree := by
  classical
  rw [maxGaussIndex_def]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp
    (Finset.max'_mem _ (gaussMaxSet_nonempty P))).1)

@[simp, grind =]
theorem norm_coeff_maxGaussIndex (P : ℚ_[p][X]) :
    ‖P.coeff (maxGaussIndex P)‖ = padicGaussNorm P := by
  classical
  rw [maxGaussIndex_def]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ (gaussMaxSet_nonempty P))).2

theorem norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex {P : ℚ_[p][X]} (hP0 : P ≠ 0) {j : ℕ}
    (hj : maxGaussIndex P < j) : ‖P.coeff j‖ < padicGaussNorm P := by
  classical
  refine lt_of_le_of_ne (norm_coeff_le_padicGaussNorm P j) fun heq ↦ ?_
  by_cases hdeg : j ≤ P.natDegree
  · have hmem : j ∈ (Finset.range (P.natDegree + 1)).filter
        (fun i ↦ ‖P.coeff i‖ = padicGaussNorm P) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hdeg), heq⟩
    have hle := Finset.le_max' _ j hmem
    rw [← maxGaussIndex_def] at hle; omega
  · have h0 : padicGaussNorm P = 0 := heq.symm.trans (by
      rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hdeg), norm_zero])
    exact hP0 (padicGaussNorm_eq_zero_iff.mp h0)

private lemma norm_hasseDeriv_maxGaussIndex (P : ℚ_[p][X]) {z : ℚ_[p]} (hz : z ∈ padicIntSet p) :
    ‖(P.hasseDeriv (maxGaussIndex P)).eval z‖ = padicGaussNorm P := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  · set n := maxGaussIndex P
    have hdeg : (P.hasseDeriv n).natDegree < P.natDegree + 1 :=
      Nat.lt_succ_of_le ((natDegree_hasseDeriv_le P n).trans (Nat.sub_le _ _))
    rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ']
    simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
      mul_one]
    have hrem : ‖∑ i ∈ Finset.range P.natDegree,
        (((i + 1 + n).choose n : ℕ) : ℚ_[p]) * P.coeff (i + 1 + n) * z ^ (i + 1)‖ <
        padicGaussNorm P :=
      norm_sum_padic_lt _ _ (padicGaussNorm_pos_iff.mpr hP0) fun i _ ↦
        (norm_choose_mul_pow_le hz _ _ _ _).trans_lt
          (norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hP0 (by omega))
    rw [add_comm, Padic.add_eq_max_of_ne (by rw [norm_coeff_maxGaussIndex]; exact hrem.ne'),
      norm_coeff_maxGaussIndex, max_eq_left hrem.le]

private lemma norm_hasseDeriv_lt_of_gt_maxGaussIndex {P : ℚ_[p][X]} (hP0 : P ≠ 0) {k : ℕ}
    (hk : maxGaussIndex P < k) {z : ℚ_[p]} (hz : z ∈ padicIntSet p) :
    ‖(P.hasseDeriv k).eval z‖ < padicGaussNorm P := by
  have hdeg : (P.hasseDeriv k).natDegree < P.natDegree + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le P k).trans (Nat.sub_le _ _))
  rw [eval_eq_sum_range' hdeg]
  refine norm_sum_padic_lt _ _ (padicGaussNorm_pos_iff.mpr hP0) fun i _ ↦ ?_
  rw [hasseDeriv_coeff]
  exact (norm_choose_mul_pow_le hz _ _ _ _).trans_lt
    (norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hP0 (by omega))

private lemma hasseDeriv_rpow_lt_maxGaussIndex {P : ℚ_[p][X]} (hg1 : 1 < padicGaussNorm P)
    (hn2 : 2 ≤ maxGaussIndex P) {k : ℕ} (hk : maxGaussIndex P < k) {z : ℚ_[p]}
    (hz : z ∈ padicIntSet p) :
    ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) <
      ‖(P.hasseDeriv (maxGaussIndex P)).eval z‖ ^ (((maxGaussIndex P : ℕ) : ℝ)⁻¹) := by
  have hP0 := padicGaussNorm_pos_iff.mp (zero_lt_one.trans hg1)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < maxGaussIndex P := Nat.cast_pos.mpr (by omega)
  rw [norm_hasseDeriv_maxGaussIndex P hz]
  exact (Real.rpow_lt_rpow (norm_nonneg _) (norm_hasseDeriv_lt_of_gt_maxGaussIndex hP0 hk hz)
    (inv_pos.mpr hk_pos)).trans
    (Real.rpow_lt_rpow_of_exponent_lt hg1 (inv_strictAnti₀ hn_pos (by exact_mod_cast hk)))

/-- Nonemptiness of `univarDiagSet P H sStar` (for `P(0) = 0`, `∃ j ≥ 2, 1 < ‖P.coeff j‖`)
automatically forces `2 ≤ maxGaussIndex P`. -/
theorem two_le_maxGaussIndex_of_nonempty_univarDiagSet {P : ℚ_[p][X]} {H : ℝ} {sStar : ℕ}
    (h0 : P.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖)
    (hne : (univarDiagSet P H sStar).Nonempty) : 2 ≤ maxGaussIndex P := by
  obtain ⟨z, hz⟩ := hne; obtain ⟨j₀, hj₀2, hj₀1⟩ := hgt
  have hg1 : 1 < padicGaussNorm P := hj₀1.trans_le (norm_coeff_le_padicGaussNorm P j₀)
  have hP0 : P ≠ 0 := padicGaussNorm_pos_iff.mp (zero_lt_one.trans hg1)
  by_contra hlt; push Not at hlt
  have hne0 : maxGaussIndex P ≠ 0 := fun h ↦ by
    have := norm_coeff_maxGaussIndex P; rw [h, h0, norm_zero] at this; linarith
  have hn1 : maxGaussIndex P = 1 := by omega
  have hg_eq : ‖P.coeff 1‖ = padicGaussNorm P := by rw [← hn1, norm_coeff_maxGaussIndex]
  have hc1_ne : P.coeff 1 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hg_eq; linarith
  have hg_p2 : (p : ℝ) ^ (2 : ℤ) ≤ padicGaussNorm P := by
    have h1 := padic_zpow_le_norm_of_pred_lt (m := 1) (by simpa using hj₀1)
    have h2 := norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hP0
      (by omega : maxGaussIndex P < j₀)
    have hval := hg_eq ▸ Padic.norm_eq_zpow_neg_valuation hc1_ne
    have hlt_v : (p : ℝ) ^ (1 : ℤ) < (p : ℝ) ^ (-(P.coeff 1).valuation) := by linarith
    have := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp hlt_v
    rw [← hg_eq, Padic.norm_eq_zpow_neg_valuation hc1_ne]
    exact zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega)
  have hc_le : ∀ j, 2 ≤ j → ‖P.coeff j‖ ≤ padicGaussNorm P * (p : ℝ)⁻¹ := fun j hj2 ↦ by
    have hlt_j := norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hP0
      (by omega : maxGaussIndex P < j)
    rw [← hg_eq, Padic.norm_eq_zpow_neg_valuation hc1_ne] at hlt_j ⊢
    rw [← zpow_neg_one, ← zpow_add₀ (p_pos (p := p)).ne']
    exact padic_norm_le_zpow_of_lt_succ (by simpa [sub_eq_add_neg, add_assoc] using hlt_j)
  have hbase_gt : 1 < padicGaussNorm P * (p : ℝ)⁻¹ := by
    have : (p : ℝ) ≤ padicGaussNorm P * (p : ℝ)⁻¹ := by
      rw [le_mul_inv_iff₀ (p_pos (p := p))]; simpa [zpow_two, sq] using hg_p2
    linarith [one_lt_p (p := p)]
  have hJle : univarJ P z ≤ (padicGaussNorm P * (p : ℝ)⁻¹) ^ ((2 : ℝ)⁻¹) := by
    rw [univarJ_le_iff (Real.rpow_nonneg (zero_le_one.trans hbase_gt.le) _)]
    intro k hk; have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hhk : ‖(P.hasseDeriv k).eval z‖ ≤ padicGaussNorm P * (p : ℝ)⁻¹ := by
      have hdeg : (P.hasseDeriv k).natDegree < P.natDegree + 1 :=
        Nat.lt_succ_of_le ((natDegree_hasseDeriv_le P k).trans (Nat.sub_le _ _))
      rw [eval_eq_sum_range' hdeg]
      refine norm_sum_padic_le _ _ (zero_le_one.trans hbase_gt.le) fun i _ ↦ ?_
      rw [hasseDeriv_coeff]
      exact (norm_choose_mul_pow_le hz.1 _ _ _ _).trans (hc_le (i + k) (by omega))
    exact (Real.rpow_le_rpow (norm_nonneg _) hhk (inv_nonneg.mpr (Nat.cast_nonneg k))).trans
      (Real.rpow_le_rpow_of_exponent_le hbase_gt.le
        (inv_anti₀ (by norm_num) (by exact_mod_cast hk2)))
  have hJlt : univarJ P z < padicGaussNorm P * (p : ℝ)⁻¹ :=
    hJle.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hbase_gt
      (by norm_num : (2 : ℝ)⁻¹ < 1)).trans_eq (Real.rpow_one _))
  have hd_eq : ‖P.derivative.eval z‖ = padicGaussNorm P := by
    rw [← hasseDeriv_one, ← hn1]; exact norm_hasseDeriv_maxGaussIndex P hz.1
  have hlt_s : (p : ℝ) ^ (sStar : ℤ) < padicGaussNorm P := by
    have h := mul_lt_mul_of_pos_right (hz.2.1.trans hJlt) (p_pos (p := p))
    rwa [mul_assoc, inv_mul_cancel₀ (p_pos (p := p)).ne', mul_one,
      ← zpow_add_one₀ (p_pos (p := p)).ne', sub_add_cancel] at h
  linarith [hz.2.2.2.1]

/-- The strictly ordered derivative-chain subset `F''_{n-2}` of `univarDiagSet P H sStar`. -/
def univarFStar (P : ℚ_[p][X]) (H : ℝ) (sStar : ℕ) : Set ℚ_[p] :=
  {z ∈ univarDiagSet P H sStar |
    (∀ k, 3 ≤ k → k ≤ maxGaussIndex P →
      ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) < ‖(P.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹)) ∧
    ‖(P.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹) < ‖P.derivative.eval z‖ ∧
    ∀ k, 2 ≤ k → k ≤ maxGaussIndex P →
      ‖(P.hasseDeriv k).eval z‖ < (p : ℝ) ^ (sStar : ℤ) * ‖(P.hasseDeriv (k - 1)).eval z‖}

/-- Defining formula for `univarFStar`. -/
theorem univarFStar_def (P : ℚ_[p][X]) (H : ℝ) (sStar : ℕ) :
    univarFStar P H sStar =
      {z ∈ univarDiagSet P H sStar |
        (∀ k, 3 ≤ k → k ≤ maxGaussIndex P →
          ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) < ‖(P.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹)) ∧
        ‖(P.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹) < ‖P.derivative.eval z‖ ∧
        ∀ k, 2 ≤ k → k ≤ maxGaussIndex P →
          ‖(P.hasseDeriv k).eval z‖ < (p : ℝ) ^ (sStar : ℤ) * ‖(P.hasseDeriv (k - 1)).eval z‖} :=
  by rfl

/-- Membership characterization for `univarFStar`. -/
@[simp, grind =]
theorem mem_univarFStar_iff {P : ℚ_[p][X]} {H : ℝ} {sStar : ℕ} {z : ℚ_[p]} :
    z ∈ univarFStar P H sStar ↔
      z ∈ univarDiagSet P H sStar ∧
        (∀ k, 3 ≤ k → k ≤ maxGaussIndex P →
          ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) < ‖(P.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹)) ∧
        ‖(P.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹) < ‖P.derivative.eval z‖ ∧
        ∀ k, 2 ≤ k → k ≤ maxGaussIndex P →
          ‖(P.hasseDeriv k).eval z‖ < (p : ℝ) ^ (sStar : ℤ) * ‖(P.hasseDeriv (k - 1)).eval z‖ :=
  by rfl

private lemma hensel_deriv_ball {P : ℚ_[p][X]} {d sStar m : ℕ} {z : ℚ_[p]}
    (hdeg : P.natDegree ≤ d) (hdp : d < p) (hs1 : 1 ≤ sStar) (hg1 : 1 < padicGaussNorm P)
    (hz : z ∈ padicIntSet p) (hm1 : 1 ≤ m) (hmn : m < maxGaussIndex P)
    (hpos : ∀ j, m + 1 ≤ j → j ≤ maxGaussIndex P → (P.hasseDeriv j).eval z ≠ 0)
    (hratio : ‖(P.hasseDeriv m).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖ <
      (p : ℝ) ^ (-(sStar : ℤ) + 1))
    (hδ1 : m + 2 ≤ maxGaussIndex P →
      (‖(P.hasseDeriv (m + 2)).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖) *
        (‖(P.hasseDeriv m).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖) < 1)
    (hδk : ∀ k, 2 ≤ k → m + k + 1 ≤ maxGaussIndex P →
      (‖(P.hasseDeriv (m + k + 1)).eval z‖ / ‖(P.hasseDeriv (m + k)).eval z‖) *
        (‖(P.hasseDeriv m).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖) ≤ 1) :
    ∃ w ∈ derivZeroSet P, z ∈ padicBall p w ((p : ℝ) ^ (-(sStar : ℤ))) := by
  set n := maxGaussIndex P; set φ : ℚ_[p][X] := derivative^[m] P
  let t₀ : ℤ_[p] := Padic.lift z (mem_padicIntSet_iff.mp hz)
  have ht₀ : (t₀ : ℚ_[p]) = z := PadicInt.coe_lift _
  have hn_lt_p : n < p := (maxGaussIndex_le_natDegree P).trans_lt (hdeg.trans_lt hdp)
  have hnorm_iter : ∀ k, m + k ≤ n →
      ‖(derivative^[k] φ).eval z‖ = ‖(P.hasseDeriv (m + k)).eval z‖ := fun k hk ↦ by
    rw [show derivative^[k] φ = derivative^[m + k] P by
      rw [← Function.iterate_add_apply, add_comm]]
    exact norm_iterate_deriv_eq_hasse (hk.trans_lt hn_lt_p) z
  have hnorm_hasse_L : ‖(φ.hasseDeriv (n - m)).eval z‖ = padicGaussNorm P := by
    have hnorm := congr_arg norm (hasseDeriv_eval_mul_factorial φ (n - m) z)
    rw [norm_mul, norm_factorial_eq_one (by omega), mul_one, hnorm_iter (n - m) (by omega),
      Nat.add_sub_of_le hmn.le, norm_hasseDeriv_maxGaussIndex P hz] at hnorm
    exact hnorm
  have hφ_g : padicGaussNormPlus φ ≤ padicGaussNorm P := by
    rw [padicGaussNormPlus_def]; exact max_le (padicGaussNorm_iterate_derivative_le P m) hg1.le
  have hr_eq : ‖φ.eval z * (φ.derivative.eval z)⁻¹‖ =
      ‖(P.hasseDeriv m).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖ := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, show φ.eval z = (derivative^[0] φ).eval z from rfl,
      show φ.derivative.eval z = (derivative^[1] φ).eval z from rfl, hnorm_iter 0 (by omega),
      hnorm_iter 1 (by omega), add_zero]
  have hgd : padicGaussNormPlus φ *
      ‖φ.eval z * (φ.derivative.eval z)⁻¹ * ((φ.hasseDeriv (n - m)).eval z)⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, hnorm_hasse_L, hr_eq, ← mul_assoc, mul_comm (padicGaussNormPlus φ),
      mul_assoc]
    have hinv : padicGaussNormPlus φ * (padicGaussNorm P)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (zero_lt_one.trans hg1)]; exact hφ_g
    exact (mul_le_of_le_one_right (div_nonneg (norm_nonneg _) (norm_nonneg _)) hinv).trans_lt
      (hratio.trans_le (zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega)))
  have hstep_norm : ∀ k, 1 ≤ k → k ≤ n - m - 1 →
      ‖((derivative^[k + 1] φ).eval z * ((derivative^[k] φ).eval z)⁻¹ / (k + 1 : ℚ_[p])) *
        (φ.eval z * (φ.derivative.eval z)⁻¹)‖ =
      (‖(P.hasseDeriv (m + k + 1)).eval z‖ / ‖(P.hasseDeriv (m + k)).eval z‖) *
        (‖(P.hasseDeriv m).eval z‖ / ‖(P.hasseDeriv (m + 1)).eval z‖) := fun k hk1 hkL ↦ by
    rw [norm_mul, hr_eq, norm_div, norm_mul, norm_inv,
      show (k + 1 : ℚ_[p]) = ((k + 1 : ℕ) : ℚ_[p]) by push_cast; rfl,
      norm_nat_eq_one (by omega) (by omega), div_one, hnorm_iter (k + 1) (by omega),
      hnorm_iter k (by omega), ← add_assoc, ← div_eq_mul_inv]
  obtain ⟨w, hw1, hw0, hwdist⟩ := exists_root_of_higher_hensel φ t₀ (L := n - m) (by omega)
    (fun k hk1 hkL ↦ by
      rw [ht₀, ← norm_ne_zero_iff, hnorm_iter k (by omega), norm_ne_zero_iff]
      exact hpos (m + k) (by omega) (by omega))
    (fun k hk2 hkL ↦ by rw [ht₀, hstep_norm k (by omega) hkL]; exact hδk k hk2 (by omega))
    (fun hL2 ↦ ⟨by rw [ht₀]; exact hgd.le, by
      rw [ht₀, hstep_norm 1 le_rfl (by omega)]; exact hδ1 (by omega)⟩)
    (fun _ ↦ by rw [ht₀]; exact hgd)
  rw [ht₀, hr_eq] at hwdist
  refine ⟨w, mem_derivZeroSet_iff.mpr ⟨hw1, m, hmn.le.trans (maxGaussIndex_le_natDegree P), hw0⟩,
    mem_padicBall_iff.mpr ?_⟩
  rw [norm_sub_rev]; exact padic_norm_le_zpow_of_lt_succ (hwdist.trans_lt hratio)

/-- Main Section 11–12 covering theorem: every point in `univarDiagSet \ univarFStar` lies in a
closed ball of radius `p ^ (-sStar)` centered at some `w ∈ derivZeroSet P`. -/
theorem univarDiagSet_sdiff_FStar_subset_balls {d sStar : ℕ} {P : ℚ_[p][X]} {H : ℝ}
    (hdeg : P.natDegree ≤ d) (hdp : d < p) (hs1 : 1 ≤ sStar) (h0 : P.coeff 0 = 0)
    (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖) :
    univarDiagSet P H sStar \ univarFStar P H sStar ⊆
      ⋃ w ∈ derivZeroSet P, padicBall p w ((p : ℝ) ^ (-(sStar : ℤ))) := by
  intro z ⟨hzD, hzNF⟩
  have hn2 := two_le_maxGaussIndex_of_nonempty_univarDiagSet h0 hgt ⟨z, hzD⟩
  set n := maxGaussIndex P
  have hg1 : 1 < padicGaussNorm P := by
    obtain ⟨j, -, hj1⟩ := hgt; exact hj1.trans_le (norm_coeff_le_padicGaussNorm P j)
  let h : ℕ → ℝ := fun k ↦ ‖(P.hasseDeriv k).eval z‖; set J := univarJ P z
  have hJ_pos : 0 < J := (zpow_pos (p_pos (p := p)) _).trans hzD.2.1
  have hJ_inv_lt : J⁻¹ < (p : ℝ) ^ (-(sStar : ℤ) + 1) := by
    have h1 := inv_strictAnti₀ (zpow_pos (p_pos (p := p)) ((sStar : ℤ) - 1)) hzD.2.1
    rwa [← zpow_neg, show -((sStar : ℤ) - 1) = -(sStar : ℤ) + 1 by ring] at h1
  have hhn : h n = padicGaussNorm P := norm_hasseDeriv_maxGaussIndex P hzD.1
  by_cases hA : ∃ j, 1 ≤ j ∧ j < n ∧ h j * J < h (j + 1)
  · classical
    let T := (Finset.Ico 1 n).filter fun j ↦ h j * J < h (j + 1)
    have hTne : T.Nonempty := by
      obtain ⟨j, hj1, hjn, hjlt⟩ := hA
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hjn⟩, hjlt⟩⟩
    let m := T.max' hTne
    have hm_mem := Finset.mem_filter.mp (Finset.max'_mem T hTne)
    obtain ⟨hm1, hmn⟩ := Finset.mem_Ico.mp hm_mem.1
    have hge : ∀ i, m + 1 ≤ i → i < n → h (i + 1) ≤ h i * J := fun i him hin ↦ by
      by_contra hlt; push Not at hlt
      exact absurd (Finset.le_max' T i (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, hin⟩, hlt⟩)) (not_le.mpr (by omega : m < i))
    have hpos : ∀ j, m + 1 ≤ j → j ≤ n → 0 < h j := by
      intro j hjm hjn; obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hjn
      induction r generalizing j with
      | zero => rw [show j = n by omega, hhn]; exact zero_lt_one.trans hg1
      | succ r ih =>
        have h1 := ih (j + 1) (by omega) (by omega) (by omega)
        have h2 := hge j hjm (by omega)
        by_contra hle; push Not at hle
        rw [le_antisymm hle (norm_nonneg _), zero_mul] at h2; linarith
    have hrat : h m / h (m + 1) < J⁻¹ := by
      rw [div_lt_iff₀ (hpos (m + 1) le_rfl (by omega)), mul_comm, ← div_eq_mul_inv,
        lt_div_iff₀ hJ_pos]
      exact hm_mem.2
    have hdiv_le : ∀ i, m + 1 ≤ i → i < n → h (i + 1) / h i ≤ J := fun i hi1 hin ↦
      (div_le_iff₀ (hpos i hi1 hin.le)).mpr (by rw [mul_comm]; exact hge i hi1 hin)
    obtain ⟨w, hw, hzw⟩ := hensel_deriv_ball (m := m) hdeg hdp hs1 hg1 hzD.1 hm1 hmn
      (fun j hj1 hjn ↦ norm_pos_iff.mp (hpos j hj1 hjn)) (hrat.trans hJ_inv_lt)
      (fun h2 ↦ (mul_lt_mul_of_pos_left hrat (div_pos (hpos (m + 2) (by omega) h2)
        (hpos (m + 1) le_rfl (by omega)))).trans_le
        ((mul_le_mul_of_nonneg_right (hdiv_le (m + 1) le_rfl (by omega))
          (inv_nonneg.mpr hJ_pos.le)).trans_eq (mul_inv_cancel₀ hJ_pos.ne')))
      (fun k hk2 hkL ↦ (mul_le_mul (hdiv_le (m + k) (by omega) (by omega)) hrat.le
        (div_nonneg (norm_nonneg _) (norm_nonneg _)) hJ_pos.le).trans_eq
        (mul_inv_cancel₀ hJ_pos.ne'))
    exact mem_iUnion₂.mpr ⟨w, hw, hzw⟩
  · push Not at hA
    have hpos : ∀ j, 1 ≤ j → j ≤ n → 0 < h j := by
      intro j hj1 hjn; obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hjn
      induction r generalizing j with
      | zero => rw [show j = n by omega, hhn]; exact zero_lt_one.trans hg1
      | succ r ih =>
        have h1 := ih (j + 1) (by omega) (by omega) (by omega)
        have h2 := hA j hj1 (by omega)
        by_contra hle; push Not at hle
        rw [le_antisymm hle (norm_nonneg _), zero_mul] at h2; linarith
    have hex_J : ∃ k ∈ Finset.Icc 2 n, h k ^ ((k : ℝ)⁻¹) = J := by
      by_contra hno; push Not at hno
      have hlt_all : ∀ k ∈ Finset.Icc 2 P.natDegree, h k ^ ((k : ℝ)⁻¹) < J := fun k hk ↦ by
        have hk2 := (Finset.mem_Icc.mp hk).1
        by_cases hkn : k ≤ n
        · exact lt_of_le_of_ne (hasseDeriv_rpow_le_univarJ P z hk2)
            (hno k (Finset.mem_Icc.mpr ⟨hk2, hkn⟩))
        · exact (hasseDeriv_rpow_lt_maxGaussIndex hg1 hn2 (by omega) hzD.1).trans_le
            (hasseDeriv_rpow_le_univarJ P z hn2)
      obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.Icc 2 P.natDegree)
        (fun k ↦ h k ^ ((k : ℝ)⁻¹))
        ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn2.trans (maxGaussIndex_le_natDegree P)⟩⟩
      linarith [(univarJ_le_iff (Real.rpow_nonneg (norm_nonneg _) _)).mpr hmax, hlt_all k hk]
    classical
    let U := (Finset.Icc 2 n).filter fun k ↦ h k ^ ((k : ℝ)⁻¹) = J
    have hUne : U.Nonempty := by
      obtain ⟨k, hk, hkeq⟩ := hex_J; exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkeq⟩⟩
    let m₀ := U.max' hUne
    have hm₀_mem := Finset.mem_filter.mp (Finset.max'_mem U hUne)
    obtain ⟨hm₀2, hm₀n⟩ := Finset.mem_Icc.mp hm₀_mem.1
    have hm₀_eq : h m₀ = J ^ m₀ := by
      have h1 := congr_arg (fun x : ℝ ↦ x ^ (m₀ : ℝ)) hm₀_mem.2
      rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
        Real.rpow_one, Real.rpow_natCast] at h1
    have hgt_m₀ : ∀ k, m₀ < k → k ≤ n → h k < J ^ k := fun k hmk hkn ↦ by
      have hlt : h k ^ ((k : ℝ)⁻¹) < J :=
        lt_of_le_of_ne (hasseDeriv_rpow_le_univarJ P z (by omega)) fun heq ↦
          absurd (Finset.le_max' U k (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, hkn⟩, heq⟩)) (not_le.mpr hmk)
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt
        (Nat.cast_pos.mpr (by omega : 0 < k))
      rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
        Real.rpow_one, Real.rpow_natCast] at h1
    have hdiv_le : ∀ i, 1 ≤ i → i < n → h (i + 1) / h i ≤ J := fun i hi1 hin ↦
      (div_le_iff₀ (hpos i hi1 hin.le)).mpr (by rw [mul_comm]; exact hA i hi1 hin)
    have hrun : h (m₀ - 1) ≤ J ^ (m₀ - 1) →
        ∃ w ∈ derivZeroSet P, z ∈ padicBall p w ((p : ℝ) ^ (-(sStar : ℤ))) := fun hprev ↦ by
      have hsub_add : m₀ - 1 + 1 = m₀ := by omega
      have hrat : h (m₀ - 1) / h m₀ ≤ J⁻¹ := by
        rw [hm₀_eq, div_le_iff₀ (pow_pos hJ_pos m₀), show J⁻¹ * J ^ m₀ = J ^ (m₀ - 1) by
          conv_lhs =>
            rw [← hsub_add, pow_succ', ← mul_assoc, inv_mul_cancel₀ hJ_pos.ne', one_mul]]
        exact hprev
      refine hensel_deriv_ball (m := m₀ - 1) hdeg hdp hs1 hg1 hzD.1 (by omega) (by omega)
        (fun j hj1 hjn ↦ norm_pos_iff.mp (hpos j (by omega) hjn))
        (by rw [hsub_add]; exact hrat.trans_lt hJ_inv_lt) (fun h2 ↦ ?_) (fun k hk2 hkL ↦ by
          rw [hsub_add]
          exact (mul_le_mul (hdiv_le (m₀ - 1 + k) (by omega) (by omega)) hrat
            (div_nonneg (norm_nonneg _) (norm_nonneg _)) hJ_pos.le).trans_eq
            (mul_inv_cancel₀ hJ_pos.ne'))
      rw [hsub_add, show m₀ - 1 + 2 = m₀ + 1 by omega]
      calc (h (m₀ + 1) / h m₀) * (h (m₀ - 1) / h m₀)
          ≤ (h (m₀ + 1) / h m₀) * J⁻¹ :=
            mul_le_mul_of_nonneg_left hrat (div_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = h (m₀ + 1) / J ^ (m₀ + 1) := by rw [hm₀_eq, pow_succ]; field_simp [hJ_pos.ne']
        _ < 1 := (div_lt_one (pow_pos hJ_pos _)).mpr (hgt_m₀ (m₀ + 1) (by omega) (by omega))
    by_cases hm₀3 : 3 ≤ m₀
    · obtain ⟨w, hw, hzw⟩ := hrun (norm_hasseDeriv_le_univarJ_pow P z (by omega))
      exact mem_iUnion₂.mpr ⟨w, hw, hzw⟩
    · have hm₀_eq2 : m₀ = 2 := by omega
      have hJ_eq2 : J = h 2 ^ ((2 : ℝ)⁻¹) := by
        have h1 : h m₀ ^ ((m₀ : ℝ)⁻¹) = J := hm₀_mem.2
        rw [hm₀_eq2] at h1; simpa using h1.symm
      by_cases h1le : h 1 ≤ J
      · obtain ⟨w, hw, hzw⟩ := hrun (by simpa [hm₀_eq2] using h1le)
        exact mem_iUnion₂.mpr ⟨w, hw, hzw⟩
      · push Not at h1le; exfalso; apply hzNF
        refine mem_univarFStar_iff.mpr ⟨hzD, ?_, ?_, ?_⟩
        · intro k hk3 hkn
          have h1 := Real.rpow_lt_rpow (norm_nonneg _) (hgt_m₀ k (by omega) hkn)
            (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < k)))
          rwa [← Real.rpow_natCast, ← Real.rpow_mul hJ_pos.le,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one, hJ_eq2] at h1
        · rw [← hasseDeriv_one, ← hJ_eq2]; exact h1le
        · intro k hk2 hkn
          have h1_eq : h 1 = (p : ℝ) ^ (sStar : ℤ) :=
            le_antisymm (by simpa [h, hasseDeriv_one] using hzD.2.2.2.1)
              (padic_zpow_le_norm_of_pred_lt (hzD.2.1.trans h1le))
          have h2_lt : h 2 < (p : ℝ) ^ (2 * (sStar : ℤ)) := by
            have := Real.rpow_lt_rpow hJ_pos.le (h1_eq ▸ h1le) (by norm_num : (0 : ℝ) < 2)
            rwa [hJ_eq2, ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ)⁻¹ * 2 = 1 by norm_num,
              Real.rpow_one, ← Real.rpow_intCast, ← Real.rpow_mul (p_pos (p := p)).le,
              show ((sStar : ℤ) : ℝ) * 2 = ((2 * (sStar : ℤ) : ℤ) : ℝ) by push_cast; ring,
              Real.rpow_intCast] at this
          have h2_le := padic_norm_le_zpow_of_lt_succ (m := 2 * (sStar : ℤ) - 1)
            (by simpa [sub_add_cancel] using h2_lt)
          have hJ_lt_ps : J < (p : ℝ) ^ (sStar : ℤ) := by
            rw [hJ_eq2]
            have h1 := Real.rpow_le_rpow (norm_nonneg _) h2_le (by norm_num : (0 : ℝ) ≤ 2⁻¹)
            rw [← Real.rpow_intCast, ← Real.rpow_mul (p_pos (p := p)).le] at h1
            have hlt_exp : (((2 * (sStar : ℤ) - 1 : ℤ) : ℝ) * 2⁻¹) < ((sStar : ℤ) : ℝ) := by
              push_cast; linarith
            exact h1.trans_lt (by
              rw [← Real.rpow_intCast]
              exact Real.rpow_lt_rpow_of_exponent_lt (one_lt_p (p := p)) hlt_exp)
          have hstep := hA (k - 1) (by omega) (by omega)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hstep
          have hpos' : 0 < h (k - 1) := hpos (k - 1) (by omega) (by omega)
          exact hstep.trans_lt (by
            rw [mul_comm]; exact mul_lt_mul_of_pos_right hJ_lt_ps hpos')

/-- Haar measure bound on `univarDiagSet P H sStar \ univarFStar P H sStar`. -/
theorem measure_univarDiagSet_sdiff_FStar_le [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {d sStar : ℕ} {P : ℚ_[p][X]} {H : ℝ} (hdeg : P.natDegree ≤ d) (hdp : d < p)
    (hs1 : 1 ≤ sStar) (h0 : P.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖) :
    (TauCeti.localAddHaar ℚ_[p]).real (univarDiagSet P H sStar \ univarFStar P H sStar) ≤
      ((d * (d + 1) / 2 : ℕ) : ℝ) * (p : ℝ) ^ (-(sStar : ℤ)) := by
  classical
  have hP0 : P ≠ 0 := by
    obtain ⟨j, -, hj1⟩ := hgt; intro h; rw [h, coeff_zero, norm_zero] at hj1; linarith
  have hfin := finite_derivZeroSet hP0; let F := hfin.toFinset
  have hsub : univarDiagSet P H sStar \ univarFStar P H sStar ⊆
      ⋃ w ∈ F, padicBall p w ((p : ℝ) ^ (-(sStar : ℤ))) := fun z hz ↦ by
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp
      (univarDiagSet_sdiff_FStar_subset_balls hdeg hdp hs1 h0 hgt hz)
    exact mem_iUnion₂.mpr ⟨w, hfin.mem_toFinset.mpr hw, hzw⟩
  have hfin_b : ∀ w ∈ F,
      TauCeti.localAddHaar ℚ_[p] (padicBall p w ((p : ℝ) ^ (-(sStar : ℤ)))) < ∞ :=
    fun w _ ↦ by
      rw [localAddHaar_padicBall_zpow]
      exact ENNReal.zpow_lt_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        (ENNReal.natCast_ne_top p) _
  have hμ := (measureReal_mono hsub (measure_biUnion_lt_top F.finite_toSet hfin_b).ne).trans
    (measureReal_biUnion_finset_le F _)
  have hcard : F.card ≤ d * (d + 1) / 2 := by
    rw [← ncard_eq_toFinset_card _ hfin]
    exact (ncard_derivZeroSet_le hP0).trans
      (Nat.div_le_div_right (Nat.mul_le_mul hdeg (Nat.add_le_add_right hdeg 1)))
  calc (TauCeti.localAddHaar ℚ_[p]).real (univarDiagSet P H sStar \ univarFStar P H sStar)
      ≤ ∑ w ∈ F, (TauCeti.localAddHaar ℚ_[p]).real
          (padicBall p w ((p : ℝ) ^ (-(sStar : ℤ)))) := hμ
    _ = (F.card : ℝ) * (p : ℝ) ^ (-(sStar : ℤ)) := by
        rw [Finset.sum_congr rfl fun w _ ↦ localAddHaar_real_padicBall_zpow w (sStar : ℤ),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d * (d + 1) / 2 : ℕ) : ℝ) * (p : ℝ) ^ (-(sStar : ℤ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (zpow_pos (p_pos (p := p)) _).le

/-- Full Section 11–12 reduction of `univarOscInt P H` to `univarFStar P H t`. -/
theorem univar_oscInt_reduction_to_FStar [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {d t : ℕ} (P : ℚ_[p][X]) (hdeg : P.natDegree ≤ d) (hdp : d < p) {H : ℝ} (ht1 : 1 ≤ t)
    (ht_lt : (p : ℝ) ^ ((t : ℤ) - 1) < H) (ht_le : H ≤ (p : ℝ) ^ (t : ℤ))
    (h0 : P.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖) :
    ‖univarOscInt P H -
        ∫ z in univarFStar P H t, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p])‖ ≤
      (2 * (d : ℝ) ^ 2 * sublevelConst d + ((d * (d + 1) / 2 : ℕ) : ℝ)) * H⁻¹ := by
  have hF_meas : MeasurableSet (univarFStar P H t) := by
    have hD : MeasurableSet (univarDiagSet P H t) :=
      measurableSet_padicIntSet.inter
        ((isOpen_lt continuous_const (continuous_univarJ P)).measurableSet.inter
          ((isClosed_le (continuous_univarJ P) continuous_const).measurableSet.inter
            ((isClosed_le (continuous_norm.comp P.derivative.continuous)
              continuous_const).measurableSet.inter
              (isClosed_le continuous_const (continuous_univarH P)).measurableSet)))
    have h1 : MeasurableSet (⋂ k ∈ Finset.Icc 3 (maxGaussIndex P), {z : ℚ_[p] |
        ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) < ‖(P.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹)}) :=
      Finset.measurableSet_biInter _ fun k _ ↦
        (isOpen_lt ((continuous_norm.comp (P.hasseDeriv k).continuous).rpow_const fun _ ↦
            Or.inr (inv_nonneg.mpr (Nat.cast_nonneg k)))
          ((continuous_norm.comp (P.hasseDeriv 2).continuous).rpow_const fun _ ↦
            Or.inr (by norm_num))).measurableSet
    have h2 : MeasurableSet {z : ℚ_[p] |
        ‖(P.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹) < ‖P.derivative.eval z‖} :=
      (isOpen_lt ((continuous_norm.comp (P.hasseDeriv 2).continuous).rpow_const fun _ ↦
          Or.inr (by norm_num))
        (continuous_norm.comp P.derivative.continuous)).measurableSet
    have h3 : MeasurableSet (⋂ k ∈ Finset.Icc 2 (maxGaussIndex P), {z : ℚ_[p] |
        ‖(P.hasseDeriv k).eval z‖ < (p : ℝ) ^ (t : ℤ) * ‖(P.hasseDeriv (k - 1)).eval z‖}) :=
      Finset.measurableSet_biInter _ fun k _ ↦
        (isOpen_lt (continuous_norm.comp (P.hasseDeriv k).continuous)
          (continuous_const.mul
            (continuous_norm.comp (P.hasseDeriv (k - 1)).continuous))).measurableSet
    have heq : univarFStar P H t = univarDiagSet P H t ∩
        ((⋂ k ∈ Finset.Icc 3 (maxGaussIndex P), {z : ℚ_[p] |
          ‖(P.hasseDeriv k).eval z‖ ^ ((k : ℝ)⁻¹) < ‖(P.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹)}) ∩
          ({z : ℚ_[p] | ‖(P.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹) < ‖P.derivative.eval z‖} ∩
          (⋂ k ∈ Finset.Icc 2 (maxGaussIndex P), {z : ℚ_[p] |
            ‖(P.hasseDeriv k).eval z‖ <
              (p : ℝ) ^ (t : ℤ) * ‖(P.hasseDeriv (k - 1)).eval z‖}))) := by
      ext z; simp [Finset.mem_Icc]
    rw [heq]; exact hD.inter (h1.inter (h2.inter h3))
  have hint : IntegrableOn (fun z : ℚ_[p] ↦ padicAddChar p (P.eval z))
      (padicIntSet p) (TauCeti.localAddHaar ℚ_[p]) :=
    (continuous_padicAddChar.comp P.continuous).continuousOn.integrableOn_compact
      isCompact_padicIntSet
  have hsubF : univarFStar P H t ⊆ univarDiagSet P H t := fun _ h ↦ h.1
  have hdiff : ∫ z in univarDiagSet P H t, padicAddChar p (P.eval z)
        ∂(TauCeti.localAddHaar ℚ_[p]) -
      ∫ z in univarFStar P H t, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) =
      ∫ z in univarDiagSet P H t \ univarFStar P H t,
        padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) := by
    have hu := (Set.sdiff_union_of_subset hsubF).symm
    have hsub1 : univarDiagSet P H t \ univarFStar P H t ⊆ padicIntSet p := fun _ h ↦ h.1.1
    have hsub2 : univarFStar P H t ⊆ padicIntSet p := fun _ h ↦ h.1.1
    conv_lhs => rw [hu, setIntegral_union disjoint_sdiff_self_left hF_meas
      (hint.mono_set hsub1) (hint.mono_set hsub2)]
    ring
  have h2 : ‖∫ z in univarDiagSet P H t, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) -
      ∫ z in univarFStar P H t, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p])‖ ≤
      ((d * (d + 1) / 2 : ℕ) : ℝ) * H⁻¹ := by
    rw [hdiff]; refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_padicAddChar, setIntegral_const, smul_eq_mul, mul_one]
    have hH_pos : 0 < H := (zpow_pos (p_pos (p := p)) _).trans ht_lt
    have hinv : (p : ℝ) ^ (-(t : ℤ)) ≤ H⁻¹ := by
      rw [zpow_neg, zpow_natCast]; exact inv_anti₀ hH_pos (by simpa [zpow_natCast] using ht_le)
    exact (measure_univarDiagSet_sdiff_FStar_le hdeg hdp ht1 h0 hgt).trans
      (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _))
  have h1 := univar_oscInt_reduction_to_sStar P hdeg ht1 ht_lt ht_le hgt
  calc ‖univarOscInt P H -
          ∫ z in univarFStar P H t, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p])‖
      = ‖(univarOscInt P H - ∫ z in univarDiagSet P H t, padicAddChar p (P.eval z)
            ∂(TauCeti.localAddHaar ℚ_[p])) +
          (∫ z in univarDiagSet P H t, padicAddChar p (P.eval z) ∂(TauCeti.localAddHaar ℚ_[p]) -
            ∫ z in univarFStar P H t, padicAddChar p (P.eval z)
              ∂(TauCeti.localAddHaar ℚ_[p]))‖ := by ring_nf
    _ ≤ (2 * (d : ℝ) ^ 2 * sublevelConst d) * H⁻¹ + ((d * (d + 1) / 2 : ℕ) : ℝ) * H⁻¹ :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (2 * (d : ℝ) ^ 2 * sublevelConst d + ((d * (d + 1) / 2 : ℕ) : ℝ)) * H⁻¹ := by ring

end HenselCovering

section FStarProperties

variable {p : ℕ} [Fact p.Prime]

/-- Exact values of `‖P'(z)‖`, `‖(P.hasseDeriv 2)(z)‖`, `univarH P z`, and `univarJ P z` on
`univarFStar P H sStar` (Section 12, L1781–1783). -/
theorem univarFStar_deriv_one_two {P : ℚ_[p][X]} {H : ℝ} {sStar : ℕ} {z : ℚ_[p]}
    (h0 : P.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖) (hz : z ∈ univarFStar P H sStar) :
    ‖P.derivative.eval z‖ = (p : ℝ) ^ (sStar : ℤ) ∧
      ‖(P.hasseDeriv 2).eval z‖ = (p : ℝ) ^ (2 * (sStar : ℤ) - 1) ∧
      univarH P z = (p : ℝ) ^ (sStar : ℤ) ∧
      univarJ P z = (p : ℝ) ^ ((sStar : ℝ) - 1 / 2) := by
  have hzD := hz.1
  have hn2 := two_le_maxGaussIndex_of_nonempty_univarDiagSet h0 hgt ⟨z, hzD⟩
  have hg1 : 1 < padicGaussNorm P := by
    obtain ⟨j, -, hj1⟩ := hgt; exact hj1.trans_le (norm_coeff_le_padicGaussNorm P j)
  have hJeq : univarJ P z = ‖(P.hasseDeriv 2).eval z‖ ^ ((2 : ℝ)⁻¹) := by
    refine le_antisymm ((univarJ_le_iff (Real.rpow_nonneg (norm_nonneg _) _)).mpr fun k hk ↦ ?_)
      (hasseDeriv_rpow_le_univarJ P z le_rfl)
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | hk3
    · exact le_rfl
    · by_cases hkn : k ≤ maxGaussIndex P
      · exact (hz.2.1 k hk3 hkn).le
      · exact (hasseDeriv_rpow_lt_maxGaussIndex hg1 hn2 (by omega) hzD.1).le.trans
          (by rcases eq_or_lt_of_le hn2 with hn | hn
              · rw [← hn]; norm_num
              · exact (hz.2.1 (maxGaussIndex P) hn le_rfl).le)
  have hd1 : ‖P.derivative.eval z‖ = (p : ℝ) ^ (sStar : ℤ) :=
    le_antisymm hzD.2.2.2.1 (padic_zpow_le_norm_of_pred_lt (hzD.2.1.trans (hJeq ▸ hz.2.2.1)))
  have h2_gt : (p : ℝ) ^ (2 * (sStar : ℤ) - 2) < ‖(P.hasseDeriv 2).eval z‖ := by
    have h := Real.rpow_lt_rpow (zpow_pos (p_pos (p := p)) _).le (hJeq ▸ hzD.2.1)
      (by norm_num : (0 : ℝ) < 2)
    rwa [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_intCast, ← Real.rpow_mul (p_pos (p := p)).le,
      show (((sStar : ℤ) - 1 : ℤ) : ℝ) * 2 = ((2 * (sStar : ℤ) - 2 : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast] at h
  have h2_lt : ‖(P.hasseDeriv 2).eval z‖ < (p : ℝ) ^ (2 * (sStar : ℤ)) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hd1 ▸ hz.2.2.1)
      (by norm_num : (0 : ℝ) < 2)
    rwa [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_intCast, ← Real.rpow_mul (p_pos (p := p)).le,
      show ((sStar : ℤ) : ℝ) * 2 = ((2 * (sStar : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast] at h
  have hd2 : ‖(P.hasseDeriv 2).eval z‖ = (p : ℝ) ^ (2 * (sStar : ℤ) - 1) :=
    le_antisymm (padic_norm_le_zpow_of_lt_succ (by simpa [sub_add_cancel] using h2_lt))
      (padic_zpow_le_norm_of_pred_lt (by convert h2_gt using 2; omega))
  refine ⟨hd1, hd2, by rw [univarH_eq_max_deriv_univarJ, hd1, max_eq_left hzD.2.2.1], ?_⟩
  rw [hJeq, hd2, ← Real.rpow_intCast, ← Real.rpow_mul (p_pos (p := p)).le]
  congr 1; push_cast; ring

/-- Adjacent Hasse derivative ratio bound (Section 12) on `univarFStar`. -/
theorem univarFStar_hasseDeriv_ratio_lt {P : ℚ_[p][X]} {H : ℝ} {sStar : ℕ} {z : ℚ_[p]}
    (hz : z ∈ univarFStar P H sStar) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ maxGaussIndex P) :
    ‖(P.hasseDeriv k).eval z‖ < (p : ℝ) ^ (sStar : ℤ) * ‖(P.hasseDeriv (k - 1)).eval z‖ ∧
      ‖(P.hasseDeriv k).eval z‖ ≤
        (p : ℝ) ^ ((sStar : ℤ) - 1) * ‖(P.hasseDeriv (k - 1)).eval z‖ := by
  have hlt := hz.2.2.2 k hk2 hkn
  refine ⟨hlt, ?_⟩
  have hne : (P.hasseDeriv (k - 1)).eval z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, mul_zero] at hlt; linarith [norm_nonneg ((P.hasseDeriv k).eval z)]
  rw [Padic.norm_eq_zpow_neg_valuation hne, ← zpow_add₀ (p_pos (p := p)).ne'] at hlt ⊢
  exact padic_norm_le_zpow_of_lt_succ (by convert hlt using 2; ring)

/-- Derivative norm bounds (Section 12 and eq. (4)) for ALL
`1 ≤ k` on `univarFStar P H sStar`. -/
theorem univarFStar_hasseDeriv_le {P : ℚ_[p][X]} {H : ℝ} {sStar : ℕ} {z : ℚ_[p]}
    (hs1 : 1 ≤ sStar) (h0 : P.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖)
    (hz : z ∈ univarFStar P H sStar) {k : ℕ} (hk1 : 1 ≤ k) :
    ‖(P.hasseDeriv k).eval z‖ ≤ (p : ℝ) ^ ((k : ℤ) * (sStar : ℤ) - ((k : ℤ) - 1)) := by
  obtain ⟨hd1, -, -, -⟩ := univarFStar_deriv_one_two h0 hgt hz
  have hle_n : ∀ j, 1 ≤ j → j ≤ maxGaussIndex P →
      ‖(P.hasseDeriv j).eval z‖ ≤ (p : ℝ) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) := by
    intro j hj1 hjn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj1
    induction m with
    | zero => simpa [hasseDeriv_one] using hd1.le
    | succ m ih =>
      have hratio := (univarFStar_hasseDeriv_ratio_lt hz (by omega) hjn).2
      rw [show 1 + (m + 1) - 1 = 1 + m by omega] at hratio
      refine hratio.trans ((mul_le_mul_of_nonneg_left (ih (by omega) (by omega))
        (zpow_pos (p_pos (p := p)) _).le).trans ?_)
      rw [← zpow_add₀ (p_pos (p := p)).ne']
      exact zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by push_cast; linarith)
  by_cases hkn : k ≤ maxGaussIndex P
  · exact hle_n k hk1 hkn
  · have hn2 := two_le_maxGaussIndex_of_nonempty_univarDiagSet h0 hgt ⟨z, hz.1⟩
    have hk_le_g : ‖(P.hasseDeriv k).eval z‖ ≤ padicGaussNorm P := by
      simpa [PadicInt.coe_lift] using
        norm_eval_hasseDeriv_le_padicGaussNorm P k (Padic.lift z (mem_padicIntSet_iff.mp hz.1.1))
    rw [← norm_hasseDeriv_maxGaussIndex P hz.1.1] at hk_le_g
    refine hk_le_g.trans ((hle_n (maxGaussIndex P) (by omega) le_rfl).trans
      (zpow_le_zpow_right₀ (one_lt_p (p := p)).le ?_))
    have : ((k : ℤ) - (maxGaussIndex P : ℤ)) * ((sStar : ℤ) - 1) ≥ 0 :=
      mul_nonneg (by omega) (by omega)
    linarith

/-- Local constancy of all Hasse derivative norms (`1 ≤ k ≤ maxGaussIndex P`) and invariance of
`univarFStar P H sStar` on `p ^ (-sStar)`-balls (Section 12, L1810–1831). -/
theorem univarFStar_hasseDeriv_const_on_ball {P : ℚ_[p][X]} {H : ℝ} {sStar : ℕ} {z₀ z : ℚ_[p]}
    (hs1 : 1 ≤ sStar) (h0 : P.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖)
    (hz₀ : z₀ ∈ univarFStar P H sStar) (hz : z ∈ padicBall p z₀ ((p : ℝ) ^ (-(sStar : ℤ)))) :
    (∀ k, 1 ≤ k → k ≤ maxGaussIndex P →
        ‖(P.hasseDeriv k).eval z‖ = ‖(P.hasseDeriv k).eval z₀‖) ∧
      z ∈ univarFStar P H sStar := by
  set n := maxGaussIndex P
  have hg1 : 1 < padicGaussNorm P := by
    obtain ⟨j, -, hj1⟩ := hgt; exact hj1.trans_le (norm_coeff_le_padicGaussNorm P j)
  have hpos : ∀ j, 1 ≤ j → j ≤ n → 0 < ‖(P.hasseDeriv j).eval z₀‖ := by
    intro j hj1 hjn; obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hjn
    induction r generalizing j with
    | zero =>
      rw [show j = n by omega, norm_hasseDeriv_maxGaussIndex P hz₀.1.1]
      exact zero_lt_one.trans hg1
    | succ r ih =>
      have h1 := ih (j + 1) (by omega) (by omega) (by omega)
      have h2 := (univarFStar_hasseDeriv_ratio_lt hz₀ (k := j + 1) (by omega) (by omega)).1
      simp only [Nat.add_sub_cancel] at h2
      by_contra hle; push Not at hle
      rw [le_antisymm hle (norm_nonneg _), mul_zero] at h2; linarith
  have hiter_lt : ∀ k l, 1 ≤ k → 1 ≤ l → k + l ≤ n →
      ‖(P.hasseDeriv (k + l)).eval z₀‖ <
        (p : ℝ) ^ ((l : ℤ) * (sStar : ℤ)) * ‖(P.hasseDeriv k).eval z₀‖ := by
    intro k l hk1 hl1 hkl; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl1
    induction m with
    | zero => simpa using (univarFStar_hasseDeriv_ratio_lt hz₀ (k := k + 1) (by omega) hkl).1
    | succ m ih =>
      have h1 := (univarFStar_hasseDeriv_ratio_lt hz₀ (k := k + (1 + m) + 1) (by omega)
        (by omega)).1
      simp only [Nat.add_sub_cancel] at h1
      refine h1.trans ((mul_lt_mul_of_pos_left (ih (by omega) (by omega))
        (zpow_pos (p_pos (p := p)) _)).trans_eq ?_)
      rw [← mul_assoc, ← zpow_add₀ (p_pos (p := p)).ne']; congr 2; push_cast; ring
  have hconst : ∀ k, 1 ≤ k → k ≤ n →
      ‖(P.hasseDeriv k).eval z‖ = ‖(P.hasseDeriv k).eval z₀‖ := fun k hk1 hkn ↦ by
    rw [show z = z₀ + (z - z₀) by ring, hasseDeriv_eval_taylor, Finset.sum_range_succ']
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one]
    have hrem : ‖∑ l ∈ Finset.range P.natDegree,
        (((k + (l + 1)).choose (l + 1) : ℕ) : ℚ_[p]) *
          (P.hasseDeriv (k + (l + 1))).eval z₀ * (z - z₀) ^ (l + 1)‖ <
        ‖(P.hasseDeriv k).eval z₀‖ := by
      refine norm_sum_padic_lt _ _ (hpos k hk1 hkn) fun l _ ↦ ?_
      rw [norm_mul, norm_mul, norm_pow]
      have h1 := mul_le_of_le_one_left (norm_nonneg ((P.hasseDeriv (k + (l + 1))).eval z₀))
        (norm_natCast_le_one (p := p) ((k + (l + 1)).choose (l + 1)))
      have h2 : ‖z - z₀‖ ^ (l + 1) ≤ (p : ℝ) ^ (-(sStar : ℤ) * ((l + 1 : ℕ) : ℤ)) := by
        have hpow := pow_le_pow_left₀ (norm_nonneg _) (mem_padicBall_iff.mp hz) (l + 1)
        rwa [← zpow_natCast ((p : ℝ) ^ (-(sStar : ℤ))), ← zpow_mul] at hpow
      have h3 := (mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) _)).trans
        (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      refine h3.trans_lt ?_
      by_cases hkl : k + (l + 1) ≤ n
      · refine (mul_lt_mul_of_pos_right (hiter_lt k (l + 1) hk1 (by omega) hkl)
          (zpow_pos (p_pos (p := p)) _)).trans_eq ?_
        have hzero_exp : ((l + 1 : ℕ) : ℤ) * (sStar : ℤ) + -(sStar : ℤ) * ((l + 1 : ℕ) : ℤ) = 0 :=
          by ring
        rw [mul_right_comm, ← zpow_add₀ (p_pos (p := p)).ne', hzero_exp, zpow_zero, one_mul]
      · have hle_n : ‖(P.hasseDeriv (k + (l + 1))).eval z₀‖ ≤ ‖(P.hasseDeriv n).eval z₀‖ := by
          rw [norm_hasseDeriv_maxGaussIndex P hz₀.1.1]
          simpa [PadicInt.coe_lift] using norm_eval_hasseDeriv_le_padicGaussNorm P (k + (l + 1))
            (Padic.lift z₀ (mem_padicIntSet_iff.mp hz₀.1.1))
        have hnk : ‖(P.hasseDeriv n).eval z₀‖ ≤
            (p : ℝ) ^ (((n - k : ℕ) : ℤ) * (sStar : ℤ)) * ‖(P.hasseDeriv k).eval z₀‖ := by
          rcases eq_or_lt_of_le hkn with rfl | hlt
          · simp
          · have h := hiter_lt k (n - k) hk1 (by omega) (by omega)
            rw [Nat.add_sub_of_le hkn] at h; exact h.le
        have hlt_z : (p : ℝ) ^ (-(sStar : ℤ) * ((l + 1 : ℕ) : ℤ)) <
            (p : ℝ) ^ (-(((n - k : ℕ) : ℤ) * (sStar : ℤ))) := by
          refine zpow_lt_zpow_right₀ (one_lt_p (p := p)) ?_
          have h1 : (((n - k : ℕ) : ℤ)) < ((l + 1 : ℕ) : ℤ) := by omega
          have h2 : (0 : ℤ) < (sStar : ℤ) := by omega
          nlinarith
        refine (mul_le_mul_of_nonneg_right (hle_n.trans hnk)
          (zpow_pos (p_pos (p := p)) _).le).trans_lt ?_
        rw [mul_right_comm]
        exact (mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hlt_z (zpow_pos (p_pos (p := p)) _))
          (hpos k hk1 hkn)).trans_eq (by
            rw [← zpow_add₀ (p_pos (p := p)).ne', add_neg_cancel, zpow_zero, one_mul])
    rw [add_comm, Padic.add_eq_max_of_ne hrem.ne', max_eq_left hrem.le]
  refine ⟨hconst, ?_⟩
  have hz_int : z ∈ padicIntSet p := by
    rw [mem_padicIntSet_iff, show z = z₀ + (z - z₀) by ring]
    have hle1 : (p : ℝ) ^ (-(sStar : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega)
    exact (Padic.nonarchimedean _ _).trans
      (max_le (mem_padicIntSet_iff.mp hz₀.1.1) ((mem_padicBall_iff.mp hz).trans hle1))
  obtain ⟨hJeq, hHeq⟩ := univar_ball_constancy P hz₀.1.2.2.1 hz
  have hn2 := two_le_maxGaussIndex_of_nonempty_univarDiagSet h0 hgt ⟨z₀, hz₀.1⟩
  have hd1_eq : ‖P.derivative.eval z‖ = ‖P.derivative.eval z₀‖ := by
    simpa [hasseDeriv_one] using hconst 1 le_rfl (by omega)
  refine mem_univarFStar_iff.mpr
    ⟨⟨hz_int, hJeq.symm ▸ hz₀.1.2.1, hJeq.symm ▸ hz₀.1.2.2.1, hd1_eq.symm ▸ hz₀.1.2.2.2.1,
      hHeq.symm ▸ hz₀.1.2.2.2.2⟩, ?_, ?_, ?_⟩
  · intro k hk3 hkn
    rw [hconst k (by omega) hkn, hconst 2 (by omega) hn2]; exact hz₀.2.1 k hk3 hkn
  · rw [hconst 2 (by omega) hn2, hd1_eq]; exact hz₀.2.2.1
  · intro k hk2 hkn
    rw [hconst k (by omega) hkn, hconst (k - 1) (by omega) (by omega)]; exact hz₀.2.2.2 k hk2 hkn

end FStarProperties

end Papers.arxiv_2012_08211

end
