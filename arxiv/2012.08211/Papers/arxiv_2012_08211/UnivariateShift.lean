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

public import Papers.arxiv_2012_08211.UnivariateCluster

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Section 14 Translation Invariance and Claim 1 Coefficient Bounds

Formalizes the polynomial translation invariance of Hasse derivatives and `univarFStar`, the
truncation-to-`maxGaussIndex` derivative approximation `norm_hasseDeriv_eval_p_mul_sub_lt_gauss`,
and Section 14 Claim 1 (`section14_claim1`, `main.tex` L2078–2130) of `arXiv:2012.08211v1` under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_08211

open Polynomial Set

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma p_pos : (0 : ℝ) < p := zero_lt_one.trans one_lt_p

private lemma norm_natCast_le_one (m : ℕ) : ‖(m : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (m : ℤ)

private lemma norm_p_pow_pow (a b : ℕ) :
    ‖((p : ℚ_[p]) ^ a) ^ b‖ = (p : ℝ) ^ (-((a : ℤ) * (b : ℤ))) := by
  rw [← pow_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_mul]

private lemma padic_norm_le_zpow_of_lt_succ {x : ℚ_[p]} {m : ℤ}
    (hx : ‖x‖ < (p : ℝ) ^ (m + 1)) : ‖x‖ ≤ (p : ℝ) ^ m := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero]; exact (zpow_pos (p_pos (p := p)) m).le
  · rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
    have := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp hx
    exact zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega)

private lemma coeff_finset_sum_poly {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

private lemma eval_finset_sum_poly {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma norm_hasseDeriv_eval_zero (P : ℚ_[p][X]) (k : ℕ) :
    (P.hasseDeriv k).eval 0 = P.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one,
    one_mul]

private lemma norm_hasseDeriv_maxGaussIndex_self (P : ℚ_[p][X]) {z : ℚ_[p]}
    (hz : z ∈ padicIntSet p) :
    ‖(P.hasseDeriv (maxGaussIndex P)).eval z‖ = padicGaussNorm P := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  · set n := maxGaussIndex P
    have hdeg : (P.hasseDeriv n).natDegree < P.natDegree + 1 :=
      Nat.lt_succ_of_le ((natDegree_hasseDeriv_le P n).trans (Nat.sub_le _ _))
    rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ']
    simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
      mul_one]
    have hz1 := mem_padicIntSet_iff.mp hz
    have hrem : ‖∑ i ∈ Finset.range P.natDegree,
        (((i + 1 + n).choose n : ℕ) : ℚ_[p]) * P.coeff (i + 1 + n) * z ^ (i + 1)‖ <
        padicGaussNorm P :=
      norm_sum_padic_lt _ _ (padicGaussNorm_pos_iff.mpr hP0) fun i _ ↦ by
        rw [norm_mul, norm_mul, norm_pow]
        have h1 := mul_le_of_le_one_left (norm_nonneg (P.coeff (i + 1 + n)))
          (norm_natCast_le_one (p := p) ((i + 1 + n).choose n))
        have h2 := mul_le_of_le_one_right (norm_nonneg (P.coeff (i + 1 + n)))
          (pow_le_one₀ (norm_nonneg z) hz1 (n := i + 1))
        exact ((mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg z) (i + 1))).trans
          h2).trans_lt (norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hP0 (by omega))
    rw [add_comm, Padic.add_eq_max_of_ne (by rw [norm_coeff_maxGaussIndex]; exact hrem.ne'),
      norm_coeff_maxGaussIndex, max_eq_left hrem.le]

private lemma norm_factorial_eq_one {k : ℕ} (hk : k < p) : ‖(k.factorial : ℚ_[p])‖ = 1 :=
  inv_eq_one.mp (inv_norm_factorial_padic_eq_one_of_lt_prime (p := p) hk)

private lemma norm_choose_eq_one {n k : ℕ} (hkn : k ≤ n) (hnp : n < p) :
    ‖((n.choose k : ℕ) : ℚ_[p])‖ = 1 := by
  have hmul := Nat.choose_mul_factorial_mul_factorial hkn
  have hn1 := norm_factorial_eq_one (p := p) hnp
  have hk1 := norm_factorial_eq_one (p := p) (hkn.trans_lt hnp)
  have hnk1 := norm_factorial_eq_one (p := p) ((Nat.sub_le n k).trans_lt hnp)
  have hnorm := congr_arg (fun m : ℕ ↦ ‖(m : ℚ_[p])‖) hmul
  push_cast at hnorm
  rw [norm_mul, norm_mul, hk1, hnk1, mul_one, mul_one] at hnorm
  exact hnorm.trans hn1

end Helpers

section Translation

variable {p : ℕ} [Fact p.Prime]

/-- Composition of a polynomial `P` with `X + C a` commutes with Hasse derivatives. -/
theorem hasseDeriv_comp_X_add_C {R : Type*} [CommRing R] (P : R[X]) (a : R) (k : ℕ) :
    (P.comp (X + C a)).hasseDeriv k = (P.hasseDeriv k).comp (X + C a) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simp only [add_comp, map_add, hf, hg]
  | monomial n c =>
    rw [Polynomial.hasseDeriv_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      mul_comp, C_comp, pow_comp, X_comp, mul_comp, C_comp, pow_comp, X_comp,
      ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul, C_mul, mul_comm (C (n.choose k : R)),
      mul_assoc]
    congr 1
    ext j
    rw [hasseDeriv_coeff, coeff_C_mul, coeff_X_add_C_pow, coeff_X_add_C_pow]
    by_cases h : j + k ≤ n
    · have h_pow : n - (j + k) = n - k - j := by omega
      have h_bin : (j + k).choose k * n.choose (j + k) = n.choose k * (n - k).choose j := by
        have h1 := @Nat.choose_mul n (j + k) k (by omega)
        simpa [Nat.add_sub_cancel, mul_comm] using h1
      calc (((j + k).choose k : ℕ) : R) * (a ^ (n - (j + k)) * ((n.choose (j + k) : ℕ) : R))
          = a ^ (n - (j + k)) * (((j + k).choose k * n.choose (j + k) : ℕ) : R) := by
            rw [Nat.cast_mul]; ring
        _ = a ^ (n - k - j) * ((n.choose k * (n - k).choose j : ℕ) : R) := by rw [h_pow, h_bin]
        _ = ((n.choose k : ℕ) : R) * (a ^ (n - k - j) * (((n - k).choose j : ℕ) : R)) := by
            rw [Nat.cast_mul]; ring
    · have h1 : n < j + k := Nat.lt_of_not_ge h
      rw [Nat.choose_eq_zero_of_lt h1, Nat.cast_zero, mul_zero, mul_zero]
      by_cases hkn : k ≤ n
      · rw [Nat.choose_eq_zero_of_lt (by omega : n - k < j), Nat.cast_zero, mul_zero, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn), Nat.cast_zero, zero_mul]

/-- Shifted polynomial `P(a + X) - P(a)` with constant term zero. -/
def shiftedPoly {R : Type*} [CommRing R] (P : R[X]) (a : R) : R[X] :=
  P.comp (X + C a) - C (P.eval a)

/-- Defining formula for `shiftedPoly`. -/
theorem shiftedPoly_def {R : Type*} [CommRing R] (P : R[X]) (a : R) :
    shiftedPoly P a = P.comp (X + C a) - C (P.eval a) := by rfl

@[simp, grind =]
theorem shiftedPoly_coeff_zero {R : Type*} [CommRing R] (P : R[X]) (a : R) :
    (shiftedPoly P a).coeff 0 = 0 := by
  rw [shiftedPoly_def, coeff_sub, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C,
    zero_add, coeff_C_zero, sub_self]

@[simp, grind =]
theorem eval_shiftedPoly {R : Type*} [CommRing R] (P : R[X]) (a y : R) :
    (shiftedPoly P a).eval y = P.eval (a + y) - P.eval a := by
  rw [shiftedPoly_def, eval_sub, eval_comp, eval_add, eval_X, eval_C, eval_C, add_comm y a]

theorem natDegree_shiftedPoly_le {R : Type*} [CommRing R] (P : R[X]) (a : R) :
    (shiftedPoly P a).natDegree ≤ P.natDegree := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [Subsingleton.elim (shiftedPoly P a) 0, natDegree_zero]; exact Nat.zero_le _
  · rw [shiftedPoly_def]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_comp_le (p := P) (q := X + C a)).trans (by rw [natDegree_X_add_C, mul_one])

theorem hasseDeriv_shiftedPoly {R : Type*} [CommRing R] (P : R[X]) (a : R) {k : ℕ} (hk : 1 ≤ k) :
    (shiftedPoly P a).hasseDeriv k = (P.hasseDeriv k).comp (X + C a) := by
  rw [shiftedPoly_def, map_sub, Polynomial.hasseDeriv_C k (P.eval a) hk, sub_zero,
    hasseDeriv_comp_X_add_C]

theorem eval_hasseDeriv_shiftedPoly {R : Type*} [CommRing R] (P : R[X]) (a y : R) {k : ℕ}
    (hk : 1 ≤ k) :
    ((shiftedPoly P a).hasseDeriv k).eval y = (P.hasseDeriv k).eval (a + y) := by
  rw [hasseDeriv_shiftedPoly P a hk, eval_comp, eval_add, eval_X, eval_C, add_comm]

theorem univarJ_shiftedPoly (P : ℚ_[p][X]) (a y : ℚ_[p]) :
    univarJ (shiftedPoly P a) y = univarJ P (a + y) := by
  refine le_antisymm ((univarJ_le_iff (univarJ_nonneg P (a + y))).mpr fun k hk ↦ ?_)
    ((univarJ_le_iff (univarJ_nonneg _ _)).mpr fun k hk ↦ ?_)
  · have hk2 := (Finset.mem_Icc.mp hk).1
    rw [eval_hasseDeriv_shiftedPoly P a y (by omega)]
    exact hasseDeriv_rpow_le_univarJ P (a + y) hk2
  · have hk2 := (Finset.mem_Icc.mp hk).1
    rw [← eval_hasseDeriv_shiftedPoly P a y (by omega)]
    exact hasseDeriv_rpow_le_univarJ (shiftedPoly P a) y hk2

theorem univarH_shiftedPoly (P : ℚ_[p][X]) (a y : ℚ_[p]) :
    univarH (shiftedPoly P a) y = univarH P (a + y) := by
  rw [univarH_eq_max_deriv_univarJ, univarH_eq_max_deriv_univarJ, univarJ_shiftedPoly,
    ← hasseDeriv_one, eval_hasseDeriv_shiftedPoly P a y le_rfl, hasseDeriv_one]

/-- Translation invariance of `padicGaussNorm`, `maxGaussIndex`, and `univarFStar` under shifting
by `a ∈ ℤ_p`. -/
theorem univarFStar_shiftedPoly {P : ℚ_[p][X]} {a : ℚ_[p]} (ha : a ∈ padicIntSet p)
    {H : ℝ} {sStar : ℕ} {y : ℚ_[p]} (hy : y ∈ padicIntSet p)
    (h0 : P.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖P.coeff j‖) :
    (padicGaussNorm (shiftedPoly P a) = padicGaussNorm P ∧
      maxGaussIndex (shiftedPoly P a) = maxGaussIndex P ∧
      (2 ≤ maxGaussIndex P → ∃ j, 2 ≤ j ∧ 1 < ‖(shiftedPoly P a).coeff j‖)) ∧
    (y ∈ univarFStar (shiftedPoly P a) H sStar ↔ a + y ∈ univarFStar P H sStar) := by
  have hay : a + y ∈ padicIntSet p := by
    rw [mem_padicIntSet_iff]
    exact (Padic.nonarchimedean a y).trans (max_le (mem_padicIntSet_iff.mp ha)
      (mem_padicIntSet_iff.mp hy))
  obtain ⟨j₀, hj₀2, hj₀1⟩ := hgt
  have hg1 : 1 < padicGaussNorm P := hj₀1.trans_le (norm_coeff_le_padicGaussNorm P j₀)
  have hP0 : P ≠ 0 := padicGaussNorm_pos_iff.mp (zero_lt_one.trans hg1)
  have hle_j : ∀ j, ‖(shiftedPoly P a).coeff j‖ ≤ padicGaussNorm P := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [padicGaussNorm_nonneg]
    · rw [← norm_hasseDeriv_eval_zero, eval_hasseDeriv_shiftedPoly P a 0 (by omega), add_zero]
      simpa [PadicInt.coe_lift] using
        norm_eval_hasseDeriv_le_padicGaussNorm P j (Padic.lift a (mem_padicIntSet_iff.mp ha))
  have hgauss_le : padicGaussNorm (shiftedPoly P a) ≤ padicGaussNorm P :=
    padicGaussNorm_le_iff.mpr hle_j
  set n := maxGaussIndex P
  have hn1 : 1 ≤ n := by
    by_contra! hn0
    have hn0' : maxGaussIndex P = 0 := by omega
    have hmax := norm_coeff_maxGaussIndex P
    rw [hn0', h0, norm_zero] at hmax
    linarith
  have heq_n : ‖(shiftedPoly P a).coeff n‖ = padicGaussNorm P := by
    rw [← norm_hasseDeriv_eval_zero, eval_hasseDeriv_shiftedPoly P a 0 hn1, add_zero,
      norm_hasseDeriv_maxGaussIndex_self P ha]
  have hgauss_eq : padicGaussNorm (shiftedPoly P a) = padicGaussNorm P :=
    le_antisymm hgauss_le (heq_n ▸ norm_coeff_le_padicGaussNorm _ n)
  have hgt_n : ∀ j, n < j → ‖(shiftedPoly P a).coeff j‖ < padicGaussNorm (shiftedPoly P a) := by
    intro j hj
    rw [hgauss_eq, ← norm_hasseDeriv_eval_zero,
      eval_hasseDeriv_shiftedPoly P a 0 (by omega), add_zero]
    have hdeg : (P.hasseDeriv j).natDegree < P.natDegree + 1 :=
      Nat.lt_succ_of_le ((natDegree_hasseDeriv_le P j).trans (Nat.sub_le _ _))
    rw [eval_eq_sum_range' hdeg]
    refine norm_sum_padic_lt _ _ (zero_lt_one.trans hg1) fun i _ ↦ ?_
    rw [hasseDeriv_coeff, norm_mul, norm_mul, norm_pow]
    have h1 := mul_le_of_le_one_left (norm_nonneg (P.coeff (i + j)))
      (norm_natCast_le_one (p := p) ((i + j).choose j))
    have h2 := mul_le_of_le_one_right (norm_nonneg (P.coeff (i + j)))
      (pow_le_one₀ (norm_nonneg a) (mem_padicIntSet_iff.mp ha) (n := i))
    exact ((mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg a) i)).trans h2).trans_lt
      (norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hP0 (by omega))
  have hn_max : maxGaussIndex (shiftedPoly P a) = n := by
    classical
    refine le_antisymm ?_ ?_
    · by_contra! hgt_idx
      have h1 := norm_coeff_maxGaussIndex (shiftedPoly P a)
      linarith [hgt_n (maxGaussIndex (shiftedPoly P a)) hgt_idx]
    · have hn_deg : n ≤ (shiftedPoly P a).natDegree := by
        by_contra! hlt
        have hcz := coeff_eq_zero_of_natDegree_lt hlt
        rw [hcz, norm_zero] at heq_n
        linarith
      rw [maxGaussIndex_def]
      exact Finset.le_max' _ n (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn_deg), hgauss_eq ▸ heq_n⟩)
  have hderiv1 : ‖(shiftedPoly P a).derivative.eval y‖ = ‖P.derivative.eval (a + y)‖ := by
    rw [← hasseDeriv_one, eval_hasseDeriv_shiftedPoly P a y le_rfl, hasseDeriv_one]
  have h_ex_j : 2 ≤ n → ∃ j, 2 ≤ j ∧ 1 < ‖(shiftedPoly P a).coeff j‖ := fun hn2 ↦
    ⟨n, hn2, heq_n ▸ hg1⟩
  refine ⟨⟨hgauss_eq, hn_max, h_ex_j⟩, ?_⟩
  constructor
  · intro hyF
    have hyF_prop := mem_univarFStar_iff.mp hyF
    have hyD := mem_univarDiagSet_iff.mp hyF_prop.1
    refine mem_univarFStar_iff.mpr ⟨mem_univarDiagSet_iff.mpr ⟨hay, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [← univarJ_shiftedPoly P a y]; exact hyD.2.1
    · rw [← univarJ_shiftedPoly P a y]; exact hyD.2.2.1
    · rw [← hderiv1]; exact hyD.2.2.2.1
    · rw [← univarH_shiftedPoly P a y]; exact hyD.2.2.2.2
    · intro k hk3 hkn
      have hkn' : k ≤ maxGaussIndex (shiftedPoly P a) := hn_max.symm ▸ hkn
      simpa only [← eval_hasseDeriv_shiftedPoly P a y (by omega : 1 ≤ k),
        ← eval_hasseDeriv_shiftedPoly P a y (by omega : 1 ≤ 2)] using
        hyF_prop.2.1 k hk3 hkn'
    · simpa only [← eval_hasseDeriv_shiftedPoly P a y (by omega : 1 ≤ 2), hderiv1] using
        hyF_prop.2.2.1
    · intro k hk2 hkn
      have hkn' : k ≤ maxGaussIndex (shiftedPoly P a) := hn_max.symm ▸ hkn
      simpa only [← eval_hasseDeriv_shiftedPoly P a y (by omega : 1 ≤ k),
        ← eval_hasseDeriv_shiftedPoly P a y (by omega : 1 ≤ k - 1)] using
        hyF_prop.2.2.2 k hk2 hkn'
  · intro hayF
    have hayF_prop := mem_univarFStar_iff.mp hayF
    have hayD := mem_univarDiagSet_iff.mp hayF_prop.1
    refine mem_univarFStar_iff.mpr ⟨mem_univarDiagSet_iff.mpr ⟨hy, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [univarJ_shiftedPoly P a y]; exact hayD.2.1
    · rw [univarJ_shiftedPoly P a y]; exact hayD.2.2.1
    · rw [hderiv1]; exact hayD.2.2.2.1
    · rw [univarH_shiftedPoly P a y]; exact hayD.2.2.2.2
    · intro k hk3 hkn
      rw [hn_max] at hkn
      simpa only [eval_hasseDeriv_shiftedPoly P a y (by omega : 1 ≤ k),
        eval_hasseDeriv_shiftedPoly P a y (by omega : 1 ≤ 2)] using
        hayF_prop.2.1 k hk3 hkn
    · simpa only [eval_hasseDeriv_shiftedPoly P a y (by omega : 1 ≤ 2), ← hderiv1] using
        hayF_prop.2.2.1
    · intro k hk2 hkn
      rw [hn_max] at hkn
      simpa only [eval_hasseDeriv_shiftedPoly P a y (by omega : 1 ≤ k),
        eval_hasseDeriv_shiftedPoly P a y (by omega : 1 ≤ k - 1)] using
        hayF_prop.2.2.2 k hk2 hkn

end Translation

section ClaimOne

variable {p : ℕ} [Fact p.Prime]

/-- Truncating the `k`-th Hasse derivative of `Q` at `p^{sStar - 1} w` to terms `k ≤ j ≤ n`
(`n = maxGaussIndex Q`) incurs an error strictly smaller than the Gauss norm of the truncated
polynomial in `w`. -/
theorem norm_hasseDeriv_eval_p_mul_sub_lt_gauss {Q : ℚ_[p][X]} {d sStar k : ℕ}
    (hdeg : Q.natDegree ≤ d) (hdp : d < p) (hkn : k ≤ maxGaussIndex Q)
    (w : ℕ) (hw1 : ‖(w : ℚ_[p])‖ ≤ 1) (hgt1 : 1 < padicGaussNorm Q) :
    let n := maxGaussIndex Q
    let z : ℚ_[p] := ((p ^ (sStar - 1) * w : ℕ) : ℚ_[p])
    let Rk : ℚ_[p][X] := ∑ j ∈ Finset.Icc k n,
      C (((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j *
        ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k)) * X ^ (j - k)
    ‖(Q.hasseDeriv k).eval z - Rk.eval (w : ℚ_[p])‖ < padicGaussNorm Rk := by
  intro n z Rk
  have hn_deg : n ≤ Q.natDegree := maxGaussIndex_le_natDegree Q
  have hn_lt_p : n < p := hn_deg.trans_lt (hdeg.trans_lt hdp)
  have hRk_top : (p : ℝ) ^ (-(((sStar - 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))) *
      padicGaussNorm Q ≤ padicGaussNorm Rk := by
    have hc_mem : ‖Rk.coeff (n - k)‖ =
        (p : ℝ) ^ (-(((sStar - 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))) * padicGaussNorm Q := by
      dsimp [Rk]
      rw [coeff_finset_sum_poly, Finset.sum_eq_single n (fun j hj hjn ↦ by
        rw [coeff_C_mul_X_pow]; split_ifs with h
        · exfalso; have := Finset.mem_Icc.mp hj; omega
        · rfl)
        (fun hmem ↦ False.elim (hmem (Finset.mem_Icc.mpr ⟨hkn, le_rfl⟩)))]
      rw [coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, norm_mul, norm_mul,
        norm_choose_eq_one hkn hn_lt_p, one_mul, norm_coeff_maxGaussIndex, norm_p_pow_pow, mul_comm]
    exact hc_mem ▸ norm_coeff_le_padicGaussNorm Rk (n - k)
  have hMk_pos : 0 < padicGaussNorm Rk :=
    (mul_pos (zpow_pos (p_pos (p := p)) _) (zero_lt_one.trans hgt1)).trans_le hRk_top
  have hz_eq : z = (p : ℚ_[p]) ^ (sStar - 1) * (w : ℚ_[p]) := by
    dsimp [z]; push_cast; ring
  have hQ0 : Q ≠ 0 := padicGaussNorm_pos_iff.mp (zero_lt_one.trans hgt1)
  have hdeg_k : (Q.hasseDeriv k).natDegree < Q.natDegree + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le Q k).trans (Nat.sub_le _ _))
  have hsum_eval : (Q.hasseDeriv k).eval z =
      ∑ j ∈ Finset.Icc k Q.natDegree,
        (((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j *
          ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k)) * (w : ℚ_[p]) ^ (j - k) := by
    rw [eval_eq_sum_range' hdeg_k]
    have hbij : ∑ i ∈ Finset.range (Q.natDegree + 1 - k),
          (Q.hasseDeriv k).coeff i * z ^ i =
        ∑ j ∈ Finset.Icc k Q.natDegree,
          (((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j *
            ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k)) * (w : ℚ_[p]) ^ (j - k) := by
      refine Finset.sum_bij (fun i _ ↦ i + k) (fun i hi ↦ ?_) (fun a _ b _ h ↦ by omega)
        (fun j hj ↦ ⟨j - k, Finset.mem_range.mpr (by
          have := Finset.mem_Icc.mp hj; omega), by
          have := Finset.mem_Icc.mp hj; omega⟩) fun i _ ↦ ?_
      · rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [hasseDeriv_coeff, hz_eq, mul_pow, Nat.add_sub_cancel]; ring
    have hsub_range : ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.hasseDeriv k).coeff i * z ^ i =
        ∑ i ∈ Finset.range (Q.natDegree + 1 - k), (Q.hasseDeriv k).coeff i * z ^ i := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.sub_le _ _)) ?_ (fun _ _ ↦ rfl)
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
      rw [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_mul]
    rw [hsub_range, hbij]
  have hRk_eval : Rk.eval (w : ℚ_[p]) =
      ∑ j ∈ Finset.Icc k n,
        (((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j *
          ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k)) * (w : ℚ_[p]) ^ (j - k) := by
    dsimp [Rk]
    rw [eval_finset_sum_poly]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hsplit : Finset.Icc k Q.natDegree = Finset.Icc k n ∪ Finset.Icc (n + 1) Q.natDegree := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc k n) (Finset.Icc (n + 1) Q.natDegree) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have := (Finset.mem_Icc.mp hj1).2; have := (Finset.mem_Icc.mp hj2).1; omega
  rw [hsum_eval, hRk_eval, hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  refine norm_sum_padic_lt _ _ hMk_pos fun j hj ↦ ?_
  have hj_gt : n < j := (Finset.mem_Icc.mp hj).1
  rw [norm_mul, norm_mul, norm_mul, norm_p_pow_pow, norm_pow]
  have h1 := mul_le_of_le_one_left (norm_nonneg (Q.coeff j))
    (norm_natCast_le_one (p := p) (j.choose k))
  have h_pow_w : ‖(w : ℚ_[p])‖ ^ (j - k) ≤ 1 := pow_le_one₀ (norm_nonneg _) hw1
  have hj_lt : ‖Q.coeff j‖ < padicGaussNorm Q :=
    norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hQ0 hj_gt
  have hp_pow : (p : ℝ) ^ (-(((sStar - 1 : ℕ) : ℤ) * ((j - k : ℕ) : ℤ))) ≤
      (p : ℝ) ^ (-(((sStar - 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))) := by
    refine zpow_le_zpow_right₀ (one_lt_p (p := p)).le ?_
    have h1_nn : (0 : ℤ) ≤ ((sStar - 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    have hnk : ((n - k : ℕ) : ℤ) ≤ ((j - k : ℕ) : ℤ) := by
      exact_mod_cast (by omega : n - k ≤ j - k)
    nlinarith
  have hterm_lt : ‖((j.choose k : ℕ) : ℚ_[p])‖ * ‖Q.coeff j‖ *
      (p : ℝ) ^ (-(((sStar - 1 : ℕ) : ℤ) * ((j - k : ℕ) : ℤ))) <
      (p : ℝ) ^ (-(((sStar - 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))) * padicGaussNorm Q := by
    refine ((mul_le_mul_of_nonneg_right h1 (zpow_pos (p_pos (p := p)) _).le).trans_lt
      (mul_lt_mul_of_pos_right hj_lt (zpow_pos (p_pos (p := p)) _))).trans_le ?_
    rw [mul_comm (padicGaussNorm Q)]
    exact mul_le_mul_of_nonneg_right hp_pow (padicGaussNorm_nonneg Q)
  exact ((mul_le_of_le_one_right (by positivity) h_pow_w).trans_lt hterm_lt).trans_le hRk_top

/-- Section 14 Claim 1 (`main.tex` L2078–2130): for any shifted polynomial `Q` (`Q(0) = 0`)
whose `univarFStar Q H sStar` contains a point `p^{sStar-1} w₀`, every coefficient satisfies
`‖Q.coeff j‖ ≤ p^{j sStar - (j - 1)}` with equality for some `2 ≤ j ≤ maxGaussIndex Q`. -/
theorem section14_claim1 {sStar : ℕ} {Q : ℚ_[p][X]} {H : ℝ}
    (hs1 : 1 ≤ sStar) (h0 : Q.coeff 0 = 0) (hgt : ∃ j, 2 ≤ j ∧ 1 < ‖Q.coeff j‖)
    {w₀ : ℕ}
    (hz₀ : (((p ^ (sStar - 1) * w₀ : ℕ) : ℚ_[p]) ∈ univarFStar Q H sStar)) :
    (∀ j, 1 ≤ j → j ≤ Q.natDegree →
      ‖Q.coeff j‖ ≤ (p : ℝ) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1))) ∧
      ∃ j ∈ Finset.Icc 2 (maxGaussIndex Q),
        ‖Q.coeff j‖ = (p : ℝ) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) := by
  set n := maxGaussIndex Q
  set z₀ : ℚ_[p] := ((p ^ (sStar - 1) * w₀ : ℕ) : ℚ_[p])
  have hn2 := two_le_maxGaussIndex_of_nonempty_univarDiagSet h0 hgt
    ⟨z₀, (mem_univarFStar_iff.mp hz₀).1⟩
  have hg1 : 1 < padicGaussNorm Q := by
    obtain ⟨j, -, hj1⟩ := hgt; exact hj1.trans_le (norm_coeff_le_padicGaussNorm Q j)
  have hQ0 : Q ≠ 0 := padicGaussNorm_pos_iff.mp (zero_lt_one.trans hg1)
  have hz_int : z₀ ∈ padicIntSet p := (mem_univarDiagSet_iff.mp (mem_univarFStar_iff.mp hz₀).1).1
  have hz_eq : z₀ = (p : ℚ_[p]) ^ (sStar - 1) * (w₀ : ℚ_[p]) := by
    dsimp [z₀]; push_cast; ring
  have hbound_top : ∀ k, 1 ≤ k → k ≤ n →
      ‖Q.coeff k‖ ≤ (p : ℝ) ^ ((k : ℤ) * (sStar : ℤ) - ((k : ℤ) - 1)) := by
    intro k hk1 hkn
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkn
    induction m using Nat.strong_induction_on generalizing k with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · have hkn_eq : k = n := by omega
        subst hkn_eq
        rw [norm_coeff_maxGaussIndex, ← norm_hasseDeriv_maxGaussIndex_self Q hz_int]
        exact univarFStar_hasseDeriv_le hs1 h0 hgt hz₀ (by omega)
      · have hk_lt : k < n := by omega
        have h_above : ∀ j, k < j → j ≤ n →
            ‖Q.coeff j‖ ≤ (p : ℝ) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) :=
          fun j hkj hjn ↦ ih (n - j) (by omega) j (by omega) hjn (by omega)
        by_contra hgt_k
        push Not at hgt_k
        have hdeg_k : (Q.hasseDeriv k).natDegree < Q.natDegree + 1 :=
          Nat.lt_succ_of_le ((natDegree_hasseDeriv_le Q k).trans (Nat.sub_le _ _))
        have hsum_k : (Q.hasseDeriv k).eval z₀ =
            Q.coeff k + ∑ j ∈ Finset.Icc (k + 1) Q.natDegree,
              (((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j *
                ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k)) * (w₀ : ℚ_[p]) ^ (j - k) := by
          have hkdeg : k ≤ Q.natDegree := hkn.trans (maxGaussIndex_le_natDegree Q)
          have hbij : ∑ i ∈ Finset.range (Q.natDegree + 1 - k),
                (Q.hasseDeriv k).coeff i * z₀ ^ i =
              Q.coeff k + ∑ j ∈ Finset.Icc (k + 1) Q.natDegree,
                (((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j *
                  ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k)) * (w₀ : ℚ_[p]) ^ (j - k) := by
            rw [show Q.natDegree + 1 - k = (Q.natDegree - k) + 1 by omega, Finset.sum_range_succ']
            simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
              mul_one]
            rw [add_comm]
            congr 1
            refine Finset.sum_bij (fun i _ ↦ i + (k + 1)) (fun i hi ↦ ?_)
              (fun a _ b _ h ↦ by omega)
              (fun j hj ↦ ⟨j - (k + 1), Finset.mem_range.mpr (by
                have := Finset.mem_Icc.mp hj; omega), by
                have := Finset.mem_Icc.mp hj; omega⟩) fun i _ ↦ ?_
            · rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · rw [hz_eq, mul_pow, show i + (k + 1) - k = i + 1 by omega,
                show i + 1 + k = i + (k + 1) by omega]
              ring
          rw [eval_eq_sum_range' hdeg_k]
          have hsub_range :
              ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.hasseDeriv k).coeff i * z₀ ^ i =
              ∑ i ∈ Finset.range (Q.natDegree + 1 - k), (Q.hasseDeriv k).coeff i * z₀ ^ i := by
            symm
            refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.sub_le _ _)) ?_
              (fun _ _ ↦ rfl)
            intro i hi
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
            rw [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_mul]
          rw [hsub_range, hbij]
        have hrem_lt : ‖∑ j ∈ Finset.Icc (k + 1) Q.natDegree,
            (((j.choose k : ℕ) : ℚ_[p]) * Q.coeff j *
              ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - k)) * (w₀ : ℚ_[p]) ^ (j - k)‖ < ‖Q.coeff k‖ := by
          refine norm_sum_padic_lt _ _ ((zpow_pos (p_pos (p := p)) _).trans hgt_k) fun j hj ↦ ?_
          have hj1 : k + 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [norm_mul, norm_mul, norm_mul, norm_p_pow_pow, norm_pow]
          have h1 := mul_le_of_le_one_left (norm_nonneg (Q.coeff j))
            (norm_natCast_le_one (p := p) (j.choose k))
          have h2 := pow_le_one₀ (norm_nonneg (w₀ : ℚ_[p])) (norm_natCast_le_one (p := p) w₀)
            (n := j - k)
          have hpow_eq : (p : ℝ) ^ (-(((sStar - 1 : ℕ) : ℤ) * ((j - k : ℕ) : ℤ))) =
              (p : ℝ) ^ (-((sStar : ℤ) - 1) * ((j : ℤ) - (k : ℤ))) := by
            congr 1
            have hc1 : ((sStar - 1 : ℕ) : ℤ) = (sStar : ℤ) - 1 := by omega
            have hc2 : ((j - k : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) := by omega
            rw [hc1, hc2]; ring
          have hj_coeff : ‖Q.coeff j‖ ≤ (p : ℝ) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) := by
            by_cases hjn : j ≤ n
            · exact h_above j (by omega) hjn
            · have hj_lt :=
                (norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hQ0 (j := j) (by omega)).le
              rw [← norm_coeff_maxGaussIndex] at hj_lt
              refine hj_lt.trans ((h_above n hk_lt le_rfl).trans
                (zpow_le_zpow_right₀ (one_lt_p (p := p)).le ?_))
              have hjn_pos : 0 ≤ (j : ℤ) - (n : ℤ) := by omega
              have hs_nonneg : 0 ≤ (sStar : ℤ) - 1 := by omega
              nlinarith
          have hterm_le : ‖((j.choose k : ℕ) : ℚ_[p])‖ * ‖Q.coeff j‖ *
              (p : ℝ) ^ (-(((sStar - 1 : ℕ) : ℤ) * ((j - k : ℕ) : ℤ))) ≤
              (p : ℝ) ^ ((k : ℤ) * (sStar : ℤ) - ((k : ℤ) - 1)) := by
            rw [hpow_eq]
            refine ((mul_le_mul_of_nonneg_right h1 (zpow_pos (p_pos (p := p)) _).le).trans
              (mul_le_mul_of_nonneg_right hj_coeff (zpow_pos (p_pos (p := p)) _).le)).trans ?_
            rw [← zpow_add₀ (p_pos (p := p)).ne']
            exact zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by linarith)
          exact (mul_le_of_le_one_right (by positivity) h2).trans_lt (hterm_le.trans_lt hgt_k)
        have heq_norm : ‖(Q.hasseDeriv k).eval z₀‖ = ‖Q.coeff k‖ := by
          rw [hsum_k, Padic.add_eq_max_of_ne hrem_lt.ne', max_eq_left hrem_lt.le]
        have h_le_z := univarFStar_hasseDeriv_le hs1 h0 hgt hz₀ hk1
        linarith
  have hall_deg : ∀ j, 1 ≤ j → j ≤ Q.natDegree →
      ‖Q.coeff j‖ ≤ (p : ℝ) ^ ((j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1)) := by
    intro j hj1 _
    by_cases hjn : j ≤ n
    · exact hbound_top j hj1 hjn
    · have hj_lt :=
        (norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hQ0 (j := j) (by omega)).le
      rw [← norm_coeff_maxGaussIndex] at hj_lt
      refine hj_lt.trans ((hbound_top n (by omega) le_rfl).trans
        (zpow_le_zpow_right₀ (one_lt_p (p := p)).le ?_))
      have hjn_pos : 0 ≤ (j : ℤ) - (n : ℤ) := by omega
      have hs_nonneg : 0 ≤ (sStar : ℤ) - 1 := by omega
      nlinarith
  refine ⟨hall_deg, ?_⟩
  by_contra hno
  push Not at hno
  have hlt_all : ∀ j ∈ Finset.Icc 2 n,
      ‖Q.coeff j‖ ≤ (p : ℝ) ^ ((j : ℤ) * (sStar : ℤ) - (j : ℤ)) := fun j hj ↦ by
    have hlt := lt_of_le_of_ne
      (hbound_top j (by have := (Finset.mem_Icc.mp hj).1; omega) (Finset.mem_Icc.mp hj).2)
      (hno j hj)
    exact padic_norm_le_zpow_of_lt_succ (by
      simpa [show (j : ℤ) * (sStar : ℤ) - (j : ℤ) + 1 =
        (j : ℤ) * (sStar : ℤ) - ((j : ℤ) - 1) by ring] using hlt)
  obtain ⟨_, hd2, _, _⟩ := univarFStar_deriv_one_two h0 hgt hz₀
  have hdeg2 : (Q.hasseDeriv 2).natDegree < Q.natDegree + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le Q 2).trans (Nat.sub_le _ _))
  have hlt_eval : ‖(Q.hasseDeriv 2).eval z₀‖ < (p : ℝ) ^ (2 * (sStar : ℤ) - 1) := by
    have hbij : (Q.hasseDeriv 2).eval z₀ =
        ∑ j ∈ Finset.Icc 2 Q.natDegree,
          (((j.choose 2 : ℕ) : ℚ_[p]) * Q.coeff j *
            ((p : ℚ_[p]) ^ (sStar - 1)) ^ (j - 2)) * (w₀ : ℚ_[p]) ^ (j - 2) := by
      rw [eval_eq_sum_range' hdeg2]
      have hn_deg : 2 ≤ Q.natDegree := hn2.trans (maxGaussIndex_le_natDegree Q)
      have hsub_range : ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.hasseDeriv 2).coeff i * z₀ ^ i =
          ∑ i ∈ Finset.range (Q.natDegree + 1 - 2), (Q.hasseDeriv 2).coeff i * z₀ ^ i := by
        symm
        refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.sub_le _ _)) ?_
          (fun _ _ ↦ rfl)
        intro i hi
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
        rw [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_mul]
      rw [hsub_range]
      refine Finset.sum_bij (fun i _ ↦ i + 2) (fun i hi ↦ ?_) (fun a _ b _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 2, Finset.mem_range.mpr (by
          have := Finset.mem_Icc.mp hj; omega), by
          have := Finset.mem_Icc.mp hj; omega⟩) fun i _ ↦ ?_
      · rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [hasseDeriv_coeff, hz_eq, mul_pow, Nat.add_sub_cancel]; ring
    rw [hbij]
    refine norm_sum_padic_lt _ _ (zpow_pos (p_pos (p := p)) _) fun j hj ↦ ?_
    have hj2 := (Finset.mem_Icc.mp hj).1
    rw [norm_mul, norm_mul, norm_mul, norm_p_pow_pow, norm_pow]
    have h1 := mul_le_of_le_one_left (norm_nonneg (Q.coeff j))
      (norm_natCast_le_one (p := p) (j.choose 2))
    have h2 := pow_le_one₀ (norm_nonneg (w₀ : ℚ_[p])) (norm_natCast_le_one (p := p) w₀)
      (n := j - 2)
    have hpow_eq : (p : ℝ) ^ (-(((sStar - 1 : ℕ) : ℤ) * ((j - 2 : ℕ) : ℤ))) =
        (p : ℝ) ^ (-((sStar : ℤ) - 1) * ((j : ℤ) - 2)) := by
      congr 1
      have hc1 : ((sStar - 1 : ℕ) : ℤ) = (sStar : ℤ) - 1 := by omega
      have hc2 : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
      rw [hc1, hc2]; ring
    have hj_lt : ‖Q.coeff j‖ ≤ (p : ℝ) ^ ((j : ℤ) * (sStar : ℤ) - (j : ℤ)) := by
      by_cases hjn : j ≤ n
      · exact hlt_all j (Finset.mem_Icc.mpr ⟨hj2, hjn⟩)
      · have hj_l :=
          (norm_coeff_lt_padicGaussNorm_of_gt_maxGaussIndex hQ0 (j := j) (by omega)).le
        rw [← norm_coeff_maxGaussIndex] at hj_l
        refine hj_l.trans ((hlt_all n (Finset.mem_Icc.mpr ⟨hn2, le_rfl⟩)).trans
          (zpow_le_zpow_right₀ (one_lt_p (p := p)).le ?_))
        have hjn_pos : 0 ≤ (j : ℤ) - (n : ℤ) := by omega
        have hs_nonneg : 0 ≤ (sStar : ℤ) - 1 := by omega
        nlinarith
    have hlt_pow : (p : ℝ) ^ ((j : ℤ) * (sStar : ℤ) - (j : ℤ)) *
        (p : ℝ) ^ (-((sStar : ℤ) - 1) * ((j : ℤ) - 2)) < (p : ℝ) ^ (2 * (sStar : ℤ) - 1) := by
      rw [← zpow_add₀ (p_pos (p := p)).ne']
      exact zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by linarith)
    rw [hpow_eq]
    exact (mul_le_of_le_one_right (by positivity) h2).trans_lt
      (((mul_le_mul_of_nonneg_right h1 (zpow_pos (p_pos (p := p)) _).le).trans
        (mul_le_mul_of_nonneg_right hj_lt (zpow_pos (p_pos (p := p)) _).le)).trans_lt hlt_pow)
  linarith

end ClaimOne

end Papers.arxiv_2012_08211

end
