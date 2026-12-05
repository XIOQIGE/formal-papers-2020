module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Guo Liu, "Kronecker theta function and
   a decomposition theorem for theta functions I", arXiv:2012.01670,
   https://arxiv.org/abs/2012.01670v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2012_01670.LogDerivTheta
public import Papers.arxiv_2012_01670.QuotientDecomposition

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.LegendreSymbol
import Papers.arxiv_2012_01670.SpecialThetaEta

/-!
# Ramanujan and Shen Eisenstein / Lambert Series Identities

This module formalizes in Lean under standard Lean axioms Section 6.2 of Zhi-Guo Liu,
*Kronecker theta function and a decomposition theorem for theta functions I* (`arXiv:2012.01670v1`).
-/

public section

namespace Papers.arxiv_2012_01670

open scoped Topology

/-! ### 1. Legendre--Jacobi Bridge and Fifth-Root Trigonometric Identities -/

/-- For prime modulus `5`, the Legendre symbol `(a / 5)` coincides with the Jacobi symbol
`jacobiSym a 5`. -/
theorem legendreSym_five_eq_jacobiSym (a : ℤ) :
    @legendreSym 5 ⟨by decide⟩ a = jacobiSym a 5 :=
  @jacobiSym.legendreSym.to_jacobiSym 5 ⟨by decide⟩ a

private lemma cos_pi_div_five_complex :
    Complex.cos (Real.pi / 5) = (1 + (Real.sqrt 5 : ℂ)) / 4 := by
  rw [← Complex.ofReal_ofNat 5, ← Complex.ofReal_div, ← Complex.ofReal_cos, Real.cos_pi_div_five]
  push_cast; ring

private lemma cos_two_pi_div_five_complex :
    Complex.cos (2 * Real.pi / 5) = ((Real.sqrt 5 : ℂ) - 1) / 4 := by
  have h25 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show (2 * Real.pi / 5 : ℝ) = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 8 : ℝ) * hs
  rw [show (2 * (Real.pi : ℂ) / 5 : ℂ) = ((2 * Real.pi / 5 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, h25]
  push_cast; ring

private lemma sin_sq_pi_div_five_complex :
    Complex.sin (Real.pi / 5) ^ 2 = (5 - (Real.sqrt 5 : ℂ)) / 8 := by
  have h := Complex.sin_sq_add_cos_sq (Real.pi / 5)
  rw [cos_pi_div_five_complex] at h
  have hs : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  linear_combination h - (1 / 16 : ℂ) * hs

private lemma sin_sq_two_pi_div_five_complex :
    Complex.sin (2 * Real.pi / 5) ^ 2 = (5 + (Real.sqrt 5 : ℂ)) / 8 := by
  have h := Complex.sin_sq_add_cos_sq (2 * Real.pi / 5)
  rw [cos_two_pi_div_five_complex] at h
  have hs : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  linear_combination h - (1 / 16 : ℂ) * hs

private lemma sin_sub_mul_sin_add (z a : ℂ) :
    Complex.sin (z - a) * Complex.sin (z + a) = Complex.sin z ^ 2 - Complex.sin a ^ 2 := by
  rw [Complex.sin_sub, Complex.sin_add]
  have hz := Complex.sin_sq_add_cos_sq z
  have ha := Complex.sin_sq_add_cos_sq a
  linear_combination -(Complex.sin a ^ 2) * hz + (Complex.sin z ^ 2) * ha

private lemma cot_sub_add_cot_add {z a : ℂ} (h1 : Complex.sin (z - a) ≠ 0)
    (h2 : Complex.sin (z + a) ≠ 0) :
    Complex.cos (z - a) / Complex.sin (z - a) + Complex.cos (z + a) / Complex.sin (z + a) =
      Complex.sin (2 * z) / (Complex.sin z ^ 2 - Complex.sin a ^ 2) := by
  rw [div_add_div _ _ h1 h2, sin_sub_mul_sin_add]
  congr 1
  have hadd := Complex.sin_add (z + a) (z - a)
  rw [show (z + a) + (z - a) = 2 * z by ring] at hadd
  linear_combination -hadd

private lemma sin_five_mul_eq (z : ℂ) :
    Complex.sin (5 * z) =
      16 * Complex.sin z * (Complex.sin z ^ 2 - Complex.sin (Real.pi / 5) ^ 2) *
        (Complex.sin z ^ 2 - Complex.sin (2 * Real.pi / 5) ^ 2) := by
  have hs : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hc := Complex.sin_sq_add_cos_sq z
  have hcos2 : Complex.cos z ^ 2 = 1 - Complex.sin z ^ 2 := by linear_combination hc
  have hsin2 : Complex.sin (2 * z) = 2 * Complex.sin z * Complex.cos z := Complex.sin_two_mul z
  have hcos2z : Complex.cos (2 * z) = 1 - 2 * Complex.sin z ^ 2 := by
    rw [Complex.cos_two_mul, hcos2]; ring
  have hsin3 : Complex.sin (3 * z) = 3 * Complex.sin z - 4 * Complex.sin z ^ 3 := by
    rw [show 3 * z = 2 * z + z by ring, Complex.sin_add, hsin2, hcos2z,
      mul_assoc (2 * Complex.sin z), ← sq (Complex.cos z), hcos2]
    ring
  have hcos3 : Complex.cos (3 * z) = Complex.cos z * (1 - 4 * Complex.sin z ^ 2) := by
    rw [show 3 * z = 2 * z + z by ring, Complex.cos_add, hsin2, hcos2z]
    ring
  have hsin5 : Complex.sin (5 * z) =
      16 * Complex.sin z ^ 5 - 20 * Complex.sin z ^ 3 + 5 * Complex.sin z := by
    rw [show 5 * z = 3 * z + 2 * z by ring, Complex.sin_add, hsin3, hcos3, hsin2, hcos2z]
    linear_combination (2 * Complex.sin z - 8 * Complex.sin z ^ 3) * hcos2
  rw [hsin5, sin_sq_pi_div_five_complex, sin_sq_two_pi_div_five_complex]
  linear_combination (1 / 4 : ℂ) * Complex.sin z * hs

private lemma sin_shifts_pi_div_five_ne_zero {z : ℂ} (h : Complex.sin (5 * z) ≠ 0) :
    Complex.sin (z - Real.pi / 5) ≠ 0 ∧ Complex.sin (z + Real.pi / 5) ≠ 0 ∧
      Complex.sin (z - 2 * Real.pi / 5) ≠ 0 ∧ Complex.sin (z + 2 * Real.pi / 5) ≠ 0 := by
  have hfac := sin_five_mul_eq z
  rw [hfac] at h
  have h12 := left_ne_zero_of_mul h
  have h34 := right_ne_zero_of_mul h
  have h1 := right_ne_zero_of_mul h12
  rw [← sin_sub_mul_sin_add] at h1 h34
  exact ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1,
    left_ne_zero_of_mul h34, right_ne_zero_of_mul h34⟩

private lemma cot_fifth_root_identity {z : ℂ} (hsin5 : Complex.sin (5 * z) ≠ 0) :
    -(Complex.cos (z - Real.pi / 5) / Complex.sin (z - Real.pi / 5)) -
        Complex.cos (z + Real.pi / 5) / Complex.sin (z + Real.pi / 5) +
        Complex.cos (z - 2 * Real.pi / 5) / Complex.sin (z - 2 * Real.pi / 5) +
        Complex.cos (z + 2 * Real.pi / 5) / Complex.sin (z + 2 * Real.pi / 5) =
      4 * (Real.sqrt 5 : ℂ) * Complex.sin z * Complex.sin (2 * z) / Complex.sin (5 * z) := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sin_shifts_pi_div_five_ne_zero hsin5
  have hc1 := cot_sub_add_cot_add hs1 hs2
  have hc2 := cot_sub_add_cot_add hs3 hs4
  have hd1 : Complex.sin z ^ 2 - Complex.sin (Real.pi / 5) ^ 2 ≠ 0 := by
    rw [← sin_sub_mul_sin_add]; exact mul_ne_zero hs1 hs2
  have hd2 : Complex.sin z ^ 2 - Complex.sin (2 * Real.pi / 5) ^ 2 ≠ 0 := by
    rw [← sin_sub_mul_sin_add]; exact mul_ne_zero hs3 hs4
  have hdiff_sq : Complex.sin (2 * Real.pi / 5) ^ 2 - Complex.sin (Real.pi / 5) ^ 2 =
      (Real.sqrt 5 : ℂ) / 4 := by
    rw [sin_sq_two_pi_div_five_complex, sin_sq_pi_div_five_complex]; ring
  have hlhs : -(Complex.cos (z - Real.pi / 5) / Complex.sin (z - Real.pi / 5)) -
        Complex.cos (z + Real.pi / 5) / Complex.sin (z + Real.pi / 5) +
        Complex.cos (z - 2 * Real.pi / 5) / Complex.sin (z - 2 * Real.pi / 5) +
        Complex.cos (z + 2 * Real.pi / 5) / Complex.sin (z + 2 * Real.pi / 5) =
      (Complex.cos (z - 2 * Real.pi / 5) / Complex.sin (z - 2 * Real.pi / 5) +
          Complex.cos (z + 2 * Real.pi / 5) / Complex.sin (z + 2 * Real.pi / 5)) -
        (Complex.cos (z - Real.pi / 5) / Complex.sin (z - Real.pi / 5) +
          Complex.cos (z + Real.pi / 5) / Complex.sin (z + Real.pi / 5)) := by ring
  rw [hlhs, hc2, hc1, div_sub_div _ _ hd2 hd1, eq_div_iff hsin5,
    div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hd2 hd1), sin_five_mul_eq z]
  linear_combination (16 * Complex.sin z * Complex.sin (2 * z) *
    (Complex.sin z ^ 2 - Complex.sin (Real.pi / 5) ^ 2) *
    (Complex.sin z ^ 2 - Complex.sin (2 * Real.pi / 5) ^ 2)) * hdiff_sq

private lemma complex_cos_add_nat_mul_two_pi (w : ℂ) (k : ℕ) :
    Complex.cos (w + (k : ℂ) * (2 * Real.pi)) = Complex.cos w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Complex.cos_add_two_pi, ih]

private lemma cos_fifth_root_jacobiSym (m : ℕ) :
    -Complex.cos (2 * (m : ℂ) * Real.pi / 5) + Complex.cos (4 * (m : ℂ) * Real.pi / 5) =
      -((Real.sqrt 5 : ℂ) / 2) * (jacobiSym (m : ℤ) 5 : ℂ) := by
  set q := m / 5
  set r := m % 5
  have hm : m = 5 * q + r := (Nat.div_add_mod m 5).symm
  have hr : r < 5 := Nat.mod_lt m (by decide)
  have hmC : (m : ℂ) = 5 * (q : ℂ) + (r : ℂ) := by exact_mod_cast hm
  have hc1 : Complex.cos (2 * (m : ℂ) * Real.pi / 5) =
      Complex.cos (2 * (r : ℂ) * Real.pi / 5) := by
    rw [hmC, show 2 * (5 * (q : ℂ) + (r : ℂ)) * Real.pi / 5 =
      2 * (r : ℂ) * Real.pi / 5 + (q : ℂ) * (2 * Real.pi) by ring,
      complex_cos_add_nat_mul_two_pi]
  have hc2 : Complex.cos (4 * (m : ℂ) * Real.pi / 5) =
      Complex.cos (4 * (r : ℂ) * Real.pi / 5) := by
    rw [hmC, show 4 * (5 * (q : ℂ) + (r : ℂ)) * Real.pi / 5 =
      4 * (r : ℂ) * Real.pi / 5 + ((2 * q : ℕ) : ℂ) * (2 * Real.pi) by push_cast; ring,
      complex_cos_add_nat_mul_two_pi]
  have hj : jacobiSym (m : ℤ) 5 = jacobiSym (r : ℤ) 5 := by
    rw [jacobiSym.mod_left (m : ℤ) 5]
    exact congrArg (fun x : ℤ ↦ jacobiSym x 5) (by exact_mod_cast (rfl : m % 5 = r))
  rw [hc1, hc2, hj]
  interval_cases r
  · norm_num [Complex.cos_zero]
  · have h4 : Complex.cos (4 * ((1 : ℕ) : ℂ) * Real.pi / 5) = -Complex.cos (Real.pi / 5) := by
      rw [show 4 * ((1 : ℕ) : ℂ) * Real.pi / 5 = Real.pi - Real.pi / 5 by push_cast; ring,
        Complex.cos_pi_sub]
    rw [show 2 * ((1 : ℕ) : ℂ) * Real.pi / 5 = 2 * Real.pi / 5 by push_cast; ring, h4,
      cos_two_pi_div_five_complex, cos_pi_div_five_complex]
    have hj1 : jacobiSym 1 5 = 1 := by norm_num
    simp only [Nat.cast_one, hj1, Int.cast_one]; ring
  · have h2 : Complex.cos (2 * ((2 : ℕ) : ℂ) * Real.pi / 5) = -Complex.cos (Real.pi / 5) := by
      rw [show 2 * ((2 : ℕ) : ℂ) * Real.pi / 5 = Real.pi - Real.pi / 5 by push_cast; ring,
        Complex.cos_pi_sub]
    have h4 : Complex.cos (4 * ((2 : ℕ) : ℂ) * Real.pi / 5) = Complex.cos (2 * Real.pi / 5) := by
      rw [show 4 * ((2 : ℕ) : ℂ) * Real.pi / 5 = -(2 * Real.pi / 5) + 2 * Real.pi by
        push_cast; ring, Complex.cos_add_two_pi, Complex.cos_neg]
    rw [h2, h4, cos_pi_div_five_complex, cos_two_pi_div_five_complex]
    have hj2 : jacobiSym 2 5 = -1 := by norm_num
    simp only [Nat.cast_ofNat, hj2, Int.cast_neg, Int.cast_one]; ring
  · have h2 : Complex.cos (2 * ((3 : ℕ) : ℂ) * Real.pi / 5) = -Complex.cos (Real.pi / 5) := by
      rw [show 2 * ((3 : ℕ) : ℂ) * Real.pi / 5 = -(Real.pi - Real.pi / 5) + 2 * Real.pi by
        push_cast; ring, Complex.cos_add_two_pi, Complex.cos_neg, Complex.cos_pi_sub]
    have h4 : Complex.cos (4 * ((3 : ℕ) : ℂ) * Real.pi / 5) = Complex.cos (2 * Real.pi / 5) := by
      rw [show 4 * ((3 : ℕ) : ℂ) * Real.pi / 5 = 2 * Real.pi / 5 + 2 * Real.pi by
        push_cast; ring, Complex.cos_add_two_pi]
    rw [h2, h4, cos_pi_div_five_complex, cos_two_pi_div_five_complex]
    have hj3 : jacobiSym 3 5 = -1 := by norm_num
    simp only [Nat.cast_ofNat, hj3, Int.cast_neg, Int.cast_one]; ring
  · have h2 : Complex.cos (2 * ((4 : ℕ) : ℂ) * Real.pi / 5) = Complex.cos (2 * Real.pi / 5) := by
      rw [show 2 * ((4 : ℕ) : ℂ) * Real.pi / 5 = -(2 * Real.pi / 5) + 2 * Real.pi by
        push_cast; ring, Complex.cos_add_two_pi, Complex.cos_neg]
    have h4 : Complex.cos (4 * ((4 : ℕ) : ℂ) * Real.pi / 5) = -Complex.cos (Real.pi / 5) := by
      rw [show 4 * ((4 : ℕ) : ℂ) * Real.pi / 5 =
        -(Real.pi - Real.pi / 5) + ((2 : ℕ) : ℂ) * (2 * Real.pi) by push_cast; ring,
        complex_cos_add_nat_mul_two_pi, Complex.cos_neg, Complex.cos_pi_sub]
    rw [h2, h4, cos_two_pi_div_five_complex, cos_pi_div_five_complex]
    have hj4 : jacobiSym 4 5 = 1 := by norm_num
    simp only [Nat.cast_ofNat, hj4, Int.cast_one]; ring

/-! ### 2. Theorem 6.2: Meromorphic Decompositions and Lambert Series Identities (Eqs. 6.7--6.8) -/

private lemma im_five_mul {τ : ℂ} (hτ : 0 < τ.im) : 0 < (5 * τ).im := by
  simpa using mul_pos (by norm_num : (0 : ℝ) < 5) hτ

private lemma deriv_theta1_scale_five (w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ theta1 (5 * z) (5 * τ)) w =
      5 * deriv (fun u ↦ theta1 u (5 * τ)) (5 * w) := by
  have h5τ := im_five_mul hτ
  have hin : HasDerivAt (fun z : ℂ ↦ 5 * z) 5 w := by
    simpa using (hasDerivAt_id w).const_mul (5 : ℂ)
  have hcomp := (differentiable_theta1 h5τ (5 * w)).hasDerivAt.comp w hin
  simpa only [Function.comp_def, mul_comm _ (5 : ℂ)] using hcomp.deriv

private noncomputable def fifthPiZeroFamily : Fin 5 → ℂ :=
  ![(0 : ℂ), (Real.pi : ℂ) / 5, -(Real.pi : ℂ) / 5,
    2 * (Real.pi : ℂ) / 5, -2 * (Real.pi : ℂ) / 5]

private lemma fifthPiZeroFamily_zero : fifthPiZeroFamily 0 = 0 := rfl
private lemma fifthPiZeroFamily_one : fifthPiZeroFamily 1 = (Real.pi : ℂ) / 5 := rfl
private lemma fifthPiZeroFamily_two : fifthPiZeroFamily 2 = -(Real.pi : ℂ) / 5 := rfl
private lemma fifthPiZeroFamily_three : fifthPiZeroFamily 3 = 2 * (Real.pi : ℂ) / 5 := rfl
private lemma fifthPiZeroFamily_four : fifthPiZeroFamily 4 = -2 * (Real.pi : ℂ) / 5 := rfl

private def fifthPiCoords : Fin 5 → ℤ := ![0, 1, -1, 2, -2]

private lemma fifthPiZeroFamily_eq (k : Fin 5) :
    fifthPiZeroFamily k = ((fifthPiCoords k : ℤ) : ℂ) * Real.pi / 5 := by
  fin_cases k
  · simp [fifthPiZeroFamily, fifthPiCoords]
  · simp [fifthPiZeroFamily, fifthPiCoords]
  · simp [fifthPiZeroFamily, fifthPiCoords]
  · simp [fifthPiZeroFamily, fifthPiCoords]
  · simp [fifthPiZeroFamily, fifthPiCoords]

private lemma isCompleteModPeriodZeroFamily_theta1_five_mul {τ : ℂ} (hτ : 0 < τ.im) :
    IsCompleteModPeriodZeroFamily τ (fun z ↦ theta1 (5 * z) (5 * τ)) fifthPiZeroFamily := by
  have h5τ := im_five_mul hτ
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [fifthPiZeroFamily_eq, theta1_eq_zero_iff _ h5τ, mem_periodLattice_iff]
    exact ⟨fifthPiCoords k, 0, by push_cast; ring⟩
  · intro i j hij heq
    rw [ModPeriodEquiv_iff, fifthPiZeroFamily_eq, fifthPiZeroFamily_eq,
      mem_periodLattice_iff] at heq
    obtain ⟨m, r, hmr⟩ := heq
    have hlin : (-(r : ℝ)) • (piPeriodPair τ hτ).ω₁ +
        (((fifthPiCoords i : ℝ) - (fifthPiCoords j : ℝ)) / 5 - (m : ℝ)) •
          (piPeriodPair τ hτ).ω₂ = 0 := by
      simp only [piPeriodPair_ω₁, piPeriodPair_ω₂, Complex.real_smul]
      push_cast; linear_combination hmr
    obtain ⟨_, hm0⟩ := LinearIndependent.pair_iff.mp (piPeriodPair τ hτ).indep _ _ hlin
    have hdiv : ((fifthPiCoords i : ℝ) - (fifthPiCoords j : ℝ)) / 5 = (m : ℝ) :=
      sub_eq_zero.mp hm0
    have hZ : fifthPiCoords i - fifthPiCoords j = 5 * m := by
      have hR : (fifthPiCoords i : ℝ) - (fifthPiCoords j : ℝ) = 5 * (m : ℝ) := by linarith
      exact_mod_cast hR
    fin_cases i <;> fin_cases j <;> simp_all [fifthPiCoords] <;> omega
  · intro w hw
    rw [theta1_eq_zero_iff _ h5τ, mem_periodLattice_iff] at hw
    obtain ⟨M, R, hMR⟩ := hw
    have hmod : M % 5 = 0 ∨ M % 5 = 1 ∨ M % 5 = 2 ∨ M % 5 = 3 ∨ M % 5 = 4 := by omega
    rcases hmod with h | h | h | h | h
    · refine ⟨0, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 5, R, ?_⟩)⟩
      have hM : (M : ℂ) = 5 * ((M / 5 : ℤ) : ℂ) := by exact_mod_cast (by omega : M = 5 * (M / 5))
      have hc : fifthPiCoords 0 = 0 := rfl
      rw [fifthPiZeroFamily_eq, hc]; push_cast
      linear_combination (hMR + hM * Real.pi) / 5
    · refine ⟨1, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 5, R, ?_⟩)⟩
      have hM : (M : ℂ) = 5 * ((M / 5 : ℤ) : ℂ) + 1 := by
        exact_mod_cast (by omega : M = 5 * (M / 5) + 1)
      have hc : fifthPiCoords 1 = 1 := rfl
      rw [fifthPiZeroFamily_eq, hc]; push_cast
      linear_combination (hMR + hM * Real.pi) / 5
    · refine ⟨3, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 5, R, ?_⟩)⟩
      have hM : (M : ℂ) = 5 * ((M / 5 : ℤ) : ℂ) + 2 := by
        exact_mod_cast (by omega : M = 5 * (M / 5) + 2)
      have hc : fifthPiCoords 3 = 2 := rfl
      rw [fifthPiZeroFamily_eq, hc]; push_cast
      linear_combination (hMR + hM * Real.pi) / 5
    · refine ⟨4, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 5 + 1, R, ?_⟩)⟩
      have hM : (M : ℂ) = 5 * (((M / 5 + 1 : ℤ) : ℂ)) - 2 := by
        exact_mod_cast (by omega : M = 5 * (M / 5 + 1) - 2)
      have hc : fifthPiCoords 4 = -2 := rfl
      rw [fifthPiZeroFamily_eq, hc]; push_cast at hM ⊢
      linear_combination (hMR + hM * Real.pi) / 5
    · refine ⟨2, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 5 + 1, R, ?_⟩)⟩
      have hM : (M : ℂ) = 5 * (((M / 5 + 1 : ℤ) : ℂ)) - 1 := by
        exact_mod_cast (by omega : M = 5 * (M / 5 + 1) - 1)
      have hc : fifthPiCoords 2 = -1 := rfl
      rw [fifthPiZeroFamily_eq, hc]; push_cast at hM ⊢
      linear_combination (hMR + hM * Real.pi) / 5

/-- Meromorphic logarithmic-derivative decomposition of
$\frac{2\sqrt{5}\,\eta(5\tau)^2\,\theta_1(z\mid\tau)\,\theta_1(2z\mid\tau)}
{\eta(\tau)\,\theta_1(5z\mid 5\tau)}$ across $\mathbb{C}$ wherever
$\theta_1(5z\mid 5\tau) \neq 0$. -/
theorem theta1_five_mul_meromorphic_decomposition {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta1 (5 * z) (5 * τ) ≠ 0) :
    2 * (Real.sqrt 5 : ℂ) * ModularForm.eta (5 * τ) ^ 2 * theta1 z τ * theta1 (2 * z) τ /
        (ModularForm.eta τ * theta1 (5 * z) (5 * τ)) =
      -(deriv (fun w ↦ theta1 w τ) (z - Real.pi / 5) / theta1 (z - Real.pi / 5) τ) -
        deriv (fun w ↦ theta1 w τ) (z + Real.pi / 5) / theta1 (z + Real.pi / 5) τ +
        deriv (fun w ↦ theta1 w τ) (z - 2 * Real.pi / 5) / theta1 (z - 2 * Real.pi / 5) τ +
        deriv (fun w ↦ theta1 w τ) (z + 2 * Real.pi / 5) / theta1 (z + 2 * Real.pi / 5) τ := by
  have h5τ := im_five_mul hτ
  let F : ℂ → ℂ := fun w ↦ theta1 w τ * theta1 (2 * w) τ
  let G : ℂ → ℂ := fun w ↦ theta1 (5 * w) (5 * τ)
  have hF : Differentiable ℂ F :=
    (differentiable_theta1 hτ).mul
      ((differentiable_theta1 hτ).comp ((differentiable_const (2 : ℂ)).mul differentiable_id))
  have hG : Differentiable ℂ G :=
    (differentiable_theta1 h5τ).comp ((differentiable_const (5 : ℂ)).mul differentiable_id)
  have hF_pi : ∀ w : ℂ, F w = (-1 : ℂ) * F (w + Real.pi) := fun w ↦ by
    dsimp only [F]
    have h1 := theta1_add_pi w hτ
    have h2 : theta1 (2 * (w + Real.pi)) τ = theta1 (2 * w) τ := by
      rw [show 2 * (w + Real.pi) = 2 * w + ((2 : ℤ) : ℂ) * Real.pi +
        ((0 : ℤ) : ℂ) * Real.pi * τ by push_cast; ring,
        theta1_add_int_mul_pi_add_int_mul_pi_tau (2 * w) hτ 2 0]
      norm_num
    rw [h1, h2]; ring
  have hG_pi : ∀ w : ℂ, G w = (-1 : ℂ) * G (w + Real.pi) := fun w ↦ by
    dsimp only [G]
    have h5 : theta1 (5 * (w + Real.pi)) (5 * τ) = -theta1 (5 * w) (5 * τ) := by
      rw [show 5 * (w + Real.pi) = 5 * w + ((5 : ℤ) : ℂ) * Real.pi +
        ((0 : ℤ) : ℂ) * Real.pi * (5 * τ) by push_cast; ring,
        theta1_add_int_mul_pi_add_int_mul_pi_tau (5 * w) h5τ 5 0]
      norm_num
    rw [h5]; ring
  let c₂ : ℂ → ℂ := fun w ↦ -qPow τ (5 / 2) * Complex.exp (10 * Complex.I * w)
  have hc₂ : ∀ w : ℂ, c₂ w ≠ 0 := fun w ↦
    mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  have hF_tau : ∀ w : ℂ, F w = c₂ w * F (w + Real.pi * τ) := fun w ↦ by
    dsimp only [F, c₂]
    have h1 := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau w hτ
    have h2 : theta1 (2 * w) τ =
        qPow τ 2 * Complex.exp (8 * Complex.I * w) * theta1 (2 * (w + Real.pi * τ)) τ := by
      have ht := theta1_add_int_mul_pi_add_int_mul_pi_tau (2 * w) hτ 0 2
      rw [show 2 * w + ((0 : ℤ) : ℂ) * Real.pi + ((2 : ℤ) : ℂ) * Real.pi * τ =
        2 * (w + Real.pi * τ) by push_cast; ring] at ht
      have hq_cancel : qPow τ 2 * qPow τ (-(((2 : ℤ) : ℂ)) ^ 2 / 2) = 1 := by
        rw [← qPow_add, show (2 : ℂ) + -(((2 : ℤ) : ℂ)) ^ 2 / 2 = 0 by push_cast; norm_num,
          qPow_zero]
      have he_cancel : Complex.exp (8 * Complex.I * w) *
          Complex.exp (-2 * ((2 : ℤ) : ℂ) * Complex.I * (2 * w)) = 1 := by
        rw [← Complex.exp_add, show 8 * Complex.I * w +
          -2 * ((2 : ℤ) : ℂ) * Complex.I * (2 * w) = 0 by push_cast; ring, Complex.exp_zero]
      rw [ht]
      have hsgn : (-1 : ℂ) ^ ((0 : ℤ) + 2) = 1 := by norm_num
      rw [hsgn, one_mul]
      linear_combination -(theta1 (2 * w) τ * hq_cancel) -
        qPow τ 2 * qPow τ (-(((2 : ℤ) : ℂ)) ^ 2 / 2) * theta1 (2 * w) τ * he_cancel
    have hq_mul : qPow τ (1 / 2) * qPow τ 2 = qPow τ (5 / 2) := by
      rw [← qPow_add]; congr 1; norm_num
    have he_mul : Complex.exp (2 * Complex.I * w) * Complex.exp (8 * Complex.I * w) =
        Complex.exp (10 * Complex.I * w) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc theta1 w τ * theta1 (2 * w) τ
        = -(qPow τ (1 / 2) * qPow τ 2) *
            (Complex.exp (2 * Complex.I * w) * Complex.exp (8 * Complex.I * w)) *
            (theta1 (w + Real.pi * τ) τ * theta1 (2 * (w + Real.pi * τ)) τ) := by
          rw [h1, h2]; ring
      _ = _ := by rw [hq_mul, he_mul]
  have hG_tau : ∀ w : ℂ, G w = c₂ w * G (w + Real.pi * τ) := fun w ↦ by
    dsimp only [G, c₂]
    have h := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (5 * w) h5τ
    rw [show 5 * w + Real.pi * (5 * τ) = 5 * (w + Real.pi * τ) by ring, qPow_mul_tau,
      show (5 : ℂ) * (1 / 2) = 5 / 2 by norm_num,
      show 2 * Complex.I * (5 * w) = 10 * Complex.I * w by ring] at h
    exact h
  have hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0 := fun w hw ↦ by
    dsimp only [G] at hw ⊢
    rw [deriv_theta1_scale_five w hτ]
    exact mul_ne_zero (by norm_num)
      (deriv_theta1_ne_zero_of_mem_periodLattice h5τ ((theta1_eq_zero_iff _ h5τ).mp hw))
  obtain ⟨⟨C, hdec⟩, _⟩ := elliptic_quotient_decomposition hτ hF hG (by norm_num) hc₂
    hF_pi hF_tau hG_pi hG_tau hG_simple (isCompleteModPeriodZeroFamily_theta1_five_mul hτ)
  have hdG : ∀ m : ℤ, deriv G ((m : ℂ) * Real.pi / 5) =
      (-1 : ℂ) ^ m * 10 * ModularForm.eta (5 * τ) ^ 3 := fun m ↦ by
    dsimp only [G]
    rw [deriv_theta1_scale_five _ hτ,
      show (5 : ℂ) * ((m : ℂ) * Real.pi / 5) =
        (m : ℂ) * Real.pi + ((0 : ℤ) : ℂ) * Real.pi * (5 * τ) by push_cast; ring,
      deriv_theta1_int_mul_pi_add_int_mul_pi_tau h5τ m 0,
      deriv_theta1_zero_eq_two_mul_eta_cube h5τ]
    simp only [add_zero, Int.cast_zero, neg_zero, zero_pow two_ne_zero, zero_div, qPow_zero,
      mul_one]
    ring
  have hprod5 := theta1_pi_div_five_mul_two_pi_div_five hτ
  have heta1 : ModularForm.eta τ ≠ 0 := eta_ne_zero hτ
  have heta5 : ModularForm.eta (5 * τ) ≠ 0 := eta_ne_zero h5τ
  have hsqrt5 : (Real.sqrt 5 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  set K : ℂ := ModularForm.eta τ / (2 * (Real.sqrt 5 : ℂ) * ModularForm.eta (5 * τ) ^ 2)
  have hF0 : F (fifthPiZeroFamily 0) / deriv G (fifthPiZeroFamily 0) = 0 := by
    simp [F, fifthPiZeroFamily_zero]
  have hF1 : F (fifthPiZeroFamily 1) / deriv G (fifthPiZeroFamily 1) = -K := by
    have ha : fifthPiZeroFamily 1 = ((1 : ℤ) : ℂ) * Real.pi / 5 := by
      rw [fifthPiZeroFamily_one]; push_cast; ring
    rw [ha, hdG 1]
    dsimp only [F, K]
    rw [show ((1 : ℤ) : ℂ) * Real.pi / 5 = Real.pi / 5 by push_cast; ring,
      show 2 * ((Real.pi : ℂ) / 5) = 2 * Real.pi / 5 by ring, hprod5]
    have hsgn : (-1 : ℂ) ^ (1 : ℤ) = -1 := by norm_num
    rw [hsgn]; field_simp [heta1, heta5, hsqrt5]; ring_nf; rw [hs5]; ring
  have hF2 : F (fifthPiZeroFamily 2) / deriv G (fifthPiZeroFamily 2) = -K := by
    have ha : fifthPiZeroFamily 2 = ((-1 : ℤ) : ℂ) * Real.pi / 5 := by
      rw [fifthPiZeroFamily_two]; push_cast; ring
    rw [ha, hdG (-1)]
    dsimp only [F, K]
    rw [show ((-1 : ℤ) : ℂ) * Real.pi / 5 = -(Real.pi / 5) by push_cast; ring,
      show 2 * -((Real.pi : ℂ) / 5) = -(2 * Real.pi / 5) by ring,
      theta1_neg, theta1_neg, neg_mul_neg, hprod5]
    have hsgn : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
    rw [hsgn]; field_simp [heta1, heta5, hsqrt5]; ring_nf; rw [hs5]; ring
  have hF3 : F (fifthPiZeroFamily 3) / deriv G (fifthPiZeroFamily 3) = K := by
    have ha : fifthPiZeroFamily 3 = ((2 : ℤ) : ℂ) * Real.pi / 5 := by
      rw [fifthPiZeroFamily_three]; push_cast; ring
    rw [ha, hdG 2]
    dsimp only [F, K]
    have h45 : theta1 (2 * (((2 : ℤ) : ℂ) * Real.pi / 5)) τ = theta1 (Real.pi / 5) τ := by
      rw [show 2 * (((2 : ℤ) : ℂ) * Real.pi / 5) = -(Real.pi / 5) + Real.pi by push_cast; ring,
        theta1_add_pi _ hτ, theta1_neg, neg_neg]
    rw [h45, show ((2 : ℤ) : ℂ) * Real.pi / 5 = 2 * Real.pi / 5 by push_cast; ring,
      mul_comm (theta1 (2 * Real.pi / 5) τ), hprod5]
    have hsgn : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
    rw [hsgn]; field_simp [heta1, heta5, hsqrt5]; ring_nf; rw [hs5]; ring
  have hF4 : F (fifthPiZeroFamily 4) / deriv G (fifthPiZeroFamily 4) = K := by
    have ha : fifthPiZeroFamily 4 = ((-2 : ℤ) : ℂ) * Real.pi / 5 := by
      rw [fifthPiZeroFamily_four]; push_cast; ring
    rw [ha, hdG (-2)]
    dsimp only [F, K]
    have h45 : theta1 (2 * (((-2 : ℤ) : ℂ) * Real.pi / 5)) τ = -theta1 (Real.pi / 5) τ := by
      rw [show 2 * (((-2 : ℤ) : ℂ) * Real.pi / 5) = -(-(Real.pi / 5) + Real.pi) by push_cast; ring,
        theta1_neg, theta1_add_pi _ hτ, theta1_neg, neg_neg]
    rw [h45, show ((-2 : ℤ) : ℂ) * Real.pi / 5 = -(2 * Real.pi / 5) by push_cast; ring,
      theta1_neg, neg_mul_neg, mul_comm (theta1 (2 * Real.pi / 5) τ), hprod5]
    have hsgn : (-1 : ℂ) ^ (-2 : ℤ) = 1 := by norm_num
    rw [hsgn]; field_simp [heta1, heta5, hsqrt5]; ring_nf; rw [hs5]; ring
  let S : ℂ → ℂ := fun w ↦
    -(deriv (fun u ↦ theta1 u τ) (w - Real.pi / 5) / theta1 (w - Real.pi / 5) τ) -
      deriv (fun u ↦ theta1 u τ) (w + Real.pi / 5) / theta1 (w + Real.pi / 5) τ +
      deriv (fun u ↦ theta1 u τ) (w - 2 * Real.pi / 5) / theta1 (w - 2 * Real.pi / 5) τ +
      deriv (fun u ↦ theta1 u τ) (w + 2 * Real.pi / 5) / theta1 (w + 2 * Real.pi / 5) τ
  have hdec_S : ∀ w : ℂ, G w ≠ 0 → F w / G w = C + K * S w := fun w hw ↦ by
    rw [hdec w hw, Fin.sum_univ_five, hF0, hF1, hF2, hF3, hF4,
      fifthPiZeroFamily_zero, fifthPiZeroFamily_one, fifthPiZeroFamily_two,
      fifthPiZeroFamily_three, fifthPiZeroFamily_four]
    simp only [sub_zero, zero_mul, zero_add]
    dsimp only [S]
    rw [show w - -(Real.pi : ℂ) / 5 = w + Real.pi / 5 by ring,
      show w - -2 * (Real.pi : ℂ) / 5 = w + 2 * Real.pi / 5 by ring]
    ring
  have hC0 : C = 0 := by
    let w₀ : ℂ := Real.pi / 2
    have hw₀ : G w₀ ≠ 0 := by
      dsimp only [G, w₀]
      rw [show 5 * ((Real.pi : ℂ) / 2) =
        (0 + Real.pi / 2) + ((2 : ℤ) : ℂ) * Real.pi + ((0 : ℤ) : ℂ) * Real.pi * (5 * τ) by
        push_cast; ring,
        theta1_add_int_mul_pi_add_int_mul_pi_tau _ h5τ 2 0, theta1_add_pi_div_two_all]
      norm_num [theta2_zero_ne_zero h5τ]
    have hnw₀ : G (-w₀) ≠ 0 := by
      dsimp only [G]; rw [mul_neg, theta1_neg]; exact neg_ne_zero.mpr hw₀
    have hFG_odd : F (-w₀) / G (-w₀) = -(F w₀ / G w₀) := by
      dsimp only [F, G]
      rw [theta1_neg, mul_neg 2 w₀, theta1_neg, mul_neg 5 w₀, theta1_neg]
      ring
    have hS_odd : S (-w₀) = -S w₀ := by
      dsimp only [S]
      have l1 : deriv (fun u ↦ theta1 u τ) (-w₀ - Real.pi / 5) / theta1 (-w₀ - Real.pi / 5) τ =
          -(deriv (fun u ↦ theta1 u τ) (w₀ + Real.pi / 5) / theta1 (w₀ + Real.pi / 5) τ) := by
        rw [show -w₀ - Real.pi / 5 = -(w₀ + Real.pi / 5) by ring, deriv_theta1_div_neg]
      have l2 : deriv (fun u ↦ theta1 u τ) (-w₀ + Real.pi / 5) / theta1 (-w₀ + Real.pi / 5) τ =
          -(deriv (fun u ↦ theta1 u τ) (w₀ - Real.pi / 5) / theta1 (w₀ - Real.pi / 5) τ) := by
        rw [show -w₀ + Real.pi / 5 = -(w₀ - Real.pi / 5) by ring, deriv_theta1_div_neg]
      have l3 : deriv (fun u ↦ theta1 u τ) (-w₀ - 2 * Real.pi / 5) /
            theta1 (-w₀ - 2 * Real.pi / 5) τ =
          -(deriv (fun u ↦ theta1 u τ) (w₀ + 2 * Real.pi / 5) /
            theta1 (w₀ + 2 * Real.pi / 5) τ) := by
        rw [show -w₀ - 2 * Real.pi / 5 = -(w₀ + 2 * Real.pi / 5) by ring, deriv_theta1_div_neg]
      have l4 : deriv (fun u ↦ theta1 u τ) (-w₀ + 2 * Real.pi / 5) /
            theta1 (-w₀ + 2 * Real.pi / 5) τ =
          -(deriv (fun u ↦ theta1 u τ) (w₀ - 2 * Real.pi / 5) /
            theta1 (w₀ - 2 * Real.pi / 5) τ) := by
        rw [show -w₀ + 2 * Real.pi / 5 = -(w₀ - 2 * Real.pi / 5) by ring, deriv_theta1_div_neg]
      rw [l1, l2, l3, l4]; ring
    have e1 := hdec_S w₀ hw₀
    have e2 := hdec_S (-w₀) hnw₀
    rw [hFG_odd, hS_odd] at e2
    linear_combination -(e1 + e2) / 2
  have hz_eq := hdec_S z hz
  rw [hC0, zero_add] at hz_eq
  dsimp only [F, G, K, S] at hz_eq
  field_simp [heta1, heta5, hsqrt5, hz] at hz_eq ⊢
  linear_combination hz_eq

private lemma sin_five_ne_zero_imp_theta1_five_ne_zero {z τ : ℂ} (hτ : 0 < τ.im)
    (hz_im : |z.im| < Real.pi * τ.im) (hsin5 : Complex.sin (5 * z) ≠ 0) :
    theta1 (5 * z) (5 * τ) ≠ 0 := by
  have h5τ := im_five_mul hτ
  intro h0
  rw [theta1_eq_zero_iff _ h5τ, mem_periodLattice_iff] at h0
  obtain ⟨m, n, hmn⟩ := h0
  have him : 5 * z.im = (n : ℝ) * (5 * Real.pi * τ.im) := by
    have h1 := congrArg Complex.im hmn
    simp [Complex.add_im, Complex.mul_im] at h1
    linarith
  have hn0 : n = 0 := by
    have hpos : 0 < 5 * Real.pi * τ.im := by positivity
    have habs : |(n : ℝ)| * (5 * Real.pi * τ.im) < 1 * (5 * Real.pi * τ.im) := by
      have h1 : |(n : ℝ) * (5 * Real.pi * τ.im)| = 5 * |z.im| := by
        rw [← him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      rw [abs_mul, abs_of_pos hpos] at h1
      linarith
    have hlt : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right habs hpos.le
    rw [abs_lt] at hlt
    have h1 : (-1 : ℤ) < n := by exact_mod_cast hlt.1
    have h2 : n < (1 : ℤ) := by exact_mod_cast hlt.2
    omega
  rw [hn0] at hmn
  exact hsin5 (Complex.sin_eq_zero_iff.mpr ⟨m, by simpa using hmn⟩)

/-- **First Lambert series identity of Theorem 6.2** (Eq. (6.7), ):
for $\mathrm{Im}\,\tau > 0$, $|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau$, and $\sin(5z) \neq 0$,
$$\frac{\sin z\,\sin(2z)}{\sin(5z)} - \sum_{n=0}^{\infty} \left(\frac{n+1}{5}\right)
  \frac{q^{n+1}}{1 - q^{n+1}}\,\sin(2(n+1)z)
  = \frac{\eta(5\tau)^2\,\theta_1(z \mid \tau)\,\theta_1(2z \mid \tau)}
         {2\,\eta(\tau)\,\theta_1(5z \mid 5\tau)}.$$ -/
theorem ramanujan_lambert_theta1_five {z τ : ℂ} (hτ : 0 < τ.im)
    (hz_im : |z.im| < Real.pi * τ.im) (hsin5 : Complex.sin (5 * z) ≠ 0) :
    Complex.sin z * Complex.sin (2 * z) / Complex.sin (5 * z) -
        ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z) =
      ModularForm.eta (5 * τ) ^ 2 * theta1 z τ * theta1 (2 * z) τ /
        (2 * ModularForm.eta τ * theta1 (5 * z) (5 * τ)) := by
  have hz5 : theta1 (5 * z) (5 * τ) ≠ 0 :=
    sin_five_ne_zero_imp_theta1_five_ne_zero hτ hz_im hsin5
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sin_shifts_pi_div_five_ne_zero hsin5
  have him_shift : ∀ c : ℝ, |(z + (c : ℂ)).im| < Real.pi * τ.im := fun c ↦ by
    simpa [Complex.add_im, Complex.ofReal_im] using hz_im
  have him_sub : ∀ c : ℝ, |(z - (c : ℂ)).im| < Real.pi * τ.im := fun c ↦ by
    simpa [Complex.sub_im, Complex.ofReal_im] using hz_im
  have hl1 := hasSum_logDeriv_theta1 hτ
    (by simpa [Complex.ofReal_div] using him_sub (Real.pi / 5)) hs1
  have hl2 := hasSum_logDeriv_theta1 hτ
    (by simpa [Complex.ofReal_div] using him_shift (Real.pi / 5)) hs2
  have hl3 := hasSum_logDeriv_theta1 hτ
    (by simpa [Complex.ofReal_div, Complex.ofReal_mul] using him_sub (2 * Real.pi / 5)) hs3
  have hl4 := hasSum_logDeriv_theta1 hτ
    (by simpa [Complex.ofReal_div, Complex.ofReal_mul] using him_shift (2 * Real.pi / 5)) hs4
  have hcomb := ((hl1.neg.sub hl2).add hl3).add hl4
  have htsum_eq : (4 * (Real.sqrt 5 : ℂ)) *
        (∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z)) =
      -((-(deriv (fun w ↦ theta1 w τ) (z - Real.pi / 5) / theta1 (z - Real.pi / 5) τ -
            Complex.cos (z - Real.pi / 5) / Complex.sin (z - Real.pi / 5)) -
          (deriv (fun w ↦ theta1 w τ) (z + Real.pi / 5) / theta1 (z + Real.pi / 5) τ -
            Complex.cos (z + Real.pi / 5) / Complex.sin (z + Real.pi / 5)) +
          (deriv (fun w ↦ theta1 w τ) (z - 2 * Real.pi / 5) / theta1 (z - 2 * Real.pi / 5) τ -
            Complex.cos (z - 2 * Real.pi / 5) / Complex.sin (z - 2 * Real.pi / 5)) +
          (deriv (fun w ↦ theta1 w τ) (z + 2 * Real.pi / 5) / theta1 (z + 2 * Real.pi / 5) τ -
            Complex.cos (z + 2 * Real.pi / 5) / Complex.sin (z + 2 * Real.pi / 5)))) := by
    have hneg := hcomb.neg.tsum_eq
    rw [← hneg, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    set m : ℕ := n + 1
    have htrig : -(Complex.sin (2 * (m : ℂ) * (z - Real.pi / 5))) -
          Complex.sin (2 * (m : ℂ) * (z + Real.pi / 5)) +
          Complex.sin (2 * (m : ℂ) * (z - 2 * Real.pi / 5)) +
          Complex.sin (2 * (m : ℂ) * (z + 2 * Real.pi / 5)) =
        2 * (-Complex.cos (2 * (m : ℂ) * Real.pi / 5) +
          Complex.cos (4 * (m : ℂ) * Real.pi / 5)) * Complex.sin (2 * (m : ℂ) * z) := by
      rw [show 2 * (m : ℂ) * (z - Real.pi / 5) = 2 * (m : ℂ) * z - 2 * (m : ℂ) * Real.pi / 5 by
          ring,
        show 2 * (m : ℂ) * (z + Real.pi / 5) = 2 * (m : ℂ) * z + 2 * (m : ℂ) * Real.pi / 5 by ring,
        show 2 * (m : ℂ) * (z - 2 * Real.pi / 5) = 2 * (m : ℂ) * z - 4 * (m : ℂ) * Real.pi / 5 by
          ring,
        show 2 * (m : ℂ) * (z + 2 * Real.pi / 5) = 2 * (m : ℂ) * z + 4 * (m : ℂ) * Real.pi / 5 by
          ring,
        Complex.sin_sub, Complex.sin_add, Complex.sin_sub, Complex.sin_add]
      ring
    have hcos_id := cos_fifth_root_jacobiSym m
    dsimp only [m] at htrig hcos_id
    calc 4 * (Real.sqrt 5 : ℂ) *
          ((jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ) *
            (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
            Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z))
        = -4 * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
            (2 * (-((Real.sqrt 5 : ℂ) / 2) * (jacobiSym ((n + 1 : ℕ) : ℤ) 5 : ℂ)) *
              Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z)) := by ring
      _ = -4 * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
            (2 * (-Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi / 5) +
              Complex.cos (4 * ((n + 1 : ℕ) : ℂ) * Real.pi / 5)) *
              Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z)) := by
          rw [← hcos_id]
      _ = -4 * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
            (-(Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (z - Real.pi / 5))) -
              Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (z + Real.pi / 5)) +
              Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (z - 2 * Real.pi / 5)) +
              Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * (z + 2 * Real.pi / 5))) := by
          rw [htrig]
      _ = _ := by push_cast; ring
  have hmero := theta1_five_mul_meromorphic_decomposition hτ hz5
  have hcot := cot_fifth_root_identity hsin5
  have h4sqrt5 : 4 * (Real.sqrt 5 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  apply mul_left_cancel₀ h4sqrt5
  linear_combination -htsum_eq - hcot - hmero

private noncomputable def fifthTauZeroFamily (τ : ℂ) : Fin 5 → ℂ :=
  ![(0 : ℂ), (Real.pi : ℂ) * τ, -(Real.pi : ℂ) * τ,
    2 * (Real.pi : ℂ) * τ, -2 * (Real.pi : ℂ) * τ]

private lemma fifthTauZeroFamily_zero (τ : ℂ) : fifthTauZeroFamily τ 0 = 0 := rfl
private lemma fifthTauZeroFamily_one (τ : ℂ) : fifthTauZeroFamily τ 1 = (Real.pi : ℂ) * τ := rfl
private lemma fifthTauZeroFamily_two (τ : ℂ) : fifthTauZeroFamily τ 2 = -(Real.pi : ℂ) * τ := rfl
private lemma fifthTauZeroFamily_three (τ : ℂ) :
    fifthTauZeroFamily τ 3 = 2 * (Real.pi : ℂ) * τ := rfl
private lemma fifthTauZeroFamily_four (τ : ℂ) :
    fifthTauZeroFamily τ 4 = -2 * (Real.pi : ℂ) * τ := rfl

private lemma fifthTauZeroFamily_eq (τ : ℂ) (k : Fin 5) :
    fifthTauZeroFamily τ k = ((fifthPiCoords k : ℤ) : ℂ) * Real.pi * τ := by
  fin_cases k
  · simp [fifthTauZeroFamily, fifthPiCoords]
  · simp [fifthTauZeroFamily, fifthPiCoords]
  · simp [fifthTauZeroFamily, fifthPiCoords]
  · simp [fifthTauZeroFamily, fifthPiCoords]
  · simp [fifthTauZeroFamily, fifthPiCoords]

private lemma isCompleteModPeriodZeroFamily_theta1_five_tau {τ : ℂ} (hτ : 0 < τ.im) :
    IsCompleteModPeriodZeroFamily (5 * τ) (fun z ↦ theta1 z τ) (fifthTauZeroFamily τ) := by
  have h5τ := im_five_mul hτ
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [fifthTauZeroFamily_eq, theta1_eq_zero_iff _ hτ, mem_periodLattice_iff]
    exact ⟨0, fifthPiCoords k, by push_cast; ring⟩
  · intro i j hij heq
    rw [ModPeriodEquiv_iff, fifthTauZeroFamily_eq, fifthTauZeroFamily_eq,
      mem_periodLattice_iff] at heq
    obtain ⟨m, r, hmr⟩ := heq
    have hlin : (((fifthPiCoords i : ℝ) - (fifthPiCoords j : ℝ)) - 5 * (r : ℝ)) •
          (piPeriodPair τ hτ).ω₁ + (-(m : ℝ)) • (piPeriodPair τ hτ).ω₂ = 0 := by
      simp only [piPeriodPair_ω₁, piPeriodPair_ω₂, Complex.real_smul]
      push_cast; linear_combination hmr
    obtain ⟨hr0, _⟩ := LinearIndependent.pair_iff.mp (piPeriodPair τ hτ).indep _ _ hlin
    have hZ : fifthPiCoords i - fifthPiCoords j = 5 * r := by
      have hR : (fifthPiCoords i : ℝ) - (fifthPiCoords j : ℝ) = 5 * (r : ℝ) := by linarith
      exact_mod_cast hR
    fin_cases i <;> fin_cases j <;> simp_all [fifthPiCoords] <;> omega
  · intro w hw
    rw [theta1_eq_zero_iff _ hτ, mem_periodLattice_iff] at hw
    obtain ⟨M, R, hMR⟩ := hw
    have hmod : R % 5 = 0 ∨ R % 5 = 1 ∨ R % 5 = 2 ∨ R % 5 = 3 ∨ R % 5 = 4 := by omega
    rcases hmod with h | h | h | h | h
    · refine ⟨0, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M, R / 5, ?_⟩)⟩
      have hR : (R : ℂ) = 5 * ((R / 5 : ℤ) : ℂ) := by exact_mod_cast (by omega : R = 5 * (R / 5))
      have hc : fifthPiCoords 0 = 0 := rfl
      rw [fifthTauZeroFamily_eq, hc]; push_cast
      linear_combination hMR + hR * Real.pi * τ
    · refine ⟨1, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M, R / 5, ?_⟩)⟩
      have hR : (R : ℂ) = 5 * ((R / 5 : ℤ) : ℂ) + 1 := by
        exact_mod_cast (by omega : R = 5 * (R / 5) + 1)
      have hc : fifthPiCoords 1 = 1 := rfl
      rw [fifthTauZeroFamily_eq, hc]; push_cast
      linear_combination hMR + hR * Real.pi * τ
    · refine ⟨3, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M, R / 5, ?_⟩)⟩
      have hR : (R : ℂ) = 5 * ((R / 5 : ℤ) : ℂ) + 2 := by
        exact_mod_cast (by omega : R = 5 * (R / 5) + 2)
      have hc : fifthPiCoords 3 = 2 := rfl
      rw [fifthTauZeroFamily_eq, hc]; push_cast
      linear_combination hMR + hR * Real.pi * τ
    · refine ⟨4, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M, R / 5 + 1, ?_⟩)⟩
      have hR : (R : ℂ) = 5 * (((R / 5 + 1 : ℤ) : ℂ)) - 2 := by
        exact_mod_cast (by omega : R = 5 * (R / 5 + 1) - 2)
      have hc : fifthPiCoords 4 = -2 := rfl
      rw [fifthTauZeroFamily_eq, hc]; push_cast at hR ⊢
      linear_combination hMR + hR * Real.pi * τ
    · refine ⟨2, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M, R / 5 + 1, ?_⟩)⟩
      have hR : (R : ℂ) = 5 * (((R / 5 + 1 : ℤ) : ℂ)) - 1 := by
        exact_mod_cast (by omega : R = 5 * (R / 5 + 1) - 1)
      have hc : fifthPiCoords 2 = -1 := rfl
      rw [fifthTauZeroFamily_eq, hc]; push_cast at hR ⊢
      linear_combination hMR + hR * Real.pi * τ

/-- Meromorphic logarithmic-derivative decomposition of
$\frac{2\,\eta(\tau)^2\,\theta_1(z\mid 5\tau)\,\theta_1(2z\mid 5\tau)}
{\eta(5\tau)\,\theta_1(z\mid\tau)}$ across $\mathbb{C}$ wherever $\theta_1(z\mid\tau) \neq 0$. -/
theorem theta1_five_tau_meromorphic_decomposition {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta1 z τ ≠ 0) :
    2 * ModularForm.eta τ ^ 2 * theta1 z (5 * τ) * theta1 (2 * z) (5 * τ) /
        (ModularForm.eta (5 * τ) * theta1 z τ) =
      deriv (fun w ↦ theta1 w (5 * τ)) (z + Real.pi * τ) / theta1 (z + Real.pi * τ) (5 * τ) +
        deriv (fun w ↦ theta1 w (5 * τ)) (z - Real.pi * τ) / theta1 (z - Real.pi * τ) (5 * τ) -
        deriv (fun w ↦ theta1 w (5 * τ)) (z + 2 * Real.pi * τ) /
          theta1 (z + 2 * Real.pi * τ) (5 * τ) -
        deriv (fun w ↦ theta1 w (5 * τ)) (z - 2 * Real.pi * τ) /
          theta1 (z - 2 * Real.pi * τ) (5 * τ) := by
  have h5τ := im_five_mul hτ
  let F : ℂ → ℂ := fun w ↦ theta1 w (5 * τ) * theta1 (2 * w) (5 * τ)
  let G : ℂ → ℂ := fun w ↦ theta1 w τ
  have hF : Differentiable ℂ F :=
    (differentiable_theta1 h5τ).mul
      ((differentiable_theta1 h5τ).comp ((differentiable_const (2 : ℂ)).mul differentiable_id))
  have hG : Differentiable ℂ G := differentiable_theta1 hτ
  have hF_pi : ∀ w : ℂ, F w = (-1 : ℂ) * F (w + Real.pi) := fun w ↦ by
    dsimp only [F]
    have h1 := theta1_add_pi w h5τ
    have h2 : theta1 (2 * (w + Real.pi)) (5 * τ) = theta1 (2 * w) (5 * τ) := by
      rw [show 2 * (w + Real.pi) = 2 * w + ((2 : ℤ) : ℂ) * Real.pi +
        ((0 : ℤ) : ℂ) * Real.pi * (5 * τ) by push_cast; ring,
        theta1_add_int_mul_pi_add_int_mul_pi_tau (2 * w) h5τ 2 0]
      norm_num
    rw [h1, h2]; ring
  have hG_pi : ∀ w : ℂ, G w = (-1 : ℂ) * G (w + Real.pi) := fun w ↦ by
    dsimp only [G]; rw [theta1_add_pi w hτ]; ring
  let c₂ : ℂ → ℂ := fun w ↦ -qPow τ (25 / 2) * Complex.exp (10 * Complex.I * w)
  have hc₂ : ∀ w : ℂ, c₂ w ≠ 0 := fun w ↦
    mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  have hF_tau : ∀ w : ℂ, F w = c₂ w * F (w + Real.pi * (5 * τ)) := fun w ↦ by
    dsimp only [F, c₂]
    have h1 := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau w h5τ
    have h2 : theta1 (2 * w) (5 * τ) =
        qPow (5 * τ) 2 * Complex.exp (8 * Complex.I * w) *
          theta1 (2 * (w + Real.pi * (5 * τ))) (5 * τ) := by
      have ht := theta1_add_int_mul_pi_add_int_mul_pi_tau (2 * w) h5τ 0 2
      rw [show 2 * w + ((0 : ℤ) : ℂ) * Real.pi + ((2 : ℤ) : ℂ) * Real.pi * (5 * τ) =
        2 * (w + Real.pi * (5 * τ)) by push_cast; ring] at ht
      have hq_cancel : qPow (5 * τ) 2 * qPow (5 * τ) (-(((2 : ℤ) : ℂ)) ^ 2 / 2) = 1 := by
        rw [← qPow_add, show (2 : ℂ) + -(((2 : ℤ) : ℂ)) ^ 2 / 2 = 0 by push_cast; norm_num,
          qPow_zero]
      have he_cancel : Complex.exp (8 * Complex.I * w) *
          Complex.exp (-2 * ((2 : ℤ) : ℂ) * Complex.I * (2 * w)) = 1 := by
        rw [← Complex.exp_add, show 8 * Complex.I * w +
          -2 * ((2 : ℤ) : ℂ) * Complex.I * (2 * w) = 0 by push_cast; ring, Complex.exp_zero]
      rw [ht]
      have hsgn : (-1 : ℂ) ^ ((0 : ℤ) + 2) = 1 := by norm_num
      rw [hsgn, one_mul]
      linear_combination -(theta1 (2 * w) (5 * τ) * hq_cancel) -
        qPow (5 * τ) 2 * qPow (5 * τ) (-(((2 : ℤ) : ℂ)) ^ 2 / 2) *
          theta1 (2 * w) (5 * τ) * he_cancel
    have hq_mul : qPow (5 * τ) (1 / 2) * qPow (5 * τ) 2 = qPow τ (25 / 2) := by
      rw [qPow_mul_tau, qPow_mul_tau, ← qPow_add]; congr 1; norm_num
    have he_mul : Complex.exp (2 * Complex.I * w) * Complex.exp (8 * Complex.I * w) =
        Complex.exp (10 * Complex.I * w) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc theta1 w (5 * τ) * theta1 (2 * w) (5 * τ)
        = -(qPow (5 * τ) (1 / 2) * qPow (5 * τ) 2) *
            (Complex.exp (2 * Complex.I * w) * Complex.exp (8 * Complex.I * w)) *
            (theta1 (w + Real.pi * (5 * τ)) (5 * τ) *
              theta1 (2 * (w + Real.pi * (5 * τ))) (5 * τ)) := by
          rw [h1, h2]; ring
      _ = _ := by rw [hq_mul, he_mul]
  have hG_tau : ∀ w : ℂ, G w = c₂ w * G (w + Real.pi * (5 * τ)) := fun w ↦ by
    dsimp only [G, c₂]
    have ht := theta1_add_int_mul_pi_add_int_mul_pi_tau w hτ 0 5
    rw [show w + ((0 : ℤ) : ℂ) * Real.pi + ((5 : ℤ) : ℂ) * Real.pi * τ =
      w + Real.pi * (5 * τ) by push_cast; ring] at ht
    have hsgn : (-1 : ℂ) ^ ((0 : ℤ) + 5) = -1 := by norm_num
    have hq_cancel : qPow τ (25 / 2) * qPow τ (-(((5 : ℤ) : ℂ)) ^ 2 / 2) = 1 := by
      rw [← qPow_add, show (25 / 2 : ℂ) + -(((5 : ℤ) : ℂ)) ^ 2 / 2 = 0 by push_cast; norm_num,
        qPow_zero]
    have he_cancel : Complex.exp (10 * Complex.I * w) *
        Complex.exp (-2 * ((5 : ℤ) : ℂ) * Complex.I * w) = 1 := by
      rw [← Complex.exp_add, show 10 * Complex.I * w +
        -2 * ((5 : ℤ) : ℂ) * Complex.I * w = 0 by push_cast; ring, Complex.exp_zero]
    rw [ht, hsgn]
    linear_combination -(theta1 w τ * hq_cancel) -
      qPow τ (25 / 2) * qPow τ (-(((5 : ℤ) : ℂ)) ^ 2 / 2) * theta1 w τ * he_cancel
  have hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0 := fun w hw ↦
    deriv_theta1_ne_zero_of_mem_periodLattice hτ ((theta1_eq_zero_iff w hτ).mp hw)
  obtain ⟨⟨C, hdec⟩, _⟩ := elliptic_quotient_decomposition h5τ hF hG (by norm_num) hc₂
    hF_pi hF_tau hG_pi hG_tau hG_simple (isCompleteModPeriodZeroFamily_theta1_five_tau hτ)
  have hdG : ∀ m : ℤ, deriv G ((m : ℂ) * Real.pi * τ) =
      (-1 : ℂ) ^ m * qPow τ (-(m : ℂ) ^ 2 / 2) * 2 * ModularForm.eta τ ^ 3 := fun m ↦ by
    dsimp only [G]
    rw [show (m : ℂ) * Real.pi * τ = ((0 : ℤ) : ℂ) * Real.pi + (m : ℂ) * Real.pi * τ by
        push_cast; ring,
      deriv_theta1_int_mul_pi_add_int_mul_pi_tau hτ 0 m, zero_add,
      deriv_theta1_zero_eq_two_mul_eta_cube hτ]
    ring
  have hprod5 := theta1_pi_mul_tau_five_mul_two hτ
  have heta1 : ModularForm.eta τ ≠ 0 := eta_ne_zero hτ
  have heta5 : ModularForm.eta (5 * τ) ≠ 0 := eta_ne_zero h5τ
  set K : ℂ := ModularForm.eta (5 * τ) / (2 * ModularForm.eta τ ^ 2)
  have hF0 : F (fifthTauZeroFamily τ 0) / deriv G (fifthTauZeroFamily τ 0) = 0 := by
    simp [F, fifthTauZeroFamily_zero]
  have hF1 : F (fifthTauZeroFamily τ 1) / deriv G (fifthTauZeroFamily τ 1) = K := by
    have ha : fifthTauZeroFamily τ 1 = ((1 : ℤ) : ℂ) * Real.pi * τ := by
      rw [fifthTauZeroFamily_one]; push_cast; ring
    rw [ha, hdG 1]
    dsimp only [F, K]
    have hq_eq : qPow τ (-1 / 2) = qPow τ (-(1 / 2)) := by rw [neg_div]
    rw [show ((1 : ℤ) : ℂ) * Real.pi * τ = Real.pi * τ by push_cast; ring,
      show 2 * (Real.pi * τ) = 2 * Real.pi * τ by ring, hprod5, hq_eq,
      show -(((1 : ℤ) : ℂ)) ^ 2 / 2 = -(1 / 2) by push_cast; norm_num]
    have hsgn : (-1 : ℂ) ^ (1 : ℤ) = -1 := by norm_num
    have hq_ne : qPow τ (-(1 / 2)) ≠ 0 := qPow_ne_zero _ _
    rw [hsgn]; field_simp [heta1, heta5, hq_ne]
  have hF2 : F (fifthTauZeroFamily τ 2) / deriv G (fifthTauZeroFamily τ 2) = K := by
    have ha : fifthTauZeroFamily τ 2 = ((-1 : ℤ) : ℂ) * Real.pi * τ := by
      rw [fifthTauZeroFamily_two]; push_cast; ring
    rw [ha, hdG (-1)]
    dsimp only [F, K]
    have hq_eq : qPow τ (-1 / 2) = qPow τ (-(1 / 2)) := by rw [neg_div]
    rw [show ((-1 : ℤ) : ℂ) * Real.pi * τ = -(Real.pi * τ) by push_cast; ring,
      show 2 * -(Real.pi * τ) = -(2 * Real.pi * τ) by ring,
      theta1_neg, theta1_neg, neg_mul_neg, hprod5, hq_eq,
      show -(((-1 : ℤ) : ℂ)) ^ 2 / 2 = -(1 / 2) by push_cast; norm_num]
    have hsgn : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
    have hq_ne : qPow τ (-(1 / 2)) ≠ 0 := qPow_ne_zero _ _
    rw [hsgn]; field_simp [heta1, heta5, hq_ne]
  have h4tau : theta1 (4 * Real.pi * τ) (5 * τ) =
      qPow τ (-3 / 2) * theta1 (Real.pi * τ) (5 * τ) := by
    have ht := theta1_add_int_mul_pi_add_int_mul_pi_tau (-(Real.pi * τ)) h5τ 0 1
    rw [show -(Real.pi * τ) + ((0 : ℤ) : ℂ) * Real.pi + ((1 : ℤ) : ℂ) * Real.pi * (5 * τ) =
        4 * Real.pi * τ by push_cast; ring,
      theta1_neg] at ht
    have hsgn : (-1 : ℂ) ^ ((0 : ℤ) + 1) = -1 := by norm_num
    have hqe : qPow (5 * τ) (-(((1 : ℤ) : ℂ)) ^ 2 / 2) *
        Complex.exp (-2 * ((1 : ℤ) : ℂ) * Complex.I * -(Real.pi * τ)) = qPow τ (-3 / 2) := by
      rw [qPow_mul_tau, qPow_def, qPow_def, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [ht, hsgn]
    linear_combination theta1 (Real.pi * τ) (5 * τ) * hqe
  have hF3 : F (fifthTauZeroFamily τ 3) / deriv G (fifthTauZeroFamily τ 3) = -K := by
    have ha : fifthTauZeroFamily τ 3 = ((2 : ℤ) : ℂ) * Real.pi * τ := by
      rw [fifthTauZeroFamily_three]; push_cast; ring
    rw [ha, hdG 2]
    dsimp only [F, K]
    rw [show ((2 : ℤ) : ℂ) * Real.pi * τ = 2 * Real.pi * τ by push_cast; ring,
      show 2 * (2 * Real.pi * τ) = 4 * Real.pi * τ by ring, h4tau,
      show theta1 (2 * Real.pi * τ) (5 * τ) * (qPow τ (-3 / 2) * theta1 (Real.pi * τ) (5 * τ)) =
        qPow τ (-3 / 2) * (theta1 (Real.pi * τ) (5 * τ) * theta1 (2 * Real.pi * τ) (5 * τ)) by ring,
      hprod5, show -(((2 : ℤ) : ℂ)) ^ 2 / 2 = -2 by push_cast; norm_num]
    have hsgn : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
    have hq_prod : qPow τ (-3 / 2) * qPow τ (-1 / 2) = qPow τ (-2) := by
      rw [← qPow_add]; congr 1; norm_num
    have hq_ne : qPow τ (-2) ≠ 0 := qPow_ne_zero _ _
    rw [hsgn]
    have hnum : qPow τ (-3 / 2) * (-qPow τ (-1 / 2) * ModularForm.eta τ * ModularForm.eta (5 * τ)) =
        -qPow τ (-2) * ModularForm.eta τ * ModularForm.eta (5 * τ) := by
      linear_combination -ModularForm.eta τ * ModularForm.eta (5 * τ) * hq_prod
    rw [hnum]; field_simp [heta1, heta5, hq_ne]
  have hF4 : F (fifthTauZeroFamily τ 4) / deriv G (fifthTauZeroFamily τ 4) = -K := by
    have ha : fifthTauZeroFamily τ 4 = ((-2 : ℤ) : ℂ) * Real.pi * τ := by
      rw [fifthTauZeroFamily_four]; push_cast; ring
    rw [ha, hdG (-2)]
    dsimp only [F, K]
    rw [show ((-2 : ℤ) : ℂ) * Real.pi * τ = -(2 * Real.pi * τ) by push_cast; ring,
      show 2 * -(2 * Real.pi * τ) = -(4 * Real.pi * τ) by ring,
      theta1_neg, theta1_neg, neg_mul_neg, h4tau,
      show theta1 (2 * Real.pi * τ) (5 * τ) * (qPow τ (-3 / 2) * theta1 (Real.pi * τ) (5 * τ)) =
        qPow τ (-3 / 2) * (theta1 (Real.pi * τ) (5 * τ) * theta1 (2 * Real.pi * τ) (5 * τ)) by ring,
      hprod5, show -(((-2 : ℤ) : ℂ)) ^ 2 / 2 = -2 by push_cast; norm_num]
    have hsgn : (-1 : ℂ) ^ (-2 : ℤ) = 1 := by norm_num
    have hq_prod : qPow τ (-3 / 2) * qPow τ (-1 / 2) = qPow τ (-2) := by
      rw [← qPow_add]; congr 1; norm_num
    have hq_ne : qPow τ (-2) ≠ 0 := qPow_ne_zero _ _
    rw [hsgn]
    have hnum : qPow τ (-3 / 2) * (-qPow τ (-1 / 2) * ModularForm.eta τ * ModularForm.eta (5 * τ)) =
        -qPow τ (-2) * ModularForm.eta τ * ModularForm.eta (5 * τ) := by
      linear_combination -ModularForm.eta τ * ModularForm.eta (5 * τ) * hq_prod
    rw [hnum]; field_simp [heta1, heta5, hq_ne]
  let S : ℂ → ℂ := fun w ↦
    deriv (fun u ↦ theta1 u (5 * τ)) (w + Real.pi * τ) / theta1 (w + Real.pi * τ) (5 * τ) +
      deriv (fun u ↦ theta1 u (5 * τ)) (w - Real.pi * τ) / theta1 (w - Real.pi * τ) (5 * τ) -
      deriv (fun u ↦ theta1 u (5 * τ)) (w + 2 * Real.pi * τ) /
        theta1 (w + 2 * Real.pi * τ) (5 * τ) -
      deriv (fun u ↦ theta1 u (5 * τ)) (w - 2 * Real.pi * τ) /
        theta1 (w - 2 * Real.pi * τ) (5 * τ)
  have hdec_S : ∀ w : ℂ, G w ≠ 0 → F w / G w = C + K * S w := fun w hw ↦ by
    rw [hdec w hw, Fin.sum_univ_five, hF0, hF1, hF2, hF3, hF4,
      fifthTauZeroFamily_zero, fifthTauZeroFamily_one, fifthTauZeroFamily_two,
      fifthTauZeroFamily_three, fifthTauZeroFamily_four]
    simp only [sub_zero, zero_mul, zero_add]
    dsimp only [S]
    rw [show w - -(Real.pi : ℂ) * τ = w + Real.pi * τ by ring,
      show w - -2 * (Real.pi : ℂ) * τ = w + 2 * Real.pi * τ by ring]
    ring
  have hC0 : C = 0 := by
    let w₀ : ℂ := Real.pi / 2
    have hw₀ : G w₀ ≠ 0 := by
      dsimp only [G, w₀]
      rw [show (Real.pi : ℂ) / 2 = 0 + Real.pi / 2 by ring, theta1_add_pi_div_two_all]
      exact theta2_zero_ne_zero hτ
    have hnw₀ : G (-w₀) ≠ 0 := by
      dsimp only [G]; rw [theta1_neg]; exact neg_ne_zero.mpr hw₀
    have hFG_odd : F (-w₀) / G (-w₀) = -(F w₀ / G w₀) := by
      dsimp only [F, G]
      rw [theta1_neg, mul_neg 2 w₀, theta1_neg, theta1_neg]
      ring
    have hS_odd : S (-w₀) = -S w₀ := by
      dsimp only [S]
      have l1 : deriv (fun u ↦ theta1 u (5 * τ)) (-w₀ + Real.pi * τ) /
            theta1 (-w₀ + Real.pi * τ) (5 * τ) =
          -(deriv (fun u ↦ theta1 u (5 * τ)) (w₀ - Real.pi * τ) /
            theta1 (w₀ - Real.pi * τ) (5 * τ)) := by
        rw [show -w₀ + Real.pi * τ = -(w₀ - Real.pi * τ) by ring, deriv_theta1_div_neg]
      have l2 : deriv (fun u ↦ theta1 u (5 * τ)) (-w₀ - Real.pi * τ) /
            theta1 (-w₀ - Real.pi * τ) (5 * τ) =
          -(deriv (fun u ↦ theta1 u (5 * τ)) (w₀ + Real.pi * τ) /
            theta1 (w₀ + Real.pi * τ) (5 * τ)) := by
        rw [show -w₀ - Real.pi * τ = -(w₀ + Real.pi * τ) by ring, deriv_theta1_div_neg]
      have l3 : deriv (fun u ↦ theta1 u (5 * τ)) (-w₀ + 2 * Real.pi * τ) /
            theta1 (-w₀ + 2 * Real.pi * τ) (5 * τ) =
          -(deriv (fun u ↦ theta1 u (5 * τ)) (w₀ - 2 * Real.pi * τ) /
            theta1 (w₀ - 2 * Real.pi * τ) (5 * τ)) := by
        rw [show -w₀ + 2 * Real.pi * τ = -(w₀ - 2 * Real.pi * τ) by ring, deriv_theta1_div_neg]
      have l4 : deriv (fun u ↦ theta1 u (5 * τ)) (-w₀ - 2 * Real.pi * τ) /
            theta1 (-w₀ - 2 * Real.pi * τ) (5 * τ) =
          -(deriv (fun u ↦ theta1 u (5 * τ)) (w₀ + 2 * Real.pi * τ) /
            theta1 (w₀ + 2 * Real.pi * τ) (5 * τ)) := by
        rw [show -w₀ - 2 * Real.pi * τ = -(w₀ + 2 * Real.pi * τ) by ring, deriv_theta1_div_neg]
      rw [l1, l2, l3, l4]; ring
    have e1 := hdec_S w₀ hw₀
    have e2 := hdec_S (-w₀) hnw₀
    rw [hFG_odd, hS_odd] at e2
    linear_combination -(e1 + e2) / 2
  have hz_eq := hdec_S z hz
  rw [hC0, zero_add] at hz_eq
  dsimp only [F, G, K, S] at hz_eq
  field_simp [heta1, heta5, hz] at hz_eq ⊢
  linear_combination hz_eq

private lemma theta4_ne_zero_of_abs_im_lt {w τ' : ℂ} (hτ' : 0 < τ'.im)
    (hw : |w.im| < Real.pi * τ'.im / 2) : theta4 w τ' ≠ 0 := by
  intro h0
  rw [theta4_eq_zero_iff w hτ', mem_periodLattice_iff] at h0
  obtain ⟨m, n, hmn⟩ := h0
  have him : w.im + Real.pi * τ'.im / 2 = (n : ℝ) * (Real.pi * τ'.im) := by
    have h1 := congrArg Complex.im hmn
    simp [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.div_ofNat_im] at h1
    linarith
  have hpos : 0 < Real.pi * τ'.im := mul_pos Real.pi_pos hτ'
  have hlt1 : 0 * (Real.pi * τ'.im) < (n : ℝ) * (Real.pi * τ'.im) := by
    linarith [(abs_lt.mp hw).1]
  have hlt2 : (n : ℝ) * (Real.pi * τ'.im) < 1 * (Real.pi * τ'.im) := by
    linarith [(abs_lt.mp hw).2]
  have hn_gt : (0 : ℤ) < n := by exact_mod_cast lt_of_mul_lt_mul_right hlt1 hpos.le
  have hn_lt : n < (1 : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right hlt2 hpos.le
  omega

/-- **Second Lambert series identity of Theorem 6.2** (Eq. (6.8), ):
for $\mathrm{Im}\,\tau > 0$, $|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau$, and
$z \notin \Lambda$,
$$\sum_{n=0}^{\infty} \frac{q^{n+1} - q^{2(n+1)} - q^{3(n+1)} + q^{4(n+1)}}
  {1 - q^{5(n+1)}}\,\sin(2(n+1)z)
  = \frac{\eta(\tau)^2\,\theta_1(z \mid 5\tau)\,\theta_1(2z \mid 5\tau)}
         {2\,\eta(5\tau)\,\theta_1(z \mid \tau)}.$$ -/
theorem ramanujan_lambert_theta1_five_tau {z τ : ℂ} (hτ : 0 < τ.im)
    (hz_im : |z.im| < Real.pi * τ.im) (hz_lat : z ∉ periodLattice τ) :
    (∑' n : ℕ,
        (qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
            qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
          (1 - qParam τ ^ (5 * (n + 1))) *
          Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z)) =
      ModularForm.eta τ ^ 2 * theta1 z (5 * τ) * theta1 (2 * z) (5 * τ) /
        (2 * ModularForm.eta (5 * τ) * theta1 z τ) := by
  have h5τ := im_five_mul hτ
  have h5im : (5 * τ).im = 5 * τ.im := by simp
  have hz_ne : theta1 z τ ≠ 0 := mt (theta1_eq_zero_iff z hτ).mp hz_lat
  have him_a : |(z + 3 * Real.pi * τ / 2).im| < Real.pi * (5 * τ).im / 2 := by
    have h : (z + 3 * Real.pi * τ / 2).im = z.im + 3 * Real.pi * τ.im / 2 := by
      simp [Complex.add_im, Complex.div_ofNat_im]
    rw [h, h5im, abs_lt]
    obtain ⟨h1, h2⟩ := abs_lt.mp hz_im
    exact ⟨by linarith, by linarith⟩
  have him_b : |(z - 3 * Real.pi * τ / 2).im| < Real.pi * (5 * τ).im / 2 := by
    have h : (z - 3 * Real.pi * τ / 2).im = z.im - 3 * Real.pi * τ.im / 2 := by
      simp [Complex.sub_im, Complex.div_ofNat_im]
    rw [h, h5im, abs_lt]
    obtain ⟨h1, h2⟩ := abs_lt.mp hz_im
    exact ⟨by linarith, by linarith⟩
  have him_c : |(z + Real.pi * τ / 2).im| < Real.pi * (5 * τ).im / 2 := by
    have h : (z + Real.pi * τ / 2).im = z.im + Real.pi * τ.im / 2 := by
      simp [Complex.add_im, Complex.div_ofNat_im]
    rw [h, h5im, abs_lt]
    obtain ⟨h1, h2⟩ := abs_lt.mp hz_im
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have him_d : |(z - Real.pi * τ / 2).im| < Real.pi * (5 * τ).im / 2 := by
    have h : (z - Real.pi * τ / 2).im = z.im - Real.pi * τ.im / 2 := by
      simp [Complex.sub_im, Complex.div_ofNat_im]
    rw [h, h5im, abs_lt]
    obtain ⟨h1, h2⟩ := abs_lt.mp hz_im
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hb_a : deriv (fun w ↦ theta1 w (5 * τ)) (z + Real.pi * τ) /
        theta1 (z + Real.pi * τ) (5 * τ) =
      -Complex.I + deriv (fun w ↦ theta4 w (5 * τ)) (z - 3 * Real.pi * τ / 2) /
        theta4 (z - 3 * Real.pi * τ / 2) (5 * τ) := by
    rw [show z + Real.pi * τ = (z - 3 * Real.pi * τ / 2) + Real.pi * (5 * τ) / 2 by ring]
    exact deriv_theta1_div_add_pi_mul_tau_div_two h5τ (theta4_ne_zero_of_abs_im_lt h5τ him_b)
  have hb_b : deriv (fun w ↦ theta1 w (5 * τ)) (z - Real.pi * τ) /
        theta1 (z - Real.pi * τ) (5 * τ) =
      Complex.I + deriv (fun w ↦ theta4 w (5 * τ)) (z + 3 * Real.pi * τ / 2) /
        theta4 (z + 3 * Real.pi * τ / 2) (5 * τ) := by
    rw [show z - Real.pi * τ = (z + 3 * Real.pi * τ / 2) - Real.pi * (5 * τ) / 2 by ring]
    exact deriv_theta1_div_sub_pi_mul_tau_div_two h5τ (theta4_ne_zero_of_abs_im_lt h5τ him_a)
  have hb_c : deriv (fun w ↦ theta1 w (5 * τ)) (z + 2 * Real.pi * τ) /
        theta1 (z + 2 * Real.pi * τ) (5 * τ) =
      Complex.I + deriv (fun w ↦ theta4 w (5 * τ)) (z - Real.pi * τ / 2) /
        theta4 (z - Real.pi * τ / 2) (5 * τ) - 2 * Complex.I := by
    have hlat : (z - 3 * Real.pi * τ) ∉ periodLattice (5 * τ) := by
      intro hmem
      have h0 : theta1 (z - 3 * Real.pi * τ) (5 * τ) = 0 :=
        (theta1_eq_zero_iff _ h5τ).mpr hmem
      rw [show z - 3 * Real.pi * τ = (z - Real.pi * τ / 2) - Real.pi * (5 * τ) / 2 by ring,
        theta1_sub_pi_mul_tau_div_two _ h5τ] at h0
      have hfac : -Complex.I * qPow (5 * τ) (-1 / 8) *
          Complex.exp (Complex.I * (z - Real.pi * τ / 2)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (qPow_ne_zero _ _))
          (Complex.exp_ne_zero _)
      exact theta4_ne_zero_of_abs_im_lt h5τ him_d ((mul_eq_zero.mp h0).resolve_left hfac)
    rw [show z + 2 * Real.pi * τ = (z - 3 * Real.pi * τ) + Real.pi * (5 * τ) by ring,
      deriv_theta1_div_add_pi_mul_tau h5τ hlat,
      show z - 3 * Real.pi * τ = (z - Real.pi * τ / 2) - Real.pi * (5 * τ) / 2 by ring,
      deriv_theta1_div_sub_pi_mul_tau_div_two h5τ (theta4_ne_zero_of_abs_im_lt h5τ him_d)]
  have hb_d : deriv (fun w ↦ theta1 w (5 * τ)) (z - 2 * Real.pi * τ) /
        theta1 (z - 2 * Real.pi * τ) (5 * τ) =
      -Complex.I + deriv (fun w ↦ theta4 w (5 * τ)) (z + Real.pi * τ / 2) /
        theta4 (z + Real.pi * τ / 2) (5 * τ) + 2 * Complex.I := by
    have hlat : (z - 2 * Real.pi * τ) ∉ periodLattice (5 * τ) := by
      intro hmem
      have hshift : (z + 3 * Real.pi * τ) ∈ periodLattice (5 * τ) := by
        rw [show z + 3 * Real.pi * τ = (z - 2 * Real.pi * τ) +
          (((0 : ℤ) : ℂ) * Real.pi + ((1 : ℤ) : ℂ) * Real.pi * (5 * τ)) by push_cast; ring]
        exact (periodLattice (5 * τ)).add_mem hmem (mem_periodLattice_iff.mpr ⟨0, 1, rfl⟩)
      have h0 : theta1 (z + 3 * Real.pi * τ) (5 * τ) = 0 :=
        (theta1_eq_zero_iff _ h5τ).mpr hshift
      rw [show z + 3 * Real.pi * τ = (z + Real.pi * τ / 2) + Real.pi * (5 * τ) / 2 by ring,
        theta1_add_pi_mul_tau_div_two _ h5τ] at h0
      have hfac : Complex.I * qPow (5 * τ) (-1 / 8) *
          Complex.exp (-Complex.I * (z + Real.pi * τ / 2)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero Complex.I_ne_zero (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
      exact theta4_ne_zero_of_abs_im_lt h5τ him_c ((mul_eq_zero.mp h0).resolve_left hfac)
    have hstep := deriv_theta1_div_add_pi_mul_tau h5τ hlat
    rw [show (z - 2 * Real.pi * τ) + Real.pi * (5 * τ) =
        (z + Real.pi * τ / 2) + Real.pi * (5 * τ) / 2 by ring,
      deriv_theta1_div_add_pi_mul_tau_div_two h5τ (theta4_ne_zero_of_abs_im_lt h5τ him_c)] at hstep
    linear_combination -hstep
  have hmero := theta1_five_tau_meromorphic_decomposition hτ hz_ne
  rw [hb_a, hb_b, hb_c, hb_d] at hmero
  have hs_a := hasSum_logDeriv_theta4 h5τ him_a
  have hs_b := hasSum_logDeriv_theta4 h5τ him_b
  have hs_c := hasSum_logDeriv_theta4 h5τ him_c
  have hs_d := hasSum_logDeriv_theta4 h5τ him_d
  have hcomb := (((hs_a.add hs_b).sub hs_c).sub hs_d).tsum_eq
  have hterm : ∀ n : ℕ,
      (4 * (qPow (5 * τ) ((n + 1 : ℂ) / 2) / (1 - qParam (5 * τ) ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * (z + 3 * Real.pi * τ / 2))) +
        4 * (qPow (5 * τ) ((n + 1 : ℂ) / 2) / (1 - qParam (5 * τ) ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * (z - 3 * Real.pi * τ / 2))) -
        4 * (qPow (5 * τ) ((n + 1 : ℂ) / 2) / (1 - qParam (5 * τ) ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * (z + Real.pi * τ / 2))) -
        4 * (qPow (5 * τ) ((n + 1 : ℂ) / 2) / (1 - qParam (5 * τ) ^ (n + 1)) *
          Complex.sin (2 * (n + 1 : ℂ) * (z - Real.pi * τ / 2)))) =
      4 * ((qParam τ ^ (n + 1) - qParam τ ^ (2 * (n + 1)) -
          qParam τ ^ (3 * (n + 1)) + qParam τ ^ (4 * (n + 1))) /
        (1 - qParam τ ^ (5 * (n + 1))) *
        Complex.sin (2 * ((n + 1 : ℕ) : ℂ) * z)) := fun n ↦ by
    set m : ℕ := n + 1
    have hq5 : qParam (5 * τ) ^ m = qParam τ ^ (5 * m) := by
      rw [← qPow_natCast, qPow_mul_tau, show (5 : ℂ) * (m : ℂ) = ((5 * m : ℕ) : ℂ) by
        push_cast; ring, qPow_natCast]
    have hsin_sum : ∀ c : ℂ,
        Complex.sin (2 * (m : ℂ) * (z + c)) + Complex.sin (2 * (m : ℂ) * (z - c)) =
          Complex.sin (2 * (m : ℂ) * z) *
            (Complex.exp (2 * (m : ℂ) * c * Complex.I) +
              Complex.exp (-(2 * (m : ℂ) * c * Complex.I))) := fun c ↦ by
      rw [show 2 * (m : ℂ) * (z + c) = 2 * (m : ℂ) * z + 2 * (m : ℂ) * c by ring,
        show 2 * (m : ℂ) * (z - c) = 2 * (m : ℂ) * z - 2 * (m : ℂ) * c by ring,
        Complex.sin_add, Complex.sin_sub]
      have hcos : 2 * Complex.cos (2 * (m : ℂ) * c) =
          Complex.exp (2 * (m : ℂ) * c * Complex.I) +
            Complex.exp (-(2 * (m : ℂ) * c * Complex.I)) := by
        rw [Complex.cos, show -(2 * (m : ℂ) * c) * Complex.I =
          -(2 * (m : ℂ) * c * Complex.I) by ring]; ring
      linear_combination Complex.sin (2 * (m : ℂ) * z) * hcos
    have he3 : qPow (5 * τ) ((m : ℂ) / 2) *
        (Complex.exp (2 * (m : ℂ) * (3 * Real.pi * τ / 2) * Complex.I) +
          Complex.exp (-(2 * (m : ℂ) * (3 * Real.pi * τ / 2) * Complex.I))) =
        qParam τ ^ (4 * m) + qParam τ ^ m := by
      rw [qPow_mul_tau, mul_add, qPow_def, ← Complex.exp_add, ← Complex.exp_add,
        ← qPow_natCast τ (4 * m), ← qPow_natCast τ m, qPow_def, qPow_def]
      congr 1 <;> (congr 1; push_cast; ring)
    have he1 : qPow (5 * τ) ((m : ℂ) / 2) *
        (Complex.exp (2 * (m : ℂ) * (Real.pi * τ / 2) * Complex.I) +
          Complex.exp (-(2 * (m : ℂ) * (Real.pi * τ / 2) * Complex.I))) =
        qParam τ ^ (3 * m) + qParam τ ^ (2 * m) := by
      rw [qPow_mul_tau, mul_add, qPow_def, ← Complex.exp_add, ← Complex.exp_add,
        ← qPow_natCast τ (3 * m), ← qPow_natCast τ (2 * m), qPow_def, qPow_def]
      congr 1 <;> (congr 1; push_cast; ring)
    have hm_cast : ((n : ℂ) + 1) = (m : ℂ) := by dsimp [m]; push_cast; rfl
    rw [hm_cast, hq5]
    have hrew : 4 * (qPow (5 * τ) ((m : ℂ) / 2) / (1 - qParam τ ^ (5 * m)) *
          Complex.sin (2 * (m : ℂ) * (z + 3 * Real.pi * τ / 2))) +
        4 * (qPow (5 * τ) ((m : ℂ) / 2) / (1 - qParam τ ^ (5 * m)) *
          Complex.sin (2 * (m : ℂ) * (z - 3 * Real.pi * τ / 2))) -
        4 * (qPow (5 * τ) ((m : ℂ) / 2) / (1 - qParam τ ^ (5 * m)) *
          Complex.sin (2 * (m : ℂ) * (z + Real.pi * τ / 2))) -
        4 * (qPow (5 * τ) ((m : ℂ) / 2) / (1 - qParam τ ^ (5 * m)) *
          Complex.sin (2 * (m : ℂ) * (z - Real.pi * τ / 2))) =
        4 / (1 - qParam τ ^ (5 * m)) *
          (qPow (5 * τ) ((m : ℂ) / 2) *
              (Complex.sin (2 * (m : ℂ) * (z + 3 * Real.pi * τ / 2)) +
                Complex.sin (2 * (m : ℂ) * (z - 3 * Real.pi * τ / 2))) -
            qPow (5 * τ) ((m : ℂ) / 2) *
              (Complex.sin (2 * (m : ℂ) * (z + Real.pi * τ / 2)) +
                Complex.sin (2 * (m : ℂ) * (z - Real.pi * τ / 2)))) := by ring
    rw [hrew, hsin_sum (3 * Real.pi * τ / 2), hsin_sum (Real.pi * τ / 2)]
    linear_combination (4 / (1 - qParam τ ^ (5 * m)) * Complex.sin (2 * (m : ℂ) * z)) *
      (he3 - he1)
  rw [tsum_congr hterm, tsum_mul_left] at hcomb
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  linear_combination hcomb - hmero

end Papers.arxiv_2012_01670
