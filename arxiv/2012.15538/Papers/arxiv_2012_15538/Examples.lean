module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqiang Zhang, Liming Ling, Zhenya Yan,
   Vladimir V. Konotop, "Parity-time-symmetric vector rational rogue wave solutions in any
   n-component nonlinear Schr\"odinger models", arXiv:2012.15538 (v1),
   https://arxiv.org/abs/2012.15538, DOI: https://doi.org/10.1063/5.0048922. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15538.LaxDarbouxRW
public import Papers.arxiv_2012_15538.PTSymmetry
public import Mathlib.Data.Set.Card

/-!
# Explicit $(n,1)$- and $(n,2)$-Rogue Wave Examples, Hump/Dip Classification, and Erratum Repair

Formalizes the fundamental $(n,1)$-rogue wave, its $n$-NLS PDE and $\mathcal{PT}$-symmetry
verifications, the $n = 1$ Peregrine soliton reduction, the complete hump/dip global extremum
classification across component indices, and the sharp repaired second-order $(n,2)$-rogue
wave alongside a counterexample to the literal compiled formula.

## Main declarations

- `rwOneParam`, `rwOne`, `vectorRationalRW_eq_rwOne`, `rwOne_isNLSSolution`,
  `rwOne_isPTSymmetric`, `rwOne_one_eq_peregrine`: fundamental $(n,1)$-RW and Peregrine limit.
- `rwOne_norm_sq_div_amp_sq`, `sin_thetaParam_le_half_iff`,
  `sqrt_three_div_two_le_sin_thetaParam_iff`, `sin_thetaParam_mem_Ioo_iff`,
  `five_le_iff_exists_two_humps_one_dip`, `rwOne_two_humps_one_dip`,
  `rwOne_two_humps_two_dips`, `rwOne_one_hump_two_dips`: global extrema classification.
- `rwTwoParam`, `rwTwo`, `rwTwoPaper`, `vectorRationalRW_eq_rwTwo`,
  `rwTwoPaper_eq_rwTwo_shift`, `rwTwoPaper_ne_vectorRationalRW_counterexample`:
  repaired $(n,2)$-RW, shifted literal formula, and counterexample.
- `rwOne_three_abs_ne_witness`: explicit $n = 3$ witness showing $\lvert q_2(1,1)\rvert \ne
  \lvert q_0(1,1)\rvert$ (highlighting the $-t$ sign in Fig. 3's $\mathcal{PT}$-symmetry).

## Source correspondence

- Source: `v48.tex` (`arXiv:2012.15538v1`), lines 196-232.
- Eq., lines 196-205: `rwOneParam`, `rwOne`, `rwOne_one_eq_peregrine`,
  and the hump/dip classification theorems.
- Eq., lines 220-232: `rwTwoParam`, `rwTwoR`, `rwTwoR0`, `rwTwoR1`,
  `rwTwo`, `rwTwoPaper`, `vectorRationalRW_eq_rwTwo`, `rwTwoPaper_eq_rwTwo_shift`, and
  `rwTwoPaper_ne_vectorRationalRW_counterexample`.
- Fig. 3 caption (`v48.tex`, line 269): `rwOne_three_abs_ne_witness`.

## Formalization Notes

Literal Eq. shifts $\alpha_0 \mapsto \alpha_0 + 1/8$ relative to
`ptCoeff n (rwTwoParam n hn alpha0)`; see `rwTwoPaper_eq_rwTwo_shift` and
`rwTwoPaper_ne_vectorRationalRW_counterexample`.
-/

namespace Papers.arxiv_2012_15538

open Complex Matrix Finset

noncomputable section

/-! ### Private Algebraic, Trigonometric, and Matrix Helpers -/

private lemma thetaParam_pos (n : ℕ) (j : Fin n) : 0 < thetaParam n j := by
  rw [thetaParam_def]; positivity

private lemma exp_neg_two_mul_I_mul_thetaParam (n : ℕ) (j : Fin n) :
    Complex.exp (-2 * Complex.I * (thetaParam n j : ℂ)) =
      ((waveNumParam n j : ℂ) - Complex.I) / ((waveNumParam n j : ℂ) + Complex.I) := by
  have hs0 : (Real.sin (thetaParam n j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_thetaParam_pos n j).ne'
  have hsC : Complex.sin (thetaParam n j : ℂ) ≠ 0 := by rwa [← Complex.ofReal_sin]
  have hp : (waveNumParam n j : ℂ) + Complex.I =
      Complex.exp (Complex.I * (thetaParam n j : ℂ)) / (Real.sin (thetaParam n j) : ℂ) := by
    rw [add_comm, complex_I_add_waveNumParam]
  have hm : (waveNumParam n j : ℂ) - Complex.I =
      Complex.exp (-Complex.I * (thetaParam n j : ℂ)) / (Real.sin (thetaParam n j) : ℂ) := by
    rw [waveNumParam_def, neg_mul, mul_comm Complex.I, ← neg_mul, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_div, Complex.ofReal_cos,
      Complex.ofReal_sin]
    field_simp [hsC]; ring
  rw [hp, hm, div_div_div_cancel_right₀ hs0, ← Complex.exp_sub]; congr 1; ring

private lemma sum_sin_pow_mul_cos_eq_zero (n m : ℕ) :
    ∑ j : Fin n, (Real.sin (thetaParam n j)) ^ m * Real.cos (thetaParam n j) = 0 := by
  have hrev : ∀ j : Fin n,
      (Real.sin (thetaParam n j.rev)) ^ m * Real.cos (thetaParam n j.rev) =
        -((Real.sin (thetaParam n j)) ^ m * Real.cos (thetaParam n j)) := fun j ↦ by
    rw [thetaParam_rev, Real.sin_pi_sub, Real.cos_pi_sub]; ring
  have hsum : ∑ j : Fin n, (Real.sin (thetaParam n j.rev)) ^ m * Real.cos (thetaParam n j.rev) =
      ∑ j : Fin n, (Real.sin (thetaParam n j)) ^ m * Real.cos (thetaParam n j) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  simp_rw [hrev, Finset.sum_neg_distrib] at hsum; linarith

private lemma one_div_I_add_waveNumParam (n : ℕ) (j : Fin n) :
    (1 : ℂ) / (Complex.I + (waveNumParam n j : ℂ)) =
      ((Real.sin (thetaParam n j) * Real.cos (thetaParam n j) : ℝ) : ℂ) -
        Complex.I * ((Real.sin (thetaParam n j) ^ 2 : ℝ) : ℂ) := by
  rw [div_eq_iff (complex_I_add_waveNumParam_ne_zero n j), waveNumParam_def, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow]
  have hs0 : (Real.sin (thetaParam n j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_thetaParam_pos n j).ne'
  have hpyth : (Real.sin (thetaParam n j) : ℂ) ^ 2 + (Real.cos (thetaParam n j) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.sin_sq_add_cos_sq, Complex.ofReal_one]
  field_simp [hs0]; ring_nf; rw [Complex.I_sq]
  linear_combination -hpyth

private lemma sc_sub_I_mul_sq_identities (s c : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    let z : ℂ := ((s * c : ℝ) : ℂ) - Complex.I * ((s ^ 2 : ℝ) : ℂ)
    z * star z = ((s ^ 2 : ℝ) : ℂ) ∧
      z ^ 2 = ((s ^ 2 - 2 * s ^ 4 : ℝ) : ℂ) - Complex.I * ((2 * s ^ 3 * c : ℝ) : ℂ) ∧
      z * star z * z = ((s ^ 3 * c : ℝ) : ℂ) - Complex.I * ((s ^ 4 : ℝ) : ℂ) ∧
      z ^ 2 * star (z ^ 2) = ((s ^ 4 : ℝ) : ℂ) := by
  intro z
  have hz : z * star z = ((s ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [z, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
    · linear_combination s ^ 2 * h
    · ring
  refine ⟨hz, ?_, ?_, ?_⟩
  · rw [sq]; apply Complex.ext <;>
      simp only [z, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    · linear_combination s ^ 2 * h
    · ring
  · rw [hz]; apply Complex.ext <;>
      simp only [z, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  · rw [show z ^ 2 * star (z ^ 2) = (z * star z) * (z * star z) by
      simp only [sq, map_mul, Complex.star_def]; ring, hz]; push_cast; ring

private lemma normSq_genEigenvector_zero_succ (n : ℕ) (j : Fin n) :
    Complex.normSq (genEigenvector n ⟨0, Nat.succ_pos n⟩ j.succ) = 1 := by
  rw [genEigenvector_succ, zero_add, pow_one, map_div₀, Complex.normSq_ofReal]
  have hnorm : Complex.normSq (Complex.I + (waveNumParam n j : ℂ)) = (ampParam n j) ^ 2 := by
    rw [Complex.normSq_apply]; simp; linarith [ampParam_sq_sub_waveNumParam_sq n j]
  rw [hnorm, ← sq]; exact div_self (pow_ne_zero 2 (ampParam_pos n j).ne')

private lemma rwOne_phase_norm (n : ℕ) (j : Fin n) (x t : ℝ) :
    ‖Complex.exp (Complex.I *
      (cwPhase (waveNumParam n j) (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ) -
      2 * Complex.I * (thetaParam n j : ℂ))‖ = 1 := by
  rw [show Complex.I *
      (cwPhase (waveNumParam n j) (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ) -
      2 * Complex.I * (thetaParam n j : ℂ) =
      (((cwPhase (waveNumParam n j) (cwFrequency (ampParam n) (waveNumParam n) j) x t -
        2 * thetaParam n j : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma normSq_eq_re_mul_star (z : ℂ) : Complex.normSq z = (z * star z).re := by
  simp [Complex.normSq_apply, Complex.mul_re]

private lemma normSq_ofReal_add_I_mul (a b : ℝ) :
    Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) = a ^ 2 + b ^ 2 := by
  rw [Complex.normSq_apply]; simp; ring

private lemma ptCoeff_ne_zero_of_ne_zero {n : ℕ} (alpha : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) (hk : alpha k ≠ 0) : ptCoeff n alpha ≠ 0 := by
  intro hzero
  have hlin := (Fintype.linearIndependent_iff.mp (genEigenvector_linearIndependent n))
    (fun ell ↦ ptPhaseFactor ell.val * (alpha ell : ℂ)) (by
      ext i; have hz := congr_fun hzero i; rw [ptCoeff_def] at hz
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hz) k
  have hphase : ptPhaseFactor k.val ≠ 0 := by
    rcases Nat.even_or_odd k.val with he | ho
    · simp [ptPhaseFactor_even he]
    · simp [ptPhaseFactor_odd ho, Complex.I_ne_zero]
  exact (mul_eq_zero.mp hlin).elim (absurd · hphase) fun h ↦ hk (Complex.ofReal_eq_zero.mp h)

private lemma matrixA_mulVec_one {n : ℕ} (hn : 1 ≤ n) (x t : ℝ) :
    (matrixA n x t).mulVec (genEigenvector n ⟨1, by omega⟩) =
      genEigenvector n ⟨1, by omega⟩ +
        (-(Complex.I * (x : ℂ) - (t : ℂ))) • genEigenvector n ⟨0, Nat.succ_pos n⟩ := by
  have h := matrixA_mulVec_genEigenvector n ⟨1, by omega⟩ x t
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.zero_div, Nat.sub_zero,
    pow_zero, pow_one, mul_one, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.sub_self,
    one_smul] at h
  rw [show (⟨1 - 1, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ from rfl,
    show (⟨1 - 0, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ from rfl] at h
  rw [h]; ext i; simp

private lemma matrixA_mulVec_two {n : ℕ} (hn : 2 ≤ n) (x t : ℝ) :
    (matrixA n x t).mulVec (genEigenvector n ⟨2, by omega⟩) =
      genEigenvector n ⟨2, by omega⟩ +
        (-(Complex.I * (x : ℂ) - (t : ℂ))) • genEigenvector n ⟨1, by omega⟩ +
        ((Complex.I * (x : ℂ) - (t : ℂ)) ^ 2 / 2 + Complex.I * (t : ℂ) / 2) •
          genEigenvector n ⟨0, Nat.succ_pos n⟩ := by
  have h := matrixA_mulVec_genEigenvector n ⟨2, by omega⟩ x t
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.zero_div, Nat.sub_zero,
    Nat.sub_self, pow_zero, pow_one, mul_one, mul_zero, Nat.factorial_zero, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, div_one] at h
  rw [show (⟨2 - 2, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ from rfl,
    show (⟨2 - 1, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ from rfl,
    show (⟨2 - 0, by omega⟩ : Fin (n + 1)) = ⟨2, by omega⟩ from rfl] at h
  rw [h]; ext i; simp

private lemma I_pow_simp : Complex.I ^ 2 = -1 ∧ Complex.I ^ 3 = -Complex.I ∧
    Complex.I ^ 4 = 1 ∧ Complex.I ^ 5 = Complex.I := by
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  have h4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; norm_num
  exact ⟨h2, h3, h4, by rw [pow_succ, h4, one_mul]⟩

public section

/-! ### 1. Fundamental $(n,1)$-Rogue Wave -/

/-- Parameter vector $\boldsymbol{\alpha} = (-1/2, 1, 0, \ldots, 0)^{\mathrm{T}}$ for
$(n,1)$-RW. -/
def rwOneParam (n : ℕ) (_hn : 1 ≤ n) : Fin (n + 1) → ℝ :=
  fun k ↦ if k.val = 0 then -1 / 2 else if k.val = 1 then 1 else 0

/-- Definitional unfolding of `rwOneParam`. -/
lemma rwOneParam_def (n : ℕ) (hn : 1 ≤ n) :
    rwOneParam n hn = fun k ↦ if k.val = 0 then -1 / 2 else if k.val = 1 then 1 else 0 := by
  unfold rwOneParam; rfl

/-- Componentwise evaluation of `rwOneParam`. -/
@[simp]
lemma rwOneParam_apply (n : ℕ) (hn : 1 ≤ n) (k : Fin (n + 1)) :
    rwOneParam n hn k = if k.val = 0 then -1 / 2 else if k.val = 1 then 1 else 0 := by
  unfold rwOneParam; rfl

/-- Explicit closed form of the fundamental $(n,1)$-vector rational rogue wave solution. -/
def rwOne (n : ℕ) (j : Fin n) (x t : ℝ) : ℂ :=
  ((ampParam n j : ℂ) + (Complex.I / (ampParam n j : ℂ)) *
    ((2 * ((waveNumParam n j : ℂ) * (x : ℂ) - (t : ℂ)) + Complex.I) /
      ((x ^ 2 + t ^ 2 + 1 / 4 : ℝ) : ℂ))) *
    Complex.exp (Complex.I *
      (cwPhase (waveNumParam n j) (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ) -
      2 * Complex.I * (thetaParam n j : ℂ))

/-- Definitional unfolding of `rwOne`. -/
lemma rwOne_def (n : ℕ) (j : Fin n) (x t : ℝ) :
    rwOne n j x t =
      ((ampParam n j : ℂ) + (Complex.I / (ampParam n j : ℂ)) *
        ((2 * ((waveNumParam n j : ℂ) * (x : ℂ) - (t : ℂ)) + Complex.I) /
          ((x ^ 2 + t ^ 2 + 1 / 4 : ℝ) : ℂ))) *
        Complex.exp (Complex.I *
          (cwPhase (waveNumParam n j) (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ) -
          2 * Complex.I * (thetaParam n j : ℂ)) := by
  unfold rwOne; rfl

/-- The general Darboux rational rogue wave at `ptCoeff n (rwOneParam n hn)` equals `rwOne n`. -/
theorem vectorRationalRW_eq_rwOne {n : ℕ} (hn : 1 ≤ n) (j : Fin n) (x t : ℝ) :
    vectorRationalRW n (ptCoeff n (rwOneParam n hn)) j x t = rwOne n j x t := by
  let i0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩; let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let s0 := genEigenvector n i0; let s1 := genEigenvector n i1
  have hc : ptCoeff n (rwOneParam n hn) = (-1 / 2 : ℂ) • s0 + Complex.I • s1 := by
    ext i; simp only [ptCoeff_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsub : ∑ ell : Fin (n + 1),
        ptPhaseFactor ell.val * (rwOneParam n hn ell : ℂ) * genEigenvector n ell i =
        ∑ ell ∈ ({i0, i1} : Finset (Fin (n + 1))),
          ptPhaseFactor ell.val * (rwOneParam n hn ell : ℂ) * genEigenvector n ell i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun ell _ hell ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1] at hell
      push Not at hell; simp [rwOneParam_apply, hell.1, hell.2]
    rw [hsub, Finset.sum_pair (by simp [Fin.ext_iff, i0, i1])]
    simp only [rwOneParam_apply, i0, i1, ptPhaseFactor_even (by decide : Even 0),
      ptPhaseFactor_odd (by decide : Odd 1), ↓reduceIte, Nat.one_ne_zero]; push_cast; ring
  let ac := (matrixA n x t).mulVec (ptCoeff n (rwOneParam n hn))
  let d0 : ℂ := (x : ℂ) + Complex.I * (t : ℂ) - 1 / 2
  have hac_vec : ac = d0 • s0 + Complex.I • s1 := by
    dsimp only [ac]; rw [hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hAs0 : (matrixA n x t).mulVec s0 = s0 := by
      simpa [s0, i0] using matrixA_mulVec_genEigenvector n i0 x t
    rw [hAs0, matrixA_mulVec_one hn x t]; ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d0]
    linear_combination -(x : ℂ) * s0 i * Complex.I_mul_I
  have hac0 : ac 0 = d0 := by rw [hac_vec]; simp [s0, s1, i0, i1]
  have hac_succ : ∀ m : Fin n, ac m.succ =
      s0 m.succ * (d0 + Complex.I / (Complex.I + (waveNumParam n m : ℂ))) := fun m ↦ by
    rw [hac_vec]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s0, s1, i0, i1,
      genEigenvector_succ]; field_simp [complex_I_add_waveNumParam_ne_zero n m]; ring
  let D : ℝ := x ^ 2 + t ^ 2 + 1 / 4
  have hnorm_succ : ∀ m : Fin n, Complex.normSq (ac m.succ) =
      (D - x) + 2 * x * (Real.sin (thetaParam n m)) ^ 2 +
        2 * t * (Real.sin (thetaParam n m) * Real.cos (thetaParam n m)) := fun m ↦ by
    rw [hac_succ m, map_mul, normSq_genEigenvector_zero_succ n m, one_mul,
      show Complex.I / (Complex.I + (waveNumParam n m : ℂ)) =
        Complex.I * (1 / (Complex.I + (waveNumParam n m : ℂ))) by ring,
      one_div_I_add_waveNumParam n m,
      show d0 + Complex.I * (((Real.sin (thetaParam n m) * Real.cos (thetaParam n m) : ℝ) : ℂ) -
          Complex.I * ((Real.sin (thetaParam n m) ^ 2 : ℝ) : ℂ)) =
        ((x - 1 / 2 + Real.sin (thetaParam n m) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((t + Real.sin (thetaParam n m) * Real.cos (thetaParam n m) : ℝ) : ℂ) by
        dsimp only [d0]; push_cast; ring_nf; rw [Complex.I_sq]; ring, normSq_ofReal_add_I_mul]
    dsimp only [D]; linear_combination (Real.sin (thetaParam n m)) ^ 2 *
      (Real.sin_sq_add_cos_sq (thetaParam n m))
  have hnorm : vecNormSq ac = ((n : ℝ) + 1) * D := by
    rw [vecNormSq_def, Fin.sum_univ_succ, hac0]
    have h0 : Complex.normSq d0 = D - x := by
      rw [show d0 = ((x - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ) by
        dsimp only [d0]; push_cast; ring, normSq_ofReal_add_I_mul]; dsimp only [D]; ring
    have hsum1 : ∑ m : Fin n, Complex.normSq (ac m.succ) =
        (n : ℝ) * (D - x) + 2 * x * ∑ m : Fin n, (Real.sin (thetaParam n m)) ^ 2 +
          2 * t * ∑ m : Fin n, Real.sin (thetaParam n m) * Real.cos (thetaParam n m) := by
      simp_rw [hnorm_succ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsc := sum_sin_pow_mul_cos_eq_zero n 1; simp only [pow_one] at hsc
    rw [h0, hsum1, sum_sin_sq_thetaParam hn, hsc]; ring
  rw [vectorRationalRW_def, rwOne_def]; dsimp only
  change bgBackground n j x t * (1 - 2 * Complex.I * ((n : ℂ) + 1) / (ampParam n j : ℂ) *
    (ac j.succ * star (ac 0)) / ((vecNormSq ac : ℝ) : ℂ)) = _
  let E : ℂ := Complex.exp (Complex.I * (cwPhase (waveNumParam n j)
    (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ))
  rw [bgBackground_def, cwBackground_def, hnorm, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, hac0, hac_succ j,
    show Complex.exp (Complex.I * (cwPhase (waveNumParam n j)
        (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ) -
        2 * Complex.I * (thetaParam n j : ℂ)) =
      E * Complex.exp (-2 * Complex.I * (thetaParam n j : ℂ)) by
      dsimp only [E]; rw [← Complex.exp_add]; congr 1; ring, exp_neg_two_mul_I_mul_thetaParam n j]
  have ha0 : (ampParam n j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ampParam_pos n j).ne'
  have hn0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hIk0 : (waveNumParam n j : ℂ) + Complex.I ≠ 0 := by
    rw [add_comm]; exact complex_I_add_waveNumParam_ne_zero n j
  have hD : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp only [D]; positivity)
  have hs0j : s0 j.succ = (ampParam n j : ℂ) / ((waveNumParam n j : ℂ) + Complex.I) := by
    simp only [s0, i0, genEigenvector_succ, zero_add, pow_one, add_comm]
  rw [hs0j]
  have hhyp : (ampParam n j : ℂ) ^ 2 = (waveNumParam n j : ℂ) ^ 2 + 1 :=
    eq_add_of_sub_eq' (by exact_mod_cast ampParam_sq_sub_waveNumParam_sq n j)
  have hfactor :
      (ampParam n j : ℂ) * (1 - 2 * Complex.I * ((n : ℂ) + 1) / (ampParam n j : ℂ) *
        ((ampParam n j : ℂ) / ((waveNumParam n j : ℂ) + Complex.I) *
          (d0 + Complex.I / (Complex.I + (waveNumParam n j : ℂ))) * star d0) /
          (((n : ℂ) + 1) * (D : ℂ))) =
      ((ampParam n j : ℂ) + Complex.I / (ampParam n j : ℂ) *
        ((2 * ((waveNumParam n j : ℂ) * (x : ℂ) - (t : ℂ)) + Complex.I) / (D : ℂ))) *
        (((waveNumParam n j : ℂ) - Complex.I) / ((waveNumParam n j : ℂ) + Complex.I)) := by
    rw [show Complex.I + (waveNumParam n j : ℂ) = (waveNumParam n j : ℂ) + Complex.I from
      add_comm _ _]
    field_simp [ha0, hn0, hD, hIk0]; dsimp only [D, d0]
    simp only [Complex.star_def, map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf; rw [hhyp]; ring_nf
    rw [I_pow_simp.1, I_pow_simp.2.1, I_pow_simp.2.2.1]; ring
  dsimp only [D] at *; rw [mul_right_comm (ampParam n j : ℂ) _ _, hfactor]; ring

/-- The fundamental $(n,1)$-rogue wave solves the $n$-component focusing NLS system. -/
theorem rwOne_isNLSSolution {n : ℕ} (hn : 1 ≤ n) : isNLSSolution n (rwOne n) := by
  rw [show rwOne n = vectorRationalRW n (ptCoeff n (rwOneParam n hn)) from
    funext fun j ↦ funext fun x ↦ funext fun t ↦ (vectorRationalRW_eq_rwOne hn j x t).symm]
  exact vectorRationalRW_isNLSSolution n
    (ptCoeff_ne_zero_of_ne_zero (rwOneParam n hn) ⟨1, by omega⟩ (by simp))

/-- The fundamental $(n,1)$-rogue wave is $\mathcal{PT}$-symmetric. -/
theorem rwOne_isPTSymmetric {n : ℕ} (hn : 1 ≤ n) : IsPTSymmetric n (rwOne n) := by
  rw [show rwOne n = vectorRationalRW n (ptCoeff n (rwOneParam n hn)) from
    funext fun j ↦ funext fun x ↦ funext fun t ↦ (vectorRationalRW_eq_rwOne hn j x t).symm]
  exact ptCoeff_isPTSymmetric n (rwOneParam n hn)

/-- At $n = 1$, `rwOne 1 0` reduces identically to the classical scalar Peregrine soliton. -/
theorem rwOne_one_eq_peregrine (x t : ℝ) :
    rwOne 1 0 x t =
      ((4 * (1 + 2 * Complex.I * (t : ℂ)) / (1 + 4 * (x : ℂ) ^ 2 + 4 * (t : ℂ) ^ 2) - 1) *
        Complex.exp (Complex.I * (t : ℂ))) := by
  have htheta : thetaParam 1 0 = Real.pi / 2 := by rw [thetaParam_def]; norm_num
  have ha : ampParam 1 0 = 1 := by simp [ampParam_def, htheta]
  have hk : waveNumParam 1 0 = 0 := by simp [waveNumParam_def, htheta]
  have hfreq : cwFrequency (ampParam 1) (waveNumParam 1) 0 = -1 := by
    rw [cwFrequency_def, hk]; simp [ha]
  have hexp : Complex.exp (Complex.I * (cwPhase (waveNumParam 1 0)
        (cwFrequency (ampParam 1) (waveNumParam 1) 0) x t : ℂ) -
        2 * Complex.I * (thetaParam 1 0 : ℂ)) = -Complex.exp (Complex.I * (t : ℂ)) := by
    rw [cwPhase_def, hk, hfreq, htheta, show Complex.I * ((0 * x - -1 * t : ℝ) : ℂ) -
        2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * (t : ℂ) - (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have hden0 : (x : ℂ) ^ 2 + (t : ℂ) ^ 2 + 1 / 4 ≠ 0 := by
    rw [show (x : ℂ) ^ 2 + (t : ℂ) ^ 2 + 1 / 4 = ((x ^ 2 + t ^ 2 + 1 / 4 : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hden1 : 1 + 4 * (x : ℂ) ^ 2 + 4 * (t : ℂ) ^ 2 ≠ 0 := by
    rw [show 1 + 4 * (x : ℂ) ^ 2 + 4 * (t : ℂ) ^ 2 = ((1 + 4 * x ^ 2 + 4 * t ^ 2 : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [rwOne_def, hexp, ha, hk]; push_cast
  have hfac : (1 + Complex.I * ((2 * (0 * (x : ℂ) - (t : ℂ)) + Complex.I) /
      ((x : ℂ) ^ 2 + (t : ℂ) ^ 2 + 1 / 4))) * (-Complex.exp (Complex.I * (t : ℂ))) =
      (4 * (1 + 2 * Complex.I * (t : ℂ)) / (1 + 4 * (x : ℂ) ^ 2 + 4 * (t : ℂ) ^ 2) - 1) *
        Complex.exp (Complex.I * (t : ℂ)) := by
    field_simp [hden0, hden1]; ring_nf; rw [Complex.I_sq]; ring
  simpa [div_one, one_div] using hfac

/-! ### 2. Hump and Dip Classification for $(n,1)$-RW -/

private def profileRatio (b y w : ℝ) : ℝ :=
  ((y ^ 2 + w ^ 2 + b - 1) ^ 2 + 4 * y ^ 2) / (y ^ 2 + w ^ 2 + b) ^ 2

/-- Exact normalized squared-amplitude formula for `rwOne` in rotated coordinates
$y = k_j x - t$ and $w = x + k_j t$ with $b = a_j^2 / 4$. -/
theorem rwOne_norm_sq_div_amp_sq (n : ℕ) (j : Fin n) (x t : ℝ) :
    ‖rwOne n j x t‖ ^ 2 / (ampParam n j) ^ 2 =
      let y := waveNumParam n j * x - t
      let w := x + waveNumParam n j * t
      let b := (ampParam n j) ^ 2 / 4
      ((y ^ 2 + w ^ 2 + b - 1) ^ 2 + 4 * y ^ 2) / (y ^ 2 + w ^ 2 + b) ^ 2 := by
  dsimp only
  let y := waveNumParam n j * x - t; let w := x + waveNumParam n j * t
  let b := (ampParam n j) ^ 2 / 4; let D : ℝ := x ^ 2 + t ^ 2 + 1 / 4
  have ha_pos := ampParam_pos n j
  have ha2 : (ampParam n j) ^ 2 = (waveNumParam n j) ^ 2 + 1 := by
    linarith [ampParam_sq_sub_waveNumParam_sq n j]
  have hden : (ampParam n j) ^ 2 * D = y ^ 2 + w ^ 2 + b := by
    dsimp only [y, w, b, D]; rw [ha2]; ring
  have hden_pos : 0 < y ^ 2 + w ^ 2 + b := by
    have : 0 < b := by dsimp only [b]; positivity
    have : 0 ≤ y ^ 2 + w ^ 2 := by positivity
    linarith
  have haC : (ampParam n j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp only [D]; positivity)
  have hdenC : ((y ^ 2 + w ^ 2 + b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  rw [rwOne_def, norm_mul, rwOne_phase_norm, mul_one, ← Complex.normSq_eq_norm_sq]
  have heq : (ampParam n j : ℂ) + (Complex.I / (ampParam n j : ℂ)) *
      ((2 * ((waveNumParam n j : ℂ) * (x : ℂ) - (t : ℂ)) + Complex.I) / (D : ℂ)) =
      (ampParam n j : ℂ) *
        ((((y ^ 2 + w ^ 2 + b - 1 : ℝ) : ℂ) + Complex.I * ((2 * y : ℝ) : ℂ)) /
          ((y ^ 2 + w ^ 2 + b : ℝ) : ℂ)) := by
    field_simp [haC, hDC, hdenC]
    rw [show ((y ^ 2 + w ^ 2 + b : ℝ) : ℂ) = ((ampParam n j : ℂ) ^ 2) * (D : ℂ) from by
      rw [← hden]; push_cast; ring]
    dsimp only [D, y, w, b]; push_cast
    rw [show (ampParam n j : ℂ) ^ 2 = (waveNumParam n j : ℂ) ^ 2 + 1 from by exact_mod_cast ha2]
    ring_nf; rw [Complex.I_sq]; ring
  rw [heq, map_mul, Complex.normSq_ofReal, ← sq,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 ha_pos.ne'),
    Complex.normSq_div, Complex.normSq_ofReal, ← sq, normSq_ofReal_add_I_mul]; ring

private lemma sin_thetaParam_le_sin_iff (n : ℕ) (j : Fin n) {α : ℝ}
    (ha0 : 0 ≤ α) (ha2 : α ≤ Real.pi / 2) :
    Real.sin (thetaParam n j) ≤ Real.sin α ↔
      thetaParam n j ≤ α ∨ Real.pi - α ≤ thetaParam n j := by
  have hα : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], ha2⟩
  by_cases h : thetaParam n j ≤ Real.pi / 2
  · have hm : thetaParam n j ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [thetaParam_pos n j], h⟩
    rw [Real.strictMonoOn_sin.le_iff_le hm hα]; constructor
    · exact Or.inl
    · rintro (h1 | h1) <;> [exact h1; linarith]
  · push Not at h
    have hr : thetaParam n j.rev ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [thetaParam_pos n j.rev], by rw [thetaParam_rev]; linarith⟩
    rw [← Real.sin_pi_sub (thetaParam n j), ← thetaParam_rev,
      Real.strictMonoOn_sin.le_iff_le hr hα, thetaParam_rev]
    constructor <;> [exact fun h1 ↦ Or.inr (by linarith); rintro (h1 | h1) <;> linarith]

private lemma sin_le_sin_thetaParam_iff (n : ℕ) (j : Fin n) {α : ℝ}
    (ha0 : 0 ≤ α) (ha2 : α ≤ Real.pi / 2) :
    Real.sin α ≤ Real.sin (thetaParam n j) ↔
      α ≤ thetaParam n j ∧ thetaParam n j ≤ Real.pi - α := by
  have hα : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], ha2⟩
  by_cases h : thetaParam n j ≤ Real.pi / 2
  · have hm : thetaParam n j ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [thetaParam_pos n j], h⟩
    rw [Real.strictMonoOn_sin.le_iff_le hα hm]; exact ⟨fun h1 ↦ ⟨h1, by linarith⟩, And.left⟩
  · push Not at h
    have hr : thetaParam n j.rev ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [thetaParam_pos n j.rev], by rw [thetaParam_rev]; linarith⟩
    rw [← Real.sin_pi_sub (thetaParam n j), ← thetaParam_rev,
      Real.strictMonoOn_sin.le_iff_le hα hr, thetaParam_rev]
    exact ⟨fun h1 ↦ ⟨by linarith, by linarith⟩, fun ⟨_, h2⟩ ↦ by linarith⟩

/-- Index interval equivalence for the outer regime $\sin \theta_j \le 1/2$. -/
theorem sin_thetaParam_le_half_iff (n : ℕ) (j : Fin n) :
    Real.sin (thetaParam n j) ≤ 1 / 2 ↔
      (j.val + 1 : ℝ) ≤ (n + 1 : ℝ) / 6 ∨ 5 * (n + 1 : ℝ) / 6 ≤ (j.val + 1 : ℝ) := by
  have hpi := Real.pi_pos; have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Real.sin_pi_div_six, sin_thetaParam_le_sin_iff n j (by positivity) (by linarith),
    thetaParam_def, div_le_iff₀ hn1, le_div_iff₀ hn1]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> nlinarith

/-- Index interval equivalence for the middle regime $\sqrt{3}/2 \le \sin \theta_j$. -/
theorem sqrt_three_div_two_le_sin_thetaParam_iff (n : ℕ) (j : Fin n) :
    Real.sqrt 3 / 2 ≤ Real.sin (thetaParam n j) ↔
      (n + 1 : ℝ) / 3 ≤ (j.val + 1 : ℝ) ∧ (j.val + 1 : ℝ) ≤ 2 * (n + 1 : ℝ) / 3 := by
  have hpi := Real.pi_pos; have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Real.sin_pi_div_three, sin_le_sin_thetaParam_iff n j (by positivity) (by linarith),
    thetaParam_def, le_div_iff₀ hn1, div_le_iff₀ hn1]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩

/-- Index interval equivalence for the intermediate regime $1/2 < \sin \theta_j < \sqrt{3}/2$. -/
theorem sin_thetaParam_mem_Ioo_iff (n : ℕ) (j : Fin n) :
    (1 / 2 < Real.sin (thetaParam n j) ∧ Real.sin (thetaParam n j) < Real.sqrt 3 / 2) ↔
      (((n + 1 : ℝ) / 6 < (j.val + 1 : ℝ) ∧ (j.val + 1 : ℝ) < (n + 1 : ℝ) / 3) ∨
        (2 * (n + 1 : ℝ) / 3 < (j.val + 1 : ℝ) ∧ (j.val + 1 : ℝ) < 5 * (n + 1 : ℝ) / 6)) := by
  rw [← not_le, ← not_le, sin_thetaParam_le_half_iff, sqrt_three_div_two_le_sin_thetaParam_iff,
    not_or, not_and_or, not_le, not_le, not_le, not_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩ <;> [left; right] <;> exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨⟨by linarith, by linarith⟩, ?_⟩ <;> [left; right] <;>
      linarith

/-- The two-hump / one-dip regime $\sin\theta_j \le 1/2$ occurs if and only if $n \ge 5$. -/
theorem five_le_iff_exists_two_humps_one_dip (n : ℕ) :
    5 ≤ n ↔ ∃ j : Fin n,
      (j.val + 1 : ℝ) ≤ (n + 1 : ℝ) / 6 ∨ 5 * (n + 1 : ℝ) / 6 ≤ (j.val + 1 : ℝ) := by
  constructor
  · intro hn; refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
    simp only [CharP.cast_eq_zero, zero_add]
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · rintro ⟨j, h | h⟩
    · have : (j.val + 1) * 6 ≤ n + 1 := by
        exact_mod_cast (by push_cast; linarith : ((j.val + 1 : ℕ) : ℝ) * 6 ≤ ((n + 1 : ℕ) : ℝ))
      omega
    · have : 5 * (n + 1) ≤ 6 * (j.val + 1) := by
        exact_mod_cast (by push_cast; linarith :
          5 * ((n + 1 : ℕ) : ℝ) ≤ 6 * ((j.val + 1 : ℕ) : ℝ))
      have hj := j.isLt; omega

/-- Set of global maximizers of $|q_j(x,t)|$ over $(x,t) \in \mathbb{R}^2$ for `rwOne n j`. -/
def rwOneGlobalMaxSet (n : ℕ) (j : Fin n) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∀ q : ℝ × ℝ, ‖rwOne n j q.1 q.2‖ ≤ ‖rwOne n j p.1 p.2‖}

/-- Definitional unfolding of `rwOneGlobalMaxSet`. -/
lemma rwOneGlobalMaxSet_def (n : ℕ) (j : Fin n) : rwOneGlobalMaxSet n j =
    {p : ℝ × ℝ | ∀ q : ℝ × ℝ, ‖rwOne n j q.1 q.2‖ ≤ ‖rwOne n j p.1 p.2‖} := by
  unfold rwOneGlobalMaxSet; rfl

/-- Set of global minimizers of $|q_j(x,t)|$ over $(x,t) \in \mathbb{R}^2$ for `rwOne n j`. -/
def rwOneGlobalMinSet (n : ℕ) (j : Fin n) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∀ q : ℝ × ℝ, ‖rwOne n j p.1 p.2‖ ≤ ‖rwOne n j q.1 q.2‖}

/-- Definitional unfolding of `rwOneGlobalMinSet`. -/
lemma rwOneGlobalMinSet_def (n : ℕ) (j : Fin n) : rwOneGlobalMinSet n j =
    {p : ℝ × ℝ | ∀ q : ℝ × ℝ, ‖rwOne n j p.1 p.2‖ ≤ ‖rwOne n j q.1 q.2‖} := by
  unfold rwOneGlobalMinSet; rfl

private lemma coord_eq_iff (n : ℕ) (j : Fin n) (x t y w : ℝ) :
    (waveNumParam n j * x - t = y ∧ x + waveNumParam n j * t = w) ↔
      (x = (waveNumParam n j * y + w) / (ampParam n j) ^ 2 ∧
        t = (waveNumParam n j * w - y) / (ampParam n j) ^ 2) := by
  have ha2 : (ampParam n j) ^ 2 = (waveNumParam n j) ^ 2 + 1 := by
    linarith [ampParam_sq_sub_waveNumParam_sq n j]
  have ha0 : ampParam n j ≠ 0 := (ampParam_pos n j).ne'
  have ha2_ne : (ampParam n j) ^ 2 ≠ 0 := pow_ne_zero 2 ha0
  constructor
  · rintro ⟨hy, hw⟩; subst hy hw
    constructor <;> rw [eq_div_iff ha2_ne] <;>
      [linear_combination x * ha2; linear_combination t * ha2]
  · rintro ⟨hx, ht⟩; subst hx ht
    constructor <;> [field_simp [ha0]; field_simp [ha0]] <;>
      [linear_combination -y * ha2; linear_combination -w * ha2]

private lemma coord_pair_ne_zero (n : ℕ) (j : Fin n) {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    (waveNumParam n j * p.1 - p.2, p.1 + waveNumParam n j * p.2) ≠ (0, 0) := fun h ↦ hp (by
  obtain ⟨hx, ht⟩ := (coord_eq_iff n j p.1 p.2 0 0).mp (Prod.ext_iff.mp h)
  simp only [mul_zero, add_zero, sub_self, zero_div] at hx ht; exact Prod.ext hx ht)

private lemma rwOne_norm_le_iff (n : ℕ) (j : Fin n) (p q : ℝ × ℝ) :
    ‖rwOne n j p.1 p.2‖ ≤ ‖rwOne n j q.1 q.2‖ ↔
      profileRatio ((ampParam n j) ^ 2 / 4)
          (waveNumParam n j * p.1 - p.2) (p.1 + waveNumParam n j * p.2) ≤
        profileRatio ((ampParam n j) ^ 2 / 4)
          (waveNumParam n j * q.1 - q.2) (q.1 + waveNumParam n j * q.2) := by
  have ha2 : 0 < (ampParam n j) ^ 2 := sq_pos_of_pos (ampParam_pos n j)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← div_le_div_iff_of_pos_right ha2,
    rwOne_norm_sq_div_amp_sq, rwOne_norm_sq_div_amp_sq]; rfl

private lemma mem_rwOneGlobalMaxSet_iff (n : ℕ) (j : Fin n) (p : ℝ × ℝ) :
    p ∈ rwOneGlobalMaxSet n j ↔
      ∀ y w : ℝ, profileRatio ((ampParam n j) ^ 2 / 4) y w ≤
        profileRatio ((ampParam n j) ^ 2 / 4)
          (waveNumParam n j * p.1 - p.2) (p.1 + waveNumParam n j * p.2) := by
  rw [rwOneGlobalMaxSet_def, Set.mem_ofPred_eq]; constructor
  · intro hp y w
    let q : ℝ × ℝ := ((waveNumParam n j * y + w) / (ampParam n j) ^ 2,
      (waveNumParam n j * w - y) / (ampParam n j) ^ 2)
    have hq := (coord_eq_iff n j q.1 q.2 y w).mpr ⟨rfl, rfl⟩
    have hle := (rwOne_norm_le_iff n j q p).mp (hp q)
    rwa [hq.1, hq.2] at hle
  · intro hp q; exact (rwOne_norm_le_iff n j q p).mpr (hp _ _)

private lemma mem_rwOneGlobalMinSet_iff (n : ℕ) (j : Fin n) (p : ℝ × ℝ) :
    p ∈ rwOneGlobalMinSet n j ↔
      ∀ y w : ℝ, profileRatio ((ampParam n j) ^ 2 / 4)
          (waveNumParam n j * p.1 - p.2) (p.1 + waveNumParam n j * p.2) ≤
        profileRatio ((ampParam n j) ^ 2 / 4) y w := by
  rw [rwOneGlobalMinSet_def, Set.mem_ofPred_eq]; constructor
  · intro hp y w
    let q : ℝ × ℝ := ((waveNumParam n j * y + w) / (ampParam n j) ^ 2,
      (waveNumParam n j * w - y) / (ampParam n j) ^ 2)
    have hq := (coord_eq_iff n j q.1 q.2 y w).mpr ⟨rfl, rfl⟩
    have hle := (rwOne_norm_le_iff n j p q).mp (hp q)
    rwa [hq.1, hq.2] at hle
  · intro hp q; exact (rwOne_norm_le_iff n j p q).mpr (hp _ _)

private lemma b_bounds (n : ℕ) (j : Fin n) :
    (1 / 4 : ℝ) ≤ (ampParam n j) ^ 2 / 4 ∧
      (Real.sin (thetaParam n j) < Real.sqrt 3 / 2 → 1 / 3 < (ampParam n j) ^ 2 / 4) ∧
      (Real.sqrt 3 / 2 ≤ Real.sin (thetaParam n j) → (ampParam n j) ^ 2 / 4 ≤ 1 / 3) ∧
      (Real.sin (thetaParam n j) ≤ 1 / 2 → 1 ≤ (ampParam n j) ^ 2 / 4) ∧
      (1 / 2 < Real.sin (thetaParam n j) → (ampParam n j) ^ 2 / 4 < 1) := by
  have hs_pos := sin_thetaParam_pos n j; have hs_le1 := Real.sin_le_one (thetaParam n j)
  have hs2_pos : 0 < (Real.sin (thetaParam n j)) ^ 2 := sq_pos_of_pos hs_pos
  have ha2 : (ampParam n j) ^ 2 = (Real.sin (thetaParam n j) ^ 2)⁻¹ := by
    rw [ampParam_def, one_div, inv_pow]
  rw [ha2]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := (one_le_inv₀ hs2_pos).mpr (by nlinarith : Real.sin (thetaParam n j) ^ 2 ≤ 1)
    linarith
  · intro hlt
    have hsq : Real.sin (thetaParam n j) ^ 2 < 3 / 4 := by
      have : Real.sin (thetaParam n j) ^ 2 < (Real.sqrt 3 / 2) ^ 2 := sq_lt_sq' (by linarith) hlt
      rwa [div_pow, Real.sq_sqrt (by norm_num), show (2 : ℝ) ^ 2 = 4 by norm_num] at this
    have := inv_strictAnti₀ hs2_pos hsq; norm_num at this; linarith
  · intro hge
    have hsq : 3 / 4 ≤ Real.sin (thetaParam n j) ^ 2 := by
      have : (Real.sqrt 3 / 2) ^ 2 ≤ Real.sin (thetaParam n j) ^ 2 := by
        nlinarith [Real.sqrt_nonneg 3]
      rwa [div_pow, Real.sq_sqrt (by norm_num), show (2 : ℝ) ^ 2 = 4 by norm_num] at this
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hsq; norm_num at this; linarith
  · intro hle
    have := inv_anti₀ hs2_pos (by nlinarith : Real.sin (thetaParam n j) ^ 2 ≤ 1 / 4)
    norm_num at this; linarith
  · intro hgt
    have := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 4)
      (by nlinarith : 1 / 4 < Real.sin (thetaParam n j) ^ 2)
    norm_num at this; linarith

private lemma profileRatio_max_of_gt_third {b : ℝ} (hb : 1 / 3 < b) :
    let M : ℝ := 1 + 1 / (4 * b - 1)
    (∀ y w : ℝ, profileRatio b y w ≤ M) ∧
      (∀ y w : ℝ, profileRatio b y w = M ↔ y ^ 2 = 3 * b - 1 ∧ w = 0) ∧ 1 < M := by
  intro M
  have h4b : 0 < 4 * b - 1 := by linarith
  have heval : ∀ y w : ℝ, M - profileRatio b y w =
      let u := y ^ 2 + w ^ 2 + b
      (4 * b - 1) * (1 / (4 * b - 1) - 1 / u) ^ 2 + 4 * w ^ 2 / u ^ 2 := fun y w ↦ by
    dsimp only [M, profileRatio]; have hu : 0 < y ^ 2 + w ^ 2 + b := by positivity
    field_simp [h4b.ne', hu.ne']; ring
  refine ⟨fun y w ↦ ?_, fun y w ↦ ?_, by dsimp only [M]; linarith [one_div_pos.mpr h4b]⟩
  · have h := heval y w
    have hu : 0 ≤ (4 * b - 1) * (1 / (4 * b - 1) - 1 / (y ^ 2 + w ^ 2 + b)) ^ 2 +
        4 * w ^ 2 / (y ^ 2 + w ^ 2 + b) ^ 2 := by positivity
    linarith
  · constructor
    · intro hM; have h := heval y w; rw [hM, sub_self] at h
      have hu : 0 < y ^ 2 + w ^ 2 + b := by positivity
      have ht1 : 0 ≤ (4 * b - 1) * (1 / (4 * b - 1) - 1 / (y ^ 2 + w ^ 2 + b)) ^ 2 := by
        positivity
      have ht2 : 0 ≤ 4 * w ^ 2 / (y ^ 2 + w ^ 2 + b) ^ 2 := by positivity
      have hw0 : w = 0 := by
        have hz : 4 * w ^ 2 / (y ^ 2 + w ^ 2 + b) ^ 2 = 0 := by linarith
        rcases div_eq_zero_iff.mp hz with h1 | h2
        · exact sq_eq_zero_iff.mp (by linarith)
        · exact absurd (sq_eq_zero_iff.mp h2) hu.ne'
      have hz1 : (4 * b - 1) * (1 / (4 * b - 1) - 1 / (y ^ 2 + w ^ 2 + b)) ^ 2 = 0 := by
        linarith
      have hinveq : (4 * b - 1)⁻¹ = (y ^ 2 + w ^ 2 + b)⁻¹ := by
        simpa [one_div] using sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left
          h4b.ne'))
      have hueq := (inv_inj.mp hinveq).symm; rw [hw0] at hueq; exact ⟨by linarith, hw0⟩
    · rintro ⟨hy, hw⟩; have h := heval y w; dsimp only at h
      rw [hy, hw, zero_pow two_ne_zero, add_zero, show 3 * b - 1 + b = 4 * b - 1 by ring,
        sub_self, zero_pow two_ne_zero] at h
      rw [hw]; simp only [mul_zero, zero_div, add_zero] at h; linarith

private lemma profileRatio_max_of_le_third {b : ℝ} (hb1 : 1 / 4 ≤ b) (hb2 : b ≤ 1 / 3) :
    (∀ y w : ℝ, (y, w) ≠ (0, 0) → profileRatio b y w < profileRatio b 0 0) ∧
      1 < profileRatio b 0 0 := by
  have hb_pos : 0 < b := by linarith
  have h0 : profileRatio b 0 0 = (1 - 1 / b) ^ 2 := by
    dsimp only [profileRatio]; field_simp [hb_pos.ne']; ring
  refine ⟨fun y w hp ↦ ?_, ?_⟩
  · have hyw : 0 < y ^ 2 + w ^ 2 := by
      by_contra hle; push Not at hle
      exact hp (Prod.ext
        (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg w]) (sq_nonneg y)))
        (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg y]) (sq_nonneg w))))
    let u := y ^ 2 + w ^ 2 + b; have hu_gt : b < u := by dsimp only [u]; linarith
    have hu_pos : 0 < u := hb_pos.trans hu_gt
    have hdiff : 0 < 1 / b - 1 / u := sub_pos.mpr (one_div_lt_one_div_of_lt hb_pos hu_gt)
    have hfac : 0 < 2 + (1 - 4 * b) * (1 / b + 1 / u) := by
      have hinv : 1 / u < 1 / b := one_div_lt_one_div_of_lt hb_pos hu_gt
      rcases eq_or_lt_of_le (show 1 ≤ 4 * b by linarith) with h4 | h4
      · rw [← h4]; norm_num
      · have hm := mul_lt_mul_of_neg_left (by linarith [show 2 / b = 1 / b + 1 / b by ring] :
            1 / b + 1 / u < 2 / b) (by linarith : 1 - 4 * b < 0)
        have h2b : 0 ≤ 2 + (1 - 4 * b) * (2 / b) := by
          rw [show 2 + (1 - 4 * b) * (2 / b) = 2 * (1 - 3 * b) / b by
            field_simp [hb_pos.ne']; ring]; exact div_nonneg (by linarith) hb_pos.le
        linarith
    have heval : profileRatio b 0 0 - profileRatio b y w =
        (1 / b - 1 / u) * (2 + (1 - 4 * b) * (1 / b + 1 / u)) + 4 * w ^ 2 / u ^ 2 := by
      rw [h0]; dsimp only [profileRatio, u]; field_simp [hb_pos.ne', hu_pos.ne']; ring
    have hw_nn : 0 ≤ 4 * w ^ 2 / u ^ 2 := by positivity
    linarith [add_pos_of_pos_of_nonneg (mul_pos hdiff hfac) hw_nn]
  · rw [h0]; have : 3 ≤ 1 / b := (le_div_iff₀ hb_pos).mpr (by linarith); nlinarith

private lemma profileRatio_min_of_one_le {b : ℝ} (hb : 1 ≤ b) :
    (∀ y w : ℝ, (y, w) ≠ (0, 0) → profileRatio b 0 0 < profileRatio b y w) ∧
      profileRatio b 0 0 < 1 := by
  have hb_pos : 0 < b := by linarith
  have h0 : profileRatio b 0 0 = (1 - 1 / b) ^ 2 := by
    dsimp only [profileRatio]; field_simp [hb_pos.ne']; ring
  refine ⟨fun y w hp ↦ ?_, ?_⟩
  · have hyw : 0 < y ^ 2 + w ^ 2 := by
      by_contra hle; push Not at hle
      exact hp (Prod.ext
        (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg w]) (sq_nonneg y)))
        (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg y]) (sq_nonneg w))))
    let u := y ^ 2 + w ^ 2 + b; have hu_gt : b < u := by dsimp only [u]; linarith
    have hu_pos : 0 < u := hb_pos.trans hu_gt
    have h1u : 1 / u < 1 / b := one_div_lt_one_div_of_lt hb_pos hu_gt
    have hnn : 0 ≤ 1 - 1 / b := sub_nonneg.mpr (div_le_one_of_le₀ hb hb_pos.le)
    have hsq : (1 - 1 / b) ^ 2 < (1 - 1 / u) ^ 2 := by nlinarith
    have h1u_eq : (1 - 1 / u) ^ 2 = (u - 1) ^ 2 / u ^ 2 := by field_simp [hu_pos.ne']
    have hle : (u - 1) ^ 2 / u ^ 2 ≤ profileRatio b y w := by
      dsimp only [profileRatio, u]; exact div_le_div_of_nonneg_right (by linarith [sq_nonneg y])
        (sq_nonneg _)
    linarith [h0]
  · rw [h0]; have := one_div_pos.mpr hb_pos; have := div_le_one_of_le₀ hb hb_pos.le; nlinarith

private lemma profileRatio_min_of_lt_one {b : ℝ} (hb0 : 0 < b) :
    (∀ y w : ℝ, 0 ≤ profileRatio b y w) ∧
      (∀ y w : ℝ, profileRatio b y w = 0 ↔ y = 0 ∧ w ^ 2 = 1 - b) := by
  refine ⟨fun y w ↦ by dsimp only [profileRatio]; positivity, fun y w ↦ ?_⟩
  have hu : 0 < y ^ 2 + w ^ 2 + b := by positivity
  dsimp only [profileRatio]; rw [div_eq_zero_iff]; constructor
  · rintro (hnum | hden)
    · have hy : y = 0 := sq_eq_zero_iff.mp (le_antisymm
        (by linarith [sq_nonneg (y ^ 2 + w ^ 2 + b - 1)]) (sq_nonneg y))
      have hu1 : y ^ 2 + w ^ 2 + b - 1 = 0 := sq_eq_zero_iff.mp (le_antisymm
        (by linarith [sq_nonneg y]) (sq_nonneg _))
      rw [hy, zero_pow two_ne_zero, zero_add] at hu1; exact ⟨hy, by linarith⟩
    · exact absurd (sq_eq_zero_iff.mp hden) hu.ne'
  · rintro ⟨hy, hw⟩; left; rw [hy, hw]; ring

private lemma rwOneGlobalMaxSet_of_sin_lt (n : ℕ) (j : Fin n)
    (hlt : Real.sin (thetaParam n j) < Real.sqrt 3 / 2) :
    (rwOneGlobalMaxSet n j).ncard = 2 ∧
      ∀ p ∈ rwOneGlobalMaxSet n j, ampParam n j < ‖rwOne n j p.1 p.2‖ := by
  let a := ampParam n j; let k := waveNumParam n j; let b := a ^ 2 / 4
  have hb := (b_bounds n j).2.1 hlt; have h3b : 0 < 3 * b - 1 := by dsimp only [b]; linarith
  obtain ⟨hM_le, hM_iff, hM_gt⟩ := profileRatio_max_of_gt_third hb
  let s : ℝ := Real.sqrt (3 * b - 1) / a ^ 2
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos (ampParam_pos n j)
  have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr h3b) ha2_pos
  let p0 : ℝ × ℝ := (k * s, -s)
  have hp0_c := (coord_eq_iff n j p0.1 p0.2 (Real.sqrt (3 * b - 1)) 0).mpr
    ⟨by dsimp only [p0, s, a, k]; ring, by dsimp only [p0, s, a, k]; ring⟩
  have hmp0_c := (coord_eq_iff n j (-p0).1 (-p0).2 (-Real.sqrt (3 * b - 1)) 0).mpr
    ⟨by simp only [p0, s, a, k, Prod.fst_neg]; ring,
      by simp only [p0, s, a, k, Prod.snd_neg]; ring⟩
  have hset : rwOneGlobalMaxSet n j = {p0, -p0} := by
    ext p; rw [mem_rwOneGlobalMaxSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · intro hp
      have hge : 1 + 1 / (4 * b - 1) ≤ profileRatio b (k * p.1 - p.2) (p.1 + k * p.2) := by
        have h0 := hp (Real.sqrt (3 * b - 1)) 0
        rwa [(hM_iff (Real.sqrt (3 * b - 1)) 0).mpr ⟨Real.sq_sqrt h3b.le, rfl⟩] at h0
      obtain ⟨hy, hw⟩ := (hM_iff (k * p.1 - p.2) (p.1 + k * p.2)).mp (le_antisymm (hM_le _ _) hge)
      rw [← Real.sq_sqrt h3b.le] at hy
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with hy1 | hy1
      · left; obtain ⟨hx, ht⟩ := (coord_eq_iff n j p.1 p.2 (Real.sqrt (3 * b - 1)) 0).mp ⟨hy1, hw⟩
        exact Prod.ext (by rw [hx]; dsimp only [p0, s, a, k]; ring)
          (by rw [ht]; dsimp only [p0, s, a, k]; ring)
      · right
        obtain ⟨hx, ht⟩ := (coord_eq_iff n j p.1 p.2 (-Real.sqrt (3 * b - 1)) 0).mp ⟨hy1, hw⟩
        exact Prod.ext (by rw [hx]; simp only [p0, s, a, k, Prod.fst_neg]; ring)
          (by rw [ht]; simp only [p0, s, a, k, Prod.snd_neg]; ring)
    · rintro (rfl | rfl) y w
      · rw [hp0_c.1, hp0_c.2, (hM_iff _ _).mpr ⟨Real.sq_sqrt h3b.le, rfl⟩]; exact hM_le y w
      · rw [hmp0_c.1, hmp0_c.2, (hM_iff _ _).mpr ⟨by rw [neg_sq, Real.sq_sqrt h3b.le], rfl⟩]
        exact hM_le y w
  have hne : p0 ≠ -p0 := fun h ↦ by have h2 := congrArg Prod.snd h; simp [p0] at h2; linarith
  refine ⟨by rw [hset, Set.ncard_pair hne], fun p hp ↦ ?_⟩
  have hp0 := (mem_rwOneGlobalMaxSet_iff n j p).mp hp (Real.sqrt (3 * b - 1)) 0
  rw [(hM_iff _ _).mpr ⟨Real.sq_sqrt h3b.le, rfl⟩] at hp0
  have hratio : 1 < ‖rwOne n j p.1 p.2‖ ^ 2 / a ^ 2 := by
    rw [rwOne_norm_sq_div_amp_sq]; exact hM_gt.trans_le hp0
  have hsq : a ^ 2 < ‖rwOne n j p.1 p.2‖ ^ 2 := (one_lt_div ha2_pos).mp hratio
  dsimp only [a] at hsq; nlinarith [norm_nonneg (rwOne n j p.1 p.2)]

private lemma rwOneGlobalMaxSet_of_sin_ge (n : ℕ) (j : Fin n)
    (hge : Real.sqrt 3 / 2 ≤ Real.sin (thetaParam n j)) :
    rwOneGlobalMaxSet n j = {(0, 0)} ∧
      (rwOneGlobalMaxSet n j).ncard = 1 ∧ ampParam n j < ‖rwOne n j 0 0‖ := by
  let a := ampParam n j; have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos (ampParam_pos n j)
  obtain ⟨hstrict, h1lt⟩ :=
    profileRatio_max_of_le_third (b_bounds n j).1 ((b_bounds n j).2.2.1 hge)
  have hset : rwOneGlobalMaxSet n j = {(0, 0)} := by
    ext p; rw [mem_rwOneGlobalMaxSet_iff, Set.mem_singleton_iff]; constructor
    · intro hp; by_contra hne; linarith [hp 0 0, hstrict _ _ (coord_pair_ne_zero n j hne)]
    · rintro rfl y w; simp only [mul_zero, sub_zero, add_zero]
      by_cases h0 : (y, w) = (0, 0)
      · rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩; rfl
      · exact (hstrict y w h0).le
  refine ⟨hset, by rw [hset, Set.ncard_singleton], ?_⟩
  dsimp only [profileRatio] at h1lt
  have hsq : a ^ 2 < ‖rwOne n j 0 0‖ ^ 2 :=
    (one_lt_div ha2_pos).mp (by rw [rwOne_norm_sq_div_amp_sq]; simpa using h1lt)
  dsimp only [a] at hsq; nlinarith [norm_nonneg (rwOne n j 0 0)]

private lemma rwOneGlobalMinSet_of_sin_le (n : ℕ) (j : Fin n)
    (hle : Real.sin (thetaParam n j) ≤ 1 / 2) :
    rwOneGlobalMinSet n j = {(0, 0)} ∧
      (rwOneGlobalMinSet n j).ncard = 1 ∧ ‖rwOne n j 0 0‖ < ampParam n j := by
  let a := ampParam n j; have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos (ampParam_pos n j)
  obtain ⟨hstrict, hlt1⟩ := profileRatio_min_of_one_le ((b_bounds n j).2.2.2.1 hle)
  have hset : rwOneGlobalMinSet n j = {(0, 0)} := by
    ext p; rw [mem_rwOneGlobalMinSet_iff, Set.mem_singleton_iff]; constructor
    · intro hp; by_contra hne; linarith [hp 0 0, hstrict _ _ (coord_pair_ne_zero n j hne)]
    · rintro rfl y w; simp only [mul_zero, sub_zero, add_zero]
      by_cases h0 : (y, w) = (0, 0)
      · rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩; rfl
      · exact (hstrict y w h0).le
  refine ⟨hset, by rw [hset, Set.ncard_singleton], ?_⟩
  dsimp only [profileRatio] at hlt1
  have hsq : ‖rwOne n j 0 0‖ ^ 2 < a ^ 2 :=
    (div_lt_one ha2_pos).mp (by rw [rwOne_norm_sq_div_amp_sq]; simpa using hlt1)
  dsimp only [a] at hsq; nlinarith [norm_nonneg (rwOne n j 0 0), (ampParam_pos n j).le]

private lemma rwOneGlobalMinSet_of_sin_gt (n : ℕ) (j : Fin n)
    (hgt : 1 / 2 < Real.sin (thetaParam n j)) :
    (rwOneGlobalMinSet n j).ncard = 2 ∧
      ∀ p ∈ rwOneGlobalMinSet n j, rwOne n j p.1 p.2 = 0 := by
  let a := ampParam n j; let k := waveNumParam n j; let b := a ^ 2 / 4
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos (ampParam_pos n j)
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hb_lt1 : b < 1 := (b_bounds n j).2.2.2.2 hgt; have h1b : 0 < 1 - b := by linarith
  obtain ⟨hnn, hzero_iff⟩ := profileRatio_min_of_lt_one hb_pos
  let r0 : ℝ := Real.sqrt (1 - b) / a ^ 2
  have hr0_pos : 0 < r0 := div_pos (Real.sqrt_pos.mpr h1b) ha2_pos
  let q0 : ℝ × ℝ := (r0, k * r0)
  have hq0_c := (coord_eq_iff n j q0.1 q0.2 0 (Real.sqrt (1 - b))).mpr
    ⟨by dsimp only [q0, r0, a, k]; ring, by dsimp only [q0, r0, a, k]; ring⟩
  have hmq0_c := (coord_eq_iff n j (-q0).1 (-q0).2 0 (-Real.sqrt (1 - b))).mpr
    ⟨by simp only [q0, r0, a, k, Prod.fst_neg]; ring,
      by simp only [q0, r0, a, k, Prod.snd_neg]; ring⟩
  have hset : rwOneGlobalMinSet n j = {q0, -q0} := by
    ext p; rw [mem_rwOneGlobalMinSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · intro hp
      have hle0 : profileRatio b (k * p.1 - p.2) (p.1 + k * p.2) ≤ 0 := by
        have h0 := hp 0 (Real.sqrt (1 - b))
        rwa [(hzero_iff 0 (Real.sqrt (1 - b))).mpr ⟨rfl, Real.sq_sqrt h1b.le⟩] at h0
      obtain ⟨hy, hw⟩ :=
        (hzero_iff (k * p.1 - p.2) (p.1 + k * p.2)).mp (le_antisymm hle0 (hnn _ _))
      rw [← Real.sq_sqrt h1b.le] at hw
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with hw1 | hw1
      · left; obtain ⟨hx, ht⟩ := (coord_eq_iff n j p.1 p.2 0 (Real.sqrt (1 - b))).mp ⟨hy, hw1⟩
        exact Prod.ext (by rw [hx]; dsimp only [q0, r0, a, k]; ring)
          (by rw [ht]; dsimp only [q0, r0, a, k]; ring)
      · right; obtain ⟨hx, ht⟩ := (coord_eq_iff n j p.1 p.2 0 (-Real.sqrt (1 - b))).mp ⟨hy, hw1⟩
        exact Prod.ext (by rw [hx]; simp only [q0, r0, a, k, Prod.fst_neg]; ring)
          (by rw [ht]; simp only [q0, r0, a, k, Prod.snd_neg]; ring)
    · rintro (rfl | rfl) y w
      · rw [hq0_c.1, hq0_c.2, (hzero_iff _ _).mpr ⟨rfl, Real.sq_sqrt h1b.le⟩]; exact hnn y w
      · rw [hmq0_c.1, hmq0_c.2, (hzero_iff _ _).mpr ⟨rfl, by rw [neg_sq, Real.sq_sqrt h1b.le]⟩]
        exact hnn y w
  have hne : q0 ≠ -q0 := fun h ↦ by have h1 := congrArg Prod.fst h; simp [q0] at h1; linarith
  refine ⟨by rw [hset, Set.ncard_pair hne], fun p hp ↦ ?_⟩
  have hp0 := (mem_rwOneGlobalMinSet_iff n j p).mp hp 0 (Real.sqrt (1 - b))
  rw [(hzero_iff _ _).mpr ⟨rfl, Real.sq_sqrt h1b.le⟩] at hp0
  have hdiv0 : ‖rwOne n j p.1 p.2‖ ^ 2 / a ^ 2 = 0 := by
    rw [rwOne_norm_sq_div_amp_sq]; exact le_antisymm hp0 (hnn _ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv0).resolve_right ha2_pos.ne'))

/-- Two-hump, one-dip extremum characterization in the outer regime $\sin \theta_j \le 1/2$. -/
theorem rwOne_two_humps_one_dip (n : ℕ) (j : Fin n) (hj : Real.sin (thetaParam n j) ≤ 1 / 2) :
    (rwOneGlobalMaxSet n j).ncard = 2 ∧
      (∀ p ∈ rwOneGlobalMaxSet n j, ampParam n j < ‖rwOne n j p.1 p.2‖) ∧
      rwOneGlobalMinSet n j = {(0, 0)} ∧ (rwOneGlobalMinSet n j).ncard = 1 ∧
      ‖rwOne n j 0 0‖ < ampParam n j := by
  have hlt : Real.sin (thetaParam n j) < Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ^ 2 < (Real.sqrt 3) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  obtain ⟨h1, h2⟩ := rwOneGlobalMaxSet_of_sin_lt n j hlt
  obtain ⟨h3, h4, h5⟩ := rwOneGlobalMinSet_of_sin_le n j hj
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Two-hump, two-dip extremum characterization in $1/2 < \sin \theta_j < \sqrt{3}/2$. -/
theorem rwOne_two_humps_two_dips (n : ℕ) (j : Fin n)
    (hj1 : 1 / 2 < Real.sin (thetaParam n j))
    (hj2 : Real.sin (thetaParam n j) < Real.sqrt 3 / 2) :
    (rwOneGlobalMaxSet n j).ncard = 2 ∧
      (∀ p ∈ rwOneGlobalMaxSet n j, ampParam n j < ‖rwOne n j p.1 p.2‖) ∧
      (rwOneGlobalMinSet n j).ncard = 2 ∧
      (∀ p ∈ rwOneGlobalMinSet n j, rwOne n j p.1 p.2 = 0) :=
  ⟨(rwOneGlobalMaxSet_of_sin_lt n j hj2).1, (rwOneGlobalMaxSet_of_sin_lt n j hj2).2,
    (rwOneGlobalMinSet_of_sin_gt n j hj1).1, (rwOneGlobalMinSet_of_sin_gt n j hj1).2⟩

/-- One-hump, two-dip extremum characterization in the middle regime
$\sqrt{3}/2 \le \sin \theta_j$. -/
theorem rwOne_one_hump_two_dips (n : ℕ) (j : Fin n)
    (hj : Real.sqrt 3 / 2 ≤ Real.sin (thetaParam n j)) :
    rwOneGlobalMaxSet n j = {(0, 0)} ∧ (rwOneGlobalMaxSet n j).ncard = 1 ∧
      ampParam n j < ‖rwOne n j 0 0‖ ∧ (rwOneGlobalMinSet n j).ncard = 2 ∧
      (∀ p ∈ rwOneGlobalMinSet n j, rwOne n j p.1 p.2 = 0) := by
  have hgt : 1 / 2 < Real.sin (thetaParam n j) := by
    have : (1 : ℝ) ^ 2 < (Real.sqrt 3) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  obtain ⟨h1, h2, h3⟩ := rwOneGlobalMaxSet_of_sin_ge n j hj
  obtain ⟨h4, h5⟩ := rwOneGlobalMinSet_of_sin_gt n j hgt
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### 3. Second-Order $(n,2)$-Rogue Wave Repair and Counterexample -/

/-- Parameter vector $\boldsymbol{\alpha} = (\alpha_0, 1/2, 1, 0, \ldots, 0)^{\mathrm{T}}$ for
$(n,2)$-RW. -/
def rwTwoParam (n : ℕ) (_hn : 2 ≤ n) (alpha0 : ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ if k.val = 0 then alpha0 else if k.val = 1 then 1 / 2 else if k.val = 2 then 1 else 0

/-- Definitional unfolding of `rwTwoParam`. -/
lemma rwTwoParam_def (n : ℕ) (hn : 2 ≤ n) (alpha0 : ℝ) : rwTwoParam n hn alpha0 =
    fun k ↦ if k.val = 0 then alpha0 else if k.val = 1 then 1 / 2 else if k.val = 2 then 1
      else 0 := by
  unfold rwTwoParam; rfl

/-- Componentwise evaluation of `rwTwoParam`. -/
@[simp]
lemma rwTwoParam_apply (n : ℕ) (hn : 2 ≤ n) (alpha0 : ℝ) (k : Fin (n + 1)) :
    rwTwoParam n hn alpha0 k =
      if k.val = 0 then alpha0 else if k.val = 1 then 1 / 2 else if k.val = 2 then 1 else 0 := by
  unfold rwTwoParam; rfl

/-- Auxiliary positive real denominator polynomial $r(x,t) = [(2x-1)^2 + 1]t^2 + (x+1/2)^2 +
1/4$ for the $(n,2)$-rogue wave. -/
def rwTwoR (x t : ℝ) : ℝ :=
  ((2 * x - 1) ^ 2 + 1) * t ^ 2 + (x + 1 / 2) ^ 2 + 1 / 4

/-- Definitional unfolding of `rwTwoR`. -/
lemma rwTwoR_def (x t : ℝ) :
    rwTwoR x t = ((2 * x - 1) ^ 2 + 1) * t ^ 2 + (x + 1 / 2) ^ 2 + 1 / 4 := by
  unfold rwTwoR; rfl

/-- Auxiliary complex polynomial $r_{0j}(x,t)$ for the $(n,2)$-rogue wave. -/
def rwTwoR0 (k x t : ℝ) : ℂ :=
  2 * ((k : ℂ) * (x : ℂ) - (t : ℂ)) * ((x : ℂ) ^ 2 + (t : ℂ) ^ 2) +
    (Complex.I - 2 * (k : ℂ)) * (t : ℂ) ^ 2 + (k : ℂ) * (x : ℂ) +
    ((3 * Complex.I * (k : ℂ) - 1) * (x : ℂ) ^ 2 + 4 * (k : ℂ) * (x : ℂ) * (t : ℂ) -
      2 * (t : ℂ) ^ 2 - 2 * (x : ℂ) - 2 * ((k : ℂ) - Complex.I) * (t : ℂ)) /
      ((k : ℂ) + Complex.I)

/-- Definitional unfolding of `rwTwoR0`. -/
lemma rwTwoR0_def (k x t : ℝ) :
    rwTwoR0 k x t =
      2 * ((k : ℂ) * (x : ℂ) - (t : ℂ)) * ((x : ℂ) ^ 2 + (t : ℂ) ^ 2) +
        (Complex.I - 2 * (k : ℂ)) * (t : ℂ) ^ 2 + (k : ℂ) * (x : ℂ) +
        ((3 * Complex.I * (k : ℂ) - 1) * (x : ℂ) ^ 2 + 4 * (k : ℂ) * (x : ℂ) * (t : ℂ) -
          2 * (t : ℂ) ^ 2 - 2 * (x : ℂ) - 2 * ((k : ℂ) - Complex.I) * (t : ℂ)) /
          ((k : ℂ) + Complex.I) := by
  unfold rwTwoR0; rfl

/-- Auxiliary linear polynomial $r_{1j}(x,t) = 2(k_j x + t) + \frac{\mathrm{i}k_j + 1}{k_j +
\mathrm{i}}$ for the $(n,2)$-rogue wave. -/
def rwTwoR1 (k x t : ℝ) : ℂ :=
  2 * ((k : ℂ) * (x : ℂ) + (t : ℂ)) + (Complex.I * (k : ℂ) + 1) / ((k : ℂ) + Complex.I)

/-- Definitional unfolding of `rwTwoR1`. -/
lemma rwTwoR1_def (k x t : ℝ) :
    rwTwoR1 k x t =
      2 * ((k : ℂ) * (x : ℂ) + (t : ℂ)) + (Complex.I * (k : ℂ) + 1) / ((k : ℂ) + Complex.I) := by
  unfold rwTwoR1; rfl

/-- Sharp repaired closed form of the second-order $(n,2)$-vector rational rogue wave generated by
`ptCoeff n (rwTwoParam n hn alpha0)`. -/
def rwTwo (n : ℕ) (alpha0 : ℝ) (j : Fin n) (x t : ℝ) : ℂ :=
  ((ampParam n j : ℂ) + (Complex.I / (ampParam n j : ℂ)) *
    ((2 * rwTwoR0 (waveNumParam n j) x t - 4 * (alpha0 : ℂ) * rwTwoR1 (waveNumParam n j) x t +
      (waveNumParam n j : ℂ) + Complex.I) /
      ((rwTwoR x t + (x ^ 2 - t ^ 2 - 2 * alpha0) ^ 2 : ℝ) : ℂ))) *
    Complex.exp (Complex.I *
      (cwPhase (waveNumParam n j) (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ) -
      2 * Complex.I * (thetaParam n j : ℂ))

/-- Definitional unfolding of `rwTwo`. -/
lemma rwTwo_def (n : ℕ) (alpha0 : ℝ) (j : Fin n) (x t : ℝ) :
    rwTwo n alpha0 j x t =
      ((ampParam n j : ℂ) + (Complex.I / (ampParam n j : ℂ)) *
        ((2 * rwTwoR0 (waveNumParam n j) x t - 4 * (alpha0 : ℂ) * rwTwoR1 (waveNumParam n j) x t +
          (waveNumParam n j : ℂ) + Complex.I) /
          ((rwTwoR x t + (x ^ 2 - t ^ 2 - 2 * alpha0) ^ 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I *
          (cwPhase (waveNumParam n j) (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ) -
          2 * Complex.I * (thetaParam n j : ℂ)) := by
  unfold rwTwo; rfl

/-- Literal compiled form of the $(n,2)$-vector rational rogue wave from the source paper, which
shifts $\alpha_0 \mapsto \alpha_0 + 1/8$. -/
def rwTwoPaper (n : ℕ) (alpha0 : ℝ) (j : Fin n) (x t : ℝ) : ℂ :=
  ((ampParam n j : ℂ) + (Complex.I / (ampParam n j : ℂ)) *
    ((2 * rwTwoR0 (waveNumParam n j) x t -
      (4 * (alpha0 : ℂ) + 1 / 2) * rwTwoR1 (waveNumParam n j) x t +
      (waveNumParam n j : ℂ) + Complex.I) /
      ((rwTwoR x t + (x ^ 2 - t ^ 2 - 2 * alpha0 - 1 / 4) ^ 2 : ℝ) : ℂ))) *
    Complex.exp (Complex.I *
      (cwPhase (waveNumParam n j) (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ) -
      2 * Complex.I * (thetaParam n j : ℂ))

/-- Definitional unfolding of `rwTwoPaper`. -/
lemma rwTwoPaper_def (n : ℕ) (alpha0 : ℝ) (j : Fin n) (x t : ℝ) :
    rwTwoPaper n alpha0 j x t =
      ((ampParam n j : ℂ) + (Complex.I / (ampParam n j : ℂ)) *
        ((2 * rwTwoR0 (waveNumParam n j) x t -
          (4 * (alpha0 : ℂ) + 1 / 2) * rwTwoR1 (waveNumParam n j) x t +
          (waveNumParam n j : ℂ) + Complex.I) /
          ((rwTwoR x t + (x ^ 2 - t ^ 2 - 2 * alpha0 - 1 / 4) ^ 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I *
          (cwPhase (waveNumParam n j) (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ) -
          2 * Complex.I * (thetaParam n j : ℂ)) := by
  unfold rwTwoPaper; rfl

private lemma u_power_sums {n : ℕ} (hn : 2 ≤ n) :
    let u : Fin n → ℂ := fun m ↦ 1 / (Complex.I + (waveNumParam n m : ℂ))
    (∑ m : Fin n, u m = -Complex.I * ((((n : ℝ) + 1) / 2 : ℝ) : ℂ)) ∧
    (∑ m : Fin n, star (u m) = Complex.I * ((((n : ℝ) + 1) / 2 : ℝ) : ℂ)) ∧
    (∑ m : Fin n, u m ^ 2 = -((((n : ℝ) + 1) / 4 : ℝ) : ℂ)) ∧
    (∑ m : Fin n, star (u m ^ 2) = -((((n : ℝ) + 1) / 4 : ℝ) : ℂ)) ∧
    (∑ m : Fin n, u m * star (u m) = ((((n : ℝ) + 1) / 2 : ℝ) : ℂ)) ∧
    (∑ m : Fin n, u m * star (u m) * u m = -Complex.I * ((3 * ((n : ℝ) + 1) / 8 : ℝ) : ℂ)) ∧
    (∑ m : Fin n, u m * star (u m ^ 2) = Complex.I * ((3 * ((n : ℝ) + 1) / 8 : ℝ) : ℂ)) ∧
    (∑ m : Fin n, u m ^ 2 * star (u m ^ 2) = ((3 * ((n : ℝ) + 1) / 8 : ℝ) : ℂ)) := by
  intro u
  have hu_sin : ∀ m : Fin n,
      u m = ((Real.sin (thetaParam n m) * Real.cos (thetaParam n m) : ℝ) : ℂ) -
        Complex.I * ((Real.sin (thetaParam n m) ^ 2 : ℝ) : ℂ) := one_div_I_add_waveNumParam n
  have hid : ∀ m : Fin n,
      u m * star (u m) = ((Real.sin (thetaParam n m) ^ 2 : ℝ) : ℂ) ∧
      u m ^ 2 = ((Real.sin (thetaParam n m) ^ 2 - 2 * Real.sin (thetaParam n m) ^ 4 : ℝ) : ℂ) -
        Complex.I * ((2 * Real.sin (thetaParam n m) ^ 3 * Real.cos (thetaParam n m) : ℝ) : ℂ) ∧
      u m * star (u m) * u m =
        ((Real.sin (thetaParam n m) ^ 3 * Real.cos (thetaParam n m) : ℝ) : ℂ) -
          Complex.I * ((Real.sin (thetaParam n m) ^ 4 : ℝ) : ℂ) ∧
      u m ^ 2 * star (u m ^ 2) = ((Real.sin (thetaParam n m) ^ 4 : ℝ) : ℂ) := fun m ↦ by
    rw [hu_sin m]; exact sc_sub_I_mul_sq_identities _ _ (Real.sin_sq_add_cos_sq (thetaParam n m))
  have h1 : ∑ m : Fin n, u m = -Complex.I * ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) := by
    simp_rw [hu_sin, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
    have hsc1 : ∑ m : Fin n, Real.sin (thetaParam n m) * Real.cos (thetaParam n m) = 0 := by
      simpa using sum_sin_pow_mul_cos_eq_zero n 1
    rw [hsc1, sum_sin_sq_thetaParam (by omega : 1 ≤ n)]; push_cast; ring
  have h1s : ∑ m : Fin n, star (u m) = Complex.I * ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) := by
    simp_rw [Complex.star_def]
    rw [← map_sum (starRingEnd ℂ), h1, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal]; ring
  have h2 : ∑ m : Fin n, u m ^ 2 = -((((n : ℝ) + 1) / 4 : ℝ) : ℂ) := by
    simp_rw [(hid _).2.1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
    have hsc3 :
        ∑ m : Fin n, 2 * Real.sin (thetaParam n m) ^ 3 * Real.cos (thetaParam n m) = 0 := by
      have h := sum_sin_pow_mul_cos_eq_zero n 3
      rw [← mul_zero (2 : ℝ), ← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsc3, sum_sin_sq_thetaParam (by omega : 1 ≤ n), sum_sin_pow_four_thetaParam hn]
    push_cast; ring
  have h2s : ∑ m : Fin n, star (u m ^ 2) = -((((n : ℝ) + 1) / 4 : ℝ) : ℂ) := by
    simp_rw [Complex.star_def]; rw [← map_sum (starRingEnd ℂ), h2, map_neg, Complex.conj_ofReal]
  have hnn : ∑ m : Fin n, u m * star (u m) = ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) := by
    simp_rw [(hid _).1, ← Complex.ofReal_sum, sum_sin_sq_thetaParam (by omega : 1 ≤ n)]
  have h3 : ∑ m : Fin n, u m * star (u m) * u m =
      -Complex.I * ((3 * ((n : ℝ) + 1) / 8 : ℝ) : ℂ) := by
    simp_rw [(hid _).2.2.1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
      sum_sin_pow_mul_cos_eq_zero n 3, sum_sin_pow_four_thetaParam hn]; push_cast; ring
  have h3s : ∑ m : Fin n, u m * star (u m ^ 2) =
      Complex.I * ((3 * ((n : ℝ) + 1) / 8 : ℝ) : ℂ) := by
    simp_rw [Complex.star_def]
    have hc : ∑ m : Fin n, u m * starRingEnd ℂ (u m ^ 2) =
        starRingEnd ℂ (∑ m : Fin n, u m * starRingEnd ℂ (u m) * u m) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [sq, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    have h3' := h3; simp_rw [Complex.star_def] at h3'
    rw [hc, h3', map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  have h4 : ∑ m : Fin n, u m ^ 2 * star (u m ^ 2) = ((3 * ((n : ℝ) + 1) / 8 : ℝ) : ℂ) := by
    simp_rw [(hid _).2.2.2, ← Complex.ofReal_sum, sum_sin_pow_four_thetaParam hn]
  exact ⟨h1, h1s, h2, h2s, hnn, h3, h3s, h4⟩

/-- Exact agreement of the general Darboux rational rogue wave at `ptCoeff n (rwTwoParam n hn
alpha0)` with `rwTwo n alpha0`. -/
theorem vectorRationalRW_eq_rwTwo {n : ℕ} (hn : 2 ≤ n) (alpha0 : ℝ) (j : Fin n) (x t : ℝ) :
    vectorRationalRW n (ptCoeff n (rwTwoParam n hn alpha0)) j x t = rwTwo n alpha0 j x t := by
  let i0 : Fin (n + 1) := ⟨0, by omega⟩; let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let i2 : Fin (n + 1) := ⟨2, by omega⟩
  let s0 := genEigenvector n i0; let s1 := genEigenvector n i1; let s2 := genEigenvector n i2
  have hc : ptCoeff n (rwTwoParam n hn alpha0) =
      (alpha0 : ℂ) • s0 + (Complex.I / 2) • s1 + s2 := by
    ext i; simp only [ptCoeff_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsub : ∑ ell : Fin (n + 1),
        ptPhaseFactor ell.val * (rwTwoParam n hn alpha0 ell : ℂ) * genEigenvector n ell i =
        ∑ ell ∈ ({i0, i1, i2} : Finset (Fin (n + 1))),
          ptPhaseFactor ell.val * (rwTwoParam n hn alpha0 ell : ℂ) * genEigenvector n ell i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun ell _ hell ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, i2] at hell
      push Not at hell; simp [rwTwoParam_apply, hell.1, hell.2.1, hell.2.2]
    rw [hsub, Finset.sum_insert (by simp [Fin.ext_iff, i0, i1, i2]),
      Finset.sum_pair (by simp [Fin.ext_iff, i1, i2])]
    simp only [rwTwoParam_apply, i0, i1, i2, ptPhaseFactor_even (by decide : Even 0),
      ptPhaseFactor_odd (by decide : Odd 1), ptPhaseFactor_even (by decide : Even 2), ↓reduceIte,
      Nat.one_ne_zero, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide]; push_cast; ring
  let z : ℂ := Complex.I * (x : ℂ) - (t : ℂ)
  let d0 : ℂ := ((t ^ 2 - x ^ 2 + x + 2 * alpha0 : ℝ) : ℂ) / 2 +
    Complex.I * ((t * (1 - x) : ℝ) : ℂ)
  let d1 : ℂ := (t : ℂ) + Complex.I * ((1 / 2 - x : ℝ) : ℂ)
  let ac := (matrixA n x t).mulVec (ptCoeff n (rwTwoParam n hn alpha0))
  have hac_vec : ac = d0 • s0 + d1 • s1 + s2 := by
    have hAs0 : (matrixA n x t).mulVec s0 = s0 := by
      simpa [s0, i0] using matrixA_mulVec_genEigenvector n i0 x t
    dsimp only [ac]
    rw [hc, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAs0,
      matrixA_mulVec_one (by omega : 1 ≤ n) x t, matrixA_mulVec_two hn x t]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hd0_eq : (alpha0 : ℂ) + (Complex.I / 2) * (-z) + (z ^ 2 / 2 + Complex.I * (t : ℂ) / 2) =
        d0 := by dsimp only [d0, z]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hd1_eq : (Complex.I / 2) + (-z) = d1 := by dsimp only [d1, z]; push_cast; ring
    rw [← hd0_eq, ← hd1_eq]; ring
  have hac0 : ac 0 = d0 := by rw [hac_vec]; simp [s0, s1, s2, i0, i1, i2]
  let u : Fin n → ℂ := fun m ↦ 1 / (Complex.I + (waveNumParam n m : ℂ))
  have hac_succ : ∀ m : Fin n, ac m.succ = s0 m.succ * (d0 + d1 * u m + (u m) ^ 2) := fun m ↦ by
    rw [hac_vec]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s0, s1, s2, i0, i1, i2,
      genEigenvector_succ, u]; field_simp [complex_I_add_waveNumParam_ne_zero n m]; ring
  let R : ℝ := rwTwoR x t + (x ^ 2 - t ^ 2 - 2 * alpha0) ^ 2
  have hnorm : vecNormSq ac = ((n : ℝ) + 1) / 4 * R := by
    obtain ⟨hs1, hs1s, hs2, hs2s, hsnn, hs3, hs3s, hs4⟩ := u_power_sums hn
    have hsum_norm : d0 * star d0 + ∑ m : Fin n, (d0 + d1 * u m + u m ^ 2) *
        star (d0 + d1 * u m + u m ^ 2) = ((((n : ℝ) + 1) / 4 * R : ℝ) : ℂ) := by
      have hexp : ∑ m : Fin n, (d0 + d1 * u m + u m ^ 2) * star (d0 + d1 * u m + u m ^ 2) =
          (n : ℂ) * (d0 * star d0) + (d0 * star d1) * ∑ m : Fin n, star (u m) +
          d0 * ∑ m : Fin n, star (u m ^ 2) + (d1 * star d0) * ∑ m : Fin n, u m +
          (d1 * star d1) * ∑ m : Fin n, u m * star (u m) +
          d1 * ∑ m : Fin n, u m * star (u m ^ 2) +
          star d0 * ∑ m : Fin n, u m ^ 2 + star d1 * ∑ m : Fin n, u m * star (u m) * u m +
          ∑ m : Fin n, u m ^ 2 * star (u m ^ 2) := by
        have hterm : ∀ m : Fin n, (d0 + d1 * u m + u m ^ 2) * star (d0 + d1 * u m + u m ^ 2) =
            d0 * star d0 + (d0 * star d1) * star (u m) + d0 * star (u m ^ 2) +
            (d1 * star d0) * u m + (d1 * star d1) * (u m * star (u m)) +
            d1 * (u m * star (u m ^ 2)) + star d0 * u m ^ 2 +
            star d1 * (u m * star (u m) * u m) + u m ^ 2 * star (u m ^ 2) := fun m ↦ by
          simp only [map_add, map_mul, Complex.star_def]; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      rw [hexp, hs1, hs1s, hs2, hs2s, hsnn, hs3, hs3s, hs4]
      dsimp only [R, d0, d1]; rw [rwTwoR_def]
      simp only [Complex.star_def, map_add, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hre : Complex.normSq d0 + ∑ m : Fin n, Complex.normSq (ac m.succ) =
        (d0 * star d0 + ∑ m : Fin n, (d0 + d1 * u m + u m ^ 2) *
          star (d0 + d1 * u m + u m ^ 2)).re := by
      rw [Complex.add_re, Complex.re_sum, normSq_eq_re_mul_star]; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hac_succ m, map_mul, normSq_genEigenvector_zero_succ n m, one_mul,
        normSq_eq_re_mul_star]
    rw [vecNormSq_def, Fin.sum_univ_succ, hac0, hre, hsum_norm, Complex.ofReal_re]
  rw [vectorRationalRW_def, rwTwo_def]; dsimp only
  change bgBackground n j x t * (1 - 2 * Complex.I * ((n : ℂ) + 1) / (ampParam n j : ℂ) *
    (ac j.succ * star (ac 0)) / ((vecNormSq ac : ℝ) : ℂ)) = _
  let E : ℂ := Complex.exp (Complex.I * (cwPhase (waveNumParam n j)
    (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ))
  rw [bgBackground_def, cwBackground_def, hnorm, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat,
    hac0, hac_succ j,
    show Complex.exp (Complex.I * (cwPhase (waveNumParam n j)
        (cwFrequency (ampParam n) (waveNumParam n) j) x t : ℂ) -
        2 * Complex.I * (thetaParam n j : ℂ)) =
      E * Complex.exp (-2 * Complex.I * (thetaParam n j : ℂ)) by
      dsimp only [E]; rw [← Complex.exp_add]; congr 1; ring, exp_neg_two_mul_I_mul_thetaParam n j]
  have ha0 : (ampParam n j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ampParam_pos n j).ne'
  have hn0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hR_pos : 0 < R := by dsimp only [R]; rw [rwTwoR_def]; positivity
  have hR_C : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hIk0 : (waveNumParam n j : ℂ) + Complex.I ≠ 0 := by
    rw [add_comm]; exact complex_I_add_waveNumParam_ne_zero n j
  have hs0j : s0 j.succ = (ampParam n j : ℂ) / ((waveNumParam n j : ℂ) + Complex.I) := by
    simp only [s0, i0, genEigenvector_succ, zero_add, pow_one, add_comm]
  rw [hs0j]
  have hhyp : (ampParam n j : ℂ) ^ 2 = (waveNumParam n j : ℂ) ^ 2 + 1 :=
    eq_add_of_sub_eq' (by exact_mod_cast ampParam_sq_sub_waveNumParam_sq n j)
  have hfactor :
      (ampParam n j : ℂ) * (1 - 2 * Complex.I * ((n : ℂ) + 1) / (ampParam n j : ℂ) *
        ((ampParam n j : ℂ) / ((waveNumParam n j : ℂ) + Complex.I) *
          (d0 + d1 * u j + u j ^ 2) * star d0) / (((n : ℂ) + 1) / 4 * (R : ℂ))) =
      ((ampParam n j : ℂ) + (Complex.I / (ampParam n j : ℂ)) *
        ((2 * rwTwoR0 (waveNumParam n j) x t - 4 * (alpha0 : ℂ) * rwTwoR1 (waveNumParam n j) x t +
          (waveNumParam n j : ℂ) + Complex.I) / (R : ℂ))) *
        (((waveNumParam n j : ℂ) - Complex.I) / ((waveNumParam n j : ℂ) + Complex.I)) := by
    rw [show u j = 1 / ((waveNumParam n j : ℂ) + Complex.I) from by dsimp only [u]; rw [add_comm],
      rwTwoR0_def, rwTwoR1_def]
    field_simp [ha0, hn0, hIk0, hR_C]; dsimp only [R, d0, d1]; rw [rwTwoR_def]
    simp only [Complex.star_def, map_add, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast; ring_nf; rw [hhyp]; ring_nf
    rw [I_pow_simp.1, I_pow_simp.2.1, I_pow_simp.2.2.1, I_pow_simp.2.2.2]; ring
  dsimp only [R] at *; rw [mul_right_comm (ampParam n j : ℂ) _ _, hfactor]; ring

/-- The repaired second-order $(n,2)$-rogue wave solves the $n$-component focusing NLS system. -/
theorem rwTwo_isNLSSolution {n : ℕ} (hn : 2 ≤ n) (alpha0 : ℝ) :
    isNLSSolution n (rwTwo n alpha0) := by
  rw [show rwTwo n alpha0 = vectorRationalRW n (ptCoeff n (rwTwoParam n hn alpha0)) from
    funext fun j ↦ funext fun x ↦ funext fun t ↦ (vectorRationalRW_eq_rwTwo hn alpha0 j x t).symm]
  exact vectorRationalRW_isNLSSolution n
    (ptCoeff_ne_zero_of_ne_zero (rwTwoParam n hn alpha0) ⟨2, by omega⟩ (by simp))

/-- The repaired second-order $(n,2)$-rogue wave is $\mathcal{PT}$-symmetric. -/
theorem rwTwo_isPTSymmetric {n : ℕ} (hn : 2 ≤ n) (alpha0 : ℝ) :
    IsPTSymmetric n (rwTwo n alpha0) := by
  rw [show rwTwo n alpha0 = vectorRationalRW n (ptCoeff n (rwTwoParam n hn alpha0)) from
    funext fun j ↦ funext fun x ↦ funext fun t ↦ (vectorRationalRW_eq_rwTwo hn alpha0 j x t).symm]
  exact ptCoeff_isPTSymmetric n (rwTwoParam n hn alpha0)

/-- The literal compiled $(n,2)$-rogue wave equals `rwTwo` shifted by $\alpha_0 \mapsto
\alpha_0 + 1/8$. -/
theorem rwTwoPaper_eq_rwTwo_shift (n : ℕ) (alpha0 : ℝ) (j : Fin n) (x t : ℝ) :
    rwTwoPaper n alpha0 j x t = rwTwo n (alpha0 + 1 / 8) j x t := by
  rw [rwTwoPaper_def, rwTwo_def]; congr 3; congr 1
  · push_cast; ring
  · congr 2; ring

/-- The literal compiled $(n,2)$-rogue wave still solves the $n$-NLS system. -/
theorem rwTwoPaper_isNLSSolution {n : ℕ} (hn : 2 ≤ n) (alpha0 : ℝ) :
    isNLSSolution n (rwTwoPaper n alpha0) := by
  rw [show rwTwoPaper n alpha0 = rwTwo n (alpha0 + 1 / 8) from
    funext fun j ↦ funext fun x ↦ funext fun t ↦ rwTwoPaper_eq_rwTwo_shift n alpha0 j x t]
  exact rwTwo_isNLSSolution hn (alpha0 + 1 / 8)

/-- The literal compiled $(n,2)$-rogue wave is still $\mathcal{PT}$-symmetric. -/
theorem rwTwoPaper_isPTSymmetric {n : ℕ} (hn : 2 ≤ n) (alpha0 : ℝ) :
    IsPTSymmetric n (rwTwoPaper n alpha0) := by
  rw [show rwTwoPaper n alpha0 = rwTwo n (alpha0 + 1 / 8) from
    funext fun j ↦ funext fun x ↦ funext fun t ↦ rwTwoPaper_eq_rwTwo_shift n alpha0 j x t]
  exact rwTwo_isPTSymmetric hn (alpha0 + 1 / 8)

/-- Genuine counterexample refuting the literal compiled $(n,2)$-rogue wave identity at
$n = 2$, $\alpha_0 = 0$, $j = 0$, $(x,t) = (0,0)$. -/
theorem rwTwoPaper_ne_vectorRationalRW_counterexample :
    rwTwoPaper 2 0 ⟨0, by decide⟩ 0 0 ≠
      vectorRationalRW 2 (ptCoeff 2 (rwTwoParam 2 le_rfl 0)) ⟨0, by decide⟩ 0 0 := by
  let j0 : Fin 2 := ⟨0, by decide⟩
  rw [vectorRationalRW_eq_rwTwo le_rfl 0 j0 0 0, rwTwoPaper_eq_rwTwo_shift 2 0 j0 0 0]
  intro heq; rw [rwTwo_def, rwTwo_def] at heq
  have hexp0 : Complex.exp (Complex.I *
      (cwPhase (waveNumParam 2 j0) (cwFrequency (ampParam 2) (waveNumParam 2) j0) 0 0 : ℂ) -
      2 * Complex.I * (thetaParam 2 j0 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have ha0 : (ampParam 2 j0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ampParam_pos 2 j0).ne'
  have h3 := mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero ha0)
    (add_left_cancel (mul_right_cancel₀ hexp0 heq))
  have hR0 : rwTwoR 0 0 = 1 / 2 := by rw [rwTwoR_def]; norm_num
  have hr0 : rwTwoR0 (waveNumParam 2 j0) 0 0 = 0 := by rw [rwTwoR0_def]; simp
  have hr1 : rwTwoR1 (waveNumParam 2 j0) 0 0 =
      (Complex.I * (waveNumParam 2 j0 : ℂ) + 1) / ((waveNumParam 2 j0 : ℂ) + Complex.I) := by
    rw [rwTwoR1_def]; simp
  rw [hR0, hr0, hr1] at h3; norm_num at h3
  have hIk : (waveNumParam 2 j0 : ℂ) + Complex.I ≠ 0 := by
    rw [add_comm]; exact complex_I_add_waveNumParam_ne_zero 2 j0
  field_simp [hIk] at h3
  have hre := congrArg Complex.re h3
  simp only [sq, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at hre
  have hsq : 0 ≤ (waveNumParam 2 j0) ^ 2 := sq_nonneg _
  linarith

/-- Explicit $3$-component witness confirming that the $\mathcal{PT}$-symmetry relation
$|q_3(x, -t)| = |q_1(x, t)|$ (`ptSymmetric_three_component_abs_eq`) requires the time negation
$-t$: at $(x, t) = (1, 1)$, the $(3,1)$-rogue wave satisfies $|q_2(1,1)| \neq |q_0(1,1)|$
(`v48.tex`, line 269). -/
theorem rwOne_three_abs_ne_witness :
    ‖rwOne 3 ⟨2, by decide⟩ 1 1‖ ≠ ‖rwOne 3 ⟨0, by decide⟩ 1 1‖ := by
  let j0 : Fin 3 := ⟨0, by decide⟩
  let j2 : Fin 3 := ⟨2, by decide⟩
  have hth0 : thetaParam 3 j0 = Real.pi / 4 := by
    rw [thetaParam_def]; dsimp only [j0]; push_cast; ring
  have hsin0 : Real.sin (thetaParam 3 j0) = Real.sqrt 2 / 2 := by
    rw [hth0, Real.sin_pi_div_four]
  have hcos0 : Real.cos (thetaParam 3 j0) = Real.sqrt 2 / 2 := by
    rw [hth0, Real.cos_pi_div_four]
  have ha0 : ampParam 3 j0 = Real.sqrt 2 := by
    rw [ampParam_def, hsin0]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; linarith
  have hk0 : waveNumParam 3 j0 = 1 := by
    rw [waveNumParam_def, hcos0, hsin0]
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
  have ha2 : ampParam 3 j2 = Real.sqrt 2 := by
    rw [show j2 = j0.rev from rfl, ampParam_rev, ha0]
  have hk2 : waveNumParam 3 j2 = -1 := by
    rw [show j2 = j0.rev from rfl, waveNumParam_rev, hk0]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq0 := rwOne_norm_sq_div_amp_sq 3 j0 1 1
  have hq2 := rwOne_norm_sq_div_amp_sq 3 j2 1 1
  rw [ha0, hk0, hsq2] at hq0
  rw [ha2, hk2, hsq2] at hq2
  intro heq
  have hsq_eq : ‖rwOne 3 j2 1 1‖ ^ 2 / 2 = ‖rwOne 3 j0 1 1‖ ^ 2 / 2 := by rw [heq]
  rw [hq0, hq2] at hsq_eq
  norm_num at hsq_eq

end

end

end Papers.arxiv_2012_15538
