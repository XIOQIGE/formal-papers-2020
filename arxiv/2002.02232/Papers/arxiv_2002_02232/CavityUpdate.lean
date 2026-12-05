module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Crosson, Samuel Slezak,
   "Classical Simulation of High Temperature Quantum Ising Models", arXiv:2002.02232,
   https://arxiv.org/abs/2002.02232, DOI: https://doi.org/10.22331/q-2025-07-09-1788. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2002_02232.PIMC
public import TauCeti.Probability.HasLaw
public import TauCeti.Probability.Renewal.Count
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Continuous-Time Worldline Heat-Bath Updates and Runtime Failure Bounds

This module formalizes Appendices A and B (`sec:updates`, `sec:pfail`, `main.tex:204-274`) of
Elizabeth Crosson and Samuel Slezak, *Classical Simulation of High Temperature Quantum Ising
Models* (`arXiv:2002.02232`).

## Main definitions

* `Papers.arxiv_2002_02232.transferMatrix`: the `2 × 2` single-spin imaginary-time transfer
  matrix `A = exp(-λ (h Z - c X))` (`main.tex:226`).
* `Papers.arxiv_2002_02232.boundaryPMF`: the periodic boundary-condition probability distribution
  `⟨s_0 | A_q | s_q⟩ ⋯ ⟨s_1 | A_0 | s_0⟩ / Tr(A_q ⋯ A_0)` (`main.tex:222`).
* `Papers.arxiv_2002_02232.flipRate` and `Papers.arxiv_2002_02232.waitingTimeDensity`: the
  exponential waiting-time rate `√(h² + c²) + B h` and density `main.tex:243, 250`.
* `Papers.arxiv_2002_02232.maxFlipRate`: the repaired worst-case flip rate
  `λ_max = √(h_max² + Γ_max²) + h_max` with `h_max = Δ J + max_j |b_j|` (`main.tex:252-254`).

## Main results

* `Papers.arxiv_2002_02232.transferMatrix_eq_cosh_sinh` and
  `Papers.arxiv_2002_02232.sum_prod_apply_eq_revMatrixProd_trace`: exact closed form, positivity,
  and trace normalization of the single-spin cavity transfer matrices (`main.tex:222-228`).
* `Papers.arxiv_2002_02232.subpathSamplerDensity_eq_even` and
  `Papers.arxiv_2002_02232.subpathSamplerDensity_eq_odd`: exact proportionality between the
  exponential waiting-time rejection sampler (`main.tex:243`) and the Dyson subpath weight
  (`main.tex:232`) conditioned on endpoint spin parity.
* `Papers.arxiv_2002_02232.flipRate_le_maxFlipRate` and
  `Papers.arxiv_2002_02232.measureReal_gt_renewalCountNat_le_poisson`: domination of any
  worldline's jump count by a homogeneous Poisson process (`main.tex:252-258`).
* `Papers.arxiv_2002_02232.poissonMeasure_real_gt_le_chernoff`,
  `Papers.arxiv_2002_02232.poissonMeasure_real_gt_le_exp_neg`,
  `Papers.arxiv_2002_02232.failureProb_union_le`,
  `Papers.arxiv_2002_02232.jumpCutoff_achieves_failureProb`, and
  `Papers.arxiv_2002_02232.jumpCutoff_le_const_mul_log`: Poisson Chernoff tail bound, union
  bound over updates, and `k = O(log n)` jump cutoff (`main.tex:261-271`).
* `Papers.arxiv_2002_02232.appendixB_dropped_degree_counterexample`: concrete 3-qubit witness
  documenting the omitted `Δ` factor in `main.tex:253`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2002_02232

/-! ### Appendix A: Single-spin cavity transfer matrices (`main.tex:220-229`) -/

section TransferMatrix

/-- Single-spin imaginary-time transfer matrix `A(λ, h, c) = exp(-λ (h Z - c X))` on a constant
local-field segment of length `λ` (`main.tex:226`). -/
noncomputable def transferMatrix (lam h c : ℝ) : Matrix Bool Bool ℂ :=
  NormedSpace.exp (-(lam : ℂ) • ((h : ℂ) • Cslib.Quantum.pauliZ - (c : ℂ) • Cslib.Quantum.pauliX))

/-- At `h = 0` and `c = 0`, the transfer matrix is the identity. -/
theorem transferMatrix_zero_zero (lam : ℝ) : transferMatrix lam 0 0 = 1 := by
  unfold transferMatrix
  simp

private theorem generator_mul_self (h c : ℝ) :
    ((h : ℂ) • Cslib.Quantum.pauliZ - (c : ℂ) • Cslib.Quantum.pauliX) *
      ((h : ℂ) • Cslib.Quantum.pauliZ - (c : ℂ) • Cslib.Quantum.pauliX) =
      (((h ^ 2 + c ^ 2 : ℝ) : ℂ)) • (1 : Matrix Bool Bool ℂ) := by
  rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Cslib.Quantum.pauliZ_mul_self, Cslib.Quantum.pauliX_mul_self,
    Cslib.Quantum.pauliZ_mul_pauliX, smul_neg, smul_neg]
  ext b b'
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  push_cast
  ring

/-- Closed form of the `2 × 2` transfer matrix (`main.tex:226`) for `ω = √(h² + c²) > 0`:
`exp(-λ (h Z - c X)) = cosh(λ ω) I - (sinh(λ ω) / ω) (h Z - c X)`. -/
theorem transferMatrix_eq_cosh_sinh (lam h c : ℝ) (hω : 0 < Real.sqrt (h ^ 2 + c ^ 2)) :
    let ω := Real.sqrt (h ^ 2 + c ^ 2)
    transferMatrix lam h c =
      (Real.cosh (lam * ω) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        ((Real.sinh (lam * ω) / ω : ℝ) : ℂ) •
          ((h : ℂ) • Cslib.Quantum.pauliZ - (c : ℂ) • Cslib.Quantum.pauliX) := by
  intro ω
  set G : Matrix Bool Bool ℂ :=
    (h : ℂ) • Cslib.Quantum.pauliZ - (c : ℂ) • Cslib.Quantum.pauliX
  set U : Matrix Bool Bool ℂ := ((ω⁻¹ : ℝ) : ℂ) • G
  have hω_sq : ω ^ 2 = h ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hU_sq : U * U = 1 := by
    simp only [U, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    dsimp only [G]
    rw [generator_mul_self, smul_smul]
    have hcoeff : ((ω⁻¹ : ℝ) : ℂ) * ((ω⁻¹ : ℝ) : ℂ) * ((h ^ 2 + c ^ 2 : ℝ) : ℂ) = 1 := by
      have hne : ω ≠ 0 := hω.ne'
      rw [← hω_sq]
      norm_cast
      field_simp
    rw [hcoeff, one_smul]
  have harg : -(lam : ℂ) • G = ((-(lam * ω) : ℝ) : ℂ) • U := by
    simp only [U, smul_smul]
    congr 1
    have hne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    push_cast
    field_simp [hne]
  unfold transferMatrix
  change NormedSpace.exp (-(lam : ℂ) • G) = _
  rw [harg, exp_smul_of_mul_self_eq_one U hU_sq (-(lam * ω)), Real.cosh_neg, Real.sinh_neg]
  ext b b'
  simp only [U, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Explicit diagonal entry of `transferMatrix lam h c` when `ω = √(h² + c²) > 0`. -/
theorem transferMatrix_apply_eq (lam h c : ℝ) (hω : 0 < Real.sqrt (h ^ 2 + c ^ 2)) (b : Bool) :
    let ω := Real.sqrt (h ^ 2 + c ^ 2)
    transferMatrix lam h c b b =
      ((Real.cosh (lam * ω) - spinVal b * h * Real.sinh (lam * ω) / ω : ℝ) : ℂ) := by
  intro ω
  rw [transferMatrix_eq_cosh_sinh lam h c hω]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Cslib.Quantum.pauliZ_apply, Cslib.Quantum.pauliX_apply, ite_true]
  have hne : ¬(b = !b) := by cases b <;> decide
  rw [ite_eq_right hne, mul_zero, sub_zero]
  have hz : (if b = true then (-1 : ℂ) else 1) = (spinVal b : ℂ) := by
    cases b <;> simp
  rw [hz]
  push_cast
  ring

/-- Explicit off-diagonal entry of `transferMatrix lam h c` when `ω = √(h² + c²) > 0`. -/
theorem transferMatrix_apply_ne (lam h c : ℝ) (hω : 0 < Real.sqrt (h ^ 2 + c ^ 2))
    {b b' : Bool} (hbb' : b ≠ b') :
    let ω := Real.sqrt (h ^ 2 + c ^ 2)
    transferMatrix lam h c b b' = ((c * Real.sinh (lam * ω) / ω : ℝ) : ℂ) := by
  intro ω
  rw [transferMatrix_eq_cosh_sinh lam h c hω]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hbb', smul_eq_mul, mul_zero,
    zero_sub, Cslib.Quantum.pauliZ_apply, Cslib.Quantum.pauliX_apply, ite_eq_right hbb',
    mul_zero]
  have hnot : b = !b' := by cases b <;> cases b' <;> simp_all
  rw [ite_eq_left hnot]
  push_cast
  ring

/-- Every entry of `transferMatrix lam h c` is real. -/
theorem transferMatrix_im_eq_zero (lam h c : ℝ) (b b' : Bool) :
    (transferMatrix lam h c b b').im = 0 := by
  by_cases h0 : h ^ 2 + c ^ 2 = 0
  · have hh : h = 0 := by nlinarith [sq_nonneg h, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg h, sq_nonneg c]
    subst hh hc
    rw [transferMatrix_zero_zero]
    by_cases hbb' : b = b' <;> simp [hbb', Matrix.one_apply]
  · have hω : 0 < Real.sqrt (h ^ 2 + c ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    by_cases hbb' : b = b'
    · subst hbb'
      rw [transferMatrix_apply_eq lam h c hω]
      exact Complex.ofReal_im _
    · rw [transferMatrix_apply_ne lam h c hω hbb']
      exact Complex.ofReal_im _

/-- Diagonal entries of `transferMatrix lam h c` are strictly positive for all `λ ≥ 0`. -/
theorem transferMatrix_diag_re_pos {lam : ℝ} (hlam : 0 ≤ lam) (h c : ℝ) (b : Bool) :
    0 < (transferMatrix lam h c b b).re := by
  by_cases h0 : h ^ 2 + c ^ 2 = 0
  · have hh : h = 0 := by nlinarith [sq_nonneg h, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg h, sq_nonneg c]
    subst hh hc
    rw [transferMatrix_zero_zero]
    simp
  · have hω : 0 < Real.sqrt (h ^ 2 + c ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    rw [transferMatrix_apply_eq lam h c hω, Complex.ofReal_re]
    set ω := Real.sqrt (h ^ 2 + c ^ 2)
    have hsinh_nonneg : 0 ≤ Real.sinh (lam * ω) := by
      rw [Real.sinh_eq]
      have hle : Real.exp (-(lam * ω)) ≤ Real.exp (lam * ω) :=
        Real.exp_le_exp.mpr (by linarith [mul_nonneg hlam hω.le])
      linarith
    have hle_ω : spinVal b * h ≤ ω := by
      have h1 : spinVal b * h ≤ |spinVal b * h| := le_abs_self _
      rw [abs_mul, abs_spinVal, one_mul] at h1
      have h2 : |h| ≤ ω := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
      exact h1.trans h2
    have hmul : spinVal b * h * Real.sinh (lam * ω) / ω ≤ Real.sinh (lam * ω) := by
      rw [div_le_iff₀ hω, mul_comm (Real.sinh _)]
      exact mul_le_mul_of_nonneg_right hle_ω hsinh_nonneg
    have hdiff : Real.cosh (lam * ω) - Real.sinh (lam * ω) = Real.exp (-(lam * ω)) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    linarith [Real.exp_pos (-(lam * ω))]

/-- All entries of `transferMatrix lam h c` have nonnegative real part for `λ ≥ 0` and `c ≥ 0`. -/
theorem transferMatrix_re_nonneg {lam h c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (b b' : Bool) :
    0 ≤ (transferMatrix lam h c b b').re := by
  by_cases hbb' : b = b'
  · subst hbb'
    exact (transferMatrix_diag_re_pos hlam h c b).le
  · by_cases h0 : h ^ 2 + c ^ 2 = 0
    · have hh : h = 0 := by nlinarith [sq_nonneg h, sq_nonneg c]
      have hc0 : c = 0 := by nlinarith [sq_nonneg h, sq_nonneg c]
      subst hh hc0
      rw [transferMatrix_zero_zero, Matrix.one_apply_ne hbb']
      simp
    · have hω : 0 < Real.sqrt (h ^ 2 + c ^ 2) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
      rw [transferMatrix_apply_ne lam h c hω hbb', Complex.ofReal_re]
      have hsinh_nonneg : 0 ≤ Real.sinh (lam * Real.sqrt (h ^ 2 + c ^ 2)) := by
        rw [Real.sinh_eq]
        have hle : Real.exp (-(lam * Real.sqrt (h ^ 2 + c ^ 2))) ≤
            Real.exp (lam * Real.sqrt (h ^ 2 + c ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith [mul_nonneg hlam hω.le])
        linarith
      positivity

/-- All entries of `transferMatrix lam h c` are strictly positive for `λ > 0` and `c > 0`. -/
theorem transferMatrix_re_pos {lam h c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (b b' : Bool) :
    0 < (transferMatrix lam h c b b').re := by
  by_cases hbb' : b = b'
  · subst hbb'
    exact transferMatrix_diag_re_pos hlam.le h c b
  · have hω : 0 < Real.sqrt (h ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [transferMatrix_apply_ne lam h c hω hbb', Complex.ofReal_re]
    have hsinh_pos : 0 < Real.sinh (lam * Real.sqrt (h ^ 2 + c ^ 2)) := by
      rw [Real.sinh_eq]
      have hlt : Real.exp (-(lam * Real.sqrt (h ^ 2 + c ^ 2))) <
          Real.exp (lam * Real.sqrt (h ^ 2 + c ^ 2)) :=
        Real.exp_lt_exp.mpr (by linarith [mul_pos hlam hω])
      linarith
    positivity

/-- Semigroup composition on constant-field intervals:
`transferMatrix (λ₁ + λ₂) h c = transferMatrix λ₁ h c * transferMatrix λ₂ h c`. -/
theorem transferMatrix_add (lam₁ lam₂ h c : ℝ) :
    transferMatrix (lam₁ + lam₂) h c = transferMatrix lam₁ h c * transferMatrix lam₂ h c := by
  unfold transferMatrix
  set G : Matrix Bool Bool ℂ :=
    (h : ℂ) • Cslib.Quantum.pauliZ - (c : ℂ) • Cslib.Quantum.pauliX
  have hcomm : Commute (-(lam₁ : ℂ) • G) (-(lam₂ : ℂ) • G) :=
    ((Commute.refl G).smul_left _).smul_right _
  have harg : -((lam₁ + lam₂ : ℝ) : ℂ) • G = (-(lam₁ : ℂ) • G) + (-(lam₂ : ℂ) • G) := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [harg]
  exact Matrix.exp_add_of_commute _ _ hcomm

/-- Reverse-ordered matrix product `A_q A_{q-1} ⋯ A_0` appearing in the periodic boundary-condition
trace (`main.tex:222`). -/
def revMatrixProd : ∀ {m : ℕ}, (Fin m → Matrix Bool Bool ℂ) → Matrix Bool Bool ℂ
  | 0, _ => 1
  | m + 1, A => A (Fin.last m) * revMatrixProd (fun i : Fin m ↦ A i.castSucc)

private theorem revMatrixProd_apply_eq_sum :
    ∀ (m : ℕ) (A : Fin (m + 1) → Matrix Bool Bool ℂ) (a b : Bool),
      revMatrixProd A a b =
        ∑ p : Fin m → Bool,
          (∏ k : Fin m, A k.castSucc (p k) (if k.val = 0 then b else p ⟨k.val - 1, by omega⟩)) *
            A (Fin.last m) a (if hm : m = 0 then b else p ⟨m - 1, by omega⟩)
  | 0, A, a, b => by
    simp [revMatrixProd]
  | m + 1, A, a, b => by
    rw [revMatrixProd, Matrix.mul_apply]
    simp_rw [revMatrixProd_apply_eq_sum m (fun i : Fin (m + 1) ↦ A i.castSucc) _ b, Finset.mul_sum]
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun f ↦ (f (Fin.last m), fun k ↦ f k.castSucc)
        invFun := fun p ↦ Fin.snoc p.2 p.1
        left_inv := fun f ↦ by
          ext k
          cases k using Fin.lastCases <;> simp [Fin.snoc]
        right_inv := fun ⟨c, g⟩ ↦ by
          ext <;> simp [Fin.snoc] }
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv e _ _ fun f ↦ ?_).symm
    simp only [e, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_castSucc]
    have hlast : (if h : m + 1 = 0 then b else f ⟨m + 1 - 1, by omega⟩) = f (Fin.last m) := by
      simp [Fin.last]
    have hmid : (if (Fin.last m).val = 0 then b else f ⟨(Fin.last m).val - 1, by omega⟩) =
        if hm : m = 0 then b else f (⟨m - 1, by omega⟩ : Fin m).castSucc := by
      simp only [Fin.val_last]
      split_ifs with hm <;> rfl
    rw [hlast, hmid]
    simp only [Fin.val_castSucc]
    have hprod : ∏ x : Fin m,
        A x.castSucc.castSucc (f x.castSucc)
          (if x.val = 0 then b else f (⟨x.val - 1, by omega⟩ : Fin (m + 1))) =
        ∏ x : Fin m,
          A x.castSucc.castSucc (f x.castSucc)
            (if x.val = 0 then b else f (⟨x.val - 1, by omega⟩ : Fin m).castSucc) := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      split_ifs <;> rfl
    rw [hprod]
    ring

/-- Trace normalization of the boundary-condition distribution (`main.tex:222`):
`∑ s, ∏ r, ⟨s_{r+1} | A_r | s_r⟩ = Tr(A_q A_{q-1} ⋯ A_0)`. -/
theorem sum_prod_apply_eq_revMatrixProd_trace {q : ℕ}
    (A : Fin (q + 1) → Matrix Bool Bool ℂ) :
    ∑ s : Fin (q + 1) → Bool, ∏ r : Fin (q + 1), A r (s (nextSlice r)) (s r) =
      (revMatrixProd A).trace := by
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [revMatrixProd_apply_eq_sum q A]
  let e : (Fin (q + 1) → Bool) ≃ Bool × (Fin q → Bool) :=
    { toFun := fun s ↦ (s 0, fun k ↦ s k.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun s ↦ by
        ext k
        cases k using Fin.cases <;> simp
      right_inv := fun ⟨a, p⟩ ↦ by
        ext <;> simp }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun s ↦ ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hnext : nextSlice k.castSucc = k.succ := by
      ext
      rw [nextSlice_val, Fin.val_castSucc, Fin.val_succ]
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ k.isLt)
    have hcur : s k.castSucc =
        if k.val = 0 then s 0 else s (⟨k.val - 1, by omega⟩ : Fin q).succ := by
      split_ifs with hk
      · congr 1; ext; exact hk
      · congr 1; ext; simp; omega
    rw [hnext, hcur]
  · have hnext : nextSlice (Fin.last q) = 0 := by
      ext
      rw [nextSlice_val, Fin.val_last, Fin.val_zero, Nat.mod_self]
    have hcur : s (Fin.last q) =
        if hq : q = 0 then s 0 else s (⟨q - 1, by omega⟩ : Fin q).succ := by
      split_ifs with hq
      · congr 1; ext; simp [hq]
      · congr 1; ext; simp; omega
    rw [hnext, hcur]

/-- Unnormalized real weight `∏ r, (A_r (s_{r+1}, s_r)).re` of a boundary-spin assignment
(`main.tex:222`). -/
noncomputable def boundaryWeight {q : ℕ} (lam h : Fin (q + 1) → ℝ) (c : ℝ)
    (s : Fin (q + 1) → Bool) : ℝ :=
  ∏ r : Fin (q + 1), (transferMatrix (lam r) (h r) c (s (nextSlice r)) (s r)).re

/-- Normalization constant `Tr(A_q ⋯ A_0).re` of the boundary-condition distribution. -/
noncomputable def boundaryZ {q : ℕ} (lam h : Fin (q + 1) → ℝ) (c : ℝ) : ℝ :=
  (revMatrixProd fun r : Fin (q + 1) ↦ transferMatrix (lam r) (h r) c).trace.re

/-- The sum of `boundaryWeight` over all boundary-spin assignments equals `Tr(A_q ⋯ A_0).re`
(`main.tex:222`). -/
theorem sum_boundaryWeight_eq_boundaryZ {q : ℕ} (lam h : Fin (q + 1) → ℝ) (c : ℝ) :
    ∑ s : Fin (q + 1) → Bool, boundaryWeight lam h c s = boundaryZ lam h c := by
  have htr := sum_prod_apply_eq_revMatrixProd_trace
    (fun r : Fin (q + 1) ↦ transferMatrix (lam r) (h r) c)
  have hreal : ∀ s : Fin (q + 1) → Bool,
      ∏ r : Fin (q + 1), transferMatrix (lam r) (h r) c (s (nextSlice r)) (s r) =
        ((boundaryWeight lam h c s : ℝ) : ℂ) := fun s ↦ by
    unfold boundaryWeight
    push_cast
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    exact Complex.ext rfl (transferMatrix_im_eq_zero _ _ _ _ _)
  simp_rw [hreal] at htr
  have hre := congr_arg Complex.re htr
  simpa [boundaryZ, Complex.re_sum] using hre

/-- `boundaryZ` is strictly positive whenever every segment length `lam r ≥ 0` and `c ≥ 0`. -/
theorem boundaryZ_pos {q : ℕ} {lam h : Fin (q + 1) → ℝ} {c : ℝ}
    (hlam : ∀ r, 0 ≤ lam r) (hc : 0 ≤ c) : 0 < boundaryZ lam h c := by
  rw [← sum_boundaryWeight_eq_boundaryZ]
  refine Finset.sum_pos' (fun s _ ↦ ?_) ⟨fun _ ↦ false, Finset.mem_univ _, ?_⟩
  · exact Finset.prod_nonneg fun r _ ↦ transferMatrix_re_nonneg (hlam r) hc _ _
  · exact Finset.prod_pos fun r _ ↦ transferMatrix_diag_re_pos (hlam r) (h r) c false

/-- The boundary-condition probability distribution `main.tex:222` over spin assignments at the
neighbor-flip times `t̃_0, …, t̃_q`. -/
noncomputable def boundaryPMF {q : ℕ} (lam h : Fin (q + 1) → ℝ) (c : ℝ)
    (hlam : ∀ r, 0 ≤ lam r) (hc : 0 ≤ c) : PMF (Fin (q + 1) → Bool) :=
  PMF.ofFintype
    (fun s ↦ ENNReal.ofReal (boundaryWeight lam h c s / boundaryZ lam h c))
    (by
      have hZ : 0 < boundaryZ lam h c := boundaryZ_pos hlam hc
      have hnn : ∀ s : Fin (q + 1) → Bool,
          0 ≤ boundaryWeight lam h c s / boundaryZ lam h c := fun s ↦
        div_nonneg (Finset.prod_nonneg fun r _ ↦ transferMatrix_re_nonneg (hlam r) hc _ _) hZ.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hnn s), ← Finset.sum_div,
        sum_boundaryWeight_eq_boundaryZ, div_self hZ.ne', ENNReal.ofReal_one])

theorem boundaryPMF_apply_toReal {q : ℕ} (lam h : Fin (q + 1) → ℝ) (c : ℝ)
    (hlam : ∀ r, 0 ≤ lam r) (hc : 0 ≤ c) (s : Fin (q + 1) → Bool) :
    (boundaryPMF lam h c hlam hc s).toReal = boundaryWeight lam h c s / boundaryZ lam h c := by
  unfold boundaryPMF
  simp only [PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg
    (Finset.prod_nonneg fun r _ ↦ transferMatrix_re_nonneg (hlam r) hc _ _)
    (boundaryZ_pos hlam hc).le)

end TransferMatrix

/-! ### Appendix A: Exponential waiting-time subpath sampler (`main.tex:230-245`) -/

section SubpathSampler

/-- Exponential waiting-time flip rate `λ(h, c, B) = √(h² + c²) + B h` (`main.tex:243, 250`). -/
noncomputable def flipRate (h c : ℝ) (B : Bool) : ℝ :=
  Real.sqrt (h ^ 2 + c ^ 2) + spinVal B * h

theorem flipRate_eq (h c : ℝ) (B : Bool) :
    flipRate h c B = Real.sqrt (h ^ 2 + c ^ 2) + spinVal B * h := by
  rfl

/-- The flip rate is always nonnegative. -/
theorem flipRate_nonneg (h c : ℝ) (B : Bool) : 0 ≤ flipRate h c B := by
  unfold flipRate
  have h1 : |spinVal B * h| ≤ Real.sqrt (h ^ 2 + c ^ 2) := by
    rw [abs_mul, abs_spinVal, one_mul, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  linarith [(abs_le.mp h1).1]

/-- For positive transverse field `c > 0`, the flip rate is strictly positive. -/
theorem flipRate_pos (h : ℝ) {c : ℝ} (hc : 0 < c) (B : Bool) : 0 < flipRate h c B := by
  unfold flipRate
  have h1 : |spinVal B * h| < Real.sqrt (h ^ 2 + c ^ 2) := by
    rw [abs_mul, abs_spinVal, one_mul, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg h) (by nlinarith)
  linarith [(abs_lt.mp h1).1]

/-- Key algebraic identity: opposite-spin flip rates multiply to `c²`. -/
theorem flipRate_mul_flipRate_not (h c : ℝ) (B : Bool) :
    flipRate h c B * flipRate h c (!B) = c ^ 2 := by
  unfold flipRate
  rw [spinVal_not]
  have hsq : Real.sqrt (h ^ 2 + c ^ 2) ^ 2 = h ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hspin : spinVal B ^ 2 = 1 := by rw [sq, spinVal_mul_self]
  nlinarith

/-- Waiting-time exponential density `f(u) = (√(h²+c²) + B h) exp(-u (√(h²+c²) + B h))`
(`main.tex:243, 250`). -/
noncomputable def waitingTimeDensity (h c : ℝ) (B : Bool) (u : ℝ) : ℝ :=
  ProbabilityTheory.exponentialPDFReal (flipRate h c B) u

theorem waitingTimeDensity_of_nonneg (h c : ℝ) (B : Bool) {u : ℝ} (hu : 0 ≤ u) :
    waitingTimeDensity h c B u = flipRate h c B * Real.exp (-(flipRate h c B * u)) := by
  simp [waitingTimeDensity, ProbabilityTheory.exponentialPDFReal, hu]

/-- Spin state after `r` flips starting from `s₀ : Bool` (`B_{r+1} = -B_r`, `main.tex:245`). -/
def altSpin (s₀ : Bool) (r : ℕ) : Bool :=
  if r % 2 = 0 then s₀ else !s₀

theorem spinVal_altSpin (s₀ : Bool) (r : ℕ) :
    spinVal (altSpin s₀ r) = (-1 : ℝ) ^ r * spinVal s₀ := by
  unfold altSpin
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 = 0 := by omega
    rw [ite_eq_left hmod, show k + k = 2 * k by omega, pow_mul]
    norm_num
  · have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right hmod, spinVal_not, pow_succ, pow_mul]
    norm_num

/-- Joint density of `w` flip waiting times `u_0, …, u_{w-1}` and survival across the remaining
interval `λ - ∑ u_r` in the rejection sampler of `main.tex:241-245`. -/
noncomputable def subpathSamplerDensity (lam h c : ℝ) (s₀ : Bool) {w : ℕ}
    (u : Fin w → ℝ) : ℝ :=
  (∏ r : Fin w, waitingTimeDensity h c (altSpin s₀ r.val) (u r)) *
    Real.exp (-(flipRate h c (altSpin s₀ w) * (lam - ∑ r : Fin w, u r)))

/-- Exact Dyson continuous-time subpath weight (`main.tex:232`, with alternating spin signs and
final interval `λ - ∑ u_r`):
`c^w exp(-s₀ h (∑_{r < w} (-1)^r u_r + (-1)^w (λ - ∑_{r < w} u_r)))`. -/
noncomputable def dysonSubpathWeight (lam h c : ℝ) (s₀ : Bool) {w : ℕ}
    (u : Fin w → ℝ) : ℝ :=
  c ^ w * Real.exp (-(spinVal s₀ * h *
    ((∑ r : Fin w, (-1 : ℝ) ^ r.val * u r) + (-1 : ℝ) ^ w * (lam - ∑ r : Fin w, u r))))

private theorem prod_flipRate_even (h c : ℝ) (s₀ : Bool) (m : ℕ) :
    ∏ r : Fin (2 * m), flipRate h c (altSpin s₀ r.val) = c ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    calc ∏ r : Fin (2 * (m + 1)), flipRate h c (altSpin s₀ r.val)
        = ∏ r ∈ Finset.range (2 * (m + 1)), flipRate h c (altSpin s₀ r) :=
          Fin.prod_univ_eq_prod_range (fun r ↦ flipRate h c (altSpin s₀ r)) _
      _ = (∏ r ∈ Finset.range (2 * m), flipRate h c (altSpin s₀ r)) *
            flipRate h c (altSpin s₀ (2 * m)) * flipRate h c (altSpin s₀ (2 * m + 1)) := by
          rw [heq, Finset.prod_range_succ, Finset.prod_range_succ]
      _ = (∏ r : Fin (2 * m), flipRate h c (altSpin s₀ r.val)) *
            (flipRate h c s₀ * flipRate h c (!s₀)) := by
          rw [Fin.prod_univ_eq_prod_range (fun r ↦ flipRate h c (altSpin s₀ r)) (2 * m)]
          have h1 : altSpin s₀ (2 * m) = s₀ := by simp [altSpin]
          have h2 : altSpin s₀ (2 * m + 1) = !s₀ := by simp [altSpin]
          rw [h1, h2, mul_assoc]
      _ = c ^ (2 * m) * c ^ 2 := by rw [ih, flipRate_mul_flipRate_not]
      _ = c ^ (2 * (m + 1)) := by rw [← pow_add, show 2 * m + 2 = 2 * (m + 1) by omega]

private theorem subpathSamplerDensity_factor (lam h c : ℝ) (s₀ : Bool) {w : ℕ}
    {u : Fin w → ℝ} (hu : ∀ r, 0 ≤ u r) :
    subpathSamplerDensity lam h c s₀ u =
      (∏ r : Fin w, flipRate h c (altSpin s₀ r.val)) *
        Real.exp (-(lam * Real.sqrt (h ^ 2 + c ^ 2))) *
        Real.exp (-(spinVal s₀ * h *
          ((∑ r : Fin w, (-1 : ℝ) ^ r.val * u r) + (-1 : ℝ) ^ w * (lam - ∑ r : Fin w, u r)))) := by
  unfold subpathSamplerDensity
  have hwt : ∀ r : Fin w, waitingTimeDensity h c (altSpin s₀ r.val) (u r) =
      flipRate h c (altSpin s₀ r.val) *
        Real.exp (-(flipRate h c (altSpin s₀ r.val) * u r)) := fun r ↦
    waitingTimeDensity_of_nonneg h c (altSpin s₀ r.val) (hu r)
  simp_rw [hwt, Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  set ω := Real.sqrt (h ^ 2 + c ^ 2)
  have hterm : ∀ r : Fin w,
      -(flipRate h c (altSpin s₀ r.val) * u r) =
        -(ω * u r) - spinVal s₀ * h * ((-1 : ℝ) ^ r.val * u r) := fun r ↦ by
    rw [flipRate_eq, spinVal_altSpin]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [flipRate_eq, spinVal_altSpin]
  ring

/-- **Subpath sampler proportionality (even flips, matching endpoints)** (`main.tex:232, 243`):
when `w` is even, the exponential waiting-time sampler density equals `exp(-λ √(h² + c²))` times
the Dyson subpath weight, with proportionality constant independent of `(w, u)`. -/
theorem subpathSamplerDensity_eq_even (lam h c : ℝ) (s₀ : Bool) {w : ℕ} (hw : Even w)
    {u : Fin w → ℝ} (hu : ∀ r, 0 ≤ u r) :
    subpathSamplerDensity lam h c s₀ u =
      Real.exp (-(lam * Real.sqrt (h ^ 2 + c ^ 2))) * dysonSubpathWeight lam h c s₀ u := by
  rcases hw with ⟨m, rfl⟩
  rw [subpathSamplerDensity_factor lam h c s₀ hu]
  have h2m : m + m = 2 * m := by omega
  have hprod : ∏ r : Fin (m + m), flipRate h c (altSpin s₀ r.val) = c ^ (m + m) := by
    rw [Fin.prod_univ_eq_prod_range (fun r ↦ flipRate h c (altSpin s₀ r)) (m + m), h2m,
      ← Fin.prod_univ_eq_prod_range (fun r ↦ flipRate h c (altSpin s₀ r)) (2 * m)]
    exact prod_flipRate_even h c s₀ m
  rw [hprod]
  unfold dysonSubpathWeight
  ring

/-- **Exact subpath sampler proportionality (odd flips, opposite endpoints)** (`main.tex:232, 243`):
when `w` is odd and `c > 0`, the exponential waiting-time sampler density equals
`exp(-λ √(h² + c²)) * (flipRate h c s₀ / c)` times the Dyson subpath weight, with proportionality
constant independent of `(w, u)`. -/
theorem subpathSamplerDensity_eq_odd (lam h : ℝ) {c : ℝ} (hc : 0 < c) (s₀ : Bool) {w : ℕ}
    (hw : Odd w) {u : Fin w → ℝ} (hu : ∀ r, 0 ≤ u r) :
    subpathSamplerDensity lam h c s₀ u =
      (Real.exp (-(lam * Real.sqrt (h ^ 2 + c ^ 2))) * (flipRate h c s₀ / c)) *
        dysonSubpathWeight lam h c s₀ u := by
  rcases hw with ⟨m, rfl⟩
  rw [subpathSamplerDensity_factor lam h c s₀ hu]
  have hprod : ∏ r : Fin (2 * m + 1), flipRate h c (altSpin s₀ r.val) =
      flipRate h c s₀ * c ^ (2 * m) := by
    rw [Fin.prod_univ_castSucc]
    have h1 : altSpin s₀ (Fin.last (2 * m)).val = s₀ := by simp [altSpin]
    rw [h1, mul_comm]
    congr 1
    exact prod_flipRate_even h c s₀ m
  rw [hprod]
  unfold dysonSubpathWeight
  have hcne : c ≠ 0 := hc.ne'
  rw [pow_succ]
  field_simp
  ring

end SubpathSampler

/-! ### Appendix B: Maximal flip rate and Poisson domination (`main.tex:247-258`) -/

section MaximalFlipRate

variable {V : Type*} [Fintype V] (M : TransverseIsingModel V)

/-- Repaired worst-case flip rate `λ_max = √(h_max² + Γ_max²) + h_max` where
`h_max = Δ J + max_i |b_i|` and `Γ_max = max_i |Γ_i|` (`main.tex:252-254`, repairing the dropped
`Δ` factor and including `b`). -/
noncomputable def maxFlipRate : ℝ :=
  Real.sqrt (M.maxLocalField ^ 2 + M.maxTransverse ^ 2) + M.maxLocalField

theorem maxFlipRate_nonneg : 0 ≤ maxFlipRate M := by
  unfold maxFlipRate
  have h1 : 0 ≤ Real.sqrt (M.maxLocalField ^ 2 + M.maxTransverse ^ 2) := Real.sqrt_nonneg _
  have h2 : 0 ≤ M.maxLocalField := M.maxLocalField_nonneg
  linarith

/-- Every instantaneous flip rate along any worldline is dominated by `maxFlipRate M`
(`main.tex:252-254`, repaired with `h_max = Δ J + max_i |b_i|`). -/
theorem flipRate_le_maxFlipRate (j : V) (z : V → Bool) (B : Bool) :
    flipRate (M.localField j z) (M.Γ j) B ≤ maxFlipRate M := by
  unfold flipRate maxFlipRate
  have hh : |M.localField j z| ≤ M.maxLocalField := M.abs_localField_le_maxLocalField j z
  have hΓ : |M.Γ j| ≤ M.maxTransverse := M.abs_Γ_le_maxTransverse j
  have hsq_h : M.localField j z ^ 2 ≤ M.maxLocalField ^ 2 := by
    rw [← sq_abs (M.localField j z)]
    exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hsq_Γ : M.Γ j ^ 2 ≤ M.maxTransverse ^ 2 := by
    rw [← sq_abs (M.Γ j)]
    exact pow_le_pow_left₀ (abs_nonneg _) hΓ 2
  have hsqrt : Real.sqrt (M.localField j z ^ 2 + M.Γ j ^ 2) ≤
      Real.sqrt (M.maxLocalField ^ 2 + M.maxTransverse ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add hsq_h hsq_Γ)
  have hlin : spinVal B * M.localField j z ≤ M.maxLocalField := by
    calc spinVal B * M.localField j z
        ≤ |spinVal B * M.localField j z| := le_abs_self _
      _ = |M.localField j z| := by rw [abs_mul, abs_spinVal, one_mul]
      _ ≤ M.maxLocalField := hh
  linarith

/-- Concrete 3-qubit star model (`Δ = 2`, `J = 1`, `b = 0`, `Γ = 1`) demonstrating that dropping
`Δ` in `main.tex:253` (`λ = √(J² + Γ²) + J`) underestimates the true flip rate. -/
def threeQubitStarModel : TransverseIsingModel (Fin 3) where
  a i j := if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0
  b _ := 0
  Γ _ := 1
  a_symm i j := by fin_cases i <;> fin_cases j <;> simp
  a_diag i := by fin_cases i <;> simp

/-- **Counterexample to the omitted `Δ` factor in `main.tex:253`**: for the 3-qubit star model
(`Δ = 2`, `J = 1`, `b = 0`, `Γ = 1`), the literal formula `√(J² + Γ²) + J = √2 + 1` is strictly
smaller than the actual flip rate `√5 + 2` at qubit `0` in the all-`false` configuration. -/
theorem appendixB_dropped_degree_counterexample :
    let M := threeQubitStarModel
    let z : Fin 3 → Bool := fun _ ↦ false
    M.maxDegree = 2 ∧ M.maxCoupling = 1 ∧ M.maxTransverse = 1 ∧
      Real.sqrt (M.maxCoupling ^ 2 + M.maxTransverse ^ 2) + M.maxCoupling <
        flipRate (M.localField 0 z) (M.Γ 0) false := by
  intro M z
  have hdeg : M.maxDegree = 2 := by
    apply le_antisymm
    · rw [TransverseIsingModel.maxDegree_le_iff]
      intro i
      rw [M.degree_eq_card_neighborFinset]
      fin_cases i
      · have hsub : M.neighborFinset 0 ⊆ {1, 2} := by
          intro j hj
          rw [TransverseIsingModel.mem_neighborFinset] at hj
          fin_cases j <;> simp_all [M, threeQubitStarModel]
        exact (Finset.card_le_card hsub).trans (by decide)
      · have hsub : M.neighborFinset 1 ⊆ {0} := by
          intro j hj
          rw [TransverseIsingModel.mem_neighborFinset] at hj
          fin_cases j <;> simp_all [M, threeQubitStarModel]
        exact (Finset.card_le_card hsub).trans (by decide)
      · have hsub : M.neighborFinset 2 ⊆ {0} := by
          intro j hj
          rw [TransverseIsingModel.mem_neighborFinset] at hj
          fin_cases j <;> simp_all [M, threeQubitStarModel]
        exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : ({1, 2} : Finset (Fin 3)) ⊆ M.neighborFinset 0 := by
        intro j hj
        rw [TransverseIsingModel.mem_neighborFinset]
        fin_cases j <;> simp_all [M, threeQubitStarModel]
      have hcard : 2 ≤ M.degree 0 := by
        rw [M.degree_eq_card_neighborFinset]
        exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
      exact hcard.trans (M.degree_le_maxDegree 0)
  have hJ : M.maxCoupling = 1 := by
    apply le_antisymm
    · rw [TransverseIsingModel.maxCoupling_le_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [M, threeQubitStarModel]
    · have h01 := M.abs_a_le_maxCoupling 0 1
      have ha : |M.a 0 1| = 1 := by norm_num [M, threeQubitStarModel]
      linarith
  have hΓ : M.maxTransverse = 1 := by
    apply le_antisymm
    · rw [TransverseIsingModel.maxTransverse_le_iff]
      intro i
      norm_num [M, threeQubitStarModel]
    · have h0 := M.abs_Γ_le_maxTransverse 0
      have hg : |M.Γ 0| = 1 := by norm_num [M, threeQubitStarModel]
      linarith
  have hnb0 : M.neighborFinset 0 = {1, 2} := by
    ext j
    rw [TransverseIsingModel.mem_neighborFinset]
    fin_cases j <;> simp [M, threeQubitStarModel]
  have hloc : M.localField 0 z = 2 := by
    rw [M.localField_eq, hnb0]
    norm_num [M, threeQubitStarModel, z]
  have hlt : Real.sqrt (M.maxCoupling ^ 2 + M.maxTransverse ^ 2) + M.maxCoupling <
      flipRate (M.localField 0 z) (M.Γ 0) false := by
    rw [hJ, hΓ, hloc, flipRate_eq]
    have hg0 : M.Γ 0 = 1 := by simp [M, threeQubitStarModel]
    rw [hg0, spinVal_false, one_mul]
    have hsq : Real.sqrt (1 ^ 2 + 1 ^ 2) < Real.sqrt (2 ^ 2 + 1 ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨hdeg, hJ, hΓ, hlt⟩

end MaximalFlipRate

section StochasticDomination

/-- Higher exponential rate yields stochastically smaller waiting times (`main.tex:252`). -/
theorem measureReal_Ioi_expMeasure_anti {r rMax : ℝ} (hr : 0 < r) (hle : r ≤ rMax) (t : ℝ) :
    (expMeasure rMax).real (Set.Ioi t) ≤ (expMeasure r).real (Set.Ioi t) := by
  have hrMax : 0 < rMax := lt_of_lt_of_le hr hle
  rw [measureReal_Ioi_expMeasure hrMax, measureReal_Ioi_expMeasure hr]
  split_ifs with ht
  · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hle ht))
  · exact le_rfl

/-- Higher exponential rate minimizes the expected interarrival time (`main.tex:252`). -/
theorem integral_id_expMeasure_anti {r rMax : ℝ} (hr : 0 < r) (hle : r ≤ rMax) :
    ∫ x, x ∂(expMeasure rMax) ≤ ∫ x, x ∂(expMeasure r) := by
  rw [integral_id_expMeasure (lt_of_lt_of_le hr hle), integral_id_expMeasure hr]
  exact inv_anti₀ hr hle

/-- Pointwise renewal-count domination: smaller interarrival times (`T n ≤ U n`) produce at least
as many jumps in `[0, β]` (`main.tex:252-255`). -/
theorem renewalCountNat_le_of_interarrival_le {Ω : Type*} {T U : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hle : ∀ n, T n ω ≤ U n ω) (hT : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (β : ℝ≥0) :
    renewalCountNat U β ω ≤ renewalCountNat T β ω := by
  have harr : ∀ n, arrival T n ω ≤ arrival U n ω := fun n ↦ by
    rw [arrival_def, arrival_def]
    exact Finset.sum_le_sum fun i _ ↦ hle i
  have hU : Tendsto (fun n ↦ arrival U n ω) atTop atTop :=
    tendsto_atTop_mono harr hT
  rw [le_renewalCountNat_iff hT]
  exact (harr (renewalCountNat U β ω)).trans (arrival_renewalCountNat_le hU β)

/-- **Poisson domination of worldline jump counts** (`main.tex:254-258`): if interarrival times
`U` are stochastically dominated pointwise a.e. by i.i.d. `Exp(rMax)` interarrivals `T`, then the
jump count `renewalCountNat U β` has tail bounded by `Poisson(rMax * β)`, and the dominating jump
count follows `P(x) = exp(-rMax β) (rMax β)^x / x!`. -/
theorem measureReal_gt_renewalCountNat_le_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {rMax : ℝ≥0} {T U : ℕ → Ω → ℝ≥0}
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure rMax) P)
    (hle : ∀ᵐ ω ∂P, ∀ n, T n ω ≤ U n ω) (β : ℝ≥0) (k : ℕ) :
    P.real {ω | k < renewalCountNat U β ω} ≤ (poissonMeasure (rMax * β)).real {x | k < x} ∧
      P.real {ω | renewalCountNat T β ω = k} =
        Real.exp (-((rMax * β : ℝ≥0) : ℝ)) * ((rMax * β : ℝ≥0) : ℝ) ^ k / k.factorial := by
  have hpois := hasLaw_renewalCountNat_poissonMeasure hindep hlaw β
  have hae_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop :=
    ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw
  have hae_le : ∀ᵐ ω ∂P, renewalCountNat U β ω ≤ renewalCountNat T β ω := by
    filter_upwards [hle, hae_tend] with ω hω ht
    exact renewalCountNat_le_of_interarrival_le hω ht β
  have htail : P.real {ω | k < renewalCountNat U β ω} ≤
      (poissonMeasure (rMax * β)).real {x | k < x} := by
    have hsub : P {ω | k < renewalCountNat U β ω} ≤ P {ω | k < renewalCountNat T β ω} := by
      refine measure_mono_ae ?_
      filter_upwards [hae_le] with ω hω hk
      exact lt_of_lt_of_le hk hω
    have hmap : P {ω | k < renewalCountNat T β ω} = poissonMeasure (rMax * β) {x | k < x} := by
      rw [← hpois.map_eq, Measure.map_apply_of_aemeasurable hpois.aemeasurable
        (MeasurableSet.of_discrete)]
      rfl
    rw [measureReal_def, measureReal_def, ← hmap]
    exact ENNReal.toReal_mono (measure_ne_top P _) hsub
  refine ⟨htail, ?_⟩
  simpa using measureReal_renewalCountNat_eq_of_expMeasure hindep hlaw β k

end StochasticDomination

/-! ### Appendix B: Poisson Chernoff bound and `O(log n)` jump cutoff (`main.tex:259-271`) -/

section PoissonChernoff

/-- **Poisson Chernoff bound** (`main.tex:261`): for `0 < μ ≤ k`,
`P(X > k) ≤ P(X ≥ k) ≤ exp(-μ) exp(-k (log(k/μ) - 1)) ≤ exp(-k log(k / (μ e)))`. -/
theorem poissonMeasure_real_gt_le_chernoff {μ : ℝ≥0} (hμ : 0 < μ) {k : ℕ}
    (hk : (μ : ℝ) ≤ k) :
    (poissonMeasure μ).real {x | k < x} ≤
        Real.exp (-(μ : ℝ)) * Real.exp (-(k : ℝ) * (Real.log ((k : ℝ) / μ) - 1)) ∧
      Real.exp (-(μ : ℝ)) * Real.exp (-(k : ℝ) * (Real.log ((k : ℝ) / μ) - 1)) ≤
        Real.exp (-(k : ℝ) * Real.log ((k : ℝ) / ((μ : ℝ) * Real.exp 1))) := by
  have hμr : (0 : ℝ) < μ := NNReal.coe_pos.mpr hμ
  have hkr : (0 : ℝ) < k := lt_of_lt_of_le hμr hk
  set z : ℝ := (k : ℝ) / μ
  have hz1 : 1 ≤ z := (one_le_div hμr).mpr hk
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  have hsum := hasSum_pow_poissonMeasure μ z
  have hlint : ∫⁻ x, ENNReal.ofReal (z ^ x) ∂poissonMeasure μ =
      ENNReal.ofReal (Real.exp ((z - 1) * μ)) :=
    lintegral_ofReal_poissonMeasure (fun x ↦ pow_nonneg hz0.le x) μ hsum
  have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral (μ := poissonMeasure μ)
    (f := fun x : ℕ ↦ ENNReal.ofReal (z ^ x)) Measurable.of_discrete (ENNReal.ofReal (z ^ k))
  have hset : {x : ℕ | k < x} ⊆ {x : ℕ | ENNReal.ofReal (z ^ k) ≤ ENNReal.ofReal (z ^ x)} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hz1 hx.le)
  have hle_enn : ENNReal.ofReal (z ^ k) * poissonMeasure μ {x | k < x} ≤
      ENNReal.ofReal (Real.exp ((z - 1) * μ)) := by
    calc ENNReal.ofReal (z ^ k) * poissonMeasure μ {x | k < x}
        ≤ ENNReal.ofReal (z ^ k) *
            poissonMeasure μ {x | ENNReal.ofReal (z ^ k) ≤ ENNReal.ofReal (z ^ x)} :=
          mul_le_mul_of_nonneg_left (measure_mono hset) zero_le
      _ ≤ ∫⁻ x, ENNReal.ofReal (z ^ x) ∂poissonMeasure μ := hmarkov
      _ = ENNReal.ofReal (Real.exp ((z - 1) * μ)) := hlint
  have hle_real : z ^ k * (poissonMeasure μ).real {x | k < x} ≤ Real.exp ((z - 1) * μ) := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hz0.le k),
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
    simpa [measureReal_def] using htr
  have hfirst : (poissonMeasure μ).real {x | k < x} ≤
      Real.exp (-(μ : ℝ)) * Real.exp (-(k : ℝ) * (Real.log z - 1)) := by
    have hdiv : (poissonMeasure μ).real {x | k < x} ≤ Real.exp ((z - 1) * μ) / z ^ k := by
      rw [le_div_iff₀ (pow_pos hz0 k), mul_comm]
      exact hle_real
    refine hdiv.trans_eq ?_
    have hzpow : z ^ k = Real.exp ((k : ℝ) * Real.log z) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hz0, Real.rpow_natCast]
    have hzμ : (z - 1) * (μ : ℝ) = (k : ℝ) - μ := by
      dsimp only [z]
      field_simp
    rw [hzpow, hzμ, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  have hsecond : Real.exp (-(μ : ℝ)) * Real.exp (-(k : ℝ) * (Real.log z - 1)) ≤
      Real.exp (-(k : ℝ) * Real.log ((k : ℝ) / ((μ : ℝ) * Real.exp 1))) := by
    have hlog : Real.log ((k : ℝ) / ((μ : ℝ) * Real.exp 1)) = Real.log z - 1 := by
      have hdiv : (k : ℝ) / ((μ : ℝ) * Real.exp 1) = z / Real.exp 1 := by
        dsimp only [z]
        field_simp
      rw [hdiv, Real.log_div hz0.ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [hlog]
    have h1 : Real.exp (-(μ : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-(μ : ℝ)) * Real.exp (-(k : ℝ) * (Real.log z - 1))
        ≤ 1 * Real.exp (-(k : ℝ) * (Real.log z - 1)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-(k : ℝ) * (Real.log z - 1)) := one_mul _
  exact ⟨hfirst, hsecond⟩

/-- **Exponential Poisson tail** (`main.tex:263`): whenever `k ≥ μ e²`,
`P(X > k) ≤ exp(-k)` for `X ~ Poisson(μ)` (including the degenerate case `μ = 0`). -/
theorem poissonMeasure_real_gt_le_exp_neg (μ : ℝ≥0) {k : ℕ}
    (hk : (μ : ℝ) * Real.exp 2 ≤ k) :
    (poissonMeasure μ).real {x | k < x} ≤ Real.exp (-(k : ℝ)) := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [TauCeti.Probability.poissonMeasure_zero, measureReal_def, Measure.dirac_apply' _
      MeasurableSet.of_discrete]
    simp [(Real.exp_pos _).le]
  · have hμpos : 0 < μ := pos_iff_ne_zero.mpr hμ
    have hμr : (0 : ℝ) < μ := NNReal.coe_pos.mpr hμpos
    have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hμk : (μ : ℝ) ≤ k := by nlinarith
    have hch := poissonMeasure_real_gt_le_chernoff hμpos hμk
    refine (hch.1.trans hch.2).trans ?_
    apply Real.exp_le_exp.mpr
    have harg : Real.exp 1 ≤ (k : ℝ) / ((μ : ℝ) * Real.exp 1) := by
      rw [le_div_iff₀ (by positivity)]
      have he : Real.exp 1 * ((μ : ℝ) * Real.exp 1) = (μ : ℝ) * Real.exp 2 := by
        have hsq : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        rw [← hsq]
        ring
      linarith
    have hlog1 : 1 ≤ Real.log ((k : ℝ) / ((μ : ℝ) * Real.exp 1)) := by
      have := Real.log_le_log (Real.exp_pos 1) harg
      rwa [Real.log_exp] at this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith

/-- **Union bound on total failure probability** (`main.tex:265`): if each of `|ι|` worldline
updates has jump-overflow probability at most `exp(-k)`, then the probability that any update
exceeds `k` jumps is at most `|ι| exp(-k)`. -/
theorem failureProb_union_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    (N : ι → Ω → ℕ) (k : ℕ)
    (hbound : ∀ i, P.real {ω | k < N i ω} ≤ Real.exp (-(k : ℝ))) :
    P.real (⋃ i : ι, {ω | k < N i ω}) ≤ (Fintype.card ι : ℝ) * Real.exp (-(k : ℝ)) := by
  calc P.real (⋃ i : ι, {ω | k < N i ω})
      ≤ ∑ i : ι, P.real {ω | k < N i ω} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, Real.exp (-(k : ℝ)) := Finset.sum_le_sum fun i _ ↦ hbound i
    _ = (Fintype.card ι : ℝ) * Real.exp (-(k : ℝ)) := by simp

/-- **Jump-cutoff condition** (`main.tex:269`): choosing
`k ≥ max(μ e², -log(P_Th / M_ops))` guarantees both `P(Poisson(μ) > k) ≤ exp(-k)` and
`M_ops * exp(-k) ≤ P_Th`. -/
theorem jumpCutoff_achieves_failureProb (μ : ℝ≥0) {M_ops P_Th : ℝ} (hM : 0 < M_ops)
    (hP : 0 < P_Th) {k : ℕ}
    (hk : max ((μ : ℝ) * Real.exp 2) (-Real.log (P_Th / M_ops)) ≤ k) :
    (poissonMeasure μ).real {x | k < x} ≤ Real.exp (-(k : ℝ)) ∧
      M_ops * Real.exp (-(k : ℝ)) ≤ P_Th := by
  have hk1 : (μ : ℝ) * Real.exp 2 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : -Real.log (P_Th / M_ops) ≤ k := le_trans (le_max_right _ _) hk
  refine ⟨poissonMeasure_real_gt_le_exp_neg μ hk1, ?_⟩
  have hexp : Real.exp (-(k : ℝ)) ≤ P_Th / M_ops := by
    calc Real.exp (-(k : ℝ))
        ≤ Real.exp (Real.log (P_Th / M_ops)) := Real.exp_le_exp.mpr (by linarith)
      _ = P_Th / M_ops := Real.exp_log (div_pos hP hM)
  calc M_ops * Real.exp (-(k : ℝ))
      ≤ M_ops * (P_Th / M_ops) := mul_le_mul_of_nonneg_left hexp hM.le
    _ = P_Th := mul_div_cancel₀ P_Th hM.ne'

/-- **`O(log n)` scaling of the jump cutoff** (`main.tex:271`): when the total number of updates
obeys `M_ops ≤ c n^d (n log n)` for `n ≥ 2`, `c ≥ 1`, and `0 < P_Th ≤ 1`, the logarithmic cutoff
term obeys `-log(P_Th / M_ops) ≤ (log(c / P_Th) / log 2 + (d + 2)) * log n`. -/
theorem jumpCutoff_le_const_mul_log {n d : ℕ} (hn : 2 ≤ n) {c P_Th M_ops : ℝ}
    (hc : 1 ≤ c) (hP0 : 0 < P_Th) (hP1 : P_Th ≤ 1) (hM0 : 0 < M_ops)
    (hM : M_ops ≤ c * (n : ℝ) ^ d * ((n : ℝ) * Real.log n)) :
    -Real.log (P_Th / M_ops) ≤
      (Real.log (c / P_Th) / Real.log 2 + ((d : ℝ) + 2)) * Real.log n := by
  have hn2 : (2 : ℝ) ≤ n := mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hlogn_pos : 0 < Real.log n := lt_of_lt_of_le hlog2 hlogn_ge
  have hcP : 1 ≤ c / P_Th := (one_le_div hP0).mpr (by linarith)
  have hlogcP_nonneg : 0 ≤ Real.log (c / P_Th) := Real.log_nonneg hcP
  have hlog_log_le : Real.log (Real.log n) ≤ Real.log n := by
    have h1 := Real.log_le_sub_one_of_pos hlogn_pos
    linarith
  have hlogM : Real.log M_ops ≤ Real.log c + ((d : ℝ) + 2) * Real.log n := by
    have h1 : Real.log M_ops ≤ Real.log (c * (n : ℝ) ^ d * ((n : ℝ) * Real.log n)) :=
      Real.log_le_log hM0 hM
    have hmul : Real.log (c * (n : ℝ) ^ d * ((n : ℝ) * Real.log n)) =
        Real.log c + (d : ℝ) * Real.log n + Real.log n + Real.log (Real.log n) := by
      have hc0 : c ≠ 0 := by linarith
      have hnd : (n : ℝ) ^ d ≠ 0 := pow_ne_zero d hn0.ne'
      rw [Real.log_mul (mul_ne_zero hc0 hnd) (mul_ne_zero hn0.ne' hlogn_pos.ne'),
        Real.log_mul hc0 hnd, Real.log_pow, Real.log_mul hn0.ne' hlogn_pos.ne']
      ring
    rw [hmul] at h1
    linarith
  have hneg : -Real.log (P_Th / M_ops) = Real.log M_ops - Real.log P_Th := by
    rw [Real.log_div hP0.ne' hM0.ne']
    ring
  have hdiv_log : Real.log c - Real.log P_Th = Real.log (c / P_Th) :=
    (Real.log_div (by linarith) hP0.ne').symm
  have hscale : Real.log (c / P_Th) ≤ (Real.log (c / P_Th) / Real.log 2) * Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogn_ge hlogcP_nonneg
  linarith

end PoissonChernoff

end Papers.arxiv_2002_02232
