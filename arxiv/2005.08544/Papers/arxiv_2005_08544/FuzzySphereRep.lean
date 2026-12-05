module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544v1,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.Exhaustion

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates
import TauCeti.RepresentationTheory.Continuous.Transport

/-!
# Unitary Irreducible Representations and `su(2)` Generators for the Fuzzy Sphere

This module constructs the finite-dimensional unitary irreducible representations $V_{d+1}$ of
$SU(2)$, the one-parameter rotation subgroups $u_{jk}(t) \in SU(2)$ aligned with the round-sphere
rotational flows $X_{jk} = x_j \partial_k - x_k \partial_j$, the conjugation action
$\alpha_g(T) = U_g T U_g^*$ on $L(V_{d+1})$, the skew-adjoint derived generators $L_{jk}$
satisfying the $\mathfrak{su}(2)$ Lie algebra relations and infinitesimal conjugation identity,
and Schur-type infinitesimal irreducibility, for Section 3.3 (`L613-632`) of Walter D. van
Suijlekom, *Gromov--Hausdorff convergence of state spaces for spectral truncations*
(`arXiv:2005.08544v1`).
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal TensorProduct

namespace Papers.arxiv_2005_08544

noncomputable section

/-! ### 1. `su(2)` Generators and One-Parameter Rotation Subgroups -/

section SU2Generators

private def fuzzyPauli (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single a 1)

private lemma fuzzyPauli_zero : fuzzyPauli 0 = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fuzzyPauli, TauCeti.pauli_apply]

private lemma fuzzyPauli_one : fuzzyPauli 1 = !![0, -Complex.I; Complex.I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fuzzyPauli, TauCeti.pauli_apply]

private lemma fuzzyPauli_two : fuzzyPauli 2 = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fuzzyPauli, TauCeti.pauli_apply]

/-- The `2 × 2` skew-Hermitian generator `A_{jk} = (1 / 4) [σ_j, σ_k] ∈ su(2)` aligned so that
`(toSO3 (su2RotSubgroup j k t))⁻¹` is the `(j, k)`-plane rotation `sphereRotFlow j k t`. -/
def su2GenMat (j k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((4 : ℂ)⁻¹) • (fuzzyPauli j * fuzzyPauli k - fuzzyPauli k * fuzzyPauli j)

theorem su2GenMat_def (j k : Fin 3) :
    su2GenMat j k = ((4 : ℂ)⁻¹) •
      (TauCeti.pauli (Pi.single j 1) * TauCeti.pauli (Pi.single k 1) -
        TauCeti.pauli (Pi.single k 1) * TauCeti.pauli (Pi.single j 1)) := by rfl

theorem su2GenMat_01 : su2GenMat 0 1 = !![Complex.I / 2, 0; 0, -(Complex.I / 2)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2GenMat, fuzzyPauli_zero, fuzzyPauli_one] <;> ring

theorem su2GenMat_02 : su2GenMat 0 2 = !![0, -(1 / 2 : ℂ); 1 / 2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2GenMat, fuzzyPauli_zero, fuzzyPauli_two] <;> ring

theorem su2GenMat_12 : su2GenMat 1 2 = !![0, Complex.I / 2; Complex.I / 2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2GenMat, fuzzyPauli_one, fuzzyPauli_two] <;> ring

theorem su2GenMat_self (j : Fin 3) : su2GenMat j j = 0 := by simp [su2GenMat]

theorem su2GenMat_antisymm (j k : Fin 3) : su2GenMat k j = -su2GenMat j k := by
  rw [su2GenMat, su2GenMat, ← smul_neg, neg_sub]

theorem su2GenMat_conjTranspose (j k : Fin 3) : (su2GenMat j k)ᴴ = -su2GenMat j k := by
  have h10 : su2GenMat 1 0 = -su2GenMat 0 1 := su2GenMat_antisymm 0 1
  have h20 : su2GenMat 2 0 = -su2GenMat 0 2 := su2GenMat_antisymm 0 2
  have h21 : su2GenMat 2 1 = -su2GenMat 1 2 := su2GenMat_antisymm 1 2
  fin_cases j <;> fin_cases k
  all_goals
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [su2GenMat_self, h10, h20, h21, su2GenMat_01, su2GenMat_02, su2GenMat_12] <;> ring

theorem su2GenMat_sq_of_ne {j k : Fin 3} (hjk : j ≠ k) :
    su2GenMat j k * su2GenMat j k = -((4 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have h10 : su2GenMat 1 0 = -su2GenMat 0 1 := su2GenMat_antisymm 0 1
  have h20 : su2GenMat 2 0 = -su2GenMat 0 2 := su2GenMat_antisymm 0 2
  have h21 : su2GenMat 2 1 = -su2GenMat 1 2 := su2GenMat_antisymm 1 2
  fin_cases j <;> fin_cases k
  all_goals first | contradiction | (
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [h10, h20, h21, su2GenMat_01, su2GenMat_02, su2GenMat_12] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num)

private lemma su2GenMat_comm_01_02 :
    su2GenMat 0 1 * su2GenMat 0 2 - su2GenMat 0 2 * su2GenMat 0 1 = -su2GenMat 1 2 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [su2GenMat_01, su2GenMat_02, su2GenMat_12] <;> ring

private lemma su2GenMat_comm_01_12 :
    su2GenMat 0 1 * su2GenMat 1 2 - su2GenMat 1 2 * su2GenMat 0 1 = su2GenMat 0 2 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [su2GenMat_01, su2GenMat_02, su2GenMat_12] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

private lemma su2GenMat_comm_02_12 :
    su2GenMat 0 2 * su2GenMat 1 2 - su2GenMat 1 2 * su2GenMat 0 2 = -su2GenMat 0 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [su2GenMat_01, su2GenMat_02, su2GenMat_12] <;> ring

private lemma fin3_lt_cases {a b : Fin 3} (h : a < b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma su2GenMat_comm_of_lt {j k l m : Fin 3} (hjk : j < k) (hlm : l < m) :
    su2GenMat j k * su2GenMat l m - su2GenMat l m * su2GenMat j k =
      (if k = l then su2GenMat j m else 0) -
      (if k = m then su2GenMat j l else 0) -
      (if j = l then su2GenMat k m else 0) +
      (if j = m then su2GenMat k l else 0) := by
  have c01_02 := su2GenMat_comm_01_02
  have c01_12 := su2GenMat_comm_01_12
  have c02_12 := su2GenMat_comm_02_12
  have c02_01 : su2GenMat 0 2 * su2GenMat 0 1 - su2GenMat 0 1 * su2GenMat 0 2 = su2GenMat 1 2 := by
    rw [← neg_sub, c01_02, neg_neg]
  have c12_01 : su2GenMat 1 2 * su2GenMat 0 1 - su2GenMat 0 1 * su2GenMat 1 2 = -su2GenMat 0 2 := by
    rw [← neg_sub, c01_12]
  have c12_02 : su2GenMat 1 2 * su2GenMat 0 2 - su2GenMat 0 2 * su2GenMat 1 2 = su2GenMat 0 1 := by
    rw [← neg_sub, c02_12, neg_neg]
  rcases fin3_lt_cases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases fin3_lt_cases hlm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [su2GenMat_self]
  · simp [c01_02]
  · simp [c01_12]
  · simp [c02_01, su2GenMat_antisymm 1 2]
  · simp [su2GenMat_self]
  · simp [c02_12]
  · simp [c12_01, su2GenMat_antisymm 0 2]
  · simp [c12_02, su2GenMat_antisymm 0 1]
  · simp [su2GenMat_self]

theorem su2GenMat_comm (j k l m : Fin 3) :
    su2GenMat j k * su2GenMat l m - su2GenMat l m * su2GenMat j k =
      (if k = l then su2GenMat j m else 0) -
      (if k = m then su2GenMat j l else 0) -
      (if j = l then su2GenMat k m else 0) +
      (if j = m then su2GenMat k l else 0) := by
  have hflip1 : ∀ a b c d : Fin 3,
      (su2GenMat a b * su2GenMat c d - su2GenMat c d * su2GenMat a b =
        (if b = c then su2GenMat a d else 0) - (if b = d then su2GenMat a c else 0) -
        (if a = c then su2GenMat b d else 0) + (if a = d then su2GenMat b c else 0)) →
      (su2GenMat b a * su2GenMat c d - su2GenMat c d * su2GenMat b a =
        (if a = c then su2GenMat b d else 0) - (if a = d then su2GenMat b c else 0) -
        (if b = c then su2GenMat a d else 0) + (if b = d then su2GenMat a c else 0)) := by
    intro a b c d h
    rw [su2GenMat_antisymm a b, neg_mul, mul_neg, sub_neg_eq_add,
      show -(su2GenMat a b * su2GenMat c d) + su2GenMat c d * su2GenMat a b =
        -(su2GenMat a b * su2GenMat c d - su2GenMat c d * su2GenMat a b) by abel, h]
    abel
  have hflip2 : ∀ a b c d : Fin 3,
      (su2GenMat a b * su2GenMat c d - su2GenMat c d * su2GenMat a b =
        (if b = c then su2GenMat a d else 0) - (if b = d then su2GenMat a c else 0) -
        (if a = c then su2GenMat b d else 0) + (if a = d then su2GenMat b c else 0)) →
      (su2GenMat a b * su2GenMat d c - su2GenMat d c * su2GenMat a b =
        (if b = d then su2GenMat a c else 0) - (if b = c then su2GenMat a d else 0) -
        (if a = d then su2GenMat b c else 0) + (if a = c then su2GenMat b d else 0)) := by
    intro a b c d h
    rw [su2GenMat_antisymm c d, mul_neg, neg_mul, sub_neg_eq_add,
      show -(su2GenMat a b * su2GenMat c d) + su2GenMat c d * su2GenMat a b =
        -(su2GenMat a b * su2GenMat c d - su2GenMat c d * su2GenMat a b) by abel, h]
    abel
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rcases lt_trichotomy l m with hlm | rfl | hml
    · exact su2GenMat_comm_of_lt hjk hlm
    · simp [su2GenMat_self]
    · exact hflip2 j k m l (su2GenMat_comm_of_lt hjk hml)
  · simp [su2GenMat_self]
  · rcases lt_trichotomy l m with hlm | rfl | hml
    · exact hflip1 k j l m (su2GenMat_comm_of_lt hkj hlm)
    · simp [su2GenMat_self]
    · exact hflip1 k j l m (hflip2 k j m l (su2GenMat_comm_of_lt hkj hml))

private def su2RotMat (j k : Fin 3) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if j = k then 1
  else ((Real.cos (t / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
    ((2 * Real.sin (t / 2) : ℂ) • su2GenMat j k)

private lemma su2RotMat_mem (j k : Fin 3) (t : ℝ) :
    su2RotMat j k t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  by_cases hjk : j = k
  · simp [su2RotMat, hjk]
  · have hsc : (Real.cos (t / 2) : ℂ) ^ 2 + (Real.sin (t / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · have hsq := su2GenMat_sq_of_ne hjk
      have hct := su2GenMat_conjTranspose j k
      simp only [su2RotMat, hjk, ↓reduceIte, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hct, Complex.star_def,
        Complex.conj_ofReal, smul_neg, map_mul, map_ofNat]
      rw [mul_add, add_mul, add_mul]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq, mul_neg, smul_neg,
        smul_smul, neg_neg]
      ext a b
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (1 : Matrix (Fin 2) (Fin 2) ℂ) a b * hsc
    · have hscC : Complex.cos ((t : ℂ) * (1 / 2)) ^ 2 +
          Complex.sin ((t : ℂ) * (1 / 2)) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
      have h10 : su2GenMat 1 0 = -su2GenMat 0 1 := su2GenMat_antisymm 0 1
      have h20 : su2GenMat 2 0 = -su2GenMat 0 2 := su2GenMat_antisymm 0 2
      have h21 : su2GenMat 2 1 = -su2GenMat 1 2 := su2GenMat_antisymm 1 2
      fin_cases j <;> fin_cases k
      all_goals first | contradiction | (
        simp [su2RotMat, h10, h20, h21, su2GenMat_01, su2GenMat_02, su2GenMat_12,
          Matrix.det_fin_two]
        ring_nf
        try simp only [Complex.I_sq]
        linear_combination hscC)

/-- One-parameter subgroup `u_{jk}(t) = exp(t A_{jk}) ∈ SU(2)`. -/
def su2RotSubgroup (j k : Fin 3) (t : ℝ) : TauCeti.SU2 :=
  ⟨su2RotMat j k t, su2RotMat_mem j k t⟩

theorem coe_su2RotSubgroup (j k : Fin 3) (t : ℝ) :
    (su2RotSubgroup j k t : Matrix (Fin 2) (Fin 2) ℂ) =
      if j = k then 1
      else ((Real.cos (t / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        ((2 * Real.sin (t / 2) : ℂ) • su2GenMat j k) := by rfl

theorem su2RotSubgroup_zero (j k : Fin 3) : su2RotSubgroup j k 0 = 1 := by
  apply Subtype.ext
  by_cases hjk : j = k <;> simp [coe_su2RotSubgroup, hjk]

theorem su2RotSubgroup_add (j k : Fin 3) (s t : ℝ) :
    su2RotSubgroup j k (s + t) = su2RotSubgroup j k s * su2RotSubgroup j k t := by
  apply Subtype.ext
  by_cases hjk : j = k
  · simp [coe_su2RotSubgroup, hjk]
  · have hsq := su2GenMat_sq_of_ne hjk
    have hcos : (Real.cos ((s + t) / 2) : ℂ) =
        Real.cos (s / 2) * Real.cos (t / 2) - Real.sin (s / 2) * Real.sin (t / 2) := by
      rw [add_div, Real.cos_add]; push_cast; rfl
    have hsin : (Real.sin ((s + t) / 2) : ℂ) =
        Real.sin (s / 2) * Real.cos (t / 2) + Real.cos (s / 2) * Real.sin (t / 2) := by
      rw [add_div, Real.sin_add]; push_cast; rfl
    simp only [Submonoid.coe_mul, coe_su2RotSubgroup, hjk, ↓reduceIte]
    rw [mul_add, add_mul, add_mul]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq, smul_neg, smul_smul]
    rw [hcos, hsin]
    ext a b
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring

theorem su2RotSubgroup_neg (j k : Fin 3) (t : ℝ) :
    su2RotSubgroup j k (-t) = (su2RotSubgroup j k t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← su2RotSubgroup_add, neg_add_cancel, su2RotSubgroup_zero]

theorem su2RotSubgroup_antisymm (j k : Fin 3) (t : ℝ) :
    su2RotSubgroup k j t = su2RotSubgroup j k (-t) := by
  apply Subtype.ext
  by_cases hjk : j = k
  · subst hjk; simp [coe_su2RotSubgroup]
  · have hkj : k ≠ j := Ne.symm hjk
    rw [coe_su2RotSubgroup, coe_su2RotSubgroup,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hkj),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
      su2GenMat_antisymm j k, neg_div, Real.cos_neg, Real.sin_neg]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast; ring

theorem su2RotSubgroup_01 (t : ℝ) : su2RotSubgroup 0 1 t = TauCeti.SU2.torusExp (t / 2) := by
  apply Subtype.ext
  rw [coe_su2RotSubgroup, TauCeti.SU2.coe_torusExp]
  ext a b
  fin_cases a <;> fin_cases b
  · simp [su2GenMat_01, Complex.exp_mul_I]; ring
  · simp [su2GenMat_01]
  · simp [su2GenMat_01]
  · suffices h : Complex.cos ((t : ℂ) / 2) + -(2 * Complex.sin ((t : ℂ) / 2) * (Complex.I / 2)) =
        Complex.exp (-((t : ℂ) / 2 * Complex.I)) by
      simpa [su2GenMat_01] using h
    rw [show -((t : ℂ) / 2 * Complex.I) = (-(t : ℂ) / 2) * Complex.I by ring,
      Complex.exp_mul_I, show -(t : ℂ) / 2 = -((t : ℂ) / 2) by ring,
      Complex.cos_neg, Complex.sin_neg]
    ring

theorem hasDerivAt_coe_su2RotSubgroup (j k : Fin 3) (a b : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ (su2RotSubgroup j k t : Matrix (Fin 2) (Fin 2) ℂ) a b)
      (su2GenMat j k a b) 0 := by
  by_cases hjk : j = k
  · subst hjk
    simpa [coe_su2RotSubgroup, su2GenMat_self] using
      hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b)
  · have hfn : (fun t : ℝ ↦ (su2RotSubgroup j k t : Matrix (Fin 2) (Fin 2) ℂ) a b) =
        fun t : ℝ ↦ (Real.cos (t / 2) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b +
          (2 : ℂ) * (Real.sin (t / 2) : ℂ) * su2GenMat j k a b := by
      funext t; simp [coe_su2RotSubgroup, hjk, mul_assoc]
    rw [hfn]
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
    have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos (t / 2) : ℂ)) 0 0 := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        ((Real.hasDerivAt_cos (0 / 2 : ℝ)).comp 0 hdiv)
      simpa [Function.comp_def] using h
    have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin (t / 2) : ℂ)) (1 / 2 : ℂ) 0 := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        ((Real.hasDerivAt_sin (0 / 2 : ℝ)).comp 0 hdiv)
      simpa [Function.comp_def] using h
    convert (hcos.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b)).add
      ((hsin.const_mul (2 : ℂ)).mul_const (su2GenMat j k a b)) using 1
    ring

private lemma toSO3_su2RotSubgroup_inv_mulVec_of_lt {j k : Fin 3} (hjk : j < k) (t : ℝ)
    (x : Fin 3 → ℝ) (l : Fin 3) :
    ((TauCeti.SU2.toSO3 (su2RotSubgroup j k t)⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) l =
      if l = j then Real.cos t * x j - Real.sin t * x k
      else if l = k then Real.sin t * x j + Real.cos t * x k
      else x l := by
  rw [← su2RotSubgroup_neg, TauCeti.SU2.coe_toSO3, TauCeti.pauliRotation_mulVec]
  set c : ℝ := Real.cos (t / 2)
  set s : ℝ := Real.sin (t / 2)
  have hcos : c ^ 2 - s ^ 2 = Real.cos t := by
    have hadd := Real.cos_add (t / 2) (t / 2)
    rw [show t / 2 + t / 2 = t by ring] at hadd
    linarith
  have hsin : 2 * s * c = Real.sin t := by
    have hadd := Real.sin_add (t / 2) (t / 2)
    rw [show t / 2 + t / 2 = t by ring] at hadd
    linarith
  have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (t / 2)
  have h01 : (su2RotSubgroup 0 1 (-t) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(c : ℂ) - (s : ℂ) * Complex.I, 0; 0, (c : ℂ) + (s : ℂ) * Complex.I] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [coe_su2RotSubgroup, su2GenMat_01, neg_div, c, s] <;> ring
  have h02 : (su2RotSubgroup 0 2 (-t) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(c : ℂ), (s : ℂ); -(s : ℂ), (c : ℂ)] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [coe_su2RotSubgroup, su2GenMat_02, neg_div, c, s] <;> ring
  have h12 : (su2RotSubgroup 1 2 (-t) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(c : ℂ), -((s : ℂ) * Complex.I); -((s : ℂ) * Complex.I), (c : ℂ)] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [coe_su2RotSubgroup, su2GenMat_12, neg_div, c, s] <;> ring
  fin_cases j <;> fin_cases k
  · exact absurd hjk (by decide)
  · fin_cases l <;>
      simp [h01, TauCeti.pauliCoord_apply, TauCeti.pauli_apply, Matrix.star_eq_conjTranspose,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · linear_combination x 0 * hcos - x 1 * hsin
    · linear_combination x 0 * hsin + x 1 * hcos
    · linear_combination x 2 * hsc
  · fin_cases l <;>
      simp [h02, TauCeti.pauliCoord_apply, TauCeti.pauli_apply, Matrix.star_eq_conjTranspose,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · linear_combination x 0 * hcos - x 2 * hsin
    · linear_combination x 1 * hsc
    · linear_combination x 0 * hsin + x 2 * hcos
  · exact absurd hjk (by decide)
  · exact absurd hjk (by decide)
  · fin_cases l <;>
      simp [h12, TauCeti.pauliCoord_apply, TauCeti.pauli_apply, Matrix.star_eq_conjTranspose,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · linear_combination x 0 * hsc
    · linear_combination x 1 * hcos - x 2 * hsin
    · linear_combination x 1 * hsin + x 2 * hcos
  · exact absurd hjk (by decide)
  · exact absurd hjk (by decide)
  · exact absurd hjk (by decide)

/-- The inverse rotation `(toSO3 (su2RotSubgroup j k t))⁻¹` acts on `ℝ³` as the `(j, k)`-plane
rotation `x_j ↦ cos t x_j - sin t x_k`, `x_k ↦ sin t x_j + cos t x_k` matching `sphereRotFlow`. -/
theorem toSO3_su2RotSubgroup_inv_mulVec (j k : Fin 3) (t : ℝ) (x : Fin 3 → ℝ) (l : Fin 3) :
    ((TauCeti.SU2.toSO3 (su2RotSubgroup j k t)⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) l =
      if j = k then x l
      else if l = j then Real.cos t * x j - Real.sin t * x k
      else if l = k then Real.sin t * x j + Real.cos t * x k
      else x l := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne)]
    exact toSO3_su2RotSubgroup_inv_mulVec_of_lt hlt t x l
  · have h1 : su2RotSubgroup j j t = 1 := Subtype.ext (by simp [coe_su2RotSubgroup])
    rw [h1, inv_one, map_one]
    simp
  · rw [su2RotSubgroup_antisymm k j t, toSO3_su2RotSubgroup_inv_mulVec_of_lt hgt (-t) x l,
      Real.cos_neg, Real.sin_neg]
    have hne : j ≠ k := hgt.ne'
    by_cases hlj : l = j <;> by_cases hlk : l = k
    · exact absurd (hlj.symm.trans hlk) hne
    · simp [hne, hlj]; ring
    · simp [hne, hne.symm, hlk]; ring
    · simp [hne, hlj, hlk]

end SU2Generators

/-! ### 2. Unitary `(d + 1)`-Dimensional Irreducible Representation of `SU(2)` -/

section UnitaryRep

/-- The `(d + 1)`-dimensional carrier Hilbert space `V_{d+1} = ℂ^{d+1}` of the spin-`d/2`
representation of `SU(2)`. -/
abbrev FuzzyV (d : ℕ) : Type := EuclideanSpace ℂ (Fin (d + 1))

private lemma sqrt_choose_ne_zero (d : ℕ) (i : Fin (d + 1)) :
    (Real.sqrt (d.choose i) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)))).ne'

/-- Diagonal basis-rescaling equivalence `x_i ↦ (√(d.choose i))⁻¹ x_i` turning
`TauCeti.SU2.symPowerModel d` into a unitary representation on `FuzzyV d`. -/
def fuzzyWeightScale (d : ℕ) : FuzzyV d ≃L[ℂ] FuzzyV d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦
        ((Real.sqrt (d.choose i) : ℂ)⁻¹) * x i
      invFun := fun x ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦
        (Real.sqrt (d.choose i) : ℂ) * x i
      left_inv := fun x ↦ by ext i; simp [sqrt_choose_ne_zero d i]
      right_inv := fun x ↦ by ext i; simp [sqrt_choose_ne_zero d i]
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }

@[simp]
theorem fuzzyWeightScale_apply (d : ℕ) (x : FuzzyV d) (i : Fin (d + 1)) :
    fuzzyWeightScale d x i = ((Real.sqrt (d.choose i) : ℂ)⁻¹) * x i := by rfl

@[simp]
theorem fuzzyWeightScale_symm_apply (d : ℕ) (x : FuzzyV d) (i : Fin (d + 1)) :
    (fuzzyWeightScale d).symm x i = (Real.sqrt (d.choose i) : ℂ) * x i := by rfl

/-- The canonical unitary `(d + 1)`-dimensional irreducible representation `U_d` of `SU(2)` on
`FuzzyV d = ℂ^{d+1}`, obtained by rescaling the weight basis of `TauCeti.SU2.symPowerModel d`. -/
def fuzzyRep (d : ℕ) : ContRepresentation ℂ TauCeti.SU2 (FuzzyV d) :=
  ContinuousLinearEquiv.congr (fuzzyWeightScale d) (TauCeti.SU2.symPowerModel d)

theorem fuzzyRep_apply (d : ℕ) (g : TauCeti.SU2) (x : FuzzyV d) :
    fuzzyRep d g x =
      fuzzyWeightScale d (TauCeti.SU2.symPowerModel d g ((fuzzyWeightScale d).symm x)) :=
  ContinuousLinearEquiv.congr_apply (fuzzyWeightScale d) (TauCeti.SU2.symPowerModel d) g x

theorem continuous_fuzzyRep (d : ℕ) : Continuous (fuzzyRep d) :=
  ContinuousLinearEquiv.continuous_congr (fuzzyWeightScale d)
    (TauCeti.SU2.continuous_symPowerModel d)

theorem isIrreducible_fuzzyRep (d : ℕ) :
    Representation.IsIrreducible (fuzzyRep d).toRepresentation :=
  ContinuousLinearEquiv.isIrreducible_congr (fuzzyWeightScale d)
    (TauCeti.SU2.isIrreducible_symPowerModel d)

/-- Coherent-state vector `v(z) = ∑_i √(d.choose i) z_0^i z_1^{d-i} e_i ∈ FuzzyV d` associated to
`z : Fin 2 → ℂ`. -/
def coherentVec (d : ℕ) (z : Fin 2 → ℂ) : FuzzyV d :=
  WithLp.toLp 2 fun i : Fin (d + 1) ↦
    (Real.sqrt (d.choose i) : ℂ) * (z 0) ^ (i : ℕ) * (z 1) ^ (d - (i : ℕ))

@[simp]
theorem coherentVec_apply (d : ℕ) (z : Fin 2 → ℂ) (i : Fin (d + 1)) :
    coherentVec d z i =
      (Real.sqrt (d.choose i) : ℂ) * (z 0) ^ (i : ℕ) * (z 1) ^ (d - (i : ℕ)) := by rfl

theorem inner_coherentVec (d : ℕ) (w z : Fin 2 → ℂ) :
    ⟪coherentVec d w, coherentVec d z⟫_ℂ =
      (star (w 0) * z 0 + star (w 1) * z 1) ^ d := by
  rw [PiLp.inner_apply, add_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [coherentVec_apply, RCLike.inner_apply, map_mul, map_pow, Complex.star_def,
    Complex.conj_ofReal]
  have hsq : (Real.sqrt (d.choose i) : ℂ) * (Real.sqrt (d.choose i) : ℂ) = (d.choose i : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (d.choose i))
  rw [mul_pow, mul_pow]
  linear_combination
    (starRingEnd ℂ (w 0)) ^ (i : ℕ) * (starRingEnd ℂ (w 1)) ^ (d - (i : ℕ)) *
      (z 0) ^ (i : ℕ) * (z 1) ^ (d - (i : ℕ)) * hsq

private lemma list_count_eq_sum_ite {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    l.count a = (l.map fun x ↦ if x = a then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = a
    · subst h; simp [ih, Nat.add_comm]
    · simp [h, ih]

private lemma multiset_count_ofFn {d : ℕ} (p : Fin d → Fin 2) (a : Fin 2) :
    Multiset.count a ((Sym.ofFn p : Sym (Fin 2) d) : Multiset (Fin 2)) =
      (Finset.univ.filter fun r : Fin d ↦ p r = a).card := by
  rw [Sym.coe_ofFn, Multiset.coe_count, list_count_eq_sum_ite, List.ofFn_eq_map, List.map_map,
    Finset.card_filter, Fin.sum_univ_def]
  rfl

private lemma sym_ofFn_eq_symm_iff (d : ℕ) (i : Fin (d + 1)) (p : Fin d → Fin 2) :
    Sym.ofFn p = (TauCeti.symFinTwoEquiv d).symm i ↔
      (Finset.univ.filter fun r : Fin d ↦ p r = 0).card = (i : ℕ) := by
  constructor
  · intro hp
    have h1 := congrArg (fun s : Sym (Fin 2) d ↦ Multiset.count (0 : Fin 2) (s : Multiset (Fin 2)))
      hp
    rw [TauCeti.coe_symFinTwoEquiv_symm_apply, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_replicate, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), add_zero,
      multiset_count_ofFn] at h1
    exact h1
  · intro hcard
    apply (TauCeti.symFinTwoEquiv d).injective
    rw [Equiv.apply_symm_apply]
    ext
    rw [TauCeti.coe_symFinTwoEquiv_apply, multiset_count_ofFn]
    exact hcard

private lemma card_filter_sym_ofFn (d : ℕ) (i : Fin (d + 1)) :
    (Finset.univ.filter fun p : Fin d → Fin 2 ↦
      Sym.ofFn p = (TauCeti.symFinTwoEquiv d).symm i).card = d.choose (i : ℕ) := by
  let S := Finset.univ.filter fun p : Fin d → Fin 2 ↦
    Sym.ofFn p = (TauCeti.symFinTwoEquiv d).symm i
  let T := (Finset.univ : Finset (Fin d)).powersetCard (i : ℕ)
  have hcard : S.card = T.card := by
    refine Finset.card_bij (fun p _ ↦ Finset.univ.filter fun r : Fin d ↦ p r = 0) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, sym_ofFn_eq_symm_iff] at hp
      simp [T, Finset.mem_powersetCard, hp]
    · intro p₁ _ p₂ _ h
      funext r
      have hr : (p₁ r = 0) ↔ (p₂ r = 0) := by simpa using Finset.ext_iff.mp h r
      match h1 : p₁ r, h2 : p₂ r with
      | 0, 0 => rfl
      | 1, 1 => rfl
      | 0, 1 => exact absurd (hr.mp h1) (by rw [h2]; decide)
      | 1, 0 => exact absurd (hr.mpr h2) (by rw [h1]; decide)
    · intro s hs
      simp only [T, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      refine ⟨fun r ↦ if r ∈ s then 0 else 1, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, sym_ofFn_eq_symm_iff]
        convert hs using 2
        ext r; by_cases hr : r ∈ s <;> simp [hr]
      · ext r; by_cases hr : r ∈ s <;> simp [hr]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma weightEquiv_tprod_const (d : ℕ) (z : Fin 2 → ℂ) :
    TauCeti.SU2.weightEquiv d (⨂ₛ[ℂ] (_ : Fin d), z) =
      (fuzzyWeightScale d).symm (coherentVec d z) := by
  have hwb : TauCeti.SU2.weightBasis d =
      ((Pi.basisFun ℂ (Fin 2)).symmetricPower d).reindex (TauCeti.symFinTwoEquiv d) :=
    DFunLike.coe_injective (funext fun i ↦ (TauCeti.SU2.weightBasis_apply d i).trans
      (Module.Basis.reindex_apply _ _ i).symm)
  ext i
  have hrepr : TauCeti.SU2.weightEquiv d (⨂ₛ[ℂ] (_ : Fin d), z) i =
      (TauCeti.SU2.weightBasis d).repr (⨂ₛ[ℂ] (_ : Fin d), z) i := by
    have h1 := ((TauCeti.SU2.weightBasis d).sum_repr (⨂ₛ[ℂ] (_ : Fin d), z)).symm
    conv_lhs => rw [h1, map_sum]
    simp [TauCeti.SU2.weightEquiv_weightBasis, EuclideanSpace.single, Pi.single_apply]
  rw [hrepr, hwb, Module.Basis.repr_reindex_apply,
    Module.Basis.symmetricPower_repr_tprod_apply]
  have hfin : (∑ᶠ p ∈ {p : Fin d → Fin 2 | Sym.ofFn p = (TauCeti.symFinTwoEquiv d).symm i},
        ∏ r : Fin d, (Pi.basisFun ℂ (Fin 2)).repr z (p r)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d → Fin 2 ↦
        Sym.ofFn p = (TauCeti.symFinTwoEquiv d).symm i),
        ∏ r : Fin d, z (p r) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    refine Finset.sum_congr (by ext p; simp) fun p _ ↦ Finset.prod_congr rfl fun r _ ↦ by simp
  rw [hfin]
  have hprod : ∀ p ∈ Finset.univ.filter (fun p : Fin d → Fin 2 ↦
      Sym.ofFn p = (TauCeti.symFinTwoEquiv d).symm i),
      (∏ r : Fin d, z (p r)) = (z 0) ^ (i : ℕ) * (z 1) ^ (d - (i : ℕ)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sym_ofFn_eq_symm_iff] at hp
    have hs1 : (Finset.univ.filter fun r : Fin d ↦ ¬p r = 0).card = d - (i : ℕ) := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (p := fun r : Fin d ↦ p r = 0)
      rw [Finset.card_univ, Fintype.card_fin, hp] at htot
      omega
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun r : Fin d ↦ p r = 0)]
    have h0 : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ p r = 0), z (p r)) = (z 0) ^ (i : ℕ) := by
      rw [Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2],
        Finset.prod_const, hp]
    have h1 : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ ¬p r = 0), z (p r)) =
        (z 1) ^ (d - (i : ℕ)) := by
      rw [Finset.prod_congr rfl fun r hr ↦ ?_, Finset.prod_const, hs1]
      have hne : p r ≠ 0 := (Finset.mem_filter.mp hr).2
      match hpr : p r with
      | 0 => exact absurd hpr hne
      | 1 => rfl
    rw [h0, h1]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, card_filter_sym_ofFn, nsmul_eq_mul]
  have hsq : (Real.sqrt (d.choose i) : ℂ) * (Real.sqrt (d.choose i) : ℂ) = (d.choose i : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (d.choose i))
  simp only [fuzzyWeightScale_symm_apply, coherentVec_apply]
  linear_combination -(z 0) ^ (i : ℕ) * (z 1) ^ (d - (i : ℕ)) * hsq

/-- `fuzzyRep d g` acts on coherent states by `g *ᵥ ·`: `U_d(g) v(z) = v(g z)`. -/
theorem fuzzyRep_coherentVec (d : ℕ) (g : TauCeti.SU2) (z : Fin 2 → ℂ) :
    fuzzyRep d g (coherentVec d z) =
      coherentVec d ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ z) := by
  rw [fuzzyRep_apply, TauCeti.SU2.symPowerModel_apply, ← weightEquiv_tprod_const,
    LinearEquiv.symm_apply_apply, TauCeti.SU2.symPower_apply_tprod, weightEquiv_tprod_const,
    ContinuousLinearEquiv.apply_symm_apply]

theorem span_coherentVec_eq_top (d : ℕ) :
    Submodule.span ℂ (Set.range (coherentVec d)) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  have hpoly : ∀ t : ℂ,
      (∑ i : Fin (d + 1), (star (x i) * (Real.sqrt (d.choose i) : ℂ)) * t ^ (i : ℕ)) = 0 := by
    intro t
    have h0 : ⟪coherentVec d ![t, 1], x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hx (coherentVec d ![t, 1])
        (Submodule.subset_span ⟨![t, 1], rfl⟩)
    have h0' : ⟪x, coherentVec d ![t, 1]⟫_ℂ = 0 := by simpa using congrArg star h0
    rw [PiLp.inner_apply] at h0'
    simpa [coherentVec_apply, RCLike.inner_apply, mul_assoc, mul_left_comm, mul_comm] using h0'
  let p : Polynomial ℂ :=
    ∑ i : Fin (d + 1), Polynomial.C (star (x i) * (Real.sqrt (d.choose i) : ℂ)) *
      Polynomial.X ^ (i : ℕ)
  have hp_zero : p = 0 := by
    by_contra hne
    have hsub : (Set.univ : Set ℂ) ⊆ (p.roots.toFinset : Set ℂ) := fun t _ ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      change Polynomial.evalRingHom t p = 0
      rw [map_sum]
      simpa using hpoly t
    exact Set.infinite_univ ((p.roots.toFinset.finite_toSet).subset hsub)
  ext i
  have hcoeff : Polynomial.lcoeff ℂ (i : ℕ) p = 0 := by rw [hp_zero, map_zero]
  rw [map_sum] at hcoeff
  have hterm : ∀ j : Fin (d + 1),
      Polynomial.lcoeff ℂ (i : ℕ)
        (Polynomial.C (star (x j) * (Real.sqrt (d.choose j) : ℂ)) * Polynomial.X ^ (j : ℕ)) =
      if j = i then star (x j) * (Real.sqrt (d.choose j) : ℂ) else 0 := fun j ↦ by
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := (Fin.val_ne_of_ne hji).symm
      simp [hji, hne]
  simp_rw [hterm] at hcoeff
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
  have hstar : star (x i) = 0 := (mul_eq_zero.mp hcoeff).resolve_right (sqrt_choose_ne_zero d i)
  simpa using congrArg star hstar

/-- `fuzzyRep d` is a unitary representation of `SU(2)` on `FuzzyV d = ℂ^{d+1}`. -/
theorem isUnitary_fuzzyRep (d : ℕ) : (fuzzyRep d).IsUnitary := by
  have hinner : ∀ g : TauCeti.SU2, ∀ x y : FuzzyV d,
      ⟪fuzzyRep d g x, fuzzyRep d g y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro g x y
    have hx : x ∈ Submodule.span ℂ (Set.range (coherentVec d)) := by
      rw [span_coherentVec_eq_top]; trivial
    have hy : y ∈ Submodule.span ℂ (Set.range (coherentVec d)) := by
      rw [span_coherentVec_eq_top]; trivial
    induction hx using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv =>
      rw [map_add, inner_add_left, inner_add_left, hu, hv]
    | smul c u _ hu =>
      rw [map_smul, inner_smul_left, inner_smul_left, hu]
    | mem u hu =>
      obtain ⟨w, rfl⟩ := hu
      induction hy using Submodule.span_induction with
      | zero => simp
      | add u v _ _ hu hv =>
        rw [map_add, inner_add_right, inner_add_right, hu, hv]
      | smul c u _ hu =>
        rw [map_smul, inner_smul_right, inner_smul_right, hu]
      | mem u hu =>
        obtain ⟨z, rfl⟩ := hu
        rw [fuzzyRep_coherentVec, fuzzyRep_coherentVec, inner_coherentVec, inner_coherentVec]
        congr 1
        have hunit : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
        have hdot : star ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) ⬝ᵥ
            ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ z) = star w ⬝ᵥ z := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunit,
            Matrix.vecMul_one]
        simpa [dotProduct, Fin.sum_univ_two] using hdot
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro g x
  have hsq : ‖fuzzyRep d g x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) (fuzzyRep d g x)
    have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [hinner g x x] at h1
    exact h1.symm.trans h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem fuzzyRep_adjoint (d : ℕ) (g : TauCeti.SU2) :
    ContinuousLinearMap.adjoint (fuzzyRep d g) = fuzzyRep d g⁻¹ :=
  (isUnitary_fuzzyRep d).adjoint_eq_inv g

theorem fuzzyRep_torusHom_single (d : ℕ) (z : Circle) (i : Fin (d + 1)) :
    fuzzyRep d (TauCeti.SU2.torusHom z) (EuclideanSpace.single i 1) =
      ((z : ℂ) ^ TauCeti.SU2.weight d i) • EuclideanSpace.single i 1 := by
  have hs : (fuzzyWeightScale d).symm (EuclideanSpace.single i 1) =
      (Real.sqrt (d.choose i) : ℂ) • EuclideanSpace.single i 1 := by
    ext j; by_cases hij : j = i <;> simp [EuclideanSpace.single, hij]
  rw [fuzzyRep_apply, hs, map_smul, TauCeti.SU2.symPowerModel_apply,
    TauCeti.SU2.weightEquiv_symm_single, TauCeti.SU2.symPower_torusHom_weightBasis,
    LinearEquiv.map_smul, TauCeti.SU2.weightEquiv_weightBasis, map_smul, map_smul]
  ext j
  by_cases hij : j = i
  · subst hij
    have hne := sqrt_choose_ne_zero d j
    simp [EuclideanSpace.single]
    field_simp [hne]
  · simp [EuclideanSpace.single, hij]

/-- Conjugation action `α_g(T) = U_g T U_g^*` of `SU(2)` on `L(V_{d+1})`. -/
def fuzzyConjugation (d : ℕ) (g : TauCeti.SU2) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    FuzzyV d →L[ℂ] FuzzyV d :=
  fuzzyRep d g * T * fuzzyRep d g⁻¹

theorem fuzzyConjugation_def (d : ℕ) (g : TauCeti.SU2) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyConjugation d g T = fuzzyRep d g * T * fuzzyRep d g⁻¹ := by rfl

@[simp]
theorem fuzzyConjugation_apply (d : ℕ) (g : TauCeti.SU2) (T : FuzzyV d →L[ℂ] FuzzyV d)
    (v : FuzzyV d) :
    fuzzyConjugation d g T v = fuzzyRep d g (T (fuzzyRep d g⁻¹ v)) := by rfl

@[simp]
theorem fuzzyConjugation_one (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyConjugation d 1 T = T := by simp [fuzzyConjugation_def]

theorem fuzzyConjugation_mul (d : ℕ) (g h : TauCeti.SU2) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyConjugation d (g * h) T = fuzzyConjugation d g (fuzzyConjugation d h T) := by
  simp [fuzzyConjugation_def, map_mul, mul_inv_rev, mul_assoc]

@[simp]
theorem fuzzyConjugation_add (d : ℕ) (g : TauCeti.SU2) (S T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyConjugation d g (S + T) = fuzzyConjugation d g S + fuzzyConjugation d g T := by
  simp [fuzzyConjugation_def, mul_add, add_mul]

@[simp]
theorem fuzzyConjugation_smul (d : ℕ) (g : TauCeti.SU2) (c : ℂ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyConjugation d g (c • T) = c • fuzzyConjugation d g T := by
  simp [fuzzyConjugation_def]

@[simp]
theorem fuzzyConjugation_comp (d : ℕ) (g : TauCeti.SU2) (S T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyConjugation d g (S * T) = fuzzyConjugation d g S * fuzzyConjugation d g T := by
  have h1 : fuzzyRep d g⁻¹ * fuzzyRep d g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  calc fuzzyRep d g * (S * T) * fuzzyRep d g⁻¹
      = fuzzyRep d g * S * (fuzzyRep d g⁻¹ * fuzzyRep d g) * T * fuzzyRep d g⁻¹ := by
        rw [h1, mul_one]; simp [mul_assoc]
    _ = (fuzzyRep d g * S * fuzzyRep d g⁻¹) * (fuzzyRep d g * T * fuzzyRep d g⁻¹) := by
        simp [mul_assoc]

@[simp]
theorem fuzzyConjugation_one_op (d : ℕ) (g : TauCeti.SU2) :
    fuzzyConjugation d g 1 = 1 := by
  rw [fuzzyConjugation_def, mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem fuzzyConjugation_adjoint (d : ℕ) (g : TauCeti.SU2) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ContinuousLinearMap.adjoint (fuzzyConjugation d g T) =
      fuzzyConjugation d g (ContinuousLinearMap.adjoint T) := by
  rw [fuzzyConjugation_def, fuzzyConjugation_def]
  change ContinuousLinearMap.adjoint ((fuzzyRep d g ∘L T) ∘L fuzzyRep d g⁻¹) = _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, fuzzyRep_adjoint,
    fuzzyRep_adjoint, inv_inv]
  rfl

@[simp]
theorem norm_fuzzyConjugation (d : ℕ) (g : TauCeti.SU2) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖fuzzyConjugation d g T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
    rw [fuzzyConjugation_apply, (isUnitary_fuzzyRep d).norm_map]
    simpa [(isUnitary_fuzzyRep d).norm_map] using T.le_opNorm (fuzzyRep d g⁻¹ v)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hinv : fuzzyRep d g⁻¹ (fuzzyRep d g v) = v := by
      have h1 : fuzzyRep d g⁻¹ * fuzzyRep d g = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      exact congrArg (fun L : FuzzyV d →L[ℂ] FuzzyV d ↦ L v) h1
    have hv : ‖T v‖ = ‖fuzzyConjugation d g T (fuzzyRep d g v)‖ := by
      rw [fuzzyConjugation_apply, (isUnitary_fuzzyRep d).norm_map, hinv]
    rw [hv]
    simpa [(isUnitary_fuzzyRep d).norm_map] using
      (fuzzyConjugation d g T).le_opNorm (fuzzyRep d g v)

theorem continuous_fuzzyConjugation (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    Continuous fun g : TauCeti.SU2 ↦ fuzzyConjugation d g T :=
  ((continuous_fuzzyRep d).mul continuous_const).mul
    ((continuous_fuzzyRep d).comp continuous_inv)

end UnitaryRep

/-! ### 3. Derived Representation `L_{jk}` and Lie Algebra Relations -/

section DerivedGenerators

private def fuzzyDiagOp (d : ℕ) (w : Fin (d + 1) → ℝ) : FuzzyV d →L[ℂ] FuzzyV d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ (w i : ℂ) * x i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }

@[simp]
private lemma fuzzyDiagOp_apply (d : ℕ) (w : Fin (d + 1) → ℝ) (x : FuzzyV d) (i : Fin (d + 1)) :
    fuzzyDiagOp d w x i = (w i : ℂ) * x i := rfl

private lemma fuzzyDiagOp_adjoint (d : ℕ) (w : Fin (d + 1) → ℝ) :
    ContinuousLinearMap.adjoint (fuzzyDiagOp d w) = fuzzyDiagOp d w := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (fuzzyDiagOp d w) (fuzzyDiagOp d w)).mpr
    fun x y ↦ ?_).symm
  simp only [PiLp.inner_apply, RCLike.inner_apply, fuzzyDiagOp_apply, map_mul,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private def fuzzyShiftUp (d : ℕ) : FuzzyV d →L[ℂ] FuzzyV d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦
        if h : 0 < (i : ℕ) then
          (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) * x ⟨(i : ℕ) - 1, by omega⟩
        else 0
      map_add' := fun x y ↦ by ext i; dsimp; split_ifs <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; dsimp; split_ifs <;> simp [mul_left_comm] }

private def fuzzyShiftDown (d : ℕ) : FuzzyV d →L[ℂ] FuzzyV d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦
        if h : (i : ℕ) < d then
          (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) * x ⟨(i : ℕ) + 1, by omega⟩
        else 0
      map_add' := fun x y ↦ by ext i; dsimp; split_ifs <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; dsimp; split_ifs <;> simp [mul_left_comm] }

@[simp]
private lemma fuzzyShiftUp_apply (d : ℕ) (x : FuzzyV d) (i : Fin (d + 1)) :
    fuzzyShiftUp d x i = if h : 0 < (i : ℕ) then
      (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) * x ⟨(i : ℕ) - 1, by omega⟩
    else 0 := rfl

@[simp]
private lemma fuzzyShiftDown_apply (d : ℕ) (x : FuzzyV d) (i : Fin (d + 1)) :
    fuzzyShiftDown d x i = if h : (i : ℕ) < d then
      (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) * x ⟨(i : ℕ) + 1, by omega⟩
    else 0 := rfl

private lemma fuzzyShiftUp_adjoint (d : ℕ) :
    ContinuousLinearMap.adjoint (fuzzyShiftUp d) = fuzzyShiftDown d := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (fuzzyShiftDown d) (fuzzyShiftUp d)).mpr
    fun x y ↦ ?_).symm
  simp only [PiLp.inner_apply, RCLike.inner_apply, fuzzyShiftDown_apply, fuzzyShiftUp_apply]
  have hL : (∑ i : Fin (d + 1), y i * starRingEnd ℂ (if h : (i : ℕ) < d then
      (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) * x ⟨(i : ℕ) + 1, by omega⟩
      else 0)) =
      ∑ i ∈ (Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) < d)).attach,
        (Real.sqrt ((((i.1 : ℕ) + 1) * (d - (i.1 : ℕ)) : ℕ) : ℝ) : ℂ) * y i.1 *
          starRingEnd ℂ (x ⟨(i.1 : ℕ) + 1, by
            have := (Finset.mem_filter.mp i.2).2; omega⟩) := by
    have hfilt : (∑ i : Fin (d + 1), y i * starRingEnd ℂ (if h : (i : ℕ) < d then
        (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) * x ⟨(i : ℕ) + 1, by omega⟩
        else 0)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) < d),
          y i * starRingEnd ℂ (if h : (i : ℕ) < d then
            (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) *
              x ⟨(i : ℕ) + 1, by omega⟩
            else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : (i : ℕ) < d <;> simp [h]
    rw [hfilt, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i.1 : ℕ) < d := (Finset.mem_filter.mp i.2).2
    simp only [hi, ↓reduceDIte, map_mul, Complex.conj_ofReal]
    ring
  have hR : (∑ i : Fin (d + 1), (if h : 0 < (i : ℕ) then
      (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) * y ⟨(i : ℕ) - 1, by omega⟩
      else 0) * starRingEnd ℂ (x i)) =
      ∑ j ∈ (Finset.univ.filter (fun j : Fin (d + 1) ↦ 0 < (j : ℕ))).attach,
        (Real.sqrt (((j.1 : ℕ) * (d - (j.1 : ℕ) + 1) : ℕ) : ℝ) : ℂ) *
          y ⟨(j.1 : ℕ) - 1, by have := (Finset.mem_filter.mp j.2).2; omega⟩ *
          starRingEnd ℂ (x j.1) := by
    have hfilt : (∑ i : Fin (d + 1), (if h : 0 < (i : ℕ) then
        (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) * y ⟨(i : ℕ) - 1, by omega⟩
        else 0) * starRingEnd ℂ (x i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ 0 < (i : ℕ)),
          (if h : 0 < (i : ℕ) then
            (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) * y ⟨(i : ℕ) - 1, by omega⟩
            else 0) * starRingEnd ℂ (x i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : 0 < (i : ℕ) <;> simp [h]
    rw [hfilt, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : 0 < (j.1 : ℕ) := (Finset.mem_filter.mp j.2).2
    simp only [hj, ↓reduceDIte]
  rw [hL, hR]
  refine Finset.sum_bij (fun i _ ↦
      ⟨⟨(i.1 : ℕ) + 1, by have := (Finset.mem_filter.mp i.2).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro i₁ _ i₂ _ h
    apply Subtype.ext; apply Fin.ext
    have := congrArg (fun z ↦ (z.1 : ℕ)) h
    dsimp at this; omega
  · intro j _
    have hj : 0 < (j.1 : ℕ) := (Finset.mem_filter.mp j.2).2
    have hjlt : (j.1 : ℕ) < d + 1 := j.1.isLt
    refine ⟨⟨⟨(j.1 : ℕ) - 1, by omega⟩, by simp; omega⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext; apply Fin.ext; dsimp; omega
  · intro i _
    have hi : (i.1 : ℕ) < d := (Finset.mem_filter.mp i.2).2
    have hnat : ((i.1 : ℕ) + 1) * (d - (i.1 : ℕ)) =
        ((i.1 : ℕ) + 1) * (d - ((i.1 : ℕ) + 1) + 1) := by
      congr 1; omega
    have hfin : (⟨(i.1 : ℕ) + 1 - 1, by omega⟩ : Fin (d + 1)) = i.1 := Fin.ext rfl
    dsimp only
    rw [hnat, hfin]

private lemma fuzzyShiftDown_adjoint (d : ℕ) :
    ContinuousLinearMap.adjoint (fuzzyShiftDown d) = fuzzyShiftUp d := by
  rw [← fuzzyShiftUp_adjoint, ContinuousLinearMap.adjoint_adjoint]

private lemma fuzzyDiag_comm_shiftUp (d : ℕ) (w : Fin (d + 1) → ℝ) (c : ℝ)
    (hw : ∀ i : Fin (d + 1), (h : 0 < (i : ℕ)) → w i - w ⟨(i : ℕ) - 1, by omega⟩ = c) :
    fuzzyDiagOp d w * fuzzyShiftUp d - fuzzyShiftUp d * fuzzyDiagOp d w =
      (c : ℂ) • fuzzyShiftUp d := by
  ext x i
  simp only [sub_apply, mul_apply_eq_comp, smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, fuzzyDiagOp_apply, fuzzyShiftUp_apply]
  split_ifs with h
  · have hc : (w i : ℂ) - (w ⟨(i : ℕ) - 1, by omega⟩ : ℂ) = (c : ℂ) := by exact_mod_cast hw i h
    linear_combination
      (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) * x ⟨(i : ℕ) - 1, by omega⟩ * hc
  · ring

private lemma fuzzyDiag_comm_shiftDown (d : ℕ) (w : Fin (d + 1) → ℝ) (c : ℝ)
    (hw : ∀ i : Fin (d + 1), (h : (i : ℕ) < d) → w i - w ⟨(i : ℕ) + 1, by omega⟩ = c) :
    fuzzyDiagOp d w * fuzzyShiftDown d - fuzzyShiftDown d * fuzzyDiagOp d w =
      (c : ℂ) • fuzzyShiftDown d := by
  ext x i
  simp only [sub_apply, mul_apply_eq_comp, smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, fuzzyDiagOp_apply, fuzzyShiftDown_apply]
  split_ifs with h
  · have hc : (w i : ℂ) - (w ⟨(i : ℕ) + 1, by omega⟩ : ℂ) = (c : ℂ) := by exact_mod_cast hw i h
    linear_combination
      (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) * x ⟨(i : ℕ) + 1, by omega⟩ * hc
  · ring

private lemma fuzzyShiftUp_comm_shiftDown (d : ℕ) :
    fuzzyShiftUp d * fuzzyShiftDown d - fuzzyShiftDown d * fuzzyShiftUp d =
      fuzzyDiagOp d (fun i ↦ (i : ℝ)) - fuzzyDiagOp d (fun i ↦ ((d - (i : ℕ) : ℕ) : ℝ)) := by
  ext x i
  simp only [sub_apply, mul_apply_eq_comp, PiLp.sub_apply,
    fuzzyShiftUp_apply, fuzzyShiftDown_apply, fuzzyDiagOp_apply]
  have hi_le : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
  have h1 : (if h : 0 < (i : ℕ) then
      (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) *
      (if h' : (i : ℕ) - 1 < d then
        (Real.sqrt (((((i : ℕ) - 1) + 1) * (d - ((i : ℕ) - 1)) : ℕ) : ℝ) : ℂ) *
          x ⟨(i : ℕ) - 1 + 1, by omega⟩ else 0) else 0) =
      (i : ℂ) * (((d - (i : ℕ) : ℕ) : ℂ) + 1) * x i := by
    by_cases h : 0 < (i : ℕ)
    · have h' : (i : ℕ) - 1 < d := by omega
      have hidx : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin (d + 1)) = i := Fin.ext (by dsimp; omega)
      have hnat : ((i : ℕ) - 1 + 1) * (d - ((i : ℕ) - 1)) = (i : ℕ) * (d - (i : ℕ) + 1) := by
        congr 1 <;> omega
      have hsq : (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) *
          (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) =
          (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
      simp only [h, h', ↓reduceDIte, hidx, hnat]
      rw [← mul_assoc, hsq]; push_cast; ring
    · have hi0 : (i : ℕ) = 0 := by omega
      simp [hi0]
  have h2 : (if h : (i : ℕ) < d then
      (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) *
      (if h' : 0 < (i : ℕ) + 1 then
        (Real.sqrt ((((i : ℕ) + 1) * (d - ((i : ℕ) + 1) + 1) : ℕ) : ℝ) : ℂ) *
          x ⟨(i : ℕ) + 1 - 1, by omega⟩ else 0) else 0) =
      ((i : ℂ) + 1) * ((d - (i : ℕ) : ℕ) : ℂ) * x i := by
    by_cases h : (i : ℕ) < d
    · have h' : 0 < (i : ℕ) + 1 := by omega
      have hidx : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin (d + 1)) = i := Fin.ext rfl
      have hnat : ((i : ℕ) + 1) * (d - ((i : ℕ) + 1) + 1) = ((i : ℕ) + 1) * (d - (i : ℕ)) := by
        congr 1; omega
      have hsq : (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) *
          (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) =
          ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
      simp only [h, h', ↓reduceDIte, hidx, hnat]
      rw [← mul_assoc, hsq]; push_cast; ring
    · have hid : d - (i : ℕ) = 0 := by omega
      simp [h, hid]
  rw [h1, h2]
  push_cast; ring

/-- Derived `gl(2, ℂ)` action on `FuzzyV d` in the orthonormal weight basis. -/
def derivedRepMat (d : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : FuzzyV d →L[ℂ] FuzzyV d :=
  A 0 0 • fuzzyDiagOp d (fun i ↦ (i : ℝ)) +
  A 1 1 • fuzzyDiagOp d (fun i ↦ ((d - (i : ℕ) : ℕ) : ℝ)) +
  A 0 1 • fuzzyShiftUp d +
  A 1 0 • fuzzyShiftDown d

theorem derivedRepMat_apply (d : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (x : FuzzyV d)
    (i : Fin (d + 1)) :
    derivedRepMat d A x i =
      ((i : ℂ) * A 0 0 + ((d - (i : ℕ) : ℕ) : ℂ) * A 1 1) * x i +
      (if h : 0 < (i : ℕ) then
        A 0 1 * (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) *
          x ⟨(i : ℕ) - 1, by omega⟩
      else 0) +
      (if h : (i : ℕ) < d then
        A 1 0 * (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) *
          x ⟨(i : ℕ) + 1, by omega⟩
      else 0) := by
  simp only [derivedRepMat, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    fuzzyDiagOp_apply, fuzzyShiftUp_apply, fuzzyShiftDown_apply]
  push_cast
  split_ifs <;> ring

theorem derivedRepMat_zero (d : ℕ) : derivedRepMat d 0 = 0 := by
  ext x i; simp [derivedRepMat_apply]

theorem derivedRepMat_add (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    derivedRepMat d (A + B) = derivedRepMat d A + derivedRepMat d B := by
  ext x i; simp only [derivedRepMat_apply, add_apply, PiLp.add_apply, Matrix.add_apply]
  split_ifs <;> ring

theorem derivedRepMat_sub (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    derivedRepMat d (A - B) = derivedRepMat d A - derivedRepMat d B := by
  ext x i; simp only [derivedRepMat_apply, sub_apply, PiLp.sub_apply, Matrix.sub_apply]
  split_ifs <;> ring

theorem derivedRepMat_neg (d : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    derivedRepMat d (-A) = -derivedRepMat d A := by
  ext x i; simp only [derivedRepMat_apply, neg_apply, PiLp.neg_apply, Matrix.neg_apply]
  split_ifs <;> ring

theorem derivedRepMat_adjoint (d : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ContinuousLinearMap.adjoint (derivedRepMat d A) = derivedRepMat d Aᴴ := by
  rw [derivedRepMat, derivedRepMat]
  simp only [map_add, map_smulₛₗ, fuzzyDiagOp_adjoint, fuzzyShiftUp_adjoint,
    fuzzyShiftDown_adjoint, Matrix.conjTranspose_apply, starRingEnd_apply]
  abel

private lemma sqrt_choose_step_down (d k : ℕ) (hk1 : 0 < k) (hk2 : k ≤ d) :
    Real.sqrt (d.choose k) * k =
      Real.sqrt ((k * (d - k + 1) : ℕ) : ℝ) * Real.sqrt (d.choose (k - 1)) := by
  have hmul : d.choose k * k = d.choose (k - 1) * (d - k + 1) := by
    have h := Nat.choose_succ_right_eq d (k - 1)
    rw [show k - 1 + 1 = k by omega, show d - (k - 1) = d - k + 1 by omega] at h
    exact h
  have hsq : (Real.sqrt (d.choose k) * k) ^ 2 =
      (Real.sqrt ((k * (d - k + 1) : ℕ) : ℝ) * Real.sqrt (d.choose (k - 1))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have hmulR : (d.choose k : ℝ) * (k : ℝ) = (d.choose (k - 1) : ℝ) * ((d - k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hmul
    push_cast at hmulR ⊢
    linear_combination (k : ℝ) * hmulR
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

private lemma sqrt_choose_step_up (d k : ℕ) (_hk : k < d) :
    Real.sqrt (d.choose k) * ((d - k : ℕ) : ℝ) =
      Real.sqrt (((k + 1) * (d - k) : ℕ) : ℝ) * Real.sqrt (d.choose (k + 1)) := by
  have hmul : d.choose (k + 1) * (k + 1) = d.choose k * (d - k) :=
    Nat.choose_succ_right_eq d k
  have hsq : (Real.sqrt (d.choose k) * ((d - k : ℕ) : ℝ)) ^ 2 =
      (Real.sqrt (((k + 1) * (d - k) : ℕ) : ℝ) * Real.sqrt (d.choose (k + 1))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have hmulR : (d.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (d.choose k : ℝ) * ((d - k : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast at hmulR ⊢
    linear_combination -((d - k : ℕ) : ℝ) * hmulR
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

/-- Infinitesimal action of `derivedRepMat d A` on a coherent state `coherentVec d z`. -/
private lemma hasDerivAt_coherentVec_curve (d : ℕ) (γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hγ0 : γ 0 = 1)
    (hγ' : ∀ a b : Fin 2, HasDerivAt (fun t ↦ γ t a b) (A a b) 0) (z : Fin 2 → ℂ) :
    HasDerivAt (fun t ↦ coherentVec d (γ t *ᵥ z))
      (derivedRepMat d A (coherentVec d z)) 0 := by
  have hcoord : ∀ a : Fin 2, HasDerivAt (fun t ↦ (γ t *ᵥ z) a) ((A *ᵥ z) a) 0 := fun a ↦ by
    have hfn : (fun t ↦ (γ t *ᵥ z) a) = fun t ↦ γ t a 0 * z 0 + γ t a 1 * z 1 := by
      funext t; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hfn]
    convert ((hγ' a 0).mul_const (z 0)).add ((hγ' a 1).mul_const (z 1)) using 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0_eq : (γ 0 *ᵥ z) = z := by rw [hγ0, Matrix.one_mulVec]
  have hpi : HasDerivAt (fun t ↦ fun i : Fin (d + 1) ↦ coherentVec d (γ t *ᵥ z) i)
      (fun i : Fin (d + 1) ↦ derivedRepMat d A (coherentVec d z) i) 0 := by
    rw [hasDerivAt_pi]
    intro i
    simp only [coherentVec_apply]
    have hpow0 : HasDerivAt (fun t ↦ ((γ t *ᵥ z) 0) ^ (i : ℕ))
        ((i : ℂ) * (z 0) ^ ((i : ℕ) - 1) * (A *ᵥ z) 0) 0 := by
      have h := (hcoord 0).pow (i : ℕ)
      rw [h0_eq] at h
      exact h
    have hpow1 : HasDerivAt (fun t ↦ ((γ t *ᵥ z) 1) ^ (d - (i : ℕ)))
        (((d - (i : ℕ) : ℕ) : ℂ) * (z 1) ^ ((d - (i : ℕ)) - 1) * (A *ᵥ z) 1) 0 := by
      have h := (hcoord 1).pow (d - (i : ℕ))
      rw [h0_eq] at h
      exact h
    have hfun : (fun t ↦ (Real.sqrt (d.choose i) : ℂ) * ((γ t *ᵥ z) 0) ^ (i : ℕ) *
        ((γ t *ᵥ z) 1) ^ (d - (i : ℕ))) =
        fun t ↦ (Real.sqrt (d.choose i) : ℂ) *
          (((γ t *ᵥ z) 0) ^ (i : ℕ) * ((γ t *ᵥ z) 1) ^ (d - (i : ℕ))) := by funext t; ring
    rw [hfun]
    convert (hpow0.mul hpow1).const_mul (Real.sqrt (d.choose i) : ℂ) using 1
    rw [h0_eq, derivedRepMat_apply]
    simp only [coherentVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hi_le : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
    have hterm0 :
        (Real.sqrt (d.choose i) : ℂ) * ((i : ℂ) * z 0 ^ ((i : ℕ) - 1) *
          (A 0 0 * z 0 + A 0 1 * z 1) * z 1 ^ (d - (i : ℕ))) =
        (i : ℂ) * A 0 0 * ((Real.sqrt (d.choose i) : ℂ) * z 0 ^ (i : ℕ) * z 1 ^ (d - (i : ℕ))) +
        (if h : 0 < (i : ℕ) then
          A 0 1 * (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) *
            ((Real.sqrt (d.choose ((i : ℕ) - 1)) : ℂ) * z 0 ^ ((i : ℕ) - 1) *
              z 1 ^ (d - ((i : ℕ) - 1)))
        else 0) := by
      by_cases h : 0 < (i : ℕ)
      · rw [dite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
        have hz0 : z 0 ^ ((i : ℕ) - 1) * z 0 = z 0 ^ (i : ℕ) := by
          rw [← pow_succ, Nat.sub_add_cancel h]
        have hz1 : z 1 ^ (d - ((i : ℕ) - 1)) = z 1 ^ (d - (i : ℕ)) * z 1 := by
          rw [show d - ((i : ℕ) - 1) = d - (i : ℕ) + 1 by omega, pow_succ]
        have hsq : (Real.sqrt (d.choose i) : ℂ) * (i : ℂ) =
            (Real.sqrt (((i : ℕ) * (d - (i : ℕ) + 1) : ℕ) : ℝ) : ℂ) *
              (Real.sqrt (d.choose ((i : ℕ) - 1)) : ℂ) := by
          exact_mod_cast sqrt_choose_step_down d (i : ℕ) h hi_le
        rw [hz1]
        linear_combination
          (Real.sqrt (d.choose i) : ℂ) * (i : ℂ) * A 0 0 * z 1 ^ (d - (i : ℕ)) * hz0 +
          A 0 1 * z 0 ^ ((i : ℕ) - 1) * z 1 ^ (d - (i : ℕ)) * z 1 * hsq
      · have hi0 : (i : ℕ) = 0 := by omega
        simp [hi0]
    have hterm1 :
        (Real.sqrt (d.choose i) : ℂ) * (z 0 ^ (i : ℕ) *
          (((d - (i : ℕ) : ℕ) : ℂ) * z 1 ^ (d - (i : ℕ) - 1) *
            (A 1 0 * z 0 + A 1 1 * z 1))) =
        ((d - (i : ℕ) : ℕ) : ℂ) * A 1 1 *
          ((Real.sqrt (d.choose i) : ℂ) * z 0 ^ (i : ℕ) * z 1 ^ (d - (i : ℕ))) +
        (if h : (i : ℕ) < d then
          A 1 0 * (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) *
            ((Real.sqrt (d.choose ((i : ℕ) + 1)) : ℂ) * z 0 ^ ((i : ℕ) + 1) *
              z 1 ^ (d - ((i : ℕ) + 1)))
        else 0) := by
      by_cases h : (i : ℕ) < d
      · rw [dite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
        have hz1 : z 1 ^ (d - (i : ℕ) - 1) * z 1 = z 1 ^ (d - (i : ℕ)) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have hz0 : z 0 ^ ((i : ℕ) + 1) = z 0 ^ (i : ℕ) * z 0 := pow_succ (z 0) (i : ℕ)
        have hsub : d - ((i : ℕ) + 1) = d - (i : ℕ) - 1 := by omega
        have hsq : (Real.sqrt (d.choose i) : ℂ) * ((d - (i : ℕ) : ℕ) : ℂ) =
            (Real.sqrt ((((i : ℕ) + 1) * (d - (i : ℕ)) : ℕ) : ℝ) : ℂ) *
              (Real.sqrt (d.choose ((i : ℕ) + 1)) : ℂ) := by
          exact_mod_cast sqrt_choose_step_up d (i : ℕ) h
        rw [hz0, hsub]
        linear_combination
          (Real.sqrt (d.choose i) : ℂ) * ((d - (i : ℕ) : ℕ) : ℂ) * A 1 1 * z 0 ^ (i : ℕ) * hz1 +
          A 1 0 * z 0 ^ (i : ℕ) * z 0 * z 1 ^ (d - (i : ℕ) - 1) * hsq
      · have hid : d - (i : ℕ) = 0 := by omega
        simp [h, hid]
    conv_rhs => rw [mul_add, hterm0, hterm1]
    ring
  exact (((EuclideanSpace.equiv (Fin (d + 1)) ℂ).symm.toContinuousLinearMap).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt 0 hpi

/-- Lie algebra homomorphism property `[dU_d(A), dU_d(B)] = dU_d([A, B])`. -/
theorem derivedRepMat_comm (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    derivedRepMat d A * derivedRepMat d B - derivedRepMat d B * derivedRepMat d A =
      derivedRepMat d (A * B - B * A) := by
  let H0 := fuzzyDiagOp d (fun i ↦ (i : ℝ))
  let H1 := fuzzyDiagOp d (fun i ↦ ((d - (i : ℕ) : ℕ) : ℝ))
  let Ep := fuzzyShiftUp d
  let Em := fuzzyShiftDown d
  have hH0H1 : H0 * H1 = H1 * H0 := by
    ext x i; simp [H0, H1, mul_apply_eq_comp]; ring
  have hH0Ep : H0 * Ep - Ep * H0 = Ep := by
    simpa [H0, Ep] using fuzzyDiag_comm_shiftUp d (fun i ↦ (i : ℝ)) 1 (fun i h ↦ by
      have : ((i : ℕ) - 1 : ℕ) + 1 = (i : ℕ) := Nat.sub_add_cancel h
      have hR : (((i : ℕ) - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast this
      linarith)
  have hH0Em : H0 * Em - Em * H0 = -Em := by
    simpa [H0, Em, neg_one_smul] using fuzzyDiag_comm_shiftDown d (fun i ↦ (i : ℝ)) (-1)
      (fun i _ ↦ by push_cast; ring)
  have hH1Ep : H1 * Ep - Ep * H1 = -Ep := by
    simpa [H1, Ep, neg_one_smul] using fuzzyDiag_comm_shiftUp d
      (fun i ↦ ((d - (i : ℕ) : ℕ) : ℝ)) (-1) (fun i h ↦ by
        have hi : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
        have : d - ((i : ℕ) - 1) = d - (i : ℕ) + 1 := by omega
        have hR : ((d - ((i : ℕ) - 1) : ℕ) : ℝ) = ((d - (i : ℕ) : ℕ) : ℝ) + 1 := by
          exact_mod_cast this
        linarith)
  have hH1Em : H1 * Em - Em * H1 = Em := by
    simpa [H1, Em] using fuzzyDiag_comm_shiftDown d (fun i ↦ ((d - (i : ℕ) : ℕ) : ℝ)) 1
      (fun i h ↦ by
        have : d - (i : ℕ) = d - ((i : ℕ) + 1) + 1 := by omega
        have hR : ((d - (i : ℕ) : ℕ) : ℝ) = ((d - ((i : ℕ) + 1) : ℕ) : ℝ) + 1 := by
          exact_mod_cast this
        linarith)
  have hEpEm : Ep * Em - Em * Ep = H0 - H1 := fuzzyShiftUp_comm_shiftDown d
  have hEpH0 : Ep * H0 = H0 * Ep - Ep := by
    calc Ep * H0 = H0 * Ep - (H0 * Ep - Ep * H0) := by abel
      _ = H0 * Ep - Ep := by rw [hH0Ep]
  have hEmH0 : Em * H0 = H0 * Em + Em := by
    calc Em * H0 = H0 * Em - (H0 * Em - Em * H0) := by abel
      _ = H0 * Em + Em := by rw [hH0Em, sub_neg_eq_add]
  have hEpH1 : Ep * H1 = H1 * Ep + Ep := by
    calc Ep * H1 = H1 * Ep - (H1 * Ep - Ep * H1) := by abel
      _ = H1 * Ep + Ep := by rw [hH1Ep, sub_neg_eq_add]
  have hEmH1 : Em * H1 = H1 * Em - Em := by
    calc Em * H1 = H1 * Em - (H1 * Em - Em * H1) := by abel
      _ = H1 * Em - Em := by rw [hH1Em]
  have hEmEp : Em * Ep = Ep * Em - (H0 - H1) := by
    calc Em * Ep = Ep * Em - (Ep * Em - Em * Ep) := by abel
      _ = Ep * Em - (H0 - H1) := by rw [hEpEm]
  change (A 0 0 • H0 + A 1 1 • H1 + A 0 1 • Ep + A 1 0 • Em) *
      (B 0 0 • H0 + B 1 1 • H1 + B 0 1 • Ep + B 1 0 • Em) -
      (B 0 0 • H0 + B 1 1 • H1 + B 0 1 • Ep + B 1 0 • Em) *
      (A 0 0 • H0 + A 1 1 • H1 + A 0 1 • Ep + A 1 0 • Em) =
    (A * B - B * A) 0 0 • H0 + (A * B - B * A) 1 1 • H1 +
    (A * B - B * A) 0 1 • Ep + (A * B - B * A) 1 0 • Em
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hH0H1, hEpH0, hEmH0,
    hEpH1, hEmH1, hEmEp, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  module

/-- The skew-adjoint `su(2)` generator `L_{jk}` in the `(d + 1)`-dimensional representation
`V_{d+1}` (`OpSystGHconvV6.tex:618-621`). -/
def fuzzyGen (d : ℕ) (j k : Fin 3) : FuzzyV d →L[ℂ] FuzzyV d :=
  derivedRepMat d (su2GenMat j k)

theorem fuzzyGen_def (d : ℕ) (j k : Fin 3) :
    fuzzyGen d j k = derivedRepMat d (su2GenMat j k) := by rfl

theorem fuzzyGen_self (d : ℕ) (j : Fin 3) : fuzzyGen d j j = 0 := by
  rw [fuzzyGen_def, su2GenMat_self, derivedRepMat_zero]

theorem fuzzyGen_antisymm (d : ℕ) (j k : Fin 3) : fuzzyGen d k j = -fuzzyGen d j k := by
  rw [fuzzyGen_def, fuzzyGen_def, su2GenMat_antisymm, derivedRepMat_neg]

theorem fuzzyGen_adjoint (d : ℕ) (j k : Fin 3) :
    ContinuousLinearMap.adjoint (fuzzyGen d j k) = -fuzzyGen d j k := by
  rw [fuzzyGen_def, derivedRepMat_adjoint, su2GenMat_conjTranspose, derivedRepMat_neg]

/-- The `su(2)` Lie bracket relation (`OpSystGHconvV6.tex:620`):
`[L_{jk}, L_{lm}] = δ_{kl} L_{jm} - δ_{km} L_{jl} - δ_{jl} L_{km} + δ_{jm} L_{kl}`. -/
theorem fuzzyGen_comm (d : ℕ) (j k l m : Fin 3) :
    fuzzyGen d j k * fuzzyGen d l m - fuzzyGen d l m * fuzzyGen d j k =
      (if k = l then fuzzyGen d j m else 0) -
      (if k = m then fuzzyGen d j l else 0) -
      (if j = l then fuzzyGen d k m else 0) +
      (if j = m then fuzzyGen d k l else 0) := by
  rw [fuzzyGen_def, fuzzyGen_def, derivedRepMat_comm, su2GenMat_comm, derivedRepMat_add,
    derivedRepMat_sub, derivedRepMat_sub]
  simp only [apply_ite (derivedRepMat d), derivedRepMat_zero, fuzzyGen_def]

theorem hasDerivAt_fuzzyRep_su2RotSubgroup_apply (d : ℕ) (j k : Fin 3) (v : FuzzyV d) :
    HasDerivAt (fun t : ℝ ↦ fuzzyRep d (su2RotSubgroup j k t) v)
      (fuzzyGen d j k v) 0 := by
  have hv : v ∈ Submodule.span ℂ (Set.range (coherentVec d)) := by
    rw [span_coherentVec_eq_top]; trivial
  induction hv using Submodule.span_induction with
  | zero => simpa using hasDerivAt_const (0 : ℝ) (0 : FuzzyV d)
  | add x y _ _ hx hy =>
    have hfun : (fun t : ℝ ↦ fuzzyRep d (su2RotSubgroup j k t) (x + y)) =
        fun t : ℝ ↦ fuzzyRep d (su2RotSubgroup j k t) x +
          fuzzyRep d (su2RotSubgroup j k t) y := funext fun t ↦ map_add _ x y
    rw [hfun, map_add]
    exact hx.add hy
  | smul c x _ hx =>
    have hfun : (fun t : ℝ ↦ fuzzyRep d (su2RotSubgroup j k t) (c • x)) =
        fun t : ℝ ↦ c • fuzzyRep d (su2RotSubgroup j k t) x := funext fun t ↦ map_smul _ c x
    rw [hfun, map_smul]
    exact hx.const_smul c
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    have hfun : (fun t : ℝ ↦ fuzzyRep d (su2RotSubgroup j k t) (coherentVec d z)) =
        fun t : ℝ ↦ coherentVec d ((su2RotSubgroup j k t : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ z) :=
      funext fun t ↦ fuzzyRep_coherentVec d (su2RotSubgroup j k t) z
    rw [hfun, fuzzyGen_def]
    exact hasDerivAt_coherentVec_curve d
      (fun t ↦ (su2RotSubgroup j k t : Matrix (Fin 2) (Fin 2) ℂ)) (su2GenMat j k)
      (by rw [su2RotSubgroup_zero]; rfl)
      (hasDerivAt_coe_su2RotSubgroup j k) z

theorem hasDerivAt_fuzzyRep_su2RotSubgroup (d : ℕ) (j k : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ fuzzyRep d (su2RotSubgroup j k t))
      (fuzzyGen d j k) 0 := by
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℂ
  let Φ : (Fin (d + 1) → FuzzyV d) →L[ℂ] (FuzzyV d →L[ℂ] FuzzyV d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f ↦ LinearMap.toContinuousLinearMap (b.toBasis.constr ℂ f)
        map_add' := fun f g ↦ by
          ext v
          simp only [LinearMap.coe_toContinuousLinearMap', add_apply,
            Module.Basis.constr_apply_fintype, Pi.add_apply, smul_add, Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by
          apply ContinuousLinearMap.ext
          intro v
          simp only [LinearMap.coe_toContinuousLinearMap', RingHom.id_apply, smul_apply,
            Module.Basis.constr_apply_fintype, Pi.smul_apply]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_comm] }
  have hΦ (L : FuzzyV d →L[ℂ] FuzzyV d) : Φ (fun i ↦ L (b i)) = L := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := (b.toBasis.sum_repr v).symm
    conv_rhs => rw [hv, map_sum]
    change (b.toBasis.constr ℂ fun i ↦ L (b i)) v = _
    rw [Module.Basis.constr_apply_fintype]
    simp only [map_smul, OrthonormalBasis.coe_toBasis]
    rfl
  have hpi : HasDerivAt (fun t : ℝ ↦ fun i : Fin (d + 1) ↦
      fuzzyRep d (su2RotSubgroup j k t) (b i))
      (fun i : Fin (d + 1) ↦ fuzzyGen d j k (b i)) 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_fuzzyRep_su2RotSubgroup_apply d j k (b i)
  have hcomp := (Φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hpi
  have hfn : (Φ.restrictScalars ℝ ∘ fun t : ℝ ↦ fun i : Fin (d + 1) ↦
      fuzzyRep d (su2RotSubgroup j k t) (b i)) =
      fun t : ℝ ↦ fuzzyRep d (su2RotSubgroup j k t) := by
    funext t; exact hΦ (fuzzyRep d (su2RotSubgroup j k t))
  rw [hfn, ContinuousLinearMap.coe_restrictScalars', hΦ] at hcomp
  exact hcomp

/-- Differentiating conjugation along `su2RotSubgroup j k t` at `t = 0` yields `[L_{jk}, T]`. -/
theorem hasDerivAt_fuzzyConjugation (d : ℕ) (j k : Fin 3) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    HasDerivAt (fun t : ℝ ↦ fuzzyConjugation d (su2RotSubgroup j k t) T)
      (fuzzyGen d j k * T - T * fuzzyGen d j k) 0 := by
  have hpos := hasDerivAt_fuzzyRep_su2RotSubgroup d j k
  have hneg : HasDerivAt (fun t : ℝ ↦ fuzzyRep d (su2RotSubgroup j k t)⁻¹)
      (-fuzzyGen d j k) 0 := by
    have hfun : (fun t : ℝ ↦ fuzzyRep d (su2RotSubgroup j k t)⁻¹) =
        (fun t : ℝ ↦ fuzzyRep d (su2RotSubgroup j k t)) ∘ fun t : ℝ ↦ -t := by
      funext t; rw [Function.comp_apply, su2RotSubgroup_neg]
    rw [hfun]
    have hpos0 : HasDerivAt (fun t : ℝ ↦ fuzzyRep d (su2RotSubgroup j k t))
        (fuzzyGen d j k) (-0) := by simpa [neg_zero] using hpos
    simpa using hpos0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hmul := (hpos.mul_const T).mul hneg
  have hval : fuzzyGen d j k * T * fuzzyRep d (su2RotSubgroup j k 0)⁻¹ +
      fuzzyRep d (su2RotSubgroup j k 0) * T * -fuzzyGen d j k =
      fuzzyGen d j k * T - T * fuzzyGen d j k := by
    rw [su2RotSubgroup_zero, inv_one, map_one, mul_one, one_mul, mul_neg, sub_eq_add_neg]
  rw [hval] at hmul
  exact hmul

/-- Schur-type infinitesimal irreducibility: any operator on `FuzzyV d` commuting with `L_{01}`
and `L_{02}` is a scalar multiple of the identity. -/
theorem eq_smul_one_of_commute_fuzzyGen (d : ℕ) {T : FuzzyV d →L[ℂ] FuzzyV d}
    (h01 : fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1 = 0)
    (h02 : fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2 = 0) :
    ∃ c : ℂ, T = c • (1 : FuzzyV d →L[ℂ] FuzzyV d) := by
  have hL01 : ∀ x : FuzzyV d, ∀ i : Fin (d + 1),
      fuzzyGen d 0 1 x i = ((2 * (i : ℂ) - d) * (Complex.I / 2)) * x i := fun x i ↦ by
    rw [fuzzyGen_def, derivedRepMat_apply]
    simp only [su2GenMat_01, Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)]
    have h00 : (!![Complex.I / 2, (0 : ℂ); 0, -(Complex.I / 2)] : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        Complex.I / 2 := rfl
    have h11 : (!![Complex.I / 2, (0 : ℂ); 0, -(Complex.I / 2)] : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
        -(Complex.I / 2) := rfl
    have h01' : (!![Complex.I / 2, (0 : ℂ); 0, -(Complex.I / 2)] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
        0 := rfl
    have h10' : (!![Complex.I / 2, (0 : ℂ); 0, -(Complex.I / 2)] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        0 := rfl
    rw [h00, h11, h01', h10']
    simp only [zero_mul]
    split_ifs <;> ring
  have hdiag : ∀ i j : Fin (d + 1), i ≠ j → T (EuclideanSpace.single j 1) i = 0 := fun i j hij ↦ by
    have h := congrArg (fun L : FuzzyV d →L[ℂ] FuzzyV d ↦ L (EuclideanSpace.single j 1) i) h01
    simp only [sub_apply, mul_apply_eq_comp, zero_apply, PiLp.sub_apply, PiLp.zero_apply] at h
    have h2 : fuzzyGen d 0 1 (EuclideanSpace.single j 1) =
        ((2 * (j : ℂ) - d) * (Complex.I / 2)) • EuclideanSpace.single j 1 := by
      ext r; rw [hL01]
      by_cases hr : r = j <;> simp [EuclideanSpace.single, hr]
    rw [hL01, h2, map_smul, PiLp.smul_apply, smul_eq_mul] at h
    have hfac : (((i : ℂ) - (j : ℂ)) * Complex.I) * T (EuclideanSpace.single j 1) i = 0 := by
      linear_combination h
    have hne : ((i : ℂ) - (j : ℂ)) * Complex.I ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij)) Complex.I_ne_zero
    exact (mul_eq_zero.mp hfac).resolve_left hne
  let lam (i : Fin (d + 1)) : ℂ := T (EuclideanSpace.single i 1) i
  have hTe : ∀ j : Fin (d + 1), T (EuclideanSpace.single j 1) =
      lam j • EuclideanSpace.single j 1 := fun j ↦ by
    ext i
    by_cases hij : i = j
    · subst hij; simp [lam, EuclideanSpace.single]
    · simp [hdiag i j hij, EuclideanSpace.single, hij]
  have hTv : ∀ v : FuzzyV d, ∀ i : Fin (d + 1), T v i = lam i * v i := fun v i ↦ by
    have hv : v = ∑ r : Fin (d + 1), v r • EuclideanSpace.single r 1 := by
      ext j
      simp [EuclideanSpace.single, Pi.single_apply]
    have hTv' : T v = ∑ r : Fin (d + 1), (lam r * v r) • EuclideanSpace.single r 1 := by
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, hTe r, smul_smul, mul_comm]
    rw [hTv']
    simp [EuclideanSpace.single, Pi.single_apply]
  have hstep : ∀ k : ℕ, (hk : k < d) → lam ⟨k + 1, by omega⟩ = lam ⟨k, by omega⟩ := by
    intro k hk
    let j0 : Fin (d + 1) := ⟨k, by omega⟩
    let j1 : Fin (d + 1) := ⟨k + 1, by omega⟩
    have h := congrArg (fun L : FuzzyV d →L[ℂ] FuzzyV d ↦ L (EuclideanSpace.single j0 1) j1) h02
    simp only [sub_apply, mul_apply_eq_comp, zero_apply, PiLp.sub_apply, PiLp.zero_apply] at h
    rw [hTe j0, map_smul, PiLp.smul_apply, smul_eq_mul, hTv] at h
    have hL02_j0 : fuzzyGen d 0 2 (EuclideanSpace.single j0 1) j1 =
        -(1 / 2 : ℂ) * (Real.sqrt (((k + 1) * (d - k) : ℕ) : ℝ) : ℂ) := by
      rw [fuzzyGen_def, derivedRepMat_apply]
      have hp : 0 < (j1 : ℕ) := by dsimp [j1]; omega
      have hne1 : j1 ≠ j0 := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [j1, j0] at this; omega
      have h1 : d - (j1 : ℕ) + 1 = d - k := by dsimp [j1]; omega
      simp only [hp, ↓reduceDIte]
      split_ifs with hlt
      · have hne2 : (⟨(j1 : ℕ) + 1, by omega⟩ : Fin (d + 1)) ≠ j0 := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp [j1, j0] at this; omega
        simp [su2GenMat_02, EuclideanSpace.single, hne1, hne2, h1, j1, j0]
      · simp [su2GenMat_02, EuclideanSpace.single, hne1, h1, j1, j0]
    rw [hL02_j0] at h
    have hne_coeff : -(1 / 2 : ℂ) * (Real.sqrt (((k + 1) * (d - k) : ℕ) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (by
        exact_mod_cast (Real.sqrt_pos.mpr
          (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.sub_pos_of_lt hk)))).ne')
    have hdiff : (lam j0 - lam j1) *
        (-(1 / 2 : ℂ) * (Real.sqrt (((k + 1) * (d - k) : ℕ) : ℝ) : ℂ)) = 0 := by
      linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne_coeff)).symm
  have hall : ∀ i : Fin (d + 1), lam i = lam 0 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih => exact (hstep k (by omega)).trans (ih (by omega))
  exact ⟨lam 0, by ext v i; simp [hTv, hall]⟩

end DerivedGenerators

end

end Papers.arxiv_2005_08544
