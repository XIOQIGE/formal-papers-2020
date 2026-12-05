module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerard 't Hooft, "Fast Vacuum Fluctuations
   and the Emergence of Quantum Mechanics", arXiv:2010.02019 (v2),
   https://arxiv.org/abs/2010.02019, DOI: https://doi.org/10.1007/s10701-021-00464-7. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Fast Torus Variables, Discrete Fourier Hamiltonian, and Permutation Exponentials

Formalization of the fast torus model, discrete Fourier Hamiltonian, Appendix A Born-rule
non-uniformity obstruction, and general permutation-matrix exponentials from Sections 1, 2, 4, 6,
and Appendix A of Gerard 't Hooft, "Fast Vacuum Fluctuations and the Emergence of Quantum
Mechanics" (arXiv:2010.02019v2).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2010_02019

open Matrix Complex

/-! ### Section 1: Fast Torus State Space and Classical Shift -/

/-- State space of $N$ periodic discrete fast variables with periods $L_0, \dots, L_{N-1}$. -/
abbrev FastState {N : ℕ} (L : Fin N → ℕ) := ∀ i : Fin N, ZMod (L i)

/-- Total discrete period $\prod_{i=0}^{N-1} L_i$ of the fast torus. -/
def fastPeriod {N : ℕ} (L : Fin N → ℕ) : ℕ := ∏ i : Fin N, L i
/-- Definitional expansion of `fastPeriod`. -/
theorem fastPeriod_def {N : ℕ} (L : Fin N → ℕ) : fastPeriod L = ∏ i : Fin N, L i := (rfl)
/-- Positivity of `fastPeriod L` when every period $L_i$ is nonzero. -/
theorem fastPeriod_pos {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] : 0 < fastPeriod L :=
  Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (NeZero.ne (L i))
/-- The cardinality of `FastState L` equals `fastPeriod L`. -/
theorem card_fastState {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    Fintype.card (FastState L) = fastPeriod L := by
  rw [Fintype.card_pi, fastPeriod_def]; simp only [ZMod.card]

/-- Single-step classical deterministic shift $x_i \mapsto x_i + 1 \pmod{L_i}$ on the torus. -/
def fastStep {N : ℕ} (L : Fin N → ℕ) : Equiv.Perm (FastState L) := Equiv.addRight (fun _ => 1)
/-- Definitional expansion of `fastStep`. -/
theorem fastStep_def {N : ℕ} (L : Fin N → ℕ) : fastStep L = Equiv.addRight (fun _ => 1) := (rfl)
/-- Pointwise coordinate formula for `fastStep`. -/
@[simp] theorem fastStep_apply {N : ℕ} (L : Fin N → ℕ) (x : FastState L) (i : Fin N) :
    fastStep L x i = x i + 1 := (rfl)
/-- Pointwise coordinate formula for `(fastStep L).symm`. -/
@[simp] theorem fastStep_symm_apply {N : ℕ} (L : Fin N → ℕ) (x : FastState L) (i : Fin N) :
    (fastStep L).symm x i = x i - 1 := by
  rw [fastStep_def, Equiv.addRight_symm]; simp [sub_eq_add_neg]

/-- Coordinate formula after $t$ classical shift steps. -/
theorem fastStep_pow_apply {N : ℕ} (L : Fin N → ℕ) (t : ℕ) (x : FastState L) (i : Fin N) :
    (fastStep L ^ t) x i = x i + (t : ZMod (L i)) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, fastStep_apply, ih, Nat.cast_succ, add_assoc]

/-- Advancing by `fastPeriod L` steps returns every fast state to itself. -/
theorem fastStep_pow_fastPeriod {N : ℕ} (L : Fin N → ℕ) (x : FastState L) :
    (fastStep L ^ fastPeriod L) x = x := by
  ext i
  rw [fastStep_pow_apply, fastPeriod_def,
    (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem L (Finset.mem_univ i)), add_zero]

/-- Unitary shift operator advancing ontological basis states. -/
def fastShiftOp {N : ℕ} (L : Fin N → ℕ) :
    Matrix (FastState L) (FastState L) ℂ := ((fastStep L)⁻¹).permMatrix ℂ
/-- Definitional expansion of `fastShiftOp`. -/
theorem fastShiftOp_def {N : ℕ} (L : Fin N → ℕ) :
    fastShiftOp L = ((fastStep L)⁻¹).permMatrix ℂ := (rfl)
/-- Matrix-entry formula for `fastShiftOp`. -/
@[simp] theorem fastShiftOp_apply {N : ℕ} (L : Fin N → ℕ)
    (x y : FastState L) : fastShiftOp L x y = if (fastStep L).symm x = y then 1 else 0 := by
  simp [fastShiftOp_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Equiv.Perm.inv_def]

/-- Action of `fastShiftOp L` on a wave function by backward translation. -/
theorem fastShiftOp_mulVec {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] (ψ : FastState L → ℂ) :
    fastShiftOp L *ᵥ ψ = fun x => ψ ((fastStep L).symm x) := by
  rw [fastShiftOp_def, Matrix.permMatrix_mulVec]; rfl

/-- `fastShiftOp L` maps `Pi.single x₀ 1` to `Pi.single (fastStep L x₀) 1`. -/
theorem fastShiftOp_mulVec_single {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (x₀ : FastState L) :
    fastShiftOp L *ᵥ Pi.single x₀ (1 : ℂ) = Pi.single (fastStep L x₀) (1 : ℂ) := by
  ext x; rw [fastShiftOp_mulVec]; simp [Pi.single_apply, Equiv.symm_apply_eq]

/-- `fastShiftOp L` belongs to the unitary group. -/
theorem fastShiftOp_mem_unitaryGroup {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    fastShiftOp L ∈ Matrix.unitaryGroup (FastState L) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, fastShiftOp_def,
    Matrix.conjTranspose_permMatrix, inv_inv, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

/-- Powers of `fastShiftOp L` correspond to permutation matrices of `(fastStep L)⁻¹ ^ t`. -/
theorem fastShiftOp_pow {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] (t : ℕ) :
    fastShiftOp L ^ t = (((fastStep L)⁻¹) ^ t).permMatrix ℂ := by
  have hpow : fastShiftOp L ^ t = Matrix.permMatrixHom (fastStep L ^ t) := by rw [map_pow]; rfl
  rw [hpow, Matrix.permMatrixHom_apply, inv_pow]

/-- Action of `fastShiftOp L ^ t` on an ontological basis vector. -/
theorem fastShiftOp_pow_mulVec_single {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (t : ℕ) (x₀ : FastState L) :
    (fastShiftOp L ^ t) *ᵥ Pi.single x₀ (1 : ℂ) = Pi.single ((fastStep L ^ t) x₀) (1 : ℂ) := by
  ext x; rw [fastShiftOp_pow, Matrix.permMatrix_mulVec, inv_pow]
  simp [Function.comp_apply, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]

/-! ### Section 2: Coprime Pair Coincidence and Full-Period Bijection -/

/-- For coprime periods $L_i, L_j$, every pair $(u, v)$ is hit at a unique $t < L_i L_j$. -/
theorem pair_coincidence_unique_mod {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    {i j : Fin N} (hcop : Nat.Coprime (L i) (L j)) (x₀ : FastState L)
    (u : ZMod (L i)) (v : ZMod (L j)) :
    ∃! t : Fin (L i * L j), (fastStep L ^ t.val) x₀ i = u ∧ (fastStep L ^ t.val) x₀ j = v := by
  have hpos : 0 < L i * L j :=
    Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.pos_of_ne_zero (NeZero.ne _))
  have : NeZero (L i * L j) := ⟨Nat.ne_of_gt hpos⟩
  let e := ZMod.chineseRemainder hcop
  let z : ZMod (L i * L j) := e.symm (u - x₀ i, v - x₀ j)
  refine ⟨⟨z.val, ZMod.val_lt z⟩, ?_, ?_⟩
  · have h12 : (((z.val : ℕ) : ZMod (L i)), ((z.val : ℕ) : ZMod (L j))) =
        (u - x₀ i, v - x₀ j) := by
      have hmap : e ((z.val : ℕ) : ZMod (L i * L j)) =
          (((z.val : ℕ) : ZMod (L i)), ((z.val : ℕ) : ZMod (L j))) := map_natCast e z.val
      rw [← hmap, ZMod.natCast_zmod_val, e.apply_symm_apply]
    have h1 : (z.val : ZMod (L i)) = u - x₀ i := congr_arg Prod.fst h12
    have h2 : (z.val : ZMod (L j)) = v - x₀ j := congr_arg Prod.snd h12
    dsimp only; rw [fastStep_pow_apply, fastStep_pow_apply, h1, h2]
    exact ⟨add_sub_cancel _ _, add_sub_cancel _ _⟩
  · rintro ⟨t, ht⟩ ⟨h1, h2⟩
    rw [fastStep_pow_apply] at h1 h2
    have he : e (t : ZMod (L i * L j)) = (u - x₀ i, v - x₀ j) := by
      rw [map_natCast]; exact Prod.ext (eq_sub_of_add_eq' h1) (eq_sub_of_add_eq' h2)
    have hval := congr_arg ZMod.val ((e.eq_symm_apply).mpr he)
    rw [ZMod.val_natCast_of_lt ht] at hval; exact Fin.ext hval

/-- When the periods $L_i$ are pairwise coprime, one full period bijects onto `FastState L`. -/
theorem fastStep_fullPeriod_bijective {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (hcop : Pairwise (fun i j => Nat.Coprime (L i) (L j))) (x₀ : FastState L) :
    Function.Bijective (fun t : Fin (fastPeriod L) => (fastStep L ^ t.val) x₀) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun y => ?_, by
    rw [Fintype.card_fin, card_fastState]⟩
  let a : Fin N → ℕ := fun i => (y i - x₀ i).val
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin N)), L i ≠ 0 := fun i _ => NeZero.ne (L i)
  have pp : Set.Pairwise (Finset.univ : Finset (Fin N)) (fun i j => Nat.Coprime (L i) (L j)) :=
    fun i _ j _ hij => hcop hij
  let res := Nat.chineseRemainderOfFinset a L Finset.univ hs pp
  have hlt : res.1 < fastPeriod L := by
    simpa [fastPeriod_def] using Nat.chineseRemainderOfFinset_lt_prod a L hs pp
  refine ⟨⟨res.1, hlt⟩, ?_⟩
  ext i; dsimp only
  rw [fastStep_pow_apply, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (res.2 i (Finset.mem_univ i)),
    show (a i : ZMod (L i)) = y i - x₀ i from ZMod.natCast_zmod_val _, add_sub_cancel]

/-! ### Section 3: Momentum Eigenvalues, Eigenstates, Unitary DFT, and Fast Hamiltonian -/

/-- Discrete momentum eigenvalue $p_i(n) = 2\pi n_i / L_i$ in coordinate $i$. -/
noncomputable def fastMomentum {N : ℕ} (L : Fin N → ℕ) (n : FastState L) (i : Fin N) : ℝ :=
  2 * Real.pi * ((n i).val : ℝ) / (L i : ℝ)
/-- Definitional expansion of `fastMomentum`. -/
theorem fastMomentum_def {N : ℕ} (L : Fin N → ℕ) (n : FastState L) :
    fastMomentum L n = fun i => 2 * Real.pi * ((n i).val : ℝ) / (L i : ℝ) := (rfl)
/-- Pointwise evaluation formula for `fastMomentum`. -/
@[simp] theorem fastMomentum_apply {N : ℕ} (L : Fin N → ℕ) (n : FastState L) (i : Fin N) :
    fastMomentum L n i = 2 * Real.pi * ((n i).val : ℝ) / (L i : ℝ) := (rfl)

/-- Total fast energy $E(n) = \sum_{i=0}^{N-1} p_i(n)$. -/
noncomputable def fastEnergy {N : ℕ} (L : Fin N → ℕ) (n : FastState L) : ℝ :=
  ∑ i : Fin N, fastMomentum L n i
/-- Definitional expansion of `fastEnergy`. -/
theorem fastEnergy_def {N : ℕ} (L : Fin N → ℕ) :
    fastEnergy L = fun n => ∑ i : Fin N, fastMomentum L n i := (rfl)
/-- Pointwise evaluation formula for `fastEnergy`. -/
theorem fastEnergy_apply {N : ℕ} (L : Fin N → ℕ) (n : FastState L) :
    fastEnergy L n = ∑ i : Fin N, fastMomentum L n i := (rfl)

/-- Non-negativity of each coordinate momentum `fastMomentum`. -/
theorem fastMomentum_nonneg {N : ℕ} (L : Fin N → ℕ) (n : FastState L) (i : Fin N) :
    0 ≤ fastMomentum L n i := by rw [fastMomentum_apply]; positivity
/-- Non-negativity of the total fast energy `fastEnergy`. -/
theorem fastEnergy_nonneg {N : ℕ} (L : Fin N → ℕ) (n : FastState L) : 0 ≤ fastEnergy L n :=
  Finset.sum_nonneg fun i _ => fastMomentum_nonneg L n i
/-- The zero-momentum state has zero fast energy. -/
theorem fastEnergy_zero {N : ℕ} (L : Fin N → ℕ) : fastEnergy L 0 = 0 := by simp [fastEnergy_apply]

/-- A fast momentum mode has zero energy if and only if it is the zero mode. -/
theorem fastEnergy_eq_zero_iff {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] (n : FastState L) :
    fastEnergy L n = 0 ↔ n = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact fastEnergy_zero L⟩
  rw [fastEnergy_apply, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => fastMomentum_nonneg L n i)]
    at h
  ext i
  have hi := h i (Finset.mem_univ i); rw [fastMomentum_apply] at hi
  have hL : (L i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L i))
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact (ZMod.val_eq_zero (n i)).mp (Nat.cast_eq_zero.mp
    ((mul_eq_zero.mp ((div_eq_zero_iff.mp hi).resolve_right hL)).resolve_left hpi))

/-- Every nonzero fast momentum mode has strictly positive fast energy. -/
theorem fastEnergy_pos_of_ne_zero {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    {n : FastState L} (hn : n ≠ 0) : 0 < fastEnergy L n :=
  lt_of_le_of_ne (fastEnergy_nonneg L n) fun h => hn ((fastEnergy_eq_zero_iff L n).mp h.symm)

private lemma norm_stdAddChar {k : ℕ} [NeZero k] (a : ZMod k) : ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

private lemma star_stdAddChar {k : ℕ} [NeZero k] (a : ZMod k) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have hnorm : ‖ZMod.stdAddChar a‖ = 1 := norm_stdAddChar a
  have hne : ZMod.stdAddChar a ≠ 0 := fun h0 => by simp [h0] at hnorm
  have h1 : ZMod.stdAddChar a * star (ZMod.stdAddChar a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have h2 : ZMod.stdAddChar a * ZMod.stdAddChar (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma sum_stdAddChar_mul {k : ℕ} [NeZero k] (t : ZMod k) :
    ∑ y : ZMod k, ZMod.stdAddChar (t * y) = if t = 0 then (k : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar k h)

/-- Normalized plane-wave energy eigenstate on `FastState L` with mode `n`. -/
noncomputable def fastEigenstate {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] (n : FastState L) :
    FastState L → ℂ :=
  fun x => ((Real.sqrt (fastPeriod L) : ℝ) : ℂ)⁻¹ * ∏ i : Fin N, ZMod.stdAddChar (n i * x i)
/-- Definitional expansion of `fastEigenstate`. -/
theorem fastEigenstate_def {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] (n : FastState L) :
    fastEigenstate L n = fun x =>
      ((Real.sqrt (fastPeriod L) : ℝ) : ℂ)⁻¹ * ∏ i : Fin N, ZMod.stdAddChar (n i * x i) := (rfl)
/-- Pointwise evaluation formula for `fastEigenstate`. -/
@[simp] theorem fastEigenstate_apply {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (n x : FastState L) : fastEigenstate L n x =
      ((Real.sqrt (fastPeriod L) : ℝ) : ℂ)⁻¹ * ∏ i : Fin N, ZMod.stdAddChar (n i * x i) := (rfl)

/-- The plane-wave eigenstates `fastEigenstate L n` form an orthonormal basis. -/
theorem fastEigenstate_orthonormal {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (n m : FastState L) :
    ∑ x : FastState L, star (fastEigenstate L n x) * fastEigenstate L m x =
      if n = m then 1 else 0 := by
  have hsqrt :
      ((Real.sqrt (fastPeriod L) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (fastPeriod L) : ℝ) : ℂ)⁻¹ =
        (fastPeriod L : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  have hre : star ((Real.sqrt (fastPeriod L) : ℝ) : ℂ) = ((Real.sqrt (fastPeriod L) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hterm : ∀ x : FastState L,
      star (fastEigenstate L n x) * fastEigenstate L m x =
        (fastPeriod L : ℂ)⁻¹ * ∏ i : Fin N, ZMod.stdAddChar ((m i - n i) * x i) := fun x => by
    simp only [fastEigenstate_apply, star_mul', star_prod, star_inv₀, hre, star_stdAddChar]
    rw [mul_mul_mul_comm, hsqrt, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    rw [← AddChar.map_add_eq_mul, sub_mul, add_comm, sub_eq_add_neg]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [(Fintype.prod_sum (fun i y => ZMod.stdAddChar ((m i - n i) * y))).symm]
  simp_rw [sum_stdAddChar_mul]
  by_cases hnm : n = m
  · subst hnm; simp only [sub_self, ↓reduceIte]
    rw [← Nat.cast_prod, ← fastPeriod_def,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (fastPeriod_pos L).ne')]
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, m i - n i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hnm (funext fun i => (sub_eq_zero.mp (hall i)).symm)
    have hprod0 : (∏ i : Fin N, if m i - n i = 0 then (L i : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h => (hi₀ h).elim)
    simp [hnm, hprod0]

/-- Each plane wave `fastEigenstate L n` is an eigenvector of `fastShiftOp L`. -/
theorem fastShiftOp_mulVec_eigenstate {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (n : FastState L) :
    fastShiftOp L *ᵥ fastEigenstate L n =
      Complex.exp (-(Complex.I * (fastEnergy L n : ℂ))) • fastEigenstate L n := by
  ext x; rw [fastShiftOp_mulVec, Pi.smul_apply, smul_eq_mul]; dsimp only
  rw [fastEigenstate_apply, fastEigenstate_apply]
  have hchar : ∀ i : Fin N, ZMod.stdAddChar (n i * (fastStep L).symm x i) =
      Complex.exp (-(Complex.I * (fastMomentum L n i : ℂ))) * ZMod.stdAddChar (n i * x i) := by
    intro i
    rw [fastStep_symm_apply, mul_sub, mul_one, sub_eq_add_neg, add_comm, AddChar.map_add_eq_mul]
    congr 1
    have hneg : -(n i) = ((-((n i).val : ℤ) : ℤ) : ZMod (L i)) := by simp
    rw [hneg, ZMod.stdAddChar_coe]; congr 1; rw [fastMomentum_apply]; push_cast; ring
  simp_rw [hchar, Finset.prod_mul_distrib, ← Complex.exp_sum]
  have hesum : ∑ i : Fin N, -(Complex.I * (fastMomentum L n i : ℂ)) =
      -(Complex.I * (fastEnergy L n : ℂ)) := by
    rw [fastEnergy_apply, Finset.sum_neg_distrib]; push_cast; rw [← Finset.mul_sum]
  rw [hesum]; ring

/-- Unitary discrete Fourier transform matrix whose columns are `fastEigenstate L n`. -/
noncomputable def fastDFTMatrix {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    Matrix (FastState L) (FastState L) ℂ := Matrix.of fun x n => fastEigenstate L n x
/-- Definitional expansion of `fastDFTMatrix`. -/
theorem fastDFTMatrix_def {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    fastDFTMatrix L = Matrix.of fun x n => fastEigenstate L n x := (rfl)
/-- Matrix-entry formula for `fastDFTMatrix`. -/
theorem fastDFTMatrix_apply {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] (x n : FastState L) :
    fastDFTMatrix L x n = fastEigenstate L n x := (rfl)

/-- Left unitarity `(fastDFTMatrix L)ᴴ * fastDFTMatrix L = 1`. -/
theorem fastDFTMatrix_conjTranspose_mul_self {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    (fastDFTMatrix L)ᴴ * fastDFTMatrix L = 1 := by
  ext n m; rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [Matrix.conjTranspose_apply, fastDFTMatrix_apply] using fastEigenstate_orthonormal L n m
/-- Right unitarity `fastDFTMatrix L * (fastDFTMatrix L)ᴴ = 1`. -/
theorem fastDFTMatrix_mul_conjTranspose_self {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    fastDFTMatrix L * (fastDFTMatrix L)ᴴ = 1 :=
  _root_.mul_eq_one_comm.mp (fastDFTMatrix_conjTranspose_mul_self L)
/-- `fastDFTMatrix L` belongs to the unitary group. -/
theorem fastDFTMatrix_mem_unitaryGroup {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    fastDFTMatrix L ∈ Matrix.unitaryGroup (FastState L) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact fastDFTMatrix_mul_conjTranspose_self L

/-- Momentum operator $p_i$ in coordinate $i$, diagonalized by `fastDFTMatrix L`. -/
noncomputable def fastMomentumOp {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] (i : Fin N) :
    Matrix (FastState L) (FastState L) ℂ :=
  fastDFTMatrix L * Matrix.diagonal (fun n => (fastMomentum L n i : ℂ)) * (fastDFTMatrix L)ᴴ
/-- Definitional expansion of `fastMomentumOp`. -/
theorem fastMomentumOp_def {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] (i : Fin N) :
    fastMomentumOp L i =
      fastDFTMatrix L * Matrix.diagonal (fun n => (fastMomentum L n i : ℂ)) * (fastDFTMatrix L)ᴴ :=
  (rfl)
/-- Matrix-entry spectral expansion of `fastMomentumOp`. -/
theorem fastMomentumOp_apply {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (i : Fin N) (x y : FastState L) : fastMomentumOp L i x y = ∑ n : FastState L,
      fastEigenstate L n x * (fastMomentum L n i : ℂ) * star (fastEigenstate L n y) := by
  simp [fastMomentumOp_def, Matrix.mul_apply, Matrix.diagonal, fastDFTMatrix_apply]

/-- Fast free Hamiltonian $H_0 = \sum_i p_i$ diagonalized by `fastDFTMatrix L`. -/
noncomputable def fastHam {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    Matrix (FastState L) (FastState L) ℂ :=
  fastDFTMatrix L * Matrix.diagonal (fun n => (fastEnergy L n : ℂ)) * (fastDFTMatrix L)ᴴ
/-- Definitional expansion of `fastHam`. -/
theorem fastHam_def {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] : fastHam L =
    fastDFTMatrix L * Matrix.diagonal (fun n => (fastEnergy L n : ℂ)) * (fastDFTMatrix L)ᴴ := (rfl)
/-- Matrix-entry spectral expansion of `fastHam`. -/
theorem fastHam_apply {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] (x y : FastState L) :
    fastHam L x y = ∑ n : FastState L,
      fastEigenstate L n x * (fastEnergy L n : ℂ) * star (fastEigenstate L n y) := by
  simp [fastHam_def, Matrix.mul_apply, Matrix.diagonal, fastDFTMatrix_apply]

/-- Decomposition $H_0 = \sum_{i=0}^{N-1} p_i$ as a sum of momentum operators. -/
theorem fastHam_eq_sum_momentumOp {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    fastHam L = ∑ i : Fin N, fastMomentumOp L i := by
  have hdiag :
      Matrix.diagonal (fun n : FastState L => (fastEnergy L n : ℂ)) =
        ∑ i : Fin N, Matrix.diagonal (fun n : FastState L => (fastMomentum L n i : ℂ)) := by
    ext n m; rw [Matrix.sum_apply]
    by_cases hnm : n = m
    · subst hnm; simp [fastEnergy_apply]
    · simp [hnm]
  rw [fastHam_def, hdiag, Matrix.mul_sum, Matrix.sum_mul]; rfl

private lemma unitary_diag_real_isHermitian {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (U : Matrix (FastState L) (FastState L) ℂ) (f : FastState L → ℝ) :
    (U * Matrix.diagonal (fun n => (f n : ℂ)) * Uᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; ext n m; by_cases hnm : n = m <;> simp [hnm]

/-- Each momentum operator `fastMomentumOp L i` is Hermitian. -/
theorem fastMomentumOp_isHermitian {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] (i : Fin N) :
    (fastMomentumOp L i).IsHermitian :=
  unitary_diag_real_isHermitian L (fastDFTMatrix L) (fun n => fastMomentum L n i)

/-- Momentum operators in different coordinates commute. -/
theorem fastMomentumOp_commute {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] (i j : Fin N) :
    Commute (fastMomentumOp L i) (fastMomentumOp L j) := by
  let U := fastDFTMatrix L
  let D : Fin N → Matrix (FastState L) (FastState L) ℂ :=
    fun k => Matrix.diagonal (fun n => (fastMomentum L n k : ℂ))
  have hmul : ∀ a b : Fin N, fastMomentumOp L a * fastMomentumOp L b = U * (D a * D b) * Uᴴ :=
    fun a b => by
      simp only [fastMomentumOp_def, U, D, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ, fastDFTMatrix_conjTranspose_mul_self, Matrix.one_mul]
  have hdcomm : D i * D j = D j * D i := by
    dsimp [D]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext n; exact mul_comm _ _
  rw [Commute, SemiconjBy, hmul i j, hmul j i, hdcomm]

/-- The fast Hamiltonian `fastHam L` is Hermitian. -/
theorem fastHam_isHermitian {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    (fastHam L).IsHermitian := unitary_diag_real_isHermitian L (fastDFTMatrix L) (fastEnergy L)

/-- Each plane wave `fastEigenstate L n` is an eigenvector of `fastHam L`. -/
theorem fastHam_mulVec_eigenstate {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (n : FastState L) :
    fastHam L *ᵥ fastEigenstate L n = (fastEnergy L n : ℂ) • fastEigenstate L n := by
  have heig : fastEigenstate L n = fastDFTMatrix L *ᵥ Pi.single n (1 : ℂ) := by
    ext x; rw [Matrix.mulVec_single_one, Matrix.col_apply, fastDFTMatrix_apply]
  rw [fastHam_def, heig, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (fastDFTMatrix L * _) (fastDFTMatrix L)ᴴ (fastDFTMatrix L),
    fastDFTMatrix_conjTranspose_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    Matrix.diagonal_mulVec_single, mul_one]
  ext x; simp [Matrix.mulVec_single, fastDFTMatrix_apply, mul_comm]

private lemma pi_exp_apply {ι : Type*} (v : ι → ℂ) (i : ι) :
    NormedSpace.exp v i = Complex.exp (v i) := by
  rw [NormedSpace.exp_eq_tsum_rat (𝔸 := ι → ℂ), Complex.exp_eq_exp_ℂ,
    NormedSpace.exp_eq_tsum_rat (𝔸 := ℂ)]
  have hs : Summable (fun k : ℕ => (k.factorial⁻¹ : ℚ) • v ^ k) :=
    Pi.summable.mpr fun j => by
      simpa [Pi.smul_apply, Pi.pow_apply] using NormedSpace.expSeries_summable' (𝕂 := ℚ) (v j)
  simpa [Pi.smul_apply, Pi.pow_apply] using Pi.tsum_apply hs

/-- The unit-time propagator $\exp(-i H_0)$ equals the classical shift operator `fastShiftOp L`. -/
theorem exp_fastHam_eq_fastShiftOp {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    NormedSpace.exp (-Complex.I • fastHam L) = fastShiftOp L := by
  let U := fastDFTMatrix L
  have hunit : IsUnit U :=
    ⟨⟨U, Uᴴ, fastDFTMatrix_mul_conjTranspose_self L, fastDFTMatrix_conjTranspose_mul_self L⟩, rfl⟩
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv (fastDFTMatrix_mul_conjTranspose_self L)
  let d : FastState L → ℂ := fun n => -(Complex.I * (fastEnergy L n : ℂ))
  have hconj : -Complex.I • fastHam L = U * Matrix.diagonal d * U⁻¹ := by
    rw [hinv, fastHam_def, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2; ext n m; by_cases hnm : n = m <;> simp [hnm, d, neg_mul]
  have hexp : NormedSpace.exp (-Complex.I • fastHam L) =
      U * Matrix.diagonal (fun n => Complex.exp (d n)) * Uᴴ := by
    rw [hconj, Matrix.exp_conj _ _ hunit, hinv, Matrix.exp_diagonal]
    congr 2; ext n m; by_cases hnm : n = m
    · subst hnm; simp only [Matrix.diagonal_apply_eq]; exact pi_exp_apply d n
    · simp [hnm]
  have hmulU : NormedSpace.exp (-Complex.I • fastHam L) * U = fastShiftOp L * U := by
    rw [hexp, Matrix.mul_assoc, Matrix.mul_assoc, fastDFTMatrix_conjTranspose_mul_self,
      Matrix.mul_one]
    ext x n
    have hcol : (fastShiftOp L * U) x n = (fastShiftOp L *ᵥ fastEigenstate L n) x := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, U, fastDFTMatrix_apply]
    rw [hcol, fastShiftOp_mulVec_eigenstate, Pi.smul_apply, smul_eq_mul]
    simp [Matrix.mul_diagonal, d, U, fastDFTMatrix_apply, mul_comm]
  calc NormedSpace.exp (-Complex.I • fastHam L)
      = (NormedSpace.exp (-Complex.I • fastHam L) * U) * Uᴴ := by
        rw [Matrix.mul_assoc, fastDFTMatrix_mul_conjTranspose_self, Matrix.mul_one]
    _ = fastShiftOp L := by
        rw [hmulU, Matrix.mul_assoc, fastDFTMatrix_mul_conjTranspose_self, Matrix.mul_one]

/-- Integer-time evolution $\exp(-i t H_0) = U_{\mathrm{shift}}^t$. -/
theorem exp_fastHam_nat_eq_fastShiftOp_pow {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (t : ℕ) : NormedSpace.exp (-(Complex.I * (t : ℂ)) • fastHam L) = fastShiftOp L ^ t := by
  have hsmul : -(Complex.I * (t : ℂ)) • fastHam L = t • (-Complex.I • fastHam L) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ t, smul_smul]; ring_nf
  rw [hsmul, Matrix.exp_nsmul, exp_fastHam_eq_fastShiftOp]

/-! ### Section 4: Fast Ground State, Uniform Born Rule, and Appendix A Non-Uniformity -/

/-- Zero-energy ground state of the fast variables, constant across `FastState L`. -/
noncomputable def fastGroundState {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    FastState L → ℂ := fastEigenstate L 0
/-- Definitional expansion of `fastGroundState`. -/
theorem fastGroundState_def {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    fastGroundState L = fastEigenstate L 0 := (rfl)
/-- Constant amplitude of `fastGroundState` across all fast configurations. -/
@[simp] theorem fastGroundState_apply {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (x : FastState L) : fastGroundState L x = ((Real.sqrt (fastPeriod L) : ℝ) : ℂ)⁻¹ := by
  simp [fastGroundState_def]

/-- Normalization of `fastGroundState` to total Born probability $1$. -/
theorem fastGroundState_norm_sq_sum {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    ∑ x : FastState L, ‖fastGroundState L x‖ ^ 2 = 1 := by
  have hpos : (0 : ℝ) < fastPeriod L := Nat.cast_pos.mpr (fastPeriod_pos L)
  have hterm : ∀ x : FastState L, ‖fastGroundState L x‖ ^ 2 = (fastPeriod L : ℝ)⁻¹ := fun x => by
    rw [fastGroundState_apply, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_fastState, nsmul_eq_mul]
  exact mul_inv_cancel₀ hpos.ne'

/-- `fastGroundState L` lies in the zero-energy eigenspace of `fastHam L`. -/
theorem fastHam_mulVec_groundState {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)] :
    fastHam L *ᵥ fastGroundState L = 0 := by
  rw [fastGroundState_def, fastHam_mulVec_eigenstate, fastEnergy_zero, Complex.ofReal_zero,
    zero_smul]

/-- Every pure energy eigenstate has uniform Born probability `(fastPeriod L : ℝ)⁻¹`. -/
theorem fastEigenstate_born_uniform {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (n x : FastState L) : ‖fastEigenstate L n x‖ ^ 2 = (fastPeriod L : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < fastPeriod L := Nat.cast_pos.mpr (fastPeriod_pos L)
  rw [fastEigenstate_apply, norm_mul, norm_prod,
    Finset.prod_eq_one (fun i _ => norm_stdAddChar _), mul_one, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le]

/-- Any non-uniform Born distribution on `FastState L` requires at least two nonzero modes. -/
theorem nonuniform_state_has_two_modes {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    {ψ : FastState L → ℂ} (hnonunif : ∃ x y, ‖ψ x‖ ^ 2 ≠ ‖ψ y‖ ^ 2) :
    ∃ n m : FastState L, n ≠ m ∧
      ((fastDFTMatrix L)ᴴ *ᵥ ψ) n ≠ 0 ∧ ((fastDFTMatrix L)ᴴ *ᵥ ψ) m ≠ 0 := by
  let c : FastState L → ℂ := (fastDFTMatrix L)ᴴ *ᵥ ψ
  have hrecon : ψ = fastDFTMatrix L *ᵥ c := by
    dsimp [c]; rw [Matrix.mulVec_mulVec, fastDFTMatrix_mul_conjTranspose_self, Matrix.one_mulVec]
  by_contra hnot; push Not at hnot
  obtain ⟨x, y, hxy⟩ := hnonunif
  by_cases hall : ∀ n : FastState L, c n = 0
  · exact hxy (by simp [show ψ = 0 by rw [hrecon, show c = 0 from funext hall, Matrix.mulVec_zero]])
  · push Not at hall; obtain ⟨n₀, hn₀⟩ := hall
    have hother : ∀ n : FastState L, n ≠ n₀ → c n = 0 := fun n hne => by
      by_contra hcn
      exact hn₀ (hnot n n₀ hne hcn)
    have hsingle : ∀ z : FastState L, ψ z = fastEigenstate L n₀ z * c n₀ := fun z => by
      rw [hrecon, Matrix.mulVec, dotProduct, Finset.sum_eq_single n₀]
      · simp [fastDFTMatrix_apply]
      · intro n _ hne; simp [hother n hne]
      · intro hmem; exact (hmem (Finset.mem_univ n₀)).elim
    apply hxy
    rw [hsingle x, hsingle y, norm_mul, norm_mul, mul_pow, mul_pow,
      fastEigenstate_born_uniform L n₀ x, fastEigenstate_born_uniform L n₀ y]

private noncomputable def fastPlaneChar {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (d x : FastState L) : ℂ := ∏ i : Fin N, ZMod.stdAddChar (d i * x i)

private lemma fastPlaneChar_norm {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (d x : FastState L) : ‖fastPlaneChar L d x‖ = 1 := by
  rw [fastPlaneChar, norm_prod]; exact Finset.prod_eq_one fun i _ => norm_stdAddChar _

private lemma fastPlaneChar_sq {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    (d x : FastState L) : fastPlaneChar L d x ^ 2 = fastPlaneChar L (2 • d) x := by
  simp only [fastPlaneChar, sq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← AddChar.map_add_eq_mul, two_nsmul, Pi.add_apply, add_mul]

private lemma fastPlaneChar_eq_one_forall {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    {d : FastState L} (h : ∀ x : FastState L, fastPlaneChar L d x = 1) : d = 0 := by
  ext i
  have hi := h (Pi.single i 1)
  rw [fastPlaneChar, Finset.prod_eq_single i] at hi
  · simp only [Pi.single_eq_same, mul_one] at hi
    rw [← (ZMod.stdAddChar (N := L i)).map_zero_eq_one] at hi
    exact ZMod.injective_stdAddChar hi
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

/-- Exact characterization of uniform two-eigenstate superpositions on `FastState L`. -/
theorem superposition_two_eigenstates_uniform_iff {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    {n m : FastState L} (hnm : n ≠ m) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (∀ x y : FastState L,
      ‖(α • fastEigenstate L n + β • fastEigenstate L m) x‖ ^ 2 =
        ‖(α • fastEigenstate L n + β • fastEigenstate L m) y‖ ^ 2) ↔
      (2 • (m - n) = 0 ∧ (star α * β).re = 0) := by
  have hpos : (0 : ℝ) < fastPeriod L := Nat.cast_pos.mpr (fastPeriod_pos L)
  have hborn : ∀ x : FastState L,
      ‖(α • fastEigenstate L n + β • fastEigenstate L m) x‖ ^ 2 = (fastPeriod L : ℝ)⁻¹ *
        (‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * (star α * β * fastPlaneChar L (m - n) x).re) := fun x => by
    let u := α * fastPlaneChar L n x; let v := β * fastPlaneChar L m x
    have hnormu : ‖u‖ ^ 2 = ‖α‖ ^ 2 := by simp [u, fastPlaneChar_norm]
    have hnormv : ‖v‖ ^ 2 = ‖β‖ ^ 2 := by simp [v, fastPlaneChar_norm]
    have hchar : star (fastPlaneChar L n x) * fastPlaneChar L m x = fastPlaneChar L (m - n) x := by
      simp only [fastPlaneChar, star_prod, star_stdAddChar, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← AddChar.map_add_eq_mul, Pi.sub_apply, sub_mul, add_comm, sub_eq_add_neg]
    have huv : star u * v = star α * β * fastPlaneChar L (m - n) x := by
      rw [star_mul]; linear_combination (star α * β) * hchar
    have hre : (u * starRingEnd ℂ v).re = (star α * β * fastPlaneChar L (m - n) x).re := by
      rw [← huv]; simp [Complex.mul_re]
    have hsum : (α • fastEigenstate L n + β • fastEigenstate L m) x =
        ((Real.sqrt (fastPeriod L) : ℝ) : ℂ)⁻¹ * (u + v) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fastEigenstate_apply, u, v,
        fastPlaneChar]; ring
    rw [hsum, norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le,
      Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm,
      hnormu, hnormv, hre]
  constructor
  · intro hunif
    have hre_const : ∀ x : FastState L,
        (star α * β * fastPlaneChar L (m - n) x).re = (star α * β).re := fun x => by
      have hxy := hunif x 0
      rw [hborn x, hborn 0, show fastPlaneChar L (m - n) 0 = 1 by simp [fastPlaneChar], mul_one]
        at hxy
      linarith [mul_left_cancel₀ (inv_ne_zero hpos.ne') hxy]
    let z : ℂ := star α * β
    have hz : z ≠ 0 := mul_ne_zero (star_ne_zero.mpr hα) hβ
    have hcs : ∀ x : FastState L, z.re * (fastPlaneChar L (m - n) x).re = z.re ∧
        z.im * (fastPlaneChar L (m - n) x).im = 0 := fun x => by
      have hp : (z * fastPlaneChar L (m - n) x).re = z.re := hre_const x
      have hm : (z * fastPlaneChar L (m - n) (-x)).re = z.re := hre_const (-x)
      rw [show fastPlaneChar L (m - n) (-x) = star (fastPlaneChar L (m - n) x) by
        simp [fastPlaneChar, star_prod, star_stdAddChar]] at hm
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        mul_neg, sub_neg_eq_add] at hp hm
      exact ⟨by linarith, by linarith⟩
    have hnsq : ∀ x : FastState L,
        (fastPlaneChar L (m - n) x).re ^ 2 + (fastPlaneChar L (m - n) x).im ^ 2 = 1 := fun x => by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, fastPlaneChar_norm, one_pow]
    have hzre : z.re = 0 := by
      by_contra hre0
      refine hnm (sub_eq_zero.mp (fastPlaneChar_eq_one_forall L fun x => ?_)).symm
      have hcre : (fastPlaneChar L (m - n) x).re = 1 :=
        mul_left_cancel₀ hre0 (by simpa using (hcs x).1)
      have h1 := hnsq x; rw [hcre, one_pow] at h1
      exact Complex.ext hcre (by rw [Complex.one_im]; nlinarith)
    have him0 : ∀ x : FastState L, (fastPlaneChar L (m - n) x).im = 0 := fun x =>
      (mul_eq_zero.mp (hcs x).2).resolve_left (fun him => hz (Complex.ext hzre him))
    refine ⟨fastPlaneChar_eq_one_forall L fun x => ?_, hzre⟩
    rw [← fastPlaneChar_sq]
    have h1 := hnsq x; rw [him0 x, sq (0 : ℝ), zero_mul, add_zero] at h1
    exact Complex.ext (by rw [Complex.one_re, sq, Complex.mul_re, him0 x]; linarith [h1])
      (by simp [sq, Complex.mul_im, him0 x])
  · rintro ⟨h2, hre⟩ x y; rw [hborn x, hborn y]
    have him : ∀ z : FastState L, (fastPlaneChar L (m - n) z).im = 0 := fun z => by
      have hsq : fastPlaneChar L (m - n) z ^ 2 = 1 := by
        rw [fastPlaneChar_sq, h2]; simp [fastPlaneChar]
      rcases sq_eq_one_iff.mp hsq with hz1 | hz1 <;> simp [hz1]
    simp only [Complex.mul_re, hre, him, zero_mul, mul_zero, sub_self]

/-- Non-uniformity corollary when $2(m - n) \neq 0$ or $\mathrm{Re}(\bar\alpha \beta) \neq 0$. -/
theorem superposition_two_eigenstates_nonuniform {N : ℕ} (L : Fin N → ℕ) [∀ i, NeZero (L i)]
    {n m : FastState L} (hnm : n ≠ m) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : 2 • (m - n) ≠ 0 ∨ (star α * β).re ≠ 0) :
    ∃ x y : FastState L, ‖(α • fastEigenstate L n + β • fastEigenstate L m) x‖ ^ 2 ≠
      ‖(α • fastEigenstate L n + β • fastEigenstate L m) y‖ ^ 2 := by
  by_contra hall; push Not at hall
  have hcond := (superposition_two_eigenstates_uniform_iff L hnm hα hβ).mp hall
  exact h.elim (fun h1 => h1 hcond.1) (fun h2 => h2 hcond.2)

/-- When every fast period $L_i$ is odd, no nontrivial superposition of two distinct energy
eigenstates has a uniform Born probability distribution. -/
theorem superposition_two_eigenstates_nonuniform_of_odd {N : ℕ} (L : Fin N → ℕ)
    [∀ i, NeZero (L i)] (hodd : ∀ i : Fin N, Odd (L i)) {n m : FastState L} (hnm : n ≠ m)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ x y : FastState L, ‖(α • fastEigenstate L n + β • fastEigenstate L m) x‖ ^ 2 ≠
      ‖(α • fastEigenstate L n + β • fastEigenstate L m) y‖ ^ 2 := by
  refine superposition_two_eigenstates_nonuniform L hnm hα hβ (Or.inl fun h2 => hnm ?_)
  ext i
  have h2i : (2 : ZMod (L i)) * (m i - n i) = 0 := by
    simpa [two_nsmul, two_mul] using congr_fun h2 i
  have hcop : IsUnit (2 : ZMod (L i)) :=
    (ZMod.isUnit_iff_coprime 2 (L i)).mpr (Nat.coprime_two_left.mpr (hodd i))
  exact (sub_eq_zero.mp (hcop.mul_right_eq_zero.mp h2i)).symm

/-- Counterexample to the Section 6 (line 327) claim that superpositions of
energy eigenstates never have uniform fast probability distributions: for any lower bound $M$,
with $N = 2$ and pairwise coprime periods $L = (2(M+1), 2(M+1)+1)$ exceeding $M$, the
normalized two-eigenstate superposition $2^{-1/2} \varphi_0 + i\, 2^{-1/2} \varphi_m$ (where
$m = (M+1, 0)$ satisfies $2m = 0$) still has strictly uniform Born probability across
`FastState L`. -/
theorem erratum_two_eigenstate_superposition_uniform (M : ℕ) :
    ∃ (N : ℕ) (L : Fin N → ℕ) (_ : ∀ i, NeZero (L i))
      (n m : FastState L) (α β : ℂ),
      2 ≤ N ∧ (∀ i, M < L i) ∧ Pairwise (fun i j => Nat.Coprime (L i) (L j)) ∧
      n ≠ m ∧ α ≠ 0 ∧ β ≠ 0 ∧
      (∑ x : FastState L, ‖(α • fastEigenstate L n + β • fastEigenstate L m) x‖ ^ 2 = 1) ∧
      (∀ x y : FastState L,
        ‖(α • fastEigenstate L n + β • fastEigenstate L m) x‖ ^ 2 =
          ‖(α • fastEigenstate L n + β • fastEigenstate L m) y‖ ^ 2) := by
  let k : ℕ := M + 1
  let L : Fin 2 → ℕ := ![2 * k, 2 * k + 1]
  have hM : ∀ i : Fin 2, M < L i := fun i => by
    fin_cases i <;> simp [L, k] <;> omega
  have hNe : ∀ i : Fin 2, NeZero (L i) := fun i => ⟨by have := hM i; omega⟩
  have hc : Nat.Coprime (2 * k) (2 * k + 1) :=
    Nat.coprime_of_dvd fun p hp h1 h2 =>
      hp.not_dvd_one (by simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub h2 h1)
  have hcop : Pairwise (fun i j : Fin 2 => Nat.Coprime (L i) (L j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hc
    · exact hc.symm
    · exact (hij rfl).elim
  let n : FastState L := 0
  let m : FastState L := Pi.single (0 : Fin 2) (k : ZMod (L 0))
  have hk0 : (k : ZMod (L 0)) ≠ 0 := fun h0 => by
    have hv := congr_arg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by simp [L]; omega), ZMod.val_zero] at hv
    omega
  have hnm : n ≠ m := fun h => hk0 (by simpa [n, m] using (congr_fun h 0).symm)
  let α : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let β : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have hα : α ≠ 0 := inv_ne_zero hs2
  have hβ : β ≠ 0 := mul_ne_zero hα Complex.I_ne_zero
  have h2mn : 2 • (m - n) = 0 := by
    ext i
    fin_cases i
    · change 2 • (m 0 - n 0) = 0
      simp only [m, n, Pi.zero_apply, sub_zero, Pi.single_eq_same, two_nsmul]
      rw [← Nat.cast_add, ← two_mul]
      exact ZMod.natCast_self (L 0)
    · change 2 • (m 1 - n 1) = 0
      simp [m, n]
  have hre : (star α * β).re = 0 := by simp [α, β]
  have hunif : ∀ x y : FastState L,
      ‖(α • fastEigenstate L n + β • fastEigenstate L m) x‖ ^ 2 =
        ‖(α • fastEigenstate L n + β • fastEigenstate L m) y‖ ^ 2 :=
    (superposition_two_eigenstates_uniform_iff L hnm hα hβ).mpr ⟨h2mn, hre⟩
  refine ⟨2, L, hNe, n, m, α, β, le_rfl, hM, hcop, hnm, hα, hβ, ?_, hunif⟩
  have hpos : (0 : ℝ) < fastPeriod L := Nat.cast_pos.mpr (fastPeriod_pos L)
  have hfp_norm : ‖((Real.sqrt (fastPeriod L) : ℝ) : ℂ)⁻¹‖ ^ 2 = (fastPeriod L : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hpos.le]
  have hcoeff_norm : ‖α + β‖ ^ 2 = 1 := by
    have hab : α + β = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) := by
      simp only [α, β]; ring
    rw [hab, norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt zero_le_two,
      Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hx0 : ‖(α • fastEigenstate L n + β • fastEigenstate L m) (0 : FastState L)‖ ^ 2 =
      (fastPeriod L : ℝ)⁻¹ := by
    have hval : (α • fastEigenstate L n + β • fastEigenstate L m) (0 : FastState L) =
        ((Real.sqrt (fastPeriod L) : ℝ) : ℂ)⁻¹ * (α + β) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fastEigenstate_apply,
        Pi.zero_apply, mul_zero, AddChar.map_zero_eq_one, Finset.prod_const_one, mul_one]
      ring
    rw [hval, norm_mul, mul_pow, hfp_norm, hcoeff_norm, mul_one]
  rw [Finset.sum_congr rfl (fun x _ => hunif x 0), Finset.sum_const, Finset.card_univ,
    card_fastState, nsmul_eq_mul, hx0]
  exact mul_inv_cancel₀ hpos.ne'

/-! ### Section 5: General Permutation Operators as Unitary $\exp(-i H)$ -/

/-- Every permutation matrix over $\mathbb{C}$ belongs to the unitary group. -/
theorem permMatrix_mem_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : σ.permMatrix ℂ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Left multiplication by `(σ⁻¹).permMatrix ℂ` maps `Pi.single x 1` to `Pi.single (σ x) 1`. -/
theorem permMatrix_mulVec_single {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    (σ⁻¹).permMatrix ℂ *ᵥ Pi.single x (1 : ℂ) = Pi.single (σ x) (1 : ℂ) := by
  ext y; rw [Matrix.permMatrix_mulVec]
  simp [Function.comp_apply, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]

private lemma reindex_exp_eq {β α : Type*} [Fintype β] [DecidableEq β]
    [Fintype α] [DecidableEq α] (e : β ≃ α) (A : Matrix β β ℂ) :
    Matrix.reindex e e (NormedSpace.exp A) = NormedSpace.exp (Matrix.reindex e e A) := by
  let g : Matrix β β ℂ →+ Matrix α α ℂ := (Matrix.reindexAddEquiv ℂ e e).toAddMonoidHom
  let f : Matrix α α ℂ →+ Matrix β β ℂ := (Matrix.reindexAddEquiv ℂ e.symm e.symm).toAddMonoidHom
  have hleft : Function.LeftInverse f g := fun M => by ext i j; simp [f, g]
  have hg : Continuous (g : Matrix β β ℂ → Matrix α α ℂ) := continuous_pi fun i =>
    continuous_pi fun j => (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
  have hf : Continuous (f : Matrix α α ℂ → Matrix β β ℂ) := continuous_pi fun i =>
    continuous_pi fun j => (continuous_apply (e j)).comp (continuous_apply (e i))
  rw [NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix β β ℂ),
    NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix α α ℂ)]
  have htsum : g (∑' k : ℕ, (k.factorial⁻¹ : ℚ) • A ^ k) =
      ∑' k : ℕ, g ((k.factorial⁻¹ : ℚ) • A ^ k) :=
    Function.LeftInverse.map_tsum _ (g := g) hg hf hleft
  change g (∑' k : ℕ, (k.factorial⁻¹ : ℚ) • A ^ k) = ∑' k : ℕ, (k.factorial⁻¹ : ℚ) • (g A) ^ k
  rw [htsum]; congr 1; funext k
  change Matrix.reindexAlgEquiv ℚ ℂ e ((k.factorial⁻¹ : ℚ) • A ^ k) =
    (k.factorial⁻¹ : ℚ) • (Matrix.reindexAlgEquiv ℚ ℂ e A) ^ k
  rw [map_rat_smul, map_pow]

private lemma reindex_isHermitian {β α : Type*} (e : β ≃ α) {A : Matrix β β ℂ}
    (hA : A.IsHermitian) : (Matrix.reindex e e A).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.reindex_apply, hA.apply]

private noncomputable def orbitLen {α : Type*} (τ : Equiv.Perm α)
    (o : Quotient (Equiv.Perm.SameCycle.setoid τ)) : ℕ :=
  Function.minimalPeriod τ (Quotient.out o)

private lemma orbitLen_pos {α : Type*} [Finite α] (τ : Equiv.Perm α)
    (o : Quotient (Equiv.Perm.SameCycle.setoid τ)) : 0 < orbitLen τ o := by
  refine Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf τ, orderOf_pos τ, ?_⟩
  change (τ ^ orderOf τ) (Quotient.out o) = Quotient.out o
  rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]

private noncomputable def orbitEquiv {α : Type*} [Finite α] (τ : Equiv.Perm α) :
    (Σ o : Quotient (Equiv.Perm.SameCycle.setoid τ), ZMod (orbitLen τ o)) ≃ α :=
  let : ∀ o, NeZero (orbitLen τ o) := fun o => ⟨Nat.ne_of_gt (orbitLen_pos τ o)⟩
  let toFun : (Σ o : Quotient (Equiv.Perm.SameCycle.setoid τ), ZMod (orbitLen τ o)) → α :=
    fun ⟨o, j⟩ => (τ ^ j.val) (Quotient.out o)
  have hinj : Function.Injective toFun := by
    rintro ⟨o₁, j₁⟩ ⟨o₂, j₂⟩ heq
    have hsc1 : τ.SameCycle (Quotient.out o₁) (toFun ⟨o₁, j₁⟩) :=
      ⟨(j₁.val : ℤ), by dsimp [toFun]; rw [zpow_natCast]⟩
    have hsc2 : τ.SameCycle (Quotient.out o₂) (toFun ⟨o₂, j₂⟩) :=
      ⟨(j₂.val : ℤ), by dsimp [toFun]; rw [zpow_natCast]⟩
    have ho : o₁ = o₂ := by
      rw [← Quotient.out_eq o₁, ← Quotient.out_eq o₂]
      exact Quotient.sound (hsc1.trans (heq ▸ hsc2.symm))
    subst ho
    have hit : τ^[j₁.val] (Quotient.out o₁) = τ^[j₂.val] (Quotient.out o₁) := by
      simpa [toFun, Equiv.Perm.iterate_eq_pow] using heq
    have hj := Function.iterate_injOn_Iio_minimalPeriod (ZMod.val_lt j₁) (ZMod.val_lt j₂) hit
    exact Sigma.ext rfl (heq_of_eq (by
      rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, hj]))
  have hsurj : Function.Surjective toFun := by
    intro y; let o := Quotient.mk (Equiv.Perm.SameCycle.setoid τ) y
    obtain ⟨k, hk⟩ := (Quotient.exact (Quotient.out_eq o)).exists_nat_pow_eq
    refine ⟨⟨o, (k : ZMod (orbitLen τ o))⟩, ?_⟩; dsimp [toFun]
    rw [ZMod.val_natCast, ← Equiv.Perm.iterate_eq_pow]
    change (⇑τ)^[k % Function.minimalPeriod τ (Quotient.out o)] (Quotient.out o) = y
    rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hk]
  Equiv.ofBijective toFun ⟨hinj, hsurj⟩

private lemma orbitEquiv_add_one {α : Type*} [Finite α] (τ : Equiv.Perm α)
    (o : Quotient (Equiv.Perm.SameCycle.setoid τ)) (j : ZMod (orbitLen τ o)) :
    let : NeZero (orbitLen τ o) := ⟨Nat.ne_of_gt (orbitLen_pos τ o)⟩
    orbitEquiv τ ⟨o, j + 1⟩ = τ (orbitEquiv τ ⟨o, j⟩) := by
  have : NeZero (orbitLen τ o) := ⟨Nat.ne_of_gt (orbitLen_pos τ o)⟩
  dsimp [orbitEquiv, Equiv.ofBijective]
  have hval : (j + 1).val = (j.val + 1) % orbitLen τ o := by
    rw [← ZMod.val_natCast (n := orbitLen τ o) (j.val + 1)]; simp
  rw [hval, ← Equiv.Perm.iterate_eq_pow]
  change (⇑τ)^[(j.val + 1) % Function.minimalPeriod τ (Quotient.out o)] (Quotient.out o) = _
  rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply',
    Equiv.Perm.iterate_eq_pow]

private noncomputable def cycleHam (k : ℕ) [NeZero k] : Matrix (ZMod k) (ZMod k) ℂ :=
  let L1 : Fin 1 → ℕ := fun _ => k
  Matrix.reindex (Equiv.funUnique (Fin 1) (ZMod k)) (Equiv.funUnique (Fin 1) (ZMod k))
    (fastHam L1)

private lemma exp_cycleHam (k : ℕ) [NeZero k] :
    NormedSpace.exp (-Complex.I • cycleHam k) =
      ((Equiv.addRight (1 : ZMod k))⁻¹).permMatrix ℂ := by
  let L1 : Fin 1 → ℕ := fun _ => k
  let e1 : FastState L1 ≃ ZMod k := Equiv.funUnique (Fin 1) (ZMod k)
  have hsmul : -Complex.I • cycleHam k = Matrix.reindex e1 e1 (-Complex.I • fastHam L1) := by
    ext a b; rfl
  rw [hsmul, ← reindex_exp_eq e1, exp_fastHam_eq_fastShiftOp, fastShiftOp_def]
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def]
  have ha : e1 (fastStep L1 (e1.symm b)) = Equiv.addRight (1 : ZMod k) b := by simp [e1]
  have hiff : (fastStep L1).symm (e1.symm a) = e1.symm b ↔
      (Equiv.addRight (1 : ZMod k)).symm a = b := by
    rw [Equiv.symm_apply_eq, eq_comm, Equiv.symm_apply_eq, eq_comm, e1.symm_apply_eq, ha]
  simp [hiff]

private lemma matrix_expSeries_summable {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) : Summable (fun k : ℕ => (k.factorial⁻¹ : ℚ) • A ^ k) := by
  let C : ℝ := 1 + ∑ b : α, ∑ a : α, ‖A a b‖
  have hC0 : 0 ≤ C := add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hcol : ∀ c : α, ∑ m : α, ‖A m c‖ ≤ C := fun c =>
    (Finset.single_le_sum (f := fun b : α => ∑ m : α, ‖A m b‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ c)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hpow : ∀ k : ℕ, ∀ r c : α, ‖(A ^ k) r c‖ ≤ C ^ k := fun k => by
    induction k with
    | zero => intro r c; by_cases hrc : r = c <;> simp [hrc]
    | succ k ih =>
      intro r c; rw [pow_succ, Matrix.mul_apply]
      calc ‖∑ m : α, (A ^ k) r m * A m c‖ ≤ ∑ m : α, ‖(A ^ k) r m‖ * ‖A m c‖ := by
            simpa only [norm_mul] using norm_sum_le Finset.univ fun m => (A ^ k) r m * A m c
        _ ≤ ∑ m : α, C ^ k * ‖A m c‖ := Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right (ih r m) (norm_nonneg _)
        _ ≤ C ^ (k + 1) := by
            rw [← Finset.mul_sum, pow_succ]
            exact mul_le_mul_of_nonneg_left (hcol c) (pow_nonneg hC0 k)
  refine Pi.summable.mpr fun r => Pi.summable.mpr fun c =>
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) (C : ℂ)).of_norm_bounded fun k => ?_
  rw [Matrix.smul_apply, ← smul_one_smul ℝ (k.factorial⁻¹ : ℚ),
    ← smul_one_smul ℝ (k.factorial⁻¹ : ℚ) ((C : ℂ) ^ k), Rat.smul_one_eq_cast, norm_smul,
    norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hC0]
  exact mul_le_mul_of_nonneg_left (hpow k r c) (norm_nonneg _)

private lemma pi_matrix_exp_apply {ι : Type*} {n' : ι → Type*}
    [∀ o, Fintype (n' o)] [∀ o, DecidableEq (n' o)]
    (v : ∀ o, Matrix (n' o) (n' o) ℂ) (o : ι) : NormedSpace.exp v o = NormedSpace.exp (v o) := by
  rw [NormedSpace.exp_eq_tsum_rat (𝔸 := ∀ o, Matrix (n' o) (n' o) ℂ),
    NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix (n' o) (n' o) ℂ)]
  have hs : Summable (fun k : ℕ => (k.factorial⁻¹ : ℚ) • v ^ k) :=
    Pi.summable.mpr fun j => by
      simpa [Pi.smul_apply, Pi.pow_apply] using matrix_expSeries_summable (v j)
  simpa [Pi.smul_apply, Pi.pow_apply] using Pi.tsum_apply hs

private lemma exists_hermitian_exp_eq_inv_permMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) :
    ∃ H : Matrix α α ℂ, H.IsHermitian ∧ NormedSpace.exp (-Complex.I • H) = (τ⁻¹).permMatrix ℂ := by
  classical
  have : ∀ o : Quotient (Equiv.Perm.SameCycle.setoid τ), NeZero (orbitLen τ o) :=
    fun o => ⟨Nat.ne_of_gt (orbitLen_pos τ o)⟩
  let H_block : ∀ o, Matrix (ZMod (orbitLen τ o)) (ZMod (orbitLen τ o)) ℂ :=
    fun o => cycleHam (orbitLen τ o)
  let H_diag := Matrix.blockDiagonal' H_block
  have hH_diag : H_diag.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.blockDiagonal'_conjTranspose]
    congr 1; funext o; exact (reindex_isHermitian _ (fastHam_isHermitian _)).eq
  let e := orbitEquiv τ
  refine ⟨Matrix.reindex e e H_diag, reindex_isHermitian e hH_diag, ?_⟩
  have hsmul : -Complex.I • Matrix.reindex e e H_diag =
      Matrix.reindex e e (-Complex.I • H_diag) := by ext x y; rfl
  rw [hsmul, ← reindex_exp_eq e]
  have hdiag_exp : NormedSpace.exp (-Complex.I • H_diag) =
      Matrix.blockDiagonal'
        (fun o => ((Equiv.addRight (1 : ZMod (orbitLen τ o)))⁻¹).permMatrix ℂ) := by
    rw [show -Complex.I • H_diag = Matrix.blockDiagonal' (fun o => -Complex.I • H_block o) from
      (Matrix.blockDiagonal'_smul (-Complex.I) H_block).symm, Matrix.exp_blockDiagonal']
    congr 1; funext o; rw [pi_matrix_exp_apply]; exact exp_cycleHam (orbitLen τ o)
  rw [hdiag_exp]; ext x y
  obtain ⟨⟨o₁, j₁⟩, hx⟩ : ∃ p, e.symm x = p := ⟨e.symm x, rfl⟩
  obtain ⟨⟨o₂, j₂⟩, hy⟩ : ∃ q, e.symm y = q := ⟨e.symm y, rfl⟩
  have hx' : x = e ⟨o₁, j₁⟩ := e.symm_apply_eq.mp hx
  have hy' : y = e ⟨o₂, j₂⟩ := e.symm_apply_eq.mp hy
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hx, hy]
  have hperm : ((τ⁻¹).permMatrix ℂ) x y = if τ⁻¹ x = y then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def]
  rw [hperm]
  rcases eq_or_ne o₁ o₂ with rfl | ho
  · rw [Matrix.blockDiagonal'_apply_eq]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Equiv.Perm.inv_def, Equiv.addRight_symm]
    have hiff : j₁ + -1 = j₂ ↔ τ⁻¹ x = y := by
      rw [hx', hy', Equiv.Perm.inv_def, Equiv.symm_apply_eq,
        ← orbitEquiv_add_one τ o₁ j₂, e.apply_eq_iff_eq]
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
    simp [hiff]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ ho]
    have hne : τ⁻¹ x ≠ y := by
      intro heq
      rw [hx', hy', Equiv.Perm.inv_def, Equiv.symm_apply_eq,
        ← orbitEquiv_add_one τ o₂ j₂, e.apply_eq_iff_eq] at heq
      exact ho (congr_arg Sigma.fst heq)
    exact (ite_eq_right_iff.mpr fun h => (hne h).elim).symm

/-- Every permutation matrix $\sigma.\mathrm{permMatrix}\,\mathbb{C}$ equals $\exp(-i H)$ for
some Hermitian matrix $H$. -/
theorem exists_hermitian_exp_eq_permMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    ∃ H : Matrix α α ℂ, H.IsHermitian ∧ NormedSpace.exp (-Complex.I • H) = σ.permMatrix ℂ := by
  obtain ⟨H, hH, hexp⟩ := exists_hermitian_exp_eq_inv_permMatrix σ⁻¹
  exact ⟨H, hH, by simpa using hexp⟩

end Papers.arxiv_2010_02019
