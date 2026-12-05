module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Alexander Kliesch, Robert
   Koenig, Eugene Tang, "Hybrid quantum-classical algorithms for approximate graph coloring",
   arXiv:2011.13420, https://arxiv.org/abs/2011.13420, DOI:
   https://doi.org/10.22331/q-2022-03-30-678. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2011_13420.GraphDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Qudit Operators, Cost Hamiltonians, and Level-$p$ QAOA

Qudit quantum definitions and level-$p$ QAOA API for `arXiv:2011.13420` (Bravyi, Kliesch,
Koenig, and Tang, *Hybrid quantum-classical algorithms for approximate graph coloring*):

- Primitive $k$-th root of unity `omega` and `omegaPow`, generalized Pauli operators `pauliX`
  and `pauliZ`, $X$-eigenbasis `phiVec` and `plusVec`, and diagonal mixer unitary `mixerB`
  (`eq:Deltadef`, `main.tex:465`).
- Two-qudit projectors `pairProj` and `liftPairProj` (`eq:Pibprojectordef`, `main.tex:437`),
  Fourier expansion (`eq:ftpiuvb`, `main.tex:801`), general cost Hamiltonians `costHamiltonian`
  (`eq:costfunctionhamiltonian`, `main.tex:433`), and MAX-$k$-CUT Hamiltonian
  `maxKCutHamiltonian` (`eq:jijbeq`, `main.tex:443`).
- Level-$p$ QAOA unitary `qaoaUnitary`, ansatz state `qaoaState` (`eq:psigammaqaoa`,
  `main.tex:456`), expected energy `qaoaEnergy`, attained maximum `maxQaoaEnergy`, and
  approximation ratio `qaoaApproxRatio` (`\alpha_p^{\mathrm{MC}_k}(G)`, `main.tex:531`).
-/

public section

namespace Papers.arxiv_2011_13420

open Complex Matrix SimpleGraph
open scoped BigOperators Matrix ComplexOrder

/-! ### Qudit Roots of Unity, Pauli Operators, and $X$-Eigenbasis -/

/-- Primitive $k$-th root of unity `\omega = e^{2 \pi i / k}` (`main.tex:469`). -/
noncomputable def omega (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * I / k)

/-- Formula for `omega k`. -/
theorem omega_eq_exp (k : ℕ) : omega k = Complex.exp (2 * Real.pi * I / k) := by rfl

/-- `omega k` has unit modulus. -/
theorem norm_omega (k : ℕ) : ‖omega k‖ = 1 := by
  unfold omega
  have h : (2 * Real.pi * I / (k : ℂ)) = ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Conjugate of `omega k` equals `(omega k)⁻¹`. -/
theorem star_omega (k : ℕ) : star (omega k) = (omega k)⁻¹ := by
  unfold omega
  rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

/-- Powers of `omega k` satisfy `(omega k) ^ k = 1` for `k ≠ 0`. -/
theorem omega_pow_self {k : ℕ} (hk : k ≠ 0) : (omega k) ^ k = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have h : (k : ℂ) * (2 * Real.pi * I / (k : ℂ)) = 2 * Real.pi * I := by
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

/-- Well-defined `ZMod k`-exponentiation `\omega^a` for `a : ZMod k`. -/
noncomputable def omegaPow (k : ℕ) (a : ZMod k) : ℂ :=
  (omega k) ^ a.val

/-- Evaluation of `omegaPow k a`. -/
theorem omegaPow_eq_pow (k : ℕ) (a : ZMod k) : omegaPow k a = (omega k) ^ a.val := by rfl

/-- `omegaPow k 0 = 1`. -/
@[simp]
theorem omegaPow_zero (k : ℕ) : omegaPow k 0 = 1 := by
  simp [omegaPow]

/-- Additive law `omegaPow k (a + b) = omegaPow k a * omegaPow k b` for `NeZero k`. -/
theorem omegaPow_add {k : ℕ} [NeZero k] (a b : ZMod k) :
    omegaPow k (a + b) = omegaPow k a * omegaPow k b := by
  unfold omegaPow
  rw [ZMod.val_add, ← pow_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) k
  conv_rhs => rw [← hdiv, pow_add, pow_mul, omega_pow_self (NeZero.ne k), one_pow, one_mul]

/-- Multiplication law `omegaPow k (n * a) = (omegaPow k a) ^ n`. -/
theorem omegaPow_nsmul {k : ℕ} [NeZero k] (n : ℕ) (a : ZMod k) :
    omegaPow k ((n : ZMod k) * a) = (omegaPow k a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, omegaPow_add, ih, pow_succ]

/-- Negation law `omegaPow k (-a) = (omegaPow k a)⁻¹`. -/
theorem omegaPow_neg {k : ℕ} [NeZero k] (a : ZMod k) :
    omegaPow k (-a) = (omegaPow k a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← omegaPow_add, neg_add_cancel, omegaPow_zero]

/-- Conjugate law `star (omegaPow k a) = omegaPow k (-a)`. -/
theorem star_omegaPow {k : ℕ} [NeZero k] (a : ZMod k) :
    star (omegaPow k a) = omegaPow k (-a) := by
  rw [omegaPow_neg]
  unfold omegaPow
  rw [star_pow, star_omega, inv_pow]

/-- Orthogonality of characters on `ZMod k`: `∑ a, omegaPow k (a * b) = if b = 0 then k else 0`. -/
theorem sum_omegaPow_mul {k : ℕ} [NeZero k] (b : ZMod k) :
    ∑ a : ZMod k, omegaPow k (a * b) = if b = 0 then (k : ℂ) else 0 := by
  by_cases hb : b = 0
  · subst hb
    simp [ZMod.card]
  · simp only [hb, ↓reduceIte]
    have hne : omegaPow k b ≠ 1 := by
      unfold omegaPow omega
      rw [← Complex.exp_nat_mul]
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
      have hmul : (b.val : ℂ) * (2 * Real.pi * I / (k : ℂ)) =
          ((2 * Real.pi * (b.val : ℝ) / (k : ℝ) : ℝ) : ℂ) * I := by
        push_cast; ring
      have hmul2 : (m : ℂ) * (2 * Real.pi * I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hmul, hmul2] at hm
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero] at him
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hratio : (b.val : ℝ) / (k : ℝ) = (m : ℝ) := by
        have h1' : (2 * Real.pi) * ((b.val : ℝ) / (k : ℝ)) = (2 * Real.pi) * (m : ℝ) := by
          rw [← mul_div_assoc, him, mul_comm]
        exact mul_left_cancel₀ h2pi h1'
      have hb_lt : b.val < k := ZMod.val_lt b
      have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (fun h0 ↦ hb ((ZMod.val_eq_zero b).mp h0))
      have hm_gt : (0 : ℝ) < (m : ℝ) := by rw [← hratio]; positivity
      have hm_lt : (m : ℝ) < 1 := by rw [← hratio, div_lt_one hkpos]; exact_mod_cast hb_lt
      have hm_gt_int : (0 : ℤ) < m := by exact_mod_cast hm_gt
      have hm_lt_int : m < (1 : ℤ) := by exact_mod_cast hm_lt
      omega
    have hshift : omegaPow k b * ∑ a : ZMod k, omegaPow k (a * b) =
        ∑ a : ZMod k, omegaPow k (a * b) := by
      rw [Finset.mul_sum]
      calc ∑ a : ZMod k, omegaPow k b * omegaPow k (a * b)
          = ∑ a : ZMod k, omegaPow k ((a + 1) * b) := by
            congr 1; ext a; rw [add_mul, one_mul, omegaPow_add, mul_comm]
        _ = ∑ a : ZMod k, omegaPow k (a * b) :=
            Fintype.sum_equiv (Equiv.addRight (1 : ZMod k)) _ _ (fun _ ↦ rfl)
    have hzero : (omegaPow k b - 1) * ∑ a : ZMod k, omegaPow k (a * b) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- Generalized Pauli-$X$ shift operator `X = ∑_c |c+1⟩⟨c|` on `ℂ^k` (`main.tex:452`). -/
def pauliX (k : ℕ) : Matrix (ZMod k) (ZMod k) ℂ :=
  Matrix.of fun r c ↦ by classical exact if r = c + 1 then 1 else 0

/-- Generalized Pauli-$Z$ clock operator `Z = ∑_a ω^a |a⟩⟨a|` on `ℂ^k` (`main.tex:469`). -/
noncomputable def pauliZ (k : ℕ) : Matrix (ZMod k) (ZMod k) ℂ :=
  Matrix.diagonal (omegaPow k)

/-- Matrix entry of `pauliX k`. -/
theorem pauliX_apply (k : ℕ) (r c : ZMod k) :
    pauliX k r c = by classical exact if r = c + 1 then 1 else 0 := by
  classical
  simp [pauliX]

/-- Matrix entry of `pauliZ k`. -/
theorem pauliZ_apply (k : ℕ) (r c : ZMod k) :
    pauliZ k r c = by classical exact if r = c then omegaPow k r else 0 := by
  classical
  simp [pauliZ, Matrix.diagonal]

/-- `pauliX k` is unitary for `NeZero k`. -/
theorem pauliX_mem_unitaryGroup (k : ℕ) [NeZero k] :
    pauliX k ∈ Matrix.unitaryGroup (ZMod k) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext r c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliX_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (r - 1)]
  · by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, Ne.symm hrc]
  · intro x _ hx
    have hne : r ≠ x + 1 := fun h ↦ hx (by rw [h]; ring)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `pauliZ k` is unitary for `NeZero k`. -/
theorem pauliZ_mem_unitaryGroup (k : ℕ) [NeZero k] :
    pauliZ k ∈ Matrix.unitaryGroup (ZMod k) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext r c
  simp only [pauliZ, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, star_omegaPow, ← omegaPow_add,
    add_neg_cancel, omegaPow_zero]

/-- Power of `pauliZ k`: `(pauliZ k) ^ r` is diagonal with entries `omegaPow k (r * a)`. -/
theorem pauliZ_pow {k : ℕ} [NeZero k] (r : ℕ) :
    (pauliZ k) ^ r = Matrix.diagonal (fun a : ZMod k ↦ omegaPow k ((r : ZMod k) * a)) := by
  induction r with
  | zero =>
    ext a b
    classical
    simp [Matrix.one_apply, Matrix.diagonal]
  | succ r ih =>
    rw [pow_succ, ih, pauliZ, Matrix.diagonal_mul_diagonal]
    ext a b
    classical
    simp [Matrix.diagonal, Nat.cast_succ, add_mul, omegaPow_add]

/-- The uniform superposition state `|+⟩ = k^{-1/2} ∑_{b ∈ ZMod k} |b⟩` (`main.tex:471`). -/
noncomputable def plusVec (k : ℕ) : ZMod k → ℂ :=
  fun _ ↦ ((Real.sqrt (k : ℝ) : ℂ))⁻¹

/-- The $X$-eigenbasis state `|φ_a⟩ = Z^a |+⟩` (`eq:Deltadef`, `main.tex:465`). -/
noncomputable def phiVec (k : ℕ) (a : ZMod k) : ZMod k → ℂ :=
  fun c ↦ omegaPow k (a * c) * ((Real.sqrt (k : ℝ) : ℂ))⁻¹

/-- Entry formula for `plusVec k`. -/
theorem plusVec_apply (k : ℕ) (c : ZMod k) : plusVec k c = ((Real.sqrt (k : ℝ) : ℂ))⁻¹ := by rfl

/-- Entry formula for `phiVec k a`. -/
theorem phiVec_apply (k : ℕ) (a c : ZMod k) :
    phiVec k a c = omegaPow k (a * c) * ((Real.sqrt (k : ℝ) : ℂ))⁻¹ := by rfl

/-- `|φ_0⟩ = |+⟩`. -/
theorem phiVec_zero (k : ℕ) : phiVec k 0 = plusVec k := by
  ext c; simp [phiVec, plusVec]

/-- Orthonormality of `{|φ_a⟩}_{a ∈ ZMod k}` (`main.tex:1016`). -/
theorem dotProduct_star_phiVec {k : ℕ} [NeZero k] (a b : ZMod k) :
    star (phiVec k a) ⬝ᵥ phiVec k b = by classical exact if a = b then 1 else 0 := by
  classical
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hsq : ((Real.sqrt (k : ℝ) : ℂ)⁻¹ * (Real.sqrt (k : ℝ) : ℂ)⁻¹) = (k : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hkpos.le, Complex.ofReal_natCast]
  have hconj_inv : star ((Real.sqrt (k : ℝ) : ℂ)⁻¹) = (Real.sqrt (k : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal]
  calc star (phiVec k a) ⬝ᵥ phiVec k b
      = ∑ c : ZMod k,
          (omegaPow k (-(a * c)) * (Real.sqrt (k : ℝ) : ℂ)⁻¹) *
          (omegaPow k (b * c) * (Real.sqrt (k : ℝ) : ℂ)⁻¹) := by
        simp only [dotProduct, Pi.star_apply, phiVec, star_mul', star_omegaPow, hconj_inv]
    _ = (k : ℂ)⁻¹ * ∑ c : ZMod k, omegaPow k (c * (b - a)) := by
        rw [Finset.mul_sum]
        congr 1; ext c
        have hring : -(a * c) + b * c = c * (b - a) := by ring
        calc (omegaPow k (-(a * c)) * (Real.sqrt (k : ℝ) : ℂ)⁻¹) *
                (omegaPow k (b * c) * (Real.sqrt (k : ℝ) : ℂ)⁻¹)
            = ((Real.sqrt (k : ℝ) : ℂ)⁻¹ * (Real.sqrt (k : ℝ) : ℂ)⁻¹) *
                (omegaPow k (-(a * c)) * omegaPow k (b * c)) := by ring
          _ = (k : ℂ)⁻¹ * omegaPow k (c * (b - a)) := by rw [hsq, ← omegaPow_add, hring]
    _ = if a = b then 1 else 0 := by
        rw [sum_omegaPow_mul]
        by_cases hab : a = b
        · subst hab
          have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
          simp [hkC]
        · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
          simp [hab, hba]

/-- `|+⟩` has unit squared norm. -/
theorem dotProduct_star_plusVec {k : ℕ} [NeZero k] :
    star (plusVec k) ⬝ᵥ plusVec k = 1 := by
  simpa [phiVec_zero] using dotProduct_star_phiVec (k := k) 0 0

/-- `X |φ_a⟩ = ω^{-a} |φ_a⟩` (`main.tex:463, 471`). -/
theorem pauliX_mulVec_phiVec {k : ℕ} [NeZero k] (a : ZMod k) :
    pauliX k *ᵥ phiVec k a = omegaPow k (-a) • phiVec k a := by
  classical
  ext c
  simp only [Matrix.mulVec, dotProduct, pauliX_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (c - 1)]
  · simp only [sub_add_cancel, ↓reduceIte, one_mul, phiVec]
    have hring : a * (c - 1) = -a + a * c := by ring
    rw [hring, omegaPow_add, mul_assoc]
  · intro x _ hx
    have hne : c ≠ x + 1 := fun h ↦ hx (by rw [h]; ring)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `X |+⟩ = |+⟩` (`main.tex:471`). -/
theorem pauliX_mulVec_plusVec {k : ℕ} [NeZero k] :
    pauliX k *ᵥ plusVec k = plusVec k := by
  simpa [phiVec_zero] using pauliX_mulVec_phiVec (k := k) 0

/-- `Z^r |φ_p⟩ = |φ_{p + r}⟩` (`main.tex:1020`). -/
theorem pauliZ_pow_mulVec_phiVec {k : ℕ} [NeZero k] (r : ℕ) (p : ZMod k) :
    (pauliZ k) ^ r *ᵥ phiVec k p = phiVec k (p + r) := by
  rw [pauliZ_pow]
  ext c
  simp only [Matrix.mulVec_diagonal, phiVec]
  rw [← mul_assoc, ← omegaPow_add]
  congr 2
  ring

/-- Completeness of `{|φ_a⟩}`: `∑ a, |φ_a⟩⟨φ_a| = 1`. -/
theorem sum_outer_phiVec {k : ℕ} [NeZero k] :
    ∑ a : ZMod k, Matrix.of (fun r c ↦ phiVec k a r * star (phiVec k a c)) = 1 := by
  classical
  ext r c
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hsq : ((Real.sqrt (k : ℝ) : ℂ)⁻¹ * (Real.sqrt (k : ℝ) : ℂ)⁻¹) = (k : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hkpos.le, Complex.ofReal_natCast]
  have hconj_inv : star ((Real.sqrt (k : ℝ) : ℂ)⁻¹) = (Real.sqrt (k : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal]
  simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply]
  calc ∑ a : ZMod k, phiVec k a r * star (phiVec k a c)
      = (k : ℂ)⁻¹ * ∑ a : ZMod k, omegaPow k (a * (r - c)) := by
        rw [Finset.mul_sum]
        congr 1; ext a
        simp only [phiVec, star_mul', star_omegaPow, hconj_inv]
        have hring : a * r + -(a * c) = a * (r - c) := by ring
        calc omegaPow k (a * r) * (Real.sqrt (k : ℝ) : ℂ)⁻¹ *
                (omegaPow k (-(a * c)) * (Real.sqrt (k : ℝ) : ℂ)⁻¹)
            = ((Real.sqrt (k : ℝ) : ℂ)⁻¹ * (Real.sqrt (k : ℝ) : ℂ)⁻¹) *
                (omegaPow k (a * r) * omegaPow k (-(a * c))) := by ring
          _ = (k : ℂ)⁻¹ * omegaPow k (a * (r - c)) := by rw [hsq, ← omegaPow_add, hring]
    _ = if r = c then 1 else 0 := by
        rw [sum_omegaPow_mul]
        by_cases hrc : r = c
        · subst hrc
          have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
          simp [hkC]
        · have hne : r - c ≠ 0 := sub_ne_zero.mpr hrc
          simp [hrc, hne]

/-! ### Mixer Unitary and Two-Qudit Projectors -/

/-- The single-qudit QAOA mixer unitary `B(β) = ∑_{a ∈ ZMod k} e^{i β_a} |φ_a⟩⟨φ_a|`
(`eq:Deltadef`, `main.tex:465`). -/
noncomputable def mixerB (k : ℕ) [NeZero k] (β : ZMod k → ℝ) : Matrix (ZMod k) (ZMod k) ℂ :=
  ∑ a : ZMod k, Complex.exp (I * (β a : ℂ)) •
    Matrix.of (fun r c ↦ phiVec k a r * star (phiVec k a c))

/-- Matrix entry of `mixerB`. -/
theorem mixerB_apply (k : ℕ) [NeZero k] (β : ZMod k → ℝ) (r c : ZMod k) :
    mixerB k β r c =
      ∑ a : ZMod k, Complex.exp (I * (β a : ℂ)) * (phiVec k a r * star (phiVec k a c)) := by
  simp [mixerB]

/-- `B(β) |φ_a⟩ = e^{i β_a} |φ_a⟩` (`main.tex:1016`). -/
theorem mixerB_mulVec_phiVec {k : ℕ} [NeZero k] (β : ZMod k → ℝ) (a : ZMod k) :
    mixerB k β *ᵥ phiVec k a = Complex.exp (I * (β a : ℂ)) • phiVec k a := by
  classical
  ext r
  simp only [Matrix.mulVec, dotProduct, mixerB_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ c : ZMod k,
          (∑ b : ZMod k, Complex.exp (I * (β b : ℂ)) * (phiVec k b r * star (phiVec k b c))) *
            phiVec k a c
      = ∑ b : ZMod k, Complex.exp (I * (β b : ℂ)) * phiVec k b r *
          (star (phiVec k b) ⬝ᵥ phiVec k a) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1; ext b
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
        congr 1; ext c; ring
    _ = Complex.exp (I * (β a : ℂ)) * phiVec k a r := by
        simp_rw [dotProduct_star_phiVec]
        simp

/-- Adjoint identity `B(-β) = B(β)ᴴ` (`main.tex:714`). -/
theorem mixerB_neg (k : ℕ) [NeZero k] (β : ZMod k → ℝ) :
    mixerB k (-β) = (mixerB k β)ᴴ := by
  ext r c
  simp only [mixerB_apply, Matrix.conjTranspose_apply, Pi.neg_apply, Complex.ofReal_neg,
    map_sum, map_mul, RCLike.star_def, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  congr 1; ext a
  have hneg : -I * (β a : ℂ) = I * -(β a : ℂ) := by ring
  rw [hneg]
  ring

/-- Multiplicative law `B(β₁) * B(β₂) = B(β₁ + β₂)`. -/
theorem mixerB_mul {k : ℕ} [NeZero k] (β₁ β₂ : ZMod k → ℝ) :
    mixerB k β₁ * mixerB k β₂ = mixerB k (β₁ + β₂) := by
  classical
  ext r c
  simp only [Matrix.mul_apply, mixerB_apply, Pi.add_apply, Complex.ofReal_add]
  calc ∑ x : ZMod k,
          (∑ a : ZMod k, Complex.exp (I * (β₁ a : ℂ)) * (phiVec k a r * star (phiVec k a x))) *
          (∑ b : ZMod k, Complex.exp (I * (β₂ b : ℂ)) * (phiVec k b x * star (phiVec k b c)))
      = ∑ a : ZMod k, ∑ b : ZMod k,
          Complex.exp (I * (β₁ a : ℂ)) * Complex.exp (I * (β₂ b : ℂ)) *
          phiVec k a r * star (phiVec k b c) * (star (phiVec k a) ⬝ᵥ phiVec k b) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1; ext a
        rw [Finset.sum_comm]
        congr 1; ext b
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
        congr 1; ext x; ring
    _ = ∑ a : ZMod k, Complex.exp (I * ((β₁ a : ℂ) + (β₂ a : ℂ))) *
          (phiVec k a r * star (phiVec k a c)) := by
        simp_rw [dotProduct_star_phiVec]
        congr 1; ext a
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [← Complex.exp_add, mul_add]
        ring

/-- `B(0) = 1`. -/
theorem mixerB_zero {k : ℕ} [NeZero k] : mixerB k 0 = 1 := by
  simpa [mixerB] using sum_outer_phiVec (k := k)

/-- `B(β)` is unitary for every `β : ZMod k → ℝ` (`main.tex:462, 714`). -/
theorem mixerB_mem_unitaryGroup {k : ℕ} [NeZero k] (β : ZMod k → ℝ) :
    mixerB k β ∈ Matrix.unitaryGroup (ZMod k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← mixerB_neg, mixerB_mul,
    add_neg_cancel, mixerB_zero]

/-- `B(β)` is $2\pi$-periodic in each coordinate of `β`. -/
theorem mixerB_periodic {k : ℕ} [NeZero k] (β : ZMod k → ℝ) (m : ZMod k → ℤ) :
    mixerB k (fun a ↦ β a + 2 * Real.pi * (m a : ℝ)) = mixerB k β := by
  ext r c
  simp only [mixerB_apply]
  congr 1; ext a
  have h : I * ((β a + 2 * Real.pi * (m a : ℝ) : ℝ) : ℂ) =
      I * (β a : ℂ) + (m a : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Entrywise complex conjugation of `mixerB` negates indices mod `k`:
`conj (B(β)) = B(fun a ↦ -β (-a))` (cf. `main.tex:899`). -/
theorem mixerB_conj_entrywise {k : ℕ} [NeZero k] (β : ZMod k → ℝ) (r c : ZMod k) :
    starRingEnd ℂ (mixerB k β r c) = mixerB k (fun a ↦ -β (-a)) r c := by
  simp only [mixerB_apply, map_sum, map_mul, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal]
  refine Fintype.sum_equiv (Equiv.neg (ZMod k)) _ _ fun a ↦ ?_
  have hphi : ∀ x : ZMod k, starRingEnd ℂ (phiVec k a x) = phiVec k (-a) x := by
    intro x
    simp only [phiVec, map_mul, map_inv₀, Complex.conj_ofReal, ← RCLike.star_def, star_omegaPow]
    congr 2; ring
  have hphi' : starRingEnd ℂ (star (phiVec k a c)) = star (phiVec k (-a) c) := by
    rw [RCLike.star_def, hphi c]
  have hexp : -I * (β a : ℂ) = I * ((-β (-(-a)) : ℝ) : ℂ) := by
    simp only [neg_neg, Complex.ofReal_neg]; ring
  rw [hexp, hphi r, hphi']
  rfl

/-- `mixerB` commutes with `pauliX` (`main.tex:463`). -/
theorem commute_mixerB_pauliX {k : ℕ} [NeZero k] (β : ZMod k → ℝ) :
    Commute (mixerB k β) (pauliX k) := by
  classical
  have hbasis : ∀ a : ZMod k,
      (mixerB k β * pauliX k) *ᵥ phiVec k a = (pauliX k * mixerB k β) *ᵥ phiVec k a := by
    intro a
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliX_mulVec_phiVec, mixerB_mulVec_phiVec,
      Matrix.mulVec_smul, Matrix.mulVec_smul, mixerB_mulVec_phiVec, pauliX_mulVec_phiVec,
      smul_comm]
  ext r c
  have hid := sum_outer_phiVec (k := k)
  have hmul : ∀ M : Matrix (ZMod k) (ZMod k) ℂ,
      M r c = ∑ a : ZMod k, (M *ᵥ phiVec k a) r * star (phiVec k a c) := by
    intro M
    have h1 : (M * (1 : Matrix (ZMod k) (ZMod k) ℂ)) r c = M r c := by simp
    rw [← h1, ← hid, Matrix.mul_sum, Matrix.sum_apply]
    congr 1; ext a
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    congr 1; ext x; ring
  rw [hmul (mixerB k β * pauliX k), hmul (pauliX k * mixerB k β)]
  congr 1; ext a
  rw [hbasis a]

/-- Two-qudit diagonal projector `\Pi(b) = ∑_a |a, a+b⟩⟨a, a+b|` on `ℂ^k ⊗ ℂ^k`
(`eq:Pibprojectordef`, `main.tex:437`). -/
def pairProj (k : ℕ) (b : ZMod k) : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  Matrix.diagonal fun p ↦ by classical exact if p.2 = p.1 + b then 1 else 0

/-- $n$-qudit diagonal projector `\Pi_{i,j}(b)` acting on qudits `i` and `j` (`main.tex:439`). -/
def liftPairProj (n k : ℕ) (i j : Fin n) (b : ZMod k) :
    Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
  Matrix.diagonal fun x ↦ by classical exact if x j = x i + b then 1 else 0

/-- Diagonal representation of `liftPairProj`. -/
theorem liftPairProj_eq_diagonal (n k : ℕ) (i j : Fin n) (b : ZMod k) :
    liftPairProj n k i j b =
      Matrix.diagonal (fun x : Fin n → ZMod k ↦
        by classical exact if x j = x i + b then 1 else 0) := by
  rfl

/-- Entry formula for `liftPairProj`. -/
theorem liftPairProj_apply (n k : ℕ) (i j : Fin n) (b : ZMod k) (x y : Fin n → ZMod k) :
    liftPairProj n k i j b x y =
      by classical exact if x = y then (if x j = x i + b then 1 else 0) else 0 := by
  classical
  simp [liftPairProj, Matrix.diagonal_apply]

/-- Symmetry `\Pi_{i,j}(b) = \Pi_{j,i}(-b)` (`main.tex:439`). -/
theorem liftPairProj_swap (n k : ℕ) (i j : Fin n) (b : ZMod k) :
    liftPairProj n k i j b = liftPairProj n k j i (-b) := by
  classical
  ext x y
  simp only [liftPairProj, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hiff : (x j = x i + b) ↔ (x i = x j + -b) := by
      constructor <;> intro h <;> rw [h] <;> ring
    simp [hiff]
  · simp [hxy]

/-- `\Pi_{i,j}(b)` is idempotent (`main.tex:439, 497`). -/
theorem liftPairProj_mul_self (n k : ℕ) [NeZero k] (i j : Fin n) (b : ZMod k) :
    liftPairProj n k i j b * liftPairProj n k i j b = liftPairProj n k i j b := by
  classical
  ext x y
  simp only [liftPairProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- `\Pi_{i,j}(b)` is Hermitian. -/
theorem liftPairProj_isHermitian (n k : ℕ) (i j : Fin n) (b : ZMod k) :
    (liftPairProj n k i j b).IsHermitian := by
  classical
  ext x y
  simp only [liftPairProj, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply, Pi.star_apply]
  split_ifs <;> simp

/-- Resolution of the identity: `∑_{b ∈ ZMod k} \Pi_{i,j}(b) = 1`. -/
theorem sum_liftPairProj (n k : ℕ) [NeZero k] (i j : Fin n) :
    ∑ b : ZMod k, liftPairProj n k i j b = 1 := by
  classical
  ext x y
  simp only [Matrix.sum_apply, liftPairProj, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hxy
  · rw [Finset.sum_eq_single (x j - x i)]
    · simp
    · intro b _ hb
      have hne : x j ≠ x i + b := fun h ↦ hb (by rw [h]; ring)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp

/-- $n$-qudit tensor product of a single-qudit operator `A : Matrix (ZMod k) (ZMod k) ℂ`. -/
def tensorPow (n k : ℕ) (A : Matrix (ZMod k) (ZMod k) ℂ) :
    Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
  Matrix.of fun x y ↦ ∏ v : Fin n, A (x v) (y v)

/-- Entry formula for `tensorPow`. -/
theorem tensorPow_apply (n k : ℕ) (A : Matrix (ZMod k) (ZMod k) ℂ) (x y : Fin n → ZMod k) :
    tensorPow n k A x y = ∏ v : Fin n, A (x v) (y v) := by rfl

/-- Multiplicativity of `tensorPow`: `A^{\otimes n} * B^{\otimes n} = (A * B)^{\otimes n}`. -/
theorem tensorPow_mul (n k : ℕ) [NeZero k] (A B : Matrix (ZMod k) (ZMod k) ℂ) :
    tensorPow n k A * tensorPow n k B = tensorPow n k (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, tensorPow, Matrix.of_apply]
  have h := Fintype.prod_sum (fun (v : Fin n) (c : ZMod k) ↦ A (x v) c * B c (y v))
  rw [h]
  congr 1; ext z
  rw [Finset.prod_mul_distrib]

/-- `tensorPow n k 1 = 1`. -/
theorem tensorPow_one (n k : ℕ) :
    tensorPow n k (1 : Matrix (ZMod k) (ZMod k) ℂ) = 1 := by
  classical
  ext x y
  simp only [tensorPow, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ y v := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

/-- Conjugate transpose of `tensorPow`: `(A^{\otimes n})ᴴ = (Aᴴ)^{\otimes n}`. -/
theorem tensorPow_conjTranspose (n k : ℕ) (A : Matrix (ZMod k) (ZMod k) ℂ) :
    (tensorPow n k A)ᴴ = tensorPow n k Aᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]

/-- `tensorPow` preserves unitarity. -/
theorem tensorPow_mem_unitaryGroup {n k : ℕ} [NeZero k] {U : Matrix (ZMod k) (ZMod k) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ZMod k) ℂ) :
    tensorPow n k U ∈ Matrix.unitaryGroup (Fin n → ZMod k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [tensorPow_conjTranspose, tensorPow_mul, hU, tensorPow_one]

/-- Single-qudit operator `pauliZ^a` acting on qudit `u` of an $n$-qudit system. -/
noncomputable def liftPauliZPow (n k : ℕ) (u : Fin n) (a : ZMod k) :
    Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
  Matrix.diagonal fun x ↦ omegaPow k (a * x u)

/-- Fourier expansion `\Pi_{u,v}(b) = (1/k) ∑_{a ∈ ZMod k} ω^{ab} Z_u^a Z_v^{-a}`
(`eq:ftpiuvb`, `main.tex:801`). -/
theorem liftPairProj_eq_fourier {n k : ℕ} [NeZero k] (u v : Fin n) (b : ZMod k) :
    liftPairProj n k u v b =
      ((k : ℂ)⁻¹) • ∑ a : ZMod k, omegaPow k (a * b) •
        (liftPauliZPow n k u a * liftPauliZPow n k v (-a)) := by
  classical
  ext x y
  simp only [liftPairProj, liftPauliZPow, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hsum :
        ∑ a : ZMod k, omegaPow k (a * b) * (omegaPow k (a * x u) * omegaPow k (-a * x v)) =
          ∑ a : ZMod k, omegaPow k (a * (b + x u - x v)) := by
      congr 1; ext a
      rw [← omegaPow_add, ← omegaPow_add]
      congr 1; ring
    rw [hsum, sum_omegaPow_mul]
    have hiff : (b + x u - x v = 0) ↔ (x v = x u + b) := by
      constructor <;> intro h
      · calc x v = b + x u - (b + x u - x v) := by ring
          _ = x u + b := by rw [h]; ring
      · rw [h]; ring
    by_cases hxv : x v = x u + b
    · have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
      have h0 : b + x u - x v = 0 := hiff.mpr hxv
      rw [h0]
      simp [hxv, hkC]
    · have hne : b + x u - x v ≠ 0 := mt hiff.mp hxv
      simp [hxv, hne]
  · simp [hxy]

/-! ### Cost Hamiltonians and Level-$p$ QAOA -/

/-- General $2$-local cost function Hamiltonian
`C = ∑_{i < j} ∑_{b ∈ ZMod k} J_{i,j}(b) \Pi_{i,j}(b)` (`eq:costfunctionhamiltonian`,
`main.tex:433`). -/
def costHamiltonian {n k : ℕ} [NeZero k] (J : Fin n → Fin n → ZMod k → ℝ) :
    Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then
    ∑ b : ZMod k, (J i j b : ℂ) • liftPairProj n k i j b
  else 0

/-- Classical diagonal energy of `costHamiltonian J` on computational basis state `x`. -/
def costEnergy {n k : ℕ} (J : Fin n → Fin n → ZMod k → ℝ) (x : Fin n → ZMod k) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then J i j (x j - x i) else 0

/-- Sum formula for `costEnergy`. -/
theorem costEnergy_eq_sum {n k : ℕ} (J : Fin n → Fin n → ZMod k → ℝ)
    (x : Fin n → ZMod k) :
    costEnergy J x = ∑ i : Fin n, ∑ j : Fin n, if i < j then J i j (x j - x i) else 0 := by rfl

/-- `costHamiltonian J` is diagonal with entries `costEnergy J x`. -/
theorem costHamiltonian_eq_diagonal {n k : ℕ} [NeZero k] (J : Fin n → Fin n → ZMod k → ℝ) :
    costHamiltonian J = Matrix.diagonal (fun x ↦ (costEnergy J x : ℂ)) := by
  classical
  ext x y
  simp only [costHamiltonian, costEnergy, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · simp only [Matrix.sum_apply, Matrix.smul_apply, liftPairProj, Matrix.diagonal_apply,
        ↓reduceIte, smul_eq_mul]
      rw [Finset.sum_eq_single (x j - x i)]
      · simp
      · intro b _ hb
        have hne : x j ≠ x i + b := fun h ↦ hb (by rw [h]; ring)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · simp [liftPairProj, hxy]
    · simp

/-- `costHamiltonian J` is Hermitian. -/
theorem costHamiltonian_isHermitian {n k : ℕ} [NeZero k] (J : Fin n → Fin n → ZMod k → ℝ) :
    (costHamiltonian J).IsHermitian := by
  rw [costHamiltonian_eq_diagonal]
  ext x y
  classical
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hxy, hyx]

/-- `costHamiltonian J` commutes with the global symmetry `X^{\otimes n}` (`main.tex:449`). -/
theorem commute_costHamiltonian_pauliXPow {n k : ℕ} [NeZero k]
    (J : Fin n → Fin n → ZMod k → ℝ) :
    Commute (costHamiltonian J) (tensorPow n k (pauliX k)) := by
  classical
  rw [costHamiltonian_eq_diagonal]
  ext x y
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, tensorPow, Matrix.of_apply, pauliX_apply]
  by_cases hshift : ∀ v : Fin n, x v = y v + 1
  · have henergy : costEnergy J x = costEnergy J y := by
      unfold costEnergy
      congr 1; ext i; congr 1; ext j
      split_ifs with hij
      · rw [hshift j, hshift i]; ring_nf
      · rfl
    rw [henergy, mul_comm]
  · push Not at hshift
    obtain ⟨v, hv⟩ := hshift
    have hprod : (∏ w : Fin n, if x w = y w + 1 then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    simp [hprod]

/-- MAX-$k$-CUT couplings `J_{i,j}(b) = 1 - δ_{b,0}` for `(i,j) ∈ E`, else `0`
(`eq:jijbeq`, `main.tex:443`). -/
noncomputable def maxKCutCouplings {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    Fin n → Fin n → ZMod k → ℝ :=
  fun i j b ↦ by classical exact if G.Adj i j ∧ b ≠ 0 then 1 else 0

/-- MAX-$k$-CUT cost Hamiltonian `C(G)` (`eq:costfunctionhamiltonian`, `eq:jijbeq`). -/
noncomputable def maxKCutHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) [NeZero k] :
    Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
  costHamiltonian (maxKCutCouplings G k)

/-- `maxKCutHamiltonian` as `costHamiltonian` of `maxKCutCouplings`. -/
theorem maxKCutHamiltonian_eq_costHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    [NeZero k] :
    maxKCutHamiltonian G k = costHamiltonian (maxKCutCouplings G k) := by rfl

/-- The diagonal energy of `maxKCutHamiltonian G k` equals `kCutCost G k x`. -/
theorem costEnergy_maxKCutCouplings {n k : ℕ} (G : SimpleGraph (Fin n))
    (x : Fin n → ZMod k) :
    costEnergy (maxKCutCouplings G k) x = (kCutCost G k x : ℝ) := by
  classical
  rw [kCutCost_fin_eq_sum_lt]
  unfold costEnergy maxKCutCouplings
  push_cast
  congr 1; ext i; congr 1; ext j
  have hiff : (x j - x i ≠ 0) ↔ (x i ≠ x j) := by
    rw [ne_eq, sub_eq_zero, eq_comm]
  by_cases hij : i < j <;> by_cases hadj : G.Adj i j <;> by_cases hx : x i ≠ x j
  · simp [hij, hadj, hx, hiff.mpr hx]
  · simp [hij, hadj, hx, mt hiff.mp hx]
  · simp [hij, hadj]
  · simp [hij, hadj]
  · simp [hij]
  · simp [hij]
  · simp [hij]
  · simp [hij]

/-- Single edge term `C_{i,j} = I - \Pi_{i,j}(0)` in the MAX-$k$-CUT Hamiltonian
(`main.tex:577-579`). -/
def edgeTerm (n k : ℕ) (i j : Fin n) : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
  Matrix.diagonal fun x ↦ by classical exact if x i ≠ x j then 1 else 0

/-- `maxKCutHamiltonian G k` decomposes as the sum of `edgeTerm n k i j` over edges of `G`
(`main.tex:577`). -/
theorem maxKCutHamiltonian_eq_sum_edgeTerm {n k : ℕ} [NeZero k] (G : SimpleGraph (Fin n)) :
    maxKCutHamiltonian G k =
      ∑ i : Fin n, ∑ j : Fin n,
        by classical exact if i < j ∧ G.Adj i j then edgeTerm n k i j else 0 := by
  classical
  rw [maxKCutHamiltonian, costHamiltonian_eq_diagonal]
  ext x y
  simp only [costEnergy_maxKCutCouplings, kCutCost_fin_eq_sum_lt, Matrix.diagonal_apply,
    Matrix.sum_apply, edgeTerm]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : i < j ∧ G.Adj i j <;> by_cases h2 : x i ≠ x j <;> simp [h1, h2]
  · simp only [hxy, ↓reduceIte]
    refine (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_).symm
    split_ifs <;> simp [hxy]

/-- The $n$-qudit uniform superposition state `|+^n⟩ = |+⟩^{\otimes n}` (`main.tex:456`). -/
noncomputable def plusPowVec (n k : ℕ) : (Fin n → ZMod k) → ℂ :=
  fun x ↦ ∏ v : Fin n, plusVec k (x v)

/-- Entry formula for `plusPowVec`. -/
theorem plusPowVec_apply (n k : ℕ) (x : Fin n → ZMod k) :
    plusPowVec n k x = ∏ v : Fin n, plusVec k (x v) := by rfl

/-- `|+^n⟩` has unit squared norm. -/
theorem dotProduct_star_plusPowVec {n k : ℕ} [NeZero k] :
    star (plusPowVec n k) ⬝ᵥ plusPowVec n k = 1 := by
  simp only [dotProduct, Pi.star_apply, plusPowVec]
  calc ∑ x : Fin n → ZMod k,
          star (∏ v : Fin n, plusVec k (x v)) * ∏ v : Fin n, plusVec k (x v)
      = ∑ x : Fin n → ZMod k, ∏ v : Fin n, (star (plusVec k (x v)) * plusVec k (x v)) := by
        congr 1; ext x
        rw [star_prod, Finset.prod_mul_distrib]
    _ = ∏ _v : Fin n, ∑ c : ZMod k, star (plusVec k c) * plusVec k c := by
        exact (Fintype.prod_sum (fun (_ : Fin n) (c : ZMod k) ↦
          star (plusVec k c) * plusVec k c)).symm
    _ = 1 := by
        have h1 : (∑ c : ZMod k, star (plusVec k c) * plusVec k c) = 1 :=
          dotProduct_star_plusVec (k := k)
        rw [Finset.prod_eq_one (fun _ _ ↦ h1)]

/-- Phase separator unitary `e^{-i γ C}` for a diagonal real Hamiltonian
`E : (Fin n → ZMod k) → ℝ`. -/
noncomputable def phaseSep (n k : ℕ) (E : (Fin n → ZMod k) → ℝ) (γ : ℝ) :
    Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
  Matrix.diagonal fun x ↦ Complex.exp (-I * (γ : ℂ) * (E x : ℂ))

/-- Diagonal formula for `phaseSep`. -/
theorem phaseSep_eq_diagonal (n k : ℕ) (E : (Fin n → ZMod k) → ℝ) (γ : ℝ) :
    phaseSep n k E γ =
      Matrix.diagonal fun x ↦ Complex.exp (-I * (γ : ℂ) * (E x : ℂ)) := by rfl

/-- Exponential of a complex diagonal matrix equals the diagonal of scalar complex exponentials. -/
theorem exp_diagonal_complex {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) :
    NormedSpace.exp (Matrix.diagonal f) = Matrix.diagonal (fun x ↦ Complex.exp (f x)) := by
  rw [Matrix.exp_diagonal]
  congr 1; ext x
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsum : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • f ^ m)
      (∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • f ^ m) :=
    (NormedSpace.expSeries_summable' f).hasSum
  have hx : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • (f x) ^ m)
      ((∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • f ^ m) x) := by
    simpa [HasSum, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply] using
      (tendsto_pi_nhds.mp hsum x)
  exact hx.tsum_eq.symm

/-- `phaseSep n k E γ` equals the matrix exponential `NormedSpace.exp` of `-i γ diag(E)`. -/
theorem phaseSep_eq_matrix_exp {n k : ℕ} [NeZero k] (E : (Fin n → ZMod k) → ℝ) (γ : ℝ) :
    phaseSep n k E γ =
      NormedSpace.exp (Matrix.diagonal fun x : Fin n → ZMod k ↦ -I * (γ : ℂ) * (E x : ℂ)) := by
  classical
  exact (exp_diagonal_complex fun x : Fin n → ZMod k ↦ -I * (γ : ℂ) * (E x : ℂ)).symm

/-- `phaseSep` is unitary. -/
theorem phaseSep_mem_unitaryGroup {n k : ℕ} [NeZero k] (E : (Fin n → ZMod k) → ℝ) (γ : ℝ) :
    phaseSep n k E γ ∈ Matrix.unitaryGroup (Fin n → ZMod k) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [phaseSep, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def, ← Complex.exp_conj,
    ← Complex.exp_add]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have h0 : -I * (γ : ℂ) * (E x : ℂ) + starRingEnd ℂ (-I * (γ : ℂ) * (E x : ℂ)) = 0 := by
      simp [mul_assoc]
    rw [h0, Complex.exp_zero]
  · simp [hxy]

/-- Level-$p$ QAOA unitary `U(β, γ) = ∏_{t=1}^p B(β^{(t)})^{\otimes n} e^{-i γ^{(t)} C}`
(`main.tex:460`), applying layer `t = 0` first and layer `t = p - 1` last. -/
noncomputable def qaoaUnitary (p n k : ℕ) [NeZero k] (E : (Fin n → ZMod k) → ℝ)
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
  match p with
  | 0 => 1
  | p' + 1 =>
    tensorPow n k (mixerB k (β (Fin.last p'))) *
      phaseSep n k E (γ (Fin.last p')) *
      qaoaUnitary p' n k E (fun t ↦ β t.castSucc) (fun t ↦ γ t.castSucc)

/-- Level-$0$ QAOA unitary is the identity matrix. -/
theorem qaoaUnitary_zero (n k : ℕ) [NeZero k] (E : (Fin n → ZMod k) → ℝ)
    (β : Fin 0 → ZMod k → ℝ) (γ : Fin 0 → ℝ) :
    qaoaUnitary 0 n k E β γ = 1 := by rfl

/-- Recursive step of `qaoaUnitary`. -/
theorem qaoaUnitary_succ (p' n k : ℕ) [NeZero k] (E : (Fin n → ZMod k) → ℝ)
    (β : Fin (p' + 1) → ZMod k → ℝ) (γ : Fin (p' + 1) → ℝ) :
    qaoaUnitary (p' + 1) n k E β γ =
      tensorPow n k (mixerB k (β (Fin.last p'))) *
        phaseSep n k E (γ (Fin.last p')) *
        qaoaUnitary p' n k E (fun t ↦ β t.castSucc) (fun t ↦ γ t.castSucc) := by rfl

/-- `qaoaUnitary` is unitary. -/
theorem qaoaUnitary_mem_unitaryGroup {p n k : ℕ} [NeZero k] (E : (Fin n → ZMod k) → ℝ)
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    qaoaUnitary p n k E β γ ∈ Matrix.unitaryGroup (Fin n → ZMod k) ℂ := by
  induction p with
  | zero => exact one_mem _
  | succ p' ih =>
    unfold qaoaUnitary
    exact mul_mem (mul_mem (tensorPow_mem_unitaryGroup (mixerB_mem_unitaryGroup _))
      (phaseSep_mem_unitaryGroup E _)) (ih _ _)

/-- Level-$p$ QAOA ansatz state `|ψ(β, γ)⟩ = U(β, γ) |+^n⟩` (`eq:psigammaqaoa`,
`main.tex:456`). -/
noncomputable def qaoaState (p n k : ℕ) [NeZero k] (E : (Fin n → ZMod k) → ℝ)
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) : (Fin n → ZMod k) → ℂ :=
  qaoaUnitary p n k E β γ *ᵥ plusPowVec n k

/-- Matrix-vector formula for `qaoaState`. -/
theorem qaoaState_eq_mulVec (p n k : ℕ) [NeZero k] (E : (Fin n → ZMod k) → ℝ)
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    qaoaState p n k E β γ = qaoaUnitary p n k E β γ *ᵥ plusPowVec n k := by rfl

/-- `qaoaState` has unit squared norm `⟨ψ|ψ⟩ = 1`. -/
theorem dotProduct_star_qaoaState {p n k : ℕ} [NeZero k] (E : (Fin n → ZMod k) → ℝ)
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    star (qaoaState p n k E β γ) ⬝ᵥ qaoaState p n k E β γ = 1 := by
  unfold qaoaState
  have hU := Matrix.mem_unitaryGroup_iff'.mp (qaoaUnitary_mem_unitaryGroup (p := p) E β γ)
  rw [Matrix.star_eq_conjTranspose] at hU
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
    Matrix.vecMul_one, dotProduct_star_plusPowVec]

/-- Real expectation value `Re ⟨ψ | M | ψ⟩` of an operator `M` in a state `ψ`. -/
noncomputable def stateExpect {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (M : Matrix ι ι ℂ) : ℝ :=
  (star ψ ⬝ᵥ (M *ᵥ ψ)).re

/-- Formula for `stateExpect`. -/
theorem stateExpect_eq {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (M : Matrix ι ι ℂ) :
    stateExpect ψ M = (star ψ ⬝ᵥ (M *ᵥ ψ)).re := by rfl

/-- For a real diagonal matrix, `stateExpect ψ (diagonal f) = ∑ x, ‖ψ x‖^2 * f x`. -/
theorem stateExpect_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ)
    (f : ι → ℝ) :
    stateExpect ψ (Matrix.diagonal fun x ↦ (f x : ℂ)) = ∑ x : ι, ‖ψ x‖ ^ 2 * f x := by
  unfold stateExpect
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.re_sum]
  congr 1; ext x
  have h1 : star (ψ x) * ((f x : ℂ) * ψ x) = ((‖ψ x‖ ^ 2 * f x : ℝ) : ℂ) := by
    have hnorm : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc star (ψ x) * ((f x : ℂ) * ψ x)
        = (star (ψ x) * ψ x) * (f x : ℂ) := by ring
      _ = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) * (f x : ℂ) := by rw [hnorm]
      _ = ((‖ψ x‖ ^ 2 * f x : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, Complex.ofReal_re]

/-- Level-$p$ QAOA expected energy `⟨ψ(β, γ) | C(G) | ψ(β, γ)⟩` for MAX-$k$-CUT
(`main.tex:474, 577`). -/
noncomputable def qaoaEnergy (p : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) [NeZero k]
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) : ℝ :=
  stateExpect (qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ) (maxKCutHamiltonian G k)

/-- Formula for `qaoaEnergy` as `stateExpect`. -/
theorem qaoaEnergy_eq_stateExpect (p : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) [NeZero k]
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    qaoaEnergy p G k β γ =
      stateExpect (qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ)
        (maxKCutHamiltonian G k) := by rfl

/-- `qaoaEnergy` is nonnegative (`main.tex:652`). -/
theorem qaoaEnergy_nonneg {p n k : ℕ} [NeZero k] (G : SimpleGraph (Fin n))
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    0 ≤ qaoaEnergy p G k β γ := by
  classical
  unfold qaoaEnergy
  rw [maxKCutHamiltonian, costHamiltonian_eq_diagonal, stateExpect_diagonal_ofReal]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  rw [costEnergy_maxKCutCouplings]
  positivity

/-- `qaoaEnergy` is bounded above by `maxKCut G k` (`main.tex:652`). -/
theorem qaoaEnergy_le_maxKCut {p n k : ℕ} [NeZero k] (G : SimpleGraph (Fin n))
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    qaoaEnergy p G k β γ ≤ (maxKCut G k : ℝ) := by
  classical
  unfold qaoaEnergy
  rw [maxKCutHamiltonian, costHamiltonian_eq_diagonal, stateExpect_diagonal_ofReal]
  have hnorm_sum :
      ∑ x : Fin n → ZMod k,
        ‖qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ x‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re (dotProduct_star_qaoaState (p := p)
      (costEnergy (maxKCutCouplings G k)) β γ)
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at h1
    rw [← h1]
    congr 1; ext x
    have hmul : (star (qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ x) *
        qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ x).re =
        ‖qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ x‖ ^ 2 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact hmul.symm
  calc ∑ x : Fin n → ZMod k,
          ‖qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ x‖ ^ 2 *
            costEnergy (maxKCutCouplings G k) x
      ≤ ∑ x : Fin n → ZMod k,
          ‖qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ x‖ ^ 2 * (maxKCut G k : ℝ) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [costEnergy_maxKCutCouplings]
        gcongr
        exact_mod_cast kCutCost_le_maxKCut G x
    _ = (maxKCut G k : ℝ) := by
        rw [← Finset.sum_mul, hnorm_sum, one_mul]

/-- The set of QAOA energies over all angles `(β, γ)` is bounded above. -/
theorem bddAbove_range_qaoaEnergy {p n k : ℕ} [NeZero k] (G : SimpleGraph (Fin n)) :
    BddAbove (Set.range fun θ : (Fin p → ZMod k → ℝ) × (Fin p → ℝ) ↦
      qaoaEnergy p G k θ.1 θ.2) :=
  ⟨(maxKCut G k : ℝ), by rintro _ ⟨θ, rfl⟩; exact qaoaEnergy_le_maxKCut G θ.1 θ.2⟩

/-- Optimal level-$p$ QAOA energy `\max_{\beta, \gamma} \langle\psi(\beta,\gamma)|C(G)|\psi\rangle`
(`main.tex:480, 531`). -/
noncomputable def maxQaoaEnergy (p : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) [NeZero k] : ℝ :=
  ⨆ θ : (Fin p → ZMod k → ℝ) × (Fin p → ℝ), qaoaEnergy p G k θ.1 θ.2

/-- Every angle choice has energy at most `maxQaoaEnergy`. -/
theorem qaoaEnergy_le_maxQaoaEnergy {p n k : ℕ} [NeZero k] (G : SimpleGraph (Fin n))
    (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ) :
    qaoaEnergy p G k β γ ≤ maxQaoaEnergy p G k :=
  le_ciSup (bddAbove_range_qaoaEnergy G) (β, γ)

/-- `maxQaoaEnergy` is bounded above by `maxKCut G k` (`main.tex:652`). -/
theorem maxQaoaEnergy_le_maxKCut {p n k : ℕ} [NeZero k] (G : SimpleGraph (Fin n)) :
    maxQaoaEnergy p G k ≤ (maxKCut G k : ℝ) :=
  ciSup_le fun θ ↦ qaoaEnergy_le_maxKCut G θ.1 θ.2

/-- `maxQaoaEnergy` is attained by some optimal angle pair `θ_* = (β_*, γ_*)` (`main.tex:476, 531`),
because `qaoaEnergy` is continuous and $2\pi$-periodic in every angle coordinate. -/
theorem exists_qaoaEnergy_eq_maxQaoaEnergy {p n k : ℕ} [NeZero k] (G : SimpleGraph (Fin n)) :
    ∃ (β : Fin p → ZMod k → ℝ) (γ : Fin p → ℝ), qaoaEnergy p G k β γ = maxQaoaEnergy p G k := by
  let f : ((Fin p → ZMod k → ℝ) × (Fin p → ℝ)) → ℝ := fun θ ↦ qaoaEnergy p G k θ.1 θ.2
  have hcont_mixer : Continuous (fun β : ZMod k → ℝ ↦ mixerB k β) := by
    refine continuous_matrix fun r c ↦ ?_
    simp_rw [mixerB_apply]
    fun_prop
  have hcont_phase :
      Continuous (fun γ : ℝ ↦ phaseSep n k (costEnergy (maxKCutCouplings G k)) γ) := by
    classical
    refine continuous_matrix fun x y ↦ ?_
    simp only [phaseSep, Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  have hcont_U : ∀ q : ℕ, Continuous (fun θ : (Fin q → ZMod k → ℝ) × (Fin q → ℝ) ↦
      qaoaUnitary q n k (costEnergy (maxKCutCouplings G k)) θ.1 θ.2) := by
    intro q
    induction q with
    | zero =>
      simp only [qaoaUnitary]
      exact continuous_const
    | succ q' ih =>
      simp only [qaoaUnitary]
      have h1 : Continuous (fun θ : (Fin (q' + 1) → ZMod k → ℝ) × (Fin (q' + 1) → ℝ) ↦
          tensorPow n k (mixerB k (θ.1 (Fin.last q')))) := by
        refine continuous_matrix fun x y ↦ ?_
        simp only [tensorPow, Matrix.of_apply]
        have hcomp : Continuous (fun θ : (Fin (q' + 1) → ZMod k → ℝ) × (Fin (q' + 1) → ℝ) ↦
            mixerB k (θ.1 (Fin.last q'))) :=
          hcont_mixer.comp ((continuous_apply (Fin.last q')).comp continuous_fst)
        fun_prop
      have h2 : Continuous (fun θ : (Fin (q' + 1) → ZMod k → ℝ) × (Fin (q' + 1) → ℝ) ↦
          phaseSep n k (costEnergy (maxKCutCouplings G k)) (θ.2 (Fin.last q'))) :=
        hcont_phase.comp ((continuous_apply (Fin.last q')).comp continuous_snd)
      have h3 : Continuous (fun θ : (Fin (q' + 1) → ZMod k → ℝ) × (Fin (q' + 1) → ℝ) ↦
          qaoaUnitary q' n k (costEnergy (maxKCutCouplings G k))
            (fun t ↦ θ.1 t.castSucc) (fun t ↦ θ.2 t.castSucc)) := by
        refine ih.comp (Continuous.prodMk ?_ ?_)
        · exact continuous_pi fun t ↦ (continuous_apply t.castSucc).comp continuous_fst
        · exact continuous_pi fun t ↦ (continuous_apply t.castSucc).comp continuous_snd
      exact (h1.mul h2).mul h3
  have hcont_f : Continuous f := by
    unfold f qaoaEnergy stateExpect qaoaState
    have hU := hcont_U p
    have hpsi : Continuous (fun θ : (Fin p → ZMod k → ℝ) × (Fin p → ℝ) ↦
        qaoaUnitary p n k (costEnergy (maxKCutCouplings G k)) θ.1 θ.2 *ᵥ plusPowVec n k) := by
      refine continuous_pi fun x ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    refine Complex.continuous_re.comp ?_
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hper_phase : ∀ (γ : ℝ) (m : ℤ),
      phaseSep n k (costEnergy (maxKCutCouplings G k)) (γ + 2 * Real.pi * (m : ℝ)) =
        phaseSep n k (costEnergy (maxKCutCouplings G k)) γ := by
    intro γ m
    ext x y
    classical
    simp only [phaseSep, Matrix.diagonal_apply]
    split_ifs with hxy
    · rw [costEnergy_maxKCutCouplings]
      have h : -I * ((γ + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * ((kCutCost G k x : ℝ) : ℂ) =
          -I * (γ : ℂ) * ((kCutCost G k x : ℝ) : ℂ) +
            (((-m * (kCutCost G k x : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rfl
  have hper_U : ∀ (q : ℕ) (β : Fin q → ZMod k → ℝ) (γ : Fin q → ℝ)
      (mβ : Fin q → ZMod k → ℤ) (mγ : Fin q → ℤ),
      qaoaUnitary q n k (costEnergy (maxKCutCouplings G k))
          (fun t a ↦ β t a + 2 * Real.pi * (mβ t a : ℝ))
          (fun t ↦ γ t + 2 * Real.pi * (mγ t : ℝ)) =
        qaoaUnitary q n k (costEnergy (maxKCutCouplings G k)) β γ := by
    intro q
    induction q with
    | zero => intros; rfl
    | succ q' ih =>
      intro β γ mβ mγ
      simp only [qaoaUnitary]
      rw [mixerB_periodic, hper_phase, ih]
  let Kβ : Set (Fin p → ZMod k → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) (2 * Real.pi)
  let Kγ : Set (Fin p → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) (2 * Real.pi)
  let K := Kβ ×ˢ Kγ
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hK_nonempty : K.Nonempty := by
    refine ⟨(0, 0), ⟨fun _ _ _ _ ↦ ⟨le_rfl, by positivity⟩, fun _ _ ↦ ⟨le_rfl, by positivity⟩⟩⟩
  obtain ⟨θ₀, _, hθ₀max⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont_f.continuousOn
  refine ⟨θ₀.1, θ₀.2, le_antisymm (qaoaEnergy_le_maxQaoaEnergy G θ₀.1 θ₀.2) ?_⟩
  refine ciSup_le fun θ ↦ ?_
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let mβ : Fin p → ZMod k → ℤ := fun t a ↦ -⌊θ.1 t a / (2 * Real.pi)⌋
  let mγ : Fin p → ℤ := fun t ↦ -⌊θ.2 t / (2 * Real.pi)⌋
  let θ' : (Fin p → ZMod k → ℝ) × (Fin p → ℝ) :=
    (fun t a ↦ θ.1 t a + 2 * Real.pi * (mβ t a : ℝ),
     fun t ↦ θ.2 t + 2 * Real.pi * (mγ t : ℝ))
  have hθ'_mem : θ' ∈ K := by
    constructor
    · intro t _ a _
      dsimp [θ', mβ]
      have hlo := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ.1 t a / (2 * Real.pi)))
      have hhi := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ.1 t a / (2 * Real.pi)))
      push_cast
      constructor <;> linarith
    · intro t _
      dsimp [θ', mγ]
      have hlo := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ.2 t / (2 * Real.pi)))
      have hhi := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ.2 t / (2 * Real.pi)))
      push_cast
      constructor <;> linarith
  have heq : f θ' = f θ := by
    unfold f qaoaEnergy qaoaState
    dsimp [θ']
    rw [hper_U]
  change f θ ≤ f θ₀
  rw [← heq]
  exact hθ₀max hθ'_mem

/-- Level-$p$ QAOA approximation ratio
`\alpha_p^{\mathrm{MC}_k}(G) = \max_\theta E(\theta) / MC_k(G)` (`main.tex:480, 531`). -/
noncomputable def qaoaApproxRatio (p : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    [NeZero k] : ℝ :=
  maxQaoaEnergy p G k / (maxKCut G k : ℝ)

/-- Expansion of `qaoaApproxRatio` as `maxQaoaEnergy / maxKCut`. -/
theorem qaoaApproxRatio_eq_div (p : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    [NeZero k] :
    qaoaApproxRatio p G k = maxQaoaEnergy p G k / (maxKCut G k : ℝ) := by rfl

/-- `qaoaApproxRatio` lies in `[0, 1]`. -/
theorem qaoaApproxRatio_le_one {p n k : ℕ} [NeZero k] (G : SimpleGraph (Fin n)) :
    qaoaApproxRatio p G k ≤ 1 := by
  unfold qaoaApproxRatio
  by_cases h0 : maxKCut G k = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (maxKCut G k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact (div_le_one hpos).mpr (maxQaoaEnergy_le_maxKCut G)

end Papers.arxiv_2011_13420

end
