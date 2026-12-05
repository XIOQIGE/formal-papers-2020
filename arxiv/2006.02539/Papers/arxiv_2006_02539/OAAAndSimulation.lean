module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "Quantum Algorithm
   for Simulating Hamiltonian Dynamics with an Off-diagonal Series Expansion", arXiv:2006.02539,
   https://arxiv.org/abs/2006.02539, DOI: https://doi.org/10.22331/q-2021-04-08-426. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2006_02539.LCUBlockEncoding

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Oblivious Amplitude Amplification, Rescaling Repair, and End-to-End Simulation Error

This module formalizes Section 3.3.3 (Eq. (23), lines 286–318) and the end-to-end `r`-step
Hamiltonian simulation analysis of Kalev & Hen (`arXiv:2006.02539`):

* Exact algebraic OAA master identity for `A = -W R W† R W` (`R = 1 - 2 P₀`) and exact OAA
  corollary `A |0⟩|ψ⟩ = |0⟩ Ũ |ψ⟩` when `s = 2` and `Ũ` is unitary (Eq. (23)).
* Counterexample for `main.tex` line 297 (`W` vs `A`).
* Robust OAA error bounds for `|s - 2| ≤ δ` and `‖Ũ - U‖ ≤ δ` in state norm, projected
  `partialTraceLeft` `Matrix.traceNorm`, and full `partialTraceLeft` `Matrix.traceNorm` (line 314).
* Counterexample showing unrescaled `Γ_i` with `r = ⌈T / ln 2⌉` leaves `2 - s > 1/3` for all `Q`,
  rescaling repair `Γ_i' = (r ln 2 / T) Γ_i`, single-step OAA error bound, and end-to-end
  `r`-step spectral-norm simulation error bound.

## Main definitions

* `Papers.arxiv_2006_02539.ancRefl`, `oaaOp`, `ancTensorState`, `rescaledGamma`,
  `projectedStepOp`

## Main results

* `oaaOp_mul_ancProj`, `oaaOp_exact`, `oaa_W_vs_A_counterexample`
* `robust_oaa_state_bound`, `traceNorm_partialTraceLeft_pureState_sub_le`,
  `robust_oaa_partialTrace_traceNorm`
* `unrescaled_ceil_s_gap_counterexample`, `single_step_oaa_simulation_error`,
  `l2_opNorm_pow_sub_pow_le`, `multi_step_simulation_error`
-/

public section

namespace Papers.arxiv_2006_02539

open Matrix Finset BigOperators PMRHamiltonian
open scoped Matrix.Norms.L2Operator Kronecker

/-! ### Exact and robust Oblivious Amplitude Amplification (Section 3.3.3, Eq. (23), line 314) -/

/-- Reflection `R = 1 - 2 P₀` about the `|a₀⟩` ancilla subspace (Section 3.3.3, line 297). -/
noncomputable def ancRefl {Anc Sys : Type*} [DecidableEq Anc] [DecidableEq Sys] (a₀ : Anc) :
    Matrix (Anc × Sys) (Anc × Sys) ℂ :=
  1 - (2 : ℂ) • ancProj a₀

/-- `P₀` is Hermitian and idempotent (`P₀ * P₀ = P₀`). -/
theorem ancProj_mul_self {Anc Sys : Type*} [Fintype Anc] [Fintype Sys]
    [DecidableEq Anc] [DecidableEq Sys] (a₀ : Anc) :
    ancProj (Sys := Sys) a₀ * ancProj a₀ = ancProj a₀ := by
  rw [ancProj_eq_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  congr 1
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single a₀]
  · by_cases ha : a₀ = a <;> by_cases hb : a₀ = b <;> simp [ha, hb]
  · intro c _ hc; simp [Ne.symm hc]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- `P₀` is Hermitian. -/
theorem isHermitian_ancProj {Anc Sys : Type*} [DecidableEq Anc] [DecidableEq Sys] (a₀ : Anc) :
    (ancProj (Sys := Sys) a₀).IsHermitian := by
  rw [ancProj_eq_kronecker, Matrix.IsHermitian, kronecker_conjTranspose, Matrix.conjTranspose_one]
  congr 1
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
  by_cases ha : a₀ = a <;> by_cases hb : a₀ = b <;> simp [ha, hb]

/-- `R = 1 - 2 P₀` is Hermitian and involutive, hence unitary. -/
theorem ancRefl_mem_unitaryGroup {Anc Sys : Type*} [Fintype Anc] [Fintype Sys]
    [DecidableEq Anc] [DecidableEq Sys] (a₀ : Anc) :
    ancRefl (Sys := Sys) a₀ ∈ Matrix.unitaryGroup (Anc × Sys) ℂ := by
  have hH : (ancRefl (Sys := Sys) a₀).IsHermitian := by
    unfold ancRefl
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, (isHermitian_ancProj a₀).eq]
    simp
  have hsq : ancRefl (Sys := Sys) a₀ * ancRefl a₀ = 1 := by
    unfold ancRefl
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
      mul_smul_comm, ancProj_mul_self]
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  exact hH.mem_unitaryGroup_of_mul_self hsq

/-- Oblivious amplitude amplification operator `A = - W R W† R W` (Section 3.3.3, line 297). -/
noncomputable def oaaOp {Anc Sys : Type*} [Fintype Anc] [Fintype Sys]
    [DecidableEq Anc] [DecidableEq Sys] (W : Matrix (Anc × Sys) (Anc × Sys) ℂ) (a₀ : Anc) :
    Matrix (Anc × Sys) (Anc × Sys) ℂ :=
  -(W * ancRefl a₀ * Wᴴ * ancRefl a₀ * W)

/-- `A = -W R W† R W` is unitary whenever `W` is unitary. -/
theorem oaaOp_mem_unitaryGroup {Anc Sys : Type*} [Fintype Anc] [Fintype Sys]
    [DecidableEq Anc] [DecidableEq Sys] {W : Matrix (Anc × Sys) (Anc × Sys) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Anc × Sys) ℂ) (a₀ : Anc) :
    oaaOp W a₀ ∈ Matrix.unitaryGroup (Anc × Sys) ℂ := by
  have hR := ancRefl_mem_unitaryGroup (Sys := Sys) a₀
  have hprod : W * ancRefl a₀ * Wᴴ * ancRefl a₀ * W ∈ Matrix.unitaryGroup (Anc × Sys) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.unitaryGroup _ ℂ).mul_mem
      ((Matrix.unitaryGroup _ ℂ).mul_mem
        ((Matrix.unitaryGroup _ ℂ).mul_mem
          ((Matrix.unitaryGroup _ ℂ).mul_mem hW hR) (Unitary.star_mem hW)) hR) hW
  unfold oaaOp
  rw [Matrix.mem_unitaryGroup_iff] at hprod ⊢
  simpa using hprod

/-- Exact algebraic OAA master identity on `P₀`:
if `W` is unitary and `P₀ W P₀ = (1 / s) • (|a₀⟩⟨a₀| ⊗ Ũ)`, then
`A P₀ = W (|a₀⟩⟨a₀| ⊗ (1 - (4 / s²) Ũ† Ũ)) + (2 / s) (|a₀⟩⟨a₀| ⊗ Ũ)`
and `P₀ A P₀ = |a₀⟩⟨a₀| ⊗ ((3 / s) Ũ - (4 / s³) Ũ Ũ† Ũ)`. -/
theorem oaaOp_mul_ancProj {Anc Sys : Type*} [Fintype Anc] [Fintype Sys]
    [DecidableEq Anc] [DecidableEq Sys] {W : Matrix (Anc × Sys) (Anc × Sys) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Anc × Sys) ℂ) (a₀ : Anc) {s : ℝ}
    {Utilde : Matrix Sys Sys ℂ}
    (hblock : ancProj a₀ * W * ancProj a₀ =
      (((s⁻¹ : ℝ) : ℂ)) • (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ Utilde)) :
    oaaOp W a₀ * ancProj a₀ =
      W * (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ (1 - (((4 / s ^ 2 : ℝ) : ℂ)) • (Utildeᴴ * Utilde))) +
        (((2 / s : ℝ) : ℂ)) • (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ Utilde) := by
  have hW1 : W * Wᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hW
    rwa [Matrix.star_eq_conjTranspose] at this
  have hW2 : Wᴴ * W = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hW
    rwa [Matrix.star_eq_conjTranspose] at this
  have hP2 : ancProj (Sys := Sys) a₀ * ancProj a₀ = ancProj a₀ := ancProj_mul_self a₀
  have hPh : (ancProj (Sys := Sys) a₀)ᴴ = ancProj a₀ := (isHermitian_ancProj a₀).eq
  -- First compute `P₀ W† P₀ W P₀ = (1 / s²) • (|a₀⟩⟨a₀| ⊗ Ũ† Ũ)`.
  have hPWP_h : ancProj a₀ * Wᴴ * ancProj a₀ =
      (((s⁻¹ : ℝ) : ℂ)) • (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ Utildeᴴ) := by
    have h := congrArg Matrix.conjTranspose hblock
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh, ← Matrix.mul_assoc,
      Matrix.conjTranspose_smul, kronecker_conjTranspose] at h
    have hsing : (Matrix.single a₀ a₀ (1 : ℂ))ᴴ = Matrix.single a₀ a₀ (1 : ℂ) := by
      ext a b; simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
      by_cases ha : a₀ = a <;> by_cases hb : a₀ = b <;> simp [ha, hb]
    simpa [hsing] using h
  have hPW2P : ancProj a₀ * Wᴴ * ancProj a₀ * W * ancProj a₀ =
      (((s⁻¹ ^ 2 : ℝ) : ℂ)) • (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ (Utildeᴴ * Utilde)) := by
    have hsplit : ancProj a₀ * Wᴴ * ancProj a₀ * W * ancProj a₀ =
        (ancProj a₀ * Wᴴ * ancProj a₀) * (ancProj a₀ * W * ancProj a₀) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (ancProj a₀) (ancProj a₀), hP2]
    rw [hsplit, hPWP_h, hblock, smul_mul_smul_comm, ← Matrix.mul_kronecker_mul]
    have hsing2 : Matrix.single a₀ a₀ (1 : ℂ) * Matrix.single a₀ a₀ (1 : ℂ) =
        Matrix.single a₀ a₀ (1 : ℂ) := by
      ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single a₀]
      · by_cases ha : a₀ = a <;> by_cases hb : a₀ = b <;> simp [Matrix.single, ha, hb]
      · intro c _ hc; simp [Matrix.single, Ne.symm hc]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsing2]
    congr 1
    push_cast; ring
  -- Now expand `A P₀ = -W (1 - 2 P₀) W† (1 - 2 P₀) W P₀` directly!
  have hRW : ancRefl a₀ * W * ancProj a₀ =
      W * ancProj a₀ - (2 : ℂ) • (ancProj a₀ * W * ancProj a₀) := by
    unfold ancRefl
    rw [sub_mul, sub_mul, Matrix.one_mul, smul_mul_assoc, smul_mul_assoc]
  have hA_expand :
      oaaOp W a₀ * ancProj a₀ =
        W * ancProj a₀ + (2 : ℂ) • (ancProj a₀ * W * ancProj a₀) -
          (4 : ℂ) • (W * (ancProj a₀ * Wᴴ * ancProj a₀ * W * ancProj a₀)) := by
    unfold oaaOp
    calc
      -(W * ancRefl a₀ * Wᴴ * ancRefl a₀ * W) * ancProj a₀
        = -(W * ancRefl a₀ * Wᴴ * (ancRefl a₀ * W * ancProj a₀)) := by simp [Matrix.mul_assoc]
      _ = -(W * ancRefl a₀ * Wᴴ * (W * ancProj a₀ - (2 : ℂ) • (ancProj a₀ * W * ancProj a₀))) := by
          rw [hRW]
      _ = -(W * ancRefl a₀ * (Wᴴ * W) * ancProj a₀ -
            (2 : ℂ) • (W * ancRefl a₀ * Wᴴ * ancProj a₀ * W * ancProj a₀)) := by
          simp [mul_sub, Matrix.mul_assoc]
      _ = -(W * ancRefl a₀ * ancProj a₀ -
            (2 : ℂ) • (W * ancRefl a₀ * Wᴴ * ancProj a₀ * W * ancProj a₀)) := by
          rw [hW2, Matrix.mul_one]
      _ = -(W * (1 - (2 : ℂ) • ancProj a₀) * ancProj a₀ -
            (2 : ℂ) • (W * (1 - (2 : ℂ) • ancProj a₀) * Wᴴ * ancProj a₀ * W * ancProj a₀)) := rfl
      _ = -((W * ancProj a₀ - (2 : ℂ) • (W * ancProj a₀)) -
            (2 : ℂ) • ((W * Wᴴ) * ancProj a₀ * W * ancProj a₀ -
              (2 : ℂ) • (W * (ancProj a₀ * Wᴴ * ancProj a₀ * W * ancProj a₀)))) := by
          simp [mul_sub, sub_mul, hP2, Matrix.mul_assoc]
      _ = W * ancProj a₀ + (2 : ℂ) • (ancProj a₀ * W * ancProj a₀) -
            (4 : ℂ) • (W * (ancProj a₀ * Wᴴ * ancProj a₀ * W * ancProj a₀)) := by
          rw [hW1, Matrix.one_mul]
          ext p q
          simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul]
          ring
  rw [hA_expand, hblock, hPW2P]
  have hrhs :
      W * (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ (1 - (((4 / s ^ 2 : ℝ) : ℂ)) • (Utildeᴴ * Utilde))) =
        W * ancProj a₀ -
          (((4 / s ^ 2 : ℝ) : ℂ)) •
            (W * (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ (Utildeᴴ * Utilde))) := by
    have hksub :
        Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ (1 - (((4 / s ^ 2 : ℝ) : ℂ)) • (Utildeᴴ * Utilde)) =
          ancProj a₀ -
            (((4 / s ^ 2 : ℝ) : ℂ)) • (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ (Utildeᴴ * Utilde)) := by
      ext ⟨a₁, y⟩ ⟨a₂, z⟩
      simp only [ancProj_eq_kronecker, Matrix.kroneckerMap_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hksub, mul_sub, mul_smul_comm]
  rw [hrhs, mul_smul_comm, smul_smul, smul_smul]
  have hc1 : (2 : ℂ) * ((s⁻¹ : ℝ) : ℂ) = ((2 / s : ℝ) : ℂ) := by push_cast; ring
  have hc2 : (4 : ℂ) * ((s⁻¹ ^ 2 : ℝ) : ℂ) = ((4 / s ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hc1, hc2]
  abel

/-- Tensor product of an ancilla basis state `|a₀⟩` and a system state `|ψ⟩`. -/
noncomputable def ancTensorState {Anc Sys : Type*} [DecidableEq Anc] (a₀ : Anc)
    (ψ : EuclideanSpace ℂ Sys) : EuclideanSpace ℂ (Anc × Sys) :=
  WithLp.toLp 2 fun p : Anc × Sys ↦ if p.1 = a₀ then ψ.ofLp p.2 else 0

/-- Norm of `|a₀⟩ ⊗ |ψ⟩` equals `‖ψ‖`. -/
theorem norm_ancTensorState {Anc Sys : Type*} [Fintype Anc] [Fintype Sys] [DecidableEq Anc]
    (a₀ : Anc) (ψ : EuclideanSpace ℂ Sys) :
    ‖ancTensorState a₀ ψ‖ = ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Finset.sum_eq_single a₀]
  · simp [ancTensorState]
  · intro a _ ha; simp [ancTensorState, ha]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Exact action of `(|a₀⟩⟨a₀| ⊗ M)` on `|a₀⟩ ⊗ |ψ⟩` equals `|a₀⟩ ⊗ (M |ψ⟩)`. -/
theorem single_kronecker_mulVec_ancTensorState {Anc Sys : Type*} [Fintype Anc] [Fintype Sys]
    [DecidableEq Anc] [DecidableEq Sys] (a₀ : Anc) (M : Matrix Sys Sys ℂ)
    (ψ : EuclideanSpace ℂ Sys) :
    Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ M)
        (ancTensorState a₀ ψ) =
      ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) M ψ) := by
  ext ⟨a, y⟩
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single a₀]
  · simp only [ancTensorState, WithLp.ofLp_toLp, Matrix.kroneckerMap_apply, Matrix.single,
      Matrix.of_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, ↓reduceIte]
    by_cases ha : a = a₀
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  · intro b _ hb; simp [ancTensorState, hb]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Exact OAA state-vector theorem (Section 3.3.3, Eq. (23)):
when `s = 2` and `Ũ` is unitary, `A (|a₀⟩ ⊗ |ψ⟩) = |a₀⟩ ⊗ (Ũ |ψ⟩)`. -/
theorem oaaOp_exact {Anc Sys : Type*} [Fintype Anc] [Fintype Sys]
    [DecidableEq Anc] [DecidableEq Sys] {W : Matrix (Anc × Sys) (Anc × Sys) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Anc × Sys) ℂ) (a₀ : Anc)
    {Utilde : Matrix Sys Sys ℂ} (hU : Utilde ∈ Matrix.unitaryGroup Sys ℂ)
    (hblock : ancProj a₀ * W * ancProj a₀ =
      (((2⁻¹ : ℝ) : ℂ)) • (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ Utilde))
    (ψ : EuclideanSpace ℂ Sys) :
    Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (oaaOp W a₀) (ancTensorState a₀ ψ) =
      ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) Utilde ψ) := by
  have hPψ : Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (ancProj a₀) (ancTensorState a₀ ψ) =
      ancTensorState a₀ ψ := by
    simpa [ancProj_eq_kronecker] using
      single_kronecker_mulVec_ancTensorState a₀ (1 : Matrix Sys Sys ℂ) ψ
  have hA := oaaOp_mul_ancProj hW a₀ hblock
  have hU1 : Utildeᴴ * Utilde = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hcoef1 : ((4 / (2 : ℝ) ^ 2 : ℝ) : ℂ) = 1 := by norm_num
  have hcoef2 : ((2 / (2 : ℝ) : ℝ) : ℂ) = 1 := by norm_num
  have hk0 : Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ (0 : Matrix Sys Sys ℂ) = 0 := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply]
  rw [hU1, hcoef1, one_smul, sub_self, hk0, Matrix.mul_zero, zero_add, hcoef2, one_smul] at hA
  calc
    Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (oaaOp W a₀) (ancTensorState a₀ ψ)
      = Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (oaaOp W a₀ * ancProj a₀)
          (ancTensorState a₀ ψ) := by
        rw [map_mul]
        change _ = Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (oaaOp W a₀)
          (Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (ancProj a₀) (ancTensorState a₀ ψ))
        rw [hPψ]
    _ = ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) Utilde ψ) := by
        rw [hA]; exact single_kronecker_mulVec_ancTensorState a₀ Utilde ψ

/-- Counterexample for `main.tex` line 297 (`W` vs `A`):
for `s = 2` and `Ũ = I` with a Hadamard-based unitary `W` on `Bool × Fin 1`, `W |0⟩|ψ⟩` has
ancilla-`0` overlap `1 / 2 ≠ 1` (`‖P₀ W |0⟩|ψ⟩ - |0⟩|ψ⟩‖ = 1/2`), whereas `A |0⟩|ψ⟩ = |0⟩|ψ⟩`. -/
theorem oaa_W_vs_A_counterexample :
    let U2 : Matrix Bool Bool ℂ := fun a b ↦ match a, b with
      | false, false => (1 / 2 : ℂ)
      | false, true => ((Real.sqrt 3 / 2 : ℝ) : ℂ)
      | true, false => ((Real.sqrt 3 / 2 : ℝ) : ℂ)
      | true, true => -(1 / 2 : ℂ)
    let W : Matrix (Bool × Fin 1) (Bool × Fin 1) ℂ := U2 ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let ψ : EuclideanSpace ℂ (Fin 1) := Cslib.Quantum.ket 0
    W ∈ Matrix.unitaryGroup (Bool × Fin 1) ℂ ∧
      Matrix.toEuclideanCLM (n := Bool × Fin 1) (𝕜 := ℂ) (oaaOp W false)
        (ancTensorState false ψ) = ancTensorState false ψ ∧
      Matrix.toEuclideanCLM (n := Bool × Fin 1) (𝕜 := ℂ) W
        (ancTensorState false ψ) ≠ ancTensorState false ψ := by
  intro U2 W ψ
  have hU2_unit : U2 ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
    simp_rw [Matrix.star_apply]
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    cases a <;> cases b <;> simp [U2]
    · linear_combination (1 / 4 : ℂ) * hsq3
    · ring
    · ring
    · linear_combination (1 / 4 : ℂ) * hsq3
  have hW_unit : W ∈ Matrix.unitaryGroup (Bool × Fin 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hU2_unit ⊢
    rw [Matrix.star_eq_conjTranspose, kronecker_conjTranspose,
      ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, hU2_unit,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one]
  have hblock : ancProj false * W * ancProj false =
      (((2⁻¹ : ℝ) : ℂ)) •
        (Matrix.single false false (1 : ℂ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
    simp only [ancProj_eq_kronecker, W, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_unique, Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i₁; fin_cases i₂; cases a₁ <;> cases a₂ <;> simp [U2]
  have hA := oaaOp_exact hW_unit false (Matrix.unitaryGroup (Fin 1) ℂ).one_mem hblock ψ
  have hW_ne : Matrix.toEuclideanCLM (n := Bool × Fin 1) (𝕜 := ℂ) W
      (ancTensorState false ψ) ≠ ancTensorState false ψ := by
    intro heq
    have h0 := congrFun (congrArg WithLp.ofLp heq) (false, 0)
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.sum_unique] at h0
    simp [W, ancTensorState, ψ, Cslib.Quantum.ket_apply] at h0
    simp [U2] at h0
  exact ⟨hW_unit, by simpa using hA, hW_ne⟩

/-- Robust OAA state-vector error bound (Section 3.3.3, line 312–315):
if `W` is unitary, `U` is unitary, `P₀ W P₀ = (1/s)(|a₀⟩⟨a₀| ⊗ Ũ)`, `|s - 2| ≤ δ`,
`‖Ũ - U‖ ≤ δ`, and `0 ≤ δ ≤ 1/2`, then
`‖A (|a₀⟩ ⊗ |ψ⟩) - |a₀⟩ ⊗ (U |ψ⟩)‖ ≤ 10 · δ · ‖ψ‖`. -/
theorem robust_oaa_state_bound {Anc Sys : Type*} [Fintype Anc] [Fintype Sys]
    [DecidableEq Anc] [DecidableEq Sys] {W : Matrix (Anc × Sys) (Anc × Sys) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Anc × Sys) ℂ) (a₀ : Anc)
    {U Utilde : Matrix Sys Sys ℂ} (hU : U ∈ Matrix.unitaryGroup Sys ℂ)
    {s δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hs : |s - 2| ≤ δ) (hUerr : ‖Utilde - U‖ ≤ δ)
    (hblock : ancProj a₀ * W * ancProj a₀ =
      (((s⁻¹ : ℝ) : ℂ)) • (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ Utilde))
    (ψ : EuclideanSpace ℂ Sys) :
    ‖Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (oaaOp W a₀) (ancTensorState a₀ ψ) -
        ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) U ψ)‖ ≤
      10 * δ * ‖ψ‖ := by
  have hs_ge : 3 / 2 ≤ s := by linarith [(abs_le.mp hs).1]
  have hs_le : s ≤ 5 / 2 := by linarith [(abs_le.mp hs).2]
  have hs_pos : 0 < s := by linarith
  have hPψ : Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (ancProj a₀) (ancTensorState a₀ ψ) =
      ancTensorState a₀ ψ := by
    simpa [ancProj_eq_kronecker] using
      single_kronecker_mulVec_ancTensorState a₀ (1 : Matrix Sys Sys ℂ) ψ
  have hA := oaaOp_mul_ancProj hW a₀ hblock
  set E₁ : Matrix Sys Sys ℂ := 1 - (((4 / s ^ 2 : ℝ) : ℂ)) • (Utildeᴴ * Utilde)
  set E₂ : Matrix Sys Sys ℂ := (((2 / s : ℝ) : ℂ)) • Utilde - U
  have hdecomp :
      Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (oaaOp W a₀) (ancTensorState a₀ ψ) -
          ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) U ψ) =
        Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) W
          (ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) E₁ ψ)) +
        ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) E₂ ψ) := by
    have h1 : Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (oaaOp W a₀) (ancTensorState a₀ ψ) =
        Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (oaaOp W a₀ * ancProj a₀)
          (ancTensorState a₀ ψ) := by
      rw [map_mul]
      change _ = Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (oaaOp W a₀)
        (Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (ancProj a₀) (ancTensorState a₀ ψ))
      rw [hPψ]
    rw [h1, hA, map_add, map_mul, map_smul, add_apply, smul_apply]
    change Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) W
        (Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ)
          (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ E₁) (ancTensorState a₀ ψ)) +
      (((2 / s : ℝ) : ℂ)) • Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ)
        (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ Utilde) (ancTensorState a₀ ψ) - _ = _
    rw [single_kronecker_mulVec_ancTensorState, single_kronecker_mulVec_ancTensorState]
    have hsub : (((2 / s : ℝ) : ℂ)) •
        ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) Utilde ψ) -
        ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) U ψ) =
        ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) E₂ ψ) := by
      ext ⟨a, y⟩
      simp only [E₂, ancTensorState, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_toLp,
        map_sub, map_smul, sub_apply, smul_apply]
      by_cases ha : a = a₀ <;> simp [ha]
    rw [add_sub_assoc, hsub]
  -- Bound `‖E₁‖` and `‖E₂‖`.
  have hU_le : ‖U‖ ≤ 1 := l2_opNorm_unitary_le_one hU
  have hUt_le : ‖Utilde‖ ≤ 1 + δ := by
    calc
      ‖Utilde‖ = ‖(Utilde - U) + U‖ := by abel_nf
      _ ≤ ‖Utilde - U‖ + ‖U‖ := norm_add_le _ _
      _ ≤ δ + 1 := add_le_add hUerr hU_le
      _ = 1 + δ := add_comm _ _
  have hU1 : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hUt_sq : ‖Utildeᴴ * Utilde - 1‖ ≤ (2 + δ) * δ := by
    have hsplit : Utildeᴴ * Utilde - 1 = (Utilde - U)ᴴ * Utilde + Uᴴ * (Utilde - U) := by
      rw [Matrix.conjTranspose_sub, sub_mul, mul_sub, hU1]; abel
    rw [hsplit]
    calc
      ‖(Utilde - U)ᴴ * Utilde + Uᴴ * (Utilde - U)‖
        ≤ ‖(Utilde - U)ᴴ * Utilde‖ + ‖Uᴴ * (Utilde - U)‖ := norm_add_le _ _
      _ ≤ ‖(Utilde - U)ᴴ‖ * ‖Utilde‖ + ‖Uᴴ‖ * ‖Utilde - U‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ = ‖Utilde - U‖ * ‖Utilde‖ + ‖U‖ * ‖Utilde - U‖ := by
          rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]
      _ ≤ δ * (1 + δ) + 1 * δ := add_le_add
          (mul_le_mul hUerr hUt_le (norm_nonneg _) hδ0)
          (mul_le_mul hU_le hUerr (norm_nonneg _) zero_le_one)
      _ = (2 + δ) * δ := by ring
  have hE1_le : ‖E₁‖ ≤ (4 / s ^ 2) * (2 + δ) * δ + |1 - 4 / s ^ 2| := by
    have hsplit : E₁ = (((1 - 4 / s ^ 2 : ℝ) : ℂ)) • (1 : Matrix Sys Sys ℂ) -
        (((4 / s ^ 2 : ℝ) : ℂ)) • (Utildeᴴ * Utilde - 1) := by
      dsimp only [E₁]
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      push_cast; ring
    rw [hsplit]
    calc
      ‖(((1 - 4 / s ^ 2 : ℝ) : ℂ)) • (1 : Matrix Sys Sys ℂ) -
          (((4 / s ^ 2 : ℝ) : ℂ)) • (Utildeᴴ * Utilde - 1)‖
        ≤ ‖(((1 - 4 / s ^ 2 : ℝ) : ℂ)) • (1 : Matrix Sys Sys ℂ)‖ +
            ‖(((4 / s ^ 2 : ℝ) : ℂ)) • (Utildeᴴ * Utilde - 1)‖ := norm_sub_le _ _
      _ ≤ |1 - 4 / s ^ 2| * 1 + (4 / s ^ 2) * ((2 + δ) * δ) := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (show 0 ≤ 4 / s ^ 2 by positivity)]
          exact add_le_add
            (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hUt_sq (by positivity))
      _ = (4 / s ^ 2) * (2 + δ) * δ + |1 - 4 / s ^ 2| := by ring
  have hE2_le : ‖E₂‖ ≤ (2 / s) * δ + |2 / s - 1| := by
    have hsplit : E₂ = (((2 / s : ℝ) : ℂ)) • (Utilde - U) + (((2 / s - 1 : ℝ) : ℂ)) • U := by
      dsimp only [E₂]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hsplit]
    calc
      ‖(((2 / s : ℝ) : ℂ)) • (Utilde - U) + (((2 / s - 1 : ℝ) : ℂ)) • U‖
        ≤ ‖(((2 / s : ℝ) : ℂ)) • (Utilde - U)‖ + ‖(((2 / s - 1 : ℝ) : ℂ)) • U‖ := norm_add_le _ _
      _ ≤ (2 / s) * δ + |2 / s - 1| * 1 := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact add_le_add (mul_le_mul_of_nonneg_left hUerr (by positivity))
            (mul_le_mul_of_nonneg_left hU_le (abs_nonneg _))
      _ = (2 / s) * δ + |2 / s - 1| := by ring
  have h1_4s2 : |1 - 4 / s ^ 2| ≤ 2 * δ := by
    have heq : 1 - 4 / s ^ 2 = (s - 2) * (s + 2) / s ^ 2 := by field_simp [ne_of_gt hs_pos]; ring
    rw [heq, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hs_pos),
      abs_of_pos (by linarith : 0 < s + 2)]
    have hfrac : (s + 2) / s ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hs_pos)]
      nlinarith
    calc
      |s - 2| * (s + 2) / s ^ 2 = |s - 2| * ((s + 2) / s ^ 2) := by ring
      _ ≤ δ * 2 := mul_le_mul hs hfrac (by positivity) hδ0
      _ = 2 * δ := mul_comm _ _
  have h2_s1 : |2 / s - 1| ≤ (2 / 3) * δ := by
    have heq : 2 / s - 1 = -(s - 2) / s := by field_simp [ne_of_gt hs_pos]; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hs_pos]
    have hinv : 1 / s ≤ 2 / 3 := by rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
    calc
      |s - 2| / s = |s - 2| * (1 / s) := by ring
      _ ≤ δ * (2 / 3) := mul_le_mul hs hinv (by positivity) hδ0
      _ = (2 / 3) * δ := mul_comm _ _
  have h4_s2 : 4 / s ^ 2 ≤ 16 / 9 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) (by norm_num)]; nlinarith
  have h2_s : 2 / s ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
  have hsum_E : ‖E₁‖ + ‖E₂‖ ≤ 10 * δ := by
    have hterm1 : (4 / s ^ 2) * (2 + δ) * δ ≤ (16 / 9) * (5 / 2) * δ := by
      have h1 : (4 / s ^ 2) * (2 + δ) ≤ (16 / 9) * (5 / 2) :=
        mul_le_mul h4_s2 (by linarith) (by linarith) (by norm_num)
      exact mul_le_mul_of_nonneg_right h1 hδ0
    nlinarith
  rw [hdecomp]
  calc
    ‖Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) W
          (ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) E₁ ψ)) +
        ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) E₂ ψ)‖
      ≤ ‖Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) W
            (ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) E₁ ψ))‖ +
          ‖ancTensorState a₀ (Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) E₂ ψ)‖ := norm_add_le _ _
    _ = ‖Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) E₁ ψ‖ +
          ‖Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) E₂ ψ‖ := by
        rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM W).mp hW, norm_ancTensorState,
          norm_ancTensorState]
    _ ≤ ‖E₁‖ * ‖ψ‖ + ‖E₂‖ * ‖ψ‖ := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM E₁, ← Matrix.l2_opNorm_toEuclideanCLM E₂]
        exact add_le_add (ContinuousLinearMap.le_opNorm _ ψ) (ContinuousLinearMap.le_opNorm _ ψ)
    _ = (‖E₁‖ + ‖E₂‖) * ‖ψ‖ := by ring
    _ ≤ (10 * δ) * ‖ψ‖ := mul_le_mul_of_nonneg_right hsum_E (norm_nonneg ψ)

/-- Trace-norm continuity of `partialTraceLeft` on pure states:
for any two vectors `φ χ : EuclideanSpace ℂ (Anc × Sys)` with `‖φ‖ ≤ 1` and `‖χ‖ ≤ 1`,
`(partialTraceLeft (pureState φ) - partialTraceLeft (pureState χ)).traceNorm ≤ 2 * ‖φ - χ‖`. -/
theorem traceNorm_partialTraceLeft_pureState_sub_le {Anc Sys : Type*} [Fintype Anc] [Fintype Sys]
    [DecidableEq Sys] (φ χ : EuclideanSpace ℂ (Anc × Sys))
    (hφ : ‖φ‖ ≤ 1) (hχ : ‖χ‖ ≤ 1) :
    (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState φ) -
      Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState χ)).traceNorm ≤
      2 * ‖φ - χ‖ := by
  classical
  set D : Matrix Sys Sys ℂ :=
    Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState φ) -
      Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState χ)
  obtain ⟨V, hV, hVmax, _⟩ := Matrix.traceNorm_eq_max_re_trace D
  rw [← hVmax]
  let IV : Matrix (Anc × Sys) (Anc × Sys) ℂ := (1 : Matrix Anc Anc ℂ) ⊗ₖ Vᴴ
  have hIV_unit : IV ∈ Matrix.unitaryGroup (Anc × Sys) ℂ := by
    have hV1 : Vᴴ * V = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp hV
      rwa [Matrix.star_eq_conjTranspose] at this
    rw [Matrix.mem_unitaryGroup_iff]
    dsimp only [IV]
    rw [Matrix.star_eq_conjTranspose, kronecker_conjTranspose,
      ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.conjTranspose_conjTranspose, hV1, Matrix.one_kronecker_one]
  -- Show `(Vᴴ * partialTraceLeft (pureState v)).trace = inner ℂ v (toEuclideanCLM IV v)`!
  have htr_pure : ∀ v : EuclideanSpace ℂ (Anc × Sys),
      (Vᴴ * Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState v)).trace =
        @inner ℂ _ _ v (Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) IV v) := by
    intro v
    rw [Matrix.trace, PiLp.inner_apply]
    simp_rw [Matrix.diag_apply]
    simp only [Matrix.mul_apply, Cslib.Quantum.partialTraceLeft_apply,
      Cslib.Quantum.pureState_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    have hlhs :
        ∑ y : Sys, ∑ z : Sys, Vᴴ y z * ∑ a : Anc, v.ofLp (a, z) * star (v.ofLp (a, y)) =
          ∑ a : Anc, ∑ y : Sys, ∑ z : Sys, Vᴴ y z * (v.ofLp (a, z) * star (v.ofLp (a, y))) := by
      simp_rw [Finset.mul_sum]
      calc
        ∑ y : Sys, ∑ z : Sys, ∑ a : Anc, Vᴴ y z * (v.ofLp (a, z) * star (v.ofLp (a, y)))
          = ∑ y : Sys, ∑ a : Anc, ∑ z : Sys, Vᴴ y z * (v.ofLp (a, z) * star (v.ofLp (a, y))) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : Anc, ∑ y : Sys, ∑ z : Sys, Vᴴ y z * (v.ofLp (a, z) * star (v.ofLp (a, y))) :=
              Finset.sum_comm
    rw [hlhs]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hinner_a :
        ∑ z : Sys, Vᴴ y z * (v.ofLp (a, z) * star (v.ofLp (a, y))) =
          (∑ b : Anc, ∑ z : Sys, IV (a, y) (b, z) * v.ofLp (b, z)) * star (v.ofLp (a, y)) := by
      rw [Finset.sum_eq_single a]
      · simp only [IV, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ ↦ by ring
      · intro b _ hb
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        simp [IV, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb)]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hinner_a]
    simp [mul_comm]
  have htr_diff : (Vᴴ * D).trace =
      @inner ℂ _ _ (φ - χ) (Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) IV φ) +
      @inner ℂ _ _ χ (Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) IV (φ - χ)) := by
    dsimp only [D]
    rw [mul_sub, Matrix.trace_sub, htr_pure φ, htr_pure χ, map_sub, inner_sub_left, inner_sub_right]
    ring
  calc
    (Vᴴ * D).trace.re ≤ ‖(Vᴴ * D).trace‖ := Complex.re_le_norm _
    _ ≤ ‖@inner ℂ _ _ (φ - χ) (Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) IV φ)‖ +
          ‖@inner ℂ _ _ χ (Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) IV (φ - χ))‖ := by
        rw [htr_diff]; exact norm_add_le _ _
    _ ≤ ‖φ - χ‖ * ‖Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) IV φ‖ +
          ‖χ‖ * ‖Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) IV (φ - χ)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = ‖φ - χ‖ * ‖φ‖ + ‖χ‖ * ‖φ - χ‖ := by
        rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM IV).mp hIV_unit φ,
          (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM IV).mp hIV_unit (φ - χ)]
    _ ≤ ‖φ - χ‖ * 1 + 1 * ‖φ - χ‖ := add_le_add
        (mul_le_mul_of_nonneg_left hφ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hχ (norm_nonneg _))
    _ = 2 * ‖φ - χ‖ := by ring

/-- Robust OAA density-matrix bound in `Matrix.traceNorm` (Section 3.3.3, line 314), both for the
projected state `P₀ A |a₀⟩|ψ⟩` and the full post-OAA state `A |a₀⟩|ψ⟩`. -/
theorem robust_oaa_partialTrace_traceNorm {Anc Sys : Type*} [Fintype Anc] [Fintype Sys]
    [DecidableEq Anc] [DecidableEq Sys] {W : Matrix (Anc × Sys) (Anc × Sys) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Anc × Sys) ℂ) (a₀ : Anc)
    {U Utilde : Matrix Sys Sys ℂ} (hU : U ∈ Matrix.unitaryGroup Sys ℂ)
    {s δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hs : |s - 2| ≤ δ) (hUerr : ‖Utilde - U‖ ≤ δ)
    (hblock : ancProj a₀ * W * ancProj a₀ =
      (((s⁻¹ : ℝ) : ℂ)) • (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ Utilde))
    {ψ : EuclideanSpace ℂ Sys} (hψ : ‖ψ‖ = 1) :
    let φA := Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (oaaOp W a₀) (ancTensorState a₀ ψ)
    let φP := Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (ancProj a₀) φA
    let Uψ := Matrix.toEuclideanCLM (n := Sys) (𝕜 := ℂ) U ψ
    (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState φA) -
        Cslib.Quantum.pureState Uψ).traceNorm ≤ 20 * δ ∧
      (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState φP) -
        Cslib.Quantum.pureState Uψ).traceNorm ≤ 20 * δ := by
  intro φA φP Uψ
  have hχ_pt : Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState (ancTensorState a₀ Uψ)) =
      Cslib.Quantum.pureState Uψ := by
    ext y z
    rw [Cslib.Quantum.partialTraceLeft_apply, Finset.sum_eq_single a₀]
    · simp [Cslib.Quantum.pureState_apply, ancTensorState]
    · intro a _ ha; simp [Cslib.Quantum.pureState_apply, ancTensorState, ha]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hnorm_Uψ : ‖ancTensorState a₀ Uψ‖ = 1 := by
    rw [norm_ancTensorState,
      (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU ψ, hψ]
  have hnorm_φA : ‖φA‖ = 1 := by
    dsimp only [φA]
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (oaaOp W a₀)).mp
        (oaaOp_mem_unitaryGroup hW a₀),
      norm_ancTensorState, hψ]
  have hnorm_P_le : ∀ v : EuclideanSpace ℂ (Anc × Sys),
      ‖Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (ancProj a₀) v‖ ≤ ‖v‖ := fun v ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have hP_eval : ∀ a y,
        (Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (ancProj a₀) v).ofLp (a, y) =
          if a = a₀ then v.ofLp (a₀, y) else 0 := fun a y ↦ by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single y]
        · by_cases ha : a = a₀
          · subst ha
            simp [ancProj_eq_kronecker, Matrix.kroneckerMap_apply, Matrix.single]
          · simp [ancProj_eq_kronecker, Matrix.kroneckerMap_apply, Matrix.single, ha, Ne.symm ha]
        · intro z _ hz
          simp [ancProj_eq_kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hz)]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · intro b _ hb
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        simp [ancProj_eq_kronecker, Matrix.kroneckerMap_apply, Matrix.single, Ne.symm hb]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    rw [hP_eval]
    by_cases ha : a = a₀
    · subst ha; simp
    · simp [ha]
  have hnorm_φP : ‖φP‖ ≤ 1 := (hnorm_P_le φA).trans hnorm_φA.le
  have hst := robust_oaa_state_bound hW a₀ hU hδ0 hδhalf hs hUerr hblock ψ
  rw [hψ, mul_one] at hst
  have hP_diff : ‖φP - ancTensorState a₀ Uψ‖ ≤ 10 * δ := by
    have hfix : Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (ancProj a₀)
        (ancTensorState a₀ Uψ) = ancTensorState a₀ Uψ := by
      simpa [ancProj_eq_kronecker] using
        single_kronecker_mulVec_ancTensorState a₀ (1 : Matrix Sys Sys ℂ) Uψ
    calc
      ‖φP - ancTensorState a₀ Uψ‖
        = ‖Matrix.toEuclideanCLM (n := Anc × Sys) (𝕜 := ℂ) (ancProj a₀)
            (φA - ancTensorState a₀ Uψ)‖ := by rw [map_sub, hfix]
      _ ≤ ‖φA - ancTensorState a₀ Uψ‖ := hnorm_P_le _
      _ ≤ 10 * δ := hst
  rw [← hχ_pt]
  exact ⟨(traceNorm_partialTraceLeft_pureState_sub_le φA _ hnorm_φA.le hnorm_Uψ.le).trans
      (by linarith),
    (traceNorm_partialTraceLeft_pureState_sub_le φP _ hnorm_φP hnorm_Uψ.le).trans
      (by linarith)⟩

/-! ### Rescaling repair for `r = ⌈T / ln 2⌉` and end-to-end `r`-step simulation theorem -/

/-- Counterexample showing that without rescaling `Γ_i` when `T / ln 2 ∉ ℕ`,
`s = ∑_{q=0}^Q (T/r)^q/q!` remains bounded away from `2` for every truncation order `Q`
(Section 3.1 / 3.3.3, lines 146, 211–213, 312–317): for `T = 1` and `r = ⌈1 / ln 2⌉ = 2`,
`2 - s ≥ 2 - e^{1/2} > 1/3` for all `Q : ℕ`. -/
theorem unrescaled_ceil_s_gap_counterexample :
    let Γ : Fin 1 → ℝ := fun _ ↦ 1
    let t : ℝ := 1
    let r : ℕ := 2
    let Δt : ℝ := t / (r : ℝ)
    (Nat.ceil (t * gammaSum Γ / Real.log 2) = r) ∧
      ∀ Q : ℕ, (1 / 3 : ℝ) < 2 - lcuNormFactor Γ Q Δt := by
  have hlog2_lo : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hceil : Nat.ceil (1 * gammaSum (fun _ : Fin 1 ↦ (1 : ℝ)) / Real.log 2) = 2 := by
    have hgs : gammaSum (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by simp [gammaSum_eq_sum]
    rw [hgs, mul_one, Nat.ceil_eq_iff (by norm_num)]
    constructor
    · rw [lt_div_iff₀ (by linarith)]; norm_num; linarith
    · rw [div_le_iff₀ (by linarith)]; norm_num; linarith
  refine ⟨hceil, fun Q ↦ ?_⟩
  have hle : lcuNormFactor (fun _ : Fin 1 ↦ (1 : ℝ)) Q (1 / 2) ≤ Real.exp (1 / 2) := by
    have hgs : gammaSum (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by simp [gammaSum_eq_sum]
    simpa [lcuNormFactor_eq_sum, hgs] using
      Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Q + 1)
  have hexp_half : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt : (Real.exp (1 / 2 : ℝ)) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
      rw [hsq]; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  linarith

/-- Rescaled max-norm upper bounds `Γ'_i = (r · ln 2 / T) · Γ_i` ensuring `Γ' Δt = ln 2`
while preserving `Γ'_i ≥ Γ_i ≥ ‖D_i‖_max` whenever `r ≥ T / ln 2` (repair for lines 146, 211–213,
312–317). -/
noncomputable def rescaledGamma {M : ℕ} (Γ : Fin M → ℝ) (t : ℝ) (r : ℕ) : Fin M → ℝ :=
  fun i ↦ ((r : ℝ) * Real.log 2 / (t * gammaSum Γ)) * Γ i

/-- Rescaled bounds dominate the original bounds `Γ_i` when `r ≥ t · Γ / ln 2`. -/
theorem le_rescaledGamma {M : ℕ} {Γ : Fin M → ℝ} (hΓ : ∀ i, 0 ≤ Γ i) {t : ℝ}
    (hT : 0 < t * gammaSum Γ) {r : ℕ} (hr : t * gammaSum Γ / Real.log 2 ≤ (r : ℝ)) (i : Fin M) :
    Γ i ≤ rescaledGamma Γ t r i := by
  unfold rescaledGamma
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : 1 ≤ (r : ℝ) * Real.log 2 / (t * gammaSum Γ) := by
    rw [one_le_div hT]
    exact (div_le_iff₀ hlog2).mp hr
  exact le_mul_of_one_le_left (hΓ i) hratio

/-- Rescaled total bound achieves the exact OAA condition `Γ' · (t / r) = ln 2`. -/
theorem gammaSum_rescaledGamma_mul_dt {M : ℕ} (Γ : Fin M → ℝ) {t : ℝ}
    (hT : 0 < t * gammaSum Γ) {r : ℕ} (hr : r ≠ 0) :
    gammaSum (rescaledGamma Γ t r) * (t / (r : ℝ)) = Real.log 2 := by
  rw [gammaSum_eq_sum]
  unfold rescaledGamma
  rw [← Finset.mul_sum, ← gammaSum_eq_sum]
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hTne : t * gammaSum Γ ≠ 0 := ne_of_gt hT
  have ht_ne : t ≠ 0 := left_ne_zero_of_mul hTne
  have hg_ne : gammaSum Γ ≠ 0 := right_ne_zero_of_mul hTne
  field_simp [hrR, ht_ne, hg_ne]

/-- Exact error `|lcuNormFactor Γ' Q Δt - 2|` equals the `ln 2` exponential tail when
`Γ' Δt = ln 2`. -/
theorem abs_lcuNormFactor_sub_two_eq_tail {M : ℕ} (Γ : Fin M → ℝ) (Q : ℕ) {Δt : ℝ}
    (hdt : gammaSum Γ * Δt = Real.log 2) :
    |lcuNormFactor Γ Q Δt - 2| =
      ∑' k : ℕ, (Real.log 2) ^ (k + (Q + 1)) / ((k + (Q + 1)).factorial : ℝ) := by
  have hexp2 : (2 : ℝ) = ∑' q : ℕ, (Real.log 2) ^ q / (q.factorial : ℝ) := by
    have h := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (Real.log 2)
    rw [← Real.exp_eq_exp_ℝ, Real.exp_log (by norm_num)] at h
    exact h
  have hs := Real.summable_pow_div_factorial (Real.log 2)
  have hsplit := hs.sum_add_tsum_nat_add (Q + 1)
  have hlcu : lcuNormFactor Γ Q Δt =
      ∑ q ∈ Finset.range (Q + 1), (Real.log 2) ^ q / (q.factorial : ℝ) := by
    rw [lcuNormFactor_eq_sum]; simp_rw [hdt]
  have hdiff : lcuNormFactor Γ Q Δt - 2 =
      -(∑' k : ℕ, (Real.log 2) ^ (k + (Q + 1)) / ((k + (Q + 1)).factorial : ℝ)) := by
    linarith
  rw [hdiff, abs_neg, abs_of_nonneg]
  exact tsum_nonneg fun k ↦
    div_nonneg (pow_nonneg (Real.log_nonneg (by norm_num)) _) (by positivity)

/-- Single-step end-to-end OAA simulation theorem (Section 3.3.3, Fig. 3):
applying `A · (1 ⊗ e^{-i Δt D₀})` to `|0⟩ ⊗ |ψ⟩` with rescaled bounds `Γ' = rescaledGamma Γ t r`
approximates `|0⟩ ⊗ (e^{-i Δt H} |ψ⟩)` within `10 · δ · ‖ψ‖` whenever the `ln 2` truncation tail
at order `Q` is `≤ δ ≤ 1/2`. -/
theorem single_step_oaa_simulation_error {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (hH : H.hamiltonian.IsHermitian)
    {Γ : Fin M → ℝ} (hΓ : ∀ i, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ i)
    {t : ℝ} (ht : 0 < t) (hT : 0 < t * gammaSum Γ)
    {r : ℕ} (hr_ne : r ≠ 0) (hr : t * gammaSum Γ / Real.log 2 ≤ (r : ℝ))
    {Q : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (htail : (∑' k : ℕ, (Real.log 2) ^ (k + (Q + 1)) / ((k + (Q + 1)).factorial : ℝ)) ≤ δ)
    (ψ : EuclideanSpace ℂ ι) :
    let Γ' := rescaledGamma Γ t r
    let Δt := t / (r : ℝ)
    let a₀ : AncIdx Q M := ((0 : Fin Q → Fin (M + 1)), false)
    let stepOp := oaaOp (H.lcuWalkW Γ' Q Δt) a₀ *
      ((1 : Matrix (AncIdx Q M) (AncIdx Q M) ℂ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.diagMatrix))
    ‖Matrix.toEuclideanCLM (n := AncIdx Q M × ι) (𝕜 := ℂ) stepOp (ancTensorState a₀ ψ) -
        ancTensorState a₀
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian)) ψ)‖ ≤
      10 * δ * ‖ψ‖ := by
  intro Γ' Δt a₀ stepOp
  have hΓ_nn : ∀ i, 0 ≤ Γ i := fun i ↦ (matrixMaxNorm_nonneg _).trans (hΓ i)
  have hΓ' : ∀ i, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ' i := fun i ↦
    (hΓ i).trans (le_rescaledGamma hΓ_nn hT hr i)
  have hΓ'_nn : ∀ i, 0 ≤ Γ' i := fun i ↦ (matrixMaxNorm_nonneg _).trans (hΓ' i)
  have hΔt_nn : 0 ≤ Δt := div_nonneg (le_of_lt ht) (Nat.cast_nonneg r)
  have hprod_log2 : gammaSum Γ' * Δt = Real.log 2 :=
    gammaSum_rescaledGamma_mul_dt Γ hT hr_ne
  have hW_unit := H.lcuWalkW_mem_unitaryGroup hΓ'_nn Q hΔt_nn
  have hUod_unit := H.offDiagEvol_mem_unitaryGroup hH Δt
  have hblock := H.lcuWalkW_block_encoding hΓ' Q hΔt_nn
  have hs_err : |lcuNormFactor Γ' Q Δt - 2| ≤ δ := by
    rw [abs_lcuNormFactor_sub_two_eq_tail Γ' Q hprod_log2]; exact htail
  have hU_err : ‖H.truncOffDiagEvol Q Δt - H.offDiagEvol Δt‖ ≤ δ := by
    rw [norm_sub_rev]
    have htr := H.l2_opNorm_offDiagEvol_sub_truncOffDiagEvol_le hΓ' hΔt_nn Q
    rw [hprod_log2] at htr
    exact htr.trans htail
  set Dψ : EuclideanSpace ℂ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.diagMatrix)) ψ
  have hD_unit := H.exp_diagMatrix_mem_unitaryGroup Δt
  have hDψ_norm : ‖Dψ‖ = ‖ψ‖ :=
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hD_unit ψ
  have hstep_apply :
      Matrix.toEuclideanCLM (n := AncIdx Q M × ι) (𝕜 := ℂ) stepOp (ancTensorState a₀ ψ) =
        Matrix.toEuclideanCLM (n := AncIdx Q M × ι) (𝕜 := ℂ) (oaaOp (H.lcuWalkW Γ' Q Δt) a₀)
          (ancTensorState a₀ Dψ) := by
    dsimp only [stepOp]
    rw [map_mul]
    change Matrix.toEuclideanCLM (n := AncIdx Q M × ι) (𝕜 := ℂ) (oaaOp (H.lcuWalkW Γ' Q Δt) a₀)
      (Matrix.toEuclideanCLM (n := AncIdx Q M × ι) (𝕜 := ℂ) _ (ancTensorState a₀ ψ)) = _
    congr 1
    ext ⟨a, y⟩
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Finset.sum_eq_single a₀]
    · simp only [ancTensorState, Dψ, WithLp.ofLp_toLp, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, ↓reduceIte]
      by_cases ha : a = a₀
      · subst ha; simp
      · simp [ha]
    · intro b _ hb; simp [ancTensorState, hb]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hdecouple :
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian)) ψ =
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.offDiagEvol Δt) Dψ := by
    rw [H.exp_eq_offDiagEvol_mul_exp_diag Δt, map_mul]
    rfl
  rw [hstep_apply, hdecouple]
  have hrob := robust_oaa_state_bound hW_unit a₀ hUod_unit hδ0 hδhalf hs_err hU_err hblock Dψ
  rwa [hDψ_norm] at hrob

/-- Telescoping spectral-norm error bound for `r` time-slices (Section 3.3, line 199 & 317):
if `U` is unitary and `V` is a contraction (`‖V‖ ≤ 1`), then `‖V ^ r - U ^ r‖ ≤ r · ‖V - U‖`. -/
theorem l2_opNorm_pow_sub_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V U : Matrix ι ι ℂ} (hV : ‖V‖ ≤ 1) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ∀ r : ℕ, ‖V ^ r - U ^ r‖ ≤ (r : ℝ) * ‖V - U‖ := by
  have hU1 : ‖U‖ ≤ 1 := l2_opNorm_unitary_le_one hU
  have hUpow : ∀ k : ℕ, ‖U ^ k‖ ≤ 1 := fun k ↦ by
    induction k with
    | zero => simpa using Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℂ)
    | succ k ih =>
      rw [pow_succ]
      exact (Matrix.l2_opNorm_mul _ _).trans (by
        calc ‖U ^ k‖ * ‖U‖ ≤ 1 * 1 := mul_le_mul ih hU1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : V ^ (r + 1) - U ^ (r + 1) = V * (V ^ r - U ^ r) + (V - U) * U ^ r := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul]; abel
    rw [hsplit]
    calc
      ‖V * (V ^ r - U ^ r) + (V - U) * U ^ r‖
        ≤ ‖V * (V ^ r - U ^ r)‖ + ‖(V - U) * U ^ r‖ := norm_add_le _ _
      _ ≤ ‖V‖ * ‖V ^ r - U ^ r‖ + ‖V - U‖ * ‖U ^ r‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ 1 * ((r : ℝ) * ‖V - U‖) + ‖V - U‖ * 1 := add_le_add
          (mul_le_mul hV ih (norm_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left (hUpow r) (norm_nonneg _))
      _ = ((r + 1 : ℕ) : ℝ) * ‖V - U‖ := by push_cast; ring

/-- Multi-step projected evolution operator `V_step` extracted from the single-step OAA circuit
`stepOp = A · (1 ⊗ e^{-i Δt D₀})`: `(V_step)_{y, z} = (stepOp)_{(a₀, y), (a₀, z)}`. -/
def projectedStepOp {Anc Sys : Type*} (stepOp : Matrix (Anc × Sys) (Anc × Sys) ℂ) (a₀ : Anc) :
    Matrix Sys Sys ℂ :=
  fun y z ↦ stepOp (a₀, y) (a₀, z)

/-- End-to-end `r`-step Hamiltonian simulation theorem (Section 3.3, lines 199 & 312–317):
iterating the projected single-step OAA operator `V_step` for `r` steps with rescaled bounds
`Γ' = rescaledGamma Γ t r` approximates the exact time-evolution operator `e^{-i t H}` in
spectral norm within `10 · r · δ` (hence `≤ ε` for `δ = ε / (10 r)`, achieved by
`Q = O(log(r / ε) / log log(r / ε))`). -/
theorem multi_step_simulation_error {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (hH : H.hamiltonian.IsHermitian)
    {Γ : Fin M → ℝ} (hΓ : ∀ i, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ i)
    {t : ℝ} (ht : 0 < t) (hT : 0 < t * gammaSum Γ)
    {r : ℕ} (hr_ne : r ≠ 0) (hr : t * gammaSum Γ / Real.log 2 ≤ (r : ℝ))
    {Q : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (htail : (∑' k : ℕ, (Real.log 2) ^ (k + (Q + 1)) / ((k + (Q + 1)).factorial : ℝ)) ≤ δ) :
    let Γ' := rescaledGamma Γ t r
    let Δt := t / (r : ℝ)
    let a₀ : AncIdx Q M := ((0 : Fin Q → Fin (M + 1)), false)
    let stepOp := oaaOp (H.lcuWalkW Γ' Q Δt) a₀ *
      ((1 : Matrix (AncIdx Q M) (AncIdx Q M) ℂ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.diagMatrix))
    ‖projectedStepOp stepOp a₀ ^ r - NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.hamiltonian)‖ ≤
      10 * (r : ℝ) * δ := by
  intro Γ' Δt a₀ stepOp
  have hΓ_nn : ∀ i, 0 ≤ Γ i := fun i ↦ (matrixMaxNorm_nonneg _).trans (hΓ i)
  have hΓ'_nn : ∀ i, 0 ≤ Γ' i := fun i ↦
    (hΓ_nn i).trans (le_rescaledGamma hΓ_nn hT hr i)
  have hΔt_nn : 0 ≤ Δt := div_nonneg (le_of_lt ht) (Nat.cast_nonneg r)
  have hstep_unit : stepOp ∈ Matrix.unitaryGroup (AncIdx Q M × ι) ℂ := by
    have hA := oaaOp_mem_unitaryGroup (H.lcuWalkW_mem_unitaryGroup hΓ'_nn Q hΔt_nn) a₀
    have hD := H.exp_diagMatrix_mem_unitaryGroup Δt
    have h1D : ((1 : Matrix (AncIdx Q M) (AncIdx Q M) ℂ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.diagMatrix)) ∈
        Matrix.unitaryGroup (AncIdx Q M × ι) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff] at hD ⊢
      rw [Matrix.star_eq_conjTranspose, kronecker_conjTranspose,
        ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.mul_one,
        ← Matrix.star_eq_conjTranspose, hD, Matrix.one_kronecker_one]
    exact (Matrix.unitaryGroup _ ℂ).mul_mem hA h1D
  -- `projectedStepOp stepOp a₀` is a contraction (`‖V_step‖ ≤ 1`).
  have hV_le : ‖projectedStepOp stepOp a₀‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
    rw [one_mul]
    have hcoord : ∀ y : ι,
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (projectedStepOp stepOp a₀) ψ).ofLp y =
          (Matrix.toEuclideanCLM (n := AncIdx Q M × ι) (𝕜 := ℂ) stepOp
            (ancTensorState a₀ ψ)).ofLp (a₀, y) := fun y ↦ by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, Matrix.mulVec,
        dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single a₀]
      · simp [projectedStepOp, ancTensorState]
      · intro a _ ha; simp [ancTensorState, ha]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (projectedStepOp stepOp a₀) ψ‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (n := AncIdx Q M × ι) (𝕜 := ℂ) stepOp
          (ancTensorState a₀ ψ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [hcoord]
      exact Finset.single_le_sum (f := fun a ↦ ∑ y,
        ‖(Matrix.toEuclideanCLM (n := AncIdx Q M × ι) (𝕜 := ℂ) stepOp
          (ancTensorState a₀ ψ)).ofLp (a, y)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a₀)
    have hunit_norm : ‖Matrix.toEuclideanCLM (n := AncIdx Q M × ι) (𝕜 := ℂ) stepOp
        (ancTensorState a₀ ψ)‖ = ‖ψ‖ := by
      rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM stepOp).mp hstep_unit,
        norm_ancTensorState]
    rw [hunit_norm] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  -- Single-step spectral norm error `‖V_step - e^{-i Δt H}‖ ≤ 10 δ`.
  have h1step : ‖projectedStepOp stepOp a₀ -
      NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian)‖ ≤ 10 * δ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
    have hcoord : ∀ y : ι,
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (projectedStepOp stepOp a₀ -
            NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian)) ψ).ofLp y =
          (Matrix.toEuclideanCLM (n := AncIdx Q M × ι) (𝕜 := ℂ) stepOp (ancTensorState a₀ ψ) -
            ancTensorState a₀ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
              (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian)) ψ)).ofLp (a₀, y) := by
      intro y
      simp only [map_sub, sub_apply, PiLp.sub_apply, ancTensorState, ↓reduceIte]
      congr 1
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, Matrix.mulVec,
        dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single a₀]
      · simp [projectedStepOp]
      · intro a _ ha; simp [ha]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hsq :
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (projectedStepOp stepOp a₀ -
            NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian)) ψ‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (n := AncIdx Q M × ι) (𝕜 := ℂ) stepOp (ancTensorState a₀ ψ) -
          ancTensorState a₀ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian)) ψ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [hcoord]
      exact Finset.single_le_sum (f := fun a ↦ ∑ y,
        ‖(Matrix.toEuclideanCLM (n := AncIdx Q M × ι) (𝕜 := ℂ) stepOp (ancTensorState a₀ ψ) -
          ancTensorState a₀ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian)) ψ)).ofLp (a, y)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a₀)
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact hle.trans (single_step_oaa_simulation_error H hH hΓ ht hT hr_ne hr hδ0 hδhalf htail ψ)
  rw [exp_time_slicing H.hamiltonian t hr_ne]
  have hU_dt := exp_neg_I_mul_hermitian_mem_unitaryGroup hH Δt
  calc
    ‖projectedStepOp stepOp a₀ ^ r -
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian) ^ r‖
      ≤ (r : ℝ) * ‖projectedStepOp stepOp a₀ -
          NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian)‖ :=
        l2_opNorm_pow_sub_pow_le hV_le hU_dt r
    _ ≤ (r : ℝ) * (10 * δ) := mul_le_mul_of_nonneg_left h1step (Nat.cast_nonneg r)
    _ = 10 * (r : ℝ) * δ := by ring

end Papers.arxiv_2006_02539
