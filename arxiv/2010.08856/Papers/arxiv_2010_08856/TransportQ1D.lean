/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swapnil Yadav, Kazi Alam, K. A. Muttalib,
   Dong Wang, "Nonmonotonic confining potential and eigenvalue density transition for
   generalized random matrix model", arXiv:2010.08856 (v1), https://arxiv.org/abs/2010.08856v1,
   DOI: https://doi.org/10.1103/PhysRevE.103.042137. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_08856.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Instances.Matrix

/-!
# Appendix C: MPK Transfer Matrix, Generalized DMPK Operator, and Q1D Haar Moments

Formalizes Appendix C of Yadav--Alam--Muttalib--Wang (`arXiv:2010.08856v1`,
`betaensembles_version3.tex` lines 750--793): MPK transfer matrix (`transferMatrix`, `fluxMetric`),
time-reversal and flux conservation, transmission matrix identities with Case-1 disproof of printed
line 761 (`printedTransmissionRHS_counterexample_ne_mul_conjTranspose`), generalized DMPK operator
(`generalizedDMPKOp`, ), and Haar-unitary Q1D moments
$K_{ab}^{\mathrm{Q1D}} = (1 + \delta_{ab}) / (N + 1)$ (`q1d_couplingK_eq`) and
$\gamma_{ab}^{\mathrm{Q1D}} = 1$ (`q1d_gammaCoupling_eq_one`).
-/

public section

noncomputable section

open Complex MeasureTheory Real Matrix
open scoped ComplexConjugate

namespace Papers.arxiv_2010_08856

/-! ### 1. MPK Transfer Matrix, Symmetries, and Transmission Matrix -/

/-- The $2N \times 2N$ MPK transfer matrix $M$ over `Fin N ⊕ Fin N`. -/
def transferMatrix {N : ℕ} (u v : Matrix.unitaryGroup (Fin N) ℂ) (lam : Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  let u₁ : Matrix (Fin N) (Fin N) ℂ := u; let v₁ : Matrix (Fin N) (Fin N) ℂ := v
  let d₁ := Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)
  let d₂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  Matrix.fromBlocks (u₁ * d₁ * v₁) (u₁ * d₂ * v₁.map (starRingEnd ℂ))
    (u₁.map (starRingEnd ℂ) * d₂ * v₁) (u₁.map (starRingEnd ℂ) * d₁ * v₁.map (starRingEnd ℂ))

/-- Definitional expansion of `transferMatrix`. -/
theorem transferMatrix_def {N : ℕ} (u v : Matrix.unitaryGroup (Fin N) ℂ) (lam : Fin N → ℝ) :
    transferMatrix u v lam = Matrix.fromBlocks
      (u.1 * Matrix.diagonal (fun i ↦ (Real.sqrt (1 + lam i) : ℂ)) * v.1)
      (u.1 * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * v.1.map (starRingEnd ℂ))
      (u.1.map (starRingEnd ℂ) * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * v.1)
      (u.1.map (starRingEnd ℂ) * Matrix.diagonal (fun i ↦ (Real.sqrt (1 + lam i) : ℂ)) *
        v.1.map (starRingEnd ℂ)) := by rfl

/-- Three-factor MPK polar decomposition of `transferMatrix`. -/
theorem transferMatrix_eq_mul {N : ℕ} (u v : Matrix.unitaryGroup (Fin N) ℂ) (lam : Fin N → ℝ) :
    transferMatrix u v lam =
      Matrix.fromBlocks u.1 0 0 (u.1.map (starRingEnd ℂ)) *
        Matrix.fromBlocks (Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ))
          (Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ))
          (Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ))
          (Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)) *
        Matrix.fromBlocks v.1 0 0 (v.1.map (starRingEnd ℂ)) := by
  rw [transferMatrix_def]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_assoc]

/-- The $2N \times 2N$ flux metric $\Sigma_z = \mathrm{diag}(I_N, -I_N)$ on `Fin N ⊕ Fin N`. -/
def fluxMetric (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := Matrix.fromBlocks 1 0 0 (-1)

/-- Definitional expansion of `fluxMetric`. -/
theorem fluxMetric_def (N : ℕ) :
    fluxMetric N = Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) 0 0 (-1) := by rfl

/-- Time-reversal conjugate symmetry of `transferMatrix`. -/
theorem transferMatrix_timeReversal {N : ℕ} (u v : Matrix.unitaryGroup (Fin N) ℂ)
    (lam : Fin N → ℝ) :
    (∀ i j : Fin N, transferMatrix u v lam (Sum.inr i) (Sum.inr j) =
      starRingEnd ℂ (transferMatrix u v lam (Sum.inl i) (Sum.inl j))) ∧
    (∀ i j : Fin N, transferMatrix u v lam (Sum.inr i) (Sum.inl j) =
      starRingEnd ℂ (transferMatrix u v lam (Sum.inl i) (Sum.inr j))) := by
  rw [transferMatrix_def]
  have hmul : ∀ A B : Matrix (Fin N) (Fin N) ℂ,
      (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) :=
    fun A B ↦ by ext i j; simp [Matrix.mul_apply, map_sum]
  have hdiag : ∀ f : Fin N → ℝ, (Matrix.diagonal fun i ↦ (f i : ℂ)).map (starRingEnd ℂ) =
      Matrix.diagonal fun i ↦ (f i : ℂ) :=
    fun f ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
  constructor <;> intro i j
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁]
    rw [← Matrix.map_apply (f := starRingEnd ℂ), hmul, hmul, hdiag]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂]
    rw [← Matrix.map_apply (f := starRingEnd ℂ), hmul, hmul, hdiag,
      show (v.1.map (starRingEnd ℂ)).map (starRingEnd ℂ) = v.1 by ext a b; simp]

private lemma unitary_conjTranspose_mul {N : ℕ} (u : Matrix.unitaryGroup (Fin N) ℂ) :
    u.1ᴴ * u.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp u.2

private lemma unitary_mul_conjTranspose {N : ℕ} (u : Matrix.unitaryGroup (Fin N) ℂ) :
    u.1 * u.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.2

private lemma unitary_map_star_conjTranspose_mul {N : ℕ} (u : Matrix.unitaryGroup (Fin N) ℂ) :
    (u.1.map (starRingEnd ℂ))ᴴ * (u.1.map (starRingEnd ℂ)) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.map_star_mem_unitaryGroup_iff.mpr u.2)

/-- Flux conservation identity $M^{\dagger} \Sigma_z M = \Sigma_z$ for $\lambda_i \ge 0$. -/
theorem transferMatrix_fluxConservation {N : ℕ} (u v : Matrix.unitaryGroup (Fin N) ℂ)
    {lam : Fin N → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (transferMatrix u v lam)ᴴ * fluxMetric N * transferMatrix u v lam = fluxMetric N := by
  rw [transferMatrix_eq_mul, fluxMetric_def]
  set U := Matrix.fromBlocks u.1 0 0 (u.1.map (starRingEnd ℂ))
  set V := Matrix.fromBlocks v.1 0 0 (v.1.map (starRingEnd ℂ))
  set D₁ := Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)
  set D₂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  set C := Matrix.fromBlocks D₁ D₂ D₂ D₁
  have hD₁H : D₁ᴴ = D₁ := by
    ext i j; by_cases hij : i = j <;> [simp [D₁, hij]; simp [D₁, hij, Ne.symm hij]]
  have hD₂H : D₂ᴴ = D₂ := by
    ext i j; by_cases hij : i = j <;> [simp [D₂, hij]; simp [D₂, hij, Ne.symm hij]]
  have hDsq : D₁ * D₁ - D₂ * D₂ = 1 := by
    ext i j; simp only [D₁, D₂, Matrix.diagonal_mul_diagonal, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · have h1 : (Real.sqrt (1 + lam i) : ℂ) * (Real.sqrt (1 + lam i) : ℂ) =
          ((1 + lam i : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt (by linarith [hlam i])
      have h2 : (Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ) = ((lam i : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hlam i)
      rw [h1, h2]; push_cast; ring
    · ring
  have hblock : ∀ w : Matrix.unitaryGroup (Fin N) ℂ,
      let W := Matrix.fromBlocks w.1 0 0 (w.1.map (starRingEnd ℂ))
      Wᴴ * Matrix.fromBlocks 1 0 0 (-1) * W = Matrix.fromBlocks 1 0 0 (-1) := fun w ↦ by
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, unitary_conjTranspose_mul,
      unitary_map_star_conjTranspose_mul]
  have hcomm : D₁ * D₂ = D₂ * D₁ := by
    simp only [D₁, D₂, Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact mul_comm _ _
  have hC : Cᴴ * Matrix.fromBlocks 1 0 0 (-1) * C = Matrix.fromBlocks 1 0 0 (-1) := by
    simp only [C, Matrix.fromBlocks_conjTranspose, hD₁H, hD₂H, Matrix.fromBlocks_multiply,
      Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add]
    exact Matrix.fromBlocks_inj.mpr ⟨by rw [← sub_eq_add_neg, hDsq],
      by rw [hcomm, add_neg_cancel], by rw [hcomm, add_neg_cancel],
      by rw [← sub_eq_add_neg, ← neg_sub, hDsq]⟩
  calc (U * C * V)ᴴ * Matrix.fromBlocks 1 0 0 (-1) * (U * C * V)
      = Vᴴ * (Cᴴ * (Uᴴ * Matrix.fromBlocks 1 0 0 (-1) * U) * C) * V := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Matrix.fromBlocks 1 0 0 (-1) := by rw [hblock u, hC, hblock v]

/-- The $N$-channel transmission matrix $t = u (1 + \lambda)^{-1/2} v$. -/
def transmissionMatrix {N : ℕ} (u v : Matrix.unitaryGroup (Fin N) ℂ) (lam : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  u.1 * Matrix.diagonal (fun i ↦ (Real.sqrt (1 + lam i) : ℂ)⁻¹) * v.1

/-- Definitional expansion of `transmissionMatrix`. -/
theorem transmissionMatrix_def {N : ℕ} (u v : Matrix.unitaryGroup (Fin N) ℂ) (lam : Fin N → ℝ) :
    transmissionMatrix u v lam =
      u.1 * Matrix.diagonal (fun i ↦ (Real.sqrt (1 + lam i) : ℂ)⁻¹) * v.1 := by rfl

/-- Equivalence with `((1 + lam i : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))` for `0 ≤ lam i`. -/
theorem transmissionMatrix_eq_cpow {N : ℕ} (u v : Matrix.unitaryGroup (Fin N) ℂ)
    {lam : Fin N → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    transmissionMatrix u v lam =
      u.1 * Matrix.diagonal (fun i ↦ ((1 + lam i : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))) * v.1 := by
  rw [transmissionMatrix_def]; congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]
    have hpos : 0 < 1 + lam i := by linarith [hlam i]
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hpos.le, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
  · simp [hij]

private lemma invSqrt_diag_conjTranspose {N : ℕ} (lam : Fin N → ℝ) :
    (Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)⁻¹)ᴴ =
      Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)⁻¹ := by
  ext i j; by_cases hij : i = j <;> [simp [hij]; simp [hij, Ne.symm hij]]

private lemma invSqrt_diag_mul_self {N : ℕ} {lam : Fin N → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)⁻¹) *
        (Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)⁻¹) =
      Matrix.diagonal fun i ↦ ((1 + lam i : ℝ) : ℂ)⁻¹ := by
  ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with h
  · have hs : (Real.sqrt (1 + lam i) : ℂ) * (Real.sqrt (1 + lam i) : ℂ) =
        ((1 + lam i : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt (by linarith [hlam i])
    rw [← mul_inv, hs]
  · ring

/-- Repaired unitary identity $t^{\dagger} t = v^{\dagger} (1 + \lambda)^{-1} v$. -/
theorem transmissionMatrix_conjTranspose_mul {N : ℕ} (u v : Matrix.unitaryGroup (Fin N) ℂ)
    {lam : Fin N → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (transmissionMatrix u v lam)ᴴ * transmissionMatrix u v lam =
      v.1ᴴ * Matrix.diagonal (fun i ↦ ((1 + lam i : ℝ) : ℂ)⁻¹) * v.1 := by
  rw [transmissionMatrix_def]; set d := Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)⁻¹
  calc (u.1 * d * v.1)ᴴ * (u.1 * d * v.1)
      = v.1ᴴ * (dᴴ * (u.1ᴴ * u.1) * d) * v.1 := by simp [Matrix.mul_assoc]
    _ = v.1ᴴ * Matrix.diagonal (fun i ↦ ((1 + lam i : ℝ) : ℂ)⁻¹) * v.1 := by
        rw [unitary_conjTranspose_mul u, Matrix.mul_one, invSqrt_diag_conjTranspose,
          invSqrt_diag_mul_self hlam]

/-- Repaired unitary identity $t t^{\dagger} = u (1 + \lambda)^{-1} u^{\dagger}$. -/
theorem transmissionMatrix_mul_conjTranspose {N : ℕ} (u v : Matrix.unitaryGroup (Fin N) ℂ)
    {lam : Fin N → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    transmissionMatrix u v lam * (transmissionMatrix u v lam)ᴴ =
      u.1 * Matrix.diagonal (fun i ↦ ((1 + lam i : ℝ) : ℂ)⁻¹) * u.1ᴴ := by
  rw [transmissionMatrix_def]; set d := Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)⁻¹
  calc (u.1 * d * v.1) * (u.1 * d * v.1)ᴴ
      = u.1 * (d * (v.1 * v.1ᴴ) * dᴴ) * u.1ᴴ := by simp [Matrix.mul_assoc]
    _ = u.1 * Matrix.diagonal (fun i ↦ ((1 + lam i : ℝ) : ℂ)⁻¹) * u.1ᴴ := by
        rw [unitary_mul_conjTranspose v, Matrix.mul_one, invSqrt_diag_conjTranspose,
          invSqrt_diag_mul_self hlam]

/-- Landauer trace formula $\mathrm{Tr}(t t^{\dagger}) = \sum_a (1 + \lambda_a)^{-1}$. -/
theorem trace_transmissionMatrix_mul_conjTranspose {N : ℕ} (u v : Matrix.unitaryGroup (Fin N) ℂ)
    {lam : Fin N → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    Matrix.trace (transmissionMatrix u v lam * (transmissionMatrix u v lam)ᴴ) =
      ∑ a : Fin N, ((1 + lam a : ℝ) : ℂ)⁻¹ := by
  rw [transmissionMatrix_mul_conjTranspose u v hlam, Matrix.trace_mul_cycle,
    unitary_conjTranspose_mul u, Matrix.one_mul, Matrix.trace_diagonal]

/-- Landauer trace formula $\mathrm{Tr}(t^{\dagger} t) = \sum_a (1 + \lambda_a)^{-1}$. -/
theorem trace_transmissionMatrix_conjTranspose_mul {N : ℕ} (u v : Matrix.unitaryGroup (Fin N) ℂ)
    {lam : Fin N → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    Matrix.trace ((transmissionMatrix u v lam)ᴴ * transmissionMatrix u v lam) =
      ∑ a : Fin N, ((1 + lam a : ℝ) : ℂ)⁻¹ := by
  rw [transmissionMatrix_conjTranspose_mul u v hlam, Matrix.trace_mul_cycle,
    unitary_mul_conjTranspose v, Matrix.one_mul, Matrix.trace_diagonal]

/-- Inverse relation $M_{11}^{\dagger} t = I_N$. -/
theorem transferMatrix_toBlocks₁₁_conjTranspose_mul_transmissionMatrix {N : ℕ}
    (u v : Matrix.unitaryGroup (Fin N) ℂ) {lam : Fin N → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (transferMatrix u v lam).toBlocks₁₁ᴴ * transmissionMatrix u v lam = 1 := by
  rw [transferMatrix_def, Matrix.toBlocks_fromBlocks₁₁, transmissionMatrix_def]
  have hd : (Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ))ᴴ *
      (Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)⁻¹) = 1 := by
    ext i j; simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · have hne : (Real.sqrt (1 + lam i) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by linarith [hlam i])).ne'
      simp [mul_inv_cancel₀ hne]
    · simp
  calc (u.1 * (Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)) * v.1)ᴴ *
        (u.1 * (Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)⁻¹) * v.1)
      = v.1ᴴ * ((Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ))ᴴ * (u.1ᴴ * u.1) *
          (Matrix.diagonal fun i ↦ (Real.sqrt (1 + lam i) : ℂ)⁻¹)) * v.1 := by
        simp [Matrix.mul_assoc]
    _ = 1 := by
        rw [unitary_conjTranspose_mul u, Matrix.mul_one, hd, Matrix.mul_one,
          unitary_conjTranspose_mul v]

/-- Literal printed right-hand side $v^* (1 + \lambda)^{-1} v$ from line 761 of Appendix C. -/
def printedTransmissionRHS {N : ℕ} (v : Matrix.unitaryGroup (Fin N) ℂ) (lam : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  v.1.map (starRingEnd ℂ) * Matrix.diagonal (fun i ↦ ((1 + lam i : ℝ) : ℂ)⁻¹) * v.1

/-- Definitional expansion of `printedTransmissionRHS`. -/
theorem printedTransmissionRHS_def {N : ℕ} (v : Matrix.unitaryGroup (Fin N) ℂ) (lam : Fin N → ℝ) :
    printedTransmissionRHS v lam =
      v.1.map (starRingEnd ℂ) * Matrix.diagonal (fun i ↦ ((1 + lam i : ℝ) : ℂ)⁻¹) * v.1 := by rfl

/-- Explicit $2 \times 2$ unitary matrix `Matrix.of ![![0, 1], ![Complex.I, 0]]`. -/
def counterexampleV : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![0, 1], ![Complex.I, 0]], by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Explicit nonnegative parameter vector `![0, 1]` for the line 761 counterexample. -/
def counterexampleLam : Fin 2 → ℝ := ![0, 1]

/-- All entries of `counterexampleLam` are nonnegative. -/
theorem counterexampleLam_nonneg : ∀ i : Fin 2, 0 ≤ counterexampleLam i := fun i ↦ by
  fin_cases i <;> norm_num [counterexampleLam]

/-- The `(0, 0)` entry of `printedTransmissionRHS counterexampleV counterexampleLam`. -/
theorem printedTransmissionRHS_counterexample_apply_zero_zero :
    printedTransmissionRHS counterexampleV counterexampleLam 0 0 = (2 : ℂ)⁻¹ * Complex.I := by
  rw [printedTransmissionRHS_def]
  simp [counterexampleV, counterexampleLam, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- `printedTransmissionRHS counterexampleV counterexampleLam` is not Hermitian. -/
theorem printedTransmissionRHS_counterexample_not_isHermitian :
    ¬ (printedTransmissionRHS counterexampleV counterexampleLam).IsHermitian := by
  intro hH; have h00 := hH.apply 0 0
  rw [printedTransmissionRHS_counterexample_apply_zero_zero] at h00
  have him := congrArg Complex.im h00
  simp only [Complex.mul_im, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
    Complex.I_im, Complex.inv_im, Complex.im_ofNat, Complex.I_re] at him
  norm_num at him

/-- Case-1 disproof of line 761: `t * tᴴ ≠ printedTransmissionRHS counterexampleV
counterexampleLam` for every `t : Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem printedTransmissionRHS_counterexample_ne_mul_conjTranspose
    (t : Matrix (Fin 2) (Fin 2) ℂ) :
    t * tᴴ ≠ printedTransmissionRHS counterexampleV counterexampleLam := by
  intro h; apply printedTransmissionRHS_counterexample_not_isHermitian
  rw [← h, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-! ### 2. Coupling Matrix `K_{ab}`, `γ_{ab}`, and Generalized DMPK Operator -/

/-- Channel coupling matrix
$K_{ab} = \langle \sum_\alpha |v_{a\alpha}|^2 |v_{b\alpha}|^2 \rangle$. -/
def couplingK {N : ℕ} (μ : Measure (Matrix.unitaryGroup (Fin N) ℂ)) (a b : Fin N) : ℝ :=
  ∫ v, ∑ α : Fin N,
    ‖(v : Matrix (Fin N) (Fin N) ℂ) a α‖ ^ 2 * ‖(v : Matrix (Fin N) (Fin N) ℂ) b α‖ ^ 2 ∂μ

/-- Definitional expansion of `couplingK`. -/
theorem couplingK_def {N : ℕ} (μ : Measure (Matrix.unitaryGroup (Fin N) ℂ)) (a b : Fin N) :
    couplingK μ a b = ∫ v, ∑ α : Fin N, ‖(v : Matrix (Fin N) (Fin N) ℂ) a α‖ ^ 2 *
      ‖(v : Matrix (Fin N) (Fin N) ℂ) b α‖ ^ 2 ∂μ := by rfl

/-- Dimensionless generalized DMPK coupling ratio $\gamma_{ab} = 2 K_{ab} / K_{aa}$. -/
def gammaCouplingQ {N : ℕ} (μ : Measure (Matrix.unitaryGroup (Fin N) ℂ)) (a b : Fin N) : ℝ :=
  2 * couplingK μ a b / couplingK μ a a

/-- Definitional expansion of `gammaCouplingQ`. -/
theorem gammaCouplingQ_def {N : ℕ} (μ : Measure (Matrix.unitaryGroup (Fin N) ℂ)) (a b : Fin N) :
    gammaCouplingQ μ a b = 2 * couplingK μ a b / couplingK μ a a := by rfl

/-- Coordinatewise partial derivative $\partial_a f(x)$ of `f : (Fin N → ℝ) → ℝ`. -/
def partialDeriv {N : ℕ} (a : Fin N) (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ f (Function.update x a t)) (x a)

/-- Definitional expansion of `partialDeriv`. -/
theorem partialDeriv_def {N : ℕ} (a : Fin N) (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    partialDeriv a f x = deriv (fun t : ℝ ↦ f (Function.update x a t)) (x a) := by rfl

/-- Generalized DMPK differential operator. -/
def generalizedDMPKOp {N : ℕ} (K γ : Fin N → Fin N → ℝ) (p : (Fin N → ℝ) → ℝ)
    (lam : Fin N → ℝ) : ℝ :=
  ∑ a : Fin N, K a a * partialDeriv a (fun y ↦ y a * (1 + y a) *
    (partialDeriv a p y - ∑ b ∈ Finset.univ.erase a, (γ a b / (y a - y b)) * p y)) lam

/-- Definitional expansion of `generalizedDMPKOp`. -/
theorem generalizedDMPKOp_def {N : ℕ} (K γ : Fin N → Fin N → ℝ) (p : (Fin N → ℝ) → ℝ)
    (lam : Fin N → ℝ) :
    generalizedDMPKOp K γ p lam = ∑ a : Fin N, K a a * partialDeriv a (fun y ↦ y a * (1 + y a) *
      (partialDeriv a p y - ∑ b ∈ Finset.univ.erase a, (γ a b / (y a - y b)) * p y)) lam := by
  rfl

/-! ### 3. Normalized Haar Probability Measure on `U(N)` and Q1D Moments -/

section UnitaryHaar

private local instance instSecondCountableTopologyUnitaryGroup (N : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin N) ℂ) :=
  TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin N) (Fin N) ℂ) Subtype.val

private local instance instBorelSpaceUnitaryGroup (N : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := Subtype.borelSpace _

private local instance instMeasurableMul₂UnitaryGroup (N : ℕ) :
    MeasurableMul₂ (Matrix.unitaryGroup (Fin N) ℂ) := ContinuousMul.measurableMul₂

private local instance instMeasurableInvUnitaryGroup (N : ℕ) :
    MeasurableInv (Matrix.unitaryGroup (Fin N) ℂ) := ⟨continuous_inv.measurable⟩

/-- Normalized Haar probability measure on `Matrix.unitaryGroup (Fin N) ℂ`. -/
def unitaryHaarProbMeasure (N : ℕ) : Measure (Matrix.unitaryGroup (Fin N) ℂ) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin N) ℂ))

/-- Definitional expansion of `unitaryHaarProbMeasure`. -/
theorem unitaryHaarProbMeasure_def (N : ℕ) :
    unitaryHaarProbMeasure N = Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin N) ℂ)) := by rfl

/-- `unitaryHaarProbMeasure N` is a Haar measure on `Matrix.unitaryGroup (Fin N) ℂ`. -/
instance instIsHaarMeasureUnitaryHaarProbMeasure (N : ℕ) :
    (unitaryHaarProbMeasure N).IsHaarMeasure := by rw [unitaryHaarProbMeasure_def]; infer_instance

/-- `unitaryHaarProbMeasure N` is a probability measure. -/
instance instIsProbabilityMeasureUnitaryHaarProbMeasure (N : ℕ) :
    IsProbabilityMeasure (unitaryHaarProbMeasure N) where
  measure_univ := by
    rw [unitaryHaarProbMeasure_def, ← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.unitaryGroup (Fin N) ℂ)]
    exact Measure.haarMeasure_self

/-- `unitaryHaarProbMeasure N` is left-multiplication invariant. -/
instance instIsMulLeftInvariantUnitaryHaarProbMeasure (N : ℕ) :
    (unitaryHaarProbMeasure N).IsMulLeftInvariant := by
  rw [unitaryHaarProbMeasure_def]; infer_instance

/-- `unitaryHaarProbMeasure N` is right-multiplication invariant. -/
instance instIsMulRightInvariantUnitaryHaarProbMeasure (N : ℕ) :
    (unitaryHaarProbMeasure N).IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (unitaryHaarProbMeasure N)

/-- `unitaryHaarProbMeasure N` is inversion invariant. -/
instance instIsInvInvariantUnitaryHaarProbMeasure (N : ℕ) :
    (unitaryHaarProbMeasure N).IsInvInvariant :=
  Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (unitaryHaarProbMeasure N)

/-- Left-translation invariance of integration against `unitaryHaarProbMeasure N`. -/
theorem integral_unitaryHaar_mul_left {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.unitaryGroup (Fin N) ℂ → E) (g : Matrix.unitaryGroup (Fin N) ℂ) :
    (∫ v, f (g * v) ∂unitaryHaarProbMeasure N) = ∫ v, f v ∂unitaryHaarProbMeasure N :=
  integral_mul_left_eq_self f g

/-- Right-translation invariance of integration against `unitaryHaarProbMeasure N`. -/
theorem integral_unitaryHaar_mul_right {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Matrix.unitaryGroup (Fin N) ℂ → E)
    (g : Matrix.unitaryGroup (Fin N) ℂ) :
    (∫ v, f (v * g) ∂unitaryHaarProbMeasure N) = ∫ v, f v ∂unitaryHaarProbMeasure N :=
  integral_mul_right_eq_self f g

private lemma continuous_unitary_entry {N : ℕ} (a α : Fin N) :
    Continuous (fun v : Matrix.unitaryGroup (Fin N) ℂ ↦ v.1 a α) :=
  ((continuous_apply α : Continuous fun f : Fin N → ℂ ↦ f α).comp
    (continuous_apply a : Continuous fun M : Matrix (Fin N) (Fin N) ℂ ↦ M a)).comp
    continuous_subtype_val

private lemma continuous_unitary_conj_mul {N : ℕ} (i₀ i₁ : Fin N) :
    Continuous (fun v : Matrix.unitaryGroup (Fin N) ℂ ↦
      starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀) :=
  (Complex.continuous_conj.comp (continuous_unitary_entry i₀ i₀)).mul
    (continuous_unitary_entry i₁ i₀)

private lemma integrable_unitary {N : ℕ} {f : Matrix.unitaryGroup (Fin N) ℂ → ℝ}
    (hf : Continuous f) : Integrable f (unitaryHaarProbMeasure N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integrable_unitary_sq_mul_sq {N : ℕ} (a b α : Fin N) :
    Integrable (fun v ↦ ‖v.1 a α‖ ^ 2 * ‖v.1 b α‖ ^ 2) (unitaryHaarProbMeasure N) :=
  integrable_unitary (((continuous_unitary_entry a α).norm.pow 2).mul
    ((continuous_unitary_entry b α).norm.pow 2))

private lemma integral_unitaryHaar_sq_mul_sq_swap_left {N : ℕ} (σ : Equiv.Perm (Fin N))
    (a b α : Fin N) :
    (∫ v, ‖v.1 a α‖ ^ 2 * ‖v.1 b α‖ ^ 2 ∂unitaryHaarProbMeasure N) =
      ∫ v, ‖v.1 (σ a) α‖ ^ 2 * ‖v.1 (σ b) α‖ ^ 2 ∂unitaryHaarProbMeasure N := by
  let P : Matrix.unitaryGroup (Fin N) ℂ := ⟨σ.permMatrix ℂ, Matrix.permMatrix_mem_unitary σ⟩
  rw [← integral_unitaryHaar_mul_left _ P]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  have hmul : ∀ i j : Fin N, (P * v).1 i j = v.1 (σ i) j := fun i j ↦ by
    change (σ.permMatrix ℂ * v.1) i j = _
    simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  dsimp only; rw [hmul a α, hmul b α]

private lemma integral_unitaryHaar_sq_mul_sq_swap_right {N : ℕ} (σ : Equiv.Perm (Fin N))
    (a b α : Fin N) :
    (∫ v, ‖v.1 a α‖ ^ 2 * ‖v.1 b α‖ ^ 2 ∂unitaryHaarProbMeasure N) =
      ∫ v, ‖v.1 a (σ.symm α)‖ ^ 2 * ‖v.1 b (σ.symm α)‖ ^ 2 ∂unitaryHaarProbMeasure N := by
  let P : Matrix.unitaryGroup (Fin N) ℂ := ⟨σ.permMatrix ℂ, Matrix.permMatrix_mem_unitary σ⟩
  rw [← integral_unitaryHaar_mul_right _ P]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  have hmul : ∀ i j : Fin N, (v * P).1 i j = v.1 i (σ.symm j) := fun i j ↦ by
    change (v.1 * σ.permMatrix ℂ) i j = _
    simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    rw [Finset.sum_eq_single (σ.symm j) (fun x _ hx ↦ by
      simp [show σ x ≠ j from fun h ↦ hx (by simpa [h] using (Equiv.symm_apply_apply σ x).symm)])
      (fun hj ↦ absurd (Finset.mem_univ _) hj)]; simp
  dsimp only; rw [hmul a α, hmul b α]

private lemma integral_unitaryHaar_fourth_const {N : ℕ} (a α a' α' : Fin N) :
    (∫ v, ‖v.1 a α‖ ^ 4 ∂unitaryHaarProbMeasure N) =
      ∫ v, ‖v.1 a' α'‖ ^ 4 ∂unitaryHaarProbMeasure N := by
  have hpow : ∀ x y : Fin N, (fun v : Matrix.unitaryGroup (Fin N) ℂ ↦ ‖v.1 x y‖ ^ 4) =
      fun v ↦ ‖v.1 x y‖ ^ 2 * ‖v.1 x y‖ ^ 2 := fun x y ↦ by ext v; ring
  rw [hpow a α, hpow a' α',
    integral_unitaryHaar_sq_mul_sq_swap_left (Equiv.swap a' a) a a α, Equiv.swap_apply_right,
    integral_unitaryHaar_sq_mul_sq_swap_right (Equiv.swap α' α) a' a' α, Equiv.symm_swap,
    Equiv.swap_apply_right]

private lemma integral_unitaryHaar_offDiag_const {N : ℕ} {a b a' b' : Fin N} (hab : a ≠ b)
    (hab' : a' ≠ b') (α α' : Fin N) :
    (∫ v, ‖v.1 a α‖ ^ 2 * ‖v.1 b α‖ ^ 2 ∂unitaryHaarProbMeasure N) =
      ∫ v, ‖v.1 a' α'‖ ^ 2 * ‖v.1 b' α'‖ ^ 2 ∂unitaryHaarProbMeasure N := by
  let σ₁ := Equiv.swap a' a
  have hc : σ₁ b ≠ a' := fun h ↦ hab (by have := congrArg σ₁.symm h; simpa [σ₁] using this.symm)
  rw [integral_unitaryHaar_sq_mul_sq_swap_left σ₁ a b α, Equiv.swap_apply_right,
    integral_unitaryHaar_sq_mul_sq_swap_left (Equiv.swap b' (σ₁ b)) a' (σ₁ b) α,
    Equiv.swap_apply_of_ne_of_ne hab' hc.symm, Equiv.swap_apply_right,
    integral_unitaryHaar_sq_mul_sq_swap_right (Equiv.swap α' α) a' b' α, Equiv.symm_swap,
    Equiv.swap_apply_right]

private lemma unitary_col_norm_sq_sum {N : ℕ} (v : Matrix.unitaryGroup (Fin N) ℂ) (α : Fin N) :
    ∑ a : Fin N, ‖v.1 a α‖ ^ 2 = 1 := by
  have hre := congrArg Complex.re (congrFun (congrFun (unitary_conjTranspose_mul v) α) α)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum] at hre
  rw [← hre]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, Complex.mul_re]

private lemma unitaryHaar_sum_identity {N : ℕ} {i₀ i₁ : Fin N} (h01 : i₀ ≠ i₁) :
    let A := ∫ v, ‖v.1 i₀ i₀‖ ^ 4 ∂unitaryHaarProbMeasure N
    let B := ∫ v, ‖v.1 i₀ i₀‖ ^ 2 * ‖v.1 i₁ i₀‖ ^ 2 ∂unitaryHaarProbMeasure N
    (N : ℝ) * A + (N : ℝ) * ((N : ℝ) - 1) * B = 1 := by
  intro A B
  have hpoint : ∀ v : Matrix.unitaryGroup (Fin N) ℂ, (1 : ℝ) = (∑ a : Fin N, ‖v.1 a i₀‖ ^ 4) +
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, ‖v.1 a i₀‖ ^ 2 * ‖v.1 b i₀‖ ^ 2 := fun v ↦ by
    have h1 := congrArg (fun x : ℝ ↦ x ^ 2) (unitary_col_norm_sq_sum v i₀)
    rw [one_pow, sq, Finset.sum_mul] at h1; rw [← h1]; simp_rw [Finset.mul_sum]
    simp_rw [fun a ↦ show (∑ b : Fin N, ‖v.1 a i₀‖ ^ 2 * ‖v.1 b i₀‖ ^ 2) = ‖v.1 a i₀‖ ^ 4 +
      ∑ b ∈ Finset.univ.erase a, ‖v.1 a i₀‖ ^ 2 * ‖v.1 b i₀‖ ^ 2 by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]; ring_nf,
      Finset.sum_add_distrib]
  have hintA : ∀ a : Fin N, Integrable (fun v ↦ ‖v.1 a i₀‖ ^ 4) (unitaryHaarProbMeasure N) :=
    fun a ↦ integrable_unitary ((continuous_unitary_entry a i₀).norm.pow 4)
  have hInt := congrArg (fun f : Matrix.unitaryGroup (Fin N) ℂ → ℝ ↦
      ∫ v, f v ∂unitaryHaarProbMeasure N) (funext hpoint)
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_add (integrable_finsetSum _ fun a _ ↦ hintA a) (integrable_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ integrable_unitary_sq_mul_sq a b i₀),
    integral_finsetSum _ fun a _ ↦ hintA a, integral_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ integrable_unitary_sq_mul_sq a b i₀] at hInt
  have hsum1 : (∑ a : Fin N, ∫ v, ‖v.1 a i₀‖ ^ 4 ∂unitaryHaarProbMeasure N) = (N : ℝ) * A := by
    rw [Finset.sum_congr rfl fun a _ ↦ integral_unitaryHaar_fourth_const a i₀ i₀ i₀,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsum2 : (∑ a : Fin N, ∫ v, ∑ b ∈ Finset.univ.erase a, ‖v.1 a i₀‖ ^ 2 * ‖v.1 b i₀‖ ^ 2
      ∂unitaryHaarProbMeasure N) = (N : ℝ) * ((N : ℝ) - 1) * B := by
    have hinner : ∀ a : Fin N, (∫ v, ∑ b ∈ Finset.univ.erase a,
        ‖v.1 a i₀‖ ^ 2 * ‖v.1 b i₀‖ ^ 2 ∂unitaryHaarProbMeasure N) = ((N : ℝ) - 1) * B :=
      fun a ↦ by
        rw [integral_finsetSum _ fun b _ ↦ integrable_unitary_sq_mul_sq a b i₀,
          Finset.sum_congr rfl fun b hb ↦ integral_unitaryHaar_offDiag_const
            (Finset.ne_of_mem_erase hb).symm h01 i₀ i₀, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin, nsmul_eq_mul,
          Nat.cast_sub i₀.pos, Nat.cast_one]
    rw [Finset.sum_congr rfl fun a _ ↦ hinner a, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_assoc]
  rw [hsum1, hsum2] at hInt; exact hInt.symm

private lemma unitaryHaar_orth_cross_eq_zero {N : ℕ} {i₀ i₁ : Fin N} (h01 : i₀ ≠ i₁) :
    ∫ v, (‖v.1 i₀ i₀‖ ^ 2 + ‖v.1 i₁ i₀‖ ^ 2) *
      (starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).re ∂unitaryHaarProbMeasure N = 0 := by
  let Uneg : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨Matrix.diagonal (Function.update (1 : Fin N → ℂ) i₀ (-1)), by
      rw [Matrix.diagonal_update_one_mem_unitary_iff, Unitary.mem_iff]; norm_num⟩
  refine integral_eq_zero_of_mul_left_eq_neg (g := Uneg) fun v ↦ ?_
  have h0 : (Uneg * v).1 i₀ i₀ = -v.1 i₀ i₀ := by
    change (Matrix.diagonal (Function.update (1 : Fin N → ℂ) i₀ (-1)) * v.1) i₀ i₀ = _; simp
  have h1 : (Uneg * v).1 i₁ i₀ = v.1 i₁ i₀ := by
    change (Matrix.diagonal (Function.update (1 : Fin N → ℂ) i₀ (-1)) * v.1) i₁ i₀ = _
    simp [h01.symm]
  rw [h0, h1, norm_neg, map_neg, neg_mul, Complex.neg_re, mul_neg]

private lemma unitaryHaar_four_re_sq_eq_two_mul {N : ℕ} {i₀ i₁ : Fin N} (h01 : i₀ ≠ i₁) :
    ∫ v, 4 * ((starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).re) ^ 2 ∂unitaryHaarProbMeasure N =
      2 * ∫ v, ‖v.1 i₀ i₀‖ ^ 2 * ‖v.1 i₁ i₀‖ ^ 2 ∂unitaryHaarProbMeasure N := by
  let UI : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨Matrix.diagonal (Function.update (1 : Fin N → ℂ) i₀ Complex.I), by
      rw [Matrix.diagonal_update_one_mem_unitary_iff, Unitary.mem_iff]; simp⟩
  have hReIm :
      (∫ v, ((starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).re) ^ 2 ∂unitaryHaarProbMeasure N) =
      ∫ v, ((starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).im) ^ 2 ∂unitaryHaarProbMeasure N := by
    rw [← integral_unitaryHaar_mul_left _ UI]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    have h0 : (UI * v).1 i₀ i₀ = Complex.I * v.1 i₀ i₀ := by
      change (Matrix.diagonal (Function.update (1 : Fin N → ℂ) i₀ Complex.I) * v.1) i₀ i₀ = _
      simp
    have h1 : (UI * v).1 i₁ i₀ = v.1 i₁ i₀ := by
      change (Matrix.diagonal (Function.update (1 : Fin N → ℂ) i₀ Complex.I) * v.1) i₁ i₀ = _
      simp [h01.symm]
    dsimp only; rw [h0, h1, map_mul, Complex.conj_I, mul_assoc, neg_mul, Complex.neg_re,
      Complex.I_mul_re, neg_neg]
  have hintRe : Integrable (fun v ↦ ((starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).re) ^ 2)
      (unitaryHaarProbMeasure N) :=
    integrable_unitary ((Complex.continuous_re.comp (continuous_unitary_conj_mul i₀ i₁)).pow 2)
  have hintIm : Integrable (fun v ↦ ((starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).im) ^ 2)
      (unitaryHaarProbMeasure N) :=
    integrable_unitary ((Complex.continuous_im.comp (continuous_unitary_conj_mul i₀ i₁)).pow 2)
  have hsum : (∫ v, ((starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).re) ^ 2 ∂unitaryHaarProbMeasure N) +
      (∫ v, ((starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).im) ^ 2 ∂unitaryHaarProbMeasure N) =
      ∫ v, ‖v.1 i₀ i₀‖ ^ 2 * ‖v.1 i₁ i₀‖ ^ 2 ∂unitaryHaarProbMeasure N := by
    rw [← integral_add hintRe hintIm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; set w := starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀
    rw [show w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]; simp [w, mul_pow]
  rw [integral_const_mul]; linarith [hReIm, hsum]

private noncomputable def rotPairMatrix {N : ℕ} (i₀ i₁ : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if i = i₀ then
      (if j = i₀ then (Real.sqrt 2 : ℂ)⁻¹ else if j = i₁ then -(Real.sqrt 2 : ℂ)⁻¹ else 0)
    else if i = i₁ then
      (if j = i₀ then (Real.sqrt 2 : ℂ)⁻¹ else if j = i₁ then (Real.sqrt 2 : ℂ)⁻¹ else 0)
    else if i = j then 1 else 0

private lemma rotPairMatrix_mem_unitaryGroup {N : ℕ} {i₀ i₁ : Fin N} (h01 : i₀ ≠ i₁) :
    rotPairMatrix i₀ i₁ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  have hs : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [Matrix.mem_unitaryGroup_iff]; ext i k; rw [Matrix.mul_apply]
  have hsum01 : ∀ f : Fin N → ℂ, (∀ j, j ≠ i₀ → j ≠ i₁ → f j = 0) →
      ∑ j : Fin N, f j = f i₀ + f i₁ := fun f hf ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin N)))]
    · exact Finset.sum_pair h01
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hf j hj.1 hj.2
  by_cases hi0 : i = i₀
  · rw [hi0, hsum01 _ (fun j hj0 hj1 ↦ by simp [rotPairMatrix, hj0, hj1])]
    by_cases hk0 : k = i₀
    · rw [hk0]; simp [rotPairMatrix, h01.symm, hs]; norm_num
    · by_cases hk1 : k = i₁
      · rw [hk1]; simp [rotPairMatrix, h01, h01.symm, hs]
      · simp [rotPairMatrix, hk0, hk1, h01.symm, Ne.symm hk0]
  · by_cases hi1 : i = i₁
    · rw [hi1, hsum01 _ (fun j hj0 hj1 ↦ by simp [rotPairMatrix, h01.symm, hj0, hj1])]
      by_cases hk0 : k = i₀
      · rw [hk0]; simp [rotPairMatrix, h01.symm, hs]
      · by_cases hk1 : k = i₁
        · rw [hk1]; simp [rotPairMatrix, h01.symm, hs]; norm_num
        · simp [rotPairMatrix, hk0, hk1, h01.symm, Ne.symm hk1]
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [rotPairMatrix, hi0, hi1, hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      by_cases hik : i = k
      · rw [← hik]; simp [rotPairMatrix, hi0, hi1]
      · by_cases hk0 : k = i₀ <;> by_cases hk1 : k = i₁ <;>
          simp [rotPairMatrix, hi0, hi1, hik, hk0, hk1, Ne.symm hik]

private lemma unitaryHaar_rotPair_identity {N : ℕ} {i₀ i₁ : Fin N} (h01 : i₀ ≠ i₁) :
    let A := ∫ v, ‖v.1 i₀ i₀‖ ^ 4 ∂unitaryHaarProbMeasure N
    let B := ∫ v, ‖v.1 i₀ i₀‖ ^ 2 * ‖v.1 i₁ i₀‖ ^ 2 ∂unitaryHaarProbMeasure N
    A = 2 * B := by
  intro A B
  let R : Matrix.unitaryGroup (Fin N) ℂ := ⟨rotPairMatrix i₀ i₁, rotPairMatrix_mem_unitaryGroup h01⟩
  have hR : ∀ v : Matrix.unitaryGroup (Fin N) ℂ,
      (R * v).1 i₀ i₀ = (Real.sqrt 2 : ℂ)⁻¹ * (v.1 i₀ i₀ - v.1 i₁ i₀) := fun v ↦ by
    change (rotPairMatrix i₀ i₁ * v.1) i₀ i₀ = _
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin N)))]
    · rw [Finset.sum_pair h01]; simp [rotPairMatrix, h01.symm]; ring
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [rotPairMatrix, hj.1, hj.2]
  have hnorm_diff : ∀ z₀ z₁ : ℂ, ‖z₀ - z₁‖ ^ 4 = ((‖z₀‖ ^ 4 + 2 * (‖z₀‖ ^ 2 * ‖z₁‖ ^ 2) +
      ‖z₁‖ ^ 4) - 4 * ((‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) * (starRingEnd ℂ z₀ * z₁).re)) +
      4 * ((starRingEnd ℂ z₀ * z₁).re) ^ 2 := fun z₀ z₁ ↦ by
    have hns : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [show ‖z₀ - z₁‖ ^ 4 = (‖z₀ - z₁‖ ^ 2) ^ 2 by ring, show ‖z₀‖ ^ 4 = (‖z₀‖ ^ 2) ^ 2 by ring,
      show ‖z₁‖ ^ 4 = (‖z₁‖ ^ 2) ^ 2 by ring, hns (z₀ - z₁), hns z₀, hns z₁]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hLHS : 4 * A = ∫ v, ‖v.1 i₀ i₀ - v.1 i₁ i₀‖ ^ 4 ∂unitaryHaarProbMeasure N := by
    rw [show 4 * A = ∫ v, 4 * ‖(R * v).1 i₀ i₀‖ ^ 4 ∂unitaryHaarProbMeasure N by
      rw [integral_const_mul, integral_unitaryHaar_mul_left (fun x ↦ ‖x.1 i₀ i₀‖ ^ 4) R]]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [hR v, norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; ring
  have hint04 : Integrable (fun v ↦ ‖v.1 i₀ i₀‖ ^ 4) (unitaryHaarProbMeasure N) :=
    integrable_unitary ((continuous_unitary_entry i₀ i₀).norm.pow 4)
  have hint14 : Integrable (fun v ↦ ‖v.1 i₁ i₀‖ ^ 4) (unitaryHaarProbMeasure N) :=
    integrable_unitary ((continuous_unitary_entry i₁ i₀).norm.pow 4)
  have hint01 : Integrable (fun v ↦ 2 * (‖v.1 i₀ i₀‖ ^ 2 * ‖v.1 i₁ i₀‖ ^ 2))
      (unitaryHaarProbMeasure N) := (integrable_unitary_sq_mul_sq i₀ i₁ i₀).const_mul 2
  have hintCross : Integrable (fun v ↦ 4 * ((‖v.1 i₀ i₀‖ ^ 2 + ‖v.1 i₁ i₀‖ ^ 2) *
      (starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).re)) (unitaryHaarProbMeasure N) :=
    (integrable_unitary ((((continuous_unitary_entry i₀ i₀).norm.pow 2).add
      ((continuous_unitary_entry i₁ i₀).norm.pow 2)).mul
      (Complex.continuous_re.comp (continuous_unitary_conj_mul i₀ i₁)))).const_mul 4
  have hintRe : Integrable (fun v ↦ 4 * ((starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).re) ^ 2)
      (unitaryHaarProbMeasure N) :=
    (integrable_unitary ((Complex.continuous_re.comp
      (continuous_unitary_conj_mul i₀ i₁)).pow 2)).const_mul 4
  have hintA : Integrable (fun v ↦ ‖v.1 i₀ i₀‖ ^ 4 + 2 * (‖v.1 i₀ i₀‖ ^ 2 * ‖v.1 i₁ i₀‖ ^ 2))
      (unitaryHaarProbMeasure N) := hint04.add hint01
  have hintB : Integrable (fun v ↦ ‖v.1 i₀ i₀‖ ^ 4 + 2 * (‖v.1 i₀ i₀‖ ^ 2 * ‖v.1 i₁ i₀‖ ^ 2) +
      ‖v.1 i₁ i₀‖ ^ 4) (unitaryHaarProbMeasure N) := hintA.add hint14
  have hintC : Integrable (fun v ↦ (‖v.1 i₀ i₀‖ ^ 4 + 2 * (‖v.1 i₀ i₀‖ ^ 2 * ‖v.1 i₁ i₀‖ ^ 2) +
      ‖v.1 i₁ i₀‖ ^ 4) - 4 * ((‖v.1 i₀ i₀‖ ^ 2 + ‖v.1 i₁ i₀‖ ^ 2) *
        (starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).re)) (unitaryHaarProbMeasure N) :=
    hintB.sub hintCross
  have hRHS : (∫ v, ‖v.1 i₀ i₀ - v.1 i₁ i₀‖ ^ 4 ∂unitaryHaarProbMeasure N) =
      (A + 2 * B + A) - 0 + 2 * B := by
    rw [show (fun v : Matrix.unitaryGroup (Fin N) ℂ ↦ ‖v.1 i₀ i₀ - v.1 i₁ i₀‖ ^ 4) =
        fun v ↦ ((‖v.1 i₀ i₀‖ ^ 4 + 2 * (‖v.1 i₀ i₀‖ ^ 2 * ‖v.1 i₁ i₀‖ ^ 2) + ‖v.1 i₁ i₀‖ ^ 4) -
          4 * ((‖v.1 i₀ i₀‖ ^ 2 + ‖v.1 i₁ i₀‖ ^ 2) *
            (starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).re)) +
          4 * ((starRingEnd ℂ (v.1 i₀ i₀) * v.1 i₁ i₀).re) ^ 2
        from funext fun v ↦ hnorm_diff (v.1 i₀ i₀) (v.1 i₁ i₀),
      integral_add hintC hintRe, integral_sub hintB hintCross, integral_add hintA hint14,
      integral_add hint04 hint01, integral_const_mul, integral_const_mul,
      unitaryHaar_orth_cross_eq_zero h01, mul_zero, unitaryHaar_four_re_sq_eq_two_mul h01,
      integral_unitaryHaar_fourth_const i₁ i₀ i₀ i₀]
  linarith [hLHS, hRHS]

/-- Exact Q1D coupling matrix theorem for `unitaryHaarProbMeasure N`:
$K_{ab}^{\mathrm{Q1D}} = (1 + \delta_{ab}) / (N + 1)$. -/
theorem q1d_couplingK_eq {N : ℕ} (a b : Fin N) :
    couplingK (unitaryHaarProbMeasure N) a b =
      (1 + if a = b then (1 : ℝ) else 0) / ((N : ℝ) + 1) := by
  rw [couplingK_def, integral_finsetSum _ fun α _ ↦ integrable_unitary_sq_mul_sq a b α]
  rcases Nat.eq_or_lt_of_le a.pos with hN1 | hN2
  · subst hN1; have ha : a = 0 := Subsingleton.elim a 0; have hb : b = 0 := Subsingleton.elim b 0
    subst ha hb; simp only [Fin.sum_univ_one, Nat.cast_one, ↓reduceIte]
    have hnorm : ∀ v : Matrix.unitaryGroup (Fin 1) ℂ, ‖v.1 0 0‖ ^ 2 * ‖v.1 0 0‖ ^ 2 = 1 :=
      fun v ↦ by
        have h1 := unitary_col_norm_sq_sum v 0
        rw [Fin.sum_univ_one] at h1; rw [h1, mul_one]
    simp_rw [hnorm, integral_const, smul_eq_mul, probReal_univ, mul_one]; norm_num
  · let i₁ : Fin N := if a = ⟨0, a.pos⟩ then ⟨1, hN2⟩ else ⟨0, a.pos⟩
    have h01 : a ≠ i₁ := by by_cases h0 : a = ⟨0, a.pos⟩ <;> simp [i₁, h0, Fin.ext_iff]
    set A := ∫ v, ‖v.1 a a‖ ^ 4 ∂unitaryHaarProbMeasure N
    set B := ∫ v, ‖v.1 a a‖ ^ 2 * ‖v.1 i₁ a‖ ^ 2 ∂unitaryHaarProbMeasure N
    have hAB := unitaryHaar_rotPair_identity h01; have hsum := unitaryHaar_sum_identity h01
    change (N : ℝ) * A + (N : ℝ) * ((N : ℝ) - 1) * B = 1 at hsum; change A = 2 * B at hAB
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hB : B = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
      rw [hAB, show (N : ℝ) * (2 * B) + (N : ℝ) * ((N : ℝ) - 1) * B =
        (N : ℝ) * ((N : ℝ) + 1) * B by ring] at hsum
      exact eq_div_of_mul_eq (mul_ne_zero hN0 (by positivity)) (by linarith)
    have hA : A = 2 / ((N : ℝ) * ((N : ℝ) + 1)) := by rw [hAB, hB]; ring
    by_cases hab : a = b
    · subst hab
      have hterm : ∀ α : Fin N, (∫ v, ‖v.1 a α‖ ^ 2 * ‖v.1 a α‖ ^ 2 ∂unitaryHaarProbMeasure N) =
          A := fun α ↦ by
        rw [show (fun v : Matrix.unitaryGroup (Fin N) ℂ ↦ ‖v.1 a α‖ ^ 2 * ‖v.1 a α‖ ^ 2) =
            fun v ↦ ‖v.1 a α‖ ^ 4 by ext v; ring]
        exact integral_unitaryHaar_fourth_const a α a a
      rw [Finset.sum_congr rfl fun α _ ↦ hterm α, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, hA]; simp; field_simp [hN0]; norm_num
    · have hterm : ∀ α : Fin N, (∫ v, ‖v.1 a α‖ ^ 2 * ‖v.1 b α‖ ^ 2 ∂unitaryHaarProbMeasure N) =
          B := fun α ↦ integral_unitaryHaar_offDiag_const hab h01 α a
      rw [Finset.sum_congr rfl fun α _ ↦ hterm α, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, hB]; simp [hab]; field_simp [hN0]

/-- Diagonal Q1D coupling matrix entry $K_{aa}^{\mathrm{Q1D}} = 2 / (N + 1)$. -/
theorem q1d_couplingK_diag {N : ℕ} (a : Fin N) :
    couplingK (unitaryHaarProbMeasure N) a a = 2 / ((N : ℝ) + 1) := by
  rw [q1d_couplingK_eq a a]; simp; ring

/-- Off-diagonal Q1D coupling matrix entry $K_{ab}^{\mathrm{Q1D}} = 1 / (N + 1)$ for `a ≠ b`. -/
theorem q1d_couplingK_offDiag {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    couplingK (unitaryHaarProbMeasure N) a b = 1 / ((N : ℝ) + 1) := by
  rw [q1d_couplingK_eq a b]; simp [hab]

/-- Q1D coupling ratio theorem: $\gamma_{ab}^{\mathrm{Q1D}} = 1$ for all `a ≠ b`. -/
theorem q1d_gammaCoupling_eq_one {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    gammaCouplingQ (unitaryHaarProbMeasure N) a b = 1 := by
  rw [gammaCouplingQ_def, q1d_couplingK_offDiag hab, q1d_couplingK_diag a]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN1]

/-- Diagonal value $\gamma_{aa}^{\mathrm{Q1D}} = 2$ of the ratio `2 K_{aa} / K_{aa}`. -/
theorem q1d_gammaCoupling_diag {N : ℕ} (a : Fin N) :
    gammaCouplingQ (unitaryHaarProbMeasure N) a a = 2 := by
  rw [gammaCouplingQ_def, q1d_couplingK_diag a]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN1]

/-- Specialization of `generalizedDMPKOp` to `unitaryHaarProbMeasure N`. -/
theorem generalizedDMPKOp_q1d_eq {N : ℕ} (p : (Fin N → ℝ) → ℝ) (lam : Fin N → ℝ) :
    generalizedDMPKOp (couplingK (unitaryHaarProbMeasure N))
        (gammaCouplingQ (unitaryHaarProbMeasure N)) p lam =
      (2 / ((N : ℝ) + 1)) * ∑ a : Fin N, partialDeriv a (fun y ↦ y a * (1 + y a) *
        (partialDeriv a p y - ∑ b ∈ Finset.univ.erase a, (1 / (y a - y b)) * p y)) lam := by
  rw [generalizedDMPKOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [q1d_couplingK_diag a]; congr 1; rw [partialDeriv_def, partialDeriv_def]
  congr 1; ext t; congr 2
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [q1d_gammaCoupling_eq_one (Finset.ne_of_mem_erase hb).symm]

end UnitaryHaar

end Papers.arxiv_2010_08856
