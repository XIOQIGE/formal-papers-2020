

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshihiro Kanno, "Exploiting Lagrange
   duality for topology optimization with frictionless unilateral contact", arXiv:2011.07732v1,
   https://arxiv.org/abs/2011.07732v1, DOI: https://doi.org/10.1007/s13160-019-00375-1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07732.Defs

import Papers.arxiv_2011_07732.QuadraticLagrange

/-!
# Continuum Contact Topology Optimization Duality and Sequential SOCP

This module proves complementary compliance equivalence, weak and strong Lagrange duality for
fixed-density continuum contact compliance, filtered continuum topology optimization duality, and
sequential second-order cone programming (SOCP) approximation properties for SIMP continuum
elasticity under frictionless unilateral contact.

## Main declarations

- `Papers.arxiv_2011_07732.ContinuumBody.compliance_eq_complementaryCompliance`: equivalence between
  displacement compliance and strain-displacement complementary compliance.
- `Papers.arxiv_2011_07732.ContinuumBody.compliance_le_continuumDualVal`,
  `Papers.arxiv_2011_07732.ContinuumBody.compliance_eq_continuumDualVal_of_nonempty`,
  `Papers.arxiv_2011_07732.ContinuumBody.compliance_eq_continuumDualVal`: weak and strong duality
  for fixed nonnegative element densities `ρ`, with and without explicit gap nonnegativity.
- `Papers.arxiv_2011_07732.ContinuumBody.topologyPrimalVal_le_contactTopologyVal`,
  `Papers.arxiv_2011_07732.ContinuumBody.topologyPrimalVal_eq_contactTopologyVal_of_nonempty`,
  `Papers.arxiv_2011_07732.ContinuumBody.topologyPrimalVal_eq_contactTopologyVal`: equivalence
  between the filtered SIMP topology optimization problem and the repaired dualized formulation.
- `Papers.arxiv_2011_07732.invSqrt_mul_invSqrt_eq_inv`, `Papers.arxiv_2011_07732.invSqrt_isSymm`,
  `Papers.arxiv_2011_07732.dotProduct_inv_mulVec_eq_dotProduct_invSqrt`: inverse square root
  identities for symmetric positive definite matrices.
- `Papers.arxiv_2011_07732.ContinuumBody.simpLinearizedFactor_le_rpow`,
  `Papers.arxiv_2011_07732.ContinuumBody.linearizedSOCPFeasible_iff_self`,
  `Papers.arxiv_2011_07732.ContinuumBody.contactTopologyFeasible_of_linearizedSOCPFeasible`,
  `Papers.arxiv_2011_07732.ContinuumBody.topologyPrimalVal_le_of_linearizedSOCPFeasible`,
  `Papers.arxiv_2011_07732.ContinuumBody.linearizedSOCPFeasible_iff_mem_secondOrderCone`: tangent
  minorization of the SIMP linearization, conservative feasibility, upper-bound property, and
  explicit reduction to `ProperCone.secondOrderCone`.

## Source correspondence

Anchored to Section 3 of `main.tex` (`arXiv:2011.07732v1`):
- `\eqref{eq:compliance.body}` and `\eqref{P.def.complementary.1}`:
  `Papers.arxiv_2011_07732.ContinuumBody.compliance_eq_complementaryCompliance`.
- `\label{thm:continuum.duality}` and `\eqref{P.continuum.dual.compliance.1}` (repaired):
  `Papers.arxiv_2011_07732.ContinuumBody.compliance_le_continuumDualVal`,
  `Papers.arxiv_2011_07732.ContinuumBody.compliance_eq_continuumDualVal_of_nonempty`,
  `Papers.arxiv_2011_07732.ContinuumBody.compliance_eq_continuumDualVal`.
- `\eqref{P.topology.1}` and `\eqref{P.contact.topology.2}` (repaired):
  `Papers.arxiv_2011_07732.ContinuumBody.topologyPrimalVal_le_contactTopologyVal`,
  `Papers.arxiv_2011_07732.ContinuumBody.topologyPrimalVal_eq_contactTopologyVal_of_nonempty`,
  `Papers.arxiv_2011_07732.ContinuumBody.topologyPrimalVal_eq_contactTopologyVal`.
- Sequential `\mathcal{K}^7` SOCP linearization:
  `Papers.arxiv_2011_07732.invSqrt_mul_invSqrt_eq_inv`, `Papers.arxiv_2011_07732.invSqrt_isSymm`,
  `Papers.arxiv_2011_07732.dotProduct_inv_mulVec_eq_dotProduct_invSqrt`,
  `Papers.arxiv_2011_07732.ContinuumBody.simpLinearizedFactor_le_rpow`,
  `Papers.arxiv_2011_07732.ContinuumBody.linearizedSOCPFeasible_iff_self`,
  `Papers.arxiv_2011_07732.ContinuumBody.contactTopologyFeasible_of_linearizedSOCPFeasible`,
  `Papers.arxiv_2011_07732.ContinuumBody.topologyPrimalVal_le_of_linearizedSOCPFeasible`,
  `Papers.arxiv_2011_07732.ContinuumBody.linearizedSOCPFeasible_iff_mem_secondOrderCone`.

## Formalization notes

Dual and topology duality theorems target the repaired predicates
`Papers.arxiv_2011_07732.ContinuumBody.ContinuumDualFeasible` and
`Papers.arxiv_2011_07732.ContinuumBody.ContactTopologyFeasible` (including `∀ e, 0 ≤ w e` so
vanishing densities `ρ e = 0` cannot send `w e → -∞`).
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2011_07732

section InvSqrtHelpers

/-- The inverse square root `Q.invSqrt` of a symmetric positive definite matrix `Q` squares to
`Q⁻¹`. -/
theorem invSqrt_mul_invSqrt_eq_inv {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix.PosDefMatrix n) :
    (Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ) = (Q : Matrix n n ℝ)⁻¹ := by
  have hmul :
      (Q : Matrix n n ℝ) * ((Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)) = 1 := by
    calc
      (Q : Matrix n n ℝ) * ((Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ))
          = ((Q.sqrt : Matrix n n ℝ) * (Q.sqrt : Matrix n n ℝ)) *
              ((Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)) := by
            rw [Q.sqrt_mul_sqrt]
      _ = (Q.sqrt : Matrix n n ℝ) *
            (((Q.sqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)) *
              (Q.invSqrt : Matrix n n ℝ)) := by
            simp only [Matrix.mul_assoc]
      _ = (Q.sqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ) := by
            conv_lhs => rw [Q.sqrt_mul_invSqrt, Matrix.one_mul]
      _ = 1 := Q.sqrt_mul_invSqrt
  exact (Matrix.inv_eq_right_inv hmul).symm

/-- The inverse square root `Q.invSqrt` of a symmetric positive definite matrix `Q` is symmetric.
-/
theorem invSqrt_isSymm {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix.PosDefMatrix n) :
    (Q.invSqrt : Matrix n n ℝ).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp Q.invSqrt.prop.isHermitian

/-- Quadratic form identity `s ⬝ᵥ (Q⁻¹ *ᵥ s) = (Q.invSqrt *ᵥ s) ⬝ᵥ (Q.invSqrt *ᵥ s)` for a
symmetric positive definite matrix `Q`. -/
theorem dotProduct_inv_mulVec_eq_dotProduct_invSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix.PosDefMatrix n) (s : n → ℝ) :
    s ⬝ᵥ ((Q : Matrix n n ℝ)⁻¹ *ᵥ s) =
      ((Q.invSqrt : Matrix n n ℝ) *ᵥ s) ⬝ᵥ ((Q.invSqrt : Matrix n n ℝ) *ᵥ s) := by
  rw [← invSqrt_mul_invSqrt_eq_inv Q, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (invSqrt_isSymm Q).eq]

end InvSqrtHelpers

namespace ContinuumBody

section ContinuumDuality

variable {M Nbar Didx Cidx : Type*} (B : ContinuumBody M Nbar Didx Cidx)

private lemma rho_nonneg_of_primalFeasible [Fintype M] (F : DensityFilter M)
    (hF : ∀ i j, 0 ≤ F.mat i j) {v : ℝ} {ρ x : M → ℝ} (hprim : F.PrimalFeasible v ρ x) :
    ∀ e, 0 ≤ ρ e := by
  rcases F.primalFeasible_iff.mp hprim with ⟨rfl, hx, -⟩
  exact F.apply_nonneg hF fun i ↦ (hx i).1

private lemma stiffness_eq_blockStiffness [Fintype M] (ρ : M → ℝ) :
    B.stiffness ρ =
      blockStiffness B.strainMat (fun _ : M ↦ (B.kappa : Matrix (Fin 5) (Fin 5) ℝ))
        (fun e ↦ ρ e ^ B.penalPower) := by
  rw [B.stiffness_def, blockStiffness_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [B.elemStiffness_def]

private lemma compliance_eq_blockComplianceVal [Fintype M] [Fintype Nbar] (ρ : M → ℝ) :
    B.compliance ρ =
      blockComplianceVal B.strainMat (fun _ : M ↦ (B.kappa : Matrix (Fin 5) (Fin 5) ℝ))
        B.dirichletMat B.contactNormal B.gap B.load (fun e ↦ ρ e ^ B.penalPower) := by
  refine le_antisymm ?_ ?_
  · rw [B.compliance_le_iff]
    intro u hu
    rw [B.admissibleDisp_iff] at hu
    rw [B.complianceObj_def, B.stiffness_eq_blockStiffness]
    exact le_blockComplianceVal hu.1 hu.2
  · rw [blockComplianceVal_le_iff]
    intro u hD hC
    rw [← B.stiffness_eq_blockStiffness, ← B.complianceObj_def]
    exact B.le_compliance_of_admissible (B.admissibleDisp_iff.mpr ⟨hD, hC⟩)

private lemma continuumDualVal_eq_blockDualVal [Fintype M] [Fintype Didx] [Fintype Cidx]
    (ρ : M → ℝ) :
    B.continuumDualVal ρ =
      blockDualVal B.strainMat (fun _ : M ↦ (B.kappa : Matrix (Fin 5) (Fin 5) ℝ))
        B.dirichletMat B.contactNormal B.gap B.load (fun e ↦ ρ e ^ B.penalPower) := by
  refine le_antisymm ?_ ?_
  · rw [le_blockDualVal_iff]
    intro w s t r hd
    rw [blockDualFeasible_iff, ← B.continuumDualFeasible_iff] at hd
    rw [← B.continuumDualObj_def]
    exact B.continuumDualVal_le_of_feasible hd
  · rw [B.le_continuumDualVal_iff]
    intro w s t r hd
    rw [B.continuumDualFeasible_iff, ← blockDualFeasible_iff] at hd
    rw [B.continuumDualObj_def]
    exact blockDualVal_le_of_feasible hd

/-- Equivalence between continuum displacement compliance and strain-displacement complementary
compliance. -/
theorem compliance_eq_complementaryCompliance [Fintype M] [Fintype Nbar] (ρ : M → ℝ) :
    B.compliance ρ = B.complementaryCompliance ρ := by
  have hobj (u : Nbar → ℝ) {c : M → Fin 5 → ℝ} (hc : ∀ e, c e = (B.strainMat e)ᵀ *ᵥ u) :
      B.complementaryObj ρ u c = B.complianceObj ρ u := by
    rw [B.complementaryObj_def, B.complianceObj_def, B.dotProduct_stiffness_mulVec]
    simp_rw [hc]
  refine le_antisymm ?_ ?_
  · rw [B.compliance_le_iff]
    intro u hu
    rw [← hobj u (c := fun e ↦ (B.strainMat e)ᵀ *ᵥ u) (fun _ ↦ rfl)]
    exact B.le_complementaryCompliance_of_feasible (fun _ ↦ rfl) hu
  · rw [B.complementaryCompliance_le_iff]
    intro u c hc hu
    rw [hobj u hc]
    exact B.le_compliance_of_admissible hu

/-- Unconditional weak Lagrange duality `B.compliance ρ ≤ B.continuumDualVal ρ` for every
nonnegative element density vector `ρ`. -/
theorem compliance_le_continuumDualVal [Fintype M] [Fintype Nbar] [Fintype Didx] [Fintype Cidx]
    {ρ : M → ℝ} (hρ : ∀ e, 0 ≤ ρ e) :
    B.compliance ρ ≤ B.continuumDualVal ρ := by
  rw [B.compliance_eq_blockComplianceVal, B.continuumDualVal_eq_blockDualVal]
  exact blockComplianceVal_le_blockDualVal B.strainMat
    (fun _ : M ↦ (B.kappa : Matrix (Fin 5) (Fin 5) ℝ))
    B.dirichletMat B.contactNormal B.gap B.load (fun e ↦ ρ e ^ B.penalPower)
    (fun _ ↦ B.kappa.prop) (fun e ↦ Real.rpow_nonneg (hρ e) B.penalPower)

/-- Strong Lagrange duality `B.compliance ρ = B.continuumDualVal ρ` for every nonnegative element
density vector `ρ`, assuming the admissible displacement set is nonempty. -/
theorem compliance_eq_continuumDualVal_of_nonempty
    [Fintype M] [Fintype Nbar] [Fintype Didx] [Fintype Cidx]
    (hfeas : ∃ u, B.AdmissibleDisp u) {ρ : M → ℝ} (hρ : ∀ e, 0 ≤ ρ e) :
    B.compliance ρ = B.continuumDualVal ρ := by
  obtain ⟨u, hu⟩ := hfeas
  rw [B.admissibleDisp_iff] at hu
  rw [B.compliance_eq_blockComplianceVal, B.continuumDualVal_eq_blockDualVal]
  exact blockComplianceVal_eq_blockDualVal B.strainMat
    (fun _ : M ↦ (B.kappa : Matrix (Fin 5) (Fin 5) ℝ))
    B.dirichletMat B.contactNormal B.gap B.load (fun e ↦ ρ e ^ B.penalPower)
    (fun _ ↦ B.kappa.prop) (fun e ↦ Real.rpow_nonneg (hρ e) B.penalPower) ⟨u, hu⟩

/-- Strong Lagrange duality `B.compliance ρ = B.continuumDualVal ρ` for every nonnegative element
density vector `ρ` whenever all initial contact gaps satisfy `0 ≤ B.gap j`. -/
theorem compliance_eq_continuumDualVal [Fintype M] [Fintype Nbar] [Fintype Didx] [Fintype Cidx]
    (hg : ∀ j, 0 ≤ B.gap j) {ρ : M → ℝ} (hρ : ∀ e, 0 ≤ ρ e) :
    B.compliance ρ = B.continuumDualVal ρ :=
  B.compliance_eq_continuumDualVal_of_nonempty ⟨0, B.admissibleDisp_zero hg⟩ hρ

/-- Weak duality between the filtered continuum topology optimization problem and the repaired
dualized formulation for any entrywise nonnegative density filter `F`. -/
theorem topologyPrimalVal_le_contactTopologyVal
    [Fintype M] [Fintype Nbar] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (hF : ∀ i j, 0 ≤ F.mat i j) (v : ℝ) :
    B.topologyPrimalVal F v ≤ B.contactTopologyVal F v := by
  rw [B.le_contactTopologyVal_iff]
  intro ρ x w s t r hd
  rcases B.contactTopologyFeasible_iff.mp hd with ⟨hdual, hprim⟩
  have hρ : ∀ e, 0 ≤ ρ e := rho_nonneg_of_primalFeasible F hF hprim
  exact (B.topologyPrimalVal_le_of_feasible hprim).trans
    ((B.compliance_le_continuumDualVal hρ).trans (B.continuumDualVal_le_of_feasible hdual))

/-- Equivalence between the filtered continuum topology optimization problem and the repaired
dualized formulation for any entrywise nonnegative density filter `F`, assuming the admissible
displacement set is nonempty. -/
theorem topologyPrimalVal_eq_contactTopologyVal_of_nonempty
    [Fintype M] [Fintype Nbar] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (hF : ∀ i j, 0 ≤ F.mat i j)
    (hfeas : ∃ u, B.AdmissibleDisp u) (v : ℝ) :
    B.topologyPrimalVal F v = B.contactTopologyVal F v := by
  refine le_antisymm (B.topologyPrimalVal_le_contactTopologyVal F hF v) ?_
  rw [B.le_topologyPrimalVal_iff]
  intro ρ x hprim
  have hρ : ∀ e, 0 ≤ ρ e := rho_nonneg_of_primalFeasible F hF hprim
  rw [B.compliance_eq_continuumDualVal_of_nonempty hfeas hρ, B.le_continuumDualVal_iff]
  intro w s t r hdual
  exact B.contactTopologyVal_le_of_feasible (B.contactTopologyFeasible_iff.mpr ⟨hdual, hprim⟩)

/-- Equivalence between the filtered continuum topology optimization problem and the repaired
dualized formulation for any entrywise nonnegative density filter `F` whenever all initial
contact gaps satisfy `0 ≤ B.gap j`. -/
theorem topologyPrimalVal_eq_contactTopologyVal
    [Fintype M] [Fintype Nbar] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (hF : ∀ i j, 0 ≤ F.mat i j) (hg : ∀ j, 0 ≤ B.gap j) (v : ℝ) :
    B.topologyPrimalVal F v = B.contactTopologyVal F v :=
  B.topologyPrimalVal_eq_contactTopologyVal_of_nonempty F hF ⟨0, B.admissibleDisp_zero hg⟩ v

end ContinuumDuality

section SequentialSOCP

variable {M Nbar Didx Cidx : Type*} (B : ContinuumBody M Nbar Didx Cidx)

/-- First-order tangent minorization `simpLinearizedFactor p ρk ρ ≤ ρ ^ p` for `1 < p` and
nonnegative densities `0 ≤ ρk` and `0 ≤ ρ`. -/
theorem simpLinearizedFactor_le_rpow {p ρk ρ : ℝ} (hp : 1 < p) (hρk : 0 ≤ ρk) (hρ : 0 ≤ ρ) :
    simpLinearizedFactor p ρk ρ ≤ ρ ^ p := by
  rw [simpLinearizedFactor_def]
  rcases eq_or_lt_of_le hρk with rfl | hρk_pos
  · have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    rw [Real.zero_rpow hp1, Real.zero_rpow hp0]
    simp only [mul_zero, zero_mul, add_zero]
    exact Real.rpow_nonneg hρ p
  · have hs : -1 ≤ ρ / ρk - 1 := by
      have hdiv : 0 ≤ ρ / ρk := div_nonneg hρ hρk_pos.le
      linarith
    have hbern : 1 + p * (ρ / ρk - 1) ≤ (1 + (ρ / ρk - 1)) ^ p :=
      one_add_mul_self_le_rpow_one_add hs hp.le
    have hbern' : 1 + p * (ρ / ρk - 1) ≤ (ρ / ρk) ^ p := by
      simpa only [add_sub_cancel] using hbern
    have hmul := mul_le_mul_of_nonneg_left hbern' (Real.rpow_nonneg hρk_pos.le p)
    have hsub : ρk ^ (p - 1) = ρk ^ p / ρk := by
      simpa only [Real.rpow_one] using Real.rpow_sub hρk_pos p 1
    have hLHS : p * ρk ^ (p - 1) * ρ + (1 - p) * ρk ^ p = ρk ^ p * (1 + p * (ρ / ρk - 1)) := by
      rw [hsub]
      field_simp [hρk_pos.ne']
      ring
    have hRHS : ρk ^ p * (ρ / ρk) ^ p = ρ ^ p := by
      rw [← Real.mul_rpow hρk_pos.le (div_nonneg hρ hρk_pos.le), mul_div_cancel₀ ρ hρk_pos.ne']
    linarith [hmul]

/-- At the expansion point `ρk = ρ`, sequential SOCP feasibility coincides with exact contact
topology optimization feasibility for any entrywise nonnegative filter `F` and `B.penalPower ≠ 0`.
-/
theorem linearizedSOCPFeasible_iff_self [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (hF : ∀ i j, 0 ≤ F.mat i j) (hp : B.penalPower ≠ 0)
    {v : ℝ} {ρ x w : M → ℝ} {s : M → Fin 5 → ℝ} {t : Didx → ℝ} {r : Cidx → ℝ} :
    B.LinearizedSOCPFeasible F v ρ ρ x w s t r ↔ B.ContactTopologyFeasible F v ρ x w s t r := by
  rw [B.linearizedSOCPFeasible_iff, B.contactTopologyFeasible_iff, B.continuumDualFeasible_iff]
  constructor
  · rintro ⟨hcone, hbal, hr, hprim⟩
    have hρ : ∀ e, 0 ≤ ρ e := rho_nonneg_of_primalFeasible F hF hprim
    refine ⟨⟨fun e ↦ ?_, fun e ↦ ?_, hbal, hr⟩, hprim⟩
    · have hce := hcone e
      rw [simpLinearizedFactor_self hp (hρ e), isRotatedSOC_iff] at hce
      exact hce.2.1
    · have hce := hcone e
      rw [simpLinearizedFactor_self hp (hρ e), isRotatedSOC_iff,
        ← dotProduct_inv_mulVec_eq_dotProduct_invSqrt] at hce
      exact hce.1
  · rintro ⟨⟨hw, hquad, hbal, hr⟩, hprim⟩
    have hρ : ∀ e, 0 ≤ ρ e := rho_nonneg_of_primalFeasible F hF hprim
    refine ⟨fun e ↦ ?_, hbal, hr, hprim⟩
    rw [simpLinearizedFactor_self hp (hρ e), isRotatedSOC_iff,
      ← dotProduct_inv_mulVec_eq_dotProduct_invSqrt]
    exact ⟨hquad e, hw e, Real.rpow_nonneg (hρ e) B.penalPower⟩

/-- Conservative inner-approximation property: for `1 < B.penalPower`, entrywise nonnegative
filter `F`, and nonnegative incumbent `ρk`, every feasible point of the linearized SOCP subproblem
is feasible for the exact contact topology optimization problem. -/
theorem contactTopologyFeasible_of_linearizedSOCPFeasible
    [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (hF : ∀ i j, 0 ≤ F.mat i j) (hp : 1 < B.penalPower)
    {v : ℝ} {ρk ρ x w : M → ℝ} {s : M → Fin 5 → ℝ} {t : Didx → ℝ} {r : Cidx → ℝ}
    (hρk : ∀ e, 0 ≤ ρk e) (hlin : B.LinearizedSOCPFeasible F v ρk ρ x w s t r) :
    B.ContactTopologyFeasible F v ρ x w s t r := by
  rcases B.linearizedSOCPFeasible_iff.mp hlin with ⟨hcone, hbal, hr, hprim⟩
  have hρ : ∀ e, 0 ≤ ρ e := rho_nonneg_of_primalFeasible F hF hprim
  rw [B.contactTopologyFeasible_iff, B.continuumDualFeasible_iff]
  refine ⟨⟨fun e ↦ (isRotatedSOC_iff.mp (hcone e)).2.1, fun e ↦ ?_, hbal, hr⟩, hprim⟩
  obtain ⟨hle, hw, -⟩ := isRotatedSOC_iff.mp (hcone e)
  rw [← dotProduct_inv_mulVec_eq_dotProduct_invSqrt] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left
    (simpLinearizedFactor_le_rpow hp (hρk e) (hρ e)) hw)

/-- Any feasible solution of the linearized SOCP subproblem (with `1 < B.penalPower`, entrywise
nonnegative filter `F`, and `0 ≤ ρk`) yields a valid upper bound on the primal filtered topology
optimization value. -/
theorem topologyPrimalVal_le_of_linearizedSOCPFeasible
    [Fintype M] [Fintype Nbar] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) (hF : ∀ i j, 0 ≤ F.mat i j) (hp : 1 < B.penalPower)
    {v : ℝ} {ρk ρ x w : M → ℝ} {s : M → Fin 5 → ℝ} {t : Didx → ℝ} {r : Cidx → ℝ}
    (hρk : ∀ e, 0 ≤ ρk e) (hlin : B.LinearizedSOCPFeasible F v ρk ρ x w s t r) :
    B.topologyPrimalVal F v ≤ (B.continuumDualObj w r : EReal) :=
  (B.topologyPrimalVal_le_contactTopologyVal F hF v).trans
    (B.contactTopologyVal_le_of_feasible
      (B.contactTopologyFeasible_of_linearizedSOCPFeasible F hF hp hρk hlin))

/-- Explicit Lorentz second-order cone reformulation of `ContinuumBody.LinearizedSOCPFeasible` via
`ProperCone.secondOrderCone`. -/
theorem linearizedSOCPFeasible_iff_mem_secondOrderCone
    [Fintype M] [Fintype Didx] [Fintype Cidx]
    (F : DensityFilter M) {v : ℝ} {ρk ρ x w : M → ℝ} {s : M → Fin 5 → ℝ}
    {t : Didx → ℝ} {r : Cidx → ℝ} :
    B.LinearizedSOCPFeasible F v ρk ρ x w s t r ↔
      (∀ e, WithLp.toLp 2
          (w e + simpLinearizedFactor B.penalPower (ρk e) (ρ e),
            WithLp.toLp 2 (w e - simpLinearizedFactor B.penalPower (ρk e) (ρ e),
              (2 : ℝ) • (WithLp.toLp 2
                ((B.kappa.invSqrt : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ s e) :
                  EuclideanSpace ℝ (Fin 5)))) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 5)))) ∧
      (∑ e : M, B.strainMat e *ᵥ s e =
        B.load + B.dirichletMatᵀ *ᵥ t + B.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0) ∧
      F.PrimalFeasible v ρ x := by
  simp only [B.linearizedSOCPFeasible_iff, isRotatedSOC_iff_mem_secondOrderCone]

end SequentialSOCP

end ContinuumBody

end Papers.arxiv_2011_07732

end

end
