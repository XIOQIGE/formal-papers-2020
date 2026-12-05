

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

public import Papers.arxiv_2011_07732.ContinuumDuality
public import Papers.arxiv_2011_07732.TrussPerturbation

/-!
# Counterexamples and Active-Contact Witnesses

Concrete, non-degenerate finite-element and truss witnesses establishing:

1. **Truss erratum counterexample (`trussErratumWitness`)**: satisfies every standing and local
   hypothesis while demonstrating that omitting `0 ≤ w_e` sends both the unguarded truss dual
   compliance problem and the unguarded truss SOCP problem to `⊥` when a member area vanishes
   (`x_1 = 0`), whereas primal compliance, primal optimal value, and the repaired formulations
   all equal `1`.
2. **Continuum erratum counterexample (`continuumErratumBody`, `continuumIdFilter`)**: a 2-element,
   6-DOF continuum body with non-identity `5 × 5` positive definite constitutive tensor `κ`, SIMP
   power `3`, Dirichlet support, and unilateral contact gap, demonstrating that omitting `0 ≤ w_e`
   sends both the unguarded continuum dual compliance problem and the unguarded filtered topology
   problem to `⊥` when `ρ_1 = 0`.
3. **Active-contact truss witness (`activeContactTruss`)**: positive initial gap `g_0 = 1 / 2` with
   downward load activating unilateral contact (`r_0 = -3 / 2 < 0`), jointly inhabiting all
   standing hypotheses and achieving exact equality across all five reformulations at `7 / 4`.
4. **Active-contact continuum and sequential SOCP witness (`activeContactBody`)**: a 2-element,
   6-DOF SIMP continuum body with active unilateral contact (`r_0 = -3 / 2 < 0`), exact
   fixed-density duality at `7 / 4`, and an explicit feasible point for both the linearized
   sequential SOCP subproblem and the exact contact topology optimization problem.

## Main declarations

- `Papers.arxiv_2011_07732.trussErratumWitness`,
  `Papers.arxiv_2011_07732.trussErratumWitness_standing`,
  `Papers.arxiv_2011_07732.trussErratumWitness_compliance_eq_one`,
  `Papers.arxiv_2011_07732.trussErratumWitness_unguardedDual_eq_bot`,
  `Papers.arxiv_2011_07732.trussErratumWitness_designPrimalVal_eq_one`,
  `Papers.arxiv_2011_07732.trussErratumWitness_unguardedSOCP_eq_bot`.
- `Papers.arxiv_2011_07732.continuumErratumBody`, `Papers.arxiv_2011_07732.continuumIdFilter`,
  `Papers.arxiv_2011_07732.continuumErratumBody_standing`,
  `Papers.arxiv_2011_07732.continuumErratumBody_compliance_eq_two`,
  `Papers.arxiv_2011_07732.continuumErratumBody_unguardedDual_eq_bot`,
  `Papers.arxiv_2011_07732.continuumErratumBody_unguardedTopology_eq_bot`.
- `Papers.arxiv_2011_07732.activeContactTruss`,
  `Papers.arxiv_2011_07732.activeContactTruss_standing`,
  `Papers.arxiv_2011_07732.activeContactTruss_all_eq_seven_fourths`,
  `Papers.arxiv_2011_07732.activeContactTruss_socp_optimal_witness`.
- `Papers.arxiv_2011_07732.activeContactBody`, `Papers.arxiv_2011_07732.activeContactBody_standing`,
  `Papers.arxiv_2011_07732.activeContactBody_compliance_and_dual_eq`,
  `Papers.arxiv_2011_07732.activeContactBody_linearizedSOCP_witness`.

## Source correspondence

Witnesses and counterexamples for `main.tex` (`arXiv:2011.07732v1`):
- `\label{thm:truss.duality}`, `\eqref{P.truss.SOCP.1}`: `trussErratumWitness_*`,
  `activeContactTruss_*`.
- `\label{thm:continuum.duality}`, `\eqref{P.continuum.dual.compliance.1}`,
  `\eqref{P.contact.topology.2}`, and Section 3 sequential SOCP linearization:
  `continuumErratumBody_*`, `activeContactBody_*`.

## Formalization notes

Without explicit nonnegativity `0 ≤ w_e` on the auxiliary compliance variables `w_e`, vanishing
member area `x_e = 0` or vanishing physical density `ρ_e = 0` leaves `w_e` unconstrained from
below in `w_e x_e ≥ (l_e / E) q_e^2` or `w_e ρ_e^p ≥ s_eᵀ κ⁻¹ s_e`, driving the infimum to
`-∞` (`⊥` in `EReal`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2011_07732

/-! ### Shared Helpers for Witness Constructions -/

section Helpers

private lemma eq_bot_of_forall_le_coe {a : EReal} (h : ∀ M : ℝ, a ≤ (M : EReal)) : a = ⊥ := by
  induction a with
  | bot => rfl
  | coe r =>
    have h1 := EReal.coe_le_coe_iff.mp (h (r - 1))
    linarith
  | top =>
    have h0 := h 0
    simp at h0

private lemma twoBarTruss_contactNormal_unit {T : ContactTruss (Fin 2) (Fin 2) (Fin 1)}
    (hCn : T.contactNormal = Matrix.of (fun _ j ↦ if j = 1 then 1 else 0)) (j : Fin 1) :
    T.contactNormal j ⬝ᵥ T.contactNormal j = 1 := by
  rw [Fin.eq_zero j, hCn]
  simp [dotProduct]

private lemma twoBarTruss_compatElongation_zero {T : ContactTruss (Fin 2) (Fin 2) (Fin 1)}
    (hb : T.compatVec = fun e i ↦ if e = i then 1 else 0) (u : Fin 2 → ℝ) :
    T.compatElongation u 0 = u 0 ∧ T.compatElongation u 1 = u 1 := by
  simp [ContactTruss.compatElongation_apply, hb, dotProduct]

private lemma twoBarTruss_complianceObj_eq {T : ContactTruss (Fin 2) (Fin 2) (Fin 1)}
    (hE : T.youngsModulus = 1) (hl : T.length = ![1, 1])
    (hb : T.compatVec = fun e i ↦ if e = i then 1 else 0) (x u : Fin 2 → ℝ) :
    T.complianceObj x u = 2 * (T.load ⬝ᵥ u) - (x 0 * u 0 ^ 2 + x 1 * u 1 ^ 2) := by
  rw [T.complianceObj_def, T.dotProduct_stiffness_mulVec, Fin.sum_univ_two]
  have hel := twoBarTruss_compatElongation_zero hb u
  rw [hel.1, hel.2, hE, hl]
  simp

private lemma twoBarTruss_posDef_ones {T : ContactTruss (Fin 2) (Fin 2) (Fin 1)}
    (hE : T.youngsModulus = 1) (hl : T.length = ![1, 1])
    (hb : T.compatVec = fun e i ↦ if e = i then 1 else 0) :
    (T.stiffness (fun _ ↦ 1)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (T.isSymm_stiffness _)) fun u hu ↦ ?_
  simp only [star_trivial]
  rw [T.dotProduct_stiffness_mulVec, Fin.sum_univ_two]
  have hel := twoBarTruss_compatElongation_zero hb u
  rw [hel.1, hel.2, hE, hl]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one, mul_one, one_mul]
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    ext i
    fin_cases i <;> simp [h.1, h.2]
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

private lemma diagKappa_inv_mulVec {Q : Matrix.PosDefMatrix (Fin 5)}
    (hQ : (Q : Matrix (Fin 5) (Fin 5) ℝ) = Matrix.diagonal ![2, 1, 1, 1, 1])
    {s v : Fin 5 → ℝ} (hv : Matrix.diagonal ![2, 1, 1, 1, 1] *ᵥ v = s) :
    (Q : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ *ᵥ s = v := by
  have hdet : IsUnit (Q : Matrix (Fin 5) (Fin 5) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp Q.prop.isUnit
  have hv' : (Q : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ v = s := by rwa [hQ]
  calc
    (Q : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ *ᵥ s
        = (Q : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ *ᵥ ((Q : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ v) := by
          rw [hv']
    _ = ((Q : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ * (Q : Matrix (Fin 5) (Fin 5) ℝ)) *ᵥ v :=
          Matrix.mulVec_mulVec _ _ _
    _ = v := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma sixDof_strainMat0_mulVec (s : Fin 5 → ℝ) :
    Matrix.of (fun (i : Fin 6) (j : Fin 5) ↦ if i.1 = j.1 + 1 then (1 : ℝ) else 0) *ᵥ s =
      ![0, s 0, s 1, s 2, s 3, s 4] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_five]

private lemma sixDof_strainMat1_mulVec (s : Fin 5 → ℝ) :
    Matrix.of (fun (i : Fin 6) (j : Fin 5) ↦ if i.1 = j.1 then (1 : ℝ) else 0) *ᵥ s =
      ![s 0, s 1, s 2, s 3, s 4, 0] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_five]

private lemma sixDof_strainMat0_transpose_mulVec (u : Fin 6 → ℝ) :
    (Matrix.of (fun (i : Fin 6) (j : Fin 5) ↦ if i.1 = j.1 + 1 then (1 : ℝ) else 0))ᵀ *ᵥ u =
      ![u 1, u 2, u 3, u 4, u 5] := by
  ext j
  fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_six]

private lemma sixDof_strainMat1_transpose_mulVec (u : Fin 6 → ℝ) :
    (Matrix.of (fun (i : Fin 6) (j : Fin 5) ↦ if i.1 = j.1 then (1 : ℝ) else 0))ᵀ *ᵥ u =
      ![u 0, u 1, u 2, u 3, u 4] := by
  ext j
  fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_six]

private lemma sixDofBody_contactNormal_unit {B : ContinuumBody (Fin 2) (Fin 6) (Fin 1) (Fin 1)}
    (hCn : B.contactNormal = Matrix.of (fun _ j ↦ if j = 5 then 1 else 0)) (j : Fin 1) :
    B.contactNormal j ⬝ᵥ B.contactNormal j = 1 := by
  rw [Fin.eq_zero j, hCn]
  simp [dotProduct]

private lemma sixDofBody_posDef_ones {B : ContinuumBody (Fin 2) (Fin 6) (Fin 1) (Fin 1)}
    (hB0 : B.strainMat 0 =
      Matrix.of (fun (i : Fin 6) (j : Fin 5) ↦ if i.1 = j.1 + 1 then (1 : ℝ) else 0))
    (hB1 : B.strainMat 1 =
      Matrix.of (fun (i : Fin 6) (j : Fin 5) ↦ if i.1 = j.1 then (1 : ℝ) else 0)) :
    (B.stiffness (fun _ ↦ 1)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (B.isSymm_stiffness _)) fun u hu ↦ ?_
  simp only [star_trivial]
  rw [B.dotProduct_stiffness_mulVec, Fin.sum_univ_two]
  let c0 : Fin 5 → ℝ := (B.strainMat 0)ᵀ *ᵥ u
  let c1 : Fin 5 → ℝ := (B.strainMat 1)ᵀ *ᵥ u
  have hc0_eq : c0 = ![u 1, u 2, u 3, u 4, u 5] := by
    change (B.strainMat 0)ᵀ *ᵥ u = _
    rw [hB0, sixDof_strainMat0_transpose_mulVec]
  have hc1_eq : c1 = ![u 0, u 1, u 2, u 3, u 4] := by
    change (B.strainMat 1)ᵀ *ᵥ u = _
    rw [hB1, sixDof_strainMat1_transpose_mulVec]
  have hc0_nn : 0 ≤ c0 ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ c0) := by
    simpa only [star_trivial] using B.kappa.prop.posSemidef.dotProduct_mulVec_nonneg c0
  have hc1_nn : 0 ≤ c1 ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ c1) := by
    simpa only [star_trivial] using B.kappa.prop.posSemidef.dotProduct_mulVec_nonneg c1
  simp only [Fin.isValue, Real.one_rpow, one_mul]
  change 0 < c0 ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ c0) +
    c1 ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ c1)
  have hc_ne : c0 ≠ 0 ∨ c1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    have h0 : c0 = 0 := h.1
    have h1 : c1 = 0 := h.2
    rw [hc0_eq] at h0
    rw [hc1_eq] at h1
    ext i
    fin_cases i
    · simpa using congrFun h1 0
    · simpa using congrFun h0 0
    · simpa using congrFun h0 1
    · simpa using congrFun h0 2
    · simpa using congrFun h0 3
    · simpa using congrFun h0 4
  rcases hc_ne with hc0 | hc1
  · have hpos0 : 0 < c0 ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ c0) := by
      simpa only [star_trivial] using B.kappa.prop.dotProduct_mulVec_pos hc0
    exact add_pos_of_pos_of_nonneg hpos0 hc1_nn
  · have hpos1 : 0 < c1 ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ c1) := by
      simpa only [star_trivial] using B.kappa.prop.dotProduct_mulVec_pos hc1
    exact add_pos_of_nonneg_of_pos hc0_nn hpos1

private lemma sixDofBody_strainQuad_zero {B : ContinuumBody (Fin 2) (Fin 6) (Fin 1) (Fin 1)}
    (hκ : (B.kappa : Matrix (Fin 5) (Fin 5) ℝ) = Matrix.diagonal ![2, 1, 1, 1, 1])
    (hB0 : B.strainMat 0 =
      Matrix.of (fun (i : Fin 6) (j : Fin 5) ↦ if i.1 = j.1 + 1 then (1 : ℝ) else 0))
    (u : Fin 6 → ℝ) :
    ((B.strainMat 0)ᵀ *ᵥ u) ⬝ᵥ ((B.kappa : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ ((B.strainMat 0)ᵀ *ᵥ u)) =
      2 * u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2 := by
  rw [hκ, hB0, sixDof_strainMat0_transpose_mulVec]
  simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end Helpers

/-! ### 1. Truss Erratum Counterexample -/

section TrussErratum

/-- Two-bar, two-DOF truss witness demonstrating unboundedness (`⊥`) of the unguarded truss dual
compliance and SOCP problems when member `1` vanishes (`x 1 = 0`). -/
def trussErratumWitness : ContactTruss (Fin 2) (Fin 2) (Fin 1) where
  youngsModulus := 1
  length := ![1, 1]
  compatVec := fun e i ↦ if e = i then 1 else 0
  contactNormal := Matrix.of (fun _ j ↦ if j = 1 then 1 else 0)
  gap := ![1]
  load := ![1, 0]

/-- All standing hypotheses hold for `trussErratumWitness`, and `![1, 0]` is design feasible for
volume bound `1`. -/
theorem trussErratumWitness_standing :
    0 < trussErratumWitness.youngsModulus ∧
      (∀ e, 0 < trussErratumWitness.length e) ∧
      (∀ j, 0 ≤ trussErratumWitness.gap j) ∧
      (∀ j, trussErratumWitness.contactNormal j ⬝ᵥ trussErratumWitness.contactNormal j = 1) ∧
      (trussErratumWitness.stiffness (fun _ ↦ 1)).PosDef ∧
      trussErratumWitness.load ≠ 0 ∧
      trussErratumWitness.DesignFeasible 1 ![1, 0] := by
  refine ⟨by simp [trussErratumWitness], fun e ↦ by fin_cases e <;> simp [trussErratumWitness],
    fun j ↦ by rw [Fin.eq_zero j]; simp [trussErratumWitness],
    twoBarTruss_contactNormal_unit rfl,
    twoBarTruss_posDef_ones rfl rfl rfl, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [trussErratumWitness] at h0
  · rw [trussErratumWitness.designFeasible_iff]
    refine ⟨fun e ↦ by fin_cases e <;> norm_num, ?_⟩
    simp [trussErratumWitness, dotProduct]

private lemma trussErratumWitness_complianceObj_eq (x u : Fin 2 → ℝ) :
    trussErratumWitness.complianceObj x u = 2 * u 0 - (x 0 * u 0 ^ 2 + x 1 * u 1 ^ 2) := by
  rw [twoBarTruss_complianceObj_eq rfl rfl rfl]
  simp [trussErratumWitness, dotProduct]

/-- At the boundary design `![1, 0]`, both primal compliance and repaired dual compliance of
`Papers.arxiv_2011_07732.trussErratumWitness` equal `1`. -/
theorem trussErratumWitness_compliance_eq_one :
    trussErratumWitness.compliance ![1, 0] = (1 : EReal) ∧
      trussErratumWitness.trussDualVal ![1, 0] = (1 : EReal) := by
  have hcomp : trussErratumWitness.compliance ![1, 0] = (1 : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [trussErratumWitness.compliance_le_iff]
      intro u _
      rw [← EReal.coe_one, EReal.coe_le_coe_iff, trussErratumWitness_complianceObj_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
      nlinarith [sq_nonneg (u 0 - 1)]
    · have hu : trussErratumWitness.NonPenetrating ![1, 0] := by
        rw [trussErratumWitness.nonPenetrating_iff]
        intro j
        rw [Fin.eq_zero j]
        simp [trussErratumWitness, mulVec, dotProduct]
      have hval : trussErratumWitness.complianceObj ![1, 0] ![1, 0] = 1 := by
        rw [trussErratumWitness_complianceObj_eq]
        norm_num
      have hle : (1 : EReal) ≤ (trussErratumWitness.complianceObj ![1, 0] ![1, 0] : EReal) := by
        rw [hval, EReal.coe_one]
      exact hle.trans (trussErratumWitness.le_compliance_of_nonPenetrating hu)
  have hdual : trussErratumWitness.trussDualVal ![1, 0] = (1 : EReal) := by
    have hst := trussErratumWitness_standing
    rw [← trussErratumWitness.compliance_eq_trussDualVal hst.1 hst.2.1 hst.2.2.1
      (fun e ↦ by fin_cases e <;> norm_num)]
    exact hcomp
  exact ⟨hcomp, hdual⟩

private lemma trussErratumWitness_unguardedDualFeasible (M : ℝ) :
    trussErratumWitness.TrussDualFeasibleUnguarded ![1, 0] ![1, M - 1] ![1, 0] ![0] := by
  rw [trussErratumWitness.trussDualFeasibleUnguarded_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨by simp [trussErratumWitness], by simp [trussErratumWitness]⟩,
    ?_, fun j ↦ by rw [Fin.eq_zero j]; norm_num⟩
  ext i
  fin_cases i <;> simp [trussErratumWitness]

/-- Omitting `0 ≤ w e` sends the unguarded dual compliance value at `![1, 0]` to `⊥`, strictly
below the true compliance `1`. -/
theorem trussErratumWitness_unguardedDual_eq_bot :
    trussErratumWitness.trussDualValUnguarded ![1, 0] = ⊥ ∧
      trussErratumWitness.trussDualValUnguarded ![1, 0] ≠
        trussErratumWitness.compliance ![1, 0] := by
  have hbot : trussErratumWitness.trussDualValUnguarded ![1, 0] = ⊥ := by
    refine eq_bot_of_forall_le_coe fun M ↦ ?_
    have hobj : trussErratumWitness.trussDualObj ![1, M - 1] ![0] = M := by
      rw [trussErratumWitness.trussDualObj_def]
      simp [trussErratumWitness]
    exact hobj ▸ trussErratumWitness.trussDualValUnguarded_le_of_feasible
      (trussErratumWitness_unguardedDualFeasible M)
  refine ⟨hbot, ?_⟩
  rw [hbot, trussErratumWitness_compliance_eq_one.1, ← EReal.coe_one]
  exact EReal.bot_ne_coe 1

/-- Both the primal design problem and the repaired truss SOCP problem for
`Papers.arxiv_2011_07732.trussErratumWitness` at volume bound `1` have optimal value `1`. -/
theorem trussErratumWitness_designPrimalVal_eq_one :
    trussErratumWitness.designPrimalVal 1 = (1 : EReal) ∧
      trussErratumWitness.trussSOCPVal 1 = (1 : EReal) := by
  have hst := trussErratumWitness_standing
  have hprim : trussErratumWitness.designPrimalVal 1 = (1 : EReal) := by
    refine le_antisymm ?_ ?_
    · exact (trussErratumWitness.designPrimalVal_le_of_feasible hst.2.2.2.2.2.2).trans_eq
        trussErratumWitness_compliance_eq_one.1
    · rw [trussErratumWitness.le_designPrimalVal_iff]
      intro x hx
      rw [trussErratumWitness.designFeasible_iff] at hx
      have hx0_le : x 0 ≤ 1 := by
        have hvol := hx.2
        simp only [trussErratumWitness, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_mul] at hvol
        linarith [hx.1 1]
      have hu : trussErratumWitness.NonPenetrating ![1, 0] := by
        rw [trussErratumWitness.nonPenetrating_iff]
        intro j
        rw [Fin.eq_zero j]
        simp [trussErratumWitness, mulVec, dotProduct]
      have hge : (1 : EReal) ≤ (trussErratumWitness.complianceObj x ![1, 0] : EReal) := by
        rw [← EReal.coe_one, EReal.coe_le_coe_iff, trussErratumWitness_complianceObj_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      exact hge.trans (trussErratumWitness.le_compliance_of_nonPenetrating hu)
  have hsocp : trussErratumWitness.trussSOCPVal 1 = (1 : EReal) := by
    rw [← trussErratumWitness.designPrimalVal_eq_trussSOCPVal hst.1 hst.2.1 hst.2.2.1 1]
    exact hprim
  exact ⟨hprim, hsocp⟩

/-- Omitting `0 ≤ w e` sends the unguarded truss SOCP optimal value at volume bound `1` to `⊥`,
strictly below the true optimal design compliance `1`. -/
theorem trussErratumWitness_unguardedSOCP_eq_bot :
    trussErratumWitness.trussSOCPValUnguarded 1 = ⊥ ∧
      trussErratumWitness.trussSOCPValUnguarded 1 ≠
        trussErratumWitness.designPrimalVal 1 := by
  have hbot : trussErratumWitness.trussSOCPValUnguarded 1 = ⊥ := by
    refine eq_bot_of_forall_le_coe fun M ↦ ?_
    have hfeas :
        trussErratumWitness.TrussSOCPFeasibleUnguarded 1 ![1, 0] ![1, M - 1] ![1, 0] ![0] :=
      trussErratumWitness.trussSOCPFeasibleUnguarded_iff.mpr
        ⟨trussErratumWitness_unguardedDualFeasible M, trussErratumWitness_standing.2.2.2.2.2.2⟩
    have hobj : trussErratumWitness.trussDualObj ![1, M - 1] ![0] = M := by
      rw [trussErratumWitness.trussDualObj_def]
      simp [trussErratumWitness]
    exact hobj ▸ trussErratumWitness.trussSOCPValUnguarded_le_of_feasible hfeas
  refine ⟨hbot, ?_⟩
  rw [hbot, trussErratumWitness_designPrimalVal_eq_one.1, ← EReal.coe_one]
  exact EReal.bot_ne_coe 1

end TrussErratum

/-! ### 2. Continuum Erratum Counterexample -/

section ContinuumErratum

/-- Two-element, 6-DOF continuum body with non-identity positive definite `5 × 5` constitutive
matrix `diag(2, 1, 1, 1, 1)`, SIMP power `3`, Dirichlet support at node `0`, and unilateral
contact at node `5`, demonstrating unboundedness (`⊥`) of the unguarded continuum dual and
filtered topology formulations when `ρ 1 = 0`. -/
def continuumErratumBody : ContinuumBody (Fin 2) (Fin 6) (Fin 1) (Fin 1) where
  kappa := ⟨Matrix.diagonal ![2, 1, 1, 1, 1],
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num⟩
  penalPower := 3
  strainMat := fun e ↦
    if e = 0 then Matrix.of (fun (i : Fin 6) (j : Fin 5) ↦ if i.1 = j.1 + 1 then 1 else 0)
    else Matrix.of (fun (i : Fin 6) (j : Fin 5) ↦ if i.1 = j.1 then 1 else 0)
  dirichletMat := Matrix.of (fun _ j ↦ if j = 0 then 1 else 0)
  contactNormal := Matrix.of (fun _ j ↦ if j = 5 then 1 else 0)
  gap := ![1]
  load := ![0, 2, 0, 0, 0, 0]

/-- Identity density filter on `Fin 2`. -/
def continuumIdFilter : DensityFilter (Fin 2) := ⟨1⟩

/-- All standing hypotheses hold for `continuumErratumBody` and `continuumIdFilter`, and
`(![1, 0], ![1, 0])` is primal feasible for volume `1`. -/
theorem continuumErratumBody_standing :
    1 < continuumErratumBody.penalPower ∧
      (∀ j, 0 ≤ continuumErratumBody.gap j) ∧
      (∀ j, continuumErratumBody.contactNormal j ⬝ᵥ continuumErratumBody.contactNormal j = 1) ∧
      continuumErratumBody.load ≠ 0 ∧
      (continuumErratumBody.stiffness (fun _ ↦ 1)).PosDef ∧
      (∀ i j, 0 ≤ continuumIdFilter.mat i j) ∧
      (∀ i, ∑ j, continuumIdFilter.mat i j = 1) ∧
      continuumIdFilter.PrimalFeasible 1 ![1, 0] ![1, 0] := by
  refine ⟨by norm_num [continuumErratumBody],
    fun j ↦ by rw [Fin.eq_zero j]; norm_num [continuumErratumBody],
    sixDofBody_contactNormal_unit rfl, ?_,
    sixDofBody_posDef_ones (by simp [continuumErratumBody]) (by simp [continuumErratumBody]),
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [continuumIdFilter],
    fun i ↦ by fin_cases i <;> simp [continuumIdFilter], ?_⟩
  · intro h
    have h1 := congrFun h 1
    norm_num [continuumErratumBody] at h1
  · rw [continuumIdFilter.primalFeasible_iff]
    refine ⟨?_, fun e ↦ by fin_cases e <;> norm_num, ?_⟩
    · rw [continuumIdFilter.apply_def]
      simp [continuumIdFilter]
    · simp

/-- At physical density `![1, 0]`, both primal compliance and repaired continuum dual compliance of
`Papers.arxiv_2011_07732.continuumErratumBody` equal `2`. -/
theorem continuumErratumBody_compliance_eq_two :
    continuumErratumBody.compliance ![1, 0] = (2 : EReal) ∧
      continuumErratumBody.continuumDualVal ![1, 0] = (2 : EReal) := by
  have hcompObj (u : Fin 6 → ℝ) :
      continuumErratumBody.complianceObj ![1, 0] u =
        4 * u 1 - (2 * u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2) := by
    rw [continuumErratumBody.complianceObj_def, continuumErratumBody.dotProduct_stiffness_mulVec,
      Fin.sum_univ_two]
    have hquad := sixDofBody_strainQuad_zero (B := continuumErratumBody)
      (by simp [continuumErratumBody]) (by simp [continuumErratumBody]) u
    have hp1 : ((![1, 0] : Fin 2 → ℝ) 1) ^ continuumErratumBody.penalPower = 0 := by
      simp [continuumErratumBody]
    have hp0 : ((![1, 0] : Fin 2 → ℝ) 0) ^ continuumErratumBody.penalPower = 1 := by
      simp [continuumErratumBody]
    rw [hp0, hp1, one_mul, zero_mul, add_zero, hquad]
    simp [continuumErratumBody, dotProduct, Fin.sum_univ_six]
    ring
  have hcomp : continuumErratumBody.compliance ![1, 0] = (2 : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [continuumErratumBody.compliance_le_iff]
      intro u _
      change ((continuumErratumBody.complianceObj ![1, 0] u : ℝ) : EReal) ≤ ((2 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff, hcompObj]
      nlinarith [sq_nonneg (u 1 - 1), sq_nonneg (u 2), sq_nonneg (u 3), sq_nonneg (u 4),
        sq_nonneg (u 5)]
    · have hu : continuumErratumBody.AdmissibleDisp ![0, 1, 0, 0, 0, 0] := by
        rw [continuumErratumBody.admissibleDisp_iff]
        refine ⟨?_, fun j ↦ ?_⟩
        · ext i
          rw [Fin.eq_zero i]
          simp [continuumErratumBody, mulVec, dotProduct]
        · rw [Fin.eq_zero j]
          simp [continuumErratumBody, mulVec, dotProduct]
      have hval : continuumErratumBody.complianceObj ![1, 0] ![0, 1, 0, 0, 0, 0] = 2 := by
        rw [hcompObj]
        norm_num
      have hle : ((2 : ℝ) : EReal) ≤
          (continuumErratumBody.complianceObj ![1, 0] ![0, 1, 0, 0, 0, 0] : EReal) :=
        EReal.coe_le_coe_iff.mpr hval.ge
      exact hle.trans (continuumErratumBody.le_compliance_of_admissible hu)
  have hdual : continuumErratumBody.continuumDualVal ![1, 0] = (2 : EReal) := by
    rw [← continuumErratumBody.compliance_eq_continuumDualVal continuumErratumBody_standing.2.1
      (fun e ↦ by fin_cases e <;> norm_num)]
    exact hcomp
  exact ⟨hcomp, hdual⟩

private lemma continuumErratumBody_unguardedDualFeasible (M : ℝ) :
    let s : Fin 2 → Fin 5 → ℝ := fun e ↦ if e = 0 then ![2, 0, 0, 0, 0] else 0
    continuumErratumBody.ContinuumDualFeasibleUnguarded ![1, 0] ![2, M - 2] s 0 0 := by
  intro s
  rw [continuumErratumBody.continuumDualFeasibleUnguarded_iff]
  have hinv0 :
      ((continuumErratumBody.kappa : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ *ᵥ s 0) = ![1, 0, 0, 0, 0] := by
    refine diagKappa_inv_mulVec (Q := continuumErratumBody.kappa)
      (by simp [continuumErratumBody]) ?_
    ext i
    fin_cases i <;> simp [s, mulVec_diagonal]
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_, fun j ↦ by rw [Fin.eq_zero j]; norm_num⟩
  · rw [hinv0]
    simp [s, continuumErratumBody, dotProduct, Fin.sum_univ_five]
  · simp [s, continuumErratumBody]
  · rw [Fin.sum_univ_two]
    have hs0 : continuumErratumBody.strainMat 0 *ᵥ s 0 = ![0, 2, 0, 0, 0, 0] := by
      simp only [continuumErratumBody, ↓reduceIte, s]
      rw [sixDof_strainMat0_mulVec]
      simp
    have hs1 : continuumErratumBody.strainMat 1 *ᵥ s 1 = 0 := by
      simp [s]
    rw [hs0, hs1, add_zero]
    simp [continuumErratumBody]

/-- Omitting `0 ≤ w e` sends the unguarded continuum dual compliance at `![1, 0]` to `⊥`, strictly
below the true compliance `2`. -/
theorem continuumErratumBody_unguardedDual_eq_bot :
    continuumErratumBody.continuumDualValUnguarded ![1, 0] = ⊥ ∧
      continuumErratumBody.continuumDualValUnguarded ![1, 0] ≠
        continuumErratumBody.compliance ![1, 0] := by
  have hbot : continuumErratumBody.continuumDualValUnguarded ![1, 0] = ⊥ := by
    refine eq_bot_of_forall_le_coe fun M ↦ ?_
    have hobj : continuumErratumBody.continuumDualObj ![2, M - 2] 0 = M := by
      rw [continuumErratumBody.continuumDualObj_def]
      simp
    exact hobj ▸ continuumErratumBody.continuumDualValUnguarded_le_of_feasible
      (continuumErratumBody_unguardedDualFeasible M)
  refine ⟨hbot, ?_⟩
  rw [hbot, continuumErratumBody_compliance_eq_two.1]
  exact EReal.bot_ne_coe 2

/-- In the filtered continuum topology optimization problem at volume bound `1`, the primal and
repaired dualized optimal values coincide inside `[0, 2]`, whereas omitting `0 ≤ w e` sends the
unguarded dualized topology problem to `⊥`. -/
theorem continuumErratumBody_unguardedTopology_eq_bot :
    (0 : EReal) ≤ continuumErratumBody.topologyPrimalVal continuumIdFilter 1 ∧
      continuumErratumBody.topologyPrimalVal continuumIdFilter 1 ≤ (2 : EReal) ∧
      continuumErratumBody.contactTopologyVal continuumIdFilter 1 =
        continuumErratumBody.topologyPrimalVal continuumIdFilter 1 ∧
      continuumErratumBody.contactTopologyValUnguarded continuumIdFilter 1 = ⊥ ∧
      continuumErratumBody.contactTopologyValUnguarded continuumIdFilter 1 ≠
        continuumErratumBody.topologyPrimalVal continuumIdFilter 1 := by
  have hst := continuumErratumBody_standing
  have hzero : (0 : EReal) ≤ continuumErratumBody.topologyPrimalVal continuumIdFilter 1 := by
    rw [continuumErratumBody.le_topologyPrimalVal_iff]
    intro ρ _ _
    exact continuumErratumBody.zero_le_compliance hst.2.1 ρ
  have hle2 : continuumErratumBody.topologyPrimalVal continuumIdFilter 1 ≤ (2 : EReal) :=
    (continuumErratumBody.topologyPrimalVal_le_of_feasible hst.2.2.2.2.2.2.2).trans_eq
      continuumErratumBody_compliance_eq_two.1
  have heq : continuumErratumBody.contactTopologyVal continuumIdFilter 1 =
      continuumErratumBody.topologyPrimalVal continuumIdFilter 1 :=
    (continuumErratumBody.topologyPrimalVal_eq_contactTopologyVal continuumIdFilter
      hst.2.2.2.2.2.1 hst.2.1 1).symm
  have hbot : continuumErratumBody.contactTopologyValUnguarded continuumIdFilter 1 = ⊥ := by
    refine eq_bot_of_forall_le_coe fun M ↦ ?_
    let s : Fin 2 → Fin 5 → ℝ := fun e ↦ if e = 0 then ![2, 0, 0, 0, 0] else 0
    have hfeas : continuumErratumBody.ContactTopologyFeasibleUnguarded continuumIdFilter 1
        ![1, 0] ![1, 0] ![2, M - 2] s 0 0 :=
      continuumErratumBody.contactTopologyFeasibleUnguarded_iff.mpr
        ⟨continuumErratumBody_unguardedDualFeasible M, hst.2.2.2.2.2.2.2⟩
    have hobj : continuumErratumBody.continuumDualObj ![2, M - 2] 0 = M := by
      rw [continuumErratumBody.continuumDualObj_def]
      simp
    exact hobj ▸ continuumErratumBody.contactTopologyValUnguarded_le_of_feasible hfeas
  have hne : continuumErratumBody.contactTopologyValUnguarded continuumIdFilter 1 ≠
      continuumErratumBody.topologyPrimalVal continuumIdFilter 1 := by
    rw [hbot]
    exact ne_of_lt (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) hzero)
  exact ⟨hzero, hle2, heq, hbot, hne⟩

end ContinuumErratum

/-! ### 3. Active-Contact Truss Joint-Satisfiability and All-Formulations Witness -/

section ActiveContactTruss

/-- Two-bar, two-DOF truss with strictly positive initial contact gap `1 / 2` and downward load
`![0, 2]` activating unilateral contact (`r_0 = -3 / 2 < 0`). -/
def activeContactTruss : ContactTruss (Fin 2) (Fin 2) (Fin 1) where
  youngsModulus := 1
  length := ![1, 1]
  compatVec := fun e i ↦ if e = i then 1 else 0
  contactNormal := Matrix.of (fun _ j ↦ if j = 1 then 1 else 0)
  gap := ![1 / 2]
  load := ![0, 2]

/-- All standing hypotheses (including strict positivity of initial gaps) hold for
`Papers.arxiv_2011_07732.activeContactTruss`. -/
theorem activeContactTruss_standing :
    0 < activeContactTruss.youngsModulus ∧
      (∀ e, 0 < activeContactTruss.length e) ∧
      (∀ j, 0 < activeContactTruss.gap j) ∧
      (∀ j, activeContactTruss.contactNormal j ⬝ᵥ activeContactTruss.contactNormal j = 1) ∧
      (activeContactTruss.stiffness (fun _ ↦ 1)).PosDef ∧
      activeContactTruss.load ≠ 0 := by
  refine ⟨by simp [activeContactTruss], fun e ↦ by fin_cases e <;> simp [activeContactTruss],
    fun j ↦ by rw [Fin.eq_zero j]; norm_num [activeContactTruss],
    twoBarTruss_contactNormal_unit rfl,
    twoBarTruss_posDef_ones rfl rfl rfl, ?_⟩
  intro h
  have h1 := congrFun h 1
  norm_num [activeContactTruss] at h1

private lemma activeContactTruss_socpFeasible_witness :
    activeContactTruss.TrussSOCPFeasible 1 ![0, 1] ![0, 1 / 4] ![0, 1 / 2] ![-3 / 2] := by
  rw [activeContactTruss.trussSOCPFeasible_iff, activeContactTruss.trussDualFeasible_iff,
    activeContactTruss.designFeasible_iff]
  refine ⟨⟨fun e ↦ by fin_cases e <;> norm_num, fun e ↦ ?_, ?_, fun j ↦ ?_⟩,
    ⟨fun e ↦ by fin_cases e <;> norm_num, ?_⟩⟩
  · fin_cases e <;> norm_num [activeContactTruss]
  · ext i
    fin_cases i <;> simp [activeContactTruss]
    norm_num
  · rw [Fin.eq_zero j]
    norm_num
  · simp [activeContactTruss, dotProduct]

/-- Explicit optimal SOCP witness for `activeContactTruss` at volume bound `1`,
showing rotated-cone membership, strictly negative active contact reaction `r 0 = -3 / 2 < 0`,
and dual objective `7 / 4`. -/
theorem activeContactTruss_socp_optimal_witness :
    let x : Fin 2 → ℝ := ![0, 1]
    let w : Fin 2 → ℝ := ![0, 1 / 4]
    let q : Fin 2 → ℝ := ![0, 1 / 2]
    let r : Fin 1 → ℝ := ![-3 / 2]
    activeContactTruss.TrussSOCPFeasible 1 x w q r ∧
      (∀ e : Fin 2, isRotatedSOC
        (fun _ : Fin 1 ↦
          √(activeContactTruss.length e / activeContactTruss.youngsModulus) * q e)
        (w e) (x e)) ∧
      r 0 < 0 ∧
      activeContactTruss.trussDualObj w r = 7 / 4 := by
  intro x w q r
  have hst := activeContactTruss_standing
  have hfeas : activeContactTruss.TrussSOCPFeasible 1 x w q r :=
    activeContactTruss_socpFeasible_witness
  have hrot : ∀ e : Fin 2, isRotatedSOC
      (fun _ : Fin 1 ↦
        √(activeContactTruss.length e / activeContactTruss.youngsModulus) * q e)
      (w e) (x e) :=
    ((activeContactTruss.trussSOCPFeasible_iff_rotatedSOC hst.1 hst.2.1).mp hfeas).1
  have hr : r 0 < 0 := by norm_num [r]
  have hobj : activeContactTruss.trussDualObj w r = 7 / 4 := by
    rw [activeContactTruss.trussDualObj_def]
    simp only [w, r, activeContactTruss, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  exact ⟨hfeas, hrot, hr, hobj⟩

/-- All six equivalent formulations of `activeContactTruss` at volume bound `1`
evaluate to `7 / 4`. -/
theorem activeContactTruss_all_eq_seven_fourths :
    activeContactTruss.designPrimalVal 1 = ((7 / 4 : ℝ) : EReal) ∧
      activeContactTruss.trussSOCPVal 1 = ((7 / 4 : ℝ) : EReal) ∧
      activeContactTruss.lpFormVal 1 = ((7 / 4 : ℝ) : EReal) ∧
      activeContactTruss.qpBetaFormVal 1 = ((7 / 4 : ℝ) : EReal) ∧
      activeContactTruss.notRecommendedVal 1 = ((7 / 4 : ℝ) : EReal) ∧
      (⨆ u : Fin 2 → ℝ, activeContactTruss.psiDual 1 u) = ((7 / 4 : ℝ) : EReal) := by
  have hst := activeContactTruss_standing
  have hg : ∀ j, 0 ≤ activeContactTruss.gap j := fun j ↦ (hst.2.2.1 j).le
  have hall := activeContactTruss.truss_formulations_all_eq hst.1 hst.2.1 zero_le_one hg
  have hwit := activeContactTruss_socp_optimal_witness
  have hupper : activeContactTruss.designPrimalVal 1 ≤ ((7 / 4 : ℝ) : EReal) := by
    rw [hall.1, ← hwit.2.2.2]
    exact activeContactTruss.trussSOCPVal_le_of_feasible hwit.1
  have hlower : ((7 / 4 : ℝ) : EReal) ≤ activeContactTruss.designPrimalVal 1 := by
    rw [activeContactTruss.le_designPrimalVal_iff]
    intro x hx
    rw [activeContactTruss.designFeasible_iff] at hx
    have hx1_le : x 1 ≤ 1 := by
      have hvol := hx.2
      simp only [activeContactTruss, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul] at hvol
      linarith [hx.1 0]
    have hu : activeContactTruss.NonPenetrating ![0, 1 / 2] := by
      rw [activeContactTruss.nonPenetrating_iff]
      intro j
      rw [Fin.eq_zero j]
      simp [activeContactTruss, mulVec, dotProduct]
    have hobj : activeContactTruss.complianceObj x ![0, 1 / 2] = 2 - x 1 / 4 := by
      rw [twoBarTruss_complianceObj_eq rfl rfl rfl]
      simp [activeContactTruss, dotProduct]
      ring
    have hge : ((7 / 4 : ℝ) : EReal) ≤
        (activeContactTruss.complianceObj x ![0, 1 / 2] : EReal) := by
      rw [EReal.coe_le_coe_iff, hobj]
      linarith
    exact hge.trans (activeContactTruss.le_compliance_of_nonPenetrating hu)
  have hprim : activeContactTruss.designPrimalVal 1 = ((7 / 4 : ℝ) : EReal) :=
    le_antisymm hupper hlower
  refine ⟨hprim, ?_, ?_, ?_, ?_, ?_⟩
  · exact hall.1.symm.trans hprim
  · exact hall.2.1.symm.trans (hall.1.symm.trans hprim)
  · exact hall.2.2.1.symm.trans (hall.2.1.symm.trans (hall.1.symm.trans hprim))
  · exact hall.2.2.2.1.symm.trans
      (hall.2.2.1.symm.trans (hall.2.1.symm.trans (hall.1.symm.trans hprim)))
  · exact hall.2.2.2.2.symm.trans
      (hall.2.2.2.1.symm.trans (hall.2.2.1.symm.trans (hall.2.1.symm.trans
        (hall.1.symm.trans hprim))))

end ActiveContactTruss

/-! ### 4. Active-Contact Continuum and Sequential SOCP Witness -/

section ActiveContactContinuum

/-- Two-element, 6-DOF SIMP continuum body with positive initial contact gap `1 / 2` and load
`![0, 0, 0, 0, 0, 2]` activating unilateral contact at node `5`. -/
def activeContactBody : ContinuumBody (Fin 2) (Fin 6) (Fin 1) (Fin 1) where
  kappa := ⟨Matrix.diagonal ![2, 1, 1, 1, 1],
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num⟩
  penalPower := 3
  strainMat := fun e ↦
    if e = 0 then Matrix.of (fun (i : Fin 6) (j : Fin 5) ↦ if i.1 = j.1 + 1 then 1 else 0)
    else Matrix.of (fun (i : Fin 6) (j : Fin 5) ↦ if i.1 = j.1 then 1 else 0)
  dirichletMat := Matrix.of (fun _ j ↦ if j = 0 then 1 else 0)
  contactNormal := Matrix.of (fun _ j ↦ if j = 5 then 1 else 0)
  gap := ![1 / 2]
  load := ![0, 0, 0, 0, 0, 2]

/-- All standing hypotheses (including strict positivity of initial gaps) hold for
`Papers.arxiv_2011_07732.activeContactBody`. -/
theorem activeContactBody_standing :
    1 < activeContactBody.penalPower ∧
      (∀ j, 0 < activeContactBody.gap j) ∧
      (∀ j, activeContactBody.contactNormal j ⬝ᵥ activeContactBody.contactNormal j = 1) ∧
      activeContactBody.load ≠ 0 ∧
      (activeContactBody.stiffness (fun _ ↦ 1)).PosDef := by
  refine ⟨by norm_num [activeContactBody],
    fun j ↦ by rw [Fin.eq_zero j]; norm_num [activeContactBody],
    sixDofBody_contactNormal_unit rfl, ?_,
    sixDofBody_posDef_ones (by simp [activeContactBody]) (by simp [activeContactBody])⟩
  intro h
  have h5 := congrFun h 5
  norm_num [activeContactBody] at h5

/-- For `activeContactBody` at density `![1, 0]`, primal compliance and repaired dual compliance
both equal `7 / 4`, and the filtered topology optimization problem equals its repaired
dualized reformulation at volume bound `1`. -/
theorem activeContactBody_compliance_and_dual_eq :
    activeContactBody.compliance ![1, 0] = ((7 / 4 : ℝ) : EReal) ∧
      activeContactBody.continuumDualVal ![1, 0] = ((7 / 4 : ℝ) : EReal) ∧
      activeContactBody.topologyPrimalVal continuumIdFilter 1 =
        activeContactBody.contactTopologyVal continuumIdFilter 1 := by
  have hst := activeContactBody_standing
  have hcompObj (u : Fin 6 → ℝ) :
      activeContactBody.complianceObj ![1, 0] u =
        4 * u 5 - (2 * u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2) := by
    rw [activeContactBody.complianceObj_def, activeContactBody.dotProduct_stiffness_mulVec,
      Fin.sum_univ_two]
    have hquad := sixDofBody_strainQuad_zero (B := activeContactBody)
      (by simp [activeContactBody]) (by simp [activeContactBody]) u
    have hp1 : ((![1, 0] : Fin 2 → ℝ) 1) ^ activeContactBody.penalPower = 0 := by
      simp [activeContactBody]
    have hp0 : ((![1, 0] : Fin 2 → ℝ) 0) ^ activeContactBody.penalPower = 1 := by
      simp [activeContactBody]
    rw [hp0, hp1, one_mul, zero_mul, add_zero, hquad]
    simp [activeContactBody, dotProduct, Fin.sum_univ_six]
    ring
  have hcomp : activeContactBody.compliance ![1, 0] = ((7 / 4 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [activeContactBody.compliance_le_iff]
      intro u hu
      have hu5 : u 5 ≤ 1 / 2 := by
        have hCn := (activeContactBody.admissibleDisp_iff.mp hu).2 0
        simpa [activeContactBody, mulVec, dotProduct] using hCn
      rw [EReal.coe_le_coe_iff, hcompObj]
      have hquad5 : 4 * u 5 - u 5 ^ 2 ≤ 7 / 4 := by
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (show u 5 - 1 / 2 ≤ 0 by linarith)
          (show u 5 - 7 / 2 ≤ 0 by linarith)]
      nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3), sq_nonneg (u 4)]
    · have hu : activeContactBody.AdmissibleDisp ![0, 0, 0, 0, 0, 1 / 2] := by
        rw [activeContactBody.admissibleDisp_iff]
        refine ⟨?_, fun j ↦ ?_⟩
        · ext i
          rw [Fin.eq_zero i]
          simp [activeContactBody, mulVec, dotProduct]
        · rw [Fin.eq_zero j]
          simp [activeContactBody, mulVec, dotProduct]
      have hval : activeContactBody.complianceObj ![1, 0] ![0, 0, 0, 0, 0, 1 / 2] = 7 / 4 := by
        rw [hcompObj]
        norm_num
      have hle : ((7 / 4 : ℝ) : EReal) ≤
          (activeContactBody.complianceObj ![1, 0] ![0, 0, 0, 0, 0, 1 / 2] : EReal) :=
        EReal.coe_le_coe_iff.mpr hval.ge
      exact hle.trans (activeContactBody.le_compliance_of_admissible hu)
  have hdual : activeContactBody.continuumDualVal ![1, 0] = ((7 / 4 : ℝ) : EReal) := by
    rw [← activeContactBody.compliance_eq_continuumDualVal (fun j ↦ (hst.2.1 j).le)
      (fun e ↦ by fin_cases e <;> norm_num)]
    exact hcomp
  have htop := activeContactBody.topologyPrimalVal_eq_contactTopologyVal continuumIdFilter
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [continuumIdFilter])
    (fun j ↦ (hst.2.1 j).le) 1
  exact ⟨hcomp, hdual, htop⟩

/-- Explicit feasible point for the sequential linearized SOCP subproblem of `activeContactBody`
at incumbent `![1 / 2, 1 / 2]` and volume bound `3 / 2`, which
automatically satisfies exact contact topology feasibility with active contact reaction
`r 0 = -3 / 2 < 0`. -/
theorem activeContactBody_linearizedSOCP_witness :
    let ρk : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ρ : Fin 2 → ℝ := ![1, 1 / 2]
    let w : Fin 2 → ℝ := ![1 / 2, 0]
    let s : Fin 2 → Fin 5 → ℝ := fun e ↦ if e = 0 then ![0, 0, 0, 0, 1 / 2] else 0
    let r : Fin 1 → ℝ := ![-3 / 2]
    activeContactBody.LinearizedSOCPFeasible continuumIdFilter (3 / 2) ρk ρ ρ w s 0 r ∧
      activeContactBody.ContactTopologyFeasible continuumIdFilter (3 / 2) ρ ρ w s 0 r ∧
      r 0 < 0 := by
  intro ρk ρ w s r
  have hF : ∀ i j, 0 ≤ continuumIdFilter.mat i j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [continuumIdFilter]
  have hlin :
      activeContactBody.LinearizedSOCPFeasible continuumIdFilter (3 / 2) ρk ρ ρ w s 0 r := by
    rw [activeContactBody.linearizedSOCPFeasible_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_, fun j ↦ by rw [Fin.eq_zero j]; norm_num [r], ?_⟩
    · rw [isRotatedSOC_iff, ← dotProduct_inv_mulVec_eq_dotProduct_invSqrt]
      have hinv0 : ((activeContactBody.kappa : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ *ᵥ s 0) =
          ![0, 0, 0, 0, 1 / 2] := by
        refine diagKappa_inv_mulVec (Q := activeContactBody.kappa)
          (by simp [activeContactBody]) ?_
        ext i
        fin_cases i <;> simp [s, mulVec_diagonal]
      have hfac0 : ContinuumBody.simpLinearizedFactor activeContactBody.penalPower (ρk 0) (ρ 0) =
          1 / 2 := by
        rw [ContinuumBody.simpLinearizedFactor_def]
        norm_num [activeContactBody, ρk, ρ]
      rw [hinv0, hfac0]
      simp only [s, ↓reduceIte, w, Matrix.cons_val_zero]
      norm_num [dotProduct, Fin.sum_univ_five]
    · rw [isRotatedSOC_iff, ← dotProduct_inv_mulVec_eq_dotProduct_invSqrt]
      have hfac1 : ContinuumBody.simpLinearizedFactor activeContactBody.penalPower (ρk 1) (ρ 1) =
          (1 / 2 : ℝ) ^ (3 : ℝ) := by
        simp [activeContactBody, ρk, ρ]
      rw [hfac1]
      have hs1 : s 1 = 0 := by simp [s]
      rw [hs1, mulVec_zero, dotProduct_zero]
      simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, le_refl, true_and]
      positivity
    · rw [Fin.sum_univ_two]
      have hs0 : activeContactBody.strainMat 0 *ᵥ s 0 = ![0, 0, 0, 0, 0, 1 / 2] := by
        simp only [activeContactBody, ↓reduceIte, s]
        rw [sixDof_strainMat0_mulVec]
        rfl
      have hs1 : activeContactBody.strainMat 1 *ᵥ s 1 = 0 := by
        simp [s]
      rw [hs0, hs1, add_zero]
      ext i
      fin_cases i <;> simp [activeContactBody, r]; norm_num
    · rw [continuumIdFilter.primalFeasible_iff]
      refine ⟨?_, fun e ↦ by fin_cases e <;> norm_num [ρ], ?_⟩
      · rw [continuumIdFilter.apply_def]
        simp [continuumIdFilter]
      · simp only [ρ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  have htop : activeContactBody.ContactTopologyFeasible continuumIdFilter (3 / 2) ρ ρ w s 0 r :=
    activeContactBody.contactTopologyFeasible_of_linearizedSOCPFeasible continuumIdFilter hF
      activeContactBody_standing.1 (fun e ↦ by fin_cases e <;> norm_num [ρk]) hlin
  exact ⟨hlin, htop, by norm_num [r]⟩

end ActiveContactContinuum

end Papers.arxiv_2011_07732

end

end
