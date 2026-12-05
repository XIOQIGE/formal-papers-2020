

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
# Truss Compliance Lagrange Duality and SOCP Equivalence

This module proves complementary compliance equivalence, Lagrangian evaluations, strong Lagrange
duality for truss unilateral contact compliance, rotated second-order cone programming (SOCP)
reformulation of volume-constrained truss topology optimization, and the nonconvex equilibrium
formulations in Remark 3.

## Main declarations

- `Papers.arxiv_2011_07732.ContactTruss.compliance_eq_complementaryCompliance`: equality of
  primal compliance and complementary compliance.
- `Papers.arxiv_2011_07732.ContactTruss.iInf_trussLagrangian_eq`,
  `Papers.arxiv_2011_07732.ContactTruss.complementaryCompliance_eq_iSup_iInf_trussLagrangian`,
  `Papers.arxiv_2011_07732.ContactTruss.iSup_trussLagrangian_eq_sInf`,
  `Papers.arxiv_2011_07732.ContactTruss.iSup_trussLagrangian_eq_top_of_not_bal`,
  `Papers.arxiv_2011_07732.ContactTruss.iSup_trussLagrangian_eq_top_of_not_nonpos`,
  `Papers.arxiv_2011_07732.ContactTruss.iInf_iSup_trussLagrangian_eq_trussDualVal`: primal/dual
  Lagrangian evaluations.
- `Papers.arxiv_2011_07732.ContactTruss.compliance_le_trussDualVal`,
  `Papers.arxiv_2011_07732.ContactTruss.compliance_eq_trussDualVal_of_nonempty`,
  `Papers.arxiv_2011_07732.ContactTruss.compliance_eq_trussDualVal`,
  `Papers.arxiv_2011_07732.ContactTruss.iSup_iInf_trussLagrangian_eq_iInf_iSup_trussLagrangian`:
  repaired weak and strong truss compliance duality and saddle equality.
- `Papers.arxiv_2011_07732.ContactTruss.designPrimalVal_le_trussSOCPVal`,
  `Papers.arxiv_2011_07732.ContactTruss.designPrimalVal_eq_trussSOCPVal_of_nonempty`,
  `Papers.arxiv_2011_07732.ContactTruss.designPrimalVal_eq_trussSOCPVal`,
  `Papers.arxiv_2011_07732.ContactTruss.trussSOCPFeasible_iff_rotatedSOC`,
  `Papers.arxiv_2011_07732.ContactTruss.trussSOCPFeasible_iff_mem_secondOrderCone`: equivalence
  between truss topology design and its repaired rotated/Lorentz SOCP reformulation.
- `Papers.arxiv_2011_07732.ContactTruss.iInf_hatLagrangian_eq`,
  `Papers.arxiv_2011_07732.ContactTruss.compliance_eq_iSup_iInf_hatLagrangian`,
  `Papers.arxiv_2011_07732.ContactTruss.iSup_hatLagrangian_eq`,
  `Papers.arxiv_2011_07732.ContactTruss.designPrimalVal_eq_notRecommendedVal`,
  `Papers.arxiv_2011_07732.ContactTruss.invStiffnessVal_eq`,
  `Papers.arxiv_2011_07732.ContactTruss.designPrimalVal_le_invStiffnessVal`: Remark 3 Lagrangian and
  nonconvex equilibrium reformulations.

## Source correspondence

Anchored to `main.tex` (`arXiv:2011.07732v1`):
- Section 2.1–2.2 (`\eqref{eq:def.pi.truss}`, `\eqref{P.truss.design.1}`,
  `\label{thm:truss.duality}`, `\eqref{P.truss.dual.compliance.2}`, `\eqref{eq:def.Lagrangian.1}`,
  `\eqref{eq:duality.varPhi.2}`, `\eqref{eq:def.Lagrangian.6}`, `\eqref{eq:def.Lagrangian.7}`,
  `\eqref{P.truss.SOCP.1}`, and Remark 3 / `\eqref{P.not.recommended.1}`).

## Formalization notes

All dual compliance and SOCP theorems use the repaired feasible set (`0 ≤ w e`), avoiding
unboundedness (`-∞`) when member areas vanish (`x e = 0`).
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2011_07732

namespace ContactTruss

section Helpers

private lemma eq_top_of_forall_coe_le {a : EReal} (h : ∀ M : ℝ, (M : EReal) ≤ a) : a = ⊤ := by
  induction a with
  | bot =>
    have h0 := h 0
    simp at h0
  | coe r =>
    have h1 := EReal.coe_le_coe_iff.mp (h (r + 1))
    linarith
  | top => rfl

private lemma eq_bot_of_forall_le_coe {a : EReal} (h : ∀ M : ℝ, a ≤ (M : EReal)) : a = ⊥ := by
  induction a with
  | bot => rfl
  | coe r =>
    have h1 := EReal.coe_le_coe_iff.mp (h (r - 1))
    linarith
  | top =>
    have h0 := h 0
    simp at h0

private lemma dotProduct_sub_mulVec_nonpos {C N : Type*} [Fintype C] [Fintype N]
    {Cn : Matrix C N ℝ} {g : C → ℝ} {u : N → ℝ} {r : C → ℝ}
    (hr : ∀ j, r j ≤ 0) (hu : ∀ j, (Cn *ᵥ u) j ≤ g j) :
    r ⬝ᵥ (g - Cn *ᵥ u) ≤ 0 :=
  Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hr j) (sub_nonneg.mpr (hu j))

private lemma transpose_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

private lemma sum_smul_compatVec_dotProduct {M N C : Type*} [Fintype M] [Fintype N]
    (T : ContactTruss M N C) (q : M → ℝ) (u : N → ℝ) :
    (∑ e : M, q e • T.compatVec e) ⬝ᵥ u = ∑ e : M, q e * T.compatElongation u e := by
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [smul_dotProduct, smul_eq_mul, T.compatElongation_apply]

private lemma trussLagrangian_eq_of_nonpos_expand {M N C : Type*} [Fintype M] [Fintype N]
    [Fintype C] (T : ContactTruss M N C) (x : M → ℝ) (u : N → ℝ) (c q : M → ℝ) {r : C → ℝ}
    (hr : ∀ j, r j ≤ 0) :
    T.trussLagrangian x u c q r =
      ((2 * ((T.load + T.contactNormalᵀ *ᵥ r - ∑ e : M, q e • T.compatVec e) ⬝ᵥ u) +
        ∑ e : M, (2 * q e * c e - (T.youngsModulus / T.length e) * x e * c e ^ 2) -
        2 * (T.gap ⬝ᵥ r) : ℝ) : EReal) := by
  rw [T.trussLagrangian_of_nonpos hr]
  congr 1
  have hCn : r ⬝ᵥ (T.contactNormal *ᵥ u) = (T.contactNormalᵀ *ᵥ r) ⬝ᵥ u :=
    (transpose_mulVec_dotProduct T.contactNormal r u).symm
  have hq : ∑ e : M, q e * T.compatElongation u e = (∑ e : M, q e • T.compatVec e) ⬝ᵥ u :=
    (sum_smul_compatVec_dotProduct T q u).symm
  have hdot :
      (T.load + T.contactNormalᵀ *ᵥ r - ∑ e : M, q e • T.compatVec e) ⬝ᵥ u =
        T.load ⬝ᵥ u + r ⬝ᵥ (T.contactNormal *ᵥ u) - ∑ e : M, q e * T.compatElongation u e := by
    rw [sub_dotProduct, add_dotProduct, hCn, hq]
  have hsum :
      ∑ e : M, (2 * q e * c e - (T.youngsModulus / T.length e) * x e * c e ^ 2) =
        2 * (∑ e : M, q e * c e) - ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    refine congrArg (· - _) (Finset.sum_congr rfl fun e _ ↦ by ring)
  have hqc :
      ∑ e : M, q e * (c e - T.compatElongation u e) =
        ∑ e : M, q e * c e - ∑ e : M, q e * T.compatElongation u e := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  have hgap : r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u) = T.gap ⬝ᵥ r - r ⬝ᵥ (T.contactNormal *ᵥ u) := by
    rw [dotProduct_sub, dotProduct_comm r T.gap]
  linarith

end Helpers

section CoreTrussDuality

variable {M N C : Type*} (T : ContactTruss M N C)

/-! ### 1. Complementary Compliance -/

/-- Complementary compliance equals primal compliance for every design `x`. -/
theorem compliance_eq_complementaryCompliance [Fintype M] [Fintype N] (x : M → ℝ) :
    T.compliance x = T.complementaryCompliance x := by
  refine le_antisymm ?_ ?_
  · rw [T.compliance_le_iff]
    intro u hu
    have huc : T.ComplementaryFeasible u (T.compatElongation u) :=
      T.complementaryFeasible_iff.mpr ⟨fun _ ↦ rfl, hu⟩
    have hobj : T.complianceObj x u = T.complementaryObj x u (T.compatElongation u) := by
      rw [T.complianceObj_def, T.complementaryObj_def, T.dotProduct_stiffness_mulVec]
    rw [hobj]
    exact T.le_complementaryCompliance_of_feasible huc
  · rw [T.complementaryCompliance_le_iff]
    intro u c huc
    obtain ⟨hc, hu⟩ := T.complementaryFeasible_iff.mp huc
    have hobj : T.complementaryObj x u c = T.complianceObj x u := by
      rw [T.complementaryObj_def, T.complianceObj_def, T.dotProduct_stiffness_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hc e]
    rw [hobj]
    exact T.le_compliance_of_nonPenetrating hu

/-! ### 2. Lagrangian Evaluations -/

/-- Infimum of the complementary compliance Lagrangian over dual multipliers `(q, r)` recovers
the complementary compliance objective on `T.ComplementaryFeasible u c` and `⊥` elsewhere. -/
theorem iInf_trussLagrangian_eq [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (u : N → ℝ) (c : M → ℝ) :
    (⨅ d : (M → ℝ) × (C → ℝ), T.trussLagrangian x u c d.1 d.2) =
      @ite EReal (T.ComplementaryFeasible u c) (Classical.propDecidable _)
        ((T.complementaryObj x u c : ℝ) : EReal) ⊥ := by
  classical
  by_cases huc : T.ComplementaryFeasible u c
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn huc).elim)]
    obtain ⟨hc, hu⟩ := T.complementaryFeasible_iff.mp huc
    refine le_antisymm ?_ (le_iInf fun ⟨q, r⟩ ↦ ?_)
    · refine (iInf_le
          (fun d : (M → ℝ) × (C → ℝ) ↦ T.trussLagrangian x u c d.1 d.2) (0, 0)).trans_eq ?_
      dsimp only
      rw [T.trussLagrangian_of_nonpos (r := 0) (fun _ ↦ le_rfl), T.complementaryObj_def]
      simp
    · by_cases hr : ∀ j, r j ≤ 0
      · rw [T.trussLagrangian_of_nonpos hr, EReal.coe_le_coe_iff, T.complementaryObj_def]
        have hqzero : ∑ e : M, q e * (c e - T.compatElongation u e) = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by rw [hc e, sub_self, mul_zero]
        have hnonpos := dotProduct_sub_mulVec_nonpos hr (T.nonPenetrating_iff.mp hu)
        linarith
      · rw [T.trussLagrangian_of_not_nonpos hr]
        exact le_top
  · rw [ite_eq_right_iff.mpr (fun h ↦ (huc h).elim)]
    refine eq_bot_of_forall_le_coe fun B ↦ ?_
    rw [T.complementaryFeasible_iff, T.nonPenetrating_iff, not_and_or] at huc
    rcases huc with hnc | hnu
    · push Not at hnc
      obtain ⟨e₀, he₀⟩ := hnc
      let δ : ℝ := c e₀ - T.compatElongation u e₀
      have hδ : δ ≠ 0 := sub_ne_zero.mpr he₀
      let q : M → ℝ := fun e ↦ if e = e₀ then (B - T.complementaryObj x u c) / (2 * δ) else 0
      refine (iInf_le _ (q, (0 : C → ℝ))).trans_eq ?_
      dsimp only
      rw [T.trussLagrangian_of_nonpos (r := 0) (fun _ ↦ le_rfl)]
      congr 1
      have hsum : ∑ e : M, q e * (c e - T.compatElongation u e) =
          (B - T.complementaryObj x u c) / 2 := by
        rw [Finset.sum_eq_single e₀]
        · dsimp [q]
          rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim)]
          change (B - T.complementaryObj x u c) / (2 * δ) * δ = _
          field_simp [hδ]
        · intro e _ hne
          simp [q, hne]
        · intro hmem
          exact (hmem (Finset.mem_univ e₀)).elim
      rw [T.complementaryObj_def] at hsum
      rw [zero_dotProduct, mul_zero, sub_zero, hsum]
      ring
    · push Not at hnu
      obtain ⟨j₀, hj₀⟩ := hnu
      let δ : ℝ := (T.contactNormal *ᵥ u) j₀ - T.gap j₀
      have hδ : 0 < δ := sub_pos.mpr hj₀
      let t : ℝ := min 0 ((B - T.complementaryObj x u c) / (2 * δ))
      let r : C → ℝ := fun j ↦ if j = j₀ then t else 0
      have hr : ∀ j, r j ≤ 0 := fun j ↦ by
        dsimp [r]
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      refine (iInf_le _ ((0 : M → ℝ), r)).trans ?_
      rw [T.trussLagrangian_of_nonpos hr, EReal.coe_le_coe_iff]
      have hdot : r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u) = -t * δ := by
        rw [dotProduct, Finset.sum_eq_single j₀]
        · dsimp [r, δ]
          rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim)]
          ring
        · intro j _ hne
          simp [r, hne]
        · intro hmem
          exact (hmem (Finset.mem_univ j₀)).elim
      have ht : t ≤ (B - T.complementaryObj x u c) / (2 * δ) := min_le_right _ _
      have hmul : 2 * δ * t ≤ B - T.complementaryObj x u c := by
        calc
          2 * δ * t ≤ 2 * δ * ((B - T.complementaryObj x u c) / (2 * δ)) :=
            mul_le_mul_of_nonneg_left ht (by positivity)
          _ = B - T.complementaryObj x u c := by field_simp [hδ.ne']
      rw [T.complementaryObj_def] at hmul
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, hdot]
      linarith

/-- Complementary compliance equals the minimax value `⨆ (u, c), ⨅ (q, r), L(u, c; q, r)`. -/
theorem complementaryCompliance_eq_iSup_iInf_trussLagrangian [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) :
    T.complementaryCompliance x =
      ⨆ p : (N → ℝ) × (M → ℝ), ⨅ d : (M → ℝ) × (C → ℝ), T.trussLagrangian x p.1 p.2 d.1 d.2 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [T.complementaryCompliance_le_iff]
    intro u c huc
    have heq : ((T.complementaryObj x u c : ℝ) : EReal) =
        ⨅ d : (M → ℝ) × (C → ℝ), T.trussLagrangian x u c d.1 d.2 := by
      rw [T.iInf_trussLagrangian_eq, ite_eq_left_iff.mpr (fun hn ↦ (hn huc).elim)]
    rw [heq]
    exact le_iSup (fun p : (N → ℝ) × (M → ℝ) ↦
      ⨅ d : (M → ℝ) × (C → ℝ), T.trussLagrangian x p.1 p.2 d.1 d.2) (u, c)
  · refine iSup_le fun ⟨u, c⟩ ↦ ?_
    rw [T.iInf_trussLagrangian_eq]
    split_ifs with huc
    · exact T.le_complementaryCompliance_of_feasible huc
    · exact bot_le

/-- For `0 < T.youngsModulus`, `∀ e, 0 < T.length e`, `∀ e, 0 ≤ x e`, `∀ j, r j ≤ 0`, and force
balance `∑ e, q e • T.compatVec e = T.load + T.contactNormalᵀ *ᵥ r`, the supremum of
`T.trussLagrangian x u c q r` over `(u, c)` equals the infimum of `T.trussDualObj w r` over
`w ≥ 0` satisfying `(T.length e / T.youngsModulus) * q e ^ 2 ≤ w e * x e`. -/
theorem iSup_trussLagrangian_eq_sInf [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e) {x : M → ℝ} (hx : ∀ e, 0 ≤ x e)
    (q : M → ℝ) {r : C → ℝ} (hr : ∀ j, r j ≤ 0)
    (hbal : ∑ e : M, q e • T.compatVec e = T.load + T.contactNormalᵀ *ᵥ r) :
    (⨆ p : (N → ℝ) × (M → ℝ), T.trussLagrangian x p.1 p.2 q r) =
      sInf ((fun w : M → ℝ ↦ (T.trussDualObj w r : EReal)) ''
        {w | (∀ e, 0 ≤ w e) ∧ ∀ e, (T.length e / T.youngsModulus) * q e ^ 2 ≤ w e * x e}) := by
  classical
  have hL (u : N → ℝ) (c : M → ℝ) :
      T.trussLagrangian x u c q r =
        ((∑ e : M, (2 * q e * c e - (T.youngsModulus / T.length e) * x e * c e ^ 2) -
          2 * (T.gap ⬝ᵥ r) : ℝ) : EReal) := by
    rw [trussLagrangian_eq_of_nonpos_expand T x u c q hr, hbal, sub_self, zero_dotProduct,
      mul_zero, zero_add]
  by_cases hzero : ∀ e, x e = 0 → q e = 0
  · let wStar : M → ℝ := fun e ↦
      if x e = 0 then 0 else ((T.length e / T.youngsModulus) * q e ^ 2) / x e
    let cStar : M → ℝ := fun e ↦
      if x e = 0 then 0 else q e / ((T.youngsModulus / T.length e) * x e)
    have hwStar_nonneg : ∀ e, 0 ≤ wStar e := fun e ↦ by
      dsimp [wStar]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (div_nonneg (hl e).le hE.le) (sq_nonneg _)) (hx e)
    have hwStar_quad : ∀ e, (T.length e / T.youngsModulus) * q e ^ 2 ≤ wStar e * x e := fun e ↦ by
      dsimp [wStar]
      split_ifs with hxe
      · simp [hxe, hzero e hxe]
      · rw [div_mul_cancel₀ _ hxe]
    have hcStar_val : ∀ e,
        2 * q e * cStar e - (T.youngsModulus / T.length e) * x e * cStar e ^ 2 = wStar e :=
      fun e ↦ by
        dsimp [cStar, wStar]
        split_ifs with hxe
        · simp [hxe, hzero e hxe]
        · have ha : (T.youngsModulus / T.length e) * x e ≠ 0 :=
            mul_ne_zero (div_ne_zero hE.ne' (hl e).ne') hxe
          field_simp [hE.ne', (hl e).ne', hxe, ha]
          ring
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨u, c⟩ ↦ le_sInf ?_
      rintro _ ⟨w, ⟨hw, hwx⟩, rfl⟩
      dsimp only
      rw [hL u c, T.trussDualObj_def, EReal.coe_le_coe_iff]
      have hterm : ∀ e : M,
          2 * q e * c e - (T.youngsModulus / T.length e) * x e * c e ^ 2 ≤ w e := fun e ↦ by
        rcases eq_or_lt_of_le (hx e) with hxe0 | hxe_pos
        · simp [← hxe0, hzero e hxe0.symm, hw e]
        · have ha_pos : 0 < (T.youngsModulus / T.length e) * x e :=
            mul_pos (div_pos hE (hl e)) hxe_pos
          have hmul :
              ((T.youngsModulus / T.length e) * x e) *
                  (2 * q e * c e - (T.youngsModulus / T.length e) * x e * c e ^ 2) ≤
                ((T.youngsModulus / T.length e) * x e) * w e := by
            have h1 : (T.youngsModulus / T.length e) * ((T.length e / T.youngsModulus) * q e ^ 2) ≤
                (T.youngsModulus / T.length e) * (w e * x e) :=
              mul_le_mul_of_nonneg_left (hwx e) (div_nonneg hE.le (hl e).le)
            have h2 : q e ^ 2 ≤ (T.youngsModulus / T.length e) * x e * w e := by
              have hcancel :
                  (T.youngsModulus / T.length e) * ((T.length e / T.youngsModulus) * q e ^ 2) =
                    q e ^ 2 := by
                field_simp [hE.ne', (hl e).ne']
              linarith
            nlinarith [sq_nonneg (q e - (T.youngsModulus / T.length e) * x e * c e)]
          exact le_of_mul_le_mul_left hmul ha_pos
      have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hterm e
      linarith
    · have hle :
          sInf ((fun w : M → ℝ ↦ (T.trussDualObj w r : EReal)) ''
              {w | (∀ e, 0 ≤ w e) ∧ ∀ e, (T.length e / T.youngsModulus) * q e ^ 2 ≤ w e * x e}) ≤
            (T.trussDualObj wStar r : EReal) :=
        sInf_le ⟨wStar, ⟨hwStar_nonneg, hwStar_quad⟩, rfl⟩
      refine hle.trans ?_
      refine le_trans (le_of_eq ?_)
        (le_iSup (fun p : (N → ℝ) × (M → ℝ) ↦ T.trussLagrangian x p.1 p.2 q r) (0, cStar))
      rw [hL 0 cStar, T.trussDualObj_def]
      congr 1
      simp_rw [hcStar_val]
  · push Not at hzero
    obtain ⟨e₀, hxe₀, hqe₀⟩ := hzero
    have hempty :
        {w : M → ℝ | (∀ e, 0 ≤ w e) ∧
          ∀ e, (T.length e / T.youngsModulus) * q e ^ 2 ≤ w e * x e} = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_and, not_forall]
      intro _
      refine ⟨e₀, ?_⟩
      rw [hxe₀, mul_zero, not_le]
      exact mul_pos (div_pos (hl e₀) hE) (sq_pos_of_ne_zero hqe₀)
    rw [hempty, Set.image_empty, sInf_empty]
    refine eq_top_of_forall_coe_le fun B ↦ ?_
    let c : M → ℝ := fun e ↦ if e = e₀ then (B + 2 * (T.gap ⬝ᵥ r)) / (2 * q e₀) else 0
    refine le_trans ?_ (le_iSup (fun p : (N → ℝ) × (M → ℝ) ↦ T.trussLagrangian x p.1 p.2 q r)
      (0, c))
    rw [hL 0 c]
    have hsum : ∑ e : M, (2 * q e * c e - (T.youngsModulus / T.length e) * x e * c e ^ 2) =
        B + 2 * (T.gap ⬝ᵥ r) := by
      rw [Finset.sum_eq_single e₀]
      · dsimp [c]
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim), hxe₀, mul_zero, zero_mul, sub_zero]
        field_simp [hqe₀]
      · intro e _ hne
        simp [c, hne]
      · intro hmem
        exact (hmem (Finset.mem_univ e₀)).elim
    rw [hsum]
    simp

/-- When the force balance equation fails, the supremum of `T.trussLagrangian x u c q r` over
`(u, c)` equals `⊤`. -/
theorem iSup_trussLagrangian_eq_top_of_not_bal [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (q : M → ℝ) (r : C → ℝ)
    (hnbal : ∑ e : M, q e • T.compatVec e ≠ T.load + T.contactNormalᵀ *ᵥ r) :
    (⨆ p : (N → ℝ) × (M → ℝ), T.trussLagrangian x p.1 p.2 q r) = ⊤ := by
  classical
  by_cases hr : ∀ j, r j ≤ 0
  · let res : N → ℝ := T.load + T.contactNormalᵀ *ᵥ r - ∑ e : M, q e • T.compatVec e
    have hres_ne : res ≠ 0 := sub_ne_zero.mpr hnbal.symm
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hres_ne
    simp only [Pi.zero_apply] at hi₀
    refine eq_top_of_forall_coe_le fun B ↦ ?_
    let u : N → ℝ := fun i ↦ if i = i₀ then (B + 2 * (T.gap ⬝ᵥ r)) / (2 * res i₀) else 0
    have hval : T.trussLagrangian x u 0 q r = (B : EReal) := by
      rw [trussLagrangian_eq_of_nonpos_expand T x u 0 q hr]
      have hdot : res ⬝ᵥ u = (B + 2 * (T.gap ⬝ᵥ r)) / 2 := by
        rw [dotProduct, Finset.sum_eq_single i₀]
        · dsimp [u]
          rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim)]
          field_simp [hi₀]
        · intro i _ hne
          simp [u, hne]
        · intro hmem
          exact (hmem (Finset.mem_univ i₀)).elim
      have hdot' : (T.load + T.contactNormalᵀ *ᵥ r - ∑ e : M, q e • T.compatVec e) ⬝ᵥ u =
          (B + 2 * (T.gap ⬝ᵥ r)) / 2 := hdot
      rw [hdot']
      congr 1
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero, Finset.sum_const_zero, add_zero]
      ring
    exact hval.ge.trans (le_iSup (fun p : (N → ℝ) × (M → ℝ) ↦ T.trussLagrangian x p.1 p.2 q r)
      (u, 0))
  · exact top_le_iff.mp <|
      (T.trussLagrangian_of_not_nonpos hr).symm.trans_le
        (le_iSup (fun p : (N → ℝ) × (M → ℝ) ↦ T.trussLagrangian x p.1 p.2 q r) (0, 0))

/-- When `r` has a strictly positive component, the supremum of `T.trussLagrangian x u c q r`
over `(u, c)` equals `⊤`. -/
theorem iSup_trussLagrangian_eq_top_of_not_nonpos [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (q : M → ℝ) {r : C → ℝ} (hnr : ¬ ∀ j, r j ≤ 0) :
    (⨆ p : (N → ℝ) × (M → ℝ), T.trussLagrangian x p.1 p.2 q r) = ⊤ :=
  top_le_iff.mp <|
    (T.trussLagrangian_of_not_nonpos hnr).symm.trans_le
      (le_iSup (fun p : (N → ℝ) × (M → ℝ) ↦ T.trussLagrangian x p.1 p.2 q r) (0, 0))

/-- For `0 < T.youngsModulus`, `∀ e, 0 < T.length e`, and `∀ e, 0 ≤ x e`, the dual Lagrangian
minimax evaluation `⨅ (q, r), ⨆ (u, c), T.trussLagrangian x u c q r` equals `T.trussDualVal x`.
-/
theorem iInf_iSup_trussLagrangian_eq_trussDualVal [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e) {x : M → ℝ} (hx : ∀ e, 0 ≤ x e) :
    (⨅ d : (M → ℝ) × (C → ℝ), ⨆ p : (N → ℝ) × (M → ℝ), T.trussLagrangian x p.1 p.2 d.1 d.2) =
      T.trussDualVal x := by
  refine le_antisymm ?_ ?_
  · rw [T.le_trussDualVal_iff]
    intro w q r hd
    obtain ⟨hw, hwx, hbal, hr⟩ := T.trussDualFeasible_iff.mp hd
    refine (iInf_le (fun d : (M → ℝ) × (C → ℝ) ↦
      ⨆ p : (N → ℝ) × (M → ℝ), T.trussLagrangian x p.1 p.2 d.1 d.2) (q, r)).trans ?_
    rw [T.iSup_trussLagrangian_eq_sInf hE hl hx q hr hbal]
    exact sInf_le ⟨w, ⟨hw, hwx⟩, rfl⟩
  · refine le_iInf fun ⟨q, r⟩ ↦ ?_
    by_cases hr : ∀ j, r j ≤ 0
    · by_cases hbal : ∑ e : M, q e • T.compatVec e = T.load + T.contactNormalᵀ *ᵥ r
      · rw [T.iSup_trussLagrangian_eq_sInf hE hl hx q hr hbal]
        refine le_sInf ?_
        rintro _ ⟨w, ⟨hw, hwx⟩, rfl⟩
        exact T.trussDualVal_le_of_feasible (T.trussDualFeasible_iff.mpr ⟨hw, hwx, hbal, hr⟩)
      · rw [T.iSup_trussLagrangian_eq_top_of_not_bal x q r hbal]
        exact le_top
    · rw [T.iSup_trussLagrangian_eq_top_of_not_nonpos x q hr]
      exact le_top

/-! ### 3. Repaired Truss Duality and Saddle Equality -/

private def trussB : M → Matrix N (Fin 1) ℝ :=
  fun e ↦ Matrix.of (fun i _ ↦ T.compatVec e i)

private def trussKappa : M → Matrix (Fin 1) (Fin 1) ℝ :=
  fun e ↦ Matrix.diagonal (fun _ : Fin 1 ↦ T.youngsModulus / T.length e)

private lemma posDef_trussKappa (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e) (e : M) :
    (trussKappa T e).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun _ ↦ div_pos hE (hl e)

private lemma blockStiffness_truss_eq [Fintype M] (x : M → ℝ) :
    blockStiffness (trussB T) (trussKappa T) x = T.stiffness x := by
  rw [blockStiffness_def]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    trussB, trussKappa, Matrix.of_apply, Matrix.diagonal_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte, smul_eq_mul, T.stiffness_apply]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

private lemma blockComplianceVal_truss_eq [Fintype M] [Fintype N] (x : M → ℝ) :
    blockComplianceVal (trussB T) (trussKappa T) (0 : Matrix Empty N ℝ)
        T.contactNormal T.gap T.load x =
      T.compliance x := by
  refine le_antisymm ?_ ?_
  · rw [blockComplianceVal_le_iff]
    intro u _ hC
    rw [blockStiffness_truss_eq, ← T.complianceObj_def]
    exact T.le_compliance_of_nonPenetrating (T.nonPenetrating_iff.mpr hC)
  · rw [T.compliance_le_iff]
    intro u hu
    rw [T.complianceObj_def, ← blockStiffness_truss_eq T x]
    exact le_blockComplianceVal (by ext ⟨⟩) (T.nonPenetrating_iff.mp hu)

private lemma trussKappa_inv_mulVec (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e)
    (e : M) (s : Fin 1 → ℝ) :
    (trussKappa T e)⁻¹ *ᵥ s = fun _ ↦ (T.length e / T.youngsModulus) * s 0 := by
  let v : Fin 1 → ℝ := fun _ ↦ (T.length e / T.youngsModulus) * s 0
  have hmul : trussKappa T e *ᵥ v = s := by
    ext i
    rw [Fin.eq_zero i]
    simp only [mulVec, dotProduct, trussKappa, Matrix.diagonal_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte, v]
    field_simp [hE.ne', (hl e).ne']
  have hdet : IsUnit (trussKappa T e).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_trussKappa T hE hl e).isUnit
  calc
    (trussKappa T e)⁻¹ *ᵥ s = (trussKappa T e)⁻¹ *ᵥ (trussKappa T e *ᵥ v) := by rw [hmul]
    _ = ((trussKappa T e)⁻¹ * trussKappa T e) *ᵥ v := Matrix.mulVec_mulVec _ _ _
    _ = v := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma blockDualFeasible_truss_iff [Fintype M] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e) {x w : M → ℝ}
    {s : M → Fin 1 → ℝ} {t : Empty → ℝ} {r : C → ℝ} :
    BlockDualFeasible (trussB T) (trussKappa T) (0 : Matrix Empty N ℝ) T.contactNormal T.load
        x w s t r ↔
      T.TrussDualFeasible x w (fun e ↦ s e 0) r := by
  rw [blockDualFeasible_iff, T.trussDualFeasible_iff]
  have hinv (e : M) :
      s e ⬝ᵥ ((trussKappa T e)⁻¹ *ᵥ s e) = (T.length e / T.youngsModulus) * (s e 0) ^ 2 := by
    rw [trussKappa_inv_mulVec T hE hl e (s e)]
    simp [dotProduct, sq]
    ring
  have hsum : ∑ e : M, trussB T e *ᵥ s e = ∑ e : M, (s e 0) • T.compatVec e := by
    ext i
    simp [mulVec, dotProduct, trussB, Finset.sum_apply, mul_comm]
  have hD : (0 : Matrix Empty N ℝ)ᵀ *ᵥ t = 0 := by
    simp [Matrix.transpose_zero]
  simp only [hinv, hsum, hD, add_zero]

private lemma blockDualVal_truss_eq [Fintype M] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e) (x : M → ℝ) :
    blockDualVal (trussB T) (trussKappa T) (0 : Matrix Empty N ℝ) T.contactNormal T.gap T.load x =
      T.trussDualVal x := by
  refine le_antisymm ?_ ?_
  · rw [T.le_trussDualVal_iff]
    intro w q r hd
    have hbd : BlockDualFeasible (trussB T) (trussKappa T) (0 : Matrix Empty N ℝ)
        T.contactNormal T.load x w (fun e _ ↦ q e) (0 : Empty → ℝ) r :=
      (blockDualFeasible_truss_iff T hE hl).mpr hd
    exact (blockDualVal_le_of_feasible hbd).trans_eq (by rw [T.trussDualObj_def])
  · rw [le_blockDualVal_iff]
    intro w s t r hd
    have htd : T.TrussDualFeasible x w (fun e ↦ s e 0) r :=
      (blockDualFeasible_truss_iff T hE hl).mp hd
    exact (T.trussDualVal_le_of_feasible htd).trans_eq (by rw [T.trussDualObj_def])

/-- Unconditional weak duality between primal compliance and the repaired truss dual compliance
problem for `0 < T.youngsModulus`, `∀ e, 0 < T.length e`, and `∀ e, 0 ≤ x e`. -/
theorem compliance_le_trussDualVal [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e) {x : M → ℝ} (hx : ∀ e, 0 ≤ x e) :
    T.compliance x ≤ T.trussDualVal x := by
  rw [← blockComplianceVal_truss_eq T x, ← blockDualVal_truss_eq T hE hl x]
  exact blockComplianceVal_le_blockDualVal (trussB T) (trussKappa T) (0 : Matrix Empty N ℝ)
    T.contactNormal T.gap T.load x (posDef_trussKappa T hE hl) hx

/-- Strong Lagrange duality between primal compliance and the repaired truss dual compliance
problem for `0 < T.youngsModulus`, `∀ e, 0 < T.length e`, `∀ e, 0 ≤ x e`, and nonempty
non-penetrating displacement set `∃ u, T.NonPenetrating u`. -/
theorem compliance_eq_trussDualVal_of_nonempty [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e)
    (hfeas : ∃ u, T.NonPenetrating u) {x : M → ℝ} (hx : ∀ e, 0 ≤ x e) :
    T.compliance x = T.trussDualVal x := by
  rw [← blockComplianceVal_truss_eq T x, ← blockDualVal_truss_eq T hE hl x]
  obtain ⟨u, hu⟩ := hfeas
  exact blockComplianceVal_eq_blockDualVal (trussB T) (trussKappa T) (0 : Matrix Empty N ℝ)
    T.contactNormal T.gap T.load x (posDef_trussKappa T hE hl) hx
    ⟨u, by ext ⟨⟩, T.nonPenetrating_iff.mp hu⟩

/-- Strong Lagrange duality between primal compliance and the repaired truss dual compliance
problem for `0 < T.youngsModulus`, `∀ e, 0 < T.length e`, `∀ j, 0 ≤ T.gap j`, and
`∀ e, 0 ≤ x e`. -/
theorem compliance_eq_trussDualVal [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e)
    (hg : ∀ j, 0 ≤ T.gap j) {x : M → ℝ} (hx : ∀ e, 0 ≤ x e) :
    T.compliance x = T.trussDualVal x :=
  T.compliance_eq_trussDualVal_of_nonempty hE hl ⟨0, T.nonPenetrating_zero hg⟩ hx

/-- Saddle-point minimax equality for the complementary compliance Lagrangian under
`0 < T.youngsModulus`, `∀ e, 0 < T.length e`, `∀ j, 0 ≤ T.gap j`, and `∀ e, 0 ≤ x e`. -/
theorem iSup_iInf_trussLagrangian_eq_iInf_iSup_trussLagrangian [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e)
    (hg : ∀ j, 0 ≤ T.gap j) {x : M → ℝ} (hx : ∀ e, 0 ≤ x e) :
    (⨆ p : (N → ℝ) × (M → ℝ), ⨅ d : (M → ℝ) × (C → ℝ), T.trussLagrangian x p.1 p.2 d.1 d.2) =
      ⨅ d : (M → ℝ) × (C → ℝ), ⨆ p : (N → ℝ) × (M → ℝ), T.trussLagrangian x p.1 p.2 d.1 d.2 := by
  rw [← T.complementaryCompliance_eq_iSup_iInf_trussLagrangian,
    ← T.compliance_eq_complementaryCompliance, T.compliance_eq_trussDualVal hE hl hg hx,
    ← T.iInf_iSup_trussLagrangian_eq_trussDualVal hE hl hx]

/-! ### 4. SOCP Topology Optimization Equivalence -/

/-- Weak duality lower bound `T.designPrimalVal v ≤ T.trussSOCPVal v` for volume-constrained
truss topology optimization under `0 < T.youngsModulus` and `∀ e, 0 < T.length e`. -/
theorem designPrimalVal_le_trussSOCPVal [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e) (v : ℝ) :
    T.designPrimalVal v ≤ T.trussSOCPVal v := by
  rw [T.le_trussSOCPVal_iff]
  intro x w q r hd
  obtain ⟨hd_dual, hd_des⟩ := T.trussSOCPFeasible_iff.mp hd
  have hx : ∀ e, 0 ≤ x e := (T.designFeasible_iff.mp hd_des).1
  exact (T.designPrimalVal_le_of_feasible hd_des).trans <|
    (T.compliance_le_trussDualVal hE hl hx).trans (T.trussDualVal_le_of_feasible hd_dual)

/-- Exact equivalence between the primal topology optimization problem and the repaired truss
SOCP formulation for `0 < T.youngsModulus`, `∀ e, 0 < T.length e`, and nonempty
non-penetrating displacement set `∃ u, T.NonPenetrating u`. -/
theorem designPrimalVal_eq_trussSOCPVal_of_nonempty [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e)
    (hfeas : ∃ u, T.NonPenetrating u) (v : ℝ) :
    T.designPrimalVal v = T.trussSOCPVal v := by
  refine le_antisymm (T.designPrimalVal_le_trussSOCPVal hE hl v) ?_
  rw [T.le_designPrimalVal_iff]
  intro x hx_des
  have hx : ∀ e, 0 ≤ x e := (T.designFeasible_iff.mp hx_des).1
  rw [T.compliance_eq_trussDualVal_of_nonempty hE hl hfeas hx, T.le_trussDualVal_iff]
  intro w q r hd_dual
  exact T.trussSOCPVal_le_of_feasible (T.trussSOCPFeasible_iff.mpr ⟨hd_dual, hx_des⟩)

/-- Exact equivalence between the primal topology optimization problem and the repaired truss
SOCP formulation for `0 < T.youngsModulus`, `∀ e, 0 < T.length e`, and `∀ j, 0 ≤ T.gap j`. -/
theorem designPrimalVal_eq_trussSOCPVal [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e)
    (hg : ∀ j, 0 ≤ T.gap j) (v : ℝ) :
    T.designPrimalVal v = T.trussSOCPVal v :=
  T.designPrimalVal_eq_trussSOCPVal_of_nonempty hE hl ⟨0, T.nonPenetrating_zero hg⟩ v

/-- Characterization of repaired truss SOCP feasibility in terms of the rotated second-order cone
`Papers.arxiv_2011_07732.isRotatedSOC`, for `0 < T.youngsModulus` and `∀ e, 0 < T.length e`. -/
theorem trussSOCPFeasible_iff_rotatedSOC [Fintype M] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e)
    {v : ℝ} {x w q : M → ℝ} {r : C → ℝ} :
    T.TrussSOCPFeasible v x w q r ↔
      (∀ e, isRotatedSOC (fun _ : Fin 1 ↦ √(T.length e / T.youngsModulus) * q e) (w e) (x e)) ∧
      (∑ e : M, q e • T.compatVec e = T.load + T.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0) ∧
      T.length ⬝ᵥ x ≤ v := by
  rw [T.trussSOCPFeasible_iff, T.trussDualFeasible_iff, T.designFeasible_iff]
  have hrot (e : M) :
      isRotatedSOC (fun _ : Fin 1 ↦ √(T.length e / T.youngsModulus) * q e) (w e) (x e) ↔
        (T.length e / T.youngsModulus) * q e ^ 2 ≤ w e * x e ∧ 0 ≤ w e ∧ 0 ≤ x e := by
    rw [isRotatedSOC_finOne_iff, mul_pow, Real.sq_sqrt (div_nonneg (hl e).le hE.le)]
  simp only [hrot, forall_and]
  tauto

/-- Characterization of repaired truss SOCP feasibility in terms of Lorentz second-order cone
membership `ProperCone.secondOrderCone`, for `0 < T.youngsModulus` and `∀ e, 0 < T.length e`. -/
theorem trussSOCPFeasible_iff_mem_secondOrderCone [Fintype M] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e)
    {v : ℝ} {x w q : M → ℝ} {r : C → ℝ} :
    T.TrussSOCPFeasible v x w q r ↔
      (∀ e, WithLp.toLp 2 (w e + x e, WithLp.toLp 2 (w e - x e,
          (2 : ℝ) • (WithLp.toLp 2
            (fun _ : Fin 1 ↦ √(T.length e / T.youngsModulus) * q e) :
            EuclideanSpace ℝ (Fin 1)))) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) ∧
      (∑ e : M, q e • T.compatVec e = T.load + T.contactNormalᵀ *ᵥ r) ∧
      (∀ j, r j ≤ 0) ∧
      T.length ⬝ᵥ x ≤ v := by
  rw [T.trussSOCPFeasible_iff_rotatedSOC hE hl]
  simp only [isRotatedSOC_iff_mem_secondOrderCone]

/-! ### 5. Remark 3: Displacement Lagrangian and Nonconvex Formulations -/

/-- Infimum of the displacement Lagrangian `T.hatLagrangian x u r` over contact reactions `r`
recovers `T.complianceObj x u` on `T.NonPenetrating u` and `⊥` elsewhere. -/
theorem iInf_hatLagrangian_eq [Fintype M] [Fintype N] [Fintype C] (x : M → ℝ) (u : N → ℝ) :
    (⨅ r : C → ℝ, T.hatLagrangian x u r) =
      @ite EReal (T.NonPenetrating u) (Classical.propDecidable _)
        ((T.complianceObj x u : ℝ) : EReal) ⊥ := by
  classical
  by_cases hu : T.NonPenetrating u
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hu).elim)]
    refine le_antisymm ?_ (le_iInf fun r ↦ ?_)
    · refine (iInf_le (fun r : C → ℝ ↦ T.hatLagrangian x u r) 0).trans_eq ?_
      rw [T.hatLagrangian_of_nonpos (r := 0) (fun _ ↦ le_rfl), T.complianceObj_def]
      simp
    · by_cases hr : ∀ j, r j ≤ 0
      · rw [T.hatLagrangian_of_nonpos hr, EReal.coe_le_coe_iff, T.complianceObj_def]
        have hnonpos := dotProduct_sub_mulVec_nonpos hr (T.nonPenetrating_iff.mp hu)
        linarith
      · rw [T.hatLagrangian_of_not_nonpos hr]
        exact le_top
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
    refine eq_bot_of_forall_le_coe fun B ↦ ?_
    rw [T.nonPenetrating_iff, not_forall] at hu
    obtain ⟨j₀, hj₀⟩ := hu
    rw [not_le] at hj₀
    let δ : ℝ := (T.contactNormal *ᵥ u) j₀ - T.gap j₀
    have hδ : 0 < δ := sub_pos.mpr hj₀
    let t : ℝ := min 0 ((B - T.complianceObj x u) / (2 * δ))
    let r : C → ℝ := fun j ↦ if j = j₀ then t else 0
    have hr : ∀ j, r j ≤ 0 := fun j ↦ by
      dsimp [r]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    refine (iInf_le _ r).trans ?_
    rw [T.hatLagrangian_of_nonpos hr, EReal.coe_le_coe_iff]
    have hdot : r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u) = -t * δ := by
      rw [dotProduct, Finset.sum_eq_single j₀]
      · dsimp [r, δ]
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim)]
        ring
      · intro j _ hne
        simp [r, hne]
      · intro hmem
        exact (hmem (Finset.mem_univ j₀)).elim
    have ht : t ≤ (B - T.complianceObj x u) / (2 * δ) := min_le_right _ _
    have hmul : 2 * δ * t ≤ B - T.complianceObj x u := by
      calc
        2 * δ * t ≤ 2 * δ * ((B - T.complianceObj x u) / (2 * δ)) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
        _ = B - T.complianceObj x u := by field_simp [hδ.ne']
    rw [T.complianceObj_def] at hmul
    rw [hdot]
    linarith

/-- Primal compliance equals the minimax value `⨆ u, ⨅ r, T.hatLagrangian x u r`. -/
theorem compliance_eq_iSup_iInf_hatLagrangian [Fintype M] [Fintype N] [Fintype C] (x : M → ℝ) :
    T.compliance x = ⨆ u : N → ℝ, ⨅ r : C → ℝ, T.hatLagrangian x u r := by
  classical
  refine le_antisymm ?_ ?_
  · rw [T.compliance_le_iff]
    intro u hu
    have heq : ((T.complianceObj x u : ℝ) : EReal) = ⨅ r : C → ℝ, T.hatLagrangian x u r := by
      rw [T.iInf_hatLagrangian_eq, ite_eq_left_iff.mpr (fun hn ↦ (hn hu).elim)]
    rw [heq]
    exact le_iSup (fun u : N → ℝ ↦ ⨅ r : C → ℝ, T.hatLagrangian x u r) u
  · refine iSup_le fun u ↦ ?_
    rw [T.iInf_hatLagrangian_eq]
    split_ifs with hu
    · exact T.le_compliance_of_nonPenetrating hu
    · exact bot_le

/-- Supremum of `T.hatLagrangian x u r` over `u` for `0 ≤ T.youngsModulus`,
`∀ e, 0 < T.length e`, `∀ e, 0 ≤ x e`, and `∀ j, r j ≤ 0` equals the equilibrium-constrained
quadratic minimum. -/
theorem iSup_hatLagrangian_eq [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 ≤ T.youngsModulus) (hl : ∀ e, 0 < T.length e) {x : M → ℝ} (hx : ∀ e, 0 ≤ x e)
    {r : C → ℝ} (hr : ∀ j, r j ≤ 0) :
    (⨆ u : N → ℝ, T.hatLagrangian x u r) =
      sInf ((fun u : N → ℝ ↦ ((u ⬝ᵥ (T.stiffness x *ᵥ u) - 2 * (T.gap ⬝ᵥ r) : ℝ) : EReal)) ''
        {u | T.stiffness x *ᵥ u = T.load + T.contactNormalᵀ *ᵥ r}) := by
  classical
  let K := T.stiffness x
  let b := T.load + T.contactNormalᵀ *ᵥ r
  have hK : K.PosSemidef := T.posSemidef_stiffness hE hl hx
  have hK_symm : K.IsSymm := T.isSymm_stiffness x
  have hhat (u : N → ℝ) :
      T.hatLagrangian x u r =
        ((2 * (b ⬝ᵥ u) - u ⬝ᵥ (K *ᵥ u) - 2 * (T.gap ⬝ᵥ r) : ℝ) : EReal) := by
    rw [T.hatLagrangian_of_nonpos hr]
    congr 1
    have hCn : r ⬝ᵥ (T.contactNormal *ᵥ u) = (T.contactNormalᵀ *ᵥ r) ⬝ᵥ u :=
      (transpose_mulVec_dotProduct T.contactNormal r u).symm
    have hgap : r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u) =
        T.gap ⬝ᵥ r - (T.contactNormalᵀ *ᵥ r) ⬝ᵥ u := by
      rw [dotProduct_sub, dotProduct_comm r T.gap, hCn]
    have hb : b ⬝ᵥ u = T.load ⬝ᵥ u + (T.contactNormalᵀ *ᵥ r) ⬝ᵥ u := add_dotProduct _ _ _
    linarith
  by_cases hex : ∃ uStar : N → ℝ, K *ᵥ uStar = b
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun u ↦ le_sInf ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [hhat u, EReal.coe_le_coe_iff]
      have hquad_nn : 0 ≤ (v - u) ⬝ᵥ (K *ᵥ (v - u)) := by
        simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg (v - u)
      have hcomm : v ⬝ᵥ (K *ᵥ u) = u ⬝ᵥ (K *ᵥ v) := by
        calc
          v ⬝ᵥ (K *ᵥ u) = (v ᵥ* K) ⬝ᵥ u := Matrix.dotProduct_mulVec v K u
          _ = (Kᵀ *ᵥ v) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose]
          _ = (K *ᵥ v) ⬝ᵥ u := by rw [hK_symm.eq]
          _ = u ⬝ᵥ (K *ᵥ v) := dotProduct_comm _ _
      have hquad_exp :
          (v - u) ⬝ᵥ (K *ᵥ (v - u)) =
            v ⬝ᵥ (K *ᵥ v) - 2 * (u ⬝ᵥ (K *ᵥ v)) + u ⬝ᵥ (K *ᵥ u) := by
        simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hcomm]
        ring
      have hbv : u ⬝ᵥ (K *ᵥ v) = b ⬝ᵥ u := by
        rw [hv, dotProduct_comm]
      linarith
    · obtain ⟨uStar, huStar⟩ := hex
      have hle :
          sInf ((fun u : N → ℝ ↦
              ((u ⬝ᵥ (T.stiffness x *ᵥ u) - 2 * (T.gap ⬝ᵥ r) : ℝ) : EReal)) ''
              {u | T.stiffness x *ᵥ u = T.load + T.contactNormalᵀ *ᵥ r}) ≤
            ((uStar ⬝ᵥ (T.stiffness x *ᵥ uStar) - 2 * (T.gap ⬝ᵥ r) : ℝ) : EReal) :=
        sInf_le ⟨uStar, huStar, rfl⟩
      refine hle.trans ?_
      refine le_trans (le_of_eq ?_) (le_iSup (fun u : N → ℝ ↦ T.hatLagrangian x u r) uStar)
      rw [hhat uStar]
      congr 1
      have hb_u : b ⬝ᵥ uStar = uStar ⬝ᵥ (K *ᵥ uStar) := by
        rw [← huStar, dotProduct_comm]
      dsimp only [K]
      linarith
  · have hempty : {u : N → ℝ | K *ᵥ u = b} = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
      exact fun hu ↦ hex ⟨u, hu⟩
    rw [hempty, Set.image_empty, sInf_empty]
    let bLp : EuclideanSpace ℝ N := WithLp.toLp 2 b
    let W : Submodule ℝ (EuclideanSpace ℝ N) := LinearMap.range K.toEuclideanLin
    obtain ⟨w, hw, d, hd, hwd⟩ := W.exists_add_mem_mem_orthogonal bLp
    have hd_ne : d ≠ 0 := by
      intro hd0
      rw [hd0, add_zero] at hwd
      rw [← hwd] at hw
      obtain ⟨u₀, hu₀⟩ := hw
      have hu₀' : K *ᵥ u₀.ofLp = b := by
        have h1 := congrArg WithLp.ofLp hu₀
        simpa [Matrix.toLpLin_apply, bLp] using h1
      exact hex ⟨u₀.ofLp, hu₀'⟩
    have hd_inner_K : d.ofLp ⬝ᵥ (K *ᵥ d.ofLp) = 0 := by
      have hmem : K.toEuclideanLin d ∈ W := LinearMap.mem_range_self _ d
      have hinner : ⟪K.toEuclideanLin d, d⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hmem hd
      have heq : ⟪K.toEuclideanLin d, d⟫_ℝ = d.ofLp ⬝ᵥ (K *ᵥ d.ofLp) := by
        rw [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp
      exact heq.symm.trans hinner
    have hKd : K *ᵥ d.ofLp = 0 := by
      refine hK.dotProduct_mulVec_zero_iff.mp ?_
      simpa only [star_trivial] using hd_inner_K
    have hbd_pos : 0 < b ⬝ᵥ d.ofLp := by
      have hinner_w : ⟪w, d⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hw hd
      have hinner_b : ⟪bLp, d⟫_ℝ = ⟪d, d⟫_ℝ := by
        rw [hwd, inner_add_left, hinner_w, zero_add]
      have hnorm_pos : 0 < ⟪d, d⟫_ℝ := real_inner_self_pos.mpr hd_ne
      have heq : ⟪bLp, d⟫_ℝ = b ⬝ᵥ d.ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [bLp, dotProduct_comm]
      exact heq ▸ hinner_b.symm ▸ hnorm_pos
    refine eq_top_of_forall_coe_le fun B ↦ ?_
    let t : ℝ := (B + 2 * (T.gap ⬝ᵥ r)) / (2 * (b ⬝ᵥ d.ofLp))
    refine le_trans ?_ (le_iSup (fun u : N → ℝ ↦ T.hatLagrangian x u r) (t • d.ofLp))
    rw [hhat (t • d.ofLp)]
    have hKt : K *ᵥ (t • d.ofLp) = 0 := by
      rw [Matrix.mulVec_smul, hKd, smul_zero]
    have hbt : b ⬝ᵥ (t • d.ofLp) = (B + 2 * (T.gap ⬝ᵥ r)) / 2 := by
      rw [dotProduct_smul, smul_eq_mul]
      dsimp [t]
      field_simp [hbd_pos.ne']
    rw [hKt, dotProduct_zero, sub_zero, hbt, EReal.coe_le_coe_iff]
    linarith

/-- Equivalence between the primal topology optimization problem and the nonconvex equilibrium
formulation `T.notRecommendedVal v` for `0 ≤ T.youngsModulus`, `∀ e, 0 < T.length e`, and
`∀ j, 0 ≤ T.gap j`. -/
theorem designPrimalVal_eq_notRecommendedVal [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 ≤ T.youngsModulus) (hl : ∀ e, 0 < T.length e) (hg : ∀ j, 0 ≤ T.gap j) (v : ℝ) :
    T.designPrimalVal v = T.notRecommendedVal v := by
  have hfeas :
      ∃ u : N → ℝ, (0 : Matrix Empty N ℝ) *ᵥ u = 0 ∧ ∀ j, (T.contactNormal *ᵥ u) j ≤ T.gap j :=
    ⟨0, by ext ⟨⟩, T.nonPenetrating_iff.mp (T.nonPenetrating_zero hg)⟩
  have hcomp_eq {x : M → ℝ} (hx : ∀ e, 0 ≤ x e) :
      T.compliance x =
        sInf ((fun d : (N → ℝ) × (Empty → ℝ) × (C → ℝ) ↦
            ((d.1 ⬝ᵥ (T.stiffness x *ᵥ d.1) - 2 * (T.gap ⬝ᵥ d.2.2) : ℝ) : EReal)) ''
          {d | T.stiffness x *ᵥ d.1 =
              T.load + (0 : Matrix Empty N ℝ)ᵀ *ᵥ d.2.1 + T.contactNormalᵀ *ᵥ d.2.2 ∧
            ∀ j, d.2.2 j ≤ 0}) := by
    have hK := T.posSemidef_stiffness hE hl hx
    have hset :
        {u : N → ℝ | T.NonPenetrating u} =
          {u | (0 : Matrix Empty N ℝ) *ᵥ u = 0 ∧ ∀ j, (T.contactNormal *ᵥ u) j ≤ T.gap j} := by
      ext u
      simp
    rw [T.compliance_def]
    simp_rw [T.complianceObj_def]
    rw [hset]
    exact quadratic_compliance_eq_equilibriumDualVal (T.stiffness x) (0 : Matrix Empty N ℝ)
      T.contactNormal T.gap T.load hK hfeas
  refine le_antisymm ?_ ?_
  · rw [T.notRecommendedVal_def, le_sInf_iff]
    rintro _ ⟨⟨x, u, r⟩, hnr, rfl⟩
    obtain ⟨hbal, hr, hx_des⟩ := T.notRecommendedFeasible_iff.mp hnr
    have hx : ∀ e, 0 ≤ x e := (T.designFeasible_iff.mp hx_des).1
    refine (T.designPrimalVal_le_of_feasible hx_des).trans ?_
    rw [hcomp_eq hx]
    refine sInf_le ⟨(u, (0 : Empty → ℝ), r), ⟨?_, hr⟩, rfl⟩
    simp [Matrix.transpose_zero, hbal]
  · rw [T.le_designPrimalVal_iff]
    intro x hx_des
    have hx : ∀ e, 0 ≤ x e := (T.designFeasible_iff.mp hx_des).1
    rw [hcomp_eq hx, le_sInf_iff]
    rintro _ ⟨⟨u, t, r⟩, ⟨hbal, hr⟩, rfl⟩
    simp only [Matrix.transpose_zero, zero_mulVec, add_zero] at hbal
    exact T.notRecommendedVal_le_of_feasible (T.notRecommendedFeasible_iff.mpr ⟨hbal, hr, hx_des⟩)

/-- For `0 < ε`, `0 < T.youngsModulus`, `∀ e, 0 < T.length e`, `∀ j, 0 ≤ T.gap j`, and positive
definite `T.stiffness (fun _ ↦ 1)`, the inverse-stiffness formulation `T.invStiffnessVal ε v`
equals the infimum of compliance over designs with `x ≥ ε 1` and `lᵀ x ≤ v`. -/
theorem invStiffnessVal_eq [Fintype M] [Fintype N] [Fintype C] [DecidableEq N]
    (hK1 : (T.stiffness (fun _ ↦ 1)).PosDef) (hE : 0 < T.youngsModulus)
    (hl : ∀ e, 0 < T.length e) (hg : ∀ j, 0 ≤ T.gap j) {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    T.invStiffnessVal ε v = sInf (T.compliance '' {x | (∀ e, ε ≤ x e) ∧ T.length ⬝ᵥ x ≤ v}) := by
  have hfeas :
      ∃ u : N → ℝ, (0 : Matrix Empty N ℝ) *ᵥ u = 0 ∧ ∀ j, (T.contactNormal *ᵥ u) j ≤ T.gap j :=
    ⟨0, by ext ⟨⟩, T.nonPenetrating_iff.mp (T.nonPenetrating_zero hg)⟩
  have hcomp_eq {x : M → ℝ} (hx : ∀ e, 0 < x e) :
      T.compliance x =
        sInf ((fun d : (N → ℝ) × (C → ℝ) ↦
            ((d.1 ⬝ᵥ (T.stiffness x *ᵥ d.1) - 2 * (T.gap ⬝ᵥ d.2) : ℝ) : EReal)) ''
          {d | T.stiffness x *ᵥ d.1 = T.load + T.contactNormalᵀ *ᵥ d.2 ∧ ∀ j, d.2 j ≤ 0}) := by
    have hK := (T.posDef_stiffness_of_posDef_ones hK1 hE hl hx).posSemidef
    have hset :
        {u : N → ℝ | T.NonPenetrating u} =
          {u | (0 : Matrix Empty N ℝ) *ᵥ u = 0 ∧ ∀ j, (T.contactNormal *ᵥ u) j ≤ T.gap j} := by
      ext u
      simp
    rw [T.compliance_def]
    simp_rw [T.complianceObj_def]
    rw [hset, quadratic_compliance_eq_equilibriumDualVal (T.stiffness x) (0 : Matrix Empty N ℝ)
      T.contactNormal T.gap T.load hK hfeas]
    refine le_antisymm (le_sInf ?_) (le_sInf ?_)
    · rintro _ ⟨⟨u, r⟩, ⟨hbal, hr⟩, rfl⟩
      exact sInf_le ⟨(u, (0 : Empty → ℝ), r), ⟨by simp [Matrix.transpose_zero, hbal], hr⟩, rfl⟩
    · rintro _ ⟨⟨u, t, r⟩, ⟨hbal, hr⟩, rfl⟩
      simp only [Matrix.transpose_zero, zero_mulVec, add_zero] at hbal
      exact sInf_le ⟨(u, r), ⟨hbal, hr⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [le_sInf_iff]
    rintro _ ⟨x, ⟨hx_eps, hx_vol⟩, rfl⟩
    have hx_pos : ∀ e, 0 < x e := fun e ↦ lt_of_lt_of_le hε (hx_eps e)
    have hKx := T.posDef_stiffness_of_posDef_ones hK1 hE hl hx_pos
    have hdet : IsUnit (T.stiffness x).det := (Matrix.isUnit_iff_isUnit_det _).mp hKx.isUnit
    rw [hcomp_eq hx_pos, le_sInf_iff]
    rintro _ ⟨d, ⟨hbal, hr⟩, rfl⟩
    rcases d with ⟨u, r⟩
    dsimp only at hbal hr ⊢
    let ζ : N → ℝ := T.load + T.contactNormalᵀ *ᵥ r
    have hu_inv : (T.stiffness x)⁻¹ *ᵥ ζ = u := by
      calc
        (T.stiffness x)⁻¹ *ᵥ ζ = (T.stiffness x)⁻¹ *ᵥ (T.stiffness x *ᵥ u) := by
          dsimp only [ζ]
          rw [← hbal]
        _ = ((T.stiffness x)⁻¹ * T.stiffness x) *ᵥ u := Matrix.mulVec_mulVec _ _ _
        _ = u := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hquad : ζ ⬝ᵥ ((T.stiffness x)⁻¹ *ᵥ ζ) = u ⬝ᵥ (T.stiffness x *ᵥ u) := by
      rw [hu_inv]
      dsimp only [ζ]
      rw [← hbal, dotProduct_comm]
    rw [← hquad, T.invStiffnessVal_def]
    exact sInf_le ⟨(x, ζ, r), ⟨rfl, hr, hx_eps, hx_vol⟩, rfl⟩
  · rw [T.invStiffnessVal_def, le_sInf_iff]
    rintro _ ⟨d, ⟨hζ, hr, hx_eps, hx_vol⟩, rfl⟩
    rcases d with ⟨x, ζ, r⟩
    dsimp only at hζ hr hx_eps hx_vol ⊢
    have hx_pos : ∀ e, 0 < x e := fun e ↦ lt_of_lt_of_le hε (hx_eps e)
    have hKx := T.posDef_stiffness_of_posDef_ones hK1 hE hl hx_pos
    have hdet : IsUnit (T.stiffness x).det := (Matrix.isUnit_iff_isUnit_det _).mp hKx.isUnit
    let u : N → ℝ := (T.stiffness x)⁻¹ *ᵥ ζ
    have hbal : T.stiffness x *ᵥ u = T.load + T.contactNormalᵀ *ᵥ r := by
      calc
        T.stiffness x *ᵥ u = (T.stiffness x * (T.stiffness x)⁻¹) *ᵥ ζ :=
          Matrix.mulVec_mulVec _ _ _
        _ = ζ := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
        _ = T.load + T.contactNormalᵀ *ᵥ r := hζ
    have hquad : u ⬝ᵥ (T.stiffness x *ᵥ u) = ζ ⬝ᵥ ((T.stiffness x)⁻¹ *ᵥ ζ) := by
      rw [hbal, ← hζ, dotProduct_comm]
    have hle : sInf (T.compliance '' {x | (∀ e, ε ≤ x e) ∧ T.length ⬝ᵥ x ≤ v}) ≤ T.compliance x :=
      sInf_le ⟨x, ⟨hx_eps, hx_vol⟩, rfl⟩
    refine hle.trans ?_
    rw [hcomp_eq hx_pos, ← hquad]
    exact sInf_le ⟨(u, r), ⟨hbal, hr⟩, rfl⟩

/-- Under `0 < ε`, `0 < T.youngsModulus`, `∀ e, 0 < T.length e`, `∀ j, 0 ≤ T.gap j`, and positive
definite `T.stiffness (fun _ ↦ 1)`, the volume-constrained truss topology design problem is bounded
above by `T.invStiffnessVal ε v`. -/
theorem designPrimalVal_le_invStiffnessVal [Fintype M] [Fintype N] [Fintype C] [DecidableEq N]
    (hK1 : (T.stiffness (fun _ ↦ 1)).PosDef) (hE : 0 < T.youngsModulus)
    (hl : ∀ e, 0 < T.length e) (hg : ∀ j, 0 ≤ T.gap j) {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    T.designPrimalVal v ≤ T.invStiffnessVal ε v := by
  rw [T.invStiffnessVal_eq hK1 hE hl hg hε v, le_sInf_iff]
  rintro _ ⟨x, ⟨hx_eps, hx_vol⟩, rfl⟩
  exact T.designPrimalVal_le_of_feasible
    (T.designFeasible_iff.mpr ⟨fun e ↦ hε.le.trans (hx_eps e), hx_vol⟩)

end CoreTrussDuality

end ContactTruss

end Papers.arxiv_2011_07732

end

end
