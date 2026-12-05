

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

public import Papers.arxiv_2011_07732.TrussDuality
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Topology.Sion
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Truss Perturbation Function, Fenchel Conjugates, Sion Minimax, and QP/LP Equivalences

Convex-analytic perturbation framework for unilateral contact truss topology optimization,
establishing equivalences among the primal design problem, Fenchel conjugate dual, Sion minimax,
epigraph LP/conic, symmetric box QP, and displacement-only `psiDual` formulations.

## Main declarations

- `Papers.arxiv_2011_07732.ContactTruss.perturbationFun`,
  `Papers.arxiv_2011_07732.ContactTruss.convex_epigraph_perturbationFun`,
  `Papers.arxiv_2011_07732.ContactTruss.lowerSemicontinuous_perturbationFun`,
  `Papers.arxiv_2011_07732.ContactTruss.isClosed_epigraph_perturbationFun`,
  `Papers.arxiv_2011_07732.ContactTruss.iSup_neg_perturbation_zero_eq_compliance`,
  `Papers.arxiv_2011_07732.ContactTruss.designPrimalVal_eq_sInf_iSup_neg_perturbation`.
- `Papers.arxiv_2011_07732.ContactTruss.sup_sub_perturbation_eq_trussLagrangian`,
  `Papers.arxiv_2011_07732.ContactTruss.perturbation_eq_iSup_sub_trussLagrangian`,
  `Papers.arxiv_2011_07732.ContactTruss.perturbation_zero_eq_neg_iInf_trussLagrangian`,
  `Papers.arxiv_2011_07732.ContactTruss.fenchelConjugate_perturbationFun_eq_iSup_trussLagrangian`,
  `ContactTruss.fenchelConjugate_perturbationFun_zero_eq_iSup_trussLagrangian`,
  `Papers.arxiv_2011_07732.ContactTruss.duality_varPhi_single_of_nonempty`,
  `Papers.arxiv_2011_07732.ContactTruss.duality_varPhi_single`,
  `Papers.arxiv_2011_07732.ContactTruss.duality_varPhi_design_of_nonempty`,
  `Papers.arxiv_2011_07732.ContactTruss.duality_varPhi_design`,
  `Papers.arxiv_2011_07732.ContactTruss.duality_varPhi_design_eq_trussSOCPVal`.
- `Papers.arxiv_2011_07732.ContactTruss.convex_designSet`,
  `Papers.arxiv_2011_07732.ContactTruss.isClosed_designSet`,
  `Papers.arxiv_2011_07732.ContactTruss.isCompact_designSet`,
  `Papers.arxiv_2011_07732.ContactTruss.designSet_nonempty_iff`,
  `Papers.arxiv_2011_07732.ContactTruss.convex_compatNonPenetratingSet`,
  `Papers.arxiv_2011_07732.ContactTruss.minimax_complementaryObj`,
  `Papers.arxiv_2011_07732.ContactTruss.minimax_perturbation`.
- `Papers.arxiv_2011_07732.ContactTruss.sSup_strainEnergy_designSet_eq_max`,
  `Papers.arxiv_2011_07732.ContactTruss.designPrimalVal_eq_lpFormVal`,
  `Papers.arxiv_2011_07732.ContactTruss.lpFormVal_eq_qpBetaFormVal`,
  `Papers.arxiv_2011_07732.ContactTruss.designPrimalVal_eq_iSup_psiDual`,
  `Papers.arxiv_2011_07732.ContactTruss.truss_formulations_all_eq`.

## Source correspondence

Anchored to Section 2.3 of `main.tex` (`arXiv:2011.07732v1`):
- `\eqref{eq:def.varPhi.function}` and `\eqref{eq:inf-sup.form.1}`: `perturbationFun`,
  `convex_epigraph_perturbationFun`, `isClosed_epigraph_perturbationFun`,
  `iSup_neg_perturbation_zero_eq_compliance`, `designPrimalVal_eq_sInf_iSup_neg_perturbation`.
- `\eqref{eq:duality.varPhi.4}`, `\eqref{eq:duality.varPhi.5}`, `\eqref{eq:duality.varPhi.1}`,
  `\eqref{eq:duality.varPhi.0}`: `sup_sub_perturbation_eq_trussLagrangian`,
  `perturbation_eq_iSup_sub_trussLagrangian`, `perturbation_zero_eq_neg_iInf_trussLagrangian`,
  `fenchelConjugate_perturbationFun_eq_iSup_trussLagrangian`,
  `fenchelConjugate_perturbationFun_zero_eq_iSup_trussLagrangian`, `duality_varPhi_single`,
  `duality_varPhi_design`, `duality_varPhi_design_eq_trussSOCPVal`.
- `\eqref{eq:inf-sup.form.2}`: `convex_designSet`, `isClosed_designSet`, `isCompact_designSet`,
  `designSet_nonempty_iff`, `convex_compatNonPenetratingSet`, `minimax_complementaryObj`,
  `minimax_perturbation`.
- `\eqref{eq:QP.1}`, `\eqref{eq:QP.2}`, `\eqref{P.truss.LP.1}`, `\eqref{P.truss.LP.4}`, Remark 4:
  `sSup_strainEnergy_designSet_eq_max`, `designPrimalVal_eq_lpFormVal`,
  `lpFormVal_eq_qpBetaFormVal`, `designPrimalVal_eq_iSup_psiDual`, `truss_formulations_all_eq`.

## Formalization notes

None beyond the repaired SOCP formulation (`0 ≤ w e`) inherited from
`Papers.arxiv_2011_07732.TrussDuality`.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2011_07732

namespace ContactTruss

section PerturbationHelpers

private abbrev PerturbSpace (M N C : Type*) :=
  WithLp 2 (WithLp 2 (EuclideanSpace ℝ N × EuclideanSpace ℝ M) ×
    WithLp 2 (EuclideanSpace ℝ M × EuclideanSpace ℝ C))

private abbrev DualPerturbSpace (M C : Type*) :=
  WithLp 2 (EuclideanSpace ℝ M × EuclideanSpace ℝ C)

private def toPerturbSpace {M N C : Type*} (u : N → ℝ) (c η : M → ℝ) (lam : C → ℝ) :
    PerturbSpace M N C :=
  WithLp.toLp 2 (WithLp.toLp 2 (WithLp.toLp 2 u, WithLp.toLp 2 c),
    WithLp.toLp 2 (WithLp.toLp 2 η, WithLp.toLp 2 lam))

private def toDualPerturbSpace {M C : Type*} (q : M → ℝ) (r : C → ℝ) : DualPerturbSpace M C :=
  WithLp.toLp 2 (WithLp.toLp 2 q, WithLp.toLp 2 r)

private lemma inner_dualPerturbSpace {M C : Type*} [Fintype M] [Fintype C]
    (d w : DualPerturbSpace M C) :
    innerₗ (DualPerturbSpace M C) d w = d.fst.ofLp ⬝ᵥ w.fst.ofLp + d.snd.ofLp ⬝ᵥ w.snd.ofLp := by
  rw [innerₗ_apply_apply, WithLp.prod_inner_apply]
  change ⟪d.fst, w.fst⟫_ℝ + ⟪d.snd, w.snd⟫_ℝ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

private lemma inner_perturbSpace {M N C : Type*} [Fintype M] [Fintype N] [Fintype C]
    (z zStar : PerturbSpace M N C) :
    innerₗ (PerturbSpace M N C) z zStar =
      zStar.fst.fst.ofLp ⬝ᵥ z.fst.fst.ofLp + zStar.fst.snd.ofLp ⬝ᵥ z.fst.snd.ofLp +
        zStar.snd.fst.ofLp ⬝ᵥ z.snd.fst.ofLp + zStar.snd.snd.ofLp ⬝ᵥ z.snd.snd.ofLp := by
  rw [innerₗ_apply_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  change ⟪z.fst.fst, zStar.fst.fst⟫_ℝ + ⟪z.fst.snd, zStar.fst.snd⟫_ℝ +
      (⟪z.snd.fst, zStar.snd.fst⟫_ℝ + ⟪z.snd.snd, zStar.snd.snd⟫_ℝ) = _
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; ring

private lemma eq_top_of_forall_coe_le {a : EReal} (h : ∀ M : ℝ, (M : EReal) ≤ a) : a = ⊤ := by
  induction a with
  | bot => have h0 := h 0; simp at h0
  | coe r => have h1 := EReal.coe_le_coe_iff.mp (h (r + 1)); linarith
  | top => rfl

private lemma coe_add_sub_ereal (a b : ℝ) (t : EReal) :
    ((a + b : ℝ) : EReal) - t = (a : EReal) + ((b : EReal) - t) := by
  induction t with | bot => simp | coe s => norm_cast; ring | top => simp

private lemma coe_add_iSup {ι : Type*} (a : ℝ) (f : ι → EReal) :
    (⨆ i, ((a : EReal) + f i)) = (a : EReal) + ⨆ i, f i := by
  have h : (fun i ↦ (a : EReal) + f i) = fun i ↦ f i - ((-a : ℝ) : EReal) := by
    ext i; rw [sub_eq_add_neg, EReal.coe_neg, neg_neg, add_comm]
  rw [h, EReal.iSup_sub_coe, sub_eq_add_neg, EReal.coe_neg, neg_neg, add_comm]

private lemma sInf_image_iInf {α β γ : Type*} [CompleteLattice γ] (s : Set α) (g : α → β → γ) :
    sInf ((fun x ↦ ⨅ y : β, g x y) '' s) =
      sInf ((fun p : α × β ↦ g p.1 p.2) '' (s ×ˢ Set.univ)) :=
  le_antisymm
    (le_sInf fun _ ⟨⟨x, y⟩, ⟨hx, _⟩, h⟩ ↦
      h ▸ (sInf_le (Set.mem_image_of_mem _ hx)).trans (iInf_le (g x) y))
    (le_sInf fun _ ⟨x, hx, h⟩ ↦
      h ▸ le_iInf fun y ↦ sInf_le ⟨(x, y), ⟨hx, Set.mem_univ y⟩, rfl⟩)

private lemma sq_convex_combo_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2 := by
          rw [hab, mul_one, mul_one]
      _ = a * b * (x - y) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

private lemma convex_combo_le_max {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * x + b * y ≤ max x y := by
  have h1 := mul_le_mul_of_nonneg_left (le_max_left x y) ha
  have h2 := mul_le_mul_of_nonneg_left (le_max_right x y) hb
  linarith [show a * max x y + b * max x y = max x y by rw [← add_mul, hab, one_mul]]

private lemma min_le_convex_combo {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    min x y ≤ a * x + b * y := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left x y) ha
  have h2 := mul_le_mul_of_nonneg_left (min_le_right x y) hb
  linarith [show a * min x y + b * min x y = min x y by rw [← add_mul, hab, one_mul]]

private lemma perturbation_le_coe_iff {M N C : Type*} [Fintype M] [Fintype N] [Fintype C]
    (T : ContactTruss M N C) (x : M → ℝ) (u : N → ℝ) (c η : M → ℝ) (lam : C → ℝ) (t : ℝ) :
    T.perturbation x u c η lam ≤ (t : EReal) ↔
      (∀ e, 2 * (c e - T.compatElongation u e) = η e) ∧
      (∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + lam j) ∧
      ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 - 2 * (T.load ⬝ᵥ u) ≤ t := by
  by_cases hmem : (∀ e, 2 * (c e - T.compatElongation u e) = η e) ∧
      (∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + lam j)
  · rw [T.perturbation_of_mem hmem.1 hmem.2, EReal.coe_le_coe_iff]; tauto
  · rw [T.perturbation_of_not_mem hmem, top_le_iff]
    exact ⟨fun h ↦ absurd h (EReal.coe_ne_top t), fun ⟨h1, h2, _⟩ ↦ (hmem ⟨h1, h2⟩).elim⟩

private lemma neg_perturbation_zero_eq_complementaryObj {M N C : Type*} [Fintype M] [Fintype N]
    [Fintype C] (T : ContactTruss M N C) (x : M → ℝ) {u : N → ℝ} {c : M → ℝ}
    (huc : T.ComplementaryFeasible u c) :
    -T.perturbation x u c 0 0 = (T.complementaryObj x u c : EReal) := by
  obtain ⟨hc, hu⟩ := T.complementaryFeasible_iff.mp huc
  have h1 : ∀ e, 2 * (c e - T.compatElongation u e) = (0 : M → ℝ) e := fun e ↦ by
    rw [hc e, sub_self, mul_zero, Pi.zero_apply]
  have h2 : ∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + (0 : C → ℝ) j := fun j ↦ by
    have hj := T.nonPenetrating_iff.mp hu j; simp only [Pi.zero_apply, add_zero]; linarith
  rw [T.perturbation_of_mem h1 h2, ← EReal.coe_neg, T.complementaryObj_def]; congr 1; ring

private lemma neg_perturbation_zero_eq_bot {M N C : Type*} [Fintype M] [Fintype N] [Fintype C]
    (T : ContactTruss M N C) (x : M → ℝ) {u : N → ℝ} {c : M → ℝ}
    (huc : ¬ T.ComplementaryFeasible u c) : -T.perturbation x u c 0 0 = ⊥ := by
  have hnot : ¬ ((∀ e, 2 * (c e - T.compatElongation u e) = (0 : M → ℝ) e) ∧
      (∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + (0 : C → ℝ) j)) := by
    rintro ⟨h1, h2⟩; apply huc
    refine T.complementaryFeasible_iff.mpr ⟨fun e ↦ ?_, T.nonPenetrating_iff.mpr fun j ↦ ?_⟩
    · have he := h1 e; simp only [Pi.zero_apply] at he; linarith
    · have hj := h2 j; simp only [Pi.zero_apply, add_zero] at hj; linarith
  rw [T.perturbation_of_not_mem hnot, EReal.neg_top]

private lemma zero_mem_designSet {M N C : Type*} [Fintype M] (T : ContactTruss M N C)
    {v : ℝ} (hv : 0 ≤ v) : (0 : M → ℝ) ∈ T.designSet v := by
  rw [T.mem_designSet_iff, T.designFeasible_iff]; exact ⟨fun _ ↦ le_rfl, by simpa using hv⟩

end PerturbationHelpers

section PerturbationAndDuality

variable {M N C : Type*} (T : ContactTruss M N C)

/-! ### 1. Perturbation Function Properties -/

/-- Bundled perturbation function `Φ_x(u, c; η, λ)` over the Euclidean `L²` product space
`WithLp 2 (WithLp 2 (EuclideanSpace ℝ N × EuclideanSpace ℝ M) ×
WithLp 2 (EuclideanSpace ℝ M × EuclideanSpace ℝ C))`. -/
def perturbationFun [Fintype M] [Fintype N] [Fintype C] (x : M → ℝ)
    (z : WithLp 2 (WithLp 2 (EuclideanSpace ℝ N × EuclideanSpace ℝ M) ×
      WithLp 2 (EuclideanSpace ℝ M × EuclideanSpace ℝ C))) : EReal :=
  T.perturbation x z.fst.fst.ofLp z.fst.snd.ofLp z.snd.fst.ofLp z.snd.snd.ofLp

/-- Definitional equality for `ContactTruss.perturbationFun`. -/
lemma perturbationFun_def [Fintype M] [Fintype N] [Fintype C] (x : M → ℝ)
    (z : WithLp 2 (WithLp 2 (EuclideanSpace ℝ N × EuclideanSpace ℝ M) ×
      WithLp 2 (EuclideanSpace ℝ M × EuclideanSpace ℝ C))) :
    T.perturbationFun x z =
      T.perturbation x z.fst.fst.ofLp z.fst.snd.ofLp z.snd.fst.ofLp z.snd.snd.ofLp := rfl

/-- Evaluation formula for `ContactTruss.perturbationFun`. -/
@[simp, grind =] lemma perturbationFun_apply [Fintype M] [Fintype N] [Fintype C] (x : M → ℝ)
    (z : WithLp 2 (WithLp 2 (EuclideanSpace ℝ N × EuclideanSpace ℝ M) ×
      WithLp 2 (EuclideanSpace ℝ M × EuclideanSpace ℝ C))) :
    T.perturbationFun x z =
      T.perturbation x z.fst.fst.ofLp z.fst.snd.ofLp z.snd.fst.ofLp z.snd.snd.ofLp := rfl

/-- When `0 ≤ T.youngsModulus`, `∀ e, 0 < T.length e`, and `∀ e, 0 ≤ x e`, the real epigraph of
`T.perturbationFun x` is convex. -/
theorem convex_epigraph_perturbationFun [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 ≤ T.youngsModulus) (hl : ∀ e, 0 < T.length e) {x : M → ℝ} (hx : ∀ e, 0 ≤ x e) :
    Convex ℝ {p : (WithLp 2 (WithLp 2 (EuclideanSpace ℝ N × EuclideanSpace ℝ M) ×
        WithLp 2 (EuclideanSpace ℝ M × EuclideanSpace ℝ C))) × ℝ |
      T.perturbationFun x p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, perturbationFun_apply, perturbation_le_coe_iff] at hp hq
  obtain ⟨hp1, hp2, hpf⟩ := hp; obtain ⟨hq1, hq2, hqf⟩ := hq
  have hval_u : (a • p.1 + b • q.1).fst.fst.ofLp =
      a • p.1.fst.fst.ofLp + b • q.1.fst.fst.ofLp := by
    ext i; simp only [WithLp.add_fst, WithLp.smul_fst, PiLp.add_apply, PiLp.smul_apply,
      Pi.add_apply, Pi.smul_apply]
  have hval_c (e : M) : (a • p.1 + b • q.1).fst.snd.ofLp e =
      a * p.1.fst.snd.ofLp e + b * q.1.fst.snd.ofLp e := by
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
  have h1 : ∀ e, 2 * ((a • p.1 + b • q.1).fst.snd.ofLp e -
        T.compatElongation (a • p.1 + b • q.1).fst.fst.ofLp e) =
      (a • p.1 + b • q.1).snd.fst.ofLp e := fun e ↦ by
    rw [hval_u]; simp only [WithLp.add_snd, WithLp.add_fst, WithLp.smul_snd, WithLp.smul_fst,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, T.compatElongation_apply, dotProduct_add,
      dotProduct_smul]
    calc 2 * (a * p.1.fst.snd.ofLp e + b * q.1.fst.snd.ofLp e -
            (a * T.compatElongation p.1.fst.fst.ofLp e +
              b * T.compatElongation q.1.fst.fst.ofLp e))
        = a * (2 * (p.1.fst.snd.ofLp e - T.compatElongation p.1.fst.fst.ofLp e)) +
            b * (2 * (q.1.fst.snd.ofLp e - T.compatElongation q.1.fst.fst.ofLp e)) := by ring
      _ = a * p.1.snd.fst.ofLp e + b * q.1.snd.fst.ofLp e := by rw [hp1 e, hq1 e]
  have h2 : ∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ (a • p.1 + b • q.1).fst.fst.ofLp) j) +
        (a • p.1 + b • q.1).snd.snd.ofLp j := fun j ↦ by
    rw [hval_u]; simp only [WithLp.add_snd, WithLp.smul_snd, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply]
    have hg : T.gap j = (a + b) * T.gap j := by rw [hab, one_mul]
    have hmul : 2 * (T.gap j - (a * (T.contactNormal *ᵥ p.1.fst.fst.ofLp) j +
          b * (T.contactNormal *ᵥ q.1.fst.fst.ofLp) j)) +
        (a * p.1.snd.snd.ofLp j + b * q.1.snd.snd.ofLp j) =
      a * (2 * (T.gap j - (T.contactNormal *ᵥ p.1.fst.fst.ofLp) j) + p.1.snd.snd.ofLp j) +
        b * (2 * (T.gap j - (T.contactNormal *ᵥ q.1.fst.fst.ofLp) j) + q.1.snd.snd.ofLp j) := by
      linarith
    rw [hmul]; exact add_nonneg (mul_nonneg ha (hp2 j)) (mul_nonneg hb (hq2 j))
  have hsum :
      ∑ e : M, (T.youngsModulus / T.length e) * x e * ((a • p.1 + b • q.1).fst.snd.ofLp e) ^ 2 ≤
        a * ∑ e : M, (T.youngsModulus / T.length e) * x e * (p.1.fst.snd.ofLp e) ^ 2 +
          b * ∑ e : M, (T.youngsModulus / T.length e) * x e * (q.1.fst.snd.ofLp e) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hw := mul_nonneg (div_nonneg hE (hl e).le) (hx e)
    rw [hval_c]
    calc (T.youngsModulus / T.length e) * x e *
          (a * p.1.fst.snd.ofLp e + b * q.1.fst.snd.ofLp e) ^ 2
        ≤ (T.youngsModulus / T.length e) * x e *
            (a * (p.1.fst.snd.ofLp e) ^ 2 + b * (q.1.fst.snd.ofLp e) ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_convex_combo_le
            (x := p.1.fst.snd.ofLp e) (y := q.1.fst.snd.ofLp e) ha hb hab) hw
      _ = _ := by ring
  have hload : T.load ⬝ᵥ (a • p.1 + b • q.1).fst.fst.ofLp =
      a * (T.load ⬝ᵥ p.1.fst.fst.ofLp) + b * (T.load ⬝ᵥ q.1.fst.fst.ofLp) := by
    rw [hval_u, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change T.perturbation x (a • p.1 + b • q.1).fst.fst.ofLp (a • p.1 + b • q.1).fst.snd.ofLp
    (a • p.1 + b • q.1).snd.fst.ofLp (a • p.1 + b • q.1).snd.snd.ofLp ≤ ↑(a * p.2 + b * q.2)
  rw [perturbation_le_coe_iff]; exact ⟨h1, h2, by rw [hload]; nlinarith⟩

/-- The bundled perturbation function `T.perturbationFun x` is lower semicontinuous for every
design `x`. -/
theorem lowerSemicontinuous_perturbationFun [Fintype M] [Fintype N] [Fintype C] (x : M → ℝ) :
    LowerSemicontinuous (T.perturbationFun x) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y; induction y with
  | bot =>
    rw [show T.perturbationFun x ⁻¹' Iic ⊥ = ∅ from by
      ext z; simp [perturbationFun_apply, T.perturbation_ne_bot]]
    exact isClosed_empty
  | top =>
    rw [show T.perturbationFun x ⁻¹' Iic ⊤ = Set.univ from by ext z; simp]; exact isClosed_univ
  | coe r =>
    have hset : T.perturbationFun x ⁻¹' Iic (r : EReal) =
        (⋂ e : M, {z : PerturbSpace M N C |
          2 * (z.fst.snd.ofLp e - T.compatElongation z.fst.fst.ofLp e) = z.snd.fst.ofLp e}) ∩
        ((⋂ j : C, {z : PerturbSpace M N C |
          0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ z.fst.fst.ofLp) j) + z.snd.snd.ofLp j}) ∩
        {z : PerturbSpace M N C |
          ∑ e : M, (T.youngsModulus / T.length e) * x e * (z.fst.snd.ofLp e) ^ 2 -
            2 * (T.load ⬝ᵥ z.fst.fst.ofLp) ≤ r}) := by
      ext z; simp only [Set.mem_preimage, Set.mem_Iic, perturbationFun_apply,
        perturbation_le_coe_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    have hcu (i : N) : Continuous (fun z : PerturbSpace M N C ↦ z.fst.fst.ofLp i) := by fun_prop
    have hcc (e : M) : Continuous (fun z : PerturbSpace M N C ↦ z.fst.snd.ofLp e) := by fun_prop
    refine (isClosed_iInter fun e ↦ isClosed_eq ?_ (by fun_prop)).inter
      ((isClosed_iInter fun j ↦ isClosed_le continuous_const ?_).inter
        (isClosed_le ?_ continuous_const))
    · simp_rw [T.compatElongation_apply, dotProduct]
      exact Continuous.mul continuous_const (Continuous.sub (hcc e)
        (continuous_finsetSum Finset.univ fun i _ ↦ Continuous.mul continuous_const (hcu i)))
    · simp_rw [Matrix.mulVec, dotProduct]
      exact Continuous.add (Continuous.mul continuous_const (Continuous.sub continuous_const
        (continuous_finsetSum Finset.univ fun i _ ↦ Continuous.mul continuous_const (hcu i))))
        (by fun_prop)
    · refine Continuous.sub (continuous_finsetSum Finset.univ fun e _ ↦
          Continuous.mul continuous_const (Continuous.pow (hcc e) 2)) ?_
      simp_rw [dotProduct]; exact Continuous.mul continuous_const
        (continuous_finsetSum Finset.univ fun i _ ↦ Continuous.mul continuous_const (hcu i))

/-- The real epigraph of `T.perturbationFun x` is closed for every design `x`. -/
theorem isClosed_epigraph_perturbationFun [Fintype M] [Fintype N] [Fintype C] (x : M → ℝ) :
    IsClosed {p : (WithLp 2 (WithLp 2 (EuclideanSpace ℝ N × EuclideanSpace ℝ M) ×
        WithLp 2 (EuclideanSpace ℝ M × EuclideanSpace ℝ C))) × ℝ |
      T.perturbationFun x p.1 ≤ p.2} :=
  (T.lowerSemicontinuous_perturbationFun x).isClosed_epigraph.preimage
    (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))

/-- Supremum of the negated unperturbed function `-T.perturbation x u c 0 0` over `(u, c)` equals
the primal compliance `T.compliance x`. -/
theorem iSup_neg_perturbation_zero_eq_compliance [Fintype M] [Fintype N] [Fintype C] (x : M → ℝ) :
    (⨆ p : (N → ℝ) × (M → ℝ), -T.perturbation x p.1 p.2 0 0) = T.compliance x := by
  rw [T.compliance_eq_complementaryCompliance, T.complementaryCompliance_def]
  refine le_antisymm (iSup_le fun ⟨u, c⟩ ↦ ?_) (sSup_le ?_)
  · by_cases huc : T.ComplementaryFeasible u c
    · rw [neg_perturbation_zero_eq_complementaryObj T x huc]; exact le_sSup ⟨(u, c), huc, rfl⟩
    · rw [neg_perturbation_zero_eq_bot T x huc]; exact bot_le
  · rintro _ ⟨⟨u, c⟩, huc, rfl⟩; dsimp only
    rw [← neg_perturbation_zero_eq_complementaryObj T x huc]
    exact le_iSup (fun p : (N → ℝ) × (M → ℝ) ↦ -T.perturbation x p.1 p.2 0 0) (u, c)

/-- Primal topology optimization value expressed in terms of the perturbation function
`T.perturbation`. -/
theorem designPrimalVal_eq_sInf_iSup_neg_perturbation [Fintype M] [Fintype N] [Fintype C] (v : ℝ) :
    T.designPrimalVal v =
      sInf ((fun x : M → ℝ ↦ ⨆ p : (N → ℝ) × (M → ℝ), -T.perturbation x p.1 p.2 0 0) ''
        T.designSet v) := by
  rw [T.designPrimalVal_def]; congr 1; ext y; simp [T.iSup_neg_perturbation_zero_eq_compliance]

/-! ### 2. Conjugate and Lagrangian Identities -/

/-- Partial Legendre-Fenchel conjugate of `T.perturbation x u c · ·` with respect to the
perturbation parameters `(η, λ)` recovers the Lagrangian `T.trussLagrangian x u c q r`. -/
theorem sup_sub_perturbation_eq_trussLagrangian [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (u : N → ℝ) (c q : M → ℝ) (r : C → ℝ) :
    (⨆ d : (M → ℝ) × (C → ℝ),
        ((q ⬝ᵥ d.1 + r ⬝ᵥ d.2 : ℝ) : EReal) - T.perturbation x u c d.1 d.2) =
      T.trussLagrangian x u c q r := by
  classical
  let η₀ : M → ℝ := fun e ↦ 2 * (c e - T.compatElongation u e)
  let s₀ : C → ℝ := fun j ↦ 2 * (T.gap j - (T.contactNormal *ᵥ u) j)
  have hterm (η : M → ℝ) (lam : C → ℝ) (h1 : ∀ e, 2 * (c e - T.compatElongation u e) = η e)
      (h2 : ∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + lam j) :
      ((q ⬝ᵥ η + r ⬝ᵥ lam : ℝ) : EReal) - T.perturbation x u c η lam =
        ((2 * (T.load ⬝ᵥ u) - ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 +
          2 * ∑ e : M, q e * (c e - T.compatElongation u e) -
          2 * (r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u)) + r ⬝ᵥ (s₀ + lam) : ℝ) : EReal) := by
    rw [T.perturbation_of_mem h1 h2, ← EReal.coe_sub]; congr 1
    have hqη : q ⬝ᵥ η = 2 * ∑ e : M, q e * (c e - T.compatElongation u e) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [← h1 e]; ring
    have hrlam : r ⬝ᵥ lam = r ⬝ᵥ (s₀ + lam) - 2 * (r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u)) := by
      simp only [dotProduct, s₀, Pi.add_apply, Pi.sub_apply, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hqη, hrlam]; ring
  by_cases hr : ∀ j, r j ≤ 0
  · refine le_antisymm (iSup_le fun ⟨η, lam⟩ ↦ ?_) ?_
    · by_cases hmem : (∀ e, 2 * (c e - T.compatElongation u e) = η e) ∧
          (∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + lam j)
      · rw [hterm η lam hmem.1 hmem.2, T.trussLagrangian_of_nonpos hr, EReal.coe_le_coe_iff]
        have hrs : r ⬝ᵥ (s₀ + lam) ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hr j) (hmem.2 j)
        linarith
      · rw [T.perturbation_of_not_mem hmem, EReal.sub_top]; exact bot_le
    · refine le_trans (le_of_eq ?_) (le_iSup (fun d : (M → ℝ) × (C → ℝ) ↦
        ((q ⬝ᵥ d.1 + r ⬝ᵥ d.2 : ℝ) : EReal) - T.perturbation x u c d.1 d.2) (η₀, -s₀))
      rw [hterm η₀ (-s₀) (fun _ ↦ rfl) (fun j ↦ by simp [s₀]), T.trussLagrangian_of_nonpos hr]
      congr 1; simp [dotProduct]
  · rw [T.trussLagrangian_of_not_nonpos hr]; push Not at hr; obtain ⟨j₀, hj₀⟩ := hr
    refine eq_top_of_forall_coe_le fun B ↦ ?_
    let L₀ : ℝ := 2 * (T.load ⬝ᵥ u) - ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 +
      2 * ∑ e : M, q e * (c e - T.compatElongation u e) -
      2 * (r ⬝ᵥ (T.gap - T.contactNormal *ᵥ u))
    let t : ℝ := max 0 ((B - L₀) / r j₀)
    let lam : C → ℝ := fun j ↦ -s₀ j + if j = j₀ then t else 0
    have h2 : ∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + lam j := fun j ↦ by
      change 0 ≤ s₀ j + (-s₀ j + if j = j₀ then t else 0)
      split_ifs <;> linarith [le_max_left (0 : ℝ) ((B - L₀) / r j₀)]
    refine le_trans ?_ (le_iSup (fun d : (M → ℝ) × (C → ℝ) ↦
      ((q ⬝ᵥ d.1 + r ⬝ᵥ d.2 : ℝ) : EReal) - T.perturbation x u c d.1 d.2) (η₀, lam))
    rw [hterm η₀ lam (fun _ ↦ rfl) h2, EReal.coe_le_coe_iff]
    have hrs : r ⬝ᵥ (s₀ + lam) = r j₀ * t := by
      rw [dotProduct, Finset.sum_eq_single j₀]
      · simp [lam]
      · intro j _ hne; simp [lam, hne]
      · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
    have hmul : B - L₀ ≤ r j₀ * t := by
      calc B - L₀ = r j₀ * ((B - L₀) / r j₀) := by field_simp [hj₀.ne']
        _ ≤ r j₀ * t := mul_le_mul_of_nonneg_left (le_max_right _ _) hj₀.le
    change B ≤ L₀ + r ⬝ᵥ (s₀ + lam); linarith

/-- Biconjugate representation of `T.perturbation` via `T.trussLagrangian` using the
Fenchel-Moreau theorem on `WithLp 2 (EuclideanSpace ℝ M × EuclideanSpace ℝ C)`. -/
theorem perturbation_eq_iSup_sub_trussLagrangian [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (u : N → ℝ) (c η : M → ℝ) (lam : C → ℝ) :
    T.perturbation x u c η lam =
      ⨆ d : (M → ℝ) × (C → ℝ),
        ((d.1 ⬝ᵥ η + d.2 ⬝ᵥ lam : ℝ) : EReal) - T.trussLagrangian x u c d.1 d.2 := by
  classical
  let S : Set (DualPerturbSpace M C) := {w | (∀ e, 2 * (c e - T.compatElongation u e) =
    w.fst.ofLp e) ∧ ∀ j, 0 ≤ 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + w.snd.ofLp j}
  let val₀ : ℝ := ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 - 2 * (T.load ⬝ᵥ u)
  let g : DualPerturbSpace M C → EReal := fun w ↦ if w ∈ S then (val₀ : EReal) else ⊤
  have hg_eq (w : DualPerturbSpace M C) : T.perturbation x u c w.fst.ofLp w.snd.ofLp = g w := by
    by_cases hw : w ∈ S <;> simp only [g, hw, ↓reduceIte]
    · exact T.perturbation_of_mem hw.1 hw.2
    · exact T.perturbation_of_not_mem hw
  have hS_conv : Convex ℝ S := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ⟨fun e ↦ by
    simp only [WithLp.add_fst, WithLp.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc 2 * (c e - T.compatElongation u e) = a * (2 * (c e - T.compatElongation u e)) +
          b * (2 * (c e - T.compatElongation u e)) := by rw [← add_mul, hab, one_mul]
      _ = a * w₁.fst.ofLp e + b * w₂.fst.ofLp e := by
          conv_lhs => arg 1; arg 2; rw [hw₁.1 e]
          conv_lhs => arg 2; arg 2; rw [hw₂.1 e], fun j ↦ by
    simp only [WithLp.add_snd, WithLp.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hg : 2 * (T.gap j - (T.contactNormal *ᵥ u) j) =
        (a + b) * (2 * (T.gap j - (T.contactNormal *ᵥ u) j)) := by rw [hab, one_mul]
    have hmul : 2 * (T.gap j - (T.contactNormal *ᵥ u) j) + (a * w₁.snd.ofLp j + b * w₂.snd.ofLp j)
        = a * (2 * (T.gap j - (T.contactNormal *ᵥ u) j) + w₁.snd.ofLp j) +
          b * (2 * (T.gap j - (T.contactNormal *ᵥ u) j) + w₂.snd.ofLp j) := by linarith
    rw [hmul]; exact add_nonneg (mul_nonneg ha (hw₁.2 j)) (mul_nonneg hb (hw₂.2 j))⟩
  have hg_conv : Convex ℝ {p : DualPerturbSpace M C × ℝ | g p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.mp (convexOn_const val₀ hS_conv)
  have hg_lsc : LowerSemicontinuous g := by
    have hcont : Continuous (fun w : DualPerturbSpace M C ↦
        WithLp.toLp 2 (WithLp.toLp 2 (WithLp.toLp 2 u, WithLp.toLp 2 c), w)) := by fun_prop
    rw [show g = (T.perturbationFun x ∘ fun w : DualPerturbSpace M C ↦
        WithLp.toLp 2 (WithLp.toLp 2 (WithLp.toLp 2 u, WithLp.toLp 2 c), w)) from
      funext fun w ↦ (hg_eq w).symm]
    exact (T.lowerSemicontinuous_perturbationFun x).comp hcont
  have hg_bot : ∀ w, g w ≠ ⊥ := fun w ↦ by rw [← hg_eq w]; exact T.perturbation_ne_bot _ _ _ _ _
  have hfm := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg_conv hg_lsc hg_bot
  have hconj (d : DualPerturbSpace M C) :
      TauCeti.fenchelConjugate (innerₗ (DualPerturbSpace M C)) g d =
        T.trussLagrangian x u c d.fst.ofLp d.snd.ofLp := by
    rw [TauCeti.fenchelConjugate_apply, ← T.sup_sub_perturbation_eq_trussLagrangian]
    refine le_antisymm (iSup_le fun w ↦ ?_) (iSup_le fun ⟨η', lam'⟩ ↦ ?_)
    · rw [← hg_eq w, inner_dualPerturbSpace, dotProduct_comm w.fst.ofLp, dotProduct_comm w.snd.ofLp]
      exact le_iSup (fun d' : (M → ℝ) × (C → ℝ) ↦ ((d.fst.ofLp ⬝ᵥ d'.1 +
        d.snd.ofLp ⬝ᵥ d'.2 : ℝ) : EReal) - T.perturbation x u c d'.1 d'.2)
        (w.fst.ofLp, w.snd.ofLp)
    · refine le_trans (le_of_eq ?_) (le_iSup (fun w : DualPerturbSpace M C ↦
          ((innerₗ (DualPerturbSpace M C) w d : ℝ) : EReal) - g w) (toDualPerturbSpace η' lam'))
      rw [← hg_eq, inner_dualPerturbSpace]; simp [toDualPerturbSpace, dotProduct_comm]
  have heval := congr_fun hfm (toDualPerturbSpace η lam)
  dsimp only [toDualPerturbSpace] at heval; rw [← hg_eq] at heval
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp] at heval
  rw [← heval, TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun d ↦ ?_) (iSup_le fun ⟨q, r⟩ ↦ ?_)
  · rw [hconj d, inner_dualPerturbSpace]; simp only [WithLp.toLp_fst, WithLp.toLp_snd,
      WithLp.ofLp_toLp]
    exact le_iSup (fun d' : (M → ℝ) × (C → ℝ) ↦ ((d'.1 ⬝ᵥ η + d'.2 ⬝ᵥ lam : ℝ) : EReal) -
      T.trussLagrangian x u c d'.1 d'.2) (d.fst.ofLp, d.snd.ofLp)
  · refine le_trans (le_of_eq ?_) (le_iSup (fun d : DualPerturbSpace M C ↦
        ((innerₗ (DualPerturbSpace M C) d (toDualPerturbSpace η lam) : ℝ) : EReal) -
          TauCeti.fenchelConjugate (innerₗ (DualPerturbSpace M C)) g d) (toDualPerturbSpace q r))
    rw [hconj, inner_dualPerturbSpace]; simp [toDualPerturbSpace]

/-- Evaluation of the unperturbed function `T.perturbation x u c 0 0` as the negative infimum of
the Lagrangian `T.trussLagrangian x u c q r`. -/
theorem perturbation_zero_eq_neg_iInf_trussLagrangian [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (u : N → ℝ) (c : M → ℝ) :
    T.perturbation x u c 0 0 = -⨅ d : (M → ℝ) × (C → ℝ), T.trussLagrangian x u c d.1 d.2 := by
  rw [T.perturbation_eq_iSup_sub_trussLagrangian]
  simp only [dotProduct_zero, add_zero, EReal.coe_zero, zero_sub]
  exact (EReal.negOrderIso.map_iInf _).symm

/-- Full Legendre-Fenchel conjugate of `T.perturbationFun x` expressed as a supremum of
`uStar ⬝ᵥ u + cStar ⬝ᵥ c + T.trussLagrangian x u c q r` over `(u, c)`. -/
theorem fenchelConjugate_perturbationFun_eq_iSup_trussLagrangian
    [Fintype M] [Fintype N] [Fintype C]
    (x : M → ℝ) (uStar : N → ℝ) (cStar q : M → ℝ) (r : C → ℝ) :
    TauCeti.fenchelConjugate (innerₗ _) (T.perturbationFun x)
        (WithLp.toLp 2 (WithLp.toLp 2 (WithLp.toLp 2 uStar, WithLp.toLp 2 cStar),
          WithLp.toLp 2 (WithLp.toLp 2 q, WithLp.toLp 2 r))) =
      ⨆ p : (N → ℝ) × (M → ℝ),
        ((uStar ⬝ᵥ p.1 + cStar ⬝ᵥ p.2 : ℝ) : EReal) + T.trussLagrangian x p.1 p.2 q r := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun z ↦ ?_) (iSup_le fun ⟨u, c⟩ ↦ ?_)
  · rw [inner_perturbSpace, perturbationFun_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp]
    have hsplit : ((uStar ⬝ᵥ z.fst.fst.ofLp + cStar ⬝ᵥ z.fst.snd.ofLp +
          q ⬝ᵥ z.snd.fst.ofLp + r ⬝ᵥ z.snd.snd.ofLp : ℝ) : EReal) -
          T.perturbation x z.fst.fst.ofLp z.fst.snd.ofLp z.snd.fst.ofLp z.snd.snd.ofLp =
        ((uStar ⬝ᵥ z.fst.fst.ofLp + cStar ⬝ᵥ z.fst.snd.ofLp : ℝ) : EReal) +
          (((q ⬝ᵥ z.snd.fst.ofLp + r ⬝ᵥ z.snd.snd.ofLp : ℝ) : EReal) -
            T.perturbation x z.fst.fst.ofLp z.fst.snd.ofLp z.snd.fst.ofLp z.snd.snd.ofLp) := by
      rw [← coe_add_sub_ereal]; congr 2; ring
    have hsup : ((q ⬝ᵥ z.snd.fst.ofLp + r ⬝ᵥ z.snd.snd.ofLp : ℝ) : EReal) -
          T.perturbation x z.fst.fst.ofLp z.fst.snd.ofLp z.snd.fst.ofLp z.snd.snd.ofLp ≤
        T.trussLagrangian x z.fst.fst.ofLp z.fst.snd.ofLp q r := by
      rw [← T.sup_sub_perturbation_eq_trussLagrangian]
      exact le_iSup (fun d : (M → ℝ) × (C → ℝ) ↦ ((q ⬝ᵥ d.1 + r ⬝ᵥ d.2 : ℝ) : EReal) -
        T.perturbation x z.fst.fst.ofLp z.fst.snd.ofLp d.1 d.2) (z.snd.fst.ofLp, z.snd.snd.ofLp)
    rw [hsplit]; exact (add_le_add le_rfl hsup).trans (le_iSup (fun p : (N → ℝ) × (M → ℝ) ↦
      ((uStar ⬝ᵥ p.1 + cStar ⬝ᵥ p.2 : ℝ) : EReal) + T.trussLagrangian x p.1 p.2 q r)
      (z.fst.fst.ofLp, z.fst.snd.ofLp))
  · rw [← T.sup_sub_perturbation_eq_trussLagrangian x u c q r, ← coe_add_iSup]
    refine iSup_le fun ⟨η, lam⟩ ↦ le_trans (le_of_eq ?_) (le_iSup (fun z : PerturbSpace M N C ↦
      ((innerₗ (PerturbSpace M N C) z (toPerturbSpace uStar cStar q r) : ℝ) : EReal) -
        T.perturbationFun x z) (toPerturbSpace u c η lam))
    rw [inner_perturbSpace, perturbationFun_apply, ← coe_add_sub_ereal]
    simp only [toPerturbSpace, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp]; congr 2; ring

/-- Specialization of the Fenchel conjugate of `T.perturbationFun x` at `(u*, c*) = (0, 0)` to
the supremum of `T.trussLagrangian x u c q r` over `(u, c)`. -/
theorem fenchelConjugate_perturbationFun_zero_eq_iSup_trussLagrangian
    [Fintype M] [Fintype N] [Fintype C] (x : M → ℝ) (q : M → ℝ) (r : C → ℝ) :
    TauCeti.fenchelConjugate (innerₗ _) (T.perturbationFun x)
        (WithLp.toLp 2 (0, WithLp.toLp 2 (WithLp.toLp 2 q, WithLp.toLp 2 r))) =
      ⨆ p : (N → ℝ) × (M → ℝ), T.trussLagrangian x p.1 p.2 q r := by
  have hzero : (WithLp.toLp 2 (0, WithLp.toLp 2 (WithLp.toLp 2 q, WithLp.toLp 2 r)) :
        PerturbSpace M N C) = toPerturbSpace 0 0 q r := by
    apply (WithLp.equiv 2 _).injective; apply Prod.ext
    · apply (WithLp.equiv 2 _).injective; ext <;> rfl
    · rfl
  rw [hzero]; unfold toPerturbSpace
  rw [T.fenchelConjugate_perturbationFun_eq_iSup_trussLagrangian]; simp

/-- Single-design Fenchel-Rockafellar perturbation duality under `0 < T.youngsModulus`,
`∀ e, 0 < T.length e`, nonempty non-penetrating displacement set, and `∀ e, 0 ≤ x e`. -/
theorem duality_varPhi_single_of_nonempty [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e)
    (hfeas : ∃ u, T.NonPenetrating u) {x : M → ℝ} (hx : ∀ e, 0 ≤ x e) :
    (⨆ p : (N → ℝ) × (M → ℝ), -T.perturbation x p.1 p.2 0 0) =
      ⨅ d : (M → ℝ) × (C → ℝ), TauCeti.fenchelConjugate (innerₗ _) (T.perturbationFun x)
        (WithLp.toLp 2 (0, WithLp.toLp 2 (WithLp.toLp 2 d.1, WithLp.toLp 2 d.2))) := by
  rw [T.iSup_neg_perturbation_zero_eq_compliance,
    T.compliance_eq_trussDualVal_of_nonempty hE hl hfeas hx,
    ← T.iInf_iSup_trussLagrangian_eq_trussDualVal hE hl hx]
  exact iInf_congr fun ⟨q, r⟩ ↦
    (T.fenchelConjugate_perturbationFun_zero_eq_iSup_trussLagrangian x q r).symm

/-- Single-design Fenchel-Rockafellar perturbation duality under `0 < T.youngsModulus`,
`∀ e, 0 < T.length e`, `∀ j, 0 ≤ T.gap j`, and `∀ e, 0 ≤ x e`. -/
theorem duality_varPhi_single [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e) (hg : ∀ j, 0 ≤ T.gap j)
    {x : M → ℝ} (hx : ∀ e, 0 ≤ x e) :
    (⨆ p : (N → ℝ) × (M → ℝ), -T.perturbation x p.1 p.2 0 0) =
      ⨅ d : (M → ℝ) × (C → ℝ), TauCeti.fenchelConjugate (innerₗ _) (T.perturbationFun x)
        (WithLp.toLp 2 (0, WithLp.toLp 2 (WithLp.toLp 2 d.1, WithLp.toLp 2 d.2))) :=
  T.duality_varPhi_single_of_nonempty hE hl ⟨0, T.nonPenetrating_zero hg⟩ hx

/-- Topology-design perturbation duality equating the primal minimax problem with joint infimization
of the Fenchel conjugate of `T.perturbationFun` over `T.designSet v ×ˢ Set.univ`, assuming
nonempty non-penetrating displacement set. -/
theorem duality_varPhi_design_of_nonempty [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e)
    (hfeas : ∃ u, T.NonPenetrating u) (v : ℝ) :
    sInf ((fun x : M → ℝ ↦ ⨆ p : (N → ℝ) × (M → ℝ), -T.perturbation x p.1 p.2 0 0) ''
        T.designSet v) =
      sInf ((fun d : (M → ℝ) × (M → ℝ) × (C → ℝ) ↦
          TauCeti.fenchelConjugate (innerₗ _) (T.perturbationFun d.1)
            (WithLp.toLp 2 (0, WithLp.toLp 2 (WithLp.toLp 2 d.2.1, WithLp.toLp 2 d.2.2)))) ''
        (T.designSet v ×ˢ Set.univ)) := by
  rw [show (fun x : M → ℝ ↦ ⨆ p : (N → ℝ) × (M → ℝ), -T.perturbation x p.1 p.2 0 0) ''
      T.designSet v = (fun x : M → ℝ ↦ ⨅ d : (M → ℝ) × (C → ℝ), TauCeti.fenchelConjugate (innerₗ _)
        (T.perturbationFun x) (WithLp.toLp 2 (0, WithLp.toLp 2 (WithLp.toLp 2 d.1,
          WithLp.toLp 2 d.2)))) '' T.designSet v from Set.image_congr fun x hx ↦
      T.duality_varPhi_single_of_nonempty hE hl hfeas (T.mem_designSet_iff.mp hx).1]
  exact sInf_image_iInf (T.designSet v) fun x (d : (M → ℝ) × (C → ℝ)) ↦
    TauCeti.fenchelConjugate (innerₗ _) (T.perturbationFun x)
      (WithLp.toLp 2 (0, WithLp.toLp 2 (WithLp.toLp 2 d.1, WithLp.toLp 2 d.2)))

/-- Topology-design perturbation duality equating the primal minimax problem with joint infimization
of the Fenchel conjugate of `T.perturbationFun` over `T.designSet v ×ˢ Set.univ`. -/
theorem duality_varPhi_design [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e) (hg : ∀ j, 0 ≤ T.gap j) (v : ℝ) :
    sInf ((fun x : M → ℝ ↦ ⨆ p : (N → ℝ) × (M → ℝ), -T.perturbation x p.1 p.2 0 0) ''
        T.designSet v) =
      sInf ((fun d : (M → ℝ) × (M → ℝ) × (C → ℝ) ↦
          TauCeti.fenchelConjugate (innerₗ _) (T.perturbationFun d.1)
            (WithLp.toLp 2 (0, WithLp.toLp 2 (WithLp.toLp 2 d.2.1, WithLp.toLp 2 d.2.2)))) ''
        (T.designSet v ×ˢ Set.univ)) :=
  T.duality_varPhi_design_of_nonempty hE hl ⟨0, T.nonPenetrating_zero hg⟩ v

/-- The joint Fenchel-conjugate perturbation dual equals the repaired truss SOCP value
`T.trussSOCPVal v`. -/
theorem duality_varPhi_design_eq_trussSOCPVal [Fintype M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e) (hg : ∀ j, 0 ≤ T.gap j) (v : ℝ) :
    sInf ((fun d : (M → ℝ) × (M → ℝ) × (C → ℝ) ↦
          TauCeti.fenchelConjugate (innerₗ _) (T.perturbationFun d.1)
            (WithLp.toLp 2 (0, WithLp.toLp 2 (WithLp.toLp 2 d.2.1, WithLp.toLp 2 d.2.2)))) ''
        (T.designSet v ×ˢ Set.univ)) =
      T.trussSOCPVal v := by
  rw [← T.duality_varPhi_design hE hl hg v, ← T.designPrimalVal_eq_sInf_iSup_neg_perturbation v,
    T.designPrimalVal_eq_trussSOCPVal hE hl hg v]

/-! ### 3. Design Set Geometry and Sion Minimax -/

/-- The admissible design polytope `T.designSet v` is convex. -/
theorem convex_designSet [Fintype M] (v : ℝ) : Convex ℝ (T.designSet v) := by
  intro x hx y hy a b ha hb hab
  rw [T.mem_designSet_iff, T.designFeasible_iff] at hx hy ⊢
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)), ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb,
    show a * v + b * v = v by rw [← add_mul, hab, one_mul]]

/-- The admissible design polytope `T.designSet v` is closed in `M → ℝ`. -/
theorem isClosed_designSet [Fintype M] (v : ℝ) : IsClosed (T.designSet v) := by
  rw [show T.designSet v = (⋂ e : M, {x : M → ℝ | 0 ≤ x e}) ∩ {x : M → ℝ | T.length ⬝ᵥ x ≤ v}
    from by ext x; simp [T.mem_designSet_iff]]
  refine (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)).inter
    (isClosed_le ?_ continuous_const)
  change Continuous fun x : M → ℝ ↦ ∑ e : M, T.length e * x e
  exact continuous_finsetSum Finset.univ fun e _ ↦ Continuous.mul continuous_const
    (continuous_apply e)

/-- When all member lengths are strictly positive, the admissible design polytope `T.designSet v`
is compact. -/
theorem isCompact_designSet [Fintype M] (hl : ∀ e, 0 < T.length e) (v : ℝ) :
    IsCompact (T.designSet v) := by
  rcases lt_or_ge v 0 with hv | hv
  · rw [show T.designSet v = ∅ from by
      ext x; simp only [Set.mem_empty_iff_false, iff_false, T.mem_designSet_iff,
        T.designFeasible_iff, not_and]
      intro hx hvol
      have hnn : 0 ≤ T.length ⬝ᵥ x := Finset.sum_nonneg fun e _ ↦ mul_nonneg (hl e).le (hx e)
      linarith]
    exact isCompact_empty
  · refine (isCompact_Icc (a := (0 : M → ℝ)) (b := fun e ↦ v / T.length e)).of_isClosed_subset
      (T.isClosed_designSet v) fun x hx ↦ ?_
    rw [T.mem_designSet_iff, T.designFeasible_iff] at hx
    refine ⟨fun e ↦ hx.1 e, fun e ↦ ?_⟩
    rw [le_div_iff₀ (hl e), mul_comm]
    exact (Finset.single_le_sum (fun e' _ ↦ mul_nonneg (hl e').le (hx.1 e'))
      (Finset.mem_univ e)).trans hx.2

/-- When all member lengths are strictly positive, `T.designSet v` is nonempty if and only if
`0 ≤ v`. -/
theorem designSet_nonempty_iff [Fintype M] (hl : ∀ e, 0 < T.length e) (v : ℝ) :
    (T.designSet v).Nonempty ↔ 0 ≤ v :=
  ⟨fun ⟨x, hx⟩ ↦ by
    rw [T.mem_designSet_iff, T.designFeasible_iff] at hx
    exact (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hl e).le (hx.1 e)).trans hx.2,
  fun hv ↦ ⟨0, zero_mem_designSet T hv⟩⟩

/-- The compatible non-penetrating displacement-elongation set `T.compatNonPenetratingSet` is
convex. -/
theorem convex_compatNonPenetratingSet [Fintype N] : Convex ℝ T.compatNonPenetratingSet := by
  intro p hp q hq a b ha hb hab
  rw [T.mem_compatNonPenetratingSet_iff, T.complementaryFeasible_iff] at hp hq ⊢
  refine ⟨fun e ↦ ?_, T.nonPenetrating_iff.mpr fun j ↦ ?_⟩
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, T.compatElongation_apply, dotProduct_add, dotProduct_smul]
    have hpe : p.2 e = T.compatVec e ⬝ᵥ p.1 := hp.1 e
    have hqe : q.2 e = T.compatVec e ⬝ᵥ q.1 := hq.1 e; rw [hpe, hqe]
  · simp only [Prod.smul_fst, Prod.fst_add, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    calc a * (T.contactNormal *ᵥ p.1) j + b * (T.contactNormal *ᵥ q.1) j
        ≤ a * T.gap j + b * T.gap j := add_le_add
          (mul_le_mul_of_nonneg_left (T.nonPenetrating_iff.mp hp.2 j) ha)
          (mul_le_mul_of_nonneg_left (T.nonPenetrating_iff.mp hq.2 j) hb)
      _ = T.gap j := by rw [← add_mul, hab, one_mul]

/-- Sion minimax exchange for the complementary energy objective over `T.designSet v` and
`T.compatNonPenetratingSet`. -/
theorem minimax_complementaryObj [Fintype M] [Fintype N]
    (hl : ∀ e, 0 < T.length e) {v : ℝ} (hv : 0 ≤ v) :
    sInf ((fun x ↦ sSup ((fun p : (N → ℝ) × (M → ℝ) ↦
        (T.complementaryObj x p.1 p.2 : EReal)) '' T.compatNonPenetratingSet)) '' T.designSet v) =
      sSup ((fun p : (N → ℝ) × (M → ℝ) ↦ sInf ((fun x ↦
          (T.complementaryObj x p.1 p.2 : EReal)) '' T.designSet v)) ''
        T.compatNonPenetratingSet) := by
  rcases le_or_gt 0 T.youngsModulus with hE | hE
  · have hne : (T.designSet v).Nonempty := (T.designSet_nonempty_iff hl v).mpr hv
    have hcX := T.convex_designSet v; have hkX := T.isCompact_designSet hl v
    have hcY := T.convex_compatNonPenetratingSet
    have hfy : ∀ p ∈ T.compatNonPenetratingSet, LowerSemicontinuousOn
        (fun x : M → ℝ ↦ (T.complementaryObj x p.1 p.2 : EReal)) (T.designSet v) := fun p _ ↦ by
      refine (continuous_coe_real_ereal.comp ?_).continuousOn.lowerSemicontinuousOn
      simp only [T.complementaryObj_def]
      exact Continuous.sub continuous_const (continuous_finsetSum Finset.univ fun e _ ↦
        Continuous.mul (Continuous.mul continuous_const (continuous_apply e)) continuous_const)
    have hfy' : ∀ p ∈ T.compatNonPenetratingSet, QuasiconvexOn ℝ (T.designSet v)
        (fun x : M → ℝ ↦ (T.complementaryObj x p.1 p.2 : EReal)) := fun p _ ↦ by
      refine quasiconvexOn_iff_le_max.mpr ⟨hcX, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have haff : T.complementaryObj (a • x + b • y) p.1 p.2 =
          a * T.complementaryObj x p.1 p.2 + b * T.complementaryObj y p.1 p.2 := by
        simp only [T.complementaryObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hload : 2 * (T.load ⬝ᵥ p.1) = (a + b) * (2 * (T.load ⬝ᵥ p.1)) := by rw [hab, one_mul]
        have hsum : ∑ e : M, (T.youngsModulus / T.length e) * (a * x e + b * y e) * p.2 e ^ 2 =
            a * ∑ e : M, (T.youngsModulus / T.length e) * x e * p.2 e ^ 2 +
              b * ∑ e : M, (T.youngsModulus / T.length e) * y e * p.2 e ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ ↦ by ring
        linarith
      rw [haff]; have hle := convex_combo_le_max ha hb hab
        (x := T.complementaryObj x p.1 p.2) (y := T.complementaryObj y p.1 p.2)
      rcases le_total (T.complementaryObj x p.1 p.2) (T.complementaryObj y p.1 p.2) with h | h
      · exact (EReal.coe_le_coe_iff.mpr (hle.trans (max_eq_right h).le)).trans (le_max_right _ _)
      · exact (EReal.coe_le_coe_iff.mpr (hle.trans (max_eq_left h).le)).trans (le_max_left _ _)
    have hfx : ∀ x ∈ T.designSet v, UpperSemicontinuousOn
        (fun p : (N → ℝ) × (M → ℝ) ↦ (T.complementaryObj x p.1 p.2 : EReal))
        T.compatNonPenetratingSet := fun x _ ↦ by
      refine (continuous_coe_real_ereal.comp ?_).continuousOn.upperSemicontinuousOn
      simp only [T.complementaryObj_def, dotProduct]
      exact Continuous.sub (Continuous.mul continuous_const
          (continuous_finsetSum Finset.univ fun i _ ↦
            Continuous.mul continuous_const ((continuous_apply i).comp continuous_fst)))
        (continuous_finsetSum Finset.univ fun e _ ↦ Continuous.mul continuous_const
          (Continuous.pow ((continuous_apply e).comp continuous_snd) 2))
    have hfx' : ∀ x ∈ T.designSet v, QuasiconcaveOn ℝ T.compatNonPenetratingSet
        (fun p : (N → ℝ) × (M → ℝ) ↦ (T.complementaryObj x p.1 p.2 : EReal)) := fun x hx ↦ by
      have hx_nn := (T.mem_designSet_iff.mp hx).1
      refine quasiconcaveOn_iff_min_le.mpr ⟨hcY, fun p _ q _ a b ha hb hab ↦ ?_⟩
      have hconc : a * T.complementaryObj x p.1 p.2 + b * T.complementaryObj x q.1 q.2 ≤
          T.complementaryObj x (a • p + b • q).1 (a • p + b • q).2 := by
        simp only [T.complementaryObj_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
          Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct_add, dotProduct_smul]
        have hsum : ∑ e : M, (T.youngsModulus / T.length e) * x e * (a * p.2 e + b * q.2 e) ^ 2 ≤
            a * ∑ e : M, (T.youngsModulus / T.length e) * x e * p.2 e ^ 2 +
              b * ∑ e : M, (T.youngsModulus / T.length e) * x e * q.2 e ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hw := mul_nonneg (div_nonneg hE (hl e).le) (hx_nn e)
          calc (T.youngsModulus / T.length e) * x e * (a * p.2 e + b * q.2 e) ^ 2
              ≤ (T.youngsModulus / T.length e) * x e * (a * p.2 e ^ 2 + b * q.2 e ^ 2) :=
                mul_le_mul_of_nonneg_left (sq_convex_combo_le ha hb hab) hw
            _ = _ := by ring
        linarith
      have hmin := (min_le_convex_combo ha hb hab (x := T.complementaryObj x p.1 p.2)
        (y := T.complementaryObj x q.1 q.2)).trans hconc
      rcases le_total (T.complementaryObj x p.1 p.2) (T.complementaryObj x q.1 q.2) with hqp | hpq
      · exact (min_le_left _ _).trans (EReal.coe_le_coe_iff.mpr (by simpa [hqp] using hmin))
      · exact (min_le_right _ _).trans (EReal.coe_le_coe_iff.mpr (by simpa [hpq] using hmin))
    simpa only [sInf_image, sSup_image] using Sion.minimax' hne hcX hkX hfy hfy' hcY hfx hfx'
  · have h0_mem := zero_mem_designSet T hv
    have hdom {x : M → ℝ} (hx : x ∈ T.designSet v) (u : N → ℝ) (c : M → ℝ) :
        T.complementaryObj 0 u c ≤ T.complementaryObj x u c := by
      have hx_nn := (T.mem_designSet_iff.mp hx).1
      rw [T.complementaryObj_def, T.complementaryObj_def]
      have hsum : ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 ≤ 0 :=
        Finset.sum_nonpos fun e _ ↦ mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hE.le (hl e).le)
            (hx_nn e)) (sq_nonneg _)
      simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]; linarith
    have hLHS : sInf ((fun x ↦ sSup ((fun p : (N → ℝ) × (M → ℝ) ↦
          (T.complementaryObj x p.1 p.2 : EReal)) '' T.compatNonPenetratingSet)) '' T.designSet v) =
        sSup ((fun p : (N → ℝ) × (M → ℝ) ↦
          (T.complementaryObj 0 p.1 p.2 : EReal)) '' T.compatNonPenetratingSet) := by
      refine le_antisymm (sInf_le ⟨0, h0_mem, rfl⟩) (le_sInf fun _ ⟨x, hx, h⟩ ↦ h ▸ sSup_le ?_)
      rintro _ ⟨⟨u, c⟩, huc, rfl⟩
      exact (EReal.coe_le_coe_iff.mpr (hdom hx u c)).trans (le_sSup ⟨(u, c), huc, rfl⟩)
    have hRHS : sSup ((fun p : (N → ℝ) × (M → ℝ) ↦ sInf ((fun x ↦
          (T.complementaryObj x p.1 p.2 : EReal)) '' T.designSet v)) '' T.compatNonPenetratingSet) =
        sSup ((fun p : (N → ℝ) × (M → ℝ) ↦
          (T.complementaryObj 0 p.1 p.2 : EReal)) '' T.compatNonPenetratingSet) := by
      congr 1; refine Set.image_congr fun ⟨u, c⟩ _ ↦ le_antisymm (sInf_le ⟨0, h0_mem, rfl⟩)
        (le_sInf fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ EReal.coe_le_coe_iff.mpr (hdom hx u c))
    exact hLHS.trans hRHS.symm

/-- Minimax exchange for the unperturbed function `-T.perturbation x u c 0 0` over
`T.designSet v` and `(u, c)`. -/
theorem minimax_perturbation [Fintype M] [Fintype N] [Fintype C]
    (hl : ∀ e, 0 < T.length e) {v : ℝ} (hv : 0 ≤ v) :
    sInf ((fun x : M → ℝ ↦ ⨆ p : (N → ℝ) × (M → ℝ), -T.perturbation x p.1 p.2 0 0) ''
        T.designSet v) =
      ⨆ p : (N → ℝ) × (M → ℝ),
        sInf ((fun x : M → ℝ ↦ -T.perturbation x p.1 p.2 0 0) '' T.designSet v) := by
  have hLHS : sInf ((fun x : M → ℝ ↦ ⨆ p : (N → ℝ) × (M → ℝ), -T.perturbation x p.1 p.2 0 0) ''
        T.designSet v) = sInf ((fun x ↦ sSup ((fun p : (N → ℝ) × (M → ℝ) ↦
      (T.complementaryObj x p.1 p.2 : EReal)) '' T.compatNonPenetratingSet)) '' T.designSet v) := by
    congr 1; refine Set.image_congr fun x _ ↦ ?_
    rw [T.iSup_neg_perturbation_zero_eq_compliance, T.compliance_eq_complementaryCompliance,
      T.complementaryCompliance_def]
  have hRHS : (⨆ p : (N → ℝ) × (M → ℝ), sInf ((fun x : M → ℝ ↦ -T.perturbation x p.1 p.2 0 0) ''
        T.designSet v)) = sSup ((fun p : (N → ℝ) × (M → ℝ) ↦ sInf ((fun x ↦
      (T.complementaryObj x p.1 p.2 : EReal)) '' T.designSet v)) '' T.compatNonPenetratingSet) := by
    refine le_antisymm (iSup_le fun ⟨u, c⟩ ↦ ?_) (sSup_le ?_)
    · by_cases huc : T.ComplementaryFeasible u c
      · rw [Set.image_congr fun x _ ↦ neg_perturbation_zero_eq_complementaryObj T x huc]
        exact le_sSup ⟨(u, c), T.mem_compatNonPenetratingSet_iff.mpr huc, rfl⟩
      · exact ((sInf_le (Set.mem_image_of_mem _ (zero_mem_designSet T hv))).trans_eq
          (neg_perturbation_zero_eq_bot T 0 huc)).trans bot_le
    · rintro _ ⟨⟨u, c⟩, huc, rfl⟩; dsimp only; rw [T.mem_compatNonPenetratingSet_iff] at huc
      rw [Set.image_congr fun x _ ↦ (neg_perturbation_zero_eq_complementaryObj T x huc).symm]
      exact le_iSup (fun p : (N → ℝ) × (M → ℝ) ↦
        sInf ((fun x : M → ℝ ↦ -T.perturbation x p.1 p.2 0 0) '' T.designSet v)) (u, c)
  rw [hLHS, hRHS]; exact T.minimax_complementaryObj hl hv

/-! ### 4. LP, QP, and `psiDual` Equivalences -/

private lemma strainEnergy_le_sup_designSet [Fintype M] [Nonempty M]
    (hE : 0 ≤ T.youngsModulus) (hl : ∀ e, 0 < T.length e) {v : ℝ} (hv : 0 ≤ v)
    (c : M → ℝ) {x : M → ℝ} (hx : x ∈ T.designSet v) :
    ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun e ↦ (T.youngsModulus * v / T.length e ^ 2) * c e ^ 2) := by
  rw [T.mem_designSet_iff, T.designFeasible_iff] at hx
  set M₀ := Finset.univ.sup' Finset.univ_nonempty
    (fun e ↦ (T.youngsModulus * v / T.length e ^ 2) * c e ^ 2)
  have hM₀_nn : 0 ≤ M₀ := by
    obtain ⟨e₀⟩ := ‹Nonempty M›
    exact (mul_nonneg (div_nonneg (mul_nonneg hE hv) (sq_nonneg _)) (sq_nonneg _)).trans
      (Finset.le_sup' (fun e ↦ (T.youngsModulus * v / T.length e ^ 2) * c e ^ 2)
        (Finset.mem_univ e₀))
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have hsum0 : ∑ e : M, T.length e * x e = 0 :=
      le_antisymm hx.2 (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hl e).le (hx.1 e))
    have hx0 : ∀ e : M, x e = 0 := fun e ↦ (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun e' _ ↦ mul_nonneg (hl e').le (hx.1 e')).mp hsum0 e (Finset.mem_univ e))).resolve_left
      (hl e).ne'
    simp [hx0, hM₀_nn]
  · have hmul : v * ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 ≤ v * M₀ := by
      rw [Finset.mul_sum]
      calc ∑ e : M, v * ((T.youngsModulus / T.length e) * x e * c e ^ 2)
          = ∑ e : M, (T.length e * x e) * ((T.youngsModulus * v / T.length e ^ 2) * c e ^ 2) :=
            Finset.sum_congr rfl fun e _ ↦ by field_simp [(hl e).ne']
        _ ≤ ∑ e : M, (T.length e * x e) * M₀ := Finset.sum_le_sum fun e _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun e' ↦ (T.youngsModulus * v /
              T.length e' ^ 2) * c e' ^ 2) (Finset.mem_univ e)) (mul_nonneg (hl e).le (hx.1 e))
        _ = (T.length ⬝ᵥ x) * M₀ := by rw [← Finset.sum_mul]; rfl
        _ ≤ v * M₀ := mul_le_mul_of_nonneg_right hx.2 hM₀_nn
    exact le_of_mul_le_mul_left hmul hv_pos

private lemma exists_mem_designSet_strainEnergy_eq_sup [Fintype M] [Nonempty M]
    (hl : ∀ e, 0 < T.length e) {v : ℝ} (hv : 0 ≤ v) (c : M → ℝ) :
    ∃ x ∈ T.designSet v,
      ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2 =
        Finset.univ.sup' Finset.univ_nonempty
          (fun e ↦ (T.youngsModulus * v / T.length e ^ 2) * c e ^ 2) := by
  classical
  obtain ⟨eStar, -, heStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun e : M ↦ (T.youngsModulus * v / T.length e ^ 2) * c e ^ 2)
  let xStar : M → ℝ := fun e ↦ if e = eStar then v / T.length eStar else 0
  refine ⟨xStar, ?_, ?_⟩
  · rw [T.mem_designSet_iff, T.designFeasible_iff]
    refine ⟨fun e ↦ ?_, ?_⟩
    · dsimp [xStar]; split_ifs
      · exact div_nonneg hv (hl eStar).le
      · exact le_rfl
    · rw [dotProduct, Finset.sum_eq_single eStar]
      · simp only [xStar, ↓reduceIte]; rw [mul_div_cancel₀ _ (hl eStar).ne']
      · intro e _ hne; simp [xStar, hne]
      · intro hmem; exact (hmem (Finset.mem_univ eStar)).elim
  · rw [Finset.sum_eq_single eStar]
    · simp only [xStar, ↓reduceIte]; rw [heStar]; field_simp [(hl eStar).ne']
    · intro e _ hne; simp [xStar, hne]
    · intro hmem; exact (hmem (Finset.mem_univ eStar)).elim

/-- Linear programming evaluation of the maximum member strain energy over the design polytope
`T.designSet v`. -/
theorem sSup_strainEnergy_designSet_eq_max [Fintype M] [Nonempty M]
    (hE : 0 ≤ T.youngsModulus) (hl : ∀ e, 0 < T.length e) {v : ℝ} (hv : 0 ≤ v) (c : M → ℝ) :
    sSup ((fun x : M → ℝ ↦ ∑ e : M, (T.youngsModulus / T.length e) * x e * c e ^ 2) ''
        T.designSet v) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun e ↦ (T.youngsModulus * v / T.length e ^ 2) * c e ^ 2) := by
  obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := exists_mem_designSet_strainEnergy_eq_sup T hl hv c
  refine le_antisymm (csSup_le ⟨_, ⟨xStar, hxStar_mem, rfl⟩⟩ ?_)
    (le_csSup ⟨Finset.univ.sup' Finset.univ_nonempty
      (fun e ↦ (T.youngsModulus * v / T.length e ^ 2) * c e ^ 2), ?_⟩
      ⟨xStar, hxStar_mem, hxStar_eq⟩)
  · rintro _ ⟨x, hx, rfl⟩; exact strainEnergy_le_sup_designSet T hE hl hv c hx
  · rintro _ ⟨x, hx, rfl⟩; exact strainEnergy_le_sup_designSet T hE hl hv c hx

/-- Equivalence between the primal truss topology optimization problem and the epigraph LP/conic
maximization formulation `T.lpFormVal v`. -/
theorem designPrimalVal_eq_lpFormVal [Fintype M] [Nonempty M] [Fintype N]
    (hE : 0 ≤ T.youngsModulus) (hl : ∀ e, 0 < T.length e) {v : ℝ} (hv : 0 ≤ v) :
    T.designPrimalVal v = T.lpFormVal v := by
  rw [T.designPrimalVal_def]
  have hcomp : T.compliance '' T.designSet v = (fun x ↦ sSup ((fun p : (N → ℝ) × (M → ℝ) ↦
      (T.complementaryObj x p.1 p.2 : EReal)) '' T.compatNonPenetratingSet)) '' T.designSet v :=
    Set.image_congr fun x _ ↦ by
      rw [T.compliance_eq_complementaryCompliance, T.complementaryCompliance_def]
  rw [hcomp, T.minimax_complementaryObj hl hv]
  let supMax (c : M → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun e ↦ (T.youngsModulus * v / T.length e ^ 2) * c e ^ 2)
  have hinner (u : N → ℝ) (c : M → ℝ) :
      sInf ((fun x ↦ (T.complementaryObj x u c : EReal)) '' T.designSet v) =
        ((2 * (T.load ⬝ᵥ u) - supMax c : ℝ) : EReal) := by
    obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := exists_mem_designSet_strainEnergy_eq_sup T hl hv c
    refine le_antisymm ((sInf_le (Set.mem_image_of_mem _ hxStar_mem)).trans_eq
      (by rw [T.complementaryObj_def, hxStar_eq])) (le_sInf ?_)
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [T.complementaryObj_def, EReal.coe_le_coe_iff]
    linarith [strainEnergy_le_sup_designSet T hE hl hv c hx]
  rw [Set.image_congr fun p _ ↦ hinner p.1 p.2]
  refine le_antisymm (sSup_le ?_) (T.lpFormVal_le_iff.mpr fun u c α hα huc ↦ le_trans
    (EReal.coe_le_coe_iff.mpr
      (by linarith [Finset.sup'_le Finset.univ_nonempty _ fun e _ ↦ hα e]))
    (le_sSup ⟨(u, c), T.mem_compatNonPenetratingSet_iff.mpr huc, rfl⟩))
  rintro _ ⟨⟨u, c⟩, huc, rfl⟩
  exact T.le_lpFormVal_of_feasible (fun e ↦ Finset.le_sup' (fun e' ↦ (T.youngsModulus * v /
    T.length e' ^ 2) * c e' ^ 2) (Finset.mem_univ e)) (T.mem_compatNonPenetratingSet_iff.mp huc)

/-- Equivalence between the epigraph LP/conic formulation `T.lpFormVal v` and the symmetric box
QP formulation `T.qpBetaFormVal v`. -/
theorem lpFormVal_eq_qpBetaFormVal [Nonempty M] [Fintype N]
    (hE : 0 ≤ T.youngsModulus) {v : ℝ} (hv : 0 ≤ v) :
    T.lpFormVal v = T.qpBetaFormVal v := by
  have hsq_id (c : M → ℝ) (e : M) : ((√(T.youngsModulus * v) / T.length e) * c e) ^ 2 =
      (T.youngsModulus * v / T.length e ^ 2) * c e ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hE hv)]
  refine le_antisymm (T.lpFormVal_le_iff.mpr fun u c α hα huc ↦ ?_)
    (T.qpBetaFormVal_le_iff.mpr fun u c β hβ huc ↦ T.le_lpFormVal_of_feasible (fun e ↦ by
      rw [← hsq_id]; have habs := abs_le.mpr (hβ e)
      simpa only [sq_abs] using sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans habs) |>.mpr habs)
      huc)
  obtain ⟨e₀⟩ := ‹Nonempty M›
  have hβ_sq : (√α) ^ 2 = α := Real.sq_sqrt ((mul_nonneg (div_nonneg (mul_nonneg hE hv)
    (sq_nonneg _)) (sq_nonneg _)).trans (hα e₀))
  rw [← hβ_sq]; exact T.le_qpBetaFormVal_of_feasible (fun e ↦ abs_le_of_sq_le_sq'
    (by rw [hsq_id, hβ_sq]; exact hα e) (Real.sqrt_nonneg α)) huc

/-- Equivalence between the primal design problem and the supremum of the displacement-only dual
functional `T.psiDual v u`. -/
theorem designPrimalVal_eq_iSup_psiDual [Fintype M] [Fintype N] [Fintype C]
    (hl : ∀ e, 0 < T.length e) {v : ℝ} (hv : 0 ≤ v) :
    T.designPrimalVal v = ⨆ u : N → ℝ, T.psiDual v u := by
  rw [T.designPrimalVal_eq_sInf_iSup_neg_perturbation, T.minimax_perturbation hl hv]
  refine le_antisymm (iSup_le fun ⟨u, c⟩ ↦ ?_) (iSup_le fun u ↦ ?_)
  · by_cases hc : ∀ e, c e = T.compatElongation u e
    · rw [show c = T.compatElongation u from funext hc, ← T.psiDual_def]; exact le_iSup _ u
    · push Not at hc; obtain ⟨e₀, he₀⟩ := hc
      exact ((sInf_le (Set.mem_image_of_mem _ (zero_mem_designSet T hv))).trans_eq
        (neg_perturbation_zero_eq_bot T 0 fun huc ↦
          he₀ ((T.complementaryFeasible_iff.mp huc).1 e₀))).trans bot_le
  · rw [T.psiDual_def]; exact le_iSup (fun p : (N → ℝ) × (M → ℝ) ↦
      sInf ((fun x : M → ℝ ↦ -T.perturbation x p.1 p.2 0 0) '' T.designSet v))
      (u, T.compatElongation u)

/-- Equivalence of all six truss topology optimization formulations under `0 < T.youngsModulus`,
`∀ e, 0 < T.length e`, `0 ≤ v`, and `∀ j, 0 ≤ T.gap j`: primal compliance, repaired rotated
SOCP, epigraph LP/conic, symmetric box QP, nonconvex equilibrium, and `psiDual`. -/
theorem truss_formulations_all_eq [Fintype M] [Nonempty M] [Fintype N] [Fintype C]
    (hE : 0 < T.youngsModulus) (hl : ∀ e, 0 < T.length e) {v : ℝ} (hv : 0 ≤ v)
    (hg : ∀ j, 0 ≤ T.gap j) :
    T.designPrimalVal v = T.trussSOCPVal v ∧
      T.trussSOCPVal v = T.lpFormVal v ∧
      T.lpFormVal v = T.qpBetaFormVal v ∧
      T.qpBetaFormVal v = T.notRecommendedVal v ∧
      T.notRecommendedVal v = ⨆ u : N → ℝ, T.psiDual v u := by
  exact ⟨T.designPrimalVal_eq_trussSOCPVal hE hl hg v,
    (T.designPrimalVal_eq_trussSOCPVal hE hl hg v).symm.trans
      (T.designPrimalVal_eq_lpFormVal hE.le hl hv),
    T.lpFormVal_eq_qpBetaFormVal hE.le hv,
    (T.lpFormVal_eq_qpBetaFormVal hE.le hv).symm.trans
      ((T.designPrimalVal_eq_lpFormVal hE.le hl hv).symm.trans
        (T.designPrimalVal_eq_notRecommendedVal hE.le hl hg v)),
    (T.designPrimalVal_eq_notRecommendedVal hE.le hl hg v).symm.trans
      (T.designPrimalVal_eq_iSup_psiDual hl hv)⟩

end PerturbationAndDuality

end ContactTruss

end Papers.arxiv_2011_07732

end

end
