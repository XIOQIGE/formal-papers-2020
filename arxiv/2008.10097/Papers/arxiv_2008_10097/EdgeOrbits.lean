module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.GraphModels

import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Edge-Orbit Decomposition, Orbit Factorization, and Cycle Expectation Formulas

This module formalizes Section 3 and Proposition `prop:cycle` of *Testing Correlation of Unlabeled
Random Graphs* (Wu, Xu, Yu, `arXiv:2008.10097`):

1. **Node-orbit and edge-orbit counts (`eq:sigmae`, `eq:N1N2`)**: node-orbit counts
   `nodeOrbitCount σ m`, edge orbits `edgeOrbit σ e` under `graphEdgePerm σ` on `OffDiagSym2 V`,
   edge-orbit counts `edgeOrbitCount σ k`, and exact closed forms for `edgeOrbitCount σ 1` (`N_1`)
   and `edgeOrbitCount σ 2` (`N_2`):
   - `N_1 = C(n_1, 2) + n_2`,
   - `N_2 = 2 * C(n_2, 2) + n_1 * n_2 + n_4`.
2. **Orbit likelihood-ratio factors and factorization (`eq:xo`, `eq:LR-orbit`, `eq:second3`)**:
   the edge-pair factor `edgePairFactor`, the orbit factor `orbitFactor` on `edgeOrbit σ e`,
   exact product factorization `prod_orbitFactor_eq` of `∏ e, L(A_e, B_{σ(e)}) * L(A_e, B_e)`,
   mutual independence of orbit factors across distinct edge orbits under product null measures
   (`iIndepFun_orbitFactor`), and expectation factorization `integral_prod_orbitFactor_eq`.
3. **Cycle expectation formulas (`prop:cycle`, `eq:wmcycle`, `eq:ercycle`)**:
   - **Gaussian Wigner**: `E_Q[X_O] = (1 - ρ^(2 |O|))⁻¹` for `|ρ| < 1` and every edge orbit `O`.
   - **Erdős–Rényi**: `E_Q[X_O] = 1 + (erCorr p s)^(2 |O|)` for `0 < p`, `p * s < 1` and every edge
     orbit `O`.

## Main declarations

- `edgeOrbitCount_one`, `edgeOrbitCount_two`.
- `edgePairFactor`, `orbitFactor`,
  `prod_orbitFactor_eq`, `iIndepFun_orbitFactor`,
  `integral_prod_orbitFactor_eq`.
- `gaussian_integral_orbitFactor`,
  `er_integral_orbitFactor`.

## Source correspondence

Source file: `main.tex`:
- : `edgeOrbitCount_one`,
  `edgeOrbitCount_two`.
- , , :
  `edgePairFactor`, `orbitFactor`,
  `prod_orbitFactor_eq`, `iIndepFun_orbitFactor`,
  `integral_prod_orbitFactor_eq`.
- , , :
  `gaussian_integral_orbitFactor`,
  `er_integral_orbitFactor`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

/-! ### 1. Exact Closed Forms for `N_1` and `N_2` (`eq:N1N2`) -/

section OrbitCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_filter_cycleLength_eq (σ : Equiv.Perm V) (m : ℕ) :
    #{v : V | σ.cycleLength v = m} = m * nodeOrbitCount σ m := by
  rw [nodeOrbitCount_def]; exact card_filter_orbit_eq σ m

private lemma card_filter_edgeCycleLength_eq (σ : Equiv.Perm V) (k : ℕ) :
    #{e : OffDiagSym2 V | (graphEdgePerm σ).cycleLength e = k} = k * edgeOrbitCount σ k := by
  rw [edgeOrbitCount_def, allEdgeOrbits_def]
  have h : edgeOrbit σ = (graphEdgePerm σ).cycleOrbit := funext (edgeOrbit_def σ)
  rw [h]; exact card_filter_orbit_eq (graphEdgePerm σ) k

/-- **Exact formula for `N_1` (`edgeOrbitCount σ 1`)**:
`edgeOrbitCount σ 1 = (nodeOrbitCount σ 1).choose 2 + nodeOrbitCount σ 2`. -/
theorem edgeOrbitCount_one (σ : Equiv.Perm V) :
    edgeOrbitCount σ 1 = (nodeOrbitCount σ 1).choose 2 + nodeOrbitCount σ 2 := by
  have hkey : 2 * edgeOrbitCount σ 1 =
      2 * ((nodeOrbitCount σ 1).choose 2 + nodeOrbitCount σ 2) := by
    have hlen1 : #{e : OffDiagSym2 V | (graphEdgePerm σ).cycleLength e = 1} =
        edgeOrbitCount σ 1 := by simpa using card_filter_edgeCycleLength_eq σ 1
    rw [← hlen1, two_mul_card_filter_offDiagSym2]
    let S₁ : Finset (V × V) :=
      (Finset.univ : Finset V).offDiag.filter fun p ↦ σ p.1 = p.1 ∧ σ p.2 = p.2
    let S₂ : Finset (V × V) :=
      (Finset.univ : Finset V).offDiag.filter fun p ↦ σ p.1 = p.2 ∧ σ p.2 = p.1
    have hpair_eq : ((Finset.univ : Finset V).offDiag.filter fun p ↦
        ∃ h : ¬ s(p.1, p.2).IsDiag,
          (graphEdgePerm σ).cycleLength ⟨s(p.1, p.2), h⟩ = 1) = S₁ ∪ S₂ := by
      ext ⟨u, v⟩
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_union, Equiv.Perm.cycleLength_eq_one_iff, Subtype.ext_iff,
        graphEdgePerm_apply_val]
      refine ⟨fun ⟨huv, _, heq⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hsym : s(σ u, σ v) = s(u, v) := heq
        rw [Sym2.eq_iff] at hsym
        exact hsym.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨huv, h1, h2⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inr ⟨huv, h1, h2⟩)
      · exact h.elim
          (fun ⟨huv, h1, h2⟩ ↦ ⟨huv, by simpa [Sym2.mk_isDiag_iff] using huv, by simp [h1, h2]⟩)
          (fun ⟨huv, h1, h2⟩ ↦ ⟨huv, by simpa [Sym2.mk_isDiag_iff] using huv, by
            change s(σ u, σ v) = s(u, v); rw [h1, h2, Sym2.eq_swap]⟩)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦
      (Finset.mem_offDiag.mp (Finset.mem_filter.mp h1).1).2.2
        ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hpair_eq, Finset.card_union_of_disjoint hdisj]
    let F₁ : Finset V := Finset.univ.filter fun v ↦ σ v = v
    have hF₁_card : #F₁ = nodeOrbitCount σ 1 := by
      have : F₁ = Finset.univ.filter fun v ↦ σ.cycleLength v = 1 := by
        ext v; simp [F₁, Equiv.Perm.cycleLength_eq_one_iff]
      rw [this, card_filter_cycleLength_eq σ 1, one_mul]
    have hS₁_eq : S₁ = F₁.offDiag := by
      ext ⟨u, v⟩; simp only [S₁, F₁, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
        true_and]; tauto
    have hS₁_card : #S₁ = 2 * (nodeOrbitCount σ 1).choose 2 := by
      rw [hS₁_eq, Finset.offDiag_card, hF₁_card, two_mul_choose_two, Nat.mul_sub_left_distrib,
        mul_one]
    let F₂ : Finset V := Finset.univ.filter fun v ↦ σ.cycleLength v = 2
    have hF₂_card : #F₂ = 2 * nodeOrbitCount σ 2 := card_filter_cycleLength_eq σ 2
    have hS₂_card : #S₂ = #F₂ := Finset.card_bij (fun p _ ↦ p.1)
      (fun ⟨u, v⟩ hp ↦ by
        obtain ⟨huv, h1, h2⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cycleLength_eq_two_iff σ u).mpr
          ⟨by rw [sq, Equiv.Perm.mul_apply, h1, h2],
            by rw [h1]; exact (Finset.mem_offDiag.mp huv).2.2.symm⟩⟩)
      (fun ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ h ↦ by
        dsimp at h; subst h
        exact Prod.ext rfl
          ((Finset.mem_filter.mp hp₁).2.1.symm.trans (Finset.mem_filter.mp hp₂).2.1))
      (fun u hu ↦ by
        obtain ⟨hsq, hne⟩ := (cycleLength_eq_two_iff σ u).mp (Finset.mem_filter.mp hu).2
        exact ⟨(u, σ u), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, hne.symm⟩, rfl, by simpa [sq] using hsq⟩, rfl⟩)
    rw [hS₁_card, hS₂_card, hF₂_card, mul_add]
  omega

/-- **Exact formula for `N_2` (`edgeOrbitCount σ 2`)**:
`N_2 = 2 * (nodeOrbitCount σ 2).choose 2 + nodeOrbitCount σ 1 * nodeOrbitCount σ 2 + n_4`. -/
theorem edgeOrbitCount_two (σ : Equiv.Perm V) :
    edgeOrbitCount σ 2 =
      2 * (nodeOrbitCount σ 2).choose 2 + nodeOrbitCount σ 1 * nodeOrbitCount σ 2 +
        nodeOrbitCount σ 4 := by
  have hlen12 : #{e : OffDiagSym2 V | ((graphEdgePerm σ) ^ 2) e = e} =
      edgeOrbitCount σ 1 + 2 * edgeOrbitCount σ 2 := by
    have hsplit : Finset.univ.filter (fun e : OffDiagSym2 V ↦ ((graphEdgePerm σ) ^ 2) e = e) =
        Finset.univ.filter (fun e : OffDiagSym2 V ↦ (graphEdgePerm σ).cycleLength e = 1) ∪
        Finset.univ.filter (fun e : OffDiagSym2 V ↦ (graphEdgePerm σ).cycleLength e = 2) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Equiv.Perm.cycleLength_eq_one_iff, cycleLength_eq_two_iff]
      exact ⟨fun h2 ↦ if h1 : graphEdgePerm σ e = e then Or.inl h1 else Or.inr ⟨h2, h1⟩,
        fun h ↦ h.elim (fun h1 ↦ by rw [sq, Equiv.Perm.mul_apply, h1, h1]) (fun ⟨h2, _⟩ ↦ h2)⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun e : OffDiagSym2 V ↦ (graphEdgePerm σ).cycleLength e = 1)
        (Finset.univ.filter fun e : OffDiagSym2 V ↦ (graphEdgePerm σ).cycleLength e = 2) :=
      Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        have hc1 := (Finset.mem_filter.mp h1).2
        have hc2 := (Finset.mem_filter.mp h2).2
        omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      card_filter_edgeCycleLength_eq σ 1, card_filter_edgeCycleLength_eq σ 2, one_mul]
  have hsq_count : 2 * #{e : OffDiagSym2 V | ((graphEdgePerm σ) ^ 2) e = e} =
      (nodeOrbitCount σ 1 + 2 * nodeOrbitCount σ 2) *
        (nodeOrbitCount σ 1 + 2 * nodeOrbitCount σ 2) -
        (nodeOrbitCount σ 1 + 2 * nodeOrbitCount σ 2) + 4 * nodeOrbitCount σ 4 := by
    rw [two_mul_card_filter_offDiagSym2]
    let T₁ : Finset (V × V) :=
      (Finset.univ : Finset V).offDiag.filter fun p ↦ (σ ^ 2) p.1 = p.1 ∧ (σ ^ 2) p.2 = p.2
    let T₂ : Finset (V × V) :=
      (Finset.univ : Finset V).offDiag.filter fun p ↦ (σ ^ 2) p.1 = p.2 ∧ (σ ^ 2) p.2 = p.1
    have hpair_eq : ((Finset.univ : Finset V).offDiag.filter fun p ↦
        ∃ h : ¬ s(p.1, p.2).IsDiag, ((graphEdgePerm σ) ^ 2) ⟨s(p.1, p.2), h⟩ =
          ⟨s(p.1, p.2), h⟩) = T₁ ∪ T₂ := by
      ext ⟨u, v⟩
      simp only [T₁, T₂, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_union, Subtype.ext_iff, graphEdgePerm_pow_apply]
      refine ⟨fun ⟨huv, _, heq⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hsym : s((σ ^ 2) u, (σ ^ 2) v) = s(u, v) := heq
        rw [Sym2.eq_iff] at hsym
        exact hsym.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨huv, h1, h2⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inr ⟨huv, h1, h2⟩)
      · exact h.elim
          (fun ⟨huv, h1, h2⟩ ↦ ⟨huv, by simpa [Sym2.mk_isDiag_iff] using huv, by
            change s((σ ^ 2) u, (σ ^ 2) v) = s(u, v); rw [h1, h2]⟩)
          (fun ⟨huv, h1, h2⟩ ↦ ⟨huv, by simpa [Sym2.mk_isDiag_iff] using huv, by
            change s((σ ^ 2) u, (σ ^ 2) v) = s(u, v); rw [h1, h2, Sym2.eq_swap]⟩)
    have hdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦
      (Finset.mem_offDiag.mp (Finset.mem_filter.mp h1).1).2.2
        ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hpair_eq, Finset.card_union_of_disjoint hdisj]
    let G₁₂ : Finset V := Finset.univ.filter fun v ↦ (σ ^ 2) v = v
    have hG₁₂_card : #G₁₂ = nodeOrbitCount σ 1 + 2 * nodeOrbitCount σ 2 := by
      have hsplit : G₁₂ =
          (Finset.univ.filter fun v ↦ σ.cycleLength v = 1) ∪
          (Finset.univ.filter fun v ↦ σ.cycleLength v = 2) := by
        ext v
        simp only [G₁₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Equiv.Perm.cycleLength_eq_one_iff, cycleLength_eq_two_iff]
        exact ⟨fun h2 ↦ if h1 : σ v = v then Or.inl h1 else Or.inr ⟨h2, h1⟩,
          fun h ↦ h.elim (fun h1 ↦ by rw [sq, Equiv.Perm.mul_apply, h1, h1]) (fun ⟨h2, _⟩ ↦ h2)⟩
      have hd : Disjoint (Finset.univ.filter fun v : V ↦ σ.cycleLength v = 1)
          (Finset.univ.filter fun v : V ↦ σ.cycleLength v = 2) :=
        Finset.disjoint_left.mpr fun v h1 h2 ↦ by
          have hc1 := (Finset.mem_filter.mp h1).2
          have hc2 := (Finset.mem_filter.mp h2).2
          omega
      rw [hsplit, Finset.card_union_of_disjoint hd, card_filter_cycleLength_eq σ 1,
        card_filter_cycleLength_eq σ 2, one_mul]
    have hT₁_eq : T₁ = G₁₂.offDiag := by
      ext ⟨u, v⟩
      simp only [T₁, G₁₂, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      tauto
    have hT₁_card : #T₁ = (nodeOrbitCount σ 1 + 2 * nodeOrbitCount σ 2) *
        (nodeOrbitCount σ 1 + 2 * nodeOrbitCount σ 2) -
        (nodeOrbitCount σ 1 + 2 * nodeOrbitCount σ 2) := by
      rw [hT₁_eq, Finset.offDiag_card, hG₁₂_card]
    let F₄ : Finset V := Finset.univ.filter fun v ↦ σ.cycleLength v = 4
    have hF₄_card : #F₄ = 4 * nodeOrbitCount σ 4 := card_filter_cycleLength_eq σ 4
    have hT₂_card : #T₂ = #F₄ := Finset.card_bij (fun p _ ↦ p.1)
      (fun ⟨u, v⟩ hp ↦ by
        obtain ⟨huv, h1, h2⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cycleLength_eq_four_iff σ u).mpr ⟨?_, ?_⟩⟩
        · rw [show 4 = 2 + 2 from rfl, pow_add, Equiv.Perm.mul_apply, h1, h2]
        · rw [h1]; exact (Finset.mem_offDiag.mp huv).2.2.symm)
      (fun ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ h ↦ by
        dsimp at h; subst h
        exact Prod.ext rfl ((Finset.mem_filter.mp hp₁).2.1.symm.trans
          (Finset.mem_filter.mp hp₂).2.1))
      (fun u hu ↦ by
        obtain ⟨h4, h2⟩ := (cycleLength_eq_four_iff σ u).mp (Finset.mem_filter.mp hu).2
        refine ⟨(u, (σ ^ 2) u), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, h2.symm⟩, rfl, ?_⟩, rfl⟩
        rw [← Equiv.Perm.mul_apply, ← pow_add]; exact h4)
    rw [hT₁_card, hT₂_card, hF₄_card]
  have hN1 := edgeOrbitCount_one σ
  have h2N1 : 2 * (nodeOrbitCount σ 1).choose 2 =
      nodeOrbitCount σ 1 * nodeOrbitCount σ 1 - nodeOrbitCount σ 1 := by
    rw [two_mul_choose_two, Nat.mul_sub_left_distrib, mul_one]
  have h2N2 : 2 * (nodeOrbitCount σ 2).choose 2 =
      nodeOrbitCount σ 2 * nodeOrbitCount σ 2 - nodeOrbitCount σ 2 := by
    rw [two_mul_choose_two, Nat.mul_sub_left_distrib, mul_one]
  have hle1 : nodeOrbitCount σ 1 ≤ nodeOrbitCount σ 1 * nodeOrbitCount σ 1 :=
    Nat.le_mul_self _
  have hle2 : nodeOrbitCount σ 2 ≤ nodeOrbitCount σ 2 * nodeOrbitCount σ 2 :=
    Nat.le_mul_self _
  have hle12 : nodeOrbitCount σ 1 + 2 * nodeOrbitCount σ 2 ≤
      (nodeOrbitCount σ 1 + 2 * nodeOrbitCount σ 2) *
        (nodeOrbitCount σ 1 + 2 * nodeOrbitCount σ 2) := Nat.le_mul_self _
  rw [hlen12] at hsq_count
  zify [hle1, hle2, hle12] at hsq_count hN1 h2N1 h2N2 ⊢
  linarith

end OrbitCounts

/-! ### 2. Orbit Likelihood-Ratio Factors, Factorization, and Mutual Independence -/

section OrbitFactors

/-- Single-edge second-moment factor `L(A_e, B_{σ(e)}) * L(A_e, B_e)` (inside `eq:xo`). -/
def edgePairFactor {V α : Type*} (L : α → α → ℝ) (σ : Equiv.Perm V)
    (p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α)) (e : OffDiagSym2 V) : ℝ :=
  L (p.1 e) (p.2 (graphEdgePerm σ e)) * L (p.1 e) (p.2 e)

theorem edgePairFactor_def {V α : Type*} (L : α → α → ℝ) (σ : Equiv.Perm V)
    (p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α)) (e : OffDiagSym2 V) :
    edgePairFactor L σ p e = L (p.1 e) (p.2 (graphEdgePerm σ e)) * L (p.1 e) (p.2 e) := rfl

/-- Orbit likelihood-ratio factor `X_O = ∏_{e ∈ O} L(A_e, B_{σ(e)}) L(A_e, B_e)`. -/
def orbitFactor {V α : Type*} (L : α → α → ℝ) (σ : Equiv.Perm V) (O : Finset (OffDiagSym2 V))
    (p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α)) : ℝ :=
  ∏ e ∈ O, edgePairFactor L σ p e

theorem orbitFactor_def {V α : Type*} (L : α → α → ℝ) (σ : Equiv.Perm V)
    (O : Finset (OffDiagSym2 V)) (p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α)) :
    orbitFactor L σ O p = ∏ e ∈ O, edgePairFactor L σ p e := rfl

variable {V α : Type*} [Fintype V] [DecidableEq V]

/-- **Product factorization across edge orbits**:
`∏ e, L(A_e, B_{σ(e)}) * L(A_e, B_e) = ∏ O ∈ allEdgeOrbits σ, orbitFactor L σ O (A, B)`. -/
theorem prod_orbitFactor_eq (L : α → α → ℝ) (σ : Equiv.Perm V)
    (p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α)) :
    (∏ e : OffDiagSym2 V, edgePairFactor L σ p e) =
      ∏ O ∈ allEdgeOrbits σ, orbitFactor L σ O p := by
  have hmaps : ∀ e ∈ (Finset.univ : Finset (OffDiagSym2 V)), edgeOrbit σ e ∈ allEdgeOrbits σ :=
    fun e _ ↦ by rw [allEdgeOrbits_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun O hO ↦ ?_
  rw [allEdgeOrbits_def] at hO
  obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO
  have hfib : Finset.univ.filter (fun e ↦ edgeOrbit σ e = edgeOrbit σ e₀) = edgeOrbit σ e₀ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeOrbit_eq_iff_sameCycle,
      mem_edgeOrbit_iff, Equiv.Perm.sameCycle_comm]
  rw [hfib, orbitFactor_def]

theorem graphEdgePerm_mem_of_mem_edgeOrbit {σ : Equiv.Perm V} {O : Finset (OffDiagSym2 V)}
    (hO : O ∈ allEdgeOrbits σ) {e : OffDiagSym2 V} (he : e ∈ O) :
    graphEdgePerm σ e ∈ O := by
  rw [allEdgeOrbits_def] at hO
  obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO
  rw [mem_edgeOrbit_iff] at he ⊢
  exact Equiv.Perm.sameCycle_apply_right.mpr he

private def localOrbitFactor (L : α → α → ℝ) (σ : Equiv.Perm V) {O : Finset (OffDiagSym2 V)}
    (hO : O ∈ allEdgeOrbits σ) (w : O → α × α) : ℝ :=
  ∏ e : O, L (w e).1 (w ⟨graphEdgePerm σ e.1, graphEdgePerm_mem_of_mem_edgeOrbit hO e.2⟩).2 *
    L (w e).1 (w e).2

private lemma localOrbitFactor_eq (L : α → α → ℝ) (σ : Equiv.Perm V) {O : Finset (OffDiagSym2 V)}
    (hO : O ∈ allEdgeOrbits σ) (p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α)) :
    localOrbitFactor L σ hO (fun e : O ↦ (p.1 e.1, p.2 e.1)) = orbitFactor L σ O p := by
  rw [localOrbitFactor, orbitFactor_def, ← Finset.prod_attach O]
  rfl

private lemma measurable_localOrbitFactor [MeasurableSpace α] {L : α → α → ℝ}
    (hL : Measurable fun q : α × α ↦ L q.1 q.2) (σ : Equiv.Perm V) {O : Finset (OffDiagSym2 V)}
    (hO : O ∈ allEdgeOrbits σ) :
    Measurable (localOrbitFactor L σ hO) := by
  refine Finset.measurable_prod Finset.univ fun e _ ↦ ?_
  have p1 : Measurable fun w : O → α × α ↦
      ((w e).1, (w ⟨graphEdgePerm σ e.1, graphEdgePerm_mem_of_mem_edgeOrbit hO e.2⟩).2) :=
    (measurable_fst.comp (measurable_pi_apply e)).prodMk
      (measurable_snd.comp (measurable_pi_apply _))
  have h1 : Measurable fun w : O → α × α ↦
      L (w e).1 (w ⟨graphEdgePerm σ e.1, graphEdgePerm_mem_of_mem_edgeOrbit hO e.2⟩).2 :=
    hL.comp p1
  have h2 : Measurable fun w : O → α × α ↦ L (w e).1 (w e).2 :=
    hL.comp (measurable_pi_apply e)
  exact h1.mul h2

private lemma mem_allEdgeOrbits (σ : Equiv.Perm V) (e : OffDiagSym2 V) :
    edgeOrbit σ e ∈ allEdgeOrbits σ := by
  rw [allEdgeOrbits_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ e)

private lemma eq_of_mem_allEdgeOrbits {σ : Equiv.Perm V} {O : allEdgeOrbits σ}
    {e : OffDiagSym2 V} (he : e ∈ O.1) : edgeOrbit σ e = O.1 := by
  rcases O with ⟨O', hO⟩
  dsimp only at he ⊢
  have hO' : O' ∈ Finset.univ.image (edgeOrbit σ) := by rwa [← allEdgeOrbits_def]
  obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO'
  exact edgeOrbit_eq_iff_sameCycle.mpr (mem_edgeOrbit_iff.mp he).symm

private def orbitBlockEquiv (σ : Equiv.Perm V) (β : Type*) [MeasurableSpace β] :
    (OffDiagSym2 V → β) ≃ᵐ (∀ O : allEdgeOrbits σ, O.1 → β) where
  toFun f O e := f e.1
  invFun g e := g ⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ ⟨e, self_mem_edgeOrbit σ e⟩
  left_inv _ := rfl
  right_inv g := by
    funext O ⟨e, he⟩
    have hsub : (⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ : allEdgeOrbits σ) = O :=
      Subtype.ext (eq_of_mem_allEdgeOrbits he)
    cases hsub; rfl
  measurable_toFun := Measurable.of_eval fun O ↦
    Measurable.of_eval fun (e : O.1) ↦ measurable_pi_apply e.1
  measurable_invFun := Measurable.of_eval fun (e : OffDiagSym2 V) ↦
    (measurable_pi_apply (a := (⟨e, self_mem_edgeOrbit σ e⟩ : edgeOrbit σ e))).comp
      (measurable_pi_apply (a := (⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ : allEdgeOrbits σ)))

private lemma measurePreserving_orbitBlockEquiv {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] (σ : Equiv.Perm V) :
    MeasurePreserving (orbitBlockEquiv σ β)
      (Measure.pi fun _ : OffDiagSym2 V ↦ ν)
      (Measure.pi fun O : allEdgeOrbits σ ↦ Measure.pi fun _ : O.1 ↦ ν) := by
  refine ⟨(orbitBlockEquiv σ β).measurable, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun O : allEdgeOrbits σ ↦
      Set.pi Set.univ '' Set.pi Set.univ (fun _ : O.1 ↦ {s : Set β | MeasurableSet s}))
    (fun _ ↦ generateFrom_pi)
    (fun _ ↦ isPiSystem_pi)
    (fun _ ↦ Measure.FiniteSpanningSetsIn.pi fun _ ↦ ν.toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht_meas ht_eq using hs
  rw [(orbitBlockEquiv σ β).map_apply]
  have hpre : (orbitBlockEquiv σ β) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun e : OffDiagSym2 V ↦
        t ⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ ⟨e, self_mem_edgeOrbit σ e⟩) := by
    ext f; simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun hf e ↦ ?_, fun hf O ↦ ?_⟩
    · have hO := hf ⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩
      rw [← ht_eq] at hO; exact hO ⟨e, self_mem_edgeOrbit σ e⟩ trivial
    · rw [← ht_eq]; intro ⟨e, he⟩ _
      have hsub : (⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ : allEdgeOrbits σ) = O :=
        Subtype.ext (eq_of_mem_allEdgeOrbits he)
      have hfe := hf e; cases hsub; exact hfe
  rw [hpre, Measure.pi_pi]
  have hmaps : ∀ e ∈ (Finset.univ : Finset (OffDiagSym2 V)),
      (⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ : allEdgeOrbits σ) ∈
        (Finset.univ : Finset (allEdgeOrbits σ)) := fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun O _ ↦ ?_
  rw [← ht_eq O, Measure.pi_pi]
  refine Finset.prod_bij (fun e he ↦ ⟨e, ?_⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun ⟨e, he⟩ _ ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Subtype.ext (eq_of_mem_allEdgeOrbits he)⟩, rfl⟩)
    (fun e he ↦ ?_)
  · have hEq : edgeOrbit σ e = O.1 := congrArg Subtype.val (Finset.mem_filter.mp he).2
    rw [← hEq]; exact self_mem_edgeOrbit σ e
  · have hsub : (⟨edgeOrbit σ e, mem_allEdgeOrbits σ e⟩ : allEdgeOrbits σ) = O :=
      (Finset.mem_filter.mp he).2
    cases hsub; rfl

private lemma map_orbitBlock_eq_pi [MeasurableSpace α] (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] (σ : Equiv.Perm V) :
    let Q := (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod
      (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀)
    MeasurePreserving
      (fun p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α) ↦
        orbitBlockEquiv σ (α × α)
          ((MeasurableEquiv.arrowProdEquivProdArrow α α (OffDiagSym2 V)).symm p))
      Q (Measure.pi fun O : allEdgeOrbits σ ↦ Measure.pi fun _ : O.1 ↦ μ₀.prod μ₀) := by
  intro Q
  have h1 := (measurePreserving_arrowProdEquivProdArrow α α (OffDiagSym2 V)
    (fun _ ↦ μ₀) (fun _ ↦ μ₀)).symm
  exact (measurePreserving_orbitBlockEquiv (μ₀.prod μ₀) σ).comp h1

/-- **Mutual independence of orbit factors** across distinct edge orbits `O ∈ allEdgeOrbits σ`
under any i.i.d. null measure `Q = (Measure.pi (fun _ ↦ μ₀)).prod (Measure.pi (fun _ ↦ μ₀))`. -/
theorem iIndepFun_orbitFactor [MeasurableSpace α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {L : α → α → ℝ} (hL : Measurable fun q : α × α ↦ L q.1 q.2) (σ : Equiv.Perm V) :
    iIndepFun (fun O : allEdgeOrbits σ ↦ orbitFactor L σ O.1)
      ((Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod
        (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀)) := by
  set Q := (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀)
  let ψ : ((OffDiagSym2 V → α) × (OffDiagSym2 V → α)) →
      (∀ O : allEdgeOrbits σ, O.1 → α × α) := fun p ↦
    orbitBlockEquiv σ (α × α)
      ((MeasurableEquiv.arrowProdEquivProdArrow α α (OffDiagSym2 V)).symm p)
  have hψ_meas : Measurable ψ :=
    (orbitBlockEquiv σ (α × α)).measurable.comp
      (MeasurableEquiv.arrowProdEquivProdArrow α α (OffDiagSym2 V)).symm.measurable
  have hmp : MeasurePreserving ψ Q
      (Measure.pi fun O : allEdgeOrbits σ ↦ Measure.pi fun _ : O.1 ↦ μ₀.prod μ₀) :=
    map_orbitBlock_eq_pi μ₀ σ
  have hind_pi : iIndepFun
      (fun (O : allEdgeOrbits σ) (g : ∀ O' : allEdgeOrbits σ, O'.1 → α × α) ↦
        localOrbitFactor L σ O.2 (g O))
      (Measure.pi fun O : allEdgeOrbits σ ↦ Measure.pi fun _ : O.1 ↦ μ₀.prod μ₀) :=
    iIndepFun_pi fun O ↦ (measurable_localOrbitFactor hL σ O.2).aemeasurable
  have hcomp : (fun (O : allEdgeOrbits σ) p ↦ orbitFactor L σ O.1 p) =
      fun (O : allEdgeOrbits σ) p ↦ localOrbitFactor L σ O.2 (ψ p O) := by
    ext O p; exact (localOrbitFactor_eq L σ O.2 p).symm
  rw [hcomp, iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre : ∀ O ∈ S,
      (fun p ↦ localOrbitFactor L σ O.2 (ψ p O)) ⁻¹' sets O =
        ψ ⁻¹' ((fun g : ∀ O' : allEdgeOrbits σ, O'.1 → α × α ↦
          localOrbitFactor L σ O.2 (g O)) ⁻¹' sets O) := fun _ _ ↦ rfl
  have hmeas_g : ∀ O ∈ S, MeasurableSet ((fun g : ∀ O' : allEdgeOrbits σ, O'.1 → α × α ↦
      localOrbitFactor L σ O.2 (g O)) ⁻¹' sets O) := fun O hO ↦
    ((measurable_localOrbitFactor hL σ O.2).comp (measurable_pi_apply O)) (hsets O hO)
  have hinter : (⋂ O ∈ S, (fun p ↦ localOrbitFactor L σ O.2 (ψ p O)) ⁻¹' sets O) =
      ψ ⁻¹' (⋂ O ∈ S, (fun g : ∀ O' : allEdgeOrbits σ, O'.1 → α × α ↦
        localOrbitFactor L σ O.2 (g O)) ⁻¹' sets O) := by
    ext p; simp
  have hm_inter : MeasurableSet (⋂ O ∈ S, (fun g : ∀ O' : allEdgeOrbits σ, O'.1 → α × α ↦
      localOrbitFactor L σ O.2 (g O)) ⁻¹' sets O) :=
    Finset.measurableSet_biInter S hmeas_g
  rw [hinter, hmp.measure_preimage hm_inter.nullMeasurableSet,
    hind_pi.measure_inter_preimage_eq_mul S hsets]
  refine Finset.prod_congr rfl fun O hO ↦ ?_
  exact (hmp.measure_preimage (hmeas_g O hO).nullMeasurableSet).symm

/-- **Expectation factorization of the second moment across edge orbits**:
`∫ p, (∏ e, edgePairFactor L σ p e) ∂Q = ∏ O ∈ allEdgeOrbits σ, ∫ p, orbitFactor L σ O p ∂Q`. -/
theorem integral_prod_orbitFactor_eq [MeasurableSpace α] (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] {L : α → α → ℝ} (hL : Measurable fun q : α × α ↦ L q.1 q.2)
    (σ : Equiv.Perm V) :
    let Q := (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod
      (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀)
    ∫ p, (∏ e : OffDiagSym2 V, edgePairFactor L σ p e) ∂Q =
      ∏ O ∈ allEdgeOrbits σ, ∫ p, orbitFactor L σ O p ∂Q := by
  intro Q
  simp_rw [prod_orbitFactor_eq L σ, ← Finset.prod_coe_sort (allEdgeOrbits σ)]
  have hind := iIndepFun_orbitFactor μ₀ hL σ
  have hmeas : ∀ O : allEdgeOrbits σ, Measurable (orbitFactor L σ O.1) := fun O ↦ by
    have heq : orbitFactor L σ O.1 = fun p ↦
        localOrbitFactor L σ O.2 (orbitBlockEquiv σ (α × α)
          ((MeasurableEquiv.arrowProdEquivProdArrow α α (OffDiagSym2 V)).symm p) O) :=
      funext fun p ↦ (localOrbitFactor_eq L σ O.2 p).symm
    rw [heq]
    exact (measurable_localOrbitFactor hL σ O.2).comp
      ((measurable_pi_apply O).comp ((orbitBlockEquiv σ (α × α)).measurable.comp
        (MeasurableEquiv.arrowProdEquivProdArrow α α (OffDiagSym2 V)).symm.measurable))
  exact hind.integral_fun_prod_eq_prod_integral fun O ↦ (hmeas O).aestronglyMeasurable

end OrbitFactors

/-! ### 3. Cycle Expectation Formulas (Proposition `prop:cycle`: Gaussian & Erdős–Rényi) -/

section CycleExpectations

private lemma cyclic_orbit_lintegral_eq {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] {L : α → α → ℝ}
    (hL_meas : Measurable fun q : α × α ↦ L q.1 q.2)
    (nextIdx : ∀ n, Fin n → Fin n) (k : ℕ) :
    ∫⁻ p : (Fin k → α) × (Fin k → α),
        ∏ i : Fin k, ENNReal.ofReal (L (p.1 i) (p.2 (nextIdx k i)) * L (p.1 i) (p.2 i))
        ∂((Measure.pi fun _ : Fin k ↦ μ₀).prod (Measure.pi fun _ : Fin k ↦ μ₀)) =
      ∫⁻ b : Fin k → α,
        ∏ i : Fin k, (∫⁻ a : α, ENNReal.ofReal (L a (b (nextIdx k i)) * L a (b i)) ∂μ₀)
        ∂(Measure.pi fun _ : Fin k ↦ μ₀) := by
  have hfactor : ∀ i : Fin k, Measurable fun p : (Fin k → α) × (Fin k → α) ↦
      ENNReal.ofReal (L (p.1 i) (p.2 (nextIdx k i)) * L (p.1 i) (p.2 i)) := fun i ↦ by
    have q1 : Measurable fun p : (Fin k → α) × (Fin k → α) ↦ (p.1 i, p.2 (nextIdx k i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply (nextIdx k i)).comp measurable_snd)
    have q2 : Measurable fun p : (Fin k → α) × (Fin k → α) ↦ (p.1 i, p.2 i) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact ((hL_meas.comp q1).mul (hL_meas.comp q2)).ennreal_ofReal
  have hmeas_prod : Measurable fun p : (Fin k → α) × (Fin k → α) ↦
      ∏ i : Fin k, ENNReal.ofReal (L (p.1 i) (p.2 (nextIdx k i)) * L (p.1 i) (p.2 i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hfactor i
  rw [lintegral_prod_symm _ hmeas_prod.aemeasurable]
  refine lintegral_congr fun b ↦ ?_
  let fb : Fin k → α → ℝ≥0∞ := fun i y ↦ ENNReal.ofReal (L y (b (nextIdx k i)) * L y (b i))
  have hfb : ∀ i : Fin k, Measurable (fb i) := fun i ↦ by
    have qb1 : Measurable fun y : α ↦ (y, b (nextIdx k i)) := measurable_id.prodMk measurable_const
    have qb2 : Measurable fun y : α ↦ (y, b i) := measurable_id.prodMk measurable_const
    exact ((hL_meas.comp qb1).mul (hL_meas.comp qb2)).ennreal_ofReal
  exact TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin k ↦ μ₀) hfb

private lemma lintegral_cyclic_chain {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (M : ℕ → α → α → ℝ≥0∞)
    (hM_meas : ∀ m, Measurable fun q : α × α ↦ M m q.1 q.2)
    (hM_conv : ∀ m ≥ 1, ∀ x y : α, ∫⁻ z, M m x z * M 1 z y ∂μ₀ = M (m + 1) x y)
    (k : ℕ) :
    ∫⁻ b : Fin (k + 1) → α,
        (M 1 (b 0) (b (Fin.last k)) *
          ∏ j : Fin k, M 1 (b j.succ) (b j.castSucc))
        ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ₀) =
      ∫⁻ x, M (k + 1) x x ∂μ₀ := by
  suffices hgen : ∀ (n : ℕ) (m : ℕ), 1 ≤ m →
      ∫⁻ b : Fin (n + 1) → α,
          (M m (b 0) (b (Fin.last n)) *
            ∏ j : Fin n, M 1 (b j.succ) (b j.castSucc))
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ₀) =
        ∫⁻ x, M (m + n) x x ∂μ₀ by
    simpa only [Nat.add_comm 1 k] using hgen k 1 le_rfl
  intro n
  induction n with
  | zero =>
    intro m _
    rw [← (measurePreserving_piUnique (fun _ : Fin 1 ↦ μ₀)).lintegral_comp_emb
      (MeasurableEquiv.piUnique _).measurableEmbedding]
    simp
  | succ n ih =>
    intro m hm
    let i_last : Fin (n + 2) := Fin.last (n + 1)
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ μ₀) i_last).symm
    let F : (Fin (n + 2) → α) → ℝ≥0∞ := fun b ↦
      M m (b 0) (b (Fin.last (n + 1))) * ∏ j : Fin (n + 1), M 1 (b j.succ) (b j.castSucc)
    have hF_meas : Measurable F := by
      have p_head : Measurable fun b : Fin (n + 2) → α ↦ (b 0, b (Fin.last (n + 1))) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_apply (Fin.last (n + 1)))
      have m_head : Measurable fun b : Fin (n + 2) → α ↦ M m (b 0) (b (Fin.last (n + 1))) :=
        (hM_meas m).comp p_head
      have m_tail : Measurable fun b : Fin (n + 2) → α ↦
          ∏ j : Fin (n + 1), M 1 (b j.succ) (b j.castSucc) :=
        Finset.measurable_prod Finset.univ fun (j : Fin (n + 1)) _ ↦ by
          have pj : Measurable fun b : Fin (n + 2) → α ↦ (b j.succ, b j.castSucc) :=
            (measurable_pi_apply j.succ).prodMk (measurable_pi_apply j.castSucc)
          exact (hM_meas 1).comp pj
      exact m_head.mul m_tail
    change ∫⁻ b, F b ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ₀) = _
    rw [← hmp.lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ α) i_last).symm.measurableEmbedding]
    have hcomp_meas : Measurable (fun a : α × (Fin (n + 1) → α) ↦
        F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ α) i_last).symm a)) :=
      hF_meas.comp (MeasurableEquiv.piFinSuccAbove _ i_last).symm.measurable
    rw [lintegral_prod_symm _ hcomp_meas.aemeasurable]
    have hinner : ∀ rest : Fin (n + 1) → α,
        ∫⁻ z : α, F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ α) i_last).symm
          (z, rest)) ∂μ₀ =
        M (m + 1) (rest 0) (rest (Fin.last n)) *
          ∏ j : Fin n, M 1 (rest j.succ) (rest j.castSucc) := by
      intro rest
      have hval : ∀ z : α, F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ α)
          i_last).symm (z, rest)) =
          (∏ j : Fin n, M 1 (rest j.succ) (rest j.castSucc)) *
            (M m (rest 0) z * M 1 z (rest (Fin.last n))) := by
        intro z
        set b := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ α) i_last).symm (z, rest)
        have hb_last : b (Fin.last (n + 1)) = z := by
          simp [b, i_last, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hb_cast : ∀ u : Fin (n + 1), b u.castSucc = rest u := fun u ↦ by
          simp [b, i_last, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hb0 : b 0 = rest 0 := by simpa only [Fin.castSucc_zero] using hb_cast 0
        dsimp only [F]
        rw [Fin.prod_univ_castSucc, hb0, hb_last, Fin.succ_last n, hb_last,
          hb_cast (Fin.last n)]
        have hprod_eq : (∏ i : Fin n, M 1 (b i.castSucc.succ) (b i.castSucc.castSucc)) =
            ∏ i : Fin n, M 1 (rest i.succ) (rest i.castSucc) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Fin.succ_castSucc i, hb_cast i.succ, hb_cast i.castSucc]
        rw [hprod_eq]
        ring
      simp_rw [hval]
      have hm_z : Measurable fun z : α ↦ M m (rest 0) z * M 1 z (rest (Fin.last n)) :=
        ((hM_meas m).comp (measurable_const.prodMk measurable_id)).mul
          ((hM_meas 1).comp (measurable_id.prodMk measurable_const))
      rw [lintegral_const_mul _ hm_z, hM_conv m hm, mul_comm]
    simp_rw [hinner]
    have hstep := ih (m + 1) (by omega)
    have hidx : m + 1 + n = m + (n + 1) := by omega
    rwa [hidx] at hstep

private def finNext (k : ℕ) (i : Fin (k + 1)) : Fin (k + 1) :=
  if h : i.1 + 1 < k + 1 then ⟨i.1 + 1, h⟩ else 0

private lemma prod_finNext_eq {M₀ : Type*} [CommMonoid M₀] {k : ℕ}
    (f : Fin (k + 1) → Fin (k + 1) → M₀) :
    (∏ i : Fin (k + 1), f (finNext k i) i) =
      f 0 (Fin.last k) * ∏ j : Fin k, f j.succ j.castSucc := by
  rw [Fin.prod_univ_castSucc, mul_comm]
  congr 1
  · simp [finNext, Fin.last]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : finNext k j.castSucc = j.succ := by simp [finNext, Fin.ext_iff, j.isLt]
    rw [hj]

private noncomputable def edgeOrbitParam {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (e₀ : OffDiagSym2 V) :
    Fin ((graphEdgePerm σ).cycleLength e₀) ≃ edgeOrbit σ e₀ :=
  Equiv.ofBijective
    (fun i ↦ ⟨((graphEdgePerm σ) ^ (i : ℕ)) e₀,
      mem_edgeOrbit_iff.mpr ⟨(i : ℕ), by simp⟩⟩)
    ⟨fun i j hij ↦ by
      by_contra hne
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hd : ((graphEdgePerm σ) ^ (j.1 - i.1)) e₀ = e₀ := by
          have h1 : ((graphEdgePerm σ) ^ j.1) e₀ = ((graphEdgePerm σ) ^ i.1) e₀ :=
            (Subtype.ext_iff.mp hij).symm
          have hsplit : j.1 = (j.1 - i.1) + i.1 := (Nat.sub_add_cancel hlt.le).symm
          rw [hsplit, add_comm, pow_add, Equiv.Perm.mul_apply] at h1
          exact ((graphEdgePerm σ) ^ i.1).injective h1
        have hdvd := ((Equiv.Perm.cycleLength_eq_iff
          ((graphEdgePerm σ).cycleLength_pos e₀)).mp rfl).2 (j.1 - i.1) (by omega)
          (by omega : j.1 - i.1 < (graphEdgePerm σ).cycleLength e₀)
        exact hdvd hd
      · exact hne (Fin.ext heq)
      · have hd : ((graphEdgePerm σ) ^ (i.1 - j.1)) e₀ = e₀ := by
          have h1 : ((graphEdgePerm σ) ^ i.1) e₀ = ((graphEdgePerm σ) ^ j.1) e₀ :=
            Subtype.ext_iff.mp hij
          have hsplit : i.1 = (i.1 - j.1) + j.1 := (Nat.sub_add_cancel hgt.le).symm
          rw [hsplit, add_comm, pow_add, Equiv.Perm.mul_apply] at h1
          exact ((graphEdgePerm σ) ^ j.1).injective h1
        have hdvd := ((Equiv.Perm.cycleLength_eq_iff
          ((graphEdgePerm σ).cycleLength_pos e₀)).mp rfl).2 (i.1 - j.1) (by omega)
          (by omega : i.1 - j.1 < (graphEdgePerm σ).cycleLength e₀)
        exact hdvd hd,
     fun ⟨e, he⟩ ↦ by
      obtain ⟨m, rfl⟩ := mem_edgeOrbit_iff.mp he
      have hd_pos : (0 : ℤ) < ((graphEdgePerm σ).cycleLength e₀ : ℤ) :=
        Nat.cast_pos.mpr ((graphEdgePerm σ).cycleLength_pos e₀)
      let r : ℕ := (m % ((graphEdgePerm σ).cycleLength e₀ : ℤ)).toNat
      have hr_lt : r < (graphEdgePerm σ).cycleLength e₀ := by
        have := Int.emod_lt_of_pos m hd_pos; omega
      refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
      change ((graphEdgePerm σ) ^ r) e₀ = ((graphEdgePerm σ) ^ m) e₀
      have hm_eq : m = (r : ℤ) + ((graphEdgePerm σ).cycleLength e₀ : ℤ) *
          (m / ((graphEdgePerm σ).cycleLength e₀ : ℤ)) := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg m hd_pos.ne')]
        exact (Int.emod_add_mul_ediv m _).symm
      have hper_base : ((graphEdgePerm σ) ^ ((graphEdgePerm σ).cycleLength e₀)) e₀ = e₀ :=
        ((Equiv.Perm.cycleLength_eq_iff ((graphEdgePerm σ).cycleLength_pos e₀)).mp rfl).1
      have hper : ((graphEdgePerm σ) ^ (((graphEdgePerm σ).cycleLength e₀ : ℤ) *
          (m / ((graphEdgePerm σ).cycleLength e₀ : ℤ)))) e₀ = e₀ := by
        rw [zpow_mul, zpow_natCast]
        exact Function.IsFixedPt.perm_zpow hper_base _
      conv_rhs => rw [hm_eq, zpow_add, Equiv.Perm.mul_apply, hper, zpow_natCast]⟩

private lemma edgeOrbitParam_apply {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (e₀ : OffDiagSym2 V) (i : Fin ((graphEdgePerm σ).cycleLength e₀)) :
    (edgeOrbitParam σ e₀ i).1 = ((graphEdgePerm σ) ^ (i : ℕ)) e₀ := rfl

private lemma edgeOrbitParam_next {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (e₀ : OffDiagSym2 V) {k : ℕ}
    (hk : (graphEdgePerm σ).cycleLength e₀ = k + 1) (i : Fin (k + 1)) :
    graphEdgePerm σ (edgeOrbitParam σ e₀ (Fin.cast hk.symm i)).1 =
      (edgeOrbitParam σ e₀ (Fin.cast hk.symm (finNext k i))).1 := by
  rw [edgeOrbitParam_apply, edgeOrbitParam_apply]
  dsimp only [finNext]
  split_ifs with h
  · simp only [Fin.val_cast, ← Equiv.Perm.mul_apply, ← pow_succ']
  · have hi_eq : i.1 + 1 = k + 1 := by omega
    simp only [Fin.val_cast, Fin.val_zero, pow_zero, Equiv.Perm.one_apply]
    rw [← Equiv.Perm.mul_apply, ← pow_succ', hi_eq, ← hk]
    exact ((Equiv.Perm.cycleLength_eq_iff ((graphEdgePerm σ).cycleLength_pos e₀)).mp rfl).1

private lemma lintegral_orbitFactor_eq_trace {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {L : α → α → ℝ} (hL_meas : Measurable fun q : α × α ↦ L q.1 q.2)
    (hL_nn : ∀ a b, 0 ≤ L a b)
    (M : ℕ → α → α → ℝ≥0∞)
    (hM_meas : ∀ m, Measurable fun q : α × α ↦ M m q.1 q.2)
    (hM1 : ∀ x y : α, ∫⁻ a, ENNReal.ofReal (L a x * L a y) ∂μ₀ = M 1 x y)
    (hM_conv : ∀ m ≥ 1, ∀ x y : α, ∫⁻ z, M m x z * M 1 z y ∂μ₀ = M (m + 1) x y)
    (σ : Equiv.Perm V) (e₀ : OffDiagSym2 V) :
    let Q := (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod
      (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀)
    ∫⁻ p, ENNReal.ofReal (orbitFactor L σ (edgeOrbit σ e₀) p) ∂Q =
      ∫⁻ x, M #(edgeOrbit σ e₀) x x ∂μ₀ := by
  intro Q
  have hlen_pos : 0 < (graphEdgePerm σ).cycleLength e₀ := (graphEdgePerm σ).cycleLength_pos e₀
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hlen_pos.ne'
  have hcard : #(edgeOrbit σ e₀) = k + 1 := (card_edgeOrbit σ e₀).trans hk
  rw [hcard]
  let O_orb : allEdgeOrbits σ := ⟨edgeOrbit σ e₀, mem_allEdgeOrbits σ e₀⟩
  let param : Fin (k + 1) ≃ O_orb.1 :=
    (Fin.castOrderIso hk.symm).toEquiv.trans (edgeOrbitParam σ e₀)
  let proj : (OffDiagSym2 V → α) × (OffDiagSym2 V → α) → (Fin (k + 1) → α) × (Fin (k + 1) → α) :=
    fun p ↦ (fun i ↦ p.1 (param i).1, fun i ↦ p.2 (param i).1)
  have hmp_proj : MeasurePreserving proj Q
      ((Measure.pi fun _ : Fin (k + 1) ↦ μ₀).prod (Measure.pi fun _ : Fin (k + 1) ↦ μ₀)) := by
    let f1 := (MeasurableEquiv.arrowProdEquivProdArrow α α (OffDiagSym2 V)).symm
    let f2 := orbitBlockEquiv σ (α × α)
    let f3 : (∀ O : allEdgeOrbits σ, O.1 → α × α) → (O_orb.1 → α × α) := Function.eval O_orb
    let f4 := MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) ↦ α × α) param.symm
    let f5 := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin (k + 1))
    have hproj_eq : proj = f5 ∘ f4 ∘ f3 ∘ f2 ∘ f1 := by
      ext p i
      · change p.1 (param i).1 =
          ((MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) ↦ α × α) param.symm
            (f2 (f1 p) O_orb)) i).1
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
        rfl
      · change p.2 (param i).1 =
          ((MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) ↦ α × α) param.symm
            (f2 (f1 p) O_orb)) i).2
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
        rfl
    rw [hproj_eq]
    have hm12 := map_orbitBlock_eq_pi μ₀ σ
    have hm3 : MeasurePreserving f3
        (Measure.pi fun O : allEdgeOrbits σ ↦ Measure.pi fun _ : O.1 ↦ μ₀.prod μ₀)
        (Measure.pi fun _ : O_orb.1 ↦ μ₀.prod μ₀) :=
      measurePreserving_eval _ O_orb
    have hm4 : MeasurePreserving f4
        (Measure.pi fun _ : O_orb.1 ↦ μ₀.prod μ₀)
        (Measure.pi fun _ : Fin (k + 1) ↦ μ₀.prod μ₀) :=
      measurePreserving_piCongrLeft (fun _ : Fin (k + 1) ↦ μ₀.prod μ₀) param.symm
    have hm5 : MeasurePreserving f5
        (Measure.pi fun _ : Fin (k + 1) ↦ μ₀.prod μ₀)
        ((Measure.pi fun _ : Fin (k + 1) ↦ μ₀).prod (Measure.pi fun _ : Fin (k + 1) ↦ μ₀)) :=
      measurePreserving_arrowProdEquivProdArrow α α (Fin (k + 1)) (fun _ ↦ μ₀) (fun _ ↦ μ₀)
    exact hm5.comp (hm4.comp (hm3.comp hm12))
  let G : (Fin (k + 1) → α) × (Fin (k + 1) → α) → ℝ≥0∞ := fun q ↦
    ∏ i : Fin (k + 1), ENNReal.ofReal (L (q.1 i) (q.2 (finNext k i)) * L (q.1 i) (q.2 i))
  have hG_meas : Measurable G := by
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    have p1 : Measurable fun q : (Fin (k + 1) → α) × (Fin (k + 1) → α) ↦
        (q.1 i, q.2 (finNext k i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply (finNext k i)).comp measurable_snd)
    have p2 : Measurable fun q : (Fin (k + 1) → α) × (Fin (k + 1) → α) ↦ (q.1 i, q.2 i) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact ((hL_meas.comp p1).mul (hL_meas.comp p2)).ennreal_ofReal
  have horb_eq : ∀ p, ENNReal.ofReal (orbitFactor L σ (edgeOrbit σ e₀) p) = G (proj p) := by
    intro p
    have hnn_e : ∀ e ∈ edgeOrbit σ e₀, 0 ≤ edgePairFactor L σ p e :=
      fun _ _ ↦ mul_nonneg (hL_nn _ _) (hL_nn _ _)
    rw [orbitFactor_def, ENNReal.ofReal_prod_of_nonneg hnn_e,
      ← Finset.prod_attach (edgeOrbit σ e₀)]
    dsimp only [G, proj]
    refine (Equiv.prod_comp param (fun e : O_orb.1 ↦
      ENNReal.ofReal (edgePairFactor L σ p e.1))).symm.trans ?_
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [edgePairFactor, param]
    simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
    rw [edgeOrbitParam_next σ e₀ hk i]
  simp_rw [horb_eq]
  rw [hmp_proj.lintegral_comp hG_meas,
    cyclic_orbit_lintegral_eq μ₀ hL_meas (fun n ↦ match n with | 0 => id | m + 1 => finNext m)
      (k + 1)]
  simp_rw [hM1]
  have hprod_split : ∀ b : Fin (k + 1) → α,
      (∏ i : Fin (k + 1), M 1 (b (finNext k i)) (b i)) =
        M 1 (b 0) (b (Fin.last k)) * ∏ j : Fin k, M 1 (b j.succ) (b j.castSucc) :=
    fun b ↦ prod_finNext_eq (fun i j ↦ M 1 (b i) (b j))
  simp_rw [hprod_split]
  exact lintegral_cyclic_chain μ₀ M hM_meas hM_conv k

private lemma measurable_gaussianOrbitFactor {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : ℝ) (σ : Equiv.Perm V) (e₀ : OffDiagSym2 V) :
    Measurable (orbitFactor (gaussianEdgeLR ρ) σ (edgeOrbit σ e₀)) := by
  have hcont : Continuous (orbitFactor (gaussianEdgeLR ρ) σ (edgeOrbit σ e₀)) := by
    have heq : orbitFactor (gaussianEdgeLR ρ) σ (edgeOrbit σ e₀) =
        fun p ↦ ∏ e ∈ edgeOrbit σ e₀,
          ((√(1 - ρ ^ 2))⁻¹ * Real.exp ((-ρ ^ 2 * (p.1 e ^ 2 + p.2 (graphEdgePerm σ e) ^ 2) +
              2 * ρ * p.1 e * p.2 (graphEdgePerm σ e)) / (2 * (1 - ρ ^ 2)))) *
          ((√(1 - ρ ^ 2))⁻¹ * Real.exp ((-ρ ^ 2 * (p.1 e ^ 2 + p.2 e ^ 2) +
              2 * ρ * p.1 e * p.2 e) / (2 * (1 - ρ ^ 2)))) := by
      ext p; simp only [orbitFactor_def, edgePairFactor_def, gaussianEdgeLR_def]
    rw [heq]; fun_prop
  exact hcont.measurable

/-- **Proposition `prop:cycle` for the Gaussian Wigner model**:
for `|ρ| < 1` and every edge orbit `O = edgeOrbit σ e₀`,
`∫ p, orbitFactor (gaussianEdgeLR ρ) σ O p ∂(gaussianNullMeasure V) = (1 - ρ ^ (2 * #O))⁻¹`. -/
theorem gaussian_integral_orbitFactor {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : ℝ} (hρ : |ρ| < 1) (σ : Equiv.Perm V) (e₀ : OffDiagSym2 V) :
    ∫ p, orbitFactor (gaussianEdgeLR ρ) σ (edgeOrbit σ e₀) p ∂gaussianNullMeasure V =
      (1 - ρ ^ (2 * #(edgeOrbit σ e₀)))⁻¹ := by
  have hρ_pow : ∀ m : ℕ, 1 ≤ m → |ρ ^ (2 * m)| < 1 := fun m hm ↦ by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ) hρ (by omega)
  let M : ℕ → ℝ → ℝ → ℝ≥0∞ := fun m x y ↦ ENNReal.ofReal (gaussianEdgeLR (ρ ^ (2 * m)) x y)
  have hM_meas : ∀ m, Measurable fun q : ℝ × ℝ ↦ M m q.1 q.2 :=
    fun _ ↦ (measurable_gaussianEdgeLR _).ennreal_ofReal
  have hL_int_conv : ∀ r₁ r₂ : ℝ, |r₁| < 1 → |r₂| < 1 → ∀ x y : ℝ,
      ∫⁻ z, ENNReal.ofReal (gaussianEdgeLR r₁ x z * gaussianEdgeLR r₂ z y) ∂gaussianReal 0 1 =
        ENNReal.ofReal (gaussianEdgeLR (r₁ * r₂) x y) := by
    intro r₁ r₂ hr₁ hr₂ x y
    have hnn : ∀ z, 0 ≤ gaussianEdgeLR r₁ x z * gaussianEdgeLR r₂ z y :=
      fun z ↦ mul_nonneg (gaussianEdgeLR_pos hr₁ x z).le (gaussianEdgeLR_pos hr₂ z y).le
    have hint : Integrable (fun z ↦ gaussianEdgeLR r₁ x z * gaussianEdgeLR r₂ z y)
        (gaussianReal 0 1) := by
      by_contra hnot
      have h0 := integral_undef hnot
      rw [integral_gaussianEdgeLR_mul hr₁ hr₂ x y] at h0
      exact (gaussianEdgeLR_pos (by rw [abs_mul]; nlinarith [abs_nonneg r₁, abs_nonneg r₂])
        x y).ne' h0
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
      integral_gaussianEdgeLR_mul hr₁ hr₂ x y]
  have hM1 : ∀ x y : ℝ,
      ∫⁻ a, ENNReal.ofReal (gaussianEdgeLR ρ a x * gaussianEdgeLR ρ a y) ∂gaussianReal 0 1 =
        M 1 x y := fun x y ↦ by
    simp_rw [gaussianEdgeLR_symm ρ _ x]
    simpa only [M, mul_one, sq] using hL_int_conv ρ ρ hρ hρ x y
  have hM_conv : ∀ m ≥ 1, ∀ x y : ℝ,
      ∫⁻ z, M m x z * M 1 z y ∂gaussianReal 0 1 = M (m + 1) x y := fun m hm x y ↦ by
    have hmul : ∀ z, M m x z * M 1 z y =
        ENNReal.ofReal (gaussianEdgeLR (ρ ^ (2 * m)) x z * gaussianEdgeLR (ρ ^ 2) z y) :=
      fun z ↦ by
        dsimp only [M]
        rw [Nat.mul_one, ← ENNReal.ofReal_mul (gaussianEdgeLR_pos (hρ_pow m hm) x z).le]
    simp_rw [hmul]
    rw [hL_int_conv _ _ (hρ_pow m hm) (by simpa using hρ_pow 1 le_rfl) x y]
    dsimp only [M]; congr 2; ring
  have htrace : ∀ m ≥ 1, ∫⁻ x, M m x x ∂gaussianReal 0 1 =
      ENNReal.ofReal (1 - ρ ^ (2 * m))⁻¹ := fun m hm ↦ by
    have hr : |ρ ^ (2 * m)| < 1 := hρ_pow m hm
    have hint : Integrable (fun x ↦ gaussianEdgeLR (ρ ^ (2 * m)) x x) (gaussianReal 0 1) := by
      by_contra hnot
      have h0 := integral_undef hnot
      rw [integral_gaussianEdgeLR_diag hr] at h0
      exact (inv_pos.mpr (by linarith [(abs_lt.mp hr).2] : 0 < 1 - ρ ^ (2 * m))).ne' h0
    dsimp only [M]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ (gaussianEdgeLR_pos hr x x).le), integral_gaussianEdgeLR_diag hr]
  have hl := lintegral_orbitFactor_eq_trace (gaussianReal 0 1) (measurable_gaussianEdgeLR ρ)
    (fun a b ↦ (gaussianEdgeLR_pos hρ a b).le) M hM_meas hM1 hM_conv σ e₀
  have hO_pos : 1 ≤ #(edgeOrbit σ e₀) := by
    rw [card_edgeOrbit]; exact (graphEdgePerm σ).cycleLength_pos e₀
  rw [htrace _ hO_pos] at hl
  have horb_nn : ∀ p, 0 ≤ orbitFactor (gaussianEdgeLR ρ) σ (edgeOrbit σ e₀) p :=
    fun _ ↦ Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (gaussianEdgeLR_pos hρ _ _).le (gaussianEdgeLR_pos hρ _ _).le
  rw [gaussianNullMeasure_def,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ horb_nn)
      (measurable_gaussianOrbitFactor ρ σ e₀).aestronglyMeasurable,
    hl, ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith [(abs_lt.mp (hρ_pow _ hO_pos)).2]))]

/-- **Proposition `prop:cycle` for the Erdős–Rényi model**:
for `0 < p` and `p * s < 1`, for every edge orbit `O = edgeOrbit σ e₀`,
`∫ q, orbitFactor (erEdgeLR p s) σ O q ∂(erNullMeasure V p s) = 1 + (erCorr p s) ^ (2 * #O)`. -/
theorem er_integral_orbitFactor {V : Type*} [Fintype V] [DecidableEq V]
    {p s : unitInterval} (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1)
    (σ : Equiv.Perm V) (e₀ : OffDiagSym2 V) :
    ∫ q, orbitFactor (erEdgeLR p s) σ (edgeOrbit σ e₀) q ∂erNullMeasure V p s =
      1 + erCorr p s ^ (2 * #(edgeOrbit σ e₀)) := by
  set μ₀ := bernoulliMeasure true false (unitIntervalMul p s)
  have h1ps : 0 < 1 - (p : ℝ) * (s : ℝ) := sub_pos.mpr hps
  have hps0 : 0 ≤ (p : ℝ) * (s : ℝ) := mul_nonneg hp.le s.2.1
  have hO_pos : 1 ≤ #(edgeOrbit σ e₀) := by
    rw [card_edgeOrbit]; exact (graphEdgePerm σ).cycleLength_pos e₀
  have hbt : μ₀ {true} = ENNReal.ofReal ((p : ℝ) * (s : ℝ)) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
    exact (ENNReal.ofReal_eq_coe_nnreal hps0).symm
  have hbf : μ₀ {false} = ENNReal.ofReal (1 - (p : ℝ) * (s : ℝ)) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
    exact (ENNReal.ofReal_eq_coe_nnreal h1ps.le).symm
  have hint_bool : ∀ g : Bool → ℝ, (∀ a, 0 ≤ g a) →
      ∫⁻ a, ENNReal.ofReal (g a) ∂μ₀ =
        ENNReal.ofReal ((p : ℝ) * (s : ℝ) * g true + (1 - (p : ℝ) * (s : ℝ)) * g false) := by
    intro g hg
    rw [lintegral_fintype, Fintype.sum_bool, hbt, hbf,
      ← ENNReal.ofReal_mul (hg true), ← ENNReal.ofReal_mul (hg false),
      ← ENNReal.ofReal_add (mul_nonneg (hg true) hps0) (mul_nonneg (hg false) h1ps.le)]
    congr 1; ring
  have horb_nn : ∀ q, 0 ≤ orbitFactor (erEdgeLR p s) σ (edgeOrbit σ e₀) q :=
    fun _ ↦ Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (erEdgeLR_nonneg p s _ _) (erEdgeLR_nonneg p s _ _)
  rcases s.2.1.eq_or_lt with hs0 | hs_pos
  · have hs_zero : (s : ℝ) = 0 := hs0.symm
    let M0 : ℕ → Bool → Bool → ℝ≥0∞ := fun _ _ _ ↦ 1
    have hM1 : ∀ x y : Bool,
        ∫⁻ a, ENNReal.ofReal (erEdgeLR p s a x * erEdgeLR p s a y) ∂μ₀ = M0 1 x y := fun x y ↦ by
      rw [hint_bool _ (fun a ↦ mul_nonneg (erEdgeLR_nonneg p s a x) (erEdgeLR_nonneg p s a y))]
      cases x <;> cases y <;> simp [M0, erEdgeLR_def, hs_zero]
    have hM_conv : ∀ m ≥ 1, ∀ x y : Bool, ∫⁻ z, M0 m x z * M0 1 z y ∂μ₀ = M0 (m + 1) x y := by
      intro m _ x y; dsimp only [M0]; rw [mul_one, lintegral_const, measure_univ, mul_one]
    have hl := lintegral_orbitFactor_eq_trace μ₀ (measurable_of_finite _) (erEdgeLR_nonneg p s)
      M0 (fun _ ↦ measurable_const) hM1 hM_conv σ e₀
    have htrace : ∫⁻ x, M0 #(edgeOrbit σ e₀) x x ∂μ₀ = 1 := by
      dsimp only [M0]; rw [lintegral_const, measure_univ, mul_one]
    rw [htrace] at hl
    rw [erNullMeasure_def,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ horb_nn)
        (measurable_of_finite _).aestronglyMeasurable,
      hl, ENNReal.toReal_one, erCorr_def, hs_zero, zero_mul, zero_div, zero_pow (by omega),
      add_zero]
  · have hps_pos : 0 < (p : ℝ) * (s : ℝ) := mul_pos hp hs_pos
    let sqd := √((p : ℝ) * (s : ℝ) * (1 - (p : ℝ) * (s : ℝ)))
    have hden_pos : 0 < (p : ℝ) * (s : ℝ) * (1 - (p : ℝ) * (s : ℝ)) := mul_pos hps_pos h1ps
    have hsqd_ne : sqd ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
    have hsqrt_sq : sqd ^ 2 = (p : ℝ) * (s : ℝ) * (1 - (p : ℝ) * (s : ℝ)) :=
      Real.sq_sqrt hden_pos.le
    let φ : Bool → ℝ := fun b ↦
      if b then (1 - (p : ℝ) * (s : ℝ)) / sqd else -((p : ℝ) * (s : ℝ)) / sqd
    have hφ_prod : ∀ x y : Bool, φ x * φ y = match x, y with
        | true, true => (1 - (p : ℝ) * (s : ℝ)) / ((p : ℝ) * (s : ℝ))
        | true, false => -1
        | false, true => -1
        | false, false => ((p : ℝ) * (s : ℝ)) / (1 - (p : ℝ) * (s : ℝ)) := by
      rintro (_ | _) (_ | _) <;> simp only [φ, ↓reduceIte, Bool.false_eq_true] <;>
        (rw [div_mul_div_comm, ← sq sqd, hsqrt_sq]; field_simp [hps_pos.ne', h1ps.ne'])
    have hK_nn : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → ∀ x y : Bool, 0 ≤ 1 + r * (φ x * φ y) := by
      intro r hr0 hr1 x y; rw [hφ_prod]; cases x <;> cases y <;> dsimp only
      · positivity
      · linarith
      · linarith
      · positivity
    have hρ0 : 0 ≤ erCorr p s := erCorr_nonneg p s
    have hρ1 : erCorr p s ≤ 1 := erCorr_le_one p s
    have hρ_pow_nn : ∀ m : ℕ, 0 ≤ erCorr p s ^ (2 * m) := fun _ ↦ pow_nonneg hρ0 _
    have hρ_pow_le1 : ∀ m : ℕ, erCorr p s ^ (2 * m) ≤ 1 := fun _ ↦ pow_le_one₀ hρ0 hρ1
    let M : ℕ → Bool → Bool → ℝ≥0∞ := fun m x y ↦
      ENNReal.ofReal (1 + erCorr p s ^ (2 * m) * (φ x * φ y))
    have hM1 : ∀ x y : Bool,
        ∫⁻ a, ENNReal.ofReal (erEdgeLR p s a x * erEdgeLR p s a y) ∂μ₀ = M 1 x y := fun x y ↦ by
      rw [hint_bool _ (fun a ↦ mul_nonneg (erEdgeLR_nonneg p s a x) (erEdgeLR_nonneg p s a y))]
      dsimp only [M]; rw [Nat.mul_one, hφ_prod]
      congr 1
      cases x <;> cases y <;> simp only [erEdgeLR_def, erCorr_def] <;>
        (field_simp [hp.ne', hs_pos.ne', h1ps.ne']; ring)
    have hM_conv : ∀ m ≥ 1, ∀ x y : Bool,
        ∫⁻ z, M m x z * M 1 z y ∂μ₀ = M (m + 1) x y := fun m _ x y ↦ by
      have hmul : ∀ z, M m x z * M 1 z y = ENNReal.ofReal
          ((1 + erCorr p s ^ (2 * m) * (φ x * φ z)) *
            (1 + erCorr p s ^ 2 * (φ z * φ y))) := fun z ↦ by
        dsimp only [M]
        rw [Nat.mul_one, ← ENNReal.ofReal_mul (hK_nn (hρ_pow_nn m) (hρ_pow_le1 m) x z)]
      simp_rw [hmul]
      rw [hint_bool _ (fun z ↦ mul_nonneg (hK_nn (hρ_pow_nn m) (hρ_pow_le1 m) x z)
        (hK_nn (hρ_pow_nn 1) (hρ_pow_le1 1) z y))]
      dsimp only [M]; congr 1
      cases x <;> cases y <;> simp only [φ, ↓reduceIte, Bool.false_eq_true] <;>
        (field_simp [hsqd_ne]; rw [hsqrt_sq]; ring)
    have htrace : ∀ m : ℕ, ∫⁻ x, M m x x ∂μ₀ = ENNReal.ofReal (1 + erCorr p s ^ (2 * m)) := by
      intro m; dsimp only [M]
      rw [hint_bool _ (fun x ↦ hK_nn (hρ_pow_nn m) (hρ_pow_le1 m) x x)]
      congr 1; rw [hφ_prod true true, hφ_prod false false]
      field_simp [hps_pos.ne', h1ps.ne']; ring
    have hl := lintegral_orbitFactor_eq_trace μ₀ (measurable_of_finite _) (erEdgeLR_nonneg p s)
      M (fun _ ↦ measurable_of_finite _) hM1 hM_conv σ e₀
    rw [htrace] at hl
    rw [erNullMeasure_def,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ horb_nn)
        (measurable_of_finite _).aestronglyMeasurable,
      hl, ENNReal.toReal_ofReal (by positivity)]

end CycleExpectations

end Papers.arxiv_2008_10097
