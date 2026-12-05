module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Andreas Göbel, Martin S.
   Krejca, Marcus Pappik, "Polymer Dynamics via Cliques: New Conditions for Approximations",
   arXiv:2007.08293, https://arxiv.org/abs/2007.08293, DOI:
   https://doi.org/10.1016/j.tcs.2022.11.035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedConnectedRaney
public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2007_08293.Defs

import all Papers.arxiv_2007_08293.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Bipartite Expander Polymer Approximation and Subgraph Enumeration

Formalization of the polymer reduction and subgraph-counting/enumeration lemmas in Appendix E
(`appendix.tex:727-788`) of *Polymer Dynamics via Cliques: New Conditions for Approximations*
(`arXiv:2007.08293`), used in `Papers.arxiv_2007_08293.BipartiteExpanders` for `thm:hc_appx`:

1. **Polymer-model approximation (`hc_alpha`, `lemma:hc_alpha`)**: for every bipartite
   `α`-expander `G` with `G.edgeSet.Nonempty` (excluding edgeless graphs such as `K₂ᶜ`) and
   `λ ≥ exp (11 / α)`, the side polymer models `hcSidePartition G V_L λ` and
   `hcSidePartition G V_R λ` satisfy
   `(1 - exp(-n)) Z(G, λ) ≤ (1 + λ)^|V_R| Z^(L) + (1 + λ)^|V_L| Z^(R) ≤ (1 + exp(-n)) Z(G, λ)`.
2. **Rooted connected induced subgraph count (`count_vertex`, `lemma:count_vertex`)**: exact-size
   Borgs–Chayes–Kahn–Lovász Lemma 2.1 wrapper via `RootedConnectedRaney`, plus `G^2` degree bound
   `degree_graphPower_two_le`.
3. **Rooted connected induced subgraph enumeration (`enumRootedConnected`, `enum_vertex`,
   `lemma:enum_vertex`)**: explicit BFS step-code enumerator with membership characterization
   and step-count bounds `≤ k * (e d)^k` and `≤ exp (C k log d)` (`2 ≤ d`).

## Main declarations

- `Papers.arxiv_2007_08293.hc_alpha`
- `Papers.arxiv_2007_08293.degree_graphPower_two_le`,
  `Papers.arxiv_2007_08293.count_vertex`, `Papers.arxiv_2007_08293.count_vertex_finset`
- `Papers.arxiv_2007_08293.enumRootedConnected`,
  `Papers.arxiv_2007_08293.enumRootedConnectedSteps`,
  `Papers.arxiv_2007_08293.enumRootedConnectedRuntime`,
  `Papers.arxiv_2007_08293.mem_enumRootedConnected_iff`,
  `Papers.arxiv_2007_08293.card_enumRootedConnected_le_steps`,
  `Papers.arxiv_2007_08293.enumRootedConnectedSteps_le_exp_mul_pow`,
  `Papers.arxiv_2007_08293.enumRootedConnectedSteps_le_exp_one_add_log`,
  `Papers.arxiv_2007_08293.enumRootedConnectedRuntime_le_exp_one_add_log`,
  `Papers.arxiv_2007_08293.half_lt_log_two`, `Papers.arxiv_2007_08293.enum_vertex`

## Source correspondence

- `content/appendix.tex`: lines 727–788 (`lemma:hc_alpha`,
  `lemma:count_vertex`, `lemma:enum_vertex`).

## Formalization Notes

- `lemma:hc_alpha` requires `G.edgeSet.Nonempty` (to exclude edgeless bipartite `α`-expanders such
  as `K₂ᶜ` on two isolated vertices).
- `lemma:count_vertex` holds for exact subset size `k` (`W.ncard = k`), as used in `thm:hc_appx`.
- `lemma:enum_vertex` requires `2 ≤ d` for `exp (O(k log d))` (`d = 1` gives `log 1 = 0`);
  `enumRootedConnectedRuntime_le_exp_one_add_log` holds for all `1 ≤ d`.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2007_08293

/-! ### 1. Hard-Core Polymer Approximation on Bipartite Expanders (`lemma:hc_alpha`) -/

section BipartiteExpanderAlpha

private lemma sum_powerset_pow_card {V : Type*} (T : Finset V) (lam : ℝ) :
    ∑ s ∈ T.powerset, lam ^ s.card = (1 + lam) ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hmul :
            ∑ x ∈ s.powerset, lam ^ (insert a x).card =
              ∑ x ∈ s.powerset, lam ^ x.card * lam := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hx h)), pow_succ]
        rw [hmul, ← Finset.sum_mul, ih, Finset.card_insert_of_notMem ha, pow_succ]
        ring
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h ↦ ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h ↦ ha (Finset.mem_powerset.mp hy h)
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using
          congrArg (fun t : Finset V ↦ t.erase a) hxy
    · rw [Finset.disjoint_left]
      rintro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨x, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a x))

private lemma isIndepSet_of_subset_part {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    {S : Finset V} (hS : S ⊆ A) : G.IsIndepSet (S : Set V) := fun _ hu _ hv _ hadj ↦
  Set.disjoint_left.mp hbip.disjoint (hS hv) (hbip.mem_of_mem_adj (hS hu) hadj)

private lemma graphNeighbors_subset_other {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) {S : Finset V} (hS : S ⊆ A) :
    graphNeighbors G S ⊆ B := by
  intro w hw
  rcases mem_graphNeighbors.mp hw with ⟨v, hv, hadj⟩
  exact Finset.mem_coe.mp (hbip.mem_of_mem_adj (Finset.mem_coe.mpr (hS hv)) hadj)

private lemma isIndepSet_union_of_subset_diff_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) {S T : Finset V}
    (hS : S ⊆ A) (hT : T ⊆ B \ graphNeighbors G S) :
    G.IsIndepSet ((S ∪ T : Finset V) : Set V) := by
  have hTB : T ⊆ B := hT.trans Finset.sdiff_subset
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, Finset.mem_union] at hu hv
  rcases hu with huS | huT <;> rcases hv with hvS | hvT
  · exact isIndepSet_of_subset_part hbip hS huS hvS hadj.ne hadj
  · exact (Finset.mem_sdiff.mp (hT hvT)).2 (mem_graphNeighbors.mpr ⟨u, huS, hadj⟩)
  · exact (Finset.mem_sdiff.mp (hT huT)).2 (mem_graphNeighbors.mpr ⟨v, hvS, hadj.symm⟩)
  · exact isIndepSet_of_subset_part hbip.symm hTB huT hvT hadj.ne hadj

private lemma neighbors_subset_sdiff_of_indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    I ∩ B ⊆ B \ graphNeighbors G (I ∩ A) := by
  intro w hw
  rw [Finset.mem_inter] at hw
  refine Finset.mem_sdiff.mpr ⟨hw.2, fun hN ↦ ?_⟩
  rcases mem_graphNeighbors.mp hN with ⟨v, hv, hadj⟩
  exact hI (Finset.mem_inter.mp hv).1 hw.1 hadj.ne hadj

private lemma card_parts_ge_one_of_edgeSet_nonempty {V : Type*} {G : SimpleGraph V}
    {V_L V_R : Finset V} (hbip : G.IsBipartiteWith (V_L : Set V) (V_R : Set V))
    (hedge : G.edgeSet.Nonempty) : 1 ≤ V_L.card ∧ 1 ≤ V_R.card := by
  obtain ⟨⟨u, v⟩, he⟩ := hedge
  rcases hbip.mem_of_adj he with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
  · exact ⟨Finset.card_pos.mpr ⟨u, huL⟩, Finset.card_pos.mpr ⟨v, hvR⟩⟩
  · exact ⟨Finset.card_pos.mpr ⟨v, hvL⟩, Finset.card_pos.mpr ⟨u, huR⟩⟩

private lemma indep_side_not_both_large {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V_L V_R : Finset V} {α : ℝ}
    (hexp : IsBipartiteAlphaExpander G V_L V_R α) (hedge : G.edgeSet.Nonempty)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ((I ∩ V_L).card : ℝ) ≤ (V_L.card : ℝ) / 2 ∨
      ((I ∩ V_R).card : ℝ) ≤ (V_R.card : ℝ) / 2 := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hL_gt, hR_gt⟩
  rw [isBipartiteAlphaExpander_def] at hexp
  rcases hexp with ⟨hα0, _, hbip, _, _, hexpL, hexpR⟩
  obtain ⟨hL1, hR1⟩ := card_parts_ge_one_of_edgeSet_nonempty hbip hedge
  have htwo_side : ∀ {A B : Finset V},
      G.IsBipartiteWith (A : Set V) (B : Set V) →
      (∀ S : Finset V, S ⊆ B → (S.card : ℝ) ≤ (B.card : ℝ) / 2 →
        (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ)) →
      1 ≤ B.card → A.card = 1 → 2 ≤ B.card → False := by
    intro A B hbipAB hexpB hB1 hAeq hB2
    obtain ⟨w, hwB⟩ := Finset.card_pos.mp hB1
    have hS_small : (({w} : Finset V).card : ℝ) ≤ (B.card : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB2
      simp only [Finset.card_singleton, Nat.cast_one]; linarith
    have hN := hexpB {w} (Finset.singleton_subset_iff.mpr hwB) hS_small
    have hN_le : ((graphNeighbors G {w}).card : ℝ) ≤ 1 := by
      have hsub := graphNeighbors_subset_other hbipAB.symm (Finset.singleton_subset_iff.mpr hwB)
      have h1 : (graphNeighbors G {w}).card ≤ A.card := Finset.card_le_card hsub
      exact_mod_cast hAeq ▸ h1
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hN
    linarith
  have mem_gt_half_singleton : ∀ {A : Finset V} {x : V}, A = {x} →
      (A.card : ℝ) / 2 < ((I ∩ A).card : ℝ) → x ∈ I := by
    intro A x hA hgt
    have hpos_r : (0 : ℝ) < ((I ∩ A).card : ℝ) := by
      rw [hA] at hgt ⊢; simp only [Finset.card_singleton, Nat.cast_one] at hgt; linarith
    have hpos : 0 < (I ∩ A).card := by exact_mod_cast hpos_r
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter, hA, Finset.mem_singleton] at hy
    exact hy.2 ▸ hy.1
  have hL2 : 2 ≤ V_L.card := by
    by_contra hLlt
    have hLeq : V_L.card = 1 := by omega
    by_cases hR2 : 2 ≤ V_R.card
    · exact htwo_side hbip hexpR hR1 hLeq hR2
    · have hReq : V_R.card = 1 := by omega
      obtain ⟨u, huL⟩ := Finset.card_eq_one.mp hLeq
      obtain ⟨v, hvR⟩ := Finset.card_eq_one.mp hReq
      have huI := mem_gt_half_singleton huL hL_gt
      have hvI := mem_gt_half_singleton hvR hR_gt
      obtain ⟨⟨a, b⟩, he⟩ := hedge
      rcases hbip.mem_of_adj he with ⟨haL, hbR⟩ | ⟨haR, hbL⟩
      · have hau : a = u := Finset.mem_singleton.mp (huL ▸ haL)
        have hbv : b = v := Finset.mem_singleton.mp (hvR ▸ hbR)
        exact hI (hau ▸ huI) (hbv ▸ hvI) he.ne he
      · have hbu : b = u := Finset.mem_singleton.mp (huL ▸ hbL)
        have hav : a = v := Finset.mem_singleton.mp (hvR ▸ haR)
        exact hI (hbu ▸ huI) (hav ▸ hvI) he.symm.ne he.symm
  have hR2 : 2 ≤ V_R.card := by
    by_contra hRlt
    exact htwo_side hbip.symm hexpL hL1 (by omega) hL2
  have side_lt : ∀ {A B : Finset V},
      G.IsBipartiteWith (A : Set V) (B : Set V) →
      (∀ S : Finset V, S ⊆ A → (S.card : ℝ) ≤ (A.card : ℝ) / 2 →
        (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ)) →
      2 ≤ A.card → (A.card : ℝ) / 2 < ((I ∩ A).card : ℝ) →
      (B.card : ℝ) / 2 < ((I ∩ B).card : ℝ) → A.card < B.card := by
    intro A B hbipAB hexpA hA2 hIA hIB
    have hdiv_lt : A.card / 2 < (I ∩ A).card := by
      have h2 : (2 : ℝ) * ((A.card / 2 : ℕ) : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast (by omega : 2 * (A.card / 2) ≤ A.card)
      exact_mod_cast (by linarith : ((A.card / 2 : ℕ) : ℝ) < ((I ∩ A).card : ℝ))
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hdiv_lt.le
    have hS_A : S ⊆ A := hS_sub.trans Finset.inter_subset_right
    have hS_small : (S.card : ℝ) ≤ (A.card : ℝ) / 2 := by
      have h2 : (2 : ℝ) * ((A.card / 2 : ℕ) : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast (by omega : 2 * (A.card / 2) ≤ A.card)
      rw [hS_card]; linarith
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
      rw [hS_card]; exact_mod_cast (by omega : 0 < A.card / 2)
    have hN_gt_nat : A.card / 2 < (graphNeighbors G S).card := by
      have hN_exp := hexpA S hS_A hS_small
      have hN_gt : (S.card : ℝ) < ((graphNeighbors G S).card : ℝ) := by nlinarith
      rw [hS_card] at hN_gt; exact_mod_cast hN_gt
    have hN_sub : graphNeighbors G S ⊆ B \ (I ∩ B) := by
      intro w hw
      rcases mem_graphNeighbors.mp hw with ⟨v, hvS, hadj⟩
      exact Finset.mem_sdiff.mpr ⟨hbipAB.mem_of_mem_adj (hS_A hvS) hadj, fun hwIB ↦
        hI (Finset.mem_inter.mp (hS_sub hvS)).1 (Finset.mem_inter.mp hwIB).1 hadj.ne hadj⟩
    have hN_le_diff : (graphNeighbors G S).card ≤ B.card - (I ∩ B).card := by
      have h := Finset.card_le_card hN_sub
      rwa [Finset.card_sdiff_of_subset Finset.inter_subset_right] at h
    have hIB_nat : B.card < 2 * (I ∩ B).card := by
      exact_mod_cast (by linarith : (B.card : ℝ) < 2 * ((I ∩ B).card : ℝ))
    have hIB_le : (I ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hLR := side_lt hbip hexpL hL2 hL_gt hR_gt
  have hRL := side_lt hbip.symm hexpR hR2 hR_gt hL_gt
  omega

private def IsHcPolyFam {V : Type*} [Fintype V] (G : SimpleGraph V) (side : Finset V)
    (Γ : Finset (hcPolymer G side)) : Prop :=
  ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ hcIncompat G γ γ'

private def unionPoly {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {side : Finset V} (Γ : Finset (hcPolymer G side)) : Finset V :=
  Γ.biUnion fun γ ↦ γ.val

private lemma unionPoly_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {side : Finset V} (Γ : Finset (hcPolymer G side)) :
    unionPoly Γ ⊆ side := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨γ, _, hvγ⟩
  exact γ.subset hvγ

private lemma hcPolymer_disjoint_of_not_incompat {V : Type*} [Fintype V]
    {G : SimpleGraph V} {side : Finset V} {γ₁ γ₂ : hcPolymer G side}
    (h : ¬ hcIncompat G γ₁ γ₂) : Disjoint γ₁.val γ₂.val :=
  Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ h ⟨v, hv₁, v, hv₂, by simp⟩

private lemma hcPolymer_neighbors_disjoint_of_not_incompat {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {side : Finset V} {γ₁ γ₂ : hcPolymer G side}
    (h : ¬ hcIncompat G γ₁ γ₂) :
    Disjoint (graphNeighbors G γ₁.val) (graphNeighbors G γ₂.val) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_graphNeighbors.mp hx₁ with ⟨v, hv, hadj₁⟩
  rcases mem_graphNeighbors.mp hx₂ with ⟨w, hw, hadj₂⟩
  refine h ⟨v, hv, w, hw, ?_⟩
  by_cases hvw : v = w
  · subst hvw; simp
  · have hed : G.edist v w ≤ 2 := by
      calc G.edist v w ≤ G.edist v x + G.edist x w := G.edist_triangle
        _ = 1 + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj₁,
              SimpleGraph.edist_eq_one_iff_adj.mpr hadj₂.symm]
        _ = 2 := by norm_num
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr (SimpleGraph.graphPower_adj.mpr ⟨hvw, hed⟩)).le

private lemma prod_hcWeight_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {side : Finset V}
    (lam : ℝ) {Γ : Finset (hcPolymer G side)} (hΓ : IsHcPolyFam G side Γ) :
    ∏ γ ∈ Γ, hcWeight G lam γ =
      lam ^ (unionPoly Γ).card / (1 + lam) ^ (graphNeighbors G (unionPoly Γ)).card := by
  have hcardU : (unionPoly Γ).card = ∑ γ ∈ Γ, γ.val.card :=
    Finset.card_biUnion fun γ₁ h₁ γ₂ h₂ hne ↦
      hcPolymer_disjoint_of_not_incompat (hΓ γ₁ h₁ γ₂ h₂ hne)
  have hN_eq : graphNeighbors G (unionPoly Γ) = Γ.biUnion fun γ ↦ graphNeighbors G γ.val := by
    ext x; simp only [unionPoly, mem_graphNeighbors, Finset.mem_biUnion]
    exact ⟨fun ⟨v, ⟨γ, hγ, hv⟩, ha⟩ ↦ ⟨γ, hγ, v, hv, ha⟩,
      fun ⟨γ, hγ, v, hv, ha⟩ ↦ ⟨v, ⟨γ, hγ, hv⟩, ha⟩⟩
  have hcardN : (graphNeighbors G (unionPoly Γ)).card = ∑ γ ∈ Γ, (graphNeighbors G γ.val).card := by
    rw [hN_eq]
    exact Finset.card_biUnion fun γ₁ h₁ γ₂ h₂ hne ↦
      hcPolymer_neighbors_disjoint_of_not_incompat (hΓ γ₁ h₁ γ₂ h₂ hne)
  simp only [hcWeight_def]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hcardU,
    hcardN]

private lemma unionPoly_injOn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {side : Finset V} :
    Set.InjOn (unionPoly (G := G) (side := side))
      {Γ : Finset (hcPolymer G side) | IsHcPolyFam G side Γ} := by
  have hsub : ∀ {A B : Finset (hcPolymer G side)},
      IsHcPolyFam G side A → IsHcPolyFam G side B → unionPoly A = unionPoly B → A ⊆ B := by
    have hcomp_sub : ∀ {B : Finset (hcPolymer G side)} (_ : IsHcPolyFam G side B)
        {γ₁ γ₂ : hcPolymer G side}, γ₂ ∈ B → γ₁.val ⊆ unionPoly B →
        (∃ v₀ ∈ γ₁.val, v₀ ∈ γ₂.val) → γ₁.val ⊆ γ₂.val := by
      intro B hB γ₁ γ₂ hγ₂ hU ⟨v₀, hv₀, hv₀_2⟩ w hw
      obtain ⟨p⟩ := γ₁.connected.preconnected ⟨v₀, hv₀⟩ ⟨w, hw⟩
      have hwalk : ∀ {a b : (γ₁.val : Set V)},
          ((G.graphPower 2).induce (γ₁.val : Set V)).Walk a b → a.1 ∈ γ₂.val → b.1 ∈ γ₂.val := by
        intro a b q ha2
        induction q with
        | nil => exact ha2
        | @cons x y _ hadj _ ih =>
          refine ih ?_
          rcases Finset.mem_biUnion.mp (hU y.2) with ⟨γ', hγ', hyγ'⟩
          by_cases hsame : γ' = γ₂
          · subst hsame; exact hyγ'
          · exact False.elim (hB γ' hγ' γ₂ hγ₂ hsame ⟨y.1, hyγ', x.1, ha2,
              (SimpleGraph.edist_eq_one_iff_adj.mpr
                (show (G.graphPower 2).Adj y.1 x.1 from hadj.symm)).le⟩)
      exact hwalk p hv₀_2
    intro A B hA hB hAB γ₁ hγ₁
    obtain ⟨v₀, hv₀⟩ := γ₁.nonempty
    have hv₀_B : v₀ ∈ unionPoly B := hAB ▸ Finset.mem_biUnion.mpr ⟨γ₁, hγ₁, hv₀⟩
    rcases Finset.mem_biUnion.mp hv₀_B with ⟨γ₂, hγ₂, hv₀_2⟩
    have h12 := hcomp_sub hB hγ₂ (fun _ h ↦ hAB ▸ Finset.mem_biUnion.mpr ⟨γ₁, hγ₁, h⟩)
      ⟨v₀, hv₀, hv₀_2⟩
    have h21 := hcomp_sub hA hγ₁ (fun _ h ↦ hAB.symm ▸ Finset.mem_biUnion.mpr ⟨γ₂, hγ₂, h⟩)
      ⟨v₀, hv₀_2, hv₀⟩
    have heq_γ : γ₁ = γ₂ := hcPolymer.ext (Finset.Subset.antisymm h12 h21)
    rwa [heq_γ]
  intro Γ₁ h₁ Γ₂ h₂ heq
  exact Finset.Subset.antisymm (hsub h₁ h₂ heq) (hsub h₂ h₁ heq.symm)

private lemma exists_hcPolymerFamily_of_small {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (side : Finset V) {S : Finset V}
    (hS_sub : S ⊆ side) (hS_small : (S.card : ℝ) ≤ (side.card : ℝ) / 2) :
    ∃ Γ : Finset (hcPolymer G side), IsHcPolyFam G side Γ ∧ unionPoly Γ = S := by
  classical
  let H := (G.graphPower 2).induce (S : Set V)
  let compSet : H.ConnectedComponent → Finset V := fun c ↦
    S.filter fun v ↦ ∃ hv : v ∈ S, H.connectedComponentMk ⟨v, hv⟩ = c
  have hcomp_ne : ∀ c : H.ConnectedComponent, (compSet c).Nonempty := fun c ↦ by
    obtain ⟨⟨v, hv⟩, rfl⟩ := SimpleGraph.ConnectedComponent.exists.mp ⟨c, rfl⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv, rfl⟩⟩
  have hcomp_conn : ∀ c, ((G.graphPower 2).induce (compSet c : Set V)).Connected := fun c ↦ by
    obtain ⟨v₀, hv₀⟩ := hcomp_ne c
    refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, nonempty := ⟨⟨v₀, Finset.mem_coe.mpr hv₀⟩⟩ }
    obtain ⟨haS, haEq⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    obtain ⟨hbS, hbEq⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (haEq.trans hbEq.symm)
    have hwalk : ∀ {x y : (S : Set V)} (q : H.Walk x y) (hxc : H.connectedComponentMk x = c),
        Nonempty (((G.graphPower 2).induce (compSet c : Set V)).Walk
          ⟨x.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨x.2, x.2, hxc⟩)⟩
          ⟨y.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨y.2, y.2,
            (SimpleGraph.ConnectedComponent.sound ⟨q⟩).symm.trans hxc⟩)⟩) := by
      intro x y q hxc
      induction q with
      | nil => exact ⟨SimpleGraph.Walk.nil⟩
      | @cons u v _ hadj _ ih =>
        obtain ⟨q'⟩ := ih ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          hadj).symm.trans hxc)
        have hadj' : ((G.graphPower 2).induce (compSet c : Set V)).Adj
            ⟨u.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨u.2, u.2, hxc⟩)⟩
            ⟨v.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨v.2, v.2,
              (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
                hadj).symm.trans hxc⟩)⟩ := hadj
        exact ⟨SimpleGraph.Walk.cons hadj' q'⟩
    exact hwalk p haEq
  let γOf : H.ConnectedComponent → hcPolymer G side := fun c ↦
    ⟨compSet c, hcomp_ne c, (Finset.filter_subset _ S).trans hS_sub,
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ S))).trans hS_small,
      hcomp_conn c⟩
  refine ⟨Finset.univ.image γOf, ?_, ?_⟩
  · intro γ₁ h₁ γ₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨c₂, _, rfl⟩
    have hc_ne : c₁ ≠ c₂ := fun heq ↦ hne (congrArg γOf heq)
    rintro ⟨v, hv₁, w, hw₂, hed⟩
    obtain ⟨hvS, hvEq⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨hwS, hwEq⟩ := (Finset.mem_filter.mp hw₂).2
    by_cases hvw : v = w
    · subst hvw; exact hc_ne (hvEq.symm.trans hwEq)
    · have hadj : H.Adj ⟨v, hvS⟩ ⟨w, hwS⟩ :=
        SimpleGraph.graphPower_adj.mpr ⟨hvw, (SimpleGraph.graphPower_adj.mp
          ((SimpleGraph.edist_le_one_iff_adj_or_eq.mp hed).resolve_right hvw)).2⟩
      exact hc_ne (hvEq.symm.trans
        ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hwEq))
  · ext v
    simp only [unionPoly, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, ⟨_, rfl⟩, hv⟩ ↦ (Finset.mem_filter.mp hv).1, fun hvS ↦
      ⟨γOf (H.connectedComponentMk ⟨v, hvS⟩), ⟨_, rfl⟩, Finset.mem_filter.mpr ⟨hvS, hvS, rfl⟩⟩⟩

private lemma card_neighbors_unionPoly_expands {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {side : Finset V} {α : ℝ}
    (hexp : ∀ S : Finset V, S ⊆ side → (S.card : ℝ) ≤ (side.card : ℝ) / 2 →
      (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ))
    {Γ : Finset (hcPolymer G side)} (hΓ : IsHcPolyFam G side Γ) :
    (1 + α) * ((unionPoly Γ).card : ℝ) ≤ ((graphNeighbors G (unionPoly Γ)).card : ℝ) := by
  have hcardU : (unionPoly Γ).card = ∑ γ ∈ Γ, γ.val.card :=
    Finset.card_biUnion fun γ₁ h₁ γ₂ h₂ hne ↦
      hcPolymer_disjoint_of_not_incompat (hΓ γ₁ h₁ γ₂ h₂ hne)
  have hN_eq : graphNeighbors G (unionPoly Γ) = Γ.biUnion fun γ ↦ graphNeighbors G γ.val := by
    ext x; simp only [unionPoly, mem_graphNeighbors, Finset.mem_biUnion]
    exact ⟨fun ⟨v, ⟨γ, hγ, hv⟩, ha⟩ ↦ ⟨γ, hγ, v, hv, ha⟩,
      fun ⟨γ, hγ, v, hv, ha⟩ ↦ ⟨v, ⟨γ, hγ, hv⟩, ha⟩⟩
  have hcardN : (graphNeighbors G (unionPoly Γ)).card = ∑ γ ∈ Γ, (graphNeighbors G γ.val).card := by
    rw [hN_eq]
    exact Finset.card_biUnion fun γ₁ h₁ γ₂ h₂ hne ↦
      hcPolymer_neighbors_disjoint_of_not_incompat (hΓ γ₁ h₁ γ₂ h₂ hne)
  rw [hcardU, hcardN]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun γ _ ↦ hexp γ.val γ.subset γ.small

private lemma hcSidePartition_mul_eq_sum_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {side other : Finset V}
    (hbip : G.IsBipartiteWith (side : Set V) (other : Set V))
    (hdisj : Disjoint side other) (huniv : side ∪ other = Finset.univ)
    {lam : ℝ} (hlam : 0 < lam)
    (F : Finset {s : Finset V // G.IsIndepSet (s : Set V)})
    (hF : ∀ I, I ∈ F ↔ ∃ Γ : {Γ : Finset (hcPolymer G side) // IsHcPolyFam G side Γ},
      I.1 ∩ side = unionPoly Γ.1) :
    (1 + lam) ^ other.card * hcSidePartition G side lam = ∑ I ∈ F, lam ^ I.1.card := by
  classical
  change (1 + lam) ^ other.card *
      (∑' Γ : {Γ : Finset (hcPolymer G side) //
        ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ hcIncompat G γ γ'},
        ∏ γ ∈ Γ.1, hcWeight G lam γ) = ∑ I ∈ F, lam ^ I.1.card
  rw [tsum_fintype, Finset.mul_sum]
  let T : {Γ : Finset (hcPolymer G side) // ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ hcIncompat G γ γ'} →
      Finset (Finset V) := fun Γ ↦ (other \ graphNeighbors G (unionPoly Γ.1)).powerset
  have hterm : ∀ Γ : {Γ : Finset (hcPolymer G side) //
      ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ hcIncompat G γ γ'},
      (1 + lam) ^ other.card * (∏ γ ∈ Γ.1, hcWeight G lam γ) =
        ∑ I_o ∈ T Γ, lam ^ (unionPoly Γ.1 ∪ I_o).card := by
    intro Γ
    rw [prod_hcWeight_eq lam Γ.2]
    have hsub := graphNeighbors_subset_other hbip (unionPoly_subset Γ.1)
    have hcard : other.card = (other \ graphNeighbors G (unionPoly Γ.1)).card +
        (graphNeighbors G (unionPoly Γ.1)).card := by
      have := Finset.card_sdiff_add_card_inter other (graphNeighbors G (unionPoly Γ.1))
      rw [Finset.inter_eq_right.mpr hsub] at this; exact this.symm
    have hpow_ne : (1 + lam) ^ (graphNeighbors G (unionPoly Γ.1)).card ≠ 0 := by positivity
    rw [show (1 + lam) ^ other.card *
        (lam ^ (unionPoly Γ.1).card / (1 + lam) ^ (graphNeighbors G (unionPoly Γ.1)).card) =
        (1 + lam) ^ (other \ graphNeighbors G (unionPoly Γ.1)).card *
          lam ^ (unionPoly Γ.1).card from by
        rw [hcard, pow_add]; field_simp [hpow_ne]]
    rw [← sum_powerset_pow_card, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I_o hIo ↦ ?_
    have hdisj_u : Disjoint (unionPoly Γ.1) I_o :=
      Finset.disjoint_of_subset_left (unionPoly_subset Γ.1)
        (Finset.disjoint_of_subset_right ((Finset.mem_powerset.mp hIo).trans Finset.sdiff_subset)
          hdisj)
    rw [Finset.card_union_of_disjoint hdisj_u, pow_add, mul_comm]
  rw [show (∑ Γ : {Γ : Finset (hcPolymer G side) //
      ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ hcIncompat G γ γ'},
      (1 + lam) ^ other.card * ∏ γ ∈ Γ.1, hcWeight G lam γ) =
      ∑ Γ : _, ∑ I_o ∈ T Γ, lam ^ (unionPoly Γ.1 ∪ I_o).card from
      Finset.sum_congr rfl fun Γ _ ↦ hterm Γ]
  rw [Finset.sum_sigma' (s := Finset.univ) (t := T)
    (f := fun Γ I_o ↦ lam ^ (unionPoly Γ.1 ∪ I_o).card)]
  have hinter_eq : ∀ {Γ : {Γ : Finset (hcPolymer G side) //
      ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ hcIncompat G γ γ'}} {Io : Finset V},
      Io ⊆ other \ graphNeighbors G (unionPoly Γ.1) →
      (unionPoly Γ.1 ∪ Io) ∩ side = unionPoly Γ.1 ∧
      (unionPoly Γ.1 ∪ Io) ∩ other = Io := by
    intro Γ Io hIo
    refine ⟨?_, ?_⟩ <;> ext v <;> simp only [Finset.mem_inter, Finset.mem_union]
    · exact ⟨fun ⟨hv, hvs⟩ ↦ hv.elim id (fun hvi ↦
        (Finset.disjoint_left.mp hdisj hvs (Finset.mem_sdiff.mp (hIo hvi)).1).elim),
        fun hv ↦ ⟨Or.inl hv, unionPoly_subset Γ.1 hv⟩⟩
    · exact ⟨fun ⟨hv, hvo⟩ ↦ hv.elim (fun hvs ↦
        (Finset.disjoint_left.mp hdisj (unionPoly_subset Γ.1 hvs) hvo).elim) id,
        fun hv ↦ ⟨Or.inr hv, (Finset.mem_sdiff.mp (hIo hv)).1⟩⟩
  refine Finset.sum_bij
    (fun p hp ↦ ⟨unionPoly p.1.1 ∪ p.2,
      isIndepSet_union_of_subset_diff_neighbors hbip (unionPoly_subset p.1.1)
        (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2)⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨Γ, Io⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, T, Finset.mem_powerset] at hp
    exact (hF _).mpr ⟨Γ, (hinter_eq hp).1⟩
  · rintro ⟨Γ₁, I₁⟩ hp₁ ⟨Γ₂, I₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, T, Finset.mem_powerset] at hp₁ hp₂
    have hval : unionPoly Γ₁.1 ∪ I₁ = unionPoly Γ₂.1 ∪ I₂ := congrArg Subtype.val heq
    have hs := congrArg (· ∩ side) hval
    rw [(hinter_eq hp₁).1, (hinter_eq hp₂).1] at hs
    have hΓ_eq : Γ₁ = Γ₂ := Subtype.ext (unionPoly_injOn Γ₁.2 Γ₂.2 hs)
    subst hΓ_eq
    have ho := congrArg (· ∩ other) hval
    rw [(hinter_eq hp₁).2, (hinter_eq hp₂).2] at ho
    subst ho; rfl
  · rintro ⟨I, hI⟩ hIF
    rcases (hF _).mp hIF with ⟨Γ, hΓ⟩
    refine ⟨⟨Γ, I ∩ other⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr ?_⟩
      change I ∩ other ⊆ other \ graphNeighbors G (unionPoly Γ.1)
      rw [← hΓ]
      exact neighbors_subset_sdiff_of_indep (A := side) (B := other) hI
    · ext v
      change v ∈ unionPoly Γ.1 ∪ (I ∩ other) ↔ v ∈ I
      rw [← hΓ]
      simp only [Finset.mem_union, Finset.mem_inter]
      refine ⟨fun h ↦ h.elim (fun x ↦ x.1) (fun x ↦ x.1), fun hv ↦ ?_⟩
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ v) with hvs | hvo
      · exact Or.inl ⟨hv, hvs⟩
      · exact Or.inr ⟨hv, hvo⟩

private lemma one_add_pow_le_hcPartitionFunction {V : Type*} [Fintype V]
    (G : SimpleGraph V) {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 + lam) ^ A.card ≤ hcPartitionFunction G lam := by
  classical
  rw [hcPartitionFunction_eq_sum G hlam, ← sum_powerset_pow_card A lam]
  let f : Finset V → {s : Finset V // G.IsIndepSet (s : Set V)} := fun S ↦
    if h : S ⊆ A then ⟨S, isIndepSet_of_subset_part hbip h⟩
    else ⟨∅, by simp [SimpleGraph.IsIndepSet]⟩
  have hsum_img : ∑ s ∈ A.powerset, lam ^ s.card = ∑ I ∈ A.powerset.image f, lam ^ I.1.card := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      simp [f, Finset.mem_powerset.mp hS]
    · intro S₁ h₁ S₂ h₂ heq
      have heq' : (f S₁).1 = (f S₂).1 := congrArg Subtype.val heq
      simpa [f, Finset.mem_powerset.mp h₁, Finset.mem_powerset.mp h₂] using heq'
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity

/-- **Theorem `lemma:hc_alpha`** (`appendix.tex:756-766`, repaired with `G.edgeSet.Nonempty`):
for every bipartite `α`-expander `G` with `G.edgeSet.Nonempty` and `λ ≥ exp (11 / α)`,
`(1 - exp(-n)) Z(G, λ) ≤ (1 + λ)^|V_R| Z^(L) + (1 + λ)^|V_L| Z^(R) ≤ (1 + exp(-n)) Z(G, λ)`. -/
theorem hc_alpha {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V_L V_R : Finset V) {α lam : ℝ}
    (hexp : IsBipartiteAlphaExpander G V_L V_R α) (hedge : G.edgeSet.Nonempty)
    (hlam : Real.exp (11 / α) ≤ lam) :
    let n : ℕ := Fintype.card V
    (1 - Real.exp (-(n : ℝ))) * hcPartitionFunction G lam ≤
        (1 + lam) ^ V_R.card * hcSidePartition G V_L lam +
          (1 + lam) ^ V_L.card * hcSidePartition G V_R lam ∧
      (1 + lam) ^ V_R.card * hcSidePartition G V_L lam +
          (1 + lam) ^ V_L.card * hcSidePartition G V_R lam ≤
        (1 + Real.exp (-(n : ℝ))) * hcPartitionFunction G lam := by
  classical
  intro n
  have hexp' := hexp
  rw [isBipartiteAlphaExpander_def] at hexp'
  rcases hexp' with ⟨hα0, hα1, hbip, hdisj, huniv, hexpL, hexpR⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (Real.exp_pos _) hlam
  let FL := Finset.univ.filter fun I : {s : Finset V // G.IsIndepSet (s : Set V)} ↦
    ∃ Γ : {Γ : Finset (hcPolymer G V_L) // IsHcPolyFam G V_L Γ}, I.1 ∩ V_L = unionPoly Γ.1
  let FR := Finset.univ.filter fun I : {s : Finset V // G.IsIndepSet (s : Set V)} ↦
    ∃ Γ : {Γ : Finset (hcPolymer G V_R) // IsHcPolyFam G V_R Γ}, I.1 ∩ V_R = unionPoly Γ.1
  have hL_eq := hcSidePartition_mul_eq_sum_filter G hbip hdisj huniv hlam_pos FL (by simp [FL])
  have hR_eq := hcSidePartition_mul_eq_sum_filter G hbip.symm hdisj.symm
    (by rw [Finset.union_comm, huniv]) hlam_pos FR (by simp [FR])
  have hunion_univ : FL ∪ FR = Finset.univ := by
    ext I
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, FL, FR, Finset.mem_filter, true_and]
    rcases indep_side_not_both_large hexp hedge I.2 with hL_sm | hR_sm
    · obtain ⟨Γ, hΓ, hU⟩ := exists_hcPolymerFamily_of_small G V_L Finset.inter_subset_right hL_sm
      exact Or.inl ⟨⟨Γ, hΓ⟩, hU.symm⟩
    · obtain ⟨Γ, hΓ, hU⟩ := exists_hcPolymerFamily_of_small G V_R Finset.inter_subset_right hR_sm
      exact Or.inr ⟨⟨Γ, hΓ⟩, hU.symm⟩
  have hinc_exc :
      (1 + lam) ^ V_R.card * hcSidePartition G V_L lam +
          (1 + lam) ^ V_L.card * hcSidePartition G V_R lam =
        hcPartitionFunction G lam + ∑ I ∈ FL ∩ FR, lam ^ I.1.card := by
    have hui := Finset.sum_union_inter (s₁ := FL) (s₂ := FR)
      (f := fun I : {s : Finset V // G.IsIndepSet (s : Set V)} ↦ lam ^ I.1.card)
    rw [hL_eq, hR_eq, ← hui, hunion_univ, hcPartitionFunction_eq_sum G hlam_pos.le]
  have hZ_pos : 0 < hcPartitionFunction G lam :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 + lam) ^ V_L.card)
      (one_add_pow_le_hcPartitionFunction G hbip hlam_pos.le)
  have hlower :
      (1 - Real.exp (-(n : ℝ))) * hcPartitionFunction G lam ≤
        (1 + lam) ^ V_R.card * hcSidePartition G V_L lam +
          (1 + lam) ^ V_L.card * hcSidePartition G V_R lam := by
    rw [hinc_exc]
    have hinter_nn : 0 ≤ ∑ I ∈ FL ∩ FR, lam ^ I.1.card :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hlam_pos.le _
    have hexp_nn : 0 ≤ Real.exp (-(n : ℝ)) * hcPartitionFunction G lam := by positivity
    linarith
  have hn_eq : n = V_L.card + V_R.card := by
    dsimp only [n]; rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hdisj]
  let M : ℕ := max V_L.card V_R.card
  have hn_le_2M : n ≤ 2 * M := by omega
  have hZ_M : (1 + lam) ^ M ≤ hcPartitionFunction G lam := by
    rcases le_total V_L.card V_R.card with h | h
    · rw [show M = V_R.card from max_eq_right h]
      exact one_add_pow_le_hcPartitionFunction G hbip.symm hlam_pos.le
    · rw [show M = V_L.card from max_eq_left h]
      exact one_add_pow_le_hcPartitionFunction G hbip hlam_pos.le
  have hcard_inter_bound : ∀ I ∈ FL ∩ FR, (2 + α) * (I.1.card : ℝ) ≤ (n : ℝ) := by
    intro I hI
    simp only [Finset.mem_inter, FL, FR, Finset.mem_filter, Finset.mem_univ, true_and] at hI
    rcases hI with ⟨⟨ΓL, hΓL⟩, ⟨ΓR, hΓR⟩⟩
    have hNL : (1 + α) * ((I.1 ∩ V_L).card : ℝ) ≤ ((graphNeighbors G (I.1 ∩ V_L)).card : ℝ) :=
      hΓL ▸ card_neighbors_unionPoly_expands hexpL ΓL.2
    have hNR : (1 + α) * ((I.1 ∩ V_R).card : ℝ) ≤ ((graphNeighbors G (I.1 ∩ V_R)).card : ℝ) :=
      hΓR ▸ card_neighbors_unionPoly_expands hexpR ΓR.2
    have hsubL : graphNeighbors G (I.1 ∩ V_L) ⊆ V_R \ (I.1 ∩ V_R) := fun w hw ↦
      Finset.mem_sdiff.mpr ⟨graphNeighbors_subset_other hbip Finset.inter_subset_right hw, fun hR ↦
        by rcases mem_graphNeighbors.mp hw with ⟨v, hv, hadj⟩
           exact I.2 (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hR).1 hadj.ne hadj⟩
    have hsubR : graphNeighbors G (I.1 ∩ V_R) ⊆ V_L \ (I.1 ∩ V_L) := fun w hw ↦
      Finset.mem_sdiff.mpr ⟨graphNeighbors_subset_other hbip.symm Finset.inter_subset_right hw,
        fun hL ↦ by
          rcases mem_graphNeighbors.mp hw with ⟨v, hv, hadj⟩
          exact I.2 (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hL).1 hadj.ne hadj⟩
    have hleL : (graphNeighbors G (I.1 ∩ V_L)).card ≤ V_R.card - (I.1 ∩ V_R).card := by
      have h := Finset.card_le_card hsubL
      rwa [Finset.card_sdiff_of_subset Finset.inter_subset_right] at h
    have hleR : (graphNeighbors G (I.1 ∩ V_R)).card ≤ V_L.card - (I.1 ∩ V_L).card := by
      have h := Finset.card_le_card hsubR
      rwa [Finset.card_sdiff_of_subset Finset.inter_subset_right] at h
    have hI_split : I.1.card = (I.1 ∩ V_L).card + (I.1 ∩ V_R).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)),
        ← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
    have hleL_r : (1 + α) * ((I.1 ∩ V_L).card : ℝ) ≤ (V_R.card : ℝ) - ((I.1 ∩ V_R).card : ℝ) := by
      have h1 : ((graphNeighbors G (I.1 ∩ V_L)).card : ℝ) ≤
          ((V_R.card - (I.1 ∩ V_R).card : ℕ) : ℝ) := Nat.cast_le.mpr hleL
      rw [Nat.cast_sub (Finset.card_le_card Finset.inter_subset_right)] at h1; linarith
    have hleR_r : (1 + α) * ((I.1 ∩ V_R).card : ℝ) ≤ (V_L.card : ℝ) - ((I.1 ∩ V_L).card : ℝ) := by
      have h1 : ((graphNeighbors G (I.1 ∩ V_R)).card : ℝ) ≤
          ((V_L.card - (I.1 ∩ V_L).card : ℕ) : ℝ) := Nat.cast_le.mpr hleR
      rw [Nat.cast_sub (Finset.card_le_card Finset.inter_subset_right)] at h1; linarith
    have hI_cast : (I.1.card : ℝ) = ((I.1 ∩ V_L).card : ℝ) + ((I.1 ∩ V_R).card : ℝ) := by
      exact_mod_cast hI_split
    have hn_cast : (n : ℝ) = (V_L.card : ℝ) + (V_R.card : ℝ) := by exact_mod_cast hn_eq
    linarith [show (2 + α) * (I.1.card : ℝ) = (1 + α) * ((I.1 ∩ V_L).card : ℝ) +
      (1 + α) * ((I.1 ∩ V_R).card : ℝ) + ((I.1 ∩ V_L).card : ℝ) + ((I.1 ∩ V_R).card : ℝ) by
        rw [hI_cast]; ring]
  have h2n_exp : (2 : ℝ) ^ n * Real.exp (n : ℝ) ≤ Real.exp ((11 / 6 : ℝ) * (n : ℝ)) := by
    have h2_le_exp56 : (2 : ℝ) ≤ Real.exp ((5 : ℝ) / 6) := by
      have h271 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow6 : (2 : ℝ) ^ 6 ≤ (Real.exp ((5 : ℝ) / 6)) ^ 6 := by
        calc (2 : ℝ) ^ 6 ≤ (2.71 : ℝ) ^ 5 := by norm_num
          _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h271.le 5
          _ = Real.exp ((5 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 5).symm
          _ = Real.exp ((6 : ℕ) * ((5 : ℝ) / 6)) := by congr 1; norm_num
          _ = (Real.exp ((5 : ℝ) / 6)) ^ 6 := Real.exp_nat_mul _ 6
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num : 6 ≠ 0)).mp
        hpow6
    have h2n : (2 : ℝ) ^ n ≤ Real.exp ((5 : ℝ) / 6 * (n : ℝ)) := by
      calc (2 : ℝ) ^ n ≤ (Real.exp ((5 : ℝ) / 6)) ^ n :=
            pow_le_pow_left₀ (by norm_num) h2_le_exp56 n
        _ = Real.exp ((5 : ℝ) / 6 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    calc (2 : ℝ) ^ n * Real.exp (n : ℝ)
        ≤ Real.exp ((5 : ℝ) / 6 * (n : ℝ)) * Real.exp (n : ℝ) :=
          mul_le_mul_of_nonneg_right h2n (Real.exp_pos _).le
      _ = Real.exp ((11 / 6 : ℝ) * (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hterm_le : ∀ I ∈ FL ∩ FR,
      (2 : ℝ) ^ n * lam ^ I.1.card ≤ Real.exp (-(n : ℝ)) * hcPartitionFunction G lam := by
    intro I hI
    have hk_bnd := hcard_inter_bound I hI
    have hM_real : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn_le_2M
    have hk_le_M : I.1.card ≤ M := by
      have h2I : (2 : ℝ) * (I.1.card : ℝ) ≤ (2 + α) * (I.1.card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      exact_mod_cast (by linarith : (I.1.card : ℝ) ≤ (M : ℝ))
    have hM_sub : (n : ℝ) * α ≤ 2 * (2 + α) * ((M - I.1.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk_le_M]; nlinarith
    have hexp_arg : (11 / 6 : ℝ) * (n : ℝ) ≤ ((M - I.1.card : ℕ) : ℝ) * (11 / α) := by
      have h11 : (11 : ℝ) * (n : ℝ) ≤ 2 * (2 + α) * (((M - I.1.card : ℕ) : ℝ) * (11 / α)) := by
        rw [show 2 * (2 + α) * (((M - I.1.card : ℕ) : ℝ) * (11 / α)) =
            (11 / α) * (2 * (2 + α) * ((M - I.1.card : ℕ) : ℝ)) by ring]
        have hmul := mul_le_mul_of_nonneg_left hM_sub (by positivity : 0 ≤ 11 / α)
        have heq2 : (11 / α) * ((n : ℝ) * α) = 11 * (n : ℝ) := by field_simp [hα0.ne']
        linarith
      have h6 : 2 * (2 + α) ≤ 6 := by linarith
      have hdiff_nn : 0 ≤ ((M - I.1.card : ℕ) : ℝ) * (11 / α) := by positivity
      nlinarith
    have hlam_pow : Real.exp ((11 / 6 : ℝ) * (n : ℝ)) ≤ lam ^ (M - I.1.card) := by
      calc Real.exp ((11 / 6 : ℝ) * (n : ℝ))
          ≤ Real.exp (((M - I.1.card : ℕ) : ℝ) * (11 / α)) := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.exp (11 / α)) ^ (M - I.1.card) := by rw [← Real.exp_nat_mul]
        _ ≤ lam ^ (M - I.1.card) := pow_le_pow_left₀ (Real.exp_pos _).le hlam _
    have hpow_M :
        lam ^ I.1.card * Real.exp ((11 / 6 : ℝ) * (n : ℝ)) ≤ hcPartitionFunction G lam := by
      calc lam ^ I.1.card * Real.exp ((11 / 6 : ℝ) * (n : ℝ))
          ≤ lam ^ I.1.card * lam ^ (M - I.1.card) :=
            mul_le_mul_of_nonneg_left hlam_pow (pow_nonneg hlam_pos.le _)
        _ = lam ^ M := by rw [← pow_add, Nat.add_sub_of_le hk_le_M]
        _ ≤ (1 + lam) ^ M := pow_le_pow_left₀ hlam_pos.le (by linarith) M
        _ ≤ hcPartitionFunction G lam := hZ_M
    calc (2 : ℝ) ^ n * lam ^ I.1.card
        = Real.exp (-(n : ℝ)) * (lam ^ I.1.card * ((2 : ℝ) ^ n * Real.exp (n : ℝ))) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos (n : ℝ)).ne']
      _ ≤ Real.exp (-(n : ℝ)) * (lam ^ I.1.card * Real.exp ((11 / 6 : ℝ) * (n : ℝ))) := by gcongr
      _ ≤ Real.exp (-(n : ℝ)) * hcPartitionFunction G lam := by gcongr
  have hcard_inter : ((FL ∩ FR).card : ℝ) ≤ (2 : ℝ) ^ n := by
    have h1 : (FL ∩ FR).card ≤ Fintype.card {s : Finset V // G.IsIndepSet (s : Set V)} :=
      Finset.card_le_univ _
    have h2 : Fintype.card {s : Finset V // G.IsIndepSet (s : Set V)} ≤ Fintype.card (Finset V) :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    exact_mod_cast h1.trans (h2.trans_eq Fintype.card_finset)
  have hupper :
      (1 + lam) ^ V_R.card * hcSidePartition G V_L lam +
          (1 + lam) ^ V_L.card * hcSidePartition G V_R lam ≤
        (1 + Real.exp (-(n : ℝ))) * hcPartitionFunction G lam := by
    rw [hinc_exc]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsum_le : ∑ I ∈ FL ∩ FR, lam ^ I.1.card ≤
        Real.exp (-(n : ℝ)) * hcPartitionFunction G lam := by
      calc ∑ I ∈ FL ∩ FR, lam ^ I.1.card
          ≤ ∑ _I ∈ FL ∩ FR, (Real.exp (-(n : ℝ)) * hcPartitionFunction G lam / (2 : ℝ) ^ n) :=
            Finset.sum_le_sum fun I hI ↦
              (le_div_iff₀ h2pos).mpr (by rw [mul_comm]; exact hterm_le I hI)
        _ = ((FL ∩ FR).card : ℝ) / (2 : ℝ) ^ n *
              (Real.exp (-(n : ℝ)) * hcPartitionFunction G lam) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (Real.exp (-(n : ℝ)) * hcPartitionFunction G lam) :=
            mul_le_mul_of_nonneg_right ((div_le_one h2pos).mpr hcard_inter) (by positivity)
        _ = Real.exp (-(n : ℝ)) * hcPartitionFunction G lam := one_mul _
    linarith
  exact ⟨hlower, hupper⟩

end BipartiteExpanderAlpha

/-! ### 2. Rooted Connected Subgraph Counting and `G^2` Degree Bound (`lemma:count_vertex`) -/

section CountVertex

/-- Maximum degree of `G^2` (`G.graphPower 2`) is at most `Δ^2` when `G` has max degree `Δ`. -/
theorem degree_graphPower_two_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) :
    ∀ v, (G.graphPower 2).degree v ≤ Δ ^ 2 := by
  classical
  intro v
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · have hbot : G = ⊥ := by
      ext a b
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hzero : G.degree a = 0 := Nat.le_zero.mp (hdeg a)
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hzero
      exact Finset.notMem_empty b (hzero ▸ (G.mem_neighborFinset a b).mpr hadj)
    have hpow : G.graphPower 2 = ⊥ := by
      ext a b
      simp only [SimpleGraph.graphPower_adj, hbot, SimpleGraph.bot_adj, iff_false]
      rintro ⟨hne, hed⟩
      have htop : (⊥ : SimpleGraph V).edist a b = ⊤ := SimpleGraph.edist_eq_top_of_not_reachable
        (fun hr ↦ by obtain ⟨p⟩ := hr; cases p with
          | nil => exact hne rfl
          | cons hadj _ => exact absurd hadj (by simp))
      rw [htop] at hed; exact absurd hed (by simp)
    have hzero : (G.graphPower 2).neighborFinset v = ∅ := by
      ext w; simp [hpow]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hzero, Finset.card_empty]
    norm_num
  · let B : Finset V := (G.neighborFinset v).biUnion fun x ↦ insert x ((G.neighborFinset x).erase v)
    have hsub : (G.graphPower 2).neighborFinset v ⊆ B := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.graphPower_adj] at hw
      rcases hw with ⟨hvw, hed⟩
      obtain ⟨p, hplen⟩ := SimpleGraph.exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hed)
      have hp2 : p.length ≤ 2 := by exact_mod_cast hplen ▸ hed
      match p with
      | .nil => exact absurd rfl hvw
      | .cons hadj1 .nil =>
        exact Finset.mem_biUnion.mpr
          ⟨_, (G.mem_neighborFinset v _).mpr hadj1, Finset.mem_insert_self _ _⟩
      | .cons hadj1 (.cons hadj2 .nil) =>
        exact Finset.mem_biUnion.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj1,
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨hvw.symm, (G.mem_neighborFinset _ _).mpr hadj2⟩)⟩
      | .cons _ (.cons _ (.cons _ _)) =>
        simp only [SimpleGraph.Walk.length_cons] at hp2; omega
    have hcardB : B.card ≤ Δ ^ 2 := by
      calc B.card
          ≤ ∑ x ∈ G.neighborFinset v, (insert x ((G.neighborFinset x).erase v)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ G.neighborFinset v, Δ := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hvx : v ∈ G.neighborFinset x :=
              (G.mem_neighborFinset x v).mpr ((G.mem_neighborFinset v x).mp hx).symm
            have h1 := Finset.card_insert_le x ((G.neighborFinset x).erase v)
            have h2 : ((G.neighborFinset x).erase v).card = G.degree x - 1 := by
              rw [Finset.card_erase_of_mem hvx, G.card_neighborFinset_eq_degree]
            have h3 := hdeg x
            omega
        _ = G.degree v * Δ := by rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]
        _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ (hdeg v)
        _ = Δ ^ 2 := by ring
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans hcardB

/-- **Lemma `lemma:count_vertex`** (`appendix.tex:771-774`, exact-size BCKL13 Lemma 2.1):
for any finite graph `G` with maximum degree at most `Δ`, `u : V`, and `1 ≤ k`, the number of
connected induced `k`-vertex subsets containing `u` is at most
`exp k * Δ ^ (k - 1) / (k ^ (3 / 2) * √(2π))`. -/
theorem count_vertex {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (u : V) {Δ k : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) (hk : 1 ≤ k) :
    ({W : Set V | u ∈ W ∧ W.ncard = k ∧ (G.induce W).Connected}.ncard : ℝ) ≤
      (Real.exp 1) ^ k * (Δ : ℝ) ^ (k - 1) / ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) :=
  SimpleGraph.ncard_setOf_connected_induce_le_exp_mul_pow_div_rpow_of_degree_le u hdeg hk

/-- `Finset.filter` variant of `count_vertex` for summation over finite polymer cliques. -/
theorem count_vertex_finset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) {Δ k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) (hk : 1 ≤ k) :
    (#(Finset.univ.filter fun W : Finset V ↦
        u ∈ W ∧ #W = k ∧ (G.induce (W : Set V)).Connected) : ℝ) ≤
      (Real.exp 1) ^ k * (Δ : ℝ) ^ (k - 1) / ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) :=
  SimpleGraph.card_filter_connected_induce_le_exp_mul_pow_div_rpow u hdeg hk

end CountVertex

/-! ### 3. Rooted Connected Subgraph Enumeration (`lemma:enum_vertex`) -/

section EnumVertex

private def decodeStep {V : Type*} (L : V → List V) (d : ℕ) (x : V)
    (S : Finset (Fin d)) : List V :=
  ((List.finRange (L x).length).filter fun k ↦
    if hk : k.1 < d then (⟨k.1, hk⟩ : Fin d) ∈ S else False).map (L x).get

private def encodeStep {V : Type*} [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (W : Finset V) (Q : List V) (x : V) : Finset (Fin d) :=
  (((List.finRange (L x).length).filter fun k ↦ (L x).get k ∈ W ∧ (L x).get k ∉ Q).map
    fun k ↦ (⟨k.1, k.2.trans_le (hL_len x)⟩ : Fin d)).toFinset

private lemma mem_encodeStep_cast {V : Type*} [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (W : Finset V) (Q : List V) (x : V)
    (k : Fin (L x).length) :
    (⟨k.1, k.2.trans_le (hL_len x)⟩ : Fin d) ∈ encodeStep L d hL_len W Q x ↔
      (L x).get k ∈ W ∧ (L x).get k ∉ Q := by
  simp only [encodeStep, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and]
  exact ⟨fun ⟨k', hk', heq⟩ ↦ (Fin.ext (Fin.mk.inj heq)) ▸ by simpa using hk',
    fun hk ↦ ⟨k, by simpa using hk, rfl⟩⟩

private lemma decodeStep_encodeStep {V : Type*} [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (W : Finset V) (Q : List V) (x : V) :
    decodeStep L d x (encodeStep L d hL_len W Q x) =
      ((List.finRange (L x).length).filter fun k ↦ (L x).get k ∈ W ∧ (L x).get k ∉ Q).map
        (L x).get := by
  simp only [decodeStep]; congr 1
  refine List.filter_congr fun k _ ↦ ?_
  simp [k.2.trans_le (hL_len x), mem_encodeStep_cast]

private lemma card_encodeStep {V : Type*} [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (W : Finset V) (Q : List V) (x : V) :
    #(encodeStep L d hL_len W Q x) =
      (decodeStep L d x (encodeStep L d hL_len W Q x)).length := by
  rw [decodeStep_encodeStep]
  set K := (List.finRange (L x).length).filter fun k ↦ (L x).get k ∈ W ∧ (L x).get k ∉ Q
  have hinj :
      Function.Injective (fun k : Fin (L x).length ↦ (⟨k.1, k.2.trans_le (hL_len x)⟩ : Fin d)) :=
    fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  change #(K.map _).toFinset = (K.map (L x).get).length
  rw [List.toFinset_card_of_nodup (((List.nodup_finRange _).filter _).map hinj),
    List.length_map, List.length_map]

private lemma mem_decodeStep_encodeStep {V : Type*} [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (W : Finset V) (Q : List V) (x y : V) :
    y ∈ decodeStep L d x (encodeStep L d hL_len W Q x) ↔ y ∈ L x ∧ y ∈ W ∧ y ∉ Q := by
  rw [decodeStep_encodeStep]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨k, h, hk⟩ ↦ ⟨hk ▸ List.get_mem (L x) k, hk ▸ h⟩,
    fun ⟨hyL, hyW, hyQ⟩ ↦ by obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hyL; exact ⟨k, ⟨hyW, hyQ⟩, rfl⟩⟩

private def bfsDecodeStep {V : Type*} (L : V → List V) (d : ℕ) (u : V)
    (S : ℕ → Finset (Fin d)) : ℕ → List V
  | 0 => [u]
  | i + 1 =>
    let Q := bfsDecodeStep L d u S i
    match Q[i]? with | some x => Q ++ decodeStep L d x (S i) | none => Q

private lemma bfsDecodeStep_congr {V : Type*} (L : V → List V) (d : ℕ) (u : V)
    {S₁ S₂ : ℕ → Finset (Fin d)} :
    ∀ {n : ℕ}, (∀ j < n, S₁ j = S₂ j) → bfsDecodeStep L d u S₁ n = bfsDecodeStep L d u S₂ n
  | 0, _ => rfl
  | i + 1, h => by
    have ih := bfsDecodeStep_congr L d u (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
    simp only [bfsDecodeStep, ih, h i (Nat.lt_succ_self i)]

private def bfsQueueStep {V : Type*} [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) : ℕ → List V
  | 0 => [u]
  | i + 1 =>
    let Q := bfsQueueStep L d hL_len u W i
    match Q[i]? with | some x => Q ++ decodeStep L d x (encodeStep L d hL_len W Q x) | none => Q

private def bfsStepCode {V : Type*} [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) (i : ℕ) : Finset (Fin d) :=
  match (bfsQueueStep L d hL_len u W i)[i]? with
  | some x => encodeStep L d hL_len W (bfsQueueStep L d hL_len u W i) x
  | none => ∅

private lemma bfsDecodeStep_bfsStepCode {V : Type*} [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) :
    ∀ n : ℕ, bfsDecodeStep L d u (bfsStepCode L d hL_len u W) n = bfsQueueStep L d hL_len u W n
  | 0 => rfl
  | i + 1 => by
    have ih := bfsDecodeStep_bfsStepCode L d hL_len u W i
    simp only [bfsDecodeStep, bfsQueueStep, bfsStepCode, ih]
    cases (bfsQueueStep L d hL_len u W i)[i]? <;> rfl

private lemma bfsQueueStep_mem_root {V : Type*} [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) :
    ∀ n : ℕ, u ∈ bfsQueueStep L d hL_len u W n
  | 0 => List.mem_singleton_self u
  | i + 1 => by
    have ih := bfsQueueStep_mem_root L d hL_len u W i
    simp only [bfsQueueStep]
    cases (bfsQueueStep L d hL_len u W i)[i]? with
    | none => exact ih
    | some _ => exact List.mem_append_left _ ih

private lemma bfsQueueStep_nodup {V : Type*} [DecidableEq V] (L : V → List V)
    (hL_nodup : ∀ x, (L x).Nodup) (d : ℕ) (hL_len : ∀ x, (L x).length ≤ d)
    (u : V) (W : Finset V) : ∀ n : ℕ, (bfsQueueStep L d hL_len u W n).Nodup
  | 0 => List.nodup_singleton u
  | i + 1 => by
    have ih := bfsQueueStep_nodup L hL_nodup d hL_len u W i
    simp only [bfsQueueStep]
    cases (bfsQueueStep L d hL_len u W i)[i]? with
    | none => exact ih
    | some x =>
      have hnd : (decodeStep L d x
          (encodeStep L d hL_len W (bfsQueueStep L d hL_len u W i) x)).Nodup := by
        rw [decodeStep_encodeStep]
        exact ((List.nodup_finRange _).filter _).map (List.nodup_iff_injective_get.mp (hL_nodup x))
      refine List.nodup_append.mpr ⟨ih, hnd, fun a ha b hb hab ↦ ?_⟩
      subst hab; exact ((mem_decodeStep_encodeStep L d hL_len W _ x a).mp hb).2.2 ha

private lemma bfsQueueStep_subset {V : Type*} [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) {u : V} {W : Finset V} (hu : u ∈ W) :
    ∀ n : ℕ, ∀ y ∈ bfsQueueStep L d hL_len u W n, y ∈ W
  | 0, _, hy => List.mem_singleton.mp hy ▸ hu
  | i + 1, y, hy => by
    have ih := bfsQueueStep_subset L d hL_len hu i
    simp only [bfsQueueStep] at hy; revert hy
    cases (bfsQueueStep L d hL_len u W i)[i]? with
    | none => exact ih y
    | some x =>
      intro hy
      exact (List.mem_append.mp hy).elim (ih y) fun hyC ↦
        ((mem_decodeStep_encodeStep L d hL_len W _ x y).mp hyC).2.1

private lemma bfsQueueStep_length_eq {V : Type*} [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) :
    ∀ n : ℕ, (bfsQueueStep L d hL_len u W n).length =
      1 + ∑ j ∈ Finset.range n, #(bfsStepCode L d hL_len u W j)
  | 0 => by simp [bfsQueueStep]
  | i + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, ← bfsQueueStep_length_eq L d hL_len u W i]
    simp only [bfsQueueStep, bfsStepCode]
    cases (bfsQueueStep L d hL_len u W i)[i]? with
    | none => simp
    | some x => rw [List.length_append, card_encodeStep]

private lemma bfsQueueStep_neighbor_closed {V : Type*} [DecidableEq V] (L : V → List V) (d : ℕ)
    (hL_len : ∀ x, (L x).length ≤ d) (u : V) (W : Finset V) :
    ∀ n : ℕ, ∀ k < n, ∀ x, (bfsQueueStep L d hL_len u W n)[k]? = some x →
      ∀ y ∈ L x, y ∈ W → y ∈ bfsQueueStep L d hL_len u W n
  | 0, _, hk, _, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | i + 1, k, hk, x, hx, y, hyL, hyW => by
    have ih := bfsQueueStep_neighbor_closed L d hL_len u W i
    simp only [bfsQueueStep] at hx ⊢; revert hx
    cases hQi : (bfsQueueStep L d hL_len u W i)[i]? with
    | none =>
      intro hx
      exact ih k (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hx).1
        (List.getElem?_eq_none_iff.mp hQi)) x hx y hyL hyW
    | some x₀ =>
      intro hx
      obtain ⟨hi_len, _⟩ := List.getElem?_eq_some_iff.mp hQi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · rw [List.getElem?_append_left (Nat.lt_trans hlt hi_len)] at hx
        exact List.mem_append_left _ (ih k hlt x hx y hyL hyW)
      · rw [List.getElem?_append_left hi_len] at hx
        have hxx₀ : x₀ = x := Option.some.inj (hQi.symm.trans hx)
        subst hxx₀
        by_cases hyQ : y ∈ bfsQueueStep L d hL_len u W k
        · exact List.mem_append_left _ hyQ
        · exact List.mem_append_right _
            ((mem_decodeStep_encodeStep L d hL_len W _ x₀ y).mpr ⟨hyL, hyW, hyQ⟩)

private lemma bfsQueueStep_toFinset_eq_of_connected {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : V → List V) (hL_nodup : ∀ x, (L x).Nodup)
    (hL_mem : ∀ x y, y ∈ L x ↔ G.Adj x y) (d : ℕ) (hL_len : ∀ x, (L x).length ≤ d)
    {u : V} {W : Finset V} {w : ℕ} (hu : u ∈ W) (hw_card : #W = w)
    (hconn : (G.induce (W : Set V)).Connected) :
    (bfsQueueStep L d hL_len u W w).toFinset = W := by
  set Q := bfsQueueStep L d hL_len u W w
  have hQ_sub : Q.toFinset ⊆ W := fun y hy ↦
    bfsQueueStep_subset L d hL_len hu w y (List.mem_toFinset.mp hy)
  by_contra hne
  change Q.toFinset ≠ W at hne
  have hQ_len_lt : Q.length < w := calc
    Q.length = #Q.toFinset :=
      (List.toFinset_card_of_nodup (bfsQueueStep_nodup L hL_nodup d hL_len u W w)).symm
    _ < #W := Finset.card_lt_card (lt_of_le_of_ne hQ_sub hne)
    _ = w := hw_card
  have hclosed : ∀ a ∈ Q, ∀ b ∈ W, G.Adj a b → b ∈ Q := by
    intro a ha b hb hadj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    exact bfsQueueStep_neighbor_closed L d hL_len u W w k (Nat.lt_trans hk hQ_len_lt) Q[k]
      (List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩) b ((hL_mem Q[k] b).mpr hadj) hb
  have hwalk : ∀ {x y : (W : Set V)}, (G.induce (W : Set V)).Walk x y → x.1 ∈ Q → y.1 ∈ Q := by
    intro x y p hxQ
    induction p with
    | nil => exact hxQ
    | @cons a b _ hadj _ ih => exact ih (hclosed a.1 hxQ b.1 (Finset.mem_coe.mp b.2) hadj)
  have hW_sub : W ⊆ Q.toFinset := fun z hz ↦ by
    rw [List.mem_toFinset]
    obtain ⟨p⟩ := hconn.preconnected ⟨u, Finset.mem_coe.mpr hu⟩ ⟨z, Finset.mem_coe.mpr hz⟩
    exact hwalk p (bfsQueueStep_mem_root L d hL_len u W w)
  exact hne (Finset.Subset.antisymm hQ_sub hW_sub)

private noncomputable def bfsDecodeCode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (d j : ℕ)
    (C : Finset (Fin j × Fin d)) : Finset V :=
  let L : V → List V := fun x ↦ (G.neighborFinset x).toList
  let S : ℕ → Finset (Fin d) := fun i ↦
    if hi : i < j then (Finset.univ : Finset (Fin d)).filter fun c ↦ ((⟨i, hi⟩ : Fin j), c) ∈ C
    else ∅
  (bfsDecodeStep L d u S j).toFinset

/-- Explicit BFS-based enumerator of all connected induced vertex subsets `W : Finset V` containing
`u` of size `1 ≤ #W ≤ k`, decoding candidate BFS step codes in
`(Fin j × Fin d).powersetCard (j - 1)` for `1 ≤ j ≤ k` (`lemma:enum_vertex`). -/
noncomputable def enumRootedConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (d k : ℕ) : Finset (Finset V) := by
  classical
  exact (Finset.Icc 1 k).biUnion fun j ↦
    (((Finset.univ : Finset (Fin j × Fin d)).powersetCard (j - 1)).image
      (bfsDecodeCode G u d j)).filter fun W ↦
        u ∈ W ∧ #W = j ∧ (G.induce (W : Set V)).Connected

/-- Candidate BFS code count decoded by `enumRootedConnected G u d k`:
`∑_{j = 1}^k (d * j).choose (j - 1)`. -/
def enumRootedConnectedSteps (d k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 k, (d * j).choose (j - 1)

lemma enumRootedConnectedSteps_def (d k : ℕ) :
    enumRootedConnectedSteps d k = ∑ j ∈ Finset.Icc 1 k, (d * j).choose (j - 1) := by rfl

/-- Explicit worst-case step-count bound for running `enumRootedConnected` including BFS
decoding and induced-subgraph checking per candidate code. -/
def enumRootedConnectedRuntime (d k : ℕ) : ℕ :=
  enumRootedConnectedSteps d k * ((d + 1) * (k + 1) ^ 2) + 1

lemma enumRootedConnectedRuntime_def (d k : ℕ) :
    enumRootedConnectedRuntime d k =
      enumRootedConnectedSteps d k * ((d + 1) * (k + 1) ^ 2) + 1 := by rfl

/-- Exact membership characterization of `enumRootedConnected`. -/
theorem mem_enumRootedConnected_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) {d k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (W : Finset V) :
    W ∈ enumRootedConnected G u d k ↔
      u ∈ W ∧ 1 ≤ W.card ∧ W.card ≤ k ∧ (G.induce (W : Set V)).Connected := by
  classical
  constructor
  · intro hW
    simp only [enumRootedConnected, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hW
    rcases hW with ⟨j, hj, ⟨_, _, _⟩, huW, hjW, hconn⟩
    exact ⟨huW, hjW ▸ hj.1, hjW ▸ hj.2, hconn⟩
  · rintro ⟨huW, hW1, hWk, hconn⟩
    let j := W.card
    let L : V → List V := fun x ↦ (G.neighborFinset x).toList
    have hL_nodup : ∀ x, (L x).Nodup := fun x ↦ Finset.nodup_toList _
    have hL_mem : ∀ x y, y ∈ L x ↔ G.Adj x y := fun x y ↦
      Finset.mem_toList.trans (G.mem_neighborFinset x y)
    have hL_len : ∀ x, (L x).length ≤ d := fun x ↦ by
      rw [Finset.length_toList, G.card_neighborFinset_eq_degree]; exact hdeg x
    let rowEmb : Fin j → Fin d ↪ Fin j × Fin d :=
      fun i ↦ ⟨Prod.mk i, fun _ _ h ↦ (Prod.mk.inj h).2⟩
    let C : Finset (Fin j × Fin d) :=
      Finset.univ.biUnion fun i : Fin j ↦ (bfsStepCode L d hL_len u W i.1).map (rowEmb i)
    have hmem_C : ∀ (i : Fin j) (c : Fin d), (i, c) ∈ C ↔ c ∈ bfsStepCode L d hL_len u W i.1 := by
      intro i c; simp only [C, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨i', c', hc', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hc'
      · intro hc; exact ⟨i, c, hc, rfl⟩
    have htoFinset :=
      bfsQueueStep_toFinset_eq_of_connected L hL_nodup hL_mem d hL_len huW rfl hconn
    have hlen_j : (bfsQueueStep L d hL_len u W j).length = j := by
      rw [← List.toFinset_card_of_nodup (bfsQueueStep_nodup L hL_nodup d hL_len u W j), htoFinset]
    have hdisj : ((Finset.univ : Finset (Fin j)) : Set (Fin j)).PairwiseDisjoint fun i : Fin j ↦
        (bfsStepCode L d hL_len u W i.1).map (rowEmb i) := by
      intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      rcases Finset.mem_map.mp hp₁ with ⟨c₁, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨c₂, _, hp₂⟩
      exact hne (Prod.mk.inj hp₂.symm).1
    have hcard_C : C.card = j - 1 := by
      have h1 : C.card = ∑ i ∈ Finset.range j, #(bfsStepCode L d hL_len u W i) := by
        simp only [C]; rw [Finset.card_biUnion hdisj]; simp only [Finset.card_map]
        exact Fin.sum_univ_eq_sum_range (fun i ↦ #(bfsStepCode L d hL_len u W i)) j
      have hsum := bfsQueueStep_length_eq L d hL_len u W j
      rw [hlen_j] at hsum; omega
    have hdecode : bfsDecodeCode G u d j C = W := by
      dsimp only [bfsDecodeCode]
      have hcongr : bfsDecodeStep L d u
          (fun i ↦ if hi : i < j then
            (Finset.univ : Finset (Fin d)).filter fun c ↦ ((⟨i, hi⟩ : Fin j), c) ∈ C else ∅)
          j = bfsDecodeStep L d u (bfsStepCode L d hL_len u W) j := by
        refine bfsDecodeStep_congr L d u fun i hi ↦ ?_
        simp only [hi, ↓reduceDIte]
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_C]
      rw [hcongr, bfsDecodeStep_bfsStepCode L d hL_len u W j, htoFinset]
    simp only [enumRootedConnected, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨j, ⟨hW1, hWk⟩, ⟨C, hcard_C, hdecode⟩, huW, rfl, hconn⟩

/-- The number of enumerated rooted connected subgraphs is bounded by `enumRootedConnectedSteps`. -/
theorem card_enumRootedConnected_le_steps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (d k : ℕ) :
    (enumRootedConnected G u d k).card ≤ enumRootedConnectedSteps d k := by
  classical
  dsimp only [enumRootedConnected, enumRootedConnectedSteps]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.mul_comm]

/-- Candidate BFS code count bound: `enumRootedConnectedSteps d k ≤ k * (exp 1 * d) ^ k` for
`1 ≤ d`. -/
theorem enumRootedConnectedSteps_le_exp_mul_pow {d k : ℕ} (hd : 1 ≤ d) :
    (enumRootedConnectedSteps d k : ℝ) ≤ (k : ℝ) * (Real.exp 1 * (d : ℝ)) ^ k := by
  dsimp only [enumRootedConnectedSteps]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hed : (1 : ℝ) ≤ Real.exp 1 * (d : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    push_cast
    calc ∑ j ∈ Finset.Icc 1 k, ((d * j).choose (j - 1) : ℝ)
        ≤ ∑ _j ∈ Finset.Icc 1 k, (Real.exp 1 * (d : ℝ)) ^ k :=
          Finset.sum_le_sum fun j hj ↦ (Nat.cast_choose_mul_sub_one_lt_exp_mul_pow hd
            (Finset.mem_Icc.mp hj).1).le.trans (pow_le_pow_right₀ hed (Finset.mem_Icc.mp hj).2)
      _ = (k : ℝ) * (Real.exp 1 * (d : ℝ)) ^ k := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Lower bound `(1 : ℝ) / 2 < Real.log 2` used to convert `1 + log d` into `O(log d)` for
`d ≥ 2`. -/
theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h1 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : (Real.exp ((1 : ℝ) / 2)) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; exact h1
  have hlt : Real.exp ((1 : ℝ) / 2) < 2 :=
    (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 2 ≠ 0)).mp h2
  calc (1 : ℝ) / 2 = Real.log (Real.exp ((1 : ℝ) / 2)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hlt

/-- Exponential-log bound on candidate BFS codes valid for all `1 ≤ d`:
`enumRootedConnectedSteps d k ≤ exp (2 * k * (1 + log d))`. -/
theorem enumRootedConnectedSteps_le_exp_one_add_log {d k : ℕ} (hd : 1 ≤ d) :
    (enumRootedConnectedSteps d k : ℝ) ≤ Real.exp (2 * (k : ℝ) * (1 + Real.log (d : ℝ))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [enumRootedConnectedSteps]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
    have hk_le_exp : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
    have hed_eq : (Real.exp 1 * (d : ℝ)) ^ k = Real.exp ((k : ℝ) * (1 + Real.log (d : ℝ))) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one, ← Real.rpow_natCast, Real.rpow_def_of_pos hd_pos,
        ← Real.exp_add]
      congr 1; ring
    calc (enumRootedConnectedSteps d k : ℝ)
        ≤ (k : ℝ) * (Real.exp 1 * (d : ℝ)) ^ k := enumRootedConnectedSteps_le_exp_mul_pow hd
      _ = (k : ℝ) * Real.exp ((k : ℝ) * (1 + Real.log (d : ℝ))) := by rw [hed_eq]
      _ ≤ Real.exp (k : ℝ) * Real.exp ((k : ℝ) * (1 + Real.log (d : ℝ))) := by gcongr
      _ = Real.exp ((k : ℝ) + (k : ℝ) * (1 + Real.log (d : ℝ))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * (k : ℝ) * (1 + Real.log (d : ℝ))) := by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          exact Real.exp_le_exp.mpr (by nlinarith)

/-- Exponential-log bound on enumeration runtime valid for all `1 ≤ d`:
`enumRootedConnectedRuntime d k ≤ exp (9 * k * (1 + log d))`. -/
theorem enumRootedConnectedRuntime_le_exp_one_add_log {d k : ℕ} (hd : 1 ≤ d) :
    (enumRootedConnectedRuntime d k : ℝ) ≤ Real.exp (9 * (k : ℝ) * (1 + Real.log (d : ℝ))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [enumRootedConnectedRuntime, enumRootedConnectedSteps]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_real
    have hk_exp : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
    have h16_exp : (16 : ℝ) ≤ Real.exp (4 * (k : ℝ)) := by
      have h3 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h4 : (16 : ℝ) ≤ Real.exp 4 := by
        calc (16 : ℝ) ≤ (2.71 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h3.le 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      exact h4.trans (Real.exp_le_exp.mpr (by linarith))
    have hd_exp : (d : ℝ) ≤ Real.exp ((k : ℝ) * Real.log (d : ℝ)) := by
      have hpow : (d : ℝ) ≤ (d : ℝ) ^ k := le_self_pow₀ hd_real hk.ne'
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd_pos, mul_comm] at hpow; exact hpow
    have hpoly : (((d + 1) * (k + 1) ^ 2 : ℕ) : ℝ) ≤
        Real.exp (6 * (k : ℝ) + (k : ℝ) * Real.log (d : ℝ)) := by
      push_cast
      have h1 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith
      have h2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
      calc ((d : ℝ) + 1) * ((k : ℝ) + 1) ^ 2
          ≤ (2 * (d : ℝ)) * (2 * (k : ℝ)) ^ 2 := by gcongr
        _ = 8 * (d : ℝ) * (k : ℝ) ^ 2 := by ring
        _ ≤ 16 * (d : ℝ) * (k : ℝ) ^ 2 := by
            have : (0 : ℝ) ≤ (d : ℝ) * (k : ℝ) ^ 2 := by positivity
            linarith
        _ ≤ Real.exp (4 * (k : ℝ)) * Real.exp ((k : ℝ) * Real.log (d : ℝ)) *
              (Real.exp (k : ℝ)) ^ 2 := by gcongr
        _ = Real.exp (6 * (k : ℝ) + (k : ℝ) * Real.log (d : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hst : 1 ≤ enumRootedConnectedSteps d k := by
      have hmem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
      calc 1 = (d * 1).choose (1 - 1) := by simp
        _ ≤ ∑ j ∈ Finset.Icc 1 k, (d * j).choose (j - 1) :=
          Finset.single_le_sum (f := fun j ↦ (d * j).choose (j - 1)) (fun _ _ ↦ Nat.zero_le _) hmem
    have hprod_ge1 : 1 ≤ enumRootedConnectedSteps d k * ((d + 1) * (k + 1) ^ 2) :=
      Nat.mul_pos hst (Nat.mul_pos (Nat.succ_pos _) (sq_pos_of_pos (Nat.succ_pos _)))
    have hrt : (enumRootedConnectedRuntime d k : ℝ) ≤
        2 * (enumRootedConnectedSteps d k : ℝ) * (((d + 1) * (k + 1) ^ 2 : ℕ) : ℝ) := by
      dsimp only [enumRootedConnectedRuntime]
      have h1 : (1 : ℝ) ≤ ((enumRootedConnectedSteps d k * ((d + 1) * (k + 1) ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast hprod_ge1
      push_cast at h1 ⊢; linarith
    have hsteps_exp : (2 : ℝ) * (enumRootedConnectedSteps d k : ℝ) ≤
        Real.exp (1 + 2 * (k : ℝ) * (1 + Real.log (d : ℝ))) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) * (enumRootedConnectedSteps d k : ℝ)
          ≤ Real.exp 1 * Real.exp (2 * (k : ℝ) * (1 + Real.log (d : ℝ))) :=
            mul_le_mul h2e (enumRootedConnectedSteps_le_exp_one_add_log hd) (Nat.cast_nonneg _)
              (Real.exp_pos 1).le
        _ = Real.exp (1 + 2 * (k : ℝ) * (1 + Real.log (d : ℝ))) := (Real.exp_add _ _).symm
    calc (enumRootedConnectedRuntime d k : ℝ)
        ≤ 2 * (enumRootedConnectedSteps d k : ℝ) * (((d + 1) * (k + 1) ^ 2 : ℕ) : ℝ) := hrt
      _ ≤ Real.exp (1 + 2 * (k : ℝ) * (1 + Real.log (d : ℝ))) *
            Real.exp (6 * (k : ℝ) + (k : ℝ) * Real.log (d : ℝ)) := by gcongr
      _ = Real.exp (1 + 2 * (k : ℝ) * (1 + Real.log (d : ℝ)) +
            (6 * (k : ℝ) + (k : ℝ) * Real.log (d : ℝ))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (9 * (k : ℝ) * (1 + Real.log (d : ℝ))) := Real.exp_le_exp.mpr (by nlinarith)

/-- **Lemma `lemma:enum_vertex`** (`appendix.tex:784-788`, Patel–Regts 2017 Lemma 3.7):
there is a uniform constant `C > 0` (`C = 27`) such that for any finite graph `G` of maximum
degree at most `d ≥ 2`, root `u : V`, and `k : ℕ`, `enumRootedConnected G u d k` enumerates
exactly `{W : Finset V | u ∈ W ∧ 1 ≤ #W ∧ #W ≤ k ∧ (G.induce (W : Set V)).Connected}` in
`enumRootedConnectedRuntime d k ≤ exp (C * k * log d)` steps (with candidate count
`enumRootedConnectedSteps d k ≤ k * (exp 1 * d) ^ k`). -/
theorem enum_vertex :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {d : ℕ}, 2 ≤ d →
      (∀ v, G.degree v ≤ d) → ∀ (k : ℕ),
      (∀ W : Finset V, W ∈ enumRootedConnected G u d k ↔
        u ∈ W ∧ 1 ≤ W.card ∧ W.card ≤ k ∧ (G.induce (W : Set V)).Connected) ∧
      (enumRootedConnectedSteps d k : ℝ) ≤ (k : ℝ) * (Real.exp 1 * (d : ℝ)) ^ k ∧
      (enumRootedConnectedRuntime d k : ℝ) ≤ Real.exp (C * (k : ℝ) * Real.log (d : ℝ)) := by
  refine ⟨27, by norm_num, fun {V} [Fintype V] [DecidableEq V] G [DecidableRel G.Adj] u {d}
      hd hdeg k ↦ ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hlog_ge : (1 : ℝ) / 2 < Real.log (d : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hd))
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  refine ⟨fun W ↦ mem_enumRootedConnected_iff u hdeg W,
    enumRootedConnectedSteps_le_exp_mul_pow hd1, ?_⟩
  refine (enumRootedConnectedRuntime_le_exp_one_add_log hd1).trans (Real.exp_le_exp.mpr ?_)
  nlinarith

end EnumVertex

end Papers.arxiv_2007_08293
