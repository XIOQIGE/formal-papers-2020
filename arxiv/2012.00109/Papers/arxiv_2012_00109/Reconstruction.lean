module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Bai, Peter Erdos, Charles Semple,
   Mike Steel, "Defining phylogenetic networks using ancestral profiles", arXiv:2012.00109,
   https://arxiv.org/abs/2012.00109. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00109.Profiles
public import Papers.arxiv_2012_00109.CherryConfluence

/-!
# Phylogenetic Network Reconstruction from Ancestral Profiles (`Theorem main1`)

This module establishes isomorphism-lifting across single cherry reductions and Type-I / Type-II
reticulated-cherry cuts (`iso_of_reduceCherry_iso`, `iso_of_cutReticulatedCherry_typeI_iso`,
`iso_of_cutReticulatedCherry_typeII_iso`), defines the in-degree-matched ancestral profile relation
`SameAncestralProfileInDeg`, proves uniqueness of leaf-parents among bounded-indegree ancestors, and
proves both the general in-degree-matched reconstruction theorem (`main1_inDegMatched`) and the
binary stack-free orchard reconstruction theorem (`main1_binary`, corrected `[erd19, Theorem 2.2]`)
(`orchard2.tex`, Section 3 and Appendix).
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

universe u v₁ v₂ v₃

public section

section IsoLifting

private lemma adj_iff_of_or_congr {A₁ B₁ A₂ B₂ : Prop}
    (h : A₁ ∨ B₁ ↔ A₂ ∨ B₂) (hB : B₁ ↔ B₂) (h1 : ¬ (A₁ ∧ B₁)) (h2 : ¬ (A₂ ∧ B₂)) :
    A₁ ↔ A₂ := by
  tauto

private lemma adj_parent_b_iff_ret {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b) (w : V) :
    N.digraph.Adj (N.leafParent b) w ↔ w = N.leaf b := by
  have hr' := (N.isReticulatedCherry_iff).mp hr
  rw [N.adj_iff_eq_retChild hr'.2.2.1,
    ← (N.adj_iff_eq_retChild hr'.2.2.1).mp (N.leafParent_adj hr'.2.1 b)]

private lemma not_adj_grandparent_leaf_cherry {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b)
    (hroot : N.leafParent a ≠ N.root) :
    ¬ N.digraph.Adj (N.parent (N.leafParent a)) (N.leaf a) := by
  intro hadj
  have hcard := ((N.isCherry_iff).mp hc).2.1
  have hp := (N.adj_leaf_iff hcard).mp hadj
  exact N.acyclic.isLoopless.not_adj_self _ (hp ▸ hc.grandparent_adj hroot)

private lemma not_adj_grandparent_leaf_ret {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b) :
    ¬ N.digraph.Adj (N.parent (N.leafParent a)) (N.leaf a) := by
  intro hadj
  have hcard := ((N.isReticulatedCherry_iff).mp hr).2.1
  have hp := (N.adj_leaf_iff hcard).mp hadj
  have ht := hr.parent_a_isTreeVertex
  exact N.acyclic.isLoopless.not_adj_self _
    (hp ▸ N.parent_adj ((N.isTreeVertex_iff).mp ht).1)

private lemma not_adj_otherParent_leaf_ret {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    ¬ N.digraph.Adj (cutCherryOtherParent N hr hin2) (N.leaf b) := by
  intro hadj
  have hcard := ((N.isReticulatedCherry_iff).mp hr).2.1
  have hp := (N.adj_leaf_iff hcard).mp hadj
  exact N.acyclic.isLoopless.not_adj_self _ (hp ▸ cutCherryOtherParent_adj N hr hin2)

private lemma vertex_cases_of_cherry_parent_eq_root {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b)
    (hroot : N.leafParent a = N.root) (v : V) :
    v = N.leafParent b ∨ v = N.leaf a ∨ v = N.leaf b := by
  have hc' := (N.isCherry_iff).mp hc
  have hreach := N.root_reflTransGen v
  rw [← hroot] at hreach
  rcases ReflTransGen.cases_head hreach with heq | ⟨c, hpc, hcv⟩
  · exact Or.inl (heq.symm.trans hc'.2.2)
  · rcases (hc.adj_parent_iff c).mp hpc with rfl | rfl
    · rcases ReflTransGen.cases_head hcv with heq | ⟨d, had, _⟩
      · exact Or.inr (Or.inl heq.symm)
      · exact False.elim (Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree a) d had)
    · rcases ReflTransGen.cases_head hcv with heq | ⟨d, hbd, _⟩
      · exact Or.inr (Or.inr heq.symm)
      · exact False.elim (Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) d hbd)

private lemma adj_iff_of_cherry_parent_eq_root {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b)
    (hroot : N.leafParent a = N.root) (u v : V) :
    N.digraph.Adj u v ↔ u = N.leafParent b ∧ (v = N.leaf a ∨ v = N.leaf b) := by
  have hc' := (N.isCherry_iff).mp hc
  rcases vertex_cases_of_cherry_parent_eq_root hc hroot u with rfl | rfl | rfl
  · have h1 := hc.adj_parent_iff v
    rw [hc'.2.2] at h1
    rw [h1]
    exact ⟨fun h ↦ ⟨rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · have hno : ¬ N.digraph.Adj (N.leaf a) v :=
      Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree a) v
    have hne : N.leaf a ≠ N.leafParent b := fun h ↦
      N.leafParent_notMem_range_leaf hc'.2.1 b ⟨a, h⟩
    simp [hno, hne]
  · have hno : ¬ N.digraph.Adj (N.leaf b) v :=
      Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) v
    have hne : N.leaf b ≠ N.leafParent b := fun h ↦
      N.leafParent_notMem_range_leaf hc'.2.1 b ⟨b, h⟩
    simp [hno, hne]

/-- Lift an isomorphism between two single-cherry reductions `reduceCherry N₁ hc₁` and
`reduceCherry N₂ hc₂` back to an isomorphism `Isomorphic N₁ N₂`. -/
theorem iso_of_reduceCherry_iso {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂} {a b : X}
    (hc₁ : N₁.IsCherry a b) (hc₂ : N₂.IsCherry a b)
    (hiso : @Isomorphic (EraseLeaf X b) (ReduceCherryVerts N₁ b) (ReduceCherryVerts N₂ b)
      (by classical exact inferInstance) (by classical exact inferInstance)
      (reduceCherry N₁ hc₁) (reduceCherry N₂ hc₂)) :
    Isomorphic N₁ N₂ := by
  classical
  rw [isomorphic_iff] at hiso ⊢
  rcases hiso with ⟨φ⟩
  have hc₁' := (N₁.isCherry_iff).mp hc₁
  have hc₂' := (N₂.isCherry_iff).mp hc₂
  have hcard_eq : @Fintype.card (ReduceCherryVerts N₁ b) (by classical exact inferInstance) =
      @Fintype.card (ReduceCherryVerts N₂ b) (by classical exact inferInstance) := φ.card_eq
  by_cases hroot₁ : N₁.leafParent a = N₁.root
  · have hroot₂ : N₂.leafParent a = N₂.root := by
      by_contra hne
      have h1 := (reduceCherry_one_lt_card_iff hc₂).mpr hne
      have h2 : ¬ (1 < @Fintype.card (ReduceCherryVerts N₁ b)
          (by classical exact inferInstance)) := by
        rw [reduceCherry_one_lt_card_iff hc₁]; exact not_not.mpr hroot₁
      exact h2 (hcard_eq ▸ h1)
    have hne_pa1 : N₁.leaf a ≠ N₁.leafParent b := fun h ↦
      N₁.leafParent_notMem_range_leaf hc₁'.2.1 b ⟨a, h⟩
    have hne_pb1 : N₁.leaf b ≠ N₁.leafParent b := fun h ↦
      N₁.leafParent_notMem_range_leaf hc₁'.2.1 b ⟨b, h⟩
    have hne_ab1 : N₁.leaf a ≠ N₁.leaf b := fun h ↦ hc₁'.1 (N₁.leaf.injective h)
    have hne_pa2 : N₂.leaf a ≠ N₂.leafParent b := fun h ↦
      N₂.leafParent_notMem_range_leaf hc₂'.2.1 b ⟨a, h⟩
    have hne_pb2 : N₂.leaf b ≠ N₂.leafParent b := fun h ↦
      N₂.leafParent_notMem_range_leaf hc₂'.2.1 b ⟨b, h⟩
    have hne_ab2 : N₂.leaf a ≠ N₂.leaf b := fun h ↦ hc₂'.1 (N₂.leaf.injective h)
    let toFun : V₁ → V₂ := fun v ↦
      if v = N₁.leaf b then N₂.leaf b
      else if v = N₁.leafParent b then N₂.leafParent b
      else N₂.leaf a
    let invFun : V₂ → V₁ := fun w ↦
      if w = N₂.leaf b then N₁.leaf b
      else if w = N₂.leafParent b then N₁.leafParent b
      else N₁.leaf a
    have hto_pb : toFun (N₁.leafParent b) = N₂.leafParent b := by
      dsimp only [toFun]; simp [hne_pb1.symm]
    have hto_a : toFun (N₁.leaf a) = N₂.leaf a := by
      dsimp only [toFun]; simp [hne_ab1, hne_pa1]
    have hto_b : toFun (N₁.leaf b) = N₂.leaf b := by
      dsimp only [toFun]; simp
    have hbij : ∀ v : V₁, invFun (toFun v) = v := fun v ↦ by
      rcases vertex_cases_of_cherry_parent_eq_root hc₁ hroot₁ v with rfl | rfl | rfl
      · rw [hto_pb]; dsimp only [invFun]; simp [hne_pb2.symm]
      · rw [hto_a]; dsimp only [invFun]; simp [hne_ab2, hne_pa2]
      · rw [hto_b]; dsimp only [invFun]; simp
    have hbij2 : ∀ w : V₂, toFun (invFun w) = w := fun w ↦ by
      rcases vertex_cases_of_cherry_parent_eq_root hc₂ hroot₂ w with rfl | rfl | rfl
      · dsimp only [invFun]; simp [hne_pb2.symm, hto_pb]
      · dsimp only [invFun]; simp [hne_ab2, hne_pa2, hto_a]
      · dsimp only [invFun]; simp [hto_b]
    let vEquiv : V₁ ≃ V₂ := ⟨toFun, invFun, hbij, hbij2⟩
    refine ⟨{ toIso := { toEquiv := vEquiv, map_rel_iff' := fun {u v} ↦ ?_ }, leaf_eq := ?_ }⟩
    · change N₂.digraph.Adj (toFun u) (toFun v) ↔ N₁.digraph.Adj u v
      rw [adj_iff_of_cherry_parent_eq_root hc₁ hroot₁,
        adj_iff_of_cherry_parent_eq_root hc₂ hroot₂]
      have h_pb : toFun u = N₂.leafParent b ↔ u = N₁.leafParent b :=
        hto_pb ▸ vEquiv.injective.eq_iff
      have h_a : toFun v = N₂.leaf a ↔ v = N₁.leaf a := hto_a ▸ vEquiv.injective.eq_iff
      have h_b : toFun v = N₂.leaf b ↔ v = N₁.leaf b := hto_b ▸ vEquiv.injective.eq_iff
      rw [h_pb, h_a, h_b]
    · intro x
      rcases vertex_cases_of_cherry_parent_eq_root hc₁ hroot₁ (N₁.leaf x) with hx | hx | hx
      · exact False.elim (N₁.leafParent_notMem_range_leaf hc₁'.2.1 b ⟨x, hx⟩)
      · have hxa : x = a := N₁.leaf.injective hx
        subst hxa; exact hto_a
      · have hxb : x = b := N₁.leaf.injective hx
        subst hxb; exact hto_b
  · have hroot₂ : N₂.leafParent a ≠ N₂.root := by
      intro hr
      have h1 := (reduceCherry_one_lt_card_iff hc₁).mpr hroot₁
      have h2 : ¬ (1 < @Fintype.card (ReduceCherryVerts N₂ b)
          (by classical exact inferInstance)) := by
        rw [reduceCherry_one_lt_card_iff hc₂]; exact not_not.mpr hr
      exact h2 (hcard_eq ▸ h1)
    have hcard₁ := (reduceCherry_one_lt_card_iff hc₁).mpr hroot₁
    have hcard₂ := (reduceCherry_one_lt_card_iff hc₂).mpr hroot₂
    have hne_pb1 : N₁.leaf b ≠ N₁.leafParent b := fun h ↦
      N₁.leafParent_notMem_range_leaf hc₁'.2.1 b ⟨b, h⟩
    have hne_pb2 : N₂.leaf b ≠ N₂.leafParent b := fun h ↦
      N₂.leafParent_notMem_range_leaf hc₂'.2.1 b ⟨b, h⟩
    let toFun : V₁ → V₂ := fun v ↦
      if hb : v = N₁.leaf b then N₂.leaf b
      else if hp : v = N₁.leafParent b then N₂.leafParent b
      else (φ.toIso ⟨v, hb, hp⟩).1
    let invFun : V₂ → V₁ := fun w ↦
      if hb : w = N₂.leaf b then N₁.leaf b
      else if hp : w = N₂.leafParent b then N₁.leafParent b
      else (φ.toIso.symm ⟨w, hb, hp⟩).1
    have hto_b : toFun (N₁.leaf b) = N₂.leaf b := by dsimp only [toFun]; simp
    have hto_pb : toFun (N₁.leafParent b) = N₂.leafParent b := by
      dsimp only [toFun]; simp [hne_pb1.symm]
    have hto_rc : ∀ v : ReduceCherryVerts N₁ b, toFun v.1 = (φ.toIso v).1 := fun v ↦ by
      dsimp only [toFun]; simp [v.2.1, v.2.2]
    have hinv_rc : ∀ w : ReduceCherryVerts N₂ b, invFun w.1 = (φ.toIso.symm w).1 := fun w ↦ by
      dsimp only [invFun]; simp [w.2.1, w.2.2]
    have hleft : ∀ v : V₁, invFun (toFun v) = v := fun v ↦ by
      by_cases hb : v = N₁.leaf b
      · rw [hb, hto_b]; dsimp only [invFun]; simp
      · by_cases hp : v = N₁.leafParent b
        · rw [hp, hto_pb]; dsimp only [invFun]; simp [hne_pb2.symm]
        · let v' : ReduceCherryVerts N₁ b := ⟨v, hb, hp⟩
          rw [hto_rc v', hinv_rc (φ.toIso v')]
          exact congrArg Subtype.val (φ.toIso.symm_apply_apply v')
    have hright : ∀ w : V₂, toFun (invFun w) = w := fun w ↦ by
      by_cases hb : w = N₂.leaf b
      · rw [hb]; dsimp only [invFun]; simp [hto_b]
      · by_cases hp : w = N₂.leafParent b
        · rw [hp]; dsimp only [invFun]; simp [hne_pb2.symm, hto_pb]
        · let w' : ReduceCherryVerts N₂ b := ⟨w, hb, hp⟩
          rw [hinv_rc w', hto_rc (φ.toIso.symm w')]
          exact congrArg Subtype.val (φ.toIso.apply_symm_apply w')
    let vEquiv : V₁ ≃ V₂ := ⟨toFun, invFun, hleft, hright⟩
    have hleaf_eq : ∀ x : X, toFun (N₁.leaf x) = N₂.leaf x := fun x ↦ by
      by_cases hxb : x = b
      · subst hxb; exact hto_b
      · rw [← reduceCherry_leaf_val N₁ hc₁ ⟨x, hxb⟩, hto_rc]
        have hfe := congrArg Subtype.val (φ.leaf_eq ⟨x, hxb⟩)
        simp only [Equiv.refl_apply, reduceCherry_leaf_val] at hfe
        exact hfe
    have hpa1 : N₁.leafParent a ≠ N₁.root := hroot₁
    have ht1 := (hc₁.parent_root_or_tree).resolve_left hpa1
    have ht2 := (hc₂.parent_root_or_tree).resolve_left hroot₂
    let a' : EraseLeaf X b := ⟨a, hc₁'.1⟩
    have hgp_eq : toFun (N₁.parent (N₁.leafParent a)) = N₂.parent (N₂.leafParent a) := by
      have h1 := reduceCherry_leafParent_a_val N₁ hc₁ hroot₁ hcard₁
      have h2 := reduceCherry_leafParent_a_val N₂ hc₂ hroot₂ hcard₂
      have hφ := congrArg Subtype.val (φ.leafParent_eq a')
      simp only [Equiv.refl_apply] at hφ
      rw [← hto_rc ((reduceCherry N₁ hc₁).leafParent a'), h1] at hφ
      exact hφ.trans h2
    refine ⟨{ toIso := { toEquiv := vEquiv, map_rel_iff' := fun {u v} ↦ ?_ }, leaf_eq := ?_ }⟩
    · change N₂.digraph.Adj (toFun u) (toFun v) ↔ N₁.digraph.Adj u v
      by_cases hu_b : u = N₁.leaf b
      · subst hu_b; rw [hto_b]
        exact ⟨fun h ↦ False.elim (Digraph.outDegree_eq_zero_iff.mp (N₂.leaf_outDegree b) _ h),
          fun h ↦ False.elim (Digraph.outDegree_eq_zero_iff.mp (N₁.leaf_outDegree b) _ h)⟩
      · by_cases hu_pb : u = N₁.leafParent b
        · subst hu_pb; rw [hto_pb]
          have h_adj₁ := hc₁.adj_parent_iff v
          rw [hc₁'.2.2] at h_adj₁
          have h_adj₂ := hc₂.adj_parent_iff (toFun v)
          rw [hc₂'.2.2] at h_adj₂
          rw [h_adj₁, h_adj₂]
          have ha_iff : toFun v = N₂.leaf a ↔ v = N₁.leaf a :=
            hleaf_eq a ▸ vEquiv.injective.eq_iff
          have hb_iff : toFun v = N₂.leaf b ↔ v = N₁.leaf b :=
            hleaf_eq b ▸ vEquiv.injective.eq_iff
          rw [ha_iff, hb_iff]
        · by_cases hv_b : v = N₁.leaf b
          · subst hv_b; rw [hto_b]
            rw [N₁.adj_leaf_iff hc₁'.2.1, N₂.adj_leaf_iff hc₂'.2.1]
            exact hto_pb ▸ vEquiv.injective.eq_iff
          · by_cases hv_pb : v = N₁.leafParent b
            · subst hv_pb; rw [hto_pb]
              have hp₁ := N₁.adj_iff_eq_parent ((N₁.isTreeVertex_iff).mp ht1).1 (u := u)
              rw [hc₁'.2.2] at hp₁
              have hp₂ := N₂.adj_iff_eq_parent ((N₂.isTreeVertex_iff).mp ht2).1 (u := toFun u)
              rw [hc₂'.2.2] at hp₂
              rw [hp₁, hp₂]
              rw [← hc₁'.2.2, ← hc₂'.2.2]
              exact hgp_eq ▸ vEquiv.injective.eq_iff
            · let u' : ReduceCherryVerts N₁ b := ⟨u, hu_b, hu_pb⟩
              let v' : ReduceCherryVerts N₁ b := ⟨v, hv_b, hv_pb⟩
              rw [hto_rc u', hto_rc v']
              have hmap := @RelIso.map_rel_iff _ _ _ _ φ.toIso u' v'
              change (reduceCherry N₂ hc₂).digraph.Adj (φ.toIso u') (φ.toIso v') ↔
                (reduceCherry N₁ hc₁).digraph.Adj u' v' at hmap
              rw [reduceCherry_adj_iff, reduceCherry_adj_iff] at hmap
              have hB1 : (N₂.leafParent a ≠ N₂.root ∧ (φ.toIso u').1 = N₂.parent (N₂.leafParent a) ∧
                    (φ.toIso v').1 = N₂.leaf a) ↔
                  (N₁.leafParent a ≠ N₁.root ∧ u'.1 = N₁.parent (N₁.leafParent a) ∧
                    v'.1 = N₁.leaf a) := by
                have hu_eq : (φ.toIso u').1 = N₂.parent (N₂.leafParent a) ↔
                    u'.1 = N₁.parent (N₁.leafParent a) := by
                  rw [← hto_rc u', ← hgp_eq]; exact vEquiv.injective.eq_iff
                have hv_eq : (φ.toIso v').1 = N₂.leaf a ↔ v'.1 = N₁.leaf a := by
                  rw [← hto_rc v', ← hleaf_eq a]; exact vEquiv.injective.eq_iff
                rw [hu_eq, hv_eq]
                exact ⟨fun h ↦ ⟨hroot₁, h.2⟩, fun h ↦ ⟨hroot₂, h.2⟩⟩
              have hno1 : ¬ (N₁.digraph.Adj u'.1 v'.1 ∧ N₁.leafParent a ≠ N₁.root ∧
                  u'.1 = N₁.parent (N₁.leafParent a) ∧ v'.1 = N₁.leaf a) := by
                rintro ⟨hadj, hn, rfl, rfl⟩
                exact not_adj_grandparent_leaf_cherry hc₁ hn hadj
              have hno2 : ¬ (N₂.digraph.Adj (φ.toIso u').1 (φ.toIso v').1 ∧
                  N₂.leafParent a ≠ N₂.root ∧ (φ.toIso u').1 = N₂.parent (N₂.leafParent a) ∧
                  (φ.toIso v').1 = N₂.leaf a) := by
                rintro ⟨hadj, hn, hu2, hv2⟩
                rw [hu2, hv2] at hadj
                exact not_adj_grandparent_leaf_cherry hc₂ hn hadj
              exact adj_iff_of_or_congr hmap hB1 hno2 hno1
    · exact hleaf_eq

/-- Lift an isomorphism between two Type-I reticulated-cherry cuts `cutReticulatedCherry N₁ hr₁`
and `cutReticulatedCherry N₂ hr₂` (`inDegree p_b = 2`) back to `Isomorphic N₁ N₂`. -/
theorem iso_of_cutReticulatedCherry_typeI_iso {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂} {a b : X}
    (hr₁ : N₁.IsReticulatedCherry a b) (hr₂ : N₂.IsReticulatedCherry a b)
    (hin₁ : N₁.digraph.inDegree (N₁.leafParent b) = 2)
    (hin₂ : N₂.digraph.inDegree (N₂.leafParent b) = 2)
    (hiso : @Isomorphic X (CutCherryVerts N₁ a b) (CutCherryVerts N₂ a b)
      (by classical exact inferInstance) (by classical exact inferInstance)
      (cutReticulatedCherry N₁ hr₁) (cutReticulatedCherry N₂ hr₂)) :
    Isomorphic N₁ N₂ := by
  classical
  rw [isomorphic_iff] at hiso ⊢
  rcases hiso with ⟨φ⟩
  have hr₁' := (N₁.isReticulatedCherry_iff).mp hr₁
  have hr₂' := (N₂.isReticulatedCherry_iff).mp hr₂
  have hne_ab1 : N₁.leafParent a ≠ N₁.leafParent b := fun h ↦
    N₁.acyclic.isLoopless.not_adj_self _ (h ▸ hr₁'.2.2.2)
  have hne_ab2 : N₂.leafParent a ≠ N₂.leafParent b := fun h ↦
    N₂.acyclic.isLoopless.not_adj_self _ (h ▸ hr₂'.2.2.2)
  let toFun : V₁ → V₂ := fun v ↦
    if ha : v = N₁.leafParent a then N₂.leafParent a
    else if hb : v = N₁.leafParent b then N₂.leafParent b
    else (φ.toIso ⟨v, ha, fun _ ↦ hb⟩).1
  let invFun : V₂ → V₁ := fun w ↦
    if ha : w = N₂.leafParent a then N₁.leafParent a
    else if hb : w = N₂.leafParent b then N₁.leafParent b
    else (φ.toIso.symm ⟨w, ha, fun _ ↦ hb⟩).1
  have hto_a : toFun (N₁.leafParent a) = N₂.leafParent a := by dsimp only [toFun]; simp
  have hto_b : toFun (N₁.leafParent b) = N₂.leafParent b := by
    dsimp only [toFun]; simp [hne_ab1.symm]
  have hto_cut : ∀ v : CutCherryVerts N₁ a b, toFun v.1 = (φ.toIso v).1 := fun v ↦ by
    dsimp only [toFun]; simp [v.2.1, v.2.2 hin₁]
  have hinv_cut : ∀ w : CutCherryVerts N₂ a b, invFun w.1 = (φ.toIso.symm w).1 := fun w ↦ by
    dsimp only [invFun]; simp [w.2.1, w.2.2 hin₂]
  have hleft : ∀ v : V₁, invFun (toFun v) = v := fun v ↦ by
    by_cases ha : v = N₁.leafParent a
    · rw [ha, hto_a]; dsimp only [invFun]; simp
    · by_cases hb : v = N₁.leafParent b
      · rw [hb, hto_b]; dsimp only [invFun]; simp [hne_ab2.symm]
      · let v' : CutCherryVerts N₁ a b := ⟨v, ha, fun _ ↦ hb⟩
        rw [hto_cut v', hinv_cut (φ.toIso v')]
        exact congrArg Subtype.val (φ.toIso.symm_apply_apply v')
  have hright : ∀ w : V₂, toFun (invFun w) = w := fun w ↦ by
    by_cases ha : w = N₂.leafParent a
    · rw [ha]; dsimp only [invFun]; simp [hto_a]
    · by_cases hb : w = N₂.leafParent b
      · rw [hb]; dsimp only [invFun]; simp [hne_ab2.symm, hto_b]
      · let w' : CutCherryVerts N₂ a b := ⟨w, ha, fun _ ↦ hb⟩
        rw [hinv_cut w', hto_cut (φ.toIso.symm w')]
        exact congrArg Subtype.val (φ.toIso.apply_symm_apply w')
  let vEquiv : V₁ ≃ V₂ := ⟨toFun, invFun, hleft, hright⟩
  have hleaf_eq : ∀ x : X, toFun (N₁.leaf x) = N₂.leaf x := fun x ↦ by
    rw [← cutReticulatedCherry_leaf_val N₁ hr₁ x, hto_cut]
    have hfe := congrArg Subtype.val (φ.leaf_eq x)
    simp only [Equiv.refl_apply, cutReticulatedCherry_leaf_val] at hfe
    exact hfe
  have hgp_eq : toFun (N₁.parent (N₁.leafParent a)) = N₂.parent (N₂.leafParent a) := by
    have h1 := cutReticulatedCherry_leafParent_a_val N₁ hr₁
    have h2 := cutReticulatedCherry_leafParent_a_val N₂ hr₂
    have hφ := congrArg Subtype.val (φ.leafParent_eq a)
    simp only [Equiv.refl_apply] at hφ
    rw [← hto_cut ((cutReticulatedCherry N₁ hr₁).leafParent a), h1] at hφ
    exact hφ.trans h2
  have hother_eq : toFun (cutCherryOtherParent N₁ hr₁ hin₁) =
      cutCherryOtherParent N₂ hr₂ hin₂ := by
    have h1 := cutReticulatedCherry_leafParent_b_typeI_val N₁ hr₁ hin₁
    have h2 := cutReticulatedCherry_leafParent_b_typeI_val N₂ hr₂ hin₂
    have hφ := congrArg Subtype.val (φ.leafParent_eq b)
    simp only [Equiv.refl_apply] at hφ
    rw [← hto_cut ((cutReticulatedCherry N₁ hr₁).leafParent b), h1] at hφ
    exact hφ.trans h2
  have ht1 := hr₁.parent_a_isTreeVertex
  have ht2 := hr₂.parent_a_isTreeVertex
  refine ⟨{ toIso := { toEquiv := vEquiv, map_rel_iff' := fun {u v} ↦ ?_ }, leaf_eq := ?_ }⟩
  · change N₂.digraph.Adj (toFun u) (toFun v) ↔ N₁.digraph.Adj u v
    by_cases hu_a : u = N₁.leafParent a
    · subst hu_a; rw [hto_a, hr₁.adj_parent_a_iff v, hr₂.adj_parent_a_iff (toFun v)]
      have ha_iff : toFun v = N₂.leaf a ↔ v = N₁.leaf a := hleaf_eq a ▸ vEquiv.injective.eq_iff
      have hb_iff : toFun v = N₂.leafParent b ↔ v = N₁.leafParent b :=
        hto_b ▸ vEquiv.injective.eq_iff
      rw [ha_iff, hb_iff]
    · by_cases hu_b : u = N₁.leafParent b
      · subst hu_b; rw [hto_b, adj_parent_b_iff_ret hr₁ v, adj_parent_b_iff_ret hr₂ (toFun v)]
        exact hleaf_eq b ▸ vEquiv.injective.eq_iff
      · by_cases hv_a : v = N₁.leafParent a
        · subst hv_a; rw [hto_a]
          rw [N₁.adj_iff_eq_parent ((N₁.isTreeVertex_iff).mp ht1).1,
            N₂.adj_iff_eq_parent ((N₂.isTreeVertex_iff).mp ht2).1]
          exact hgp_eq ▸ vEquiv.injective.eq_iff
        · by_cases hv_b : v = N₁.leafParent b
          · subst hv_b; rw [hto_b]
            have hfu_ne : toFun u ≠ N₂.leafParent a :=
              fun h ↦ hu_a (vEquiv.injective (h.trans hto_a.symm))
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · have h2 := eq_cutCherryOtherParent N₂ hr₂ hin₂ hfu_ne h
              rw [← hother_eq] at h2
              rw [vEquiv.injective h2]
              exact cutCherryOtherParent_adj N₁ hr₁ hin₁
            · have h1 := eq_cutCherryOtherParent N₁ hr₁ hin₁ hu_a h
              rw [h1, hother_eq]
              exact cutCherryOtherParent_adj N₂ hr₂ hin₂
          · let u' : CutCherryVerts N₁ a b := ⟨u, hu_a, fun _ ↦ hu_b⟩
            let v' : CutCherryVerts N₁ a b := ⟨v, hv_a, fun _ ↦ hv_b⟩
            rw [hto_cut u', hto_cut v']
            have hmap := @RelIso.map_rel_iff _ _ _ _ φ.toIso u' v'
            change (cutReticulatedCherry N₂ hr₂).digraph.Adj (φ.toIso u') (φ.toIso v') ↔
              (cutReticulatedCherry N₁ hr₁).digraph.Adj u' v' at hmap
            rw [cutReticulatedCherry_adj_iff, cutReticulatedCherry_adj_iff] at hmap
            have hB1 : (((φ.toIso u').1 = N₂.parent (N₂.leafParent a) ∧
                    (φ.toIso v').1 = N₂.leaf a) ∨
                  ∃ h2 : N₂.digraph.inDegree (N₂.leafParent b) = 2,
                    (φ.toIso u').1 = cutCherryOtherParent N₂ hr₂ h2 ∧
                    (φ.toIso v').1 = N₂.leaf b) ↔
                ((u'.1 = N₁.parent (N₁.leafParent a) ∧ v'.1 = N₁.leaf a) ∨
                  ∃ h1 : N₁.digraph.inDegree (N₁.leafParent b) = 2,
                    u'.1 = cutCherryOtherParent N₁ hr₁ h1 ∧ v'.1 = N₁.leaf b) := by
              have hugp : (φ.toIso u').1 = N₂.parent (N₂.leafParent a) ↔
                  u'.1 = N₁.parent (N₁.leafParent a) := by
                rw [← hto_cut u', ← hgp_eq]; exact vEquiv.injective.eq_iff
              have hva : (φ.toIso v').1 = N₂.leaf a ↔ v'.1 = N₁.leaf a := by
                rw [← hto_cut v', ← hleaf_eq a]; exact vEquiv.injective.eq_iff
              have huq : (φ.toIso u').1 = cutCherryOtherParent N₂ hr₂ hin₂ ↔
                  u'.1 = cutCherryOtherParent N₁ hr₁ hin₁ := by
                rw [← hto_cut u', ← hother_eq]; exact vEquiv.injective.eq_iff
              have hvb : (φ.toIso v').1 = N₂.leaf b ↔ v'.1 = N₁.leaf b := by
                rw [← hto_cut v', ← hleaf_eq b]; exact vEquiv.injective.eq_iff
              refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · rcases h with ⟨hga, hla⟩ | ⟨h2, hq, hlb⟩
                · exact Or.inl ⟨hugp.mp hga, hva.mp hla⟩
                · exact Or.inr ⟨hin₁, huq.mp hq, hvb.mp hlb⟩
              · rcases h with ⟨hga, hla⟩ | ⟨h1, hq, hlb⟩
                · exact Or.inl ⟨hugp.mpr hga, hva.mpr hla⟩
                · exact Or.inr ⟨hin₂, huq.mpr hq, hvb.mpr hlb⟩
            have hno1 : ¬ (N₁.digraph.Adj u'.1 v'.1 ∧
                ((u'.1 = N₁.parent (N₁.leafParent a) ∧ v'.1 = N₁.leaf a) ∨
                  ∃ h1 : N₁.digraph.inDegree (N₁.leafParent b) = 2,
                    u'.1 = cutCherryOtherParent N₁ hr₁ h1 ∧ v'.1 = N₁.leaf b)) := by
              rintro ⟨hadj, ⟨rfl, rfl⟩ | ⟨h1, rfl, rfl⟩⟩
              · exact not_adj_grandparent_leaf_ret hr₁ hadj
              · exact not_adj_otherParent_leaf_ret hr₁ h1 hadj
            have hno2 : ¬ (N₂.digraph.Adj (φ.toIso u').1 (φ.toIso v').1 ∧
                (((φ.toIso u').1 = N₂.parent (N₂.leafParent a) ∧ (φ.toIso v').1 = N₂.leaf a) ∨
                  ∃ h2 : N₂.digraph.inDegree (N₂.leafParent b) = 2,
                    (φ.toIso u').1 = cutCherryOtherParent N₂ hr₂ h2 ∧
                    (φ.toIso v').1 = N₂.leaf b)) := by
              rintro ⟨hadj, ⟨hu2, hv2⟩ | ⟨h2, hu2, hv2⟩⟩
              · rw [hu2, hv2] at hadj; exact not_adj_grandparent_leaf_ret hr₂ hadj
              · rw [hu2, hv2] at hadj; exact not_adj_otherParent_leaf_ret hr₂ h2 hadj
            exact adj_iff_of_or_congr hmap hB1 hno2 hno1
  · exact hleaf_eq

/-- Lift an isomorphism between two Type-II reticulated-cherry cuts `cutReticulatedCherry N₁ hr₁`
and `cutReticulatedCherry N₂ hr₂` (`inDegree p_b ≠ 2`) back to `Isomorphic N₁ N₂`. -/
theorem iso_of_cutReticulatedCherry_typeII_iso {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂} {a b : X}
    (hr₁ : N₁.IsReticulatedCherry a b) (hr₂ : N₂.IsReticulatedCherry a b)
    (hne₁ : N₁.digraph.inDegree (N₁.leafParent b) ≠ 2)
    (hne₂ : N₂.digraph.inDegree (N₂.leafParent b) ≠ 2)
    (hiso : @Isomorphic X (CutCherryVerts N₁ a b) (CutCherryVerts N₂ a b)
      (by classical exact inferInstance) (by classical exact inferInstance)
      (cutReticulatedCherry N₁ hr₁) (cutReticulatedCherry N₂ hr₂)) :
    Isomorphic N₁ N₂ := by
  classical
  rw [isomorphic_iff] at hiso ⊢
  rcases hiso with ⟨φ⟩
  have hr₁' := (N₁.isReticulatedCherry_iff).mp hr₁
  have hr₂' := (N₂.isReticulatedCherry_iff).mp hr₂
  let toFun : V₁ → V₂ := fun v ↦
    if ha : v = N₁.leafParent a then N₂.leafParent a
    else (φ.toIso ⟨v, ha, fun h ↦ absurd h hne₁⟩).1
  let invFun : V₂ → V₁ := fun w ↦
    if ha : w = N₂.leafParent a then N₁.leafParent a
    else (φ.toIso.symm ⟨w, ha, fun h ↦ absurd h hne₂⟩).1
  have hto_a : toFun (N₁.leafParent a) = N₂.leafParent a := by dsimp only [toFun]; simp
  have hto_cut : ∀ v : CutCherryVerts N₁ a b, toFun v.1 = (φ.toIso v).1 := fun v ↦ by
    dsimp only [toFun]; simp [v.2.1]
  have hinv_cut : ∀ w : CutCherryVerts N₂ a b, invFun w.1 = (φ.toIso.symm w).1 := fun w ↦ by
    dsimp only [invFun]; simp [w.2.1]
  have hleft : ∀ v : V₁, invFun (toFun v) = v := fun v ↦ by
    by_cases ha : v = N₁.leafParent a
    · rw [ha, hto_a]; dsimp only [invFun]; simp
    · let v' : CutCherryVerts N₁ a b := ⟨v, ha, fun h ↦ absurd h hne₁⟩
      rw [hto_cut v', hinv_cut (φ.toIso v')]
      exact congrArg Subtype.val (φ.toIso.symm_apply_apply v')
  have hright : ∀ w : V₂, toFun (invFun w) = w := fun w ↦ by
    by_cases ha : w = N₂.leafParent a
    · rw [ha]; dsimp only [invFun]; simp [hto_a]
    · let w' : CutCherryVerts N₂ a b := ⟨w, ha, fun h ↦ absurd h hne₂⟩
      rw [hinv_cut w', hto_cut (φ.toIso.symm w')]
      exact congrArg Subtype.val (φ.toIso.apply_symm_apply w')
  let vEquiv : V₁ ≃ V₂ := ⟨toFun, invFun, hleft, hright⟩
  have hleaf_eq : ∀ x : X, toFun (N₁.leaf x) = N₂.leaf x := fun x ↦ by
    rw [← cutReticulatedCherry_leaf_val N₁ hr₁ x, hto_cut]
    have hfe := congrArg Subtype.val (φ.leaf_eq x)
    simp only [Equiv.refl_apply, cutReticulatedCherry_leaf_val] at hfe
    exact hfe
  have hgp_eq : toFun (N₁.parent (N₁.leafParent a)) = N₂.parent (N₂.leafParent a) := by
    have h1 := cutReticulatedCherry_leafParent_a_val N₁ hr₁
    have h2 := cutReticulatedCherry_leafParent_a_val N₂ hr₂
    have hφ := congrArg Subtype.val (φ.leafParent_eq a)
    simp only [Equiv.refl_apply] at hφ
    rw [← hto_cut ((cutReticulatedCherry N₁ hr₁).leafParent a), h1] at hφ
    exact hφ.trans h2
  have hpb_eq : toFun (N₁.leafParent b) = N₂.leafParent b := by
    have h1 := cutReticulatedCherry_leafParent_ne_val N₁ hr₁ hr₁'.1.symm (fun h ↦ absurd h hne₁)
    have h2 := cutReticulatedCherry_leafParent_ne_val N₂ hr₂ hr₂'.1.symm (fun h ↦ absurd h hne₂)
    have hφ := congrArg Subtype.val (φ.leafParent_eq b)
    simp only [Equiv.refl_apply] at hφ
    rw [← hto_cut ((cutReticulatedCherry N₁ hr₁).leafParent b), h1] at hφ
    exact hφ.trans h2
  have ht1 := hr₁.parent_a_isTreeVertex
  have ht2 := hr₂.parent_a_isTreeVertex
  refine ⟨{ toIso := { toEquiv := vEquiv, map_rel_iff' := fun {u v} ↦ ?_ }, leaf_eq := ?_ }⟩
  · change N₂.digraph.Adj (toFun u) (toFun v) ↔ N₁.digraph.Adj u v
    by_cases hu_a : u = N₁.leafParent a
    · subst hu_a; rw [hto_a, hr₁.adj_parent_a_iff v, hr₂.adj_parent_a_iff (toFun v)]
      have ha_iff : toFun v = N₂.leaf a ↔ v = N₁.leaf a := hleaf_eq a ▸ vEquiv.injective.eq_iff
      have hb_iff : toFun v = N₂.leafParent b ↔ v = N₁.leafParent b :=
        hpb_eq ▸ vEquiv.injective.eq_iff
      rw [ha_iff, hb_iff]
    · by_cases hv_a : v = N₁.leafParent a
      · subst hv_a; rw [hto_a]
        rw [N₁.adj_iff_eq_parent ((N₁.isTreeVertex_iff).mp ht1).1,
          N₂.adj_iff_eq_parent ((N₂.isTreeVertex_iff).mp ht2).1]
        exact hgp_eq ▸ vEquiv.injective.eq_iff
      · let u' : CutCherryVerts N₁ a b := ⟨u, hu_a, fun h ↦ absurd h hne₁⟩
        let v' : CutCherryVerts N₁ a b := ⟨v, hv_a, fun h ↦ absurd h hne₁⟩
        rw [hto_cut u', hto_cut v']
        have hmap := @RelIso.map_rel_iff _ _ _ _ φ.toIso u' v'
        change (cutReticulatedCherry N₂ hr₂).digraph.Adj (φ.toIso u') (φ.toIso v') ↔
          (cutReticulatedCherry N₁ hr₁).digraph.Adj u' v' at hmap
        rw [cutReticulatedCherry_adj_iff, cutReticulatedCherry_adj_iff] at hmap
        have hB1 : (((φ.toIso u').1 = N₂.parent (N₂.leafParent a) ∧
                (φ.toIso v').1 = N₂.leaf a) ∨
              ∃ h2 : N₂.digraph.inDegree (N₂.leafParent b) = 2,
                (φ.toIso u').1 = cutCherryOtherParent N₂ hr₂ h2 ∧
                (φ.toIso v').1 = N₂.leaf b) ↔
            ((u'.1 = N₁.parent (N₁.leafParent a) ∧ v'.1 = N₁.leaf a) ∨
              ∃ h1 : N₁.digraph.inDegree (N₁.leafParent b) = 2,
                u'.1 = cutCherryOtherParent N₁ hr₁ h1 ∧ v'.1 = N₁.leaf b) := by
          simp only [hne₁, hne₂, IsEmpty.exists_iff, or_false]
          have hugp : (φ.toIso u').1 = N₂.parent (N₂.leafParent a) ↔
              u'.1 = N₁.parent (N₁.leafParent a) := by
            rw [← hto_cut u', ← hgp_eq]; exact vEquiv.injective.eq_iff
          have hva : (φ.toIso v').1 = N₂.leaf a ↔ v'.1 = N₁.leaf a := by
            rw [← hto_cut v', ← hleaf_eq a]; exact vEquiv.injective.eq_iff
          exact and_congr hugp hva
        have hno1 : ¬ (N₁.digraph.Adj u'.1 v'.1 ∧
            ((u'.1 = N₁.parent (N₁.leafParent a) ∧ v'.1 = N₁.leaf a) ∨
              ∃ h1 : N₁.digraph.inDegree (N₁.leafParent b) = 2,
                u'.1 = cutCherryOtherParent N₁ hr₁ h1 ∧ v'.1 = N₁.leaf b)) := by
          rintro ⟨hadj, ⟨rfl, rfl⟩ | ⟨h1, _⟩⟩
          · exact not_adj_grandparent_leaf_ret hr₁ hadj
          · exact hne₁ h1
        have hno2 : ¬ (N₂.digraph.Adj (φ.toIso u').1 (φ.toIso v').1 ∧
            (((φ.toIso u').1 = N₂.parent (N₂.leafParent a) ∧ (φ.toIso v').1 = N₂.leaf a) ∨
              ∃ h2 : N₂.digraph.inDegree (N₂.leafParent b) = 2,
                (φ.toIso u').1 = cutCherryOtherParent N₂ hr₂ h2 ∧
                (φ.toIso v').1 = N₂.leaf b)) := by
          rintro ⟨hadj, ⟨hu2, hv2⟩ | ⟨h2, _⟩⟩
          · rw [hu2, hv2] at hadj; exact not_adj_grandparent_leaf_ret hr₂ hadj
          · exact hne₂ h2
        exact adj_iff_of_or_congr hmap hB1 hno2 hno1
  · exact hleaf_eq

end IsoLifting

section InDegMatchedProfile

/-- Two phylogenetic networks on `X` have the same in-degree-matched ancestral profile if there is
a bijection between their non-leaf vertex sets matching every leaf's ancestral vector and every
non-leaf vertex's in-degree. -/
def SameAncestralProfileInDeg {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : PhylogeneticNetwork X V₁) (N₂ : PhylogeneticNetwork X V₂) : Prop :=
  ∃ π : N₁.NonLeaf ≃ N₂.NonLeaf,
    (∀ (v : N₁.NonLeaf) (x : X), N₂.ancestralVec x (π v) = N₁.ancestralVec x v) ∧
    (∀ v : N₁.NonLeaf, N₂.digraph.inDegree (π v).1 = N₁.digraph.inDegree v.1)

theorem sameAncestralProfileInDeg_iff {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : PhylogeneticNetwork X V₁) (N₂ : PhylogeneticNetwork X V₂) :
    SameAncestralProfileInDeg N₁ N₂ ↔
      ∃ π : N₁.NonLeaf ≃ N₂.NonLeaf,
        (∀ (v : N₁.NonLeaf) (x : X), N₂.ancestralVec x (π v) = N₁.ancestralVec x v) ∧
        (∀ v : N₁.NonLeaf, N₂.digraph.inDegree (π v).1 = N₁.digraph.inDegree v.1) := .rfl

theorem SameAncestralProfileInDeg.sameAncestralProfile {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    (h : SameAncestralProfileInDeg N₁ N₂) : SameAncestralProfile N₁ N₂ := by
  rw [sameAncestralProfile_iff]
  let ⟨π, hvec, _⟩ := h
  exact ⟨π, hvec⟩

@[simp] theorem sameAncestralProfileInDeg_refl {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) : SameAncestralProfileInDeg N N :=
  ⟨Equiv.refl _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem sameAncestralProfileInDeg_symm {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    (h : SameAncestralProfileInDeg N₁ N₂) : SameAncestralProfileInDeg N₂ N₁ := by
  rcases h with ⟨π, hvec, hdeg⟩
  refine ⟨π.symm, fun w x ↦ ?_, fun w ↦ ?_⟩
  · have := hvec (π.symm w) x
    simpa using this.symm
  · have := hdeg (π.symm w)
    simpa using this.symm

theorem sameAncestralProfileInDeg_trans {X V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    {N₃ : PhylogeneticNetwork X V₃}
    (h₁ : SameAncestralProfileInDeg N₁ N₂) (h₂ : SameAncestralProfileInDeg N₂ N₃) :
    SameAncestralProfileInDeg N₁ N₃ := by
  rcases h₁ with ⟨π₁, hv₁, hd₁⟩
  rcases h₂ with ⟨π₂, hv₂, hd₂⟩
  exact ⟨π₁.trans π₂, fun v x ↦ (hv₂ (π₁ v) x).trans (hv₁ v x),
    fun v ↦ (hd₂ (π₁ v)).trans (hd₁ v)⟩

theorem sameAncestralProfileInDeg_of_isomorphic {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    (hiso : Isomorphic N₁ N₂) : SameAncestralProfileInDeg N₁ N₂ := by
  rw [isomorphic_iff] at hiso
  rcases hiso with ⟨φ⟩
  refine ⟨⟨fun v ↦ ⟨φ.toIso v.1, fun hmem ↦ v.2 ((φ.mem_range_leaf_iff v.1).mp hmem)⟩,
    fun w ↦ ⟨φ.toIso.symm w.1, fun hmem ↦ w.2 ?_⟩,
    fun v ↦ Subtype.ext (φ.toIso.symm_apply_apply v.1),
    fun w ↦ Subtype.ext (φ.toIso.apply_symm_apply w.1)⟩, fun v x ↦ ?_, fun v ↦ ?_⟩
  · have := (φ.mem_range_leaf_iff (φ.toIso.symm w.1)).mpr hmem
    simpa using this
  · rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply]
    have hx := φ.leaf_eq x
    simp only [Equiv.refl_apply] at hx
    rw [← hx]
    exact pathCount_iso N₁.acyclic N₂.acyclic φ.toIso v.1 (N₁.leaf x)
  · exact φ.inDegree_eq v.1

end InDegMatchedProfile

section LeafParentUniquenessAndProfileLift

private lemma pathCount_leaf_eq_one {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) (x : X) :
    pathCount N.acyclic (N.leaf x) (N.leaf x) = 1 :=
  pathCount_self N.acyclic (N.leaf x)

private lemma pathCount_leaf_ne_zero {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) {y x : X} (hyx : y ≠ x) :
    pathCount N.acyclic (N.leaf y) (N.leaf x) = 0 := by
  refine pathCount_eq_zero_of_not_reflTransGen _ fun hr ↦ ?_
  rcases ReflTransGen.cases_head hr with heq | ⟨z, hyz, _⟩
  · exact hyx (N.leaf.injective heq)
  · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree y) z hyz

private lemma ancestralVec_leafParent_cherry_mem {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b)
    {x : X} (hx : x = a ∨ x = b) :
    N.ancestralVec x
      ⟨N.leafParent a, N.leafParent_notMem_range_leaf ((N.isCherry_iff).mp hc).2.1 a⟩ = 1 := by
  classical
  have hc' := (N.isCherry_iff).mp hc
  have hpa := N.leafParent_notMem_range_leaf hc'.2.1 a
  rw [PhylogeneticNetwork.ancestralVec_apply,
    pathCount_rec N.acyclic (fun h ↦ hpa ⟨x, h.symm⟩)]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent a) u) =
      {N.leaf a, N.leaf b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact hc.adj_parent_iff u
  rw [hchildren, Finset.sum_pair (fun h ↦ hc'.1 (N.leaf.injective h))]
  rcases hx with rfl | rfl
  · rw [pathCount_leaf_eq_one, pathCount_leaf_ne_zero N hc'.1.symm]
  · rw [pathCount_leaf_ne_zero N hc'.1, pathCount_leaf_eq_one]

private lemma ancestralVec_leafParent_cherry_notMem {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b)
    {x : X} (hxa : x ≠ a) (hxb : x ≠ b) :
    N.ancestralVec x
      ⟨N.leafParent a, N.leafParent_notMem_range_leaf ((N.isCherry_iff).mp hc).2.1 a⟩ = 0 := by
  classical
  have hc' := (N.isCherry_iff).mp hc
  have hpa := N.leafParent_notMem_range_leaf hc'.2.1 a
  rw [PhylogeneticNetwork.ancestralVec_apply,
    pathCount_rec N.acyclic (fun h ↦ hpa ⟨x, h.symm⟩)]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent a) u) =
      {N.leaf a, N.leaf b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact hc.adj_parent_iff u
  rw [hchildren, Finset.sum_pair (fun h ↦ hc'.1 (N.leaf.injective h)),
    pathCount_leaf_ne_zero N hxa.symm, pathCount_leaf_ne_zero N hxb.symm]

private lemma ancestralVec_leafParent_b_ret_eq {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b) :
    N.ancestralVec b ⟨N.leafParent b,
      N.leafParent_notMem_range_leaf ((N.isReticulatedCherry_iff).mp hr).2.1 b⟩ = 1 := by
  classical
  have hr' := (N.isReticulatedCherry_iff).mp hr
  have hpb := N.leafParent_notMem_range_leaf hr'.2.1 b
  rw [PhylogeneticNetwork.ancestralVec_apply,
    pathCount_rec N.acyclic (fun h ↦ hpb ⟨b, h.symm⟩)]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent b) u) =
      {N.leaf b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact adj_parent_b_iff_ret hr u
  rw [hchildren, Finset.sum_singleton, pathCount_leaf_eq_one]

private lemma ancestralVec_leafParent_b_ret_ne {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    {x : X} (hxb : x ≠ b) :
    N.ancestralVec x ⟨N.leafParent b,
      N.leafParent_notMem_range_leaf ((N.isReticulatedCherry_iff).mp hr).2.1 b⟩ = 0 := by
  classical
  have hr' := (N.isReticulatedCherry_iff).mp hr
  have hpb := N.leafParent_notMem_range_leaf hr'.2.1 b
  rw [PhylogeneticNetwork.ancestralVec_apply,
    pathCount_rec N.acyclic (fun h ↦ hpb ⟨x, h.symm⟩)]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent b) u) =
      {N.leaf b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact adj_parent_b_iff_ret hr u
  rw [hchildren, Finset.sum_singleton, pathCount_leaf_ne_zero N hxb.symm]

private lemma ancestralVec_leafParent_a_ret_mem {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    {x : X} (hx : x = a ∨ x = b) :
    N.ancestralVec x ⟨N.leafParent a,
      N.leafParent_notMem_range_leaf ((N.isReticulatedCherry_iff).mp hr).2.1 a⟩ = 1 := by
  classical
  have hr' := (N.isReticulatedCherry_iff).mp hr
  have hpa := N.leafParent_notMem_range_leaf hr'.2.1 a
  have hpb := N.leafParent_notMem_range_leaf hr'.2.1 b
  rw [PhylogeneticNetwork.ancestralVec_apply,
    pathCount_rec N.acyclic (fun h ↦ hpa ⟨x, h.symm⟩)]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent a) u) =
      {N.leaf a, N.leafParent b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact hr.adj_parent_a_iff u
  rw [hchildren, Finset.sum_pair (fun h ↦ hpb ⟨a, h⟩)]
  rcases hx with rfl | rfl
  · have hb0 := ancestralVec_leafParent_b_ret_ne hr hr'.1
    rw [PhylogeneticNetwork.ancestralVec_apply] at hb0
    rw [pathCount_leaf_eq_one, hb0]
  · have hb1 := ancestralVec_leafParent_b_ret_eq hr
    rw [PhylogeneticNetwork.ancestralVec_apply] at hb1
    rw [pathCount_leaf_ne_zero N hr'.1, hb1]

private lemma ancestralVec_leafParent_a_ret_notMem {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    {x : X} (hxa : x ≠ a) (hxb : x ≠ b) :
    N.ancestralVec x ⟨N.leafParent a,
      N.leafParent_notMem_range_leaf ((N.isReticulatedCherry_iff).mp hr).2.1 a⟩ = 0 := by
  classical
  have hr' := (N.isReticulatedCherry_iff).mp hr
  have hpa := N.leafParent_notMem_range_leaf hr'.2.1 a
  have hpb := N.leafParent_notMem_range_leaf hr'.2.1 b
  rw [PhylogeneticNetwork.ancestralVec_apply,
    pathCount_rec N.acyclic (fun h ↦ hpa ⟨x, h.symm⟩)]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent a) u) =
      {N.leaf a, N.leafParent b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact hr.adj_parent_a_iff u
  rw [hchildren, Finset.sum_pair (fun h ↦ hpb ⟨a, h⟩)]
  have hb0 := ancestralVec_leafParent_b_ret_ne hr hxb
  rw [PhylogeneticNetwork.ancestralVec_apply] at hb0
  rw [pathCount_leaf_ne_zero N hxa.symm, hb0]

private lemma eq_leafParent_of_ancestralVec_pair_of_inDeg_le_one {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} (hcard : 1 < Fintype.card V) {a b : X}
    (hpb : ReflTransGen N.digraph.Adj (N.leafParent a) (N.leaf b))
    {v : N.NonLeaf} (hin : N.digraph.inDegree v.1 ≤ 1)
    (hva : N.ancestralVec a v = 1) (hvb : N.ancestralVec b v = 1)
    (hv0 : ∀ x : X, x ≠ a → x ≠ b → N.ancestralVec x v = 0) :
    v.1 = N.leafParent a := by
  classical
  have hva_pos : 0 < pathCount N.acyclic v.1 (N.leaf a) := by
    rw [← PhylogeneticNetwork.ancestralVec_apply, hva]; omega
  have hv_la : ReflTransGen N.digraph.Adj v.1 (N.leaf a) :=
    (pathCount_pos_iff_reflTransGen N.acyclic v.1 (N.leaf a)).mp hva_pos
  have hv_pa : ReflTransGen N.digraph.Adj v.1 (N.leafParent a) := by
    rcases ReflTransGen.cases_tail hv_la with heq | ⟨u, hvu, hua⟩
    · exact False.elim (v.2 ⟨a, heq⟩)
    · rw [(N.adj_leaf_iff hcard).mp hua] at hvu
      exact hvu
  by_contra hne
  rcases ReflTransGen.cases_head hv_pa with heq | ⟨c, hvc, hcp⟩
  · exact hne heq
  · have hnret : ¬ N.IsReticulation v.1 := fun hr ↦ by
      have h2 := ((N.isReticulation_iff).mp hr).1
      omega
    have hout : N.digraph.outDegree v.1 = 2 := N.outDegree_eq_two_of_nonLeaf_not_ret v.2 hnret
    let c₂ := N.otherChild v.1 c
    have hc₂_ne : c₂ ≠ c := N.otherChild_ne hout hvc
    have hc₂_adj : N.digraph.Adj v.1 c₂ := N.otherChild_adj hout hvc
    obtain ⟨y, hy⟩ := N.exists_leaf_reflTransGen c₂
    by_cases hyab : y = a ∨ y = b
    · have hcy : ReflTransGen N.digraph.Adj c (N.leaf y) := by
        rcases hyab with rfl | rfl
        · exact hcp.tail (N.leafParent_adj hcard y)
        · exact hcp.trans hpb
      have hpc1 : 0 < pathCount N.acyclic c (N.leaf y) :=
        (pathCount_pos_iff_reflTransGen N.acyclic c (N.leaf y)).mpr hcy
      have hpc2 : 0 < pathCount N.acyclic c₂ (N.leaf y) :=
        (pathCount_pos_iff_reflTransGen N.acyclic c₂ (N.leaf y)).mpr hy
      have hv_ne : v.1 ≠ N.leaf y := fun h ↦ v.2 ⟨y, h.symm⟩
      have hrec := pathCount_rec N.acyclic hv_ne
      have hsub : ({c, c₂} : Finset V) ⊆
          Finset.univ.filter (fun w : V ↦ N.digraph.Adj v.1 w) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hw with rfl | rfl <;> assumption
      have hp : pathCount N.acyclic c (N.leaf y) + pathCount N.acyclic c₂ (N.leaf y) =
          ∑ w ∈ ({c, c₂} : Finset V), pathCount N.acyclic w (N.leaf y) := by
        rw [Finset.sum_pair hc₂_ne.symm]
      have hsum : pathCount N.acyclic c (N.leaf y) + pathCount N.acyclic c₂ (N.leaf y) ≤
          pathCount N.acyclic v.1 (N.leaf y) := by
        rw [hp, hrec]
        exact Finset.sum_le_sum_of_subset hsub
      have hvy : pathCount N.acyclic v.1 (N.leaf y) = 1 := by
        rw [← PhylogeneticNetwork.ancestralVec_apply]
        rcases hyab with rfl | rfl <;> assumption
      omega
    · have hy_ne_a : y ≠ a := fun h ↦ hyab (Or.inl h)
      have hy_ne_b : y ≠ b := fun h ↦ hyab (Or.inr h)
      have hvy_pos : 0 < pathCount N.acyclic v.1 (N.leaf y) :=
        (pathCount_pos_iff_reflTransGen N.acyclic v.1 (N.leaf y)).mpr (ReflTransGen.head hc₂_adj hy)
      have hvy0 : pathCount N.acyclic v.1 (N.leaf y) = 0 := by
        rw [← PhylogeneticNetwork.ancestralVec_apply]
        exact hv0 y hy_ne_a hy_ne_b
      omega

/-- In a cherry `{a, b}`, any non-leaf vertex `v` with `inDegree v ≤ 1` whose ancestral vector
matches that of `leafParent a` must equal `leafParent a`. -/
theorem eq_leafParent_of_ancestralVec_eq_cherry {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b)
    {v : N.NonLeaf} (hin : N.digraph.inDegree v.1 ≤ 1)
    (heq : ∀ x : X, N.ancestralVec x v =
      N.ancestralVec x ⟨N.leafParent a,
        N.leafParent_notMem_range_leaf ((N.isCherry_iff).mp hc).2.1 a⟩) :
    v.1 = N.leafParent a := by
  have hc' := (N.isCherry_iff).mp hc
  refine eq_leafParent_of_ancestralVec_pair_of_inDeg_le_one hc'.2.1
    (ReflTransGen.single (hc'.2.2 ▸ N.leafParent_adj hc'.2.1 b)) hin ?_ ?_ ?_
  · exact (heq a).trans (ancestralVec_leafParent_cherry_mem hc (.inl rfl))
  · exact (heq b).trans (ancestralVec_leafParent_cherry_mem hc (.inr rfl))
  · intro x hxa hxb
    exact (heq x).trans (ancestralVec_leafParent_cherry_notMem hc hxa hxb)

/-- In a reticulated cherry `(a, b)`, any non-leaf vertex `v` with `inDegree v ≤ 1` whose ancestral
vector matches that of `leafParent a` must equal `leafParent a`. -/
theorem eq_leafParent_of_ancestralVec_eq_retCherry {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    {v : N.NonLeaf} (hin : N.digraph.inDegree v.1 ≤ 1)
    (heq : ∀ x : X, N.ancestralVec x v =
      N.ancestralVec x ⟨N.leafParent a,
        N.leafParent_notMem_range_leaf ((N.isReticulatedCherry_iff).mp hr).2.1 a⟩) :
    v.1 = N.leafParent a := by
  have hr' := (N.isReticulatedCherry_iff).mp hr
  refine eq_leafParent_of_ancestralVec_pair_of_inDeg_le_one hr'.2.1
    (ReflTransGen.head hr'.2.2.2 (ReflTransGen.single (N.leafParent_adj hr'.2.1 b))) hin ?_ ?_ ?_
  · exact (heq a).trans (ancestralVec_leafParent_a_ret_mem hr (.inl rfl))
  · exact (heq b).trans (ancestralVec_leafParent_a_ret_mem hr (.inr rfl))
  · intro x hxa hxb
    exact (heq x).trans (ancestralVec_leafParent_a_ret_notMem hr hxa hxb)

/-- In a reticulated cherry `(a, b)` where `b` has no reticulation grandparents, any non-leaf
vertex `v` whose ancestral vector matches that of `leafParent b` must equal `leafParent b`. -/
theorem eq_leafParent_b_of_ancestralVec_eq_retCherry {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hnret : ∀ g : V, N.digraph.Adj g (N.leafParent b) → ¬ N.IsReticulation g)
    {v : N.NonLeaf}
    (heq : ∀ x : X, N.ancestralVec x v =
      N.ancestralVec x ⟨N.leafParent b,
        N.leafParent_notMem_range_leaf ((N.isReticulatedCherry_iff).mp hr).2.1 b⟩) :
    v.1 = N.leafParent b := by
  have hr' := (N.isReticulatedCherry_iff).mp hr
  obtain ⟨_, _, hncard⟩ := (N.lem_new_repaired hr'.2.1 hr'.1).mp ⟨hr, hnret⟩
  obtain ⟨w₀, hw₀⟩ := Set.ncard_eq_one.mp hncard
  let pb : N.NonLeaf := ⟨N.leafParent b, N.leafParent_notMem_range_leaf hr'.2.1 b⟩
  have hmem : ∀ u : N.NonLeaf, (∀ x : X, N.ancestralVec x u = N.ancestralVec x pb) → u = w₀ := by
    intro u hu
    have hu_in : u ∈ N.ancestorSet b \ ⋃ x ∈ {x : X | x ≠ b}, N.ancestorSet x := by
      simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists,
        not_and, PhylogeneticNetwork.mem_ancestorSet_iff_ancestralVec_pos]
      refine ⟨?_, fun x hxb hpos ↦ ?_⟩
      · rw [hu b, ancestralVec_leafParent_b_ret_eq hr]; omega
      · rw [hu x, ancestralVec_leafParent_b_ret_ne hr hxb] at hpos; omega
    rw [hw₀, Set.mem_singleton_iff] at hu_in
    exact hu_in
  exact congrArg Subtype.val ((hmem v heq).trans (hmem pb (fun _ ↦ rfl)).symm)

private lemma inDeg_le_one_of_cherry_parent {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b) :
    N.digraph.inDegree (N.leafParent b) ≤ 1 := by
  have hc' := (N.isCherry_iff).mp hc
  rw [← hc'.2.2]
  rcases hc.parent_root_or_tree with hroot | htree
  · rw [hroot, N.root_inDegree]; omega
  · rw [((N.isTreeVertex_iff).mp htree).1]

private noncomputable def rcNonLeafEquiv {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b) :
    let _inst : Fintype (ReduceCherryVerts N b) := by classical exact inferInstance
    {v : N.NonLeaf // v.1 ≠ N.leafParent b} ≃ (reduceCherry N hc).NonLeaf :=
  { toFun := fun v ↦
      ⟨⟨v.1.1, fun hb ↦ v.1.2 ⟨b, hb.symm⟩, v.2⟩, by
        rintro ⟨x, hx⟩
        exact v.1.2 ⟨x.1, (reduceCherry_leaf_val N hc x).symm.trans (congrArg Subtype.val hx)⟩⟩
    invFun := fun w ↦
      ⟨⟨w.1.1, by
        rintro ⟨x, hx⟩
        by_cases hxb : x = b
        · exact w.1.2.1 (hx.symm.trans (congrArg N.leaf hxb))
        · exact w.2 ⟨⟨x, hxb⟩, Subtype.ext (by rw [reduceCherry_leaf_val]; exact hx)⟩⟩,
        w.1.2.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

private noncomputable def cutNonLeafEquivTypeI {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    {v : N.NonLeaf // v.1 ≠ N.leafParent a ∧ v.1 ≠ N.leafParent b} ≃
      (cutReticulatedCherry N hr).NonLeaf :=
  { toFun := fun v ↦
      ⟨⟨v.1.1, v.2.1, fun _ ↦ v.2.2⟩, by
        rintro ⟨x, hx⟩
        exact v.1.2 ⟨x, (cutReticulatedCherry_leaf_val N hr x).symm.trans
          (congrArg Subtype.val hx)⟩⟩
    invFun := fun w ↦
      ⟨⟨w.1.1, by
        rintro ⟨x, hx⟩
        exact w.2 ⟨x, Subtype.ext (by rw [cutReticulatedCherry_leaf_val]; exact hx)⟩⟩,
        ⟨w.1.2.1, w.1.2.2 hin2⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

private noncomputable def cutNonLeafEquivTypeII {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hne2 : N.digraph.inDegree (N.leafParent b) ≠ 2) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    {v : N.NonLeaf // v.1 ≠ N.leafParent a} ≃ (cutReticulatedCherry N hr).NonLeaf :=
  { toFun := fun v ↦
      ⟨⟨v.1.1, v.2, fun h ↦ absurd h hne2⟩, by
        rintro ⟨x, hx⟩
        exact v.1.2 ⟨x, (cutReticulatedCherry_leaf_val N hr x).symm.trans
          (congrArg Subtype.val hx)⟩⟩
    invFun := fun w ↦
      ⟨⟨w.1.1, by
        rintro ⟨x, hx⟩
        exact w.2 ⟨x, Subtype.ext (by rw [cutReticulatedCherry_leaf_val]; exact hx)⟩⟩,
        w.1.2.1⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- Lift `SameAncestralProfileInDeg` across single-cherry reduction `reduceCherry`. -/
theorem sameAncestralProfileInDeg_reduceCherry {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂} {a b : X}
    (hc₁ : N₁.IsCherry a b) (hc₂ : N₂.IsCherry a b)
    (hprof : SameAncestralProfileInDeg N₁ N₂) :
    @SameAncestralProfileInDeg (EraseLeaf X b) (ReduceCherryVerts N₁ b) (ReduceCherryVerts N₂ b)
      (by classical exact inferInstance) (by classical exact inferInstance)
      (reduceCherry N₁ hc₁) (reduceCherry N₂ hc₂) := by
  classical
  rcases hprof with ⟨π, hvec, hdeg⟩
  have hc₁' := (N₁.isCherry_iff).mp hc₁
  have hc₂' := (N₂.isCherry_iff).mp hc₂
  let p₁ : N₁.NonLeaf := ⟨N₁.leafParent b, N₁.leafParent_notMem_range_leaf hc₁'.2.1 b⟩
  let p₂ : N₂.NonLeaf := ⟨N₂.leafParent b, N₂.leafParent_notMem_range_leaf hc₂'.2.1 b⟩
  have hpi_p : π p₁ = p₂ := by
    apply Subtype.ext
    change (π p₁).1 = N₂.leafParent b
    rw [← hc₂'.2.2]
    refine eq_leafParent_of_ancestralVec_eq_cherry hc₂ ?_ fun x ↦ ?_
    · rw [hdeg p₁]; exact inDeg_le_one_of_cherry_parent hc₁
    · rw [hvec p₁ x]
      have hp1_eq : (⟨N₁.leafParent a, N₁.leafParent_notMem_range_leaf hc₁'.2.1 a⟩ : N₁.NonLeaf) =
          p₁ := Subtype.ext hc₁'.2.2
      rw [← hp1_eq]
      by_cases hxa : x = a
      · subst hxa
        rw [ancestralVec_leafParent_cherry_mem hc₁ (.inl rfl),
          ancestralVec_leafParent_cherry_mem hc₂ (.inl rfl)]
      · by_cases hxb : x = b
        · subst hxb
          rw [ancestralVec_leafParent_cherry_mem hc₁ (.inr rfl),
            ancestralVec_leafParent_cherry_mem hc₂ (.inr rfl)]
        · rw [ancestralVec_leafParent_cherry_notMem hc₁ hxa hxb,
            ancestralVec_leafParent_cherry_notMem hc₂ hxa hxb]
  let e_mid : {v : N₁.NonLeaf // v.1 ≠ N₁.leafParent b} ≃
      {w : N₂.NonLeaf // w.1 ≠ N₂.leafParent b} :=
    { toFun := fun v ↦ ⟨π v.1, fun heq ↦ v.2 (congrArg Subtype.val
        (π.injective ((Subtype.ext heq).trans hpi_p.symm)))⟩
      invFun := fun w ↦ ⟨π.symm w.1, fun heq ↦ w.2 (congrArg Subtype.val
        ((π.apply_symm_apply w.1).symm.trans ((congrArg π (Subtype.ext heq)).trans hpi_p)))⟩
      left_inv := fun v ↦ Subtype.ext (π.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (π.apply_symm_apply w.1) }
  let π' := (rcNonLeafEquiv hc₁).symm.trans (e_mid.trans (rcNonLeafEquiv hc₂))
  refine ⟨π', fun v x ↦ ?_, fun v ↦ ?_⟩
  · rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply,
      reduceCherry_pathCount_eq N₁ hc₁ v.1 x, reduceCherry_pathCount_eq N₂ hc₂ (π' v).1 x]
    have hmatch := hvec ((rcNonLeafEquiv hc₁).symm v).1 x.1
    rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply] at hmatch
    exact hmatch
  · have hnl₁ : v.1.1 ∉ Set.range N₁.leaf := ((rcNonLeafEquiv hc₁).symm v).1.2
    have hnl₂ : (π' v).1.1 ∉ Set.range N₂.leaf :=
      (π ((rcNonLeafEquiv hc₁).symm v).1).2
    rw [reduceCherry_inDegree_eq_of_notMem_range_leaf N₂ hc₂ (π' v).1 hnl₂,
      reduceCherry_inDegree_eq_of_notMem_range_leaf N₁ hc₁ v.1 hnl₁]
    exact hdeg ((rcNonLeafEquiv hc₁).symm v).1

private lemma pi_leafParent_a_ret_eq {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂} {a b : X}
    (hr₁ : N₁.IsReticulatedCherry a b) (hr₂ : N₂.IsReticulatedCherry a b)
    (π : N₁.NonLeaf ≃ N₂.NonLeaf)
    (hvec : ∀ (v : N₁.NonLeaf) (x : X), N₂.ancestralVec x (π v) = N₁.ancestralVec x v)
    (hdeg : ∀ v : N₁.NonLeaf, N₂.digraph.inDegree (π v).1 = N₁.digraph.inDegree v.1) :
    π ⟨N₁.leafParent a,
        N₁.leafParent_notMem_range_leaf ((N₁.isReticulatedCherry_iff).mp hr₁).2.1 a⟩ =
      ⟨N₂.leafParent a,
        N₂.leafParent_notMem_range_leaf ((N₂.isReticulatedCherry_iff).mp hr₂).2.1 a⟩ := by
  have hr₁' := (N₁.isReticulatedCherry_iff).mp hr₁
  let pa₁ : N₁.NonLeaf := ⟨N₁.leafParent a, N₁.leafParent_notMem_range_leaf hr₁'.2.1 a⟩
  apply Subtype.ext
  refine eq_leafParent_of_ancestralVec_eq_retCherry hr₂ ?_ fun x ↦ ?_
  · rw [hdeg pa₁, ((N₁.isTreeVertex_iff).mp hr₁.parent_a_isTreeVertex).1]
  · rw [hvec pa₁ x]
    by_cases hxa : x = a
    · subst hxa
      rw [ancestralVec_leafParent_a_ret_mem hr₁ (.inl rfl),
        ancestralVec_leafParent_a_ret_mem hr₂ (.inl rfl)]
    · by_cases hxb : x = b
      · subst hxb
        rw [ancestralVec_leafParent_a_ret_mem hr₁ (.inr rfl),
          ancestralVec_leafParent_a_ret_mem hr₂ (.inr rfl)]
      · rw [ancestralVec_leafParent_a_ret_notMem hr₁ hxa hxb,
          ancestralVec_leafParent_a_ret_notMem hr₂ hxa hxb]

private lemma pi_leafParent_b_ret_eq {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂} {a b : X}
    (hr₁ : N₁.IsReticulatedCherry a b) (hr₂ : N₂.IsReticulatedCherry a b)
    (hnret₂ : ∀ g : V₂, N₂.digraph.Adj g (N₂.leafParent b) → ¬ N₂.IsReticulation g)
    (π : N₁.NonLeaf ≃ N₂.NonLeaf)
    (hvec : ∀ (v : N₁.NonLeaf) (x : X), N₂.ancestralVec x (π v) = N₁.ancestralVec x v) :
    π ⟨N₁.leafParent b,
        N₁.leafParent_notMem_range_leaf ((N₁.isReticulatedCherry_iff).mp hr₁).2.1 b⟩ =
      ⟨N₂.leafParent b,
        N₂.leafParent_notMem_range_leaf ((N₂.isReticulatedCherry_iff).mp hr₂).2.1 b⟩ := by
  have hr₁' := (N₁.isReticulatedCherry_iff).mp hr₁
  let pb₁ : N₁.NonLeaf := ⟨N₁.leafParent b, N₁.leafParent_notMem_range_leaf hr₁'.2.1 b⟩
  apply Subtype.ext
  refine eq_leafParent_b_of_ancestralVec_eq_retCherry hr₂ hnret₂ fun x ↦ ?_
  rw [hvec pb₁ x]
  by_cases hxb : x = b
  · subst hxb; rw [ancestralVec_leafParent_b_ret_eq hr₁, ancestralVec_leafParent_b_ret_eq hr₂]
  · rw [ancestralVec_leafParent_b_ret_ne hr₁ hxb, ancestralVec_leafParent_b_ret_ne hr₂ hxb]

private lemma inDegree_parent_b_eq_of_sameAncestralProfileInDeg {X V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂} {a b : X}
    (hr₁ : N₁.IsReticulatedCherry a b) (hr₂ : N₂.IsReticulatedCherry a b)
    (hnret₂ : ∀ g : V₂, N₂.digraph.Adj g (N₂.leafParent b) → ¬ N₂.IsReticulation g)
    (hprof : SameAncestralProfileInDeg N₁ N₂) :
    N₂.digraph.inDegree (N₂.leafParent b) = N₁.digraph.inDegree (N₁.leafParent b) := by
  classical
  rcases hprof with ⟨π, hvec, hdeg⟩
  have hpi := pi_leafParent_b_ret_eq hr₁ hr₂ hnret₂ π hvec
  have hdeg_pb := hdeg ⟨N₁.leafParent b,
    N₁.leafParent_notMem_range_leaf ((N₁.isReticulatedCherry_iff).mp hr₁).2.1 b⟩
  exact (congrArg (fun u : N₂.NonLeaf ↦ N₂.digraph.inDegree u.1) hpi).symm.trans hdeg_pb

private lemma cutReticulatedCherry_ancestralVec_eq {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂} {a b : X}
    (hr₁ : N₁.IsReticulatedCherry a b) (hr₂ : N₂.IsReticulatedCherry a b)
    (v : @PhylogeneticNetwork.NonLeaf X (CutCherryVerts N₁ a b)
      (by classical exact inferInstance) (cutReticulatedCherry N₁ hr₁))
    (w : @PhylogeneticNetwork.NonLeaf X (CutCherryVerts N₂ a b)
      (by classical exact inferInstance) (cutReticulatedCherry N₂ hr₂))
    (hv_nl₁ : v.1.1 ∉ Set.range N₁.leaf) (hw_nl₂ : w.1.1 ∉ Set.range N₂.leaf)
    (hmatch : ∀ y : X, N₂.ancestralVec y ⟨w.1.1, hw_nl₂⟩ = N₁.ancestralVec y ⟨v.1.1, hv_nl₁⟩)
    (x : X) :
    @PhylogeneticNetwork.ancestralVec X (CutCherryVerts N₂ a b)
        (by classical exact inferInstance) (cutReticulatedCherry N₂ hr₂) x w =
      @PhylogeneticNetwork.ancestralVec X (CutCherryVerts N₁ a b)
        (by classical exact inferInstance) (cutReticulatedCherry N₁ hr₁) x v := by
  classical
  rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply]
  by_cases hxb : x = b
  · subst hxb
    have hpc₁ := cutReticulatedCherry_pathCount_b_of_notMem_range_leaf N₁ hr₁ v.1 hv_nl₁
    have hpc₂ := cutReticulatedCherry_pathCount_b_of_notMem_range_leaf N₂ hr₂ w.1 hw_nl₂
    have hma := hmatch a; have hmb := hmatch x
    rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply] at hma hmb
    change pathCount N₂.acyclic w.1.1 (N₂.leaf a) = pathCount N₁.acyclic v.1.1 (N₁.leaf a) at hma
    change pathCount N₂.acyclic w.1.1 (N₂.leaf x) = pathCount N₁.acyclic v.1.1 (N₁.leaf x) at hmb
    omega
  · rw [cutReticulatedCherry_pathCount_ne N₁ hr₁ v.1 hxb,
      cutReticulatedCherry_pathCount_ne N₂ hr₂ w.1 hxb]
    have hmx := hmatch x
    rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply] at hmx
    exact hmx

/-- Lift `SameAncestralProfileInDeg` across a Type-I reticulated-cherry cut
(`inDegree (leafParent b) = 2`). -/
theorem sameAncestralProfileInDeg_cutReticulatedCherry_typeI {X V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂} {a b : X}
    (hr₁ : N₁.IsReticulatedCherry a b) (hr₂ : N₂.IsReticulatedCherry a b)
    (hnret₂ : ∀ g : V₂, N₂.digraph.Adj g (N₂.leafParent b) → ¬ N₂.IsReticulation g)
    (hin₁ : N₁.digraph.inDegree (N₁.leafParent b) = 2)
    (hin₂ : N₂.digraph.inDegree (N₂.leafParent b) = 2)
    (hprof : SameAncestralProfileInDeg N₁ N₂) :
    @SameAncestralProfileInDeg X (CutCherryVerts N₁ a b) (CutCherryVerts N₂ a b)
      (by classical exact inferInstance) (by classical exact inferInstance)
      (cutReticulatedCherry N₁ hr₁) (cutReticulatedCherry N₂ hr₂) := by
  classical
  rcases hprof with ⟨π, hvec, hdeg⟩
  have hpi_a := pi_leafParent_a_ret_eq hr₁ hr₂ π hvec hdeg
  have hpi_b := pi_leafParent_b_ret_eq hr₁ hr₂ hnret₂ π hvec
  let e_mid : {v : N₁.NonLeaf // v.1 ≠ N₁.leafParent a ∧ v.1 ≠ N₁.leafParent b} ≃
      {w : N₂.NonLeaf // w.1 ≠ N₂.leafParent a ∧ w.1 ≠ N₂.leafParent b} :=
    { toFun := fun v ↦ ⟨π v.1,
        fun h ↦ v.2.1 (congrArg Subtype.val (π.injective ((Subtype.ext h).trans hpi_a.symm))),
        fun h ↦ v.2.2 (congrArg Subtype.val (π.injective ((Subtype.ext h).trans hpi_b.symm)))⟩
      invFun := fun w ↦ ⟨π.symm w.1,
        fun h ↦ w.2.1 (congrArg Subtype.val
          ((π.apply_symm_apply w.1).symm.trans ((congrArg π (Subtype.ext h)).trans hpi_a))),
        fun h ↦ w.2.2 (congrArg Subtype.val
          ((π.apply_symm_apply w.1).symm.trans ((congrArg π (Subtype.ext h)).trans hpi_b)))⟩
      left_inv := fun v ↦ Subtype.ext (π.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (π.apply_symm_apply w.1) }
  let π' := (cutNonLeafEquivTypeI hr₁ hin₁).symm.trans (e_mid.trans (cutNonLeafEquivTypeI hr₂ hin₂))
  refine ⟨π', fun v x ↦ ?_, fun v ↦ ?_⟩
  · have hv_nl₁ : v.1.1 ∉ Set.range N₁.leaf := ((cutNonLeafEquivTypeI hr₁ hin₁).symm v).1.2
    have hw_nl₂ : (π' v).1.1 ∉ Set.range N₂.leaf :=
      (π ((cutNonLeafEquivTypeI hr₁ hin₁).symm v).1).2
    exact cutReticulatedCherry_ancestralVec_eq hr₁ hr₂ v (π' v) hv_nl₁ hw_nl₂
      (fun y ↦ hvec ((cutNonLeafEquivTypeI hr₁ hin₁).symm v).1 y) x
  · have hnl₁ : v.1.1 ∉ Set.range N₁.leaf := ((cutNonLeafEquivTypeI hr₁ hin₁).symm v).1.2
    have hnl₂ : (π' v).1.1 ∉ Set.range N₂.leaf :=
      (π ((cutNonLeafEquivTypeI hr₁ hin₁).symm v).1).2
    rw [cutReticulatedCherry_inDegree_eq_of_ne N₂ hr₂ (π' v).1 ((π' v).1.2.2 hin₂) hnl₂,
      cutReticulatedCherry_inDegree_eq_of_ne N₁ hr₁ v.1 (v.1.2.2 hin₁) hnl₁]
    exact hdeg ((cutNonLeafEquivTypeI hr₁ hin₁).symm v).1

/-- Lift `SameAncestralProfileInDeg` across a Type-II reticulated-cherry cut
(`inDegree (leafParent b) ≠ 2`). -/
theorem sameAncestralProfileInDeg_cutReticulatedCherry_typeII {X V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂} {a b : X}
    (hr₁ : N₁.IsReticulatedCherry a b) (hr₂ : N₂.IsReticulatedCherry a b)
    (hnret₂ : ∀ g : V₂, N₂.digraph.Adj g (N₂.leafParent b) → ¬ N₂.IsReticulation g)
    (hne₁ : N₁.digraph.inDegree (N₁.leafParent b) ≠ 2)
    (hne₂ : N₂.digraph.inDegree (N₂.leafParent b) ≠ 2)
    (hprof : SameAncestralProfileInDeg N₁ N₂) :
    @SameAncestralProfileInDeg X (CutCherryVerts N₁ a b) (CutCherryVerts N₂ a b)
      (by classical exact inferInstance) (by classical exact inferInstance)
      (cutReticulatedCherry N₁ hr₁) (cutReticulatedCherry N₂ hr₂) := by
  classical
  rcases hprof with ⟨π, hvec, hdeg⟩
  have hr₁' := (N₁.isReticulatedCherry_iff).mp hr₁
  have hr₂' := (N₂.isReticulatedCherry_iff).mp hr₂
  let pb₁ : N₁.NonLeaf := ⟨N₁.leafParent b, N₁.leafParent_notMem_range_leaf hr₁'.2.1 b⟩
  let pb₂ : N₂.NonLeaf := ⟨N₂.leafParent b, N₂.leafParent_notMem_range_leaf hr₂'.2.1 b⟩
  have hpi_a := pi_leafParent_a_ret_eq hr₁ hr₂ π hvec hdeg
  have hpi_b : π pb₁ = pb₂ := pi_leafParent_b_ret_eq hr₁ hr₂ hnret₂ π hvec
  let e_mid : {v : N₁.NonLeaf // v.1 ≠ N₁.leafParent a} ≃
      {w : N₂.NonLeaf // w.1 ≠ N₂.leafParent a} :=
    { toFun := fun v ↦ ⟨π v.1,
        fun h ↦ v.2 (congrArg Subtype.val (π.injective ((Subtype.ext h).trans hpi_a.symm)))⟩
      invFun := fun w ↦ ⟨π.symm w.1,
        fun h ↦ w.2 (congrArg Subtype.val
          ((π.apply_symm_apply w.1).symm.trans ((congrArg π (Subtype.ext h)).trans hpi_a)))⟩
      left_inv := fun v ↦ Subtype.ext (π.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (π.apply_symm_apply w.1) }
  let π' :=
    (cutNonLeafEquivTypeII hr₁ hne₁).symm.trans (e_mid.trans (cutNonLeafEquivTypeII hr₂ hne₂))
  refine ⟨π', fun v x ↦ ?_, fun v ↦ ?_⟩
  · have hv_nl₁ : v.1.1 ∉ Set.range N₁.leaf := ((cutNonLeafEquivTypeII hr₁ hne₁).symm v).1.2
    have hw_nl₂ : (π' v).1.1 ∉ Set.range N₂.leaf :=
      (π ((cutNonLeafEquivTypeII hr₁ hne₁).symm v).1).2
    exact cutReticulatedCherry_ancestralVec_eq hr₁ hr₂ v (π' v) hv_nl₁ hw_nl₂
      (fun y ↦ hvec ((cutNonLeafEquivTypeII hr₁ hne₁).symm v).1 y) x
  · have hnl₁ : v.1.1 ∉ Set.range N₁.leaf := ((cutNonLeafEquivTypeII hr₁ hne₁).symm v).1.2
    have hnl₂ : (π' v).1.1 ∉ Set.range N₂.leaf :=
      (π ((cutNonLeafEquivTypeII hr₁ hne₁).symm v).1).2
    by_cases hv_pb : v.1.1 = N₁.leafParent b
    · have hw_pb : (π' v).1.1 = N₂.leafParent b := by
        have h1 : ((cutNonLeafEquivTypeII hr₁ hne₁).symm v).1 = pb₁ := Subtype.ext hv_pb
        change (π ((cutNonLeafEquivTypeII hr₁ hne₁).symm v).1).1 = N₂.leafParent b
        rw [h1, hpi_b]
      rw [cutReticulatedCherry_inDegree_parent_b N₂ hr₂ (π' v).1 hw_pb,
        cutReticulatedCherry_inDegree_parent_b N₁ hr₁ v.1 hv_pb]
      have hpb_deg := hdeg pb₁
      change N₂.digraph.inDegree (π pb₁).1 = N₁.digraph.inDegree pb₁.1 at hpb_deg
      rw [hpi_b] at hpb_deg
      rw [hpb_deg]
    · have hw_pb : (π' v).1.1 ≠ N₂.leafParent b := fun h ↦ by
        have h1 : π ((cutNonLeafEquivTypeII hr₁ hne₁).symm v).1 = pb₂ := Subtype.ext h
        exact hv_pb (congrArg Subtype.val (π.injective (h1.trans hpi_b.symm)))
      rw [cutReticulatedCherry_inDegree_eq_of_ne N₂ hr₂ (π' v).1 hw_pb hnl₂,
        cutReticulatedCherry_inDegree_eq_of_ne N₁ hr₁ v.1 hv_pb hnl₁]
      exact hdeg ((cutNonLeafEquivTypeII hr₁ hne₁).symm v).1

end LeafParentUniquenessAndProfileLift

section ReconstructionTheorems

private lemma isomorphic_of_card_one_of_sameAncestralProfile {X V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    (hcard₁ : Fintype.card V₁ = 1) (hprof : SameAncestralProfile N₁ N₂) :
    Isomorphic N₁ N₂ := by
  classical
  let _ : Subsingleton V₁ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let ⟨x₀⟩ := N₁.nonempty_leaves
  have hemp₁ : IsEmpty N₁.NonLeaf := ⟨fun v ↦ v.2 ⟨x₀, Subsingleton.elim _ _⟩⟩
  rw [sameAncestralProfile_iff] at hprof
  rcases hprof with ⟨π, _⟩
  have hemp₂ : IsEmpty N₂.NonLeaf := ⟨fun w ↦ hemp₁.false (π.symm w)⟩
  have hcard₂ : Fintype.card V₂ = 1 := by
    by_contra hne
    have hpos := N₂.card_vertices_pos
    have hgt : 1 < Fintype.card V₂ := by omega
    exact hemp₂.false ⟨N₂.root, N₂.root_notMem_range_leaf_of_one_lt_card hgt⟩
  let _ : Subsingleton V₂ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let vEquiv : V₁ ≃ V₂ :=
    { toFun := fun _ ↦ N₂.leaf x₀
      invFun := fun _ ↦ N₁.leaf x₀
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  rw [isomorphic_iff]
  refine ⟨{ toIso := { toEquiv := vEquiv, map_rel_iff' := fun {u v} ↦ ?_ }, leaf_eq := ?_ }⟩
  · have hu : u = v := Subsingleton.elim u v
    have hvu : vEquiv u = vEquiv v := Subsingleton.elim _ _
    subst hu
    rw [hvu]
    simp only [N₁.acyclic.isLoopless.not_adj_self, N₂.acyclic.isLoopless.not_adj_self]
  · intro x
    exact Subsingleton.elim _ _

private lemma main1_inDegMatched_aux :
    ∀ n : ℕ, ∀ {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [Fintype V₂]
      {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂},
      Fintype.card V₁ = n → N₁.IsStackFree → N₁.IsOrchard →
      SameAncestralProfileInDeg N₁ N₂ → Isomorphic N₁ N₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X V₁ V₂ _ _ N₁ N₂ hcard hsf ho hprof
    classical
    by_cases h1 : Fintype.card V₁ = 1
    · exact isomorphic_of_card_one_of_sameAncestralProfile h1 hprof.sameAncestralProfile
    · have hpos := N₁.card_vertices_pos
      have hgt : 1 < Fintype.card V₁ := by omega
      obtain ⟨a, b, hc₁⟩ | ⟨a, b, hr₁⟩ :=
          (N₁.hasReduciblePair_iff).mp (ho.exists_reduciblePair_of_one_lt_card hgt)
      · have hc₂ : N₂.IsCherry a b :=
          N₁.isCherry_of_sameAncestralProfile hprof.sameAncestralProfile hc₁
        have hprof' := sameAncestralProfileInDeg_reduceCherry hc₁ hc₂ hprof
        have hsf_o := appendix_lemma1_cherry hsf ho hc₁
        have hlt : Fintype.card (ReduceCherryVerts N₁ b) < n :=
          hcard ▸ reduceCherry_card_lt N₁
        have hiso' := @ih _ hlt (EraseLeaf X b) (ReduceCherryVerts N₁ b)
          (ReduceCherryVerts N₂ b) (by classical exact inferInstance)
          (by classical exact inferInstance) (reduceCherry N₁ hc₁) (reduceCherry N₂ hc₂)
          rfl hsf_o.1 hsf_o.2 hprof'
        exact iso_of_reduceCherry_iso hc₁ hc₂ hiso'
      · have hnret₁ : ∀ g : V₁, N₁.digraph.Adj g (N₁.leafParent b) → ¬ N₁.IsReticulation g :=
          fun g hg ↦ (appendix_lemma2_repaired hsf hr₁ g hg).1
        obtain ⟨hr₂, hnret₂⟩ :=
          N₁.isReticulatedCherry_of_sameAncestralProfile hprof.sameAncestralProfile hr₁ hnret₁
        have hdeg_eq := inDegree_parent_b_eq_of_sameAncestralProfileInDeg hr₁ hr₂ hnret₂ hprof
        have hsf_o := appendix_lemma1_cut hsf ho hr₁
        have hlt : Fintype.card (CutCherryVerts N₁ a b) < n :=
          hcard ▸ cutReticulatedCherry_card_lt N₁
        by_cases hin₁ : N₁.digraph.inDegree (N₁.leafParent b) = 2
        · have hin₂ : N₂.digraph.inDegree (N₂.leafParent b) = 2 := hdeg_eq.trans hin₁
          have hprof' :=
            sameAncestralProfileInDeg_cutReticulatedCherry_typeI hr₁ hr₂ hnret₂ hin₁ hin₂ hprof
          have hiso' := @ih _ hlt X (CutCherryVerts N₁ a b) (CutCherryVerts N₂ a b)
            (by classical exact inferInstance) (by classical exact inferInstance)
            (cutReticulatedCherry N₁ hr₁) (cutReticulatedCherry N₂ hr₂)
            rfl hsf_o.1 hsf_o.2 hprof'
          exact iso_of_cutReticulatedCherry_typeI_iso hr₁ hr₂ hin₁ hin₂ hiso'
        · have hne₂ : N₂.digraph.inDegree (N₂.leafParent b) ≠ 2 := by rw [hdeg_eq]; exact hin₁
          have hprof' :=
            sameAncestralProfileInDeg_cutReticulatedCherry_typeII hr₁ hr₂ hnret₂ hin₁ hne₂ hprof
          have hiso' := @ih _ hlt X (CutCherryVerts N₁ a b) (CutCherryVerts N₂ a b)
            (by classical exact inferInstance) (by classical exact inferInstance)
            (cutReticulatedCherry N₁ hr₁) (cutReticulatedCherry N₂ hr₂)
            rfl hsf_o.1 hsf_o.2 hprof'
          exact iso_of_cutReticulatedCherry_typeII_iso hr₁ hr₂ hin₁ hne₂ hiso'

/-- In-degree-matched `Theorem main1` (`orchard2.tex:157-161`): a stack-free orchard network
`N₁` is uniquely determined up to isomorphism among arbitrary phylogenetic networks `N₂` by its
in-degree-matched ancestral profile. -/
theorem main1_inDegMatched {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    (hsf : N₁.IsStackFree) (ho : N₁.IsOrchard)
    (hprof : SameAncestralProfileInDeg N₁ N₂) :
    Isomorphic N₁ N₂ :=
  main1_inDegMatched_aux (Fintype.card V₁) rfl hsf ho hprof

private lemma main1_binary_aux :
    ∀ n : ℕ, ∀ {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [Fintype V₂]
      {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂},
      Fintype.card V₁ = n → N₁.IsBinary → N₁.IsStackFree → N₁.IsOrchard →
      N₂.IsBinary → SameAncestralProfile N₁ N₂ → Isomorphic N₁ N₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X V₁ V₂ _ _ N₁ N₂ hcard hbin₁ hsf ho hbin₂ hprof
    classical
    by_cases h1 : Fintype.card V₁ = 1
    · exact isomorphic_of_card_one_of_sameAncestralProfile h1 hprof
    · have hpos := N₁.card_vertices_pos
      have hgt : 1 < Fintype.card V₁ := by omega
      obtain ⟨a, b, hc₁⟩ | ⟨a, b, hr₁⟩ :=
          (N₁.hasReduciblePair_iff).mp (ho.exists_reduciblePair_of_one_lt_card hgt)
      · have hc₂ : N₂.IsCherry a b := N₁.isCherry_of_sameAncestralProfile hprof hc₁
        have hc₁' := (N₁.isCherry_iff).mp hc₁
        let pb₁ : N₁.NonLeaf := ⟨N₁.leafParent b, N₁.leafParent_notMem_range_leaf hc₁'.2.1 b⟩
        have hpa₁_eq :
            (⟨N₁.leafParent a, N₁.leafParent_notMem_range_leaf hc₁'.2.1 a⟩ : N₁.NonLeaf) =
              pb₁ :=
          Subtype.ext hc₁'.2.2
        have hM₁ :
            @MatchesTuple (EraseLeaf X b) (ReduceCherryVerts N₁ b) N₁.NonLeaf
              (by classical exact inferInstance) (reduceCherry N₁ hc₁)
              (tupleReduce (canonicalTuple N₁) b pb₁) :=
          tuple1_cherry_canonical hc₁
        have hM₂ :
            @MatchesTuple (EraseLeaf X b) (ReduceCherryVerts N₂ b) N₁.NonLeaf
              (by classical exact inferInstance) (reduceCherry N₂ hc₂)
              (tupleReduce (canonicalTuple N₁) b pb₁) :=
          tuple1_cherry hc₂ ((sameAncestralProfile_iff_matchesTuple N₁ N₂).mp hprof)
            (fun _ _ _ ↦ by simp only [canonicalTuple_apply, Option.isSome_some]) (j := pb₁)
            (by
              rw [canonicalTuple_apply, ← hpa₁_eq,
                ancestralVec_leafParent_cherry_mem hc₁ (.inl rfl)])
            (by
              rw [canonicalTuple_apply, ← hpa₁_eq,
                ancestralVec_leafParent_cherry_mem hc₁ (.inr rfl)])
            (fun x hxa hxb ↦ by
              rw [canonicalTuple_apply, ← hpa₁_eq,
                ancestralVec_leafParent_cherry_notMem hc₁ hxa hxb])
        have hprof' :
            @SameAncestralProfile (EraseLeaf X b) (ReduceCherryVerts N₁ b)
              (ReduceCherryVerts N₂ b) (by classical exact inferInstance)
              (by classical exact inferInstance) (reduceCherry N₁ hc₁) (reduceCherry N₂ hc₂) :=
          @MatchesTuple.sameAncestralProfile (EraseLeaf X b) (ReduceCherryVerts N₁ b)
            (ReduceCherryVerts N₂ b) N₁.NonLeaf (by classical exact inferInstance)
            (by classical exact inferInstance) (reduceCherry N₁ hc₁) (reduceCherry N₂ hc₂)
            (tupleReduce (canonicalTuple N₁) b pb₁) hM₁ hM₂
        have hsf_o := appendix_lemma1_cherry hsf ho hc₁
        have hlt : Fintype.card (ReduceCherryVerts N₁ b) < n :=
          hcard ▸ reduceCherry_card_lt N₁
        have hiso' := @ih _ hlt (EraseLeaf X b) (ReduceCherryVerts N₁ b)
          (ReduceCherryVerts N₂ b) (by classical exact inferInstance)
          (by classical exact inferInstance) (reduceCherry N₁ hc₁) (reduceCherry N₂ hc₂)
          rfl (reduceCherry_isBinary hc₁ hbin₁) hsf_o.1 hsf_o.2
          (reduceCherry_isBinary hc₂ hbin₂) hprof'
        exact iso_of_reduceCherry_iso hc₁ hc₂ hiso'
      · have hnret₁ : ∀ g : V₁, N₁.digraph.Adj g (N₁.leafParent b) → ¬ N₁.IsReticulation g :=
          fun g hg ↦ (appendix_lemma2_repaired hsf hr₁ g hg).1
        obtain ⟨hr₂, _⟩ := N₁.isReticulatedCherry_of_sameAncestralProfile hprof hr₁ hnret₁
        have hr₁' := (N₁.isReticulatedCherry_iff).mp hr₁
        have hr₂' := (N₂.isReticulatedCherry_iff).mp hr₂
        have hin₁ : N₁.digraph.inDegree (N₁.leafParent b) = 2 :=
          le_antisymm ((N₁.isBinary_iff).mp hbin₁ _) ((N₁.isReticulation_iff).mp hr₁'.2.2.1).1
        have hin₂ : N₂.digraph.inDegree (N₂.leafParent b) = 2 :=
          le_antisymm ((N₂.isBinary_iff).mp hbin₂ _) ((N₂.isReticulation_iff).mp hr₂'.2.2.1).1
        let pa₁ : N₁.NonLeaf := ⟨N₁.leafParent a, N₁.leafParent_notMem_range_leaf hr₁'.2.1 a⟩
        let pb₁ : N₁.NonLeaf := ⟨N₁.leafParent b, N₁.leafParent_notMem_range_leaf hr₁'.2.1 b⟩
        have hM₁ :
            @MatchesTuple X (CutCherryVerts N₁ a b) N₁.NonLeaf
              (by classical exact inferInstance) (cutReticulatedCherry N₁ hr₁)
              (tupleCutTypeI (canonicalTuple N₁) a b pa₁ pb₁) :=
          tuple1_cut_typeI_canonical hr₁ hin₁
        have hM₂ :
            @MatchesTuple X (CutCherryVerts N₂ a b) N₁.NonLeaf
              (by classical exact inferInstance) (cutReticulatedCherry N₂ hr₂)
              (tupleCutTypeI (canonicalTuple N₁) a b pa₁ pb₁) :=
          tuple1_cut_typeI hr₂ hin₂ ((sameAncestralProfile_iff_matchesTuple N₁ N₂).mp hprof)
            (j := pa₁) (k := pb₁)
            (by rw [canonicalTuple_apply, ancestralVec_leafParent_a_ret_mem hr₁ (.inl rfl)])
            (by rw [canonicalTuple_apply, ancestralVec_leafParent_a_ret_mem hr₁ (.inr rfl)])
            (fun x hxa hxb ↦ by
              rw [canonicalTuple_apply, ancestralVec_leafParent_a_ret_notMem hr₁ hxa hxb])
            (by rw [canonicalTuple_apply, ancestralVec_leafParent_b_ret_eq hr₁])
            (fun x hxb ↦ by
              rw [canonicalTuple_apply, ancestralVec_leafParent_b_ret_ne hr₁ hxb])
        have hprof' :
            @SameAncestralProfile X (CutCherryVerts N₁ a b) (CutCherryVerts N₂ a b)
              (by classical exact inferInstance) (by classical exact inferInstance)
              (cutReticulatedCherry N₁ hr₁) (cutReticulatedCherry N₂ hr₂) :=
          @MatchesTuple.sameAncestralProfile X (CutCherryVerts N₁ a b) (CutCherryVerts N₂ a b)
            N₁.NonLeaf (by classical exact inferInstance) (by classical exact inferInstance)
            (cutReticulatedCherry N₁ hr₁) (cutReticulatedCherry N₂ hr₂)
            (tupleCutTypeI (canonicalTuple N₁) a b pa₁ pb₁) hM₁ hM₂
        have hsf_o := appendix_lemma1_cut hsf ho hr₁
        have hlt : Fintype.card (CutCherryVerts N₁ a b) < n :=
          hcard ▸ cutReticulatedCherry_card_lt N₁
        have hiso' := @ih _ hlt X (CutCherryVerts N₁ a b) (CutCherryVerts N₂ a b)
          (by classical exact inferInstance) (by classical exact inferInstance)
          (cutReticulatedCherry N₁ hr₁) (cutReticulatedCherry N₂ hr₂)
          rfl (cutReticulatedCherry_isBinary hr₁ hbin₁) hsf_o.1 hsf_o.2
          (cutReticulatedCherry_isBinary hr₂ hbin₂) hprof'
        exact iso_of_cutReticulatedCherry_typeI_iso hr₁ hr₂ hin₁ hin₂ hiso'

/-- Binary `Theorem main1` (stack-free correction of `[erd19, Theorem 2.2]`, `orchard2.tex:155-161`
and Appendix): a binary stack-free orchard network `N₁` is uniquely determined up to isomorphism
among binary phylogenetic networks `N₂` by its ancestral profile `SameAncestralProfile`. -/
theorem main1_binary {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    (hbin₁ : N₁.IsBinary) (hsf : N₁.IsStackFree) (ho : N₁.IsOrchard)
    (hbin₂ : N₂.IsBinary) (hprof : SameAncestralProfile N₁ N₂) :
    Isomorphic N₁ N₂ :=
  main1_binary_aux (Fintype.card V₁) rfl hbin₁ hsf ho hbin₂ hprof

/-- Corollary of `main1_binary` returning `Nonempty (NetworkIso N₁ N₂)` directly. -/
theorem main1_binary_iso {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    (hbin₁ : N₁.IsBinary) (hsf : N₁.IsStackFree) (ho : N₁.IsOrchard)
    (hbin₂ : N₂.IsBinary) (hprof : SameAncestralProfile N₁ N₂) :
    Nonempty (NetworkIso N₁ N₂) :=
  (isomorphic_iff N₁ N₂).mp (main1_binary hbin₁ hsf ho hbin₂ hprof)

end ReconstructionTheorems

end

end Papers.arxiv_2012_00109
