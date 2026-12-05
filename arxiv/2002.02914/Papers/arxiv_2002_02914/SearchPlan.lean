module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Campbell, Jack Romo, Detlef Plump,
   "Improving the GP 2 Compiler", arXiv:2002.02914, https://arxiv.org/abs/2002.02914. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02914.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rooted GP 2 Search Plans, Executable Backtracking, and Degree-Bounded Complexity

Constructs spanning rooted search plans from fast-rule condition (1) (`main.tex:276`) and
separate-edge-list directional reachability (§2.3, `main.tex:406-410`), and proves soundness,
completeness, and host-size-independent step bounds for executable rooted backtracking.

## Main definitions

- `SearchStep`, `PlanValid`, `CompletePlan`: rooted matching search plans with forward-only
  and backward-only orientation predicates (`main.tex:274, 408-410`).
- `PartialMatch`, `searchPlanRun`, `planStepBound`, `planBranchBound`: executable backtracking
  matcher over host root lists and separate outgoing/incoming edge lists.
- `PMInvariant`, `PMAgreesWith`, `PartialMatch.toRootedPreMatch`: structural invariants and
  extraction of genuine `RootedPreMatch` morphisms.

## Main results

- `exists_completePlan_of_reachable`: fast-rule condition (1) implies existence of a complete
  rooted search plan.
- `exists_forwardCompletePlan` & `exists_backwardCompletePlan`: forward/backward reachability
  yields plans accessing only outgoing/incoming edge lists (§2.3).
- `searchPlanRun_bounds`, `searchPlanRun_bounds_outDegree`, `searchPlanRun_bounds_inDegree`:
  constant-time step and output-count bounds independent of `|V_G|` and `|E_G|`.
- `searchPlanRun_sound` & `searchPlanRun_complete`: exact soundness and completeness of
  `searchPlanRun` in both root-preserving and root-reflecting modes.
-/

public section

namespace Papers.arxiv_2002_02914

open Cslib.Circuits.Frontier

/-! ### Part 1: Rooted Search Plans and Spanning Plan Construction -/

/-- An elementary step in a rooted GP 2 graph-matching search plan (`main.tex:274, 408-410`). -/
inductive SearchStep (Vₗ Eₗ : Type*) : Type _
  | pickRoot (v : Vₗ)
  | followOut (u : Vₗ) (e : Eₗ) (v : Vₗ)
  | followIn (u : Vₗ) (e : Eₗ) (v : Vₗ)
  | matchEdgeOut (e : Eₗ)
  | matchEdgeIn (e : Eₗ)

/-- Whether a search step accesses only host root lists and outgoing edge lists (`main.tex:410`). -/
@[expose] def SearchStep.isForwardOnly {Vₗ Eₗ : Type*} : SearchStep Vₗ Eₗ → Bool
  | .pickRoot _ => true
  | .followOut _ _ _ => true
  | .followIn _ _ _ => false
  | .matchEdgeOut _ => true
  | .matchEdgeIn _ => false

/-- Whether a search step accesses only host root lists and incoming edge lists (`main.tex:410`). -/
@[expose] def SearchStep.isBackwardOnly {Vₗ Eₗ : Type*} : SearchStep Vₗ Eₗ → Bool
  | .pickRoot _ => true
  | .followOut _ _ _ => false
  | .followIn _ _ _ => true
  | .matchEdgeOut _ => false
  | .matchEdgeIn _ => true

/-- Inductive validity of a rooted search plan transforming matched vertex/edge sets `(vs, es)`
into `(vs', es')`. -/
inductive PlanValid {Vₗ Eₗ : Type*} (L : GP2RuleGraph Vₗ Eₗ) :
    List Vₗ → List Eₗ → List (SearchStep Vₗ Eₗ) → List Vₗ → List Eₗ → Prop
  | nil (vs : List Vₗ) (es : List Eₗ) : PlanValid L vs es [] vs es
  | pickRoot {vs es vs' es' rest} (v : Vₗ)
      (hv : v ∉ vs) (hroot : L.isRoot v = true)
      (hrest : PlanValid L (v :: vs) es rest vs' es') :
      PlanValid L vs es (.pickRoot v :: rest) vs' es'
  | followOut {vs es vs' es' rest} (u : Vₗ) (e : Eₗ) (v : Vₗ)
      (hu : u ∈ vs) (hv : v ∉ vs) (he : e ∉ es)
      (hsrc : L.graph.src e = u) (htgt : L.graph.tgt e = v)
      (hrest : PlanValid L (v :: vs) (e :: es) rest vs' es') :
      PlanValid L vs es (.followOut u e v :: rest) vs' es'
  | followIn {vs es vs' es' rest} (u : Vₗ) (e : Eₗ) (v : Vₗ)
      (hu : u ∈ vs) (hv : v ∉ vs) (he : e ∉ es)
      (htgt : L.graph.tgt e = u) (hsrc : L.graph.src e = v)
      (hrest : PlanValid L (v :: vs) (e :: es) rest vs' es') :
      PlanValid L vs es (.followIn u e v :: rest) vs' es'
  | matchEdgeOut {vs es vs' es' rest} (e : Eₗ)
      (hsrc : L.graph.src e ∈ vs) (htgt : L.graph.tgt e ∈ vs) (he : e ∉ es)
      (hrest : PlanValid L vs (e :: es) rest vs' es') :
      PlanValid L vs es (.matchEdgeOut e :: rest) vs' es'
  | matchEdgeIn {vs es vs' es' rest} (e : Eₗ)
      (hsrc : L.graph.src e ∈ vs) (htgt : L.graph.tgt e ∈ vs) (he : e ∉ es)
      (hrest : PlanValid L vs (e :: es) rest vs' es') :
      PlanValid L vs es (.matchEdgeIn e :: rest) vs' es'

/-- A valid search plan for `L` that starts empty and covers every node and edge of `L`. -/
def CompletePlan {Vₗ Eₗ : Type*} (L : GP2RuleGraph Vₗ Eₗ)
    (plan : List (SearchStep Vₗ Eₗ)) : Prop :=
  ∃ vs es, PlanValid L [] [] plan vs es ∧ (∀ v : Vₗ, v ∈ vs) ∧ (∀ e : Eₗ, e ∈ es)

/-- Characterization of `CompletePlan`. -/
theorem completePlan_iff {Vₗ Eₗ : Type*} (L : GP2RuleGraph Vₗ Eₗ)
    (plan : List (SearchStep Vₗ Eₗ)) :
    CompletePlan L plan ↔
      ∃ vs es, PlanValid L [] [] plan vs es ∧ (∀ v : Vₗ, v ∈ vs) ∧ (∀ e : Eₗ, e ∈ es) := Iff.rfl

lemma PlanValid.trans {Vₗ Eₗ : Type*} {L : GP2RuleGraph Vₗ Eₗ}
    {vs₁ vs₂ vs₃ : List Vₗ} {es₁ es₂ es₃ : List Eₗ}
    {p₁ p₂ : List (SearchStep Vₗ Eₗ)}
    (h₁ : PlanValid L vs₁ es₁ p₁ vs₂ es₂) (h₂ : PlanValid L vs₂ es₂ p₂ vs₃ es₃) :
    PlanValid L vs₁ es₁ (p₁ ++ p₂) vs₃ es₃ := by
  induction h₁ with
  | nil => exact h₂
  | pickRoot v hv hroot _ ih => exact .pickRoot v hv hroot (ih h₂)
  | followOut u e v hu hv he hsrc htgt _ ih => exact .followOut u e v hu hv he hsrc htgt (ih h₂)
  | followIn u e v hu hv he htgt hsrc _ ih => exact .followIn u e v hu hv he htgt hsrc (ih h₂)
  | matchEdgeOut e hsrc htgt he _ ih => exact .matchEdgeOut e hsrc htgt he (ih h₂)
  | matchEdgeIn e hsrc htgt he _ ih => exact .matchEdgeIn e hsrc htgt he (ih h₂)

private lemma walk_crossing {V : Type*} {G : SimpleGraph V} {vs : List V} :
    ∀ {a b : V}, G.Walk a b → a ∈ vs → b ∉ vs →
      ∃ u w, u ∈ vs ∧ w ∉ vs ∧ G.Adj u w
  | _, _, .nil, ha, hb => absurd ha hb
  | a, _, @SimpleGraph.Walk.cons _ _ _ c _ hadj rest, ha, hb => by
      by_cases hc : c ∈ vs
      · exact walk_crossing rest hc hb
      · exact ⟨a, c, ha, hc, hadj⟩

private lemma reflTransGen_crossing {V : Type*} {rel : V → V → Prop} {vs : List V}
    {a b : V} (h : Relation.ReflTransGen rel a b) (ha : a ∈ vs) (hb : b ∉ vs) :
    ∃ u w, u ∈ vs ∧ w ∉ vs ∧ rel u w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd ha hb
  | @head x y hab _ ih =>
      by_cases hy : y ∈ vs
      · exact ih hy
      · exact ⟨x, y, ha, hy, hab⟩

private lemma card_sdiff_cons {V : Type*} [Fintype V] [DecidableEq V]
    {vs : List V} {v : V} {k : ℕ}
    (hv : v ∉ vs) (hcard : (Finset.univ \ vs.toFinset).card = k + 1) :
    (Finset.univ \ (v :: vs).toFinset).card = k := by
  have hmem : v ∈ Finset.univ \ vs.toFinset := by simp [Finset.mem_sdiff, List.mem_toFinset, hv]
  have hsub : Finset.univ \ (v :: vs).toFinset = (Finset.univ \ vs.toFinset).erase v := by
    ext x
    simp [Finset.mem_sdiff, List.mem_toFinset]
  rw [hsub, Finset.card_erase_of_mem hmem, hcard]
  omega

private lemma coverRemainingEdges_out {Vₗ Eₗ : Type*} (L : GP2RuleGraph Vₗ Eₗ)
    (vs : List Vₗ) (hvs : ∀ v : Vₗ, v ∈ vs) :
    ∀ (rem es : List Eₗ),
      ∃ p es', PlanValid L vs es p vs es' ∧
        (∀ s ∈ p, s.isForwardOnly = true) ∧
        (∀ e, e ∈ es ∨ e ∈ rem → e ∈ es')
  | [], es => ⟨[], es, .nil vs es, by simp, fun _ h ↦ h.elim id (by simp)⟩
  | e :: rest, es => by
      by_cases he : e ∈ es
      · rcases coverRemainingEdges_out L vs hvs rest es with ⟨p, es', hval, hfwd, hcov⟩
        refine ⟨p, es', hval, hfwd, fun e' he' ↦ hcov e' ?_⟩
        rcases he' with h₁ | h₂
        · exact Or.inl h₁
        · rcases List.mem_cons.mp h₂ with rfl | hr
          · exact Or.inl he
          · exact Or.inr hr
      · rcases coverRemainingEdges_out L vs hvs rest (e :: es) with ⟨p, es', hval, hfwd, hcov⟩
        refine ⟨.matchEdgeOut e :: p, es', .matchEdgeOut e (hvs _) (hvs _) he hval, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hp
          · rfl
          · exact hfwd s hp
        · intro e' he'
          apply hcov e'
          rcases he' with h₁ | h₂
          · exact Or.inl (List.mem_cons_of_mem e h₁)
          · rcases List.mem_cons.mp h₂ with rfl | hr
            · exact Or.inl List.mem_cons_self
            · exact Or.inr hr

private lemma coverRemainingEdges_in {Vₗ Eₗ : Type*} (L : GP2RuleGraph Vₗ Eₗ)
    (vs : List Vₗ) (hvs : ∀ v : Vₗ, v ∈ vs) :
    ∀ (rem es : List Eₗ),
      ∃ p es', PlanValid L vs es p vs es' ∧
        (∀ s ∈ p, s.isBackwardOnly = true) ∧
        (∀ e, e ∈ es ∨ e ∈ rem → e ∈ es')
  | [], es => ⟨[], es, .nil vs es, by simp, fun _ h ↦ h.elim id (by simp)⟩
  | e :: rest, es => by
      by_cases he : e ∈ es
      · rcases coverRemainingEdges_in L vs hvs rest es with ⟨p, es', hval, hbwd, hcov⟩
        refine ⟨p, es', hval, hbwd, fun e' he' ↦ hcov e' ?_⟩
        rcases he' with h₁ | h₂
        · exact Or.inl h₁
        · rcases List.mem_cons.mp h₂ with rfl | hr
          · exact Or.inl he
          · exact Or.inr hr
      · rcases coverRemainingEdges_in L vs hvs rest (e :: es) with ⟨p, es', hval, hbwd, hcov⟩
        refine ⟨.matchEdgeIn e :: p, es', .matchEdgeIn e (hvs _) (hvs _) he hval, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hp
          · rfl
          · exact hbwd s hp
        · intro e' he'
          apply hcov e'
          rcases he' with h₁ | h₂
          · exact Or.inl (List.mem_cons_of_mem e h₁)
          · rcases List.mem_cons.mp h₂ with rfl | hr
            · exact Or.inl List.mem_cons_self
            · exact Or.inr hr

private lemma mem_of_univ_sdiff_card_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {vs : List α} (hcard : (Finset.univ \ vs.toFinset).card = 0) (v : α) : v ∈ vs := by
  have hempty := Finset.card_eq_zero.mp hcard
  have hnot : v ∉ Finset.univ \ vs.toFinset := by simp [hempty]
  simpa [Finset.mem_sdiff, List.mem_toFinset] using hnot

private lemma coverVertices_undirected {Vₗ Eₗ : Type*} [Fintype Vₗ] [DecidableEq Vₗ]
    (L : GP2RuleGraph Vₗ Eₗ) (hreach : L.AllNodesReachableFromRoot) :
    ∀ (k : ℕ) (vs : List Vₗ) (es : List Eₗ),
      (Finset.univ \ vs.toFinset).card = k →
      (∀ e ∈ es, L.graph.src e ∈ vs ∧ L.graph.tgt e ∈ vs) →
      ∃ p vs' es', PlanValid L vs es p vs' es' ∧ (∀ v : Vₗ, v ∈ vs')
  | 0, vs, es, hcard, _ =>
      ⟨[], vs, es, .nil vs es, mem_of_univ_sdiff_card_eq_zero hcard⟩
  | k + 1, vs, es, hcard, hinv => by
      have hne : (Finset.univ \ vs.toFinset).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨v₀, hv₀⟩
      have hv₀_not : v₀ ∉ vs := by simpa [Finset.mem_sdiff, List.mem_toFinset] using hv₀
      rcases (L.allNodesReachableFromRoot_iff.mp hreach) v₀ with ⟨r, hroot, hwalk_ex⟩
      by_cases hr : r ∈ vs
      · rcases hwalk_ex with ⟨w⟩
        rcases walk_crossing w hr hv₀_not with ⟨u, v, hu, hv, hadj⟩
        rw [Multigraph.toSimpleGraph_adj] at hadj
        rcases hadj.2 with ⟨e, hends⟩
        simp only [Multigraph.ends, Sym2.eq_iff] at hends
        have he : e ∉ es := by
          intro hmem
          have ⟨hs, ht⟩ := hinv e hmem
          rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hv (h2 ▸ ht)
          · exact hv (h1 ▸ hs)
        have hinv' : ∀ e' ∈ e :: es, L.graph.src e' ∈ v :: vs ∧ L.graph.tgt e' ∈ v :: vs := by
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | hmem
          · rcases hends with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · exact ⟨List.mem_cons_of_mem _ (hs ▸ hu), ht ▸ List.mem_cons_self⟩
            · exact ⟨hs ▸ List.mem_cons_self, List.mem_cons_of_mem _ (ht ▸ hu)⟩
          · exact ⟨List.mem_cons_of_mem _ (hinv e' hmem).1,
              List.mem_cons_of_mem _ (hinv e' hmem).2⟩
        rcases coverVertices_undirected L hreach k (v :: vs) (e :: es)
          (card_sdiff_cons hv hcard) hinv' with ⟨p, vs', es', hval, hcov⟩
        rcases hends with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩
        · exact ⟨.followOut u e v :: p, vs', es',
            .followOut u e v hu hv he hsrc htgt hval, hcov⟩
        · exact ⟨.followIn u e v :: p, vs', es',
            .followIn u e v hu hv he htgt hsrc hval, hcov⟩
      · have hinv' : ∀ e' ∈ es, L.graph.src e' ∈ r :: vs ∧ L.graph.tgt e' ∈ r :: vs := fun e' he' ↦
          ⟨List.mem_cons_of_mem _ (hinv e' he').1, List.mem_cons_of_mem _ (hinv e' he').2⟩
        rcases coverVertices_undirected L hreach k (r :: vs) es (card_sdiff_cons hr hcard) hinv'
          with ⟨p, vs', es', hval, hcov⟩
        exact ⟨.pickRoot r :: p, vs', es', .pickRoot r hr hroot hval, hcov⟩

private lemma coverVertices_forward {Vₗ Eₗ : Type*} [Fintype Vₗ] [DecidableEq Vₗ]
    (L : GP2RuleGraph Vₗ Eₗ) (hreach : L.AllNodesForwardReachableFromRoot) :
    ∀ (k : ℕ) (vs : List Vₗ) (es : List Eₗ),
      (Finset.univ \ vs.toFinset).card = k →
      (∀ e ∈ es, L.graph.src e ∈ vs ∧ L.graph.tgt e ∈ vs) →
      ∃ p vs' es', PlanValid L vs es p vs' es' ∧
        (∀ s ∈ p, s.isForwardOnly = true) ∧ (∀ v : Vₗ, v ∈ vs')
  | 0, vs, es, hcard, _ =>
      ⟨[], vs, es, .nil vs es, by simp, mem_of_univ_sdiff_card_eq_zero hcard⟩
  | k + 1, vs, es, hcard, hinv => by
      have hne : (Finset.univ \ vs.toFinset).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨v₀, hv₀⟩
      have hv₀_not : v₀ ∉ vs := by simpa [Finset.mem_sdiff, List.mem_toFinset] using hv₀
      rcases (L.allNodesForwardReachableFromRoot_iff.mp hreach) v₀ with ⟨r, hroot, hpath⟩
      by_cases hr : r ∈ vs
      · rcases reflTransGen_crossing hpath hr hv₀_not with ⟨u, v, hu, hv, hadj⟩
        rcases (L.forwardAdj_iff u v).mp hadj with ⟨e, hsrc, htgt⟩
        have he : e ∉ es := fun hmem ↦ hv (htgt ▸ (hinv e hmem).2)
        have hinv' : ∀ e' ∈ e :: es, L.graph.src e' ∈ v :: vs ∧ L.graph.tgt e' ∈ v :: vs := by
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | hmem
          · exact ⟨List.mem_cons_of_mem _ (hsrc ▸ hu), htgt ▸ List.mem_cons_self⟩
          · exact ⟨List.mem_cons_of_mem _ (hinv e' hmem).1,
              List.mem_cons_of_mem _ (hinv e' hmem).2⟩
        rcases coverVertices_forward L hreach k (v :: vs) (e :: es)
          (card_sdiff_cons hv hcard) hinv' with ⟨p, vs', es', hval, hfwd, hcov⟩
        refine ⟨.followOut u e v :: p, vs', es', .followOut u e v hu hv he hsrc htgt hval, ?_,
          hcov⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hp
        · rfl
        · exact hfwd s hp
      · have hinv' : ∀ e' ∈ es, L.graph.src e' ∈ r :: vs ∧ L.graph.tgt e' ∈ r :: vs := fun e' he' ↦
          ⟨List.mem_cons_of_mem _ (hinv e' he').1, List.mem_cons_of_mem _ (hinv e' he').2⟩
        rcases coverVertices_forward L hreach k (r :: vs) es (card_sdiff_cons hr hcard) hinv'
          with ⟨p, vs', es', hval, hfwd, hcov⟩
        refine ⟨.pickRoot r :: p, vs', es', .pickRoot r hr hroot hval, ?_, hcov⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hp
        · rfl
        · exact hfwd s hp

private lemma coverVertices_backward {Vₗ Eₗ : Type*} [Fintype Vₗ] [DecidableEq Vₗ]
    (L : GP2RuleGraph Vₗ Eₗ) (hreach : L.AllNodesBackwardReachableFromRoot) :
    ∀ (k : ℕ) (vs : List Vₗ) (es : List Eₗ),
      (Finset.univ \ vs.toFinset).card = k →
      (∀ e ∈ es, L.graph.src e ∈ vs ∧ L.graph.tgt e ∈ vs) →
      ∃ p vs' es', PlanValid L vs es p vs' es' ∧
        (∀ s ∈ p, s.isBackwardOnly = true) ∧ (∀ v : Vₗ, v ∈ vs')
  | 0, vs, es, hcard, _ =>
      ⟨[], vs, es, .nil vs es, by simp, mem_of_univ_sdiff_card_eq_zero hcard⟩
  | k + 1, vs, es, hcard, hinv => by
      have hne : (Finset.univ \ vs.toFinset).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨v₀, hv₀⟩
      have hv₀_not : v₀ ∉ vs := by simpa [Finset.mem_sdiff, List.mem_toFinset] using hv₀
      rcases (L.allNodesBackwardReachableFromRoot_iff.mp hreach) v₀ with ⟨r, hroot, hpath⟩
      by_cases hr : r ∈ vs
      · rcases reflTransGen_crossing hpath hr hv₀_not with ⟨u, v, hu, hv, hadj⟩
        rcases (L.backwardAdj_iff u v).mp hadj with ⟨e, htgt, hsrc⟩
        have he : e ∉ es := fun hmem ↦ hv (hsrc ▸ (hinv e hmem).1)
        have hinv' : ∀ e' ∈ e :: es, L.graph.src e' ∈ v :: vs ∧ L.graph.tgt e' ∈ v :: vs := by
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | hmem
          · exact ⟨hsrc ▸ List.mem_cons_self, List.mem_cons_of_mem _ (htgt ▸ hu)⟩
          · exact ⟨List.mem_cons_of_mem _ (hinv e' hmem).1,
              List.mem_cons_of_mem _ (hinv e' hmem).2⟩
        rcases coverVertices_backward L hreach k (v :: vs) (e :: es)
          (card_sdiff_cons hv hcard) hinv' with ⟨p, vs', es', hval, hbwd, hcov⟩
        refine ⟨.followIn u e v :: p, vs', es', .followIn u e v hu hv he htgt hsrc hval, ?_,
          hcov⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hp
        · rfl
        · exact hbwd s hp
      · have hinv' : ∀ e' ∈ es, L.graph.src e' ∈ r :: vs ∧ L.graph.tgt e' ∈ r :: vs := fun e' he' ↦
          ⟨List.mem_cons_of_mem _ (hinv e' he').1, List.mem_cons_of_mem _ (hinv e' he').2⟩
        rcases coverVertices_backward L hreach k (r :: vs) es (card_sdiff_cons hr hcard) hinv'
          with ⟨p, vs', es', hval, hbwd, hcov⟩
        refine ⟨.pickRoot r :: p, vs', es', .pickRoot r hr hroot hval, ?_, hcov⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hp
        · rfl
        · exact hbwd s hp

/-- Fast-rule condition (1) (`main.tex:276`) guarantees a complete rooted search plan for `L`. -/
theorem exists_completePlan_of_reachable {Vₗ Eₗ : Type*} [Finite Vₗ] [Finite Eₗ]
    (L : GP2RuleGraph Vₗ Eₗ) (hreach : L.AllNodesReachableFromRoot) :
    ∃ plan, CompletePlan L plan := by
  classical
  have := Fintype.ofFinite Vₗ
  have := Fintype.ofFinite Eₗ
  rcases coverVertices_undirected L hreach (Finset.univ \ ([] : List Vₗ).toFinset).card [] []
    rfl (by simp) with ⟨p₁, vs₁, es₁, hval₁, hcovV⟩
  rcases coverRemainingEdges_out L vs₁ hcovV (Finset.univ : Finset Eₗ).toList es₁ with
    ⟨p₂, es₂, hval₂, _, hcovE⟩
  refine ⟨p₁ ++ p₂, vs₁, es₂, hval₁.trans hval₂, hcovV, ?_⟩
  intro e
  exact hcovE e (Or.inr (Finset.mem_toList.mpr (Finset.mem_univ e)))

/-- Forward reachability from roots yields a complete search plan using only root lists and
outgoing edge lists (`main.tex:410`). -/
theorem exists_forwardCompletePlan {Vₗ Eₗ : Type*} [Finite Vₗ] [Finite Eₗ]
    (L : GP2RuleGraph Vₗ Eₗ) (hreach : L.AllNodesForwardReachableFromRoot) :
    ∃ plan, CompletePlan L plan ∧ ∀ s ∈ plan, s.isForwardOnly = true := by
  classical
  have := Fintype.ofFinite Vₗ
  have := Fintype.ofFinite Eₗ
  rcases coverVertices_forward L hreach (Finset.univ \ ([] : List Vₗ).toFinset).card [] []
    rfl (by simp) with ⟨p₁, vs₁, es₁, hval₁, hfwd₁, hcovV⟩
  rcases coverRemainingEdges_out L vs₁ hcovV (Finset.univ : Finset Eₗ).toList es₁ with
    ⟨p₂, es₂, hval₂, hfwd₂, hcovE⟩
  refine ⟨p₁ ++ p₂, ⟨vs₁, es₂, hval₁.trans hval₂, hcovV, ?_⟩, ?_⟩
  · intro e
    exact hcovE e (Or.inr (Finset.mem_toList.mpr (Finset.mem_univ e)))
  · intro s hs
    rcases List.mem_append.mp hs with h₁ | h₂
    · exact hfwd₁ s h₁
    · exact hfwd₂ s h₂

/-- Backward reachability from roots yields a complete search plan using only root lists and
incoming edge lists (`main.tex:410`). -/
theorem exists_backwardCompletePlan {Vₗ Eₗ : Type*} [Finite Vₗ] [Finite Eₗ]
    (L : GP2RuleGraph Vₗ Eₗ) (hreach : L.AllNodesBackwardReachableFromRoot) :
    ∃ plan, CompletePlan L plan ∧ ∀ s ∈ plan, s.isBackwardOnly = true := by
  classical
  have := Fintype.ofFinite Vₗ
  have := Fintype.ofFinite Eₗ
  rcases coverVertices_backward L hreach (Finset.univ \ ([] : List Vₗ).toFinset).card [] []
    rfl (by simp) with ⟨p₁, vs₁, es₁, hval₁, hbwd₁, hcovV⟩
  rcases coverRemainingEdges_in L vs₁ hcovV (Finset.univ : Finset Eₗ).toList es₁ with
    ⟨p₂, es₂, hval₂, hbwd₂, hcovE⟩
  refine ⟨p₁ ++ p₂, ⟨vs₁, es₂, hval₁.trans hval₂, hcovV, ?_⟩, ?_⟩
  · intro e
    exact hcovE e (Or.inr (Finset.mem_toList.mpr (Finset.mem_univ e)))
  · intro s hs
    rcases List.mem_append.mp hs with h₁ | h₂
    · exact hbwd₁ s h₁
    · exact hbwd₂ s h₂

/-! ### Part 2: Executable Backtracking Matcher and Constant-Time Step Bounds -/

/-- A partial injective rooted match maintained during backtracking search. -/
@[ext] structure PartialMatch (Vₗ Eₗ V E : Type*) where
  /-- Currently bound rule-node to host-node pairs. -/
  onV : List (Vₗ × V)
  /-- Currently bound rule-edge to host-edge pairs. -/
  onE : List (Eₗ × E)

/-- Empty partial match. -/
def PartialMatch.empty {Vₗ Eₗ V E : Type*} : PartialMatch Vₗ Eₗ V E := ⟨[], []⟩

/-- Look up the host vertex assigned to a rule node. -/
def PartialMatch.lookupV {Vₗ Eₗ V E : Type*} [DecidableEq Vₗ]
    (pm : PartialMatch Vₗ Eₗ V E) (v : Vₗ) : Option V :=
  (pm.onV.find? fun p ↦ decide (p.1 = v)).map Prod.snd

/-- Look up the host edge assigned to a rule edge. -/
def PartialMatch.lookupE {Vₗ Eₗ V E : Type*} [DecidableEq Eₗ]
    (pm : PartialMatch Vₗ Eₗ V E) (e : Eₗ) : Option E :=
  (pm.onE.find? fun p ↦ decide (p.1 = e)).map Prod.snd

/-- Whether a host vertex is already in the image of `pm.onV`. -/
def PartialMatch.usedV {Vₗ Eₗ V E : Type*} [DecidableEq V]
    (pm : PartialMatch Vₗ Eₗ V E) (x : V) : Bool :=
  pm.onV.any fun p ↦ decide (p.2 = x)

/-- Whether a host edge is already in the image of `pm.onE`. -/
def PartialMatch.usedE {Vₗ Eₗ V E : Type*} [DecidableEq E]
    (pm : PartialMatch Vₗ Eₗ V E) (x : E) : Bool :=
  pm.onE.any fun p ↦ decide (p.2 = x)

/-- Root-flag compatibility check between a rule node `v` and host node `gv`. -/
@[expose] def rootCheck {Vₗ Eₗ V E : Type*} (L : GP2RuleGraph Vₗ Eₗ) (G : GP2HostGraph V E)
    (rootRefl : Bool) (v : Vₗ) (gv : V) : Bool :=
  (if L.isRoot v then G.isRoot gv else true) &&
  (if rootRefl then if G.isRoot gv then L.isRoot v else true else true)

/-- Expand one step of a search plan using the host graph's root list and separate edge lists,
returning the extended partial matches together with the number of host-list entries scanned. -/
def stepCandidates {Vₗ Eₗ V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq V] [DecidableEq E]
    (L : GP2RuleGraph Vₗ Eₗ) (G : GP2HostGraph V E) (rep : HostGraphRep G)
    (rootRefl : Bool) (step : SearchStep Vₗ Eₗ) (pm : PartialMatch Vₗ Eₗ V E) :
    List (PartialMatch Vₗ Eₗ V E) × ℕ :=
  match step with
  | .pickRoot v =>
      let cands := (rep.rootList.filter fun x ↦ !pm.usedV x).map fun x ↦
        ⟨(v, x) :: pm.onV, pm.onE⟩
      (cands, rep.rootList.length + 1)
  | .followOut u e v =>
      match pm.lookupV u with
      | none => ([], 1)
      | some gu =>
          let edges := rep.outList gu
          let cands := (edges.filter fun ge ↦
            !pm.usedE ge && !pm.usedV (G.graph.tgt ge) &&
              rootCheck L G rootRefl v (G.graph.tgt ge)).map fun ge ↦
            ⟨(v, G.graph.tgt ge) :: pm.onV, (e, ge) :: pm.onE⟩
          (cands, edges.length + 1)
  | .followIn u e v =>
      match pm.lookupV u with
      | none => ([], 1)
      | some gu =>
          let edges := rep.inList gu
          let cands := (edges.filter fun ge ↦
            !pm.usedE ge && !pm.usedV (G.graph.src ge) &&
              rootCheck L G rootRefl v (G.graph.src ge)).map fun ge ↦
            ⟨(v, G.graph.src ge) :: pm.onV, (e, ge) :: pm.onE⟩
          (cands, edges.length + 1)
  | .matchEdgeOut e =>
      match pm.lookupV (L.graph.src e), pm.lookupV (L.graph.tgt e) with
      | some gu, some gv =>
          let edges := rep.outList gu
          let cands := (edges.filter fun ge ↦
            !pm.usedE ge && decide (G.graph.tgt ge = gv)).map fun ge ↦
            ⟨pm.onV, (e, ge) :: pm.onE⟩
          (cands, edges.length + 1)
      | _, _ => ([], 1)
  | .matchEdgeIn e =>
      match pm.lookupV (L.graph.src e), pm.lookupV (L.graph.tgt e) with
      | some gu, some gv =>
          let edges := rep.inList gv
          let cands := (edges.filter fun ge ↦
            !pm.usedE ge && decide (G.graph.src ge = gu)).map fun ge ↦
            ⟨pm.onV, (e, ge) :: pm.onE⟩
          (cands, edges.length + 1)
      | _, _ => ([], 1)

/-- Combine recursive backtracking runs across a list of candidate partial matches. -/
def combineRuns {α : Type*} (f : α → List α × ℕ) : List α → List α × ℕ
  | [] => ([], 0)
  | x :: xs =>
      let r₁ := f x
      let r₂ := combineRuns f xs
      (r₁.1 ++ r₂.1, r₁.2 + r₂.2)

/-- Execute a rooted search plan from partial match `pm`, returning all extended matches and the
exact total number of elementary list-scan steps performed. -/
def searchPlanRun {Vₗ Eₗ V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq V] [DecidableEq E]
    (L : GP2RuleGraph Vₗ Eₗ) (G : GP2HostGraph V E) (rep : HostGraphRep G)
    (rootRefl : Bool) :
    List (SearchStep Vₗ Eₗ) → PartialMatch Vₗ Eₗ V E → List (PartialMatch Vₗ Eₗ V E) × ℕ
  | [], pm => ([pm], 1)
  | step :: rest, pm =>
      let res := stepCandidates L G rep rootRefl step pm
      let recRes := combineRuns (searchPlanRun L G rep rootRefl rest) res.1
      (recRes.1, res.2 + recRes.2)

/-- Closed-form constant upper bound on `searchPlanRun` steps depending solely on the search
plan, root bound `r`, and degree bound `d`. -/
@[expose] def planStepBound {Vₗ Eₗ : Type*} : List (SearchStep Vₗ Eₗ) → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | .pickRoot _ :: rest, r, d => (r + 1) + r * planStepBound rest r d
  | .followOut _ _ _ :: rest, r, d => (d + 1) + d * planStepBound rest r d
  | .followIn _ _ _ :: rest, r, d => (d + 1) + d * planStepBound rest r d
  | .matchEdgeOut _ :: rest, r, d => (d + 1) + d * planStepBound rest r d
  | .matchEdgeIn _ :: rest, r, d => (d + 1) + d * planStepBound rest r d

/-- Closed-form constant upper bound on the number of candidate matches enumerated by a search
plan, depending solely on the search plan, root bound `r`, and degree bound `d`. -/
@[expose] def planBranchBound {Vₗ Eₗ : Type*} : List (SearchStep Vₗ Eₗ) → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | .pickRoot _ :: rest, r, d => r * planBranchBound rest r d
  | .followOut _ _ _ :: rest, r, d => d * planBranchBound rest r d
  | .followIn _ _ _ :: rest, r, d => d * planBranchBound rest r d
  | .matchEdgeOut _ :: rest, r, d => d * planBranchBound rest r d
  | .matchEdgeIn _ :: rest, r, d => d * planBranchBound rest r d

private lemma combineRuns_bounds {α : Type*} (f : α → List α × ℕ) (xs : List α)
    (B S N : ℕ) (hlen : xs.length ≤ B)
    (hstep : ∀ x ∈ xs, (f x).2 ≤ S) (hcard : ∀ x ∈ xs, (f x).1.length ≤ N) :
    (combineRuns f xs).2 ≤ B * S ∧ (combineRuns f xs).1.length ≤ B * N := by
  induction xs generalizing B with
  | nil => simp [combineRuns]
  | cons x rest ih =>
      cases B with
      | zero => simp at hlen
      | succ B =>
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
          have hrec := ih B hlen (fun y hy ↦ hstep y (List.mem_cons_of_mem x hy))
            (fun y hy ↦ hcard y (List.mem_cons_of_mem x hy))
          have hxS := hstep x List.mem_cons_self
          have hxN := hcard x List.mem_cons_self
          simp only [combineRuns, List.length_append]
          constructor
          · calc (f x).2 + (combineRuns f rest).2
                ≤ S + B * S := Nat.add_le_add hxS hrec.1
              _ = (B + 1) * S := by ring
          · calc (f x).1.length + (combineRuns f rest).1.length
                ≤ N + B * N := Nat.add_le_add hxN hrec.2
              _ = (B + 1) * N := by ring

private lemma stepCandidates_bounds {Vₗ Eₗ V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq V] [DecidableEq E]
    (L : GP2RuleGraph Vₗ Eₗ) (G : GP2HostGraph V E) (rep : HostGraphRep G)
    (rootRefl : Bool) (r dOut dIn : ℕ)
    (hr : G.HasBoundedRoots r)
    (hdOut : G.HasBoundedOutDegree dOut) (hdIn : G.HasBoundedInDegree dIn)
    (step : SearchStep Vₗ Eₗ) (pm : PartialMatch Vₗ Eₗ V E) :
    match step with
    | .pickRoot _ =>
        (stepCandidates L G rep rootRefl step pm).1.length ≤ r ∧
        (stepCandidates L G rep rootRefl step pm).2 ≤ r + 1
    | .followOut _ _ _ =>
        (stepCandidates L G rep rootRefl step pm).1.length ≤ dOut ∧
        (stepCandidates L G rep rootRefl step pm).2 ≤ dOut + 1
    | .followIn _ _ _ =>
        (stepCandidates L G rep rootRefl step pm).1.length ≤ dIn ∧
        (stepCandidates L G rep rootRefl step pm).2 ≤ dIn + 1
    | .matchEdgeOut _ =>
        (stepCandidates L G rep rootRefl step pm).1.length ≤ dOut ∧
        (stepCandidates L G rep rootRefl step pm).2 ≤ dOut + 1
    | .matchEdgeIn _ =>
        (stepCandidates L G rep rootRefl step pm).1.length ≤ dIn ∧
        (stepCandidates L G rep rootRefl step pm).2 ≤ dIn + 1 := by
  have hr' : G.numRoots ≤ r := (G.hasBoundedRoots_iff r).mp hr
  have hdOut' : ∀ v, G.outDegree v ≤ dOut := (G.hasBoundedOutDegree_iff dOut).mp hdOut
  have hdIn' : ∀ v, G.inDegree v ≤ dIn := (G.hasBoundedInDegree_iff dIn).mp hdIn
  cases step with
  | pickRoot v =>
      simp only [stepCandidates, List.length_map]
      have hlen : rep.rootList.length ≤ r := by rw [rep.rootList_length]; exact hr'
      exact ⟨(List.length_filter_le _ _).trans hlen, Nat.add_le_add_right hlen 1⟩
  | followOut u e v =>
      simp only [stepCandidates]
      cases pm.lookupV u with
      | none => simp
      | some gu =>
          simp only [List.length_map]
          have hlen : (rep.outList gu).length ≤ dOut := by rw [rep.outList_length]; exact hdOut' gu
          exact ⟨(List.length_filter_le _ _).trans hlen, Nat.add_le_add_right hlen 1⟩
  | followIn u e v =>
      simp only [stepCandidates]
      cases pm.lookupV u with
      | none => simp
      | some gu =>
          simp only [List.length_map]
          have hlen : (rep.inList gu).length ≤ dIn := by rw [rep.inList_length]; exact hdIn' gu
          exact ⟨(List.length_filter_le _ _).trans hlen, Nat.add_le_add_right hlen 1⟩
  | matchEdgeOut e =>
      simp only [stepCandidates]
      cases pm.lookupV (L.graph.src e) with
      | none => simp
      | some gu =>
          cases pm.lookupV (L.graph.tgt e) with
          | none => simp
          | some gv =>
              simp only [List.length_map]
              have hlen : (rep.outList gu).length ≤ dOut := by
                rw [rep.outList_length]; exact hdOut' gu
              exact ⟨(List.length_filter_le _ _).trans hlen, Nat.add_le_add_right hlen 1⟩
  | matchEdgeIn e =>
      simp only [stepCandidates]
      cases pm.lookupV (L.graph.src e) with
      | none => simp
      | some gu =>
          cases pm.lookupV (L.graph.tgt e) with
          | none => simp
          | some gv =>
              simp only [List.length_map]
              have hlen : (rep.inList gv).length ≤ dIn := by
                rw [rep.inList_length]; exact hdIn' gv
              exact ⟨(List.length_filter_le _ _).trans hlen, Nat.add_le_add_right hlen 1⟩

/-- Constant-time step and output-count bounds for `searchPlanRun` under bounded roots and
bounded total degree (`main.tex:278-280`). -/
theorem searchPlanRun_bounds {Vₗ Eₗ V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq V] [DecidableEq E]
    (L : GP2RuleGraph Vₗ Eₗ) (G : GP2HostGraph V E) (rep : HostGraphRep G)
    (rootRefl : Bool) (r d : ℕ)
    (hr : G.HasBoundedRoots r) (hd : G.HasBoundedDegree d)
    (plan : List (SearchStep Vₗ Eₗ)) (pm : PartialMatch Vₗ Eₗ V E) :
    (searchPlanRun L G rep rootRefl plan pm).2 ≤ planStepBound plan r d ∧
    (searchPlanRun L G rep rootRefl plan pm).1.length ≤ planBranchBound plan r d := by
  have hd' : ∀ v, G.degree v ≤ d := (G.hasBoundedDegree_iff d).mp hd
  have hdOut : G.HasBoundedOutDegree d :=
    (G.hasBoundedOutDegree_iff d).mpr fun v ↦ (G.outDegree_le_degree v).trans (hd' v)
  have hdIn : G.HasBoundedInDegree d :=
    (G.hasBoundedInDegree_iff d).mpr fun v ↦ (G.inDegree_le_degree v).trans (hd' v)
  induction plan generalizing pm with
  | nil => simp [searchPlanRun, planStepBound, planBranchBound]
  | cons step rest ih =>
      simp only [searchPlanRun]
      have hsc := stepCandidates_bounds L G rep rootRefl r d d hr hdOut hdIn step pm
      cases step <;>
      · simp only [planStepBound, planBranchBound]
        have hcomb := combineRuns_bounds (searchPlanRun L G rep rootRefl rest)
          (stepCandidates L G rep rootRefl _ pm).1 _
          (planStepBound rest r d) (planBranchBound rest r d)
          hsc.1 (fun x _ ↦ (ih x).1) (fun x _ ↦ (ih x).2)
        exact ⟨Nat.add_le_add hsc.2 hcomb.1, hcomb.2⟩

/-- Constant-time step and output-count bounds for a forward-only search plan under bounded
roots and bounded out-degree alone (no in-degree bound required, `main.tex:410`). -/
theorem searchPlanRun_bounds_outDegree {Vₗ Eₗ V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq V] [DecidableEq E]
    (L : GP2RuleGraph Vₗ Eₗ) (G : GP2HostGraph V E) (rep : HostGraphRep G)
    (rootRefl : Bool) (r dOut : ℕ)
    (hr : G.HasBoundedRoots r) (hdOut : G.HasBoundedOutDegree dOut)
    (plan : List (SearchStep Vₗ Eₗ)) (hfwd : ∀ s ∈ plan, s.isForwardOnly = true)
    (pm : PartialMatch Vₗ Eₗ V E) :
    (searchPlanRun L G rep rootRefl plan pm).2 ≤ planStepBound plan r dOut ∧
    (searchPlanRun L G rep rootRefl plan pm).1.length ≤ planBranchBound plan r dOut := by
  have hdIn : G.HasBoundedInDegree (Fintype.card E) :=
    (G.hasBoundedInDegree_iff _).mpr G.inDegree_le_card_edges
  induction plan generalizing pm with
  | nil => simp [searchPlanRun, planStepBound, planBranchBound]
  | cons step rest ih =>
      have hs : step.isForwardOnly = true := hfwd step List.mem_cons_self
      have hrest : ∀ s ∈ rest, s.isForwardOnly = true := fun s h ↦
        hfwd s (List.mem_cons_of_mem step h)
      simp only [searchPlanRun]
      have hsc := stepCandidates_bounds L G rep rootRefl r dOut (Fintype.card E) hr hdOut hdIn
        step pm
      cases step with
      | followIn _ _ _ => simp [SearchStep.isForwardOnly] at hs
      | matchEdgeIn _ => simp [SearchStep.isForwardOnly] at hs
      | pickRoot _ =>
          simp only [planStepBound, planBranchBound]
          have hcomb := combineRuns_bounds (searchPlanRun L G rep rootRefl rest)
            (stepCandidates L G rep rootRefl _ pm).1 r
            (planStepBound rest r dOut) (planBranchBound rest r dOut)
            hsc.1 (fun x _ ↦ (ih hrest x).1) (fun x _ ↦ (ih hrest x).2)
          exact ⟨Nat.add_le_add hsc.2 hcomb.1, hcomb.2⟩
      | followOut _ _ _ =>
          simp only [planStepBound, planBranchBound]
          have hcomb := combineRuns_bounds (searchPlanRun L G rep rootRefl rest)
            (stepCandidates L G rep rootRefl _ pm).1 dOut
            (planStepBound rest r dOut) (planBranchBound rest r dOut)
            hsc.1 (fun x _ ↦ (ih hrest x).1) (fun x _ ↦ (ih hrest x).2)
          exact ⟨Nat.add_le_add hsc.2 hcomb.1, hcomb.2⟩
      | matchEdgeOut _ =>
          simp only [planStepBound, planBranchBound]
          have hcomb := combineRuns_bounds (searchPlanRun L G rep rootRefl rest)
            (stepCandidates L G rep rootRefl _ pm).1 dOut
            (planStepBound rest r dOut) (planBranchBound rest r dOut)
            hsc.1 (fun x _ ↦ (ih hrest x).1) (fun x _ ↦ (ih hrest x).2)
          exact ⟨Nat.add_le_add hsc.2 hcomb.1, hcomb.2⟩

/-- Constant-time step and output-count bounds for a backward-only search plan under bounded
roots and bounded in-degree alone (no out-degree bound required, `main.tex:410`). -/
theorem searchPlanRun_bounds_inDegree {Vₗ Eₗ V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq V] [DecidableEq E]
    (L : GP2RuleGraph Vₗ Eₗ) (G : GP2HostGraph V E) (rep : HostGraphRep G)
    (rootRefl : Bool) (r dIn : ℕ)
    (hr : G.HasBoundedRoots r) (hdIn : G.HasBoundedInDegree dIn)
    (plan : List (SearchStep Vₗ Eₗ)) (hbwd : ∀ s ∈ plan, s.isBackwardOnly = true)
    (pm : PartialMatch Vₗ Eₗ V E) :
    (searchPlanRun L G rep rootRefl plan pm).2 ≤ planStepBound plan r dIn ∧
    (searchPlanRun L G rep rootRefl plan pm).1.length ≤ planBranchBound plan r dIn := by
  have hdOut : G.HasBoundedOutDegree (Fintype.card E) :=
    (G.hasBoundedOutDegree_iff _).mpr G.outDegree_le_card_edges
  induction plan generalizing pm with
  | nil => simp [searchPlanRun, planStepBound, planBranchBound]
  | cons step rest ih =>
      have hs : step.isBackwardOnly = true := hbwd step List.mem_cons_self
      have hrest : ∀ s ∈ rest, s.isBackwardOnly = true := fun s h ↦
        hbwd s (List.mem_cons_of_mem step h)
      simp only [searchPlanRun]
      have hsc := stepCandidates_bounds L G rep rootRefl r (Fintype.card E) dIn hr hdOut hdIn
        step pm
      cases step with
      | followOut _ _ _ => simp [SearchStep.isBackwardOnly] at hs
      | matchEdgeOut _ => simp [SearchStep.isBackwardOnly] at hs
      | pickRoot _ =>
          simp only [planStepBound, planBranchBound]
          have hcomb := combineRuns_bounds (searchPlanRun L G rep rootRefl rest)
            (stepCandidates L G rep rootRefl _ pm).1 r
            (planStepBound rest r dIn) (planBranchBound rest r dIn)
            hsc.1 (fun x _ ↦ (ih hrest x).1) (fun x _ ↦ (ih hrest x).2)
          exact ⟨Nat.add_le_add hsc.2 hcomb.1, hcomb.2⟩
      | followIn _ _ _ =>
          simp only [planStepBound, planBranchBound]
          have hcomb := combineRuns_bounds (searchPlanRun L G rep rootRefl rest)
            (stepCandidates L G rep rootRefl _ pm).1 dIn
            (planStepBound rest r dIn) (planBranchBound rest r dIn)
            hsc.1 (fun x _ ↦ (ih hrest x).1) (fun x _ ↦ (ih hrest x).2)
          exact ⟨Nat.add_le_add hsc.2 hcomb.1, hcomb.2⟩
      | matchEdgeIn _ =>
          simp only [planStepBound, planBranchBound]
          have hcomb := combineRuns_bounds (searchPlanRun L G rep rootRefl rest)
            (stepCandidates L G rep rootRefl _ pm).1 dIn
            (planStepBound rest r dIn) (planBranchBound rest r dIn)
            hsc.1 (fun x _ ↦ (ih hrest x).1) (fun x _ ↦ (ih hrest x).2)
          exact ⟨Nat.add_le_add hsc.2 hcomb.1, hcomb.2⟩

/-! ### Part 3: Soundness and Completeness of `searchPlanRun` -/

/-- Partial-match structural invariant preserved across every step of a valid search plan. -/
def PMInvariant {Vₗ Eₗ V E : Type*} (L : GP2RuleGraph Vₗ Eₗ) (G : GP2HostGraph V E)
    (rootRefl : Bool) (vs : List Vₗ) (es : List Eₗ) (pm : PartialMatch Vₗ Eₗ V E) : Prop :=
  pm.onV.map Prod.fst = vs ∧
  pm.onE.map Prod.fst = es ∧
  vs.Nodup ∧
  es.Nodup ∧
  (pm.onV.map Prod.snd).Nodup ∧
  (pm.onE.map Prod.snd).Nodup ∧
  (∀ v gv, (v, gv) ∈ pm.onV →
    (L.isRoot v = true → G.isRoot gv = true) ∧
    (rootRefl = true → G.isRoot gv = true → L.isRoot v = true)) ∧
  (∀ e ge, (e, ge) ∈ pm.onE →
    (L.graph.src e, G.graph.src ge) ∈ pm.onV ∧
    (L.graph.tgt e, G.graph.tgt ge) ∈ pm.onV)

/-- Empty partial match satisfies `PMInvariant` for empty `(vs, es)`. -/
lemma pmInvariant_empty {Vₗ Eₗ V E : Type*} (L : GP2RuleGraph Vₗ Eₗ)
    (G : GP2HostGraph V E) (rootRefl : Bool) :
    PMInvariant L G rootRefl [] [] (.empty : PartialMatch Vₗ Eₗ V E) :=
  ⟨rfl, rfl, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil,
    by simp [PartialMatch.empty], by simp [PartialMatch.empty]⟩

/-- Extract `vs.Nodup` from `PMInvariant`. -/
lemma PMInvariant.vs_nodup {Vₗ Eₗ V E : Type*} {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E}
    {rootRefl : Bool} {vs : List Vₗ} {es : List Eₗ} {pm : PartialMatch Vₗ Eₗ V E}
    (h : PMInvariant L G rootRefl vs es pm) : vs.Nodup := h.2.2.1

/-- Extract `es.Nodup` from `PMInvariant`. -/
lemma PMInvariant.es_nodup {Vₗ Eₗ V E : Type*} {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E}
    {rootRefl : Bool} {vs : List Vₗ} {es : List Eₗ} {pm : PartialMatch Vₗ Eₗ V E}
    (h : PMInvariant L G rootRefl vs es pm) : es.Nodup := h.2.2.2.1

private lemma mem_combineRuns_iff {α : Type*} (f : α → List α × ℕ) (xs : List α) (y : α) :
    y ∈ (combineRuns f xs).1 ↔ ∃ x ∈ xs, y ∈ (f x).1 := by
  induction xs with
  | nil => simp [combineRuns]
  | cons x rest ih =>
      simp only [combineRuns, List.mem_append, ih, List.mem_cons]
      constructor
      · rintro (hy | ⟨z, hz, hy⟩)
        · exact ⟨x, Or.inl rfl, hy⟩
        · exact ⟨z, Or.inr hz, hy⟩
      · rintro ⟨z, rfl | hz, hy⟩
        · exact Or.inl hy
        · exact Or.inr ⟨z, hz, hy⟩

private lemma find?_fst_of_mem {α β : Type*} [DecidableEq α]
    {l : List (α × β)} (hnodup : (l.map Prod.fst).Nodup)
    {a : α} {b : β} (hmem : (a, b) ∈ l) :
    (l.find? fun p ↦ decide (p.1 = a)).map Prod.snd = some b := by
  induction l with
  | nil => simp at hmem
  | cons p rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hmem with rfl | hrest
      · simp
      · have hne : p.1 ≠ a := fun h ↦ hnodup.1 (h ▸ List.mem_map.mpr ⟨(a, b), hrest, rfl⟩)
        simp [hne, ih hnodup.2 hrest]

private lemma mem_of_find?_fst {α β : Type*} [DecidableEq α]
    {l : List (α × β)} {a : α} {b : β}
    (hl : (l.find? fun p ↦ decide (p.1 = a)).map Prod.snd = some b) :
    (a, b) ∈ l := by
  rcases Option.map_eq_some_iff.mp hl with ⟨p, hp, hpsnd⟩
  have hmem := List.mem_of_find?_eq_some hp
  have hdec : decide (p.1 = a) = true := List.find?_some (p := fun p : α × β ↦ decide (p.1 = a)) hp
  have heq : p.1 = a := of_decide_eq_true hdec
  rcases p with ⟨p1, p2⟩
  simp only at heq hpsnd
  subst heq; subst hpsnd
  exact hmem

private lemma usedV_eq_false_iff {Vₗ Eₗ V E : Type*} [DecidableEq V]
    (pm : PartialMatch Vₗ Eₗ V E) (x : V) :
    pm.usedV x = false ↔ x ∉ pm.onV.map Prod.snd := by
  unfold PartialMatch.usedV
  simp only [List.any_eq_false, decide_eq_true_eq, List.mem_map, not_exists, not_and]

private lemma usedE_eq_false_iff {Vₗ Eₗ V E : Type*} [DecidableEq E]
    (pm : PartialMatch Vₗ Eₗ V E) (x : E) :
    pm.usedE x = false ↔ x ∉ pm.onE.map Prod.snd := by
  unfold PartialMatch.usedE
  simp only [List.any_eq_false, decide_eq_true_eq, List.mem_map, not_exists, not_and]

private lemma rootCheck_eq_true_iff {Vₗ Eₗ V E : Type*}
    (L : GP2RuleGraph Vₗ Eₗ) (G : GP2HostGraph V E) (rootRefl : Bool) (v : Vₗ) (gv : V) :
    rootCheck L G rootRefl v gv = true ↔
      (L.isRoot v = true → G.isRoot gv = true) ∧
      (rootRefl = true → G.isRoot gv = true → L.isRoot v = true) := by
  unfold rootCheck
  cases L.isRoot v <;> cases G.isRoot gv <;> cases rootRefl <;> simp

/-- Soundness of `searchPlanRun`: every returned partial match satisfies `PMInvariant`. -/
theorem searchPlanRun_sound {Vₗ Eₗ V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq V] [DecidableEq E]
    {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E} (rep : HostGraphRep G)
    (rootRefl : Bool) {vs vs' : List Vₗ} {es es' : List Eₗ}
    {plan : List (SearchStep Vₗ Eₗ)}
    (hplan : PlanValid L vs es plan vs' es') :
    ∀ {pm : PartialMatch Vₗ Eₗ V E}, PMInvariant L G rootRefl vs es pm →
      ∀ pm' ∈ (searchPlanRun L G rep rootRefl plan pm).1,
        PMInvariant L G rootRefl vs' es' pm' := by
  induction hplan with
  | nil vs es =>
      intro pm hinv pm' hmem
      simp only [searchPlanRun, List.mem_singleton] at hmem
      exact hmem ▸ hinv
  | pickRoot v hv hroot hrest ih =>
      intro pm hinv pm' hmem
      simp only [searchPlanRun, mem_combineRuns_iff] at hmem
      rcases hmem with ⟨pm₁, hpm₁, hmem'⟩
      simp only [stepCandidates, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hpm₁
      rcases hpm₁ with ⟨x, ⟨hx_root, hx_unused⟩, rfl⟩
      have hx_isRoot : G.isRoot x = true := (rep.mem_rootList x).mp hx_root
      have hx_not_mem : x ∉ pm.onV.map Prod.snd := (usedV_eq_false_iff pm x).mp hx_unused
      rcases hinv with ⟨hV, hE, hVnd, hEnd, hVsnd, hEsnd, hrt, hinc⟩
      apply ih _ pm' hmem'
      refine ⟨by simp [hV], hE, List.nodup_cons.mpr ⟨hv, hVnd⟩, hEnd,
        List.nodup_cons.mpr ⟨hx_not_mem, hVsnd⟩, hEsnd, ?_, ?_⟩
      · intro w gw hw
        rcases List.mem_cons.mp hw with hEq | hmem_old
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨fun _ ↦ hx_isRoot, fun _ _ ↦ hroot⟩
        · exact hrt w gw hmem_old
      · intro e ge he
        exact ⟨List.mem_cons_of_mem _ (hinc e ge he).1,
          List.mem_cons_of_mem _ (hinc e ge he).2⟩
  | followOut u e v hu hv he hsrc htgt hrest ih =>
      intro pm hinv pm' hmem
      simp only [searchPlanRun, mem_combineRuns_iff] at hmem
      rcases hmem with ⟨pm₁, hpm₁, hmem'⟩
      simp only [stepCandidates] at hpm₁
      cases hl : pm.lookupV u with
      | none => simp [hl] at hpm₁
      | some gu =>
          simp only [hl, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpm₁
          rcases hpm₁ with ⟨ge, ⟨hge_out, ⟨hge_unused, hgv_unused⟩, hrc⟩, rfl⟩
          have hgu_mem : (u, gu) ∈ pm.onV := mem_of_find?_fst hl
          have hge_src : G.graph.src ge = gu := (rep.mem_outList gu ge).mp hge_out
          have hge_not : ge ∉ pm.onE.map Prod.snd := (usedE_eq_false_iff pm ge).mp hge_unused
          have hgv_not : G.graph.tgt ge ∉ pm.onV.map Prod.snd :=
            (usedV_eq_false_iff pm _).mp hgv_unused
          have hrc' := (rootCheck_eq_true_iff L G rootRefl v (G.graph.tgt ge)).mp hrc
          rcases hinv with ⟨hV, hE, hVnd, hEnd, hVsnd, hEsnd, hrt, hinc⟩
          apply ih _ pm' hmem'
          refine ⟨by simp [hV], by simp [hE], List.nodup_cons.mpr ⟨hv, hVnd⟩,
            List.nodup_cons.mpr ⟨he, hEnd⟩, List.nodup_cons.mpr ⟨hgv_not, hVsnd⟩,
            List.nodup_cons.mpr ⟨hge_not, hEsnd⟩, ?_, ?_⟩
          · intro w gw hw
            rcases List.mem_cons.mp hw with hEq | hmem_old
            · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact hrc'
            · exact hrt w gw hmem_old
          · intro e' ge' he'
            rcases List.mem_cons.mp he' with hEq | hmem_old
            · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact ⟨List.mem_cons_of_mem _ (by rw [hsrc, hge_src]; exact hgu_mem),
                by rw [htgt]; exact List.mem_cons_self⟩
            · exact ⟨List.mem_cons_of_mem _ (hinc e' ge' hmem_old).1,
                List.mem_cons_of_mem _ (hinc e' ge' hmem_old).2⟩
  | followIn u e v hu hv he htgt hsrc hrest ih =>
      intro pm hinv pm' hmem
      simp only [searchPlanRun, mem_combineRuns_iff] at hmem
      rcases hmem with ⟨pm₁, hpm₁, hmem'⟩
      simp only [stepCandidates] at hpm₁
      cases hl : pm.lookupV u with
      | none => simp [hl] at hpm₁
      | some gu =>
          simp only [hl, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpm₁
          rcases hpm₁ with ⟨ge, ⟨hge_in, ⟨hge_unused, hgv_unused⟩, hrc⟩, rfl⟩
          have hgu_mem : (u, gu) ∈ pm.onV := mem_of_find?_fst hl
          have hge_tgt : G.graph.tgt ge = gu := (rep.mem_inList gu ge).mp hge_in
          have hge_not : ge ∉ pm.onE.map Prod.snd := (usedE_eq_false_iff pm ge).mp hge_unused
          have hgv_not : G.graph.src ge ∉ pm.onV.map Prod.snd :=
            (usedV_eq_false_iff pm _).mp hgv_unused
          have hrc' := (rootCheck_eq_true_iff L G rootRefl v (G.graph.src ge)).mp hrc
          rcases hinv with ⟨hV, hE, hVnd, hEnd, hVsnd, hEsnd, hrt, hinc⟩
          apply ih _ pm' hmem'
          refine ⟨by simp [hV], by simp [hE], List.nodup_cons.mpr ⟨hv, hVnd⟩,
            List.nodup_cons.mpr ⟨he, hEnd⟩, List.nodup_cons.mpr ⟨hgv_not, hVsnd⟩,
            List.nodup_cons.mpr ⟨hge_not, hEsnd⟩, ?_, ?_⟩
          · intro w gw hw
            rcases List.mem_cons.mp hw with hEq | hmem_old
            · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact hrc'
            · exact hrt w gw hmem_old
          · intro e' ge' he'
            rcases List.mem_cons.mp he' with hEq | hmem_old
            · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact ⟨by rw [hsrc]; exact List.mem_cons_self,
                List.mem_cons_of_mem _ (by rw [htgt, hge_tgt]; exact hgu_mem)⟩
            · exact ⟨List.mem_cons_of_mem _ (hinc e' ge' hmem_old).1,
                List.mem_cons_of_mem _ (hinc e' ge' hmem_old).2⟩
  | matchEdgeOut e hsrc htgt he hrest ih =>
      intro pm hinv pm' hmem
      simp only [searchPlanRun, mem_combineRuns_iff] at hmem
      rcases hmem with ⟨pm₁, hpm₁, hmem'⟩
      simp only [stepCandidates] at hpm₁
      cases hl₁ : pm.lookupV (L.graph.src e) with
      | none => simp [hl₁] at hpm₁
      | some gu =>
          cases hl₂ : pm.lookupV (L.graph.tgt e) with
          | none => simp [hl₁, hl₂] at hpm₁
          | some gv =>
              simp only [hl₁, hl₂, List.mem_map, List.mem_filter, Bool.and_eq_true,
                Bool.not_eq_true', decide_eq_true_eq] at hpm₁
              rcases hpm₁ with ⟨ge, ⟨hge_out, hge_unused, hge_tgt⟩, rfl⟩
              have hgu_mem := mem_of_find?_fst hl₁
              have hgv_mem := mem_of_find?_fst hl₂
              have hge_src : G.graph.src ge = gu := (rep.mem_outList gu ge).mp hge_out
              have hge_not : ge ∉ pm.onE.map Prod.snd := (usedE_eq_false_iff pm ge).mp hge_unused
              rcases hinv with ⟨hV, hE, hVnd, hEnd, hVsnd, hEsnd, hrt, hinc⟩
              apply ih _ pm' hmem'
              refine ⟨hV, by simp [hE], hVnd, List.nodup_cons.mpr ⟨he, hEnd⟩, hVsnd,
                List.nodup_cons.mpr ⟨hge_not, hEsnd⟩, hrt, ?_⟩
              intro e' ge' he'
              rcases List.mem_cons.mp he' with hEq | hmem_old
              · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                exact ⟨hge_src ▸ hgu_mem, hge_tgt ▸ hgv_mem⟩
              · exact hinc e' ge' hmem_old
  | matchEdgeIn e hsrc htgt he hrest ih =>
      intro pm hinv pm' hmem
      simp only [searchPlanRun, mem_combineRuns_iff] at hmem
      rcases hmem with ⟨pm₁, hpm₁, hmem'⟩
      simp only [stepCandidates] at hpm₁
      cases hl₁ : pm.lookupV (L.graph.src e) with
      | none => simp [hl₁] at hpm₁
      | some gu =>
          cases hl₂ : pm.lookupV (L.graph.tgt e) with
          | none => simp [hl₁, hl₂] at hpm₁
          | some gv =>
              simp only [hl₁, hl₂, List.mem_map, List.mem_filter, Bool.and_eq_true,
                Bool.not_eq_true', decide_eq_true_eq] at hpm₁
              rcases hpm₁ with ⟨ge, ⟨hge_in, hge_unused, hge_src⟩, rfl⟩
              have hgu_mem := mem_of_find?_fst hl₁
              have hgv_mem := mem_of_find?_fst hl₂
              have hge_tgt : G.graph.tgt ge = gv := (rep.mem_inList gv ge).mp hge_in
              have hge_not : ge ∉ pm.onE.map Prod.snd := (usedE_eq_false_iff pm ge).mp hge_unused
              rcases hinv with ⟨hV, hE, hVnd, hEnd, hVsnd, hEsnd, hrt, hinc⟩
              apply ih _ pm' hmem'
              refine ⟨hV, by simp [hE], hVnd, List.nodup_cons.mpr ⟨he, hEnd⟩, hVsnd,
                List.nodup_cons.mpr ⟨hge_not, hEsnd⟩, hrt, ?_⟩
              intro e' ge' he'
              rcases List.mem_cons.mp he' with hEq | hmem_old
              · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                exact ⟨hge_src ▸ hgu_mem, hge_tgt ▸ hgv_mem⟩
              · exact hinc e' ge' hmem_old

private lemma unique_of_nodup_fst {α β : Type*} {l : List (α × β)}
    (h : (l.map Prod.fst).Nodup) {a : α} {b₁ b₂ : β}
    (h₁ : (a, b₁) ∈ l) (h₂ : (a, b₂) ∈ l) : b₁ = b₂ := by
  induction l with
  | nil => simp at h₁
  | cons p rest ih =>
      simp only [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp h₁ with hEq₁ | hr₁ <;> rcases List.mem_cons.mp h₂ with hEq₂ | hr₂
      · have := hEq₁.trans hEq₂.symm; exact (Prod.mk.inj this).2
      · exfalso
        have hp1 : p.1 = a := (Prod.mk.inj hEq₁).1.symm
        exact h.1 (hp1 ▸ List.mem_map.mpr ⟨(a, b₂), hr₂, rfl⟩)
      · exfalso
        have hp1 : p.1 = a := (Prod.mk.inj hEq₂).1.symm
        exact h.1 (hp1 ▸ List.mem_map.mpr ⟨(a, b₁), hr₁, rfl⟩)
      · exact ih h.2 hr₁ hr₂

private lemma unique_of_nodup_snd {α β : Type*} {l : List (α × β)}
    (h : (l.map Prod.snd).Nodup) {a₁ a₂ : α} {b : β}
    (h₁ : (a₁, b) ∈ l) (h₂ : (a₂, b) ∈ l) : a₁ = a₂ := by
  induction l with
  | nil => simp at h₁
  | cons p rest ih =>
      simp only [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp h₁ with hEq₁ | hr₁ <;> rcases List.mem_cons.mp h₂ with hEq₂ | hr₂
      · have := hEq₁.trans hEq₂.symm; exact (Prod.mk.inj this).1
      · exfalso
        have hp2 : p.2 = b := (Prod.mk.inj hEq₁).2.symm
        exact h.1 (hp2 ▸ List.mem_map.mpr ⟨(a₂, b), hr₂, rfl⟩)
      · exfalso
        have hp2 : p.2 = b := (Prod.mk.inj hEq₂).2.symm
        exact h.1 (hp2 ▸ List.mem_map.mpr ⟨(a₁, b), hr₁, rfl⟩)
      · exact ih h.2 hr₁ hr₂

/-- Extract a genuine `RootedPreMatch` from a complete `PartialMatch` satisfying `PMInvariant`. -/
def PartialMatch.toRootedPreMatch {Vₗ Eₗ V E : Type*} [DecidableEq Vₗ] [DecidableEq Eₗ]
    {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E} {rootRefl : Bool}
    {vs : List Vₗ} {es : List Eₗ} (pm : PartialMatch Vₗ Eₗ V E)
    (hinv : PMInvariant L G rootRefl vs es pm)
    (hcovV : ∀ v : Vₗ, v ∈ vs) (hcovE : ∀ e : Eₗ, e ∈ es) :
    { m : RootedPreMatch L G //
      (rootRefl = true → m.ReflectsRoots) ∧
      (∀ v, (v, m.onV v) ∈ pm.onV) ∧
      (∀ e, (e, m.onE e) ∈ pm.onE) } := by
  rcases hinv with ⟨hV, hE, hVnd, hEnd, hVsnd, hEsnd, hrt, hinc⟩
  have hV_ex : ∀ v : Vₗ, ∃ gv : V, pm.lookupV v = some gv := by
    intro v
    have hmem : v ∈ pm.onV.map Prod.fst := hV ▸ hcovV v
    rcases List.mem_map.mp hmem with ⟨⟨v', gv⟩, hp, rfl⟩
    exact ⟨gv, find?_fst_of_mem (hV ▸ hVnd) hp⟩
  have hE_ex : ∀ e : Eₗ, ∃ ge : E, pm.lookupE e = some ge := by
    intro e
    have hmem : e ∈ pm.onE.map Prod.fst := hE ▸ hcovE e
    rcases List.mem_map.mp hmem with ⟨⟨e', ge⟩, hp, rfl⟩
    exact ⟨ge, find?_fst_of_mem (hE ▸ hEnd) hp⟩
  let onV : Vₗ → V := fun v ↦ (pm.lookupV v).get (Option.isSome_iff_exists.mpr (hV_ex v))
  let onE : Eₗ → E := fun e ↦ (pm.lookupE e).get (Option.isSome_iff_exists.mpr (hE_ex e))
  have honV_mem : ∀ v, (v, onV v) ∈ pm.onV := fun v ↦
    mem_of_find?_fst (show pm.lookupV v = some (onV v) by simp [onV])
  have honE_mem : ∀ e, (e, onE e) ∈ pm.onE := fun e ↦
    mem_of_find?_fst (show pm.lookupE e = some (onE e) by simp [onE])
  refine ⟨⟨onV, onE, ?_, ?_, ?_, ?_, ?_⟩, ?_, honV_mem, honE_mem⟩
  · intro v₁ v₂ h
    exact unique_of_nodup_snd hVsnd (honV_mem v₁) (h ▸ honV_mem v₂)
  · intro e₁ e₂ h
    exact unique_of_nodup_snd hEsnd (honE_mem e₁) (h ▸ honE_mem e₂)
  · intro e
    exact unique_of_nodup_fst (hV ▸ hVnd) (hinc e (onE e) (honE_mem e)).1
      (honV_mem (L.graph.src e))
  · intro e
    exact unique_of_nodup_fst (hV ▸ hVnd) (hinc e (onE e) (honE_mem e)).2
      (honV_mem (L.graph.tgt e))
  · intro v hvr
    exact (hrt v (onV v) (honV_mem v)).1 hvr
  · intro hrefl
    rw [RootedPreMatch.reflectsRoots_iff]
    intro v hgr
    exact (hrt v (onV v) (honV_mem v)).2 hrefl hgr

/-- Agreement between a partial match and a target `RootedPreMatch`. -/
def PMAgreesWith {Vₗ Eₗ V E : Type*} {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E}
    (m : RootedPreMatch L G) (pm : PartialMatch Vₗ Eₗ V E) : Prop :=
  (∀ p ∈ pm.onV, m.onV p.1 = p.2) ∧ (∀ p ∈ pm.onE, m.onE p.1 = p.2)

/-- Empty partial match trivially agrees with any `RootedPreMatch`. -/
lemma pmAgreesWith_empty {Vₗ Eₗ V E : Type*} {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E}
    (m : RootedPreMatch L G) :
    PMAgreesWith m (.empty : PartialMatch Vₗ Eₗ V E) :=
  ⟨by simp [PartialMatch.empty], by simp [PartialMatch.empty]⟩

/-- Extract vertex agreement from `PMAgreesWith`. -/
lemma PMAgreesWith.onV_eq {Vₗ Eₗ V E : Type*} {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E}
    {m : RootedPreMatch L G} {pm : PartialMatch Vₗ Eₗ V E}
    (h : PMAgreesWith m pm) {v : Vₗ} {gv : V} (hv : (v, gv) ∈ pm.onV) :
    m.onV v = gv := h.1 (v, gv) hv

/-- Extract edge agreement from `PMAgreesWith`. -/
lemma PMAgreesWith.onE_eq {Vₗ Eₗ V E : Type*} {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E}
    {m : RootedPreMatch L G} {pm : PartialMatch Vₗ Eₗ V E}
    (h : PMAgreesWith m pm) {e : Eₗ} {ge : E} (he : (e, ge) ∈ pm.onE) :
    m.onE e = ge := h.2 (e, ge) he

private lemma mem_onV_of_agrees {Vₗ Eₗ V E : Type*}
    {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E} {rootRefl : Bool}
    {vs : List Vₗ} {es : List Eₗ} {pm : PartialMatch Vₗ Eₗ V E}
    {m : RootedPreMatch L G} (hinv : PMInvariant L G rootRefl vs es pm)
    (hag : PMAgreesWith m pm) {u : Vₗ} (hu : u ∈ vs) :
    (u, m.onV u) ∈ pm.onV := by
  have hmem_fst : u ∈ pm.onV.map Prod.fst := hinv.1 ▸ hu
  rcases List.mem_map.mp hmem_fst with ⟨⟨u', gu⟩, hup, hu'⟩
  simp only at hu'
  subst hu'
  exact (hag.1 (u', gu) hup) ▸ hup

private lemma unusedV_of_notin {Vₗ Eₗ V E : Type*} [DecidableEq V]
    {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E} {rootRefl : Bool}
    {vs : List Vₗ} {es : List Eₗ} {pm : PartialMatch Vₗ Eₗ V E}
    {m : RootedPreMatch L G} (hinv : PMInvariant L G rootRefl vs es pm)
    (hag : PMAgreesWith m pm) {v : Vₗ} (hv : v ∉ vs) :
    pm.usedV (m.onV v) = false := by
  rw [usedV_eq_false_iff]
  intro hmem
  rcases List.mem_map.mp hmem with ⟨⟨w, gw⟩, hp, hEq⟩
  simp only at hEq
  have : w = v := m.injV ((hag.1 (w, gw) hp).trans hEq)
  subst this
  exact hv (hinv.1 ▸ List.mem_map.mpr ⟨(w, gw), hp, rfl⟩)

private lemma unusedE_of_notin {Vₗ Eₗ V E : Type*} [DecidableEq E]
    {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E} {rootRefl : Bool}
    {vs : List Vₗ} {es : List Eₗ} {pm : PartialMatch Vₗ Eₗ V E}
    {m : RootedPreMatch L G} (hinv : PMInvariant L G rootRefl vs es pm)
    (hag : PMAgreesWith m pm) {e : Eₗ} (he : e ∉ es) :
    pm.usedE (m.onE e) = false := by
  rw [usedE_eq_false_iff]
  intro hmem
  rcases List.mem_map.mp hmem with ⟨⟨e', ge'⟩, hp, hEq⟩
  simp only at hEq
  have : e' = e := m.injE ((hag.2 (e', ge') hp).trans hEq)
  subst this
  exact he (hinv.2.1 ▸ List.mem_map.mpr ⟨(e', ge'), hp, rfl⟩)

/-- Completeness of `searchPlanRun`: every valid `RootedPreMatch` (respecting `rootRefl`) is
enumerated by `searchPlanRun`. -/
theorem searchPlanRun_complete {Vₗ Eₗ V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq Vₗ] [DecidableEq V] [DecidableEq E]
    {L : GP2RuleGraph Vₗ Eₗ} {G : GP2HostGraph V E} (rep : HostGraphRep G)
    (rootRefl : Bool) (m : RootedPreMatch L G) (hrefl : rootRefl = true → m.ReflectsRoots)
    {vs vs' : List Vₗ} {es es' : List Eₗ} {plan : List (SearchStep Vₗ Eₗ)}
    (hplan : PlanValid L vs es plan vs' es') :
    ∀ {pm : PartialMatch Vₗ Eₗ V E},
      PMInvariant L G rootRefl vs es pm →
      PMAgreesWith m pm →
      ∃ pm' ∈ (searchPlanRun L G rep rootRefl plan pm).1,
        PMInvariant L G rootRefl vs' es' pm' ∧ PMAgreesWith m pm' := by
  have hrefl' : rootRefl = true → ∀ v, G.isRoot (m.onV v) = true → L.isRoot v = true :=
    fun hr ↦ (m.reflectsRoots_iff).mp (hrefl hr)
  induction hplan with
  | nil vs es =>
      intro pm hinv hag
      exact ⟨pm, by simp [searchPlanRun], hinv, hag⟩
  | @pickRoot vs₀ es₀ _ _ _ v hv hroot hrest ih =>
      intro pm hinv hag
      have hroot_G : G.isRoot (m.onV v) = true := m.map_root v hroot
      have hmem_root : m.onV v ∈ rep.rootList := (rep.mem_rootList _).mpr hroot_G
      have hunused := unusedV_of_notin hinv hag hv
      let pm₁ : PartialMatch Vₗ Eₗ V E := ⟨(v, m.onV v) :: pm.onV, pm.onE⟩
      have hpm₁_cand : pm₁ ∈ (stepCandidates L G rep rootRefl (.pickRoot v) pm).1 := by
        simp only [stepCandidates, List.mem_map, List.mem_filter, Bool.not_eq_true']
        exact ⟨m.onV v, ⟨hmem_root, hunused⟩, rfl⟩
      have hinv₁ : PMInvariant L G rootRefl (v :: vs₀) es₀ pm₁ := by
        rcases hinv with ⟨hV, hE, hVnd, hEnd, hVsnd, hEsnd, hrt, hinc⟩
        refine ⟨by simp [pm₁, hV], hE, List.nodup_cons.mpr ⟨hv, hVnd⟩, hEnd,
          List.nodup_cons.mpr ⟨(usedV_eq_false_iff pm _).mp hunused, hVsnd⟩, hEsnd, ?_, ?_⟩
        · intro w gw hw
          rcases List.mem_cons.mp hw with hEq | hmem_old
          · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨fun _ ↦ hroot_G, fun _ _ ↦ hroot⟩
          · exact hrt w gw hmem_old
        · intro e ge he
          exact ⟨List.mem_cons_of_mem _ (hinc e ge he).1,
            List.mem_cons_of_mem _ (hinc e ge he).2⟩
      have hag₁ : PMAgreesWith m pm₁ :=
        ⟨fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ rfl) (hag.1 p), hag.2⟩
      rcases ih hinv₁ hag₁ with ⟨pm', hmem', hinv', hag'⟩
      exact ⟨pm', by simp only [searchPlanRun, mem_combineRuns_iff]; exact ⟨pm₁, hpm₁_cand, hmem'⟩,
        hinv', hag'⟩
  | @followOut vs₀ es₀ _ _ _ u e v hu hv he hsrc htgt hrest ih =>
      intro pm hinv hag
      have hu_mem := mem_onV_of_agrees hinv hag hu
      have hlu : pm.lookupV u = some (m.onV u) := find?_fst_of_mem (hinv.1 ▸ hinv.2.2.1) hu_mem
      have hge_out : m.onE e ∈ rep.outList (m.onV u) := by
        rw [rep.mem_outList, m.map_src, hsrc]
      have hge_tgt : G.graph.tgt (m.onE e) = m.onV v := by rw [m.map_tgt, htgt]
      have hge_unused := unusedE_of_notin hinv hag he
      have hgv_unused := unusedV_of_notin hinv hag hv
      have hrc : rootCheck L G rootRefl v (m.onV v) = true :=
        (rootCheck_eq_true_iff L G rootRefl v (m.onV v)).mpr ⟨m.map_root v, fun hr ↦ hrefl' hr v⟩
      let pm₁ : PartialMatch Vₗ Eₗ V E := ⟨(v, m.onV v) :: pm.onV, (e, m.onE e) :: pm.onE⟩
      have hpm₁_cand : pm₁ ∈ (stepCandidates L G rep rootRefl (.followOut u e v) pm).1 := by
        simp only [stepCandidates, hlu, List.mem_map, List.mem_filter, Bool.and_eq_true,
          Bool.not_eq_true']
        exact ⟨m.onE e, ⟨hge_out, ⟨hge_unused, hge_tgt ▸ hgv_unused⟩, hge_tgt ▸ hrc⟩,
          by simp [pm₁, hge_tgt]⟩
      have hinv₁ : PMInvariant L G rootRefl (v :: vs₀) (e :: es₀) pm₁ := by
        rcases hinv with ⟨hV, hE, hVnd, hEnd, hVsnd, hEsnd, hrt, hinc⟩
        refine ⟨by simp [pm₁, hV], by simp [pm₁, hE], List.nodup_cons.mpr ⟨hv, hVnd⟩,
          List.nodup_cons.mpr ⟨he, hEnd⟩,
          List.nodup_cons.mpr ⟨(usedV_eq_false_iff pm _).mp hgv_unused, hVsnd⟩,
          List.nodup_cons.mpr ⟨(usedE_eq_false_iff pm _).mp hge_unused, hEsnd⟩, ?_, ?_⟩
        · intro w gw hw
          rcases List.mem_cons.mp hw with hEq | hmem_old
          · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨m.map_root w, fun hr ↦ hrefl' hr w⟩
          · exact hrt w gw hmem_old
        · intro e' ge' he'
          rcases List.mem_cons.mp he' with hEq | hmem_old
          · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨List.mem_cons_of_mem _ (by rw [m.map_src, hsrc]; exact hu_mem),
              by rw [m.map_tgt, htgt]; exact List.mem_cons_self⟩
          · exact ⟨List.mem_cons_of_mem _ (hinc e' ge' hmem_old).1,
              List.mem_cons_of_mem _ (hinc e' ge' hmem_old).2⟩
      have hag₁ : PMAgreesWith m pm₁ :=
        ⟨fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ rfl) (hag.1 p),
         fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ rfl) (hag.2 p)⟩
      rcases ih hinv₁ hag₁ with ⟨pm', hmem', hinv', hag'⟩
      exact ⟨pm', by simp only [searchPlanRun, mem_combineRuns_iff]; exact ⟨pm₁, hpm₁_cand, hmem'⟩,
        hinv', hag'⟩
  | @followIn vs₀ es₀ _ _ _ u e v hu hv he htgt hsrc hrest ih =>
      intro pm hinv hag
      have hu_mem := mem_onV_of_agrees hinv hag hu
      have hlu : pm.lookupV u = some (m.onV u) := find?_fst_of_mem (hinv.1 ▸ hinv.2.2.1) hu_mem
      have hge_in : m.onE e ∈ rep.inList (m.onV u) := by
        rw [rep.mem_inList, m.map_tgt, htgt]
      have hge_src : G.graph.src (m.onE e) = m.onV v := by rw [m.map_src, hsrc]
      have hge_unused := unusedE_of_notin hinv hag he
      have hgv_unused := unusedV_of_notin hinv hag hv
      have hrc : rootCheck L G rootRefl v (m.onV v) = true :=
        (rootCheck_eq_true_iff L G rootRefl v (m.onV v)).mpr ⟨m.map_root v, fun hr ↦ hrefl' hr v⟩
      let pm₁ : PartialMatch Vₗ Eₗ V E := ⟨(v, m.onV v) :: pm.onV, (e, m.onE e) :: pm.onE⟩
      have hpm₁_cand : pm₁ ∈ (stepCandidates L G rep rootRefl (.followIn u e v) pm).1 := by
        simp only [stepCandidates, hlu, List.mem_map, List.mem_filter, Bool.and_eq_true,
          Bool.not_eq_true']
        exact ⟨m.onE e, ⟨hge_in, ⟨hge_unused, hge_src ▸ hgv_unused⟩, hge_src ▸ hrc⟩,
          by simp [pm₁, hge_src]⟩
      have hinv₁ : PMInvariant L G rootRefl (v :: vs₀) (e :: es₀) pm₁ := by
        rcases hinv with ⟨hV, hE, hVnd, hEnd, hVsnd, hEsnd, hrt, hinc⟩
        refine ⟨by simp [pm₁, hV], by simp [pm₁, hE], List.nodup_cons.mpr ⟨hv, hVnd⟩,
          List.nodup_cons.mpr ⟨he, hEnd⟩,
          List.nodup_cons.mpr ⟨(usedV_eq_false_iff pm _).mp hgv_unused, hVsnd⟩,
          List.nodup_cons.mpr ⟨(usedE_eq_false_iff pm _).mp hge_unused, hEsnd⟩, ?_, ?_⟩
        · intro w gw hw
          rcases List.mem_cons.mp hw with hEq | hmem_old
          · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨m.map_root w, fun hr ↦ hrefl' hr w⟩
          · exact hrt w gw hmem_old
        · intro e' ge' he'
          rcases List.mem_cons.mp he' with hEq | hmem_old
          · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨by rw [m.map_src, hsrc]; exact List.mem_cons_self,
              List.mem_cons_of_mem _ (by rw [m.map_tgt, htgt]; exact hu_mem)⟩
          · exact ⟨List.mem_cons_of_mem _ (hinc e' ge' hmem_old).1,
              List.mem_cons_of_mem _ (hinc e' ge' hmem_old).2⟩
      have hag₁ : PMAgreesWith m pm₁ :=
        ⟨fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ rfl) (hag.1 p),
         fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ rfl) (hag.2 p)⟩
      rcases ih hinv₁ hag₁ with ⟨pm', hmem', hinv', hag'⟩
      exact ⟨pm', by simp only [searchPlanRun, mem_combineRuns_iff]; exact ⟨pm₁, hpm₁_cand, hmem'⟩,
        hinv', hag'⟩
  | @matchEdgeOut vs₀ es₀ _ _ _ e hsrc htgt he hrest ih =>
      intro pm hinv hag
      have hsrc_mem := mem_onV_of_agrees hinv hag hsrc
      have htgt_mem := mem_onV_of_agrees hinv hag htgt
      have hl₁ : pm.lookupV (L.graph.src e) = some (m.onV (L.graph.src e)) :=
        find?_fst_of_mem (hinv.1 ▸ hinv.2.2.1) hsrc_mem
      have hl₂ : pm.lookupV (L.graph.tgt e) = some (m.onV (L.graph.tgt e)) :=
        find?_fst_of_mem (hinv.1 ▸ hinv.2.2.1) htgt_mem
      have hge_out : m.onE e ∈ rep.outList (m.onV (L.graph.src e)) :=
        (rep.mem_outList _ _).mpr (m.map_src e)
      have hge_unused := unusedE_of_notin hinv hag he
      let pm₁ : PartialMatch Vₗ Eₗ V E := ⟨pm.onV, (e, m.onE e) :: pm.onE⟩
      have hpm₁_cand : pm₁ ∈ (stepCandidates L G rep rootRefl (.matchEdgeOut e) pm).1 := by
        simp only [stepCandidates, hl₁, hl₂, List.mem_map, List.mem_filter, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_true_eq]
        exact ⟨m.onE e, ⟨hge_out, hge_unused, m.map_tgt e⟩, rfl⟩
      have hinv₁ : PMInvariant L G rootRefl vs₀ (e :: es₀) pm₁ := by
        rcases hinv with ⟨hV, hE, hVnd, hEnd, hVsnd, hEsnd, hrt, hinc⟩
        refine ⟨hV, by simp [pm₁, hE], hVnd, List.nodup_cons.mpr ⟨he, hEnd⟩, hVsnd,
          List.nodup_cons.mpr ⟨(usedE_eq_false_iff pm _).mp hge_unused, hEsnd⟩, hrt, ?_⟩
        intro e' ge' he'
        rcases List.mem_cons.mp he' with hEq | hmem_old
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨(m.map_src e').symm ▸ hsrc_mem, (m.map_tgt e').symm ▸ htgt_mem⟩
        · exact hinc e' ge' hmem_old
      have hag₁ : PMAgreesWith m pm₁ :=
        ⟨hag.1, fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ rfl) (hag.2 p)⟩
      rcases ih hinv₁ hag₁ with ⟨pm', hmem', hinv', hag'⟩
      exact ⟨pm', by simp only [searchPlanRun, mem_combineRuns_iff]; exact ⟨pm₁, hpm₁_cand, hmem'⟩,
        hinv', hag'⟩
  | @matchEdgeIn vs₀ es₀ _ _ _ e hsrc htgt he hrest ih =>
      intro pm hinv hag
      have hsrc_mem := mem_onV_of_agrees hinv hag hsrc
      have htgt_mem := mem_onV_of_agrees hinv hag htgt
      have hl₁ : pm.lookupV (L.graph.src e) = some (m.onV (L.graph.src e)) :=
        find?_fst_of_mem (hinv.1 ▸ hinv.2.2.1) hsrc_mem
      have hl₂ : pm.lookupV (L.graph.tgt e) = some (m.onV (L.graph.tgt e)) :=
        find?_fst_of_mem (hinv.1 ▸ hinv.2.2.1) htgt_mem
      have hge_in : m.onE e ∈ rep.inList (m.onV (L.graph.tgt e)) :=
        (rep.mem_inList _ _).mpr (m.map_tgt e)
      have hge_unused := unusedE_of_notin hinv hag he
      let pm₁ : PartialMatch Vₗ Eₗ V E := ⟨pm.onV, (e, m.onE e) :: pm.onE⟩
      have hpm₁_cand : pm₁ ∈ (stepCandidates L G rep rootRefl (.matchEdgeIn e) pm).1 := by
        simp only [stepCandidates, hl₁, hl₂, List.mem_map, List.mem_filter, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_true_eq]
        exact ⟨m.onE e, ⟨hge_in, hge_unused, m.map_src e⟩, rfl⟩
      have hinv₁ : PMInvariant L G rootRefl vs₀ (e :: es₀) pm₁ := by
        rcases hinv with ⟨hV, hE, hVnd, hEnd, hVsnd, hEsnd, hrt, hinc⟩
        refine ⟨hV, by simp [pm₁, hE], hVnd, List.nodup_cons.mpr ⟨he, hEnd⟩, hVsnd,
          List.nodup_cons.mpr ⟨(usedE_eq_false_iff pm _).mp hge_unused, hEsnd⟩, hrt, ?_⟩
        intro e' ge' he'
        rcases List.mem_cons.mp he' with hEq | hmem_old
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨(m.map_src e').symm ▸ hsrc_mem, (m.map_tgt e').symm ▸ htgt_mem⟩
        · exact hinc e' ge' hmem_old
      have hag₁ : PMAgreesWith m pm₁ :=
        ⟨hag.1, fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ rfl) (hag.2 p)⟩
      rcases ih hinv₁ hag₁ with ⟨pm', hmem', hinv', hag'⟩
      exact ⟨pm', by simp only [searchPlanRun, mem_combineRuns_iff]; exact ⟨pm₁, hpm₁_cand, hmem'⟩,
        hinv', hag'⟩

end Papers.arxiv_2002_02914
