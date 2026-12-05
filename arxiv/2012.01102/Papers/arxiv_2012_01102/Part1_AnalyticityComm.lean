module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Part1_AnalyticityRewrites

/-!
# Section 8: Context Commutation and Inner `ss↓`/`ss↑` Steps

This module proves the unified context-plug commutation and elimination lemmas (`StepContext`,
`step_commute_disjoint`, `step_commute_subfiber`, `step_elim_eq_fiber_empty`) together with
the inner `ss↓` and `ss↑` commutation/elimination lemmas used in the proof of analyticity.
-/

namespace Papers.arxiv_2012_01102

public section

/-! ### Prime module structural helpers -/

/-- A prime graph on `n ≥ 4` vertices has no isolated vertices. -/
public theorem primeGraph_no_isolated {n : ℕ} {P : SimpleGraph (Fin n)} (hn : 4 ≤ n)
    (hP : P.IsPrimeGraph) (i : Fin n) : ∃ j : Fin n, j ≠ i ∧ P.Adj i j := by
  by_contra h
  push Not at h
  have hmod : P.IsModule ({i}ᶜ : Set (Fin n)) := by
    intro z hz u v hu hv
    have hzi : z = i := by simpa using hz
    subst hzi
    exact iff_of_false (h u fun hEq ↦ hu (by simp [hEq])) (h v fun hEq ↦ hv (by simp [hEq]))
  rcases hP hmod with hu | hsub
  · exact (hu.symm ▸ Set.mem_univ i : i ∈ ({i}ᶜ : Set (Fin n))) rfl
  · let j₁ : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let j₂ : Fin n := if i.1 ≤ 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hj₁ : j₁ ≠ i := by by_cases h0 : i.1 = 0 <;> simp [j₁, h0, Fin.ext_iff]; omega
    have hj₂ : j₂ ≠ i := by by_cases h1' : i.1 ≤ 1 <;> simp [j₂, h1', Fin.ext_iff] <;> omega
    have hne : j₁ ≠ j₂ := by
      by_cases h0 : i.1 = 0
      · simp [j₁, j₂, h0, Fin.ext_iff]
      · by_cases h1' : i.1 ≤ 1 <;> simp [j₁, j₂, h0, h1', Fin.ext_iff]
    exact hne (hsub hj₁ hj₂)

/-- A prime module in `parGraph A B` lies wholly in `A` or wholly in `B`. -/
public theorem primeModule_subset_par {A B : Graph} {M : ℕ} {P : SimpleGraph (Fin M)}
    (pm : PrimeModule (parGraph A B) M P) :
    let e := SimpleGraph.FinVertexLabeledGraph.parIso A B
    (∀ u ∈ pm.support, ∃ a, e u = .inl a) ∨ (∀ u ∈ pm.support, ∃ b, e u = .inr b) := by
  intro e
  have hfib_side : ∀ k, (∀ u ∈ pm.fiber k, ∃ a, e u = .inl a) ∨
      (∀ u ∈ pm.fiber k, ∃ b, e u = .inr b) := by
    intro k; by_contra h; push Not at h
    rcases h with ⟨⟨u, hu, huL⟩, ⟨v, hv, hvR⟩⟩
    have hu' : ∃ b, e u = .inr b := by
      cases h' : e u with | inl a => exact False.elim (huL a h') | inr b => exact ⟨b, rfl⟩
    have hv' : ∃ a, e v = .inl a := by
      cases h' : e v with | inl a => exact ⟨a, rfl⟩ | inr b => exact False.elim (hvR b h')
    obtain ⟨j, hjk, hPjk⟩ := primeGraph_no_isolated pm.hn pm.hP k
    obtain ⟨w, hw⟩ := pm.nonempty j
    have hadj_u := (pm.cross_adj k j hjk.symm u hu w hw).mpr hPjk
    have hadj_v := (pm.cross_adj k j hjk.symm v hv w hw).mpr hPjk
    rw [← e.map_adj_iff] at hadj_u hadj_v
    rcases hu' with ⟨bu, hbu⟩; rcases hv' with ⟨av, hav⟩
    rw [hbu] at hadj_u; rw [hav] at hadj_v
    cases hw' : e w with
    | inl aw =>
      rw [hw'] at hadj_u
      exact SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _ hadj_u
    | inr bw =>
      rw [hw'] at hadj_v
      exact SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _ hadj_v
  let I : Set (Fin M) := {k | ∀ u ∈ pm.fiber k, ∃ a, e u = .inl a}
  have hI_mod : P.IsModule I := by
    intro z hz k₁ k₂ hk₁ hk₂
    have hzR : ∀ w ∈ pm.fiber z, ∃ b, e w = .inr b := (hfib_side z).resolve_left hz
    have hno : ∀ k ∈ I, ¬ P.Adj z k := fun k hk hzk ↦ by
      obtain ⟨w, hw⟩ := pm.nonempty z; obtain ⟨u, hu⟩ := pm.nonempty k
      have hadj := (pm.cross_adj z k (P.ne_of_adj hzk) w hw u hu).mpr hzk
      rw [← e.map_adj_iff] at hadj
      obtain ⟨bw, hbw⟩ := hzR w hw; obtain ⟨au, hau⟩ := hk u hu
      rw [hbw, hau] at hadj; exact SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _ hadj
    exact iff_of_false (hno k₁ hk₁) (hno k₂ hk₂)
  rcases pm.hP hI_mod with hu | hsub
  · left; intro u hmem; rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
    exact (hu.symm ▸ Set.mem_univ k : k ∈ I) u hk
  · by_cases hne : I.Nonempty
    · obtain ⟨k₀, hk₀I⟩ := hne
      obtain ⟨j, hjk, hPjk⟩ := primeGraph_no_isolated pm.hn pm.hP k₀
      have hjR : ∀ w ∈ pm.fiber j, ∃ b, e w = .inr b :=
        (hfib_side j).resolve_left (fun hjI ↦ hjk (hsub hjI hk₀I))
      obtain ⟨u, hu⟩ := pm.nonempty k₀; obtain ⟨w, hw⟩ := pm.nonempty j
      have hadj := (pm.cross_adj k₀ j hjk.symm u hu w hw).mpr hPjk
      rw [← e.map_adj_iff] at hadj
      obtain ⟨au, hau⟩ := hk₀I u hu; obtain ⟨bw, hbw⟩ := hjR w hw
      rw [hau, hbw] at hadj
      exact False.elim (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _ hadj)
    · right; intro u hu; rcases Set.mem_iUnion.mp hu with ⟨k, hk⟩
      exact (hfib_side k).resolve_left (fun hkI ↦ hne ⟨k, hkI⟩) u hk

/-- The plugged subgraph `X` forms a module in `contextPlug C R X`. -/
public theorem plug_right_isModule (C : Graph) (R : Set (Fin C.card)) (X : Graph) :
    let e := SimpleGraph.FinVertexLabeledGraph.plugIso C R X
    IsModule (contextPlug C R X) {v | ∃ x, e v = .inr x} := by
  intro e z hz u v hu hv
  rcases hu with ⟨xu, hxu⟩; rcases hv with ⟨xv, hxv⟩
  cases hze : e z with
  | inr xz => exact False.elim (hz ⟨xz, hze⟩)
  | inl cz =>
    rw [← e.map_adj_iff, ← e.map_adj_iff, hze, hxu, hxv,
      SimpleGraph.LabeledGraph.plug_adj_inl_inr, SimpleGraph.LabeledGraph.plug_adj_inl_inr]

/-- A single-vertex atom graph has empty `badMultiset`. -/
public theorem badMultiset_atomGraph_eq_zero (G : Graph) (a : Atom) :
    badMultiset G (atomGraph a) = 0 := by
  rw [badMultiset_eq_zero_iff]; intro r R hr hR
  obtain ⟨f⟩ := hR.nonempty_embedding
  have hle := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_fin, Fintype.card_fin] at hle; change r ≤ 1 at hle; omega

/-- Uniform re-contextualization interface for any `GSplusStep H' H`. -/
public structure StepContext (G H' H : Graph) where
  /-- Outer context graph `C`. -/
  C : Graph
  /-- Module vertex subset `R` of `C` marking the hole. -/
  R : Set (Fin C.card)
  /-- Premise redex graph `X` plugged into the hole. -/
  X : Graph
  /-- Conclusion contractum graph `Y` plugged into the hole. -/
  Y : Graph
  /-- Non-emptiness of the contractum graph `Y`. -/
  hY : 0 < Y.card
  /-- Isomorphism identifying the premise `H'` with `C{X}` at hole `R`. -/
  e1 : GraphIso H' (contextPlug C R X)
  /-- Isomorphism identifying the conclusion `H` with `C{Y}` at hole `R`. -/
  e2 : GraphIso H (contextPlug C R Y)
  /-- Multiset of bad primes introduced by the underlying step relative to `G`. -/
  introVal : Multiset ℕ
  /-- Re-contextualization constructor rebuilding the step inside any context `(C', R')`. -/
  mkStep : ∀ (C' : Graph) (R' : Set (Fin C'.card)) {H₁ H₂ : Graph},
    GraphIso H₁ (contextPlug C' R' X) → GraphIso H₂ (contextPlug C' R' Y) →
    { s' : GSplusStep H₁ H₂ // s'.intro G = introVal }
  /-- An empty redex `X` introduces no bad primes. -/
  empty_intro : X.card = 0 → introVal = 0

/-- Build a `StepContext` from any `GSplusStep`. -/
@[expose] public noncomputable def stepContextOf {G H' H : Graph} (s : GSplusStep H' H) :
    { sc : StepContext G H' H // sc.introVal = s.intro G } := by
  cases s with
  | aidrStep C R a e1 e2 =>
    have hY : 0 < (parGraph (atomGraph (atomDual a)) (atomGraph a)).card := by
      change 0 < (SimpleGraph.FinVertexLabeledGraph.par _ _).card
      rw [SimpleGraph.FinVertexLabeledGraph.par_card]; simp
    refine ⟨⟨C, R, unitGraph, parGraph (atomGraph (atomDual a)) (atomGraph a), hY,
      e1.trans (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty C R).symm, e2, 0,
      fun C' R' _ _ e1' e2' ↦
        ⟨.aidrStep C' R' a (e1'.trans (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty C' R')) e2',
          by simp⟩,
      fun _ ↦ rfl⟩, by simp⟩
  | ssdrStep C R B S A hS hA e1 e2 =>
    have hY : 0 < (parGraph B A).card := by
      change 0 < (SimpleGraph.FinVertexLabeledGraph.par B A).card
      rw [SimpleGraph.FinVertexLabeledGraph.par_card]; exact Nat.add_pos_right _ hA
    refine ⟨⟨C, R, contextPlug B S A, parGraph B A, hY, e1, e2, ssdrBadIntro G B S,
      fun C' R' _ _ e1' e2' ↦ ⟨.ssdrStep C' R' B S A hS hA e1' e2', by simp⟩,
      fun h0 ↦ by
        have hpos : 0 < (contextPlug B S A).card := by
          change 0 < (SimpleGraph.FinVertexLabeledGraph.plug B S A).card
          rw [SimpleGraph.FinVertexLabeledGraph.plug_card]; exact Nat.add_pos_right _ hA
        exact False.elim (Nat.ne_of_gt hpos h0)⟩, by simp⟩
  | ssurStep C R B S A hS hA e1 e2 =>
    have hY : 0 < (contextPlug B S A).card := by
      change 0 < (SimpleGraph.FinVertexLabeledGraph.plug B S A).card
      rw [SimpleGraph.FinVertexLabeledGraph.plug_card]; exact Nat.add_pos_right _ hA
    refine ⟨⟨C, R, tensGraph B A, contextPlug B S A, hY, e1, e2, 0,
      fun C' R' _ _ e1' e2' ↦ ⟨.ssurStep C' R' B S A hS hA e1' e2', by simp⟩,
      fun _ ↦ rfl⟩, by simp⟩
  | pdrStep C R Q M N hn hQ hM e1 e2 =>
    have hY : 0 < (parGraph (skeletonCompose Qᶜ M) (skeletonCompose Q N)).card := by
      change 0 < (SimpleGraph.FinVertexLabeledGraph.par _ _).card
      rw [SimpleGraph.FinVertexLabeledGraph.par_card]
      have hL : 0 < (skeletonCompose Qᶜ M).card := by
        let i0 : Fin _ := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 4) hn⟩
        let eC := SimpleGraph.FinVertexLabeledGraph.composeIso Qᶜ M
        exact Fin.pos (eC.symm ⟨i0, ⟨0, hM i0⟩⟩)
      exact Nat.add_pos_left hL _
    refine ⟨⟨C, R, bigTensGraph (fun i ↦ parGraph (M i) (N i)),
      parGraph (skeletonCompose Qᶜ M) (skeletonCompose Q N), hY, e1, e2, 0,
      fun C' R' _ _ e1' e2' ↦ ⟨.pdrStep C' R' Q M N hn hQ hM e1' e2', by simp⟩,
      fun _ ↦ rfl⟩, by simp⟩

/-! ### Unified Case A & Case B: context commutation and empty-premise elimination -/

/-- Helper isomorphism: deleting edges between two subsets of `C` commutes with `contextPlug C R Z`
(with adjusted attachment set `R'` if `Z` belongs to one of the two subsets). -/
public noncomputable def delEdges_plug_context_iso (C Z : Graph) (R R' : Set (Fin C.card))
    (A B : Set (Fin C.card)) (U V : Set (Fin (contextPlug C R Z).card))
    (hUV_inl : ∀ w c, SimpleGraph.FinVertexLabeledGraph.plugIso C R Z w = .inl c →
      (w ∈ U ↔ c ∈ A) ∧ (w ∈ V ↔ c ∈ B))
    (hUV_inr : ∀ w₁ w₂ z₁ z₂,
      SimpleGraph.FinVertexLabeledGraph.plugIso C R Z w₁ = .inr z₁ →
      SimpleGraph.FinVertexLabeledGraph.plugIso C R Z w₂ = .inr z₂ →
      ¬ ((w₁ ∈ U ∧ w₂ ∈ V) ∨ (w₁ ∈ V ∧ w₂ ∈ U)))
    (hR' : ∀ c w z, SimpleGraph.FinVertexLabeledGraph.plugIso C R Z w = .inr z →
      (c ∈ R' ↔ c ∈ R ∧ ¬ ((c ∈ A ∧ w ∈ V) ∨ (c ∈ B ∧ w ∈ U)))) :
    GraphIso (delEdgesBetween (contextPlug C R Z) U V)
      (contextPlug (delEdgesBetween C A B) R' Z) := by
  let e1 := SimpleGraph.FinVertexLabeledGraph.plugIso C R Z
  let e2 := SimpleGraph.FinVertexLabeledGraph.plugIso (delEdgesBetween C A B) R' Z
  let eId : Fin C.card ⊕ Fin Z.card ≃ Fin (delEdgesBetween C A B).card ⊕ Fin Z.card := Equiv.refl _
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv (e1.toEquiv.trans (eId.trans e2.toEquiv.symm)) ?_ ?_
  · intro u₀ v₀
    suffices ∀ u v : Fin (contextPlug C R Z).card,
        (contextPlug (delEdgesBetween C A B) R' Z).graph.Adj
          (e2.symm (eId (e1 u))) (e2.symm (eId (e1 v))) ↔
        ((contextPlug C R Z).graph.Adj u v ∧
          ¬ ((u ∈ U ∧ v ∈ V) ∨ (u ∈ V ∧ v ∈ U))) from this u₀ v₀
    intro u v
    rw [← e2.map_adj_iff, e2.apply_symm_apply, e2.apply_symm_apply, ← e1.map_adj_iff]
    cases hu : e1 u with
    | inl cu =>
      obtain ⟨huU, huV⟩ := hUV_inl u cu hu
      cases hv : e1 v with
      | inl cv =>
        obtain ⟨hvU, hvV⟩ := hUV_inl v cv hv
        change (delEdgesBetween C A B).graph.Adj cu cv ↔ _
        rw [delEdgesBetween_adj, SimpleGraph.LabeledGraph.plug_adj_inl_inl, huU, huV, hvU, hvV]
      | inr zv =>
        change cu ∈ R' ↔
          (C.toLabeledGraph.plug R Z.toLabeledGraph).graph.Adj (.inl cu) (.inr zv) ∧ _
        rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr, huU, huV, hR' cu v zv hv]
    | inr zu =>
      cases hv : e1 v with
      | inl cv =>
        obtain ⟨hvU, hvV⟩ := hUV_inl v cv hv
        change cv ∈ R' ↔
          (C.toLabeledGraph.plug R Z.toLabeledGraph).graph.Adj (.inr zu) (.inl cv) ∧ _
        rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl, hvU, hvV, hR' cv u zu hu]
        tauto
      | inr zv =>
        have hno := hUV_inr u v zu zv hu hv
        change Z.graph.Adj zu zv ↔ _
        rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr]
        tauto
  · intro u₀
    suffices ∀ u : Fin (contextPlug C R Z).card,
        (contextPlug (delEdgesBetween C A B) R' Z).toLabeledGraph.label (e2.symm (eId (e1 u))) =
        (contextPlug C R Z).toLabeledGraph.label u from this u₀
    intro u; rw [← e2.map_label, e2.apply_symm_apply, ← e1.map_label]; cases e1 u <;> rfl

private lemma primeModulePullback_support_sdiff {X Y : Graph} (e : GraphIso X Y)
    {M : ℕ} {P : SimpleGraph (Fin M)} (pm : PrimeModule Y M P) (i₀ : Fin M) :
    (primeModulePullback e pm).support \ (primeModulePullback e pm).fiber i₀ =
      e.toEquiv ⁻¹' (pm.support \ pm.fiber i₀) := by
  ext v
  rw [Set.mem_sdiff, Set.mem_preimage, Set.mem_sdiff, PrimeModule.support_def,
    PrimeModule.support_def]
  simp only [Set.mem_iUnion]
  rfl

private lemma primeModulePullback_symm_support_sdiff {X Y : Graph} (e : GraphIso X Y)
    {M : ℕ} {P : SimpleGraph (Fin M)} (pm : PrimeModule X M P) (i₀ : Fin M) :
    pm.support \ pm.fiber i₀ =
      e.toEquiv ⁻¹' ((primeModulePullback e.symm pm).support \
        (primeModulePullback e.symm pm).fiber i₀) := by
  ext v
  have hss : e.symm.toEquiv (e.toEquiv v) = v := e.symm_apply_apply v
  rw [Set.mem_sdiff, Set.mem_preimage, Set.mem_sdiff, PrimeModule.support_def,
    PrimeModule.support_def]
  simp only [Set.mem_iUnion]
  change ((∃ i, v ∈ pm.fiber i) ∧ v ∉ pm.fiber i₀) ↔
    (∃ i, e.symm.toEquiv (e.toEquiv v) ∈ pm.fiber i) ∧
      e.symm.toEquiv (e.toEquiv v) ∉ pm.fiber i₀
  rw [hss]

private lemma primeModulePullback_symm_fiber {X Y : Graph} (e : GraphIso X Y)
    {M : ℕ} {P : SimpleGraph (Fin M)} (pm : PrimeModule X M P) (i₀ : Fin M) :
    pm.fiber i₀ = e.toEquiv ⁻¹' ((primeModulePullback e.symm pm).fiber i₀) := by
  ext v
  have hss : e.symm.toEquiv (e.toEquiv v) = v := e.symm_apply_apply v
  change v ∈ pm.fiber i₀ ↔ e.symm.toEquiv (e.toEquiv v) ∈ pm.fiber i₀
  rw [hss]

/-- Context commutation when `V_Y` is disjoint from `pm.support`. -/
public theorem step_commute_disjoint {G H' H : Graph} (sc : StepContext G H' H)
    {M : ℕ} {P : SimpleGraph (Fin M)} (pm : PrimeModule H M P) (i₀ : Fin M)
    (hdisj : Disjoint {v | ∃ y, SimpleGraph.FinVertexLabeledGraph.plugIso sc.C sc.R sc.Y
      (sc.e2 v) = .inr y} pm.support) :
    ∃ (pm' : PrimeModule H' M P)
      (c : GSplusChain (delEdgesBetween H' (pm'.fiber i₀) (pm'.support \ pm'.fiber i₀))
        (delEdgesBetween H (pm.fiber i₀) (pm.support \ pm.fiber i₀))),
      c.measure G ≤ sc.introVal := by
  classical
  let eY := SimpleGraph.FinVertexLabeledGraph.plugIso sc.C sc.R sc.Y
  let eX := SimpleGraph.FinVertexLabeledGraph.plugIso sc.C sc.R sc.X
  let pmCY := primeModulePullback sc.e2.symm pm
  have hCY_inl : ∀ k, ∀ v ∈ pmCY.fiber k, ∃ c, eY v = .inl c := by
    intro k v hv; cases h : eY v with
    | inl c => exact ⟨c, rfl⟩
    | inr y =>
      have hss : sc.e2 (sc.e2.symm.toEquiv v) = v := sc.e2.apply_symm_apply v
      exact False.elim (Set.disjoint_left.mp hdisj
        ⟨y, by rw [hss]; exact h⟩ (Set.mem_iUnion.mpr ⟨k, hv⟩))
  let fibC : Fin M → Set (Fin sc.C.card) := fun k ↦ {c | eY.symm (.inl c) ∈ pmCY.fiber k}
  let UC : Set (Fin sc.C.card) := ⋃ k, fibC k
  have hfibC_ne : ∀ k, (fibC k).Nonempty := fun k ↦ by
    obtain ⟨v, hv⟩ := pmCY.nonempty k; obtain ⟨c, hc⟩ := hCY_inl k v hv
    exact ⟨c, by
      change eY.symm (.inl c) ∈ pmCY.fiber k
      rwa [eY.injective ((eY.apply_symm_apply _).trans hc.symm)]⟩
  have hR_unif : ∀ u ∈ UC, ∀ v ∈ UC, u ∈ sc.R ↔ v ∈ sc.R := by
    intro u hu v hv
    let y0 : Fin sc.Y.card := ⟨0, sc.hY⟩
    rcases Set.mem_iUnion.mp hu with ⟨ku, hku⟩; rcases Set.mem_iUnion.mp hv with ⟨kv, hkv⟩
    have hyout : eY.symm (.inr y0) ∉ pmCY.support := fun hmem ↦ by
      rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
      obtain ⟨c, hc⟩ := hCY_inl k _ hk; rw [eY.apply_symm_apply] at hc; cases hc
    have hm := pmCY.isModule hyout (Set.mem_iUnion.mpr ⟨ku, hku⟩) (Set.mem_iUnion.mpr ⟨kv, hkv⟩)
    rwa [← eY.map_adj_iff, ← eY.map_adj_iff, eY.apply_symm_apply, eY.apply_symm_apply,
      eY.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inr_inl,
      SimpleGraph.LabeledGraph.plug_adj_inr_inl] at hm
  let pmCX : PrimeModule (contextPlug sc.C sc.R sc.X) M P :=
    { hn := pm.hn, hP := pm.hP
      fiber := fun k ↦ {v | ∃ c ∈ fibC k, eX v = .inl c}
      nonempty := fun k ↦ by
        obtain ⟨c, hc⟩ := hfibC_ne k; exact ⟨eX.symm (.inl c), c, hc, eX.apply_symm_apply _⟩
      disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun v ⟨c₁, hc₁, hv₁⟩ ⟨c₂, hc₂, hv₂⟩ ↦ by
        rw [hv₁] at hv₂; cases Sum.inl.inj hv₂; exact (pmCY.disjoint i j hij).le_bot ⟨hc₁, hc₂⟩
      cross_adj := fun i j hij u ⟨cu, hcu, hu⟩ v ⟨cv, hcv, hv⟩ ↦ by
        rw [← eX.map_adj_iff, hu, hv, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
        have := pmCY.cross_adj i j hij _ hcu _ hcv
        rwa [← eY.map_adj_iff, eY.apply_symm_apply, eY.apply_symm_apply,
          SimpleGraph.LabeledGraph.plug_adj_inl_inl] at this
      isModule := fun {z} hz {u v} hu hv ↦ by
        rcases Set.mem_iUnion.mp hu with ⟨ku, cu, hcu, hzu⟩
        rcases Set.mem_iUnion.mp hv with ⟨kv, cv, hcv, hzv⟩
        rw [← eX.map_adj_iff, ← eX.map_adj_iff, hzu, hzv]
        cases hz' : eX z with
        | inr xz =>
          rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
          exact hR_unif cu (Set.mem_iUnion.mpr ⟨ku, hcu⟩) cv (Set.mem_iUnion.mpr ⟨kv, hcv⟩)
        | inl cz =>
          rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
          have hcz : eY.symm (.inl cz) ∉ pmCY.support := fun hmem ↦ by
            rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
            exact hz (Set.mem_iUnion.mpr ⟨k, cz, hk, hz'⟩)
          have hm := pmCY.isModule hcz (Set.mem_iUnion.mpr ⟨ku, hcu⟩) (Set.mem_iUnion.mpr ⟨kv, hcv⟩)
          rwa [← eY.map_adj_iff, ← eY.map_adj_iff, eY.apply_symm_apply, eY.apply_symm_apply,
            eY.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hm }
  let pm' := primeModulePullback sc.e1 pmCX
  let C' := delEdgesBetween sc.C (fibC i₀) (UC \ fibC i₀)
  have hCX_iso : GraphIso
      (delEdgesBetween (contextPlug sc.C sc.R sc.X) (pmCX.fiber i₀) (pmCX.support \ pmCX.fiber i₀))
      (contextPlug C' sc.R sc.X) :=
    delEdges_plug_context_iso sc.C sc.X sc.R sc.R (fibC i₀) (UC \ fibC i₀)
      (pmCX.fiber i₀) (pmCX.support \ pmCX.fiber i₀)
      (fun w c hw ↦
        ⟨⟨(fun hmem ↦ by
            rcases hmem with ⟨c', hc', he⟩
            rw [hw] at he; cases Sum.inl.inj he; exact hc'),
          fun hc ↦ ⟨c, hc, hw⟩⟩,
        ⟨(fun ⟨hmem, hn⟩ ↦ by
            rcases Set.mem_iUnion.mp hmem with ⟨k, c', hc', he⟩
            rw [hw] at he; cases Sum.inl.inj he
            exact ⟨Set.mem_iUnion.mpr ⟨k, hc'⟩, fun hi ↦ hn ⟨c, hi, hw⟩⟩),
          (fun ⟨hcU, hcn⟩ ↦ by
            rcases Set.mem_iUnion.mp hcU with ⟨k, hk⟩
            refine ⟨Set.mem_iUnion.mpr ⟨k, c, hk, hw⟩, fun hmem ↦ ?_⟩
            rcases hmem with ⟨c', hc', he⟩
            rw [hw] at he; cases Sum.inl.inj he; exact hcn hc')⟩⟩)
      (fun w₁ w₂ z₁ z₂ h₁ h₂ h ↦ by
        rcases h with ⟨⟨_, _, he⟩, _⟩ | ⟨_, ⟨_, _, he⟩⟩
        · rw [h₁] at he; cases he
        · rw [h₂] at he; cases he)
      (fun c w z hw ↦ by
        have h1 : w ∉ pmCX.fiber i₀ := fun hmem ↦ by
          rcases hmem with ⟨_, _, he⟩; rw [hw] at he; cases he
        have h2 : w ∉ pmCX.support \ pmCX.fiber i₀ := fun ⟨hm, _⟩ ↦ by
          rcases Set.mem_iUnion.mp hm with ⟨_, _, _, he⟩; rw [hw] at he; cases he
        tauto)
  have hCY_iso : GraphIso
      (delEdgesBetween (contextPlug sc.C sc.R sc.Y) (pmCY.fiber i₀) (pmCY.support \ pmCY.fiber i₀))
      (contextPlug C' sc.R sc.Y) :=
    delEdges_plug_context_iso sc.C sc.Y sc.R sc.R (fibC i₀) (UC \ fibC i₀)
      (pmCY.fiber i₀) (pmCY.support \ pmCY.fiber i₀)
      (fun w c hw ↦ by
        have hw' : w = eY.symm (.inl c) := eY.injective (hw.trans (eY.apply_symm_apply _).symm)
        refine ⟨⟨fun h ↦ by change eY.symm (.inl c) ∈ pmCY.fiber i₀; rwa [← hw'],
            fun h ↦ by rwa [hw']⟩,
          ⟨fun ⟨hm, hn⟩ ↦ ?_, fun ⟨hcU, hcn⟩ ↦ ?_⟩⟩
        · rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
          exact ⟨Set.mem_iUnion.mpr ⟨k, by change eY.symm (.inl c) ∈ pmCY.fiber k; rwa [← hw']⟩,
            fun hi ↦ hn (by rwa [hw'])⟩
        · rcases Set.mem_iUnion.mp hcU with ⟨k, hk⟩
          exact ⟨Set.mem_iUnion.mpr ⟨k, by rwa [hw']⟩,
            fun hi ↦ hcn (by change eY.symm (.inl c) ∈ pmCY.fiber i₀; rwa [← hw'])⟩)
      (fun w₁ w₂ z₁ z₂ h₁ h₂ h ↦ by
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · obtain ⟨_, hc⟩ := hCY_inl i₀ w₁ h1; rw [h₁] at hc; cases hc
        · obtain ⟨_, hc⟩ := hCY_inl i₀ w₂ h2; rw [h₂] at hc; cases hc)
      (fun c w z hw ↦ by
        have h1 : w ∉ pmCY.fiber i₀ := fun h ↦ by
          obtain ⟨_, hc⟩ := hCY_inl i₀ w h; rw [hw] at hc; cases hc
        have h2 : w ∉ pmCY.support \ pmCY.fiber i₀ := fun ⟨hm, _⟩ ↦ by
          rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
          obtain ⟨_, hc⟩ := hCY_inl k w hk; rw [hw] at hc; cases hc
        tauto)
  have hpre1 : pm'.support \ pm'.fiber i₀ = sc.e1.toEquiv ⁻¹' (pmCX.support \ pmCX.fiber i₀) :=
    primeModulePullback_support_sdiff sc.e1 pmCX i₀
  have hpre2 : pm.support \ pm.fiber i₀ = sc.e2.toEquiv ⁻¹' (pmCY.support \ pmCY.fiber i₀) :=
    primeModulePullback_symm_support_sdiff sc.e2 pm i₀
  have hpre2f : pm.fiber i₀ = sc.e2.toEquiv ⁻¹' (pmCY.fiber i₀) :=
    primeModulePullback_symm_fiber sc.e2 pm i₀
  let eDel1 : GraphIso (delEdgesBetween H' (pm'.fiber i₀) (pm'.support \ pm'.fiber i₀))
      (contextPlug C' sc.R sc.X) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hpre1]; rfl)).trans
      ((delEdgesBetween_iso_preimage sc.e1 (pmCX.fiber i₀) (pmCX.support \ pmCX.fiber i₀)).trans
        hCX_iso)
  let eDel2 : GraphIso (delEdgesBetween H (pm.fiber i₀) (pm.support \ pm.fiber i₀))
      (contextPlug C' sc.R sc.Y) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hpre2, hpre2f])).trans
      ((delEdgesBetween_iso_preimage sc.e2 (pmCY.fiber i₀) (pmCY.support \ pmCY.fiber i₀)).trans
        hCY_iso)
  obtain ⟨s', hs'⟩ := sc.mkStep C' sc.R eDel1 eDel2
  exact ⟨pm', .single s', by rw [GSplusChain.measure_single, hs']⟩

/-- Context commutation when `V_Y` is contained in a fiber `pm.fiber j` with a remaining witness. -/
public theorem step_commute_subfiber {G H' H : Graph} (sc : StepContext G H' H)
    {M : ℕ} {P : SimpleGraph (Fin M)} (pm : PrimeModule H M P) (i₀ j : Fin M)
    (hsub : {v | ∃ y, SimpleGraph.FinVertexLabeledGraph.plugIso sc.C sc.R sc.Y (sc.e2 v) = .inr y}
      ⊆ pm.fiber j)
    (hrem : 0 < sc.X.card ∨ (pm.fiber j \
      {v | ∃ y, SimpleGraph.FinVertexLabeledGraph.plugIso sc.C sc.R sc.Y (sc.e2 v) =
        .inr y}).Nonempty) :
    ∃ (pm' : PrimeModule H' M P)
      (c : GSplusChain (delEdgesBetween H' (pm'.fiber i₀) (pm'.support \ pm'.fiber i₀))
        (delEdgesBetween H (pm.fiber i₀) (pm.support \ pm.fiber i₀))),
      c.measure G ≤ sc.introVal := by
  classical
  let eY := SimpleGraph.FinVertexLabeledGraph.plugIso sc.C sc.R sc.Y
  let eX := SimpleGraph.FinVertexLabeledGraph.plugIso sc.C sc.R sc.X
  let pmCY := primeModulePullback sc.e2.symm pm
  let y0 : Fin sc.Y.card := ⟨0, sc.hY⟩
  have hy0_mem : eY.symm (.inr y0) ∈ pmCY.fiber j := by
    refine hsub ⟨y0, ?_⟩
    have hss : sc.e2 (sc.e2.symm.toEquiv (eY.symm (.inr y0))) = eY.symm (.inr y0) :=
      sc.e2.apply_symm_apply _
    rw [hss]; exact eY.apply_symm_apply _
  have hinr_mem : ∀ w y, eY w = .inr y → w ∈ pmCY.fiber j := fun w y hw ↦ by
    refine hsub ⟨y, ?_⟩
    have hss : sc.e2 (sc.e2.symm.toEquiv w) = w := sc.e2.apply_symm_apply w
    rw [hss]; exact hw
  let fibC : Fin M → Set (Fin sc.C.card) := fun k ↦ {c | eY.symm (.inl c) ∈ pmCY.fiber k}
  let UC : Set (Fin sc.C.card) := ⋃ k, fibC k
  have hCY_ne_j_inl : ∀ k, k ≠ j → ∀ v ∈ pmCY.fiber k, ∃ c, eY v = .inl c := by
    intro k hkj v hv; cases h : eY v with
    | inl c => exact ⟨c, rfl⟩
    | inr y => exact False.elim ((pmCY.disjoint k j hkj).le_bot ⟨hv, hinr_mem v y h⟩)
  have hfibC_ne : ∀ k, k ≠ j → (fibC k).Nonempty := fun k hkj ↦ by
    obtain ⟨v, hv⟩ := pmCY.nonempty k; obtain ⟨c, hc⟩ := hCY_ne_j_inl k hkj v hv
    exact ⟨c, by
      change eY.symm (.inl c) ∈ pmCY.fiber k
      rwa [eY.injective ((eY.apply_symm_apply _).trans hc.symm)]⟩
  have hR_fib : ∀ k, k ≠ j → ∀ c ∈ fibC k, c ∈ sc.R ↔ P.Adj j k := by
    intro k hkj c hc
    have := pmCY.cross_adj j k hkj.symm _ hy0_mem _ hc
    rwa [← eY.map_adj_iff, eY.apply_symm_apply, eY.apply_symm_apply,
      SimpleGraph.LabeledGraph.plug_adj_inr_inl] at this
  have hR_out : ∀ cz, cz ∉ UC → ∀ k (c : Fin sc.C.card), c ∈ fibC k →
      (cz ∈ sc.R ↔ sc.C.graph.Adj cz c) := by
    intro cz hcz k c hc
    have hcz_out : eY.symm (.inl cz) ∉ pmCY.support := fun hm ↦ by
      rcases Set.mem_iUnion.mp hm with ⟨k', hk'⟩; exact hcz (Set.mem_iUnion.mpr ⟨k', hk'⟩)
    have hm := pmCY.isModule hcz_out (Set.mem_iUnion.mpr ⟨j, hy0_mem⟩)
      (Set.mem_iUnion.mpr ⟨k, hc⟩)
    rwa [← eY.map_adj_iff, ← eY.map_adj_iff, eY.apply_symm_apply, eY.apply_symm_apply,
      eY.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inr,
      SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hm
  let fibX : Fin M → Set (Fin (contextPlug sc.C sc.R sc.X).card) := fun k ↦
    if k = j then {v | (∃ c ∈ fibC j, eX v = .inl c) ∨ (∃ x, eX v = .inr x)}
    else {v | ∃ c ∈ fibC k, eX v = .inl c}
  have hpmX_ne : ∀ k, (fibX k).Nonempty := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp only [fibX, ↓reduceIte]
      rcases hrem with hX | ⟨v, hvj, hvn⟩
      · exact ⟨eX.symm (.inr ⟨0, hX⟩), Or.inr ⟨⟨0, hX⟩, eX.apply_symm_apply _⟩⟩
      · cases h : eY (sc.e2 v) with
        | inr y => exact False.elim (hvn ⟨y, h⟩)
        | inl c =>
          have hc : c ∈ fibC k := by
            change eY.symm (.inl c) ∈ pmCY.fiber k
            have hv' : eY.symm (.inl c) = sc.e2 v :=
              eY.injective ((eY.apply_symm_apply _).trans h.symm)
            rw [hv']; change sc.e2.symm (sc.e2 v) ∈ pm.fiber k; rwa [sc.e2.symm_apply_apply]
          exact ⟨eX.symm (.inl c), Or.inl ⟨c, hc, eX.apply_symm_apply _⟩⟩
    · simp only [fibX, hkj, ↓reduceIte]
      obtain ⟨c, hc⟩ := hfibC_ne k hkj; exact ⟨eX.symm (.inl c), c, hc, eX.apply_symm_apply _⟩
  have hpmX_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (fibX k₁) (fibX k₂) := fun k₁ k₂ hne ↦ by
    rw [Set.disjoint_left]; intro v hv₁ hv₂
    by_cases h1 : k₁ = j
    · subst h1; have h2 : k₂ ≠ k₁ := hne.symm
      simp only [fibX, ↓reduceIte, h2] at hv₁ hv₂
      rcases hv₂ with ⟨c₂, hc₂, hv₂⟩
      rcases hv₁ with ⟨c₁, hc₁, hv₁⟩ | ⟨x, hv₁⟩
      · rw [hv₁] at hv₂; cases Sum.inl.inj hv₂; exact (pmCY.disjoint k₁ k₂ hne).le_bot ⟨hc₁, hc₂⟩
      · rw [hv₁] at hv₂; cases hv₂
    · by_cases h2 : k₂ = j
      · subst h2; simp only [fibX, ↓reduceIte, h1] at hv₁ hv₂
        rcases hv₁ with ⟨c₁, hc₁, hv₁⟩
        rcases hv₂ with ⟨c₂, hc₂, hv₂⟩ | ⟨x, hv₂⟩
        · rw [hv₁] at hv₂; cases Sum.inl.inj hv₂; exact (pmCY.disjoint k₁ k₂ hne).le_bot ⟨hc₁, hc₂⟩
        · rw [hv₁] at hv₂; cases hv₂
      · simp only [fibX, h1, h2, ↓reduceIte] at hv₁ hv₂
        rcases hv₁ with ⟨c₁, hc₁, hv₁⟩; rcases hv₂ with ⟨c₂, hc₂, hv₂⟩
        rw [hv₁] at hv₂; cases Sum.inl.inj hv₂; exact (pmCY.disjoint k₁ k₂ hne).le_bot ⟨hc₁, hc₂⟩
  have hpmX_cross : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ u ∈ fibX k₁, ∀ v ∈ fibX k₂,
      (contextPlug sc.C sc.R sc.X).graph.Adj u v ↔ P.Adj k₁ k₂ := by
    intro k₁ k₂ hne u hu v hv
    have hcc : ∀ c₁ ∈ fibC k₁, ∀ c₂ ∈ fibC k₂, sc.C.graph.Adj c₁ c₂ ↔ P.Adj k₁ k₂ :=
      fun c₁ hc₁ c₂ hc₂ ↦ by
        have := pmCY.cross_adj k₁ k₂ hne _ hc₁ _ hc₂
        rwa [← eY.map_adj_iff, eY.apply_symm_apply, eY.apply_symm_apply,
          SimpleGraph.LabeledGraph.plug_adj_inl_inl] at this
    rw [← eX.map_adj_iff]
    by_cases h1 : k₁ = j
    · subst h1; have h2 : k₂ ≠ k₁ := hne.symm
      simp only [fibX, ↓reduceIte, h2] at hu hv
      rcases hv with ⟨c₂, hc₂, hv⟩
      rcases hu with ⟨c₁, hc₁, hu⟩ | ⟨x, hu⟩
      · rw [hu, hv, SimpleGraph.LabeledGraph.plug_adj_inl_inl]; exact hcc c₁ hc₁ c₂ hc₂
      · rw [hu, hv, SimpleGraph.LabeledGraph.plug_adj_inr_inl]; exact hR_fib k₂ h2 c₂ hc₂
    · by_cases h2 : k₂ = j
      · subst h2; simp only [fibX, ↓reduceIte, h1] at hu hv
        rcases hu with ⟨c₁, hc₁, hu⟩
        rcases hv with ⟨c₂, hc₂, hv⟩ | ⟨x, hv⟩
        · rw [hu, hv, SimpleGraph.LabeledGraph.plug_adj_inl_inl]; exact hcc c₁ hc₁ c₂ hc₂
        · rw [hu, hv, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          exact (hR_fib k₁ h1 c₁ hc₁).trans (P.adj_comm _ _)
      · simp only [fibX, h1, h2, ↓reduceIte] at hu hv
        rcases hu with ⟨c₁, hc₁, hu⟩; rcases hv with ⟨c₂, hc₂, hv⟩
        rw [hu, hv, SimpleGraph.LabeledGraph.plug_adj_inl_inl]; exact hcc c₁ hc₁ c₂ hc₂
  have hpmX_mod : IsModule (contextPlug sc.C sc.R sc.X) (⋃ k, fibX k) := by
    intro z hz u v hu hv
    cases hz' : eX z with
    | inr xz =>
      exact False.elim (hz (Set.mem_iUnion.mpr
        ⟨j, by simp only [fibX, ↓reduceIte]; exact Or.inr ⟨xz, hz'⟩⟩))
    | inl cz =>
      have hcz : cz ∉ UC := fun hm ↦ by
        rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
        refine hz (Set.mem_iUnion.mpr ⟨k, ?_⟩)
        by_cases hkj : k = j
        · subst hkj; simp only [fibX, ↓reduceIte]; exact Or.inl ⟨cz, hk, hz'⟩
        · simp only [fibX, hkj, ↓reduceIte]; exact ⟨cz, hk, hz'⟩
      have hcz_adj : ∀ w ∈ ⋃ k, fibX k,
          (contextPlug sc.C sc.R sc.X).graph.Adj z w ↔ cz ∈ sc.R := fun w hw ↦ by
        rcases Set.mem_iUnion.mp hw with ⟨k, hk⟩
        rw [← eX.map_adj_iff, hz']
        by_cases hkj : k = j
        · subst hkj; simp only [fibX, ↓reduceIte] at hk
          rcases hk with ⟨cw, hcw, hwe⟩ | ⟨xw, hwe⟩
          · rw [hwe, SimpleGraph.LabeledGraph.plug_adj_inl_inl]; exact (hR_out cz hcz k cw hcw).symm
          · rw [hwe, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
        · simp only [fibX, hkj, ↓reduceIte] at hk; rcases hk with ⟨cw, hcw, hwe⟩
          rw [hwe, SimpleGraph.LabeledGraph.plug_adj_inl_inl]; exact (hR_out cz hcz k cw hcw).symm
      rw [hcz_adj u hu, hcz_adj v hv]
  let pmCX : PrimeModule (contextPlug sc.C sc.R sc.X) M P :=
    ⟨pm.hn, pm.hP, fibX, hpmX_ne, hpmX_disj, hpmX_cross, hpmX_mod⟩
  let pm' := primeModulePullback sc.e1 pmCX
  let C' := delEdgesBetween sc.C (fibC i₀) (UC \ fibC i₀)
  let R' := if j = i₀ then sc.R \ (UC \ fibC i₀) else sc.R \ fibC i₀
  have hCX_iso : GraphIso
      (delEdgesBetween (contextPlug sc.C sc.R sc.X) (pmCX.fiber i₀) (pmCX.support \ pmCX.fiber i₀))
      (contextPlug C' R' sc.X) :=
    delEdges_plug_context_iso sc.C sc.X sc.R R' (fibC i₀) (UC \ fibC i₀)
      (pmCX.fiber i₀) (pmCX.support \ pmCX.fiber i₀)
      (fun w c hw ↦ by
        have hf : w ∈ pmCX.fiber i₀ ↔ c ∈ fibC i₀ := by
          change w ∈ fibX i₀ ↔ c ∈ fibC i₀
          by_cases h : i₀ = j
          · subst h; simp only [fibX, ↓reduceIte, Set.mem_ofPred_eq]
            exact ⟨(fun h1 ↦ by
                rcases h1 with ⟨c', hc', he⟩ | ⟨_, he⟩
                · rw [hw] at he; cases Sum.inl.inj he; exact hc'
                · rw [hw] at he; cases he),
              fun hc ↦ Or.inl ⟨c, hc, hw⟩⟩
          · simp only [fibX, h, ↓reduceIte, Set.mem_ofPred_eq]
            exact ⟨fun ⟨c', hc', he⟩ ↦ by rw [hw] at he; cases Sum.inl.inj he; exact hc',
              fun hc ↦ ⟨c, hc, hw⟩⟩
        have hs : w ∈ pmCX.support ↔ c ∈ UC := by
          refine ⟨fun hm ↦ ?_, fun hcU ↦ ?_⟩
          · rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
            by_cases hkj : k = j
            · subst hkj; simp only [pmCX, fibX, ↓reduceIte] at hk
              rcases hk with ⟨c', hc', he⟩ | ⟨_, he⟩
              · rw [hw] at he; cases Sum.inl.inj he; exact Set.mem_iUnion.mpr ⟨k, hc'⟩
              · rw [hw] at he; cases he
            · simp only [pmCX, fibX, hkj, ↓reduceIte] at hk; rcases hk with ⟨c', hc', he⟩
              rw [hw] at he; cases Sum.inl.inj he; exact Set.mem_iUnion.mpr ⟨k, hc'⟩
          · rcases Set.mem_iUnion.mp hcU with ⟨k, hk⟩
            refine Set.mem_iUnion.mpr ⟨k, ?_⟩
            by_cases hkj : k = j
            · subst hkj; simp only [pmCX, fibX, ↓reduceIte]; exact Or.inl ⟨c, hk, hw⟩
            · simp only [pmCX, fibX, hkj, ↓reduceIte]; exact ⟨c, hk, hw⟩
        exact ⟨hf, by simp only [Set.mem_sdiff, hs, hf]⟩)
      (fun w₁ w₂ z₁ z₂ h₁ h₂ h ↦ by
        have hmem : ∀ w z, eX w = .inr z → w ∈ pmCX.fiber j := fun w z hw ↦ by
          change w ∈ fibX j; simp only [fibX, ↓reduceIte]; exact Or.inr ⟨z, hw⟩
        have h1 := hmem w₁ z₁ h₁; have h2 := hmem w₂ z₂ h₂
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · by_cases hji : j = i₀
          · subst hji; exact hb.2 h2
          · exact (pmCX.disjoint j i₀ hji).le_bot ⟨h1, ha⟩
        · by_cases hji : j = i₀
          · subst hji; exact ha.2 h1
          · exact (pmCX.disjoint j i₀ hji).le_bot ⟨h2, hb⟩)
      (fun c w z hw ↦ by
        have hmem : w ∈ pmCX.fiber j := by
          change w ∈ fibX j; simp only [fibX, ↓reduceIte]; exact Or.inr ⟨z, hw⟩
        by_cases hji : j = i₀
        · subst hji; simp only [R', ↓reduceIte, Set.mem_sdiff]
          have hwn : w ∉ pmCX.support \ pmCX.fiber j := fun h ↦ h.2 hmem
          tauto
        · simp only [R', hji, ↓reduceIte, Set.mem_sdiff]
          have hwn : w ∉ pmCX.fiber i₀ := fun h ↦ (pmCX.disjoint j i₀ hji).le_bot ⟨hmem, h⟩
          have hwr : w ∈ pmCX.support \ pmCX.fiber i₀ := ⟨Set.mem_iUnion.mpr ⟨j, hmem⟩, hwn⟩
          tauto)
  have hCY_iso : GraphIso
      (delEdgesBetween (contextPlug sc.C sc.R sc.Y) (pmCY.fiber i₀) (pmCY.support \ pmCY.fiber i₀))
      (contextPlug C' R' sc.Y) :=
    delEdges_plug_context_iso sc.C sc.Y sc.R R' (fibC i₀) (UC \ fibC i₀)
      (pmCY.fiber i₀) (pmCY.support \ pmCY.fiber i₀)
      (fun w c hw ↦ by
        have hw' : w = eY.symm (.inl c) := eY.injective (hw.trans (eY.apply_symm_apply _).symm)
        have hf : w ∈ pmCY.fiber i₀ ↔ c ∈ fibC i₀ :=
          ⟨fun h ↦ by change eY.symm (.inl c) ∈ pmCY.fiber i₀; rwa [← hw'], fun h ↦ by rwa [hw']⟩
        have hs : w ∈ pmCY.support ↔ c ∈ UC :=
          ⟨fun hm ↦ by
              rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
              exact Set.mem_iUnion.mpr ⟨k, by change eY.symm (.inl c) ∈ pmCY.fiber k; rwa [← hw']⟩,
            fun hcU ↦ by rcases Set.mem_iUnion.mp hcU with ⟨k, hk⟩; exact Set.mem_iUnion.mpr ⟨k,
              by rwa [hw']⟩⟩
        exact ⟨hf, by simp only [Set.mem_sdiff, hs, hf]⟩)
      (fun w₁ w₂ z₁ z₂ h₁ h₂ h ↦ by
        have h1 := hinr_mem w₁ z₁ h₁; have h2 := hinr_mem w₂ z₂ h₂
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · by_cases hji : j = i₀
          · subst hji; exact hb.2 h2
          · exact (pmCY.disjoint j i₀ hji).le_bot ⟨h1, ha⟩
        · by_cases hji : j = i₀
          · subst hji; exact ha.2 h1
          · exact (pmCY.disjoint j i₀ hji).le_bot ⟨h2, hb⟩)
      (fun c w z hw ↦ by
        have hmem := hinr_mem w z hw
        by_cases hji : j = i₀
        · subst hji; simp only [R', ↓reduceIte, Set.mem_sdiff]
          have hwn : w ∉ pmCY.support \ pmCY.fiber j := fun h ↦ h.2 hmem
          tauto
        · simp only [R', hji, ↓reduceIte, Set.mem_sdiff]
          have hwn : w ∉ pmCY.fiber i₀ := fun h ↦ (pmCY.disjoint j i₀ hji).le_bot ⟨hmem, h⟩
          have hwr : w ∈ pmCY.support \ pmCY.fiber i₀ := ⟨Set.mem_iUnion.mpr ⟨j, hmem⟩, hwn⟩
          tauto)
  have hpre1 : pm'.support \ pm'.fiber i₀ = sc.e1.toEquiv ⁻¹' (pmCX.support \ pmCX.fiber i₀) :=
    primeModulePullback_support_sdiff sc.e1 pmCX i₀
  have hpre2 : pm.support \ pm.fiber i₀ = sc.e2.toEquiv ⁻¹' (pmCY.support \ pmCY.fiber i₀) :=
    primeModulePullback_symm_support_sdiff sc.e2 pm i₀
  have hpre2f : pm.fiber i₀ = sc.e2.toEquiv ⁻¹' (pmCY.fiber i₀) :=
    primeModulePullback_symm_fiber sc.e2 pm i₀
  let eDel1 : GraphIso (delEdgesBetween H' (pm'.fiber i₀) (pm'.support \ pm'.fiber i₀))
      (contextPlug C' R' sc.X) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hpre1]; rfl)).trans
      ((delEdgesBetween_iso_preimage sc.e1 (pmCX.fiber i₀) (pmCX.support \ pmCX.fiber i₀)).trans
        hCX_iso)
  let eDel2 : GraphIso (delEdgesBetween H (pm.fiber i₀) (pm.support \ pm.fiber i₀))
      (contextPlug C' R' sc.Y) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hpre2, hpre2f])).trans
      ((delEdgesBetween_iso_preimage sc.e2 (pmCY.fiber i₀) (pmCY.support \ pmCY.fiber i₀)).trans
        hCY_iso)
  obtain ⟨s', hs'⟩ := sc.mkStep C' R' eDel1 eDel2
  exact ⟨pm', .single s', by rw [GSplusChain.measure_single, hs']⟩

/-- Eliminating a prime module when `sc.X.card = 0` and `V_Y = pm.fiber j` (the `aidr` destruction
case). -/
public theorem step_elim_eq_fiber_empty {G H' H : Graph} (sc : StepContext G H' H)
    {M : ℕ} {P : SimpleGraph (Fin M)} (pm : PrimeModule H M P) (i₀ j : Fin M)
    (hX0 : sc.X.card = 0)
    (heq : pm.fiber j = {v | ∃ y, SimpleGraph.FinVertexLabeledGraph.plugIso sc.C sc.R sc.Y
      (sc.e2 v) = .inr y}) :
    ∃ (c : GSplusChain H' (delEdgesBetween H (pm.fiber i₀) (pm.support \ pm.fiber i₀))),
      ∀ x ∈ c.measure G, x < M := by
  classical
  let eY := SimpleGraph.FinVertexLabeledGraph.plugIso sc.C sc.R sc.Y
  let pmCY := primeModulePullback sc.e2.symm pm
  have hCY_eq : pmCY.fiber j = {w | ∃ y, eY w = .inr y} := by
    ext w; change sc.e2.symm w ∈ pm.fiber j ↔ _; rw [heq]
    simp only [Set.mem_ofPred_eq, sc.e2.apply_symm_apply]; rfl
  have hCY_ne_j_inl : ∀ k, k ≠ j → ∀ w ∈ pmCY.fiber k, ∃ c, eY w = .inl c := by
    intro k hkj w hw; cases h : eY w with
    | inl c => exact ⟨c, rfl⟩
    | inr y => exact False.elim ((pmCY.disjoint k j hkj).le_bot ⟨hw, hCY_eq ▸ ⟨y, h⟩⟩)
  let fibC : Fin M → Set (Fin sc.C.card) := fun k ↦ {c | eY.symm (.inl c) ∈ pmCY.fiber k}
  have hfibC_j : fibC j = ∅ := by
    ext c; simp only [fibC, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hc; rw [hCY_eq] at hc; rcases hc with ⟨y, hy⟩; rw [eY.apply_symm_apply] at hy; cases hy
  let UC : Set (Fin sc.C.card) := ⋃ k, fibC k
  have hpre2 : pm.support \ pm.fiber i₀ = sc.e2.toEquiv ⁻¹' (pmCY.support \ pmCY.fiber i₀) :=
    primeModulePullback_symm_support_sdiff sc.e2 pm i₀
  have hpre2f : pm.fiber i₀ = sc.e2.toEquiv ⁻¹' (pmCY.fiber i₀) :=
    primeModulePullback_symm_fiber sc.e2 pm i₀
  have hH'_C : GraphIso H' sc.C :=
    sc.e1.trans ((SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl sc.C) (isoEmptyOfCardZero hX0)
      (fun _ ↦ Iff.rfl)).trans (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty sc.C sc.R))
  have hX_plug : ∀ (C' : Graph) (R' : Set (Fin C'.card)), GraphIso C' (contextPlug C' R' sc.X) :=
    fun C' R' ↦ (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty C' R').symm.trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl C') (isoEmptyOfCardZero hX0).symm
        (fun _ ↦ Iff.rfl))
  have hCY_inl_iff : ∀ w c, eY w = .inl c → (w ∈ pmCY.fiber i₀ ↔ c ∈ fibC i₀) ∧
      (w ∈ pmCY.support \ pmCY.fiber i₀ ↔ c ∈ UC \ fibC i₀) := fun w c hw ↦ by
    have hw' : w = eY.symm (.inl c) := eY.injective (hw.trans (eY.apply_symm_apply _).symm)
    have hf : w ∈ pmCY.fiber i₀ ↔ c ∈ fibC i₀ :=
      ⟨(fun h ↦ by change eY.symm (.inl c) ∈ pmCY.fiber i₀; rwa [← hw']), fun h ↦ by rwa [hw']⟩
    have hs : w ∈ pmCY.support ↔ c ∈ UC :=
      ⟨(fun hm ↦ by
          rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
          exact Set.mem_iUnion.mpr ⟨k, by change eY.symm (.inl c) ∈ pmCY.fiber k; rwa [← hw']⟩),
        (fun hcU ↦ by
          rcases Set.mem_iUnion.mp hcU with ⟨k, hk⟩
          exact Set.mem_iUnion.mpr ⟨k, by rwa [hw']⟩)⟩
    exact ⟨hf, by simp only [Set.mem_sdiff, hs, hf]⟩
  have hCY_inr_disj : ∀ w₁ w₂ z₁ z₂, eY w₁ = .inr z₁ → eY w₂ = .inr z₂ →
      ¬ ((w₁ ∈ pmCY.fiber i₀ ∧ w₂ ∈ pmCY.support \ pmCY.fiber i₀) ∨
        (w₁ ∈ pmCY.support \ pmCY.fiber i₀ ∧ w₂ ∈ pmCY.fiber i₀)) := fun w₁ w₂ z₁ z₂ h₁ h₂ h ↦ by
    have h1 : w₁ ∈ pmCY.fiber j := hCY_eq ▸ ⟨z₁, h₁⟩
    have h2 : w₂ ∈ pmCY.fiber j := hCY_eq ▸ ⟨z₂, h₂⟩
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · by_cases hji : j = i₀
      · subst hji; exact hb.2 h2
      · exact (pmCY.disjoint j i₀ hji).le_bot ⟨h1, ha⟩
    · by_cases hji : j = i₀
      · subst hji; exact ha.2 h1
      · exact (pmCY.disjoint j i₀ hji).le_bot ⟨h2, hb⟩
  by_cases hji : j = i₀
  · subst hji
    let R' := sc.R \ UC
    have hCY_iso : GraphIso
        (delEdgesBetween (contextPlug sc.C sc.R sc.Y) (pmCY.fiber j) (pmCY.support \ pmCY.fiber j))
        (contextPlug (delEdgesBetween sc.C (fibC j) (UC \ fibC j)) R' sc.Y) :=
      delEdges_plug_context_iso sc.C sc.Y sc.R R' (fibC j) (UC \ fibC j)
        (pmCY.fiber j) (pmCY.support \ pmCY.fiber j) hCY_inl_iff hCY_inr_disj
        (fun c w z hw ↦ by
          have hmem : w ∈ pmCY.fiber j := hCY_eq ▸ ⟨z, hw⟩
          have hwn : w ∉ pmCY.support \ pmCY.fiber j := fun h ↦ h.2 hmem
          simp only [R', Set.mem_sdiff, hfibC_j, Set.notMem_empty, false_and]; tauto)
    let eC_id : GraphIso (delEdgesBetween sc.C (fibC j) (UC \ fibC j)) sc.C :=
      SimpleGraph.LabeledGraph.Iso.ofEquiv (Equiv.refl _)
        (fun {u₀ v₀} ↦ by
          suffices ∀ u v : Fin sc.C.card, sc.C.graph.Adj u v ↔
              sc.C.graph.Adj u v ∧
              ¬ ((u ∈ fibC j ∧ v ∈ UC \ fibC j) ∨ (u ∈ UC \ fibC j ∧ v ∈ fibC j)) from this u₀ v₀
          intro u v
          simp only [hfibC_j, Set.notMem_empty, false_and, and_false, or_self, not_false_eq_true,
            and_true])
        (fun _ ↦ rfl)
    let eDel2 : GraphIso (delEdgesBetween H (pm.fiber j) (pm.support \ pm.fiber j))
        (contextPlug sc.C R' sc.Y) :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hpre2, hpre2f])).trans
        ((delEdgesBetween_iso_preimage sc.e2 (pmCY.fiber j) (pmCY.support \ pmCY.fiber j)).trans
          (hCY_iso.trans (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eC_id
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl sc.Y) (fun x ↦ by
              change x ∈ R' ↔ x ∈ R'; rfl))))
    obtain ⟨s', hs'⟩ := sc.mkStep sc.C R' (hH'_C.trans (hX_plug sc.C R')) eDel2
    exact ⟨.single s', by rw [GSplusChain.measure_single, hs', sc.empty_intro hX0]; simp⟩
  · let C' := delEdgesBetween sc.C (fibC i₀) (UC \ fibC i₀)
    let R' := sc.R \ fibC i₀
    have hCY_iso : GraphIso
        (delEdgesBetween (contextPlug sc.C sc.R sc.Y) (pmCY.fiber i₀)
          (pmCY.support \ pmCY.fiber i₀))
        (contextPlug C' R' sc.Y) :=
      delEdges_plug_context_iso sc.C sc.Y sc.R R' (fibC i₀) (UC \ fibC i₀)
        (pmCY.fiber i₀) (pmCY.support \ pmCY.fiber i₀) hCY_inl_iff hCY_inr_disj
        (fun c w z hw ↦ by
          have hmem : w ∈ pmCY.fiber j := hCY_eq ▸ ⟨z, hw⟩
          have hwn : w ∉ pmCY.fiber i₀ := fun h ↦ (pmCY.disjoint j i₀ hji).le_bot ⟨hmem, h⟩
          have hwr : w ∈ pmCY.support \ pmCY.fiber i₀ := ⟨Set.mem_iUnion.mpr ⟨j, hmem⟩, hwn⟩
          simp only [R', Set.mem_sdiff]; tauto)
    let eDel2 : GraphIso (delEdgesBetween H (pm.fiber i₀) (pm.support \ pm.fiber i₀))
        (contextPlug C' R' sc.Y) :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hpre2, hpre2f])).trans
        ((delEdgesBetween_iso_preimage sc.e2 (pmCY.fiber i₀) (pmCY.support \ pmCY.fiber i₀)).trans
          hCY_iso)
    have hF₀_sub : fibC i₀ ⊆ UC := Set.subset_iUnion fibC i₀
    have hUC_mod : IsModule sc.C UC := by
      intro z hz u v hu hv
      rcases Set.mem_iUnion.mp hu with ⟨ku, hku⟩; rcases Set.mem_iUnion.mp hv with ⟨kv, hkv⟩
      have hzout : eY.symm (.inl z) ∉ pmCY.support := fun hm ↦ by
        rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
      have hm := pmCY.isModule hzout (Set.mem_iUnion.mpr ⟨ku, hku⟩) (Set.mem_iUnion.mpr ⟨kv, hkv⟩)
      rwa [← eY.map_adj_iff, ← eY.map_adj_iff, eY.apply_symm_apply, eY.apply_symm_apply,
        eY.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inl,
        SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hm
    have hF₀_mod : IsModule sc.C (fibC i₀) := by
      intro z hz u v hu hv
      have hm := pmCY.fiber_isModule i₀ (by exact hz) hu hv
      rwa [← eY.map_adj_iff, ← eY.map_adj_iff, eY.apply_symm_apply, eY.apply_symm_apply,
        eY.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inl,
        SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hm
    have hF₀_ne : (fibC i₀).Nonempty := by
      obtain ⟨w, hw⟩ := pmCY.nonempty i₀; obtain ⟨c, hc⟩ := hCY_ne_j_inl i₀ (Ne.symm hji) w hw
      exact ⟨c, by
        change eY.symm (.inl c) ∈ pmCY.fiber i₀
        rwa [eY.injective ((eY.apply_symm_apply _).trans hc.symm)]⟩
    obtain ⟨cC, hcC_le⟩ := moduleDelEdges_ssdrChain G sc.C hF₀_sub hUC_mod hF₀_mod hF₀_ne
    obtain ⟨s', hs'⟩ := sc.mkStep C' R' (hX_plug C' R') eDel2
    refine ⟨(cC.isoLeft hH'_C).snoc s', fun x hx ↦ ?_⟩
    rw [GSplusChain.measure_snoc, GSplusChain.measure_isoLeft, hs', sc.empty_intro hX0,
      add_zero] at hx
    have hx' : x ∈ ssdrBadIntro G (sc.C.induce (UC \ fibC i₀)) (moduleDecompS sc.C UC (fibC i₀)) :=
      Multiset.mem_of_le hcC_le hx
    let U' : Set (Fin H.card) := pm.support \ pm.fiber j
    have hU'_lt := primeModule_delEdges_minus_fiber_intro_lt (G := G) pm hji
    let eC_sub := SimpleGraph.FinVertexLabeledGraph.induceIso sc.C (UC \ fibC i₀)
    let eH_sub := SimpleGraph.FinVertexLabeledGraph.induceIso H (U' \ pm.fiber i₀)
    have hbij : ∀ c, c ∈ UC \ fibC i₀ ↔ sc.e2.symm (eY.symm (.inl c)) ∈ U' \ pm.fiber i₀ :=
      fun c ↦ by
      have hnotj : eY.symm (.inl c) ∉ pmCY.fiber j := fun h ↦ by
        rw [hCY_eq] at h; rcases h with ⟨_, hy⟩; rw [eY.apply_symm_apply] at hy; cases hy
      simp only [U', Set.mem_sdiff, UC, Set.mem_iUnion, fibC, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨k, hk⟩, hni⟩ ↦ ⟨⟨Set.mem_iUnion.mpr ⟨k, hk⟩, hnotj⟩, hni⟩,
        fun ⟨⟨hm, _⟩, hni⟩ ↦ by rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact ⟨⟨k, hk⟩, hni⟩⟩
    let midEquiv : ↑(UC \ fibC i₀) ≃ ↑(U' \ pm.fiber i₀) :=
      { toFun := fun ⟨c, hc⟩ ↦ ⟨sc.e2.symm (eY.symm (.inl c)), (hbij c).mp hc⟩
        invFun := fun ⟨v, hv⟩ ↦
          let cw : Fin sc.C.card := match h : eY (sc.e2 v) with
            | .inl c => c
            | .inr y => False.elim (hv.1.2 (heq ▸ ⟨y, h⟩))
          ⟨cw, (hbij cw).mpr (by
            have hEq : sc.e2.symm (eY.symm (.inl cw)) = v := by
              dsimp only [cw]
              split
              · rename_i c hc; rw [← hc, eY.symm_apply_apply, sc.e2.symm_apply_apply]
              · rename_i y hy; exact False.elim (hv.1.2 (heq ▸ ⟨y, hy⟩))
            rwa [hEq])⟩
        left_inv := fun ⟨c, hc⟩ ↦ by
          apply Subtype.ext; dsimp only
          have h1 : eY (sc.e2 (sc.e2.symm (eY.symm (.inl c)))) = .inl c := by
            rw [sc.e2.apply_symm_apply, eY.apply_symm_apply]
          split
          · rename_i c' hc'; rw [h1] at hc'; exact Sum.inl.inj hc'.symm
          · rename_i y hy; rw [h1] at hy; cases hy
        right_inv := fun ⟨v, hv⟩ ↦ by
          apply Subtype.ext; dsimp only
          split
          · rename_i c hc; rw [← hc, eY.symm_apply_apply, sc.e2.symm_apply_apply]
          · rename_i y hy; exact False.elim (hv.1.2 (heq ▸ ⟨y, hy⟩)) }
    let eqv : Fin (sc.C.induce (UC \ fibC i₀)).card ≃ Fin (H.induce (U' \ pm.fiber i₀)).card :=
      eC_sub.toEquiv.trans (midEquiv.trans eH_sub.toEquiv.symm)
    let heqv_iso : (sc.C.induce (UC \ fibC i₀)).graph ≃g (H.induce (U' \ pm.fiber i₀)).graph :=
      { toEquiv := eqv
        map_rel_iff' := fun {a b} ↦ by
          change (H.induce (U' \ pm.fiber i₀)).graph.Adj (eqv a) (eqv b) ↔
            (sc.C.induce (UC \ fibC i₀)).graph.Adj a b
          rw [← eH_sub.map_adj_iff, ← eC_sub.map_adj_iff]
          change (H.toLabeledGraph.induce (U' \ pm.fiber i₀)).graph.Adj
            (eH_sub (eH_sub.symm (midEquiv (eC_sub a))))
            (eH_sub (eH_sub.symm (midEquiv (eC_sub b)))) ↔ _
          rw [eH_sub.apply_symm_apply, eH_sub.apply_symm_apply]
          change H.graph.Adj (sc.e2.symm (eY.symm (.inl (eC_sub a).1)))
            (sc.e2.symm (eY.symm (.inl (eC_sub b).1))) ↔ sc.C.graph.Adj (eC_sub a).1 (eC_sub b).1
          rw [← sc.e2.map_adj_iff, sc.e2.apply_symm_apply, sc.e2.apply_symm_apply,
            ← eY.map_adj_iff, eY.apply_symm_apply, eY.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl] }
    have hS_iff : ∀ a, a ∈ moduleDecompS sc.C UC (fibC i₀) ↔
        eqv a ∈ moduleDecompS H U' (pm.fiber i₀) := fun a ↦ by
      change (∀ u ∈ fibC i₀, sc.C.graph.Adj (eC_sub a).1 u) ↔
        ∀ w ∈ pm.fiber i₀, H.graph.Adj (eH_sub (eqv a)).1 w
      have ha' : (eH_sub (eqv a)).1 = sc.e2.symm (eY.symm (.inl (eC_sub a).1)) := by
        change (eH_sub (eH_sub.symm (midEquiv (eC_sub a)))).1 = _
        rw [eH_sub.apply_symm_apply]; rfl
      rw [ha']
      constructor
      · intro h w hw
        have hw' : sc.e2 w ∈ pmCY.fiber i₀ := by
          change sc.e2.symm (sc.e2 w) ∈ pm.fiber i₀; rwa [sc.e2.symm_apply_apply]
        obtain ⟨cw, hcw⟩ := hCY_ne_j_inl i₀ (Ne.symm hji) (sc.e2 w) hw'
        have hcw_mem : cw ∈ fibC i₀ := by
          change eY.symm (.inl cw) ∈ pmCY.fiber i₀
          rwa [eY.injective ((eY.apply_symm_apply _).trans hcw.symm)]
        rw [← sc.e2.map_adj_iff, sc.e2.apply_symm_apply, ← eY.map_adj_iff, eY.apply_symm_apply,
          hcw, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
        exact h cw hcw_mem
      · intro h u hu
        have hu' := h (sc.e2.symm (eY.symm (.inl u))) hu
        rwa [← sc.e2.map_adj_iff, sc.e2.apply_symm_apply, sc.e2.apply_symm_apply,
          ← eY.map_adj_iff, eY.apply_symm_apply, eY.apply_symm_apply,
          SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hu'
    have hPlug_iso : (contextPlug (sc.C.induce (UC \ fibC i₀)) (moduleDecompS sc.C UC (fibC i₀))
        (atomGraph litA)).graph ≃g
        (contextPlug (H.induce (U' \ pm.fiber i₀)) (moduleDecompS H U' (pm.fiber i₀))
        (atomGraph litA)).graph := by
      let p1 := SimpleGraph.FinVertexLabeledGraph.plugIso (sc.C.induce (UC \ fibC i₀))
        (moduleDecompS sc.C UC (fibC i₀)) (atomGraph litA)
      let p2 := SimpleGraph.FinVertexLabeledGraph.plugIso (H.induce (U' \ pm.fiber i₀))
        (moduleDecompS H U' (pm.fiber i₀)) (atomGraph litA)
      refine { toEquiv :=
        p1.toEquiv.trans ((Equiv.sumCongr eqv (Equiv.refl _)).trans p2.toEquiv.symm)
               map_rel_iff' := fun {u v} ↦ by
                 change (contextPlug _ _ _).graph.Adj (p2.symm (Sum.map eqv id (p1 u)))
                   (p2.symm (Sum.map eqv id (p1 v))) ↔ (contextPlug _ _ _).graph.Adj u v
                 rw [← p2.map_adj_iff, p2.apply_symm_apply, p2.apply_symm_apply, ← p1.map_adj_iff]
                 cases p1 u <;> cases p1 v
                 · simp only [Sum.map_inl, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
                   exact heqv_iso.map_rel_iff
                 · simp only [Sum.map_inl, Sum.map_inr, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                   exact (hS_iff _).symm
                 · simp only [Sum.map_inr, Sum.map_inl, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
                   exact (hS_iff _).symm
                 · simp only [Sum.map_inr, id_eq, SimpleGraph.LabeledGraph.plug_adj_inr_inr] }
    have hEq_intro : ssdrBadIntro G (sc.C.induce (UC \ fibC i₀)) (moduleDecompS sc.C UC (fibC i₀)) =
        ssdrBadIntro G (H.induce (U' \ pm.fiber i₀)) (moduleDecompS H U' (pm.fiber i₀)) := by
      rw [ssdrBadIntro_def, ssdrBadIntro_def, badMultiset_eq_of_simpleGraphIso G hPlug_iso,
        badMultiset_eq_of_simpleGraphIso G heqv_iso]
    rw [hEq_intro] at hx'
    exact hU'_lt x hx'

end

end Papers.arxiv_2012_01102
