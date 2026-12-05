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

public import Papers.arxiv_2012_01102.Part1_AnalyticityComm

/-!
# Section 8: Inner `ss↑` and `p↓` Commutation and Elimination

This module proves:
- `step_ssur_inner`: inner `ss↑` commutation or elimination (`measure < M`).
- `tens_par_plug_zeroMeasure`: zero-measure `(A ⅋ B) ⊗ (X ⅋ Y) ⟶ X[A]_S ⅋ (B ⅋ Y)`.
- `step_pdr_inner`: inner `p↓` commutation or zero-measure elimination.
-/

namespace Papers.arxiv_2012_01102

public section

/-! ### Helper isomorphisms for `tensGraph` and `delEdgesBetween` -/

/-- `X` is isomorphic to `contextPlug unitGraph ∅ X`. -/
public noncomputable def isoPlugUnitEmpty (X : Graph) : GraphIso X (contextPlug unitGraph ∅ X) :=
  (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty X).symm.trans
    (SimpleGraph.FinVertexLabeledGraph.Iso.parComm.trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph X).symm)

/-- `tensGraph B A` is isomorphic to `contextPlug B Set.univ A`. -/
public noncomputable def tensGraph_eq_plug_univ (B A : Graph) :
    GraphIso (tensGraph B A) (contextPlug B Set.univ A) := by
  let e1 := SimpleGraph.FinVertexLabeledGraph.tensIso B A
  let e2 := SimpleGraph.FinVertexLabeledGraph.plugIso B Set.univ A
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv (e1.toEquiv.trans e2.toEquiv.symm) ?_ ?_
  · intro u v
    change (contextPlug B Set.univ A).graph.Adj (e2.symm (e1 u)) (e2.symm (e1 v)) ↔ _
    rw [← e2.map_adj_iff, e2.apply_symm_apply, e2.apply_symm_apply, ← e1.map_adj_iff]
    cases e1 u <;> cases e1 v
    · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, SimpleGraph.LabeledGraph.tens_adj_inl]
    · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
      exact iff_of_true trivial (SimpleGraph.LabeledGraph.tens_adj_inl_inr _ _ _ _)
    · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
      exact iff_of_true trivial (SimpleGraph.LabeledGraph.tens_adj_inr_inl _ _ _ _)
    · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.tens_adj_inr]
  · intro u
    change (contextPlug B Set.univ A).toLabeledGraph.label (e2.symm (e1 u)) = _
    rw [← e2.map_label, e2.apply_symm_apply, ← e1.map_label]; cases e1 u <;> rfl

private noncomputable def primeModuleTensLeft (B A : Graph) {M : ℕ} {P : SimpleGraph (Fin M)}
    (pmB : PrimeModule B M P) : PrimeModule (tensGraph B A) M P := by
  let eT := SimpleGraph.FinVertexLabeledGraph.tensIso B A
  exact
    { hn := pmB.hn, hP := pmB.hP
      fiber := fun k ↦ {v | ∃ b ∈ pmB.fiber k, eT v = .inl b}
      nonempty := fun k ↦ by
        obtain ⟨b, hb⟩ := pmB.nonempty k; exact ⟨eT.symm (.inl b), b, hb, eT.apply_symm_apply _⟩
      disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun v ⟨b₁, hb₁, hv₁⟩ ⟨b₂, hb₂, hv₂⟩ ↦ by
        rw [hv₁] at hv₂; cases Sum.inl.inj hv₂; exact (pmB.disjoint i j hij).le_bot ⟨hb₁, hb₂⟩
      cross_adj := fun i j hij u ⟨bu, hbu, hu⟩ v ⟨bv, hbv, hv⟩ ↦ by
        rw [← eT.map_adj_iff, hu, hv, SimpleGraph.LabeledGraph.tens_adj_inl]
        exact pmB.cross_adj i j hij bu hbu bv hbv
      isModule := fun {z} hz {u v} hu hv ↦ by
        rcases Set.mem_iUnion.mp hu with ⟨ku, bu, hbu, hzu⟩
        rcases Set.mem_iUnion.mp hv with ⟨kv, bv, hbv, hzv⟩
        rw [← eT.map_adj_iff, ← eT.map_adj_iff, hzu, hzv]
        cases hz' : eT z with
        | inr az =>
          exact iff_of_true (SimpleGraph.LabeledGraph.tens_adj_inr_inl _ _ _ _)
            (SimpleGraph.LabeledGraph.tens_adj_inr_inl _ _ _ _)
        | inl bz =>
          rw [SimpleGraph.LabeledGraph.tens_adj_inl, SimpleGraph.LabeledGraph.tens_adj_inl]
          have hbz : bz ∉ pmB.support := fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hz (Set.mem_iUnion.mpr ⟨k, bz, hk, hz'⟩)
          exact pmB.isModule hbz (Set.mem_iUnion.mpr ⟨ku, hbu⟩) (Set.mem_iUnion.mpr ⟨kv, hbv⟩) }

private noncomputable def delEdges_tensLeft_iso (B A : Graph) {M : ℕ} {P : SimpleGraph (Fin M)}
    (pmB : PrimeModule B M P) (i₀ : Fin M) :
    GraphIso
      (delEdgesBetween (tensGraph B A) ((primeModuleTensLeft B A pmB).fiber i₀)
        ((primeModuleTensLeft B A pmB).support \ (primeModuleTensLeft B A pmB).fiber i₀))
      (tensGraph (delEdgesBetween B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)) A) := by
  let pmT := primeModuleTensLeft B A pmB
  let B' := delEdgesBetween B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)
  let e1 := SimpleGraph.FinVertexLabeledGraph.tensIso B A
  let e2 := SimpleGraph.FinVertexLabeledGraph.tensIso B' A
  let eId : Fin B.card ⊕ Fin A.card ≃ Fin B'.card ⊕ Fin A.card := Equiv.refl _
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv (e1.toEquiv.trans (eId.trans e2.toEquiv.symm)) ?_ ?_
  · intro u₀ v₀
    suffices ∀ u v : Fin (tensGraph B A).card,
        (tensGraph B' A).graph.Adj (e2.symm (eId (e1 u))) (e2.symm (eId (e1 v))) ↔
        (tensGraph B A).graph.Adj u v ∧
          ¬ ((u ∈ pmT.fiber i₀ ∧ v ∈ pmT.support \ pmT.fiber i₀) ∨
            (u ∈ pmT.support \ pmT.fiber i₀ ∧ v ∈ pmT.fiber i₀)) from this u₀ v₀
    intro u v
    rw [← e2.map_adj_iff, e2.apply_symm_apply, e2.apply_symm_apply, ← e1.map_adj_iff]
    have hli : ∀ w b, e1 w = .inl b → (w ∈ pmT.fiber i₀ ↔ b ∈ pmB.fiber i₀) ∧
        (w ∈ pmT.support \ pmT.fiber i₀ ↔ b ∈ pmB.support \ pmB.fiber i₀) := fun w b hw ↦ by
      have hf : w ∈ pmT.fiber i₀ ↔ b ∈ pmB.fiber i₀ :=
        ⟨(fun hm ↦ by rcases hm with ⟨b', hb', he⟩; rw [hw] at he; cases Sum.inl.inj he; exact hb'),
          fun hb ↦ ⟨b, hb, hw⟩⟩
      have hs : w ∈ pmT.support ↔ b ∈ pmB.support :=
        ⟨(fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, b', hb', he⟩
            rw [hw] at he; cases Sum.inl.inj he; exact Set.mem_iUnion.mpr ⟨k, hb'⟩),
          (fun hb ↦ by
            rcases Set.mem_iUnion.mp hb with ⟨k, hk⟩
            exact Set.mem_iUnion.mpr ⟨k, b, hk, hw⟩)⟩
      exact ⟨hf, by simp only [Set.mem_sdiff, hs, hf]⟩
    have hri : ∀ w a, e1 w = .inr a → w ∉ pmT.fiber i₀ ∧ w ∉ pmT.support \ pmT.fiber i₀ :=
      fun w a hw ↦ ⟨(fun hm ↦ by rcases hm with ⟨_, _, he⟩; rw [hw] at he; cases he),
        (fun ⟨hm, _⟩ ↦ by rcases Set.mem_iUnion.mp hm with ⟨_, _, _, he⟩; rw [hw] at he; cases he)⟩
    cases hu : e1 u with
    | inl bu =>
      obtain ⟨huf, hur⟩ := hli u bu hu
      cases hv : e1 v with
      | inl bv =>
        obtain ⟨hvf, hvr⟩ := hli v bv hv
        change B'.graph.Adj bu bv ↔ _
        rw [delEdgesBetween_adj, SimpleGraph.LabeledGraph.tens_adj_inl, huf, hur, hvf, hvr]
      | inr av =>
        obtain ⟨hvf, hvr⟩ := hri v av hv
        change (B'.toLabeledGraph.tens A.toLabeledGraph).graph.Adj (.inl bu) (.inr av) ↔
          (B.toLabeledGraph.tens A.toLabeledGraph).graph.Adj (.inl bu) (.inr av) ∧ _
        exact iff_of_true (SimpleGraph.LabeledGraph.tens_adj_inl_inr _ _ _ _)
          ⟨SimpleGraph.LabeledGraph.tens_adj_inl_inr _ _ _ _, by tauto⟩
    | inr au =>
      obtain ⟨huf, hur⟩ := hri u au hu
      cases hv : e1 v with
      | inl bv =>
        change (B'.toLabeledGraph.tens A.toLabeledGraph).graph.Adj (.inr au) (.inl bv) ↔
          (B.toLabeledGraph.tens A.toLabeledGraph).graph.Adj (.inr au) (.inl bv) ∧ _
        exact iff_of_true (SimpleGraph.LabeledGraph.tens_adj_inr_inl _ _ _ _)
          ⟨SimpleGraph.LabeledGraph.tens_adj_inr_inl _ _ _ _, by tauto⟩
      | inr av =>
        obtain ⟨hvf, hvr⟩ := hri v av hv
        change A.graph.Adj au av ↔ _
        rw [SimpleGraph.LabeledGraph.tens_adj_inr]; tauto
  · intro u₀
    suffices ∀ u : Fin (tensGraph B A).card,
        (tensGraph B' A).toLabeledGraph.label (e2.symm (eId (e1 u))) =
        (tensGraph B A).toLabeledGraph.label u from this u₀
    intro u; rw [← e2.map_label, e2.apply_symm_apply, ← e1.map_label]; cases e1 u <;> rfl

/-! ### Case C3: Inner `ss↑` commutation or elimination -/

/-- Inner `ss↑` commutation or elimination: a prime module `pmY` inside `contextPlug B S A` either
commutes backward across `tensGraph B A ⟶ contextPlug B S A` with zero measure, or is eliminated
with all introduced bad connectors strictly smaller than `M`. -/
public theorem step_ssur_inner {G B A : Graph} {S : Set (Fin B.card)} (hS : S ≠ Set.univ)
    (hA : 0 < A.card) {M : ℕ} {P : SimpleGraph (Fin M)}
    (pmY : PrimeModule (contextPlug B S A) M P) (i₀ : Fin M) :
    (∃ (pmX : PrimeModule (tensGraph B A) M P)
      (c : GSplusChain
        (delEdgesBetween (tensGraph B A) (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
        (delEdgesBetween (contextPlug B S A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))),
      c.measure G = 0) ∨
    (∃ (c : GSplusChain (tensGraph B A)
        (delEdgesBetween (contextPlug B S A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))),
      ∀ x ∈ c.measure G, x < M) := by
  classical
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso B S A
  let VA : Set (Fin (contextPlug B S A).card) := {v | ∃ a, ePlug v = .inr a}
  rcases primeModule_trichotomy pmY (plug_right_isModule B S A) with hDisj | hSub | ⟨j, hSubFib⟩
  · -- Case 1: `Disjoint VA pmY.support`
    left
    have hY_inl : ∀ k, ∀ v ∈ pmY.fiber k, ∃ b, ePlug v = .inl b := fun k v hv ↦ by
      cases h : ePlug v with
      | inl b => exact ⟨b, rfl⟩
      | inr a => exact False.elim (Set.disjoint_left.mp hDisj ⟨a, h⟩ (Set.mem_iUnion.mpr ⟨k, hv⟩))
    let fibB : Fin M → Set (Fin B.card) := fun k ↦ {b | ePlug.symm (.inl b) ∈ pmY.fiber k}
    let pmB : PrimeModule B M P :=
      { hn := pmY.hn, hP := pmY.hP, fiber := fibB
        nonempty := fun k ↦ by
          obtain ⟨v, hv⟩ := pmY.nonempty k; obtain ⟨b, hb⟩ := hY_inl k v hv
          exact ⟨b, by
            change ePlug.symm (.inl b) ∈ pmY.fiber k
            rwa [ePlug.injective ((ePlug.apply_symm_apply _).trans hb.symm)]⟩
        disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun b hi hj ↦
          (pmY.disjoint i j hij).le_bot ⟨hi, hj⟩
        cross_adj := fun i j hij u hu v hv ↦ by
          have := pmY.cross_adj i j hij _ hu _ hv
          rwa [← ePlug.map_adj_iff, ePlug.apply_symm_apply, ePlug.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl] at this
        isModule := fun {z} hz {u v} hu hv ↦ by
          rcases Set.mem_iUnion.mp hu with ⟨ku, hku⟩; rcases Set.mem_iUnion.mp hv with ⟨kv, hkv⟩
          have hzout : ePlug.symm (.inl z) ∉ pmY.support := fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
          have hm := pmY.isModule hzout (Set.mem_iUnion.mpr ⟨ku, hku⟩) (Set.mem_iUnion.mpr ⟨kv,
            hkv⟩)
          rwa [← ePlug.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
            ePlug.apply_symm_apply, ePlug.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hm }
    let pmX := primeModuleTensLeft B A pmB
    let B' := delEdgesBetween B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)
    have hY_del : GraphIso
        (delEdgesBetween (contextPlug B S A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
        (contextPlug B' S A) :=
      delEdges_plug_context_iso B A S S (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)
        (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀)
        (fun w b hw ↦ by
          have hw' : w = ePlug.symm (.inl b) :=
            ePlug.injective (hw.trans (ePlug.apply_symm_apply _).symm)
          have hf : w ∈ pmY.fiber i₀ ↔ b ∈ pmB.fiber i₀ :=
            ⟨(fun h ↦ by change ePlug.symm (.inl b) ∈ pmY.fiber i₀; rwa [← hw']),
              fun h ↦ by rwa [hw']⟩
          have hs : w ∈ pmY.support ↔ b ∈ pmB.support :=
            ⟨(fun hm ↦ by
                rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
                exact Set.mem_iUnion.mpr ⟨k, by
                  change ePlug.symm (.inl b) ∈ pmY.fiber k; rwa [← hw']⟩),
              (fun hb ↦ by
                rcases Set.mem_iUnion.mp hb with ⟨k, hk⟩
                exact Set.mem_iUnion.mpr ⟨k, by rwa [hw']⟩)⟩
          exact ⟨hf, by simp only [Set.mem_sdiff, hs, hf]⟩)
        (fun w₁ w₂ z₁ z₂ h₁ h₂ h ↦ by
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · obtain ⟨_, hb⟩ := hY_inl i₀ w₁ h1; rw [h₁] at hb; cases hb
          · obtain ⟨_, hb⟩ := hY_inl i₀ w₂ h2; rw [h₂] at hb; cases hb)
        (fun b w z hw ↦ by
          have h1 : w ∉ pmY.fiber i₀ := fun h ↦ by
            obtain ⟨_, hb⟩ := hY_inl i₀ w h; rw [hw] at hb; cases hb
          have h2 : w ∉ pmY.support \ pmY.fiber i₀ := fun ⟨hm, _⟩ ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; obtain ⟨_, hb⟩ :=
              hY_inl k w hk; rw [hw] at hb; cases hb
          tauto)
    let e1 : GraphIso
        (delEdgesBetween (tensGraph B A) (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
        (contextPlug unitGraph ∅ (tensGraph B' A)) :=
      (delEdges_tensLeft_iso B A pmB i₀).trans (isoPlugUnitEmpty _)
    let e2 : GraphIso
        (delEdgesBetween (contextPlug B S A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
        (contextPlug unitGraph ∅ (contextPlug B' S A)) :=
      hY_del.trans (isoPlugUnitEmpty _)
    exact ⟨pmX, .single (.ssurStep unitGraph ∅ B' S A hS hA e1 e2), by
      rw [GSplusChain.measure_single]; rfl⟩
  · -- Case 2: `pmY.support ⊆ VA`
    left
    let fibA : Fin M → Set (Fin A.card) := fun k ↦ {a | ePlug.symm (.inr a) ∈ pmY.fiber k}
    let pmA : PrimeModule A M P :=
      { hn := pmY.hn, hP := pmY.hP, fiber := fibA
        nonempty := fun k ↦ by
          obtain ⟨v, hv⟩ := pmY.nonempty k
          obtain ⟨a, ha⟩ := hSub (Set.mem_iUnion.mpr ⟨k, hv⟩)
          exact ⟨a, by
            change ePlug.symm (.inr a) ∈ pmY.fiber k
            rwa [ePlug.injective ((ePlug.apply_symm_apply _).trans ha.symm)]⟩
        disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun a hi hj ↦
          (pmY.disjoint i j hij).le_bot ⟨hi, hj⟩
        cross_adj := fun i j hij u hu v hv ↦ by
          have := pmY.cross_adj i j hij _ hu _ hv
          rwa [← ePlug.map_adj_iff, ePlug.apply_symm_apply, ePlug.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr] at this
        isModule := fun {z} hz {u v} hu hv ↦ by
          rcases Set.mem_iUnion.mp hu with ⟨ku, hku⟩; rcases Set.mem_iUnion.mp hv with ⟨kv, hkv⟩
          have hzout : ePlug.symm (.inr z) ∉ pmY.support := fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
          have hm := pmY.isModule hzout (Set.mem_iUnion.mpr ⟨ku, hku⟩) (Set.mem_iUnion.mpr ⟨kv,
            hkv⟩)
          rwa [← ePlug.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
            ePlug.apply_symm_apply, ePlug.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr] at hm }
    let eTU := tensGraph_eq_plug_univ B A
    let pmU := primeModulePlugRight B Set.univ pmA
    let pmX := primeModulePullback eTU pmU
    let A' := delEdgesBetween A (pmA.fiber i₀) (pmA.support \ pmA.fiber i₀)
    have hA'_pos : 0 < A'.card := by rw [delEdgesBetween_card]; exact hA
    have hpreX : pmX.support \ pmX.fiber i₀ = eTU.toEquiv ⁻¹' (pmU.support \ pmU.fiber i₀) := by
      ext v
      rw [Set.mem_sdiff, Set.mem_preimage, Set.mem_sdiff, PrimeModule.support_def,
        PrimeModule.support_def]
      simp only [Set.mem_iUnion]
      rfl
    have hX_del : GraphIso
        (delEdgesBetween (tensGraph B A) (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
        (tensGraph B A') :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hpreX]; rfl)).trans
        ((delEdgesBetween_iso_preimage eTU (pmU.fiber i₀) (pmU.support \ pmU.fiber i₀)).trans
          ((delEdgesBetween_plugRight_iso B Set.univ pmA i₀).trans
            (tensGraph_eq_plug_univ B A').symm))
    have hpmY_eq : pmY.fiber i₀ = (primeModulePlugRight B S pmA).fiber i₀ ∧
        pmY.support \ pmY.fiber i₀ =
          (primeModulePlugRight B S pmA).support \ (primeModulePlugRight B S pmA).fiber i₀ := by
      have hfeq : ∀ k, pmY.fiber k = (primeModulePlugRight B S pmA).fiber k := fun k ↦ by
        ext v; constructor
        · intro hv; obtain ⟨a, ha⟩ := hSub (Set.mem_iUnion.mpr ⟨k, hv⟩)
          exact ⟨.inr a, ⟨a, by
            change ePlug.symm (.inr a) ∈ pmY.fiber k
            rwa [ePlug.injective ((ePlug.apply_symm_apply _).trans ha.symm)], rfl⟩,
            ePlug.injective ((ePlug.apply_symm_apply _).trans ha.symm)⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ha
      refine ⟨hfeq i₀, ?_⟩
      simp only [PrimeModule.support_def, hfeq]
    have hY_del : GraphIso
        (delEdgesBetween (contextPlug B S A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
        (contextPlug B S A') :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
        (congrArg₂ (delEdgesBetween (contextPlug B S A)) hpmY_eq.1 hpmY_eq.2)).trans
        (delEdgesBetween_plugRight_iso B S pmA i₀)
    let e1 : GraphIso
        (delEdgesBetween (tensGraph B A) (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
        (contextPlug unitGraph ∅ (tensGraph B A')) :=
      hX_del.trans (isoPlugUnitEmpty _)
    let e2 : GraphIso
        (delEdgesBetween (contextPlug B S A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
        (contextPlug unitGraph ∅ (contextPlug B S A')) :=
      hY_del.trans (isoPlugUnitEmpty _)
    exact ⟨pmX, .single (.ssurStep unitGraph ∅ B S A' hS hA'_pos e1 e2), by
      rw [GSplusChain.measure_single]; rfl⟩
  · -- Case 3: `VA ⊆ pmY.fiber j`
    let fibB : Fin M → Set (Fin B.card) := fun k ↦ {b | ePlug.symm (.inl b) ∈ pmY.fiber k}
    let UB : Set (Fin B.card) := ⋃ k, fibB k
    have hY_ne_j_inl : ∀ k, k ≠ j → ∀ v ∈ pmY.fiber k, ∃ b, ePlug v = .inl b := fun k hkj v hv ↦ by
      cases h : ePlug v with
      | inl b => exact ⟨b, rfl⟩
      | inr a => exact False.elim ((pmY.disjoint k j hkj).le_bot ⟨hv, hSubFib ⟨a, h⟩⟩)
    have hY_inl_iff : ∀ w b, ePlug w = .inl b → (w ∈ pmY.fiber i₀ ↔ b ∈ fibB i₀) ∧
        (w ∈ pmY.support \ pmY.fiber i₀ ↔ b ∈ UB \ fibB i₀) := fun w b hw ↦ by
      have hw' : w = ePlug.symm (.inl b) :=
        ePlug.injective (hw.trans (ePlug.apply_symm_apply _).symm)
      have hf : w ∈ pmY.fiber i₀ ↔ b ∈ fibB i₀ :=
        ⟨(fun h ↦ by change ePlug.symm (.inl b) ∈ pmY.fiber i₀; rwa [← hw']), fun h ↦ by rwa [hw']⟩
      have hs : w ∈ pmY.support ↔ b ∈ UB :=
        ⟨(fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
            exact Set.mem_iUnion.mpr ⟨k, by
              change ePlug.symm (.inl b) ∈ pmY.fiber k; rwa [← hw']⟩),
          (fun hb ↦ by
            rcases Set.mem_iUnion.mp hb with ⟨k, hk⟩
            exact Set.mem_iUnion.mpr ⟨k, by rwa [hw']⟩)⟩
      exact ⟨hf, by simp only [Set.mem_sdiff, hs, hf]⟩
    have hY_inr_disj : ∀ w₁ w₂ z₁ z₂, ePlug w₁ = .inr z₁ → ePlug w₂ = .inr z₂ →
        ¬ ((w₁ ∈ pmY.fiber i₀ ∧ w₂ ∈ pmY.support \ pmY.fiber i₀) ∨
          (w₁ ∈ pmY.support \ pmY.fiber i₀ ∧ w₂ ∈ pmY.fiber i₀)) := fun w₁ w₂ z₁ z₂ h₁ h₂ h ↦ by
      have h1 : w₁ ∈ pmY.fiber j := hSubFib ⟨z₁, h₁⟩
      have h2 : w₂ ∈ pmY.fiber j := hSubFib ⟨z₂, h₂⟩
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · by_cases hji : j = i₀
        · subst hji; exact hb.2 h2
        · exact (pmY.disjoint j i₀ hji).le_bot ⟨h1, ha⟩
      · by_cases hji : j = i₀
        · subst hji; exact ha.2 h1
        · exact (pmY.disjoint j i₀ hji).le_bot ⟨h2, hb⟩
    by_cases hrem : (pmY.fiber j \ VA).Nonempty
    · -- Subcase 3a: strict containment `VA ⊂ pmY.fiber j` → Commute!
      left
      let pmB : PrimeModule B M P :=
        { hn := pmY.hn, hP := pmY.hP, fiber := fibB
          nonempty := fun k ↦ by
            by_cases hkj : k = j
            · subst hkj; obtain ⟨v, hvj, hvn⟩ := hrem
              cases h : ePlug v with
              | inr a => exact False.elim (hvn ⟨a, h⟩)
              | inl b =>
                exact ⟨b, by
                  change ePlug.symm (.inl b) ∈ pmY.fiber k
                  rwa [ePlug.injective ((ePlug.apply_symm_apply _).trans h.symm)]⟩
            · obtain ⟨v, hv⟩ := pmY.nonempty k; obtain ⟨b, hb⟩ := hY_ne_j_inl k hkj v hv
              exact ⟨b, by
                change ePlug.symm (.inl b) ∈ pmY.fiber k
                rwa [ePlug.injective ((ePlug.apply_symm_apply _).trans hb.symm)]⟩
          disjoint := fun i₁ i₂ hij ↦ Set.disjoint_left.mpr fun b h₁ h₂ ↦
            (pmY.disjoint i₁ i₂ hij).le_bot ⟨h₁, h₂⟩
          cross_adj := fun i₁ i₂ hij u hu v hv ↦ by
            have := pmY.cross_adj i₁ i₂ hij _ hu _ hv
            rwa [← ePlug.map_adj_iff, ePlug.apply_symm_apply, ePlug.apply_symm_apply,
              SimpleGraph.LabeledGraph.plug_adj_inl_inl] at this
          isModule := fun {z} hz {u v} hu hv ↦ by
            rcases Set.mem_iUnion.mp hu with ⟨ku, hku⟩; rcases Set.mem_iUnion.mp hv with ⟨kv, hkv⟩
            have hzout : ePlug.symm (.inl z) ∉ pmY.support := fun hm ↦ by
              rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
            have hm := pmY.isModule hzout (Set.mem_iUnion.mpr ⟨ku, hku⟩) (Set.mem_iUnion.mpr ⟨kv,
              hkv⟩)
            rwa [← ePlug.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
              ePlug.apply_symm_apply, ePlug.apply_symm_apply,
              SimpleGraph.LabeledGraph.plug_adj_inl_inl,
              SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hm }
      let pmX := primeModuleTensLeft B A pmB
      let B' := delEdgesBetween B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)
      let S' : Set (Fin B.card) := if j = i₀ then S \ (UB \ fibB i₀) else S \ fibB i₀
      have hS'_ne : S' ≠ Set.univ := fun heq ↦ hS (Set.eq_univ_iff_forall.mpr fun b ↦ by
        have hb : b ∈ S' := heq.symm ▸ Set.mem_univ b
        by_cases hji : j = i₀
        · simp only [S', hji, ↓reduceIte, Set.mem_sdiff] at hb; exact hb.1
        · simp only [S', hji, ↓reduceIte, Set.mem_sdiff] at hb; exact hb.1)
      have hY_del : GraphIso
          (delEdgesBetween (contextPlug B S A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
          (contextPlug B' S' A) :=
        delEdges_plug_context_iso B A S S' (fibB i₀) (UB \ fibB i₀)
          (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀) hY_inl_iff hY_inr_disj
          (fun b w z hw ↦ by
            have hmem : w ∈ pmY.fiber j := hSubFib ⟨z, hw⟩
            by_cases hji : j = i₀
            · subst hji; simp only [S', ↓reduceIte, Set.mem_sdiff]
              have hwn : w ∉ pmY.support \ pmY.fiber j := fun h ↦ h.2 hmem
              tauto
            · simp only [S', hji, ↓reduceIte, Set.mem_sdiff]
              have hwn : w ∉ pmY.fiber i₀ := fun h ↦ (pmY.disjoint j i₀ hji).le_bot ⟨hmem, h⟩
              have hwr : w ∈ pmY.support \ pmY.fiber i₀ := ⟨Set.mem_iUnion.mpr ⟨j, hmem⟩, hwn⟩
              tauto)
      let e1 : GraphIso
          (delEdgesBetween (tensGraph B A) (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
          (contextPlug unitGraph ∅ (tensGraph B' A)) :=
        (delEdges_tensLeft_iso B A pmB i₀).trans (isoPlugUnitEmpty _)
      let e2 : GraphIso
          (delEdgesBetween (contextPlug B S A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
          (contextPlug unitGraph ∅ (contextPlug B' S' A)) :=
        hY_del.trans (isoPlugUnitEmpty _)
      exact ⟨pmX, .single (.ssurStep unitGraph ∅ B' S' A hS'_ne hA e1 e2), by
        rw [GSplusChain.measure_single]; rfl⟩
    · -- Subcase 3b: `pmY.fiber j = VA` → Eliminate!
      right
      have heq : pmY.fiber j = VA := Set.Subset.antisymm (fun v hv ↦ by
        by_contra hvn; exact hrem ⟨v, hv, hvn⟩) hSubFib
      have hfibB_j : fibB j = ∅ := by
        ext b; simp only [fibB, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hb; rw [heq] at hb; rcases hb with ⟨a,
          ha⟩; rw [ePlug.apply_symm_apply] at ha; cases ha
      by_cases hji : j = i₀
      · subst hji
        let S' : Set (Fin B.card) := S \ UB
        have hS'_ne : S' ≠ Set.univ := fun heqS ↦ hS (Set.eq_univ_iff_forall.mpr fun b ↦
          (heqS.symm ▸ Set.mem_univ b : b ∈ S').1)
        let eB_id : GraphIso (delEdgesBetween B (fibB j) (UB \ fibB j)) B :=
          SimpleGraph.LabeledGraph.Iso.ofEquiv (Equiv.refl _)
            (fun {u₀ v₀} ↦ by
              suffices ∀ u v : Fin B.card, B.graph.Adj u v ↔
                  B.graph.Adj u v ∧
                  ¬ ((u ∈ fibB j ∧ v ∈ UB \ fibB j) ∨ (u ∈ UB \ fibB j ∧
                    v ∈ fibB j)) from this u₀ v₀
              intro u v
              simp only [hfibB_j, Set.notMem_empty, false_and, and_false, or_self,
                not_false_eq_true, and_true])
            (fun _ ↦ rfl)
        have hY_del : GraphIso
            (delEdgesBetween (contextPlug B S A) (pmY.fiber j) (pmY.support \ pmY.fiber j))
            (contextPlug B S' A) :=
          (delEdges_plug_context_iso B A S S' (fibB j) (UB \ fibB j)
            (pmY.fiber j) (pmY.support \ pmY.fiber j) hY_inl_iff hY_inr_disj
            (fun b w z hw ↦ by
              have hmem : w ∈ pmY.fiber j := heq ▸ ⟨z, hw⟩
              have hwn : w ∉ pmY.support \ pmY.fiber j := fun h ↦ h.2 hmem
              simp only [S', Set.mem_sdiff, hfibB_j, Set.notMem_empty, false_and]; tauto)).trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eB_id
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl A) (fun x ↦ by
                change x ∈ S' ↔ x ∈ S'; rfl))
        let e1 : GraphIso (tensGraph B A) (contextPlug unitGraph ∅ (tensGraph B A)) :=
          isoPlugUnitEmpty _
        let e2 : GraphIso
            (delEdgesBetween (contextPlug B S A) (pmY.fiber j) (pmY.support \ pmY.fiber j))
            (contextPlug unitGraph ∅ (contextPlug B S' A)) :=
          hY_del.trans (isoPlugUnitEmpty _)
        exact ⟨.single (.ssurStep unitGraph ∅ B S' A hS'_ne hA e1 e2), by
          rw [GSplusChain.measure_single]
          change ∀ x ∈ (0 : Multiset ℕ), x < M; simp⟩
      · let B' := delEdgesBetween B (fibB i₀) (UB \ fibB i₀)
        let S' : Set (Fin B.card) := S \ fibB i₀
        have hS'_ne : S' ≠ Set.univ := fun heqS ↦ hS (Set.eq_univ_iff_forall.mpr fun b ↦
          (heqS.symm ▸ Set.mem_univ b : b ∈ S').1)
        have hY_del : GraphIso
            (delEdgesBetween (contextPlug B S A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
            (contextPlug B' S' A) :=
          delEdges_plug_context_iso B A S S' (fibB i₀) (UB \ fibB i₀)
            (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀) hY_inl_iff hY_inr_disj
            (fun b w z hw ↦ by
              have hmem : w ∈ pmY.fiber j := heq ▸ ⟨z, hw⟩
              have hwn : w ∉ pmY.fiber i₀ := fun h ↦ (pmY.disjoint j i₀ hji).le_bot ⟨hmem, h⟩
              have hwr : w ∈ pmY.support \ pmY.fiber i₀ := ⟨Set.mem_iUnion.mpr ⟨j, hmem⟩, hwn⟩
              simp only [S', Set.mem_sdiff]; tauto)
        have hF₀_sub : fibB i₀ ⊆ UB := Set.subset_iUnion fibB i₀
        have hUB_mod : IsModule B UB := by
          intro z hz u v hu hv
          rcases Set.mem_iUnion.mp hu with ⟨ku, hku⟩; rcases Set.mem_iUnion.mp hv with ⟨kv, hkv⟩
          have hzout : ePlug.symm (.inl z) ∉ pmY.support := fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
          have hm := pmY.isModule hzout (Set.mem_iUnion.mpr ⟨ku, hku⟩) (Set.mem_iUnion.mpr ⟨kv,
            hkv⟩)
          rwa [← ePlug.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
            ePlug.apply_symm_apply, ePlug.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hm
        have hF₀_mod : IsModule B (fibB i₀) := by
          intro z hz u v hu hv
          have hm := pmY.fiber_isModule i₀ (by exact hz) hu hv
          rwa [← ePlug.map_adj_iff, ← ePlug.map_adj_iff, ePlug.apply_symm_apply,
            ePlug.apply_symm_apply, ePlug.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hm
        have hF₀_ne : (fibB i₀).Nonempty := by
          obtain ⟨w, hw⟩ := pmY.nonempty i₀; obtain ⟨b, hb⟩ := hY_ne_j_inl i₀ (Ne.symm hji) w hw
          exact ⟨b, by
            change ePlug.symm (.inl b) ∈ pmY.fiber i₀
            rwa [ePlug.injective ((ePlug.apply_symm_apply _).trans hb.symm)]⟩
        obtain ⟨cB, hcB_le⟩ := moduleDelEdges_ssdrChain G B hF₀_sub hUB_mod hF₀_mod hF₀_ne
        let eTA1 : GraphIso (tensGraph B A) (contextPlug A Set.univ B) :=
          (SimpleGraph.FinVertexLabeledGraph.Iso.tensComm).trans (tensGraph_eq_plug_univ A B)
        let eTA2 : GraphIso (contextPlug A Set.univ B') (tensGraph B' A) :=
          (tensGraph_eq_plug_univ A B').symm.trans (SimpleGraph.FinVertexLabeledGraph.Iso.tensComm)
        let cTens : GSplusChain (tensGraph B A) (tensGraph B' A) :=
          ((cB.plug A Set.univ).isoLeft eTA1).isoRight eTA2
        let e1 : GraphIso (tensGraph B' A) (contextPlug unitGraph ∅ (tensGraph B' A)) :=
          isoPlugUnitEmpty _
        let e2 : GraphIso
            (delEdgesBetween (contextPlug B S A) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
            (contextPlug unitGraph ∅ (contextPlug B' S' A)) :=
          hY_del.trans (isoPlugUnitEmpty _)
        refine ⟨cTens.snoc (.ssurStep unitGraph ∅ B' S' A hS'_ne hA e1 e2), fun x hx ↦ ?_⟩
        rw [GSplusChain.measure_snoc] at hx
        have h0 : GSplusStep.intro G (.ssurStep unitGraph ∅ B' S' A hS'_ne hA e1 e2) = 0 := rfl
        rw [h0, add_zero] at hx
        simp only [cTens, GSplusChain.measure_isoRight, GSplusChain.measure_isoLeft,
          GSplusChain.measure_plug] at hx
        have hx' : x ∈ ssdrBadIntro G (B.induce (UB \ fibB i₀)) (moduleDecompS B UB (fibB i₀)) :=
          Multiset.mem_of_le hcB_le hx
        let U' : Set (Fin (contextPlug B S A).card) := pmY.support \ pmY.fiber j
        have hU'_lt := primeModule_delEdges_minus_fiber_intro_lt (G := G) pmY hji
        let eB_sub := SimpleGraph.FinVertexLabeledGraph.induceIso B (UB \ fibB i₀)
        let eY_sub := SimpleGraph.FinVertexLabeledGraph.induceIso (contextPlug B S A)
          (U' \ pmY.fiber i₀)
        have hbij : ∀ b, b ∈ UB \ fibB i₀ ↔ ePlug.symm (.inl b) ∈ U' \ pmY.fiber i₀ := fun b ↦ by
          have hnotj : ePlug.symm (.inl b) ∉ pmY.fiber j := fun h ↦ by
            rw [heq] at h; rcases h with ⟨_, ha⟩; rw [ePlug.apply_symm_apply] at ha; cases ha
          simp only [U', Set.mem_sdiff, UB, Set.mem_iUnion, fibB, Set.mem_ofPred_eq]
          exact ⟨fun ⟨⟨k, hk⟩, hni⟩ ↦ ⟨⟨Set.mem_iUnion.mpr ⟨k, hk⟩, hnotj⟩, hni⟩,
            fun ⟨⟨hm, _⟩, hni⟩ ↦ by rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact ⟨⟨k, hk⟩, hni⟩⟩
        let midEquiv : ↑(UB \ fibB i₀) ≃ ↑(U' \ pmY.fiber i₀) :=
          { toFun := fun ⟨b, hb⟩ ↦ ⟨ePlug.symm (.inl b), (hbij b).mp hb⟩
            invFun := fun ⟨v, hv⟩ ↦
              let bw : Fin B.card := match h : ePlug v with
                | .inl b => b
                | .inr a => False.elim (hv.1.2 (heq ▸ ⟨a, h⟩))
              ⟨bw, (hbij bw).mpr (by
                have hEq : ePlug.symm (.inl bw) = v := by
                  dsimp only [bw]
                  split
                  · rename_i b hb; rw [← hb, ePlug.symm_apply_apply]
                  · rename_i a ha; exact False.elim (hv.1.2 (heq ▸ ⟨a, ha⟩))
                rwa [hEq])⟩
            left_inv := fun ⟨b, hb⟩ ↦ by
              apply Subtype.ext; dsimp only
              have h1 : ePlug (ePlug.symm (.inl b)) = .inl b := ePlug.apply_symm_apply _
              split
              · rename_i b' hb'; rw [h1] at hb'; exact Sum.inl.inj hb'.symm
              · rename_i a ha; rw [h1] at ha; cases ha
            right_inv := fun ⟨v, hv⟩ ↦ by
              apply Subtype.ext; dsimp only
              split
              · rename_i b hb; rw [← hb, ePlug.symm_apply_apply]
              · rename_i a ha; exact False.elim (hv.1.2 (heq ▸ ⟨a, ha⟩)) }
        let eqv : Fin (B.induce (UB \ fibB i₀)).card ≃
            Fin ((contextPlug B S A).induce (U' \ pmY.fiber i₀)).card :=
          eB_sub.toEquiv.trans (midEquiv.trans eY_sub.toEquiv.symm)
        let heqv_iso : (B.induce (UB \ fibB i₀)).graph ≃g
            ((contextPlug B S A).induce (U' \ pmY.fiber i₀)).graph :=
          { toEquiv := eqv
            map_rel_iff' := fun {a b} ↦ by
              change ((contextPlug B S A).induce (U' \ pmY.fiber i₀)).graph.Adj (eqv a) (eqv b) ↔
                (B.induce (UB \ fibB i₀)).graph.Adj a b
              rw [← eY_sub.map_adj_iff, ← eB_sub.map_adj_iff]
              change ((contextPlug B S A).toLabeledGraph.induce (U' \ pmY.fiber i₀)).graph.Adj
                (eY_sub (eY_sub.symm (midEquiv (eB_sub a))))
                (eY_sub (eY_sub.symm (midEquiv (eB_sub b)))) ↔ _
              rw [eY_sub.apply_symm_apply, eY_sub.apply_symm_apply]
              change (contextPlug B S A).graph.Adj (ePlug.symm (.inl (eB_sub a).1))
                (ePlug.symm (.inl (eB_sub b).1)) ↔ B.graph.Adj (eB_sub a).1 (eB_sub b).1
              rw [← ePlug.map_adj_iff, ePlug.apply_symm_apply, ePlug.apply_symm_apply,
                SimpleGraph.LabeledGraph.plug_adj_inl_inl] }
        have hS_iff : ∀ a, a ∈ moduleDecompS B UB (fibB i₀) ↔
            eqv a ∈ moduleDecompS (contextPlug B S A) U' (pmY.fiber i₀) := fun a ↦ by
          change (∀ u ∈ fibB i₀, B.graph.Adj (eB_sub a).1 u) ↔
            ∀ w ∈ pmY.fiber i₀, (contextPlug B S A).graph.Adj (eY_sub (eqv a)).1 w
          have ha' : (eY_sub (eqv a)).1 = ePlug.symm (.inl (eB_sub a).1) := by
            change (eY_sub (eY_sub.symm (midEquiv (eB_sub a)))).1 = _
            rw [eY_sub.apply_symm_apply]; rfl
          rw [ha']
          constructor
          · intro h w hw
            obtain ⟨bw, hbw⟩ := hY_ne_j_inl i₀ (Ne.symm hji) w hw
            have hbw_mem : bw ∈ fibB i₀ := by
              change ePlug.symm (.inl bw) ∈ pmY.fiber i₀
              rwa [ePlug.injective ((ePlug.apply_symm_apply _).trans hbw.symm)]
            rw [← ePlug.map_adj_iff, ePlug.apply_symm_apply, hbw,
              SimpleGraph.LabeledGraph.plug_adj_inl_inl]
            exact h bw hbw_mem
          · intro h u hu
            have hu' := h (ePlug.symm (.inl u)) hu
            rwa [← ePlug.map_adj_iff, ePlug.apply_symm_apply, ePlug.apply_symm_apply,
              SimpleGraph.LabeledGraph.plug_adj_inl_inl] at hu'
        let p1 := SimpleGraph.FinVertexLabeledGraph.plugIso (B.induce (UB \ fibB i₀))
          (moduleDecompS B UB (fibB i₀)) (atomGraph litA)
        let p2 := SimpleGraph.FinVertexLabeledGraph.plugIso
          ((contextPlug B S A).induce (U' \ pmY.fiber i₀))
          (moduleDecompS (contextPlug B S A) U' (pmY.fiber i₀)) (atomGraph litA)
        let hPlug_iso : (contextPlug (B.induce (UB \ fibB i₀)) (moduleDecompS B UB (fibB i₀))
            (atomGraph litA)).graph ≃g
            (contextPlug ((contextPlug B S A).induce (U' \ pmY.fiber i₀))
              (moduleDecompS (contextPlug B S A) U' (pmY.fiber i₀)) (atomGraph litA)).graph :=
          { toEquiv := p1.toEquiv.trans ((Equiv.sumCongr eqv (Equiv.refl _)).trans p2.toEquiv.symm)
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
        have hEq_intro : ssdrBadIntro G (B.induce (UB \ fibB i₀)) (moduleDecompS B UB (fibB i₀)) =
            ssdrBadIntro G ((contextPlug B S A).induce (U' \ pmY.fiber i₀))
              (moduleDecompS (contextPlug B S A) U' (pmY.fiber i₀)) := by
          rw [ssdrBadIntro_def, ssdrBadIntro_def, badMultiset_eq_of_simpleGraphIso G hPlug_iso,
            badMultiset_eq_of_simpleGraphIso G heqv_iso]
        rw [hEq_intro] at hx'
        exact hU'_lt x hx'

/-! ### Zero-measure `(A ⅋ B) ⊗ (X ⅋ Y) ⟶ X[A]_S ⅋ (B ⅋ Y)` helper -/

/-- Zero-measure derivation of `X[A]_S ⅋ (B ⅋ Y)` from `(A ⅋ B) ⊗ (X ⅋ Y)` whenever `A, B, Y`
are nonempty. -/
public theorem tens_par_plug_zeroMeasure (G A B X Y : Graph) (S : Set (Fin X.card))
    (hA : 0 < A.card) (hB : 0 < B.card) (hY : 0 < Y.card) :
    ∃ c : GSplusChain (tensGraph (parGraph A B) (parGraph X Y))
      (parGraph (contextPlug X S A) (parGraph B Y)), c.measure G = 0 := by
  classical
  let eXY := SimpleGraph.FinVertexLabeledGraph.parIso X Y
  let S_plug : Set (Fin (parGraph X Y).card) := {v | ∃ x ∈ S, eXY v = .inl x}
  have hS_plug_ne : S_plug ≠ Set.univ := fun heq ↦ by
    have hmem : eXY.symm (.inr ⟨0, hY⟩) ∈ S_plug := heq.symm ▸ Set.mem_univ _
    rcases hmem with ⟨_, _, hx⟩; rw [eXY.apply_symm_apply] at hx; cases hx
  have hAB_pos : 0 < (parGraph A B).card := by
    change 0 < (SimpleGraph.FinVertexLabeledGraph.par A B).card
    rw [SimpleGraph.FinVertexLabeledGraph.par_card]; exact Nat.add_pos_left hA _
  -- Step 1: `ssurStep` `(X ⅋ Y) ⊗ (A ⅋ B) ⟶ (X ⅋ Y)[A ⅋ B]_{S_plug} ≅ X[A ⅋ B]_S ⅋ Y`
  let e1 : GraphIso (tensGraph (parGraph A B) (parGraph X Y))
      (contextPlug unitGraph ∅ (tensGraph (parGraph X Y) (parGraph A B))) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.tensComm).trans (isoPlugUnitEmpty _)
  let eStep1Out : GraphIso (contextPlug (parGraph X Y) S_plug (parGraph A B))
      (parGraph (contextPlug X S (parGraph A B)) Y) := by
    let pL := SimpleGraph.FinVertexLabeledGraph.plugIso (parGraph X Y) S_plug (parGraph A B)
    let pR := SimpleGraph.FinVertexLabeledGraph.parIso (contextPlug X S (parGraph A B)) Y
    let pX := SimpleGraph.FinVertexLabeledGraph.plugIso X S (parGraph A B)
    let mid : (Fin X.card ⊕ Fin Y.card) ⊕ Fin (parGraph A B).card ≃
        (Fin X.card ⊕ Fin (parGraph A B).card) ⊕ Fin Y.card :=
      { toFun := fun s ↦ match s with
          | .inl (.inl x) => .inl (.inl x)
          | .inl (.inr y) => .inr y
          | .inr z => .inl (.inr z)
        invFun := fun t ↦ match t with
          | .inl (.inl x) => .inl (.inl x)
          | .inl (.inr z) => .inr z
          | .inr y => .inl (.inr y)
        left_inv := fun s ↦ by rcases s with (x | y) | z <;> rfl
        right_inv := fun t ↦ by rcases t with (x | z) | y <;> rfl }
    let eqv := pL.toEquiv.trans
      ((Equiv.sumCongr eXY.toEquiv (Equiv.refl _)).trans
        (mid.trans ((Equiv.sumCongr pX.toEquiv.symm (Equiv.refl _)).trans pR.toEquiv.symm)))
    have hmap : ∀ u, pR (eqv u) = match pL u with
        | .inl v => match eXY v with | .inl x => .inl (pX.symm (.inl x)) | .inr y => .inr y
        | .inr z => .inl (pX.symm (.inr z)) := fun u ↦ by
      change pR (pR.symm (Sum.map pX.symm id (mid (Sum.map eXY id (pL u))))) = _
      rw [pR.apply_symm_apply]
      cases pL u with
      | inl v => rw [Sum.map_inl]; cases hv : eXY v <;> (dsimp only [mid]; rw [hv]; rfl)
      | inr z => rfl
    refine SimpleGraph.LabeledGraph.Iso.ofEquiv eqv ?_ ?_
    · intro u v
      rw [← pR.map_adj_iff, hmap u, hmap v, ← pL.map_adj_iff]
      have hSp : ∀ w x, eXY w = .inl x → (w ∈ S_plug ↔ x ∈ S) := fun w x hw ↦
        ⟨fun ⟨x', hx', he⟩ ↦ by rw [hw] at he; cases Sum.inl.inj he; exact hx',
          fun hx ↦ ⟨x, hx, hw⟩⟩
      have hSn : ∀ w y, eXY w = .inr y → w ∉ S_plug := fun w y hw ⟨_, _, he⟩ ↦ by
        rw [hw] at he; cases he
      cases hu : pL u with
      | inl vu =>
        cases hv : pL v with
        | inl vv =>
          dsimp only
          rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, ← eXY.map_adj_iff]
          cases hvu : eXY vu <;> cases hvv : eXY vv <;> dsimp only
          · rw [SimpleGraph.LabeledGraph.par_adj_inl, ← pX.map_adj_iff, pX.apply_symm_apply,
              pX.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inl,
              SimpleGraph.LabeledGraph.par_adj_inl]
          · exact iff_of_false (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
              (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
          · exact iff_of_false (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
              (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
          · rw [SimpleGraph.LabeledGraph.par_adj_inr, SimpleGraph.LabeledGraph.par_adj_inr]
        | inr zv =>
          dsimp only
          rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          cases hvu : eXY vu with
          | inl xu =>
            dsimp only
            rw [SimpleGraph.LabeledGraph.par_adj_inl, ← pX.map_adj_iff,
              pX.apply_symm_apply, pX.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inl_inr,
              hSp vu xu hvu]
          | inr yu =>
            dsimp only
            exact iff_of_false (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
              (hSn vu yu hvu)
      | inr zu =>
        cases hv : pL v with
        | inl vv =>
          dsimp only
          rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
          cases hvv : eXY vv with
          | inl xv =>
            dsimp only
            rw [SimpleGraph.LabeledGraph.par_adj_inl, ← pX.map_adj_iff,
              pX.apply_symm_apply, pX.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inr_inl,
              hSp vv xv hvv]
          | inr yv =>
            dsimp only
            exact iff_of_false (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
              (hSn vv yv hvv)
        | inr zv =>
          dsimp only
          rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.par_adj_inl,
            ← pX.map_adj_iff, pX.apply_symm_apply, pX.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr]
    · intro u
      rw [← pR.map_label, hmap u, ← pL.map_label]
      cases hu : pL u with
      | inl v =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.plug_label_inl, ← eXY.map_label]
        cases hv : eXY v with
        | inl x =>
          dsimp only
          change (contextPlug X S (parGraph A B)).toLabeledGraph.label (pX.symm (.inl x)) = _
          rw [← pX.map_label, pX.apply_symm_apply]; rfl
        | inr y =>
          dsimp only; rfl
      | inr z =>
        dsimp only
        change (contextPlug X S (parGraph A B)).toLabeledGraph.label (pX.symm (.inr z)) = _
        rw [← pX.map_label, pX.apply_symm_apply]; rfl
  let e2 : GraphIso (parGraph (contextPlug X S (parGraph A B)) Y)
      (contextPlug unitGraph ∅ (contextPlug (parGraph X Y) S_plug (parGraph A B))) :=
    eStep1Out.symm.trans (isoPlugUnitEmpty _)
  let c1 : GSplusChain (tensGraph (parGraph A B) (parGraph X Y))
      (parGraph (contextPlug X S (parGraph A B)) Y) :=
    .single (.ssurStep unitGraph ∅ (parGraph X Y) S_plug (parGraph A B) hS_plug_ne hAB_pos e1 e2)
  have hc1 : c1.measure G = 0 := by
    dsimp only [c1]; rw [GSplusChain.measure_single]; rfl
  -- Step 2: `contextPlug X S (parGraph A B) ⟶ parGraph (contextPlug X S A) B` with measure 0
  have hStep2 : ∃ c2 : GSplusChain (contextPlug X S (parGraph A B))
      (parGraph (contextPlug X S A) B), c2.measure G = 0 := by
    by_cases hSne : S.Nonempty
    · let eXA := SimpleGraph.FinVertexLabeledGraph.plugIso X S A
      let S' : Set (Fin (contextPlug X S A).card) := {v | ∃ x ∈ S, eXA v = .inl x}
      have hS'ne : S'.Nonempty := by
        obtain ⟨x, hx⟩ := hSne; exact ⟨eXA.symm (.inl x), x, hx, eXA.apply_symm_apply _⟩
      have hIso : ∀ (Z : Graph), GraphIso (contextPlug X S (parGraph A Z))
          (contextPlug (contextPlug X S A) S' Z) := fun Z ↦ by
        let pL := SimpleGraph.FinVertexLabeledGraph.plugIso X S (parGraph A Z)
        let pAZ := SimpleGraph.FinVertexLabeledGraph.parIso A Z
        let pR := SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug X S A) S' Z
        let mid : Fin X.card ⊕ (Fin A.card ⊕ Fin Z.card) ≃ (Fin X.card ⊕ Fin A.card) ⊕ Fin Z.card :=
          (Equiv.sumAssoc _ _ _).symm
        let eqv := pL.toEquiv.trans
          ((Equiv.sumCongr (Equiv.refl _) pAZ.toEquiv).trans
            (mid.trans ((Equiv.sumCongr eXA.toEquiv.symm (Equiv.refl _)).trans pR.toEquiv.symm)))
        have hmap : ∀ u, pR (eqv u) = match pL u with
            | .inl x => .inl (eXA.symm (.inl x))
            | .inr w => match pAZ w with
              | .inl a => .inl (eXA.symm (.inr a))
              | .inr z => .inr z := fun u ↦ by
          change pR (pR.symm (Sum.map eXA.symm id (mid (Sum.map id pAZ (pL u))))) = _
          rw [pR.apply_symm_apply]
          cases pL u with
          | inl x => rfl
          | inr w => rw [Sum.map_inr]; cases hw : pAZ w <;> (dsimp only [mid]; rw [hw]; rfl)
        refine SimpleGraph.LabeledGraph.Iso.ofEquiv eqv ?_ ?_
        · intro u v
          rw [← pR.map_adj_iff, hmap u, hmap v, ← pL.map_adj_iff]
          cases hu : pL u with
          | inl xu =>
            cases hv : pL v with
            | inl xv =>
              dsimp only
              rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, ← eXA.map_adj_iff,
                eXA.apply_symm_apply, eXA.apply_symm_apply,
                SimpleGraph.LabeledGraph.plug_adj_inl_inl,
                SimpleGraph.LabeledGraph.plug_adj_inl_inl]
            | inr wv =>
              dsimp only
              rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
              cases hwv : pAZ wv with
              | inl av =>
                dsimp only
                rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, ← eXA.map_adj_iff,
                  eXA.apply_symm_apply, eXA.apply_symm_apply,
                  SimpleGraph.LabeledGraph.plug_adj_inl_inr]
              | inr zv =>
                dsimp only
                rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                exact ⟨fun ⟨x', hx', he⟩ ↦ by
                    rw [eXA.apply_symm_apply] at he; cases Sum.inl.inj he; exact hx',
                  fun hx ↦ ⟨xu, hx, eXA.apply_symm_apply _⟩⟩
          | inr wu =>
            cases hv : pL v with
            | inl xv =>
              dsimp only
              rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
              cases hwu : pAZ wu with
              | inl au =>
                dsimp only
                rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, ← eXA.map_adj_iff,
                  eXA.apply_symm_apply, eXA.apply_symm_apply,
                  SimpleGraph.LabeledGraph.plug_adj_inr_inl]
              | inr zu =>
                dsimp only
                rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
                exact ⟨fun ⟨x', hx', he⟩ ↦ by
                    rw [eXA.apply_symm_apply] at he; cases Sum.inl.inj he; exact hx',
                  fun hx ↦ ⟨xv, hx, eXA.apply_symm_apply _⟩⟩
            | inr wv =>
              dsimp only
              rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, ← pAZ.map_adj_iff]
              cases hwu : pAZ wu <;> cases hwv : pAZ wv <;> dsimp only
              · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, ← eXA.map_adj_iff,
                  eXA.apply_symm_apply, eXA.apply_symm_apply,
                  SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.par_adj_inl]
              · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                exact iff_of_false (fun ⟨_, _, he⟩ ↦ by rw [eXA.apply_symm_apply] at he; cases he)
                  (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
              · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
                exact iff_of_false (fun ⟨_, _, he⟩ ↦ by rw [eXA.apply_symm_apply] at he; cases he)
                  (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
              · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.par_adj_inr]
        · intro u
          rw [← pR.map_label, hmap u, ← pL.map_label]
          cases hu : pL u with
          | inl x =>
            dsimp only
            change (contextPlug X S A).toLabeledGraph.label (eXA.symm (.inl x)) = _
            rw [← eXA.map_label, eXA.apply_symm_apply]; rfl
          | inr w =>
            dsimp only
            rw [SimpleGraph.LabeledGraph.plug_label_inr, ← pAZ.map_label]
            cases hw : pAZ w with
            | inl a =>
              dsimp only
              change (contextPlug X S A).toLabeledGraph.label (eXA.symm (.inr a)) = _
              rw [← eXA.map_label, eXA.apply_symm_apply]; rfl
            | inr z =>
              dsimp only; rfl
      let f1 : GraphIso (contextPlug X S (parGraph A B))
          (contextPlug unitGraph ∅ (contextPlug (contextPlug X S A) S' B)) :=
        (hIso B).trans (isoPlugUnitEmpty _)
      let f2 : GraphIso (parGraph (contextPlug X S A) B)
          (contextPlug unitGraph ∅ (parGraph (contextPlug X S A) B)) :=
        isoPlugUnitEmpty _
      refine ⟨.single (.ssdrStep unitGraph ∅ (contextPlug X S A) S' B hS'ne hB f1 f2), ?_⟩
      rw [GSplusChain.measure_single, GSplusStep.intro_ssdrStep, ssdrBadIntro_def]
      have hParPos : 0 < (parGraph A (atomGraph litA)).card := by
        change 0 < (SimpleGraph.FinVertexLabeledGraph.par A _).card
        rw [SimpleGraph.FinVertexLabeledGraph.par_card]; exact Nat.add_pos_left hA _
      rw [badMultiset_iso G ⟨(hIso (atomGraph litA)).symm⟩, badMultiset_plug G X S _ hParPos,
        badMultiset_plug G X S A hA, badMultiset_par, badMultiset_atomGraph_eq_zero, add_zero,
        tsub_self]
    · have hSemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
      subst hSemp
      exact ⟨.iso ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet X (parGraph A B)).trans
        ((SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc).symm.trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet X A).symm
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl B)))), by simp⟩
  obtain ⟨c2, hc2⟩ := hStep2
  let c2_plug := (c2.plug Y ∅).isoLeft
    ((SimpleGraph.FinVertexLabeledGraph.Iso.parComm).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet Y _).symm)
  let eOut : GraphIso (contextPlug Y ∅ (parGraph (contextPlug X S A) B))
      (parGraph (contextPlug X S A) (parGraph B Y)) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet Y _).trans
      ((SimpleGraph.FinVertexLabeledGraph.Iso.parComm).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc))
  exact ⟨c1.append (c2_plug.isoRight eOut), by
    rw [GSplusChain.measure_append, hc1, zero_add, GSplusChain.measure_isoRight]
    simp [c2_plug, hc2]⟩

end

end Papers.arxiv_2012_01102
