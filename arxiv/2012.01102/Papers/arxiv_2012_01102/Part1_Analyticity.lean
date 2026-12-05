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

public import Papers.arxiv_2012_01102.Part1_AnalyticitySsdr
public import Papers.arxiv_2012_01102.Part1_AnalyticityPdr3
public import Papers.arxiv_2012_01102.Part1_MLL
public import Papers.arxiv_2012_01102.Part1_AnalyticitySwitch
import Mathlib.Data.Multiset.DershowitzManna

/-!
# Section 8: Analyticity and Conservativity for `GS+`

This module proves the main results of Section 8 of Acclavio–Horne–Straßburger (arXiv:2012.01102):
- `thm_anaCon_prime`: prime-connector (`n ≥ 4`) analyticity for `GS+`.
- `cor_cocons` (`cor:cocons`): every `GS+`-provable cograph has a cograph-only derivation.
- `lem_switch_deri_down`, `lem_switch_deri_up`, `lem_switch_deri` (`lem:switch-deri`):
  between cographs, `ss↓` and `ss↑` are derivable using switch `sw` alone.
- `thm_conservativity` (`thm:conservativity`): for cographs,
  `Proves GSplus A ↔ Proves {aidr, swir} A`.
- `thm_anaCon` (`thm:anaCon`): full connector analyticity for all connectors `n ≥ 2`.
-/

namespace Papers.arxiv_2012_01102

public section

/-! ### 1. Unified single-step commutation / elimination (`step_commute_or_elim`) -/

private theorem step_commute_or_elim {G H' H : Graph} (s : GSplusStep H' H)
    {M : ℕ} {P : SimpleGraph (Fin M)} (pm : PrimeModule H M P) (i₀ : Fin M)
    (hns : ¬ IsSubconnector P G)
    (hmaxH : ∀ x ∈ badMultiset G H, x ≤ M)
    (hmaxS : ∀ x ∈ s.intro G, x ≤ M) :
    (∃ (pm' : PrimeModule H' M P)
      (c : GSplusChain
        (delEdgesBetween H' (pm'.fiber i₀) (pm'.support \ pm'.fiber i₀))
        (delEdgesBetween H (pm.fiber i₀) (pm.support \ pm.fiber i₀))),
      c.measure G ≤ s.intro G) ∨
    (∃ c : GSplusChain H'
      (delEdgesBetween H (pm.fiber i₀) (pm.support \ pm.fiber i₀)),
      ∀ x ∈ c.measure G, x < M) := by
  classical
  let scPair := stepContextOf (G := G) s
  let sc := scPair.1
  have hIntroEq : sc.introVal = s.intro G := scPair.2
  let eY := SimpleGraph.FinVertexLabeledGraph.plugIso sc.C sc.R sc.Y
  let VY : Set (Fin H.card) := {v | ∃ y, eY (sc.e2 v) = .inr y}
  have hVY_mod : IsModule H VY := by
    intro z hz u v hu hv
    rw [← sc.e2.map_adj_iff, ← sc.e2.map_adj_iff]
    have hz' : sc.e2 z ∉ {w | ∃ y, eY w = .inr y} := hz
    exact plug_right_isModule sc.C sc.R sc.Y hz' hu hv
  rcases primeModule_trichotomy pm hVY_mod with hDisj | hSub | ⟨j, hSubFib⟩
  · -- Case A: `pm.support` disjoint from `VY`
    left
    obtain ⟨pm', c, hc⟩ := step_commute_disjoint sc pm i₀ hDisj
    exact ⟨pm', c, hIntroEq ▸ hc⟩
  · -- Case C: `pm.support ⊆ VY` (inner step)
    let pmCY := primeModulePullback sc.e2.symm pm
    have hCY_sub : ∀ w ∈ pmCY.support, ∃ y, eY w = .inr y := fun w hw ↦ by
      rcases Set.mem_iUnion.mp hw with ⟨k, hk⟩
      have hv : sc.e2.symm w ∈ pm.support := Set.mem_iUnion.mpr ⟨k, hk⟩
      obtain ⟨y, hy⟩ := hSub hv
      rw [sc.e2.apply_symm_apply] at hy
      exact ⟨y, hy⟩
    let fibY : Fin M → Set (Fin sc.Y.card) := fun k ↦ {y | eY.symm (.inr y) ∈ pmCY.fiber k}
    let pmY : PrimeModule sc.Y M P :=
      { hn := pmCY.hn, hP := pmCY.hP, fiber := fibY
        nonempty := fun k ↦ by
          obtain ⟨w, hw⟩ := pmCY.nonempty k
          obtain ⟨y, hy⟩ := hCY_sub w (Set.mem_iUnion.mpr ⟨k, hw⟩)
          exact ⟨y, by
            change eY.symm (.inr y) ∈ pmCY.fiber k
            rwa [eY.injective ((eY.apply_symm_apply _).trans hy.symm)]⟩
        disjoint := fun i₁ i₂ hij ↦ Set.disjoint_left.mpr fun y h₁ h₂ ↦
          (pmCY.disjoint i₁ i₂ hij).le_bot ⟨h₁, h₂⟩
        cross_adj := fun i₁ i₂ hij u hu v hv ↦ by
          have := pmCY.cross_adj i₁ i₂ hij _ hu _ hv
          rwa [← eY.map_adj_iff, eY.apply_symm_apply, eY.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr] at this
        isModule := fun {z} hz {u v} hu hv ↦ by
          rcases Set.mem_iUnion.mp hu with ⟨ku, hku⟩; rcases Set.mem_iUnion.mp hv with ⟨kv, hkv⟩
          have hzout : eY.symm (.inr z) ∉ pmCY.support := fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
          have hm := pmCY.isModule hzout (Set.mem_iUnion.mpr ⟨ku, hku⟩)
            (Set.mem_iUnion.mpr ⟨kv, hkv⟩)
          rwa [← eY.map_adj_iff, ← eY.map_adj_iff, eY.apply_symm_apply, eY.apply_symm_apply,
            eY.apply_symm_apply, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr] at hm }
    have hpmCY_eq : pmCY.fiber i₀ = (primeModulePlugRight sc.C sc.R pmY).fiber i₀ ∧
        pmCY.support \ pmCY.fiber i₀ =
          (primeModulePlugRight sc.C sc.R pmY).support \
            (primeModulePlugRight sc.C sc.R pmY).fiber i₀ := by
      have hfeq : ∀ k, pmCY.fiber k = (primeModulePlugRight sc.C sc.R pmY).fiber k := fun k ↦ by
        ext w; constructor
        · intro hw; obtain ⟨y, hy⟩ := hCY_sub w (Set.mem_iUnion.mpr ⟨k, hw⟩)
          exact ⟨.inr y, ⟨y, by
            change eY.symm (.inr y) ∈ pmCY.fiber k
            rwa [eY.injective ((eY.apply_symm_apply _).trans hy.symm)], rfl⟩,
            eY.injective ((eY.apply_symm_apply _).trans hy.symm)⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy
      exact ⟨hfeq i₀, by simp only [PrimeModule.support_def, hfeq]⟩
    have hpreH : pm.support \ pm.fiber i₀ = sc.e2.toEquiv ⁻¹' (pmCY.support \ pmCY.fiber i₀) := by
      ext v
      have hss : sc.e2.symm (sc.e2 v) = v := sc.e2.symm_apply_apply v
      simp only [Set.mem_sdiff, Set.mem_preimage, PrimeModule.support_def, Set.mem_iUnion]
      change (∃ i, v ∈ pm.fiber i) ∧ v ∉ pm.fiber i₀ ↔
        (∃ i, sc.e2.symm (sc.e2 v) ∈ pm.fiber i) ∧ sc.e2.symm (sc.e2 v) ∉ pm.fiber i₀
      simp only [hss]
    have hpreHf : pm.fiber i₀ = sc.e2.toEquiv ⁻¹' (pmCY.fiber i₀) := by
      ext v
      have hss : sc.e2.symm (sc.e2 v) = v := sc.e2.symm_apply_apply v
      change v ∈ pm.fiber i₀ ↔ sc.e2.symm (sc.e2 v) ∈ pm.fiber i₀
      simp only [hss]
    have hH_del : GraphIso (delEdgesBetween H (pm.fiber i₀) (pm.support \ pm.fiber i₀))
        (contextPlug sc.C sc.R
          (delEdgesBetween sc.Y (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))) :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hpreH, hpreHf])).trans
        ((delEdgesBetween_iso_preimage sc.e2 (pmCY.fiber i₀) (pmCY.support \ pmCY.fiber i₀)).trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hpmCY_eq.2, hpmCY_eq.1])).trans
            (delEdgesBetween_plugRight_iso sc.C sc.R pmY i₀)))
    have hmaxY : ∀ x ∈ badMultiset G sc.Y, x ≤ M := fun x hx ↦ by
      have h2 : badMultiset G H = badMultiset G (contextPlug sc.C sc.R sc.Y) :=
        badMultiset_iso G ⟨sc.e2⟩
      rw [h2, badMultiset_plug G sc.C sc.R sc.Y sc.hY] at hmaxH
      exact hmaxH x (Multiset.mem_add.mpr (Or.inr hx))
    have liftComm :
        ∀ (pmX : PrimeModule sc.X M P)
          (cInner : GSplusChain
            (delEdgesBetween sc.X (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
            (delEdgesBetween sc.Y (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))),
          cInner.measure G ≤ sc.introVal →
          ∃ (pm' : PrimeModule H' M P)
            (c : GSplusChain
              (delEdgesBetween H' (pm'.fiber i₀) (pm'.support \ pm'.fiber i₀))
              (delEdgesBetween H (pm.fiber i₀) (pm.support \ pm.fiber i₀))),
            c.measure G ≤ s.intro G := fun pmX cInner hcIn ↦ by
      let pmCX := primeModulePlugRight sc.C sc.R pmX
      let pm' := primeModulePullback sc.e1 pmCX
      have hpreX : pm'.support \ pm'.fiber i₀ =
          sc.e1.toEquiv ⁻¹' (pmCX.support \ pmCX.fiber i₀) := by
        ext v
        simp only [Set.mem_sdiff, Set.mem_preimage, PrimeModule.support_def, Set.mem_iUnion]
        rfl
      have hH'_del : GraphIso (delEdgesBetween H' (pm'.fiber i₀) (pm'.support \ pm'.fiber i₀))
          (contextPlug sc.C sc.R
            (delEdgesBetween sc.X (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))) :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hpreX]; rfl)).trans
          ((delEdgesBetween_iso_preimage sc.e1 (pmCX.fiber i₀) (pmCX.support \ pmCX.fiber i₀)).trans
            (delEdgesBetween_plugRight_iso sc.C sc.R pmX i₀))
      refine ⟨pm', ((cInner.plug sc.C sc.R).isoLeft hH'_del).isoRight hH_del.symm, ?_⟩
      simpa [hIntroEq] using hcIn
    have liftElim :
        ∀ (cInner : GSplusChain sc.X
            (delEdgesBetween sc.Y (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))),
          (∀ x ∈ cInner.measure G, x < M) →
          ∃ c : GSplusChain H' (delEdgesBetween H (pm.fiber i₀) (pm.support \ pm.fiber i₀)),
            ∀ x ∈ c.measure G, x < M := fun cInner hcIn ↦
      ⟨((cInner.plug sc.C sc.R).isoLeft sc.e1).isoRight hH_del.symm, by simpa using hcIn⟩
    cases s with
    | aidrStep C R a e1 e2 =>
      -- `sc.Y = parGraph (atomGraph (atomDual a)) (atomGraph a)` has card 2 < 4 ≤ M!
      exfalso
      have hcard : M ≤ sc.Y.card := by
        let f : Fin M → Fin sc.Y.card := fun k ↦ (pmY.nonempty k).choose
        have hinj : Function.Injective f := fun i j hij ↦ by
          by_contra hne
          have hmem : f i ∈ pmY.fiber j := hij ▸ (pmY.nonempty j).choose_spec
          exact (pmY.disjoint i j hne).le_bot ⟨(pmY.nonempty i).choose_spec, hmem⟩
        simpa using Fintype.card_le_of_injective f hinj
      have hY2 : sc.Y.card = 2 := by
        change (parGraph (atomGraph (atomDual a)) (atomGraph a)).card = 2; simp
      have := pmY.hn; omega
    | ssdrStep C R B S A hS hA e1 e2 =>
      left
      obtain ⟨pmX, cIn, hcIn⟩ :=
        step_ssdr_inner (G := G) hS hA pmY i₀ hns hmaxY (by simpa using hmaxS)
      exact liftComm pmX cIn hcIn
    | ssurStep C R B S A hS hA e1 e2 =>
      rcases step_ssur_inner (G := G) hS hA pmY i₀ with ⟨pmX, cIn, hcIn⟩ | ⟨cIn, hcIn⟩
      · left; exact liftComm pmX cIn ((le_of_eq hcIn).trans (Multiset.zero_le _))
      · right; exact liftElim cIn hcIn
    | pdrStep C R Q M₁ N₁ hn hQ hM e1 e2 =>
      rcases step_pdr_inner G Q M₁ N₁ hn hQ hM pmY i₀ with ⟨pmX, cIn, hcIn⟩ | ⟨cIn, hcIn⟩
      · left; exact liftComm pmX cIn ((le_of_eq hcIn).trans (Multiset.zero_le _))
      · right
        exact liftElim cIn (fun x hx ↦ False.elim (Multiset.notMem_zero x (hcIn ▸ hx)))
  · -- Case B: `VY ⊆ pm.fiber j`
    by_cases hrem : 0 < sc.X.card ∨ (pm.fiber j \ VY).Nonempty
    · left
      obtain ⟨pm', c, hc⟩ := step_commute_subfiber sc pm i₀ j hSubFib hrem
      exact ⟨pm', c, hIntroEq ▸ hc⟩
    · right
      push Not at hrem
      have hX0 : sc.X.card = 0 := Nat.eq_zero_of_le_zero hrem.1
      have hEq : pm.fiber j = VY :=
        Set.Subset.antisymm (fun v hv ↦ by
          by_contra hvn
          have hmem : v ∈ pm.fiber j \ VY := ⟨hv, hvn⟩
          rw [hrem.2] at hmem; exact hmem) hSubFib
      exact step_elim_eq_fiber_empty sc pm i₀ j hX0 hEq

/-! ### 2. Pushing a prime module backward through a `GSplusChain` -/

private theorem chain_push_primeModule {G H : Graph} (c : GSplusChain unitGraph H)
    {M : ℕ} {P : SimpleGraph (Fin M)} (pm : PrimeModule H M P) (i₀ : Fin M)
    (hns : ¬ IsSubconnector P G)
    (hmaxH : ∀ x ∈ badMultiset G H, x ≤ M)
    (hmaxC : ∀ x ∈ c.measure G, x ≤ M) :
    ∃ (c' : GSplusChain unitGraph (delEdgesBetween H (pm.fiber i₀) (pm.support \ pm.fiber i₀)))
      (d : Multiset ℕ),
      (∀ x ∈ d, x < M) ∧ c'.measure G ≤ c.measure G + d := by
  induction c with
  | iso e =>
    exfalso
    obtain ⟨v, _⟩ := pm.nonempty i₀
    exact Fin.elim0 (e.symm v)
  | snoc cPrev s ih =>
    rw [GSplusChain.measure_snoc] at hmaxC ⊢
    have hmaxPrev : ∀ x ∈ cPrev.measure G, x ≤ M :=
      fun x hx ↦ hmaxC x (Multiset.mem_add.mpr (Or.inl hx))
    have hmaxS : ∀ x ∈ s.intro G, x ≤ M :=
      fun x hx ↦ hmaxC x (Multiset.mem_add.mpr (Or.inr hx))
    have hmaxH' : ∀ x ∈ badMultiset G _, x ≤ M := s.badMultiset_bound_back hmaxH hmaxS
    rcases step_commute_or_elim s pm i₀ hns hmaxH hmaxS with ⟨pm', cStep, hcStep⟩ | ⟨cElim, hcElim⟩
    · obtain ⟨cPrev', d, hd, hle⟩ := ih pm' hmaxH' hmaxPrev
      refine ⟨cPrev'.append cStep, d, hd, ?_⟩
      rw [GSplusChain.measure_append]
      calc cPrev'.measure G + cStep.measure G
          ≤ (cPrev.measure G + d) + s.intro G := add_le_add hle hcStep
        _ = cPrev.measure G + s.intro G + d := by ac_rfl
    · refine ⟨cPrev.append cElim, cElim.measure G, hcElim, ?_⟩
      rw [GSplusChain.measure_append]
      calc cPrev.measure G + cElim.measure G
          ≤ cPrev.measure G + s.intro G + cElim.measure G :=
            add_le_add (Multiset.le_add_right _ _) le_rfl

/-! ### 3. Splitting a chain at a maximal bad step & Dershowitz–Manna elimination -/

private theorem badMultiset_self (G : Graph) : badMultiset G G = 0 := by
  rw [badMultiset_eq_zero_iff]
  intro n P _ hPG
  exact ⟨hPG.isPrime.1, hPG.isPrime.2.1, n, P, hPG, ⟨SimpleGraph.Embedding.refl⟩⟩

private theorem chain_split_of_mem_measure {G H₁ H₂ : Graph} (c : GSplusChain H₁ H₂) {M : ℕ}
    (hM : M ∈ c.measure G) :
    ∃ (X Y : Graph) (cPre : GSplusChain H₁ X) (s : GSplusStep X Y) (cSuf : GSplusChain Y H₂),
      M ∈ s.intro G ∧ c.measure G = cPre.measure G + s.intro G + cSuf.measure G := by
  induction c with
  | iso e => simp at hM
  | snoc cPrev s ih =>
    rw [GSplusChain.measure_snoc, Multiset.mem_add] at hM
    rcases hM with hPrev | hS
    · obtain ⟨X, Y, cPre, s₀, cSuf, hM₀, heq⟩ := ih hPrev
      refine ⟨X, Y, cPre, s₀, cSuf.snoc s, hM₀, ?_⟩
      rw [GSplusChain.measure_snoc, GSplusChain.measure_snoc, heq]; ac_rfl
    · exact ⟨_, _, cPrev, s, .iso (SimpleGraph.FinVertexLabeledGraph.Iso.refl _), hS, by simp⟩

private theorem chain_badMultiset_bound_back {G H₁ H₂ : Graph} (c : GSplusChain H₁ H₂) {B : ℕ}
    (hH₂ : ∀ x ∈ badMultiset G H₂, x ≤ B) (hC : ∀ x ∈ c.measure G, x ≤ B) :
    ∀ x ∈ badMultiset G H₁, x ≤ B := by
  induction c with
  | iso e =>
    intro x hx; rw [badMultiset_iso G ⟨e⟩] at hx; exact hH₂ x hx
  | snoc cPrev s ih =>
    rw [GSplusChain.measure_snoc] at hC
    exact ih (s.badMultiset_bound_back hH₂ (fun x hx ↦ hC x (Multiset.mem_add.mpr (Or.inr hx))))
      (fun x hx ↦ hC x (Multiset.mem_add.mpr (Or.inl hx)))

private theorem isDershowitzMannaLT_of_le_add_smaller {s z d : Multiset ℕ} {M : ℕ}
    (hle : s ≤ z + d) (hd : ∀ a ∈ d, a < M) :
    Multiset.IsDershowitzMannaLT s (z + {M}) := by
  classical
  let z' : Multiset ℕ := s ∩ z
  let d' : Multiset ℕ := s - z
  have hs_eq : s = z' + d' := by
    ext a
    simp only [z', d', Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega
  have hz'_le : z' ≤ z := Multiset.inter_le_right
  have hd'_le : d' ≤ d := by
    rw [Multiset.le_iff_count] at hle ⊢
    intro a; specialize hle a
    simp only [d', Multiset.count_sub, Multiset.count_add] at hle ⊢
    omega
  refine ⟨z', d', (z - z') + {M}, ?_, hs_eq, ?_, ?_⟩
  · intro h0
    have hmem : M ∈ (z - z') + {M} := Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self M))
    rw [h0] at hmem; simp at hmem
  · rw [← add_assoc, add_tsub_cancel_of_le hz'_le]
  · intro a ha
    exact ⟨M, Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self M)),
      hd a (Multiset.mem_of_le hd'_le ha)⟩

private theorem chain_elim_measure (G : Graph) :
    ∀ (m : Multiset ℕ), ∀ c : GSplusChain unitGraph G, c.measure G = m →
      ∃ c₀ : GSplusChain unitGraph G, c₀.measure G = 0 := by
  intro m
  refine (Multiset.wellFounded_isDershowitzMannaLT (α := ℕ)).induction
    (C := fun m ↦ ∀ c : GSplusChain unitGraph G, c.measure G = m →
      ∃ c₀ : GSplusChain unitGraph G, c₀.measure G = 0) m fun m ih ↦ ?_
  intro c hcm
  by_cases hm0 : m = 0
  · exact ⟨c, hcm.trans hm0⟩
  · have hne : m.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hm0
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    let M := m.toFinset.max' hne
    have hM_mem : M ∈ m := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
    have hM_max : ∀ x ∈ m, x ≤ M := fun x hx ↦
      Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)
    obtain ⟨X, Y, cPre, sBad, cSuf, hM_s, hMeasEq⟩ :=
      chain_split_of_mem_measure c (hcm.symm ▸ hM_mem)
    obtain ⟨P, pm, i₀, cTail, hns, hSing, hcTail⟩ := ssdrStep_factor_primeModule sBad hM_s
    have hmaxC : ∀ x ∈ c.measure G, x ≤ M := by rw [hcm]; exact hM_max
    have hmaxSuf : ∀ x ∈ cSuf.measure G, x ≤ M := fun x hx ↦
      hmaxC x (by rw [hMeasEq]; exact Multiset.mem_add.mpr (Or.inr hx))
    have hmaxS : ∀ x ∈ sBad.intro G, x ≤ M := fun x hx ↦
      hmaxC x (by
        rw [hMeasEq]
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hx))))
    have hmaxPre : ∀ x ∈ cPre.measure G, x ≤ M := fun x hx ↦
      hmaxC x (by
        rw [hMeasEq]
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hx))))
    have hbadG : ∀ x ∈ badMultiset G G, x ≤ M := by
      rw [badMultiset_self]; simp
    have hmaxY : ∀ x ∈ badMultiset G Y, x ≤ M := chain_badMultiset_bound_back cSuf hbadG hmaxSuf
    have hmaxX : ∀ x ∈ badMultiset G X, x ≤ M := sBad.badMultiset_bound_back hmaxY hmaxS
    obtain ⟨cPre', d, hd, hcPre'⟩ := chain_push_primeModule cPre pm i₀ hns hmaxX hmaxPre
    let cNew : GSplusChain unitGraph G := (cPre'.append cTail).append cSuf
    have hlt : Multiset.IsDershowitzMannaLT (cNew.measure G) m := by
      have hmt : m = (cPre.measure G + cSuf.measure G) + {M} := by
        rw [← hcm, hMeasEq, hSing]; ac_rfl
      rw [hmt]
      refine isDershowitzMannaLT_of_le_add_smaller ?_ hd
      simp only [cNew, GSplusChain.measure_append, hcTail, add_zero]
      calc cPre'.measure G + cSuf.measure G
          ≤ (cPre.measure G + d) + cSuf.measure G := add_le_add hcPre' le_rfl
        _ = cPre.measure G + cSuf.measure G + d := by ac_rfl
    exact ih (cNew.measure G) hlt cNew rfl

/-! ### 4. Prime-connector analyticity and cograph conservativity (`cor_cocons`) -/

/-- Prime-connector (`n ≥ 4`) analyticity for `GS+`: every `GS+`-provable graph `G` has a
derivation in which every intermediate graph only has prime connectors (`n ≥ 4`) that are
subconnectors of `G`. -/
theorem thm_anaCon_prime {G : Graph} (h : Proves GSplus G) :
    ∃ d : Derivation GSplus unitGraph G,
      d.AllGraphs (fun H ↦ ∀ (n : ℕ) (P : SimpleGraph (Fin n)),
        4 ≤ n → IsConnector P H → IsSubconnector P G) := by
  obtain ⟨d0⟩ := h
  let c0 := gsplusChainOfOpenDeriv d0
  obtain ⟨c, hc0⟩ := chain_elim_measure G (c0.measure G) c0 rfl
  obtain ⟨d, hd⟩ := c.toOpenDeriv_badMultiset_zero (badMultiset_self G) hc0
  exact ⟨d, hd.mono fun H hH ↦ (badMultiset_eq_zero_iff G H).mp hH⟩

/-- Corollary `cor:cocons` (L4023): every `GS+`-provable cograph `A` admits a `GS+`-derivation
containing only cographs. -/
theorem cor_cocons {A : Graph} (hA : IsCograph A) (h : Proves GSplus A) :
    ∃ d : Derivation GSplus unitGraph A, d.AllGraphs IsCograph := by
  obtain ⟨d, hd⟩ := thm_anaCon_prime h
  refine ⟨d, hd.mono fun H hH ↦ ?_⟩
  rw [isCograph_iff_connectors_card_two]
  intro n P hPH
  rcases hPH.isPrime.2.2 with h2 | h4
  · exact h2
  · exfalso
    have hsub : IsSubconnector P A := hH n P h4 hPH
    obtain ⟨_, _, m, Q, hQA, ⟨f⟩⟩ := hsub
    have hm2 : m = 2 := (isCograph_iff_connectors_card_two A).mp hA m Q hQA
    have hle : n ≤ m := by
      have hc := Fintype.card_le_of_injective f f.injective
      simpa using hc
    omega

/-! ### 6. Conservativity (`thm_conservativity`) -/

private theorem derives_mono {S₁ S₂ : System} {G H : Graph} (hsub : S₁ ⊆ S₂)
    (h : Derives S₁ G H) : Derives S₂ G H := by
  obtain ⟨d⟩ := h
  induction d with
  | id G => exact ⟨LinearLogic.OpenDeriv.id G⟩
  | iso e => exact ⟨LinearLogic.OpenDeriv.iso e⟩
  | step r hr hab => exact ⟨LinearLogic.OpenDeriv.step r (hsub hr) hab⟩
  | comp _ _ ih1 ih2 =>
    obtain ⟨d1⟩ := ih1; obtain ⟨d2⟩ := ih2; exact ⟨d1.comp d2⟩
  | compose Q _ ih =>
    exact ⟨LinearLogic.OpenDeriv.compose Q (fun i ↦ Classical.choice (ih i))⟩

private theorem cograph_deriv_to_aidr_swir {X Y : Graph} (d : Derivation GSplus X Y)
    (hd : d.AllGraphs IsCograph) : Derives {aidr, swir} X Y := by
  induction d with
  | id G => exact ⟨LinearLogic.OpenDeriv.id G⟩
  | iso e => exact ⟨LinearLogic.OpenDeriv.iso e⟩
  | comp d1 d2 ih1 ih2 =>
    obtain ⟨e1⟩ := ih1 hd.1; obtain ⟨e2⟩ := ih2 hd.2; exact ⟨e1.comp e2⟩
  | compose Q dFam ih =>
    exact ⟨LinearLogic.OpenDeriv.compose Q (fun i ↦ Classical.choice (ih i (hd.2.2 i)))⟩
  | step r hr hab =>
    have hX : IsCograph _ := hd.1
    have hY : IsCograph _ := hd.2
    have hmem : r = ssur ∨ r = aidr ∨ r = ssdr ∨ r = pdr := by
      simpa [GSplus_eq, GS_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        or_assoc] using hr
    rcases hmem with rfl | rfl | rfl | rfl
    · exact derives_mono (by intro x hx; simp [Set.mem_singleton_iff.mp hx])
        (lem_switch_deri_up hX hY hab)
    · exact ⟨LinearLogic.OpenDeriv.step aidr (by simp) hab⟩
    · exact derives_mono (by intro x hx; simp [Set.mem_singleton_iff.mp hx])
        (lem_switch_deri_down hX hY hab)
    · exfalso
      obtain ⟨n, Q, M, N, hn, hQ, hM, _, hEqY⟩ := pdr_iff.mp hab
      have hPar : IsConnector Qᶜ (parGraph (skeletonCompose Qᶜ M) (skeletonCompose Q N)) := by
        by_cases hN : 0 < (skeletonCompose Q N).card
        · have hMpos : 0 < (skeletonCompose Qᶜ M).card := by
            let eM := SimpleGraph.FinVertexLabeledGraph.composeIso Qᶜ M
            exact Fin.pos (eM.symm ⟨⟨0, by omega⟩, ⟨0, hM _⟩⟩)
          exact IsConnector.par_left hMpos hN ⟨SimpleGraph.FinVertexLabeledGraph.Iso.refl _⟩
            (IsConnector.prime_root hn (primeGraph_compl hQ) hM
              ⟨SimpleGraph.FinVertexLabeledGraph.Iso.refl _⟩ ⟨SimpleGraph.Iso.refl⟩)
        · have hN0 : (skeletonCompose Q N).card = 0 := Nat.eq_zero_of_not_pos hN
          have ePar : GraphIso (parGraph (skeletonCompose Qᶜ M) (skeletonCompose Q N))
              (skeletonCompose Qᶜ M) :=
            (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) (isoEmptyOfCardZero hN0)).trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty _)
          exact IsConnector.prime_root hn (primeGraph_compl hQ) hM ⟨ePar⟩ ⟨SimpleGraph.Iso.refl⟩
      have hn2 := (isCograph_iff_connectors_card_two _).mp (hEqY ▸ hY) n Qᶜ hPar
      omega

private theorem aidr_swir_to_gsplus {X Y : Graph} (d : Derivation {aidr, swir} X Y) :
    Derives GSplus X Y := by
  have hsw : IsDerivable GSplus swir :=
    lem_switch_of_ssdr (fun A B hab ↦ ⟨LinearLogic.OpenDeriv.step ssdr
      (by simp [GSplus_eq, GS_eq]) hab⟩)
  induction d with
  | id G => exact ⟨LinearLogic.OpenDeriv.id G⟩
  | iso e => exact ⟨LinearLogic.OpenDeriv.iso e⟩
  | comp _ _ ih1 ih2 =>
    obtain ⟨e1⟩ := ih1; obtain ⟨e2⟩ := ih2; exact ⟨e1.comp e2⟩
  | compose Q _ ih =>
    exact ⟨LinearLogic.OpenDeriv.compose Q (fun i ↦ Classical.choice (ih i))⟩
  | step r hr hab =>
    rcases hr with rfl | rfl
    · exact ⟨LinearLogic.OpenDeriv.step aidr (by simp [GSplus_eq, GS_eq]) hab⟩
    · exact hsw _ _ hab

/-- Theorem `thm:conservativity` (L4091): for any cograph `A`, `Proves GSplus A` holds iff
`Proves {aidr, swir} A`. -/
theorem thm_conservativity {A : Graph} (hA : IsCograph A) :
    Proves GSplus A ↔ Proves {aidr, swir} A := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := cor_cocons hA h
    exact cograph_deriv_to_aidr_swir d hd
  · intro ⟨d⟩
    exact aidr_swir_to_gsplus d

/-! ### 7. Full Analyticity for all connectors `n ≥ 2` (`thm_anaCon`) -/

private def MLLFormula.hasPar : MLLFormula → Prop
  | .atom _ => False
  | .par _ _ => True
  | .tens φ ψ => φ.hasPar ∨ ψ.hasPar

private theorem MLLProves.exists_par_or_two {Γ : MLLSequent} (h : MLLProves Γ) :
    2 ≤ Γ.card ∨ ∃ ψ ∈ Γ, ψ.hasPar := by
  induction h with
  | ax a => left; simp
  | par _ => right; exact ⟨_, Multiset.mem_cons_self _ _, trivial⟩
  | @tens Γ Δ φ ψ _ _ ih1 ih2 =>
    by_cases hΓ : Γ = 0
    · subst hΓ
      rcases ih1 with h2 | ⟨χ, hχ, hχp⟩
      · simp at h2
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hχ; subst hχ
        right; exact ⟨.tens χ ψ, Multiset.mem_cons_self _ _, Or.inl hχp⟩
    · left
      have hpos : 0 < Γ.card := Multiset.card_pos.mpr hΓ
      simp only [Multiset.card_cons, Multiset.card_add]; omega
  | @mix Γ Δ _ _ ih1 _ =>
    rcases ih1 with h2 | ⟨χ, hχ, hχp⟩
    · left; simp only [Multiset.card_add]; omega
    · right; exact ⟨χ, Multiset.mem_add.mpr (Or.inl hχ), hχp⟩

private theorem list_parFormula (a : Atom) (l : List Atom) :
    ∃ φ : MLLFormula,
      GraphEquiv (φ.toGraph) (l.foldl (fun acc b ↦ parGraph acc (atomGraph b)) (atomGraph a)) ∧
      (∀ x : Atom, φ.atomOcc x = (a :: l).count x) := by
  induction l generalizing a with
  | nil =>
    refine ⟨.atom a, def_equiv_refl _, fun x ↦ ?_⟩
    by_cases h : a = x
    · subst h; simp [MLLFormula.atomOcc_atom]
    · simp [MLLFormula.atomOcc_atom, h]
  | cons b bs ih =>
    obtain ⟨ψ, hψG, hψOcc⟩ := ih b
    refine ⟨.par (.atom a) ψ, ?_, fun x ↦ ?_⟩
    · have hfold : ∀ (X Y : Graph) (xs : List Atom),
          GraphEquiv (parGraph X (xs.foldl (fun acc c ↦ parGraph acc (atomGraph c)) Y))
            (xs.foldl (fun acc c ↦ parGraph acc (atomGraph c)) (parGraph X Y)) := by
        intro X Y xs
        induction xs generalizing Y with
        | nil => exact def_equiv_refl _
        | cons c cs ihc =>
          simp only [List.foldl_cons]
          exact def_equiv_trans (ihc (parGraph Y (atomGraph c)))
            (by
              have hcong : ∀ (U V : Graph) (zs : List Atom), GraphEquiv U V →
                  GraphEquiv (zs.foldl (fun acc d ↦ parGraph acc (atomGraph d)) U)
                    (zs.foldl (fun acc d ↦ parGraph acc (atomGraph d)) V) := by
                intro U V zs hUV
                induction zs generalizing U V with
                | nil => exact hUV
                | cons d ds ihd =>
                  obtain ⟨eUV⟩ := hUV
                  exact ihd _ _ ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eUV
                    (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)⟩
              exact hcong _ _ cs ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc.symm⟩)
      obtain ⟨eψ⟩ := hψG
      exact def_equiv_trans
        ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) eψ⟩
        (hfold (atomGraph a) (atomGraph b) bs)
    · by_cases h : a = x
      · subst h
        simp only [MLLFormula.atomOcc_par, MLLFormula.atomOcc_atom, hψOcc, List.count_cons,
          beq_self_eq_true, ↓reduceIte]
        omega
      · simp only [MLLFormula.atomOcc_par, MLLFormula.atomOcc_atom, hψOcc, List.count_cons,
          beq_iff_eq, h, ↓reduceIte, zero_add, add_zero]

private theorem list_tensFormula (a : Atom) (l : List Atom) :
    ∃ φ : MLLFormula, ¬ φ.hasPar ∧
      GraphEquiv (φ.toGraph)
        (l.foldl (fun acc b ↦ tensGraph acc (atomGraph b)) (atomGraph a)) := by
  induction l generalizing a with
  | nil => exact ⟨.atom a, id, def_equiv_refl _⟩
  | cons b bs ih =>
    obtain ⟨ψ, hψNo, hψG⟩ := ih b
    refine ⟨.tens (.atom a) ψ, fun h ↦ h.elim id hψNo, ?_⟩
    have hfold : ∀ (X Y : Graph) (xs : List Atom),
        GraphEquiv (tensGraph X (xs.foldl (fun acc c ↦ tensGraph acc (atomGraph c)) Y))
          (xs.foldl (fun acc c ↦ tensGraph acc (atomGraph c)) (tensGraph X Y)) := by
      intro X Y xs
      induction xs generalizing Y with
      | nil => exact def_equiv_refl _
      | cons c cs ihc =>
        simp only [List.foldl_cons]
        exact def_equiv_trans (ihc (tensGraph Y (atomGraph c)))
          (by
            have hcong : ∀ (U V : Graph) (zs : List Atom), GraphEquiv U V →
                GraphEquiv (zs.foldl (fun acc d ↦ tensGraph acc (atomGraph d)) U)
                  (zs.foldl (fun acc d ↦ tensGraph acc (atomGraph d)) V) := by
              intro U V zs hUV
              induction zs generalizing U V with
              | nil => exact hUV
              | cons d ds ihd =>
                obtain ⟨eUV⟩ := hUV
                exact ihd _ _ ⟨SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr eUV
                  (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)⟩
            exact hcong _ _ cs ⟨SimpleGraph.FinVertexLabeledGraph.Iso.tensAssoc.symm⟩)
    obtain ⟨eψ⟩ := hψG
    exact def_equiv_trans
      ⟨SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) eψ⟩
      (hfold (atomGraph a) (atomGraph b) bs)

private theorem edgeless_iso_foldl (G : Graph) (hcard : 0 < G.card)
    (hno : ∀ u v : Fin G.card, ¬ G.graph.Adj u v) :
    ∃ (a : Atom) (l : List Atom),
      GraphEquiv G (l.foldl (fun acc b ↦ parGraph acc (atomGraph b)) (atomGraph a)) ∧
      (∀ x : Atom, (a :: l).count x = (Finset.univ.filter fun u : Fin G.card ↦ G.label u =
        x).card) := by
  classical
  have haux : ∀ (n : ℕ) (H : Graph), H.card = n + 1 →
      (∀ u v : Fin H.card, ¬ H.graph.Adj u v) →
      ∃ (a : Atom) (l : List Atom),
        GraphEquiv H (l.foldl (fun acc b ↦ parGraph acc (atomGraph b)) (atomGraph a)) ∧
        (∀ x : Atom, (a :: l).count x =
          (Finset.univ.filter fun u : Fin H.card ↦ H.label u = x).card) := by
    intro n
    induction n with
    | zero =>
      intro H hH1 _
      let u0 : Fin H.card := ⟨0, by omega⟩
      have hEq0 : ∀ u : Fin H.card, u = u0 := fun u ↦ Fin.ext (by
        have hu : u.1 < 0 + 1 := Nat.lt_of_lt_of_eq u.2 hH1; dsimp only [u0]; omega)
      refine ⟨H.label u0, [], ⟨?_⟩, fun x ↦ ?_⟩
      · let eqv : Fin H.card ≃ Fin (atomGraph (H.label u0)).card :=
          { toFun := fun _ ↦ ⟨0, by simp⟩
            invFun := fun _ ↦ u0
            left_inv := fun u ↦ (hEq0 u).symm
            right_inv := fun v ↦
              Fin.ext (by dsimp only; have hv : v.1 < 1 := v.2; omega) }
        refine SimpleGraph.LabeledGraph.Iso.ofEquiv eqv ?_ ?_
        · intro u v
          rw [hEq0 u, hEq0 v]; simp
        · intro u
          rw [hEq0 u]; rfl
      · have hfilt : (Finset.univ.filter fun u : Fin H.card ↦ H.label u = x) =
            if H.label u0 = x then {u0} else ∅ := by
          ext u; rw [hEq0 u]
          by_cases h : H.label u0 = x <;> simp [h]
        rw [hfilt]
        by_cases h : H.label u0 = x
        · subst h; simp
        · simp [h]
    | succ k ih =>
      intro H hHk hnoH
      let uLast : Fin H.card := ⟨k + 1, by omega⟩
      let H' := H.induce {u | u ≠ uLast}
      let eH' := SimpleGraph.FinVertexLabeledGraph.induceIso H {u | u ≠ uLast}
      have hH'card : H'.card = k + 1 := by
        have h1 : H'.card = Fintype.card {u : Fin H.card // u ≠ uLast} := by
          rw [← Fintype.card_fin H'.card]
          exact Fintype.card_eq.mpr ⟨eH'.toEquiv⟩
        rw [h1, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
      have hnoH' : ∀ u v : Fin H'.card, ¬ H'.graph.Adj u v := fun u v hadj ↦
        hnoH _ _ (eH'.map_adj_iff.mp hadj)
      obtain ⟨a, l, ⟨ePrev⟩, hcnt⟩ := ih H' hH'card hnoH'
      have hSplit : GraphIso H (parGraph H' (atomGraph (H.label uLast))) := by
        let ePar := SimpleGraph.FinVertexLabeledGraph.parIso H' (atomGraph (H.label uLast))
        let mid : Fin H.card ≃ Fin H'.card ⊕ Fin (atomGraph (H.label uLast)).card :=
          { toFun := fun u ↦ if h : u = uLast then .inr ⟨0, by simp⟩
              else .inl (eH'.symm ⟨u, h⟩)
            invFun := fun s ↦ match s with | .inl w => (eH' w).1 | .inr _ => uLast
            left_inv := fun u ↦ by
              by_cases h : u = uLast
              · subst h; simp
              · simp only [h, ↓reduceDIte]
                exact congrArg Subtype.val (eH'.apply_symm_apply ⟨u, h⟩)
            right_inv := fun s ↦ by
              rcases s with w | z
              · have hw : (eH' w).1 ≠ uLast := (eH' w).2
                simp only [hw, ↓reduceDIte, Subtype.coe_eta]
                exact congrArg Sum.inl (eH'.symm_apply_apply w)
              · simp only [↓reduceDIte]; congr 1
                exact Fin.ext (by dsimp only; have hz : z.1 < 1 := z.2; omega) }
        have hePar : ∀ w, ePar (ePar.toEquiv.symm w) = w := ePar.toEquiv.apply_symm_apply
        refine SimpleGraph.LabeledGraph.Iso.ofEquiv (mid.trans ePar.toEquiv.symm) ?_ ?_
        · intro u v
          rw [← ePar.map_adj_iff]
          simp only [Equiv.trans_apply, hePar, hnoH u v, iff_false]
          cases hm1 : mid u <;> cases hm2 : mid v
          · rw [SimpleGraph.LabeledGraph.par_adj_inl]; exact hnoH' _ _
          · exact SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _
          · exact SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _
          · rw [SimpleGraph.LabeledGraph.par_adj_inr]
            exact fun h ↦ (SimpleGraph.bot_adj _ _).mp h
        · intro u
          rw [← ePar.map_label]
          simp only [Equiv.trans_apply, hePar]
          by_cases h : u = uLast
          · subst h
            simp only [mid, Equiv.coe_fn_mk, ↓reduceDIte,
              SimpleGraph.LabeledGraph.par_label_inr]
            rfl
          · simp only [mid, Equiv.coe_fn_mk, h, ↓reduceDIte,
              SimpleGraph.LabeledGraph.par_label_inl]
            rw [← eH'.map_label, eH'.apply_symm_apply]; rfl
      refine ⟨a, l ++ [H.label uLast], ?_, fun x ↦ ?_⟩
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact ⟨hSplit.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr ePrev
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _))⟩
      · rw [show a :: (l ++ [H.label uLast]) = (a :: l) ++ [H.label uLast] from rfl,
          List.count_append, hcnt x, List.count_singleton]
        have hbij : (Finset.univ.filter fun u : Fin H'.card ↦ H'.label u = x).card =
            ((Finset.univ.erase uLast).filter fun u : Fin H.card ↦ H.label u = x).card := by
          refine Finset.card_bij (fun u _ ↦ (eH' u).1) ?_ ?_ ?_
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
              and_true] at hu ⊢
            refine ⟨(eH' u).2, ?_⟩
            rw [← hu]; exact (eH'.map_label u).symm
          · intro u₁ _ u₂ _ heq; exact eH'.injective (Subtype.ext heq)
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hu
            refine ⟨eH'.symm ⟨u, hu.1⟩, ?_,
              congrArg Subtype.val (eH'.apply_symm_apply ⟨u, hu.1⟩)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change H'.toLabeledGraph.label (eH'.symm ⟨u, hu.1⟩) = x
            rw [← eH'.map_label, eH'.apply_symm_apply]; exact hu.2
        rw [hbij]
        have hpart : (Finset.univ.filter fun u : Fin H.card ↦ H.label u = x) =
            ((Finset.univ.erase uLast).filter fun u : Fin H.card ↦ H.label u = x) ∪
              if H.label uLast = x then {uLast} else ∅ := by
          ext u; by_cases h : u = uLast
          · subst h; by_cases hl : H.label uLast = x <;> simp [hl]
          · by_cases hl : H.label uLast = x <;> simp [h, hl]
        rw [hpart, Finset.card_union_of_disjoint]
        · by_cases hl : H.label uLast = x
          · subst hl; simp
          · simp [hl]
        · by_cases hl : H.label uLast = x <;> simp [hl]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard)
  exact haux m G hm hno

private theorem clique_iso_foldl (G : Graph) (hcard : 0 < G.card)
    (hclique : ∀ u v : Fin G.card, u ≠ v → G.graph.Adj u v) :
    ∃ (a : Atom) (l : List Atom),
      GraphEquiv G (l.foldl (fun acc b ↦ tensGraph acc (atomGraph b)) (atomGraph a)) := by
  classical
  have haux : ∀ (n : ℕ) (H : Graph), H.card = n + 1 →
      (∀ u v : Fin H.card, u ≠ v → H.graph.Adj u v) →
      ∃ (a : Atom) (l : List Atom),
        GraphEquiv H (l.foldl (fun acc b ↦ tensGraph acc (atomGraph b)) (atomGraph a)) := by
    intro n
    induction n with
    | zero =>
      intro H hH1 _
      let u0 : Fin H.card := ⟨0, by omega⟩
      have hEq0 : ∀ u : Fin H.card, u = u0 := fun u ↦ Fin.ext (by
        have hu : u.1 < 0 + 1 := Nat.lt_of_lt_of_eq u.2 hH1; dsimp only [u0]; omega)
      refine ⟨H.label u0, [], ⟨?_⟩⟩
      let eqv : Fin H.card ≃ Fin (atomGraph (H.label u0)).card :=
        { toFun := fun _ ↦ ⟨0, by simp⟩
          invFun := fun _ ↦ u0
          left_inv := fun u ↦ (hEq0 u).symm
          right_inv := fun v ↦
            Fin.ext (by dsimp only; have hv : v.1 < 1 := v.2; omega) }
      refine SimpleGraph.LabeledGraph.Iso.ofEquiv eqv ?_ ?_
      · intro u v
        rw [hEq0 u, hEq0 v]; simp
      · intro u
        rw [hEq0 u]; rfl
    | succ k ih =>
      intro H hHk hclH
      let uLast : Fin H.card := ⟨k + 1, by omega⟩
      let H' := H.induce {u | u ≠ uLast}
      let eH' := SimpleGraph.FinVertexLabeledGraph.induceIso H {u | u ≠ uLast}
      have hH'card : H'.card = k + 1 := by
        have h1 : H'.card = Fintype.card {u : Fin H.card // u ≠ uLast} := by
          rw [← Fintype.card_fin H'.card]
          exact Fintype.card_eq.mpr ⟨eH'.toEquiv⟩
        rw [h1, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
      have hclH' : ∀ u v : Fin H'.card, u ≠ v → H'.graph.Adj u v := fun u v hne ↦ by
        rw [← eH'.map_adj_iff]
        exact hclH _ _ (fun he ↦ hne (eH'.injective (Subtype.ext he)))
      obtain ⟨a, l, ⟨ePrev⟩⟩ := ih H' hH'card hclH'
      have hSplit : GraphIso H (tensGraph H' (atomGraph (H.label uLast))) := by
        let eTen := SimpleGraph.FinVertexLabeledGraph.tensIso H' (atomGraph (H.label uLast))
        let mid : Fin H.card ≃ Fin H'.card ⊕ Fin (atomGraph (H.label uLast)).card :=
          { toFun := fun u ↦ if h : u = uLast then .inr ⟨0, by simp⟩
              else .inl (eH'.symm ⟨u, h⟩)
            invFun := fun s ↦ match s with | .inl w => (eH' w).1 | .inr _ => uLast
            left_inv := fun u ↦ by
              by_cases h : u = uLast
              · subst h; simp
              · simp only [h, ↓reduceDIte]
                exact congrArg Subtype.val (eH'.apply_symm_apply ⟨u, h⟩)
            right_inv := fun s ↦ by
              rcases s with w | z
              · have hw : (eH' w).1 ≠ uLast := (eH' w).2
                simp only [hw, ↓reduceDIte, Subtype.coe_eta]
                exact congrArg Sum.inl (eH'.symm_apply_apply w)
              · simp only [↓reduceDIte]; congr 1
                exact Fin.ext (by dsimp only; have hz : z.1 < 1 := z.2; omega) }
        have heTen : ∀ w, eTen (eTen.toEquiv.symm w) = w := eTen.toEquiv.apply_symm_apply
        refine SimpleGraph.LabeledGraph.Iso.ofEquiv (mid.trans eTen.toEquiv.symm) ?_ ?_
        · intro u v
          rw [← eTen.map_adj_iff]
          simp only [Equiv.trans_apply, heTen]
          by_cases hu : u = uLast <;> by_cases hv : v = uLast
          · subst hu; subst hv; simp [mid]
          · subst hu; simp only [mid, Equiv.coe_fn_mk, ↓reduceDIte, hv,
              SimpleGraph.LabeledGraph.tens_adj_inr_inl, true_iff]
            exact hclH _ _ (Ne.symm hv)
          · subst hv; simp only [mid, Equiv.coe_fn_mk, ↓reduceDIte, hu,
              SimpleGraph.LabeledGraph.tens_adj_inl_inr, true_iff]
            exact hclH _ _ hu
          · simp only [mid, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte,
              SimpleGraph.LabeledGraph.tens_adj_inl]
            rw [← eH'.map_adj_iff, eH'.apply_symm_apply, eH'.apply_symm_apply]; rfl
        · intro u
          rw [← eTen.map_label]
          simp only [Equiv.trans_apply, heTen]
          by_cases h : u = uLast
          · subst h
            simp only [mid, Equiv.coe_fn_mk, ↓reduceDIte,
              SimpleGraph.LabeledGraph.tens_label_inr]
            rfl
          · simp only [mid, Equiv.coe_fn_mk, h, ↓reduceDIte,
              SimpleGraph.LabeledGraph.tens_label_inl]
            rw [← eH'.map_label, eH'.apply_symm_apply]; rfl
      refine ⟨a, l ++ [H.label uLast], ?_⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ⟨hSplit.trans (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr ePrev
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl _))⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard)
  exact haux m G hm hclique

private theorem edgeless_aidr_deriv :
    ∀ (m : ℕ) (G : Graph), G.card = m → (∀ u v : Fin G.card, ¬ G.graph.Adj u v) →
      (∀ x : Atom,
        (Finset.univ.filter fun u : Fin G.card ↦ G.label u = atomDual x).card =
        (Finset.univ.filter fun u : Fin G.card ↦ G.label u = x).card) →
      ∃ d : Derivation GSplus unitGraph G,
        d.AllGraphs (fun H ↦ ∀ u v : Fin H.card, ¬ H.graph.Adj u v) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G hGm hno hbal
    by_cases h0 : G.card = 0
    · refine ⟨LinearLogic.OpenDeriv.iso (isoEmptyOfCardZero h0).symm, ?_⟩
      exact ⟨fun u ↦ Fin.elim0 u, hno⟩
    · have hpos : 0 < G.card := Nat.pos_of_ne_zero h0
      let u0 : Fin G.card := ⟨0, hpos⟩
      let a := G.label u0
      have hcnt_pos : 0 < (Finset.univ.filter fun u : Fin G.card ↦ G.label u =
        atomDual a).card := by
        rw [hbal a]
        exact Finset.card_pos.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hcnt_pos
      have hv0_lbl : G.label v0 = atomDual a := (Finset.mem_filter.mp hv0).2
      have huv : u0 ≠ v0 := fun heq ↦ by
        have := congrArg G.label heq
        rw [hv0_lbl] at this
        exact atomDual_ne_self a this.symm
      let G' := G.induce {u | u ≠ u0 ∧ u ≠ v0}
      let eG' := SimpleGraph.FinVertexLabeledGraph.induceIso G {u | u ≠ u0 ∧ u ≠ v0}
      have hG'card : G'.card + 2 = m := by
        have h1 : G'.card = Fintype.card {u : Fin G.card // u ≠ u0 ∧ u ≠ v0} := by
          rw [← Fintype.card_fin G'.card]
          exact Fintype.card_eq.mpr ⟨eG'.toEquiv⟩
        have h2 : (Finset.univ.filter fun u : Fin G.card ↦ u ≠ u0 ∧ u ≠ v0) =
            (Finset.univ.erase u0).erase v0 := by
          ext u; simp [and_comm]
        have h3 : Fintype.card {u : Fin G.card // u ≠ u0 ∧ u ≠ v0} =
            ((Finset.univ.erase u0).erase v0).card := by
          rw [← h2, Fintype.card_subtype]
        rw [h1, h3,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        have : 2 ≤ G.card := by
          have := Finset.one_lt_card.mpr ⟨u0, Finset.mem_univ _, v0, Finset.mem_univ _, huv⟩
          rw [Finset.card_fin] at this; omega
        omega
      have hnoG' : ∀ u v : Fin G'.card, ¬ G'.graph.Adj u v := fun u v hadj ↦
        hno _ _ (eG'.map_adj_iff.mp hadj)
      have hbalG' : ∀ x : Atom,
          (Finset.univ.filter fun u : Fin G'.card ↦ G'.label u = atomDual x).card =
          (Finset.univ.filter fun u : Fin G'.card ↦ G'.label u = x).card := by
        intro x
        have hcnt_rel : ∀ y : Atom,
            (Finset.univ.filter fun u : Fin G'.card ↦ G'.label u = y).card +
              (if a = y then 1 else 0) + (if atomDual a = y then 1 else 0) =
            (Finset.univ.filter fun u : Fin G.card ↦ G.label u = y).card := by
          intro y
          have hbij : (Finset.univ.filter fun u : Fin G'.card ↦ G'.label u = y).card =
              (((Finset.univ.erase u0).erase v0).filter fun u : Fin G.card ↦ G.label u =
                y).card := by
            refine Finset.card_bij (fun u _ ↦ (eG' u).1) ?_ ?_ ?_
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
                and_true] at hu ⊢
              exact ⟨⟨(eG' u).2.2, (eG' u).2.1⟩, by rw [← hu]; exact (eG'.map_label u).symm⟩
            · intro u₁ _ u₂ _ heq; exact eG'.injective (Subtype.ext heq)
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hu
              refine ⟨eG'.symm ⟨u, hu.1.2, hu.1.1⟩, ?_,
                congrArg Subtype.val (eG'.apply_symm_apply ⟨u, hu.1.2, hu.1.1⟩)⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              change G'.toLabeledGraph.label (eG'.symm ⟨u, hu.1.2, hu.1.1⟩) = y
              rw [← eG'.map_label, eG'.apply_symm_apply]; exact hu.2
          rw [hbij]
          have hpart : (Finset.univ.filter fun u : Fin G.card ↦ G.label u = y) =
              (((Finset.univ.erase u0).erase v0).filter fun u : Fin G.card ↦ G.label u = y) ∪
                (if a = y then {u0} else ∅) ∪ (if atomDual a = y then {v0} else ∅) := by
            ext u; by_cases hu1 : u = u0
            · subst hu1; split_ifs with h1 h2 <;> simp_all [a]
            · by_cases hu2 : u = v0
              · subst hu2; split_ifs with h1 h2 <;> simp_all [Ne.symm huv]
              · split_ifs with h1 h2 <;> simp_all
          rw [hpart, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
          · split_ifs <;> simp
          · split_ifs <;> simp
          · split_ifs <;> simp [Ne.symm huv]
        have h1 := hcnt_rel (atomDual x)
        have h2 := hcnt_rel x
        have hbalx := hbal x
        have heq1 : (a = atomDual x) ↔ (atomDual a = x) :=
          ⟨fun h ↦ by rw [h, atomDual_dual], fun h ↦ by rw [← h, atomDual_dual]⟩
        have heq2 : (atomDual a = atomDual x) ↔ (a = x) :=
          ⟨fun h ↦ by have := congrArg atomDual h; simpa using this, fun h ↦ congrArg atomDual h⟩
        simp only [heq1, heq2] at h1
        omega
      obtain ⟨dPrev, hdPrev⟩ := ih G'.card (by omega) G' rfl hnoG' hbalG'
      have hSplit : GraphIso (parGraph G' (parGraph (atomGraph (atomDual a)) (atomGraph a))) G := by
        let eP1 := SimpleGraph.FinVertexLabeledGraph.parIso G'
          (parGraph (atomGraph (atomDual a)) (atomGraph a))
        let eP2 := SimpleGraph.FinVertexLabeledGraph.parIso (atomGraph (atomDual a)) (atomGraph a)
        let mid : Fin G'.card ⊕ (Fin (atomGraph (atomDual a)).card ⊕ Fin (atomGraph a).card) ≃
            Fin G.card :=
          { toFun := fun s ↦ match s with
              | .inl w => (eG' w).1
              | .inr (.inl _) => v0
              | .inr (.inr _) => u0
            invFun := fun u ↦
              if h1 : u = u0 then .inr (.inr ⟨0, by simp⟩)
              else if h2 : u = v0 then .inr (.inl ⟨0, by simp⟩)
              else .inl (eG'.symm ⟨u, h1, h2⟩)
            left_inv := fun s ↦ by
              rcases s with w | (z | z)
              · have h1 : (eG' w).1 ≠ u0 := (eG' w).2.1
                have h2 : (eG' w).1 ≠ v0 := (eG' w).2.2
                simp only [h1, h2, ↓reduceDIte, Subtype.coe_eta]
                exact congrArg Sum.inl (eG'.symm_apply_apply w)
              · simp only [Ne.symm huv, ↓reduceDIte]
                exact congrArg (fun t ↦ Sum.inr (Sum.inl t))
                  (Fin.ext (by dsimp only; have hz : z.1 < 1 := z.2; omega))
              · simp only [↓reduceDIte]
                exact congrArg (fun t ↦ Sum.inr (Sum.inr t))
                  (Fin.ext (by dsimp only; have hz : z.1 < 1 := z.2; omega))
            right_inv := fun u ↦ by
              by_cases h1 : u = u0
              · subst h1; simp
              · by_cases h2 : u = v0
                · subst h2; simp [h1]
                · simp only [h1, h2, ↓reduceDIte]
                  exact congrArg Subtype.val (eG'.apply_symm_apply ⟨u, h1, h2⟩) }
        let eqv := (eP1.toEquiv.trans (Equiv.sumCongr (Equiv.refl _) eP2.toEquiv)).trans mid
        refine SimpleGraph.LabeledGraph.Iso.ofEquiv eqv ?_ ?_
        · intro u v
          simp only [hno _ _, false_iff]
          rw [← eP1.map_adj_iff]
          cases eP1 u <;> cases eP1 v
          · rw [SimpleGraph.LabeledGraph.par_adj_inl]; exact hnoG' _ _
          · exact SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _
          · exact SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _
          · rw [SimpleGraph.LabeledGraph.par_adj_inr, ← eP2.map_adj_iff]
            cases eP2 _ <;> cases eP2 _
            · rw [SimpleGraph.LabeledGraph.par_adj_inl]
              exact fun h ↦ (SimpleGraph.bot_adj _ _).mp h
            · exact SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _
            · exact SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _
            · rw [SimpleGraph.LabeledGraph.par_adj_inr]
              exact fun h ↦ (SimpleGraph.bot_adj _ _).mp h
        · intro u
          rw [← eP1.map_label]
          change G.label (mid (Sum.map id eP2 (eP1 u))) = _
          cases eP1 u with
          | inl w =>
            rw [Sum.map_inl, SimpleGraph.LabeledGraph.par_label_inl, ← eG'.map_label]; rfl
          | inr y =>
            rw [Sum.map_inr, SimpleGraph.LabeledGraph.par_label_inr, ← eP2.map_label]
            cases eP2 y with
            | inl _ => exact hv0_lbl
            | inr _ => rfl
      let sAidr : GSplusStep G' G :=
        .aidrStep G' ∅ a (SimpleGraph.FinVertexLabeledGraph.Iso.refl G')
          (hSplit.symm.trans (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet G' _).symm)
      obtain ⟨dStep, hdStep⟩ := sAidr.toOpenDeriv_allGraphs
        (P := fun H ↦ ∀ u v : Fin H.card, ¬ H.graph.Adj u v)
        (fun ⟨e⟩ hP u v hadj ↦ hP (e.symm u) (e.symm v) (by
          rwa [e.symm.map_adj_iff]))
        (fun _ u v hadj ↦ by
          have : u = v := Fin.ext (by
            have hu := u.2; have hv := v.2
            change u.1 < 1 at hu; change v.1 < 1 at hv; omega)
          exact SimpleGraph.ne_of_adj _ hadj this)
        (fun C R X hCX ↦ by
          let ePl := SimpleGraph.FinVertexLabeledGraph.plugIso C R X
          intro u v hadj
          exact hCX (ePl.symm (.inr u)) (ePl.symm (.inr v)) (by
            rw [← ePl.map_adj_iff, ePl.apply_symm_apply, ePl.apply_symm_apply,
              SimpleGraph.LabeledGraph.plug_adj_inr_inr]; exact hadj))
        hnoG' hno
      exact ⟨dPrev.comp dStep, (LinearLogic.OpenDeriv.allGraphs_comp _ _ _).mpr ⟨hdPrev, hdStep⟩⟩

private theorem fin_two_graph_iso_top_or_bot (P : SimpleGraph (Fin 2)) :
    Nonempty (P ≃g (⊤ : SimpleGraph (Fin 2))) ∨ Nonempty (P ≃g (⊥ : SimpleGraph (Fin 2))) := by
  by_cases h : P.Adj 0 1
  · left
    refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    fin_cases a <;> fin_cases b <;> simp [h, h.symm]
  · right
    have h' : ¬ P.Adj 1 0 := fun h1 ↦ h h1.symm
    refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    fin_cases a <;> fin_cases b <;> simp [h, h']

/-- Theorem `thm:anaCon` (L3708, full analyticity for ALL connectors `n ≥ 2`): every `GS+`-provable
graph `G` admits a `GS+`-derivation in which every connector of every intermediate graph is a
subconnector of `G`. -/
theorem thm_anaCon {G : Graph} (h : Proves GSplus G) :
    ∃ d : Derivation GSplus unitGraph G,
      d.AllGraphs (fun H ↦ ∀ (n : ℕ) (P : SimpleGraph (Fin n)),
        IsConnector P H → IsSubconnector P G) := by
  classical
  by_cases h0 : G.card = 0
  · refine ⟨LinearLogic.OpenDeriv.iso (isoEmptyOfCardZero h0).symm, ?_⟩
    have hvac : ∀ X : Graph, X.card = 0 →
        ∀ (n : ℕ) (P : SimpleGraph (Fin n)), IsConnector P X → IsSubconnector P G := by
      intro X hX0 n P hPX
      exfalso
      obtain ⟨f⟩ := hPX.nonempty_embedding
      have h2 := hPX.isPrime.1
      exact Fin.elim0 (hX0 ▸ f ⟨0, by omega⟩)
    exact ⟨hvac unitGraph rfl, hvac G h0⟩
  · have hpos : 0 < G.card := Nat.pos_of_ne_zero h0
    by_cases hEdge : ∃ u v : Fin G.card, G.graph.Adj u v
    · -- `G` has an edge: `⊤₂` is a subconnector, AND `G` cannot be a clique so `⊥₂` is too!
      have hTop : IsSubconnector (⊤ : SimpleGraph (Fin 2)) G :=
        (isSubconnector_top_two_iff G).mpr hEdge
      have hNotClique : ¬ ∀ u v : Fin G.card, u ≠ v → G.graph.Adj u v := by
        intro hcl
        have hCog : IsCograph G := by
          rw [← isP4Free_iff_isCograph, isP4Free_iff]
          intro f
          have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
          have hadj : G.graph.Adj (f 0) (f 2) := hcl _ _ h02
          have hnot : ¬ (SimpleGraph.pathGraph 4).Adj 0 2 := by decide
          exact hnot (f.map_rel_iff.mp hadj)
        have hMLLG : Proves {aidr, swir} G := (thm_conservativity hCog).mp h
        obtain ⟨a, l, hGl⟩ := clique_iso_foldl G hpos hcl
        obtain ⟨φ, hφNo, hφG⟩ := list_tensFormula a l
        have hProvesφ : Proves {aidr, swir} φ.toGraph := by
          obtain ⟨d⟩ := hMLLG
          obtain ⟨e⟩ := def_equiv_trans hGl (def_equiv_symm hφG)
          exact ⟨d.comp (LinearLogic.OpenDeriv.iso e)⟩
        have hMLL := (mllProves_iff_aidr_swir φ).mpr hProvesφ
        rcases hMLL.exists_par_or_two with h2 | ⟨ψ, hψ, hψp⟩
        · simp at h2
        · rw [Multiset.mem_singleton] at hψ; subst hψ; exact hφNo hψp
      have hNonEdge : ∃ u v : Fin G.card, u ≠ v ∧ ¬ G.graph.Adj u v := by
        push Not at hNotClique; exact hNotClique
      have hBot : IsSubconnector (⊥ : SimpleGraph (Fin 2)) G :=
        (isSubconnector_bot_two_iff G).mpr hNonEdge
      obtain ⟨d, hd⟩ := thm_anaCon_prime h
      refine ⟨d, hd.mono fun H hH n P hPH ↦ ?_⟩
      rcases hPH.isPrime.2.2 with rfl | h4
      · rcases fin_two_graph_iso_top_or_bot P with hE | hE
        · obtain ⟨e⟩ := hE
          obtain ⟨h2, _, m, Q, hQG, ⟨f⟩⟩ := hTop
          exact ⟨h2, hPH.isPrime.2.1, m, Q, hQG, ⟨e.toEmbedding.trans f⟩⟩
        · obtain ⟨e⟩ := hE
          obtain ⟨h2, _, m, Q, hQG, ⟨f⟩⟩ := hBot
          exact ⟨h2, hPH.isPrime.2.1, m, Q, hQG, ⟨e.toEmbedding.trans f⟩⟩
      · exact hH n P h4 hPH
    · -- `G` is edgeless: build an edgeless `{aidr}`-only derivation!
      push Not at hEdge
      have hCog : IsCograph G := by
        rw [← isP4Free_iff_isCograph, isP4Free_iff]
        intro f
        have hadj : (SimpleGraph.pathGraph 4).Adj 0 1 := by decide
        exact hEdge (f 0) (f 1) (f.map_rel_iff.mpr hadj)
      have hMLLG : Proves {aidr, swir} G := (thm_conservativity hCog).mp h
      obtain ⟨a, l, hGl, hcnt⟩ := edgeless_iso_foldl G hpos hEdge
      obtain ⟨φ, hφG, hφOcc⟩ := list_parFormula a l
      have hProvesφ : Proves {aidr, swir} φ.toGraph := by
        obtain ⟨d⟩ := hMLLG
        obtain ⟨e⟩ := def_equiv_trans hGl (def_equiv_symm hφG)
        exact ⟨d.comp (LinearLogic.OpenDeriv.iso e)⟩
      have hMLL := (mllProves_iff_aidr_swir φ).mpr hProvesφ
      have hbal : ∀ x : Atom,
          (Finset.univ.filter fun u : Fin G.card ↦ G.label u = atomDual x).card =
          (Finset.univ.filter fun u : Fin G.card ↦ G.label u = x).card := fun x ↦ by
        have hdual := hMLL.atomOcc_dual_eq x
        simp only [MLLSequent.atomOcc_singleton, hφOcc, hcnt] at hdual
        exact hdual.symm
      have hBot : IsSubconnector (⊥ : SimpleGraph (Fin 2)) G := by
        rw [isSubconnector_bot_two_iff]
        let u0 : Fin G.card := ⟨0, hpos⟩
        have hcnt_pos : 0 < (Finset.univ.filter fun u : Fin G.card ↦
            G.label u = atomDual (G.label u0)).card := by
          rw [hbal (G.label u0)]
          exact Finset.card_pos.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hcnt_pos
        have huv : u0 ≠ v0 := fun heq ↦
          atomDual_ne_self (G.label u0) ((Finset.mem_filter.mp hv0).2.symm.trans
            (congrArg G.label heq.symm))
        exact ⟨u0, v0, huv, hEdge u0 v0⟩
      obtain ⟨d, hd⟩ := edgeless_aidr_deriv G.card G rfl hEdge hbal
      refine ⟨d, hd.mono fun H hH n P hPH ↦ ?_⟩
      obtain ⟨f⟩ := hPH.nonempty_embedding
      have hPbot : ∀ u v : Fin n, ¬ P.Adj u v := fun u v huv ↦
        hH (f u) (f v) (f.map_rel_iff.mpr huv)
      rcases hPH.isPrime.2.2 with rfl | h4
      · rcases fin_two_graph_iso_top_or_bot P with hE | hE
        · obtain ⟨e⟩ := hE
          exfalso
          exact hPbot (e.symm 0) (e.symm 1) (e.symm.map_rel_iff.mpr (by decide))
        · obtain ⟨e⟩ := hE
          obtain ⟨h2, _, m, Q, hQG, ⟨g⟩⟩ := hBot
          exact ⟨h2, hPH.isPrime.2.1, m, Q, hQG, ⟨e.toEmbedding.trans g⟩⟩
      · exfalso
        have hPeq : P = ⊥ := by ext u v; simp [hPbot u v]
        subst hPeq
        have hmod : (⊥ : SimpleGraph (Fin n)).IsModule ({⟨0, by omega⟩, ⟨1,
          by omega⟩} : Set (Fin n)) :=
          fun _ _ _ _ _ _ ↦ by simp
        rcases hPH.isPrime.2.1 hmod with hUniv | hSub
        · have hmem : (⟨2, by omega⟩ : Fin n) ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n)) :=
            hUniv ▸ Set.mem_univ _
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff] at hmem; omega
        · have heq := hSub (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          have := congrArg Fin.val heq; simp at this

end

end Papers.arxiv_2012_01102
