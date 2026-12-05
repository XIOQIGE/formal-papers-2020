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

public import Papers.arxiv_2012_01102.Part1_AnalyticityMultiset

/-!
# Section 8 Step Infrastructure: Module Dichotomies and Prime Extension

Auxiliary infrastructure for Section 8 (Analyticity and Conservativity) of Acclavio, Horne, and
Straßburger (2022), *An Analytic Propositional Proof System on Graphs*:
- Exact decomposition of `badMultiset` under modular composition, nonempty context plugging, and
  single-vertex deletion;
- Set-level module algebra (`delEdgesBetween`, `addEdgesBetween`), strong-module trichotomy for
  prime modules, module-overlap dichotomy, and the global single-vertex prime extension lemma;
- Explicit sequential `GS+` chains (`GSplusStep`, `GSplusChain`), zero-introduction `lem:g` chains,
  and `OpenDeriv.AllGraphs` conversion.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section


/-! ### 2. Set-Level Edge Modification, Strong-Module Trichotomy, and Prime Extension -/

/-- Graph obtained from `H` by deleting all edges between vertex sets `A` and `B`. -/
@[expose] public noncomputable def delEdgesBetween (H : Graph) (A B : Set (Fin H.card)) : Graph :=
  { card := H.card
    toLabeledGraph :=
      { graph :=
          { Adj := fun u v ↦ H.graph.Adj u v ∧ ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
            symm := ⟨fun _ _ ⟨hadj, hnot⟩ ↦
              ⟨hadj.symm, fun h ↦ hnot (h.elim (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩)
                (fun ⟨hb, ha⟩ ↦ Or.inl ⟨ha, hb⟩))⟩⟩
            loopless := ⟨fun u ⟨hadj, _⟩ ↦ H.graph.loopless.irrefl u hadj⟩ }
        label := H.label } }

public theorem delEdgesBetween_card (H : Graph) (A B : Set (Fin H.card)) :
    (delEdgesBetween H A B).card = H.card := rfl

public theorem delEdgesBetween_label (H : Graph) (A B : Set (Fin H.card)) (u : Fin H.card) :
    (delEdgesBetween H A B).label u = H.label u := rfl

public theorem delEdgesBetween_adj (H : Graph) (A B : Set (Fin H.card)) (u v : Fin H.card) :
    (delEdgesBetween H A B).graph.Adj u v ↔
      H.graph.Adj u v ∧ ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := Iff.rfl

/-- Graph obtained from `H` by adding all edges between disjoint vertex sets `A` and `B`. -/
@[expose] public noncomputable def addEdgesBetween (H : Graph) (A B : Set (Fin H.card)) : Graph :=
  { card := H.card
    toLabeledGraph :=
      { graph :=
          { Adj := fun u v ↦
              u ≠ v ∧ (H.graph.Adj u v ∨ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
            symm := ⟨fun _ _ ⟨hne, h⟩ ↦
              ⟨hne.symm, h.elim (fun ha ↦ Or.inl ha.symm)
                (fun h' ↦ Or.inr (h'.elim (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩)
                  (fun ⟨hb, ha⟩ ↦ Or.inl ⟨ha, hb⟩)))⟩⟩
            loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
        label := H.label } }

public theorem addEdgesBetween_card (H : Graph) (A B : Set (Fin H.card)) :
    (addEdgesBetween H A B).card = H.card := rfl

public theorem addEdgesBetween_label (H : Graph) (A B : Set (Fin H.card)) (u : Fin H.card) :
    (addEdgesBetween H A B).label u = H.label u := rfl

public theorem addEdgesBetween_adj (H : Graph) (A B : Set (Fin H.card)) (u v : Fin H.card) :
    (addEdgesBetween H A B).graph.Adj u v ↔
      u ≠ v ∧ (H.graph.Adj u v ∨ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := Iff.rfl

private theorem prime_exists_adj_and_not_adj {n : ℕ} {P : SimpleGraph (Fin n)}
    (hn : 4 ≤ n) (hP : P.IsPrimeGraph) (i : Fin n) :
    (∃ k : Fin n, k ≠ i ∧ P.Adj i k) ∧ (∃ l : Fin n, l ≠ i ∧ ¬ P.Adj i l) := by
  have h3 : 3 ≤ Nat.card (Fin n) := by simp; omega
  have hex : ∃ j : Fin n, j ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  rcases hex with ⟨j, hji⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨p⟩ := hP.connected_of_three_le h3 i j
    cases p with
    | nil => exact (hji rfl).elim
    | @cons _ w _ hadj _ => exact ⟨w, hadj.ne.symm, hadj⟩
  · obtain ⟨p⟩ := hP.connected_compl_of_three_le h3 i j
    cases p with
    | nil => exact (hji rfl).elim
    | @cons _ w _ hadj _ => exact ⟨w, hadj.ne.symm, hadj.2⟩

/-- Strong-module trichotomy for prime modules: any module `U` of `H` is either disjoint from
`pm.support`, contains `pm.support`, or is contained in a single fiber `pm.fiber j`. -/
public theorem primeModule_trichotomy {H : Graph} {n : ℕ} {P : SimpleGraph (Fin n)}
    (pm : PrimeModule H n P) {U : Set (Fin H.card)} (hU : IsModule H U) :
    Disjoint U pm.support ∨ pm.support ⊆ U ∨ ∃ j : Fin n, U ⊆ pm.fiber j := by
  by_cases hdisj : Disjoint U pm.support
  · exact Or.inl hdisj
  · by_cases hsub : pm.support ⊆ U
    · exact Or.inr (Or.inl hsub)
    · right; right
      have hIU : (U ∩ pm.support).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp hdisj
      have hSU : (pm.support \ U).Nonempty := Set.not_subset.mp hsub
      let K : Set (Fin n) := {i : Fin n | (U ∩ pm.fiber i).Nonempty}
      have hKne : K.Nonempty := by
        rcases hIU with ⟨x, hxU, hxS⟩
        rw [PrimeModule.support_def, Set.mem_iUnion] at hxS
        rcases hxS with ⟨i, hxi⟩
        exact ⟨i, x, hxU, hxi⟩
      have hKmod : P.IsModule K := by
        intro k hk i j hi hj
        have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
        have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
        rcases pm.nonempty k with ⟨zk, hzk⟩
        have hzkU : zk ∉ U := fun h ↦ hk ⟨zk, h, hzk⟩
        rcases hi with ⟨xi, hxiU, hxiF⟩
        rcases hj with ⟨xj, hxjU, hxjF⟩
        rw [← pm.cross_adj k i hki zk hzk xi hxiF,
          ← pm.cross_adj k j hkj zk hzk xj hxjF]
        exact hU hzkU hxiU hxjU
      have hK_not_univ : K ≠ Set.univ := by
        intro hKuniv
        obtain ⟨w, hwS, hwU⟩ := hSU
        rw [PrimeModule.support_def, Set.mem_iUnion] at hwS
        rcases hwS with ⟨j, hwj⟩
        obtain ⟨⟨k, hkj, hadjk⟩, ⟨l, hlj, hnadjl⟩⟩ := prime_exists_adj_and_not_adj pm.hn pm.hP j
        rcases (hKuniv ▸ Set.mem_univ k : k ∈ K) with ⟨xk, hxkU, hxkF⟩
        rcases (hKuniv ▸ Set.mem_univ l : l ∈ K) with ⟨xl, hxlU, hxlF⟩
        have hadj1 : H.graph.Adj w xk := (pm.cross_adj j k hkj.symm w hwj xk hxkF).mpr hadjk
        have hnadj2 : ¬ H.graph.Adj w xl := fun h ↦
          hnadjl ((pm.cross_adj j l hlj.symm w hwj xl hxlF).mp h)
        exact hnadj2 ((hU hwU hxkU hxlU).mp hadj1)
      have hKsub : K.Subsingleton := (pm.hP hKmod).resolve_left hK_not_univ
      rcases hKne with ⟨j₀, hj₀⟩
      have hKeq : K = {j₀} := Set.Subsingleton.eq_singleton_of_mem hKsub hj₀
      have hUsubS : U ⊆ pm.support := by
        by_contra hnot
        obtain ⟨u₀, hu₀U, hu₀S⟩ := Set.not_subset.mp hnot
        rcases hj₀ with ⟨x₀, hx₀U, hx₀F⟩
        obtain ⟨⟨k, hkj, hadjk⟩, ⟨l, hlj, hnadjl⟩⟩ := prime_exists_adj_and_not_adj pm.hn pm.hP j₀
        rcases pm.nonempty k with ⟨yk, hyk⟩
        rcases pm.nonempty l with ⟨yl, hyl⟩
        have hykU : yk ∉ U := fun h ↦ hkj (Set.mem_singleton_iff.mp (hKeq ▸ (⟨yk, h, hyk⟩ : k ∈ K)))
        have hylU : yl ∉ U := fun h ↦ hlj (Set.mem_singleton_iff.mp (hKeq ▸ (⟨yl, h, hyl⟩ : l ∈ K)))
        have hadj1 : H.graph.Adj yk x₀ := (pm.cross_adj k j₀ hkj yk hyk x₀ hx₀F).mpr hadjk.symm
        have hnadj2 : ¬ H.graph.Adj yl x₀ := fun h ↦
          hnadjl ((pm.cross_adj l j₀ hlj yl hyl x₀ hx₀F).mp h).symm
        have hu1 : H.graph.Adj u₀ yk := ((hU hykU hu₀U hx₀U).mpr hadj1).symm
        have hu2 : ¬ H.graph.Adj u₀ yl := fun h ↦ hnadj2 ((hU hylU hu₀U hx₀U).mp h.symm)
        exact hu2 ((pm.isModule hu₀S (pm.fiber_subset_support k hyk)
          (pm.fiber_subset_support l hyl)).mp hu1)
      refine ⟨j₀, fun u huU ↦ ?_⟩
      have huS := hUsubS huU
      rw [PrimeModule.support_def, Set.mem_iUnion] at huS
      rcases huS with ⟨j, huj⟩
      have heq : j = j₀ := Set.mem_singleton_iff.mp (hKeq ▸ (⟨u, huU, huj⟩ : j ∈ K))
      exact heq ▸ huj

/-- Overlap dichotomy for two modules `U` and `W` of `H`. -/
public theorem module_overlap_dichotomy {H : Graph} {U W : Set (Fin H.card)}
    (hU : IsModule H U) (hW : IsModule H W)
    (_hUW : (U ∩ W).Nonempty) (hUdiff : (U \ W).Nonempty) (hWdiff : (W \ U).Nonempty) :
    ((∀ u ∈ U \ W, ∀ z ∈ U ∩ W, ¬ H.graph.Adj u z) ∧
      (∀ w ∈ W \ U, ∀ z ∈ U ∩ W, ¬ H.graph.Adj w z) ∧
      (∀ u ∈ U \ W, ∀ w ∈ W \ U, ¬ H.graph.Adj u w)) ∨
    ((∀ u ∈ U \ W, ∀ z ∈ U ∩ W, H.graph.Adj u z) ∧
      (∀ w ∈ W \ U, ∀ z ∈ U ∩ W, H.graph.Adj w z) ∧
      (∀ u ∈ U \ W, ∀ w ∈ W \ U, H.graph.Adj u w)) := by
  rcases hUdiff with ⟨u₀, hu₀U, hu₀W⟩
  rcases hWdiff with ⟨w₀, hw₀W, hw₀U⟩
  by_cases hadj : H.graph.Adj u₀ w₀
  · right
    have huw : ∀ u ∈ U \ W, ∀ w ∈ W \ U, H.graph.Adj u w := by
      intro u ⟨huU, huW⟩ w ⟨hwW, hwU⟩
      exact (hW huW hw₀W hwW).mp ((hU hw₀U hu₀U huU).mp hadj.symm).symm
    exact ⟨fun u hu z ⟨_, hzW⟩ ↦ (hW hu.2 hw₀W hzW).mp (huw u hu w₀ ⟨hw₀W, hw₀U⟩),
      fun w hw z ⟨hzU, _⟩ ↦ (hU hw.2 hu₀U hzU).mp (huw u₀ ⟨hu₀U, hu₀W⟩ w hw).symm, huw⟩
  · left
    have huw : ∀ u ∈ U \ W, ∀ w ∈ W \ U, ¬ H.graph.Adj u w := by
      intro u ⟨huU, huW⟩ w ⟨hwW, hwU⟩ h
      exact hadj ((hU hw₀U huU hu₀U).mp ((hW huW hwW hw₀W).mp h).symm).symm
    exact ⟨fun u hu z ⟨_, hzW⟩ h ↦ huw u hu w₀ ⟨hw₀W, hw₀U⟩ ((hW hu.2 hzW hw₀W).mp h),
      fun w hw z ⟨hzU, _⟩ h ↦ huw u₀ ⟨hu₀U, hu₀W⟩ w hw ((hU hw.2 hzU hu₀U).mp h).symm, huw⟩

private def primeExtTwoGraph {m : ℕ} (P : SimpleGraph (Fin m)) (j₀ : Fin m) (bSelf : Prop) :
    SimpleGraph (Fin m ⊕ Fin 2) where
  Adj x y :=
    match x, y with
    | .inl i, .inl j => P.Adj i j
    | .inl i, .inr b => if b = 0 then True else if i = j₀ then bSelf else P.Adj i j₀
    | .inr b, .inl i => if b = 0 then True else if i = j₀ then bSelf else P.Adj i j₀
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with i | b <;> rcases y with j | c
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | b
    · exact P.loopless.irrefl i h
    · exact h⟩

private theorem primeExtTwoGraph_isPrime {m : ℕ} (P : SimpleGraph (Fin m)) (hm : 4 ≤ m)
    (hP : P.IsPrimeGraph) (j₀ : Fin m) (bSelf : Prop) :
    (primeExtTwoGraph P j₀ bSelf).IsPrimeGraph := by
  let Q := primeExtTwoGraph P j₀ bSelf
  intro K hK
  rw [SimpleGraph.isTrivialModule_iff]
  let KP : Set (Fin m) := {i : Fin m | Sum.inl i ∈ K}
  have hKPmod : P.IsModule KP := fun k hk i j hi hj ↦ hK hk hi hj
  obtain ⟨⟨k₀, hk₀j, hadjk₀⟩, ⟨l₀, hl₀j, hnadjl₀⟩⟩ := prime_exists_adj_and_not_adj hm hP j₀
  have hQ_r1_l : ∀ i : Fin m, i ≠ j₀ → (Q.Adj (.inr 1) (.inl i) ↔ P.Adj i j₀) := fun i hi ↦ by
    change (if (1 : Fin 2) = 0 then True else if i = j₀ then bSelf else P.Adj i j₀) ↔ P.Adj i j₀
    simp [hi]
  have hQ_l_r1 : ∀ i : Fin m, i ≠ j₀ → (Q.Adj (.inl i) (.inr 1) ↔ P.Adj i j₀) := fun i hi ↦ by
    change (if (1 : Fin 2) = 0 then True else if i = j₀ then bSelf else P.Adj i j₀) ↔ P.Adj i j₀
    simp [hi]
  have hQ_r0_l : ∀ i : Fin m, Q.Adj (.inr 0) (.inl i) := fun _ ↦ by
    simp [Q, primeExtTwoGraph]
  have hQ_l_r0 : ∀ i : Fin m, Q.Adj (.inl i) (.inr 0) := fun _ ↦ by
    simp [Q, primeExtTwoGraph]
  rcases hP hKPmod with hKPuniv | hKPsub
  · by_cases hv : (Sum.inr (0 : Fin 2) : Fin m ⊕ Fin 2) ∈ K
    · by_cases hw : (Sum.inr (1 : Fin 2) : Fin m ⊕ Fin 2) ∈ K
      · left
        ext x
        simp only [Set.mem_univ, iff_true]
        rcases x with i | ⟨r, hr⟩
        · exact show i ∈ KP from hKPuniv ▸ Set.mem_univ i
        · rcases r with _ | _ | r
          · exact hv
          · exact hw
          · omega
      · exfalso
        have h1 := hK hw (show k₀ ∈ KP from hKPuniv ▸ Set.mem_univ k₀) hv
        have hadj1 : Q.Adj (.inr 1) (.inl k₀) := (hQ_r1_l k₀ hk₀j).mpr hadjk₀.symm
        exact (show ¬ Q.Adj (.inr 1) (.inr 0) from id) (h1.mp hadj1)
    · exfalso
      by_cases hw : (Sum.inr (1 : Fin 2) : Fin m ⊕ Fin 2) ∈ K
      · have h1 := hK hv (show k₀ ∈ KP from hKPuniv ▸ Set.mem_univ k₀) hw
        exact (show ¬ Q.Adj (.inr 0) (.inr 1) from id) (h1.mp (hQ_r0_l k₀))
      · have h1 := hK hw (show k₀ ∈ KP from hKPuniv ▸ Set.mem_univ k₀)
          (show l₀ ∈ KP from hKPuniv ▸ Set.mem_univ l₀)
        have hadj1 : Q.Adj (.inr 1) (.inl k₀) := (hQ_r1_l k₀ hk₀j).mpr hadjk₀.symm
        have hnadj2 : ¬ Q.Adj (.inr 1) (.inl l₀) := fun h ↦
          hnadjl₀ ((hQ_r1_l l₀ hl₀j).mp h).symm
        exact hnadj2 (h1.mp hadj1)
  · right
    by_cases hKPempty : KP = ∅
    · intro x hx y hy
      have hmem : ∀ z ∈ K, z = .inr 0 ∨ z = .inr 1 := fun z hz ↦ by
        rcases z with i | ⟨r, hr⟩
        · have : i ∈ KP := hz; rw [hKPempty] at this; exact this.elim
        · rcases r with _ | _ | r
          · exact Or.inl rfl
          · exact Or.inr rfl
          · omega
      have hnotboth : ¬ ((Sum.inr (0 : Fin 2) : Fin m ⊕ Fin 2) ∈ K ∧
          (Sum.inr (1 : Fin 2) : Fin m ⊕ Fin 2) ∈ K) := by
        rintro ⟨hv, hw⟩
        have hlnot : (Sum.inl l₀ : Fin m ⊕ Fin 2) ∉ K := fun h ↦ by
          have : l₀ ∈ KP := h; rw [hKPempty] at this; exact this
        have h1 := hK hlnot hv hw
        have hnadj2 : ¬ Q.Adj (.inl l₀) (.inr 1) := fun h ↦
          hnadjl₀ ((hQ_l_r1 l₀ hl₀j).mp h).symm
        exact hnadj2 (h1.mp (hQ_l_r0 l₀))
      rcases hmem x hx with rfl | rfl <;> rcases hmem y hy with rfl | rfl
      · rfl
      · exact (hnotboth ⟨hx, hy⟩).elim
      · exact (hnotboth ⟨hy, hx⟩).elim
      · rfl
    · obtain ⟨i₀, hi₀⟩ := Set.nonempty_iff_ne_empty.mpr hKPempty
      have hKPeq : KP = {i₀} := Set.Subsingleton.eq_singleton_of_mem hKPsub hi₀
      have hi₀K : (Sum.inl i₀ : Fin m ⊕ Fin 2) ∈ K := hi₀
      have hv_not : (Sum.inr (0 : Fin 2) : Fin m ⊕ Fin 2) ∉ K := by
        intro hv
        obtain ⟨_, ⟨l₁, hl₁i, hnadjl₁⟩⟩ := prime_exists_adj_and_not_adj hm hP i₀
        have hl₁not : (Sum.inl l₁ : Fin m ⊕ Fin 2) ∉ K := fun h ↦
          hl₁i (Set.mem_singleton_iff.mp (hKPeq ▸ h))
        have h1 := hK hl₁not hv hi₀K
        exact (fun h : P.Adj l₁ i₀ ↦ hnadjl₁ h.symm) (h1.mp (hQ_l_r0 l₁))
      have hw_not : (Sum.inr (1 : Fin 2) : Fin m ⊕ Fin 2) ∉ K := by
        intro hw
        have h1 := hK hv_not hi₀K hw
        exact (show ¬ Q.Adj (.inr 0) (.inr 1) from id) (h1.mp (hQ_r0_l i₀))
      intro x hx y hy
      have heq : ∀ z ∈ K, z = .inl i₀ := fun z hz ↦ by
        rcases z with i | ⟨r, hr⟩
        · exact congrArg Sum.inl (Set.mem_singleton_iff.mp (hKPeq ▸ hz))
        · rcases r with _ | _ | r
          · exact (hv_not hz).elim
          · exact (hw_not hz).elim
          · omega
      rw [heq x hx, heq y hy]

private theorem global_prime_extension_local {G D' : Graph} {M : ℕ} {P : SimpleGraph (Fin M)}
    (pm : PrimeModule D' M P) (hns : ¬ IsSubconnector P G) (S' : Set (Fin D'.card))
    (hmax : ∀ x ∈ badMultiset G (contextPlug D' S' (atomGraph litA)), x ≤ M) :
    Disjoint S' pm.support ∨
    pm.support ⊆ S' ∨
    ∃ j₀ : Fin M, ∀ k : Fin M, k ≠ j₀ → ∀ x ∈ pm.fiber k, x ∈ S' ↔ P.Adj k j₀ := by
  let X := contextPlug D' S' (atomGraph litA)
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso D' S' (atomGraph litA)
  let inlX : Fin D'.card → Fin X.card := fun d ↦ ePlug.symm (.inl d)
  let vStar : Fin X.card := ePlug.symm (.inr (0 : Fin 1))
  have hinl_adj : ∀ a b : Fin D'.card, X.graph.Adj (inlX a) (inlX b) ↔ D'.graph.Adj a b :=
    fun a b ↦ (ePlug.symm.map_adj_iff (u := .inl a) (v := .inl b)).trans
      SimpleGraph.LabeledGraph.plug_adj_inl_inl
  have hstar_adj : ∀ d : Fin D'.card, X.graph.Adj (inlX d) vStar ↔ d ∈ S' := fun d ↦
    (ePlug.symm.map_adj_iff (u := .inl d) (v := .inr (0 : Fin 1))).trans
      SimpleGraph.LabeledGraph.plug_adj_inl_inr
  have hno_gt : ∀ {r : ℕ} (Q : SimpleGraph (Fin r)), M < r → Q.IsPrimeGraph →
      Nonempty (P ↪g Q) → Nonempty (Q ↪g X.graph) → False := by
    intro r Q hr hQ ⟨fPQ⟩ hQX
    have hM4 := pm.hn
    have hQns : ¬ IsSubconnector Q G := fun hQG ↦ hns (by
      rw [isSubconnector_iff_embedding (by omega) pm.hP]
      exact ⟨((isSubconnector_iff_embedding (by omega) hQ G).mp hQG).some.comp fPQ⟩)
    obtain ⟨x, hx, hrx⟩ := exists_mem_badMultiset_ge_of_embedding G X (by omega) hQ hQns hQX
    have := hmax x hx
    omega
  let U : Set (Fin X.card) := inlX '' pm.support ∪ {vStar}
  let Xloc := X.induce U
  let eU := SimpleGraph.FinVertexLabeledGraph.induceIso X U
  let uStar : Fin Xloc.card := eU.symm ⟨vStar, Or.inr rfl⟩
  let toLoc : ∀ x ∈ pm.support, Fin Xloc.card := fun x hx ↦ eU.symm ⟨inlX x, Or.inl ⟨x, hx, rfl⟩⟩
  have hloc_adj_inl : ∀ {x y : Fin D'.card} (hx : x ∈ pm.support) (hy : y ∈ pm.support),
      Xloc.graph.Adj (toLoc x hx) (toLoc y hy) ↔ D'.graph.Adj x y := fun {x y} hx hy ↦
    (eU.symm.map_adj_iff (u := ⟨inlX x, Or.inl ⟨x, hx, rfl⟩⟩)
      (v := ⟨inlX y, Or.inl ⟨y, hy, rfl⟩⟩)).trans (hinl_adj x y)
  have hloc_adj_star : ∀ {x : Fin D'.card} (hx : x ∈ pm.support),
      Xloc.graph.Adj (toLoc x hx) uStar ↔ x ∈ S' := fun {x} hx ↦
    (eU.symm.map_adj_iff (u := ⟨inlX x, Or.inl ⟨x, hx, rfl⟩⟩)
      (v := ⟨vStar, Or.inr rfl⟩)).trans (hstar_adj x)
  have hloc_ne_star : ∀ {x : Fin D'.card} (hx : x ∈ pm.support), toLoc x hx ≠ uStar := by
    intro x hx h
    have h2 := ePlug.symm.injective (congrArg Subtype.val (eU.symm.injective h))
    cases h2
  have hloc_inj : ∀ {x y : Fin D'.card} (hx : x ∈ pm.support) (hy : y ∈ pm.support),
      toLoc x hx = toLoc y hy → x = y := fun {x y} hx hy h ↦
    Sum.inl.inj (ePlug.symm.injective (congrArg Subtype.val (eU.symm.injective h)))
  have hrep : ∀ i : Fin M, ∃ x : Fin D'.card, x ∈ pm.fiber i := pm.nonempty
  choose rep hrep_mem using hrep
  have hloc_card : M + 1 ≤ Xloc.card := by
    let f : Fin M ⊕ Fin 1 → Fin Xloc.card := fun
      | .inl i => toLoc (rep i) (pm.fiber_subset_support i (hrep_mem i))
      | .inr _ => uStar
    have hfinj : Function.Injective f := by
      rintro (i | a) (j | b) h
      · have hxy := hloc_inj (pm.fiber_subset_support i (hrep_mem i))
          (pm.fiber_subset_support j (hrep_mem j)) h
        by_contra hne
        exact Set.disjoint_left.mp (pm.disjoint i j (fun hij ↦ hne (congrArg Sum.inl hij)))
          (hrep_mem i) (hxy ▸ hrep_mem j)
      · exact (hloc_ne_star (pm.fiber_subset_support i (hrep_mem i)) h).elim
      · exact (hloc_ne_star (pm.fiber_subset_support j (hrep_mem j)) h.symm).elim
      · exact congrArg Sum.inr (Subsingleton.elim a b)
    have hle := Fintype.card_le_of_injective f hfinj
    simpa using hle
  have hreach_supp : ∀ {x y : Fin D'.card} (hx : x ∈ pm.support) (hy : y ∈ pm.support),
      Xloc.graph.Reachable (toLoc x hx) (toLoc y hy) := by
    intro x y hx hy
    rw [PrimeModule.support_def, Set.mem_iUnion] at hx hy
    rcases hx with ⟨i, hxi⟩; rcases hy with ⟨j, hyj⟩
    have hstep : ∀ {a b : Fin M}, P.Adj a b → ∀ {u v : Fin D'.card} (hu : u ∈ pm.fiber a)
        (hv : v ∈ pm.fiber b),
        Xloc.graph.Adj (toLoc u (pm.fiber_subset_support a hu))
          (toLoc v (pm.fiber_subset_support b hv)) := fun {a b} hab {u v} hu hv ↦
      (hloc_adj_inl (pm.fiber_subset_support a hu) (pm.fiber_subset_support b hv)).mpr
        ((pm.cross_adj a b hab.ne u hu v hv).mpr hab)
    have hpath : ∀ {a b : Fin M} (p : P.Walk a b),
        Xloc.graph.Reachable (toLoc (rep a) (pm.fiber_subset_support a (hrep_mem a)))
          (toLoc (rep b) (pm.fiber_subset_support b (hrep_mem b))) := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v _ hadj _ ihp =>
        exact (hstep hadj (hrep_mem u) (hrep_mem v)).reachable.trans ihp
    obtain ⟨k, hki, hadjk⟩ := (prime_exists_adj_and_not_adj pm.hn pm.hP i).1
    obtain ⟨l, hlj, hadjl⟩ := (prime_exists_adj_and_not_adj pm.hn pm.hP j).1
    have hx_rep : Xloc.graph.Reachable (toLoc x (pm.fiber_subset_support i hxi))
        (toLoc (rep i) (pm.fiber_subset_support i (hrep_mem i))) :=
      (hstep hadjk hxi (hrep_mem k)).reachable.trans
        (hstep hadjk.symm (hrep_mem k) (hrep_mem i)).reachable
    have hy_rep : Xloc.graph.Reachable (toLoc (rep j) (pm.fiber_subset_support j (hrep_mem j)))
        (toLoc y (pm.fiber_subset_support j hyj)) :=
      (hstep hadjl (hrep_mem j) (hrep_mem l)).reachable.trans
        (hstep hadjl.symm (hrep_mem l) hyj).reachable
    obtain ⟨p⟩ := pm.hP.connected_of_three_le (by simp; have := pm.hn; omega) i j
    exact (hx_rep.trans (hpath p)).trans hy_rep
  have hreach_supp_compl : ∀ {x y : Fin D'.card} (hx : x ∈ pm.support) (hy : y ∈ pm.support),
      Xloc.graphᶜ.Reachable (toLoc x hx) (toLoc y hy) := by
    intro x y hx hy
    rw [PrimeModule.support_def, Set.mem_iUnion] at hx hy
    rcases hx with ⟨i, hxi⟩; rcases hy with ⟨j, hyj⟩
    have hstep : ∀ {a b : Fin M}, Pᶜ.Adj a b → ∀ {u v : Fin D'.card} (hu : u ∈ pm.fiber a)
        (hv : v ∈ pm.fiber b),
        Xloc.graphᶜ.Adj (toLoc u (pm.fiber_subset_support a hu))
          (toLoc v (pm.fiber_subset_support b hv)) := fun {a b} hab {u v} hu hv ↦ by
      rw [SimpleGraph.compl_adj]
      refine ⟨fun h ↦ Set.disjoint_left.mp (pm.disjoint a b hab.ne) hu
          ((hloc_inj (pm.fiber_subset_support a hu) (pm.fiber_subset_support b hv) h) ▸ hv),
        fun h ↦ hab.2 ((pm.cross_adj a b hab.ne u hu v hv).mp
          ((hloc_adj_inl (pm.fiber_subset_support a hu) (pm.fiber_subset_support b hv)).mp h))⟩
    have hpath : ∀ {a b : Fin M} (p : Pᶜ.Walk a b),
        Xloc.graphᶜ.Reachable (toLoc (rep a) (pm.fiber_subset_support a (hrep_mem a)))
          (toLoc (rep b) (pm.fiber_subset_support b (hrep_mem b))) := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v _ hadj _ ihp =>
        exact (hstep hadj (hrep_mem u) (hrep_mem v)).reachable.trans ihp
    obtain ⟨k, hki, hnadjk⟩ := (prime_exists_adj_and_not_adj pm.hn pm.hP i).2
    obtain ⟨l, hlj, hnadjl⟩ := (prime_exists_adj_and_not_adj pm.hn pm.hP j).2
    have hck : Pᶜ.Adj i k := ⟨hki.symm, hnadjk⟩
    have hcl : Pᶜ.Adj j l := ⟨hlj.symm, hnadjl⟩
    have hx_rep : Xloc.graphᶜ.Reachable (toLoc x (pm.fiber_subset_support i hxi))
        (toLoc (rep i) (pm.fiber_subset_support i (hrep_mem i))) :=
      (hstep hck hxi (hrep_mem k)).reachable.trans
        (hstep hck.symm (hrep_mem k) (hrep_mem i)).reachable
    have hy_rep : Xloc.graphᶜ.Reachable (toLoc (rep j) (pm.fiber_subset_support j (hrep_mem j)))
        (toLoc y (pm.fiber_subset_support j hyj)) :=
      (hstep hcl (hrep_mem j) (hrep_mem l)).reachable.trans
        (hstep hcl.symm (hrep_mem l) hyj).reachable
    obtain ⟨p⟩ := pm.hP.connected_compl_of_three_le (by simp; have := pm.hn; omega) i j
    exact (hx_rep.trans (hpath p)).trans hy_rep
  have hMpos : 0 < M := by have := pm.hn; omega
  rcases lem_newhope_exists Xloc (by omega) with h1 | h2 | h3 | h4
  · rw [gallaiCase1_iff] at h1; have : Xloc.card = 1 := h1; omega
  · rcases (gallaiCase2_iff Xloc).mp h2 with ⟨A, B, hA, hB, _, _, ⟨eAB⟩⟩
    left
    rw [Set.disjoint_left]
    intro x hxS hxSupp
    have hconn : Xloc.graph.Connected := by
      have : Nonempty (Fin Xloc.card) := ⟨uStar⟩
      refine ⟨fun u v ↦ ?_⟩
      have hto : ∀ w : Fin Xloc.card, Xloc.graph.Reachable w uStar := fun w ↦ by
        rcases (eU w).2 with ⟨y, hy, hwy⟩ | hws
        · have hw : w = toLoc y hy := eU.injective (Subtype.ext (by
            dsimp only [toLoc]; rw [eU.apply_symm_apply]; exact hwy.symm))
          rw [hw]
          exact (hreach_supp hy hxSupp).trans ((hloc_adj_star hxSupp).mpr hxS).reachable
        · have hw : w = uStar := eU.injective (Subtype.ext (by
            dsimp only [uStar]; rw [eU.apply_symm_apply]; exact Set.mem_singleton_iff.mp hws))
          rw [hw]
      exact (hto u).trans (hto v).symm
    exact SimpleGraph.FinVertexLabeledGraph.par_not_connected hA hB
      (eAB.toSimpleGraphIso.connected_iff.mp hconn)
  · rcases (gallaiCase3_iff Xloc).mp h3 with ⟨A, B, hA, hB, _, _, ⟨eAB⟩⟩
    right; left
    intro x hxSupp
    by_contra hxS
    have hconn : Xloc.graphᶜ.Connected := by
      have : Nonempty (Fin Xloc.card) := ⟨uStar⟩
      refine ⟨fun u v ↦ ?_⟩
      have hto : ∀ w : Fin Xloc.card, Xloc.graphᶜ.Reachable w uStar := fun w ↦ by
        rcases (eU w).2 with ⟨y, hy, hwy⟩ | hws
        · have hw : w = toLoc y hy := eU.injective (Subtype.ext (by
            dsimp only [toLoc]; rw [eU.apply_symm_apply]; exact hwy.symm))
          rw [hw]
          exact (hreach_supp_compl hy hxSupp).trans
            (SimpleGraph.Adj.reachable ⟨hloc_ne_star hxSupp,
              fun h ↦ hxS ((hloc_adj_star hxSupp).mp h)⟩)
        · have hw : w = uStar := eU.injective (Subtype.ext (by
            dsimp only [uStar]; rw [eU.apply_symm_apply]; exact Set.mem_singleton_iff.mp hws))
          rw [hw]
      exact (hto u).trans (hto v).symm
    exact SimpleGraph.FinVertexLabeledGraph.tens_not_compl_connected hA hB
      (eAB.toSimpleGraphIso.compl.connected_iff.mp hconn)
  · rcases (gallaiCase4_iff Xloc).mp h4 with ⟨r, Q, H, hr, hQ, hH, ⟨eQH⟩⟩
    let eC := SimpleGraph.FinVertexLabeledGraph.composeIso Q H
    let kStar : Fin r := (eC (eQH uStar)).1
    let Fk : Fin r → Set (Fin D'.card) :=
      fun k ↦ {x : Fin D'.card | ∃ hx : x ∈ pm.support, (eC (eQH (toLoc x hx))).1 = k}
    have hFk_sub : ∀ k, Fk k ⊆ pm.support := fun _ _ ⟨hx, _⟩ ↦ hx
    have hFk_cross : ∀ {k₁ k₂ : Fin r}, k₁ ≠ k₂ → ∀ x ∈ Fk k₁, ∀ y ∈ Fk k₂,
        D'.graph.Adj x y ↔ Q.Adj k₁ k₂ := by
      intro k₁ k₂ hne x ⟨hx, hxk⟩ y ⟨hy, hyk⟩
      rw [← hloc_adj_inl hx hy, ← eQH.map_adj_iff, ← eC.map_adj_iff]
      cases h1 : eC (eQH (toLoc x hx)) with | mk a₁ u₁ =>
        cases h2 : eC (eQH (toLoc y hy)) with | mk a₂ u₂ =>
          have ha1 : a₁ = k₁ := (congrArg Sigma.fst h1.symm).trans hxk
          have ha2 : a₂ = k₂ := (congrArg Sigma.fst h2.symm).trans hyk
          subst ha1; subst ha2
          exact SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne
    have hFk_mod : ∀ k, IsModule D' (Fk k) := by
      intro k v hv x y hx hy
      by_cases hvs : v ∈ pm.support
      · let kv := (eC (eQH (toLoc v hvs))).1
        have hkv : kv ≠ k := fun h ↦ hv ⟨hvs, h⟩
        rw [hFk_cross hkv v ⟨hvs, rfl⟩ x hx, hFk_cross hkv v ⟨hvs, rfl⟩ y hy]
      · exact pm.isModule hvs (hFk_sub k hx) (hFk_sub k hy)
    have hFk_ne_of_ne : ∀ k : Fin r, k ≠ kStar → (Fk k).Nonempty := by
      intro k hne
      let w : Fin Xloc.card := eQH.symm (eC.symm ⟨k, ⟨0, (hH k).1⟩⟩)
      have hwk : (eC (eQH w)).1 = k := by
        dsimp only [w]; rw [eQH.apply_symm_apply, eC.apply_symm_apply]
      rcases (eU w).2 with ⟨x, hx, hwx⟩ | hws
      · have hw : w = toLoc x hx := eU.injective (Subtype.ext (by
          dsimp only [toLoc]; rw [eU.apply_symm_apply]; exact hwx.symm))
        exact ⟨x, hx, hw ▸ hwk⟩
      · have hw : w = uStar := eU.injective (Subtype.ext (by
          dsimp only [uStar]; rw [eU.apply_symm_apply]; exact Set.mem_singleton_iff.mp hws))
        exact (hne (hw ▸ hwk).symm).elim
    have hFk_in_fiber : ∀ k : Fin r, (Fk k).Nonempty → ∃ i : Fin M, Fk k ⊆ pm.fiber i := by
      intro k hkne
      rcases primeModule_trichotomy pm (hFk_mod k) with hdisj | hsup | hfib
      · rcases hkne with ⟨x, hx⟩
        exact (Set.disjoint_left.mp hdisj hx (hFk_sub k hx)).elim
      · exfalso
        have hne_other : ∃ k' : Fin r, k' ≠ k ∧ k' ≠ kStar := by
          obtain ⟨⟨k₁, hk₁, hadj₁⟩, ⟨k₂, hk₂, hnadj₂⟩⟩ := prime_exists_adj_and_not_adj hr hQ k
          by_cases h1s : k₁ = kStar
          · by_cases h2s : k₂ = kStar
            · exact (hnadj₂ ((h1s.trans h2s.symm) ▸ hadj₁)).elim
            · exact ⟨k₂, hk₂, h2s⟩
          · exact ⟨k₁, hk₁, h1s⟩
        rcases hne_other with ⟨k', hk'k, hk's⟩
        rcases hFk_ne_of_ne k' hk's with ⟨x, hx, hxk'⟩
        rcases hsup hx with ⟨_, hxk⟩
        exact hk'k (hxk'.symm.trans hxk)
      · exact hfib
    by_cases hkStar_ne : (Fk kStar).Nonempty
    · have hall_ne : ∀ k : Fin r, (Fk k).Nonempty := fun k ↦
        if h : k = kStar then h ▸ hkStar_ne else hFk_ne_of_ne k h
      choose φ hφ using fun k ↦ hFk_in_fiber k (hall_ne k)
      have hφ_surj : Function.Surjective φ := fun i ↦ by
        rcases pm.nonempty i with ⟨x, hxi⟩
        have hxS := pm.fiber_subset_support i hxi
        let k := (eC (eQH (toLoc x hxS))).1
        refine ⟨k, ?_⟩
        by_contra hne
        exact Set.disjoint_left.mp (pm.disjoint (φ k) i hne) (hφ k ⟨hxS, rfl⟩) hxi
      have hφ_inj : Function.Injective φ := by
        intro k₁ k₂ hEq
        let B : Set (Fin r) := {k | φ k = φ k₁}
        have hBmod : Q.IsModule B := by
          intro a ha b c hb hc
          have hba : a ≠ b := fun h ↦ ha (h ▸ hb)
          have hca : a ≠ c := fun h ↦ ha (h ▸ hc)
          rcases hall_ne a with ⟨xa, hxa⟩
          rcases hall_ne b with ⟨xb, hxb⟩
          rcases hall_ne c with ⟨xc, hxc⟩
          rw [← hFk_cross hba xa hxa xb hxb, ← hFk_cross hca xa hxa xc hxc,
            pm.cross_adj (φ a) (φ b) (fun h ↦ ha (h.trans hb)) xa (hφ a hxa) xb (hφ b hxb),
            pm.cross_adj (φ a) (φ c) (fun h ↦ ha (h.trans hc)) xa (hφ a hxa) xc (hφ c hxc),
            hb, hc]
        have hB_not_univ : B ≠ Set.univ := by
          intro huniv
          obtain ⟨i, hi, _⟩ := (prime_exists_adj_and_not_adj pm.hn pm.hP (φ k₁)).1
          obtain ⟨k, hk⟩ := hφ_surj i
          have : k ∈ B := huniv ▸ Set.mem_univ k
          exact hi (hk.symm.trans this)
        exact ((hQ hBmod).resolve_left hB_not_univ) rfl hEq.symm
      have hφ_adj : ∀ k₁ k₂ : Fin r, Q.Adj k₁ k₂ ↔ P.Adj (φ k₁) (φ k₂) := by
        intro k₁ k₂
        rcases eq_or_ne k₁ k₂ with rfl | hne
        · simp
        · rcases hall_ne k₁ with ⟨x₁, hx₁⟩
          rcases hall_ne k₂ with ⟨x₂, hx₂⟩
          rw [← hFk_cross hne x₁ hx₁ x₂ hx₂,
            pm.cross_adj (φ k₁) (φ k₂) (hφ_inj.ne hne) x₁ (hφ k₁ hx₁) x₂ (hφ k₂ hx₂)]
      right; right
      refine ⟨φ kStar, fun k hk x hxk ↦ ?_⟩
      have hxS := pm.fiber_subset_support k hxk
      let kx := (eC (eQH (toLoc x hxS))).1
      have hφkx : φ kx = k := by
        by_contra hne
        exact Set.disjoint_left.mp (pm.disjoint (φ kx) k hne) (hφ kx ⟨hxS, rfl⟩) hxk
      have hkx_ne : kx ≠ kStar := fun h ↦ hk (hφkx.symm.trans (congrArg φ h))
      rw [← hloc_adj_star hxS, ← eQH.map_adj_iff, ← eC.map_adj_iff]
      cases h1 : eC (eQH (toLoc x hxS)) with | mk a₁ u₁ =>
        cases h2 : eC (eQH uStar) with | mk a₂ u₂ =>
          have ha1 : a₁ = kx := congrArg Sigma.fst h1.symm
          have ha2 : a₂ = kStar := congrArg Sigma.fst h2.symm
          subst ha1; subst ha2
          rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hkx_ne, hφ_adj, hφkx]
    · exfalso
      have hall_ne : ∀ k : {k : Fin r // k ≠ kStar}, (Fk k.1).Nonempty :=
        fun k ↦ hFk_ne_of_ne k.1 k.2
      choose φ hφ using fun k : {k : Fin r // k ≠ kStar} ↦ hFk_in_fiber k.1 (hall_ne k)
      have hφ_surj : Function.Surjective φ := fun i ↦ by
        rcases pm.nonempty i with ⟨x, hxi⟩
        have hxS := pm.fiber_subset_support i hxi
        let k := (eC (eQH (toLoc x hxS))).1
        have hk_ne : k ≠ kStar := fun h ↦ hkStar_ne ⟨x, hxS, h⟩
        refine ⟨⟨k, hk_ne⟩, ?_⟩
        by_contra hne
        exact Set.disjoint_left.mp (pm.disjoint (φ ⟨k, hk_ne⟩) i hne)
          (hφ ⟨k, hk_ne⟩ ⟨hxS, rfl⟩) hxi
      choose ψ hψ using hφ_surj
      have hψ_inj : Function.Injective (fun i : Fin M ↦ (ψ i).1) := fun i j h ↦ by
        have : ψ i = ψ j := Subtype.ext h
        rw [← hψ i, ← hψ j, this]
      let fPQ : P ↪g Q :=
        { toFun := fun i ↦ (ψ i).1
          inj' := hψ_inj
          map_rel_iff' := fun {i j} ↦ by
            change Q.Adj (ψ i).1 (ψ j).1 ↔ P.Adj i j
            rcases eq_or_ne i j with rfl | hne
            · simp
            · rcases hall_ne (ψ i) with ⟨xi, hxi⟩
              rcases hall_ne (ψ j) with ⟨xj, hxj⟩
              rw [← hFk_cross (hψ_inj.ne hne) xi hxi xj hxj,
                pm.cross_adj i j hne xi (hψ i ▸ hφ (ψ i) hxi) xj (hψ j ▸ hφ (ψ j) hxj)] }
      have hMlt : M < r := by
        let f' : Fin M ⊕ Fin 1 → Fin r := fun | .inl i => (ψ i).1 | .inr _ => kStar
        have hf' : Function.Injective f' := by
          rintro (i | a) (j | b) h
          · exact congrArg Sum.inl (hψ_inj h)
          · exact ((ψ i).2 h).elim
          · exact ((ψ j).2 h.symm).elim
          · exact congrArg Sum.inr (Subsingleton.elim a b)
        have hle := Fintype.card_le_of_injective f' hf'
        simp only [Fintype.card_sum, Fintype.card_fin] at hle
        omega
      let fQXloc : Q ↪g Xloc.graph :=
        { toFun := fun k ↦ eQH.symm (eC.symm ⟨k, ⟨0, (hH k).1⟩⟩)
          inj' := fun _ _ h ↦
            (Sigma.mk.inj_iff.mp (eC.symm.injective (eQH.symm.injective h))).1
          map_rel_iff' := fun {k₁ k₂} ↦ by
            change Xloc.graph.Adj (eQH.symm (eC.symm ⟨k₁, ⟨0, (hH k₁).1⟩⟩))
              (eQH.symm (eC.symm ⟨k₂, ⟨0, (hH k₂).1⟩⟩)) ↔ Q.Adj k₁ k₂
            rw [eQH.symm.map_adj_iff, eC.symm.map_adj_iff]
            rcases eq_or_ne k₁ k₂ with rfl | hne
            · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same]; simp
            · rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne] }
      exact hno_gt Q hMlt hQ ⟨fPQ⟩ ⟨(induceEmbedding X U).comp fQXloc⟩

private theorem global_prime_extension_upgrade {G D' : Graph} {M : ℕ} {P : SimpleGraph (Fin M)}
    (pm : PrimeModule D' M P) (hns : ¬ IsSubconnector P G) (S' : Set (Fin D'.card))
    (hmax : ∀ x ∈ badMultiset G (contextPlug D' S' (atomGraph litA)), x ≤ M)
    (j₀ : Fin M) (hj₀ : ∀ k : Fin M, k ≠ j₀ → ∀ x ∈ pm.fiber k, x ∈ S' ↔ P.Adj k j₀) :
    ∀ v : Fin D'.card, v ∉ pm.support → ∀ x ∈ pm.support, v ∈ S' ↔ D'.graph.Adj v x := by
  let X := contextPlug D' S' (atomGraph litA)
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso D' S' (atomGraph litA)
  let inlX : Fin D'.card → Fin X.card := fun d ↦ ePlug.symm (.inl d)
  let vStar : Fin X.card := ePlug.symm (.inr (0 : Fin 1))
  have hinl_adj : ∀ a b : Fin D'.card, X.graph.Adj (inlX a) (inlX b) ↔ D'.graph.Adj a b :=
    fun a b ↦ (ePlug.symm.map_adj_iff (u := .inl a) (v := .inl b)).trans
      SimpleGraph.LabeledGraph.plug_adj_inl_inl
  have hstar_adj : ∀ d : Fin D'.card, X.graph.Adj (inlX d) vStar ↔ d ∈ S' := fun d ↦
    (ePlug.symm.map_adj_iff (u := .inl d) (v := .inr (0 : Fin 1))).trans
      SimpleGraph.LabeledGraph.plug_adj_inl_inr
  have hno_gt : ∀ {r : ℕ} (Q : SimpleGraph (Fin r)), M < r → Q.IsPrimeGraph →
      Nonempty (P ↪g Q) → Nonempty (Q ↪g X.graph) → False := by
    intro r Q hr hQ ⟨fPQ⟩ hQX
    have hM4 := pm.hn
    have hQns : ¬ IsSubconnector Q G := fun hQG ↦ hns (by
      rw [isSubconnector_iff_embedding (by omega) pm.hP]
      exact ⟨((isSubconnector_iff_embedding (by omega) hQ G).mp hQG).some.comp fPQ⟩)
    obtain ⟨x, hx, hrx⟩ := exists_mem_badMultiset_ge_of_embedding G X (by omega) hQ hQns hQX
    have := hmax x hx
    omega
  choose rep hrep_mem using pm.nonempty
  intro v hv x hx
  by_contra hneq
  let e2 := (finSumFinEquiv (m := M) (n := 2)).symm
  let embedSum : Fin M ⊕ Fin 2 → Fin X.card := fun
    | .inl i => inlX (rep i)
    | .inr b => if b = 0 then inlX v else vStar
  have hembedSum_inj : Function.Injective embedSum := by
    rintro (i | a) (j | b) h
    · have hxy := Sum.inl.inj (ePlug.symm.injective h)
      by_contra hne
      exact Set.disjoint_left.mp (pm.disjoint i j (fun hij ↦ hne (congrArg Sum.inl hij)))
        (hrep_mem i) (hxy ▸ hrep_mem j)
    · fin_cases b
      · have hxv := Sum.inl.inj (ePlug.symm.injective h)
        exact (hv (hxv ▸ pm.fiber_subset_support i (hrep_mem i))).elim
      · cases (ePlug.symm.injective h)
    · fin_cases a
      · have hxv := Sum.inl.inj (ePlug.symm.injective h)
        exact (hv (hxv.symm ▸ pm.fiber_subset_support j (hrep_mem j))).elim
      · cases (ePlug.symm.injective h)
    · fin_cases a <;> fin_cases b
      · rfl
      · cases (ePlug.symm.injective h)
      · cases (ePlug.symm.injective h)
      · rfl
  have hv_unif : ∀ i : Fin M, D'.graph.Adj (rep i) v ↔ D'.graph.Adj v x := fun i ↦ by
    rw [SimpleGraph.adj_comm]
    exact pm.isModule hv (pm.fiber_subset_support i (hrep_mem i)) hx
  by_cases hvx : D'.graph.Adj v x
  · have hvS : v ∉ S' := fun h ↦ hneq (iff_of_true h hvx)
    let Q0 := primeExtTwoGraph P j₀ (rep j₀ ∈ S')
    let Q : SimpleGraph (Fin (M + 2)) := Q0.comap e2
    have hQprime : Q.IsPrimeGraph :=
      (SimpleGraph.Iso.comap (G := Q0) e2).isPrimeGraph_iff.mpr
        (primeExtTwoGraph_isPrime P pm.hn pm.hP j₀ (rep j₀ ∈ S'))
    let fPQ : P ↪g Q :=
      { toFun := fun i ↦ e2.symm (.inl i)
        inj' := fun _ _ h ↦ Sum.inl.inj (e2.symm.injective h)
        map_rel_iff' := fun {i j} ↦ by
          change Q0.Adj (e2 (e2.symm (.inl i))) (e2 (e2.symm (.inl j))) ↔ P.Adj i j
          rw [e2.apply_symm_apply, e2.apply_symm_apply]; rfl }
    have hSumAdj : ∀ s t : Fin M ⊕ Fin 2, X.graph.Adj (embedSum s) (embedSum t) ↔ Q0.Adj s t := by
      rintro (i | a) (j | b)
      · change X.graph.Adj (inlX (rep i)) (inlX (rep j)) ↔ P.Adj i j
        rw [hinl_adj]
        rcases eq_or_ne i j with rfl | hne
        · simp
        · exact pm.cross_adj i j hne _ (hrep_mem i) _ (hrep_mem j)
      · fin_cases b
        · change X.graph.Adj (inlX (rep i)) (inlX v) ↔ True
          rw [hinl_adj]; exact iff_of_true ((hv_unif i).mpr hvx) trivial
        · change X.graph.Adj (inlX (rep i)) vStar ↔
            if (1 : Fin 2) = 0 then True else if i = j₀ then rep j₀ ∈ S' else P.Adj i j₀
          rw [hstar_adj]
          by_cases hi : i = j₀
          · subst hi; simp
          · simp [hi, hj₀ i hi _ (hrep_mem i)]
      · fin_cases a
        · change X.graph.Adj (inlX v) (inlX (rep j)) ↔ True
          rw [hinl_adj]; exact iff_of_true ((hv_unif j).mpr hvx).symm trivial
        · change X.graph.Adj vStar (inlX (rep j)) ↔
            if (1 : Fin 2) = 0 then True else if j = j₀ then rep j₀ ∈ S' else P.Adj j j₀
          rw [SimpleGraph.adj_comm, hstar_adj]
          by_cases hj : j = j₀
          · subst hj; simp
          · simp [hj, hj₀ j hj _ (hrep_mem j)]
      · fin_cases a <;> fin_cases b
        · exact iff_of_false (X.graph.loopless.irrefl _) id
        · change X.graph.Adj (inlX v) vStar ↔ False
          rw [hstar_adj]; exact iff_of_false hvS id
        · change X.graph.Adj vStar (inlX v) ↔ False
          rw [SimpleGraph.adj_comm, hstar_adj]; exact iff_of_false hvS id
        · exact iff_of_false (X.graph.loopless.irrefl _) id
    let fQX : Q ↪g X.graph :=
      { toFun := fun k ↦ embedSum (e2 k)
        inj' := fun _ _ h ↦ e2.injective (hembedSum_inj h)
        map_rel_iff' := fun {k₁ k₂} ↦ hSumAdj (e2 k₁) (e2 k₂) }
    exact hno_gt Q (by omega) hQprime ⟨fPQ⟩ ⟨fQX⟩
  · have hvS : v ∈ S' := by
      by_contra h; exact hneq (iff_of_false h hvx)
    let Q0 := (primeExtTwoGraph Pᶜ j₀ (rep j₀ ∉ S'))ᶜ
    let Q : SimpleGraph (Fin (M + 2)) := Q0.comap e2
    have hQprime : Q.IsPrimeGraph :=
      (SimpleGraph.Iso.comap (G := Q0) e2).isPrimeGraph_iff.mpr
        (SimpleGraph.isPrimeGraph_compl.mpr
          (primeExtTwoGraph_isPrime Pᶜ pm.hn (SimpleGraph.isPrimeGraph_compl.mpr pm.hP)
            j₀ (rep j₀ ∉ S')))
    let fPQ : P ↪g Q :=
      { toFun := fun i ↦ e2.symm (.inl i)
        inj' := fun _ _ h ↦ Sum.inl.inj (e2.symm.injective h)
        map_rel_iff' := fun {i j} ↦ by
          change Q0.Adj (e2 (e2.symm (.inl i))) (e2 (e2.symm (.inl j))) ↔ P.Adj i j
          rw [e2.apply_symm_apply, e2.apply_symm_apply]
          change (Sum.inl i : Fin M ⊕ Fin 2) ≠ .inl j ∧ ¬ Pᶜ.Adj i j ↔ P.Adj i j
          simp only [ne_eq, Sum.inl.injEq, SimpleGraph.compl_adj, not_and, Classical.not_not]
          exact ⟨fun ⟨hne, h⟩ ↦ h hne, fun h ↦ ⟨h.ne, fun _ ↦ h⟩⟩ }
    have hSumAdj : ∀ s t : Fin M ⊕ Fin 2, X.graph.Adj (embedSum s) (embedSum t) ↔ Q0.Adj s t := by
      rintro (i | a) (j | b)
      · change X.graph.Adj (inlX (rep i)) (inlX (rep j)) ↔
          (Sum.inl i : Fin M ⊕ Fin 2) ≠ .inl j ∧ ¬ Pᶜ.Adj i j
        rw [hinl_adj]
        rcases eq_or_ne i j with rfl | hne
        · simp
        · rw [pm.cross_adj i j hne _ (hrep_mem i) _ (hrep_mem j)]
          simp [SimpleGraph.compl_adj, hne]
      · fin_cases b
        · change X.graph.Adj (inlX (rep i)) (inlX v) ↔
            (Sum.inl i : Fin M ⊕ Fin 2) ≠ .inr 0 ∧ ¬ True
          rw [hinl_adj]
          exact iff_of_false (fun h ↦ hvx ((hv_unif i).mp h)) (fun h ↦ h.2 trivial)
        · change X.graph.Adj (inlX (rep i)) vStar ↔
            (Sum.inl i : Fin M ⊕ Fin 2) ≠ .inr 1 ∧
              ¬ (if (1 : Fin 2) = 0 then True else if i = j₀ then rep j₀ ∉ S' else Pᶜ.Adj i j₀)
          rw [hstar_adj]
          by_cases hi : i = j₀
          · subst hi; simp
          · simp [hi, SimpleGraph.compl_adj, hj₀ i hi _ (hrep_mem i)]
      · fin_cases a
        · change X.graph.Adj (inlX v) (inlX (rep j)) ↔
            (Sum.inr 0 : Fin M ⊕ Fin 2) ≠ .inl j ∧ ¬ True
          rw [hinl_adj]
          exact iff_of_false (fun h ↦ hvx ((hv_unif j).mp h.symm)) (fun h ↦ h.2 trivial)
        · change X.graph.Adj vStar (inlX (rep j)) ↔
            (Sum.inr 1 : Fin M ⊕ Fin 2) ≠ .inl j ∧
              ¬ (if (1 : Fin 2) = 0 then True else if j = j₀ then rep j₀ ∉ S' else Pᶜ.Adj j j₀)
          rw [SimpleGraph.adj_comm, hstar_adj]
          by_cases hj : j = j₀
          · subst hj; simp
          · simp [hj, SimpleGraph.compl_adj, hj₀ j hj _ (hrep_mem j)]
      · fin_cases a <;> fin_cases b
        · exact iff_of_false (X.graph.loopless.irrefl _) (fun h ↦ h.1 rfl)
        · change X.graph.Adj (inlX v) vStar ↔
            (Sum.inr (0 : Fin 2) : Fin M ⊕ Fin 2) ≠ .inr 1 ∧ ¬ False
          rw [hstar_adj]; exact iff_of_true hvS ⟨by simp, id⟩
        · change X.graph.Adj vStar (inlX v) ↔
            (Sum.inr (1 : Fin 2) : Fin M ⊕ Fin 2) ≠ .inr 0 ∧ ¬ False
          rw [SimpleGraph.adj_comm, hstar_adj]; exact iff_of_true hvS ⟨by simp, id⟩
        · exact iff_of_false (X.graph.loopless.irrefl _) (fun h ↦ h.1 rfl)
    let fQX : Q ↪g X.graph :=
      { toFun := fun k ↦ embedSum (e2 k)
        inj' := fun _ _ h ↦ e2.injective (hembedSum_inj h)
        map_rel_iff' := fun {k₁ k₂} ↦ hSumAdj (e2 k₁) (e2 k₂) }
    exact hno_gt Q (by omega) hQprime ⟨fPQ⟩ ⟨fQX⟩

/-- Global single-vertex prime extension lemma: if `pm` is a bad prime module of `D'` of size `M`
and `D'[•]_{S'}` contains no bad prime connector of size `> M`, then `•` is either non-adjacent to
all of `pm.support`, adjacent to all of `pm.support`, or absorbed into a single fiber `pm.fiber j₀`
with matching external adjacency to all of `D' \ pm.support`. -/
public theorem global_prime_extension {G D' : Graph} {M : ℕ} {P : SimpleGraph (Fin M)}
    (pm : PrimeModule D' M P) (hns : ¬ IsSubconnector P G) (S' : Set (Fin D'.card))
    (hmax : ∀ x ∈ badMultiset G (contextPlug D' S' (atomGraph litA)), x ≤ M) :
    Disjoint S' pm.support ∨
    pm.support ⊆ S' ∨
    ∃ j₀ : Fin M,
      (∀ k : Fin M, k ≠ j₀ → ∀ x ∈ pm.fiber k, x ∈ S' ↔ P.Adj k j₀) ∧
      (∀ v : Fin D'.card, v ∉ pm.support → ∀ x ∈ pm.support, v ∈ S' ↔ D'.graph.Adj v x) := by
  rcases global_prime_extension_local pm hns S' hmax with h1 | h2 | ⟨j₀, hj₀⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨j₀, hj₀, global_prime_extension_upgrade pm hns S' hmax j₀ hj₀⟩)

/-! ### 5. Edge-Deletion Isomorphisms and Module Decomposition -/

/-- Transport `delEdgesBetween` backward along a graph isomorphism. -/
public noncomputable def delEdgesBetween_iso_preimage {H₁ H₂ : Graph} (e : GraphIso H₁ H₂)
    (U V : Set (Fin H₂.card)) :
    GraphIso (delEdgesBetween H₁ (e.toEquiv ⁻¹' U) (e.toEquiv ⁻¹' V))
      (delEdgesBetween H₂ U V) :=
  SimpleGraph.LabeledGraph.Iso.ofEquiv e.toEquiv
    (fun {u v} ↦ by
      change (H₂.graph.Adj (e u) (e v) ∧
          ¬ ((e u ∈ U ∧ e v ∈ V) ∨ (e u ∈ V ∧ e v ∈ U))) ↔
        (H₁.graph.Adj u v ∧
          ¬ ((u ∈ e.toEquiv ⁻¹' U ∧ v ∈ e.toEquiv ⁻¹' V) ∨
            (u ∈ e.toEquiv ⁻¹' V ∧ v ∈ e.toEquiv ⁻¹' U)))
      exact and_congr (e.map_adj_iff (u := u) (v := v)) Iff.rfl)
    (fun u ↦ by
      change H₂.toLabeledGraph.label (e u) = H₁.toLabeledGraph.label u
      exact e.map_label u)

/-- If there are no edges between `U` and `V` in `H`, then `H ≅ delEdgesBetween H U V`. -/
public noncomputable def delEdgesBetween_eq_of_no_adj {H : Graph} {U V : Set (Fin H.card)}
    (h : ∀ u ∈ U, ∀ v ∈ V, ¬ H.graph.Adj u v) :
    GraphIso H (delEdgesBetween H U V) :=
  SimpleGraph.LabeledGraph.Iso.ofEquiv (Equiv.refl (Fin H.card))
    (fun {u v} ↦ by
      change (H.graph.Adj u v ∧ ¬ ((u ∈ U ∧ v ∈ V) ∨ (u ∈ V ∧ v ∈ U))) ↔ H.graph.Adj u v
      refine ⟨fun ⟨hadj, _⟩ ↦ hadj, fun hadj ↦ ⟨hadj, fun hUV ↦ ?_⟩⟩
      rcases hUV with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact h u hu v hv hadj
      · exact h v hv u hu hadj.symm)
    (fun _ ↦ rfl)

/-- Pull back a `PrimeModule` along a `GraphIso` (exposed so fibers reduce definitionally). -/
@[expose] public def primeModulePullback {X Y : Graph} (e : GraphIso X Y) {n : ℕ}
    {P : SimpleGraph (Fin n)} (pm : PrimeModule Y n P) : PrimeModule X n P where
  hn := pm.hn
  hP := pm.hP
  fiber := fun i ↦ e.toEquiv ⁻¹' pm.fiber i
  nonempty := fun i ↦ by
    obtain ⟨y, hy⟩ := pm.nonempty i
    exact ⟨e.symm y, by change e (e.symm y) ∈ pm.fiber i; rw [e.apply_symm_apply]; exact hy⟩
  disjoint := fun i j hne ↦ (pm.disjoint i j hne).preimage e.toEquiv
  cross_adj := fun i j hne u hu v hv ↦ by
    rw [← e.map_adj_iff]; exact pm.cross_adj i j hne _ hu _ hv
  isModule := fun {z} hz {u v} hu hv ↦ by
    rw [← e.map_adj_iff, ← e.map_adj_iff]
    have hmem : ∀ w, w ∈ (⋃ i, e.toEquiv ⁻¹' pm.fiber i) ↔ e w ∈ pm.support := fun w ↦ by
      simp [PrimeModule.support_def]
    exact pm.isModule (fun h ↦ hz ((hmem z).mpr h)) ((hmem u).mp hu) ((hmem v).mp hv)

/-- External attachment set of a module `U` in `H`, indexed by vertices of `H.induce Uᶜ`. -/
@[expose] public noncomputable def moduleDecompR (H : Graph) (U : Set (Fin H.card)) :
    Set (Fin (H.induce Uᶜ).card) :=
  {c | ∀ u ∈ U, H.graph.Adj ((SimpleGraph.FinVertexLabeledGraph.induceIso H Uᶜ) c).1 u}

/-- Attachment set of a submodule `A ⊆ U` in `H.induce (U \ A)`. -/
@[expose] public noncomputable def moduleDecompS (H : Graph) (U A : Set (Fin H.card)) :
    Set (Fin (H.induce (U \ A)).card) :=
  {b | ∀ a ∈ A, H.graph.Adj ((SimpleGraph.FinVertexLabeledGraph.induceIso H (U \ A)) b).1 a}

/-- Decompose a graph `H` along a module `U` as `H[Uᶜ][H[U]]_R`. -/
public noncomputable def induceModulePlugIso {H : Graph} {U : Set (Fin H.card)}
    (hU : IsModule H U) :
    GraphIso H (contextPlug (H.induce Uᶜ) (moduleDecompR H U) (H.induce U)) := by
  classical
  let eC := SimpleGraph.FinVertexLabeledGraph.induceIso H Uᶜ
  let eU := SimpleGraph.FinVertexLabeledGraph.induceIso H U
  let eOut :=
    SimpleGraph.FinVertexLabeledGraph.plugIso (H.induce Uᶜ) (moduleDecompR H U) (H.induce U)
  let eqv : Fin H.card ≃ Fin (H.induce Uᶜ).card ⊕ Fin (H.induce U).card :=
    { toFun := fun v ↦
        if hv : v ∈ U then .inr (eU.symm ⟨v, hv⟩) else .inl (eC.symm ⟨v, hv⟩)
      invFun := fun s ↦ match s with | .inl c => (eC c).1 | .inr u => (eU u).1
      left_inv := fun v ↦ by
        by_cases hv : v ∈ U
        · simp only [hv, ↓reduceDIte, eU.apply_symm_apply]
        · simp only [hv, ↓reduceDIte, eC.apply_symm_apply]
      right_inv := fun s ↦ by
        rcases s with c | u
        · have hc : (eC c).1 ∉ U := (eC c).2
          simp only [hc, ↓reduceDIte, Subtype.coe_eta, eC.symm_apply_apply]
        · have hu : (eU u).1 ∈ U := (eU u).2
          simp only [hu, ↓reduceDIte, Subtype.coe_eta, eU.symm_apply_apply] }
  refine (SimpleGraph.LabeledGraph.Iso.ofEquiv (eOut.toEquiv.trans eqv.symm) ?_ ?_).symm
  · intro x y
    change H.graph.Adj (eqv.symm (eOut x)) (eqv.symm (eOut y)) ↔
      (contextPlug (H.induce Uᶜ) (moduleDecompR H U) (H.induce U)).graph.Adj x y
    rw [← eOut.map_adj_iff]
    cases hx : eOut x with
    | inl c₁ =>
      cases hy : eOut y with
      | inl c₂ =>
        rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl]
        exact (eC.map_adj_iff (u := c₁) (v := c₂)).symm
      | inr u₂ =>
        simp only [eqv, Equiv.coe_fn_symm_mk, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
        exact ⟨fun hadj u hu ↦ (hU (eC c₁).2 (eU u₂).2 hu).mp hadj, fun h ↦ h (eU u₂).1 (eU u₂).2⟩
    | inr u₁ =>
      cases hy : eOut y with
      | inl c₂ =>
        simp only [eqv, Equiv.coe_fn_symm_mk, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
        exact ⟨fun hadj u hu ↦ (hU (eC c₂).2 (eU u₁).2 hu).mp hadj.symm,
          fun h ↦ (h (eU u₁).1 (eU u₁).2).symm⟩
      | inr u₂ =>
        rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr]
        exact (eU.map_adj_iff (u := u₁) (v := u₂)).symm
  · intro x
    change H.toLabeledGraph.label (eqv.symm (eOut x)) =
      (contextPlug (H.induce Uᶜ) (moduleDecompR H U) (H.induce U)).toLabeledGraph.label x
    rw [← eOut.map_label]
    cases hx : eOut x with
    | inl c => exact (eC.map_label c).symm
    | inr u => exact (eU.map_label u).symm

private noncomputable def moduleDecompEquiv (H : Graph) (U A : Set (Fin H.card)) (hAU : A ⊆ U) :
    Fin H.card ≃
      (Fin (H.induce Uᶜ).card ⊕ (Fin (H.induce (U \ A)).card ⊕ Fin (H.induce A).card)) := by
  classical
  let eC := SimpleGraph.FinVertexLabeledGraph.induceIso H Uᶜ
  let eB := SimpleGraph.FinVertexLabeledGraph.induceIso H (U \ A)
  let eA := SimpleGraph.FinVertexLabeledGraph.induceIso H A
  refine
    { toFun := fun v ↦
        if hvU : v ∈ U then
          if hvA : v ∈ A then .inr (.inr (eA.symm ⟨v, hvA⟩))
          else .inr (.inl (eB.symm ⟨v, hvU, hvA⟩))
        else .inl (eC.symm ⟨v, hvU⟩)
      invFun := fun s ↦ match s with
        | .inl c => (eC c).1 | .inr (.inl b) => (eB b).1 | .inr (.inr a) => (eA a).1
      left_inv := fun v ↦ by
        by_cases hvU : v ∈ U
        · by_cases hvA : v ∈ A
          · simp only [hvU, hvA, ↓reduceDIte, eA.apply_symm_apply]
          · simp only [hvU, hvA, ↓reduceDIte, eB.apply_symm_apply]
        · simp only [hvU, ↓reduceDIte, eC.apply_symm_apply]
      right_inv := fun s ↦ by
        rcases s with c | b | a
        · have hc : (eC c).1 ∉ U := (eC c).2
          simp only [hc, ↓reduceDIte, Subtype.coe_eta, eC.symm_apply_apply]
        · have hb : (eB b).1 ∈ U ∧ (eB b).1 ∉ A := (eB b).2
          simp only [hb.1, hb.2, ↓reduceDIte, eB.symm_apply_apply]
        · have ha : (eA a).1 ∈ A := (eA a).2
          have haU : (eA a).1 ∈ U := hAU ha
          simp only [haU, ha, ↓reduceDIte, Subtype.coe_eta, eA.symm_apply_apply] }

/-- Module decomposition isomorphism `H ≅ C[B[A]_S]_R` for modules `A ⊆ U` of `H`. -/
public noncomputable def moduleDecompIso {H : Graph} {U A : Set (Fin H.card)}
    (hAU : A ⊆ U) (hU : IsModule H U) (hA : IsModule H A) :
    GraphIso H (contextPlug (H.induce Uᶜ) (moduleDecompR H U)
      (contextPlug (H.induce (U \ A)) (moduleDecompS H U A) (H.induce A))) := by
  let C := H.induce Uᶜ; let B := H.induce (U \ A); let Ag := H.induce A
  let R := moduleDecompR H U; let S := moduleDecompS H U A
  let eC := SimpleGraph.FinVertexLabeledGraph.induceIso H Uᶜ
  let eB := SimpleGraph.FinVertexLabeledGraph.induceIso H (U \ A)
  let eA := SimpleGraph.FinVertexLabeledGraph.induceIso H A
  let eqv := moduleDecompEquiv H U A hAU
  let eOut := SimpleGraph.FinVertexLabeledGraph.plugIso C R (contextPlug B S Ag)
  let eIn := SimpleGraph.FinVertexLabeledGraph.plugIso B S Ag
  let fullEqv : Fin H.card ≃ Fin (contextPlug C R (contextPlug B S Ag)).card :=
    eqv.trans ((Equiv.sumCongr (Equiv.refl _) eIn.toEquiv.symm).trans eOut.toEquiv.symm)
  have hmap : ∀ x, fullEqv.symm x = match eOut x with
      | .inl c => (eC c).1
      | .inr z => match eIn z with | .inl b => (eB b).1 | .inr a => (eA a).1 := fun x ↦ by
    change eqv.symm (Sum.map id eIn (eOut x)) = _
    cases h1 : eOut x with
    | inl c => rfl
    | inr z =>
      rw [Sum.map_inr]
      cases h2 : eIn z <;> (dsimp only; rw [h2]; rfl)
  refine (SimpleGraph.LabeledGraph.Iso.ofEquiv fullEqv.symm ?_ ?_).symm
  · intro x y
    change H.graph.Adj (fullEqv.symm x) (fullEqv.symm y) ↔
      (contextPlug C R (contextPlug B S Ag)).graph.Adj x y
    rw [hmap x, hmap y, ← eOut.map_adj_iff]
    cases hx : eOut x with
    | inl c₁ =>
      cases hy : eOut y with
      | inl c₂ =>
        rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl]
        exact (eC.map_adj_iff (u := c₁) (v := c₂)).symm
      | inr z₂ =>
        rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
        cases hz₂ : eIn z₂ with
        | inl b₂ =>
          dsimp only; rw [hz₂]
          exact ⟨fun h u hu ↦ (hU (eC c₁).2 (eB b₂).2.1 hu).mp h, fun h ↦ h _ (eB b₂).2.1⟩
        | inr a₂ =>
          dsimp only; rw [hz₂]
          exact ⟨fun h u hu ↦ (hU (eC c₁).2 (hAU (eA a₂).2) hu).mp h, fun h ↦ h _ (hAU (eA a₂).2)⟩
    | inr z₁ =>
      cases hy : eOut y with
      | inl c₂ =>
        rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
        cases hz₁ : eIn z₁ with
        | inl b₁ =>
          dsimp only; rw [hz₁]
          exact ⟨fun h u hu ↦ (hU (eC c₂).2 (eB b₁).2.1 hu).mp h.symm,
            fun h ↦ (h _ (eB b₁).2.1).symm⟩
        | inr a₁ =>
          dsimp only; rw [hz₁]
          exact ⟨fun h u hu ↦ (hU (eC c₂).2 (hAU (eA a₁).2) hu).mp h.symm,
            fun h ↦ (h _ (hAU (eA a₁).2)).symm⟩
      | inr z₂ =>
        rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, ← eIn.map_adj_iff]
        cases hz₁ : eIn z₁ with
        | inl b₁ =>
          cases hz₂ : eIn z₂ with
          | inl b₂ =>
            dsimp only; rw [hz₁, hz₂, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
            exact (eB.map_adj_iff (u := b₁) (v := b₂)).symm
          | inr a₂ =>
            dsimp only; rw [hz₁, hz₂, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
            exact ⟨fun h a ha ↦ (hA (eB b₁).2.2 (eA a₂).2 ha).mp h, fun h ↦ h _ (eA a₂).2⟩
        | inr a₁ =>
          cases hz₂ : eIn z₂ with
          | inl b₂ =>
            dsimp only; rw [hz₁, hz₂, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
            exact ⟨fun h a ha ↦ (hA (eB b₂).2.2 (eA a₁).2 ha).mp h.symm,
              fun h ↦ (h _ (eA a₁).2).symm⟩
          | inr a₂ =>
            dsimp only; rw [hz₁, hz₂, SimpleGraph.LabeledGraph.plug_adj_inr_inr]
            exact (eA.map_adj_iff (u := a₁) (v := a₂)).symm
  · intro x
    change H.toLabeledGraph.label (fullEqv.symm x) =
      (contextPlug C R (contextPlug B S Ag)).toLabeledGraph.label x
    rw [hmap x, ← eOut.map_label]
    cases hx : eOut x with
    | inl c => exact (eC.map_label c).symm
    | inr z =>
      change H.toLabeledGraph.label _ = (contextPlug B S Ag).toLabeledGraph.label z
      rw [← eIn.map_label]
      cases hz : eIn z with
      | inl b => dsimp only; rw [hz]; exact (eB.map_label b).symm
      | inr a => dsimp only; rw [hz]; exact (eA.map_label a).symm

/-- Edge-deleted module decomposition isomorphism `delEdgesBetween H A (U \ A) ≅ C[B ⅋ A]_R`. -/
public noncomputable def moduleDelEdgesIso {H : Graph} {U A : Set (Fin H.card)}
    (hAU : A ⊆ U) (hU : IsModule H U) :
    GraphIso (delEdgesBetween H A (U \ A))
      (contextPlug (H.induce Uᶜ) (moduleDecompR H U) (parGraph (H.induce (U \ A)) (H.induce A)))
        := by
  let C := H.induce Uᶜ; let B := H.induce (U \ A); let Ag := H.induce A
  let R := moduleDecompR H U
  let eC := SimpleGraph.FinVertexLabeledGraph.induceIso H Uᶜ
  let eB := SimpleGraph.FinVertexLabeledGraph.induceIso H (U \ A)
  let eA := SimpleGraph.FinVertexLabeledGraph.induceIso H A
  let eqv := moduleDecompEquiv H U A hAU
  let eOut := SimpleGraph.FinVertexLabeledGraph.plugIso C R (parGraph B Ag)
  let eIn := SimpleGraph.FinVertexLabeledGraph.parIso B Ag
  let fullEqv : Fin H.card ≃ Fin (contextPlug C R (parGraph B Ag)).card :=
    eqv.trans ((Equiv.sumCongr (Equiv.refl _) eIn.toEquiv.symm).trans eOut.toEquiv.symm)
  have hmap : ∀ x, fullEqv.symm x = match eOut x with
      | .inl c => (eC c).1
      | .inr z => match eIn z with | .inl b => (eB b).1 | .inr a => (eA a).1 := fun x ↦ by
    change eqv.symm (Sum.map id eIn (eOut x)) = _
    cases h1 : eOut x with
    | inl c => rfl
    | inr z =>
      rw [Sum.map_inr]
      cases h2 : eIn z <;> (dsimp only; rw [h2]; rfl)
  have hnot_out : ∀ {u v : Fin H.card}, u ∉ U → ¬ ((u ∈ A ∧ v ∈ U \ A) ∨ (u ∈ U \ A ∧ v ∈ A)) :=
    fun hu h ↦ h.elim (fun h1 ↦ hu (hAU h1.1)) (fun h1 ↦ hu h1.1.1)
  have hnot_out' : ∀ {u v : Fin H.card}, v ∉ U → ¬ ((u ∈ A ∧ v ∈ U \ A) ∨ (u ∈ U \ A ∧ v ∈ A)) :=
    fun hv h ↦ h.elim (fun h1 ↦ hv h1.2.1) (fun h1 ↦ hv (hAU h1.2))
  refine (SimpleGraph.LabeledGraph.Iso.ofEquiv fullEqv.symm ?_ ?_).symm
  · intro x y
    change (H.graph.Adj (fullEqv.symm x) (fullEqv.symm y) ∧
        ¬ ((fullEqv.symm x ∈ A ∧ fullEqv.symm y ∈ U \ A) ∨
          (fullEqv.symm x ∈ U \ A ∧ fullEqv.symm y ∈ A))) ↔
      (contextPlug C R (parGraph B Ag)).graph.Adj x y
    rw [hmap x, hmap y, ← eOut.map_adj_iff]
    cases hx : eOut x with
    | inl c₁ =>
      cases hy : eOut y with
      | inl c₂ =>
        rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, and_iff_left (hnot_out (eC c₁).2)]
        exact (eC.map_adj_iff (u := c₁) (v := c₂)).symm
      | inr z₂ =>
        rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
        cases hz₂ : eIn z₂ with
        | inl b₂ =>
          dsimp only; rw [hz₂, and_iff_left (hnot_out (eC c₁).2)]
          exact ⟨fun h u hu ↦ (hU (eC c₁).2 (eB b₂).2.1 hu).mp h, fun h ↦ h _ (eB b₂).2.1⟩
        | inr a₂ =>
          dsimp only; rw [hz₂, and_iff_left (hnot_out (eC c₁).2)]
          exact ⟨fun h u hu ↦ (hU (eC c₁).2 (hAU (eA a₂).2) hu).mp h, fun h ↦ h _ (hAU (eA a₂).2)⟩
    | inr z₁ =>
      cases hy : eOut y with
      | inl c₂ =>
        rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
        cases hz₁ : eIn z₁ with
        | inl b₁ =>
          dsimp only; rw [hz₁, and_iff_left (hnot_out' (eC c₂).2)]
          exact ⟨fun h u hu ↦ (hU (eC c₂).2 (eB b₁).2.1 hu).mp h.symm,
            fun h ↦ (h _ (eB b₁).2.1).symm⟩
        | inr a₁ =>
          dsimp only; rw [hz₁, and_iff_left (hnot_out' (eC c₂).2)]
          exact ⟨fun h u hu ↦ (hU (eC c₂).2 (hAU (eA a₁).2) hu).mp h.symm,
            fun h ↦ (h _ (hAU (eA a₁).2)).symm⟩
      | inr z₂ =>
        rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, ← eIn.map_adj_iff]
        cases hz₁ : eIn z₁ with
        | inl b₁ =>
          cases hz₂ : eIn z₂ with
          | inl b₂ =>
            have hn : ¬ (((eB b₁).1 ∈ A ∧ (eB b₂).1 ∈ U \ A) ∨
                ((eB b₁).1 ∈ U \ A ∧ (eB b₂).1 ∈ A)) :=
              fun h ↦ h.elim (fun h1 ↦ (eB b₁).2.2 h1.1) (fun h1 ↦ (eB b₂).2.2 h1.2)
            dsimp only; rw [hz₁, hz₂, SimpleGraph.LabeledGraph.par_adj_inl, and_iff_left hn]
            exact (eB.map_adj_iff (u := b₁) (v := b₂)).symm
          | inr a₂ =>
            dsimp only; rw [hz₁, hz₂]
            exact iff_of_false (fun h ↦ h.2 (Or.inr ⟨(eB b₁).2, (eA a₂).2⟩))
              (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
        | inr a₁ =>
          cases hz₂ : eIn z₂ with
          | inl b₂ =>
            dsimp only; rw [hz₁, hz₂]
            exact iff_of_false (fun h ↦ h.2 (Or.inl ⟨(eA a₁).2, (eB b₂).2⟩))
              (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
          | inr a₂ =>
            have hn : ¬ (((eA a₁).1 ∈ A ∧ (eA a₂).1 ∈ U \ A) ∨
                ((eA a₁).1 ∈ U \ A ∧ (eA a₂).1 ∈ A)) :=
              fun h ↦ h.elim (fun h1 ↦ h1.2.2 (eA a₂).2) (fun h1 ↦ h1.1.2 (eA a₁).2)
            dsimp only; rw [hz₁, hz₂, SimpleGraph.LabeledGraph.par_adj_inr, and_iff_left hn]
            exact (eA.map_adj_iff (u := a₁) (v := a₂)).symm
  · intro x
    change H.toLabeledGraph.label (fullEqv.symm x) =
      (contextPlug C R (parGraph B Ag)).toLabeledGraph.label x
    rw [hmap x, ← eOut.map_label]
    cases hx : eOut x with
    | inl c => exact (eC.map_label c).symm
    | inr z =>
      change H.toLabeledGraph.label _ = (parGraph B Ag).toLabeledGraph.label z
      rw [← eIn.map_label]
      cases hz : eIn z with
      | inl b => dsimp only; rw [hz]; exact (eB.map_label b).symm
      | inr a => dsimp only; rw [hz]; exact (eA.map_label a).symm

/-- Disjoint union of induced subgraphs with uniform cross-adjacencies `Q` is isomorphic to
`skeletonCompose Q (fun i ↦ H.induce (fib i))`. -/
public noncomputable def disjointUnionInduceComposeIso {H : Graph} {n : ℕ}
    (Q : SimpleGraph (Fin n)) (fib : Fin n → Set (Fin H.card))
    (hdisj : ∀ i j, i ≠ j → Disjoint (fib i) (fib j))
    (hcross : ∀ i j, i ≠ j → ∀ u ∈ fib i, ∀ v ∈ fib j, H.graph.Adj u v ↔ Q.Adj i j) :
    GraphIso (H.induce (⋃ i, fib i)) (skeletonCompose Q (fun i ↦ H.induce (fib i))) := by
  classical
  let eU := SimpleGraph.FinVertexLabeledGraph.induceIso H (⋃ i, fib i)
  let eC := SimpleGraph.FinVertexLabeledGraph.composeIso Q (fun i ↦ H.induce (fib i))
  let toSig : Fin (H.induce (⋃ i, fib i)).card → (i : Fin n) × Fin (H.induce (fib i)).card :=
    fun x ↦
      let i := Classical.choose (Set.mem_iUnion.mp (eU x).2)
      let hi : (eU x).1 ∈ fib i := Classical.choose_spec (Set.mem_iUnion.mp (eU x).2)
      ⟨i, (SimpleGraph.FinVertexLabeledGraph.induceIso H (fib i)).symm ⟨(eU x).1, hi⟩⟩
  let ofSig : (i : Fin n) × Fin (H.induce (fib i)).card → Fin (H.induce (⋃ i, fib i)).card :=
    fun ⟨i, z⟩ ↦
      let eF := SimpleGraph.FinVertexLabeledGraph.induceIso H (fib i)
      eU.symm ⟨(eF z).1, Set.mem_iUnion.mpr ⟨i, (eF z).2⟩⟩
  have huniq : ∀ {i j v}, v ∈ fib i → v ∈ fib j → i = j := fun hi hj ↦
    by_contra fun hne ↦ (hdisj _ _ hne).le_bot ⟨hi, hj⟩
  let eqv : Fin (H.induce (⋃ i, fib i)).card ≃ (i : Fin n) × Fin (H.induce (fib i)).card :=
    { toFun := toSig, invFun := ofSig
      left_inv := fun x ↦ by
        dsimp only [toSig, ofSig]
        apply eU.injective; rw [eU.apply_symm_apply]; apply Subtype.ext
        rw [(SimpleGraph.FinVertexLabeledGraph.induceIso H _).apply_symm_apply]
      right_inv := fun ⟨i, z⟩ ↦ by
        dsimp only [ofSig, toSig]
        let eF := SimpleGraph.FinVertexLabeledGraph.induceIso H (fib i)
        have hmem := Classical.choose_spec (Set.mem_iUnion.mp (eU (eU.symm
          ⟨(eF z).1, Set.mem_iUnion.mpr ⟨i, (eF z).2⟩⟩)).2)
        have hval : (eU (eU.symm ⟨(eF z).1, Set.mem_iUnion.mpr ⟨i, (eF z).2⟩⟩)).1 = (eF z).1 := by
          rw [eU.apply_symm_apply]
        have hi : Classical.choose (Set.mem_iUnion.mp (eU (eU.symm
            ⟨(eF z).1, Set.mem_iUnion.mpr ⟨i, (eF z).2⟩⟩)).2) = i :=
          huniq (Eq.subst (motive := fun x ↦ x ∈ fib _) hval hmem) (eF z).2
        refine Sigma.ext hi ?_
        have hstep : ∀ (i' : Fin n) (h : i' = i) (w : Fin (H.induce (fib i')).card),
            ((SimpleGraph.FinVertexLabeledGraph.induceIso H (fib i')) w).1 = (eF z).1 →
              HEq w z := by
          rintro _ rfl w hw
          exact heq_of_eq (eF.injective (Subtype.ext hw))
        apply hstep _ hi
        dsimp only
        exact (congrArg Subtype.val
          ((SimpleGraph.FinVertexLabeledGraph.induceIso H (fib _)).apply_symm_apply _)).trans
          hval }
  refine (SimpleGraph.LabeledGraph.Iso.ofEquiv eqv.symm ?_ ?_).symm.trans eC.symm
  · rintro ⟨i₁, z₁⟩ ⟨i₂, z₂⟩
    change (H.induce (⋃ i, fib i)).graph.Adj (ofSig ⟨i₁, z₁⟩) (ofSig ⟨i₂, z₂⟩) ↔
      (Q.subst fun i ↦ (H.induce (fib i)).graph).Adj ⟨i₁, z₁⟩ ⟨i₂, z₂⟩
    dsimp only [ofSig]
    rw [← eU.map_adj_iff, eU.apply_symm_apply, eU.apply_symm_apply]
    rcases eq_or_ne i₁ i₂ with rfl | hne
    · rw [SimpleGraph.subst_adj_mk_same]
      exact (SimpleGraph.FinVertexLabeledGraph.induceIso H (fib i₁)).map_adj_iff.symm
    · rw [SimpleGraph.subst_adj_mk_of_ne hne]
      exact hcross i₁ i₂ hne _ ((SimpleGraph.FinVertexLabeledGraph.induceIso H (fib i₁)) z₁).2
        _ ((SimpleGraph.FinVertexLabeledGraph.induceIso H (fib i₂)) z₂).2
  · rintro ⟨i, z⟩
    change (H.induce (⋃ i, fib i)).toLabeledGraph.label (ofSig ⟨i, z⟩) =
      (H.induce (fib i)).toLabeledGraph.label z
    dsimp only [ofSig]
    rw [← eU.map_label, eU.apply_symm_apply]
    exact (SimpleGraph.FinVertexLabeledGraph.induceIso H (fib i)).map_label z

/-- Deleting one fiber `j ≠ i₀` from a prime module `pm` of size `M` and applying `ss↓` to
disconnect fiber `i₀` from `pm.support \ (pm.fiber j ∪ pm.fiber i₀)` only introduces bad prime
connectors of size strictly less than `M`. -/
public theorem primeModule_delEdges_minus_fiber_intro_lt {G H : Graph} {M : ℕ}
    {P : SimpleGraph (Fin M)} (pm : PrimeModule H M P) {i₀ j : Fin M} (hji : j ≠ i₀) :
    let U' : Set (Fin H.card) := pm.support \ pm.fiber j
    ∀ x ∈ ssdrBadIntro G (H.induce (U' \ pm.fiber i₀))
      (moduleDecompS H U' (pm.fiber i₀)), x < M := by
  classical
  intro U' x hx
  let B := H.induce (U' \ pm.fiber i₀)
  let S := moduleDecompS H U' (pm.fiber i₀)
  let eB := SimpleGraph.FinVertexLabeledGraph.induceIso H (U' \ pm.fiber i₀)
  obtain ⟨a₀, ha₀⟩ := pm.nonempty i₀
  have hcard1 : Fintype.card {k : Fin M // k ≠ j} = M - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp [Fintype.card_unique]
  let eq1 : Fin (M - 1) ≃ {k : Fin M // k ≠ j} := (Fintype.equivFinOfCardEq hcard1).symm
  let Q1 : SimpleGraph (Fin (M - 1)) := P.comap (fun t ↦ (eq1 t).1)
  let fib1 : Fin (M - 1) → Set (Fin H.card) := fun t ↦
    if (eq1 t).1 = i₀ then {a₀} else pm.fiber (eq1 t).1
  have hfib1_sub : ∀ t, fib1 t ⊆ pm.fiber (eq1 t).1 := fun t ↦ by
    by_cases ht : (eq1 t).1 = i₀
    · simp only [fib1, ht, ↓reduceIte]; exact Set.singleton_subset_iff.mpr ha₀
    · simp [fib1, ht]
  have hfib1_ne : ∀ t, (fib1 t).Nonempty := fun t ↦ by
    by_cases ht : (eq1 t).1 = i₀
    · simp only [fib1, ht, ↓reduceIte]; exact ⟨a₀, rfl⟩
    · simp only [fib1, ht, ↓reduceIte]; exact pm.nonempty _
  have hF1pos : ∀ t, 0 < (H.induce (fib1 t)).card := fun t ↦ by
    obtain ⟨v, hv⟩ := hfib1_ne t
    exact Fin.pos ((SimpleGraph.FinVertexLabeledGraph.induceIso H (fib1 t)).symm ⟨v, hv⟩)
  have hU1_eq : (⋃ t, fib1 t) = (U' \ pm.fiber i₀) ∪ {a₀} := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_sdiff, U', PrimeModule.support_def,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ht⟩
      by_cases hti : (eq1 t).1 = i₀
      · simp only [fib1, hti, ↓reduceIte, Set.mem_singleton_iff] at ht; exact Or.inr ht
      · simp only [fib1, hti, ↓reduceIte] at ht
        exact Or.inl ⟨⟨⟨(eq1 t).1, ht⟩, fun hvj ↦ (pm.disjoint _ _ (eq1 t).2).le_bot ⟨ht, hvj⟩⟩,
          fun hvi ↦ (pm.disjoint _ _ hti).le_bot ⟨ht, hvi⟩⟩
    · rintro (⟨⟨⟨k, hk⟩, hvj⟩, hvi⟩ | rfl)
      · have hkj : k ≠ j := fun h ↦ hvj (h ▸ hk)
        have hki : k ≠ i₀ := fun h ↦ hvi (h ▸ hk)
        refine ⟨eq1.symm ⟨k, hkj⟩, ?_⟩
        simp [fib1, hki, hk]
      · refine ⟨eq1.symm ⟨i₀, hji.symm⟩, ?_⟩
        simp [fib1]
  have ha₀_not : a₀ ∉ U' \ pm.fiber i₀ := fun h ↦ h.2 ha₀
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso B S (atomGraph litA)
  let eU1 := SimpleGraph.FinVertexLabeledGraph.induceIso H (⋃ t, fib1 t)
  let z0 : Fin (atomGraph litA).card := ⟨0, by simp⟩
  have hz_eq : ∀ z : Fin (atomGraph litA).card, z = z0 := fun z ↦
    Fin.ext (by have := z.isLt; simp [z0] at this ⊢; omega)
  let eqv1 : Fin B.card ⊕ Fin (atomGraph litA).card ≃ Fin (H.induce (⋃ t, fib1 t)).card :=
    { toFun := fun s ↦ match s with
        | .inl b => eU1.symm ⟨(eB b).1, hU1_eq.symm.subset (Or.inl (eB b).2)⟩
        | .inr _ => eU1.symm ⟨a₀, hU1_eq.symm.subset (Or.inr rfl)⟩
      invFun := fun y ↦
        if hy : (eU1 y).1 = a₀ then .inr z0
        else .inl (eB.symm ⟨(eU1 y).1, (hU1_eq.subset (eU1 y).2).resolve_right hy⟩)
      left_inv := fun s ↦ by
        rcases s with b | z
        · have hne : (eB b).1 ≠ a₀ := fun h ↦ ha₀_not (h ▸ (eB b).2)
          simp only [eU1.apply_symm_apply, hne, ↓reduceDIte, Subtype.coe_eta, eB.symm_apply_apply]
        · simp only [eU1.apply_symm_apply, ↓reduceDIte, hz_eq z]
      right_inv := fun y ↦ by
        by_cases hy : (eU1 y).1 = a₀
        · simp only [hy, ↓reduceDIte]; apply eU1.injective; rw [eU1.apply_symm_apply]
          exact Subtype.ext hy.symm
        · simp only [hy, ↓reduceDIte, eB.apply_symm_apply, Subtype.coe_eta, eU1.symm_apply_apply] }
  let eSiso1 : (contextPlug B S (atomGraph litA)).graph ≃g (H.induce (⋃ t, fib1 t)).graph :=
    ePlug.toSimpleGraphIso.trans
      { toEquiv := eqv1
        map_rel_iff' := fun {s₁ s₂} ↦ by
          change (H.induce (⋃ t, fib1 t)).graph.Adj (eqv1 s₁) (eqv1 s₂) ↔
            (B.toLabeledGraph.plug S (atomGraph litA).toLabeledGraph).graph.Adj s₁ s₂
          rw [← eU1.map_adj_iff]
          rcases s₁ with b₁ | z₁ <;> rcases s₂ with b₂ | z₂
          · simp only [eqv1, Equiv.coe_fn_mk, eU1.apply_symm_apply,
              SimpleGraph.LabeledGraph.plug_adj_inl_inl]
            exact (eB.map_adj_iff (u := b₁) (v := b₂)).symm
          · simp only [eqv1, Equiv.coe_fn_mk, eU1.apply_symm_apply,
              SimpleGraph.LabeledGraph.plug_adj_inl_inr]
            exact ⟨fun h a ha ↦ ((pm.fiber_isModule i₀) (eB b₁).2.2 ha₀ ha).mp h,
              fun h ↦ h a₀ ha₀⟩
          · simp only [eqv1, Equiv.coe_fn_mk, eU1.apply_symm_apply,
              SimpleGraph.LabeledGraph.plug_adj_inr_inl]
            exact ⟨fun h a ha ↦ ((pm.fiber_isModule i₀) (eB b₂).2.2 ha₀ ha).mp h.symm,
              fun h ↦ (h a₀ ha₀).symm⟩
          · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, hz_eq z₁, hz_eq z₂]
            simp only [eqv1, Equiv.coe_fn_mk, eU1.apply_symm_apply, SimpleGraph.irrefl] }
  have hComp1 : GraphEquiv (H.induce (⋃ t, fib1 t))
      (skeletonCompose Q1 (fun t ↦ H.induce (fib1 t))) :=
    ⟨disjointUnionInduceComposeIso Q1 fib1
      (fun t₁ t₂ hne ↦ (pm.disjoint _ _ (fun h ↦ hne (eq1.injective (Subtype.ext h)))).mono
        (hfib1_sub t₁) (hfib1_sub t₂))
      (fun t₁ t₂ hne u hu v hv ↦ pm.cross_adj _ _
        (fun h ↦ hne (eq1.injective (Subtype.ext h))) u (hfib1_sub t₁ hu) v (hfib1_sub t₂ hv))⟩
  have hcard2 : Fintype.card {t : Fin (M - 1) // (eq1 t).1 ≠ i₀} = M - 2 := by
    have h1 : Fintype.card {t : Fin (M - 1) // (eq1 t).1 = i₀} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨eq1.symm ⟨i₀, hji.symm⟩, by simp⟩,
        fun ⟨t, ht⟩ ↦ Subtype.ext (eq1.injective (Subtype.ext (by simp [ht])))⟩
    have hsum := Fintype.card_subtype_compl (fun t : Fin (M - 1) ↦ (eq1 t).1 = i₀)
    rw [Fintype.card_fin, h1] at hsum
    have := pm.hn; simpa [Nat.sub_sub] using hsum
  let eq2 : Fin (M - 2) ≃ {t : Fin (M - 1) // (eq1 t).1 ≠ i₀} :=
    (Fintype.equivFinOfCardEq hcard2).symm
  let Q2 : SimpleGraph (Fin (M - 2)) := Q1.comap (fun r ↦ (eq2 r).1)
  let fib2 : Fin (M - 2) → Set (Fin H.card) := fun r ↦ pm.fiber (eq1 (eq2 r).1).1
  have hU2_eq : (⋃ r, fib2 r) = U' \ pm.fiber i₀ := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_sdiff, U', PrimeModule.support_def, fib2]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨⟨⟨_, hr⟩, fun hvj ↦ (pm.disjoint _ _ (eq1 (eq2 r).1).2).le_bot ⟨hr, hvj⟩⟩,
        fun hvi ↦ (pm.disjoint _ _ (eq2 r).2).le_bot ⟨hr, hvi⟩⟩
    · rintro ⟨⟨⟨k, hk⟩, hvj⟩, hvi⟩
      have hkj : k ≠ j := fun h ↦ hvj (h ▸ hk)
      have hki : k ≠ i₀ := fun h ↦ hvi (h ▸ hk)
      let t := eq1.symm ⟨k, hkj⟩
      have hti : (eq1 t).1 ≠ i₀ := by simpa [t] using hki
      refine ⟨eq2.symm ⟨t, hti⟩, ?_⟩
      simpa [t] using hk
  have hComp2 : GraphEquiv B (skeletonCompose Q2 (fun r ↦ H.induce (fib2 r))) := by
    have hEqB : B = H.induce (⋃ r, fib2 r) := by simp [B, hU2_eq]
    rw [hEqB]
    exact ⟨disjointUnionInduceComposeIso Q2 fib2
      (fun r₁ r₂ hne ↦ pm.disjoint _ _ (fun h ↦ hne (eq2.injective (Subtype.ext
        (eq1.injective (Subtype.ext h))))))
      (fun r₁ r₂ hne u hu v hv ↦ pm.cross_adj _ _ (fun h ↦ hne (eq2.injective (Subtype.ext
        (eq1.injective (Subtype.ext h))))) u hu v hv)⟩
  have hbm1 : badMultiset G (contextPlug B S (atomGraph litA)) =
      badMultiset G ⟨M - 1, ⟨Q1, fun _ ↦ litA⟩⟩ + ∑ t, badMultiset G (H.induce (fib1 t)) := by
    rw [badMultiset_eq_of_simpleGraphIso G eSiso1, badMultiset_iso G hComp1,
      badMultiset_compose_all_pos G Q1 _ hF1pos]
  have hbm2 : ∑ r, badMultiset G (H.induce (fib2 r)) ≤ badMultiset G B := by
    rw [badMultiset_iso G hComp2]; exact badMultiset_sum_le_compose G Q2 _
  have hsum_eq : ∑ t, badMultiset G (H.induce (fib1 t)) =
      ∑ r, badMultiset G (H.induce (fib2 r)) := by
    let t₀ : Fin (M - 1) := eq1.symm ⟨i₀, hji.symm⟩
    have ht₀ : (eq1 t₀).1 = i₀ := by simp [t₀]
    have h0 : badMultiset G (H.induce (fib1 t₀)) = 0 := by
      rw [badMultiset_eq_zero_iff]
      intro r R hr hR
      obtain ⟨f⟩ := hR.nonempty_embedding
      have hle := Fintype.card_le_of_injective f f.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      have hc : (H.induce (fib1 t₀)).card = 1 := by
        have hEqv := (SimpleGraph.FinVertexLabeledGraph.induceIso H (fib1 t₀)).toEquiv
        have hc' := Fintype.card_congr hEqv
        rw [Fintype.card_fin] at hc'
        have h1 : Fintype.card {v : Fin H.card // v ∈ fib1 t₀} = 1 := by
          simp [fib1, ht₀]
        exact hc'.trans h1
      change r ≤ (H.induce (fib1 t₀)).card at hle
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀), h0, zero_add]
    refine Finset.sum_nbij'
      (fun t ↦ if ht : (eq1 t).1 = i₀ then ⟨0, by have := pm.hn; omega⟩ else eq2.symm ⟨t, ht⟩)
      (fun r ↦ (eq2 r).1) (fun _ _ ↦ Finset.mem_univ _)
      (fun r _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ (eq2 r).2 (h ▸ ht₀), Finset.mem_univ _⟩)
      (fun t ht ↦ by
        have hne : (eq1 t).1 ≠ i₀ := fun h ↦
          (Finset.mem_erase.mp ht).1 (eq1.injective (Subtype.ext (h.trans ht₀.symm)))
        simp [hne])
      (fun r _ ↦ by simp [(eq2 r).2])
      (fun t ht ↦ by
        have hne : (eq1 t).1 ≠ i₀ := fun h ↦
          (Finset.mem_erase.mp ht).1 (eq1.injective (Subtype.ext (h.trans ht₀.symm)))
        simp [fib1, fib2, hne])
  have hle_ms : ssdrBadIntro G B S ≤ badMultiset G ⟨M - 1, ⟨Q1, fun _ ↦ litA⟩⟩ := by
    rw [ssdrBadIntro_def, Multiset.sub_le_iff_le_add, hbm1, hsum_eq]
    exact add_le_add_right hbm2 _
  have hle := badMultiset_mem_le_card G ⟨M - 1, ⟨Q1, fun _ ↦ litA⟩⟩ (Multiset.mem_of_le hle_ms hx)
  change x ≤ M - 1 at hle; have := pm.hn; omega

end

end Papers.arxiv_2012_01102
