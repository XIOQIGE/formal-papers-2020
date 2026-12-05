module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Kim, "On $k$-rainbow domination in
   middle graphs", arXiv:2011.08635 (v1), https://arxiv.org/abs/2011.08635v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08635.Defs

/-!
# Vertex-Deletion Bounds for Middle k-Rainbow Domination (`arXiv:2011.08635v1`, Section 2)

This module formalizes Theorem (`thm:del-vertex`) of Kijung Kim's paper *"On $k$-rainbow
domination in middle graphs"* (`arXiv:2011.08635v1`) inside `namespace Papers.arxiv_2011_08635`:

$$\gamma_{rk}^\star(G) - \min\{\Delta(G) + 1, k\} \le \gamma_{rk}^\star(G - v)
  \le \gamma_{rk}^\star(G)$$
for every finite simple graph $G$ and vertex $v \in V(G)$.

## Main declarations

- `Papers.arxiv_2011_08635.middleRainbowDomNumber_induce_compl_bounds`

## Source correspondence

- `main.tex` (`arXiv:2011.08635v1`), Section 2 (lines 259–277).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08635

open SimpleGraph Finset

section VertexDeletion

private lemma sym2_eq_of_mem {V : Type*} {a b : V} (hab : a ≠ b) {s : Sym2 V}
    (ha : a ∈ s) (hb : b ∈ s) : s = s(a, b) := by
  induction s using Sym2.ind with | _ x y =>
  simp only [Sym2.mem_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hab

/-- Vertex deletion (`thm:del-vertex`): for any graph `G` and `v : V`,
`γ_{rk}^\star(G) - min (G.maxDegree + 1) k ≤ γ_{rk}^\star(G - v) ≤ γ_{rk}^\star(G)`. -/
theorem middleRainbowDomNumber_induce_compl_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] (v : V) (k : ℕ)
    [Fintype ({v}ᶜ : Set V)] [Fintype (G.induce ({v}ᶜ : Set V)).edgeSet] :
    middleRainbowDomNumber G k - min (G.maxDegree + 1) k ≤
        middleRainbowDomNumber (G.induce ({v}ᶜ : Set V)) k ∧
      middleRainbowDomNumber (G.induce ({v}ᶜ : Set V)) k ≤ middleRainbowDomNumber G k := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  have hne_of : ∀ w : ({v}ᶜ : Set V), w.1 ≠ v := fun w ↦ Set.mem_compl_singleton_iff.mp w.2
  let liftEdge : H.edgeSet → G.edgeSet := fun e ↦
    ⟨e.1.map Subtype.val, by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      exact hs⟩
  have hlift_inj : Function.Injective liftEdge := fun ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ heq ↦ by
    have hval : s₁.map Subtype.val = s₂.map Subtype.val := congrArg Subtype.val heq
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective hval)
  let edgeImg : Finset G.edgeSet := Finset.univ.image liftEdge
  have hmem_edgeImg : ∀ e : G.edgeSet, e ∈ edgeImg ↔ v ∉ (e : Sym2 V) := by
    intro e
    constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨e', -, rfl⟩
      rcases e' with ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      simp only [liftEdge, Sym2.map_mk, Sym2.mem_iff, not_or]
      exact ⟨(hne_of a).symm, (hne_of b).symm⟩
    · intro hv_not
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      simp only [Sym2.mem_iff, not_or] at hv_not
      refine Finset.mem_image.mpr
        ⟨⟨s(⟨a, Set.mem_compl_singleton_iff.mpr fun h ↦ hv_not.1 h.symm⟩,
            ⟨b, Set.mem_compl_singleton_iff.mpr fun h ↦ hv_not.2 h.symm⟩), hs⟩,
          Finset.mem_univ _, rfl⟩
  let invEdge : ∀ e : G.edgeSet, v ∉ (e : Sym2 V) → H.edgeSet := fun e hv ↦
    ⟨s(⟨e.1.out.1, fun h ↦ hv (h ▸ Sym2.out_fst_mem _)⟩,
       ⟨e.1.out.2, fun h ↦ hv (h ▸ Sym2.out_snd_mem _)⟩), by
      change G.Adj e.1.out.1 e.1.out.2
      rw [← G.mem_edgeSet, Sym2.mk_fst_out_snd_out]
      exact e.2⟩
  have hlift_invEdge : ∀ (e : G.edgeSet) (hv : v ∉ (e : Sym2 V)),
      liftEdge (invEdge e hv) = e := fun e hv ↦ by
    apply Subtype.ext
    change s(e.1.out.1, e.1.out.2) = e.1
    exact Sym2.mk_fst_out_snd_out e.1
  have hmem_liftEdge : ∀ (e : H.edgeSet) (w : ({v}ᶜ : Set V)),
      w.1 ∈ (liftEdge e : Sym2 V) ↔ w ∈ (e : Sym2 _) := by
    intro e w
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    simp only [liftEdge, Sym2.map_mk, Sym2.mem_iff, Subtype.ext_iff]
  have hmem_invEdge : ∀ (e : G.edgeSet) (hv : v ∉ (e : Sym2 V)) (w : ({v}ᶜ : Set V)),
      w ∈ (invEdge e hv : Sym2 _) ↔ w.1 ∈ (e : Sym2 V) := fun e hv w ↦ by
    rw [← hmem_liftEdge, hlift_invEdge]
  constructor
  · by_cases hk : k = 0
    · subst hk; simp
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
      obtain ⟨f, hf, hw⟩ := exists_isMiddleRainbowDomFun_weight_eq H k
      have h_le_k : middleRainbowDomNumber G k ≤ middleRainbowDomWeight f + k := by
        let g : V ⊕ G.edgeSet → Finset (Fin k) := fun
          | Sum.inl w =>
            if hwv : w = v then Finset.univ
            else f (Sum.inl ⟨w, hwv⟩)
          | Sum.inr e =>
            if hev : v ∈ (e : Sym2 V) then ∅
            else f (Sum.inr (invEdge e hev))
        have hg : IsMiddleRainbowDomFun G k g := by
          rw [isMiddleRainbowDomFun_iff]
          refine ⟨fun w hgw c ↦ ?_, fun e hge c ↦ ?_⟩
          · by_cases hwv : w = v
            · subst hwv
              simp only [g, ↓reduceDIte] at hgw
              exact absurd hgw hne_fin.ne_empty
            · simp only [g, hwv, ↓reduceDIte] at hgw
              obtain ⟨e', hwe', hce'⟩ :=
                (isMiddleRainbowDomFun_iff H k f).mp hf |>.1 ⟨w, hwv⟩ hgw c
              have hv_not : v ∉ (liftEdge e' : Sym2 V) :=
                (hmem_edgeImg _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              have heq : invEdge (liftEdge e') hv_not = e' := hlift_inj (hlift_invEdge _ _)
              refine ⟨liftEdge e', (hmem_liftEdge e' ⟨w, hwv⟩).mpr hwe', ?_⟩
              simpa [g, hv_not, heq] using hce'
          · by_cases hev : v ∈ (e : Sym2 V)
            · exact Or.inl ⟨v, hev, by simp [g]⟩
            · simp only [g, hev, ↓reduceDIte] at hge
              rcases (isMiddleRainbowDomFun_iff H k f).mp hf |>.2 (invEdge e hev) hge c with
                ⟨w, hwe, hcw⟩ | ⟨e', hne', ⟨w, hwe, hwe'⟩, hce'⟩
              · exact Or.inl ⟨w.1, (hmem_invEdge e hev w).mp hwe, by
                  simpa [g, hne_of w] using hcw⟩
              · have hv_not : v ∉ (liftEdge e' : Sym2 V) :=
                  (hmem_edgeImg _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
                have heq : invEdge (liftEdge e') hv_not = e' := hlift_inj (hlift_invEdge _ _)
                refine Or.inr ⟨liftEdge e', fun heq' ↦ hne' (hlift_inj (heq' ▸
                  (hlift_invEdge e hev).symm)),
                  ⟨w.1, (hmem_invEdge e hev w).mp hwe, (hmem_liftEdge e' w).mpr hwe'⟩, ?_⟩
                simpa [g, hv_not, heq] using hce'
        have hwg : middleRainbowDomWeight g = middleRainbowDomWeight f + k := by
          rw [middleRainbowDomWeight_eq_add, middleRainbowDomWeight_eq_add]
          have hv_split : ∑ w : V, (g (Sum.inl w)).card =
              k + ∑ w : ({v}ᶜ : Set V), (f (Sum.inl w)).card := by
            rw [← Finset.add_sum_erase Finset.univ (fun w ↦ (g (Sum.inl w)).card)
              (Finset.mem_univ v)]
            have hgv : (g (Sum.inl v)).card = k := by simp [g]
            rw [hgv]
            congr 1
            rw [← Finset.sum_coe_sort (Finset.univ.erase v)]
            let eqvV : ({v}ᶜ : Set V) ≃ (Finset.univ.erase v : Finset V) :=
              { toFun := fun w ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩⟩
                invFun := fun w ↦ ⟨w.1, (Finset.mem_erase.mp w.2).1⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            refine (Fintype.sum_equiv eqvV
              (fun w ↦ (f (Sum.inl w)).card) (fun w ↦ (g (Sum.inl w.1)).card) fun w ↦ ?_).symm
            have hwv : w.1 ≠ v := hne_of w
            simp [eqvV, g, hwv]
          have he_split : ∑ e : G.edgeSet, (g (Sum.inr e)).card =
              ∑ e : H.edgeSet, (f (Sum.inr e)).card := by
            rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G.edgeSet))
              (p := fun e ↦ v ∈ (e : Sym2 V))]
            have h0 : ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)),
                (g (Sum.inr e)).card = 0 := by
              refine Finset.sum_eq_zero fun e he ↦ ?_
              have hmem := (Finset.mem_filter.mp he).2
              simp [g, hmem]
            rw [h0, zero_add, ← Finset.sum_coe_sort
              (Finset.univ.filter fun e : G.edgeSet ↦ ¬ v ∈ (e : Sym2 V))]
            let eqvE : H.edgeSet ≃
                (Finset.univ.filter fun e : G.edgeSet ↦ ¬ v ∈ (e : Sym2 V)) :=
              { toFun := fun e ↦ ⟨liftEdge e, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (hmem_edgeImg _).mp
                    (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩⟩
                invFun := fun e ↦ invEdge e.1 (Finset.mem_filter.mp e.2).2
                left_inv := fun e ↦ hlift_inj (hlift_invEdge _ _)
                right_inv := fun e ↦ Subtype.ext (hlift_invEdge _ _) }
            refine (Fintype.sum_equiv eqvE (fun e ↦ (f (Sum.inr e)).card)
              (fun e ↦ (g (Sum.inr e.1)).card) fun e ↦ ?_).symm
            have hnot : v ∉ (liftEdge e : Sym2 V) :=
              (hmem_edgeImg _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have heq : invEdge (liftEdge e) hnot = e := hlift_inj (hlift_invEdge _ _)
            simp [eqvE, g, hnot, heq]
          rw [hv_split, he_split]
          omega
        exact (middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg).trans_eq hwg
      have h_le_deg : middleRainbowDomNumber G k ≤
          middleRainbowDomWeight f + (G.maxDegree + 1) := by
        let c₀ : Fin k := ⟨0, hkpos⟩
        let g : V ⊕ G.edgeSet → Finset (Fin k) := fun
          | Sum.inl w => if hwv : w = v then {c₀} else f (Sum.inl ⟨w, hwv⟩)
          | Sum.inr e => if hev : v ∈ (e : Sym2 V) then {c₀} else f (Sum.inr (invEdge e hev))
        have hg : IsMiddleRainbowDomFun G k g := by
          rw [isMiddleRainbowDomFun_iff]
          refine ⟨fun w hgw c ↦ ?_, fun e hge c ↦ ?_⟩
          · by_cases hwv : w = v
            · subst hwv
              simp only [g, ↓reduceDIte] at hgw
              exact absurd hgw (Finset.singleton_ne_empty c₀)
            · simp only [g, hwv, ↓reduceDIte] at hgw
              obtain ⟨e', hwe', hce'⟩ :=
                (isMiddleRainbowDomFun_iff H k f).mp hf |>.1 ⟨w, hwv⟩ hgw c
              have hv_not : v ∉ (liftEdge e' : Sym2 V) :=
                (hmem_edgeImg _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              have heq : invEdge (liftEdge e') hv_not = e' := hlift_inj (hlift_invEdge _ _)
              refine ⟨liftEdge e', (hmem_liftEdge e' ⟨w, hwv⟩).mpr hwe', ?_⟩
              simpa [g, hv_not, heq] using hce'
          · by_cases hev : v ∈ (e : Sym2 V)
            · simp only [g, hev, ↓reduceDIte] at hge
              exact absurd hge (Finset.singleton_ne_empty c₀)
            · simp only [g, hev, ↓reduceDIte] at hge
              rcases (isMiddleRainbowDomFun_iff H k f).mp hf |>.2 (invEdge e hev) hge c with
                ⟨w, hwe, hcw⟩ | ⟨e', hne', ⟨w, hwe, hwe'⟩, hce'⟩
              · exact Or.inl ⟨w.1, (hmem_invEdge e hev w).mp hwe, by
                  simpa [g, hne_of w] using hcw⟩
              · have hv_not : v ∉ (liftEdge e' : Sym2 V) :=
                  (hmem_edgeImg _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
                have heq : invEdge (liftEdge e') hv_not = e' := hlift_inj (hlift_invEdge _ _)
                refine Or.inr ⟨liftEdge e', fun heq' ↦ hne' (hlift_inj (heq' ▸
                  (hlift_invEdge e hev).symm)),
                  ⟨w.1, (hmem_invEdge e hev w).mp hwe, (hmem_liftEdge e' w).mpr hwe'⟩, ?_⟩
                simpa [g, hv_not, heq] using hce'
        have hwg : middleRainbowDomWeight g = middleRainbowDomWeight f + (G.degree v + 1) := by
          rw [middleRainbowDomWeight_eq_add, middleRainbowDomWeight_eq_add]
          have hv_split : ∑ w : V, (g (Sum.inl w)).card =
              1 + ∑ w : ({v}ᶜ : Set V), (f (Sum.inl w)).card := by
            rw [← Finset.add_sum_erase Finset.univ (fun w ↦ (g (Sum.inl w)).card)
              (Finset.mem_univ v)]
            have hgv : (g (Sum.inl v)).card = 1 := by simp [g]
            rw [hgv]
            congr 1
            rw [← Finset.sum_coe_sort (Finset.univ.erase v)]
            let eqvV : ({v}ᶜ : Set V) ≃ (Finset.univ.erase v : Finset V) :=
              { toFun := fun w ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩⟩
                invFun := fun w ↦ ⟨w.1, (Finset.mem_erase.mp w.2).1⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            refine (Fintype.sum_equiv eqvV
              (fun w ↦ (f (Sum.inl w)).card) (fun w ↦ (g (Sum.inl w.1)).card) fun w ↦ ?_).symm
            have hwv : w.1 ≠ v := hne_of w
            simp [eqvV, g, hwv]
          have hinc_card : (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).card =
              G.degree v := by
            rw [← G.card_incidenceSet_eq_degree v]
            let eqvI : (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) ≃
                G.incidenceSet v :=
              { toFun := fun e ↦ ⟨e.1.1, e.1.2, (Finset.mem_filter.mp e.2).2⟩
                invFun := fun e ↦ ⟨⟨e.1, G.incidenceSet_subset v e.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2⟩⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            rw [← Fintype.card_coe (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V))]
            exact Fintype.card_congr eqvI
          have he_split : ∑ e : G.edgeSet, (g (Sum.inr e)).card =
              G.degree v + ∑ e : H.edgeSet, (f (Sum.inr e)).card := by
            rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G.edgeSet))
              (p := fun e ↦ v ∈ (e : Sym2 V))]
            have h1 : ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)),
                (g (Sum.inr e)).card = G.degree v := by
              calc
                ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)),
                    (g (Sum.inr e)).card
                    = ∑ _e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), 1 := by
                        refine Finset.sum_congr rfl fun e he ↦ ?_
                        have hmem := (Finset.mem_filter.mp he).2
                        simp [g, hmem]
                _ = G.degree v := by simp [hinc_card]
            rw [h1, ← Finset.sum_coe_sort
              (Finset.univ.filter fun e : G.edgeSet ↦ ¬ v ∈ (e : Sym2 V))]
            congr 1
            let eqvE : H.edgeSet ≃
                (Finset.univ.filter fun e : G.edgeSet ↦ ¬ v ∈ (e : Sym2 V)) :=
              { toFun := fun e ↦ ⟨liftEdge e, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (hmem_edgeImg _).mp
                    (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩⟩
                invFun := fun e ↦ invEdge e.1 (Finset.mem_filter.mp e.2).2
                left_inv := fun e ↦ hlift_inj (hlift_invEdge _ _)
                right_inv := fun e ↦ Subtype.ext (hlift_invEdge _ _) }
            refine (Fintype.sum_equiv eqvE (fun e ↦ (f (Sum.inr e)).card)
              (fun e ↦ (g (Sum.inr e.1)).card) fun e ↦ ?_).symm
            have hnot : v ∉ (liftEdge e : Sym2 V) :=
              (hmem_edgeImg _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have heq : invEdge (liftEdge e) hnot = e := hlift_inj (hlift_invEdge _ _)
            simp [eqvE, g, hnot, heq]
          rw [hv_split, he_split]
          omega
        have hdeg_le : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
        exact ((middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg).trans_eq hwg).trans
          (by omega)
      rw [hw] at h_le_k h_le_deg
      dsimp only [H] at h_le_k h_le_deg
      omega
  · obtain ⟨f, hf, hw⟩ := exists_isMiddleRainbowDomFun_weight_eq G k
    let h : ({v}ᶜ : Set V) ⊕ H.edgeSet → Finset (Fin k) := fun
      | Sum.inl w =>
        if hadj : G.Adj v w.1 then f (Sum.inl w.1) ∪ f (Sum.inr ⟨s(v, w.1), hadj⟩)
        else f (Sum.inl w.1)
      | Sum.inr e => f (Sum.inr (liftEdge e))
    have hh : IsMiddleRainbowDomFun H k h := by
      rw [isMiddleRainbowDomFun_iff]
      refine ⟨fun w hhw c ↦ ?_, fun e hhe c ↦ ?_⟩
      · have hfw0 : f (Sum.inl w.1) = ∅ := by
          by_cases hadj : G.Adj v w.1
          · simp only [h, hadj, ↓reduceDIte, Finset.union_eq_empty] at hhw
            exact hhw.1
          · simp only [h, hadj, ↓reduceDIte] at hhw
            exact hhw
        have hinc0 : ∀ hadj : G.Adj v w.1, f (Sum.inr ⟨s(v, w.1), hadj⟩) = ∅ := fun hadj ↦ by
          simp only [h, hadj, ↓reduceDIte, Finset.union_eq_empty] at hhw
          exact hhw.2
        obtain ⟨e', hw_e', hc_e'⟩ := (isMiddleRainbowDomFun_iff G k f).mp hf |>.1 w.1 hfw0 c
        have hv_not : v ∉ (e' : Sym2 V) := by
          intro hve'
          have hadj : G.Adj v w.1 := by
            have hne : v ≠ w.1 := (hne_of w).symm
            rcases e' with ⟨s, hs⟩
            induction s using Sym2.ind with | _ a b =>
            simp only [Sym2.mem_iff] at hve' hw_e'
            rcases hve' with hva | hvb <;> rcases hw_e' with hwa | hwb
            · exact absurd (hva.trans hwa.symm) hne
            · rw [← hva, ← hwb] at hs; exact hs
            · rw [← hvb, ← hwa] at hs; exact hs.symm
            · exact absurd (hvb.trans hwb.symm) hne
          have heq : e' = ⟨s(v, w.1), hadj⟩ :=
            Subtype.ext (sym2_eq_of_mem (hne_of w).symm hve' hw_e')
          rw [heq, hinc0 hadj] at hc_e'
          exact Finset.notMem_empty c hc_e'
        refine ⟨invEdge e' hv_not, (hmem_invEdge e' hv_not w).mpr hw_e', ?_⟩
        simpa [h, hlift_invEdge e' hv_not] using hc_e'
      · simp only [h] at hhe
        rcases (isMiddleRainbowDomFun_iff G k f).mp hf |>.2 (liftEdge e) hhe c with
          ⟨w, hw_lift, hcw⟩ | ⟨e', hne', ⟨w, hw_lift, hw_e'⟩, hce'⟩
        · have hv_not : v ∉ (liftEdge e : Sym2 V) :=
            (hmem_edgeImg _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hw_compl : w ∈ ({v}ᶜ : Set V) := fun heq ↦ hv_not (heq ▸ hw_lift)
          refine Or.inl ⟨⟨w, hw_compl⟩, (hmem_liftEdge e ⟨w, hw_compl⟩).mp hw_lift, ?_⟩
          by_cases hadj : G.Adj v w
          · simp [h, hadj, hcw]
          · simp [h, hadj, hcw]
        · have hv_not : v ∉ (liftEdge e : Sym2 V) :=
            (hmem_edgeImg _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hw_compl : w ∈ ({v}ᶜ : Set V) := fun heq ↦ hv_not (heq ▸ hw_lift)
          by_cases hv_e' : v ∈ (e' : Sym2 V)
          · have hadj : G.Adj v w := by
              have hne : v ≠ w := Set.mem_compl_singleton_iff.mp hw_compl |>.symm
              rcases e' with ⟨s, hs⟩
              induction s using Sym2.ind with | _ a b =>
              simp only [Sym2.mem_iff] at hv_e' hw_e'
              rcases hv_e' with hva | hvb <;> rcases hw_e' with hwa | hwb
              · exact absurd (hva.trans hwa.symm) hne
              · rw [← hva, ← hwb] at hs; exact hs
              · rw [← hvb, ← hwa] at hs; exact hs.symm
              · exact absurd (hvb.trans hwb.symm) hne
            have heq : e' = ⟨s(v, w), hadj⟩ := Subtype.ext
              (sym2_eq_of_mem (Set.mem_compl_singleton_iff.mp hw_compl).symm hv_e' hw_e')
            refine Or.inl ⟨⟨w, hw_compl⟩, (hmem_liftEdge e ⟨w, hw_compl⟩).mp hw_lift, ?_⟩
            simp [h, hadj, heq ▸ hce']
          · refine Or.inr ⟨invEdge e' hv_e', fun heq ↦ hne' (by
              have := congrArg liftEdge heq
              rwa [hlift_invEdge] at this),
              ⟨⟨w, hw_compl⟩, (hmem_liftEdge e ⟨w, hw_compl⟩).mp hw_lift,
                (hmem_invEdge e' hv_e' ⟨w, hw_compl⟩).mpr hw_e'⟩, ?_⟩
            simpa [h, hlift_invEdge e' hv_e'] using hce'
    have hwh : middleRainbowDomWeight h ≤ middleRainbowDomWeight f := by
      rw [middleRainbowDomWeight_eq_add, middleRainbowDomWeight_eq_add]
      have hv_bound : ∑ w : ({v}ᶜ : Set V), (h (Sum.inl w)).card ≤
          ∑ w : ({v}ᶜ : Set V), (f (Sum.inl w.1)).card +
          ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)),
            (f (Sum.inr e)).card := by
        have hle_sum : ∑ w : ({v}ᶜ : Set V), (h (Sum.inl w)).card ≤
            ∑ w : ({v}ᶜ : Set V),
              ((f (Sum.inl w.1)).card +
                if hadj : G.Adj v w.1 then (f (Sum.inr ⟨s(v, w.1), hadj⟩)).card else 0) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          by_cases hadj : G.Adj v w.1
          · simp only [h, hadj, ↓reduceDIte]
            exact Finset.card_union_le _ _
          · simp [h, hadj]
        have hinc_eq : ∑ w : ({v}ᶜ : Set V),
              (if hadj : G.Adj v w.1 then (f (Sum.inr ⟨s(v, w.1), hadj⟩)).card else 0) =
            ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)),
              (f (Sum.inr e)).card := by
          let φ : ({v}ᶜ : Set V) → ℕ := fun w ↦
            if hadj : G.Adj v w.1 then (f (Sum.inr ⟨s(v, w.1), hadj⟩)).card else 0
          change ∑ w : ({v}ᶜ : Set V), φ w = _
          rw [← Finset.sum_filter_add_sum_filter_not
            (s := (Finset.univ : Finset ({v}ᶜ : Set V))) (p := fun w ↦ G.Adj v w.1)]
          have h0 : ∑ w ∈ Finset.univ.filter (fun w : ({v}ᶜ : Set V) ↦ ¬ G.Adj v w.1),
              φ w = 0 := by
            refine Finset.sum_eq_zero fun w hw ↦ ?_
            have hna : ¬ G.Adj v w.1 := (Finset.mem_filter.mp hw).2
            simp [φ, hna]
          rw [h0, add_zero,
            ← Finset.sum_coe_sort (Finset.univ.filter fun w : ({v}ᶜ : Set V) ↦ G.Adj v w.1),
            ← Finset.sum_coe_sort (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V))]
          let eqvInc :
              (Finset.univ.filter fun w : ({v}ᶜ : Set V) ↦ G.Adj v w.1) ≃
              (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) :=
            { toFun := fun w ↦ ⟨⟨s(v, w.1.1), (Finset.mem_filter.mp w.2).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
              invFun := fun e ↦
                let he : v ∈ (e.1 : Sym2 V) := (Finset.mem_filter.mp e.2).2
                let u := Sym2.Mem.other he
                have heq : s(v, u) = e.1.1 := Sym2.other_spec he
                have hadj : G.Adj v u := G.mem_edgeSet.mp (heq.symm ▸ e.1.2)
                ⟨⟨u, (G.ne_of_adj hadj).symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
              left_inv := fun w ↦ by
                ext1
                ext1
                have hadj : G.Adj v w.1.1 := (Finset.mem_filter.mp w.2).2
                have hne : v ≠ w.1.1 := G.ne_of_adj hadj
                have hmem : v ∈ s(v, w.1.1) := by simp
                have heq : s(v, Sym2.Mem.other hmem) = s(v, w.1.1) := Sym2.other_spec hmem
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact h2
                · exact absurd h1 hne
              right_inv := fun e ↦ by
                ext1
                ext1
                exact Sym2.other_spec (Finset.mem_filter.mp e.2).2 }
          refine Fintype.sum_equiv eqvInc _ _ fun w ↦ ?_
          have hadj : G.Adj v w.1.1 := (Finset.mem_filter.mp w.2).2
          simp [φ, eqvInc, hadj]
        rw [Finset.sum_add_distrib, hinc_eq] at hle_sum
        exact hle_sum
      have hv_orig : ∑ w : ({v}ᶜ : Set V), (f (Sum.inl w.1)).card ≤
          ∑ w : V, (f (Sum.inl w)).card := by
        rw [← Finset.add_sum_erase Finset.univ (fun w ↦ (f (Sum.inl w)).card)
          (Finset.mem_univ v), ← Finset.sum_coe_sort (Finset.univ.erase v)]
        let eqvV : ({v}ᶜ : Set V) ≃ (Finset.univ.erase v : Finset V) :=
          { toFun := fun w ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩⟩
            invFun := fun w ↦ ⟨w.1, (Finset.mem_erase.mp w.2).1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hsum_eq : ∑ w : ({v}ᶜ : Set V), (f (Sum.inl w.1)).card =
            ∑ w : (Finset.univ.erase v : Finset V), (f (Sum.inl w.1)).card :=
          Fintype.sum_equiv eqvV (fun w ↦ (f (Sum.inl w.1)).card)
            (fun w ↦ (f (Sum.inl w.1)).card) fun _ ↦ rfl
        rw [hsum_eq]
        omega
      have he_bound : ∑ e : H.edgeSet, (h (Sum.inr e)).card =
          ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ¬ v ∈ (e : Sym2 V)),
            (f (Sum.inr e)).card := by
        rw [← Finset.sum_coe_sort
          (Finset.univ.filter fun e : G.edgeSet ↦ ¬ v ∈ (e : Sym2 V))]
        let eqvE : H.edgeSet ≃
            (Finset.univ.filter fun e : G.edgeSet ↦ ¬ v ∈ (e : Sym2 V)) :=
          { toFun := fun e ↦ ⟨liftEdge e, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (hmem_edgeImg _).mp
                (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩⟩
            invFun := fun e ↦ invEdge e.1 (Finset.mem_filter.mp e.2).2
            left_inv := fun e ↦ hlift_inj (hlift_invEdge _ _)
            right_inv := fun e ↦ Subtype.ext (hlift_invEdge _ _) }
        exact Fintype.sum_equiv eqvE _ _ fun e ↦ rfl
      have he_split := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset G.edgeSet)) (p := fun e ↦ v ∈ (e : Sym2 V))
        (f := fun e ↦ (f (Sum.inr e)).card)
      omega
    exact (middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hh).trans (hwh.trans_eq hw)

end VertexDeletion

end Papers.arxiv_2011_08635

end
