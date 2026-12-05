module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Gaar, Daniel Krenn, "A
   characterization of graphs with regular distance-$2$ graphs", arXiv:2005.14121 (v6),
   https://arxiv.org/abs/2005.14121, DOI: https://doi.org/10.1016/j.dam.2022.09.020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2005_14121.Defs

import Mathlib.Data.List.OfFn
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.NatCard
import Papers.arxiv_2005_14121.MaxDegreeOne
import Papers.arxiv_2005_14121.OneRegular
import Papers.arxiv_2005_14121.TwoRegularCounting

/-!
# Disconnected Unlabeled Enumeration, Euler Transform, and Sequence Tables

Component-multiset decompositions, general Euler-transform identities, and exact sequence-table
verifications for unlabeled not-necessarily-connected graphs across Sections 3.1–3.4, formalized
under standard Lean axioms inside `namespace Papers.arxiv_2005_14121`:

1. **Component-multiset bijections (`unlabeledMetamourRegularEquivComponentMultiset`,
   `unlabeledAtMostOneMetamourEquivComponentMultiset`)**: every unlabeled graph satisfying a
   connected-component-hereditary property is determined up to isomorphism by its multiset of
   unlabeled connected components.
2. **Euler transform (`eulerTransformAux`, `eulerTransform`)**: general identities
   `countMetamourRegular_eq_eulerTransform` ($m'_{=k}(n)$),
   `countMetamourRegular_one_two_mul_eq_eulerTransform` ($m'_{=1}(2n)$ from $m_{=1}(2m)$), and
   `countAtMostOneMetamour_eq_eulerTransform` ($m'_{\le 1}(n)$ from $m_{\le 1}(m)$), plus the
   order-$5$ component lower bound for $k = 2$.
3. **Exact display tables**: verified values for $m'_{=0}(n)$ ($1 \le n \le 15$),
   $m'_{=1}(2n)$ ($1 \le n \le 18$), $m'_{\le 1}(n)$ ($1 \le n \le 13$), and $m'_{=2}(n)$
   ($1 \le n \le 18$).

## Main declarations

- `Papers.arxiv_2005_14121.unlabeledMetamourRegularEquivComponentMultiset`,
  `Papers.arxiv_2005_14121.unlabeledAtMostOneMetamourEquivComponentMultiset`,
  `Papers.arxiv_2005_14121.five_le_fst_of_mem_two_componentMultiset`
- `Papers.arxiv_2005_14121.eulerTransformAux`,
  `Papers.arxiv_2005_14121.eulerTransform`,
  `Papers.arxiv_2005_14121.countMetamourRegular_eq_eulerTransform`,
  `Papers.arxiv_2005_14121.countMetamourRegular_one_two_mul_eq_eulerTransform`,
  `Papers.arxiv_2005_14121.countAtMostOneMetamour_eq_eulerTransform`
- `Papers.arxiv_2005_14121.countMetamourRegular_zero_table`,
  `Papers.arxiv_2005_14121.countMetamourRegular_one_two_mul_table`,
  `Papers.arxiv_2005_14121.countAtMostOneMetamour_table`,
  `Papers.arxiv_2005_14121.countMetamourRegular_two_zero`,
  `Papers.arxiv_2005_14121.countMetamourRegular_two_of_one_le_of_le_four`,
  `Papers.arxiv_2005_14121.countMetamourRegular_two_table`

## Source correspondence

Sections 3.1 (`cor:0mmr-counting`), 3.2 (`cor:1mmr-counting`), 3.3 (`cor:max1mm-counting`),
3.4 (`cor:2mmr:counting`, `metamour-graphs.tex` L1672–1712), and Section 9.3
(`metamour-graphs.tex` L6258–6262) of Gaar–Krenn (`arXiv:2005.14121v6`):
- $m'_{=0}(n)$ table (`countMetamourRegular_zero_table`),
- $m'_{=1}(2n)$ compressed Euler transform and table
  (`countMetamourRegular_one_two_mul_eq_eulerTransform`, `countMetamourRegular_one_two_mul_table`),
- $m'_{\le 1}(n)$ Euler transform and table (`countAtMostOneMetamour_eq_eulerTransform`,
  `countAtMostOneMetamour_table`), and
- Euler-transform table for $m'_{=2}(n)$ (`unlabeledMetamourRegularEquivComponentMultiset`,
  `countMetamourRegular_eq_eulerTransform`, `countMetamourRegular_two_table`).

## Formalization notes

At `metamour-graphs.tex:1404–1405`, the prose describes $m'_{\le 1}(n)$ as the number of unlabeled
not-necessarily-connected graphs with "maximum metamour-degree $1$" (using the subscript
$m'_{\le 1}(n)$ and listing $m'_{\le 1}(1) = 1$, $m'_{\le 1}(2) = 2$, matching graphs in which
every vertex has at most one metamour, as in `cor:max1mm-counting` and `cor:max1mm-complement`).
Formalizing `countAtMostOneMetamour` using `g.AtMostOneMetamour` reproduces the exact Euler
transform of $m_{\le 1}$ and all $13$ displayed table entries.
-/

public section

namespace Papers.arxiv_2005_14121

open SimpleGraph

/-! ### 1. Component-Multiset Bijection for Hereditary Graph Properties -/

private noncomputable def sigmaSumReindexIso {ι κ : Type*} {F : ι → Type*} {F' : κ → Type*}
    {K : ∀ i, SimpleGraph (F i)} {K' : ∀ j, SimpleGraph (F' j)}
    (e : ι ≃ κ) (φ : ∀ i, K i ≃g K' (e i)) :
    sigmaSum K ≃g sigmaSum K' where
  toEquiv := Equiv.sigmaCongr e fun i ↦ (φ i).toEquiv
  map_rel_iff' := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
    dsimp [Equiv.sigmaCongr, Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft]
    simp only [sigmaSum_adj, e.apply_eq_iff_eq]
    exact ⟨fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, (φ i₁).map_adj_iff.mp hadj⟩,
      fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, (φ i₁).map_adj_iff.mpr hadj⟩⟩

private lemma univ_val_map_getElem {α : Type*} (l : List α) :
    (Finset.univ : Finset (Fin l.length)).val.map (fun i ↦ l[i.1]) = Multiset.ofList l := by
  rw [Fin.univ_def]
  change (Multiset.ofList (List.finRange l.length)).map l.get = Multiset.ofList l
  rw [Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]

private lemma multiset_count_univ_map {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (b : β) :
    (Finset.univ.val.map f).count b = (Finset.univ.filter fun a : α ↦ f a = b).card := by
  rw [Multiset.count_map]
  change (Finset.univ.val.filter fun a ↦ b = f a).card =
    (Finset.univ.filter fun a ↦ f a = b).val.card
  rw [Finset.filter_val]; congr 2; ext a; exact eq_comm

private lemma exists_equiv_of_multiset_map_eq {α γ β : Type*} [Fintype α] [Fintype γ]
    {f : α → β} {g : γ → β} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : α ≃ γ, ∀ a, g (e a) = f a := by
  classical
  have hcard : ∀ b : β, Fintype.card {a : α // f a = b} = Fintype.card {c : γ // g c = b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype, ← multiset_count_univ_map f b,
      ← multiset_count_univ_map g b, h]
  let efib : ∀ b : β, {a : α // f a = b} ≃ {c : γ // g c = b} :=
    fun b ↦ Fintype.equivOfCardEq (hcard b)
  let e : α ≃ γ := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight efib).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun a ↦ (efib (f a) ⟨a, rfl⟩).2⟩

private lemma connectedComponentEquiv_sigmaSum {ι : Type*} {F : ι → Type*}
    {K : ∀ i, SimpleGraph (F i)} (hconn : ∀ i, (K i).Connected) :
    ∃ (e : ι ≃ (sigmaSum K).ConnectedComponent),
      ∀ i, Nonempty (K i ≃g (e i).toSimpleGraph) := by
  classical
  have hne : ∀ i, Nonempty (F i) := fun i ↦ (hconn i).nonempty
  have hreach_iff : ∀ (x y : Σ i, F i), (sigmaSum K).Reachable x y ↔ x.1 = y.1 := by
    intro x y
    refine ⟨fun hr ↦ ?_, fun hij ↦ ?_⟩
    · obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (sigmaSum_adj.mp hadj).1.trans ih
    · rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
      dsimp only at hij; subst hij
      exact ((hconn i) u v).map (Embedding.sigmaSumIn i).toHom
  let f : ι → (sigmaSum K).ConnectedComponent :=
    fun i ↦ (sigmaSum K).connectedComponentMk ⟨i, Classical.arbitrary (F i)⟩
  have hf_inj : Function.Injective f := fun _ _ hij ↦
    (hreach_iff _ _).mp (ConnectedComponent.eq.mp hij)
  have hf_surj : Function.Surjective f := fun C ↦ by
    obtain ⟨⟨i, _⟩, rfl⟩ := C.exists_rep
    exact ⟨i, ConnectedComponent.eq.mpr ((hreach_iff _ _).mpr rfl)⟩
  let e : ι ≃ (sigmaSum K).ConnectedComponent := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨e, fun i ↦ ?_⟩
  have hmem : ∀ u : F i, (⟨i, u⟩ : Σ j, F j) ∈ e i := fun u ↦
    ConnectedComponent.eq.mpr ((hreach_iff _ _).mpr rfl)
  refine ⟨{
    toFun := fun u ↦ ⟨⟨i, u⟩, hmem u⟩
    invFun := fun x ↦ by
      have hx : x.1.1 = i := (hreach_iff _ _).mp (ConnectedComponent.eq.mp x.2)
      exact hx ▸ x.1.2
    left_inv := fun _ ↦ rfl
    right_inv := by
      rintro ⟨⟨j, v⟩, hv⟩
      have hji : j = i := (hreach_iff _ _).mp (ConnectedComponent.eq.mp hv)
      subst hji; rfl
    map_rel_iff' := fun {u v} ↦
      (ConnectedComponent.toSimpleGraph_adj (e i) (hmem u) (hmem v)).trans sigmaSum_adj_mk_same }⟩

private structure HereditaryGraphProp where
  pred : ∀ {V : Type}, SimpleGraph V → Prop
  iso_iff : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, (G ≃g H) → (pred G ↔ pred H)
  sigmaSum_iff : ∀ {ι : Type} {F : ι → Type} (K : ∀ i, SimpleGraph (F i)),
    pred (sigmaSum K) ↔ ∀ i, pred (K i)

private def liftProp (P : HereditaryGraphProp) {s : ℕ} (g : UnlabeledGraph s) : Prop :=
  Quotient.liftOn g (fun G ↦ P.pred G) fun _ _ ⟨φ⟩ ↦ propext (P.iso_iff φ)

private lemma liftProp_mk (P : HereditaryGraphProp) {s : ℕ} (G : SimpleGraph (Fin s)) :
    liftProp P (Quotient.mk (isoSetoid (Fin s)) G) ↔ P.pred G := Iff.rfl

private abbrev ConnPropClass (P : HereditaryGraphProp) : Type :=
  Σ s : ℕ, {g : UnlabeledGraph s // g.Connected ∧ liftProp P g}

private def mkConnPropClass {P : HereditaryGraphProp} {s : ℕ} (H : SimpleGraph (Fin s))
    (hc : H.Connected) (hp : P.pred H) : ConnPropClass P :=
  ⟨s, ⟨Quotient.mk (isoSetoid (Fin s)) H,
    ⟨(UnlabeledGraph.connected_mk H).mpr hc, (liftProp_mk P H).mpr hp⟩⟩⟩

private lemma mkConnPropClass_eq_iff {P : HereditaryGraphProp} {s₁ s₂ : ℕ}
    {H₁ : SimpleGraph (Fin s₁)} {H₂ : SimpleGraph (Fin s₂)}
    {hc₁ : H₁.Connected} {hp₁ : P.pred H₁} {hc₂ : H₂.Connected} {hp₂ : P.pred H₂} :
    mkConnPropClass H₁ hc₁ hp₁ = mkConnPropClass H₂ hc₂ hp₂ ↔ Nonempty (H₁ ≃g H₂) := by
  refine ⟨fun heq ↦ ?_, fun ⟨ψ⟩ ↦ ?_⟩
  · obtain ⟨hs, hsub⟩ := Sigma.mk.inj_iff.mp heq
    subst hs
    exact UnlabeledGraph.mk_eq_mk_iff.mp (congrArg Subtype.val (eq_of_heq hsub))
  · have hs : s₁ = s₂ := by simpa using Fintype.card_congr ψ.toEquiv
    subst hs
    exact congrArg (Sigma.mk s₁) (Subtype.ext (UnlabeledGraph.mk_eq_mk_iff.mpr ⟨ψ⟩))

private noncomputable def componentToConnPropClass {P : HereditaryGraphProp} {V : Type}
    [Fintype V] (G : SimpleGraph V) (hG : P.pred G) (C : G.ConnectedComponent) :
    ConnPropClass P :=
  let e : C ≃ Fin (Nat.card C) := Finite.equivFin C
  let φ : C.toSimpleGraph ≃g C.toSimpleGraph.map e.toEmbedding := Iso.map e C.toSimpleGraph
  let hcomp : ∀ D : G.ConnectedComponent, P.pred D.toSimpleGraph :=
    (P.sigmaSum_iff _).mp ((P.iso_iff (sigmaSumComponentIso G).symm).mp hG)
  mkConnPropClass (C.toSimpleGraph.map e.toEmbedding)
    (φ.connected_iff.mp C.connected_toSimpleGraph)
    ((P.iso_iff φ).mp (hcomp C))

private lemma componentToConnPropClass_fst {P : HereditaryGraphProp} {V : Type}
    [Fintype V] (G : SimpleGraph V) (hG : P.pred G) (C : G.ConnectedComponent) :
    (componentToConnPropClass G hG C).1 = Nat.card C := rfl

private lemma componentToConnPropClass_iso_iff {P : HereditaryGraphProp} {V W : Type}
    [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h₁ : P.pred G₁) (h₂ : P.pred G₂) (C₁ : G₁.ConnectedComponent) (C₂ : G₂.ConnectedComponent) :
    componentToConnPropClass G₁ h₁ C₁ = componentToConnPropClass G₂ h₂ C₂ ↔
      Nonempty (C₁.toSimpleGraph ≃g C₂.toSimpleGraph) := by
  dsimp [componentToConnPropClass]
  rw [mkConnPropClass_eq_iff]
  let φ₁ := Iso.map (Finite.equivFin C₁) C₁.toSimpleGraph
  let φ₂ := Iso.map (Finite.equivFin C₂) C₂.toSimpleGraph
  exact ⟨fun ⟨θ⟩ ↦ ⟨φ₁.trans (θ.trans φ₂.symm)⟩, fun ⟨ψ⟩ ↦ ⟨φ₁.symm.trans (ψ.trans φ₂)⟩⟩

private noncomputable def graphToComponentMultisetProp (P : HereditaryGraphProp) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hG : P.pred G) :
    {M : Multiset (ConnPropClass P) // (M.map Sigma.fst).sum = n} := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  refine ⟨(Finset.univ : Finset G.ConnectedComponent).val.map (componentToConnPropClass G hG), ?_⟩
  rw [Multiset.map_map, Function.comp_def]
  simp only [componentToConnPropClass_fst]
  rw [← Finset.sum_eq_multiset_sum, ← Nat.card_sigma]
  exact (Nat.card_congr (sigmaSumComponentIso G).toEquiv).trans (Nat.card_fin n)

private lemma graphToComponentMultisetProp_congr {P : HereditaryGraphProp} {n : ℕ}
    {G₁ G₂ : SimpleGraph (Fin n)} (h₁ : P.pred G₁) (h₂ : P.pred G₂) (φ : G₁ ≃g G₂) :
    graphToComponentMultisetProp P G₁ h₁ = graphToComponentMultisetProp P G₂ h₂ := by
  classical
  apply Subtype.ext
  dsimp [graphToComponentMultisetProp]
  let _ : Fintype G₁.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype G₂.ConnectedComponent := Fintype.ofFinite _
  have hmap : (Finset.univ : Finset G₂.ConnectedComponent).val =
      (Finset.univ : Finset G₁.ConnectedComponent).val.map φ.connectedComponentEquiv :=
    congrArg Finset.val (Finset.map_univ_equiv φ.connectedComponentEquiv).symm
  rw [hmap, Multiset.map_map]
  congr 1; funext C; dsimp
  exact ((componentToConnPropClass_iso_iff h₂ h₁ (φ.connectedComponentEquiv C) C).mpr
    ⟨(isoConnectedComponentToSimpleGraph φ C).symm⟩).symm

private noncomputable def unlabeledToComponentMultisetProp (P : HereditaryGraphProp) (n : ℕ) :
    {g : UnlabeledGraph n // liftProp P g} →
      {M : Multiset (ConnPropClass P) // (M.map Sigma.fst).sum = n} :=
  fun ⟨g, hg⟩ ↦ Quotient.hrecOn g
    (fun G hG ↦ graphToComponentMultisetProp P G ((liftProp_mk P G).mp hG))
    (fun G₁ G₂ ⟨φ⟩ ↦ Function.hfunext
      (propext ((liftProp_mk P G₁).trans ((P.iso_iff φ).trans (liftProp_mk P G₂).symm)))
      fun h₁ h₂ _ ↦ heq_of_eq (graphToComponentMultisetProp_congr
        ((liftProp_mk P G₁).mp h₁) ((liftProp_mk P G₂).mp h₂) φ)) hg

private lemma mkConnPropClass_out {P : HereditaryGraphProp} (x : ConnPropClass P)
    (hc : (Quotient.out x.2.1).Connected) (hp : P.pred (Quotient.out x.2.1)) :
    mkConnPropClass (Quotient.out x.2.1) hc hp = x := by
  rcases x with ⟨s, g, hg⟩
  exact congrArg (Sigma.mk s) (Subtype.ext (Quotient.out_eq g))

private lemma unlabeledToComponentMultisetProp_bijective (P : HereditaryGraphProp) (n : ℕ) :
    Function.Bijective (unlabeledToComponentMultisetProp P n) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
    refine Subtype.ext ?_; change g₁ = g₂
    refine Quotient.inductionOn₂ g₁ g₂ (fun G₁ G₂ h₁' h₂' hp ↦ ?_) hg₁ hg₂ heq
    have h₁ : P.pred G₁ := (liftProp_mk P G₁).mp h₁'
    have h₂ : P.pred G₂ := (liftProp_mk P G₂).mp h₂'
    let _ : Fintype G₁.ConnectedComponent := Fintype.ofFinite _
    let _ : Fintype G₂.ConnectedComponent := Fintype.ofFinite _
    have hm : (Finset.univ : Finset G₁.ConnectedComponent).val.map
        (componentToConnPropClass G₁ h₁) =
        (Finset.univ : Finset G₂.ConnectedComponent).val.map
          (componentToConnPropClass G₂ h₂) := congrArg Subtype.val hp
    obtain ⟨eC, heC⟩ := exists_equiv_of_multiset_map_eq hm
    have hcompIso : ∀ C : G₁.ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g (eC C).toSimpleGraph) := fun C ↦
      (componentToConnPropClass_iso_iff h₁ h₂ C (eC C)).mp (heC C).symm
    rw [UnlabeledGraph.mk_eq_mk_iff]
    exact ⟨(sigmaSumComponentIso G₁).symm.trans
      ((sigmaSumReindexIso eC fun C ↦ (hcompIso C).some).trans (sigmaSumComponentIso G₂))⟩
  · rintro ⟨M, hsum⟩
    let L : List (ConnPropClass P) := M.toList
    have hL_eq : Multiset.ofList L = M := Multiset.coe_toList M
    let K : ∀ i : Fin L.length, SimpleGraph (Fin L[i.1].1) :=
      fun i ↦ Quotient.out L[i.1].2.1
    have hK_mk : ∀ i : Fin L.length,
        Quotient.mk (isoSetoid (Fin L[i.1].1)) (K i) = L[i.1].2.1 :=
      fun i ↦ Quotient.out_eq L[i.1].2.1
    have hK_conn : ∀ i : Fin L.length, (K i).Connected := fun i ↦ by
      have hc := L[i.1].2.2.1
      rwa [← hK_mk i, UnlabeledGraph.connected_mk] at hc
    have hK_prop : ∀ i : Fin L.length, P.pred (K i) := fun i ↦ by
      have hp := L[i.1].2.2.2
      rwa [← hK_mk i, liftProp_mk] at hp
    have hcard_tot : Fintype.card (Σ i : Fin L.length, Fin L[i.1].1) = n := by
      rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
      have hmap_sum : (∑ i : Fin L.length, L[i.1].1) = (L.map Sigma.fst).sum := by
        rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe,
          ← univ_val_map_getElem L, Multiset.map_map]; rfl
      rw [hmap_sum, ← Multiset.sum_coe, ← Multiset.map_coe, hL_eq, hsum]
    let eFin : (Σ i : Fin L.length, Fin L[i.1].1) ≃ Fin n :=
      Fintype.equivFinOfCardEq hcard_tot
    let G : SimpleGraph (Fin n) := (sigmaSum K).map eFin.toEmbedding
    have φ : sigmaSum K ≃g G := Iso.map eFin (sigmaSum K)
    have hG_prop : P.pred G := (P.iso_iff φ).mp ((P.sigmaSum_iff K).mpr hK_prop)
    refine ⟨⟨Quotient.mk (isoSetoid (Fin n)) G, (liftProp_mk P G).mpr hG_prop⟩, Subtype.ext ?_⟩
    change (graphToComponentMultisetProp P G hG_prop).1 = M
    obtain ⟨eC, heC⟩ := connectedComponentEquiv_sigmaSum hK_conn
    let eCG : Fin L.length ≃ G.ConnectedComponent := eC.trans φ.connectedComponentEquiv
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    dsimp [graphToComponentMultisetProp]
    have hsub_u : Subsingleton (Fintype G.ConnectedComponent) := inferInstance
    rw [show @Finset.univ G.ConnectedComponent (Fintype.ofFinite _) = Finset.univ from
      congrArg (@Finset.univ _) (hsub_u.elim _ _)]
    have hmap : (Finset.univ : Finset G.ConnectedComponent).val =
        (Finset.univ : Finset (Fin L.length)).val.map eCG :=
      congrArg Finset.val (Finset.map_univ_equiv eCG).symm
    rw [hmap, Multiset.map_map, Function.comp_def]
    have hitem : (fun i : Fin L.length ↦ componentToConnPropClass G hG_prop (eCG i)) =
        fun i ↦ L[i.1] := by
      funext i
      obtain ⟨ψ₀⟩ := heC i
      let ψ : K i ≃g (eCG i).toSimpleGraph :=
        ψ₀.trans (isoConnectedComponentToSimpleGraph φ (eC i))
      rw [← mkConnPropClass_out L[i.1] (hK_conn i) (hK_prop i)]
      dsimp [componentToConnPropClass]
      exact mkConnPropClass_eq_iff.mpr
        ⟨(Iso.map (Finite.equivFin (eCG i)) (eCG i).toSimpleGraph).symm.trans ψ.symm⟩
    rw [hitem, univ_val_map_getElem, hL_eq]

private def metamourRegHereditary (k : ℕ) : HereditaryGraphProp where
  pred G := IsMetamourRegular G k
  iso_iff φ := iso_isMetamourRegular_iff φ
  sigmaSum_iff _ := isMetamourRegular_sigmaSum_iff

private def atMostOneHereditary : HereditaryGraphProp where
  pred G := ∀ v, metamourDegree G v ≤ 1
  iso_iff φ := iso_forall_metamourDegree_le_iff φ
  sigmaSum_iff K := by
    refine ⟨fun h i u ↦ by rw [← metamourDegree_sigmaSum K i u]; exact h ⟨i, u⟩,
      fun h ⟨i, u⟩ ↦ by rw [metamourDegree_sigmaSum K i u]; exact h i u⟩

private lemma liftProp_metamourReg_iff {k s : ℕ} (g : UnlabeledGraph s) :
    liftProp (metamourRegHereditary k) g ↔ g.IsMetamourRegular k :=
  Quotient.inductionOn g fun G ↦
    (liftProp_mk (metamourRegHereditary k) G).trans (UnlabeledGraph.isMetamourRegular_mk G k).symm

private lemma liftProp_atMostOne_iff {s : ℕ} (g : UnlabeledGraph s) :
    liftProp atMostOneHereditary g ↔ g.AtMostOneMetamour :=
  Quotient.inductionOn g fun G ↦
    (liftProp_mk atMostOneHereditary G).trans (UnlabeledGraph.atMostOneMetamour_mk G).symm

private def connPropEquivMetamourReg (k : ℕ) :
    ConnPropClass (metamourRegHereditary k) ≃
      Σ s : ℕ, {g : UnlabeledGraph s // g.Connected ∧ g.IsMetamourRegular k} :=
  Equiv.sigmaCongrRight fun _ ↦ Equiv.subtypeEquivRight fun g ↦
    and_congr_right fun _ ↦ liftProp_metamourReg_iff g

private def connPropEquivAtMostOne :
    ConnPropClass atMostOneHereditary ≃
      Σ s : ℕ, {g : UnlabeledGraph s // g.Connected ∧ g.AtMostOneMetamour} :=
  Equiv.sigmaCongrRight fun _ ↦ Equiv.subtypeEquivRight fun g ↦
    and_congr_right fun _ ↦ liftProp_atMostOne_iff g

private def multisetFstEquiv {α β : ℕ → Type} (e : (Σ s : ℕ, α s) ≃ (Σ s : ℕ, β s))
    (he : ∀ x, (e x).1 = x.1) (n : ℕ) :
    {M : Multiset (Σ s : ℕ, α s) // (M.map Sigma.fst).sum = n} ≃
      {M : Multiset (Σ s : ℕ, β s) // (M.map Sigma.fst).sum = n} where
  toFun := fun ⟨M, hsum⟩ ↦ ⟨M.map e, by
    rw [Multiset.map_map, Function.comp_def]
    simpa [he] using hsum⟩
  invFun := fun ⟨M, hsum⟩ ↦ ⟨M.map e.symm, by
    rw [Multiset.map_map, Function.comp_def]
    have hes : ∀ y, (e.symm y).1 = y.1 := fun y ↦ by simpa using (he (e.symm y)).symm
    simpa [hes] using hsum⟩
  left_inv := fun ⟨M, _⟩ ↦ Subtype.ext (by simp)
  right_inv := fun ⟨M, _⟩ ↦ Subtype.ext (by simp)

/-- Explicit bijection between unlabeled (not necessarily connected) `k`-metamour-regular graphs
on `n` vertices and multisets of unlabeled connected `k`-metamour-regular components whose vertex
counts sum to `n`. -/
noncomputable def unlabeledMetamourRegularEquivComponentMultiset (k n : ℕ) :
    {g : UnlabeledGraph n // g.IsMetamourRegular k} ≃
      {M : Multiset (Σ s : ℕ, {g : UnlabeledGraph s // g.Connected ∧ g.IsMetamourRegular k}) //
        (M.map Sigma.fst).sum = n} :=
  (Equiv.subtypeEquivRight fun g ↦ (liftProp_metamourReg_iff g).symm).trans
    ((Equiv.ofBijective (unlabeledToComponentMultisetProp (metamourRegHereditary k) n)
      (unlabeledToComponentMultisetProp_bijective (metamourRegHereditary k) n)).trans
      (multisetFstEquiv (connPropEquivMetamourReg k) (fun _ ↦ rfl) n))

/-- Explicit bijection between unlabeled (not necessarily connected) graphs on `n` vertices with at
most one metamour per vertex and multisets of unlabeled connected graphs with at most one metamour
per vertex whose orders sum to `n`. -/
noncomputable def unlabeledAtMostOneMetamourEquivComponentMultiset (n : ℕ) :
    {g : UnlabeledGraph n // g.AtMostOneMetamour} ≃
      {M : Multiset (Σ s : ℕ, {g : UnlabeledGraph s // g.Connected ∧ g.AtMostOneMetamour}) //
        (M.map Sigma.fst).sum = n} :=
  (Equiv.subtypeEquivRight fun g ↦ (liftProp_atMostOne_iff g).symm).trans
    ((Equiv.ofBijective (unlabeledToComponentMultisetProp atMostOneHereditary n)
      (unlabeledToComponentMultisetProp_bijective atMostOneHereditary n)).trans
      (multisetFstEquiv connPropEquivAtMostOne (fun _ ↦ rfl) n))

/-- Every connected component in the multiset decomposition of a $2$-metamour-regular graph has at
least `5` vertices. -/
theorem five_le_fst_of_mem_two_componentMultiset
    {x : Σ s : ℕ, {g : UnlabeledGraph s // g.Connected ∧ g.IsMetamourRegular 2}} :
    5 ≤ x.1 := by
  rcases x with ⟨s, g, hgc, hgr⟩
  dsimp only
  by_contra hlt
  have h0 := countConnectedMetamourRegular_two_of_le_four (n := s) (by omega)
  rw [countConnectedMetamourRegular_def] at h0
  have hpos : 0 < Nat.card {q : UnlabeledGraph s // q.Connected ∧ q.IsMetamourRegular 2} := by
    have : Nonempty {q : UnlabeledGraph s // q.Connected ∧ q.IsMetamourRegular 2} :=
      ⟨⟨g, hgc, hgr⟩⟩
    have : Finite {q : UnlabeledGraph s // q.Connected ∧ q.IsMetamourRegular 2} := inferInstance
    exact Nat.card_pos
  omega

/-! ### 2. General Euler-Transform Framework -/

/-- Auxiliary bounded Euler-transform recurrence: `eulerTransformAux a m n` counts multisets of
items of sizes `1 ≤ s ≤ m` (with `a s` distinct types of size `s`) whose sizes sum to `n`. -/
def eulerTransformAux (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, n =>
    ∑ c ∈ Finset.range (n / (m + 1) + 1),
      Nat.multichoose (a (m + 1)) c * eulerTransformAux a m (n - c * (m + 1))

/-- Base value `eulerTransformAux a 0 0 = 1`. -/
@[simp] theorem eulerTransformAux_zero_zero (a : ℕ → ℕ) :
    eulerTransformAux a 0 0 = 1 := by rfl

/-- Base value `eulerTransformAux a 0 (n + 1) = 0`. -/
@[simp] theorem eulerTransformAux_zero_succ (a : ℕ → ℕ) (n : ℕ) :
    eulerTransformAux a 0 (n + 1) = 0 := by rfl

/-- Step recurrence for `eulerTransformAux a (m + 1) n`. -/
@[simp] theorem eulerTransformAux_succ (a : ℕ → ℕ) (m n : ℕ) :
    eulerTransformAux a (m + 1) n =
      ∑ c ∈ Finset.range (n / (m + 1) + 1),
        Nat.multichoose (a (m + 1)) c * eulerTransformAux a m (n - c * (m + 1)) := by rfl

/-- The Euler transform of a sequence `a : ℕ → ℕ`, giving at `n` the number of multisets of
positive-size items (`a s` unlabeled types of size `s`) whose sizes sum to `n`. -/
def eulerTransform (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  eulerTransformAux a n n

/-- Definitional expansion of `eulerTransform`. -/
theorem eulerTransform_def (a : ℕ → ℕ) :
    eulerTransform a = fun n ↦ eulerTransformAux a n n := by rfl

/-- Evaluation of `eulerTransform a` at `0`. -/
@[simp] theorem eulerTransform_zero (a : ℕ → ℕ) :
    eulerTransform a 0 = 1 := by rfl

private abbrev BoundedMultiset (α : ℕ → Type*) (m n : ℕ) :=
  {M : Multiset (Σ s : ℕ, α s) // (∀ x ∈ M, x.1 ≤ m) ∧ (M.map Sigma.fst).sum = n}

private def extractTop {α : ℕ → Type*} (m : ℕ) : (Σ s : ℕ, α s) → Option (α (m + 1))
  | ⟨s, x⟩ => if h : s = m + 1 then some (h ▸ x) else none

private lemma multiset_extractTop_decomp {α : ℕ → Type*} (m : ℕ) (M : Multiset (Σ s : ℕ, α s)) :
    (M.filterMap (extractTop m)).map (Sigma.mk (m + 1)) +
      M.filter (fun x ↦ x.1 ≠ m + 1) = M := by
  refine Multiset.induction_on M rfl fun ⟨s, x⟩ M' ih ↦ ?_
  by_cases hs : s = m + 1
  · subst hs; simp [extractTop, ih]
  · simp [extractTop, hs, ih]

private lemma filterMap_extractTop_map_mk {α : ℕ → Type*} (m : ℕ) (S : Multiset (α (m + 1))) :
    (S.map (Sigma.mk (m + 1))).filterMap (extractTop m) = S := by
  refine Multiset.induction_on S rfl fun a S' ih ↦ ?_
  simp [extractTop, ih]

private lemma filterMap_extractTop_eq_zero {α : ℕ → Type*} (m : ℕ) :
    ∀ {M : Multiset (Σ s : ℕ, α s)}, (∀ x ∈ M, x.1 ≤ m) → M.filterMap (extractTop m) = 0 := by
  intro M
  refine Multiset.induction_on M (fun _ ↦ rfl) fun ⟨s, x⟩ M' ih hle ↦ ?_
  have hs : s ≤ m := hle ⟨s, x⟩ (Multiset.mem_cons_self _ _)
  have hne : s ≠ m + 1 := by omega
  simp [extractTop, hne, ih (fun y hy ↦ hle y (Multiset.mem_cons_of_mem hy))]

private lemma filter_ne_succ_map_mk {α : ℕ → Type*} (m : ℕ) (S : Multiset (α (m + 1))) :
    (S.map (Sigma.mk (m + 1))).filter (fun x ↦ x.1 ≠ m + 1) = 0 := by
  rw [Multiset.filter_eq_nil]; intro x hx
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx; simp

private lemma sum_map_fst_map_mk {α : ℕ → Type*} (s : ℕ) (S : Multiset (α s)) :
    ((S.map (Sigma.mk s)).map Sigma.fst).sum = Multiset.card S * s := by
  refine Multiset.induction_on S (by simp) fun _ _ _ ↦ ?_
  simp [Nat.succ_mul, Nat.add_comm]

private def boundedMultisetSplit {α : ℕ → Type*} (m n : ℕ) (M : BoundedMultiset α (m + 1) n) :
    Σ c : ℕ, Sym (α (m + 1)) c × BoundedMultiset α m (n - c * (m + 1)) :=
  let S : Multiset (α (m + 1)) := M.1.filterMap (extractTop m)
  let M' : Multiset (Σ s : ℕ, α s) := M.1.filter (fun x ↦ x.1 ≠ m + 1)
  have hdec : S.map (Sigma.mk (m + 1)) + M' = M.1 := multiset_extractTop_decomp m M.1
  have hsum_split : Multiset.card S * (m + 1) + (M'.map Sigma.fst).sum = n := by
    have hs := congrArg (fun X : Multiset (Σ s : ℕ, α s) ↦ (X.map Sigma.fst).sum) hdec
    rwa [Multiset.map_add, Multiset.sum_add, sum_map_fst_map_mk, M.2.2] at hs
  ⟨Multiset.card S, ⟨S, rfl⟩,
    ⟨M', fun x hx ↦ by
        have hxle := M.2.1 x (Multiset.mem_filter.mp hx).1
        have hxne := (Multiset.mem_filter.mp hx).2
        exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hxle hxne),
      Nat.eq_sub_of_add_eq' hsum_split⟩⟩

private def boundedMultisetSuccEquiv {α : ℕ → Type*} (m n : ℕ) :
    BoundedMultiset α (m + 1) n ≃
      Σ c : Fin (n / (m + 1) + 1),
        Sym (α (m + 1)) c.val × BoundedMultiset α m (n - c.val * (m + 1)) where
  toFun M :=
    let sp := boundedMultisetSplit m n M
    have hsplit_sum : sp.1 * (m + 1) + (sp.2.2.1.map Sigma.fst).sum = n := by
      have := congrArg (fun X : Multiset (Σ s : ℕ, α s) ↦ (X.map Sigma.fst).sum)
        (multiset_extractTop_decomp m M.1)
      rw [Multiset.map_add, Multiset.sum_add, sum_map_fst_map_mk, M.2.2] at this
      exact this
    have hc_le : sp.1 ≤ n / (m + 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le.intro hsplit_sum)
    ⟨⟨sp.1, Nat.lt_succ_of_le hc_le⟩, sp.2⟩
  invFun := fun ⟨c, S, ⟨M', hM'_le, hM'_sum⟩⟩ ↦
    have hc_mul : c.val * (m + 1) ≤ n :=
      (Nat.le_div_iff_mul_le (by omega)).mp (Nat.lt_succ_iff.mp c.isLt)
    ⟨(S : Multiset (α (m + 1))).map (Sigma.mk (m + 1)) + M',
      ⟨fun x hx ↦ by
        rcases Multiset.mem_add.mp hx with hxS | hxM'
        · obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hxS; exact le_rfl
        · exact Nat.le_succ_of_le (hM'_le x hxM'),
       by rw [Multiset.map_add, Multiset.sum_add, sum_map_fst_map_mk, Sym.card_coe, hM'_sum]
          omega⟩⟩
  left_inv := fun ⟨M, _, _⟩ ↦ Subtype.ext (multiset_extractTop_decomp m M)
  right_inv := by
    rintro ⟨⟨c, hc⟩, ⟨S, hSc⟩, ⟨M', hM'_le, hM'_sum⟩⟩
    have hS : (((⟨S, hSc⟩ : Sym (α (m + 1)) c) : Multiset (α (m + 1))).map (Sigma.mk (m + 1)) +
        M').filterMap (extractTop m) = S := by
      rw [Multiset.filterMap_add, filterMap_extractTop_map_mk,
        filterMap_extractTop_eq_zero m hM'_le, add_zero]
    have hM' : (((⟨S, hSc⟩ : Sym (α (m + 1)) c) : Multiset (α (m + 1))).map (Sigma.mk (m + 1)) +
        M').filter (fun x ↦ x.1 ≠ m + 1) = M' := by
      rw [Multiset.filter_add, filter_ne_succ_map_mk, zero_add, Multiset.filter_eq_self]
      intro x hx _; have := hM'_le x hx; omega
    have hcardS : Multiset.card S = c := hSc
    subst hcardS
    refine Sigma.ext (Fin.ext (by dsimp [boundedMultisetSplit]; rw [hS])) ?_
    dsimp [boundedMultisetSplit]
    have hcast : ∀ (c₁ c₂ : ℕ) (S₁ S₂ : Multiset (α (m + 1)))
        (h₁ : S₁.card = c₁) (h₂ : S₂.card = c₂)
        (M₁ : BoundedMultiset α m (n - c₁ * (m + 1)))
        (M₂ : BoundedMultiset α m (n - c₂ * (m + 1))),
        c₁ = c₂ → S₁ = S₂ → M₁.1 = M₂.1 →
          HEq ((⟨S₁, h₁⟩, M₁) : Sym (α (m + 1)) c₁ × BoundedMultiset α m (n - c₁ * (m + 1)))
              ((⟨S₂, h₂⟩, M₂) : Sym (α (m + 1)) c₂ × BoundedMultiset α m (n - c₂ * (m + 1))) := by
      intro c₁ c₂ S₁ S₂ h₁ h₂ M₁ M₂ hc hSeq hMeq
      subst hc; subst hSeq
      have hM : M₁ = M₂ := Subtype.ext hMeq
      subst hM; rfl
    exact hcast _ _ _ _ rfl hSc _ _ (by dsimp [boundedMultisetSplit]; rw [hS, hSc]) hS hM'

private lemma boundedMultiset_finite {α : ℕ → Type*} (h0 : IsEmpty (α 0))
    (hfin : ∀ s, Finite (α s)) : ∀ m n : ℕ, Finite (BoundedMultiset α m n)
  | 0, n =>
    @Finite.of_subsingleton (BoundedMultiset α 0 n)
      ⟨fun ⟨M₁, h₁, _⟩ ⟨M₂, h₂, _⟩ ↦ Subtype.ext (by
        dsimp only
        have hM₁ : M₁ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun ⟨s, a⟩ hx ↦ by
          have hs0 : s = 0 := Nat.eq_zero_of_le_zero (h₁ ⟨s, a⟩ hx); subst hs0; exact h0.false a
        have hM₂ : M₂ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun ⟨s, a⟩ hx ↦ by
          have hs0 : s = 0 := Nat.eq_zero_of_le_zero (h₂ ⟨s, a⟩ hx); subst hs0; exact h0.false a
        rw [hM₁, hM₂])⟩
  | m + 1, n => by
    classical
    let _ : Fintype (α (m + 1)) := Fintype.ofFinite (α (m + 1))
    let _ : ∀ c : Fin (n / (m + 1) + 1),
        Finite (BoundedMultiset α m (n - c.val * (m + 1))) :=
      fun c ↦ boundedMultiset_finite h0 hfin m (n - c.val * (m + 1))
    exact Finite.of_equiv _ (boundedMultisetSuccEquiv m n).symm

private lemma card_boundedMultiset_eq_eulerTransformAux {α : ℕ → Type*} (h0 : IsEmpty (α 0))
    (hfin : ∀ s, Finite (α s)) :
    ∀ m n : ℕ,
      Nat.card (BoundedMultiset α m n) = eulerTransformAux (fun s ↦ Nat.card (α s)) m n
  | 0, 0 => by
    rw [eulerTransformAux_zero_zero]
    refine Nat.card_eq_one_iff_exists.mpr
      ⟨⟨0, fun _ hx ↦ False.elim (Multiset.notMem_zero _ hx), rfl⟩,
       fun ⟨M, hle, _⟩ ↦ Subtype.ext ?_⟩
    rw [Multiset.eq_zero_iff_forall_notMem]
    rintro ⟨s, a⟩ hx
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero (hle ⟨s, a⟩ hx); subst hs0; exact h0.false a
  | 0, n + 1 => by
    rw [eulerTransformAux_zero_succ]
    have : IsEmpty (BoundedMultiset α 0 (n + 1)) :=
      ⟨fun ⟨M, hle, hsum⟩ ↦ by
        have hM0 : M = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun ⟨s, a⟩ hx ↦ by
          have hs0 : s = 0 := Nat.eq_zero_of_le_zero (hle ⟨s, a⟩ hx); subst hs0; exact h0.false a
        rw [hM0] at hsum; simp at hsum⟩
    simp
  | m + 1, n => by
    classical
    have hfin_m : ∀ k', Finite (BoundedMultiset α m k') := boundedMultiset_finite h0 hfin m
    let _ : Fintype (α (m + 1)) := Fintype.ofFinite (α (m + 1))
    let _ : ∀ k', Fintype (BoundedMultiset α m k') :=
      fun k' ↦ @Fintype.ofFinite _ (hfin_m k')
    rw [Nat.card_congr (boundedMultisetSuccEquiv m n), Nat.card_eq_fintype_card,
      Fintype.card_sigma, eulerTransformAux_succ]
    have hstep : ∀ c : Fin (n / (m + 1) + 1),
        Fintype.card (Sym (α (m + 1)) c.val × BoundedMultiset α m (n - c.val * (m + 1))) =
          Nat.multichoose (Nat.card (α (m + 1))) c.val *
            eulerTransformAux (fun s ↦ Nat.card (α s)) m (n - c.val * (m + 1)) := fun c ↦ by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Sym.natCard_sym_eq_multichoose, card_boundedMultiset_eq_eulerTransformAux h0 hfin m]
    simp_rw [hstep]
    exact Fin.sum_univ_eq_sum_range
      (fun k ↦ Nat.multichoose (Nat.card (α (m + 1))) k *
        eulerTransformAux (fun s ↦ Nat.card (α s)) m (n - k * (m + 1)))
      (n / (m + 1) + 1)

private lemma card_unlabeledHereditary_eq_eulerTransform (P : HereditaryGraphProp) (n : ℕ) :
    Nat.card {g : UnlabeledGraph n // liftProp P g} =
      eulerTransform (fun s ↦ Nat.card {g : UnlabeledGraph s // g.Connected ∧ liftProp P g}) n := by
  have h0 : IsEmpty {g : UnlabeledGraph 0 // g.Connected ∧ liftProp P g} :=
    ⟨fun ⟨g, hg, _⟩ ↦ Quotient.inductionOn g
      (fun G hG ↦ Fin.elim0 ((UnlabeledGraph.connected_mk G).mp hG).nonempty.some) hg⟩
  have hfin : ∀ s, Finite {g : UnlabeledGraph s // g.Connected ∧ liftProp P g} :=
    fun _ ↦ inferInstance
  let eBound : {M : Multiset (ConnPropClass P) // (M.map Sigma.fst).sum = n} ≃
      BoundedMultiset (fun s ↦ {g : UnlabeledGraph s // g.Connected ∧ liftProp P g}) n n :=
    { toFun := fun ⟨M, hsum⟩ ↦
        ⟨M, ⟨fun x hx ↦ hsum ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Sigma.fst hx),
          hsum⟩⟩
      invFun := fun ⟨M, _, hsum⟩ ↦ ⟨M, hsum⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [eulerTransform_def,
    Nat.card_congr ((Equiv.ofBijective (unlabeledToComponentMultisetProp P n)
      (unlabeledToComponentMultisetProp_bijective P n)).trans eBound),
    card_boundedMultiset_eq_eulerTransformAux h0 hfin n n]

/-- For every `k` and `n`, the number $m'_{=k}(n)$ of unlabeled (not necessarily connected)
`k`-metamour-regular graphs on `n` vertices equals the Euler transform of the connected sequence
`countConnectedMetamourRegular k` evaluated at `n`. -/
theorem countMetamourRegular_eq_eulerTransform (k n : ℕ) :
    countMetamourRegular k n = eulerTransform (countConnectedMetamourRegular k) n := by
  rw [countMetamourRegular_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ (liftProp_metamourReg_iff g).symm),
    card_unlabeledHereditary_eq_eulerTransform (metamourRegHereditary k) n]
  congr 1; ext s
  rw [countConnectedMetamourRegular_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ and_congr_right fun _ ↦
    liftProp_metamourReg_iff g)

/-- For every `n`, the number $m'_{\le 1}(n)$ of unlabeled (not necessarily connected) graphs on `n`
vertices with at most one metamour per vertex equals the Euler transform of
`countConnectedAtMostOneMetamour` evaluated at `n`. -/
theorem countAtMostOneMetamour_eq_eulerTransform (n : ℕ) :
    countAtMostOneMetamour n = eulerTransform countConnectedAtMostOneMetamour n := by
  rw [countAtMostOneMetamour_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ (liftProp_atMostOne_iff g).symm),
    card_unlabeledHereditary_eq_eulerTransform atMostOneHereditary n]
  congr 1; ext s
  rw [countConnectedAtMostOneMetamour_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ and_congr_right fun _ ↦
    liftProp_atMostOne_iff g)

private lemma even_of_unlabeled_one_reg {s : ℕ} (g : UnlabeledGraph s)
    (hgr : g.IsMetamourRegular 1) : Even s :=
  Quotient.inductionOn (motive := fun q : UnlabeledGraph s ↦ q.IsMetamourRegular 1 → Even s) g
    (fun G hG ↦ by
      simpa using even_card_of_isMetamourRegular_odd odd_one
        ((UnlabeledGraph.isMetamourRegular_mk G 1).mp hG)) hgr

private def castConnOneReg {a b : ℕ} (h : a = b) :
    {g : UnlabeledGraph a // g.Connected ∧ g.IsMetamourRegular 1} →
      {g : UnlabeledGraph b // g.Connected ∧ g.IsMetamourRegular 1} :=
  fun x ↦ h ▸ x

private lemma sigma_castConnOneReg {a b : ℕ} (h : a = b)
    (x : {g : UnlabeledGraph a // g.Connected ∧ g.IsMetamourRegular 1}) :
    (⟨b, castConnOneReg h x⟩ :
      Σ s : ℕ, {g : UnlabeledGraph s // g.Connected ∧ g.IsMetamourRegular 1}) = ⟨a, x⟩ := by
  subst h; rfl

private lemma sigma_alpha_cast {m k : ℕ} (hk : m = k) (h2 : 2 * k = 2 * m)
    (y : {g : UnlabeledGraph (2 * k) // g.Connected ∧ g.IsMetamourRegular 1}) :
    (⟨m, castConnOneReg h2 y⟩ :
      Σ m : ℕ, {g : UnlabeledGraph (2 * m) // g.Connected ∧ g.IsMetamourRegular 1}) = ⟨k, y⟩ := by
  subst hk; rfl

/-- For every `n`, the number $m'_{=1}(2n)$ of unlabeled (not necessarily connected)
`1`-metamour-regular graphs on `2n` vertices equals the Euler transform of the compressed connected
sequence `fun m ↦ countConnectedMetamourRegular 1 (2 * m)` evaluated at `n`. -/
theorem countMetamourRegular_one_two_mul_eq_eulerTransform (n : ℕ) :
    countMetamourRegular 1 (2 * n) =
      eulerTransform (fun m ↦ countConnectedMetamourRegular 1 (2 * m)) n := by
  let α : ℕ → Type := fun m ↦
    {g : UnlabeledGraph (2 * m) // g.Connected ∧ g.IsMetamourRegular 1}
  have h0 : IsEmpty (α 0) :=
    ⟨fun ⟨g, hg, _⟩ ↦ Quotient.inductionOn g
      (fun G hG ↦ Fin.elim0 ((UnlabeledGraph.connected_mk G).mp hG).nonempty.some) hg⟩
  have hfin : ∀ s, Finite (α s) := fun _ ↦ inferInstance
  let halve (x : Σ s : ℕ, {g : UnlabeledGraph s // g.Connected ∧ g.IsMetamourRegular 1}) :
      Σ m : ℕ, α m :=
    ⟨x.1 / 2, castConnOneReg (Nat.mul_div_cancel' (even_iff_two_dvd.mp
      (even_of_unlabeled_one_reg x.2.1 x.2.2.2))).symm x.2⟩
  let double (y : Σ m : ℕ, α m) :
      Σ s : ℕ, {g : UnlabeledGraph s // g.Connected ∧ g.IsMetamourRegular 1} :=
    ⟨2 * y.1, y.2⟩
  have hdh : ∀ x, double (halve x) = x := fun ⟨s, x⟩ ↦
    sigma_castConnOneReg (Nat.mul_div_cancel' (even_iff_two_dvd.mp
      (even_of_unlabeled_one_reg x.1 x.2.2))).symm x
  have hhd : ∀ y, halve (double y) = y := fun ⟨m, y⟩ ↦
    sigma_alpha_cast (Nat.mul_div_cancel_left m (by decide)) _ y
  have hsum_two_mul : ∀ M' : Multiset (Σ m : ℕ, α m),
      ((M'.map double).map Sigma.fst).sum = 2 * (M'.map Sigma.fst).sum := fun M' ↦ by
    refine Multiset.induction_on M' (by simp) fun y M' ih ↦ ?_
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Nat.mul_add]
    rfl
  let eMul : {M : Multiset (Σ s : ℕ, {g : UnlabeledGraph s // g.Connected ∧ g.IsMetamourRegular 1})
        // (M.map Sigma.fst).sum = 2 * n} ≃ BoundedMultiset α n n :=
    { toFun := fun ⟨M, hsum⟩ ↦
        ⟨M.map halve,
          ⟨fun y hy ↦ by
            obtain ⟨x, hxM, rfl⟩ := Multiset.mem_map.mp hy
            have hxle := hsum ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Sigma.fst hxM)
            exact Nat.div_le_of_le_mul hxle,
           by
            have hM : M = (M.map halve).map double := by
              rw [Multiset.map_map, Function.comp_def]
              exact ((Multiset.map_congr rfl fun x _ ↦ hdh x).trans (Multiset.map_id M)).symm
            have h2 := hsum_two_mul (M.map halve)
            rw [← hM, hsum] at h2
            omega⟩⟩
      invFun := fun ⟨M', _, hsum⟩ ↦ ⟨M'.map double, by rw [hsum_two_mul, hsum]⟩
      left_inv := fun ⟨M, _⟩ ↦ Subtype.ext (by
        dsimp only
        rw [Multiset.map_map, Function.comp_def]
        exact (Multiset.map_congr rfl fun x _ ↦ hdh x).trans (Multiset.map_id M))
      right_inv := fun ⟨M', _, _⟩ ↦ Subtype.ext (by
        dsimp only
        rw [Multiset.map_map, Function.comp_def]
        exact (Multiset.map_congr rfl fun y _ ↦ hhd y).trans (Multiset.map_id M')) }
  rw [countMetamourRegular_def, eulerTransform_def,
    Nat.card_congr ((unlabeledMetamourRegularEquivComponentMultiset 1 (2 * n)).trans eMul),
    card_boundedMultiset_eq_eulerTransformAux h0 hfin n n]
  congr 1; ext s
  exact (countConnectedMetamourRegular_def 1 (2 * s)).symm

/-- On `0` vertices, the unique empty graph is vacuously $2$-metamour-regular, so
`countMetamourRegular 2 0 = 1`. -/
@[simp] theorem countMetamourRegular_two_zero :
    countMetamourRegular 2 0 = 1 := by
  rw [countMetamourRegular_eq_eulerTransform, eulerTransform_zero]

/-- For `1 ≤ n ≤ 4`, there are no $2$-metamour-regular graphs on `n` vertices. -/
theorem countMetamourRegular_two_of_one_le_of_le_four {n : ℕ} (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    countMetamourRegular 2 n = 0 := by
  rw [countMetamourRegular_def,
    Nat.card_congr (unlabeledMetamourRegularEquivComponentMultiset 2 n)]
  have : IsEmpty {M : Multiset (Σ s : ℕ, {g : UnlabeledGraph s //
      g.Connected ∧ g.IsMetamourRegular 2}) // (M.map Sigma.fst).sum = n} :=
    ⟨fun ⟨M, hsum⟩ ↦ by
      have hne : M ≠ 0 := fun h0 ↦ by rw [h0] at hsum; simp at hsum; omega
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have h5 : 5 ≤ x.1 := five_le_fst_of_mem_two_componentMultiset
      have hle : x.1 ≤ n := hsum ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Sigma.fst hx)
      omega⟩
  simp

/-! ### 3. Exact Section 3 Disconnected Sequence Tables -/

private def multichooseFuel : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | _, 0, _ + 1 => 0
  | 0, _ + 1, _ + 1 => 0
  | fuel + 1, d + 1, c + 1 =>
    multichooseFuel fuel d (c + 1) + multichooseFuel fuel (d + 1) c

private def multichooseFast (d c : ℕ) : ℕ := multichooseFuel (d + c) d c

private lemma multichooseFuel_eq :
    ∀ fuel d c : ℕ, d + c ≤ fuel → multichooseFuel fuel d c = Nat.multichoose d c
  | _, d, 0, _ => by simp [multichooseFuel]
  | _, 0, c + 1, _ => by simp [multichooseFuel, Nat.multichoose_zero_succ]
  | 0, _ + 1, _ + 1, h => by omega
  | fuel + 1, d + 1, c + 1, h => by
    rw [multichooseFuel, multichooseFuel_eq fuel d (c + 1) (by omega),
      multichooseFuel_eq fuel (d + 1) c (by omega), Nat.multichoose_succ_succ]

private def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumRange f k + f k

private lemma sumRange_eq_finset_sum (f : ℕ → ℕ) :
    ∀ k : ℕ, sumRange f k = ∑ c ∈ Finset.range k, f c
  | 0 => by simp [sumRange]
  | k + 1 => by rw [sumRange, sumRange_eq_finset_sum f k, Finset.sum_range_succ]

private def eulerFastAux (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, n =>
    if a (m + 1) = 0 then eulerFastAux a m n
    else sumRange (fun c ↦ multichooseFast (a (m + 1)) c * eulerFastAux a m (n - c * (m + 1)))
      (n / (m + 1) + 1)

private lemma eulerFastAux_eq (a : ℕ → ℕ) :
    ∀ m n : ℕ, eulerFastAux a m n = eulerTransformAux a m n
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, n => by
    dsimp [eulerFastAux]
    split_ifs with ha0
    · rw [eulerFastAux_eq a m n, eulerTransformAux_succ, ha0, Finset.sum_range_succ']
      simp [Nat.multichoose_zero_succ]
    · rw [sumRange_eq_finset_sum, eulerTransformAux_succ]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [multichooseFast, multichooseFuel_eq _ _ _ le_rfl, eulerFastAux_eq a m]

private lemma eulerFastAux_congr_pos {a b : ℕ → ℕ} (hab : ∀ m, 1 ≤ m → a m = b m) :
    ∀ k r : ℕ, eulerFastAux a k r = eulerFastAux b k r
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | k + 1, r => by
    dsimp [eulerFastAux]
    rw [hab (k + 1) (by omega)]
    split_ifs with h0
    · exact eulerFastAux_congr_pos hab k r
    · exact congrArg (sumRange · _) (funext fun c ↦ by rw [eulerFastAux_congr_pos hab])

private def connZeroCount : ℕ → ℕ
  | 0 => 0
  | _ + 1 => 1

private def connOneTwoMulCount : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | _ + 3 => 1

private def connAtMostOneCount : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 4
  | n + 5 => (n + 5) / 2 + 1

private def connTwoTableList : List ℕ :=
  [0, 0, 0, 0, 1, 11, 9, 7, 5, 6, 7, 10, 11, 14, 18, 22, 26, 34, 40, 50]

private def connTwoFast : ℕ → ℕ
  | 0 => 0
  | n + 1 => connTwoTableList.getD n 0

/-- Exact table of $m'_{=0}(n)$ for $1 \le n \le 15$. -/
theorem countMetamourRegular_zero_table :
    List.map (countMetamourRegular 0) (List.range' 1 15) =
      [1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176] := by
  have hfun : ∀ m, 1 ≤ m → countConnectedMetamourRegular 0 m = connZeroCount m := fun m hm ↦ by
    cases m with
    | zero => omega
    | succ k => exact countConnectedMetamourRegular_zero (Nat.succ_pos k)
  have hdp : countMetamourRegular 0 = fun n ↦ eulerFastAux connZeroCount n n := by
    ext n
    rw [countMetamourRegular_eq_eulerTransform, eulerTransform_def]
    dsimp only; rw [← eulerFastAux_eq]
    exact eulerFastAux_congr_pos hfun n n
  rw [hdp]; decide

/-- Exact Euler-transform table of $m'_{=1}(2n)$ for $1 \le n \le 18$. -/
theorem countMetamourRegular_one_two_mul_table :
    List.map (fun n ↦ countMetamourRegular 1 (2 * n)) (List.range' 1 18) =
      [0, 2, 1, 4, 3, 8, 7, 15, 15, 27, 29, 48, 53, 82, 94, 137, 160, 225] := by
  have heq : (fun m ↦ countConnectedMetamourRegular 1 (2 * m)) = connOneTwoMulCount := by
    ext m; match m with
    | 0 =>
      rw [mul_zero, countConnectedMetamourRegular_def]
      have : IsEmpty {g : UnlabeledGraph 0 // g.Connected ∧ g.IsMetamourRegular 1} :=
        ⟨fun ⟨g, hg, _⟩ ↦ Quotient.inductionOn g
          (fun G hG ↦ Fin.elim0 ((UnlabeledGraph.connected_mk G).mp hG).nonempty.some) hg⟩
      simp [connOneTwoMulCount]
    | 1 => simpa [connOneTwoMulCount] using countConnectedMetamourRegular_one_two
    | 2 => simpa [connOneTwoMulCount] using countConnectedMetamourRegular_one_four
    | k + 3 => exact countConnectedMetamourRegular_one_of_even_six_le ⟨k + 3, by ring⟩ (by omega)
  have hdp : (fun n ↦ countMetamourRegular 1 (2 * n)) =
      fun n ↦ eulerFastAux connOneTwoMulCount n n := by
    ext n
    rw [countMetamourRegular_one_two_mul_eq_eulerTransform, heq, eulerTransform_def]
    dsimp only; rw [eulerFastAux_eq]
  rw [hdp]; decide

/-- Exact Euler-transform table of $m'_{\le 1}(n)$ for $1 \le n \le 13$. -/
theorem countAtMostOneMetamour_table :
    List.map countAtMostOneMetamour (List.range' 1 13) =
      [1, 2, 4, 9, 14, 26, 43, 76, 122, 203, 322, 523, 814] := by
  have heq : countConnectedAtMostOneMetamour = connAtMostOneCount := by
    ext m; match m with
    | 0 => exact countConnectedAtMostOneMetamour_zero
    | 1 => exact countConnectedAtMostOneMetamour_one
    | 2 => exact countConnectedAtMostOneMetamour_two
    | 3 => exact countConnectedAtMostOneMetamour_three
    | 4 => exact countConnectedAtMostOneMetamour_four
    | k + 5 => exact countConnectedAtMostOneMetamour_of_five_le (by omega)
  have hdp : countAtMostOneMetamour = fun n ↦ eulerFastAux connAtMostOneCount n n := by
    ext n
    rw [countAtMostOneMetamour_eq_eulerTransform, heq, eulerTransform_def]
    dsimp only; rw [eulerFastAux_eq]
  rw [hdp]; decide

private lemma countConnectedMetamourRegular_two_eq_connTwoFast {m : ℕ} (h1 : 1 ≤ m) (h20 : m ≤ 20) :
    countConnectedMetamourRegular 2 m = connTwoFast m := by
  have htab := countConnectedMetamourRegular_two_table
  have hget := congrArg (fun l : List ℕ ↦ l.getD (m - 1) 0) htab
  have hmap : (List.map (countConnectedMetamourRegular 2) (List.range' 1 20)).getD (m - 1) 0 =
      countConnectedMetamourRegular 2 m := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range' (by omega), Option.map_some, Option.getD_some]
    congr 1; omega
  rw [hmap] at hget
  rcases m with _ | k
  · omega
  · exact hget

/-- Exact Euler-transform table of $m'_{=2}(n)$ for $1 \le n \le 18$. -/
theorem countMetamourRegular_two_table :
    List.map (countMetamourRegular 2) (List.range' 1 18) =
      [0, 0, 0, 0, 1, 11, 9, 7, 5, 7, 18, 85, 117, 141, 143, 179, 277, 667] := by
  have hdp : ∀ n, n ≤ 18 → countMetamourRegular 2 n = eulerFastAux connTwoFast n n := fun n hn ↦ by
    rw [countMetamourRegular_eq_eulerTransform, eulerTransform_def]
    dsimp only; rw [← eulerFastAux_eq]
    have hcongr : ∀ k r : ℕ, k ≤ 18 →
        eulerFastAux (countConnectedMetamourRegular 2) k r = eulerFastAux connTwoFast k r := by
      intro k r hk
      induction k generalizing r with
      | zero => cases r <;> rfl
      | succ k ih =>
        dsimp [eulerFastAux]
        rw [countConnectedMetamourRegular_two_eq_connTwoFast (by omega) (by omega)]
        split_ifs with h0
        · exact ih r (by omega)
        · exact congrArg (sumRange · _) (funext fun c ↦ by rw [ih _ (by omega)])
    exact hcongr n n hn
  have hmap : List.map (countMetamourRegular 2) (List.range' 1 18) =
      List.map (fun n ↦ eulerFastAux connTwoFast n n) (List.range' 1 18) :=
    List.map_congr_left fun n hn ↦ by
      rw [List.mem_range'] at hn
      exact hdp n (by omega)
  rw [hmap]; decide

end Papers.arxiv_2005_14121
