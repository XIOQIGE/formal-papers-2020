module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Kublenz, Sebastian Siebertz,
   Alexandre Vigny, "Constant round distributed domination on graph classes with bounded
   expansion", arXiv:2012.02701, https://arxiv.org/abs/2012.02701. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02701.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2: Preliminaries and Repaired Neighborhood-Domination Bounds

Formalization of the general Section 2 results (`main.tex:311-445`) of Simeon Kublenz,
Sebastian Siebertz, and Alexandre Vigny, *Constant round distributed domination on graph classes
with bounded expansion* (`arXiv:2012.02701`).

## Main results

- `card_vert_le_card_edge_add_one`, `minor_edge_add_supp_le`,
  `IsMinor.edgeSet_ncard_le_card_sub_one_of_isAcyclic`: cyclomatic inequalities for finite minors.
- `grad_le_three_of_minor_edge_bound`: planar-graph example (`main.tex:418-422`).
- `card_indep_badDomFrom_lt_ncard`: independent-set bound for `badDomFromSet`.
- `card_badDomFrom_le_repaired`, `card_augDomSet_le_repaired`, `card_badDomAll_le_repaired`:
  sharp Case-1 repairs of `lem:neighborhood-dom1` (`main.tex:369-371`) and
  `lem:neighborhood-dom2` (`main.tex:428-432`) keeping the exact threshold $2\nabla_1(G)$.
- `card_badDomAll_le_two_mul_dominationNumber_of_threshold`,
  `card_badDomAll_le_two_mul_dominationNumber_of_three_grad`: sharp Case-1 repairs of
  `lem:neighborhood-dom1` keeping the exact `2γ(G)` bound at threshold
  $2\nabla_1(G) + \nabla_0(G) \le 3\nabla_1(G)$.
-/

public section

namespace Papers.arxiv_2012_02701

open SimpleGraph

/-! ### Cyclomatic inequality for finite minors -/

section CyclomaticBound

variable {W V : Type*}

/-- Every finite connected graph has at least `|V| - 1` edges. -/
theorem card_vert_le_card_edge_add_one [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    Nat.card V ≤ G.edgeSet.ncard + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ (n : ℕ) (S : Finset V), S.Nonempty → (G.induce (S : Set V)).Connected →
      S.card = n → n ≤ (G.induce (S : Set V)).edgeFinset.card + 1 by
    have huniv : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
      have e : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
        { toEquiv := ⟨Subtype.val, fun x ↦ ⟨x, by simp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
          map_rel_iff' := Iff.rfl }
      exact (e.connected_iff).mpr hconn
    have hcard := h (Fintype.card V) Finset.univ (by
      have := hconn.nonempty
      exact Finset.univ_nonempty) huniv rfl
    have hedge :
        (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card = G.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
      have himg : G.edgeSet = (Sym2.map Subtype.val) ''
          (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          constructor
          · intro hab
            exact ⟨s(⟨a, by simp⟩, ⟨b, by simp⟩), hab, rfl⟩
          · rintro ⟨t, ht, hteq⟩
            induction t using Sym2.ind with
            | _ x y =>
              have hxy : G.Adj x.1 y.1 := ht
              rw [← hteq]
              exact hxy
      rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    rw [Nat.card_eq_fintype_card, ← hedge]
    exact hcard
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSne hSconn hScard
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    by_cases hn1 : n = 1
    · omega
    -- Pick an arbitrary vertex `v ∈ S`, consider components of `G.induce (S \ {v})`.
    obtain ⟨v₀, hv₀⟩ := hSne
    let S' : Finset V := S.erase v₀
    have hS'ne : S'.Nonempty := by
      have hcard' : S'.card = n - 1 := by rw [Finset.card_erase_of_mem hv₀, hScard]
      exact Finset.card_pos.mp (by omega)
    -- Choose a connected component `C` of `G.induce S'` and apply IH to `C` and `S \ C`.
    let G' := G.induce (S' : Set V)
    obtain ⟨w₀, hw₀⟩ := hS'ne
    let c₀ := G'.connectedComponentMk ⟨w₀, hw₀⟩
    let C : Finset V := S'.filter fun x ↦ ∃ hx : x ∈ S', G'.connectedComponentMk ⟨x, hx⟩ = c₀
    have hCsub : C ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset v₀ S)
    have hCne : C.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨hw₀, hw₀, rfl⟩⟩
    have hv₀_notC : v₀ ∉ C := fun hmem ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1 rfl
    have hC_lt : C.card < n := by
      rw [← hScard]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCsub, fun hEq ↦
        hv₀_notC (hEq ▸ hv₀)⟩)
    -- `G.induce C` is connected.
    have hCconn : (G.induce (C : Set V)).Connected := by
      rw [SimpleGraph.connected_iff]
      refine ⟨fun x y ↦ ?_, ⟨⟨w₀, Finset.mem_filter.mpr ⟨hw₀, hw₀, rfl⟩⟩⟩⟩
      have hx' := Finset.mem_filter.mp x.2
      have hy' := Finset.mem_filter.mp y.2
      obtain ⟨hxS', hxc⟩ := hx'.2
      obtain ⟨hyS', hyc⟩ := hy'.2
      have hreach : G'.Reachable ⟨x.1, hxS'⟩ ⟨y.1, hyS'⟩ :=
        SimpleGraph.ConnectedComponent.exact (hxc.trans hyc.symm)
      obtain ⟨p⟩ := hreach
      -- Lift walk `p` in `G'` to `G.induce C`.
      have hmemC : ∀ z ∈ p.support, z.1 ∈ C := by
        intro z hz
        refine Finset.mem_filter.mpr ⟨z.2, z.2, ?_⟩
        have hrz : G'.Reachable ⟨x.1, hxS'⟩ z :=
          ⟨p.takeUntil z hz⟩
        exact (SimpleGraph.ConnectedComponent.eq.mpr hrz).symm.trans hxc
      let f : ∀ (a b : S') (q : G'.Walk a b) (hsup : ∀ z ∈ q.support, z.1 ∈ C),
          (G.induce (C : Set V)).Reachable
            ⟨a.1, hsup a q.start_mem_support⟩ ⟨b.1, hsup b q.end_mem_support⟩ := by
        intro a b q
        induction q with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons a b d hadj q ihq =>
          intro hsup
          have haC : a.1 ∈ C := hsup a (by simp)
          have hbC : b.1 ∈ C := hsup b (by simp)
          have hsub : ∀ z ∈ q.support, z.1 ∈ C := fun z hz ↦ hsup z (by simp [hz])
          exact (SimpleGraph.Adj.reachable (show (G.induce (C : Set V)).Adj ⟨a.1, haC⟩ ⟨b.1, hbC⟩
            from hadj)).trans (ihq hsub)
      exact f ⟨x.1, hxS'⟩ ⟨y.1, hyS'⟩ p hmemC
    -- `S \ C` is nonempty (contains `v₀`) and `G.induce (S \ C)` is connected.
    let R : Finset V := S \ C
    have hRne : R.Nonempty := ⟨v₀, Finset.mem_sdiff.mpr ⟨hv₀, hv₀_notC⟩⟩
    have hR_lt : R.card < n := by
      have hsum : R.card + C.card = S.card := Finset.card_sdiff_add_card_eq_card hCsub
      have hposC : 0 < C.card := Finset.card_pos.mpr hCne
      omega
    have hRconn : (G.induce (R : Set V)).Connected := by
      rw [SimpleGraph.connected_iff]
      refine ⟨fun x y ↦ ?_, ⟨⟨v₀, Finset.mem_sdiff.mpr ⟨hv₀, hv₀_notC⟩⟩⟩⟩
      -- Every vertex in `R` reaches `v₀` inside `R` (a path in `S` to `v₀` cannot enter `C`
      -- without leaving `C` via `v₀`).
      have hreach_v0 : ∀ z : R,
          (G.induce (R : Set V)).Reachable z ⟨v₀, Finset.mem_sdiff.mpr ⟨hv₀, hv₀_notC⟩⟩ := by
        intro z
        have hzS : z.1 ∈ S := (Finset.mem_sdiff.mp z.2).1
        obtain ⟨p⟩ := hSconn ⟨z.1, hzS⟩ ⟨v₀, hv₀⟩
        -- Take the path `q = p.bypass` (simple path); if any vertex after `z` were in `C`, the
        -- first such vertex would be adjacent to a vertex of `S' \ C`, contradicting that `C` is a
        -- connected component of `G.induce S'`!
        let q := p.bypass
        have hq_in_R : ∀ u ∈ q.support, u.1 ∈ R := by
          -- Induction along `q` from the start `z`!
          have hwalk : ∀ (a b : S) (w : (G.induce (S : Set V)).Walk a b),
              b = ⟨v₀, hv₀⟩ → w.IsPath → a.1 ∈ R → ∀ u ∈ w.support, u.1 ∈ R := by
            intro a b w
            induction w with
            | nil =>
              intro _ _ ha u hu
              simp only [Walk.support_nil, List.mem_singleton] at hu
              subst hu
              exact ha
            | @cons a b d hadj w ihw =>
              intro hd hpath ha u hu
              subst hd
              have hne_av0 : a ≠ ⟨v₀, hv₀⟩ := by
                intro heq
                have hv0_mem : (⟨v₀, hv₀⟩ : S) ∈ w.support := w.end_mem_support
                have hnd := hpath.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (heq ▸ hv0_mem)
              have hbR : b.1 ∈ R := by
                refine Finset.mem_sdiff.mpr ⟨b.2, fun hbC ↦ ?_⟩
                have haS' : a.1 ∈ S' := Finset.mem_erase.mpr ⟨fun h ↦ hne_av0 (Subtype.ext h), a.2⟩
                have hb' := Finset.mem_filter.mp hbC
                obtain ⟨hbS', hbc⟩ := hb'.2
                have hadj' : G'.Adj ⟨a.1, haS'⟩ ⟨b.1, hbS'⟩ := hadj
                have hac : G'.connectedComponentMk ⟨a.1, haS'⟩ = c₀ :=
                  (SimpleGraph.ConnectedComponent.eq.mpr hadj'.reachable).trans hbc
                exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨haS', haS', hac⟩)
              simp only [Walk.support_cons, List.mem_cons] at hu
              rcases hu with rfl | hu'
              · exact ha
              · exact ihw rfl hpath.of_cons hbR u hu'
          exact hwalk ⟨z.1, hzS⟩ ⟨v₀, hv₀⟩ q rfl p.bypass_isPath z.2
        have hlift : ∀ (a b : S) (w : (G.induce (S : Set V)).Walk a b)
            (hsup : ∀ u ∈ w.support, u.1 ∈ R),
            (G.induce (R : Set V)).Reachable
              ⟨a.1, hsup a w.start_mem_support⟩ ⟨b.1, hsup b w.end_mem_support⟩ := by
          intro a b w
          induction w with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons a b d hadj w ihw =>
            intro hsup
            have haR : a.1 ∈ R := hsup a (by simp)
            have hbR : b.1 ∈ R := hsup b (by simp)
            exact (SimpleGraph.Adj.reachable
              (show (G.induce (R : Set V)).Adj ⟨a.1, haR⟩ ⟨b.1, hbR⟩ from hadj)).trans
              (ihw fun u hu ↦ hsup u (by simp [hu]))
        exact hlift ⟨z.1, hzS⟩ ⟨v₀, hv₀⟩ q hq_in_R
      exact (hreach_v0 x).trans (hreach_v0 y).symm
    -- There is at least one edge between `C` and `R` (since `S` is connected).
    have hex_cross : ∃ x ∈ C, ∃ y ∈ R, G.Adj x y := by
      obtain ⟨p⟩ := hSconn ⟨w₀, hCsub (Finset.mem_filter.mpr ⟨hw₀, hw₀, rfl⟩)⟩ ⟨v₀, hv₀⟩
      have hcross : ∀ (a b : S) (w : (G.induce (S : Set V)).Walk a b),
          a.1 ∈ C → b.1 ∈ R → ∃ x ∈ C, ∃ y ∈ R, G.Adj x y := by
        intro a b w
        induction w with
        | nil =>
          intro haC haR
          exact absurd haC (Finset.mem_sdiff.mp haR).2
        | @cons a b d hadj w ihw =>
          intro haC hdR
          by_cases hbC : b.1 ∈ C
          · exact ihw hbC hdR
          · exact ⟨a.1, haC, b.1, Finset.mem_sdiff.mpr ⟨b.2, hbC⟩, hadj⟩
      exact hcross _ _ p (Finset.mem_filter.mpr ⟨hw₀, hw₀, rfl⟩)
        (Finset.mem_sdiff.mpr ⟨hv₀, hv₀_notC⟩)
    obtain ⟨xc, hxc, yr, hyr, hxy⟩ := hex_cross
    -- Apply IH to `C` and `R`, and combine the 3 disjoint edge sets in `(G.induce S).edgeFinset`.
    have hIH_C := ih C.card hC_lt C hCne hCconn rfl
    have hIH_R := ih R.card hR_lt R hRne hRconn rfl
    let mapC : (G.induce (C : Set V)).edgeFinset → Sym2 S := fun e ↦
      e.1.map fun z ↦ ⟨z.1, hCsub z.2⟩
    let mapR : (G.induce (R : Set V)).edgeFinset → Sym2 S := fun e ↦
      e.1.map fun z ↦ ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩
    let EC : Finset (Sym2 S) := (G.induce (C : Set V)).edgeFinset.image
      (Sym2.map fun z : C ↦ (⟨z.1, hCsub z.2⟩ : S))
    let ER : Finset (Sym2 S) := (G.induce (R : Set V)).edgeFinset.image
      (Sym2.map fun z : R ↦ (⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ : S))
    let eCross : Sym2 S := s(⟨xc, hCsub hxc⟩, ⟨yr, (Finset.mem_sdiff.mp hyr).1⟩)
    have hEC_card : EC.card = (G.induce (C : Set V)).edgeFinset.card :=
      Finset.card_image_of_injective _ (Sym2.map.injective fun a b h ↦
        Subtype.ext (congrArg (Subtype.val : S → V) h))
    have hER_card : ER.card = (G.induce (R : Set V)).edgeFinset.card :=
      Finset.card_image_of_injective _ (Sym2.map.injective fun a b h ↦
        Subtype.ext (congrArg (Subtype.val : S → V) h))
    have hEC_sub : EC ⊆ (G.induce (S : Set V)).edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he' ⊢
        exact he'
    have hER_sub : ER ⊆ (G.induce (S : Set V)).edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he' ⊢
        exact he'
    have hcross_mem : eCross ∈ (G.induce (S : Set V)).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]
      exact hxy
    have hdisj_CR : Disjoint EC ER := by
      rw [Finset.disjoint_left]
      intro e heC heR
      rcases Finset.mem_image.mp heC with ⟨e1, _, rfl⟩
      rcases Finset.mem_image.mp heR with ⟨e2, _, heq⟩
      induction e1 using Sym2.ind with
      | _ a1 b1 =>
        induction e2 using Sym2.ind with
        | _ a2 b2 =>
          change s((⟨a2.1, (Finset.mem_sdiff.mp a2.2).1⟩ : S),
              ⟨b2.1, (Finset.mem_sdiff.mp b2.2).1⟩) =
            s((⟨a1.1, hCsub a1.2⟩ : S), ⟨b1.1, hCsub b1.2⟩) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · have h1v : a2.1 = a1.1 := congrArg (Subtype.val : S → V) h1
            exact (Finset.mem_sdiff.mp a2.2).2 (h1v.symm ▸ a1.2)
          · have h1v : a2.1 = b1.1 := congrArg (Subtype.val : S → V) h1
            exact (Finset.mem_sdiff.mp a2.2).2 (h1v.symm ▸ b1.2)
    have hcross_notC : eCross ∉ EC := by
      intro heC
      rcases Finset.mem_image.mp heC with ⟨e1, _, heq⟩
      induction e1 using Sym2.ind with
      | _ a1 b1 =>
        change s((⟨a1.1, hCsub a1.2⟩ : S), ⟨b1.1, hCsub b1.2⟩) = eCross at heq
        dsimp only [eCross] at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · have h2v : b1.1 = yr := congrArg (Subtype.val : S → V) h2
          exact (Finset.mem_sdiff.mp hyr).2 (h2v ▸ b1.2)
        · have h1v : a1.1 = yr := congrArg (Subtype.val : S → V) h1
          exact (Finset.mem_sdiff.mp hyr).2 (h1v ▸ a1.2)
    have hcross_notR : eCross ∉ ER := by
      intro heR
      rcases Finset.mem_image.mp heR with ⟨e2, _, heq⟩
      induction e2 using Sym2.ind with
      | _ a2 b2 =>
        change s((⟨a2.1, (Finset.mem_sdiff.mp a2.2).1⟩ : S),
            ⟨b2.1, (Finset.mem_sdiff.mp b2.2).1⟩) = eCross at heq
        dsimp only [eCross] at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · have h1v : a2.1 = xc := congrArg (Subtype.val : S → V) h1
          exact (Finset.mem_sdiff.mp a2.2).2 (h1v.symm ▸ hxc)
        · have h2v : b2.1 = xc := congrArg (Subtype.val : S → V) h2
          exact (Finset.mem_sdiff.mp b2.2).2 (h2v.symm ▸ hxc)
    have hsub_all : insert eCross (EC ∪ ER) ⊆ (G.induce (S : Set V)).edgeFinset :=
      Finset.insert_subset hcross_mem (Finset.union_subset hEC_sub hER_sub)
    have hcard_all := Finset.card_le_card hsub_all
    rw [Finset.card_insert_of_notMem (by simp [hcross_notC, hcross_notR]),
      Finset.card_union_of_disjoint hdisj_CR, hEC_card, hER_card] at hcard_all
    have hsum : R.card + C.card = n := by
      rw [← hScard]
      exact Finset.card_sdiff_add_card_eq_card hCsub
    omega

/-- General cyclomatic inequality for any finite minor model `B` of `H` in `G`:
$|E(H)| + |\bigcup_u B_u| \le |E(G[\bigcup_u B_u])| + |V(H)|$. -/
theorem minor_edge_add_supp_le [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : SimpleGraph.IsMinorModel H G B) :
    H.edgeSet.ncard + (⋃ u : W, B u).ncard ≤
      (G.induce (⋃ u : W, B u)).edgeSet.ncard + Nat.card W := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have : Fintype V := Fintype.ofFinite V
  let U : Set V := ⋃ u : W, B u
  -- Map each edge of `H` to a witnessing edge of `G.induce U` across distinct branch sets.
  have hwit : ∀ e ∈ H.edgeFinset, ∃ s ∈ (G.induce U).edgeFinset,
      ∃ (u v : W), e = s(u, v) ∧
        ∃ (x y : U), s = s(x, y) ∧ x.1 ∈ B u ∧ y.1 ∈ B v := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj he
      refine ⟨s(⟨x, Set.mem_iUnion.mpr ⟨u, hx⟩⟩, ⟨y, Set.mem_iUnion.mpr ⟨v, hy⟩⟩), ?_,
        u, v, rfl, ⟨x, Set.mem_iUnion.mpr ⟨u, hx⟩⟩, ⟨y, Set.mem_iUnion.mpr ⟨v, hy⟩⟩, rfl, hx, hy⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact hxy
  choose witEdge hwit_mem hwit_spec using hwit
  let E_cross : Finset (Sym2 U) := H.edgeFinset.attach.image fun e ↦ witEdge e.1 e.2
  -- Witness map is injective because branch sets are pairwise disjoint.
  have hwit_inj : Function.Injective fun e : {e // e ∈ H.edgeFinset} ↦ witEdge e.1 e.2 := by
    intro e₁ e₂ heq
    obtain ⟨u₁, v₁, he₁, x₁, y₁, hs₁, hx₁, hy₁⟩ := hwit_spec e₁.1 e₁.2
    obtain ⟨u₂, v₂, he₂, x₂, y₂, hs₂, hx₂, hy₂⟩ := hwit_spec e₂.1 e₂.2
    have hpair : s(x₁, y₁) = s(x₂, y₂) := hs₁.symm.trans (heq.trans hs₂)
    have huniq : ∀ (a b : W) (z : V), z ∈ B a → z ∈ B b → a = b := by
      intro a b z hza hzb
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) hza hzb
    rw [Sym2.eq_iff] at hpair
    apply Subtype.ext
    rw [he₁, he₂]
    rcases hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hxv : x₁.1 = x₂.1 := congrArg (Subtype.val : U → V) hx
      have hyv : y₁.1 = y₂.1 := congrArg (Subtype.val : U → V) hy
      have hu : u₁ = u₂ := huniq u₁ u₂ x₂.1 (hxv ▸ hx₁) hx₂
      have hv : v₁ = v₂ := huniq v₁ v₂ y₂.1 (hyv ▸ hy₁) hy₂
      rw [hu, hv]
    · have hxv : x₁.1 = y₂.1 := congrArg (Subtype.val : U → V) hx
      have hyv : y₁.1 = x₂.1 := congrArg (Subtype.val : U → V) hy
      have hu : u₁ = v₂ := huniq u₁ v₂ y₂.1 (hxv ▸ hx₁) hy₂
      have hv : v₁ = u₂ := huniq v₁ u₂ x₂.1 (hyv ▸ hy₁) hx₂
      rw [hu, hv, Sym2.eq_swap]
  have hEcross_card : E_cross.card = H.edgeFinset.card := by
    rw [Finset.card_image_of_injective _ hwit_inj, Finset.card_attach]
  -- Internal edges of each branch set `B u` inside `(G.induce U).edgeFinset`.
  let E_in : W → Finset (Sym2 U) := fun u ↦
    (G.induce (B u)).edgeFinset.image
      (Sym2.map fun z : B u ↦ (⟨z.1, Set.mem_iUnion.mpr ⟨u, z.2⟩⟩ : U))
  have hEin_card : ∀ u : W, (E_in u).card = (G.induce (B u)).edgeSet.ncard := by
    intro u
    dsimp only [E_in]
    have hinj : Function.Injective (fun z : B u ↦ (⟨z.1, Set.mem_iUnion.mpr ⟨u, z.2⟩⟩ : U)) :=
      fun a b h ↦ Subtype.ext (congrArg (Subtype.val : U → V) h)
    rw [Finset.card_image_of_injective _ (Sym2.map.injective hinj),
      ← Set.ncard_coe_finset, coe_edgeFinset]
  have hEin_sub : ∀ u : W, E_in u ⊆ (G.induce U).edgeFinset := by
    intro u s hs
    rcases Finset.mem_image.mp hs with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he' ⊢
      exact he'
  have hEcross_sub : E_cross ⊆ (G.induce U).edgeFinset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨e, _, rfl⟩
    exact hwit_mem e.1 e.2
  -- Internal edge sets `E_in u` are pairwise disjoint and disjoint from `E_cross`.
  have hEin_disj : Pairwise fun u v : W ↦ Disjoint (E_in u) (E_in v) := by
    intro u v hne
    rw [Finset.disjoint_left]
    intro s hsu hsv
    rcases Finset.mem_image.mp hsu with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp hsv with ⟨e₂, _, heq⟩
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        change s((⟨a₂.1, Set.mem_iUnion.mpr ⟨v, a₂.2⟩⟩ : U),
            ⟨b₂.1, Set.mem_iUnion.mpr ⟨v, b₂.2⟩⟩) =
          s((⟨a₁.1, Set.mem_iUnion.mpr ⟨u, a₁.2⟩⟩ : U),
            ⟨b₁.1, Set.mem_iUnion.mpr ⟨u, b₁.2⟩⟩) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have h1v : a₂.1 = a₁.1 := congrArg (Subtype.val : U → V) h1
          exact Set.disjoint_left.mp (hB.disjoint hne) a₁.2 (h1v ▸ a₂.2)
        · have h1v : a₂.1 = b₁.1 := congrArg (Subtype.val : U → V) h1
          exact Set.disjoint_left.mp (hB.disjoint hne) b₁.2 (h1v ▸ a₂.2)
  have hcross_disj : ∀ u : W, Disjoint E_cross (E_in u) := by
    intro u
    rw [Finset.disjoint_left]
    intro s hsc hsu
    rcases Finset.mem_image.mp hsc with ⟨e, _, rfl⟩
    rcases Finset.mem_image.mp hsu with ⟨e', _, heq⟩
    obtain ⟨u₁, v₁, he₁, x₁, y₁, hs₁, hx₁, hy₁⟩ := hwit_spec e.1 e.2
    have huv_ne : u₁ ≠ v₁ := by
      have hadj : H.Adj u₁ v₁ := by
        have hm := e.2
        rw [he₁, SimpleGraph.mem_edgeFinset] at hm
        exact hm
      exact hadj.ne
    induction e' using Sym2.ind with
    | _ a b =>
      have hpair : s(x₁, y₁) =
          s((⟨a.1, Set.mem_iUnion.mpr ⟨u, a.2⟩⟩ : U), ⟨b.1, Set.mem_iUnion.mpr ⟨u, b.2⟩⟩) :=
        hs₁.symm.trans heq.symm
      rw [Sym2.eq_iff] at hpair
      have huniq : ∀ (p q : W) (z : V), z ∈ B p → z ∈ B q → p = q := by
        intro p q z hzp hzq
        by_contra hne
        exact Set.disjoint_left.mp (hB.disjoint hne) hzp hzq
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1v : x₁.1 = a.1 := congrArg (Subtype.val : U → V) h1
        have h2v : y₁.1 = b.1 := congrArg (Subtype.val : U → V) h2
        have hu1 : u₁ = u := huniq u₁ u a.1 (h1v ▸ hx₁) a.2
        have hv1 : v₁ = u := huniq v₁ u b.1 (h2v ▸ hy₁) b.2
        exact huv_ne (hu1.trans hv1.symm)
      · have h1v : x₁.1 = b.1 := congrArg (Subtype.val : U → V) h1
        have h2v : y₁.1 = a.1 := congrArg (Subtype.val : U → V) h2
        have hu1 : u₁ = u := huniq u₁ u b.1 (h1v ▸ hx₁) b.2
        have hv1 : v₁ = u := huniq v₁ u a.1 (h2v ▸ hy₁) a.2
        exact huv_ne (hu1.trans hv1.symm)
  -- Combine `E_cross` and `⋃ u, E_in u` inside `(G.induce U).edgeFinset`.
  let E_all := E_cross ∪ Finset.univ.biUnion E_in
  have hsub : E_all ⊆ (G.induce U).edgeFinset :=
    Finset.union_subset hEcross_sub (Finset.biUnion_subset.mpr fun u _ ↦ hEin_sub u)
  have hdisj_union : Disjoint E_cross (Finset.univ.biUnion E_in) := by
    rw [Finset.disjoint_right]
    intro s hs hsc
    rcases Finset.mem_biUnion.mp hs with ⟨u, _, hsu⟩
    exact Finset.disjoint_left.mp (hcross_disj u) hsc hsu
  have hcard_le : E_cross.card + ∑ u : W, (E_in u).card ≤ (G.induce U).edgeFinset.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_union,
      Finset.card_biUnion (fun u _ v _ hne ↦ hEin_disj hne)] at h1
    exact h1
  -- Apply `card_vert_le_card_edge_add_one` to each branch set `B u`.
  have hbranch : ∀ u : W, (B u).ncard ≤ (E_in u).card + 1 := by
    intro u
    rw [hEin_card u]
    have h := card_vert_le_card_edge_add_one (hB.connected u)
    rw [Nat.card_coe_set_eq] at h
    exact h
  have hsum_branch : ∑ u : W, (B u).ncard ≤ (∑ u : W, (E_in u).card) + Fintype.card W := by
    calc ∑ u : W, (B u).ncard
        ≤ ∑ u : W, ((E_in u).card + 1) := Finset.sum_le_sum fun u _ ↦ hbranch u
      _ = (∑ u : W, (E_in u).card) + Fintype.card W := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  -- Compute `U.ncard = ∑ u, (B u).ncard`.
  have hU_card : U.ncard = ∑ u : W, (B u).ncard := by
    have htoF : U.toFinset = Finset.univ.biUnion (fun u : W ↦ (B u).toFinset) := by
      ext x
      simp [U]
    rw [Set.ncard_eq_toFinset_card', htoF, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ ↦ (Set.ncard_eq_toFinset_card' (B u)).symm
    · intro u _ v _ hne
      change Disjoint (B u).toFinset (B v).toFinset
      rw [Set.disjoint_toFinset]
      exact hB.disjoint hne
  have hH_edge : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
  have hU_edge : (G.induce U).edgeSet.ncard = (G.induce U).edgeFinset.card := by
    rw [← Set.ncard_coe_finset (G.induce U).edgeFinset, coe_edgeFinset]
  rw [hH_edge, hU_card, hU_edge, Nat.card_eq_fintype_card, ← hEcross_card]
  omega

/-- Every minor of an acyclic finite graph `G` has at most `|V(H)| - 1` edges
(when `Nonempty W`). -/
theorem IsMinor.edgeSet_ncard_le_card_sub_one_of_isAcyclic [Finite W] [Nonempty W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (hmin : SimpleGraph.IsMinor H G)
    (hacyc : G.IsAcyclic) : H.edgeSet.ncard + 1 ≤ Nat.card W := by
  classical
  rcases hmin with ⟨B, hB⟩
  let U : Set V := ⋃ u : W, B u
  have hcyc := minor_edge_add_supp_le hB
  -- `G.induce U` is acyclic, hence `1`-degenerate, hence has at most `|U| - 1` edges!
  have hUacyc : (G.induce U).IsAcyclic := by
    intro v c hc
    exact hacyc (c.map (SimpleGraph.Embedding.induce (G := G) U).toHom)
      (hc.map (SimpleGraph.Embedding.induce (G := G) U).injective)
  have hUdeg : (G.induce U).IsDegenerate 1 := hUacyc.isDegenerate_one
  rcases hUdeg with ⟨ord, hord⟩
  have : Fintype U := Fintype.ofFinite U
  have hUedge : (G.induce U).edgeSet.ncard ≤ U.ncard - 1 := by
    have h1 := hord.card_edgeFinset_le_mul_sub_one
    rw [one_mul, ← Set.ncard_coe_finset, coe_edgeFinset] at h1
    simpa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using h1
  have hUne : 1 ≤ U.ncard := by
    obtain ⟨w₀⟩ := ‹Nonempty W›
    obtain ⟨v₀, hv₀⟩ := hB.nonempty w₀
    exact (Set.ncard_pos (Set.toFinite U)).mpr ⟨v₀, Set.mem_iUnion.mpr ⟨w₀, hv₀⟩⟩
  change H.edgeSet.ncard + U.ncard ≤ (G.induce U).edgeSet.ncard + Nat.card W at hcyc
  omega

end CyclomaticBound

/-! ### Planar-graph example (`main.tex:418-422`) -/

section PlanarExample

variable {V : Type*}

/-- Planar-graph example (`main.tex:418-422`): if every minor `H` of `G` with at least `3`
vertices has at most `3|V(H)| - 6` edges, then $\nabla_r(G) \le 3$ for all `r` and
$2\nabla_1(G) \le 6$. -/
theorem grad_le_three_of_minor_edge_bound [Finite V] {G : SimpleGraph V}
    (hminor : ∀ (n : ℕ) (H : SimpleGraph (Fin n)), 3 ≤ n → SimpleGraph.IsMinor H G →
      H.edgeSet.ncard ≤ 3 * n - 6) :
    (∀ r : ℕ, grad G r ≤ 3) ∧ 2 * grad G 1 ≤ 6 := by
  have hbound : ∀ r : ℕ, grad G r ≤ 3 := by
    intro r
    rw [grad_le_iff (by norm_num)]
    intro n H hn0 hmin
    by_cases hn3 : 3 ≤ n
    · have h1 := hminor n H hn3 hmin.isMinor
      have h2 : H.edgeSet.ncard ≤ 3 * n := h1.trans (Nat.sub_le _ _)
      exact_mod_cast h2
    · -- For `n ∈ {1, 2}`, `|E(H)| ≤ n * (n - 1) / 2 ≤ 3 * n`.
      classical
      have hcard : H.edgeSet.ncard = H.edgeFinset.card := by
        rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
      have hsum : 2 * H.edgeFinset.card = ∑ v : Fin n, H.degree v :=
        (SimpleGraph.sum_degrees_eq_twice_card_edges H).symm
      have hdeg : ∑ v : Fin n, H.degree v ≤ ∑ _v : Fin n, 2 :=
        Finset.sum_le_sum fun v _ ↦ by
          have := H.degree_lt_card_verts v
          rw [Fintype.card_fin] at this
          omega
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdeg
      have hle : H.edgeSet.ncard ≤ 3 * n := by omega
      exact_mod_cast hle
  exact ⟨hbound, by linarith [hbound 1]⟩

end PlanarExample

/-! ### Sharp Case-1 Repairs for `lem:neighborhood-dom1` and `lem:neighborhood-dom2` -/

section NeighborhoodDomRepairs

variable {V : Type*}

/-- Core `1`-shallow minor lemma: for any nonempty dominating set `D` and any independent set
`I ⊆ badDomFromSet G D (2 * grad G 1) \ D`, we have $|I| < |D|$. -/
theorem card_indep_badDomFrom_lt_ncard [Finite V] {G : SimpleGraph V} {D I : Set V}
    (hD : G.IsDominatingSet D) (hDne : D.Nonempty) (hIndep : G.IsIndepSet I)
    (hIsub : I ⊆ badDomFromSet G D (2 * grad G 1)) (hIdisj : Disjoint I D) :
    I.ncard < D.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hge
  push Not at hge
  let γ := D.ncard
  let m := I.ncard
  have hγ_pos : 0 < γ := (Set.ncard_pos (Set.toFinite D)).mpr hDne
  have hm_pos : 0 < m := lt_of_lt_of_le hγ_pos hge
  let eD' : Fin γ ≃ D :=
    (Fintype.equivFinOfCardEq (by simp [γ, Set.ncard_eq_toFinset_card'])).symm
  let eI' : Fin m ≃ I :=
    (Fintype.equivFinOfCardEq (by simp [m, Set.ncard_eq_toFinset_card'])).symm
  -- Build branch sets on `W = Fin m ⊕ Fin γ`.
  let B : Fin m ⊕ Fin γ → Set V
    | Sum.inl i => {(eI' i).1}
    | Sum.inr j => insert (eD' j).1
        {x ∈ G.neighborSet (eD' j).1 |
          x ∉ I ∧ x ∉ D ∧ ∀ k : Fin γ, k < j → x ∉ closedNeighborSet G (eD' k).1}
  -- Build bipartite graph `H` on `Fin m ⊕ Fin γ` recording adjacencies between `B (inl i)` and
  -- `B (inr j)`.
  let H : SimpleGraph (Fin m ⊕ Fin γ) :=
    { Adj := fun a b ↦
        match a, b with
        | Sum.inl i, Sum.inr j => ∃ y ∈ B (Sum.inr j), G.Adj (eI' i).1 y
        | Sum.inr j, Sum.inl i => ∃ y ∈ B (Sum.inr j), G.Adj (eI' i).1 y
        | _, _ => False
      symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
      loopless := ⟨fun a h ↦ by cases a <;> exact h⟩ }
  -- Step 1: Verify `IsShallowMinorModel 1 H G B`.
  have hModel : IsShallowMinorModel 1 H G B := by
    rw [isShallowMinorModel_one_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro u
      cases u with
      | inl i =>
        refine ⟨(eI' i).1, rfl, fun x hx ↦ ?_⟩
        rw [Set.mem_singleton_iff] at hx
        exact mem_closedNeighborSet.mpr (Or.inl hx)
      | inr j =>
        refine ⟨(eD' j).1, Set.mem_insert _ _, fun x hx ↦ ?_⟩
        rcases hx with rfl | hx
        · exact self_mem_closedNeighborSet G _
        · exact mem_closedNeighborSet.mpr (Or.inr hx.1)
    · intro u v hne
      rw [Set.disjoint_left]
      cases u with
      | inl i₁ =>
        cases v with
        | inl i₂ =>
          intro x hx1 hx2
          rw [Set.mem_singleton_iff] at hx1 hx2
          exact hne (congrArg Sum.inl (eI'.injective (Subtype.ext (hx1.symm.trans hx2))))
        | inr j =>
          intro x hx1 hx2
          rw [Set.mem_singleton_iff] at hx1
          subst hx1
          rcases hx2 with heq | hx2
          · exact Set.disjoint_left.mp hIdisj (eI' i₁).2 (heq ▸ (eD' j).2)
          · exact hx2.2.1 (eI' i₁).2
      | inr j₁ =>
        cases v with
        | inl i₂ =>
          intro x hx1 hx2
          rw [Set.mem_singleton_iff] at hx2
          subst hx2
          rcases hx1 with heq | hx1
          · exact Set.disjoint_left.mp hIdisj (eI' i₂).2 (heq ▸ (eD' j₁).2)
          · exact hx1.2.1 (eI' i₂).2
        | inr j₂ =>
          have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inr h)
          intro x hx1 hx2
          rcases hx1 with rfl | hx1
          · rcases hx2 with heq | hx2
            · exact hjne (eD'.injective (Subtype.ext heq))
            · exact hx2.2.2.1 (eD' j₁).2
          · rcases hx2 with rfl | hx2
            · exact hx1.2.2.1 (eD' j₂).2
            · rcases lt_or_gt_of_ne hjne with hlt | hgt
              · exact hx2.2.2.2 j₁ hlt (mem_closedNeighborSet.mpr (Or.inr hx1.1))
              · exact hx1.2.2.2 j₂ hgt (mem_closedNeighborSet.mpr (Or.inr hx2.1))
    · intro u v huv
      cases u with
      | inl i =>
        cases v with
        | inl _ => exact huv.elim
        | inr j =>
          obtain ⟨y, hy, hadj⟩ := huv
          exact ⟨(eI' i).1, rfl, y, hy, hadj⟩
      | inr j =>
        cases v with
        | inl i =>
          obtain ⟨y, hy, hadj⟩ := huv
          exact ⟨y, hy, (eI' i).1, rfl, hadj.symm⟩
        | inr _ => exact huv.elim
  -- Step 2: Every vertex `w ∈ V \ I` lies in some `B (Sum.inr j)`.
  have hpart : ∀ w : V, w ∉ I → ∃ j : Fin γ, w ∈ B (Sum.inr j) := by
    intro w hwI
    by_cases hwD : w ∈ D
    · refine ⟨eD'.symm ⟨w, hwD⟩, Set.mem_insert_iff.mpr (Or.inl ?_)⟩
      simp
    · have hex : ∃ n : ℕ, ∃ hn : n < γ, w ∈ closedNeighborSet G (eD' ⟨n, hn⟩).1 := by
        rcases (SimpleGraph.isDominatingSet_iff.mp hD) w with h | ⟨d, hd, hadj⟩
        · exact absurd h hwD
        · let j := eD'.symm ⟨d, hd⟩
          refine ⟨j.1, j.2, mem_closedNeighborSet.mpr (Or.inr ?_)⟩
          have heq : (eD' j).1 = d := by simp [j]
          rw [heq]
          exact hadj.symm
      let n₀ := Nat.find hex
      obtain ⟨hn₀, hw_cov⟩ := Nat.find_spec hex
      refine ⟨⟨n₀, hn₀⟩, Set.mem_insert_iff.mpr (Or.inr ⟨?_, hwI, hwD, ?_⟩)⟩
      · rcases mem_closedNeighborSet.mp hw_cov with heq | hadj
        · exact absurd (heq ▸ (eD' ⟨n₀, hn₀⟩).2) hwD
        · exact hadj
      · intro k hk hcov
        exact Nat.find_min hex hk ⟨k.2, hcov⟩
  -- Step 3: For every `i : Fin m`, `2 * grad G 1 < H.degree (Sum.inl i)`.
  have hdeg_gt : ∀ i : Fin m, 2 * grad G 1 < (H.degree (Sum.inl i) : ℝ) := by
    intro i
    let J : Finset (Fin γ) := Finset.univ.filter fun j ↦ H.Adj (Sum.inl i) (Sum.inr j)
    let Z : Set V := (fun j : Fin γ ↦ (eD' j).1) '' (J : Set (Fin γ))
    have hZsub : Z ⊆ D := by
      rintro _ ⟨j, _, rfl⟩
      exact (eD' j).2
    have hZnot : (eI' i).1 ∉ Z := fun hmem ↦ Set.disjoint_left.mp hIdisj (eI' i).2 (hZsub hmem)
    have hZcov : IsCover G Z (G.neighborSet (eI' i).1) := by
      rw [isCover_iff]
      intro w hw
      have hwI : w ∉ I := fun hwI ↦ hIndep (eI' i).2 hwI hw.ne hw
      obtain ⟨j, hj⟩ := hpart w hwI
      have hadjH : H.Adj (Sum.inl i) (Sum.inr j) := ⟨w, hj, hw⟩
      have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadjH⟩
      have hdZ : (eD' j).1 ∈ Z := ⟨j, hjJ, rfl⟩
      rcases hj with rfl | hj'
      · exact Or.inl hdZ
      · exact Or.inr ⟨(eD' j).1, hdZ, hj'.1⟩
    have hZcard : Z.ncard = H.degree (Sum.inl i) := by
      have hinj : Function.Injective fun j : Fin γ ↦ (eD' j).1 :=
        fun a b h ↦ eD'.injective (Subtype.ext h)
      rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      have hnf : H.neighborFinset (Sum.inl i) = J.image Sum.inr := by
        ext x
        rw [SimpleGraph.mem_neighborFinset]
        cases x with
        | inl i' => simp [H]
        | inr j => simp [J]
      rw [hnf, Finset.card_image_of_injective _ Sum.inr_injective]
    have hbad := hIsub (eI' i).2
    rw [mem_badDomFromSet_iff] at hbad
    by_contra hle
    push Not at hle
    apply hbad
    refine ⟨Z, Set.toFinite Z, hZsub, hZnot, ?_, hZcov⟩
    rw [hZcard]
    exact hle
  -- Step 4: Count edges of `H` and contradict `grad G 1`.
  have hbip : H.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    { disjoint := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
      mem_of_adj := by
        intro a b hab
        cases a <;> cases b
        · exact hab.elim
        · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
        · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
        · exact hab.elim }
  have hsum_edges : ∑ i : Fin m, H.degree (Sum.inl i) = H.edgeFinset.card := by
    have h1 := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges (G := H)
      (s := Finset.univ.image Sum.inl) (t := Finset.univ.image Sum.inr)
      (by simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hbip)
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h)] at h1
    exact h1
  have hE_gt : (2 * grad G 1) * (m : ℝ) < (H.edgeSet.ncard : ℝ) := by
    have h1 : (∑ _i : Fin m, (2 * grad G 1 : ℝ)) < ∑ i : Fin m, (H.degree (Sum.inl i) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩)
        (fun i _ ↦ hdeg_gt i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
      ← Nat.cast_sum, hsum_edges, ← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset] at h1
    exact h1
  have hE_le : (H.edgeSet.ncard : ℝ) ≤ grad G 1 * (Nat.card (Fin m ⊕ Fin γ) : ℝ) :=
    edgeSet_ncard_le_grad_mul (isShallowMinor_iff.mpr ⟨B, hModel⟩)
  have hcard_sum : (Nat.card (Fin m ⊕ Fin γ) : ℝ) = (m : ℝ) + (γ : ℝ) := by
    simp [Nat.card_eq_fintype_card]
  rw [hcard_sum] at hE_le
  have hγ_le_m : (γ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
  have hgrad_nn : 0 ≤ grad G 1 := grad_nonneg G 1
  nlinarith

private lemma isEmpty_of_isDominatingSet_empty {G : SimpleGraph V} {D : Set V}
    (hD : G.IsDominatingSet D) (hDne : ¬ D.Nonempty) : IsEmpty V := by
  by_contra hne
  rw [not_isEmpty_iff] at hne
  exact hDne hD.nonempty

private lemma card_badDomFrom_sdiff_le [Finite V] {G : SimpleGraph V} {D : Set V}
    (hD : G.IsDominatingSet D) (hDne : D.Nonempty) :
    (badDomFromSet G D (2 * grad G 1) \ D).ncard ≤
      (Nat.floor (2 * grad G 0) + 1) * (D.ncard - 1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let A : Set V := badDomFromSet G D (2 * grad G 1) \ D
  let d : ℕ := Nat.floor (2 * grad G 0)
  have hdeg_le : G.degeneracy ≤ d := Nat.le_floor (degeneracy_le_two_mul_grad_zero G)
  obtain ⟨f⟩ :=
    ((SimpleGraph.isDegenerate_degeneracy_of_finite G).mono hdeg_le).colorable_of_finite
  have hclass_le : ∀ c : Fin (d + 1), (A ∩ {v : V | f v = c}).ncard ≤ D.ncard - 1 := by
    intro c
    have hInd : G.IsIndepSet (A ∩ {v : V | f v = c}) :=
      fun u hu v hv _ hadj ↦ f.valid hadj (hu.2.trans hv.2.symm)
    have hlt := card_indep_badDomFrom_lt_ncard hD hDne hInd
      (Set.inter_subset_left.trans Set.sdiff_subset)
      (Set.disjoint_of_subset_left Set.inter_subset_left disjoint_sdiff_self_left)
    omega
  have htoF : A.toFinset = Finset.univ.biUnion (fun c : Fin (d + 1) ↦
      (A ∩ {v : V | f v = c}).toFinset) := by
    ext v
    simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hv ↦ ⟨f v, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  rw [Set.ncard_eq_toFinset_card', htoF]
  calc (Finset.univ.biUnion fun c : Fin (d + 1) ↦ (A ∩ {v : V | f v = c}).toFinset).card
      ≤ ∑ c : Fin (d + 1), (A ∩ {v : V | f v = c}).toFinset.card := Finset.card_biUnion_le
    _ = ∑ c : Fin (d + 1), (A ∩ {v : V | f v = c}).ncard :=
        Finset.sum_congr rfl fun c _ ↦ (Set.ncard_eq_toFinset_card' _).symm
    _ ≤ ∑ _c : Fin (d + 1), (D.ncard - 1) := Finset.sum_le_sum fun c _ ↦ hclass_le c
    _ = (d + 1) * (D.ncard - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Sharp Case-1 repair of `lem:neighborhood-dom2` (`main.tex:428-432`): for any dominating set `D`
of `G`, the number of vertices whose open neighborhood cannot be covered by at most `2∇₁(G)`
vertices from `D \ {v}` is at most `|D| + (⌊2∇₀(G)⌋ + 1) * (|D| - 1)`. -/
theorem card_badDomFrom_le_repaired [Finite V] {G : SimpleGraph V} {D : Set V}
    (hD : G.IsDominatingSet D) :
    (badDomFromSet G D (2 * grad G 1)).ncard ≤
      D.ncard + (Nat.floor (2 * grad G 0) + 1) * (D.ncard - 1) := by
  by_cases hDne : D.Nonempty
  · have hsub_union : badDomFromSet G D (2 * grad G 1) ⊆
        D ∪ (badDomFromSet G D (2 * grad G 1) \ D) := by
      intro v hv
      by_cases hvD : v ∈ D
      · exact Or.inl hvD
      · exact Or.inr ⟨hv, hvD⟩
    have hsplit : (badDomFromSet G D (2 * grad G 1)).ncard ≤
        D.ncard + (badDomFromSet G D (2 * grad G 1) \ D).ncard :=
      (Set.ncard_le_ncard hsub_union (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    exact hsplit.trans (Nat.add_le_add_left (card_badDomFrom_sdiff_le hD hDne) D.ncard)
  · have : IsEmpty V := isEmpty_of_isDominatingSet_empty hD hDne
    have hemp : badDomFromSet G D (2 * grad G 1) = ∅ := Set.eq_empty_of_isEmpty _
    simp [hemp]

/-- Sharp Case-1 bound on $D' = D \cup \hat{D}$ (`main.tex:439-441`):
$|D'| \le (\lfloor 2\nabla_0(G) \rfloor + 2) \cdot |D|$. -/
theorem card_augDomSet_le_repaired [Finite V] {G : SimpleGraph V} {D : Set V}
    (hD : G.IsDominatingSet D) :
    (augDomSet G D (2 * grad G 1)).ncard ≤ (Nat.floor (2 * grad G 0) + 2) * D.ncard := by
  by_cases hDne : D.Nonempty
  · have hsub : augDomSet G D (2 * grad G 1) ⊆
        D ∪ (badDomFromSet G D (2 * grad G 1) \ D) := by
      intro v hv
      rcases mem_augDomSet_iff.mp hv with h | h
      · exact Or.inl h
      · by_cases hvD : v ∈ D
        · exact Or.inl hvD
        · exact Or.inr ⟨h, hvD⟩
    have hD_le : (augDomSet G D (2 * grad G 1)).ncard ≤
        D.ncard + (badDomFromSet G D (2 * grad G 1) \ D).ncard :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hA_le := card_badDomFrom_sdiff_le hD hDne
    have hmul : (Nat.floor (2 * grad G 0) + 1) * (D.ncard - 1) ≤
        (Nat.floor (2 * grad G 0) + 1) * D.ncard :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc (augDomSet G D (2 * grad G 1)).ncard
        ≤ D.ncard + (badDomFromSet G D (2 * grad G 1) \ D).ncard := hD_le
      _ ≤ D.ncard + (Nat.floor (2 * grad G 0) + 1) * D.ncard :=
          Nat.add_le_add_left (hA_le.trans hmul) _
      _ = (Nat.floor (2 * grad G 0) + 2) * D.ncard := by ring
  · have : IsEmpty V := isEmpty_of_isDominatingSet_empty hD hDne
    have hemp : augDomSet G D (2 * grad G 1) = ∅ := Set.eq_empty_of_isEmpty _
    simp [hemp]

/-- Sharp Case-1 repair of `lem:neighborhood-dom1` (`main.tex:369-371`) keeping the exact
threshold $2\nabla_1(G)$:
$|D_1| \le \gamma(G) + (\lfloor 2\nabla_0(G) \rfloor + 1)(\gamma(G) - 1)$. -/
theorem card_badDomAll_le_repaired [Finite V] (G : SimpleGraph V) :
    (badDomAllSet G (2 * grad G 1)).ncard ≤
      dominationNumber G + (Nat.floor (2 * grad G 0) + 1) * (dominationNumber G - 1) := by
  obtain ⟨D, hD, hDcard⟩ := exists_min_isDominatingSet G
  rw [← hDcard]
  exact (Set.ncard_le_ncard (badDomAllSet_subset_badDomFromSet G D (2 * grad G 1))
    (Set.toFinite _)).trans (card_badDomFrom_le_repaired hD)

/-- Alternative sharp Case-1 repair of `lem:neighborhood-dom1` (`main.tex:369-371`) preserving
the exact `2γ(G)` vertex bound by increasing the threshold from $2\nabla_1(G)$ to
$2\nabla_1(G) + \nabla_0(G)$ (hence also $3\nabla_1(G)$). -/
theorem card_badDomAll_le_two_mul_dominationNumber_of_threshold [Finite V] (G : SimpleGraph V) :
    (badDomAllSet G (2 * grad G 1 + grad G 0)).ncard ≤ 2 * dominationNumber G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨D, hD, hDcard⟩ := exists_min_isDominatingSet G
  rw [← hDcard]
  by_cases hDne : D.Nonempty
  · by_contra hgt
    push Not at hgt
    let Bset := badDomAllSet G (2 * grad G 1 + grad G 0)
    let γ := D.ncard
    have hγ_pos : 0 < γ := (Set.ncard_pos (Set.toFinite D)).mpr hDne
    have hdiff_ge : γ ≤ (Bset \ D).ncard := by
      have hsub : Bset ⊆ D ∪ (Bset \ D) := fun v hv ↦
        if hvD : v ∈ D then Or.inl hvD else Or.inr ⟨hv, hvD⟩
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le D (Bset \ D))
      change 2 * γ < Bset.ncard at hgt
      change Bset.ncard ≤ γ + (Bset \ D).ncard at hle
      omega
    -- Choose a subset `A ⊆ Bset \ D` of exact cardinality `γ`.
    obtain ⟨A, hAsub, hAcard⟩ := Set.exists_subset_card_eq hdiff_ge
    have hAdisj : Disjoint A D :=
      Set.disjoint_of_subset_left hAsub disjoint_sdiff_self_left
    let eD' : Fin γ ≃ D :=
      (Fintype.equivFinOfCardEq (by simp [γ, Set.ncard_eq_toFinset_card'])).symm
    let eA' : Fin γ ≃ A :=
      (Fintype.equivFinOfCardEq (by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hAcard])).symm
    let Br : Fin γ ⊕ Fin γ → Set V
      | Sum.inl i => {(eA' i).1}
      | Sum.inr j => insert (eD' j).1
          {x ∈ G.neighborSet (eD' j).1 |
            x ∉ A ∧ x ∉ D ∧ ∀ k : Fin γ, k < j → x ∉ closedNeighborSet G (eD' k).1}
    -- Build the `1`-shallow minor `H` on `Fin γ ⊕ Fin γ` keeping both `A-A` edges and `A-D` edges.
    let H : SimpleGraph (Fin γ ⊕ Fin γ) :=
      { Adj := fun u v ↦
          match u, v with
          | Sum.inl i₁, Sum.inl i₂ => G.Adj (eA' i₁).1 (eA' i₂).1
          | Sum.inl i, Sum.inr j => ∃ y ∈ Br (Sum.inr j), G.Adj (eA' i).1 y
          | Sum.inr j, Sum.inl i => ∃ y ∈ Br (Sum.inr j), G.Adj (eA' i).1 y
          | Sum.inr _, Sum.inr _ => False
        symm := ⟨fun u v h ↦ by
          cases u <;> cases v
          · exact h.symm
          · exact h
          · exact h
          · exact h⟩
        loopless := ⟨fun u h ↦ by
          cases u
          · exact G.loopless.irrefl _ h
          · exact h⟩ }
    have hModel : IsShallowMinorModel 1 H G Br := by
      rw [isShallowMinorModel_one_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro u
        cases u with
        | inl i =>
          refine ⟨(eA' i).1, rfl, fun x hx ↦
            mem_closedNeighborSet.mpr (Or.inl (Set.mem_singleton_iff.mp hx))⟩
        | inr j =>
          refine ⟨(eD' j).1, Set.mem_insert _ _, fun x hx ↦ ?_⟩
          rcases hx with rfl | hx
          · exact self_mem_closedNeighborSet G _
          · exact mem_closedNeighborSet.mpr (Or.inr hx.1)
      · intro u v hne
        rw [Set.disjoint_left]
        cases u with
        | inl i₁ =>
          cases v with
          | inl i₂ =>
            intro x hx1 hx2
            rw [Set.mem_singleton_iff] at hx1 hx2
            exact hne (congrArg Sum.inl (eA'.injective (Subtype.ext (hx1.symm.trans hx2))))
          | inr j =>
            intro x hx1 hx2
            rw [Set.mem_singleton_iff] at hx1; subst hx1
            rcases hx2 with heq | hx2
            · exact Set.disjoint_left.mp hAdisj (eA' i₁).2 (heq ▸ (eD' j).2)
            · exact hx2.2.1 (eA' i₁).2
        | inr j₁ =>
          cases v with
          | inl i₂ =>
            intro x hx1 hx2
            rw [Set.mem_singleton_iff] at hx2; subst hx2
            rcases hx1 with heq | hx1
            · exact Set.disjoint_left.mp hAdisj (eA' i₂).2 (heq ▸ (eD' j₁).2)
            · exact hx1.2.1 (eA' i₂).2
          | inr j₂ =>
            have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inr h)
            intro x hx1 hx2
            rcases hx1 with rfl | hx1
            · rcases hx2 with heq | hx2
              · exact hjne (eD'.injective (Subtype.ext heq))
              · exact hx2.2.2.1 (eD' j₁).2
            · rcases hx2 with rfl | hx2
              · exact hx1.2.2.1 (eD' j₂).2
              · rcases lt_or_gt_of_ne hjne with hlt | hgt
                · exact hx2.2.2.2 j₁ hlt (mem_closedNeighborSet.mpr (Or.inr hx1.1))
                · exact hx1.2.2.2 j₂ hgt (mem_closedNeighborSet.mpr (Or.inr hx2.1))
      · intro u v huv
        cases u with
        | inl i₁ =>
          cases v with
          | inl i₂ => exact ⟨(eA' i₁).1, rfl, (eA' i₂).1, rfl, huv⟩
          | inr j =>
            obtain ⟨y, hy, hadj⟩ := huv
            exact ⟨(eA' i₁).1, rfl, y, hy, hadj⟩
        | inr j =>
          cases v with
          | inl i =>
            obtain ⟨y, hy, hadj⟩ := huv
            exact ⟨y, hy, (eA' i).1, rfl, hadj.symm⟩
          | inr _ => exact huv.elim
    -- Partition `V \ A` into `Br (Sum.inr j)`.
    have hpart : ∀ w : V, w ∉ A → ∃ j : Fin γ, w ∈ Br (Sum.inr j) := by
      intro w hwA
      by_cases hwD : w ∈ D
      · refine ⟨eD'.symm ⟨w, hwD⟩, Set.mem_insert_iff.mpr (Or.inl (by simp))⟩
      · have hex : ∃ n : ℕ, ∃ hn : n < γ, w ∈ closedNeighborSet G (eD' ⟨n, hn⟩).1 := by
          rcases (SimpleGraph.isDominatingSet_iff.mp hD) w with h | ⟨d, hd, hadj⟩
          · exact absurd h hwD
          · let j := eD'.symm ⟨d, hd⟩
            refine ⟨j.1, j.2, mem_closedNeighborSet.mpr (Or.inr ?_)⟩
            have heq : (eD' j).1 = d := by simp [j]
            rw [heq]
            exact hadj.symm
        let n₀ := Nat.find hex
        obtain ⟨hn₀, hw_cov⟩ := Nat.find_spec hex
        refine ⟨⟨n₀, hn₀⟩, Set.mem_insert_iff.mpr (Or.inr ⟨?_, hwA, hwD, ?_⟩)⟩
        · rcases mem_closedNeighborSet.mp hw_cov with heq | hadj
          · exact absurd (heq ▸ (eD' ⟨n₀, hn₀⟩).2) hwD
          · exact hadj
        · intro k hk hcov
          exact Nat.find_min hex hk ⟨k.2, hcov⟩
    -- Every `Sum.inl i` has `H.degree (Sum.inl i) > 2 * grad G 1 + grad G 0`.
    have hdeg_gt : ∀ i : Fin γ, 2 * grad G 1 + grad G 0 < (H.degree (Sum.inl i) : ℝ) := by
      intro i
      let rep : Fin γ ⊕ Fin γ → V
        | Sum.inl i' => (eA' i').1
        | Sum.inr j => (eD' j).1
      have hrep_inj : Function.Injective rep := by
        intro u v huv
        cases u with
        | inl i₁ =>
          cases v with
          | inl i₂ => exact congrArg Sum.inl (eA'.injective (Subtype.ext huv))
          | inr j =>
            change (eA' i₁).1 = (eD' j).1 at huv
            exact absurd (huv ▸ (eD' j).2) (Set.disjoint_left.mp hAdisj (eA' i₁).2)
        | inr j₁ =>
          cases v with
          | inl i₂ =>
            change (eD' j₁).1 = (eA' i₂).1 at huv
            exact absurd (huv.symm ▸ (eD' j₁).2) (Set.disjoint_left.mp hAdisj (eA' i₂).2)
          | inr j₂ => exact congrArg Sum.inr (eD'.injective (Subtype.ext huv))
      let Z : Set V := rep '' (H.neighborFinset (Sum.inl i) : Set (Fin γ ⊕ Fin γ))
      have hZnot : (eA' i).1 ∉ Z := by
        rintro ⟨u, hu, heq⟩
        have hu_eq : u = Sum.inl i := hrep_inj heq
        rw [hu_eq, Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu
        exact H.loopless.irrefl _ hu
      have hZcov : IsCover G Z (G.neighborSet (eA' i).1) := by
        rw [isCover_iff]
        intro w hw
        by_cases hwA : w ∈ A
        · let i' := eA'.symm ⟨w, hwA⟩
          have hi' : (eA' i').1 = w := by simp [i']
          have hadj : H.Adj (Sum.inl i) (Sum.inl i') := by simpa [H, hi'] using hw
          exact Or.inl ⟨Sum.inl i', by simpa [SimpleGraph.mem_neighborFinset] using hadj, hi'⟩
        · obtain ⟨j, hj⟩ := hpart w hwA
          have hadj : H.Adj (Sum.inl i) (Sum.inr j) := ⟨w, hj, hw⟩
          have hdZ : (eD' j).1 ∈ Z :=
            ⟨Sum.inr j, by simpa [SimpleGraph.mem_neighborFinset] using hadj, rfl⟩
          rcases hj with rfl | hj'
          · exact Or.inl hdZ
          · exact Or.inr ⟨(eD' j).1, hdZ, hj'.1⟩
      have hZcard : Z.ncard = H.degree (Sum.inl i) := by
        rw [Set.ncard_image_of_injective _ hrep_inj, Set.ncard_coe_finset,
          SimpleGraph.card_neighborFinset_eq_degree]
      have hbad := (hAsub (eA' i).2).1
      rw [mem_badDomAllSet_iff] at hbad
      by_contra hle
      push Not at hle
      apply hbad
      refine ⟨Z, Set.toFinite Z, hZnot, ?_, hZcov⟩
      rw [hZcard]
      exact hle
    -- Split `∑ i, H.degree (inl i)` = `2 |E(G[A])| + |E_H(A, D)|` = `|E(G[A])| + |E(H)|`.
    let HA : SimpleGraph (Fin γ) := G.comap fun i ↦ (eA' i).1
    have hHA_min : IsShallowMinor 0 HA G :=
      IsShallowMinor.of_injective_of_adj
        (fun a b h ↦ eA'.injective (Subtype.ext h)) (fun _ _ h ↦ h)
    have hHA_le : (HA.edgeSet.ncard : ℝ) ≤ grad G 0 * (γ : ℝ) := by
      simpa [Nat.card_fin] using edgeSet_ncard_le_grad_mul hHA_min
    have hH_le : (H.edgeSet.ncard : ℝ) ≤ grad G 1 * (2 * (γ : ℝ)) := by
      have h1 := edgeSet_ncard_le_grad_mul (isShallowMinor_iff.mpr ⟨Br, hModel⟩)
      have hcard : (Nat.card (Fin γ ⊕ Fin γ) : ℝ) = 2 * (γ : ℝ) := by
        simp [Nat.card_eq_fintype_card, two_mul]
      rw [hcard] at h1
      exact h1
    -- Double-count edges of `H`: since `H` has no `inr-inr` edges,
    -- `∑ i, H.degree (inl i) = HA.edgeFinset.card + H.edgeFinset.card`.
    have hsum_deg_H : ∑ i : Fin γ, H.degree (Sum.inl i) =
        HA.edgeFinset.card + H.edgeFinset.card := by
      have htot := SimpleGraph.sum_degrees_eq_twice_card_edges H
      have hsum_split : ∑ v : Fin γ ⊕ Fin γ, H.degree v =
          (∑ i : Fin γ, H.degree (Sum.inl i)) + ∑ j : Fin γ, H.degree (Sum.inr j) :=
        Fintype.sum_sum_type _
      -- Compare `∑ i, H.degree (inl i)` and `∑ j, H.degree (inr j)`:
      have hdeg_inl : ∀ i : Fin γ, H.degree (Sum.inl i) =
          HA.degree i +
            (Finset.univ.filter fun j : Fin γ ↦ H.Adj (Sum.inl i) (Sum.inr j)).card := by
        intro i
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        let L1 : Finset (Fin γ ⊕ Fin γ) := (HA.neighborFinset i).image Sum.inl
        let L2 : Finset (Fin γ ⊕ Fin γ) :=
          (Finset.univ.filter fun j : Fin γ ↦ H.Adj (Sum.inl i) (Sum.inr j)).image Sum.inr
        have heq : H.neighborFinset (Sum.inl i) = L1 ∪ L2 := by
          ext x
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_union]
          cases x with
          | inl i' => simp [L1, L2, H, HA]
          | inr j => simp [L1, L2]
        have hdisj : Disjoint L1 L2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
          exact Sum.inl_ne_inr h.symm
        rw [heq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
      have hdeg_inr : ∀ j : Fin γ, H.degree (Sum.inr j) =
          (Finset.univ.filter fun i : Fin γ ↦ H.Adj (Sum.inl i) (Sum.inr j)).card := by
        intro j
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have heq : H.neighborFinset (Sum.inr j) =
            (Finset.univ.filter fun i : Fin γ ↦ H.Adj (Sum.inl i) (Sum.inr j)).image Sum.inl := by
          ext x
          rw [SimpleGraph.mem_neighborFinset]
          cases x with
          | inl i => simp [H]
          | inr j' => simp [H]
        rw [heq, Finset.card_image_of_injective _ Sum.inl_injective]
      have hcross_eq :
          (∑ i : Fin γ,
            (Finset.univ.filter fun j : Fin γ ↦ H.Adj (Sum.inl i) (Sum.inr j)).card) =
          (∑ j : Fin γ,
            (Finset.univ.filter fun i : Fin γ ↦ H.Adj (Sum.inl i) (Sum.inr j)).card) := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      have hHA_sum := SimpleGraph.sum_degrees_eq_twice_card_edges HA
      have h1 : ∑ i : Fin γ, H.degree (Sum.inl i) =
          (∑ i : Fin γ, HA.degree i) + ∑ j : Fin γ, H.degree (Sum.inr j) := by
        calc ∑ i : Fin γ, H.degree (Sum.inl i)
            = ∑ i : Fin γ, (HA.degree i +
                (Finset.univ.filter fun j : Fin γ ↦ H.Adj (Sum.inl i) (Sum.inr j)).card) :=
              Finset.sum_congr rfl fun i _ ↦ hdeg_inl i
          _ = (∑ i : Fin γ, HA.degree i) +
                ∑ i : Fin γ,
                  (Finset.univ.filter fun j : Fin γ ↦ H.Adj (Sum.inl i) (Sum.inr j)).card :=
              Finset.sum_add_distrib
          _ = (∑ i : Fin γ, HA.degree i) + ∑ j : Fin γ, H.degree (Sum.inr j) := by
              rw [hcross_eq]
              congr 1
              exact Finset.sum_congr rfl fun j _ ↦ (hdeg_inr j).symm
      omega
    have hsum_gt : (2 * grad G 1 + grad G 0) * (γ : ℝ) <
        (HA.edgeSet.ncard : ℝ) + (H.edgeSet.ncard : ℝ) := by
      have h1 : ∑ _i : Fin γ, (2 * grad G 1 + grad G 0) <
          ∑ i : Fin γ, (H.degree (Sum.inl i) : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hγ_pos⟩⟩)
          (fun i _ ↦ hdeg_gt i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
        ← Nat.cast_sum, hsum_deg_H, Nat.cast_add,
        ← Set.ncard_coe_finset HA.edgeFinset, coe_edgeFinset,
        ← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset] at h1
      exact h1
    linarith
  · have : IsEmpty V := isEmpty_of_isDominatingSet_empty hD hDne
    have hemp : badDomAllSet G (2 * grad G 1 + grad G 0) = ∅ := Set.eq_empty_of_isEmpty _
    simp [hemp]

/-- Corollary at threshold $3\nabla_1(G)$: $|D_1(3\nabla_1(G))| \le 2\gamma(G)$. -/
theorem card_badDomAll_le_two_mul_dominationNumber_of_three_grad [Finite V] (G : SimpleGraph V) :
    (badDomAllSet G (3 * grad G 1)).ncard ≤ 2 * dominationNumber G := by
  have hsub : badDomAllSet G (3 * grad G 1) ⊆ badDomAllSet G (2 * grad G 1 + grad G 0) := by
    intro v hv
    rw [mem_badDomAllSet_iff] at hv ⊢
    rintro ⟨Z, hfin, hnot, hcard, hcov⟩
    have hmono : grad G 0 ≤ grad G 1 := grad_mono G (Nat.zero_le 1)
    exact hv ⟨Z, hfin, hnot, by linarith, hcov⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (card_badDomAll_le_two_mul_dominationNumber_of_threshold G)

end NeighborhoodDomRepairs


end Papers.arxiv_2012_02701
