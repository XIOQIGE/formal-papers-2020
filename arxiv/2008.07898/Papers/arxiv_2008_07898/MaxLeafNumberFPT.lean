module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kučera, Ondřej Suchý, "Minimum
   Eccentricity Shortest Path Problem with Respect to Structural Parameters", arXiv:2008.07898,
   https://arxiv.org/abs/2008.07898, DOI: https://doi.org/10.1007/978-3-030-79987-8_31. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2008_07898.DistanceToClusterCheck
public import Papers.arxiv_2008_07898.MaxLeafNumber
public import Papers.arxiv_2008_07898.ModularWidthFPT

import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# FPT Algorithm for MESP Parameterized by Maximum Leaf Number (Section 3.6 of arXiv:2008.07898)

This module proves that `MESP` is decidable in time `2 ^ (4 * maxLeafNum G) * poly(|G, k|)`
(`16^ℓ · poly`) and hence belongs to `Cslib.Complexity.FPT` parameterized by
`SimpleGraph.maxLeafNum` (Theorem `thm:max-leaf`, `main.tex:1089–1092`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM PaperLib.SimpleGraph

attribute [local fun_prop] encMESPInstance_graph_polyTime encMESPInstance_target_polyTime

private lemma mem_zipIdx_zero_iff_ml {α : Type*} {xs : List α} {x : α} {i : ℕ} :
    (x, i) ∈ xs.zipIdx ↔ ∃ hi : i < xs.length, xs[i] = x :=
  ⟨fun h => by
      obtain ⟨_, hi, hget⟩ := List.mem_zipIdx h
      simp only [zero_add, Nat.sub_zero] at hi hget; exact ⟨hi, hget.symm⟩,
   fun ⟨hi, hx⟩ => by rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi], by simp [hx]⟩⟩

private lemma map_fst_zipIdx_eq_ml {α : Type*} (l : List α) : l.zipIdx.map Prod.fst = l := by
  suffices ∀ k, (l.zipIdx k).map Prod.fst = l from this 0
  induction l with | nil => intro _; rfl | cons _ _ ih => intro _; simp [ih]

private lemma nat_add_eq_or_of_and_eq_zero_ml (a b : ℕ) (h : a &&& b = 0) : a + b = a ||| b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have h0 : ¬(a % 2 = 1 ∧ b % 2 = 1) := fun ⟨ha1, hb1⟩ => by
        have ht := congrArg (fun n => n.testBit 0) h; simp [Nat.testBit_zero, ha1, hb1] at ht
      have hdiv : (a / 2) &&& (b / 2) = 0 := Nat.eq_of_testBit_eq fun i => by
        have ht := congrArg (fun n => n.testBit (i + 1)) h
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at ht
        rw [Nat.testBit_and, Nat.zero_testBit]; exact ht
      have hrec := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)) (b / 2) hdiv
      have hmod : (a ||| b) % 2 = a % 2 + b % 2 := by
        have ht := Nat.testBit_or a b 0; simp only [Nat.testBit_zero] at ht
        rcases Nat.mod_two_eq_zero_or_one a with ha' | ha' <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb' | hb' <;>
          rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hab | hab <;>
          first | omega | simp [ha', hb', hab] at ht
      have hdv : (a ||| b) / 2 = a / 2 ||| b / 2 := Nat.eq_of_testBit_eq fun i => by
        rw [← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_or]
      have h1 := Nat.div_add_mod (a ||| b) 2; omega

private lemma sum_two_pow_fin_testBit_ml {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (∑ i ∈ A, 2 ^ i.1).testBit j = decide (∃ i ∈ A, i.1 = j) := by
  induction A using Finset.induction generalizing j with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha]
    have hdisj : (2 ^ a.1) &&& (∑ i ∈ A, 2 ^ i.1) = 0 := Nat.eq_of_testBit_eq fun t => by
      rw [Nat.testBit_and, Nat.testBit_two_pow, ih t, Nat.zero_testBit]
      by_cases hta : a.1 = t
      · have : ¬∃ i ∈ A, i.1 = t := fun ⟨i, hi, hit⟩ => ha (Fin.ext (hta.trans hit.symm) ▸ hi)
        simp [hta, this]
      · simp [hta]
    rw [nat_add_eq_or_of_and_eq_zero_ml _ _ hdisj, Nat.testBit_or, Nat.testBit_two_pow, ih j]
    by_cases hja : a.1 = j <;> simp [hja]

/-! ### 2. Polynomial-Time Greedy Degree-`2` Core Suppression and Multi-Tape TM FPT -/

/-- Edge membership test in an unordered edge list `E : List (ℕ × ℕ)`. -/
def hasEdgeList (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = a) && decide (e.2 = b)) || (decide (e.1 = b) && decide (e.2 = a))

/-- One step of greedy degree-`2` vertex suppression on `(C, E)`: find the first `w ∈ C` of degree
`2` whose two neighbors `a, b` are non-adjacent, remove `w`, and add edge `(a, b)`. -/
def suppressDegTwoStep (st : List ℕ × List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) :=
  let C := st.1; let E := st.2
  let cand := C.find? fun w =>
    let nbrs := C.filter fun x => decide (x ≠ w) && hasEdgeList E w x
    decide (nbrs.length = 2) && !hasEdgeList E (nbrs.getD 0 0) (nbrs.getD 1 0)
  match cand with
  | none => st
  | some w =>
    let nbrs := C.filter fun x => decide (x ≠ w) && hasEdgeList E w x
    let a := nbrs.getD 0 0; let b := nbrs.getD 1 0
    (C.filter fun x => decide (x ≠ w), (E.filter fun e => decide (e.1 ≠ w) && decide (e.2 ≠
      w)) ++ [(a, b)])

/-- Polynomial-time greedy degree-`2` suppression computing a core `C ⊆ V` with `|C| < 4ℓ`. -/
def suppressDegTwoCore (G : Cslib.Complexity.Graph) : List ℕ :=
  let vs := G.distinctVertices
  let E₀ := vs.flatMap fun u => (vs.filter fun v => decide (u < v) && G.adjBool u v).map fun v =>
      (u, v)
  ((suppressDegTwoStep^[vs.length]) (vs, E₀)).1

/-- Simple graph on `C` induced by edge list `E`. -/
private def listGraph (G : Cslib.Complexity.Graph) (C : List ℕ) (E : List (ℕ × ℕ)) :
    SimpleGraph {z : {v // v ∈ G.vertices} // z.1 ∈ C} where
  Adj x y := x.1.1 ≠ y.1.1 ∧ hasEdgeList E x.1.1 y.1.1 = true
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    unfold hasEdgeList at h ⊢
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨e, he, by simpa [Bool.or_comm] using hcond⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- `suppressDegTwoCore` produces a subdivision core `C` with `|C| < 4 * maxLeafNum` on every
connected graph on at least `2` vertices. -/
theorem suppressDegTwoCore_spec {G : Cslib.Complexity.Graph} (hConn : G.induced.Connected)
    (hcard : 2 ≤ G.distinctVertices.length) :
    let C := suppressDegTwoCore G
    C.Sublist G.distinctVertices ∧ C.length < 4 * maxLeafNum G.induced ∧
    ∃ H : SimpleGraph {z : {v // v ∈ G.vertices} // z.1 ∈ C},
      IsGraphSubdivision G.induced {z | z.1 ∈ C} H ∧ H.Connected := by
  classical
  set vs := G.distinctVertices
  set E₀ := vs.flatMap fun u => (vs.filter fun v => decide (u < v) && G.adjBool u v).map fun v =>
      (u, v)
  -- Invariant preserved by every `suppressDegTwoStep`:
  let Inv (st : List ℕ × List (ℕ × ℕ)) : Prop :=
    st.1.Sublist vs ∧ 2 ≤ st.1.length ∧
    (∀ e ∈ st.2, e.1 ∈ st.1 ∧ e.2 ∈ st.1) ∧
    IsGraphSubdivision G.induced {z | z.1 ∈ st.1} (listGraph G st.1 st.2) ∧
    (listGraph G st.1 st.2).Connected ∧
    maxLeafNum (listGraph G st.1 st.2) ≤ maxLeafNum G.induced
  have hInv0 : Inv (vs, E₀) := by
    have hH_adj : ∀ x y : {z : {v // v ∈ G.vertices} // z.1 ∈ vs},
        (listGraph G vs E₀).Adj x y ↔ G.induced.Adj x.1 y.1 := fun x y => by
      simp only [listGraph, hasEdgeList, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, E₀, List.mem_flatMap, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨_, e, ⟨u, _, v, ⟨_, huv⟩, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (Graph.adjBool_eq_true_iff G _ _).mp huv.2
        · exact ((Graph.adjBool_eq_true_iff G _ _).mp huv.2).symm
      · intro hadj
        have hne : x.1.1 ≠ y.1.1 := fun h => hadj.ne (Subtype.ext h)
        refine ⟨hne, ?_⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(x.1.1, y.1.1), ⟨x.1.1, x.2, y.1.1, ⟨y.2, hlt,
            (Graph.adjBool_eq_true_iff G _ _).mpr hadj⟩, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(y.1.1, x.1.1), ⟨y.1.1, y.2, x.1.1, ⟨x.2, hgt,
            (Graph.adjBool_eq_true_iff G _ _).mpr hadj.symm⟩, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    let iso : listGraph G vs E₀ ≃g G.induced :=
      { toFun := Subtype.val
        invFun := fun z => ⟨z, Graph.mem_distinctVertices.mpr z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro x y; exact (hH_adj x y).symm }
    refine ⟨List.Sublist.refl _, hcard, ?_, ?_, iso.connected_iff.mpr hConn,
      le_of_eq (maxLeafNum_iso_eq iso)⟩
    · intro e he
      simp only [E₀, List.mem_flatMap, List.mem_map, List.mem_filter] at he
      obtain ⟨u, hu, v, ⟨hv, _⟩, rfl⟩ := he; exact ⟨hu, hv⟩
    · refine isGraphSubdivision_iff.mpr ⟨{
        path := fun a b h => Walk.cons ((hH_adj a b).mp h) Walk.nil
        path_isPath :=
            fun a b h => Walk.IsPath.cons Walk.IsPath.nil (by simp [((hH_adj a b).mp h).ne])
        path_symm := fun _ _ _ => rfl
        path_internal := fun _ _ _ v hv ha hb => by simp at hv; exact (hv.elim ha hb).elim
        internal_disjoint :=
          fun _ _ _ _ _ _ _ v hv ha hb => by simp at hv; exact (hv.elim ha hb).elim
        mem_of_notMem := fun v hv => (hv (Graph.mem_distinctVertices.mpr v.2)).elim
        adj_iff := fun u v => by
          constructor
          · intro huv
            exact ⟨⟨u, Graph.mem_distinctVertices.mpr u.2⟩, ⟨v, Graph.mem_distinctVertices.mpr v.2⟩,
              (hH_adj _ _).mpr huv, by simp⟩
          · rintro ⟨a, b, h, he⟩
            simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
            rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hH_adj a b).mp h
            · exact ((hH_adj a b).mp h).symm }⟩
  have hStep : ∀ st, Inv st →
      Inv (suppressDegTwoStep st) ∧
      ((suppressDegTwoStep st).1.length < st.1.length ∨
        (suppressDegTwoStep st = st ∧
          ∀ w : {z : {v // v ∈ G.vertices} // z.1 ∈ st.1},
            (listGraph G st.1 st.2).degree w = 2 →
            ∀ a b, (listGraph G st.1 st.2).Adj w a → (listGraph G st.1 st.2).Adj w b →
              a ≠ b → (listGraph G st.1 st.2).Adj a b)) := by
    rintro ⟨C, E⟩ ⟨hCsub, hC2, hEsub, hW, hHconn, hHmln⟩
    obtain ⟨W⟩ := isGraphSubdivision_iff.mp hW
    unfold suppressDegTwoStep
    dsimp only
    set cand := C.find? fun w =>
      let nbrs := C.filter fun x => decide (x ≠ w) && hasEdgeList E w x
      decide (nbrs.length = 2) && !hasEdgeList E (nbrs.getD 0 0) (nbrs.getD 1 0)
    have hCnd : C.Nodup := G.nodup_distinctVertices.sublist hCsub
    have hCV : ∀ v ∈ C, v ∈ G.vertices :=
      fun v hv => Graph.mem_distinctVertices.mp (hCsub.subset hv)
    cases hc : cand with
    | none =>
      refine ⟨⟨hCsub, hC2, hEsub, isGraphSubdivision_iff.mpr ⟨W⟩, hHconn, hHmln⟩, Or.inr ⟨rfl,
        fun w hdeg a b hwa hwb hab => ?_⟩⟩
      have hnone := List.find?_eq_none.mp hc w.1.1 w.2
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hnone
      set nbrs := C.filter fun x => decide (x ≠ w.1.1) && hasEdgeList E w.1.1 x
      have hnbrs_iff : ∀ x, x ∈ nbrs ↔ ∃ hx : x ∈ G.vertices, ∃ hxC : x ∈ C,
          (listGraph G C E).Adj w ⟨⟨x, hx⟩, hxC⟩ := fun x => by
        simp only [nbrs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, listGraph]
        exact ⟨fun ⟨hxC, hne, he⟩ => ⟨hCV x hxC, hxC, hne.symm, he⟩,
          fun ⟨_, hxC, hne, he⟩ => ⟨hxC, hne.symm, he⟩⟩
      have hnbrs_len : nbrs.length = 2 := by
        rw [← List.toFinset_card_of_nodup (hCnd.filter _)]
        have hbij : (nbrs.toFinset).card = ((listGraph G C E).neighborFinset w).card := by
          refine Finset.card_bij (fun x hx => ⟨⟨x,
            hCV x (List.mem_filter.mp (List.mem_toFinset.mp hx)).1⟩,
            (List.mem_filter.mp (List.mem_toFinset.mp hx)).1⟩)
            (fun x hx =>
                (mem_neighborFinset _ _ _).mpr
                  ((hnbrs_iff x).mp (List.mem_toFinset.mp hx)).choose_spec.choose_spec)
            (fun _ _ _ _ h => congrArg (fun z => z.1.1) h)
            (fun y hy => ⟨y.1.1, List.mem_toFinset.mpr ((hnbrs_iff y.1.1).mpr ⟨y.1.2, y.2,
              (mem_neighborFinset _ _ _).mp hy⟩), rfl⟩)
        rw [hbij, card_neighborFinset_eq_degree, hdeg]
      have hmem01 : ∀ j < 2, nbrs.getD j 0 ∈ nbrs := fun j hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem (by omega)
      have h0 := hmem01 0 (by decide); have h1 := hmem01 1 (by decide)
      have h01_ne : nbrs.getD 0 0 ≠ nbrs.getD 1 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        intro heq; have := (List.Nodup.getElem_inj_iff (hCnd.filter _)).mp heq; omega
      have h01_edge : hasEdgeList E (nbrs.getD 0 0) (nbrs.getD 1 0) = true := by
        by_contra hnf; exact hnone ⟨hnbrs_len, Bool.eq_false_iff.mpr hnf⟩
      -- Since `nbrs` has length `2` and contains `a.1.1`, `b.1.1`, `nbrs.getD 0 0`, `nbrs.getD 1
      -- 0`,
      -- `{a.1.1, b.1.1} = {nbrs.getD 0 0, nbrs.getD 1 0}`!
      have ha_in : a.1.1 ∈ nbrs := (hnbrs_iff a.1.1).mpr ⟨a.1.2, a.2, hwa⟩
      have hb_in : b.1.1 ∈ nbrs := (hnbrs_iff b.1.1).mpr ⟨b.1.2, b.2, hwb⟩
      have hab_val : a.1.1 ≠ b.1.1 := fun h => hab (Subtype.ext (Subtype.ext h))
      cases hnl : nbrs with
      | nil => simp [hnl] at hnbrs_len
      | cons x₀ tl =>
        cases tl with
        | nil => simp [hnl] at hnbrs_len
        | cons x₁ tl' =>
          cases tl' with
          | cons _ _ => simp [hnl] at hnbrs_len
          | nil =>
            simp only [hnl, List.getD_cons_zero, List.getD_cons_succ] at h01_edge
            simp only [hnl, List.mem_cons, List.not_mem_nil, or_false] at ha_in hb_in
            refine ⟨hab_val, ?_⟩
            rcases ha_in with ha0 | ha1 <;> rcases hb_in with hb0 | hb1
            · exact (hab_val (ha0.trans hb0.symm)).elim
            · exact ha0 ▸ hb1 ▸ h01_edge
            · rw [ha1, hb0]; unfold hasEdgeList at h01_edge ⊢
              obtain ⟨e, he, hc'⟩ := List.any_eq_true.mp h01_edge
              exact List.any_eq_true.mpr ⟨e, he, by simpa [Bool.or_comm] using hc'⟩
            · exact (hab_val (ha1.trans hb1.symm)).elim
    | some w =>
      have hwC : w ∈ C := List.mem_of_find?_eq_some hc
      have hspec := List.find?_some hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hspec
      set nbrs := C.filter fun x => decide (x ≠ w) && hasEdgeList E w x
      set a := nbrs.getD 0 0; set b := nbrs.getD 1 0
      have ha_in : a ∈ nbrs := by
        rw [show a = nbrs[0]'(by omega) by simp [a, List.getD_eq_getElem?_getD, hspec.1]]
        exact List.getElem_mem _
      have hb_in : b ∈ nbrs := by
        rw [show b = nbrs[1]'(by omega) by simp [b, List.getD_eq_getElem?_getD, hspec.1]]
        exact List.getElem_mem _
      have hab_ne : a ≠ b := by
        simp only [a, b, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show 0 < nbrs.length by omega),
          List.getElem?_eq_getElem (show 1 < nbrs.length by omega), Option.getD_some]
        intro heq; have := (List.Nodup.getElem_inj_iff (hCnd.filter _)).mp heq; omega
      have haC : a ∈ C := (List.mem_filter.mp ha_in).1
      have hbC : b ∈ C := (List.mem_filter.mp hb_in).1
      have hwa_ne : a ≠ w :=
        decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp ha_in).2).1
      have hwb_ne : b ≠ w :=
        decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hb_in).2).1
      have hwa_e : hasEdgeList E w a = true :=
        (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp ha_in).2).2
      have hwb_e : hasEdgeList E w b = true :=
        (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hb_in).2).2
      have hnot_ab : hasEdgeList E a b = false := hspec.2
      let w₀ : {z : {v // v ∈ G.vertices} // z.1 ∈ C} := ⟨⟨w, hCV w hwC⟩, hwC⟩
      let a₀ : {z : {v // v ∈ G.vertices} // z.1 ∈ C} := ⟨⟨a, hCV a haC⟩, haC⟩
      let b₀ : {z : {v // v ∈ G.vertices} // z.1 ∈ C} := ⟨⟨b, hCV b hbC⟩, hbC⟩
      have hwa : (listGraph G C E).Adj w₀ a₀ := ⟨hwa_ne.symm, hwa_e⟩
      have hwb : (listGraph G C E).Adj w₀ b₀ := ⟨hwb_ne.symm, hwb_e⟩
      have hab₀ : a₀ ≠ b₀ := fun h => hab_ne (congrArg (fun z => z.1.1) h)
      have hnot₀ : ¬(listGraph G C E).Adj a₀ b₀ := fun h => by
        dsimp only [listGraph] at h; rw [hnot_ab] at h; exact Bool.false_ne_true h.2
      have hdeg_all : ∀ x, (listGraph G C E).Adj w₀ x → x = a₀ ∨ x = b₀ := fun x hx => by
        have hx_in : x.1.1 ∈ nbrs :=
          List.mem_filter.mpr ⟨x.2, (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hx.1.symm, hx.2⟩⟩
        cases hnl : nbrs with
        | nil => simp [hnl] at hspec
        | cons x₀ tl =>
          cases tl with
          | nil => simp [hnl] at hspec
          | cons x₁ tl' =>
            cases tl' with
            | cons _ _ => simp [hnl] at hspec
            | nil =>
              have hx0 : x₀ = a := by simp [a, hnl]
              have hx1 : x₁ = b := by simp [b, hnl]
              rw [hnl, hx0, hx1] at hx_in
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_in
              exact hx_in.imp (fun h => Subtype.ext (Subtype.ext h))
                (fun h => Subtype.ext (Subtype.ext h))
      set C' := C.filter fun x => decide (x ≠ w)
      set E' := (E.filter fun e => decide (e.1 ≠ w) && decide (e.2 ≠ w)) ++ [(a, b)]
      let eqv : {z : {v // v ∈ G.vertices} // z.1 ∈ C'} ≃
          {x : {z : {v // v ∈ G.vertices} // z.1 ∈ C} // x ≠ w₀} :=
        { toFun := fun x => ⟨⟨x.1, (List.mem_filter.mp x.2).1⟩,
            fun h => decide_eq_true_eq.mp (List.mem_filter.mp x.2).2 (congrArg (fun z => z.1.1) h)⟩
          invFun := fun x => ⟨x.1.1, List.mem_filter.mpr ⟨x.1.2,
            decide_eq_true (fun h => x.2 (Subtype.ext (Subtype.ext h)))⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hiso_adj : ∀ x y : {z : {v // v ∈ G.vertices} // z.1 ∈ C'},
          ((suppressGraph (C := {z : {v // v ∈ G.vertices} | z.1 ∈ C})
            (listGraph G C E) w₀ a₀ b₀).comap eqv).Adj x y ↔ (listGraph G C' E').Adj x y := by
        intro x y
        simp only [SimpleGraph.comap_adj, suppressGraph_adj_iff, listGraph,
          hasEdgeList, E', List.any_append, List.any_cons, List.any_nil, Bool.or_false,
          List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.mem_filter]
        have hxw : x.1.1 ≠ w := decide_eq_true_eq.mp (List.mem_filter.mp x.2).2
        have hyw : y.1.1 ≠ w := decide_eq_true_eq.mp (List.mem_filter.mp y.2).2
        constructor
        · rintro (⟨hne, ⟨e, he, hcond⟩⟩ | ⟨hsym, hne⟩)
          · refine ⟨hne, Or.inl ⟨e, ⟨he, ?_, ?_⟩, hcond⟩⟩
            · rcases hcond with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
            · rcases hcond with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
          · refine ⟨fun h => hne (Subtype.ext (Subtype.ext h)), Or.inr ?_⟩
            rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨(congrArg (fun z => z.1.1) h1).symm,
                (congrArg (fun z => z.1.1) h2).symm⟩
            · exact Or.inr ⟨(congrArg (fun z => z.1.1) h2).symm,
                (congrArg (fun z => z.1.1) h1).symm⟩
        · rintro ⟨hne, (⟨e, ⟨he, _, _⟩, hcond⟩ | hpair)⟩
          · exact Or.inl ⟨hne, ⟨e, he, hcond⟩⟩
          · refine Or.inr ⟨?_, fun h => hne (congrArg (fun z => z.1.1) h)⟩
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (Subtype.ext h1.symm),
                Subtype.ext (Subtype.ext h2.symm)⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (Subtype.ext h2.symm),
                Subtype.ext (Subtype.ext h1.symm)⟩)
      have hiso2 : listGraph G C' E' ≃g
          suppressGraph (C := {z : {v // v ∈ G.vertices} | z.1 ∈ C}) (listGraph G C E) w₀ a₀ b₀ :=
        { toEquiv := eqv, map_rel_iff' := fun {x y} => hiso_adj x y }
      have hC'lt : C'.length < C.length := by
        rw [← List.toFinset_card_of_nodup (hCnd.filter _), ← List.toFinset_card_of_nodup hCnd]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz =>
          List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hz)).1, fun heq => ?_⟩)
        have : w ∈ C'.toFinset := heq.symm ▸ List.mem_toFinset.mpr hwC
        exact decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp this)).2 rfl
      have hC'2 : 2 ≤ C'.length := by
        rw [← List.toFinset_card_of_nodup (hCnd.filter _)]
        have hsub : ({a, b} : Finset ℕ) ⊆ C'.toFinset := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          exact List.mem_toFinset.mpr (List.mem_filter.mpr (hz.elim (fun h => h ▸ ⟨haC,
            decide_eq_true hwa_ne⟩)
            (fun h => h ▸ ⟨hbC, decide_eq_true hwb_ne⟩)))
        calc 2 = ({a, b} : Finset ℕ).card := (Finset.card_pair hab_ne).symm
          _ ≤ C'.toFinset.card := Finset.card_le_card hsub
      have hW' : IsGraphSubdivision G.induced {z | z.1 ∈ C'} (listGraph G C' E') := by
        have hW_comap : SubdivisionWitness G.induced {z | z.1 ∈ C'}
            ((suppressGraph (C := {z : {v // v ∈ G.vertices} | z.1 ∈ C})
              (listGraph G C E) w₀ a₀ b₀).comap eqv) :=
          suppressWitness (C' := {z : {v // v ∈ G.vertices} | z.1 ∈ C'}) W hwa hwb hab₀ hnot₀
            hdeg_all eqv (fun _ => rfl) (fun v => by simp [C', Subtype.ext_iff, w₀])
        refine isGraphSubdivision_iff.mpr ⟨{
          path := fun x y h => hW_comap.path ((hiso_adj x y).mpr h)
          path_isPath := fun x y h => hW_comap.path_isPath _
          path_symm := fun x y h => hW_comap.path_symm _
          path_internal := fun x y h => hW_comap.path_internal _
          internal_disjoint := fun x y z t h1 h2 => hW_comap.internal_disjoint _ _
          mem_of_notMem := fun v hv => by
            obtain ⟨x, y, h, hm⟩ := hW_comap.mem_of_notMem v hv
            exact ⟨x, y, (hiso_adj x y).mp h, hm⟩
          adj_iff := fun u v => (hW_comap.adj_iff u v).trans
            ⟨fun ⟨x, y, h, hm⟩ => ⟨x, y, (hiso_adj x y).mp h, hm⟩,
             fun ⟨x, y, h, hm⟩ => ⟨x, y, (hiso_adj x y).mpr h, hm⟩⟩ }⟩
      refine ⟨⟨List.filter_sublist.trans hCsub, hC'2, fun e he => ?_, hW',
        hiso2.connected_iff.mpr (suppressGraph_connected hHconn hwa hwb hab₀ hdeg_all),
        ((maxLeafNum_iso_eq hiso2).le.trans (suppressGraph_maxLeafNum_le hwa hwb hab₀)).trans
          hHmln⟩,
        Or.inl hC'lt⟩
      rcases List.mem_append.mp he with he1 | he2
      · obtain ⟨heE, hne12⟩ := List.mem_filter.mp he1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hne12
        exact ⟨List.mem_filter.mpr ⟨(hEsub e heE).1, decide_eq_true hne12.1⟩,
          List.mem_filter.mpr ⟨(hEsub e heE).2, decide_eq_true hne12.2⟩⟩
      · obtain rfl := List.mem_singleton.mp he2
        exact ⟨List.mem_filter.mpr ⟨haC, decide_eq_true hwa_ne⟩,
          List.mem_filter.mpr ⟨hbC, decide_eq_true hwb_ne⟩⟩
  -- By induction on `r`, either `len + r ≤ vs.length` or we already reached a fixed point `st`:
  have hIter : ∀ r, Inv ((suppressDegTwoStep^[r]) (vs, E₀)) ∧
      (((suppressDegTwoStep^[r]) (vs, E₀)).1.length + r ≤ vs.length ∨
        suppressDegTwoStep ((suppressDegTwoStep^[r]) (vs, E₀)) =
          (suppressDegTwoStep^[r]) (vs, E₀)) := by
    intro r; induction r with
    | zero => exact ⟨hInv0, Or.inl (by simp)⟩
    | succ r ih =>
      obtain ⟨hI, hst⟩ := ih
      rw [Function.iterate_succ_apply']
      rcases hst with hle | hfix
      · obtain ⟨hI', hstep⟩ := hStep _ hI
        refine ⟨hI', ?_⟩
        rcases hstep with hlt | ⟨hfix', _⟩
        · left; omega
        · right; rw [hfix']; exact hfix'
      · rw [hfix]; exact ⟨hI, Or.inr hfix⟩
  obtain ⟨hIfin, hfin⟩ := hIter vs.length
  have hfix_fin : suppressDegTwoStep ((suppressDegTwoStep^[vs.length]) (vs, E₀)) =
      (suppressDegTwoStep^[vs.length]) (vs, E₀) :=
    hfin.resolve_left (by have := hIfin.2.1; omega)
  obtain ⟨_, hstep_fin⟩ := hStep _ hIfin
  set finSt := (suppressDegTwoStep^[vs.length]) (vs, E₀)
  have hTri_fin : ∀ w : {z : {v // v ∈ G.vertices} // z.1 ∈ finSt.1},
      (listGraph G finSt.1 finSt.2).degree w = 2 →
      ∀ a b, (listGraph G finSt.1 finSt.2).Adj w a → (listGraph G finSt.1 finSt.2).Adj w b →
        a ≠ b → (listGraph G finSt.1 finSt.2).Adj a b := by
    rcases hstep_fin with hlt | ⟨_, htri⟩
    · exfalso; rw [hfix_fin] at hlt; exact lt_irrefl _ hlt
    · exact htri
  obtain ⟨hCsub, hC2, _, hW, hHconn, hHmln⟩ := hIfin
  have hcard_C : Fintype.card {z : {v // v ∈ G.vertices} // z.1 ∈ finSt.1} = finSt.1.length := by
    have hCnd : finSt.1.Nodup := G.nodup_distinctVertices.sublist hCsub
    rw [← List.toFinset_card_of_nodup hCnd]
    refine Finset.card_bij (fun x _ => x.1.1) (fun x _ => List.mem_toFinset.mpr x.2)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h)) (fun v hv => ?_)
    have hvC := List.mem_toFinset.mp hv
    exact ⟨⟨⟨v, Graph.mem_distinctVertices.mp (hCsub.subset hvC)⟩, hvC⟩, Finset.mem_univ _, rfl⟩
  have hlt_mln := card_lt_four_mul_maxLeafNum_of_deg_two_triangle hHconn
    (by rw [hcard_C]; exact hC2) hTri_fin
  rw [hcard_C] at hlt_mln
  exact ⟨hCsub, lt_of_lt_of_le hlt_mln (Nat.mul_le_mul_left 4 hHmln), _, hW, hHconn⟩

/-! ### 3. Core-Based Path Reconstruction and Multi-Tape TM FPT Proof -/

/-- Subgraph of `G` obtained by deleting all edges incident to `C \ {a, b}`. -/
def coreAvoidGraph (G : Cslib.Complexity.Graph) (C : List ℕ) (a b : ℕ) : Cslib.Complexity.Graph :=
  ⟨G.vertices, G.edges.filter fun e =>
    (decide (e.1 = a) || decide (e.1 = b) || decide (e.1 ∉ C)) &&
    (decide (e.2 = a) || decide (e.2 = b) || decide (e.2 ∉ C))⟩

/-- Reconstruct the unique shortest `a`-`b` path avoiding `C` internally. -/
def coreSegmentPath (G : Cslib.Complexity.Graph) (C : List ℕ) (a b : ℕ) : List ℕ :=
  let Gab := coreAvoidGraph G C a b
  let onP := Gab.distinctVertices.filter fun v =>
    decide (distNat Gab a v + distNat Gab v b = distNat Gab a b)
  pathFromSubset Gab a onP

/-- Reconstruct the unique shortest `s`-`t` path in `G` with `P ∩ C = L` from `(C, L, s, t)`. -/
def reconstructCorePath (G : Cslib.Complexity.Graph) (C L : List ℕ) (s t : ℕ) : List ℕ :=
  if decide (s = t) then [s]
  else
    let Lint := L.filter fun v => decide (v ≠ s) && decide (v ≠ t)
    let π := (List.range G.distinctVertices.length).flatMap fun d =>
      Lint.filter fun v => decide (distNat G s v = d)
    let pts := [s] ++ π ++ [t]
    let pairs := pts.zip pts.tail
    [s] ++ (pairs.flatMap fun pq => (coreSegmentPath G C pq.1 pq.2).tail)

/-- Candidate checker for `MESP` parameterized by `maxLeafNum`: given mask `r < 2 ^ |C|`, test all
endpoint pairs `(s, t)` with `L = C|_r`. -/
def maxLeafCandBool (x : MESPInstance) (r : ℕ) : Bool :=
  let G := x.graph
  let vs := G.distinctVertices
  if !connectedBool G then false
  else if decide (vs.length ≤ 1) then true
  else
    let C := suppressDegTwoCore G
    let L := ((C.zipIdx).filter fun p => r.testBit p.2).map Prod.fst
    vs.any fun s => vs.any fun t => isMESPPathBool G x.target (reconstructCorePath G C L s t)

private lemma coreAvoidGraph_distinctVertices (G : Cslib.Complexity.Graph) (C : List ℕ) (a b : ℕ) :
    (coreAvoidGraph G C a b).distinctVertices = G.distinctVertices := rfl

private lemma coreAvoidGraph_adj_iff {G : Cslib.Complexity.Graph} {C : List ℕ} {a b : ℕ}
    {u v : {z // z ∈ G.vertices}} :
    (coreAvoidGraph G C a b).induced.Adj u v ↔
      G.induced.Adj u v ∧ (u.1 = a ∨ u.1 = b ∨ u.1 ∉ C) ∧ (v.1 = a ∨ v.1 = b ∨ v.1 ∉ C) := by
  simp only [coreAvoidGraph, Graph.induced, Graph.toSimpleGraph, SimpleGraph.comap_adj]
  constructor
  · rintro ⟨hne, hor⟩
    have hmem : ∀ p, p ∈ G.edges.filter (fun e =>
        (decide (e.1 = a) || decide (e.1 = b) || decide (e.1 ∉ C)) &&
        (decide (e.2 = a) || decide (e.2 = b) || decide (e.2 ∉ C))) →
        p ∈ G.edges ∧ (p.1 = a ∨ p.1 = b ∨ p.1 ∉ C) ∧ (p.2 = a ∨ p.2 = b ∨ p.2 ∉ C) := by
      intro p hp
      obtain ⟨hpE, hcond⟩ := List.mem_filter.mp hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      exact ⟨hpE, by tauto, by tauto⟩
    rcases hor with h1 | h2
    · obtain ⟨he, h1, h2⟩ := hmem _ h1
      exact ⟨⟨hne, Or.inl he⟩, h1, h2⟩
    · obtain ⟨he, h1, h2⟩ := hmem _ h2
      exact ⟨⟨hne, Or.inr he⟩, h2, h1⟩
  · rintro ⟨⟨hne, hor⟩, hu, hv⟩
    refine ⟨hne, ?_⟩
    rcases hor with h1 | h2
    · left
      refine List.mem_filter.mpr ⟨h1, ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; tauto
    · right
      refine List.mem_filter.mpr ⟨h2, ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; tauto

private lemma perm_eq_of_pairwise_le_of_inj {f : ℕ → ℕ} {l₁ l₂ : List ℕ}
    (hp : l₁.Perm l₂) (ho1 : l₁.Pairwise (fun x y => f x ≤ f y))
    (ho2 : l₂.Pairwise (fun x y => f x ≤ f y))
    (hi : ∀ x ∈ l₂, ∀ y ∈ l₂, f x = f y → x = y) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.perm_nil.mp hp.symm).symm
  | cons x l₁ ih =>
    cases l₂ with
    | nil => exact absurd (List.perm_nil.mp hp) (List.cons_ne_nil _ _)
    | cons y l₂ =>
      have hxy : x = y := hi x (hp.subset List.mem_cons_self) y List.mem_cons_self
        (le_antisymm
          ((List.mem_cons.mp (hp.symm.subset List.mem_cons_self)).elim (fun h => h ▸ le_rfl)
            ((List.pairwise_cons.mp ho1).1 y))
          ((List.mem_cons.mp (hp.subset List.mem_cons_self)).elim (fun h => h ▸ le_rfl)
            ((List.pairwise_cons.mp ho2).1 x)))
      subst hxy
      exact congrArg (List.cons x) (ih hp.cons_inv (List.pairwise_cons.mp ho1).2
        (List.pairwise_cons.mp ho2).2 (fun u hu v hv => hi u (List.mem_cons_of_mem _ hu)
          v (List.mem_cons_of_mem _ hv)))

private lemma coreSegmentPath_eq {G : Cslib.Complexity.Graph} {C : List ℕ}
    {H : SimpleGraph {z : {v // v ∈ G.vertices} // z.1 ∈ C}}
    (W : SubdivisionWitness G.induced {z | z.1 ∈ C} H)
    {a b : {z // z ∈ G.vertices}} {p : G.induced.Walk a b} (hp : IsShortestPath G.induced p)
    (hint : ∀ w ∈ p.support, w ≠ a → w ≠ b → w.1 ∉ C) :
    coreSegmentPath G C a.1 b.1 = p.support.map Subtype.val := by
  let Gab := coreAvoidGraph G C a.1 b.1
  let GabI : SimpleGraph {v // v ∈ G.vertices} := Gab.induced
  have hle : GabI ≤ G.induced := fun _ _ h => (coreAvoidGraph_adj_iff.mp h).1
  have hsup_mapLe : ∀ {u v : {z // z ∈ G.vertices}} (q : GabI.Walk u v),
      (q.mapLe hle).support = q.support := fun q => by induction q <;> simp [*]
  have hdist_Gab : ∀ {u v : {z // z ∈ G.vertices}}, GabI.Reachable u v →
      distNat Gab u.1 v.1 = GabI.dist u v := fun {u v} hr => by
    dsimp only [GabI, Gab]
    exact distNat_eq_dist (G := coreAvoidGraph G C a.1 b.1) u.2 v.2 hr
  -- Lift `p` into `GabI`:
  have hp_in_Gab : ∃ p' : GabI.Walk a b, p'.support = p.support ∧ p'.length = p.length := by
    suffices ∀ {u v : {z // z ∈ G.vertices}} (q : G.induced.Walk u v),
        (∀ w ∈ q.support, w.1 = a.1 ∨ w.1 = b.1 ∨ w.1 ∉ C) →
        ∃ q' : GabI.Walk u v, q'.support = q.support ∧ q'.length = q.length by
      refine this p fun w hw => ?_
      by_cases hwa : w = a
      · exact Or.inl (congrArg Subtype.val hwa)
      · by_cases hwb : w = b
        · exact Or.inr (Or.inl (congrArg Subtype.val hwb))
        · exact Or.inr (Or.inr (hint w hw hwa hwb))
    intro u v q; induction q with
    | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
    | @cons u x v hux q ih =>
      intro hsup
      have hu := hsup u List.mem_cons_self
      have hx := hsup x (List.mem_cons_of_mem _ (Walk.start_mem_support q))
      have hux' : GabI.Adj u x := coreAvoidGraph_adj_iff.mpr ⟨hux, hu, hx⟩
      obtain ⟨q', hq's, hq'l⟩ := ih fun w hw => hsup w (List.mem_cons_of_mem _ hw)
      exact ⟨Walk.cons hux' q', by simp [hq's], by simp [hq'l]⟩
  obtain ⟨p', hp'sup, hp'len⟩ := hp_in_Gab
  have hp'_sp : IsShortestPath GabI p' := by
    rw [isShortestPath_iff]
    refine le_antisymm ?_ (GabI.dist_le p')
    calc p'.length = p.length := hp'len
      _ = G.induced.dist a b := isShortestPath_iff.mp hp
      _ ≤ GabI.dist a b := by
        obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist p'.reachable
        rw [← hq, ← Walk.length_mapLe (h := hle)]; exact G.induced.dist_le (q.mapLe hle)
  have hplen : p'.length < Gab.distinctVertices.length := by
    have hc := List.Nodup.length_le_card hp'_sp.isPath.support_nodup
    rw [Walk.length_support, card_vertices_eq] at hc
    dsimp only [Gab] at *; rw [coreAvoidGraph_distinctVertices] at *; omega
  set onP := Gab.distinctVertices.filter fun v =>
    decide (distNat Gab a.1 v + distNat Gab v b.1 = distNat Gab a.1 b.1)
  have honP_iff : ∀ v : ℕ, v ∈ onP ↔ ∃ w ∈ p.support, w.1 = v := by
    intro v
    simp only [onP, List.mem_filter, Graph.mem_distinctVertices, decide_eq_true_eq]
    constructor
    · rintro ⟨hvV, hsum⟩
      have hd_ab : distNat Gab a.1 b.1 = p'.length := by
        rw [hdist_Gab p'.reachable, ← isShortestPath_iff.mp hp'_sp]
      have hreach_av : GabI.Reachable a ⟨v, hvV⟩ := by
        by_contra hnr
        have h1 : distNat Gab a.1 v = Gab.distinctVertices.length :=
          distNat_eq_length_of_not_reachable (G := Gab) a.2 hvV hnr
        omega
      have hreach_vb : GabI.Reachable ⟨v, hvV⟩ b := by
        by_contra hnr
        have h1 : distNat Gab v b.1 = Gab.distinctVertices.length :=
          distNat_eq_length_of_not_reachable (G := Gab) hvV b.2 hnr
        omega
      rw [hdist_Gab hreach_av, hdist_Gab hreach_vb, hd_ab] at hsum
      obtain ⟨q₁, hq₁⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach_av
      obtain ⟨q₂, hq₂⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach_vb
      let q_full := q₁.append q₂
      have hq_map_path : (q_full.mapLe hle).IsPath := by
        have hspG : IsShortestPath G.induced (q_full.mapLe hle) := by
          rw [isShortestPath_iff, Walk.length_mapLe, Walk.length_append, hq₁, hq₂, hsum, hp'len,
            isShortestPath_iff.mp hp]
        exact hspG.isPath
      have hq_int : ∀ w ∈ (q_full.mapLe hle).support, w ≠ a → w ≠ b → w.1 ∉ C := by
        intro w hw hwa hwb hwC
        rw [hsup_mapLe] at hw
        cases hqf : q_full with
        | nil => simp only [hqf, Walk.support_nil, List.mem_singleton] at hw; exact hwa hw
        | @cons _ x _ hax r =>
          have hmem_e : ∃ u, GabI.Adj w u := by
            have := List.mem_cons.mp (hqf ▸ hw)
            rcases this with rfl | hr
            · exact ⟨x, hax⟩
            · have hne_nil : ¬(q_full.takeUntil w (hqf ▸ hw)).Nil := Walk.not_nil_of_ne hwa.symm
              let rev := (q_full.takeUntil w (hqf ▸ hw)).reverse
              cases hrev : rev with
              | nil => exact (hwa rfl).elim
              | @cons _ u _ hwu _ => exact ⟨u, hwu⟩
          obtain ⟨u, hwu⟩ := hmem_e
          rcases (coreAvoidGraph_adj_iff.mp hwu).2.1 with h1 | h2 | h3
          · exact hwa (Subtype.ext h1)
          · exact hwb (Subtype.ext h2)
          · exact h3 hwC
      have hq_eq_p := unique_path_avoiding_core_general W hq_map_path hp.isPath hq_int hint
      refine ⟨⟨v, hvV⟩, ?_, rfl⟩
      rw [← hq_eq_p, hsup_mapLe]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (Walk.end_mem_support q₁))
    · rintro ⟨w, hwP, rfl⟩
      refine ⟨w.2, ?_⟩
      have hw_p' : w ∈ p'.support := hp'sup ▸ hwP
      rw [hdist_Gab (p'.takeUntil w hw_p').reachable, hdist_Gab (p'.dropUntil w hw_p').reachable,
        hdist_Gab p'.reachable, ← isShortestPath_iff.mp (hp'_sp.takeUntil hw_p'),
        ← isShortestPath_iff.mp (hp'_sp.dropUntil hw_p'), ← isShortestPath_iff.mp hp'_sp]
      have hlen_sp := congrArg Walk.length (Walk.take_spec p' hw_p')
      rw [Walk.length_append] at hlen_sp; exact hlen_sp
  -- Now `pathFromSubset Gab a.1 onP = p'.support.map Subtype.val = p.support.map Subtype.val`!
  unfold coreSegmentPath; rw [pathFromSubset_eq, ← hp'sup]
  have hsub_len : ∀ w ∈ p'.support, GabI.dist a w < Gab.distinctVertices.length := fun w hw => by
    have hc := List.Nodup.length_le_card (hp'_sp.takeUntil hw).isPath.support_nodup
    rw [Walk.length_support, card_vertices_eq, isShortestPath_iff.mp (hp'_sp.takeUntil hw)] at hc
    dsimp only [Gab] at *; rw [coreAvoidGraph_distinctVertices] at *; omega
  have hmem_res : ∀ v,
      v ∈ ((List.range Gab.distinctVertices.length).flatMap fun d =>
        onP.filter fun z => decide (distNat Gab a.1 z = d)) ↔ v ∈ p'.support.map Subtype.val := by
    intro v
    simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨_, _, hv_on, _⟩
      obtain ⟨w, hw, rfl⟩ := (honP_iff v).mp hv_on
      exact ⟨w, hp'sup ▸ hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨GabI.dist a w, hsub_len w hw, (honP_iff w.1).mpr ⟨w, hp'sup.symm ▸ hw, rfl⟩,
        hdist_Gab (p'.takeUntil w hw).reachable⟩
  have honP_nd : onP.Nodup := G.nodup_distinctVertices.filter _
  have hnd_res : (((List.range Gab.distinctVertices.length).flatMap fun d =>
      onP.filter fun z => decide (distNat Gab a.1 z = d))).Nodup :=
    List.nodup_flatMap.mpr ⟨fun _ _ => honP_nd.filter _,
      (List.nodup_range (n := Gab.distinctVertices.length)).imp fun hne _ h1 h2 =>
        hne ((decide_eq_true_eq.mp (List.mem_filter.mp h1).2).symm.trans
          (decide_eq_true_eq.mp (List.mem_filter.mp h2).2))⟩
  have hnd_p' : (p'.support.map Subtype.val).Nodup :=
    hp'_sp.isPath.support_nodup.map fun _ _ h => Subtype.ext h
  have hperm := (List.perm_ext_iff_of_nodup hnd_res hnd_p').mpr hmem_res
  have hord1 : (((List.range Gab.distinctVertices.length).flatMap fun d =>
      onP.filter fun z => decide (distNat Gab a.1 z = d))).Pairwise
      (fun x y => distNat Gab a.1 x ≤ distNat Gab a.1 y) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun d _ => List.pairwise_iff_getElem.mpr fun i j hi hj _ => ?_,
      List.pairwise_iff_getElem.mpr fun i j hi hj hij x hx y hy => ?_⟩
    · have h1 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hi)).2
      have h2 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hj)).2; omega
    · have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
      have h2 := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
      simp only [List.getElem_range] at h1 h2; omega
  have hord2 : (p'.support.map Subtype.val).Pairwise
      (fun x y => distNat Gab a.1 x ≤ distNat Gab a.1 y) := by
    rw [List.pairwise_map]
    exact (hp'_sp.support_pairwise_dist_lt GabI).imp_of_mem fun {x y} hx hy hlt => by
      rw [hdist_Gab (p'.takeUntil x hx).reachable, hdist_Gab (p'.takeUntil y hy).reachable]
      exact le_of_lt hlt
  have hinj : ∀ x ∈ p'.support.map Subtype.val, ∀ y ∈ p'.support.map Subtype.val,
      distNat Gab a.1 x = distNat Gab a.1 y → x = y := by
    intro x hx y hy hdeq
    obtain ⟨wx, hwx, rfl⟩ := List.mem_map.mp hx
    obtain ⟨wy, hwy, rfl⟩ := List.mem_map.mp hy
    rw [hdist_Gab (p'.takeUntil wx hwx).reachable,
      hdist_Gab (p'.takeUntil wy hwy).reachable] at hdeq
    exact congrArg Subtype.val (eq_of_mem_support_shortest_of_dist_eq hp'_sp hwx hwy hdeq)
  have htake1 : ((List.range Gab.distinctVertices.length).flatMap fun d =>
      (onP.filter fun z => decide (distNat Gab a.1 z = d)).take 1) =
      ((List.range Gab.distinctVertices.length).flatMap fun d =>
        onP.filter fun z => decide (distNat Gab a.1 z = d)) := by
    refine List.flatMap_congr fun d _ => ?_
    have hnd_f : (onP.filter fun z => decide (distNat Gab a.1 z = d)).Nodup := honP_nd.filter _
    cases hf : onP.filter fun z => decide (distNat Gab a.1 z = d) with
    | nil => rfl
    | cons x₁ tl =>
      cases tl with
      | nil => rfl
      | cons x₂ tl' =>
        exfalso
        have hx1 : x₁ ∈ onP.filter fun z => decide (distNat Gab a.1 z = d) := by
          rw [hf]; exact List.mem_cons_self
        have hx2 : x₂ ∈ onP.filter fun z => decide (distNat Gab a.1 z = d) := by
          rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have h1' := List.mem_filter.mp hx1; have h2' := List.mem_filter.mp hx2
        obtain ⟨w1, hw1, rfl⟩ := (honP_iff x₁).mp h1'.1
        obtain ⟨w2, hw2, rfl⟩ := (honP_iff x₂).mp h2'.1
        have hEq12 : w1.1 = w2.1 := hinj _ (List.mem_map.mpr ⟨w1, hp'sup ▸ hw1, rfl⟩)
          _ (List.mem_map.mpr ⟨w2, hp'sup ▸ hw2, rfl⟩)
          ((decide_eq_true_eq.mp h1'.2).trans (decide_eq_true_eq.mp h2'.2).symm)
        rw [hf] at hnd_f
        exact (List.nodup_cons.mp hnd_f).1 (hEq12 ▸ List.mem_cons_self)
  rw [htake1]
  exact perm_eq_of_pairwise_le_of_inj hperm hord1 hord2 hinj

/-- Correctness of `maxLeafCandBool`: `x ∈ MESP ↔ ∃ r < 2 ^ |C|, maxLeafCandBool x r = true`. -/
theorem maxLeafCandBool_correct (x : MESPInstance) :
    x ∈ MESP ↔ ∃ r < 2 ^ (suppressDegTwoCore x.graph).length, maxLeafCandBool x r = true := by
  dsimp only [maxLeafCandBool]
  set G := x.graph; set k := x.target; set vs := G.distinctVertices
  by_cases hConn : G.induced.Connected
  swap
  · have hcf : connectedBool G = false :=
      Bool.eq_false_iff.mpr fun hc => hConn ((connectedBool_eq_true_iff G).mp hc)
    simp only [hcf, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    exact ⟨fun hx => (hConn (mem_MESP_iff.mp hx).1).elim, fun ⟨_, _, h⟩ => h.elim⟩
  have hct : connectedBool G = true := (connectedBool_eq_true_iff G).mpr hConn
  by_cases hn1 : vs.length ≤ 1
  · simp only [hct, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true hn1]
    refine ⟨fun _ => ⟨0, Nat.two_pow_pos _, trivial⟩, fun _ => mem_MESP_iff.mpr ⟨hConn, ?_⟩⟩
    obtain ⟨v₀⟩ := hConn.nonempty
    have hcard_eq := card_vertices_eq G
    refine hasMESP_iff.mpr ⟨v₀, v₀, Walk.nil, isShortestPath_iff.mpr (by simp),
      hasEccentricityLe_iff.mpr fun z => ?_⟩
    have : Subsingleton {z // z ∈ G.vertices} :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [hcard_eq]; exact hn1)
    exact ⟨v₀, by simp, by rw [Subsingleton.elim z v₀]; simp⟩
  simp only [hct, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_false hn1]
  set C := suppressDegTwoCore G
  constructor
  · intro hx
    obtain ⟨hCsub, _, H, hW, _⟩ := suppressDegTwoCore_spec hConn (show 2 ≤ vs.length by omega)
    obtain ⟨W⟩ := isGraphSubdivision_iff.mp hW
    obtain ⟨s, t, p, hp_sp, hp_ecc⟩ := hasMESP_iff.mp (mem_MESP_iff.mp hx).2
    have hCnd : C.Nodup := G.nodup_distinctVertices.sublist hCsub
    -- Encode `L = P ∩ C` as a `|C|`-bit mask `r < 2 ^ C.length`:
    let J : Finset (Fin C.length) := Finset.univ.filter fun i =>
      ∃ w ∈ p.support, w.1 = C[i.1]
    let r : ℕ := ∑ i ∈ J, 2 ^ i.1
    have hr_lt : r < 2 ^ C.length := by
      calc r = ∑ i ∈ J, 2 ^ i.1 := rfl
        _ ≤ ∑ i : Fin C.length, 2 ^ i.1 := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = 2 ^ C.length - 1 := by
          clear J r
          induction C.length with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih, pow_succ]
            have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
        _ < 2 ^ C.length := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
    set L := ((C.zipIdx).filter fun q => r.testBit q.2).map Prod.fst
    have hL_iff : ∀ w : {z // z ∈ G.vertices}, w.1 ∈ L ↔ w.1 ∈ C ∧ w ∈ p.support := by
      intro w
      simp only [L, List.mem_map, List.mem_filter, mem_zipIdx_zero_iff_ml, Prod.exists]
      constructor
      · rintro ⟨_, i, ⟨⟨hi, hget⟩, hbit⟩, rfl⟩
        rw [sum_two_pow_fin_testBit_ml, decide_eq_true_eq] at hbit
        obtain ⟨j, hj, hji⟩ := hbit
        have hij : i = j.1 := hji.symm
        obtain ⟨w', hw', hweq⟩ := (Finset.mem_filter.mp hj).2
        have hww : w' = w := Subtype.ext (by simp only [hweq, ← hget, hij])
        exact ⟨hget ▸ List.getElem_mem hi, hww ▸ hw'⟩
      · rintro ⟨hwC, hwP⟩
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hwC
        refine ⟨w.1, i, ⟨⟨hi, hget⟩, ?_⟩, rfl⟩
        rw [sum_two_pow_fin_testBit_ml, decide_eq_true_eq]
        exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwP, hget.symm⟩, rfl⟩
    -- Prove `reconstructCorePath G C L s.1 t.1 = p.support.map Subtype.val`!
    have hrec : reconstructCorePath G C L s.1 t.1 = p.support.map Subtype.val := by
      unfold reconstructCorePath
      by_cases hst : s = t
      · subst hst
        simp only [decide_true, ↓reduceIte]
        cases hp0 : p with
        | nil => simp
        | cons _ _ =>
          have hlen := isShortestPath_iff.mp hp_sp
          rw [hp0, SimpleGraph.dist_self] at hlen; simp at hlen
      · have hst_val : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
        simp only [decide_eq_false hst_val, Bool.false_eq_true, ↓reduceIte]
        let qC : {z // z ∈ G.vertices} → Bool := fun z => decide (z.1 ∈ C ∧ z ≠ s ∧ z ≠ t)
        let π_sub := p.support.filter qC
        -- Show the sorted `π` equals `π_sub.map Subtype.val`:
        set Lint := L.filter fun v => decide (v ≠ s.1) && decide (v ≠ t.1)
        set π := (List.range G.distinctVertices.length).flatMap fun d =>
          Lint.filter fun v => decide (distNat G s.1 v = d)
        have hLint_iff : ∀ w : {z // z ∈ G.vertices}, w.1 ∈ Lint ↔ w ∈ π_sub := fun w => by
          simp only [Lint, π_sub, qC, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
            hL_iff, ne_eq, Subtype.ext_iff]
          tauto
        have hπ_eq : π = π_sub.map Subtype.val := by
          have hLnd : Lint.Nodup := (hCnd.sublist (by
            simpa [L, map_fst_zipIdx_eq_ml] using (List.filter_sublist (l := C.zipIdx)
              (p := fun q => r.testBit q.2)).map Prod.fst)).filter _
          have hmem : ∀ v, v ∈ π ↔ v ∈ π_sub.map Subtype.val := fun v => by
            simp only [π, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq,
              List.mem_map]
            refine ⟨fun ⟨_, _, hvL, _⟩ => ?_, fun ⟨w, hw, heq⟩ => heq ▸ ?_⟩
            · have hvC : v ∈ C := by
                have := (List.mem_filter.mp hvL).1
                simp only [L, List.mem_map, List.mem_filter] at this
                obtain ⟨⟨_, i⟩, ⟨hmem_z, _⟩, rfl⟩ := this
                rw [mem_zipIdx_zero_iff_ml] at hmem_z
                exact hmem_z.2 ▸ List.getElem_mem hmem_z.1
              have hvV : v ∈ G.vertices := Graph.mem_distinctVertices.mp (hCsub.subset hvC)
              exact ⟨⟨v, hvV⟩, (hLint_iff _).mp hvL, rfl⟩
            · refine ⟨G.induced.dist s w, ?_, (hLint_iff w).mpr hw,
              distNat_eq_dist s.2 w.2 (hConn s w)⟩
              obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn s w)
              have hc := List.Nodup.length_le_card (isShortestPath_iff.mpr hq).isPath.support_nodup
              rw [Walk.length_support, card_vertices_eq] at hc; omega
          have hnd1 : π.Nodup := List.nodup_flatMap.mpr ⟨fun _ _ => hLnd.filter _,
            (List.nodup_range (n := G.distinctVertices.length)).imp fun hne _ h1 h2 =>
              hne ((decide_eq_true_eq.mp (List.mem_filter.mp h1).2).symm.trans
                (decide_eq_true_eq.mp (List.mem_filter.mp h2).2))⟩
          have hnd2 : (π_sub.map Subtype.val).Nodup :=
            (hp_sp.isPath.support_nodup.filter _).map fun _ _ h => Subtype.ext h
          have hperm := (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem
          have hord1 : π.Pairwise (fun x y => distNat G s.1 x ≤ distNat G s.1 y) := by
            rw [List.pairwise_flatMap]
            refine ⟨fun d _ => List.pairwise_iff_getElem.mpr fun i j hi hj _ => ?_,
              List.pairwise_iff_getElem.mpr fun i j hi hj hij x hx y hy => ?_⟩
            · have h1 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hi)).2
              have h2 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hj)).2; omega
            · have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
              have h2 := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
              simp only [List.getElem_range] at h1 h2; omega
          have hord2 : (π_sub.map Subtype.val).Pairwise (fun x y => distNat G s.1 x ≤
            distNat G s.1 y) := by
            rw [List.pairwise_map]
            exact ((hp_sp.support_pairwise_dist_lt G.induced).sublist
              List.filter_sublist).imp_of_mem
              fun {x y} _ _ hlt => by
                rw [distNat_eq_dist s.2 x.2 (hConn s x), distNat_eq_dist s.2 y.2 (hConn s y)]
                exact le_of_lt hlt
          have hinj : ∀ x ∈ π_sub.map Subtype.val, ∀ y ∈ π_sub.map Subtype.val,
              distNat G s.1 x = distNat G s.1 y → x = y := by
            intro x hx y hy hdeq
            obtain ⟨wx, hwx, rfl⟩ := List.mem_map.mp hx
            obtain ⟨wy, hwy, rfl⟩ := List.mem_map.mp hy
            rw [distNat_eq_dist s.2 wx.2 (hConn s wx),
              distNat_eq_dist s.2 wy.2 (hConn s wy)] at hdeq
            exact congrArg Subtype.val (eq_of_mem_support_shortest_of_dist_eq hp_sp
              (List.mem_filter.mp hwx).1 (List.mem_filter.mp hwy).1 hdeq)
          exact perm_eq_of_pairwise_le_of_inj hperm hord1 hord2 hinj
        -- Now prove `[s.1] ++ (pairs.flatMap fun pq => (coreSegmentPath G C pq.1 pq.2).tail) =
        -- p.support.map Subtype.val`
        -- by induction on `π_sub`!
        rw [hπ_eq]
        suffices ∀ (l : List {z // z ∈ G.vertices}) {a b : {z // z ∈ G.vertices}}
            (q : G.induced.Walk a b), IsShortestPath G.induced q →
            q.support.filter (fun z => decide (z.1 ∈ C ∧ z ≠ a ∧ z ≠ b)) = l →
            (∀ z ∈ l, z.1 ∈ C) →
            [a.1] ++ (((([a.1] ++ l.map Subtype.val ++ [b.1]).zip
              ([a.1] ++ l.map Subtype.val ++ [b.1]).tail)).flatMap
                fun pq => (coreSegmentPath G C pq.1 pq.2).tail) =
              q.support.map Subtype.val by
          have hq_filt : p.support.filter (fun z => decide (z.1 ∈ C ∧ z ≠ s ∧ z ≠ t)) = π_sub := rfl
          exact this π_sub p hp_sp hq_filt (fun z hz =>
              (decide_eq_true_eq.mp (List.mem_filter.mp hz).2).1)
        intro l; induction l with
        | nil =>
          intro a b q hq hfilt _
          simp only [List.map_nil, List.append_nil, List.singleton_append, List.tail_cons,
            List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
          have hseg := coreSegmentPath_eq W hq fun w hw hwa hwb hwC => by
            have : w ∈ q.support.filter (fun z => decide (z.1 ∈ C ∧ z ≠ a ∧ z ≠ b)) :=
              List.mem_filter.mpr ⟨hw, decide_eq_true ⟨hwC, hwa, hwb⟩⟩
            rw [hfilt] at this; simp at this
          rw [hseg, walk_support_eq_cons q]; rfl
        | cons c l ih =>
          intro a b q hq hfilt hlC
          have hc_mem : c ∈ q.support.filter (fun z => decide (z.1 ∈ C ∧ z ≠ a ∧ z ≠ b)) :=
            hfilt ▸ List.mem_cons_self
          have hc_q : c ∈ q.support := (List.mem_filter.mp hc_mem).1
          have hc_spec := decide_eq_true_eq.mp (List.mem_filter.mp hc_mem).2
          have hne_f : q.support.filter (fun z => decide (z.1 ∈ C ∧ z ≠ a ∧ z ≠ b)) ≠ [] := by
            rw [hfilt]; exact List.cons_ne_nil _ _
          obtain ⟨hpre, hdrop⟩ := filter_takeUntil_head_eq_nil hq.isPath
            (fun z => decide (z.1 ∈ C ∧ z ≠ a ∧ z ≠ b)) hne_f
          have hc_head : (q.support.filter (fun z => decide (z.1 ∈ C ∧ z ≠ a ∧
            z ≠ b))).head hne_f = c := by
            simp only [hfilt, List.head_cons]
          have hseg_ac := coreSegmentPath_eq W (hq.takeUntil hc_q) fun w hw hwa hwc hwC => by
            have hdl := List.dropLast_append_getLast (Walk.support_ne_nil (q.takeUntil c hc_q))
            rw [Walk.getLast_support] at hdl
            have hwd : w ∈ (q.takeUntil c hc_q).support.dropLast := by
              rw [← hdl, List.mem_append] at hw; exact hw.resolve_right (by simpa using hwc)
            have hwb : w ≠ b := fun h => by
              subst h
              have hnd := hq.isPath.support_nodup
              have hsp := congrArg Walk.support (Walk.take_spec q hc_q)
              rw [Walk.support_append] at hsp; rw [← hsp] at hnd
              have hbt : w ∈ (q.dropUntil c hc_q).support.tail := by
                have hm := Walk.end_mem_support (q.dropUntil c hc_q)
                rw [walk_support_eq_cons] at hm; exact (List.mem_cons.mp
                  hm).resolve_left hc_spec.2.2.symm
              exact (List.nodup_append.mp hnd).2.2 w (List.mem_of_mem_dropLast hwd) w hbt rfl
            have hm : w ∈ (q.takeUntil c hc_q).support.dropLast.filter (fun z => decide (z.1 ∈ C ∧
              z ≠ a ∧ z ≠ b)) :=
              List.mem_filter.mpr ⟨hwd, decide_eq_true ⟨hwC, hwa, hwb⟩⟩
            have hcong_pre : ∀ (x y : {z // z ∈ G.vertices}) (hx : x ∈ q.support)
                (hy : y ∈ q.support), x = y → (q.takeUntil x hx).support.dropLast.filter (fun z =>
                  decide (z.1 ∈ C ∧ z ≠ a ∧ z ≠ b)) =
                (q.takeUntil y hy).support.dropLast.filter (fun z =>
                  decide (z.1 ∈ C ∧ z ≠ a ∧ z ≠ b)) := by rintro _ _ _ _ rfl; rfl
            have hp' : (q.takeUntil c hc_q).support.dropLast.filter (fun z => decide (z.1 ∈ C ∧
              z ≠ a ∧ z ≠ b)) = [] := (hcong_pre c _ hc_q _ hc_head.symm).trans hpre
            rw [hp'] at hm; simp at hm
          have hdrop_filt : (q.dropUntil c hc_q).support.filter (fun z => decide (z.1 ∈ C ∧ z ≠ c ∧
            z ≠ b)) = l := by
            have hcong_drop : ∀ (x y : {z // z ∈ G.vertices}) (hx : x ∈ q.support)
                (hy : y ∈ q.support), x = y → (q.dropUntil x hx).support.filter (fun z =>
                  decide (z.1 ∈ C ∧ z ≠ a ∧ z ≠ b)) =
                (q.dropUntil y hy).support.filter (fun z =>
                  decide (z.1 ∈ C ∧ z ≠ a ∧ z ≠ b)) := by rintro _ _ _ _ rfl; rfl
            have hd' : (q.dropUntil c hc_q).support.filter (fun z => decide (z.1 ∈ C ∧ z ≠ a ∧
              z ≠ b)) = c :: l := ((hcong_drop c _ hc_q _ hc_head.symm).trans hdrop).trans hfilt
            have ha_not : a ∉ (q.dropUntil c hc_q).support := by
              intro ha_in
              have hnd := hq.isPath.support_nodup
              have hsp := congrArg Walk.support (Walk.take_spec q hc_q)
              rw [Walk.support_append] at hsp; rw [← hsp] at hnd
              have ha_tl : a ∈ (q.dropUntil c hc_q).support.tail := by
                rw [walk_support_eq_cons] at ha_in; exact (List.mem_cons.mp
                  ha_in).resolve_left hc_spec.2.1.symm
              exact (List.nodup_append.mp hnd).2.2 a (Walk.start_mem_support _) a ha_tl rfl
            have h1 : (q.dropUntil c hc_q).support.filter (fun z => decide (z.1 ∈ C ∧ z ≠ c ∧
              z ≠ b)) =
                ((q.dropUntil c hc_q).support.filter (fun z => decide (z.1 ∈ C ∧ z ≠ a ∧
                  z ≠ b))).tail := by
              rw [walk_support_eq_cons (q.dropUntil c hc_q), List.filter_cons,
                decide_eq_false (by simp), List.filter_cons, decide_eq_true hc_spec]
              simp only [Bool.false_eq_true, ↓reduceIte, List.tail_cons]
              refine List.filter_congr fun z hz => ?_
              have hza : z ≠ a := fun h => by
                have hm : z ∈ (q.dropUntil c hc_q).support := by
                  rw [walk_support_eq_cons]; exact List.mem_cons_of_mem _ hz
                exact ha_not (h ▸ hm)
              have hzc : z ≠ c := fun h => by
                have hnd := (hq.isPath.dropUntil hc_q).support_nodup
                rw [walk_support_eq_cons] at hnd; exact (List.nodup_cons.mp hnd).1 (h ▸ hz)
              simp [hza, hzc]
            rw [h1, hd', List.tail_cons]
          have hih := ih (q.dropUntil c hc_q) (hq.dropUntil hc_q) hdrop_filt
            (fun z hz => hlC z (List.mem_cons_of_mem _ hz))
          simp only [List.map_cons, List.cons_append, List.nil_append, List.tail_cons,
            List.zip_cons_cons, List.flatMap_cons] at hih ⊢
          rw [hseg_ac, walk_support_eq_cons (q.takeUntil c hc_q), List.map_cons, List.tail_cons]
          have hsplit_sup : q.support.map Subtype.val =
              (q.takeUntil c hc_q).support.map Subtype.val ++
                ((q.dropUntil c hc_q).support.map Subtype.val).tail := by
            have := congrArg (fun w => w.support.map Subtype.val) (Walk.take_spec q hc_q)
            rw [Walk.support_append, List.map_append, List.map_tail] at this; exact this.symm
          rw [hsplit_sup, walk_support_eq_cons (q.takeUntil c hc_q), List.map_cons,
            walk_support_eq_cons (q.dropUntil c hc_q), List.map_cons, List.tail_cons]
          have hih' : (([c.1] ++ (List.map Subtype.val l ++ [b.1])).zip
            (List.map Subtype.val l ++ [b.1])).flatMap
              (fun pq => (coreSegmentPath G C pq.1 pq.2).tail) =
              List.map Subtype.val (q.dropUntil c hc_q).support.tail := by
            rw [walk_support_eq_cons (q.dropUntil c hc_q), List.map_cons] at hih
            simpa only [List.singleton_append, List.cons_append, List.nil_append, List.cons.injEq,
              true_and] using hih
          simpa [List.append_assoc] using congrArg (fun tl =>
              a.1 :: ((q.takeUntil c hc_q).support.tail.map Subtype.val ++ tl)) hih'
    refine ⟨r, hr_lt, List.any_eq_true.mpr ⟨s.1, Graph.mem_distinctVertices.mpr s.2,
      List.any_eq_true.mpr ⟨t.1, Graph.mem_distinctVertices.mpr t.2, ?_⟩⟩⟩
    rw [hrec]
    exact isMESPPathBool_eq_true_iff.mpr ⟨hConn, s, t, p, hp_sp, rfl, hp_ecc⟩
  · rintro ⟨r, _, h⟩
    obtain ⟨s, _, ht⟩ := List.any_eq_true.mp h
    obtain ⟨t, _, hmesp⟩ := List.any_eq_true.mp ht
    obtain ⟨_, u, v, p, hp, _, hecc⟩ := isMESPPathBool_eq_true_iff.mp hmesp
    exact mem_MESP_iff.mpr ⟨hConn, hasMESP_iff.mpr ⟨u, v, p, hp, hecc⟩⟩

private lemma computableInPolyTime_hasEdgeList :
    ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => hasEdgeList q.1.1 q.1.2 q.2)
      (encPair (encPair (encList (encPair encNat encNat)) encNat) encNat) encBool := by
  unfold hasEdgeList
  set encQ := encPair (encPair (encList (encPair encNat encNat)) encNat) encNat
  refine ComputableInPolyTime.anyWithInput
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) ?_
  have he1 := (ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.snd encQ (encPair encNat encNat))
  have he2 := (ComputableInPolyTime.snd encNat encNat).comp
    (ComputableInPolyTime.snd encQ (encPair encNat encNat))
  have hu := (ComputableInPolyTime.snd (encList (encPair encNat encNat)) encNat).comp
    ((ComputableInPolyTime.fst _ encNat).comp
      (ComputableInPolyTime.fst encQ (encPair encNat encNat)))
  have hv := (ComputableInPolyTime.snd _ encNat).comp
    (ComputableInPolyTime.fst encQ (encPair encNat encNat))
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_and'
      ((ComputableInPolyTime.beq he1 hu).of_enc_eq fun _ => by simp [beq_eq_decide])
      ((ComputableInPolyTime.beq he2 hv).of_enc_eq fun _ => by simp [beq_eq_decide]))
    (ComputableInPolyTime.bool_and'
      ((ComputableInPolyTime.beq he1 hv).of_enc_eq fun _ => by simp [beq_eq_decide])
      ((ComputableInPolyTime.beq he2 hu).of_enc_eq fun _ => by simp [beq_eq_decide]))

private lemma computableInPolyTime_hasEdgeList_comp {α : Type} {encIn : α ↪ List Bool}
    {fE : α → List (ℕ × ℕ)} {fu fv : α → ℕ}
    (hE : ComputableInPolyTime fE encIn (encList (encPair encNat encNat)))
    (hu : ComputableInPolyTime fu encIn encNat) (hv : ComputableInPolyTime fv encIn encNat) :
    ComputableInPolyTime (fun a => hasEdgeList (fE a) (fu a) (fv a)) encIn encBool :=
  (computableInPolyTime_hasEdgeList.comp ((hE.prod hu).prod hv)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_suppressDegTwoStep :
    ComputableInPolyTime suppressDegTwoStep
      (encPair (encList encNat) (encList (encPair encNat encNat)))
      (encPair (encList encNat) (encList (encPair encNat encNat))) := by
  unfold suppressDegTwoStep
  set encSt := encPair (encList encNat) (encList (encPair encNat encNat))
  have hC : ComputableInPolyTime (fun st : List ℕ × List (ℕ × ℕ) => st.1) encSt
      (encList encNat) := ComputableInPolyTime.fst _ _
  have hE : ComputableInPolyTime (fun st : List ℕ × List (ℕ × ℕ) => st.2) encSt
      (encList (encPair encNat encNat)) := ComputableInPolyTime.snd _ _
  have hnbrs : ComputableInPolyTime
      (fun q : (List ℕ × List (ℕ × ℕ)) × ℕ =>
        q.1.1.filter fun x => decide (x ≠ q.2) && hasEdgeList q.1.2 q.2 x)
      (encPair encSt encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (hC.comp (ComputableInPolyTime.fst _ _)) ?_
    have hf1 := ComputableInPolyTime.fst (encPair encSt encNat) encNat
    have hx := ComputableInPolyTime.snd (encPair encSt encNat) encNat
    have hw := (ComputableInPolyTime.snd encSt encNat).comp hf1
    have hne : ComputableInPolyTime
        (fun p : ((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => decide (p.2 ≠ p.1.2))
        (encPair (encPair encSt encNat) encNat) encBool :=
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq hx hw)).of_enc_eq
        fun _ => by simp [beq_eq_decide]
    have he := computableInPolyTime_hasEdgeList_comp
      (hE.comp ((ComputableInPolyTime.fst encSt encNat).comp hf1)) hw hx
    exact ComputableInPolyTime.bool_and' hne he
  let cand (st : List ℕ × List (ℕ × ℕ)) : Option ℕ :=
    st.1.find? fun w =>
      let nbrs := st.1.filter fun x => decide (x ≠ w) && hasEdgeList st.2 w x
      decide (nbrs.length = 2) && !hasEdgeList st.2 (nbrs.getD 0 0) (nbrs.getD 1 0)
  have hcand : ComputableInPolyTime cand encSt (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hC ?_
    have hl2 : ComputableInPolyTime
        (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ =>
          decide ((p.1.1.filter fun x => decide (x ≠ p.2) && hasEdgeList p.1.2 p.2 x).length = 2))
        (encPair encSt encNat) encBool :=
      (ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encNat).comp hnbrs)
        (ComputableInPolyTime.const 2)).of_enc_eq fun _ => by simp [beq_eq_decide]
    have ha := ComputableInPolyTime.listGetDWithInput hnbrs (ComputableInPolyTime.const 0) 0
    have hb := ComputableInPolyTime.listGetDWithInput hnbrs (ComputableInPolyTime.const 1) 0
    have hnot := ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_hasEdgeList_comp (hE.comp (ComputableInPolyTime.fst _ _)) ha hb)
    exact ComputableInPolyTime.bool_and' hl2 hnot
  have his := ComputableInPolyTime.optionIsSome hcand
  have hw := ComputableInPolyTime.optionGetDWithInput hcand (ComputableInPolyTime.const 0)
  have hnbrs_w := (hnbrs.comp (ComputableInPolyTime.id'.prod hw)).of_enc_eq fun _ => rfl
  have ha := ComputableInPolyTime.listGetDWithInput hnbrs_w (ComputableInPolyTime.const 0) 0
  have hb := ComputableInPolyTime.listGetDWithInput hnbrs_w (ComputableInPolyTime.const 1) 0
  have hC' := ComputableInPolyTime.filterWithInput hC
    (test := fun st x => decide (x ≠ (cand st).getD 0))
    ((ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
        (hw.comp (ComputableInPolyTime.fst _ _)))).of_enc_eq fun _ => by simp [beq_eq_decide])
  have hfilt := ComputableInPolyTime.filterWithInput hE
    (test := fun st e => decide (e.1 ≠ (cand st).getD 0) && decide (e.2 ≠ (cand st).getD 0))
    (ComputableInPolyTime.bool_and'
      ((ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
        (hw.comp (ComputableInPolyTime.fst _ _)))).of_enc_eq fun _ => by simp [beq_eq_decide])
      ((ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
        (hw.comp (ComputableInPolyTime.fst _ _)))).of_enc_eq fun _ => by simp [beq_eq_decide]))
  have hE' := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (hfilt.prod ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
      ((ha.prod hb).prod (ComputableInPolyTime.const ([] : List (ℕ × ℕ))))))
  refine (his.ite' (hC'.prod hE') ComputableInPolyTime.id').of_enc_eq fun st => ?_
  dsimp only [encSt]
  have hcand_eq : List.find? (fun w =>
      decide ((st.1.filter fun x => decide (x ≠ w) && hasEdgeList st.2 w x).length = 2) &&
        !hasEdgeList st.2 ((st.1.filter fun x => decide (x ≠ w) && hasEdgeList st.2 w x).getD 0 0)
          ((st.1.filter fun x => decide (x ≠ w) && hasEdgeList st.2 w x).getD 1 0)) st.1 =
      cand st := rfl
  rw [hcand_eq]
  cases h : cand st <;> simp only [Function.comp_apply, h, Option.isSome_none, Option.isSome_some,
    Option.getD_some, ↓reduceIte, Bool.false_eq_true]

private lemma computableInPolyTime_suppressDegTwoCore :
    ComputableInPolyTime suppressDegTwoCore encGraph (encList encNat) := by
  have hE0 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        G.distinctVertices.flatMap fun u =>
          (G.distinctVertices.filter fun v => decide (u < v) && G.adjBool u v).map fun v => (u, v))
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput Graph.computableInPolyTime_distinctVertices ?_
    have hf1 := ComputableInPolyTime.fst encGraph encNat
    have hu := ComputableInPolyTime.snd encGraph encNat
    have hfilt : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          p.1.distinctVertices.filter fun v => decide (p.2 < v) && p.1.adjBool p.2 v)
        (encPair encGraph encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput
        (Graph.computableInPolyTime_distinctVertices.comp hf1) ?_
      have hf2 := ComputableInPolyTime.fst (encPair encGraph encNat) encNat
      have hv := ComputableInPolyTime.snd (encPair encGraph encNat) encNat
      exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' (hu.comp hf2) hv)
        (Graph.computableInPolyTime_adjBool_comp (hf1.comp hf2) (hu.comp hf2) hv)
    exact ComputableInPolyTime.mapWithInput hfilt
      (f := fun p v => (p.2, v))
      ((hu.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hiter : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).foldl (fun st _ => suppressDegTwoStep st)
          (G.distinctVertices, G.distinctVertices.flatMap fun u =>
            (G.distinctVertices.filter fun v => decide (u < v) && G.adjBool u v).map fun v => (u,
              v)))
      encGraph (encPair (encList encNat) (encList (encPair encNat encNat))) := by
    set encSt := encPair (encList encNat) (encList (encPair encNat encNat))
    have hB : PolyBounded (fun G : Cslib.Complexity.Graph => (encGraph G).length)
        (fun G => (encList encNat G.distinctVertices).length +
          ((G.distinctVertices.length * G.distinctVertices.length + G.distinctVertices.length + 1) *
            (6 * (encList encNat G.distinctVertices).length + 6)) + 4) := by
      have hL := Graph.computableInPolyTime_distinctVertices.polyBounded_length
      have hN : PolyBounded (fun G : Cslib.Complexity.Graph => (encGraph G).length)
          (fun G => G.distinctVertices.length) := by
        simpa only [encUnary_apply, List.length_replicate, Function.comp_apply] using
          ((ComputableInPolyTime.length_list encNat).comp
            Graph.computableInPolyTime_distinctVertices).polyBounded_length
      exact ((hL.add ((((hN.mul hN).add hN).add (PolyBounded.const 1)).mul
        (((PolyBounded.const 6).mul hL).add (PolyBounded.const 6)))).add (PolyBounded.const 4))
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encB := encSt) (encP := encGraph) (par := id) (list :=
        fun G => List.range G.distinctVertices.length)
      (init := fun G => (G.distinctVertices, G.distinctVertices.flatMap fun u =>
        (G.distinctVertices.filter fun v => decide (u < v) && G.adjBool u v).map fun v => (u, v)))
      (step := fun _ st _ => suppressDegTwoStep st)
      ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp
        Graph.computableInPolyTime_distinctVertices))
      (Graph.computableInPolyTime_distinctVertices.prod hE0)
      ((computableInPolyTime_suppressDegTwoStep.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).of_enc_eq
        fun _ => rfl) hB ?_
    intro G i hi
    simp only [List.length_range] at hi
    set st := ((List.range G.distinctVertices.length).take i).foldl (fun st _ =>
        suppressDegTwoStep st)
      (G.distinctVertices, G.distinctVertices.flatMap fun u =>
        (G.distinctVertices.filter fun v => decide (u < v) && G.adjBool u v).map fun v => (u, v))
    have hinv : st.1.Sublist G.distinctVertices ∧ (∀ e ∈ st.2, e.1 ∈ G.distinctVertices ∧
      e.2 ∈ G.distinctVertices) ∧
        st.2.length ≤ G.distinctVertices.length ^ 2 + i := by
      suffices ∀ (k : ℕ),
          let s := ((List.range G.distinctVertices.length).take k).foldl (fun st _ =>
              suppressDegTwoStep st)
            (G.distinctVertices, G.distinctVertices.flatMap fun u =>
              (G.distinctVertices.filter fun v => decide (u < v) && G.adjBool u v).map fun v => (u,
                v))
          s.1.Sublist G.distinctVertices ∧
          (∀ e ∈ s.2, e.1 ∈ G.distinctVertices ∧ e.2 ∈ G.distinctVertices) ∧
          s.2.length ≤ G.distinctVertices.length ^ 2 + k from this i
      intro k; induction k with
      | zero =>
        refine ⟨List.Sublist.refl _, ?_, ?_⟩
        · intro e he
          simp only [List.take_zero, List.foldl_nil, List.mem_flatMap, List.mem_map,
            List.mem_filter] at he
          obtain ⟨u, hu, v, ⟨hv, _⟩, rfl⟩ := he; exact ⟨hu, hv⟩
        · simp only [List.take_zero, List.foldl_nil, add_zero, List.length_flatMap]
          have h1 : ∀ l : List ℕ, (l.map fun u => (G.distinctVertices.filter fun v =>
              decide (u < v) && G.adjBool u v).length).sum ≤
              l.length * G.distinctVertices.length := fun l => by
            induction l with
            | nil => simp
            | cons u l ih =>
              have := List.length_filter_le (fun v => decide (u < v) && G.adjBool u v)
                G.distinctVertices
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
          have h2 := h1 G.distinctVertices; simp only [List.length_map]; rw [sq]; omega
      | succ k ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        by_cases hk : k < G.distinctVertices.length
        · rw [List.take_succ_eq_append_getElem (by simp [hk]), List.foldl_append, List.foldl_cons,
            List.foldl_nil]
          set s := ((List.range G.distinctVertices.length).take k).foldl (fun st _ =>
              suppressDegTwoStep st) _
          unfold suppressDegTwoStep
          dsimp only
          cases hc : s.1.find? _ with
          | none => dsimp only; exact ⟨h1, h2, by omega⟩
          | some w =>
            dsimp only
            set nbrs := s.1.filter fun x => decide (x ≠ w) && hasEdgeList s.2 w x
            have hspec := List.find?_some hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
            have hlen2 : nbrs.length = 2 := hspec.1
            have hmem01 : ∀ j < 2, nbrs.getD j 0 ∈ s.1 := fun j hj => (List.mem_filter.mp (by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact List.getElem_mem (by omega))).1
            refine ⟨List.filter_sublist.trans h1, fun e he => ?_, ?_⟩
            · rcases List.mem_append.mp he with he1 | he2
              · exact h2 e (List.mem_filter.mp he1).1
              · obtain rfl := List.mem_singleton.mp he2
                exact ⟨h1.subset (hmem01 0 (by decide)), h1.subset (hmem01 1 (by decide))⟩
            · simp only [List.length_append, List.length_singleton]
              have := List.length_filter_le (fun e : ℕ × ℕ => decide (e.1 ≠ w) && decide (e.2 ≠
                w)) s.2
              omega
        · rw [List.take_of_length_le (by simp; omega)]
          rw [List.take_of_length_le (by simp; omega)] at h1 h2 h3
          exact ⟨h1, h2, by omega⟩
    have henc1 := length_encList_sublist encNat hinv.1
    have henc2 := length_encList_le (encPair encNat encNat) st.2
      (b := 3 * (encList encNat G.distinctVertices).length + 2) (fun e he => by
        rw [length_encPair]
        have := length_le_encList_of_mem encNat (hinv.2.1 e he).1
        have := length_le_encList_of_mem encNat (hinv.2.1 e he).2; omega)
    rw [length_encPair]; nlinarith
  have hfold_eq : ∀ G : Cslib.Complexity.Graph, suppressDegTwoCore G =
        ((List.range G.distinctVertices.length).foldl (fun st _ => suppressDegTwoStep st)
          (G.distinctVertices, G.distinctVertices.flatMap fun u =>
            (G.distinctVertices.filter fun v => decide (u < v) && G.adjBool u v).map fun v => (u,
              v))).1 := fun G => by
    dsimp only [suppressDegTwoCore]
    have : ∀ (k : ℕ) (st₀ : List ℕ × List (ℕ × ℕ)),
        (List.range k).foldl (fun st _ => suppressDegTwoStep st) st₀ =
          (suppressDegTwoStep^[k]) st₀ := fun k => by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro st₀; rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
          Function.iterate_succ_apply']
    exact congrArg Prod.fst (this _ _).symm
  exact ((ComputableInPolyTime.fst _ _).comp hiter).of_enc_eq
    fun G => congrArg (encList encNat) (hfold_eq G)

private lemma computableInPolyTime_maxLeafCandBool :
    ComputableInPolyTime (fun p : MESPInstance × ℕ => maxLeafCandBool p.1 p.2)
      (encPair encMESPInstance encNat) encBool := by
  have hcoreAvoid : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
          coreAvoidGraph q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encGraph := by
    unfold coreAvoidGraph
    set encQ := encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat
    have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp
      ((ComputableInPolyTime.fst _ encNat).comp (ComputableInPolyTime.fst _ encNat))
    have hC := (ComputableInPolyTime.snd encGraph (encList encNat)).comp
      ((ComputableInPolyTime.fst _ encNat).comp (ComputableInPolyTime.fst _ encNat))
    have ha := (ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat).comp
      (ComputableInPolyTime.fst _ encNat)
    have hb := ComputableInPolyTime.snd (encPair (encPair encGraph (encList encNat)) encNat) encNat
    refine encGraph_mk_polyTime
      ((by fun_prop : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.vertices)
        encGraph (encList encNat)).comp hG) ?_
    refine ComputableInPolyTime.filterWithInput
      ((by fun_prop : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.edges)
        encGraph (encList (encPair encNat encNat))).comp hG) ?_
    have hf1 := ComputableInPolyTime.fst encQ (encPair encNat encNat)
    have he := ComputableInPolyTime.snd encQ (encPair encNat encNat)
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_or'
          ((ComputableInPolyTime.beq he1 (ha.comp hf1)).of_enc_eq fun _ => by simp [beq_eq_decide])
          ((ComputableInPolyTime.beq he1 (hb.comp hf1)).of_enc_eq fun _ => by simp [beq_eq_decide]))
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem (hC.comp hf1) he1)))
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_or'
          ((ComputableInPolyTime.beq he2 (ha.comp hf1)).of_enc_eq fun _ => by simp [beq_eq_decide])
          ((ComputableInPolyTime.beq he2 (hb.comp hf1)).of_enc_eq fun _ => by simp [beq_eq_decide]))
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem (hC.comp hf1) he2)))
  have hseg : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
          coreSegmentPath q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) (encList encNat) := by
    unfold coreSegmentPath
    set encQ := encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat
    have ha : ComputableInPolyTime (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => q.1.2)
        encQ encNat := by fun_prop
    have hb : ComputableInPolyTime (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => q.2)
        encQ encNat := by fun_prop
    refine (computableInPolyTime_pathFromSubset.comp
      ((hcoreAvoid.prod ha).prod ?_)).of_enc_eq fun _ => rfl
    refine ComputableInPolyTime.filterWithInput
      (Graph.computableInPolyTime_distinctVertices.comp hcoreAvoid) ?_
    have hf1 := ComputableInPolyTime.fst encQ encNat
    have hv := ComputableInPolyTime.snd encQ encNat
    have hd1 := computableInPolyTime_distNat_comp (hcoreAvoid.comp hf1) (ha.comp hf1) hv
    have hd2 := computableInPolyTime_distNat_comp (hcoreAvoid.comp hf1) hv (hb.comp hf1)
    have hd3 := computableInPolyTime_distNat_comp (hcoreAvoid.comp hf1) (ha.comp hf1) (hb.comp hf1)
    exact (ComputableInPolyTime.unary_beq (ComputableInPolyTime.unary_add.comp (hd1.prod hd2))
      hd3).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hrec : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
        reconstructCorePath q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat))
        (encList encNat)) encNat) encNat)
      (encList encNat) := by
    unfold reconstructCorePath
    set encQ := encPair (encPair (encPair (encPair encGraph (encList encNat))
      (encList encNat)) encNat) encNat
    have hG : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1)
        encQ encGraph := by fun_prop
    have hC : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.2)
        encQ (encList encNat) := by fun_prop
    have hL : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.2)
        encQ (encList encNat) := by fun_prop
    have hs : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
        encQ encNat := by fun_prop
    have ht : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.2)
        encQ encNat := ComputableInPolyTime.snd _ _
    have heq : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ => decide (q.1.2 = q.2))
        encQ encBool :=
      (ComputableInPolyTime.beq hs ht).of_enc_eq fun _ => by simp [beq_eq_decide]
    have hLint : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          q.1.1.2.filter fun v => decide (v ≠ q.1.2) && decide (v ≠ q.2))
        encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hL ?_
      have hf1 := ComputableInPolyTime.fst encQ encNat
      have hv := ComputableInPolyTime.snd encQ encNat
      exact ComputableInPolyTime.bool_and'
        ((ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.beq hv (hs.comp hf1))).of_enc_eq fun _ => by simp [beq_eq_decide])
        ((ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.beq hv (ht.comp hf1))).of_enc_eq fun _ => by simp [beq_eq_decide])
    have hπ : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          (List.range q.1.1.1.1.distinctVertices.length).flatMap fun d =>
            (q.1.1.2.filter fun v => decide (v ≠ q.1.2) && decide (v ≠ q.2)).filter
              fun v => decide (distNat q.1.1.1.1 q.1.2 v = d))
        encQ (encList encNat) := by
      refine ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp
          (Graph.computableInPolyTime_distinctVertices.comp hG))) ?_
      have hf1 := ComputableInPolyTime.fst encQ encUnary
      have hd := ComputableInPolyTime.snd encQ encUnary
      refine ComputableInPolyTime.filterWithInput (hLint.comp hf1) ?_
      have hf2 := ComputableInPolyTime.fst (encPair encQ encUnary) encNat
      exact (ComputableInPolyTime.unary_beq
        (computableInPolyTime_distNat_comp (hG.comp (hf1.comp hf2)) (hs.comp (hf1.comp hf2))
          (ComputableInPolyTime.snd _ _))
        (hd.comp hf2)).of_enc_eq fun _ => by simp [beq_eq_decide]
    have hpts := (ComputableInPolyTime.listAppend encNat).comp
      (((ComputableInPolyTime.cons encNat).comp (hs.prod hπ)).prod
        ((ComputableInPolyTime.cons encNat).comp
          (ht.prod (ComputableInPolyTime.const ([] : List ℕ)))))
    have hpairs := (ComputableInPolyTime.zip encNat encNat).comp
      (hpts.prod ((ComputableInPolyTime.listTail encNat).comp hpts))
    refine heq.ite' ((ComputableInPolyTime.cons encNat).comp
        (hs.prod (ComputableInPolyTime.const ([] : List ℕ))))
      ((ComputableInPolyTime.cons encNat).comp (hs.prod ?_))
    refine ComputableInPolyTime.flatMapWithInput hpairs ?_
    have hf1 := ComputableInPolyTime.fst encQ (encPair encNat encNat)
    have hpq := ComputableInPolyTime.snd encQ (encPair encNat encNat)
    exact (ComputableInPolyTime.listTail encNat).comp
      ((hseg.comp ((((hG.comp hf1).prod (hC.comp hf1)).prod
        ((ComputableInPolyTime.fst _ _).comp hpq)).prod
        ((ComputableInPolyTime.snd _ _).comp hpq))).of_enc_eq fun _ => rfl)
  unfold maxLeafCandBool
  set encP := encPair encMESPInstance encNat
  have hG : ComputableInPolyTime (fun p : MESPInstance × ℕ => p.1.graph) encP encGraph := by
    fun_prop
  have hk : ComputableInPolyTime (fun p : MESPInstance × ℕ => p.1.target) encP encNat := by
    fun_prop
  have hr : ComputableInPolyTime (fun p : MESPInstance × ℕ => p.2) encP encNat := by fun_prop
  have hvs := Graph.computableInPolyTime_distinctVertices.comp hG
  have hConn := ComputableInPolyTime.bool_not.comp (computableInPolyTime_connectedBool.comp hG)
  have hn1 := ComputableInPolyTime.unary_le.comp
    (((ComputableInPolyTime.length_list encNat).comp hvs).prod (ComputableInPolyTime.const 1))
  have hC := computableInPolyTime_suppressDegTwoCore.comp hG
  have hL := ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.filterWithInput ((ComputableInPolyTime.zipIdx encNat).comp hC)
      (test := fun p q => p.2.testBit q.2)
      (ComputableInPolyTime.binary_testBit (hr.comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
    (f := fun _ (q : ℕ × ℕ) => q.1)
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  refine hConn.ite' (ComputableInPolyTime.const false)
    (hn1.ite' (ComputableInPolyTime.const true) ?_)
  refine ComputableInPolyTime.anyWithInput hvs ?_
  have hf1 := ComputableInPolyTime.fst encP encNat
  have hs := ComputableInPolyTime.snd encP encNat
  refine ComputableInPolyTime.anyWithInput (hvs.comp hf1) ?_
  have hf2 := ComputableInPolyTime.fst (encPair encP encNat) encNat
  have ht := ComputableInPolyTime.snd (encPair encP encNat) encNat
  exact (computableInPolyTime_isMESPPathBool.comp
    (((hG.comp (hf1.comp hf2)).prod (hk.comp (hf1.comp hf2))).prod
      ((hrec.comp (((((hG.comp (hf1.comp hf2)).prod (hC.comp (hf1.comp hf2))).prod
        (hL.comp (hf1.comp hf2))).prod (hs.comp hf2)).prod ht)).of_enc_eq fun _ => rfl))).of_enc_eq
    fun _ => rfl

/-- **Theorem `thm:max-leaf` (`main.tex:1089–1092`) — Multi-Tape TM Exponential Bound**:
`MESP` is decidable in time `2 ^ (4 * maxLeafNum G) * poly(|G, k|)` (`16^ℓ · poly`) on
multi-tape Turing machines, under standard Lean axioms. -/
theorem MESP_decidableInExpTime_maxLeaf :
    DecidableInExpTime MESP encMESPInstance (fun x => maxLeafNum x.graph.induced) 4 := by
  let ν : MESPInstance → ℕ := fun x =>
    if connectedBool x.graph && !decide (x.graph.distinctVertices.length ≤ 1) then
      (suppressDegTwoCore x.graph).length
    else 0
  have hν_poly : ComputableInPolyTime ν encMESPInstance encUnary := by
    have hcond : ComputableInPolyTime
        (fun x : MESPInstance => connectedBool x.graph && !decide (x.graph.distinctVertices.length ≤
          1))
        encMESPInstance encBool :=
      ComputableInPolyTime.bool_and' (computableInPolyTime_connectedBool.comp (by fun_prop))
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_le.comp
          (((ComputableInPolyTime.length_list encNat).comp
            (by fun_prop)).prod (ComputableInPolyTime.const 1))))
    exact hcond.ite' ((ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_suppressDegTwoCore.comp (by fun_prop))) (ComputableInPolyTime.const 0)
  have hν_le : ∀ x : MESPInstance, ν x ≤ 4 * maxLeafNum x.graph.induced + 0 := fun x => by
    dsimp only [ν]
    split_ifs with h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le,
        connectedBool_eq_true_iff] at h
      exact le_of_lt (suppressDegTwoCore_spec h.1 (by omega)).2.1
    · omega
  have hB : DecidableInExpTime {p : MESPInstance × ℕ | maxLeafCandBool p.1 p.2 = true}
      (encPair encMESPInstance encNat) (fun _ => 0) 0 :=
    .of_computableInPolyTime computableInPolyTime_maxLeafCandBool (fun _ => Iff.rfl)
  have hfA : ∀ x : MESPInstance, x ∈ MESP ↔
      ∃ r < 2 ^ ν x, (x, r) ∈ {p : MESPInstance × ℕ | maxLeafCandBool p.1 p.2 = true} := by
    intro x
    change x ∈ MESP ↔ ∃ r < 2 ^ ν x, maxLeafCandBool x r = true
    dsimp only [ν]
    split_ifs with h
    · exact maxLeafCandBool_correct x
    · rw [maxLeafCandBool_correct x]
      refine ⟨fun ⟨r, _, hr⟩ => ⟨0, by decide, ?_⟩, fun ⟨r, hr0, htr⟩ => ⟨r,
        lt_of_lt_of_le hr0 Nat.one_le_two_pow, htr⟩⟩
      unfold maxLeafCandBool at hr ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h
      by_cases hc : connectedBool x.graph = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr ⊢
        have hn1 : x.graph.distinctVertices.length ≤ 1 := by by_contra hgt; exact h ⟨hc, by omega⟩
        simp [hn1]
      · simp [hc] at hr
  have hres := hB.of_exhaustiveSearch ComputableInPolyTime.id' hν_poly hfA
    (c := 0) (fun _ _ => Nat.zero_le _) (M := 1) (K := 0)
    (fun x => by simpa using hν_le x) (by norm_num)
  obtain ⟨e, he⟩ := hres
  exact ⟨e, by simpa only [Nat.cast_one, div_one, Nat.cast_zero, zero_mul, add_zero, one_mul,
    Nat.cast_mul, Nat.cast_ofNat] using he⟩

/-- **Theorem `thm:max-leaf` (`main.tex:1089–1092`) — Multi-Tape TM FPT**:
`MESP` is fixed-parameter tractable parameterized by `SimpleGraph.maxLeafNum`
(`Cslib.Complexity.FPT`), under standard Lean axioms. -/
theorem MESP_maxLeaf_mem_FPT :
    MESP ∈ FPT encMESPInstance (fun x => maxLeafNum x.graph.induced) :=
  MESP_decidableInExpTime_maxLeaf.mem_FPT

end Papers.arxiv_2008_07898
