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
public import Papers.arxiv_2008_07898.Complexity
public import Papers.arxiv_2008_07898.DistanceToCluster

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# FPT Cluster Modulator Search (Section 3.3 of arXiv:2008.07898)

This module proves that computing a minimum-size cluster modulator `U` (of size
`|U| ≤ clusterVertexDeletionNumber G`) is in `ComputableInFPTTime`, using iterative-deepening
3-way `P₃`-branching via `computableInFPTTime_firstWitness`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

private def pickP3 (b0 b1 : Bool) (a b c : ℕ) : ℕ :=
  if !b0 && !b1 then a else if b0 && !b1 then b else c

private lemma nat_add_eq_or_of_and_eq_zero (a b : ℕ) (h : a &&& b = 0) : a + b = a ||| b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have h0 : ¬(a % 2 = 1 ∧ b % 2 = 1) := by
        rintro ⟨ha1, hb1⟩
        have ht := congrArg (fun n => n.testBit 0) h
        simp [Nat.testBit_zero, ha1, hb1] at ht
      have hdiv : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have ht := congrArg (fun n => n.testBit (i + 1)) h
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at ht
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact ht
      have hrec := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)) (b / 2) hdiv
      have hsum : a + b = 2 * (a / 2 + b / 2) + (a % 2 + b % 2) := by omega
      have hor : a ||| b = 2 * (a / 2 ||| b / 2) + (a % 2 + b % 2) := by
        have hmod : (a ||| b) % 2 = a % 2 + b % 2 := by
          have ht := Nat.testBit_or a b 0
          simp only [Nat.testBit_zero] at ht
          rcases Nat.mod_two_eq_zero_or_one a with ha' | ha' <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb' | hb' <;>
            rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hab | hab <;>
            first | omega | simp [ha', hb', hab] at ht
        have hdv : (a ||| b) / 2 = a / 2 ||| b / 2 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ,
            Nat.testBit_or]
        rw [← Nat.div_add_mod (a ||| b) 2, hdv, hmod]
      rw [hsum, hor, hrec]

/-- Find the first induced `P₃` `(a, b, c)` in `G \ U` and return the vertex selected by
`(b0, b1)`. -/
def firstP3Pick (G : Cslib.Complexity.Graph) (U : List ℕ) (b0 b1 : Bool) : Option ℕ :=
  let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
  rem.foldl (fun acc a =>
    if acc.isSome then acc
    else rem.foldl (fun acc2 b =>
      if acc2.isSome then acc2
      else if !G.adjBool a b then none
      else rem.foldl (fun acc3 c =>
        if acc3.isSome then acc3
        else if decide (a ≠ c) && G.adjBool b c && !G.adjBool a c then
          some (pickP3 b0 b1 a b c)
        else none) none) none) none

/-- Iterative-deepening probe for a cluster modulator of size at most `r.size / 2`. -/
def clusterModProbe (G : Cslib.Complexity.Graph) (r : ℕ) : Option (List ℕ) :=
  let b := r.size / 2
  let U := (List.range b).foldl (fun U i =>
    match firstP3Pick G U (r.testBit (2 * i)) (r.testBit (2 * i + 1)) with
    | none => U
    | some v => v :: U) []
  if (firstP3Pick G U false false).isSome then none else some U

private lemma foldl_firstSome_eq {α β : Type} (l : List α) (g : α → Option β) :
    ∀ acc : Option β,
      l.foldl (fun a x => if a.isSome then a else g x) acc =
        match acc with
        | some v => some v
        | none => l.findSome? g := by
  induction l with
  | nil => intro acc; cases acc <;> rfl
  | cons a l ih =>
    intro acc
    cases acc with
    | some v => simpa [List.foldl] using ih (some v)
    | none =>
      simp only [List.foldl_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        List.findSome?_cons]
      rw [ih (g a)]
      cases g a <;> rfl

private lemma findSome_eq_none_iff {α β : Type} {l : List α} {g : α → Option β} :
    l.findSome? g = none ↔ ∀ x ∈ l, g x = none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.findSome?_cons, List.mem_cons, forall_eq_or_imp]
    cases h : g a with
    | none => simp [ih]
    | some v => simp

private lemma findSome_eq_some {α β : Type} {l : List α} {g : α → Option β} {v : β}
    (h : l.findSome? g = some v) : ∃ x ∈ l, g x = some v := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.findSome?_cons] at h
    cases hg : g a with
    | none =>
      rw [hg] at h
      obtain ⟨x, hx, hgx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hgx⟩
    | some w =>
      rw [hg] at h
      injection h with hw
      exact ⟨a, List.mem_cons_self, hw ▸ hg⟩

private lemma findSome_map {α β γ : Type} (l : List α) (g : α → Option β) (f : β → γ) :
    l.findSome? (fun x => (g x).map f) = (l.findSome? g).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons]
    cases g a <;> simp [ih]

private def firstP3Triple (G : Cslib.Complexity.Graph) (U : List ℕ) : Option (ℕ × ℕ × ℕ) :=
  let rem := G.distinctVertices.filter fun v => decide (v ∉ U)
  rem.findSome? fun a =>
    rem.findSome? fun b =>
      if !G.adjBool a b then none
      else rem.findSome? fun c =>
        if decide (a ≠ c) && G.adjBool b c && !G.adjBool a c then some (a, b, c) else none

private lemma firstP3Pick_eq_map (G : Cslib.Complexity.Graph) (U : List ℕ) (b0 b1 : Bool) :
    firstP3Pick G U b0 b1 =
      (firstP3Triple G U).map fun t => pickP3 b0 b1 t.1 t.2.1 t.2.2 := by
  unfold firstP3Pick firstP3Triple
  set rem := G.distinctVertices.filter fun v => decide (v ∉ U)
  rw [foldl_firstSome_eq, ← findSome_map]
  dsimp only
  congr 1; funext a
  rw [foldl_firstSome_eq, ← findSome_map]
  dsimp only
  congr 1; funext b
  by_cases hab : G.adjBool a b = true
  · simp only [hab, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [foldl_firstSome_eq, ← findSome_map]
    dsimp only
    congr 1; funext c
    split_ifs <;> rfl
  · simp [hab]

private lemma firstP3Triple_eq_none_iff (G : Cslib.Complexity.Graph) (U : List ℕ) :
    firstP3Triple G U = none ↔
      IsModulator IsClusterGraph G.induced {x : {v // v ∈ G.vertices} | x.1 ∈ U} := by
  unfold firstP3Triple
  set rem := G.distinctVertices.filter fun v => decide (v ∉ U)
  have hmem_rem : ∀ v, v ∈ rem ↔ v ∈ G.vertices ∧ v ∉ U := fun v => by
    simp [rem, Graph.mem_distinctVertices]
  rw [findSome_eq_none_iff]
  simp only [findSome_eq_none_iff]
  change (∀ a ∈ rem, ∀ b ∈ rem,
      (if !G.adjBool a b then none
        else rem.findSome? fun c =>
          if decide (a ≠ c) && G.adjBool b c && !G.adjBool a c then some (a, b, c) else none) =
      none) ↔ _
  simp only [ite_eq_left_iff, Bool.not_eq_true', findSome_eq_none_iff]
  rw [isModulator_iff, isClusterGraph_iff_adj_trans]
  constructor
  · intro h a b c hab hbc
    have ha := (hmem_rem a.1.1).mpr ⟨a.1.2, a.2⟩
    have hb := (hmem_rem b.1.1).mpr ⟨b.1.2, b.2⟩
    have hc := (hmem_rem c.1.1).mpr ⟨c.1.2, c.2⟩
    have hab' := (Graph.adjBool_eq_true_iff G a.1.1 b.1.1).mpr hab
    have hbc' := (Graph.adjBool_eq_true_iff G b.1.1 c.1.1).mpr hbc
    have hnone := h a.1.1 ha b.1.1 hb (by simp [hab']) c.1.1 hc
    by_cases heq : a.1.1 = c.1.1
    · left; exact Subtype.ext (Subtype.ext heq)
    · right
      have hac : G.adjBool a.1.1 c.1.1 = true := by
        by_contra hnf
        have hf : G.adjBool a.1.1 c.1.1 = false := Bool.eq_false_iff.mpr hnf
        simp [heq, hbc', hf] at hnone
      exact (Graph.adjBool_eq_true_iff G a.1.1 c.1.1).mp hac
  · intro hcl a ha b hb hnotab c hc
    have hab : G.adjBool a b = true := by cases h : G.adjBool a b <;> simp_all
    obtain ⟨haV, haU⟩ := (hmem_rem a).mp ha
    obtain ⟨hbV, hbU⟩ := (hmem_rem b).mp hb
    obtain ⟨hcV, hcU⟩ := (hmem_rem c).mp hc
    by_cases hbc : G.adjBool b c = true
    · by_cases heq : a = c
      · simp [heq]
      · rcases hcl (a := ⟨⟨a, haV⟩, haU⟩) (b := ⟨⟨b, hbV⟩, hbU⟩) (c := ⟨⟨c, hcV⟩, hcU⟩)
            ((Graph.adjBool_eq_true_iff G a b).mp hab)
            ((Graph.adjBool_eq_true_iff G b c).mp hbc) with hEq | hac'
        · exact absurd (congrArg (fun x => x.1.1) hEq) heq
        · have hac := (Graph.adjBool_eq_true_iff G a c).mpr hac'
          simp [heq, hbc, hac]
    · simp [hbc]

private lemma firstP3Triple_spec {G : Cslib.Complexity.Graph} {U : List ℕ} {a b c : ℕ}
    (h : firstP3Triple G U = some (a, b, c)) :
    a ∈ G.vertices ∧ b ∈ G.vertices ∧ c ∈ G.vertices ∧ a ∉ U ∧ b ∉ U ∧ c ∉ U ∧
      a ≠ c ∧ G.adjBool a b = true ∧ G.adjBool b c = true ∧ G.adjBool a c = false := by
  unfold firstP3Triple at h
  obtain ⟨a', ha', h1⟩ := findSome_eq_some h
  obtain ⟨b', hb', h2⟩ := findSome_eq_some h1
  split_ifs at h2 with hab
  obtain ⟨c', hc', h3⟩ := findSome_eq_some h2
  split_ifs at h3 with hcond
  injection h3 with ht; injection ht with ha hbc; injection hbc with hb hc
  subst ha; subst hb; subst hc
  obtain ⟨haV, haU⟩ := List.mem_filter.mp ha'
  obtain ⟨hbV, hbU⟩ := List.mem_filter.mp hb'
  obtain ⟨hcV, hcU⟩ := List.mem_filter.mp hc'
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond hab
  exact ⟨Graph.mem_distinctVertices.mp haV, Graph.mem_distinctVertices.mp hbV,
    Graph.mem_distinctVertices.mp hcV, by simpa using haU, by simpa using hbU, by simpa using hcU,
    hcond.1.1, by cases hv : G.adjBool a' b' <;> simp_all, hcond.1.2, hcond.2⟩

private lemma clusterModProbe_some_spec {G : Cslib.Complexity.Graph} {r : ℕ} {U : List ℕ}
    (h : clusterModProbe G r = some U) :
    U.Nodup ∧ (∀ v ∈ U, v ∈ G.vertices) ∧
      IsModulator IsClusterGraph G.induced {x : {v // v ∈ G.vertices} | x.1 ∈ U} ∧
      U.length ≤ r.size / 2 := by
  unfold clusterModProbe at h
  set b := r.size / 2
  set step : List ℕ → ℕ → List ℕ := fun U i =>
    match firstP3Pick G U (r.testBit (2 * i)) (r.testBit (2 * i + 1)) with
    | none => U | some v => v :: U
  have hinv : ∀ (l : List ℕ) (U₀ : List ℕ),
      U₀.Nodup → (∀ v ∈ U₀, v ∈ G.vertices) →
      (l.foldl step U₀).Nodup ∧ (∀ v ∈ l.foldl step U₀, v ∈ G.vertices) ∧
      (l.foldl step U₀).length ≤ U₀.length + l.length := by
    intro l; induction l with
    | nil => intro U₀ hnd hV; exact ⟨hnd, hV, by simp⟩
    | cons i l ih =>
      intro U₀ hnd hV
      simp only [List.foldl_cons, List.length_cons]
      have hst : (step U₀ i).Nodup ∧ (∀ v ∈ step U₀ i, v ∈ G.vertices) ∧
          (step U₀ i).length ≤ U₀.length + 1 := by
        dsimp only [step]; rw [firstP3Pick_eq_map]
        cases ht : firstP3Triple G U₀ with
        | none => exact ⟨hnd, hV, by simp⟩
        | some t =>
          rcases t with ⟨a, b', c⟩
          obtain ⟨haV, hbV, hcV, haU, hbU, hcU, _, _, _, _⟩ := firstP3Triple_spec ht
          simp only [Option.map_some]
          refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_, by simp⟩
          · dsimp only [pickP3]; split_ifs <;> assumption
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · dsimp only [pickP3]; split_ifs <;> assumption
            · exact hV v hv'
      obtain ⟨h1, h2, h3⟩ := ih (step U₀ i) hst.1 hst.2.1
      exact ⟨h1, h2, by omega⟩
  obtain ⟨hnd, hV, hlen⟩ := hinv (List.range b) [] List.nodup_nil (by simp)
  dsimp only at h
  split_ifs at h with hsome
  injection h with hU
  have hnone : firstP3Pick G (List.foldl step [] (List.range b)) false false = none :=
    Option.not_isSome_iff_eq_none.mp (by simpa using hsome)
  rw [firstP3Pick_eq_map, Option.map_eq_none_iff, firstP3Triple_eq_none_iff] at hnone
  subst hU
  exact ⟨hnd, hV, hnone, by simpa using hlen⟩

private lemma clusterModProbe_exists_witness (G : Cslib.Complexity.Graph) :
    ∃ r ≤ 2 ^ (2 * clusterVertexDeletionNumber G.induced + 1) - 1,
      (clusterModProbe G r).isSome := by
  classical
  set p := clusterVertexDeletionNumber G.induced
  obtain ⟨C, hCmod, hCcard⟩ := exists_finset_isModulator_isClusterGraph G.induced
  have hCp : C.card ≤ p := le_of_eq hCcard
  suffices ∀ (k : ℕ) (U : List ℕ),
      U.Nodup → (∀ v ∈ U, ∃ hv : v ∈ G.vertices, (⟨v, hv⟩ : {x // x ∈ G.vertices}) ∈ C) →
      C.card - U.length ≤ k →
      ∃ code < 2 ^ (2 * k),
        let step := fun U i =>
          match firstP3Pick G U (code.testBit (2 * i)) (code.testBit (2 * i + 1)) with
          | none => U | some v => v :: U
        IsModulator IsClusterGraph G.induced
          {x : {v // v ∈ G.vertices} | x.1 ∈ (List.range k).foldl step U} by
    obtain ⟨code, hcode_lt, hmod⟩ := this p [] List.nodup_nil (by simp) (by simpa using hCp)
    let r := 2 ^ (2 * p) + code
    have hr_le : r ≤ 2 ^ (2 * p + 1) - 1 := by rw [pow_succ]; omega
    have hr_size : r.size = 2 * p + 1 := by
      refine le_antisymm (Nat.size_le.mpr (by rw [pow_succ]; omega)) ?_
      by_contra hlt; push Not at hlt
      have : r < 2 ^ (2 * p) := Nat.size_le.mp (by omega)
      omega
    have hr_div : r.size / 2 = p := by rw [hr_size]; omega
    have hbit_eq : ∀ i < p, r.testBit (2 * i) = code.testBit (2 * i) ∧
        r.testBit (2 * i + 1) = code.testBit (2 * i + 1) := fun i hi => by
      have hpow : ∀ j < 2 * p, (2 ^ (2 * p) + code).testBit j = code.testBit j := fun j hj => by
        have hdisj : (2 ^ (2 * p) &&& code) = 0 := by
          apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
          by_cases ht : 2 * p = t
          · subst ht; simp [Nat.testBit_lt_two_pow hcode_lt]
          · simp [ht]
        rw [nat_add_eq_or_of_and_eq_zero _ _ hdisj, Nat.testBit_or, Nat.testBit_two_pow]
        have hne : 2 * p ≠ j := by omega
        simp [hne]
      exact ⟨hpow _ (by omega), hpow _ (by omega)⟩
    have hfold_eq : ∀ m ≤ p, ∀ U₀ : List ℕ,
        (List.range m).foldl (fun U i =>
          match firstP3Pick G U (r.testBit (2 * i)) (r.testBit (2 * i + 1)) with
          | none => U | some v => v :: U) U₀ =
        (List.range m).foldl (fun U i =>
          match firstP3Pick G U (code.testBit (2 * i)) (code.testBit (2 * i + 1)) with
          | none => U | some v => v :: U) U₀ := by
      intro m hm; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro U₀
        rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
        simp only [List.foldl_cons, List.foldl_nil, (hbit_eq m (by omega)).1,
          (hbit_eq m (by omega)).2]
    refine ⟨r, hr_le, ?_⟩
    unfold clusterModProbe
    dsimp only
    rw [hr_div, hfold_eq p le_rfl []]
    have hnone : firstP3Pick G
        ((List.range p).foldl (fun U i =>
          match firstP3Pick G U (code.testBit (2 * i)) (code.testBit (2 * i + 1)) with
          | none => U | some v => v :: U) []) false false = none := by
      rw [firstP3Pick_eq_map, Option.map_eq_none_iff, firstP3Triple_eq_none_iff]
      exact hmod
    simp [hnone]
  intro k; induction k with
  | zero =>
    intro U hnd hUC hcard
    refine ⟨0, by decide, ?_⟩
    simp only [List.range_zero, List.foldl_nil]
    have hUle : U.length ≤ (Finset.univ.filter fun x : {v // v ∈ G.vertices} => x.1 ∈ U).card := by
      have hnd' : (U.attach.map fun x => (⟨x.1, (hUC x.1 x.2).1⟩ : {v // v ∈ G.vertices})).Nodup :=
        List.Nodup.map (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (List.nodup_attach.mpr hnd)
      have hlen_eq : U.length =
          (U.attach.map fun x => (⟨x.1,
            (hUC x.1 x.2).1⟩ : {v // v ∈ G.vertices})).toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd']; simp
      rw [hlen_eq]
      refine Finset.card_le_card fun x hx => ?_
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨⟨v, hv⟩, _, rfl⟩ := hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hsub' : (Finset.univ.filter fun x : {v // v ∈ G.vertices} => x.1 ∈ U) ⊆ C := fun x hx =>
      (hUC x.1 (Finset.mem_filter.mp hx).2).2
    have heq := Finset.eq_of_subset_of_card_le hsub' (by omega)
    have hset : (C : Set {v // v ∈ G.vertices}) ⊆ {x | x.1 ∈ U} := fun x hx =>
      (Finset.mem_filter.mp (heq.symm ▸ hx)).2
    rw [isModulator_iff, isClusterGraph_iff_adj_trans] at hCmod ⊢
    intro a b c hab hbc
    rcases hCmod (a := ⟨a.1, fun h => a.2 (hset h)⟩) (b := ⟨b.1, fun h => b.2 (hset h)⟩)
        (c := ⟨c.1, fun h => c.2 (hset h)⟩) hab hbc with h | h
    · left; exact Subtype.ext (by simpa using congrArg Subtype.val h)
    · right; exact h
  | succ k ih =>
    intro U hnd hUC hcard
    cases ht : firstP3Triple G U with
    | none =>
      have hmod := (firstP3Triple_eq_none_iff G U).mp ht
      have hstay : ∀ m, (List.range m).foldl (fun U' _ =>
          match firstP3Pick G U' false false with
          | none => U' | some v => v :: U') U = U := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          rw [List.range_succ, List.foldl_append, ihm]
          simp only [List.foldl_cons, List.foldl_nil, firstP3Pick_eq_map, ht, Option.map_none]
      exact ⟨0, by positivity, by simpa [hstay] using hmod⟩
    | some t =>
      rcases t with ⟨a, b, c⟩
      obtain ⟨haV, hbV, hcV, haU, hbU, hcU, hac_ne, hab, hbc, hac⟩ := firstP3Triple_spec ht
      have hmemC : (⟨a, haV⟩ : {v // v ∈ G.vertices}) ∈ C ∨
          (⟨b, hbV⟩ : {v // v ∈ G.vertices}) ∈ C ∨ (⟨c, hcV⟩ : {v // v ∈ G.vertices}) ∈ C := by
        by_contra hnone; push Not at hnone
        rw [isModulator_iff, isClusterGraph_iff_adj_trans] at hCmod
        rcases hCmod (a := ⟨⟨a, haV⟩, hnone.1⟩) (b := ⟨⟨b, hbV⟩, hnone.2.1⟩)
            (c := ⟨⟨c, hcV⟩, hnone.2.2⟩) ((Graph.adjBool_eq_true_iff G a b).mp hab)
            ((Graph.adjBool_eq_true_iff G b c).mp hbc) with heq | hadj
        · exact hac_ne (congrArg (fun x => x.1.1) heq)
        · have := (Graph.adjBool_eq_true_iff G a c).mpr hadj; simp [hac] at this
      obtain ⟨b0, b1, hvV, hvU, hvC⟩ : ∃ b0 b1,
          let v := pickP3 b0 b1 a b c
          ∃ hv : v ∈ G.vertices, v ∉ U ∧ (⟨v, hv⟩ : {x // x ∈ G.vertices}) ∈ C := by
        rcases hmemC with hA | hB | hC
        · exact ⟨false, false, haV, haU, hA⟩
        · exact ⟨true, false, hbV, hbU, hB⟩
        · exact ⟨false, true, hcV, hcU, hC⟩
      set v := pickP3 b0 b1 a b c
      have hcard' : C.card - (v :: U).length ≤ k := by
        have hnd' : (U.attach.map fun x => (⟨x.1,
          (hUC x.1 x.2).1⟩ : {v // v ∈ G.vertices})).Nodup :=
          List.Nodup.map (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
            (List.nodup_attach.mpr hnd)
        have hlen_lt : U.length < C.card := by
          have hlen_eq : U.length =
              (U.attach.map fun x => (⟨x.1,
                (hUC x.1 x.2).1⟩ : {v // v ∈ G.vertices})).toFinset.card := by
            rw [List.toFinset_card_of_nodup hnd']; simp
          rw [hlen_eq]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_,
            fun heq => ?_⟩)
          · rw [List.mem_toFinset, List.mem_map] at hx
            obtain ⟨⟨w, hw⟩, _, rfl⟩ := hx; exact (hUC w hw).2
          · have hmv : (⟨v, hvV⟩ : {x // x ∈ G.vertices}) ∈ _ := heq ▸ hvC
            rw [List.mem_toFinset, List.mem_map] at hmv
            obtain ⟨⟨w, hw⟩, _, hwv⟩ := hmv
            have hwv' : w = v := by simpa using congrArg Subtype.val hwv
            exact hvU (hwv' ▸ hw)
        simp only [List.length_cons]; omega
      obtain ⟨code', hcode'_lt, hmod'⟩ := ih (v :: U) (List.nodup_cons.mpr ⟨hvU, hnd⟩)
        (fun w hw => (List.mem_cons.mp hw).elim (fun he => he ▸ ⟨hvV, hvC⟩) (hUC w)) hcard'
      let code := (if b0 then 1 else 0) + (if b1 then 2 else 0) + 4 * code'
      have hcode_lt : code < 2 ^ (2 * (k + 1)) := by
        have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
        rw [hpow]; dsimp only [code]; split_ifs <;> omega
      have hbit0 : code.testBit 0 = b0 := by
        dsimp only [code]; cases b0 <;> cases b1 <;> simp <;> omega
      have hbit1 : code.testBit 1 = b1 := by
        rw [Nat.testBit_succ, Nat.testBit_zero]
        dsimp only [code]; cases b0 <;> cases b1 <;> simp <;> omega
      have hbit_shift : ∀ i, code.testBit (2 * (i + 1)) = code'.testBit (2 * i) ∧
          code.testBit (2 * (i + 1) + 1) = code'.testBit (2 * i + 1) := fun i => by
        have hdiv : code / 4 = code' := by dsimp only [code]; split_ifs <;> omega
        have h1 : ∀ j, code.testBit (j + 2) = code'.testBit j := fun j => by
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.div_div_eq_div_mul, hdiv]
        exact ⟨by simpa [show 2 * (i + 1) = 2 * i + 2 by omega] using h1 (2 * i),
          by simpa [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega] using h1 (2 * i + 1)⟩
      refine ⟨code, hcode_lt, ?_⟩
      dsimp only
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      simp only [Nat.mul_zero, Nat.zero_add, hbit0, hbit1]
      rw [firstP3Pick_eq_map, ht, Option.map_some]
      have hstep_eq : (fun x (y : ℕ) =>
          match firstP3Pick G x (code.testBit (2 * y.succ)) (code.testBit (2 * y.succ + 1)) with
          | none => x | some w => w :: x) =
          (fun U' i =>
            match firstP3Pick G U' (code'.testBit (2 * i)) (code'.testBit (2 * i + 1)) with
            | none => U' | some w => w :: U') := by
        funext U' i
        rw [(hbit_shift i).1, (hbit_shift i).2]
      rw [hstep_eq]
      exact hmod'

private lemma computableInPolyTime_firstP3Pick :
    ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool =>
        firstP3Pick q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encBool) encBool)
      (encOption encNat) := by
  unfold firstP3Pick
  set encQ := encPair (encPair (encPair encGraph (encList encNat)) encBool) encBool
  have hrem : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool =>
        q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2))
      encQ (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop))
  have hB : PolyBounded
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool => (encQ q).length)
      (fun q => (encList encNat q.1.1.1.distinctVertices).length + 1) :=
    ((Graph.computableInPolyTime_distinctVertices.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _))).polyBounded_length).add (.const 1)
  have hinner3 : ComputableInPolyTime
      (fun r : ((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ =>
        let q := r.1.1; let a := r.1.2; let b := r.2
        let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
        if !q.1.1.1.adjBool a b then none
        else rem.foldl (fun acc3 c =>
          if acc3.isSome then acc3
          else if decide (a ≠ c) && q.1.1.1.adjBool b c && !q.1.1.1.adjBool a c then
            some (pickP3 q.1.2 q.2 a b c)
          else none) none)
      (encPair (encPair encQ encNat) encNat) (encOption encNat) := by
    set encR := encPair (encPair encQ encNat) encNat
    have hcond : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ =>
          !r.1.1.1.1.1.adjBool r.1.2 r.2) encR encBool :=
      ComputableInPolyTime.bool_not.comp
        (Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop))
    have hstep3 : ComputableInPolyTime
        (fun u : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ) × Option ℕ) ×
            ℕ =>
          let r := u.1.1; let acc3 := u.1.2; let c := u.2
          if acc3.isSome then acc3
          else if decide (r.1.2 ≠ c) && r.1.1.1.1.1.adjBool r.2 c &&
              !r.1.1.1.1.1.adjBool r.1.2 c then
            some (pickP3 r.1.1.1.2 r.1.1.2 r.1.2 r.2 c)
          else none)
        (encPair (encPair encR (encOption encNat)) encNat) (encOption encNat) := by
      have hpick : ComputableInPolyTime
          (fun u : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ) × Option ℕ) ×
              ℕ =>
            some (pickP3 u.1.1.1.1.1.2 u.1.1.1.1.2 u.1.1.1.2 u.1.1.2 u.2))
          (encPair (encPair encR (encOption encNat)) encNat) (encOption encNat) := by
        unfold pickP3
        refine (ComputableInPolyTime.optionSome encNat).comp ?_
        have h1 : ComputableInPolyTime
            (fun u : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ) ×
              Option ℕ) × ℕ =>
              !u.1.1.1.1.1.2 && !u.1.1.1.1.2)
            (encPair (encPair encR (encOption encNat)) encNat) encBool := by fun_prop
        have h2 : ComputableInPolyTime
            (fun u : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ) ×
              Option ℕ) × ℕ =>
              u.1.1.1.1.1.2 && !u.1.1.1.1.2)
            (encPair (encPair encR (encOption encNat)) encNat) encBool := by fun_prop
        exact h1.ite' (by fun_prop) (h2.ite' (by fun_prop) (by fun_prop))
      have hguard : ComputableInPolyTime
          (fun u : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ) × Option ℕ) ×
              ℕ =>
            decide (u.1.1.1.2 ≠ u.2) && u.1.1.1.1.1.1.1.adjBool u.1.1.2 u.2 &&
              !u.1.1.1.1.1.1.1.adjBool u.1.1.1.2 u.2)
          (encPair (encPair encR (encOption encNat)) encNat) encBool := by
        have hne : ComputableInPolyTime
            (fun u : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ) ×
              Option ℕ) × ℕ =>
              decide (u.1.1.1.2 ≠ u.2))
            (encPair (encPair encR (encOption encNat)) encNat) encBool := by
          have hu1 : ComputableInPolyTime
              (fun u : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ) ×
                Option ℕ) × ℕ => u.1.1.1.2)
              (encPair (encPair encR (encOption encNat)) encNat) encNat :=
            (ComputableInPolyTime.snd _ _).comp
              ((ComputableInPolyTime.fst _ _).comp
                ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
          have hu2 : ComputableInPolyTime
              (fun u : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ) ×
                Option ℕ) × ℕ => u.2)
              (encPair (encPair encR (encOption encNat)) encNat) encNat :=
            ComputableInPolyTime.snd _ _
          exact (ComputableInPolyTime.bool_not.comp
            (ComputableInPolyTime.beq hu1 hu2)).of_enc_eq fun x => by
              by_cases h : x.1.1.1.2 = x.2 <;> simp [h]
        have hG : ComputableInPolyTime
            (fun u : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ) ×
              Option ℕ) × ℕ => u.1.1.1.1.1.1.1)
            (encPair (encPair encR (encOption encNat)) encNat) encGraph :=
          (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
              ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
                (ComputableInPolyTime.fst _ _))))))
        have hu1 : ComputableInPolyTime
            (fun u : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ) ×
              Option ℕ) × ℕ => u.1.1.1.2)
            (encPair (encPair encR (encOption encNat)) encNat) encNat :=
          (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        have hub : ComputableInPolyTime
            (fun u : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ) ×
              Option ℕ) × ℕ => u.1.1.2)
            (encPair (encPair encR (encOption encNat)) encNat) encNat :=
          (ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
        have hu2 : ComputableInPolyTime
            (fun u : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ) ×
              Option ℕ) × ℕ => u.2)
            (encPair (encPair encR (encOption encNat)) encNat) encNat :=
          ComputableInPolyTime.snd _ _
        have ha1 := Graph.computableInPolyTime_adjBool_comp hG hub hu2
        have ha2 := ComputableInPolyTime.bool_not.comp
          (Graph.computableInPolyTime_adjBool_comp hG hu1 hu2)
        exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne ha1) ha2
      exact (ComputableInPolyTime.optionIsSome
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).ite'
        (by fun_prop) (hguard.ite' hpick (ComputableInPolyTime.const none))
    have hBR : PolyBounded (fun r : ((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ =>
        (encR r).length)
        (fun r => (encList encNat r.1.1.1.1.1.distinctVertices).length +
          (encNat r.1.2).length + (encNat r.2).length + 1) :=
      (((((Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)).polyBounded_length).add
        ((by fun_prop : ComputableInPolyTime (fun r => r.1.2) encR encNat).polyBounded_length)).add
        ((by fun_prop : ComputableInPolyTime (fun r => r.2) encR encNat).polyBounded_length)).add
        (.const 1))
    have hfold3 : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × ℕ =>
          let q := r.1.1; let a := r.1.2; let b := r.2
          let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
          rem.foldl (fun acc3 c =>
            if acc3.isSome then acc3
            else if decide (a ≠ c) && q.1.1.1.adjBool b c && !q.1.1.1.adjBool a c then
              some (pickP3 q.1.2 q.2 a b c)
            else none) none)
        encR (encOption encNat) := by
      refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
        (encB := encOption encNat) (encP := encR) (par := id)
        (list := fun r => r.1.1.1.1.1.distinctVertices.filter fun v => decide (v ∉ r.1.1.1.1.2))
        (init := fun _ => none)
        (step := fun r acc3 c =>
          let q := r.1.1; let a := r.1.2; let b := r.2
          if acc3.isSome then acc3
          else if decide (a ≠ c) && q.1.1.1.adjBool b c && !q.1.1.1.adjBool a c then
            some (pickP3 q.1.2 q.2 a b c)
          else none)
        ComputableInPolyTime.id' (hrem.comp (by fun_prop)) (ComputableInPolyTime.const none) hstep3
        hBR ?_
      intro r i _
      dsimp only [id_eq]
      cases h : (((r.1.1.1.1.1.distinctVertices.filter fun v =>
          decide (v ∉ r.1.1.1.1.2)).take i).foldl _ none) with
      | none => simp
      | some v =>
        rw [foldl_firstSome_eq] at h
        obtain ⟨c, hc, hgc⟩ := findSome_eq_some h
        split_ifs at hgc; injection hgc with hv
        have hcV := (List.mem_filter.mp (List.mem_of_mem_take hc)).1
        simp only [encOption_some, List.length_cons]
        rw [← hv]; dsimp only [pickP3]
        split_ifs
        · omega
        · omega
        · have := length_le_encList_of_mem encNat hcV; omega
    exact hcond.ite' (ComputableInPolyTime.const none) hfold3
  have hinner2 : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ =>
        let q := p.1; let a := p.2
        let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
        rem.foldl (fun acc2 b =>
          if acc2.isSome then acc2
          else if !q.1.1.1.adjBool a b then none
          else rem.foldl (fun acc3 c =>
            if acc3.isSome then acc3
            else if decide (a ≠ c) && q.1.1.1.adjBool b c && !q.1.1.1.adjBool a c then
              some (pickP3 q.1.2 q.2 a b c)
            else none) none) none)
      (encPair encQ encNat) (encOption encNat) := by
    set encP := encPair encQ encNat
    have hstep2 : ComputableInPolyTime
        (fun u : (((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ) × Option ℕ) × ℕ =>
          let p := u.1.1; let acc2 := u.1.2; let b := u.2
          let q := p.1; let a := p.2
          let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
          if acc2.isSome then acc2
          else if !q.1.1.1.adjBool a b then none
          else rem.foldl (fun acc3 c =>
            if acc3.isSome then acc3
            else if decide (a ≠ c) && q.1.1.1.adjBool b c && !q.1.1.1.adjBool a c then
              some (pickP3 q.1.2 q.2 a b c)
            else none) none)
        (encPair (encPair encP (encOption encNat)) encNat) (encOption encNat) :=
      ((ComputableInPolyTime.optionIsSome
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).ite'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (hinner3.comp
          (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl
    have hBP : PolyBounded (fun p : (((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × ℕ =>
        (encP p).length)
        (fun p => (encList encNat p.1.1.1.1.distinctVertices).length + (encNat p.2).length + 1) :=
      ((((Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)).polyBounded_length).add
        ((by fun_prop : ComputableInPolyTime Prod.snd encP encNat).polyBounded_length)).add
          (.const 1))
    refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
      (encB := encOption encNat) (encP := encP) (par := id)
      (list := fun p => p.1.1.1.1.distinctVertices.filter fun v => decide (v ∉ p.1.1.1.2))
      (init := fun _ => none)
      (step := fun p acc2 b =>
        let q := p.1; let a := p.2
        let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
        if acc2.isSome then acc2
        else if !q.1.1.1.adjBool a b then none
        else rem.foldl (fun acc3 c =>
          if acc3.isSome then acc3
          else if decide (a ≠ c) && q.1.1.1.adjBool b c && !q.1.1.1.adjBool a c then
            some (pickP3 q.1.2 q.2 a b c)
          else none) none)
      ComputableInPolyTime.id' (hrem.comp (by fun_prop))
        (ComputableInPolyTime.const none) hstep2 hBP ?_
    intro p i _
    dsimp only [id_eq]
    cases h : (((p.1.1.1.1.distinctVertices.filter fun v =>
        decide (v ∉ p.1.1.1.2)).take i).foldl _ none) with
    | none => simp
    | some v =>
      rw [foldl_firstSome_eq] at h
      obtain ⟨b, hb, hgb⟩ := findSome_eq_some h
      split_ifs at hgb
      rw [foldl_firstSome_eq] at hgb
      obtain ⟨c, hc, hgc⟩ := findSome_eq_some hgb
      split_ifs at hgc; injection hgc with hv
      have hbV := (List.mem_filter.mp (List.mem_of_mem_take hb)).1
      have hcV := (List.mem_filter.mp hc).1
      simp only [encOption_some, List.length_cons]
      rw [← hv]; dsimp only [pickP3]
      split_ifs
      · omega
      · have := length_le_encList_of_mem encNat hbV; omega
      · have := length_le_encList_of_mem encNat hcV; omega
  have hstep1 : ComputableInPolyTime
      (fun u : ((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × Option ℕ) × ℕ =>
        let q := u.1.1; let acc := u.1.2; let a := u.2
        let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
        if acc.isSome then acc
        else rem.foldl (fun acc2 b =>
          if acc2.isSome then acc2
          else if !q.1.1.1.adjBool a b then none
          else rem.foldl (fun acc3 c =>
            if acc3.isSome then acc3
            else if decide (a ≠ c) && q.1.1.1.adjBool b c && !q.1.1.1.adjBool a c then
              some (pickP3 q.1.2 q.2 a b c)
            else none) none) none)
      (encPair (encPair encQ (encOption encNat)) encNat) (encOption encNat) :=
    ((ComputableInPolyTime.optionIsSome
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).ite'
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (hinner2.comp
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
    (encB := encOption encNat) (encP := encQ) (par := id)
    (list := fun q => q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2))
    (init := fun _ => none)
    (step := fun q acc a =>
      let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
      if acc.isSome then acc
      else rem.foldl (fun acc2 b =>
        if acc2.isSome then acc2
        else if !q.1.1.1.adjBool a b then none
        else rem.foldl (fun acc3 c =>
          if acc3.isSome then acc3
          else if decide (a ≠ c) && q.1.1.1.adjBool b c && !q.1.1.1.adjBool a c then
            some (pickP3 q.1.2 q.2 a b c)
          else none) none) none)
    ComputableInPolyTime.id' hrem (ComputableInPolyTime.const none) hstep1 hB ?_
  intro q i _
  dsimp only [id_eq]
  cases h : (((q.1.1.1.distinctVertices.filter fun v =>
      decide (v ∉ q.1.1.2)).take i).foldl _ none) with
  | none => simp
  | some v =>
    rw [foldl_firstSome_eq] at h
    obtain ⟨a, ha, hga⟩ := findSome_eq_some h
    rw [foldl_firstSome_eq] at hga
    obtain ⟨b, hb, hgb⟩ := findSome_eq_some hga
    split_ifs at hgb
    rw [foldl_firstSome_eq] at hgb
    obtain ⟨c, hc, hgc⟩ := findSome_eq_some hgb
    split_ifs at hgc; injection hgc with hv
    have haV := (List.mem_filter.mp (List.mem_of_mem_take ha)).1
    have hbV := (List.mem_filter.mp hb).1
    have hcV := (List.mem_filter.mp hc).1
    simp only [encOption_some, List.length_cons]
    rw [← hv]; dsimp only [pickP3]
    split_ifs
    · have := length_le_encList_of_mem encNat haV; omega
    · have := length_le_encList_of_mem encNat hbV; omega
    · have := length_le_encList_of_mem encNat hcV; omega

private lemma computableInPolyTime_clusterModProbe :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => clusterModProbe p.1 p.2)
      (encPair encGraph encNat) (encOption (encList encNat)) := by
  unfold clusterModProbe
  have hb : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2.size / 2)
      (encPair encGraph encNat) encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp
      (ComputableInPolyTime.binary_size.comp (by fun_prop))
  have hstep : ComputableInPolyTime
      (fun u : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ =>
        match firstP3Pick u.1.1.1 u.1.2 (u.1.1.2.testBit (2 * u.2))
            (u.1.1.2.testBit (2 * u.2 + 1)) with
        | none => u.1.2 | some v => v :: u.1.2)
      (encPair (encPair (encPair encGraph encNat) (encList encNat)) encUnary) (encList encNat) := by
    have hb0 : ComputableInPolyTime
        (fun u : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => u.1.1.2.testBit (2 * u.2))
        (encPair (encPair (encPair encGraph encNat) (encList encNat)) encUnary) encBool :=
      ComputableInPolyTime.binary_testBit (by fun_prop) (by fun_prop)
    have hb1 : ComputableInPolyTime
        (fun u : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => u.1.1.2.testBit (2 * u.2 + 1))
        (encPair (encPair (encPair encGraph encNat) (encList encNat)) encUnary) encBool :=
      ComputableInPolyTime.binary_testBit (by fun_prop) (by fun_prop)
    have hpick := computableInPolyTime_firstP3Pick.comp
      ((((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod hb0).prod hb1)
    have his := ComputableInPolyTime.optionIsSome hpick
    have hcons := (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.optionGetDWithInput hpick (ComputableInPolyTime.const 0)).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    refine (his.ite' hcons
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun u => ?_
    dsimp only [Function.comp_apply]
    have hopt : ∀ (x : Option ℕ) (xs : List ℕ),
        (match x with | none => xs | some v => v :: xs) =
        if x.isSome then x.getD 0 :: xs else xs := fun x xs => by cases x <;> rfl
    exact congrArg (encList encNat) (hopt _ _)
  have hB : PolyBounded (fun p : Cslib.Complexity.Graph × ℕ => (encPair encGraph encNat p).length)
      (fun p => (p.1.distinctVertices.length + 1) *
        (2 * (encList encNat p.1.distinctVertices).length + 2)) := by
    have h1 : PolyBounded (fun p : Cslib.Complexity.Graph × ℕ => (encPair encGraph encNat p).length)
        (fun p => p.1.distinctVertices.length + 1) :=
      (((ComputableInPolyTime.length_list encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp
          (ComputableInPolyTime.fst _ _))).polyBounded).add (.const 1)
    have h2 : PolyBounded (fun p : Cslib.Complexity.Graph × ℕ => (encPair encGraph encNat p).length)
        (fun p => 2 * (encList encNat p.1.distinctVertices).length + 2) :=
      ((PolyBounded.const 2).mul
        ((Graph.computableInPolyTime_distinctVertices.comp
          (ComputableInPolyTime.fst _ _)).polyBounded_length)).add (.const 2)
    exact h1.mul h2
  have hU : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range (p.2.size / 2)).foldl (fun U i =>
          match firstP3Pick p.1 U (p.2.testBit (2 * i)) (p.2.testBit (2 * i + 1)) with
          | none => U | some v => v :: U) [])
      (encPair encGraph encNat) (encList encNat) := by
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encB := encList encNat) (encP := encPair encGraph encNat) (par := id)
      (list := fun p => List.range (p.2.size / 2)) (init := fun _ => [])
      (step := fun p U i =>
        match firstP3Pick p.1 U (p.2.testBit (2 * i)) (p.2.testBit (2 * i + 1)) with
        | none => U | some v => v :: U)
      ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hb)
      (ComputableInPolyTime.const []) hstep hB ?_
    intro p i _
    dsimp only [id_eq]
    set U := ((List.range (p.2.size / 2)).take i).foldl (fun U j =>
      match firstP3Pick p.1 U (p.2.testBit (2 * j)) (p.2.testBit (2 * j + 1)) with
      | none => U | some v => v :: U) []
    have hinv : U.Nodup ∧ ∀ v ∈ U, v ∈ p.1.distinctVertices := by
      suffices ∀ (l : List ℕ) (U₀ : List ℕ), U₀.Nodup → (∀ v ∈ U₀, v ∈ p.1.distinctVertices) →
          (l.foldl (fun U j =>
            match firstP3Pick p.1 U (p.2.testBit (2 * j)) (p.2.testBit (2 * j + 1)) with
            | none => U | some v => v :: U) U₀).Nodup ∧
          ∀ v ∈ l.foldl (fun U j =>
            match firstP3Pick p.1 U (p.2.testBit (2 * j)) (p.2.testBit (2 * j + 1)) with
            | none => U | some v => v :: U) U₀, v ∈ p.1.distinctVertices from
        this _ [] List.nodup_nil (by simp)
      intro l; induction l with
      | nil => intro U₀ h1 h2; exact ⟨h1, h2⟩
      | cons j l ih =>
        intro U₀ h1 h2; simp only [List.foldl_cons]; rw [firstP3Pick_eq_map]
        cases ht : firstP3Triple p.1 U₀ with
        | none => exact ih U₀ h1 h2
        | some t =>
          rcases t with ⟨a, b', c⟩
          obtain ⟨haV, hbV, hcV, haU, hbU, hcU, _, _, _, _⟩ := firstP3Triple_spec ht
          refine ih _ (List.nodup_cons.mpr ⟨by dsimp [pickP3]; split_ifs <;> assumption, h1⟩)
            (fun v hv => ?_)
          rcases List.mem_cons.mp hv with rfl | hv'
          · dsimp [pickP3]; split_ifs <;> exact Graph.mem_distinctVertices.mpr (by assumption)
          · exact h2 v hv'
    have hlen_le : U.length ≤ p.1.distinctVertices.length := by
      rw [← List.toFinset_card_of_nodup hinv.1,
        ← List.toFinset_card_of_nodup p.1.nodup_distinctVertices]
      exact Finset.card_le_card fun v hv =>
        List.mem_toFinset.mpr (hinv.2 v (List.mem_toFinset.mp hv))
    have henc := length_encList_le encNat U (b := (encList encNat p.1.distinctVertices).length)
      (fun v hv => length_le_encList_of_mem encNat (hinv.2 v hv))
    nlinarith
  have hchk := ComputableInPolyTime.optionIsSome
    (computableInPolyTime_firstP3Pick.comp
      (((((ComputableInPolyTime.fst _ _).prod hU).prod (ComputableInPolyTime.const false)).prod
        (ComputableInPolyTime.const false))))
  exact hchk.ite' (ComputableInPolyTime.const none)
    ((ComputableInPolyTime.optionSome (encList encNat)).comp hU)

/-- **FPT Cluster Modulator Computation**: there exists an FPT-time computable function finding a
cluster modulator `U` of size `|U| ≤ clusterVertexDeletionNumber G`. -/
theorem exists_computableInFPTTime_clusterModulator :
    ∃ findU : Cslib.Complexity.Graph → List ℕ,
      ComputableInFPTTime findU encGraph (encList encNat)
        (fun G => clusterVertexDeletionNumber G.induced) ∧
      ∀ G, (findU G).Nodup ∧ (∀ v ∈ findU G, v ∈ G.vertices) ∧
        IsModulator IsClusterGraph G.induced {x : {v // v ∈ G.vertices} | x.1 ∈ findU G} ∧
        (findU G).length ≤ clusterVertexDeletionNumber G.induced := by
  obtain ⟨findU, hfpt, hspec⟩ := computableInFPTTime_firstWitness
    (κ := fun G : Cslib.Complexity.Graph => clusterVertexDeletionNumber G.induced)
    (R := fun p => 2 ^ (2 * p + 1) - 1)
    computableInPolyTime_clusterModProbe clusterModProbe_exists_witness
  refine ⟨findU, hfpt, fun G => ?_⟩
  obtain ⟨r, _, hsome, hmin⟩ := hspec G
  obtain ⟨hnd, hV, hmod, hlen⟩ := clusterModProbe_some_spec hsome
  refine ⟨hnd, hV, hmod, ?_⟩
  obtain ⟨r1, hr1_le, hr1_some⟩ := clusterModProbe_exists_witness G
  have hle_p : r.size / 2 ≤ clusterVertexDeletionNumber G.induced := by
    by_contra hgt; push Not at hgt
    have hr1_lt : r1 < r := by
      have hpos : 0 < 2 ^ (2 * clusterVertexDeletionNumber G.induced + 1) := Nat.two_pow_pos _
      have hs1 : r1.size ≤ 2 * clusterVertexDeletionNumber G.induced + 1 :=
        Nat.size_le.mpr (by omega)
      by_contra hge; push Not at hge
      exact absurd (Nat.size_le_size hge) (by omega)
    have := hmin r1 hr1_lt; simp [this] at hr1_some
  dsimp only at hlen
  omega

/-! ### 2. Reusable Filtered-Walk and Bitmask Helpers -/

/-- Unique split of a `Nodup` list at a distinguished element `a`. -/
theorem append_split_nodup {α : Type*} {A B l₁ l₂ : List α} {a : α}
    (hnd : (l₁ ++ a :: l₂).Nodup) (heq : l₁ ++ a :: l₂ = A ++ a :: B) :
    A = l₁ ∧ B = l₂ := by
  have ha1 : a ∉ l₁ := fun h => (List.nodup_append.mp hnd).2.2 a h a List.mem_cons_self rfl
  have ha2 : a ∉ A := by
    intro h; have hnd' := heq ▸ hnd
    exact (List.nodup_append.mp hnd').2.2 a h a List.mem_cons_self rfl
  have hpref : A = l₁ := by
    induction l₁ generalizing A with
    | nil =>
      cases A with
      | nil => rfl
      | cons x xs =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        exact (ha2 (heq.1 ▸ List.mem_cons_self)).elim
    | cons x xs ih =>
      cases A with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        exact (ha1 (heq.1 ▸ List.mem_cons_self)).elim
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        have hnd' := (List.nodup_cons.mp hnd).2
        exact congrArg (List.cons x) (ih hnd' htail (fun h => ha1 (List.mem_cons_of_mem _ h))
          (fun h => ha2 (List.mem_cons_of_mem _ h)))
  subst hpref
  exact ⟨rfl, (List.cons.inj (List.append_cancel_left heq)).2.symm⟩

/-- Splitting a path support at `a` splits its filtered vertex list cleanly with head `a`. -/
theorem filter_split_of_take_drop {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (_ : p.IsPath) (q : V → Bool) {a : V} (ha : a ∈ p.support) (hqa : q a = true) :
    p.support = (p.takeUntil a ha).support.dropLast ++ (p.dropUntil a ha).support ∧
      ((p.dropUntil a ha).support.filter q).head? = some a := by
  have hsplit : p.support = (p.takeUntil a ha).support.dropLast ++ (p.dropUntil a ha).support := by
    rw [← Walk.support_append_eq_support_dropLast_append, Walk.take_spec]
  refine ⟨hsplit, ?_⟩
  rw [walk_support_eq_cons (p.dropUntil a ha), List.filter_cons, hqa]; rfl

/-- No `q`-vertex appears strictly before the first `q`-vertex on a simple path. -/
theorem filter_takeUntil_head_eq_nil {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (q : V → Bool) (hne : p.support.filter q ≠ []) :
    let s := (p.support.filter q).head hne
    have hs : s ∈ p.support := (List.mem_filter.mp (List.head_mem hne)).1
    (p.takeUntil s hs).support.dropLast.filter q = [] ∧
      (p.dropUntil s hs).support.filter q = p.support.filter q := by
  intro s hs
  have hqs : q s = true := (List.mem_filter.mp (List.head_mem hne)).2
  obtain ⟨hsplit, hhead⟩ := filter_split_of_take_drop hp q hs hqs
  have hcat := congrArg (List.filter q) hsplit; rw [List.filter_append] at hcat
  cases hB : (p.dropUntil s hs).support.filter q with
  | nil => simp [hB] at hhead
  | cons s' tlB =>
    rw [hB] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    have hnd : (p.support.filter q).Nodup := hp.support_nodup.filter q
    cases hπ : p.support.filter q with
    | nil => exact (hne hπ).elim
    | cons s'' tlπ =>
      have hs'' : s'' = s := by
        dsimp only [s]
        have := congrArg (fun l => l.head?) hπ
        simp only [List.head?_cons, List.head?_eq_some_head hne] at this
        exact (Option.some.inj this).symm
      subst hs''
      obtain ⟨hA, htl⟩ := append_split_nodup (hπ ▸ hnd)
        (show [] ++ s :: tlπ = (p.takeUntil s hs).support.dropLast.filter q ++ s :: tlB by
          simpa [hπ, hB] using hcat)
      exact ⟨hA, by rw [htl]⟩

/-- Between consecutive `q`-vertices `a, b` on a simple path, no internal vertex satisfies `q`. -/
theorem filter_split_consec {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (q : V → Bool) {l₁ l₂ : List V} {a b : V}
    (hl : p.support.filter q = l₁ ++ a :: b :: l₂) :
    have ha : a ∈ p.support :=
      (List.mem_filter.mp (hl ▸ List.mem_append_right _ List.mem_cons_self)).1
    have hb : b ∈ (p.dropUntil a ha).support := by
      have hqa : q a = true :=
        (List.mem_filter.mp (hl ▸ List.mem_append_right _ List.mem_cons_self)).2
      obtain ⟨hsplit, hhead⟩ := filter_split_of_take_drop hp q ha hqa
      have hcat := congrArg (List.filter q) hsplit; rw [List.filter_append] at hcat
      cases hB : (p.dropUntil a ha).support.filter q with
      | nil => simp [hB] at hhead
      | cons a' tlB =>
        rw [hB] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead
        subst a'
        obtain ⟨_, htl⟩ :=
          append_split_nodup (hl ▸ hp.support_nodup.filter q) (by simpa [hl, hB] using hcat)
        exact (List.mem_filter.mp (by
          rw [hB, htl]; exact List.mem_cons_of_mem _ List.mem_cons_self)).1
    ((p.dropUntil a ha).takeUntil b hb).support.dropLast.filter q = [a] ∧
      ((p.dropUntil a ha).dropUntil b hb).support.filter q = b :: l₂ := by
  intro ha hb
  have hqa : q a = true := (List.mem_filter.mp (hl ▸ List.mem_append_right _ List.mem_cons_self)).2
  have hqb : q b = true :=
    (List.mem_filter.mp
      (hl ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
  obtain ⟨hsplit1, hhead1⟩ := filter_split_of_take_drop hp q ha hqa
  have hcat1 := congrArg (List.filter q) hsplit1; rw [List.filter_append] at hcat1
  cases hB1 : (p.dropUntil a ha).support.filter q with
  | nil => simp [hB1] at hhead1
  | cons a' tlB1 =>
    rw [hB1] at hhead1; simp only [List.head?_cons, Option.some.injEq] at hhead1
    subst a'
    obtain ⟨_, htl1⟩ :=
      append_split_nodup (hl ▸ hp.support_nodup.filter q) (by simpa [hl, hB1] using hcat1)
    have hdrop_eq : (p.dropUntil a ha).support.filter q = a :: b :: l₂ := by rw [hB1, ← htl1]
    obtain ⟨hsplit2, hhead2⟩ := filter_split_of_take_drop (hp.dropUntil ha) q hb hqb
    have hcat2 := congrArg (List.filter q) hsplit2; rw [List.filter_append] at hcat2
    cases hB2 : ((p.dropUntil a ha).dropUntil b hb).support.filter q with
    | nil => simp [hB2] at hhead2
    | cons b' tlB2 =>
      rw [hB2] at hhead2; simp only [List.head?_cons, Option.some.injEq] at hhead2
      subst b'
      have hdrop_nd : ([a] ++ b :: l₂).Nodup := by
        simpa [hdrop_eq] using (hp.dropUntil ha).support_nodup.filter q
      obtain ⟨hA2, htl2⟩ := append_split_nodup hdrop_nd
        (show [a] ++ b :: l₂ =
          ((p.dropUntil a ha).takeUntil b hb).support.dropLast.filter q ++ b :: tlB2 by
          simpa [hdrop_eq, hB2] using hcat2)
      exact ⟨hA2, by rw [htl2]⟩

/-- No `q`-vertex appears strictly after the last `q`-vertex on a simple path. -/
theorem filter_dropUntil_last_eq_nil {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (q : V → Bool) (hne : p.support.filter q ≠ []) :
    let t := (p.support.filter q).getLast hne
    have ht : t ∈ p.support := (List.mem_filter.mp (List.getLast_mem hne)).1
    (p.dropUntil t ht).support.tail.filter q = [] := by
  intro t ht
  have hsplit : p.support = (p.takeUntil t ht).support ++ (p.dropUntil t ht).support.tail := by
    have := congrArg Walk.support (Walk.take_spec p ht)
    rw [Walk.support_append] at this; exact this.symm
  have hcat := congrArg (List.filter q) hsplit; rw [List.filter_append] at hcat
  have ht_not : t ∉ (p.dropUntil t ht).support.tail := by
    intro hmem; have hnd := (hp.dropUntil ht).support_nodup
    rw [walk_support_eq_cons] at hnd; exact (List.nodup_cons.mp hnd).1 hmem
  by_contra hneB
  have hlast_eq : ((p.dropUntil t ht).support.tail.filter q).getLast hneB = t := by
    have hne_cat : (p.takeUntil t ht).support.filter q ++
        (p.dropUntil t ht).support.tail.filter q ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hneB
    have hgl := List.getLast_append_of_ne_nil hne_cat hneB
    refine hgl.symm.trans ?_
    have hEq : ∀ (l₁ l₂ : List V) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
        l₁ = l₂ → l₁.getLast h1 = l₂.getLast h2 := by
      rintro _ _ _ _ rfl; rfl
    exact hEq _ _ hne_cat hne hcat.symm
  exact ht_not (List.mem_filter.mp (hlast_eq ▸ List.getLast_mem hneB)).1

/-- Concatenate walks between consecutive vertices of `π` carrying the chosen segments. -/
theorem walk_concat_of_segments {V : Type*} {G : SimpleGraph V} :
    ∀ (π : List V) (segs : List (List V)),
      (hne : π ≠ []) →
      List.Forall₂ (fun pq seg =>
        ∃ w : G.Walk pq.1 pq.2, w.length = G.dist pq.1 pq.2 ∧
          (∀ v ∈ seg, v ∈ w.support)) (π.zip π.tail) segs →
      ∃ w : G.Walk (π.head hne) (π.getLast hne),
        w.length = ((π.zip π.tail).map fun pq => G.dist pq.1 pq.2).sum ∧
        (∀ v ∈ π, v ∈ w.support) ∧
        (∀ seg ∈ segs, ∀ v ∈ seg, v ∈ w.support) := by
  intro π; induction π with
  | nil => intro _ hne; exact (hne rfl).elim
  | cons a xs ih =>
    intro segs _ hfor
    cases xs with
    | nil =>
      simp only [List.tail_cons, List.zip_nil_right, List.forall₂_nil_left_iff] at hfor
      subst hfor; exact ⟨Walk.nil, by simp, fun v hv => by simpa using hv, by simp⟩
    | cons b ys =>
      simp only [List.tail_cons, List.zip_cons_cons] at hfor
      cases hfor with
      | cons hhead htail =>
        obtain ⟨w₁, hw1_len, hw1_sup⟩ := hhead
        obtain ⟨w₂, hw2_len, hw2_pi, hw2_segs⟩ := ih _ (List.cons_ne_nil b ys) htail
        let w₁' : G.Walk ((a :: b :: ys).head (List.cons_ne_nil a (b :: ys))) b := w₁
        let w₂' : G.Walk b ((a :: b :: ys).getLast (List.cons_ne_nil a (b :: ys))) :=
          w₂.copy (List.head_cons (a := b) (l := ys))
            (List.getLast_cons (List.cons_ne_nil b ys)).symm
        refine ⟨w₁'.append w₂', ?_, ?_, ?_⟩
        · rw [Walk.length_append]
          change w₁.length + w₂.length = _
          rw [hw1_len, hw2_len]; rfl
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact (Walk.mem_support_append_iff w₁' w₂').mpr (Or.inl (Walk.start_mem_support w₁'))
          · exact (Walk.mem_support_append_iff w₁' w₂').mpr
              (Or.inr (by dsimp only [w₂']; rw [Walk.support_copy]; exact hw2_pi v hv'))
        · intro seg hseg v hv
          rcases List.mem_cons.mp hseg with rfl | hseg'
          · exact (Walk.mem_support_append_iff w₁' w₂').mpr (Or.inl (hw1_sup v hv))
          · exact (Walk.mem_support_append_iff w₁' w₂').mpr
              (Or.inr (by dsimp only [w₂']; rw [Walk.support_copy]; exact hw2_segs seg hseg' v hv))

/-- Decode `2`-bit labels `f : Fin n → {0, 1, 2, 3}` from a `2n`-bit integer `m`. -/
theorem mask_decode_bits {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < 4) :
    let m := ∑ i : Fin n, f i * 2 ^ (2 * i.1)
    m < 2 ^ (2 * n) ∧ ∀ i : Fin n,
      m.testBit (2 * i.1) = decide (f i % 2 = 1) ∧
      m.testBit (2 * i.1 + 1) = decide (f i / 2 = 1) := by
  induction n with
  | zero => exact ⟨by simp, fun i => i.elim0⟩
  | succ r ihr =>
    obtain ⟨hlt, hbits⟩ := ihr (fun j => f j.castSucc) (fun j => hf _)
    have hpow : 2 ^ (2 * (r + 1)) = 4 * 2 ^ (2 * r) := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]; ring
    have hsum : (∑ i : Fin (r + 1), f i * 2 ^ (2 * i.1)) =
        (∑ j : Fin r, f j.castSucc * 2 ^ (2 * j.1)) + f (Fin.last r) * 2 ^ (2 * r) :=
      Fin.sum_univ_castSucc _
    refine ⟨by
      rw [hsum, hpow]
      have h3 : f (Fin.last r) ≤ 3 := by have := hf (Fin.last r); omega
      have hpos : 1 ≤ 2 ^ (2 * r) := Nat.one_le_pow _ _ (by decide)
      nlinarith, fun i => ?_⟩
    rw [hsum]
    have hdisj : ((∑ j : Fin r, f j.castSucc * 2 ^ (2 * j.1)) &&&
        (f (Fin.last r) * 2 ^ (2 * r))) = 0 := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases ht : t < 2 * r
      · rw [← Nat.shiftLeft_eq_mul_pow, Nat.testBit_shiftLeft]
        simp [show ¬(2 * r ≤ t) by omega]
      · have ht_lt : (∑ j : Fin r, f j.castSucc * 2 ^ (2 * j.1)) < 2 ^ t :=
          hlt.trans_le (Nat.pow_le_pow_right (by decide) (show 2 * r ≤ t by omega))
        simp [Nat.testBit_lt_two_pow ht_lt]
    rw [nat_add_eq_or_of_and_eq_zero _ _ hdisj]
    refine i.lastCases ?_ fun j => ?_
    · have ht0 : (∑ j : Fin r, f j.castSucc * 2 ^ (2 * j.1)).testBit (2 * r) = false :=
        Nat.testBit_lt_two_pow hlt
      have ht1 : (∑ j : Fin r, f j.castSucc * 2 ^ (2 * j.1)).testBit (2 * r + 1) = false :=
        Nat.testBit_lt_two_pow
          (hlt.trans_le (Nat.pow_le_pow_right (by decide) (show 2 * r ≤ 2 * r + 1 by omega)))
      simp only [Fin.val_last, Nat.testBit_or, ht0, ht1, Bool.false_or]
      have hhi : ∀ b, (f (Fin.last r) * 2 ^ (2 * r)).testBit (2 * r + b) =
          (f (Fin.last r)).testBit b := fun b => by
        rw [← Nat.shiftLeft_eq_mul_pow, Nat.testBit_shiftLeft]; simp
      have h0 : (f (Fin.last r)).testBit 0 = decide (f (Fin.last r) % 2 = 1) :=
        Nat.testBit_zero (f (Fin.last r))
      have h1 : (f (Fin.last r)).testBit 1 = decide (f (Fin.last r) / 2 = 1) := by
        rw [Nat.testBit_succ, Nat.testBit_zero]
        have hlt4 := hf (Fin.last r)
        rcases (show f (Fin.last r) = 0 ∨ f (Fin.last r) = 1 ∨
            f (Fin.last r) = 2 ∨ f (Fin.last r) = 3 by omega) with h | h | h | h <;> simp [h]
      exact ⟨by simpa using (hhi 0).trans h0, (hhi 1).trans h1⟩
    · simp only [Fin.val_castSucc, Nat.testBit_or]
      have h0 : (f (Fin.last r) * 2 ^ (2 * r)).testBit (2 * j.1) = false := by
        rw [← Nat.shiftLeft_eq_mul_pow, Nat.testBit_shiftLeft]
        simp [show ¬(2 * r ≤ 2 * j.1) by omega]
      have h1 : (f (Fin.last r) * 2 ^ (2 * r)).testBit (2 * j.1 + 1) = false := by
        rw [← Nat.shiftLeft_eq_mul_pow, Nat.testBit_shiftLeft]
        simp [show ¬(2 * r ≤ 2 * j.1 + 1) by omega]
      simpa [h0, h1] using hbits j

end Papers.arxiv_2008_07898
