module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bichler, Michael Morak, Stefan
   Woltran, "selp: A Single-Shot Epistemic Logic Program Solver", arXiv:2001.01089,
   https://arxiv.org/abs/2001.01089. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_01089.Treewidth
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Push

/-!
# Treewidth Preservation Upper Bound (Section 3.2)

This module proves the linear treewidth preservation upper bound for the tree-decomposition `B_ss`
and `B_red` encoding from Section 3.2 of Bichler, Morak, and Woltran (`arXiv:2001.01089`):

* `bRedTreeDecompRule_treewidth_le`: for any finite ELP `P` and rooted tree decomposition `R` of
  `primalGraph P`, `(ruleGraph (bRedTreeDecompRule e ctx P R)).treewidth ≤ 2 * R.width + 6`.
* `exists_bRedTreeDecompRule_treewidth_le`: every finite ELP `P` admits a rooted tree
  decomposition `R` whose `B_red` rule graph has treewidth at most
  `2 * (primalGraph P).treewidth + 6`.

The matching `2 * tw(G_Π) + 1` lower bound (refuting the Section 3.2 additive-constant prose
remark) and the Example 4 witness are proved in `Papers.arxiv_2001_01089.TreewidthLower`.

## Main results

* `Papers.arxiv_2001_01089.bRedTreeDecompRule_treewidth_le`
* `Papers.arxiv_2001_01089.exists_bRedTreeDecompRule_treewidth_le`
-/

public section

namespace Papers.arxiv_2001_01089

universe u

/-! ### Variable Membership Characterization for `NGRule` and Chain Atoms -/

section ChainVars

variable {A : Type u} {m : ℕ}

/-- Membership in `NGRule.vars` in terms of `NGRule.atoms`. -/
theorem ngRule_mem_vars_iff {P D V : Type*} (r : NGRule P D V) (v : V) :
    v ∈ r.vars ↔ ∃ a ∈ r.atoms, v ∈ a.vars := by
  cases r
  simp only [NGRule.vars_mk, NGRule.atoms_mk, List.mem_append, List.mem_flatMap]

/-- Variables occurring in `bSatStepAtoms` at step `j` are contained in the local step set plus
the rule's atom `X/Y` variables. -/
private theorem bSatStepAtoms_vars_subset (ruleIdx j : ℕ) (prev next : RedTerm A)
    (r : ElpRule A) (d : RuleDisjunct A) (hd : d ∈ r.disjuncts)
    {a : RedNGAtom A} (ha : a ∈ bSatStepAtoms ruleIdx j RedVar.x RedVar.y prev next d)
    {v : RedVar A} (hv : v ∈ a.vars) :
    v ∈ prev.vars ∨ v ∈ next.vars ∨
      v = .nElit ruleIdx j ∨ v = .tAux ruleIdx j ∨ v = .hAux ruleIdx j ∨
      ∃ x ∈ r.atoms, v = .x x ∨ v = .y x := by
  have hdAtom : ∀ x, d = .headAtom x → x ∈ r.atoms := by
    rintro x rfl
    rw [ElpRule.mem_disjuncts_iff] at hd
    rcases hd with ⟨x', hx', hEq⟩ | ⟨_, _, hEq⟩
    · cases hEq; exact (ElpRule.mem_atoms_iff r x).2 (Or.inl hx')
    · cases hEq
  have hdBody : ∀ b, d = .bodyElem b → b.atom ∈ r.atoms := by
    rintro b rfl
    rw [ElpRule.mem_disjuncts_iff] at hd
    rcases hd with ⟨_, _, hEq⟩ | ⟨b', hb', hEq⟩
    · cases hEq
    · cases hEq; exact (ElpRule.mem_atoms_iff r b.atom).2 (Or.inr ⟨b, hb', rfl⟩)
  cases hd' : d with
  | headAtom x =>
    have hx := hdAtom x hd'
    simp only [hd', bSatStepAtoms_headAtom, List.mem_singleton] at ha
    subst ha
    simp only [ngOr_vars, NGTerm.vars_var, List.mem_append, List.mem_singleton] at hv
    rcases hv with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, Or.inr h2⟩))))
    · exact Or.inr (Or.inl h3)
  | bodyElem b =>
    have hb := hdBody b hd'
    cases b with
    | lit l =>
      rcases l with ⟨x, pol⟩
      simp only [ElpBodyElem.atom_lit] at hb
      cases pol
      · simp only [hd', bSatStepAtoms_lit_neg, List.mem_singleton] at ha
        subst ha
        simp only [ngOr_vars, NGTerm.vars_var, List.mem_append, List.mem_singleton] at hv
        rcases hv with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hb, Or.inl h2⟩))))
        · exact Or.inr (Or.inl h3)
      · simp only [hd', bSatStepAtoms_lit_pos, List.mem_singleton] at ha
        subst ha
        simp only [ngOr_vars, NGTerm.vars_oneSub, NGTerm.vars_var, List.mem_append,
          List.mem_singleton] at hv
        rcases hv with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hb, Or.inr h2⟩))))
        · exact Or.inr (Or.inl h3)
    | epistemic e =>
      rcases e with ⟨⟨x, pol⟩⟩
      simp only [ElpBodyElem.atom_epistemic, EpistemicLit.atom_mk] at hb
      cases pol
      · simp only [hd', bSatStepAtoms_epistemic_neg, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        rcases ha with rfl | rfl | rfl
        · simp only [ngGuess_vars, NGTerm.vars_const, NGTerm.vars_var, List.nil_append,
            List.mem_singleton] at hv
          exact Or.inr (Or.inr (Or.inl hv))
        · simp only [ngOr_vars, NGTerm.vars_var, List.mem_append, List.mem_singleton] at hv
          rcases hv with h1 | h2 | h3
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hb, Or.inr h2⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · simp only [ngOr_vars, NGTerm.vars_oneSub, NGTerm.vars_var, List.mem_append,
            List.mem_singleton] at hv
          rcases hv with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
          · exact Or.inr (Or.inl h3)
      · simp only [hd', bSatStepAtoms_epistemic_pos, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        rcases ha with rfl | rfl | rfl
        · simp only [ngGuess_vars, NGTerm.vars_const, NGTerm.vars_var, List.nil_append,
            List.mem_singleton] at hv
          exact Or.inr (Or.inr (Or.inl hv))
        · simp only [ngOr_vars, NGTerm.vars_oneSub, NGTerm.vars_var, List.mem_append,
            List.mem_singleton] at hv
          rcases hv with h1 | h2 | h3
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hb, Or.inl h2⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · simp only [ngOr_vars, NGTerm.vars_oneSub, NGTerm.vars_var, List.mem_append,
            List.mem_singleton] at hv
          rcases hv with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
          · exact Or.inr (Or.inl h3)
    | negEpistemic e =>
      rcases e with ⟨⟨x, pol⟩⟩
      simp only [ElpBodyElem.atom_negEpistemic, EpistemicLit.atom_mk] at hb
      cases pol
      · simp only [hd', bSatStepAtoms_negEpistemic_neg, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        rcases ha with rfl | rfl | rfl
        · simp only [ngGuess_vars, NGTerm.vars_const, NGTerm.vars_var, List.nil_append,
            List.mem_singleton] at hv
          exact Or.inr (Or.inr (Or.inl hv))
        · simp only [ngOr_vars, NGTerm.vars_var, List.mem_append, List.mem_singleton] at hv
          rcases hv with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
        · simp only [ngOr_vars, NGTerm.vars_var, List.mem_append, List.mem_singleton] at hv
          rcases hv with h1 | h2 | h3
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hb, Or.inl h2⟩))))
          · exact Or.inr (Or.inl h3)
      · simp only [hd', bSatStepAtoms_negEpistemic_pos, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        rcases ha with rfl | rfl | rfl
        · simp only [ngGuess_vars, NGTerm.vars_const, NGTerm.vars_var, List.nil_append,
            List.mem_singleton] at hv
          exact Or.inr (Or.inr (Or.inl hv))
        · simp only [ngOr_vars, NGTerm.vars_var, List.mem_append, List.mem_singleton] at hv
          rcases hv with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
        · simp only [ngOr_vars, NGTerm.vars_oneSub, NGTerm.vars_var, List.mem_append,
            List.mem_singleton] at hv
          rcases hv with h1 | h2 | h3
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hb, Or.inr h2⟩))))
          · exact Or.inr (Or.inl h3)

/-- Every atom in `bSatChain ruleIdx .x .y (bitTerm true) j prev ds` is either variable-free (when
`ds = []` and `prev` is constant) or comes from a step `j + k` (`k < ds.length`). -/
theorem bSatChain_mem_step (ruleIdx : ℕ) (r : ElpRule A) (j : ℕ) (prev : RedTerm A)
    (ds : List (RuleDisjunct A)) (hsub : ∀ d ∈ ds, d ∈ r.disjuncts)
    {a : RedNGAtom A} (ha : a ∈ bSatChain ruleIdx RedVar.x RedVar.y (bitTerm true) j prev ds) :
    (ds = [] ∧ a = ngOr prev (bitTerm false) (bitTerm true)) ∨
    ∃ k < ds.length,
      ∀ v ∈ a.vars,
        (if k = 0 then v ∈ prev.vars else v = .rAcc ruleIdx (j + k)) ∨
        (k + 1 < ds.length ∧ v = .rAcc ruleIdx (j + k + 1)) ∨
        v = .nElit ruleIdx (j + k) ∨ v = .tAux ruleIdx (j + k) ∨ v = .hAux ruleIdx (j + k) ∨
        ∃ x ∈ r.atoms, v = .x x ∨ v = .y x := by
  induction ds generalizing j prev with
  | nil =>
    simp only [bSatChain_nil, List.mem_singleton] at ha
    exact Or.inl ⟨rfl, ha⟩
  | cons d rest ih =>
    cases rest with
    | nil =>
      rw [bSatChain_singleton] at ha
      refine Or.inr ⟨0, by simp, fun v hv ↦ ?_⟩
      rcases bSatStepAtoms_vars_subset ruleIdx j prev (bitTerm true) r d
          (hsub d (by simp)) ha hv with
        h1 | h2 | h3 | h4 | h5 | h6
      · exact Or.inl (by simpa using h1)
      · simp at h2
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
    | cons d' rest' =>
      rw [bSatChain_cons_cons, List.mem_append] at ha
      rcases ha with hhead | htail
      · refine Or.inr ⟨0, by simp, fun v hv ↦ ?_⟩
        rcases bSatStepAtoms_vars_subset ruleIdx j prev (.var (.rAcc ruleIdx (j + 1))) r d
            (hsub d (by simp)) hhead hv with
          h1 | h2 | h3 | h4 | h5 | h6
        · exact Or.inl (by simpa using h1)
        · simp only [NGTerm.vars_var, List.mem_singleton] at h2
          exact Or.inr (Or.inl ⟨by simp, h2⟩)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
      · rcases ih (j + 1) (.var (.rAcc ruleIdx (j + 1)))
            (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)) htail with
          ⟨hnil, _⟩ | ⟨k, hk, hvars⟩
        · cases hnil
        · refine Or.inr ⟨k + 1, by simp only [List.length_cons] at hk ⊢; omega, fun v hv ↦ ?_⟩
          have hadd1 : j + 1 + k = j + (k + 1) := by omega
          have hadd2 : j + 1 + k + 1 = j + (k + 1) + 1 := by omega
          rcases hvars v hv with h1 | ⟨hlt, h2⟩ | h3 | h4 | h5 | h6
          · left
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            split_ifs at h1 with hk0
            · subst hk0; simpa using h1
            · simpa [hadd1] using h1
          · exact Or.inr (Or.inl ⟨by simp only [List.length_cons] at hlt ⊢; omega,
              by simpa [hadd2] using h2⟩)
          · exact Or.inr (Or.inr (Or.inl (by simpa [hadd1] using h3)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [hadd1] using h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [hadd1] using h5)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

/-- Every atom in `bSsBagChainAux t j prev L` comes from some step `k < L.length`. -/
theorem bSsBagChainAux_mem_step (t : Fin (m + 1)) (j : ℕ) (prev : TDTerm A m)
    (L : List A) {a : TDNGAtom A m} (ha : a ∈ bSsBagChainAux t j prev L) :
    ∃ (k : ℕ) (hk : k < L.length),
      ∀ v ∈ a.vars,
        v = .inl (.x (L[k]'hk)) ∨ v = .inl (.y (L[k]'hk)) ∨
        (if k = 0 then v ∈ prev.vars else v = .inr (.bagAcc t (j + k))) ∨
        v = .inr (.bagAcc t (j + k + 1)) := by
  induction L generalizing j prev with
  | nil => simp at ha
  | cons x xs ih =>
    rw [bSsBagChainAux_cons, List.mem_append] at ha
    rcases ha with h1 | htail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · refine ⟨0, by simp, fun v hv ↦ ?_⟩
        simp only [ngLeqTD_vars, NGTerm.vars_var, List.mem_append, List.mem_singleton] at hv
        rcases hv with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
      · refine ⟨0, by simp, fun v hv ↦ ?_⟩
        simp only [ngOrTD_vars, NGTerm.vars_bitSub, NGTerm.vars_var, List.mem_append,
          List.mem_singleton] at hv
        rcases hv with h1 | (h2 | h3) | h4
        · exact Or.inr (Or.inr (Or.inl (by simpa using h1)))
        · exact Or.inl h2
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (Or.inr h4))
    · obtain ⟨k, hk, hvars⟩ := ih (j + 1) (.var (.inr (.bagAcc t (j + 1)))) htail
      refine ⟨k + 1, by simp only [List.length_cons]; omega, fun v hv ↦ ?_⟩
      have hadd1 : j + 1 + k = j + (k + 1) := by omega
      have hadd2 : j + 1 + k + 1 = j + (k + 1) + 1 := by omega
      rcases hvars v hv with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        split_ifs at h3 with hk0
        · subst hk0; simpa using h3
        · simpa [hadd1] using h3
      · exact Or.inr (Or.inr (Or.inr (by simpa [hadd2] using h4)))

/-- Every atom in `bSsChildChainAux t target k prev cs` comes from some index
`j < max 1 cs.length`. -/
theorem bSsChildChainAux_mem_step (t : Fin (m + 1)) (target : TDTerm A m) (k : ℕ)
    (prev : TDTerm A m) (cs : List (Fin (m + 1))) {a : TDNGAtom A m}
    (ha : a ∈ bSsChildChainAux t target k prev cs) :
    ∃ j < max 1 cs.length,
      ∀ v ∈ a.vars,
        (if j = 0 then v ∈ prev.vars else v = .inr (.childAcc t (k + j))) ∨
        (∃ (hjc : j < cs.length), v = .inr (.nodeFlag (cs[j]'hjc))) ∨
        (j + 1 < cs.length ∧ v = .inr (.childAcc t (k + j + 1))) ∨
        v ∈ target.vars := by
  induction cs generalizing k prev with
  | nil =>
    simp only [bSsChildChainAux_nil, List.mem_singleton] at ha
    subst ha
    refine ⟨0, by simp, fun v hv ↦ ?_⟩
    simp only [ngOrTD_vars, bitTermTD_vars, List.nil_append, List.mem_append] at hv
    rcases hv with h1 | h2
    · exact Or.inl (by simpa using h1)
    · exact Or.inr (Or.inr (Or.inr h2))
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [bSsChildChainAux_singleton, List.mem_singleton] at ha
      subst ha
      refine ⟨0, by simp, fun v hv ↦ ?_⟩
      simp only [ngOrTD_vars, NGTerm.vars_var, List.mem_append, List.mem_singleton] at hv
      rcases hv with h1 | h2 | h3
      · exact Or.inl (by simpa using h1)
      · exact Or.inr (Or.inl ⟨by simp, h2⟩)
      · exact Or.inr (Or.inr (Or.inr h3))
    | cons c' rest' =>
      simp only [bSsChildChainAux_cons_cons, List.mem_cons] at ha
      rcases ha with rfl | htail
      · refine ⟨0, by simp, fun v hv ↦ ?_⟩
        simp only [ngOrTD_vars, NGTerm.vars_var, List.mem_append, List.mem_singleton] at hv
        rcases hv with h1 | h2 | h3
        · exact Or.inl (by simpa using h1)
        · exact Or.inr (Or.inl ⟨by simp, h2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by simp, h3⟩))
      · obtain ⟨j, hj, hvars⟩ := ih (k + 1) (.var (.inr (.childAcc t (k + 1)))) htail
        have hj' : j + 1 < max 1 (c :: c' :: rest').length := by
          simp only [List.length_cons] at hj ⊢; omega
        refine ⟨j + 1, hj', fun v hv ↦ ?_⟩
        have hadd1 : k + 1 + j = k + (j + 1) := by omega
        have hadd2 : k + 1 + j + 1 = k + (j + 1) + 1 := by omega
        rcases hvars v hv with h1 | ⟨hjc, h2⟩ | ⟨hlt, h3⟩ | h4
        · left
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          split_ifs at h1 with hj0
          · subst hj0; simpa using h1
          · simpa [hadd1] using h1
        · exact Or.inr (Or.inl ⟨by simp only [List.length_cons] at hjc ⊢; omega, h2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by simp only [List.length_cons] at hlt ⊢; omega,
            by simpa [hadd2] using h3⟩))
        · exact Or.inr (Or.inr (Or.inr h4))

end ChainVars

/-! ### Ranked Parent Trees -/

section RankedParentTree

variable {ι : Type*}

/-- Any type with a root `r` and parent function `par` strictly decreasing a `ℕ`-valued `rank`
outside `r` induces a tree under `SimpleGraph.parentGraph par`. -/
private theorem isTree_parentGraph_of_rank (root : ι) (par : ι → ι) (rank : ι → ℕ)
    (hroot : par root = root) (hlt : ∀ x, x ≠ root → rank (par x) < rank x) :
    (SimpleGraph.parentGraph par).IsTree := by
  have hReachRoot : ∀ x : ι, (SimpleGraph.parentGraph par).Reachable x root := by
    intro x
    generalize hr : rank x = k
    induction k using Nat.strongRecOn generalizing x with
    | ind k ih =>
      by_cases hx : x = root
      · subst hx; rfl
      · have hltX : rank (par x) < k := hr ▸ hlt x hx
        have hne : x ≠ par x := fun h ↦ by have := hlt x hx; rw [← h] at this; omega
        have hadj : (SimpleGraph.parentGraph par).Adj x (par x) :=
          SimpleGraph.parentGraph_adj.2 ⟨hne, Or.inl rfl⟩
        exact hadj.reachable.trans (ih _ hltX (par x) rfl)
  have hConn : (SimpleGraph.parentGraph par).Connected := by
    have : Nonempty ι := ⟨root⟩
    exact ⟨fun x y ↦ (hReachRoot x).trans (hReachRoot y).symm⟩
  have hRankRoot : ∀ x : ι, x ≠ root → rank root < rank x := by
    intro x
    generalize hr : rank x = k
    induction k using Nat.strongRecOn generalizing x with
    | ind k ih =>
      intro hx
      have hltX : rank (par x) < k := hr ▸ hlt x hx
      by_cases hp : par x = root
      · rw [← hp]; omega
      · have := ih _ hltX (par x) rfl hp; omega
  refine ⟨hConn, fun u p hp ↦ ?_⟩
  classical
  have hSuppNe : p.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.2 p.start_mem_support⟩
  obtain ⟨x, hxMem, hxMax⟩ := p.support.toFinset.exists_max_image rank hSuppNe
  have hxSupp : x ∈ p.support := List.mem_toFinset.1 hxMem
  generalize hqEq : p.rotate x hxSupp = q
  have hqCyc : q.IsCycle := hqEq ▸ (SimpleGraph.Walk.isCycle_rotate hxSupp).2 hp
  have hqLen : 3 ≤ q.length := hqCyc.three_le_length
  have hqSupp : ∀ y ∈ q.support, rank y ≤ rank x := fun y hy ↦
    hxMax y (List.mem_toFinset.2
      ((SimpleGraph.Walk.mem_support_rotate_iff p x hxSupp).1 (hqEq ▸ hy)))
  have hNodup : q.support.tail.Nodup := hqCyc.support_nodup
  cases q with
  | nil => simp at hqLen
  | cons hadj1 rest =>
    rename_i y
    cases rest with
    | nil => simp at hqLen
    | cons hadj2 rest' =>
      rename_i z
      cases rest' with
      | nil => simp at hqLen
      | cons hadj3 rest'' =>
        set w := SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2
          (SimpleGraph.Walk.cons hadj3 rest''))
        have hxNeRoot : x ≠ root := by
          intro hxr
          have hyLe : rank y ≤ rank x := hqSupp y (by simp [w])
          have hyGt : rank root < rank y := hRankRoot y (hxr ▸ hadj1.ne.symm)
          rw [hxr] at hyLe; omega
        have hEqPar : ∀ v, (SimpleGraph.parentGraph par).Adj x v → rank v ≤ rank x → v = par x := by
          intro v hadj hle
          rcases (SimpleGraph.parentGraph_adj.1 hadj).2 with hxv | hvx
          · exact hxv.symm
          · exfalso
            by_cases hvr : v = root
            · subst hvr; exact hxNeRoot (hvx.symm.trans hroot)
            · have := hlt v hvr; rw [hvx] at this; omega
        have hyPar : y = par x := hEqPar y hadj1 (hqSupp y (by simp [w]))
        have hqrLen : 3 ≤ w.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; exact hqLen
        generalize hqrEq : w.reverse = qr
        rw [hqrEq] at hqrLen
        cases qr with
        | nil => simp at hqrLen
        | cons hrevAdj r1 =>
          rename_i y2
          have hy2Mem : y2 ∈ w.support := by
            have h1 : y2 ∈ w.reverse.support := by rw [hqrEq]; simp
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
          have hy2Par : y2 = par x := hEqPar y2 hrevAdj (hqSupp y2 hy2Mem)
          have hyEq : y = y2 := hyPar.trans hy2Par.symm
          have hTailRev : w.support.tail.reverse ++ [x] = x :: y2 :: r1.support.tail := by
            have h1 : w.support.tail.reverse ++ [x] = w.reverse.support := by
              rw [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons,
                List.reverse_cons, List.tail_cons]
            rw [h1, hqrEq, SimpleGraph.Walk.support_cons]
            cases r1 with
            | nil => simp at hqrLen
            | cons _ _ => rfl
          have hLenTail : 3 ≤ w.support.tail.length := by
            rw [List.length_tail, SimpleGraph.Walk.length_support]
            omega
          have hNodupRev : w.support.tail.reverse.Nodup := List.nodup_reverse.2 hNodup
          set L := w.support.tail
          have hL0 : L[0]'(by omega) = y := rfl
          have hLrevLast : L.reverse[L.length - 1]'(by simp; omega) = y := by
            rw [List.getElem_reverse]
            simpa using hL0
          have hLrev1 : L.reverse[1]'(by simp; omega) = y := by
            have h1 := congrArg (fun l ↦ l[1]?) hTailRev
            have hlt1 : 1 < L.reverse.length := by simp; omega
            rw [List.getElem?_append_left hlt1, List.getElem?_eq_getElem hlt1] at h1
            simpa [hyEq] using Option.some.inj h1
          have hEqIdx : (⟨1, by simp; omega⟩ : Fin L.reverse.length) =
              ⟨L.length - 1, by simp; omega⟩ :=
            List.nodup_iff_injective_getElem.1 hNodupRev (hLrev1.trans hLrevLast.symm)
          simp only [Fin.mk.injEq] at hEqIdx
          omega

/-- Preconnectedness criterion on `parentGraph par`: if every `u` with `v ∈ bag u` climbs via
`par` inside `{t | v ∈ bag t}` until reaching `top`, then `{t | v ∈ bag t}` is preconnected. -/
private theorem preconnected_parentGraph_of_top {V : Type*} (root : ι) (par : ι → ι)
    (rank : ι → ℕ) (hlt : ∀ x, x ≠ root → rank (par x) < rank x)
    (bag : ι → Finset V) (v : V) (top : ι) (htop : v ∈ bag top)
    (hclimb : ∀ u, v ∈ bag u → u = top ∨ (u ≠ root ∧ v ∈ bag (par u))) :
    ((SimpleGraph.parentGraph par).induce {t | v ∈ bag t}).Preconnected := by
  have hReachTop : ∀ u (hu : v ∈ bag u),
      ((SimpleGraph.parentGraph par).induce {t | v ∈ bag t}).Reachable ⟨u, hu⟩ ⟨top, htop⟩ := by
    intro u hu
    generalize hr : rank u = k
    induction k using Nat.strongRecOn generalizing u with
    | ind k ih =>
      rcases hclimb u hu with rfl | ⟨huNe, hparMem⟩
      · rfl
      · have hltU : rank (par u) < k := hr ▸ hlt u huNe
        have hne : u ≠ par u := fun h ↦ by have := hlt u huNe; rw [← h] at this; omega
        have hadj : ((SimpleGraph.parentGraph par).induce {t | v ∈ bag t}).Adj
            ⟨u, hu⟩ ⟨par u, hparMem⟩ := SimpleGraph.parentGraph_adj.2 ⟨hne, Or.inl rfl⟩
        exact hadj.reachable.trans (ih _ hltU (par u) hparMem rfl)
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  exact (hReachTop a ha).trans (hReachTop b hb).symm

end RankedParentTree

/-! ### Explicit Expanded Tree Decomposition of `ruleGraph (bRedTreeDecompRule e ctx P R)` -/

section TreewidthUpper

variable {A : Type u} {n m : ℕ}

/-- Index type for the expanded tree decomposition of `bRedTreeDecompRule e ctx P R`. -/
private inductive TDTreeNode (P : ELP A) (R : (primalGraph P).RootedTreeDecomposition m) where
  | base (t : Fin (m + 1))
  | bagStep (t : Fin (m + 1)) (j : Fin (R.bag t).toList.length)
  | childStep (t : Fin (m + 1)) (k : Fin (max 1 (R.children t).toList.length))
  | ruleStep (i : Fin P.rules.length) (j : Fin (P.rules[i.val]'i.isLt).disjuncts.length)

private noncomputable def tdTreeNodeEquiv (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) :
    TDTreeNode P R ≃
      Fin (m + 1) ⊕
      (Σ t : Fin (m + 1), Fin (R.bag t).toList.length) ⊕
      (Σ t : Fin (m + 1), Fin (max 1 (R.children t).toList.length)) ⊕
      (Σ i : Fin P.rules.length, Fin (P.rules[i.val]'i.isLt).disjuncts.length) where
  toFun
    | .base t => Sum.inl t
    | .bagStep t j => Sum.inr (Sum.inl ⟨t, j⟩)
    | .childStep t k => Sum.inr (Sum.inr (Sum.inl ⟨t, k⟩))
    | .ruleStep i j => Sum.inr (Sum.inr (Sum.inr ⟨i, j⟩))
  invFun
    | Sum.inl t => .base t
    | Sum.inr (Sum.inl ⟨t, j⟩) => .bagStep t j
    | Sum.inr (Sum.inr (Sum.inl ⟨t, k⟩)) => .childStep t k
    | Sum.inr (Sum.inr (Sum.inr ⟨i, j⟩)) => .ruleStep i j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

private theorem tdChildIdx_exists {P : ELP A} (R : (primalGraph P).RootedTreeDecomposition m)
    (t : Fin (m + 1)) (ht : t ≠ 0) :
    ∃ k : Fin (max 1 (R.children (R.parent t)).toList.length),
      ∃ hk : k.val < (R.children (R.parent t)).toList.length,
        (R.children (R.parent t)).toList[k.val]'hk = t := by
  have hmem : t ∈ (R.children (R.parent t)).toList :=
    Finset.mem_toList.2 (R.mem_children.2 ⟨ht, rfl⟩)
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
  exact ⟨⟨idx, by omega⟩, hidx, hget⟩

private noncomputable def tdChildIdx {P : ELP A} (R : (primalGraph P).RootedTreeDecomposition m)
    (t : Fin (m + 1)) (ht : t ≠ 0) : Fin (max 1 (R.children (R.parent t)).toList.length) :=
  (tdChildIdx_exists R t ht).choose

private theorem tdChildIdx_spec {P : ELP A} (R : (primalGraph P).RootedTreeDecomposition m)
    (t : Fin (m + 1)) (ht : t ≠ 0) :
    ∃ hk : (tdChildIdx R t ht).val < (R.children (R.parent t)).toList.length,
      (R.children (R.parent t)).toList[(tdChildIdx R t ht).val]'hk = t :=
  (tdChildIdx_exists R t ht).choose_spec

private theorem tdRuleHome_exists [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (i : Fin P.rules.length) :
    ∃ t : Fin (m + 1), (P.rules[i.val]'i.isLt).atoms.toFinset ⊆ R.bag t :=
  R.exists_subset_bag_of_isClique (primalGraph_isClique_rule_atoms P (List.getElem_mem i.isLt))

private noncomputable def tdRuleHome [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (i : Fin P.rules.length) : Fin (m + 1) :=
  (tdRuleHome_exists P R i).choose

private theorem tdRuleHome_spec [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (i : Fin P.rules.length) :
    ∀ a ∈ (P.rules[i.val]'i.isLt).atoms, a ∈ R.bag (tdRuleHome P R i) := fun _ ha ↦
  (tdRuleHome_exists P R i).choose_spec (List.mem_toFinset.2 ha)

private noncomputable def tdPar [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) : TDTreeNode P R → TDTreeNode P R
  | .base t => if ht : t = 0 then .base 0 else .childStep (R.parent t) (tdChildIdx R t ht)
  | .bagStep t j => if _ : j.val = 0 then .base t else .bagStep t ⟨j.val - 1, by omega⟩
  | .childStep t k =>
      if _ : k.val = 0 then
        if hb : (R.bag t).toList.length = 0 then .base t
        else .bagStep t ⟨(R.bag t).toList.length - 1, by omega⟩
      else .childStep t ⟨k.val - 1, by omega⟩
  | .ruleStep i j =>
      if _ : j.val = 0 then .base (tdRuleHome P R i) else .ruleStep i ⟨j.val - 1, by omega⟩

private noncomputable def tdStride (P : ELP A) (R : (primalGraph P).RootedTreeDecomposition m) :
    ℕ :=
  2 + Finset.univ.sup (fun t : Fin (m + 1) ↦
    (R.bag t).toList.length + max 1 (R.children t).toList.length)

private noncomputable def tdRank [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) : TDTreeNode P R → ℕ
  | .base t => tdStride P R * t.val
  | .bagStep t j => tdStride P R * t.val + 1 + j.val
  | .childStep t k => tdStride P R * t.val + 1 + (R.bag t).toList.length + k.val
  | .ruleStep i j => tdStride P R * (tdRuleHome P R i).val + 1 + j.val

private theorem tdRank_par_lt [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (u : TDTreeNode P R) (hu : u ≠ .base 0) :
    tdRank P R (tdPar P R u) < tdRank P R u := by
  cases u with
  | base t =>
    have ht : t ≠ 0 := fun h ↦ hu (h ▸ rfl)
    simp only [tdPar, ht, ↓reduceDIte, tdRank]
    have hpLt : (R.parent t).val < t.val := R.parent_lt t ht
    have hle : (R.bag (R.parent t)).toList.length +
        max 1 (R.children (R.parent t)).toList.length ≤
        Finset.univ.sup (fun s : Fin (m + 1) ↦
          (R.bag s).toList.length + max 1 (R.children s).toList.length) :=
      Finset.le_sup (f := fun s : Fin (m + 1) ↦
        (R.bag s).toList.length + max 1 (R.children s).toList.length) (Finset.mem_univ _)
    have hS : 1 + (R.bag (R.parent t)).toList.length +
        max 1 (R.children (R.parent t)).toList.length < tdStride P R := by
      unfold tdStride; omega
    have hK := (tdChildIdx R t ht).isLt
    have hMul : tdStride P R * ((R.parent t).val + 1) ≤ tdStride P R * t.val :=
      Nat.mul_le_mul_left _ hpLt
    rw [Nat.mul_add, Nat.mul_one] at hMul
    omega
  | bagStep t j => simp only [tdPar]; split_ifs <;> (simp only [tdRank]; omega)
  | childStep t k => simp only [tdPar]; split_ifs <;> (simp only [tdRank]; omega)
  | ruleStep i j => simp only [tdPar]; split_ifs <;> (simp only [tdRank]; omega)

private noncomputable def tdXyBag [DecidableEq A] {P : ELP A}
    (R : (primalGraph P).RootedTreeDecomposition m) (t : Fin (m + 1)) : Finset (TDVar A m) :=
  (R.bag t).image (fun a ↦ .inl (.x a)) ∪ (R.bag t).image (fun a ↦ .inl (.y a))

private def tdNodeFlagSet (t : Fin (m + 1)) : Finset (TDVar A m) :=
  if t = 0 then ∅ else {.inr (.nodeFlag t)}

private noncomputable def tdRawBag [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) : TDTreeNode P R → Finset (TDVar A m)
  | .base t => tdXyBag R t ∪ tdNodeFlagSet t
  | .bagStep t j =>
      tdXyBag R t ∪ tdNodeFlagSet t ∪
        (if j.val = 0 then ∅ else {.inr (.bagAcc t j.val)}) ∪
        {.inr (.bagAcc t (j.val + 1))}
  | .childStep t k =>
      tdXyBag R t ∪ tdNodeFlagSet t ∪
        (if k.val = 0 then
          (if (R.bag t).toList.length = 0 then ∅ else {.inr (.bagAcc t (R.bag t).toList.length)})
        else {.inr (.childAcc t k.val)}) ∪
        (if k.val + 1 < (R.children t).toList.length then {.inr (.childAcc t (k.val + 1))} else ∅) ∪
        (if hk : k.val < (R.children t).toList.length then
          {.inr (.nodeFlag ((R.children t).toList[k.val]'hk))} else ∅)
  | .ruleStep i j =>
      tdXyBag R (tdRuleHome P R i) ∪
        (if j.val = 0 then ∅ else {.inl (.rAcc i.val j.val)}) ∪
        (if j.val + 1 < (P.rules[i.val]'i.isLt).disjuncts.length then
          {.inl (.rAcc i.val (j.val + 1))} else ∅) ∪
        {.inl (.nElit i.val j.val), .inl (.tAux i.val j.val), .inl (.hAux i.val j.val)}

private noncomputable def tdCluster [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) : TDTreeNode P R → Fin (m + 1)
  | .base t => t
  | .bagStep t _ => t
  | .childStep t _ => t
  | .ruleStep i _ => tdRuleHome P R i

private theorem tdRawBag_card_le [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (u : TDTreeNode P R) :
    (tdRawBag P R u).card ≤ 2 * R.width + 7 := by
  have hXyCard : ∀ t, (tdXyBag R t).card ≤ 2 * R.width + 2 := fun t ↦ by
    unfold tdXyBag
    have h1 := Finset.card_union_le ((R.bag t).image (fun a : A ↦ (.inl (.x a) : TDVar A m)))
      ((R.bag t).image (fun a : A ↦ (.inl (.y a) : TDVar A m)))
    have h2 : ((R.bag t).image (fun a : A ↦ (.inl (.x a) : TDVar A m))).card ≤ (R.bag t).card :=
      Finset.card_image_le
    have h3 : ((R.bag t).image (fun a : A ↦ (.inl (.y a) : TDVar A m))).card ≤ (R.bag t).card :=
      Finset.card_image_le
    have h4 := R.card_bag_le t
    omega
  have hNfCard : ∀ t : Fin (m + 1), (tdNodeFlagSet (A := A) t).card ≤ 1 := fun t ↦ by
    unfold tdNodeFlagSet; split_ifs <;> simp
  cases u with
  | base t =>
    simp only [tdRawBag]
    have h1 := Finset.card_union_le (tdXyBag R t) (tdNodeFlagSet t)
    have hX := hXyCard t; have hN := hNfCard t
    omega
  | bagStep t j =>
    simp only [tdRawBag]
    have hA := Finset.card_union_le (tdXyBag R t ∪ tdNodeFlagSet t ∪
      (if j.val = 0 then ∅ else {.inr (.bagAcc t j.val)})) {.inr (.bagAcc t (j.val + 1))}
    have hB := Finset.card_union_le (tdXyBag R t ∪ tdNodeFlagSet t)
      (if j.val = 0 then ∅ else {.inr (.bagAcc t j.val)})
    have hC := Finset.card_union_le (tdXyBag R t) (tdNodeFlagSet t)
    have hIf : (if j.val = 0 then (∅ : Finset (TDVar A m)) else
        {.inr (.bagAcc t j.val)}).card ≤ 1 := by split_ifs <;> simp
    have hX := hXyCard t; have hN := hNfCard t
    simp only [Finset.card_singleton] at hA
    omega
  | childStep t k =>
    simp only [tdRawBag]
    have h1 := Finset.card_union_le
      (tdXyBag R t ∪ tdNodeFlagSet t ∪
        (if k.val = 0 then
          (if (R.bag t).toList.length = 0 then ∅ else {.inr (.bagAcc t (R.bag t).toList.length)})
         else {.inr (.childAcc t k.val)}) ∪
        (if k.val + 1 < (R.children t).toList.length then {.inr (.childAcc t (k.val + 1))} else ∅))
      (if hk : k.val < (R.children t).toList.length then
        {.inr (.nodeFlag ((R.children t).toList[k.val]'hk))} else ∅)
    have h2 := Finset.card_union_le
      (tdXyBag R t ∪ tdNodeFlagSet t ∪
        (if k.val = 0 then
          (if (R.bag t).toList.length = 0 then ∅ else {.inr (.bagAcc t (R.bag t).toList.length)})
         else {.inr (.childAcc t k.val)}))
      (if k.val + 1 < (R.children t).toList.length then {.inr (.childAcc t (k.val + 1))} else ∅)
    have h3 := Finset.card_union_le (tdXyBag R t ∪ tdNodeFlagSet t)
      (if k.val = 0 then
        (if (R.bag t).toList.length = 0 then ∅ else {.inr (.bagAcc t (R.bag t).toList.length)})
       else {.inr (.childAcc t k.val)})
    have h4 := Finset.card_union_le (tdXyBag R t) (tdNodeFlagSet t)
    have hIf1 : (if hk : k.val < (R.children t).toList.length then
        ({.inr (.nodeFlag ((R.children t).toList[k.val]'hk))} : Finset (TDVar A m)) else ∅).card ≤
        1 := by split_ifs <;> simp
    have hIf2 : (if k.val + 1 < (R.children t).toList.length then
        ({.inr (.childAcc t (k.val + 1))} : Finset (TDVar A m)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hIf3 : (if k.val = 0 then
        (if (R.bag t).toList.length = 0 then (∅ : Finset (TDVar A m))
         else {.inr (.bagAcc t (R.bag t).toList.length)})
        else {.inr (.childAcc t k.val)}).card ≤ 1 := by split_ifs <;> simp
    have hX := hXyCard t; have hN := hNfCard t
    omega
  | ruleStep i j =>
    simp only [tdRawBag]
    have h1 := Finset.card_union_le
      (tdXyBag R (tdRuleHome P R i) ∪ (if j.val = 0 then ∅ else {.inl (.rAcc i.val j.val)}) ∪
        (if j.val + 1 < (P.rules[i.val]'i.isLt).disjuncts.length then
          {.inl (.rAcc i.val (j.val + 1))} else ∅))
      ({.inl (.nElit i.val j.val), .inl (.tAux i.val j.val), .inl (.hAux i.val j.val)} :
        Finset (TDVar A m))
    have h2 := Finset.card_union_le
      (tdXyBag R (tdRuleHome P R i) ∪ (if j.val = 0 then ∅ else {.inl (.rAcc i.val j.val)}))
      (if j.val + 1 < (P.rules[i.val]'i.isLt).disjuncts.length then
        {.inl (.rAcc i.val (j.val + 1))} else ∅)
    have h3 := Finset.card_union_le (tdXyBag R (tdRuleHome P R i))
      (if j.val = 0 then ∅ else {.inl (.rAcc i.val j.val)})
    have hIf1 : (if j.val = 0 then (∅ : Finset (TDVar A m)) else
        {.inl (.rAcc i.val j.val)}).card ≤ 1 := by split_ifs <;> simp
    have hIf2 : (if j.val + 1 < (P.rules[i.val]'i.isLt).disjuncts.length then
        ({.inl (.rAcc i.val (j.val + 1))} : Finset (TDVar A m)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hTri : ({.inl (.nElit i.val j.val), .inl (.tAux i.val j.val),
        .inl (.hAux i.val j.val)} : Finset (TDVar A m)).card ≤ 3 := Finset.card_le_three
    have hX := hXyCard (tdRuleHome P R i)
    omega

private theorem tdAtomCovered [DecidableEq A] (e : Fin n ≃ A) (ctx : RedCtx A) (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) {a : TDNGAtom A m}
    (ha : a ∈ (bRedTreeDecompRule e ctx P R).atoms) :
    ∃ u : TDTreeNode P R, ∀ v ∈ a.vars, v ∈ tdRawBag P R u := by
  rw [mem_bRedTreeDecompRule_atoms_iff] at ha
  rcases ha with ⟨a₀, ha₀, rfl⟩ | hss | ⟨⟨r, idx⟩, hmemZip, a₀, ha₀, rfl⟩
  · obtain ⟨i, rfl⟩ := (mem_bValAtoms_iff e ctx a₀).1 ha₀
    obtain ⟨t, ht⟩ := R.exists_mem_bag (e i)
    refine ⟨.base t, fun v hv ↦ ?_⟩
    simp only [NGAtom.vars_mapVars, ngVal_vars, NGTerm.vars_const, NGTerm.vars_var,
      List.nil_append, List.map_cons, List.map_nil, List.mem_singleton] at hv
    subst hv
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
  · obtain ⟨t, ht⟩ := (mem_bSsTreeDecomp_iff R a).1 hss
    rcases (mem_bSsNodeAtoms_iff t _ _ a).1 ht with hbag | hchild
    · obtain ⟨k, hk, hvars⟩ := bSsBagChainAux_mem_step t 0 (bitTermTD false) (R.bag t).toList hbag
      refine ⟨.bagStep t ⟨k, hk⟩, fun v hv ↦ ?_⟩
      rcases hvars v hv with h1 | h2 | h3 | h4
      · subst h1
        have hmem : (R.bag t).toList[k]'hk ∈ R.bag t := Finset.mem_toList.1 (List.getElem_mem hk)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem))))
      · subst h2
        have hmem : (R.bag t).toList[k]'hk ∈ R.bag t := Finset.mem_toList.1 (List.getElem_mem hk)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem))))
      · split_ifs at h3 with hk0
        · simp at h3
        · subst h3; simp [tdRawBag, hk0]
      · subst h4; simp [tdRawBag]
    · obtain ⟨j, hj, hvars⟩ := bSsChildChainAux_mem_step t (bSsNodeTarget t) 0
          (bSsBagOut t (R.bag t).toList) (R.children t).toList hchild
      refine ⟨.childStep t ⟨j, hj⟩, fun v hv ↦ ?_⟩
      rcases hvars v hv with h1 | ⟨hjc, h2⟩ | ⟨hlt, h3⟩ | h4
      · split_ifs at h1 with hj0
        · obtain ⟨hbl0, rfl⟩ := (mem_bSsBagOut_vars_iff t _ v).1 h1
          have hne : R.bag t ≠ ∅ := by simpa using hbl0
          simp [tdRawBag, hj0, hne]
        · subst h1; simp [tdRawBag, hj0]
      · have hjc' : j < (R.children t).card := by simpa using hjc
        subst h2; simp [tdRawBag, hjc']
      · have hlt' : j + 1 < (R.children t).card := by simpa using hlt
        subst h3; simp [tdRawBag, hlt']
      · obtain ⟨ht0, rfl⟩ := (mem_bSsNodeTarget_vars_iff t v).1 h4
        simp [tdRawBag, tdNodeFlagSet, ht0]
  · have hget := List.mem_zipIdx_iff_getElem?.1 hmemZip
    obtain ⟨hidxLt, hrEq⟩ := List.getElem?_eq_some_iff.1 hget
    let i : Fin P.rules.length := ⟨idx, hidxLt⟩
    have hiVal : i.val = idx := rfl
    have hri : P.rules[i.val]'i.isLt = r := hrEq
    rw [bSatAtoms_eq_chain] at ha₀
    rcases bSatChain_mem_step idx r 0 (bitTerm false) r.disjuncts (fun _ h ↦ h) ha₀ with
      ⟨_, rfl⟩ | ⟨k, hk, hvars⟩
    · refine ⟨.base 0, fun v hv ↦ ?_⟩
      simp at hv
    · refine ⟨.ruleStep i ⟨k, by simpa [hri] using hk⟩, fun v hv ↦ ?_⟩
      simp only [NGAtom.vars_mapVars, List.mem_map] at hv
      obtain ⟨v₀, hv₀, rfl⟩ := hv
      rcases hvars v₀ hv₀ with h1 | ⟨hlt, h2⟩ | h3 | h4 | h5 | ⟨x, hx, h6 | h6⟩
      · split_ifs at h1 with hk0
        · simp at h1
        · subst h1; simp [tdRawBag, hk0, hiVal]
      · subst h2
        have hlt' : k + 1 < (P.rules[idx]'hidxLt).head.length +
            (P.rules[idx]'hidxLt).body.length := by
          simpa [hrEq] using hlt
        simp [tdRawBag, hlt', hiVal]
      · subst h3; simp [tdRawBag, hiVal]
      · subst h4; simp [tdRawBag, hiVal]
      · subst h5; simp [tdRawBag, hiVal]
      · subst h6
        have hxm : x ∈ R.bag (tdRuleHome P R i) := tdRuleHome_spec P R i x (by simpa [hri] using hx)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxm))))
      · subst h6
        have hxm : x ∈ R.bag (tdRuleHome P R i) := tdRuleHome_spec P R i x (by simpa [hri] using hx)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxm))))

private theorem tdRawBag_xy_iff [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (a : A) (u : TDTreeNode P R) :
    (.inl (.x a) ∈ tdRawBag P R u ↔ a ∈ R.bag (tdCluster P R u)) ∧
    (.inl (.y a) ∈ tdRawBag P R u ↔ a ∈ R.bag (tdCluster P R u)) := by
  cases u with
  | base t =>
    simp only [tdRawBag, tdXyBag, tdNodeFlagSet, tdCluster, Finset.mem_union, Finset.mem_image]
    split_ifs <;> simp
  | bagStep t j =>
    simp only [tdRawBag, tdXyBag, tdNodeFlagSet, tdCluster, Finset.mem_union, Finset.mem_image]
    split_ifs <;> simp
  | childStep t k =>
    simp only [tdRawBag, tdXyBag, tdNodeFlagSet, tdCluster, Finset.mem_union, Finset.mem_image]
    split_ifs <;> simp
  | ruleStep i j =>
    simp only [tdRawBag, tdXyBag, tdCluster, Finset.mem_union, Finset.mem_image]
    split_ifs <;> simp

private theorem tdRawBag_not_mem_xyBag [DecidableEq A] {P : ELP A}
    (R : (primalGraph P).RootedTreeDecomposition m) {t : Fin (m + 1)} {v : TDVar A m}
    (hx : ∀ a, v ≠ .inl (.x a)) (hy : ∀ a, v ≠ .inl (.y a)) : v ∉ tdXyBag R t := by
  simp only [tdXyBag, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
  exact ⟨fun a _ h ↦ hx a h.symm, fun a _ h ↦ hy a h.symm⟩

private theorem tdRawBag_preconn_xy [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (v : TDVar A m) (a : A)
    (hiff : ∀ u, v ∈ tdRawBag P R u ↔ a ∈ R.bag (tdCluster P R u)) :
    ((SimpleGraph.parentGraph (tdPar P R)).induce {u | v ∈ tdRawBag P R u}).Preconnected := by
  refine preconnected_parentGraph_of_top (.base 0) (tdPar P R) (tdRank P R) (tdRank_par_lt P R)
    (tdRawBag P R) v (.base (R.top a)) ((hiff (.base (R.top a))).2 (R.mem_bag_top a)) ?_
  intro u hu
  have ha : a ∈ R.bag (tdCluster P R u) := (hiff u).1 hu
  cases u with
  | base t =>
    by_cases htop : t = R.top a
    · exact Or.inl (htop ▸ rfl)
    · have hnotTop : ¬ R.IsTop a t := fun h ↦ htop (R.isTop_iff.1 h)
      rw [R.isTop_iff_mem] at hnotTop; push Not at hnotTop
      obtain ⟨htNe, haPar⟩ := hnotTop ha
      refine Or.inr ⟨fun h ↦ htNe (TDTreeNode.base.inj h), ?_⟩
      simp only [tdPar, htNe, ↓reduceDIte]
      exact (hiff (.childStep (R.parent t) (tdChildIdx R t htNe))).2 haPar
  | bagStep t j =>
    refine Or.inr ⟨(fun h ↦ by cases h), ?_⟩
    simp only [tdPar]; split_ifs
    · exact (hiff (.base t)).2 ha
    · exact (hiff (.bagStep t _)).2 ha
  | childStep t k =>
    refine Or.inr ⟨(fun h ↦ by cases h), ?_⟩
    simp only [tdPar]; split_ifs
    · exact (hiff (.base t)).2 ha
    · exact (hiff (.bagStep t _)).2 ha
    · exact (hiff (.childStep t _)).2 ha
  | ruleStep i j =>
    refine Or.inr ⟨(fun h ↦ by cases h), ?_⟩
    simp only [tdPar]; split_ifs
    · exact (hiff (.base (tdRuleHome P R i))).2 ha
    · exact (hiff (.ruleStep i _)).2 ha

private theorem tdRawBag_rAcc_mem_iff [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (idx step : ℕ) (u : TDTreeNode P R) :
    .inl (.rAcc idx step) ∈ tdRawBag P R u ↔
      ∃ (i : Fin P.rules.length) (j : Fin (P.rules[i.val]'i.isLt).disjuncts.length),
        u = .ruleStep i j ∧ i.val = idx ∧
        ((j.val ≠ 0 ∧ j.val = step) ∨
          (j.val + 1 < (P.rules[i.val]'i.isLt).disjuncts.length ∧ j.val + 1 = step)) := by
  have hnotXY : ∀ t, (.inl (.rAcc idx step) : TDVar A m) ∉ tdXyBag R t := fun t ↦
    tdRawBag_not_mem_xyBag R (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  cases u with
  | base t =>
    simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or, reduceCtorEq,
      false_and, exists_false, iff_false]
    split_ifs <;> simp
  | bagStep t j =>
    simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or, reduceCtorEq,
      false_and, exists_false, iff_false]
    split_ifs <;> simp
  | childStep t k =>
    simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or, reduceCtorEq,
      false_and, exists_false, iff_false]
    split_ifs <;> simp
  | ruleStep i j =>
    simp only [tdRawBag, Finset.mem_union, hnotXY, false_or, Finset.mem_insert,
      Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
    constructor
    · intro h
      refine ⟨i, j, rfl, ?_⟩
      rcases h with h1 | h2
      · split_ifs at h1 with hj0
        · simp at h1
        · simp only [Finset.mem_singleton, Sum.inl.injEq, RedVar.rAcc.injEq] at h1
          exact ⟨h1.1.symm, Or.inl ⟨hj0, h1.2.symm⟩⟩
      · split_ifs at h2 with hjlt
        · simp only [Finset.mem_singleton, Sum.inl.injEq, RedVar.rAcc.injEq] at h2
          exact ⟨h2.1.symm, Or.inr ⟨hjlt, h2.2.symm⟩⟩
        · simp at h2
    · rintro ⟨i', j', hEq, hi, ⟨hj0, hstep⟩ | ⟨hjlt, hstep⟩⟩
      · cases hEq; subst hi hstep; left; simp [hj0]
      · cases hEq; subst hi hstep; right; simp only [hjlt, ↓reduceIte, Finset.mem_singleton]

private theorem tdRawBag_preconn_rAcc [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (idx step : ℕ) :
    ((SimpleGraph.parentGraph (tdPar P R)).induce
      {u | .inl (.rAcc idx step) ∈ tdRawBag P R u}).Preconnected := by
  by_cases hex : ∃ u, .inl (.rAcc idx step) ∈ tdRawBag P R u
  · obtain ⟨u₀, hu₀⟩ := hex
    obtain ⟨i, j₀, _, rfl, ⟨hj0, rfl⟩ | ⟨hjlt, rfl⟩⟩ :=
      (tdRawBag_rAcc_mem_iff P R idx step u₀).1 hu₀
    · let top : TDTreeNode P R := .ruleStep i ⟨j₀.val - 1, by omega⟩
      have htop : .inl (.rAcc i.val j₀.val) ∈ tdRawBag P R top := by
        rw [tdRawBag_rAcc_mem_iff]
        have hjLt := j₀.isLt
        exact ⟨i, ⟨j₀.val - 1, by omega⟩, rfl, rfl,
          Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
      refine preconnected_parentGraph_of_top (.base 0) (tdPar P R) (tdRank P R) (tdRank_par_lt P R)
        (tdRawBag P R) (.inl (.rAcc i.val j₀.val)) top htop fun u hu ↦ ?_
      obtain ⟨i', j', rfl, hiEq, ⟨hj'0, hstep⟩ | ⟨_, hstep⟩⟩ :=
        (tdRawBag_rAcc_mem_iff P R i.val j₀.val u).1 hu
      · obtain rfl : i = i' := Fin.ext hiEq.symm
        refine Or.inr ⟨(fun h ↦ by cases h), ?_⟩
        simp only [tdPar, hj'0, ↓reduceDIte]
        have hparEq : (TDTreeNode.ruleStep i ⟨j'.val - 1, by omega⟩ : TDTreeNode P R) = top := by
          simp only [top, hstep]
        exact hparEq ▸ htop
      · obtain rfl : i = i' := Fin.ext hiEq.symm
        left; simp only [top]; congr 1; apply Fin.ext; dsimp only; omega
    · let top : TDTreeNode P R := .ruleStep i j₀
      have htop : .inl (.rAcc i.val (j₀.val + 1)) ∈ tdRawBag P R top := by
        rw [tdRawBag_rAcc_mem_iff]
        exact ⟨i, j₀, rfl, rfl, Or.inr ⟨hjlt, rfl⟩⟩
      refine preconnected_parentGraph_of_top (.base 0) (tdPar P R) (tdRank P R) (tdRank_par_lt P R)
        (tdRawBag P R) (.inl (.rAcc i.val (j₀.val + 1))) top htop fun u hu ↦ ?_
      obtain ⟨i', j', rfl, hiEq, ⟨hj'0, hstep⟩ | ⟨_, hstep⟩⟩ :=
        (tdRawBag_rAcc_mem_iff P R i.val (j₀.val + 1) u).1 hu
      · obtain rfl : i = i' := Fin.ext hiEq.symm
        refine Or.inr ⟨(fun h ↦ by cases h), ?_⟩
        simp only [tdPar, hj'0, ↓reduceDIte]
        have hparEq : (TDTreeNode.ruleStep i ⟨j'.val - 1, by omega⟩ : TDTreeNode P R) = top := by
          simp only [top]; congr 1; apply Fin.ext; dsimp only; omega
        exact hparEq ▸ htop
      · obtain rfl : i = i' := Fin.ext hiEq.symm
        left; simp only [top]; congr 1; exact Fin.ext (by omega)
  · rintro ⟨a, ha⟩; exact (hex ⟨a, ha⟩).elim

private theorem tdRawBag_preconn_ruleAux [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (v : TDVar A m) (idx step : ℕ)
    (hx : ∀ a, v ≠ .inl (.x a)) (hy : ∀ a, v ≠ .inl (.y a))
    (hracc : ∀ a b, v ≠ .inl (.rAcc a b))
    (hnode : ∀ nv, v ≠ .inr nv)
    (htri : ∀ i j, (v = .inl (.nElit i j) ∨ v = .inl (.tAux i j) ∨ v = .inl (.hAux i j)) →
      i = idx ∧ j = step) :
    ((SimpleGraph.parentGraph (tdPar P R)).induce {u | v ∈ tdRawBag P R u}).Preconnected := by
  have hnotXY : ∀ t, v ∉ tdXyBag R t := fun t ↦ tdRawBag_not_mem_xyBag R hx hy
  have hchar : ∀ u, v ∈ tdRawBag P R u →
      ∃ (i : Fin P.rules.length) (j : Fin (P.rules[i.val]'i.isLt).disjuncts.length),
        u = .ruleStep i j ∧ i.val = idx ∧ j.val = step := by
    intro u hu
    cases u with
    | base t =>
      simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu
      split_ifs at hu with ht0
      · simp at hu
      · simp only [Finset.mem_singleton] at hu; exact (hnode _ hu).elim
    | bagStep t j =>
      simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu
      rcases hu with (h1 | h2) | h3
      · split_ifs at h1 with ht0
        · simp at h1
        · simp only [Finset.mem_singleton] at h1; exact (hnode _ h1).elim
      · split_ifs at h2 with hj0
        · simp at h2
        · simp only [Finset.mem_singleton] at h2; exact (hnode _ h2).elim
      · simp only [Finset.mem_singleton] at h3; exact (hnode _ h3).elim
    | childStep t k =>
      simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu
      rcases hu with ((h1 | h2) | h3) | h4
      · split_ifs at h1 with ht0
        · simp at h1
        · simp only [Finset.mem_singleton] at h1; exact (hnode _ h1).elim
      · split_ifs at h2
        · simp at h2
        · simp only [Finset.mem_singleton] at h2; exact (hnode _ h2).elim
        · simp only [Finset.mem_singleton] at h2; exact (hnode _ h2).elim
      · split_ifs at h3
        · simp only [Finset.mem_singleton] at h3; exact (hnode _ h3).elim
        · simp at h3
      · split_ifs at h4
        · simp only [Finset.mem_singleton] at h4; exact (hnode _ h4).elim
        · simp at h4
    | ruleStep i j =>
      simp only [tdRawBag, Finset.mem_union, hnotXY, false_or] at hu
      rcases hu with (h1 | h2) | h3
      · split_ifs at h1
        · simp at h1
        · simp only [Finset.mem_singleton] at h1; exact (hracc _ _ h1).elim
      · split_ifs at h2
        · simp only [Finset.mem_singleton] at h2; exact (hracc _ _ h2).elim
        · simp at h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
        obtain ⟨hi, hj⟩ := htri i.val j.val h3
        exact ⟨i, j, rfl, hi, hj⟩
  by_cases hex : ∃ u, v ∈ tdRawBag P R u
  · obtain ⟨u₀, hu₀⟩ := hex
    obtain ⟨i₀, j₀, rfl, hi₀, hj₀⟩ := hchar u₀ hu₀
    refine preconnected_parentGraph_of_top (.base 0) (tdPar P R) (tdRank P R) (tdRank_par_lt P R)
      (tdRawBag P R) v (.ruleStep i₀ j₀) hu₀ fun u hu ↦ Or.inl ?_
    obtain ⟨i, j, rfl, hi, hj⟩ := hchar u hu
    obtain rfl : i = i₀ := Fin.ext (hi.trans hi₀.symm)
    obtain rfl : j = j₀ := Fin.ext (hj.trans hj₀.symm)
    rfl
  · rintro ⟨a, ha⟩; exact (hex ⟨a, ha⟩).elim

private theorem tdRawBag_preconn_nodeFlag [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (c : Fin (m + 1)) :
    ((SimpleGraph.parentGraph (tdPar P R)).induce
      {u | .inr (.nodeFlag c) ∈ tdRawBag P R u}).Preconnected := by
  have hnotXY : ∀ t, (.inr (.nodeFlag c) : TDVar A m) ∉ tdXyBag R t := fun t ↦
    tdRawBag_not_mem_xyBag R (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  by_cases hex : ∃ u, .inr (.nodeFlag c) ∈ tdRawBag P R u
  · have hcNe : c ≠ 0 := by
      rintro rfl
      obtain ⟨u₀, hu₀⟩ := hex
      cases u₀ with
      | base t =>
        simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu₀
        split_ifs at hu₀ with ht0
        · simp at hu₀
        · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.nodeFlag.injEq] at hu₀
          exact ht0 hu₀.symm
      | bagStep t j =>
        simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu₀
        rcases hu₀ with (h1 | h2) | h3
        · split_ifs at h1 with ht0
          · simp at h1
          · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.nodeFlag.injEq] at h1
            exact ht0 h1.symm
        · split_ifs at h2 <;> simp at h2
        · simp at h3
      | childStep t k =>
        simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu₀
        rcases hu₀ with ((h1 | h2) | h3) | h4
        · split_ifs at h1 with ht0
          · simp at h1
          · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.nodeFlag.injEq] at h1
            exact ht0 h1.symm
        · split_ifs at h2 <;> simp at h2
        · split_ifs at h3 <;> simp at h3
        · split_ifs at h4 with hk
          · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.nodeFlag.injEq] at h4
            have h0mem : (0 : Fin (m + 1)) ∈ R.children t :=
              Finset.mem_toList.1 (h4 ▸ List.getElem_mem hk)
            exact (R.mem_children.1 h0mem).1 rfl
          · simp at h4
      | ruleStep i j =>
        simp only [tdRawBag, Finset.mem_union, hnotXY, false_or] at hu₀
        rcases hu₀ with (h1 | h2) | h3
        · split_ifs at h1 <;> simp at h1
        · split_ifs at h2 <;> simp at h2
        · simp at h3
    let top : TDTreeNode P R := .childStep (R.parent c) (tdChildIdx R c hcNe)
    obtain ⟨hkSpec, hgetSpec⟩ := tdChildIdx_spec R c hcNe
    have htop : .inr (.nodeFlag c) ∈ tdRawBag P R top := by
      have hkSpec' : (tdChildIdx R c hcNe).val < (R.children (R.parent c)).card := by
        simpa using hkSpec
      simp [top, tdRawBag, hkSpec', hgetSpec]
    refine preconnected_parentGraph_of_top (.base 0) (tdPar P R) (tdRank P R) (tdRank_par_lt P R)
      (tdRawBag P R) (.inr (.nodeFlag c)) top htop fun u hu ↦ ?_
    cases u with
    | base t =>
      simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu
      split_ifs at hu with ht0
      · simp at hu
      · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.nodeFlag.injEq] at hu
        subst hu
        exact Or.inr ⟨fun h ↦ hcNe (TDTreeNode.base.inj h), by
          simp only [tdPar, hcNe, ↓reduceDIte]; exact htop⟩
    | bagStep t j =>
      simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu
      rcases hu with (h1 | h2) | h3
      · split_ifs at h1 with ht0
        · simp at h1
        · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.nodeFlag.injEq] at h1
          subst h1
          refine Or.inr ⟨(fun hc ↦ by cases hc), ?_⟩
          simp only [tdPar]; split_ifs <;> simp [tdRawBag, tdNodeFlagSet, hcNe]
      · split_ifs at h2 <;> simp at h2
      · simp at h3
    | childStep t k =>
      simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu
      rcases hu with ((h1 | h2) | h3) | h4
      · split_ifs at h1 with ht0
        · simp at h1
        · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.nodeFlag.injEq] at h1
          subst h1
          refine Or.inr ⟨(fun hc ↦ by cases hc), ?_⟩
          simp only [tdPar]; split_ifs <;> simp [tdRawBag, tdNodeFlagSet, hcNe]
      · split_ifs at h2 <;> simp at h2
      · split_ifs at h3 <;> simp at h3
      · split_ifs at h4 with hk
        · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.nodeFlag.injEq] at h4
          have hcChild : c ∈ R.children t := Finset.mem_toList.1 (h4 ▸ List.getElem_mem hk)
          have htPar : R.parent c = t := (R.mem_children.1 hcChild).2
          subst htPar
          have hNodup : (R.children (R.parent c)).toList.Nodup := Finset.nodup_toList _
          have hkEq : k.val = (tdChildIdx R c hcNe).val := by
            have hEq : (⟨k.val, hk⟩ : Fin (R.children (R.parent c)).toList.length) =
                ⟨(tdChildIdx R c hcNe).val, hkSpec⟩ :=
              List.nodup_iff_injective_getElem.1 hNodup (h4.symm.trans hgetSpec.symm)
            exact Fin.mk.inj hEq
          exact Or.inl (by simp only [top]; congr 1; exact Fin.ext hkEq)
        · simp at h4
    | ruleStep i j =>
      simp only [tdRawBag, Finset.mem_union, hnotXY, false_or] at hu
      rcases hu with (h1 | h2) | h3
      · split_ifs at h1 <;> simp at h1
      · split_ifs at h2 <;> simp at h2
      · simp at h3
  · rintro ⟨a, ha⟩; exact (hex ⟨a, ha⟩).elim

private theorem tdRawBag_preconn_bagAcc [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (t : Fin (m + 1)) (step : ℕ) :
    ((SimpleGraph.parentGraph (tdPar P R)).induce
      {u | .inr (.bagAcc t step) ∈ tdRawBag P R u}).Preconnected := by
  have hnotXY : ∀ s, (.inr (.bagAcc t step) : TDVar A m) ∉ tdXyBag R s := fun s ↦
    tdRawBag_not_mem_xyBag R (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  by_cases hex : ∃ u, .inr (.bagAcc t step) ∈ tdRawBag P R u
  · obtain ⟨u₀, hu₀⟩ := hex
    have hBounds : 1 ≤ step ∧ step ≤ (R.bag t).toList.length := by
      cases u₀ with
      | base t' =>
        simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu₀
        split_ifs at hu₀ <;> simp at hu₀
      | bagStep t' j =>
        simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu₀
        rcases hu₀ with (h1 | h2) | h3
        · split_ifs at h1 <;> simp at h1
        · split_ifs at h2 with hj0
          · simp at h2
          · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.bagAcc.injEq] at h2
            obtain rfl := h2.1; have := j.isLt; omega
        · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.bagAcc.injEq] at h3
          obtain rfl := h3.1; have := j.isLt; omega
      | childStep t' k =>
        simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu₀
        rcases hu₀ with ((h1 | h2) | h3) | h4
        · split_ifs at h1 <;> simp at h1
        · split_ifs at h2 with hk0 hbl0
          · simp at h2
          · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.bagAcc.injEq] at h2
            obtain rfl := h2.1; omega
          · simp at h2
        · split_ifs at h3 <;> simp at h3
        · split_ifs at h4 <;> simp at h4
      | ruleStep i j =>
        simp only [tdRawBag, Finset.mem_union, hnotXY, false_or] at hu₀
        rcases hu₀ with (h1 | h2) | h3
        · split_ifs at h1 <;> simp at h1
        · split_ifs at h2 <;> simp at h2
        · simp at h3
    let top : TDTreeNode P R := .bagStep t ⟨step - 1, by omega⟩
    have htop : .inr (.bagAcc t step) ∈ tdRawBag P R top := by
      have hs : step - 1 + 1 = step := by omega
      simp [top, tdRawBag, hs]
    refine preconnected_parentGraph_of_top (.base 0) (tdPar P R) (tdRank P R) (tdRank_par_lt P R)
      (tdRawBag P R) (.inr (.bagAcc t step)) top htop fun u hu ↦ ?_
    cases u with
    | base t' =>
      simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu
      split_ifs at hu <;> simp at hu
    | bagStep t' j =>
      simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu
      rcases hu with (h1 | h2) | h3
      · split_ifs at h1 <;> simp at h1
      · split_ifs at h2 with hj0
        · simp at h2
        · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.bagAcc.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          refine Or.inr ⟨(fun hc ↦ by cases hc), ?_⟩
          simp only [tdPar, hj0, ↓reduceDIte]
          exact htop
      · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.bagAcc.injEq] at h3
        obtain ⟨rfl, hstep⟩ := h3
        left; simp only [top]; congr 1; apply Fin.ext; dsimp only; omega
    | childStep t' k =>
      simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu
      rcases hu with ((h1 | h2) | h3) | h4
      · split_ifs at h1 <;> simp at h1
      · split_ifs at h2 with hk0 hbl0
        · simp at h2
        · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.bagAcc.injEq] at h2
          obtain ⟨rfl, hstep⟩ := h2
          refine Or.inr ⟨(fun hc ↦ by cases hc), ?_⟩
          simp only [tdPar, hk0, hbl0, ↓reduceDIte]
          have hparEq : (TDTreeNode.bagStep t ⟨(R.bag t).toList.length - 1, by omega⟩ :
              TDTreeNode P R) = top := by simp only [top, hstep]
          exact hparEq ▸ htop
        · simp at h2
      · split_ifs at h3 <;> simp at h3
      · split_ifs at h4 <;> simp at h4
    | ruleStep i j =>
      simp only [tdRawBag, Finset.mem_union, hnotXY, false_or] at hu
      rcases hu with (h1 | h2) | h3
      · split_ifs at h1 <;> simp at h1
      · split_ifs at h2 <;> simp at h2
      · simp at h3
  · rintro ⟨a, ha⟩; exact (hex ⟨a, ha⟩).elim

private theorem tdRawBag_preconn_childAcc [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (t : Fin (m + 1)) (step : ℕ) :
    ((SimpleGraph.parentGraph (tdPar P R)).induce
      {u | .inr (.childAcc t step) ∈ tdRawBag P R u}).Preconnected := by
  have hnotXY : ∀ s, (.inr (.childAcc t step) : TDVar A m) ∉ tdXyBag R s := fun s ↦
    tdRawBag_not_mem_xyBag R (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  by_cases hex : ∃ u, .inr (.childAcc t step) ∈ tdRawBag P R u
  · obtain ⟨u₀, hu₀⟩ := hex
    have hBounds : 1 ≤ step ∧ step < (R.children t).toList.length := by
      cases u₀ with
      | base t' =>
        simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu₀
        split_ifs at hu₀ <;> simp at hu₀
      | bagStep t' j =>
        simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu₀
        rcases hu₀ with (h1 | h2) | h3
        · split_ifs at h1 <;> simp at h1
        · split_ifs at h2 <;> simp at h2
        · simp at h3
      | childStep t' k =>
        simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu₀
        rcases hu₀ with ((h1 | h2) | h3) | h4
        · split_ifs at h1 <;> simp at h1
        · split_ifs at h2 with hk0 hbl0
          · simp at h2
          · simp at h2
          · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.childAcc.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2; have := k.isLt; omega
        · split_ifs at h3 with hklt
          · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.childAcc.injEq] at h3
            obtain ⟨rfl, hstep⟩ := h3; omega
          · simp at h3
        · split_ifs at h4 <;> simp at h4
      | ruleStep i j =>
        simp only [tdRawBag, Finset.mem_union, hnotXY, false_or] at hu₀
        rcases hu₀ with (h1 | h2) | h3
        · split_ifs at h1 <;> simp at h1
        · split_ifs at h2 <;> simp at h2
        · simp at h3
    let top : TDTreeNode P R := .childStep t ⟨step - 1, by omega⟩
    have htop : .inr (.childAcc t step) ∈ tdRawBag P R top := by
      have hlt : step < (R.children t).card := by simpa using hBounds.2
      have hs : step - 1 + 1 = step := by omega
      simp [top, tdRawBag, hlt, hs]
    refine preconnected_parentGraph_of_top (.base 0) (tdPar P R) (tdRank P R) (tdRank_par_lt P R)
      (tdRawBag P R) (.inr (.childAcc t step)) top htop fun u hu ↦ ?_
    cases u with
    | base t' =>
      simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu
      split_ifs at hu <;> simp at hu
    | bagStep t' j =>
      simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu
      rcases hu with (h1 | h2) | h3
      · split_ifs at h1 <;> simp at h1
      · split_ifs at h2 <;> simp at h2
      · simp at h3
    | childStep t' k =>
      simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or] at hu
      rcases hu with ((h1 | h2) | h3) | h4
      · split_ifs at h1 <;> simp at h1
      · split_ifs at h2 with hk0 hbl0
        · simp at h2
        · simp at h2
        · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.childAcc.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          refine Or.inr ⟨(fun hc ↦ by cases hc), ?_⟩
          simp only [tdPar, hk0, ↓reduceDIte]
          exact htop
      · split_ifs at h3 with hklt
        · simp only [Finset.mem_singleton, Sum.inr.injEq, TDNodeVar.childAcc.injEq] at h3
          obtain ⟨rfl, hstep⟩ := h3
          left; simp only [top]; congr 1; apply Fin.ext; dsimp only; omega
        · simp at h3
      · split_ifs at h4 <;> simp at h4
    | ruleStep i j =>
      simp only [tdRawBag, Finset.mem_union, hnotXY, false_or] at hu
      rcases hu with (h1 | h2) | h3
      · split_ifs at h1 <;> simp at h1
      · split_ifs at h2 <;> simp at h2
      · simp at h3
  · rintro ⟨a, ha⟩; exact (hex ⟨a, ha⟩).elim

private theorem tdRawBag_not_mem_other [DecidableEq A] (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) (v : TDVar A m)
    (hx : ∀ a, v ≠ .inl (.x a)) (hy : ∀ a, v ≠ .inl (.y a))
    (hracc : ∀ i j, v ≠ .inl (.rAcc i j)) (hnelit : ∀ i j, v ≠ .inl (.nElit i j))
    (htaux : ∀ i j, v ≠ .inl (.tAux i j)) (hhaux : ∀ i j, v ≠ .inl (.hAux i j))
    (hnode : ∀ nv, v ≠ .inr nv) (u : TDTreeNode P R) : v ∉ tdRawBag P R u := by
  have hnotXY : ∀ t, v ∉ tdXyBag R t := fun t ↦ tdRawBag_not_mem_xyBag R hx hy
  cases u with
  | base t =>
    simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or]
    split_ifs <;> simp [hnode]
  | bagStep t j =>
    simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or]
    split_ifs <;> simp [hnode]
  | childStep t k =>
    simp only [tdRawBag, tdNodeFlagSet, Finset.mem_union, hnotXY, false_or]
    split_ifs <;> simp [hnode]
  | ruleStep i j =>
    simp only [tdRawBag, Finset.mem_union, hnotXY, false_or]
    split_ifs <;> simp [hracc, hnelit, htaux, hhaux]

/-- **Treewidth Preservation Theorem** (Section 3.2, lines 1090–1147): for any finite ELP `P` and
any rooted tree decomposition `R` of `primalGraph P`, the rule graph of the tree-decomposition
`B_red` rule has treewidth at most `2 * R.width + 6`. -/
theorem bRedTreeDecompRule_treewidth_le (e : Fin n ≃ A) (ctx : RedCtx A) (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) :
    (ruleGraph (bRedTreeDecompRule e ctx P R)).treewidth ≤ 2 * R.width + 6 := by
  classical
  let rule := bRedTreeDecompRule e ctx P R
  have _ : Finite { v : TDVar A m // v ∈ rule.vars } := ruleGraph_finite rule
  have _ : Fintype (TDTreeNode P R) := Fintype.ofEquiv _ (tdTreeNodeEquiv P R).symm
  have hparRoot : tdPar P R (.base 0) = .base 0 := by simp [tdPar]
  have hRawPreconn : ∀ v : TDVar A m,
      ((SimpleGraph.parentGraph (tdPar P R)).induce {u | v ∈ tdRawBag P R u}).Preconnected := by
    intro v
    cases v with
    | inl rv =>
      cases rv with
      | x a => exact tdRawBag_preconn_xy P R (.inl (.x a)) a fun u ↦ (tdRawBag_xy_iff P R a u).1
      | y a => exact tdRawBag_preconn_xy P R (.inl (.y a)) a fun u ↦ (tdRawBag_xy_iff P R a u).2
      | rAcc idx step => exact tdRawBag_preconn_rAcc P R idx step
      | nElit idx step =>
        exact tdRawBag_preconn_ruleAux P R _ idx step (fun _ h ↦ by cases h)
          (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h)
          (fun _ _ h ↦ by rcases h with h | h | h <;> cases h; exact ⟨rfl, rfl⟩)
      | tAux idx step =>
        exact tdRawBag_preconn_ruleAux P R _ idx step (fun _ h ↦ by cases h)
          (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h)
          (fun _ _ h ↦ by rcases h with h | h | h <;> cases h; exact ⟨rfl, rfl⟩)
      | hAux idx step =>
        exact tdRawBag_preconn_ruleAux P R _ idx step (fun _ h ↦ by cases h)
          (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h)
          (fun _ _ h ↦ by rcases h with h | h | h <;> cases h; exact ⟨rfl, rfl⟩)
      | atomArg =>
        rintro ⟨a, ha⟩
        exact (tdRawBag_not_mem_other P R _ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
          (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
          (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h) a ha).elim
      | litArg =>
        rintro ⟨a, ha⟩
        exact (tdRawBag_not_mem_other P R _ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
          (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
          (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h) a ha).elim
      | ssN _ =>
        rintro ⟨a, ha⟩
        exact (tdRawBag_not_mem_other P R _ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
          (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
          (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h) a ha).elim
      | c3N _ =>
        rintro ⟨a, ha⟩
        exact (tdRawBag_not_mem_other P R _ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
          (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
          (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h) a ha).elim
      | c3X _ =>
        rintro ⟨a, ha⟩
        exact (tdRawBag_not_mem_other P R _ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
          (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
          (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h) a ha).elim
    | inr nv =>
      cases nv with
      | nodeFlag c => exact tdRawBag_preconn_nodeFlag P R c
      | bagAcc t step => exact tdRawBag_preconn_bagAcc P R t step
      | childAcc t step => exact tdRawBag_preconn_childAcc P R t step
  let D : (ruleGraph rule).TreeDecomposition (TDTreeNode P R) :=
    { tree := SimpleGraph.parentGraph (tdPar P R)
      isTree := isTree_parentGraph_of_rank (.base 0) (tdPar P R) (tdRank P R) hparRoot
        (tdRank_par_lt P R)
      bag := fun u ↦ (tdRawBag P R u).subtype (· ∈ rule.vars)
      exists_mem_bag := fun ⟨v, hv⟩ ↦ by
        obtain ⟨a, ha, hva⟩ := (ngRule_mem_vars_iff rule v).1 hv
        obtain ⟨u, hu⟩ := tdAtomCovered e ctx P R ha
        exact ⟨u, Finset.mem_subtype.2 (hu v hva)⟩
      exists_adj_mem_bag := fun v₁ v₂ hadj ↦ by
        obtain ⟨_, a, ha, hv₁, hv₂⟩ := (ruleGraph_adj_iff rule v₁ v₂).1 hadj
        obtain ⟨u, hu⟩ := tdAtomCovered e ctx P R ha
        exact ⟨u, Finset.mem_subtype.2 (hu v₁.1 hv₁), Finset.mem_subtype.2 (hu v₂.1 hv₂)⟩
      preconnected_bag := fun v ↦ by
        have hEq : { u | v ∈ (tdRawBag P R u).subtype (· ∈ rule.vars) } =
            { u | v.1 ∈ tdRawBag P R u } := by ext u; simp
        rw [hEq]
        exact hRawPreconn v.1 }
  have hWidth : D.width ≤ 2 * R.width + 6 := by
    rw [SimpleGraph.TreeDecomposition.width_le_iff]
    intro u
    have hcard : (D.bag u).card ≤ (tdRawBag P R u).card := by
      change ((tdRawBag P R u).subtype (· ∈ rule.vars)).card ≤ (tdRawBag P R u).card
      rw [Finset.card_subtype]
      exact Finset.card_filter_le _ _
    have := tdRawBag_card_le P R u
    omega
  exact (SimpleGraph.treewidth_le_width D).trans hWidth

/-- **Optimal Treewidth Preservation Corollary** (Section 3.2, lines 1096–1147): every finite ELP
`P` admits a rooted tree decomposition `R` of `primalGraph P` such that the tree-decomposition
`B_red` rule has treewidth at most `2 * (primalGraph P).treewidth + 6`. -/
theorem exists_bRedTreeDecompRule_treewidth_le [Finite A]
    (e : Fin n ≃ A) (ctx : RedCtx A) (P : ELP A) :
    ∃ (m : ℕ) (R : (primalGraph P).RootedTreeDecomposition m),
      (ruleGraph (bRedTreeDecompRule e ctx P R)).treewidth ≤
        2 * (primalGraph P).treewidth + 6 := by
  obtain ⟨m, R, hR⟩ := SimpleGraph.treewidth_le_iff_exists_rooted.1
    (le_refl (primalGraph P).treewidth)
  refine ⟨m, R, (bRedTreeDecompRule_treewidth_le e ctx P R).trans ?_⟩
  omega

end TreewidthUpper

end Papers.arxiv_2001_01089
