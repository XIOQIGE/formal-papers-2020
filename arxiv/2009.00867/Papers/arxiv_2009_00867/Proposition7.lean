module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Tchoupé Tchendji, Milliam Maxime
   Zekeng Ndadji, "Tree Automata for Extracting Consensus from Partial Replicas of a Structured
   Document", arXiv:2009.00867, https://arxiv.org/abs/2009.00867, DOI:
   https://doi.org/10.4236/jsea.2017.105025. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_00867.KAryConsensus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.FinCases

/-!
# Proposition 7: Consensus Language Characterization and Sharp Repair

Formalizes Proposition 7 (Equations (5), (6), and (7)) from Section 3.2.2 of *Tree Automata for
Extracting Consensus from Partial Replicas of a Structured Document* (`arXiv:2009.00867`,
`paper.md:368-396`):

- **Productivity and acyclicity**: `ExitTreeAutomaton.IsProductive`, `ExitTreeAutomaton.IsAcyclic`,
  `kAryConsensusAuto_isAcyclic`, and `kAryConsensusAuto_nonempty_of_acyclic`.
- **Valid parts of Proposition 7**:
  - `proposition7_eq6` (Equation (6), `paper.md:384`): every accepted consensus tree is compatible
    (`TreeCompat`) with some tree from each component automaton (for consensus-well-formed
    productive automata).
  - `proposition7_eq7_subset` (Equation (7) `⊆`, `paper.md:392`): every accepted consensus tree
    belongs to `consensusPool A q` (for strictly well-formed productive automata).
  - `proposition7_prefix_free` (Proposition 7 (ii), `paper.md:372, 396`): no strict prefix of an
    accepted consensus tree is accepted (for consensus-well-formed top-down deterministic automata).
  - `proposition7_forward` (Equation (5) `⇒`, `paper.md:370-373`).
- **Sharp repair of Proposition 7 and Equation (7)**:
  - `proposition7_exists_ge_of_pool`: for acyclic productive well-formed automata, every tree in
    `consensusPool A q` is a prefix of some accepted consensus tree.
  - `proposition7_maximal_consensus_iff`: for acyclic, productive, top-down deterministic,
    well-formed automata, `ℒ(⊗ A, q)` equals the exact set of `TreePrefix`-maximal elements of
    `consensusPool A q`.
  - `proposition7_singleton_eq7`: exact Equation (7) holds when each component accepts a unique
    tree.
- **Joint non-vacuity**: `proposition7_nonvacuity_witness` exhibits concrete multi-sort,
  multi-production automata satisfying all hypotheses simultaneously and demonstrating sleep-merge
  and strict pruning of non-maximal pool elements.
-/

public section

namespace Papers.arxiv_2009_00867

universe u v

/-! ### Productivity, Acyclicity, and Consensus Pool -/

/-- An exit tree automaton is productive (trim) if every state accepts at least one tree. -/
public def ExitTreeAutomaton.IsProductive {S : Type u} {Q : Type v}
    (A : ExitTreeAutomaton S Q) : Prop :=
  ∀ q : Q, ∃ t : LTree (ExtProd S), A.Accepts q t

/-- Characterization of `ExitTreeAutomaton.IsProductive`. -/
public theorem ExitTreeAutomaton.isProductive_iff {S : Type u} {Q : Type v}
    (A : ExitTreeAutomaton S Q) :
    A.IsProductive ↔ ∀ q : Q, ∃ t : LTree (ExtProd S), A.Accepts q t := Iff.rfl

/-- An exit tree automaton is acyclic if its states admit a strictly decreasing rank along every
transition. -/
public def ExitTreeAutomaton.IsAcyclic {S : Type u} {Q : Type v}
    (A : ExitTreeAutomaton S Q) : Prop :=
  ∃ rank : Q → ℕ, ∀ q e qs, A.trans q e qs → ∀ r ∈ qs, rank r < rank q

/-- Characterization of `ExitTreeAutomaton.IsAcyclic`. -/
public theorem ExitTreeAutomaton.isAcyclic_iff {S : Type u} {Q : Type v}
    (A : ExitTreeAutomaton S Q) :
    A.IsAcyclic ↔ ∃ rank : Q → ℕ, ∀ q e qs, A.trans q e qs → ∀ r ∈ qs, rank r < rank q := Iff.rfl

/-- The pool of `k`-ary tree consensuses `⨂_{i=1}^k t_i` where `t_i ∈ ℒ(𝒜^{(i)}, q_i)`
(right-hand side of Equation (7), `paper.md:392`). -/
public def consensusPool {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    (A : ∀ i, ExitTreeAutomaton S (Q i)) (q : ∀ i, Q i) : Set (LTree (ExtProd S)) :=
  { t | ∃ ts : Fin k → LTree (ExtProd S),
      (∀ i, (A i).Accepts (q i) (ts i)) ∧ t = kAryTreeConsensus ((A 0).typeState (q 0)) ts }

/-- Membership characterization of `consensusPool`. -/
public theorem mem_consensusPool_iff {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    (A : ∀ i, ExitTreeAutomaton S (Q i)) (q : ∀ i, Q i) (t : LTree (ExtProd S)) :
    t ∈ consensusPool A q ↔
      ∃ ts : Fin k → LTree (ExtProd S),
        (∀ i, (A i).Accepts (q i) (ts i)) ∧ t = kAryTreeConsensus ((A 0).typeState (q 0)) ts :=
  Iff.rfl

/-! ### Valid Parts of Proposition 7 (`paper.md:368-396`) -/

private theorem isWellTypedExtTree_prod_children {S : Type u} {x : S} {p : Production S}
    {cs : List (LTree (ExtProd S))} (h : IsWellTypedExtTree x (.node (.prod p) cs)) :
    List.Forall₂ IsWellTypedExtTree p.rhs cs := by
  cases h with
  | prod hcs => exact hcs

/-- **Equation (6)** (`paper.md:384`): every tree `t` accepted by `kAryConsensusAuto A` from `q`
is conflict-free (`TreeCompat`) with some tree `t_i` accepted by each component automaton `A i`
from `q i`. Proven via the cut-and-splice argument of `paper.md:376-386`. -/
public theorem proposition7_eq6 {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    {A : ∀ i, ExitTreeAutomaton S (Q i)}
    (hA : ∀ i, (A i).IsConsensusWellFormed) (hprod : ∀ i, (A i).IsProductive)
    {q : ∀ i, Q i} {t : LTree (ExtProd S)}
    (hacc : (kAryConsensusAuto A).Accepts q t) :
    ∀ i : Fin k, ∃ tᵢ : LTree (ExtProd S), (A i).Accepts (q i) tᵢ ∧ TreeCompat tᵢ t := by
  intro i
  induction t using LTree.recOn' generalizing q with
  | hnode e cs ih =>
    cases hacc with
    | @node _ _ qs _ ht hcs =>
      have hwt_t := kAryConsensusAuto_accepts_wellTyped hA (.node ht hcs)
      rw [kAryConsensusAuto_trans_iff] at ht
      rcases ht with ⟨hsame, ⟨_, rfl, rfl⟩ | ⟨_, _, hcomp⟩⟩
      · cases hcs
        obtain ⟨tᵢ, haccᵢ⟩ := hprod i (q i)
        have hwtᵢ := (hA i).accepts_wellTyped haccᵢ
        have hroot : tᵢ.root.typeNode = (A 0).typeState (q 0) :=
          hwtᵢ.root_typeNode.trans ((allSameType_iff A q).mp hsame i 0)
        exact ⟨tᵢ, haccᵢ, TreeCompat.bud_right hroot⟩
      · rcases hcomp i with ⟨hexi, _⟩ | ⟨_, htri⟩
        · refine ⟨budTree ((A i).typeState (q i)),
            ((hA i).accepts_exit_iff hexi _).mpr rfl, ?_⟩
          exact TreeCompat.bud_left
            (hwt_t.root_typeNode.trans ((allSameType_iff A q).mp hsame 0 i))
        · have hlen := hcs.length_eq
          have hchild : ∀ m : Fin cs.length,
              ∃ cᵢ : LTree (ExtProd S),
                (A i).Accepts ((qs[m.val]'(by omega)) i) cᵢ ∧ TreeCompat cᵢ cs[m.val] := by
            intro m
            exact ih cs[m.val] (List.getElem_mem m.isLt)
              ((List.forall₂_iff_get.mp hcs).2 m.val (by omega) m.isLt)
          choose cᵢ hcᵢ_acc hcᵢ_compat using hchild
          let csᵢ : List (LTree (ExtProd S)) := (List.finRange cs.length).map cᵢ
          have haccᵢ : (A i).Accepts (q i) (.node e csᵢ) := by
            refine .node htri (List.forall₂_of_length_eq_of_get (by simp [csᵢ, hlen]) ?_)
            intro j hj₁ hj₂
            have hj_cs : j < cs.length := by simpa [csᵢ] using hj₂
            simp only [List.get_eq_getElem, List.getElem_map, csᵢ, List.getElem_finRange,
              Fin.cast_mk]
            exact hcᵢ_acc ⟨j, hj_cs⟩
          refine ⟨.node e csᵢ, haccᵢ, ?_⟩
          cases e with
          | bud x =>
            have hqs_nil : qs.length = 0 := by
              have hrhs := ((hA i).trans_typed (q i) (.bud x) _ htri).2
              have := congrArg List.length hrhs
              simpa using this
            have hcs_nil : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hcs_nil
            have hcsᵢ_nil : csᵢ = [] := rfl
            rw [hcsᵢ_nil]
            exact TreeCompat.bud_left rfl
          | prod p =>
            have hcsᵢ_wt := isWellTypedExtTree_prod_children ((hA i).accepts_wellTyped haccᵢ)
            have hcs_wt := isWellTypedExtTree_prod_children hwt_t
            refine (treeCompat_prod_iff hcsᵢ_wt hcs_wt).mpr fun j hj₁ hj₂ ↦ ?_
            simp only [csᵢ, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
            exact hcᵢ_compat ⟨j, hj₂⟩

/-- **Equation (7) (`⊆`)** (`paper.md:392`): for strictly well-formed productive input automata,
every tree accepted by `kAryConsensusAuto A` from `q` is the `k`-ary tree consensus of some family
of trees accepted by the component automata. -/
public theorem proposition7_eq7_subset {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    {A : ∀ i, ExitTreeAutomaton S (Q i)}
    (hA : ∀ i, (A i).IsWellFormed) (hprod : ∀ i, (A i).IsProductive)
    {q : ∀ i, Q i} {t : LTree (ExtProd S)}
    (hacc : (kAryConsensusAuto A).Accepts q t) :
    t ∈ consensusPool A q := by
  have hAc : ∀ i, (A i).IsConsensusWellFormed := fun i ↦ (hA i).toConsensus
  induction t using LTree.recOn' generalizing q with
  | hnode e cs ih =>
    cases hacc with
    | @node _ _ qs _ ht hcs =>
      have ⟨_, hrhs, _⟩ := kAryConsensusAuto_trans_typed hAc ht
      rw [kAryConsensusAuto_trans_iff] at ht
      rcases ht with ⟨hsame, ⟨hall_exit | hconf, rfl, rfl⟩ | ⟨⟨i₀, hi₀⟩, _, hcomp⟩⟩
      · cases hcs
        refine ⟨fun i ↦ budTree ((A i).typeState (q i)),
          fun i ↦ ((hAc i).accepts_exit_iff (hall_exit i) _).mpr rfl, ?_⟩
        exact (kAryTreeConsensus_all_bud _ _ fun i ↦ rfl).symm
      · cases hcs
        choose ts hts_acc using fun i ↦ hprod i (q i)
        refine ⟨ts, hts_acc, ?_⟩
        rcases (jointConflict_iff A q).mp hconf with ⟨⟨i₁, i₂, hne, hi₁, hi₂⟩, hno_common⟩
        have hroot_prod : ∀ i, (A i).exit (q i) = false →
            ∃ p : Production S, (ts i).root = .prod p := by
          intro i hex
          cases hti : ts i with
          | node a ch =>
            have hacc' := hts_acc i
            rw [hti] at hacc'
            cases hacc' with
            | node htr _ =>
              obtain ⟨p, rfl⟩ := (hA i).nonExit_prod (q i) hex a _ htr
              exact ⟨p, rfl⟩
        obtain ⟨p₁, hp₁⟩ := hroot_prod i₁ hi₁
        have hex_diff : ∃ j : Fin k, ∃ p₂ : Production S,
            (ts j).root = .prod p₂ ∧ p₁ ≠ p₂ := by
          by_contra hnone
          push Not at hnone
          refine hno_common ⟨.prod p₁, p₁.rhs.length, fun i hex ↦ ?_⟩
          obtain ⟨pᵢ, hpᵢ⟩ := hroot_prod i hex
          have hEq : p₁ = pᵢ := hnone i pᵢ hpᵢ
          subst hEq
          cases hti : ts i with
          | node a ch =>
            rw [hti, LTree.root_node] at hpᵢ
            subst hpᵢ
            have hacc' := hts_acc i
            rw [hti] at hacc'
            cases hacc' with
            | node htr _ =>
              have hr := ((hA i).trans_typed (q i) (.prod p₁) _ htr).2
              exact ⟨_, htr, by simpa using congrArg List.length hr⟩
        obtain ⟨j, p₂, hp₂, hpne⟩ := hex_diff
        exact (kAryTreeConsensus_conflict _ ts hp₁ hp₂ hpne).symm
      · have htr₀ : (A i₀).trans (q i₀) e (qs.map fun r ↦ r i₀) := by
          rcases hcomp i₀ with ⟨hT, _⟩ | ⟨_, htr⟩
          · rw [hi₀] at hT; cases hT
          · exact htr
        obtain ⟨p, rfl⟩ := (hA i₀).nonExit_prod (q i₀) hi₀ e _ htr₀
        have hlen_qs : qs.length = p.rhs.length := by
          simpa using congrArg List.length hrhs
        have hlen_cs : cs.length = p.rhs.length := hcs.length_eq.symm.trans hlen_qs
        have hchild : ∀ m : Fin p.rhs.length,
            ∃ c_ts : Fin k → LTree (ExtProd S),
              (∀ i, (A i).Accepts ((qs[m.val]'(by omega)) i) (c_ts i)) ∧
              cs[m.val]'(by omega) = kAryTreeConsensus p.rhs[m.val] c_ts := by
          intro m
          have hm_qs : m.val < qs.length := by omega
          have hm_cs : m.val < cs.length := by omega
          have hty_m : (A 0).typeState (qs[m.val] 0) = p.rhs[m.val] := by
            have := congrArg (fun l ↦ l[m.val]?) hrhs
            simp only [ExtProd.rhs_prod, List.getElem?_map, List.getElem?_eq_getElem hm_qs,
              Option.map_some, List.getElem?_eq_getElem m.isLt] at this
            exact Option.some.inj this
          obtain ⟨c_ts, hc_acc, hc_eq⟩ := ih cs[m.val] (List.getElem_mem hm_cs)
            ((List.forall₂_iff_get.mp hcs).2 m.val hm_qs hm_cs)
          exact ⟨c_ts, hc_acc, hty_m ▸ hc_eq⟩
        choose c_ts hc_acc hc_eq using hchild
        let ts : Fin k → LTree (ExtProd S) := fun i ↦
          if (A i).exit (q i) = true then
            budTree ((A i).typeState (q i))
          else
            .node (.prod p) ((List.finRange p.rhs.length).map fun m ↦ c_ts m i)
        have hts_acc : ∀ i, (A i).Accepts (q i) (ts i) := by
          intro i
          dsimp only [ts]
          split_ifs with hexi
          · exact ((hAc i).accepts_exit_iff hexi _).mpr rfl
          · have htri : (A i).trans (q i) (.prod p) (qs.map fun r ↦ r i) := by
              rcases hcomp i with ⟨hT, _⟩ | ⟨_, htr⟩
              · exact absurd hT hexi
              · exact htr
            refine .node htri (List.forall₂_of_length_eq_of_get (by simp [hlen_qs]) ?_)
            intro j hj₁ hj₂
            have hj_rhs : j < p.rhs.length := by simpa using hj₂
            simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
            exact hc_acc ⟨j, hj_rhs⟩ i
        have hex_p : ∃ i : Fin k, (ts i).root = .prod p := by
          refine ⟨i₀, ?_⟩
          simp [ts, hi₀]
        have hall_p : ∀ i : Fin k, (ts i).root = .prod p ∨ (ts i).root.isBud = true := by
          intro i
          dsimp only [ts]
          split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hcf : ∀ (m : Fin p.rhs.length), childFamily p ts m = c_ts m := by
          intro m
          funext i
          by_cases hexi : (A i).exit (q i) = true
          · have hti : ts i = budTree ((A i).typeState (q i)) := by simp [ts, hexi]
            rw [childFamily_budTree p ts m hti]
            have hsleep : qs.map (fun r ↦ r i) = p.rhs.map (A i).sleepState := by
              rcases hcomp i with ⟨_, hs⟩ | ⟨hF, _⟩
              · exact hs
              · rw [hexi] at hF; cases hF
            have hqmi : (qs[m.val]'(by omega)) i = (A i).sleepState p.rhs[m.val] := by
              have := congrArg (fun l ↦ l[m.val]?) hsleep
              simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : m.val < qs.length),
                Option.map_some, List.getElem?_eq_getElem m.isLt] at this
              exact Option.some.inj this
            have hacc_m := hc_acc m i
            rw [hqmi] at hacc_m
            have hbud_m := ((hAc i).accepts_exit_iff ((hAc i).sleep_exit p.rhs[m.val]) _).mp hacc_m
            rw [(hAc i).sleep_type] at hbud_m
            exact hbud_m.symm
          · have hti : ts i = .node (.prod p)
                ((List.finRange p.rhs.length).map fun m ↦ c_ts m i) := by simp [ts, hexi]
            rw [childFamily_prod p ts m hti]
            simp
        refine ⟨ts, hts_acc, ?_⟩
        rw [kAryTreeConsensus_agree _ ts hex_p hall_p]
        congr 1
        refine List.ext_getElem (by simp [hlen_cs]) fun j hj₁ hj₂ ↦ ?_
        have hj_rhs : j < p.rhs.length := by omega
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, hcf ⟨j, hj_rhs⟩]
        exact hc_eq ⟨j, hj_rhs⟩

/-- Prefix-uniqueness helper for `proposition7_prefix_free`: in a top-down deterministic consensus
automaton, if two accepted trees satisfy `TreePrefix t₁ t₂`, they are equal. -/
public theorem kAryConsensusAuto_eq_of_treePrefix {S : Type u} {k : ℕ} [NeZero k]
    {Q : Fin k → Type v} {A : ∀ i, ExitTreeAutomaton S (Q i)}
    (hA : ∀ i, (A i).IsConsensusWellFormed)
    (hdet : ∀ i, (A i).toTreeAutomaton.IsTopDownDet)
    {q : ∀ i, Q i} {t₁ t₂ : LTree (ExtProd S)}
    (h₁ : (kAryConsensusAuto A).Accepts q t₁) (h₂ : (kAryConsensusAuto A).Accepts q t₂)
    (hpref : TreePrefix t₁ t₂) :
    t₁ = t₂ := by
  have hdetK := (TreeAutomaton.isTopDownDet_iff _).mp (kAryConsensusAuto_isTopDownDet hdet)
  induction t₁ using LTree.recOn' generalizing q t₂ with
  | hnode e₁ cs₁ ih =>
    cases h₁ with
    | @node _ _ qs₁ _ ht₁ hcs₁ =>
      cases h₂ with
      | @node _ e₂ qs₂ cs₂ ht₂ hcs₂ =>
        cases hpref with
        | bud hroot =>
          have ⟨htype₁, _, _⟩ := kAryConsensusAuto_trans_typed hA ht₁
          have ⟨he₂, hqs₂⟩ := kAryConsensusAuto_bud_exclusive hA ht₁ ht₂ rfl
          subst hqs₂
          cases hcs₂
          simp only [ExtProd.typeNode_bud] at htype₁
          rw [he₂, ← htype₁]
        | @prod p _ _ hchild =>
          have hqs_eq := hdetK q (.prod p) qs₁ qs₂ ht₁ ht₂
          subst hqs_eq
          congr 1
          refine List.ext_getElem hchild.length_eq fun i hi₁ hi₂ ↦ ?_
          have hi_qs : i < qs₁.length := hcs₁.length_eq ▸ hi₁
          exact ih cs₁[i] (List.getElem_mem hi₁)
            ((List.forall₂_iff_get.mp hcs₁).2 i hi_qs hi₁)
            ((List.forall₂_iff_get.mp hcs₂).2 i hi_qs hi₂)
            ((List.forall₂_iff_get.mp hchild).2 i hi₁ hi₂)

/-- **Proposition 7 (ii)** (`paper.md:372, 396`): for top-down deterministic consensus-well-formed
automata, the consensus language is prefix-free — no strict prefix of an accepted tree is
accepted. -/
public theorem proposition7_prefix_free {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    {A : ∀ i, ExitTreeAutomaton S (Q i)}
    (hA : ∀ i, (A i).IsConsensusWellFormed)
    (hdet : ∀ i, (A i).toTreeAutomaton.IsTopDownDet)
    {q : ∀ i, Q i} {t t' : LTree (ExtProd S)}
    (ht : (kAryConsensusAuto A).Accepts q t) (hstrict : StrictTreePrefix t' t) :
    ¬ (kAryConsensusAuto A).Accepts q t' := by
  rw [strictTreePrefix_iff] at hstrict
  exact fun ht' ↦ hstrict.2 (kAryConsensusAuto_eq_of_treePrefix hA hdet ht' ht hstrict.1)

/-- **Forward direction (`⇒`) of Equation (5)** in Proposition 7 (`paper.md:370-373`):
every tree accepted by `kAryConsensusAuto A` is compatible with some tree of each component and
has no accepted strict prefix. -/
public theorem proposition7_forward {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    {A : ∀ i, ExitTreeAutomaton S (Q i)}
    (hA : ∀ i, (A i).IsConsensusWellFormed)
    (hprod : ∀ i, (A i).IsProductive)
    (hdet : ∀ i, (A i).toTreeAutomaton.IsTopDownDet)
    {q : ∀ i, Q i} {t : LTree (ExtProd S)}
    (ht : (kAryConsensusAuto A).Accepts q t) :
    (∀ i : Fin k, ∃ tᵢ : LTree (ExtProd S), (A i).Accepts (q i) tᵢ ∧ TreeCompat tᵢ t) ∧
      (∀ t' : LTree (ExtProd S), StrictTreePrefix t' t → ¬ (kAryConsensusAuto A).Accepts q t') :=
  ⟨proposition7_eq6 hA hprod ht, fun _ hstrict ↦ proposition7_prefix_free hA hdet ht hstrict⟩

/-! ### Acyclicity, Non-Emptiness, and Sharp Repair of Proposition 7 -/

private def effRank {S : Type u} {k : ℕ} {Q : Fin k → Type v}
    (A : ∀ i, ExitTreeAutomaton S (Q i)) (rank : ∀ i, Q i → ℕ) (i : Fin k) (r : Q i) : ℕ :=
  if (A i).exit r = true then 0 else rank i r + 1

private theorem effRank_sum_lt {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    {A : ∀ i, ExitTreeAutomaton S (Q i)} (hA : ∀ i, (A i).IsConsensusWellFormed)
    {rank : ∀ i, Q i → ℕ}
    (hrank : ∀ i q e qs, (A i).trans q e qs → ∀ r ∈ qs, rank i r < rank i q)
    {q : ∀ i, Q i} {e : ExtProd S} {qs : List (∀ i, Q i)}
    (ht : (kAryConsensusAuto A).trans q e qs) {r : ∀ i, Q i} (hr : r ∈ qs) :
    (∑ i : Fin k, effRank A rank i (r i)) < ∑ i : Fin k, effRank A rank i (q i) := by
  rw [kAryConsensusAuto_trans_iff] at ht
  rcases ht with ⟨_, ⟨_, _, rfl⟩ | ⟨⟨i₀, hi₀⟩, _, hcomp⟩⟩
  · cases hr
  · refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rcases hcomp i with ⟨hexi, hsleep⟩ | ⟨hexi, htri⟩
      · have hmem : r i ∈ e.rhs.map (A i).sleepState := hsleep ▸ List.mem_map_of_mem hr
        obtain ⟨x, _, hrx⟩ := List.mem_map.mp hmem
        have hr_exit : (A i).exit (r i) = true := hrx ▸ (hA i).sleep_exit x
        simp [effRank, hexi, hr_exit]
      · have hlt := hrank i (q i) e _ htri (r i) (List.mem_map_of_mem hr)
        simp only [effRank, hexi, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
    · have htr₀ : (A i₀).trans (q i₀) e (qs.map fun u ↦ u i₀) := by
        rcases hcomp i₀ with ⟨hT, _⟩ | ⟨_, htr⟩
        · rw [hi₀] at hT; cases hT
        · exact htr
      have hlt := hrank i₀ (q i₀) e _ htr₀ (r i₀) (List.mem_map_of_mem hr)
      simp only [effRank, hi₀, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega

/-- `kAryConsensusAuto` preserves acyclicity. -/
public theorem kAryConsensusAuto_isAcyclic {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    {A : ∀ i, ExitTreeAutomaton S (Q i)}
    (hA : ∀ i, (A i).IsConsensusWellFormed) (hacyc : ∀ i, (A i).IsAcyclic) :
    (kAryConsensusAuto A).IsAcyclic := by
  choose rank hrank using hacyc
  exact ⟨fun q ↦ ∑ i : Fin k, effRank A rank i (q i),
    fun q e qs ht r hr ↦ effRank_sum_lt hA hrank ht hr⟩

/-- Non-emptiness of `kAryConsensusAuto` at every sort-compatible state tuple for acyclic
productive consensus-well-formed automata. -/
public theorem kAryConsensusAuto_nonempty_of_acyclic {S : Type u} {k : ℕ} [NeZero k]
    {Q : Fin k → Type v} {A : ∀ i, ExitTreeAutomaton S (Q i)}
    (hA : ∀ i, (A i).IsConsensusWellFormed)
    (hprod : ∀ i, (A i).IsProductive)
    (hacyc : ∀ i, (A i).IsAcyclic)
    {q : ∀ i, Q i} (hsame : AllSameType A q) :
    ∃ t : LTree (ExtProd S), (kAryConsensusAuto A).Accepts q t := by
  choose rank hrank using hacyc
  induction hn : (∑ i : Fin k, effRank A rank i (q i)) using Nat.strong_induction_on
      generalizing q with
  | ind n ih =>
    by_cases hbud : (∀ i, (A i).exit (q i) = true) ∨ JointConflict A q
    · refine ⟨budTree ((A 0).typeState (q 0)), .node ?_ .nil⟩
      rw [kAryConsensusAuto_trans_iff]
      exact ⟨hsame, Or.inl ⟨hbud, rfl, rfl⟩⟩
    · push Not at hbud
      rcases hbud with ⟨hnot_all, hnconf⟩
      have hex_act : ∃ i : Fin k, (A i).exit (q i) = false := by
        obtain ⟨i, hi⟩ := hnot_all
        exact ⟨i, Bool.eq_false_iff.mpr hi⟩
      have htrans_ex : ∃ (e : ExtProd S) (qs : List (∀ i, Q i)),
          (kAryConsensusAuto A).trans q e qs := by
        by_cases htwo : ∃ i j : Fin k, i ≠ j ∧ (A i).exit (q i) = false ∧ (A j).exit (q j) = false
        · have hcommon : ∃ (e : ExtProd S) (m : ℕ),
              ∀ i, (A i).exit (q i) = false → ∃ l, (A i).trans (q i) e l ∧ l.length = m := by
            by_contra hno
            exact hnconf ((jointConflict_iff A q).mpr ⟨htwo, hno⟩)
          rcases hcommon with ⟨e, m, hall⟩
          have hm_rhs : m = e.rhs.length := by
            rcases hex_act with ⟨i₀, hi₀⟩
            obtain ⟨l₀, htr₀, hl₀⟩ := hall i₀ hi₀
            have hr := ((hA i₀).trans_typed (q i₀) e l₀ htr₀).2
            rw [← hl₀]
            simpa using congrArg List.length hr
          subst hm_rhs
          have hcomp_list : ∀ i : Fin k, ∃ l : List (Q i), l.length = e.rhs.length ∧
              (((A i).exit (q i) = true ∧ l = e.rhs.map (A i).sleepState) ∨
               ((A i).exit (q i) = false ∧ (A i).trans (q i) e l)) := by
            intro i
            cases hexi : (A i).exit (q i) with
            | true => exact ⟨e.rhs.map (A i).sleepState, by simp, Or.inl ⟨rfl, rfl⟩⟩
            | false =>
              obtain ⟨l, htr, hlen⟩ := hall i hexi
              exact ⟨l, hlen, Or.inr ⟨rfl, htr⟩⟩
          choose l hl_len hl_prop using hcomp_list
          let qs : List (∀ i, Q i) :=
            (List.finRange e.rhs.length).map fun j i ↦
              (l i)[j.val]'(by rw [hl_len i]; exact j.isLt)
          refine ⟨e, qs, (kAryConsensusAuto_trans_iff A q e qs).mpr ⟨hsame, Or.inr ⟨hex_act,
            hnconf, fun i ↦ ?_⟩⟩⟩
          have hmap_i : qs.map (fun r ↦ r i) = l i := by
            refine List.ext_getElem (by simp [qs, hl_len i]) fun j hj₁ hj₂ ↦ ?_
            simp [qs]
          rw [hmap_i]
          exact hl_prop i
        · rcases hex_act with ⟨i₀, hi₀⟩
          obtain ⟨t₀, hacc₀⟩ := hprod i₀ (q i₀)
          cases hacc₀ with
          | @node _ e qs₀ _ htr₀ _ =>
            have hlen₀ : qs₀.length = e.rhs.length := by
              simpa using congrArg List.length ((hA i₀).trans_typed (q i₀) e qs₀ htr₀).2
            have hother_exit : ∀ i : Fin k, i ≠ i₀ → (A i).exit (q i) = true := by
              intro i hne
              by_contra hnot
              exact htwo ⟨i, i₀, hne, Bool.eq_false_iff.mpr hnot, hi₀⟩
            let qs : List (∀ i, Q i) :=
              (List.finRange e.rhs.length).map fun j i ↦
                if hEq : i = i₀ then
                  hEq ▸ (qs₀[j.val]'(by rw [hlen₀]; exact j.isLt))
                else
                  (A i).sleepState e.rhs[j.val]
            refine ⟨e, qs, (kAryConsensusAuto_trans_iff A q e qs).mpr ⟨hsame, Or.inr ⟨⟨i₀, hi₀⟩,
              hnconf, fun i ↦ ?_⟩⟩⟩
            by_cases hEq : i = i₀
            · subst hEq
              refine Or.inr ⟨hi₀, ?_⟩
              have hmap : qs.map (fun r ↦ r i) = qs₀ := by
                refine List.ext_getElem (by simp [qs, hlen₀]) fun j hj₁ hj₂ ↦ ?_
                simp [qs]
              rw [hmap]
              exact htr₀
            · refine Or.inl ⟨hother_exit i hEq, ?_⟩
              refine List.ext_getElem (by simp [qs]) fun j hj₁ hj₂ ↦ ?_
              simp [qs, hEq]
      rcases htrans_ex with ⟨e, qs, ht⟩
      have ⟨_, _, hsame_qs⟩ := kAryConsensusAuto_trans_typed hA ht
      have hchild : ∀ m : Fin qs.length,
          ∃ c : LTree (ExtProd S), (kAryConsensusAuto A).Accepts qs[m.val] c := by
        intro m
        have hlt : (∑ i : Fin k, effRank A rank i (qs[m.val] i)) < n := by
          rw [← hn]
          exact effRank_sum_lt hA hrank ht (List.getElem_mem m.isLt)
        exact ih _ hlt (hsame_qs qs[m.val] (List.getElem_mem m.isLt)) rfl
      choose c hc using hchild
      refine ⟨.node e ((List.finRange qs.length).map c), .node ht ?_⟩
      refine List.forall₂_of_length_eq_of_get (by simp) fun j hj₁ hj₂ ↦ ?_
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      exact hc ⟨j, hj₁⟩

private theorem nonBudCount_childFamily_le {S : Type u} {k : ℕ} (p : Production S)
    (ts : Fin k → LTree (ExtProd S)) (m : Fin p.rhs.length) (i : Fin k) :
    (childFamily p ts m i).nonBudCount ≤ (ts i).nonBudCount := by
  cases hti : ts i with
  | node e cs =>
    cases e with
    | bud y =>
      rw [childFamily_bud p ts m hti]
      simp
    | prod q =>
      rw [childFamily_prod p ts m hti, LTree.nonBudCount_prod]
      cases hget : cs[m.val]? with
      | none => simp
      | some c =>
        have hmem : c ∈ cs := List.mem_of_getElem? hget
        have hle : c.nonBudCount ≤ (cs.map LTree.nonBudCount).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hmem)
        simp only [Option.getD_some]
        omega

private theorem nonBudCount_childFamily_lt_of_prod {S : Type u} {k : ℕ} (p : Production S)
    (ts : Fin k → LTree (ExtProd S)) (m : Fin p.rhs.length) (i : Fin k)
    {q : Production S} {cs : List (LTree (ExtProd S))} (hti : ts i = .node (.prod q) cs) :
    (childFamily p ts m i).nonBudCount < (ts i).nonBudCount := by
  rw [childFamily_prod p ts m hti, hti, LTree.nonBudCount_prod]
  cases hget : cs[m.val]? with
  | none => simp
  | some c =>
    have hmem : c ∈ cs := List.mem_of_getElem? hget
    have hle : c.nonBudCount ≤ (cs.map LTree.nonBudCount).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hmem)
    simp only [Option.getD_some]
    omega

/-- For acyclic, productive, strictly well-formed input automata, every tree consensus
`⨂_{i=1}^k t_i` in `consensusPool A q` is a prefix (`TreePrefix`) of some tree accepted by
`kAryConsensusAuto A` from `q`. -/
public theorem proposition7_exists_ge_of_pool {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    {A : ∀ i, ExitTreeAutomaton S (Q i)}
    (hA : ∀ i, (A i).IsWellFormed)
    (hprod : ∀ i, (A i).IsProductive)
    (hacyc : ∀ i, (A i).IsAcyclic)
    {q : ∀ i, Q i} (hsame : AllSameType A q)
    {m : LTree (ExtProd S)} (hm : m ∈ consensusPool A q) :
    ∃ t : LTree (ExtProd S), (kAryConsensusAuto A).Accepts q t ∧ TreePrefix m t := by
  have hAc : ∀ i, (A i).IsConsensusWellFormed := fun i ↦ (hA i).toConsensus
  obtain ⟨ts, hts_acc, rfl⟩ := (mem_consensusPool_iff A q m).mp hm
  clear hm
  induction hn : (∑ i : Fin k, (ts i).nonBudCount) using Nat.strong_induction_on
      generalizing q ts with
  | ind n ih =>
    by_cases hcond : ∃ p : Production S,
        (∃ i : Fin k, (ts i).root = .prod p) ∧
        (∀ i : Fin k, (ts i).root = .prod p ∨ (ts i).root.isBud = true)
    · rcases hcond with ⟨p, ⟨i₀, hi₀⟩, hall⟩
      have hact₀ : (A i₀).exit (q i₀) = false := by
        cases hex₀ : (A i₀).exit (q i₀) with
        | false => rfl
        | true =>
          have hbud := ((hAc i₀).accepts_exit_iff hex₀ _).mp (hts_acc i₀)
          rw [hbud] at hi₀
          cases hi₀
      have hcomp_data : ∀ i : Fin k,
          ((A i).exit (q i) = true ∧ ts i = budTree ((A i).typeState (q i))) ∨
          ((A i).exit (q i) = false ∧
            ∃ (qsᵢ : List (Q i)) (csᵢ : List (LTree (ExtProd S))),
              ts i = .node (.prod p) csᵢ ∧
              (A i).trans (q i) (.prod p) qsᵢ ∧
              qsᵢ.length = p.rhs.length ∧
              List.Forall₂ (A i).Accepts qsᵢ csᵢ) := by
        intro i
        cases hexi : (A i).exit (q i) with
        | true => exact Or.inl ⟨rfl, ((hAc i).accepts_exit_iff hexi _).mp (hts_acc i)⟩
        | false =>
          refine Or.inr ⟨rfl, ?_⟩
          cases hti : ts i with
          | node e csᵢ =>
            have hacc' := hts_acc i
            rw [hti] at hacc'
            cases hacc' with
            | @node _ _ qsᵢ _ htri hcsᵢ =>
              obtain ⟨p', rfl⟩ := (hA i).nonExit_prod (q i) hexi e qsᵢ htri
              have hp' : p' = p := by
                rcases hall i with h1 | h2
                · rw [hti, LTree.root_node] at h1; exact ExtProd.prod.inj h1
                · rw [hti, LTree.root_node] at h2; simp at h2
              rcases hp'.symm with rfl
              have hlen : qsᵢ.length = p.rhs.length := by
                simpa using congrArg List.length
                  ((hA i).trans_typed (q i) (.prod p) qsᵢ htri).2
              exact ⟨qsᵢ, csᵢ, rfl, htri, hlen, hcsᵢ⟩
      have hnconf : ¬ JointConflict A q := by
        intro hc
        rcases (jointConflict_iff A q).mp hc with ⟨_, hno⟩
        refine hno ⟨.prod p, p.rhs.length, fun i hexi ↦ ?_⟩
        rcases hcomp_data i with ⟨hT, _⟩ | ⟨_, qsᵢ, _, _, htri, hlen, _⟩
        · rw [hexi] at hT; cases hT
        · exact ⟨qsᵢ, htri, hlen⟩
      have hqs_comp : ∀ i : Fin k, ∃ qsᵢ : List (Q i), ∃ hlen : qsᵢ.length = p.rhs.length,
          (((A i).exit (q i) = true ∧ qsᵢ = p.rhs.map (A i).sleepState ∧
              ∀ j : Fin p.rhs.length,
                (A i).Accepts (qsᵢ[j.val]'(by rw [hlen]; exact j.isLt)) (childFamily p ts j i)) ∨
           ((A i).exit (q i) = false ∧ (A i).trans (q i) (.prod p) qsᵢ ∧
              ∀ j : Fin p.rhs.length,
                (A i).Accepts (qsᵢ[j.val]'(by rw [hlen]; exact j.isLt))
                  (childFamily p ts j i))) := by
        intro i
        rcases hcomp_data i with ⟨hexi, hti⟩ | ⟨hexi, qsᵢ, csᵢ, hti, htri, hlen, hcsᵢ⟩
        · refine ⟨p.rhs.map (A i).sleepState, by simp, Or.inl ⟨hexi, rfl, fun j ↦ ?_⟩⟩
          rw [childFamily_budTree p ts j hti]
          simp only [List.getElem_map]
          have hsx := (hAc i).sleep_exit p.rhs[j.val]
          have hst := (hAc i).sleep_type p.rhs[j.val]
          exact ((hAc i).accepts_exit_iff hsx _).mpr (by rw [hst])
        · refine ⟨qsᵢ, hlen, Or.inr ⟨hexi, htri, fun j ↦ ?_⟩⟩
          have hj_cs : j.val < csᵢ.length := by have := hcsᵢ.length_eq; omega
          have hcf : childFamily p ts j i = csᵢ[j.val] := by
            rw [childFamily_prod p ts j hti, List.getElem?_eq_getElem hj_cs, Option.getD_some]
          rw [hcf]
          exact (List.forall₂_iff_get.mp hcsᵢ).2 j.val (by omega) hj_cs
      choose qsᵢ hqsᵢ_len hqsᵢ_prop using hqs_comp
      let qs : List (∀ i, Q i) :=
        (List.finRange p.rhs.length).map fun j i ↦
          (qsᵢ i)[j.val]'(by rw [hqsᵢ_len i]; exact j.isLt)
      have hmap_qs : ∀ i, qs.map (fun r ↦ r i) = qsᵢ i := by
        intro i
        refine List.ext_getElem (by simp [qs, hqsᵢ_len i]) fun j hj₁ hj₂ ↦ ?_
        simp [qs]
      have ht_step : (kAryConsensusAuto A).trans q (.prod p) qs := by
        rw [kAryConsensusAuto_trans_iff]
        refine ⟨hsame, Or.inr ⟨⟨i₀, hact₀⟩, hnconf, fun i ↦ ?_⟩⟩
        rw [hmap_qs i]
        rcases hqsᵢ_prop i with ⟨hexi, hsleep, _⟩ | ⟨hexi, htri, _⟩
        · exact Or.inl ⟨hexi, hsleep⟩
        · exact Or.inr ⟨hexi, htri⟩
      have ⟨_, hrhs, hsame_qs⟩ := kAryConsensusAuto_trans_typed hAc ht_step
      have hchild : ∀ j : Fin p.rhs.length,
          ∃ c : LTree (ExtProd S),
            (kAryConsensusAuto A).Accepts (qs[j.val]'(by simp [qs])) c ∧
            TreePrefix (kAryTreeConsensus p.rhs[j.val] (childFamily p ts j)) c := by
        intro j
        have hj_qs : j.val < qs.length := by simp [qs]
        have hlt : (∑ i : Fin k, (childFamily p ts j i).nonBudCount) < n := by
          rw [← hn]
          rcases hcomp_data i₀ with ⟨hT, _⟩ | ⟨_, _, cs₀, hti₀, _, _, _⟩
          · rw [hact₀] at hT; cases hT
          · exact Finset.sum_lt_sum (fun i _ ↦ nonBudCount_childFamily_le p ts j i)
              ⟨i₀, Finset.mem_univ i₀, nonBudCount_childFamily_lt_of_prod p ts j i₀ hti₀⟩
        have hty_j : (A 0).typeState (qs[j.val] 0) = p.rhs[j.val] := by
          have := congrArg (fun l ↦ l[j.val]?) hrhs
          simp only [ExtProd.rhs_prod, List.getElem?_map, List.getElem?_eq_getElem hj_qs,
            Option.map_some, List.getElem?_eq_getElem j.isLt] at this
          exact Option.some.inj this
        have hacc_cf : ∀ i, (A i).Accepts (qs[j.val] i) (childFamily p ts j i) := by
          intro i
          have hqji : qs[j.val] i = (qsᵢ i)[j.val]'(by rw [hqsᵢ_len i]; exact j.isLt) := by
            simp [qs]
          rw [hqji]
          rcases hqsᵢ_prop i with ⟨_, _, hacc_s⟩ | ⟨_, _, hacc_a⟩
          · exact hacc_s j
          · exact hacc_a j
        obtain ⟨c, hc_acc, hc_pref⟩ := ih _ hlt (hsame_qs qs[j.val] (List.getElem_mem hj_qs))
          (childFamily p ts j) hacc_cf rfl
        exact ⟨c, hc_acc, hty_j ▸ hc_pref⟩
      choose c hc_acc hc_pref using hchild
      refine ⟨.node (.prod p) ((List.finRange p.rhs.length).map c), .node ht_step ?_, ?_⟩
      · refine List.forall₂_of_length_eq_of_get (by simp [qs]) fun j hj₁ hj₂ ↦ ?_
        have hj_rhs : j < p.rhs.length := by simpa [qs] using hj₁
        simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        exact hc_acc ⟨j, hj_rhs⟩
      · rw [kAryTreeConsensus_agree _ ts ⟨i₀, hi₀⟩ hall]
        refine .prod (List.forall₂_of_length_eq_of_get (by simp) fun j hj₁ hj₂ ↦ ?_)
        have hj_rhs : j < p.rhs.length := by simpa using hj₁
        simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        exact hc_pref ⟨j, hj_rhs⟩
    · have hbud_eq : kAryTreeConsensus ((A 0).typeState (q 0)) ts =
          budTree ((A 0).typeState (q 0)) := by
        by_cases hall_bud : ∀ i : Fin k, (ts i).root.isBud = true
        · exact kAryTreeConsensus_all_bud _ ts hall_bud
        · push Not at hall_bud
          obtain ⟨i₁, hi₁⟩ := hall_bud
          have hp₁ : ∃ p₁ : Production S, (ts i₁).root = .prod p₁ := by
            cases hr : (ts i₁).root with
            | bud y => simp [hr] at hi₁
            | prod p₁ => exact ⟨p₁, rfl⟩
          obtain ⟨p₁, hp₁⟩ := hp₁
          have hnot_all : ¬ ∀ i : Fin k, (ts i).root = .prod p₁ ∨ (ts i).root.isBud = true :=
            fun h ↦ hcond ⟨p₁, ⟨i₁, hp₁⟩, h⟩
          push Not at hnot_all
          obtain ⟨i₂, hi₂_ne, hi₂_nb⟩ := hnot_all
          cases hr₂ : (ts i₂).root with
          | bud y => simp [hr₂] at hi₂_nb
          | prod p₂ =>
            have hpne : p₁ ≠ p₂ := fun hEq ↦ hi₂_ne (hr₂.trans (congrArg ExtProd.prod hEq.symm))
            exact kAryTreeConsensus_conflict _ ts hp₁ hr₂ hpne
      rw [hbud_eq]
      obtain ⟨t, ht⟩ := kAryConsensusAuto_nonempty_of_acyclic hAc hprod hacyc hsame
      have hwt := kAryConsensusAuto_accepts_wellTyped hAc ht
      exact ⟨t, ht, .bud hwt.root_typeNode⟩

/-- **Sharp repair of Proposition 7 and Equation (7)** (`paper.md:368-396`):
for acyclic, productive, top-down deterministic, strictly well-formed input automata at any
sort-compatible state tuple `q`, the language `ℒ(⊗_{i=1}^k 𝒜^{(i)}, q)` equals the exact set of
`TreePrefix`-maximal elements of `consensusPool A q`. -/
public theorem proposition7_maximal_consensus_iff {S : Type u} {k : ℕ} [NeZero k]
    {Q : Fin k → Type v} {A : ∀ i, ExitTreeAutomaton S (Q i)}
    (hA : ∀ i, (A i).IsWellFormed)
    (hprod : ∀ i, (A i).IsProductive)
    (hacyc : ∀ i, (A i).IsAcyclic)
    (hdet : ∀ i, (A i).toTreeAutomaton.IsTopDownDet)
    {q : ∀ i, Q i} (hsame : AllSameType A q) (t : LTree (ExtProd S)) :
    t ∈ (kAryConsensusAuto A).lang q ↔
      t ∈ consensusPool A q ∧ ∀ u ∈ consensusPool A q, TreePrefix t u → u = t := by
  have hAc : ∀ i, (A i).IsConsensusWellFormed := fun i ↦ (hA i).toConsensus
  rw [TreeAutomaton.mem_lang_iff]
  constructor
  · intro ht
    refine ⟨proposition7_eq7_subset hA hprod ht, fun u hu htu ↦ ?_⟩
    obtain ⟨v, hv, huv⟩ := proposition7_exists_ge_of_pool hA hprod hacyc hsame hu
    have htv : TreePrefix t v := htu.trans huv
    have heq_tv : t = v := kAryConsensusAuto_eq_of_treePrefix hAc hdet ht hv htv
    exact TreePrefix.antisymm (heq_tv ▸ huv) htu
  · rintro ⟨ht_pool, hmax⟩
    obtain ⟨v, hv, htv⟩ := proposition7_exists_ge_of_pool hA hprod hacyc hsame ht_pool
    have hv_pool := proposition7_eq7_subset hA hprod hv
    have hvt : v = t := hmax v hv_pool htv
    exact hvt ▸ hv

/-- **Exact Equation (7) for singleton component languages**: when each component automaton accepts
a unique tree `t₀ i` from `q i`, `ℒ(⊗_{i=1}^k 𝒜^{(i)}, q)` equals the exact singleton
`{⨂_{i=1}^k t₀ i}` (`consensusPool A q`). -/
public theorem proposition7_singleton_eq7 {S : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v}
    {A : ∀ i, ExitTreeAutomaton S (Q i)}
    (hA : ∀ i, (A i).IsWellFormed)
    (hprod : ∀ i, (A i).IsProductive)
    (hacyc : ∀ i, (A i).IsAcyclic)
    {q : ∀ i, Q i} (hsame : AllSameType A q)
    (t₀ : Fin k → LTree (ExtProd S))
    (huniq : ∀ i t, (A i).Accepts (q i) t ↔ t = t₀ i) :
    (kAryConsensusAuto A).lang q = consensusPool A q ∧
      consensusPool A q = {kAryTreeConsensus ((A 0).typeState (q 0)) t₀} := by
  have hpool : consensusPool A q = {kAryTreeConsensus ((A 0).typeState (q 0)) t₀} := by
    ext t
    simp only [mem_consensusPool_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ts, hts, rfl⟩
      have heq : ts = t₀ := funext fun i ↦ (huniq i (ts i)).mp (hts i)
      rw [heq]
    · rintro rfl
      exact ⟨t₀, fun i ↦ (huniq i (t₀ i)).mpr rfl, rfl⟩
  refine ⟨?_, hpool⟩
  ext t
  rw [TreeAutomaton.mem_lang_iff]
  constructor
  · exact fun ht ↦ proposition7_eq7_subset hA hprod ht
  · intro ht
    have hteq : t = kAryTreeConsensus ((A 0).typeState (q 0)) t₀ := by
      simpa [hpool] using ht
    obtain ⟨v, hv, _⟩ := proposition7_exists_ge_of_pool hA hprod hacyc hsame ht
    have hv_eq : v = kAryTreeConsensus ((A 0).typeState (q 0)) t₀ := by
      have hv_pool := proposition7_eq7_subset hA hprod hv
      simpa [hpool] using hv_pool
    rw [hteq, ← hv_eq]
    exact hv

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witness -/

/-- Witness grammar productions over 3 sorts (`0 = A`, `1 = B`, `2 = C`):
`A → B C`, `B → ε`, `B → C`, `C → ε`. -/
private def witPRoot : Production (Fin 3) := ⟨0, [1, 2]⟩
private def witPB0 : Production (Fin 3) := ⟨1, []⟩
private def witPB1 : Production (Fin 3) := ⟨1, [2]⟩
private def witPC0 : Production (Fin 3) := ⟨2, []⟩

/-- First witness automaton on 6 states (`0 = qA, 1 = qB, 2 = qC, 3..5 = sleep A,B,C`):
asleep on the `C`-child of `A`, with two `B`-choices `{B → ε, B → C}`. -/
private def witA₁ : ExitTreeAutomaton (Fin 3) (Fin 6) where
  init := 0
  typeState := ![0, 1, 2, 0, 1, 2]
  exit := ![false, false, false, true, true, true]
  sleepState := ![3, 4, 5]
  trans q e qs :=
    match q with
    | 0 => e = .prod witPRoot ∧ qs = [1, 5]
    | 1 => (e = .prod witPB0 ∧ qs = []) ∨ (e = .prod witPB1 ∧ qs = [2])
    | 2 => e = .prod witPC0 ∧ qs = []
    | 3 => e = .bud 0 ∧ qs = []
    | 4 => e = .bud 1 ∧ qs = []
    | 5 => e = .bud 2 ∧ qs = []

/-- Second witness automaton on 6 states: active on both `B` and `C`, choosing `B → C` and
`C → ε`. -/
private def witA₂ : ExitTreeAutomaton (Fin 3) (Fin 6) where
  init := 0
  typeState := ![0, 1, 2, 0, 1, 2]
  exit := ![false, false, false, true, true, true]
  sleepState := ![3, 4, 5]
  trans q e qs :=
    match q with
    | 0 => e = .prod witPRoot ∧ qs = [1, 2]
    | 1 => e = .prod witPB1 ∧ qs = [2]
    | 2 => e = .prod witPC0 ∧ qs = []
    | 3 => e = .bud 0 ∧ qs = []
    | 4 => e = .bud 1 ∧ qs = []
    | 5 => e = .bud 2 ∧ qs = []

private theorem witA₁_wf : witA₁.IsWellFormed where
  exit_trans := by
    intro q hex e qs
    fin_cases q <;> simp [witA₁] at hex ⊢
  nonExit_prod := by
    intro q hex e qs ht
    fin_cases q
    · rcases ht with ⟨rfl, _⟩; exact ⟨witPRoot, rfl⟩
    · rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨witPB0, rfl⟩
      · exact ⟨witPB1, rfl⟩
    · rcases ht with ⟨rfl, _⟩; exact ⟨witPC0, rfl⟩
    · simp [witA₁] at hex
    · simp [witA₁] at hex
    · simp [witA₁] at hex
  trans_typed := by
    intro q e qs ht
    fin_cases q
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

private theorem witA₂_wf : witA₂.IsWellFormed where
  exit_trans := by
    intro q hex e qs
    fin_cases q <;> simp [witA₂] at hex ⊢
  nonExit_prod := by
    intro q hex e qs ht
    fin_cases q
    · rcases ht with ⟨rfl, _⟩; exact ⟨witPRoot, rfl⟩
    · rcases ht with ⟨rfl, _⟩; exact ⟨witPB1, rfl⟩
    · rcases ht with ⟨rfl, _⟩; exact ⟨witPC0, rfl⟩
    · simp [witA₂] at hex
    · simp [witA₂] at hex
    · simp [witA₂] at hex
  trans_typed := by
    intro q e qs ht
    fin_cases q
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
    · rcases ht with ⟨rfl, rfl⟩; decide
  sleep_exit := fun x ↦ by fin_cases x <;> rfl
  sleep_type := fun x ↦ by fin_cases x <;> rfl

private theorem witA₁_prod : witA₁.IsProductive := by
  intro q
  fin_cases q
  · exact ⟨.node (.prod witPRoot) [.node (.prod witPB0) [], budTree 2],
      .node ⟨rfl, rfl⟩ (.cons (.node (Or.inl ⟨rfl, rfl⟩) .nil)
        (.cons (.node ⟨rfl, rfl⟩ .nil) .nil))⟩
  · exact ⟨.node (.prod witPB0) [], .node (Or.inl ⟨rfl, rfl⟩) .nil⟩
  · exact ⟨.node (.prod witPC0) [], .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 0, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 1, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 2, .node ⟨rfl, rfl⟩ .nil⟩

private theorem witA₂_prod : witA₂.IsProductive := by
  intro q
  fin_cases q
  · exact ⟨.node (.prod witPRoot) [.node (.prod witPB1) [.node (.prod witPC0) []],
        .node (.prod witPC0) []],
      .node ⟨rfl, rfl⟩ (.cons (.node ⟨rfl, rfl⟩ (.cons (.node ⟨rfl, rfl⟩ .nil) .nil))
        (.cons (.node ⟨rfl, rfl⟩ .nil) .nil))⟩
  · exact ⟨.node (.prod witPB1) [.node (.prod witPC0) []],
      .node ⟨rfl, rfl⟩ (.cons (.node ⟨rfl, rfl⟩ .nil) .nil)⟩
  · exact ⟨.node (.prod witPC0) [], .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 0, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 1, .node ⟨rfl, rfl⟩ .nil⟩
  · exact ⟨budTree 2, .node ⟨rfl, rfl⟩ .nil⟩

private theorem witA₁_acyc : witA₁.IsAcyclic := by
  refine ⟨![3, 2, 1, 0, 0, 0], fun q e qs ht r hr ↦ ?_⟩
  fin_cases q
  · rcases ht with ⟨_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · cases hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; decide
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr

private theorem witA₂_acyc : witA₂.IsAcyclic := by
  refine ⟨![3, 2, 1, 0, 0, 0], fun q e qs ht r hr ↦ ?_⟩
  fin_cases q
  · rcases ht with ⟨_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · rcases ht with ⟨_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; decide
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr
  · rcases ht with ⟨_, rfl⟩; cases hr

private theorem witA₁_det : witA₁.toTreeAutomaton.IsTopDownDet := by
  rw [TreeAutomaton.isTopDownDet_iff]
  intro q e qs₁ qs₂ h₁ h₂
  fin_cases q
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · rfl
    · cases he
    · cases he
    · rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl

private theorem witA₂_det : witA₂.toTreeAutomaton.IsTopDownDet := by
  rw [TreeAutomaton.isTopDownDet_iff]
  intro q e qs₁ qs₂ h₁ h₂
  fin_cases q
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  · rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl

/-- Unconditional joint non-vacuity witness for `proposition7_maximal_consensus_iff` and
`proposition7_forward`: exhibits two concrete 3-sort, 6-state well-formed, productive, acyclic,
top-down deterministic automata whose consensus automaton performs both sleep-merging and
conflict-pruning, accepting a non-bud multi-level consensus tree `tMax` while excluding a strictly
smaller tree `tSmall ∈ consensusPool` (`StrictTreePrefix tSmall tMax`). -/
public theorem proposition7_nonvacuity_witness :
    ∃ (A : Fin 2 → ExitTreeAutomaton (Fin 3) (Fin 6)) (q : Fin 2 → Fin 6)
      (tMax tSmall : LTree (ExtProd (Fin 3))),
      (∀ i, (A i).IsWellFormed) ∧
      (∀ i, (A i).IsProductive) ∧
      (∀ i, (A i).IsAcyclic) ∧
      (∀ i, (A i).toTreeAutomaton.IsTopDownDet) ∧
      AllSameType A q ∧
      tMax ∈ (kAryConsensusAuto A).lang q ∧
      tSmall ∈ consensusPool A q ∧
      tSmall ∉ (kAryConsensusAuto A).lang q ∧
      StrictTreePrefix tSmall tMax := by
  let A : Fin 2 → ExitTreeAutomaton (Fin 3) (Fin 6) := ![witA₁, witA₂]
  let q : Fin 2 → Fin 6 := ![0, 0]
  let tMax : LTree (ExtProd (Fin 3)) :=
    .node (.prod witPRoot) [.node (.prod witPB1) [.node (.prod witPC0) []],
      .node (.prod witPC0) []]
  let tSmall : LTree (ExtProd (Fin 3)) :=
    .node (.prod witPRoot) [budTree 1, .node (.prod witPC0) []]
  have hwf : ∀ i, (A i).IsWellFormed := fun i ↦ by
    fin_cases i
    · exact witA₁_wf
    · exact witA₂_wf
  have hprod : ∀ i, (A i).IsProductive := fun i ↦ by
    fin_cases i
    · exact witA₁_prod
    · exact witA₂_prod
  have hacyc : ∀ i, (A i).IsAcyclic := fun i ↦ by
    fin_cases i
    · exact witA₁_acyc
    · exact witA₂_acyc
  have hdet : ∀ i, (A i).toTreeAutomaton.IsTopDownDet := fun i ↦ by
    fin_cases i
    · exact witA₁_det
    · exact witA₂_det
  have hsame : AllSameType A q := (allSameType_iff A q).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hacc_max : (kAryConsensusAuto A).Accepts q tMax := by
    have htr0 : (kAryConsensusAuto A).trans ![0, 0] (.prod witPRoot) [![1, 1], ![5, 2]] := by
      rw [kAryConsensusAuto_trans_iff]
      refine ⟨hsame, Or.inr ⟨⟨0, rfl⟩,
        fun h ↦ ((jointConflict_iff A ![0, 0]).mp h).2 ⟨.prod witPRoot, 2, fun i _ ↦ ?_⟩,
        fun i ↦ ?_⟩⟩
      · fin_cases i
        · exact ⟨[1, 5], ⟨rfl, rfl⟩, rfl⟩
        · exact ⟨[1, 2], ⟨rfl, rfl⟩, rfl⟩
      · fin_cases i
        · exact Or.inr ⟨rfl, ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨rfl, ⟨rfl, rfl⟩⟩
    have htr1 : (kAryConsensusAuto A).trans ![1, 1] (.prod witPB1) [![2, 2]] := by
      rw [kAryConsensusAuto_trans_iff]
      refine ⟨(allSameType_iff A ![1, 1]).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
        Or.inr ⟨⟨0, rfl⟩,
          fun h ↦ ((jointConflict_iff A ![1, 1]).mp h).2 ⟨.prod witPB1, 1, fun i _ ↦ ?_⟩,
          fun i ↦ ?_⟩⟩
      · fin_cases i
        · exact ⟨[2], Or.inr ⟨rfl, rfl⟩, rfl⟩
        · exact ⟨[2], ⟨rfl, rfl⟩, rfl⟩
      · fin_cases i
        · exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨rfl, ⟨rfl, rfl⟩⟩
    have htr2 : (kAryConsensusAuto A).trans ![2, 2] (.prod witPC0) [] := by
      rw [kAryConsensusAuto_trans_iff]
      refine ⟨(allSameType_iff A ![2, 2]).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
        Or.inr ⟨⟨0, rfl⟩,
          fun h ↦ ((jointConflict_iff A ![2, 2]).mp h).2 ⟨.prod witPC0, 0, fun i _ ↦ ?_⟩,
          fun i ↦ ?_⟩⟩
      · fin_cases i <;> exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
      · fin_cases i <;> exact Or.inr ⟨rfl, ⟨rfl, rfl⟩⟩
    have htr52 : (kAryConsensusAuto A).trans ![5, 2] (.prod witPC0) [] := by
      rw [kAryConsensusAuto_trans_iff]
      refine ⟨(allSameType_iff A ![5, 2]).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
        Or.inr ⟨⟨1, rfl⟩, ?_, fun i ↦ ?_⟩⟩
      · intro h
        rcases ((jointConflict_iff A ![5, 2]).mp h).1 with ⟨i, j, hij, hi, hj⟩
        fin_cases i <;> fin_cases j <;> simp [A, witA₁, witA₂] at hij hi hj
      · fin_cases i
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, ⟨rfl, rfl⟩⟩
    exact .node htr0 (.cons (.node htr1 (.cons (.node htr2 .nil) .nil))
      (.cons (.node htr52 .nil) .nil))
  have hsmall_pool : tSmall ∈ consensusPool A q := by
    let t₁ : LTree (ExtProd (Fin 3)) :=
      .node (.prod witPRoot) [.node (.prod witPB0) [], budTree 2]
    let t₂ : LTree (ExtProd (Fin 3)) := tMax
    have ht₁_acc : witA₁.Accepts 0 t₁ :=
      .node ⟨rfl, rfl⟩ (.cons (.node (Or.inl ⟨rfl, rfl⟩) .nil)
        (.cons (.node ⟨rfl, rfl⟩ .nil) .nil))
    have ht₂_acc : witA₂.Accepts 0 t₂ :=
      .node ⟨rfl, rfl⟩ (.cons (.node ⟨rfl, rfl⟩ (.cons (.node ⟨rfl, rfl⟩ .nil) .nil))
        (.cons (.node ⟨rfl, rfl⟩ .nil) .nil))
    refine ⟨![t₁, t₂], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact ht₁_acc
      · exact ht₂_acc
    have hwt₁ : IsWellTypedExtTree (0 : Fin 3) t₁ := witA₁_wf.toConsensus.accepts_wellTyped ht₁_acc
    have hwt₂ : IsWellTypedExtTree (0 : Fin 3) t₂ := witA₂_wf.toConsensus.accepts_wellTyped ht₂_acc
    change tSmall = kAryTreeConsensus 0 ![t₁, t₂]
    rw [kAryTreeConsensus_two_eq_binary hwt₁ hwt₂]
    have hne : witPB0 ≠ witPB1 := fun h ↦ by cases h
    simp only [tSmall, t₁, t₂, tMax, binaryTreeConsensus_prod, hne, ↓reduceIte,
      List.zipWith_cons_cons, List.zipWith_nil_left, binaryTreeConsensus_bud_left]
    rfl
  have hstrict : StrictTreePrefix tSmall tMax :=
    (strictTreePrefix_iff tSmall tMax).mpr
      ⟨.prod (.cons (.bud rfl) (.cons (.prod .nil) .nil)), fun hEq ↦ by
        simp only [tSmall, tMax, LTree.node.injEq, List.cons.injEq] at hEq
        exact budTree_ne_prod _ _ _ hEq.2.1⟩
  have hsmall_not : tSmall ∉ (kAryConsensusAuto A).lang q := by
    rw [TreeAutomaton.mem_lang_iff]
    exact proposition7_prefix_free (fun i ↦ (hwf i).toConsensus) hdet hacc_max hstrict
  exact ⟨A, q, tMax, tSmall, hwf, hprod, hacyc, hdet, hsame,
    (TreeAutomaton.mem_lang_iff _ _ _).mpr hacc_max, hsmall_pool, hsmall_not, hstrict⟩

end Papers.arxiv_2009_00867
