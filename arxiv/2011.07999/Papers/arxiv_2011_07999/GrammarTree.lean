module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Díaz-Domínguez, Gonzalo Navarro, "A
   grammar compressor for collections of reads with applications to the construction of the
   BWT", arXiv:2011.07999, https://arxiv.org/abs/2011.07999. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Disjoint
public import Papers.arxiv_2011_07999.SPReduction

/-!
# Grammar Trees, Lemma 5 (`lem:lmsnode`), `GLex` Level Recovery, and Transfer Counterexample

This module formalizes the grammar tree $\mathsf{GT}(\mathcal{G})$ (`main.tex:171-173`) and
Section 4's **Lemma 5** (`\label{lem:lmsnode}`, `main.tex:193-199`) of Diego Díaz-Domínguez and
Gonzalo Navarro, *A grammar compressor for collections of reads with applications to the
construction of the BWT* (`arXiv:2011.07999`), together with:

* A sharp bidirectional proof of **Lemma 5** (`lemma_lmsnode` and `lemma_lmsnode_grammarTree`)
  under level-homogeneous `LMSg` (handling both pure-SP nodes and dual-context reuse), plus
  $\mathsf{GLex}$ level-recovery soundness (`glex_recovers_levels`).
* A compiling counterexample (`lemma_lmsnode_transfer_counterexample`) showing that cross-level
  symbol transfer (`main.tex:163-165`) breaks Lemma 5 for both pure-SP and transferred-prefix
  `LMSg` nodes.
* A concrete non-degenerate joint non-vacuity witness (`witness_lemma_stair_and_lmsnode`).

## Main definitions

* `LevelHomogeneous`: level-homogeneous `LMSg` grammar before SP reduction.
* `RuleLevelSpecAt`, `RuleLevelSpec`: SP-invariant level specification for rules reached from a
  `LevelHomogeneous` grammar.
* `SatisfiesLemma5`, `IsLMSGOccurrence`: Lemma 5 recognition criterion and `LMSg` occurrence
  characterization.
* `GrammarTree`, `IsValidGrammarTree`: pruned grammar tree $\mathsf{GT}(\mathcal{G})$.

## Main results

* `ruleLevelSpec_of_spReduces`: SP reduction preserves `RuleLevelSpec`.
* `lemma_lmsnode` and `lemma_lmsnode_grammarTree`: **Lemma 5**.
* `glex_recovers_levels`: iterating Lemma 5 recovers `L^i` exactly.
* `lemma_lmsnode_transfer_counterexample`: counterexample under cross-level symbol transfer.
* `witness_lemma_stair_and_lmsnode`: concrete non-vacuity witness for Lemmas 4 and 5.
-/

public section

namespace Papers.arxiv_2011_07999

section LevelHomogeneousAndLemma5

/-- A level-homogeneous `LMSg` grammar `R₀` before SP reduction (`main.tex:128,179`):
level `0` is the terminal alphabet `L 0`, levels `1..h` are the `LMSg` nonterminals `L i`,
`startSym` is the start symbol expanding into `L h`, all level sets are pairwise disjoint and
bounded below `freshSymbol R₀`, and every `LMSg` rule of level `i` expands strictly into symbols
of `L (i - 1)`. -/
structure LevelHomogeneous (h : ℕ) (L : ℕ → Set ℕ) (startSym : ℕ) (R₀ : List Rule) : Prop where
  /-- Distinct levels `0..h` are pairwise disjoint. -/
  pairwise_disjoint : ∀ i j, i ≤ h → j ≤ h → i ≠ j → Disjoint (L i) (L j)
  /-- The start symbol is disjoint from all levels `0..h`. -/
  start_fresh : ∀ j ≤ h, startSym ∉ L j
  /-- No terminal symbol has a rule in `R₀`. -/
  terminals_no_rule : ∀ r ∈ R₀, r.lhs ∉ L 0
  /-- All level symbols lie strictly below `freshSymbol R₀` (finite alphabet/grammar). -/
  symbols_bounded : ∀ j ≤ h, ∀ s ∈ L j, s < freshSymbol R₀
  /-- The start symbol lies strictly below `freshSymbol R₀`. -/
  start_bounded : startSym < freshSymbol R₀
  /-- Left-hand sides in `R₀` are distinct. -/
  rules_nodup : (R₀.map Rule.lhs).Nodup
  /-- Every rule in `R₀` has right-hand side length `≥ 2`. -/
  rules_two_le : ∀ r ∈ R₀, 2 ≤ r.rhs.length
  /-- Every rule is either the start rule (expanding into `L h`) or an iteration-`i` `LMSg` rule
  (`1 ≤ i ≤ h`) expanding strictly into `L (i - 1)`. -/
  level_spec : ∀ r ∈ R₀,
    (r.lhs = startSym ∧ ∀ s ∈ r.rhs, s ∈ L h) ∨
    ∃ i, 1 ≤ i ∧ i ≤ h ∧ r.lhs ∈ L i ∧ ∀ s ∈ r.rhs, s ∈ L (i - 1)

/-- Level-`j` specification for a rule `r ∈ R` reached from a `LevelHomogeneous` grammar by SP
reduction. -/
structure RuleLevelSpecAt (h : ℕ) (L : ℕ → Set ℕ) (startSym : ℕ) (R : List Rule) (r : Rule)
    (j : ℕ) : Prop where
  /-- `1 ≤ j`. -/
  one_le : 1 ≤ j
  /-- `j ≤ h + 1`. -/
  le_succ_h : j ≤ h + 1
  /-- Right-hand side length is at least 2. -/
  two_le : 2 ≤ r.rhs.length
  /-- Every non-last child symbol lies in `L (j - 1)`. -/
  nonlast_mem : ∀ (t : ℕ) (ht : t + 1 < r.rhs.length), r.rhs[t]'(by omega) ∈ L (j - 1)
  /-- The last child symbol either lies in `L (j - 1)` or is a length-2 SP rule whose leftmost
  child lies in `L (j - 1)`. -/
  last_mem : r.rhs[r.rhs.length - 1]'(by omega) ∈ L (j - 1) ∨
    ∃ (rz : Rule), rz ∈ R ∧ rz.lhs = r.rhs[r.rhs.length - 1]'(by omega) ∧
      ∃ (hlen : rz.rhs.length = 2), rz.rhs[0]'(by omega) ∈ L (j - 1)
  /-- Classification of `r.lhs`: start symbol at `h + 1`, `LMSg` symbol in `L j`, or pure-SP
  length-2 rule outside all levels `0..h` and `startSym`. -/
  lhs_class : (r.lhs = startSym ∧ j = h + 1) ∨
    (j ≤ h ∧ r.lhs ∈ L j) ∨
    (r.lhs ≠ startSym ∧ (∀ m ≤ h, r.lhs ∉ L m) ∧ r.rhs.length = 2)

/-- Existential wrapper: `r` satisfies `RuleLevelSpecAt` at some level `j`. -/
def RuleLevelSpec (h : ℕ) (L : ℕ → Set ℕ) (startSym : ℕ) (R : List Rule) (r : Rule) : Prop :=
  ∃ j, RuleLevelSpecAt h L startSym R r j

/-- Helper: unique level index from membership in `L a ∩ L b`. -/
private theorem level_eq_of_mem_inter {h : ℕ} {L : ℕ → Set ℕ}
    (hdisj : ∀ i j, i ≤ h → j ≤ h → i ≠ j → Disjoint (L i) (L j))
    {a b s : ℕ} (ha : a ≤ h) (hb : b ≤ h) (hsa : s ∈ L a) (hsb : s ∈ L b) : a = b := by
  by_contra hne
  exact Set.disjoint_left.mp (hdisj a b ha hb hne) hsa hsb

/-- Helper: second-to-last element of a list ending with `[a, b]` is `a`. -/
private theorem getElem_penult_of_pair_suffix {rhs : List ℕ} {a b : ℕ}
    (hsuf : [a, b] <:+ rhs) (h2 : 2 ≤ rhs.length) :
    rhs[rhs.length - 2]'(by omega) = a := by
  have hsplit := take_sub_two_append_pair hsuf
  have hget :
      (rhs.take (rhs.length - 2) ++ [a, b])[rhs.length - 2]'(by rw [hsplit]; omega) = a := by
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_take, Nat.min_eq_left (by omega : rhs.length - 2 ≤ rhs.length),
      Nat.sub_self, List.getElem_cons_zero]
  simpa only [hsplit] using hget

/-- Helper: last element of a list ending with `[a, b]` is `b`. -/
private theorem getElem_last_of_pair_suffix {rhs : List ℕ} {a b : ℕ}
    (hsuf : [a, b] <:+ rhs) (h2 : 2 ≤ rhs.length) :
    rhs[rhs.length - 1]'(by omega) = b := by
  have hsplit := take_sub_two_append_pair hsuf
  have hget :
      (rhs.take (rhs.length - 2) ++ [a, b])[rhs.length - 1]'(by rw [hsplit]; omega) = b := by
    rw [List.getElem_append_right (by simp; omega)]
    have hsub : rhs.length - 1 - (rhs.length - 2) = 1 := by omega
    simp only [List.length_take, Nat.min_eq_left (by omega : rhs.length - 2 ≤ rhs.length),
      hsub, List.getElem_cons_succ, List.getElem_cons_zero]
  simpa only [hsplit] using hget

/-- `RuleLevelSpec` is preserved across every valid `spStep`. -/
private theorem ruleLevelSpec_spStep {h : ℕ} {L : ℕ → Set ℕ} {startSym : ℕ} {R : List Rule}
    {a b : ℕ}
    (hdisj : ∀ i j, i ≤ h → j ≤ h → i ≠ j → Disjoint (L i) (L j))
    (hsym_bound : ∀ j ≤ h, ∀ s ∈ L j, s < freshSymbol R)
    (hstart_bound : startSym < freshSymbol R)
    (hred : IsSPReduciblePair R a b)
    (hspec : ∀ r ∈ R, RuleLevelSpec h L startSym R r) :
    ∀ r ∈ spStep R a b, RuleLevelSpec h L startSym (spStep R a b) r := by
  obtain ⟨_, r_wit, hr_wit, h3_wit, hsuf_wit⟩ := isSPReduciblePair_iff.mp hred
  obtain ⟨j₀, hwit⟩ := hspec r_wit hr_wit
  have ha_mem : a ∈ L (j₀ - 1) := by
    have ha_eq := getElem_penult_of_pair_suffix hsuf_wit (by omega)
    rw [← ha_eq]
    exact hwit.nonlast_mem (r_wit.rhs.length - 2) (by omega)
  let z := spTargetId R a b
  have hz_mem : ⟨z, [a, b]⟩ ∈ spStep R a b := spStep_target_rule_mem
  have hmono_rz : ∀ (rz : Rule), rz ∈ R → rz.rhs.length = 2 → rz ∈ spStep R a b :=
    fun rz hrz hlen => spStep_mem_of_length_le_two hrz (by omega)
  have hmapped : ∀ r' ∈ R,
      RuleLevelSpec h L startSym (spStep R a b)
        ⟨r'.lhs, replaceTrailingPair a b z r'.rhs⟩ := by
    intro r' hr'
    obtain ⟨j, hr'_spec⟩ := hspec r' hr'
    by_cases hc : 3 ≤ r'.rhs.length ∧ [a, b] <:+ r'.rhs
    · have ha_j : a ∈ L (j - 1) := by
        have ha_eq := getElem_penult_of_pair_suffix hc.2 (by omega)
        rw [← ha_eq]
        exact hr'_spec.nonlast_mem (r'.rhs.length - 2) (by omega)
      have hjeq : j = j₀ := by
        have := level_eq_of_mem_inter hdisj (a := j - 1) (b := j₀ - 1)
          (by have := hr'_spec.le_succ_h; omega) (by have := hwit.le_succ_h; omega) ha_j ha_mem
        have := hr'_spec.one_le; have := hwit.one_le; omega
      have hrep : replaceTrailingPair a b z r'.rhs = r'.rhs.take (r'.rhs.length - 2) ++ [z] :=
        replaceTrailingPair_of_pos hc.1 hc.2
      have hlen_new : (replaceTrailingPair a b z r'.rhs).length = r'.rhs.length - 1 :=
        length_replaceTrailingPair_of_pos hc.1 hc.2
      refine ⟨j, hr'_spec.one_le, hr'_spec.le_succ_h, by simp only [hlen_new]; omega, ?_, ?_, ?_⟩
      · intro t ht
        have ht' : t + 1 < r'.rhs.length - 1 := by simpa only [hlen_new] using ht
        change (replaceTrailingPair a b z r'.rhs)[t]'(by rw [hlen_new]; omega) ∈ L (j - 1)
        have hlt_take : t < (r'.rhs.take (r'.rhs.length - 2)).length := by
          simp only [List.length_take]; omega
        have hget : (replaceTrailingPair a b z r'.rhs)[t]'(by rw [hlen_new]; omega) =
            r'.rhs[t]'(by omega) := by
          simp only [hrep]
          rw [List.getElem_append_left hlt_take, List.getElem_take]
        rw [hget]
        exact hr'_spec.nonlast_mem t (by omega)
      · right
        have hget_last :
            (replaceTrailingPair a b z r'.rhs)[(replaceTrailingPair a b z r'.rhs).length - 1]'(by
              rw [hlen_new]; omega) = z := by
          simp only [hrep]
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_take,
            Nat.min_eq_left (by omega : r'.rhs.length - 2 ≤ r'.rhs.length),
            List.length_append, List.length_singleton]
          simp
        refine ⟨⟨z, [a, b]⟩, hz_mem, by simpa using hget_last.symm, rfl, ?_⟩
        simpa [hjeq] using ha_mem
      · rcases hr'_spec.lhs_class with h1 | h2 | ⟨_, _, h2len⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · have := hc.1; omega
    · have hrep : replaceTrailingPair a b z r'.rhs = r'.rhs := replaceTrailingPair_of_neg hc
      have hrule_eq : (⟨r'.lhs, replaceTrailingPair a b z r'.rhs⟩ : Rule) = r' := by
        cases r'; simp only [hrep]
      rw [hrule_eq]
      refine ⟨j, hr'_spec.one_le, hr'_spec.le_succ_h, hr'_spec.two_le,
        hr'_spec.nonlast_mem, ?_, hr'_spec.lhs_class⟩
      rcases hr'_spec.last_mem with hL_last | ⟨rz, hrz, hrz_lhs, hrz_len, hrz_0⟩
      · exact Or.inl hL_last
      · exact Or.inr ⟨rz, hmono_rz rz hrz hrz_len, hrz_lhs, hrz_len, hrz_0⟩
  intro r hr
  by_cases hnone : ∀ r' ∈ R, r'.rhs ≠ [a, b]
  · rw [spStep_of_forall_rhs_ne hnone, List.mem_append, List.mem_map, List.mem_singleton] at hr
    rcases hr with ⟨r', hr', rfl⟩ | rfl
    · have htid : spTargetId R a b = freshSymbol R := spTargetId_of_forall_rhs_ne hnone
      simpa [z, htid] using hmapped r' hr'
    · have hb_eq : r_wit.rhs[r_wit.rhs.length - 1]'(by omega) = b :=
        getElem_last_of_pair_suffix hsuf_wit (by omega)
      have hb_case : b ∈ L (j₀ - 1) ∨
          ∃ (rz : Rule), rz ∈ spStep R a b ∧ rz.lhs = b ∧
            ∃ (hlen : rz.rhs.length = 2), rz.rhs[0]'(by omega) ∈ L (j₀ - 1) := by
        rcases hwit.last_mem with hLb | ⟨rz, hrz, hrz_lhs, hrz_len, hrz_0⟩
        · exact Or.inl (hb_eq ▸ hLb)
        · exact Or.inr ⟨rz, hmono_rz rz hrz hrz_len, hrz_lhs.trans hb_eq, hrz_len, hrz_0⟩
      refine ⟨j₀, hwit.one_le, hwit.le_succ_h, by simp, ?_, ?_, ?_⟩
      · intro t ht
        have : t = 0 := by simp at ht; omega
        subst this
        simpa using ha_mem
      · simpa using hb_case
      · right; right
        refine ⟨ne_of_gt hstart_bound, ?_, rfl⟩
        intro m hm hmem
        exact lt_irrefl _ (hsym_bound m hm _ hmem)
  · push Not at hnone
    have hmem_map : r ∈ R.map fun r' => ⟨r'.lhs, replaceTrailingPair a b z r'.rhs⟩ := by
      simpa only [spStep_of_exists_rhs_eq hnone, z] using hr
    rcases List.mem_map.mp hmem_map with ⟨r', hr', rfl⟩
    exact hmapped r' hr'

/-- `RuleLevelSpec` holds across any `SPReduces R₀ R` from a `LevelHomogeneous` grammar `R₀`. -/
theorem ruleLevelSpec_of_spReduces {h : ℕ} {L : ℕ → Set ℕ} {startSym : ℕ} {R₀ R : List Rule}
    (hlh : LevelHomogeneous h L startSym R₀) (hred : SPReduces R₀ R) :
    (∀ r ∈ R, RuleLevelSpec h L startSym R r) ∧
    (R.map Rule.lhs).Nodup ∧
    (∀ j ≤ h, ∀ s ∈ L j, s < freshSymbol R) ∧
    startSym < freshSymbol R := by
  have hinit : (∀ r ∈ R₀, RuleLevelSpec h L startSym R₀ r) ∧
      (R₀.map Rule.lhs).Nodup ∧
      (∀ j ≤ h, ∀ s ∈ L j, s < freshSymbol R₀) ∧
      startSym < freshSymbol R₀ := by
    refine ⟨fun r hr => ?_, hlh.rules_nodup, hlh.symbols_bounded, hlh.start_bounded⟩
    have hlen2 := hlh.rules_two_le r hr
    rcases hlh.level_spec r hr with ⟨hlhs, hrhs⟩ | ⟨i, hi1, hih, hlhs, hrhs⟩
    · refine ⟨h + 1, by omega, le_rfl, hlen2, ?_, ?_, Or.inl ⟨hlhs, rfl⟩⟩
      · intro t ht; exact hrhs _ (List.getElem_mem (by omega))
      · exact Or.inl (hrhs _ (List.getElem_mem (by omega)))
    · refine ⟨i, hi1, by omega, hlen2, ?_, ?_, Or.inr (Or.inl ⟨hih, hlhs⟩)⟩
      · intro t ht; exact hrhs _ (List.getElem_mem (by omega))
      · exact Or.inl (hrhs _ (List.getElem_mem (by omega)))
  refine SPReduces.induction
    (P := fun R =>
      (∀ r ∈ R, RuleLevelSpec h L startSym R r) ∧
      (R.map Rule.lhs).Nodup ∧
      (∀ j ≤ h, ∀ s ∈ L j, s < freshSymbol R) ∧
      startSym < freshSymbol R)
    hred hinit ?_
  intro R₁ a b _ hpair ih
  rcases ih with ⟨hspec, hnd, hsb, hst⟩
  have hle : freshSymbol R₁ ≤ freshSymbol (spStep R₁ a b) := freshSymbol_le_spStep
  exact ⟨ruleLevelSpec_spStep hlh.pairwise_disjoint hsb hst hpair hspec,
    spStep_preserves_nodup_lhs hnd,
    fun j hj s hs => lt_of_lt_of_le (hsb j hj s hs) hle,
    lt_of_lt_of_le hst hle⟩

/-- The Lemma 5 (`\label{lem:lmsnode}`, `main.tex:193-195`) parse-tree recognition criterion for
iteration `i` at child index `idx` of parent rule `p` expanding via rule `rv`:
the leftmost child of `rv` lies in `L (i - 1)`, and either `idx = 0` (`v` is the leftmost child of
its parent) or the left sibling `p.rhs[idx - 1]` is not in `L (i - 1)`. -/
def SatisfiesLemma5 (L : ℕ → Set ℕ) (i : ℕ) (p : Rule) (idx : ℕ) (hidx : idx < p.rhs.length)
    (rv : Rule) (hrv : 0 < rv.rhs.length) : Prop :=
  rv.rhs[0]'hrv ∈ L (i - 1) ∧
    (idx = 0 ∨ p.rhs[idx - 1]'(by omega) ∉ L (i - 1))

/-- Child index `idx` of parent rule `p ∈ R` encodes an `LMSg` occurrence produced in iteration `i`
(`1 ≤ i ≤ h`) — as opposed to a pure-SP occurrence or a dual-context SP occurrence — iff
`p.rhs[idx] ∈ L i` AND `p`'s non-last children lie in `L i` (i.e., `p` belongs to level `i + 1`,
not level `i`). -/
def IsLMSGOccurrence (L : ℕ → Set ℕ) (i : ℕ) (p : Rule) (idx : ℕ) (hidx : idx < p.rhs.length) :
    Prop :=
  p.rhs[idx]'hidx ∈ L i ∧
    ∀ (t : ℕ) (ht : t + 1 < p.rhs.length), p.rhs[t]'(by omega) ∈ L i

/-- **Lemma 5 (`\label{lem:lmsnode}`, `main.tex:193-199`) — sharp bidirectional characterization
under level-homogeneous `LMSg`**: in any SP-reduced grammar `R` obtained from a level-homogeneous
`LMSg` grammar `R₀`, for every iteration `i` (`1 ≤ i ≤ h`), every parent rule `p ∈ R`, every child
index `idx < p.rhs.length`, and every rule `rv ∈ R` expanding `p.rhs[idx]`, the Lemma 5 criterion
holds **if and only if** child `idx` of `p` encodes an occurrence of an `LMSg` nonterminal produced
in iteration `i`. (Both pure-SP nodes and dual-context nonterminals occurring in SP position are
excluded.) -/
theorem lemma_lmsnode {h : ℕ} {L : ℕ → Set ℕ} {startSym : ℕ} {R₀ R : List Rule}
    (hlh : LevelHomogeneous h L startSym R₀) (hred : SPReduces R₀ R)
    {i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h)
    {p rv : Rule} (hp : p ∈ R) (hrv : rv ∈ R)
    {idx : ℕ} (hidx : idx < p.rhs.length) (hmatch : rv.lhs = p.rhs[idx]'hidx)
    (hrv_pos : 0 < rv.rhs.length) :
    SatisfiesLemma5 L i p idx hidx rv hrv_pos ↔ IsLMSGOccurrence L i p idx hidx := by
  obtain ⟨hspec, hnd, _, _⟩ := ruleLevelSpec_of_spReduces hlh hred
  obtain ⟨jp, hp_spec⟩ := hspec p hp
  obtain ⟨jv, hv_spec⟩ := hspec rv hrv
  have hjp1 : 1 ≤ jp := hp_spec.one_le
  have hjph : jp ≤ h + 1 := hp_spec.le_succ_h
  have hjv1 : 1 ≤ jv := hv_spec.one_le
  have hjvh : jv ≤ h + 1 := hv_spec.le_succ_h
  have hp2 : 2 ≤ p.rhs.length := hp_spec.two_le
  have hv2 : 2 ≤ rv.rhs.length := hv_spec.two_le
  have hv0_mem : rv.rhs[0]'hrv_pos ∈ L (jv - 1) := hv_spec.nonlast_mem 0 (by omega)
  constructor
  · rintro ⟨hleft_mem, hno_sib⟩
    have hjv_eq : jv = i := by
      have := level_eq_of_mem_inter hlh.pairwise_disjoint (a := jv - 1) (b := i - 1)
        (by omega) (by omega) hv0_mem hleft_mem
      omega
    have hjp_ne_i : jp ≠ i := by
      intro hjp_eq
      by_cases hidx0 : idx = 0
      · have hmem_prev : rv.lhs ∈ L (i - 1) := by
          rw [hmatch]; simp only [hidx0]; simpa [hjp_eq] using hp_spec.nonlast_mem 0 (by omega)
        rcases hv_spec.lhs_class with ⟨hstart, _⟩ | ⟨_, hmem_cur⟩ | ⟨_, hnotL, _⟩
        · exact hlh.start_fresh (i - 1) (by omega) (hstart ▸ hmem_prev)
        · have := level_eq_of_mem_inter hlh.pairwise_disjoint (a := i - 1) (b := i)
            (by omega) hih hmem_prev (by simpa [hjv_eq] using hmem_cur)
          omega
        · exact hnotL (i - 1) (by omega) hmem_prev
      · rcases hno_sib with rfl | hsib
        · exact hidx0 rfl
        · exact hsib (by simpa [hjp_eq] using hp_spec.nonlast_mem (idx - 1) (by omega))
    have hmem_jp : p.rhs[idx]'hidx ∈ L (jp - 1) := by
      by_cases hlt : idx + 1 < p.rhs.length
      · exact hp_spec.nonlast_mem idx hlt
      · have hlast_idx : idx = p.rhs.length - 1 := by omega
        rcases hp_spec.last_mem with hL_last | ⟨rz, hrz, hrz_lhs, hrz_len, hrz_0⟩
        · simpa only [hlast_idx] using hL_last
        · exfalso
          have hrz_eq : rz = rv :=
            rule_eq_of_lhs_eq hnd hrz hrv
              (hrz_lhs.trans (by simp only [← hlast_idx]; exact hmatch.symm))
          subst hrz_eq
          have := level_eq_of_mem_inter hlh.pairwise_disjoint (a := i - 1) (b := jp - 1)
            (by omega) (by omega) hleft_mem hrz_0
          exact hjp_ne_i (by omega)
    rw [← hmatch] at hmem_jp
    rcases hv_spec.lhs_class with ⟨hstart, _⟩ | ⟨_, hmem_jv⟩ | ⟨_, hnotL, _⟩
    · exact absurd (hstart ▸ hmem_jp) (hlh.start_fresh (jp - 1) (by omega))
    · have hmem_i : rv.lhs ∈ L i := by simpa [hjv_eq] using hmem_jv
      have hjp_eq : jp - 1 = i :=
        level_eq_of_mem_inter hlh.pairwise_disjoint (a := jp - 1) (b := i)
          (by omega) hih hmem_jp hmem_i
      refine ⟨hmatch ▸ hmem_i, fun t ht => ?_⟩
      simpa [hjp_eq] using hp_spec.nonlast_mem t ht
    · exact absurd hmem_jp (hnotL (jp - 1) (by omega))
  · rintro ⟨hmem_i, hp_all_i⟩
    have hjv_eq : jv = i := by
      rw [← hmatch] at hmem_i
      rcases hv_spec.lhs_class with ⟨hstart, _⟩ | ⟨_, hmem_jv⟩ | ⟨_, hnotL, _⟩
      · exact absurd (hstart ▸ hmem_i) (hlh.start_fresh i hih)
      · exact level_eq_of_mem_inter hlh.pairwise_disjoint (a := jv) (b := i)
          (by omega) hih hmem_jv hmem_i
      · exact absurd hmem_i (hnotL i hih)
    refine ⟨by simpa [hjv_eq] using hv0_mem, ?_⟩
    by_cases hidx0 : idx = 0
    · exact Or.inl hidx0
    · right
      have hsib_i : p.rhs[idx - 1]'(by omega) ∈ L i := hp_all_i (idx - 1) (by omega)
      intro hsib_prev
      have := level_eq_of_mem_inter hlh.pairwise_disjoint (a := i) (b := i - 1)
        hih (by omega) hsib_i hsib_prev
      omega

/-- Grammar tree $\mathsf{GT}(\mathcal{G})$ (`main.tex:171-173`): pruned parse tree in which each
internal node carries a rule `r ∈ R` (keeping at most one internal node per nonterminal, and for
dual-context nonterminals only expanding at `LMSg` occurrences) while repeated or terminal
occurrences are leaves. -/
inductive GrammarTree where
  /-- Leaf labeled by a terminal or a pointer to an existing internal node identifier. -/
  | leaf (sym : ℕ) : GrammarTree
  /-- Internal node labeled by `sym` with ordered children in $\mathsf{GT}(\mathcal{G})$. -/
  | internal (sym : ℕ) (children : List GrammarTree) : GrammarTree
  deriving Repr

/-- Root symbol of a `GrammarTree`. -/
def GrammarTree.root : GrammarTree → ℕ
  | GrammarTree.leaf sym => sym
  | GrammarTree.internal sym _ => sym

/-- Validity of a `GrammarTree` with respect to rule set `R`: every internal node matches a rule
`r ∈ R` (`children.map root = r.rhs`). -/
inductive IsValidGrammarTree (R : List Rule) : GrammarTree → Prop where
  | leaf (sym : ℕ) : IsValidGrammarTree R (GrammarTree.leaf sym)
  | internal (sym : ℕ) (children : List GrammarTree) (r : Rule) :
      r ∈ R → r.lhs = sym → children.map GrammarTree.root = r.rhs →
      (∀ c ∈ children, IsValidGrammarTree R c) →
      IsValidGrammarTree R (GrammarTree.internal sym children)

/-- **Lemma 5 on $\mathsf{GT}(\mathcal{G})$ (`main.tex:193-199`)**: for any valid grammar tree
node `GrammarTree.internal pSym pChildren` of an SP-reduced level-homogeneous grammar `R` and any
internal child `v = pChildren[idx] = GrammarTree.internal vSym vChildren`, the Lemma 5 criterion
read directly from the grammar tree (leftmost child of `v` in `L (i - 1)`, and either `idx = 0` or
left sibling of `v` not in `L (i - 1)`) characterizes `LMSg` occurrences of iteration `i`. -/
theorem lemma_lmsnode_grammarTree {h : ℕ} {L : ℕ → Set ℕ} {startSym : ℕ} {R₀ R : List Rule}
    (hlh : LevelHomogeneous h L startSym R₀) (hred : SPReduces R₀ R)
    {i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h)
    {pSym vSym : ℕ} {pChildren vChildren : List GrammarTree}
    (hgt : IsValidGrammarTree R (GrammarTree.internal pSym pChildren))
    {idx : ℕ} (hidx : idx < pChildren.length)
    (hv_eq : pChildren[idx]'hidx = GrammarTree.internal vSym vChildren)
    (hv_pos : 0 < vChildren.length) :
    ((vChildren[0]'hv_pos).root ∈ L (i - 1) ∧
      (idx = 0 ∨ (pChildren[idx - 1]'(by omega)).root ∉ L (i - 1))) ↔
    ∃ (p : Rule) (hp_idx : idx < p.rhs.length),
      p ∈ R ∧ p.lhs = pSym ∧ p.rhs[idx]'hp_idx = vSym ∧ IsLMSGOccurrence L i p idx hp_idx := by
  cases hgt with
  | internal _ _ p hp hpl hpcs hch =>
    have hv_gt : IsValidGrammarTree R (GrammarTree.internal vSym vChildren) :=
      hv_eq ▸ hch _ (List.getElem_mem hidx)
    cases hv_gt with
    | internal _ _ rv hrv hrvl hrvcs _ =>
      have hplen : pChildren.length = p.rhs.length := by
        have := congrArg List.length hpcs; simpa using this
      have hvlen : vChildren.length = rv.rhs.length := by
        have := congrArg List.length hrvcs; simpa using this
      have hp_idx : idx < p.rhs.length := by omega
      have hrv_pos : 0 < rv.rhs.length := by omega
      have hmatch_sym : p.rhs[idx]'hp_idx = vSym := by
        have h := congrArg (fun l => l[idx]?) hpcs
        rw [List.getElem?_map, List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hp_idx,
          Option.map_some, Option.some.injEq, hv_eq] at h
        exact h.symm
      have hv0_eq : (vChildren[0]'hv_pos).root = rv.rhs[0]'hrv_pos := by
        have h := congrArg (fun l => l[0]?) hrvcs
        rw [List.getElem?_map, List.getElem?_eq_getElem hv_pos, List.getElem?_eq_getElem hrv_pos,
          Option.map_some, Option.some.injEq] at h
        exact h
      have hsib_eq : ∀ (_hpos : 0 < idx),
          (pChildren[idx - 1]'(by omega)).root = p.rhs[idx - 1]'(by omega) := by
        intro _hpos
        have h := congrArg (fun l => l[idx - 1]?) hpcs
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega), Option.map_some, Option.some.injEq] at h
        exact h
      have hlem := lemma_lmsnode hlh hred hi1 hih hp hrv hp_idx (hrvl.trans hmatch_sym.symm) hrv_pos
      have hcrit : ((vChildren[0]'hv_pos).root ∈ L (i - 1) ∧
            (idx = 0 ∨ (pChildren[idx - 1]'(by omega)).root ∉ L (i - 1))) ↔
          SatisfiesLemma5 L i p idx hp_idx rv hrv_pos := by
        simp only [SatisfiesLemma5, hv0_eq]
        by_cases h0 : idx = 0
        · simp [h0]
        · simp [h0, hsib_eq (by omega)]
      rw [hcrit, hlem]
      constructor
      · intro hocc
        exact ⟨p, hp_idx, hp, hpl, hmatch_sym, hocc⟩
      · rintro ⟨p', hp'_idx, hp', hp'l, _, hocc'⟩
        obtain ⟨_, hnd, _, _⟩ := ruleLevelSpec_of_spReduces hlh hred
        have hpeq : p' = p := rule_eq_of_lhs_eq hnd hp' hp (hp'l.trans hpl.symm)
        subst hpeq
        exact hocc'

/-- **$\mathsf{GLex}$ level-recovery soundness (`main.tex:179-201`)**: if every `LMSg` nonterminal
of iteration `i` (`1 ≤ i ≤ h`) occurs at least once in some level-`(i + 1)` parent rule of `R`,
then the set of `rv.lhs` satisfying Lemma 5 at iteration `i` is identical to `L i`. -/
theorem glex_recovers_levels {h : ℕ} {L : ℕ → Set ℕ} {startSym : ℕ} {R₀ R : List Rule}
    (hlh : LevelHomogeneous h L startSym R₀) (hred : SPReduces R₀ R)
    {i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h)
    (hreach : ∀ x ∈ L i, ∃ (p rv : Rule) (idx : ℕ) (hidx : idx < p.rhs.length),
      p ∈ R ∧ rv ∈ R ∧ rv.lhs = x ∧ p.rhs[idx]'hidx = x ∧ IsLMSGOccurrence L i p idx hidx) :
    { x : ℕ | ∃ (p rv : Rule) (idx : ℕ) (hidx : idx < p.rhs.length) (hrv_pos : 0 < rv.rhs.length),
      p ∈ R ∧ rv ∈ R ∧ rv.lhs = x ∧ rv.lhs = p.rhs[idx]'hidx ∧
      SatisfiesLemma5 L i p idx hidx rv hrv_pos } = L i := by
  obtain ⟨hspec, _, _, _⟩ := ruleLevelSpec_of_spReduces hlh hred
  ext x
  constructor
  · rintro ⟨p, rv, idx, hidx, hrv_pos, hp, hrv, rfl, hmatch, hsat⟩
    have hocc := (lemma_lmsnode hlh hred hi1 hih hp hrv hidx hmatch hrv_pos).mp hsat
    exact hmatch ▸ hocc.1
  · intro hx
    obtain ⟨p, rv, idx, hidx, hp, hrv, rfl, hmatch, hocc⟩ := hreach x hx
    obtain ⟨_, hv_spec⟩ := hspec rv hrv
    have hrv_pos : 0 < rv.rhs.length := by have := hv_spec.two_le; omega
    have hsat := (lemma_lmsnode hlh hred hi1 hih hp hrv hidx hmatch.symm hrv_pos).mpr hocc
    exact ⟨p, rv, idx, hidx, hrv_pos, hp, hrv, rfl, hmatch.symm, hsat⟩

/-- **Counterexample to Lemma 5 under cross-level symbol transfer (`main.tex:163-165, 193-199`)**:
when a symbol `t ∈ L 0` (terminal `0`) is transferred across levels into an iteration-2 `LMSg`
rule `X → [0, 2, 3]` alongside `Y → [4, 2, 3]` (with `2, 3, 4 ∈ L 1` and `X = 5, Y = 6 ∈ L 2`,
start rule `S = 7 → [5, 6]`), SP reduction creates a pure-SP rule `Z = freshSymbol R₀ → [2, 3]`
and reduces `X → [0, Z]`, `Y → [4, Z]`. In the resulting SP normal form:
1. The pure-SP node `Z` (right child of `X`) satisfies `SatisfiesLemma5 L 2`, yet `Z ∉ L 2`.
2. The iteration-2 `LMSg` node `X = 5` (leftmost child of `S`) satisfies `SatisfiesLemma5 L 1`,
   yet `X ∉ L 1`. -/
theorem lemma_lmsnode_transfer_counterexample :
    let L : ℕ → Set ℕ := fun
      | 0 => {0, 1}
      | 1 => {2, 3, 4}
      | 2 => {5, 6}
      | _ => ∅
    let R₀ : List Rule := [⟨5, [0, 2, 3]⟩, ⟨6, [4, 2, 3]⟩, ⟨7, [5, 6]⟩]
    let R₁ : List Rule := spStep R₀ 2 3
    IsSPReduciblePair R₀ 2 3 ∧
    IsSPNormalForm R₁ ∧
    (∃ (rX rZ : Rule) (_hX : rX ∈ R₁) (_hZ : rZ ∈ R₁)
      (hidx : 1 < rX.rhs.length) (hrZ : 0 < rZ.rhs.length),
      rZ.lhs = rX.rhs[1]'hidx ∧
      SatisfiesLemma5 L 2 rX 1 hidx rZ hrZ ∧
      rZ.lhs ∉ L 2) ∧
    (∃ (rS rX : Rule) (_hS : rS ∈ R₁) (_hX : rX ∈ R₁)
      (hidx : 0 < rS.rhs.length) (hrX : 0 < rX.rhs.length),
      rX.lhs = rS.rhs[0]'hidx ∧
      SatisfiesLemma5 L 1 rS 0 hidx rX hrX ∧
      rX.lhs ∉ L 1) := by
  intro L R₀ R₁
  set z := freshSymbol R₀
  have hz_gt : 7 < z := lhs_lt_freshSymbol (r := ⟨7, [5, 6]⟩) (by simp [R₀])
  have hnone : ∀ r ∈ R₀, r.rhs ≠ [2, 3] := by
    intro r hr
    simp only [R₀, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  have hR₁ : R₁ = [⟨5, [0, z]⟩, ⟨6, [4, z]⟩, ⟨7, [5, 6]⟩, ⟨z, [2, 3]⟩] := by
    change spStep R₀ 2 3 = _
    rw [spStep_of_forall_rhs_ne hnone]
    simp only [R₀, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    have hr1 : replaceTrailingPair 2 3 z [0, 2, 3] = [0, z] := by
      simpa using replaceTrailingPair_of_pos (a := 2) (b := 3) (z := z) (rhs := [0, 2, 3])
        (by simp) ⟨[0], rfl⟩
    have hr2 : replaceTrailingPair 2 3 z [4, 2, 3] = [4, z] := by
      simpa using replaceTrailingPair_of_pos (a := 2) (b := 3) (z := z) (rhs := [4, 2, 3])
        (by simp) ⟨[4], rfl⟩
    have hr3 : replaceTrailingPair 2 3 z [5, 6] = [5, 6] :=
      replaceTrailingPair_of_neg (by simp)
    rw [hr1, hr2, hr3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isSPReduciblePair_iff]
    refine ⟨by decide, ⟨⟨5, [0, 2, 3]⟩, by simp [R₀], by simp, ⟨[0], rfl⟩⟩⟩
  · rw [isSPNormalForm_iff]
    intro a b hred
    obtain ⟨_, r, hr, h3, _⟩ := isSPReduciblePair_iff.mp hred
    rw [hR₁] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp at h3
  · refine ⟨⟨5, [0, z]⟩, ⟨z, [2, 3]⟩, by rw [hR₁]; simp, by rw [hR₁]; simp,
      by simp, by simp, rfl, ⟨by simp [L], Or.inr (by simp [L])⟩, ?_⟩
    simp only [L, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · refine ⟨⟨7, [5, 6]⟩, ⟨5, [0, z]⟩, by rw [hR₁]; simp, by rw [hR₁]; simp,
      by simp, by simp, rfl, ⟨by simp [L], Or.inl rfl⟩, by simp [L]⟩

/-- Concrete non-degenerate joint witness for `lemma_stair` (Lemma 4) and `lemma_lmsnode`
(Lemma 5) on a 2-level level-homogeneous `LMSg` grammar with dual-context reuse (`12 → [2, 3]`):
`R₀` reduces in 2 SP steps to the normal form `R₂`, `lemma_stair` decomposes the concrete parse
tree of `10` into its 3-symbol right-leaning stair, and `lemma_lmsnode` accepts the `LMSg`
occurrence of `12` under root `20` while rejecting the SP occurrence of `12` under fresh `z`. -/
theorem witness_lemma_stair_and_lmsnode :
    let L : ℕ → Set ℕ := fun
      | 0 => {0, 1, 2, 3, 4}
      | 1 => {10, 11, 12}
      | _ => ∅
    let R₀ : List Rule := [
      ⟨10, [0, 1, 2, 3]⟩,
      ⟨11, [4, 1, 2, 3]⟩,
      ⟨12, [2, 3]⟩,
      ⟨20, [10, 11, 12]⟩
    ]
    let R₁ := spStep R₀ 2 3
    let R₂ := spStep R₁ 1 12
    let z := freshSymbol R₁
    LevelHomogeneous 1 L 20 R₀ ∧
      SPReduces R₀ R₂ ∧
      IsSPNormalForm R₂ ∧
      (∃ (m : ℕ) (pre : List ParseTree) (st : ParseTree),
        1 ≤ m ∧ m ≤ 1 ∧
        ParseTree.node 10
          [ParseTree.leaf 0,
           ParseTree.node z
             [ParseTree.leaf 1,
              ParseTree.node 12 [ParseTree.leaf 2, ParseTree.leaf 3]]] =
          ParseTree.node 10 (pre ++ [st]) ∧
        pre.map ParseTree.root = [0, 1, 2, 3].take m ∧
        IsRightStair ([0, 1, 2, 3].drop m) st ∧
        ∃ t_k, (Option.bind · ParseTree.rightChild)^[1 - m] (some st) = some t_k ∧
          IsRightStair ([0, 1, 2, 3].drop 1) t_k) ∧
      (SatisfiesLemma5 L 1 ⟨20, [10, 11, 12]⟩ 2 (by simp) ⟨12, [2, 3]⟩ (by simp) ∧
        IsLMSGOccurrence L 1 ⟨20, [10, 11, 12]⟩ 2 (by simp)) ∧
      (¬SatisfiesLemma5 L 1 ⟨z, [1, 12]⟩ 1 (by simp) ⟨12, [2, 3]⟩ (by simp) ∧
        ¬IsLMSGOccurrence L 1 ⟨z, [1, 12]⟩ 1 (by simp)) := by
  intro L R₀ R₁ R₂ z
  have hfresh : 20 < freshSymbol R₀ := lhs_lt_freshSymbol (r := ⟨20, [10, 11, 12]⟩) (by simp [R₀])
  have hlh : LevelHomogeneous 1 L 20 R₀ := by
    refine ⟨?_, ?_, ?_, ?_, hfresh, by decide, ?_, ?_⟩
    · intro i j hi hj hne
      rcases i with _ | _ | _
      · rcases j with _ | _ | _
        · exact absurd rfl hne
        · rw [Set.disjoint_left]; intro x hx1 hx2; simp [L] at hx1 hx2; omega
        · omega
      · rcases j with _ | _ | _
        · rw [Set.disjoint_left]; intro x hx1 hx2; simp [L] at hx1 hx2; omega
        · exact absurd rfl hne
        · omega
      · omega
    · intro j hj
      rcases j with _ | _ | _ <;> first | omega | (simp [L])
    · intro r hr
      simp only [R₀, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [L]
    · intro j hj s hs
      rcases j with _ | _ | _
      · simp [L] at hs; omega
      · simp [L] at hs; omega
      · omega
    · intro r hr
      simp only [R₀, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp
    · intro r hr
      simp only [R₀, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨1, le_rfl, le_rfl, by simp [L], fun s hs => by simp [L] at hs ⊢; omega⟩
      · exact Or.inr ⟨1, le_rfl, le_rfl, by simp [L], fun s hs => by simp [L] at hs ⊢; omega⟩
      · exact Or.inr ⟨1, le_rfl, le_rfl, by simp [L], fun s hs => by simp [L] at hs ⊢; omega⟩
      · exact Or.inl ⟨rfl, fun s hs => by simp [L] at hs ⊢; omega⟩
  have htid1 : spTargetId R₀ 2 3 = 12 := by
    refine spTargetId_eq_of_unique_rhs_eq (r₀ := ⟨12, [2, 3]⟩) (by simp [R₀]) rfl
      fun r hr hreq => ?_
    simp only [R₀, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp at hreq
    · simp at hreq
    · rfl
    · simp at hreq
  have hR₁ : R₁ = [⟨10, [0, 1, 12]⟩, ⟨11, [4, 1, 12]⟩, ⟨12, [2, 3]⟩, ⟨20, [10, 11, 12]⟩] := by
    change spStep R₀ 2 3 = _
    rw [spStep_of_exists_rhs_eq ⟨⟨12, [2, 3]⟩, by simp [R₀], rfl⟩, htid1]
    simp only [R₀, List.map_cons, List.map_nil]
    have h1 : replaceTrailingPair 2 3 12 [0, 1, 2, 3] = [0, 1, 12] := by
      simpa using replaceTrailingPair_of_pos (a := 2) (b := 3) (z := 12) (rhs := [0, 1, 2, 3])
        (by simp) ⟨[0, 1], rfl⟩
    have h2 : replaceTrailingPair 2 3 12 [4, 1, 2, 3] = [4, 1, 12] := by
      simpa using replaceTrailingPair_of_pos (a := 2) (b := 3) (z := 12) (rhs := [4, 1, 2, 3])
        (by simp) ⟨[4, 1], rfl⟩
    have h3 : replaceTrailingPair 2 3 12 [2, 3] = [2, 3] := replaceTrailingPair_of_neg (by simp)
    have h4 : replaceTrailingPair 2 3 12 [10, 11, 12] = [10, 11, 12] :=
      replaceTrailingPair_of_neg (by decide)
    rw [h1, h2, h3, h4]
  have hnone1 : ∀ r ∈ R₁, r.rhs ≠ [1, 12] := by
    intro r hr
    rw [hR₁] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  have hz_gt : 20 < z := lhs_lt_freshSymbol (r := ⟨20, [10, 11, 12]⟩) (by rw [hR₁]; simp)
  have hR₂ : R₂ =
      [⟨10, [0, z]⟩, ⟨11, [4, z]⟩, ⟨12, [2, 3]⟩, ⟨20, [10, 11, 12]⟩, ⟨z, [1, 12]⟩] := by
    change spStep R₁ 1 12 = _
    rw [spStep_of_forall_rhs_ne hnone1]
    change (R₁.map fun r : Rule => (⟨r.lhs, replaceTrailingPair 1 12 z r.rhs⟩ : Rule)) ++
      [⟨z, [1, 12]⟩] = _
    rw [hR₁]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    have h1 : replaceTrailingPair 1 12 z [0, 1, 12] = [0, z] := by
      simpa using replaceTrailingPair_of_pos (a := 1) (b := 12) (z := z) (rhs := [0, 1, 12])
        (by simp) ⟨[0], rfl⟩
    have h2 : replaceTrailingPair 1 12 z [4, 1, 12] = [4, z] := by
      simpa using replaceTrailingPair_of_pos (a := 1) (b := 12) (z := z) (rhs := [4, 1, 12])
        (by simp) ⟨[4], rfl⟩
    have h3 : replaceTrailingPair 1 12 z [2, 3] = [2, 3] := replaceTrailingPair_of_neg (by simp)
    have h4 : replaceTrailingPair 1 12 z [10, 11, 12] = [10, 11, 12] :=
      replaceTrailingPair_of_neg (by decide)
    rw [h1, h2, h3, h4]
  have hred1 : IsSPReduciblePair R₀ 2 3 := by
    rw [isSPReduciblePair_iff]
    exact ⟨by decide, ⟨⟨10, [0, 1, 2, 3]⟩, by simp [R₀], by simp, ⟨[0, 1], rfl⟩⟩⟩
  have hred2 : IsSPReduciblePair R₁ 1 12 := by
    rw [isSPReduciblePair_iff, hR₁]
    exact ⟨by decide, ⟨⟨10, [0, 1, 12]⟩, by simp, by simp, ⟨[0], rfl⟩⟩⟩
  have hred : SPReduces R₀ R₂ :=
    (SPReduces.single hred1).tail hred2
  have hnf : IsSPNormalForm R₂ := by
    rw [isSPNormalForm_iff]
    intro a b hpair
    obtain ⟨hcnt, r, hr, h3, hsuf⟩ := isSPReduciblePair_iff.mp hpair
    rw [hR₂] at hr hcnt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · simp at h3
    · simp at h3
    · simp at h3
    · have hab : [a, b] = [11, 12] := by
        rcases hsuf with ⟨p, hp⟩
        have hplen : p.length = 1 := by
          have := congrArg List.length hp; simp at this; omega
        cases p with
        | nil => simp at hplen
        | cons x xs =>
          cases xs with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp
            simp [hp.2.1, hp.2.2]
          | cons _ _ => simp at hplen
      rw [hab] at hcnt
      have hne1 : ¬([11, 12] <:+ [0, z]) := by
        rintro ⟨p, hp⟩
        have hp0 : p = [] := by have hlen := congrArg List.length hp; simpa using hlen
        subst hp0
        simp at hp
      have hne2 : ¬([11, 12] <:+ [4, z]) := by
        rintro ⟨p, hp⟩
        have hp0 : p = [] := by have hlen := congrArg List.length hp; simpa using hlen
        subst hp0
        simp at hp
      have hne3 : ¬([11, 12] <:+ [2, 3]) := by decide
      have hne4 : ¬([11, 12] <:+ [1, 12]) := by decide
      simp [hne1, hne2, hne3, hne4] at hcnt
    · simp at h3
  have hleaf : ∀ x ∈ ([0, 1, 2, 3] : List ℕ), IsParseTree R₂ (ParseTree.leaf x) := by
    intro x hx
    refine IsParseTree.leaf x fun r hr => ?_
    rw [hR₂] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      rcases hx with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have ht12 : IsParseTree R₂ (ParseTree.node 12 [ParseTree.leaf 2, ParseTree.leaf 3]) :=
    IsParseTree.node 12 _ ⟨12, [2, 3]⟩ (by rw [hR₂]; simp) rfl (by simp) (by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hleaf 2 (by simp)
      · exact hleaf 3 (by simp))
  have htz : IsParseTree R₂
      (ParseTree.node z
        [ParseTree.leaf 1, ParseTree.node 12 [ParseTree.leaf 2, ParseTree.leaf 3]]) :=
    IsParseTree.node z _ ⟨z, [1, 12]⟩ (by rw [hR₂]; simp) rfl (by simp) (by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hleaf 1 (by simp)
      · exact ht12)
  have ht10 : IsParseTree R₂
      (ParseTree.node 10
        [ParseTree.leaf 0,
         ParseTree.node z
           [ParseTree.leaf 1, ParseTree.node 12 [ParseTree.leaf 2, ParseTree.leaf 3]]]) :=
    IsParseTree.node 10 _ ⟨10, [0, z]⟩ (by rw [hR₂]; simp) rfl (by simp) (by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hleaf 0 (by simp)
      · exact htz)
  have hstair := lemma_stair hlh.rules_nodup hlh.rules_two_le hred hnf
    (rX := ⟨10, [0, 1, 2, 3]⟩) (rY := ⟨11, [4, 1, 2, 3]⟩)
    (by simp [R₀]) (by simp [R₀]) (by decide)
    (k := 1) le_rfl (by simp) ⟨[4], rfl⟩ ht10 (by simp)
  have hpos_sat : SatisfiesLemma5 L 1 ⟨20, [10, 11, 12]⟩ 2 (by simp) ⟨12, [2, 3]⟩ (by simp) :=
    ⟨by simp [L], Or.inr (by simp [L])⟩
  have hpos_occ : IsLMSGOccurrence L 1 ⟨20, [10, 11, 12]⟩ 2 (by simp) :=
    (lemma_lmsnode hlh hred le_rfl le_rfl (by rw [hR₂]; simp) (by rw [hR₂]; simp)
      (by simp) rfl (by simp)).mp hpos_sat
  have hneg_sat : ¬SatisfiesLemma5 L 1 ⟨z, [1, 12]⟩ 1 (by simp) ⟨12, [2, 3]⟩ (by simp) := by
    rintro ⟨_, h0 | hns⟩
    · simp at h0
    · exact hns (by simp [L])
  have hneg_occ : ¬IsLMSGOccurrence L 1 ⟨z, [1, 12]⟩ 1 (by simp) :=
    fun h => hneg_sat ((lemma_lmsnode hlh hred le_rfl le_rfl (by rw [hR₂]; simp)
      (by rw [hR₂]; simp) (by simp) rfl (by simp)).mpr h)
  exact ⟨hlh, hred, hnf, hstair, ⟨hpos_sat, hpos_occ⟩, ⟨hneg_sat, hneg_occ⟩⟩

end LevelHomogeneousAndLemma5

end Papers.arxiv_2011_07999
