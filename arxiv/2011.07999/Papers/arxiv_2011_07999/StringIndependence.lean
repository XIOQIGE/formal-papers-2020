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

public import Mathlib.Computability.ContextFreeGrammar
public import Papers.arxiv_2011_07999.LMS
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists

/-!
# Straight-Line Grammars, String Independence, Lemma 3, and Lemma 1 (`LMSg`)

This module formalizes Section 3 of Diego Díaz-Domínguez and Gonzalo Navarro, *A grammar
compressor for collections of reads with applications to the construction of the BWT*
(`arXiv:2011.07999`, `main.tex:124-160`):

* Acyclic deterministic context-free grammars (`SLGrammar`), bridged to Mathlib's canonical
  `ContextFreeGrammar` with a proof that `(G.toContextFreeGrammar).language = {G.expand}`.
* String collections `concatReads`, **Definition 4** (`\label{def:strind}`, `main.tex:148-150`,
  string-independent partitions), and **Lemma 3** (`\label{lem:suffs}`, `main.tex:154-160`,
  suffix phrases cannot be prefixes of other phrases in $\mathcal{D}^i$).
* Constructive iterative `LMSg` partitioning (`lmsPartitionRanges`, `lmsgStep`, `lmsgRun`) and
  general `LMSGHierarchy` (covering both single-string sentinel-terminated inputs and
  string-independent multi-read collections), together with **Lemma 1** (`\label{lem:gram}`,
  `main.tex:132-134`).

## Main definitions

* `SLGrammar`: acyclic deterministic grammar generating a single string (`main.tex:126`), with
  `SLGrammar.toContextFreeGrammar : SLGrammar α → ContextFreeGrammar α`.
* `concatReads`, `SpansAtMostOneRead`, `IsStringIndependent`, `IsSuffixPhrase`: string
  independence and suffix phrases (Definition 4, `main.tex:148-152`).
* `ValidLMSPartition`, `lmsPartitionRanges`, `lmsgStep`, `lmsgRun`, `LMSGHierarchy`: the
  iterative `LMSg` grammar construction (`main.tex:128-136`).

## Main results

* `SLGrammar.language_toContextFreeGrammar`: `(G.toContextFreeGrammar).language = {G.expand}`.
* `spansAtMostOneRead_of_infix_read` and `exists_read_infix_of_spansAtMostOneRead`: equivalence
  between `SpansAtMostOneRead` and spanning at most one read $T_j\$$ in `concatReads`.
* `lemma_suffs`: **Lemma 3** (`\label{lem:suffs}`, `main.tex:154-160`).
* `lemma_gram` and `lemma_gram_lmsgRun`: **Lemma 1** (`\label{lem:gram}`, `main.tex:132-134`) for
  arbitrary iterations `i ≥ 1` of `LMSg` (both general string-independent hierarchies and the
  constructive `lmsgRun` algorithm).
-/

public section

namespace Papers.arxiv_2011_07999

section StraightLineGrammar

variable {α : Type*}

/-- An acyclic deterministic context-free grammar generating a single text (`main.tex:126`).
Nonterminals are `Fin numNT`, where each rule `x → rhs x` references only terminals or strictly
smaller nonterminals `y < x`, and the start symbol is `numNT - 1`. -/
structure SLGrammar (α : Type*) where
  /-- Number of nonterminals `r = |R|`. -/
  numNT : ℕ
  /-- At least one nonterminal (the start symbol). -/
  numNT_pos : 0 < numNT
  /-- Right-hand side of each nonterminal rule. -/
  rhs : Fin numNT → List (Symbol α (Fin numNT))
  /-- Acyclicity: every nonterminal appearing in `rhs x` has strictly smaller index. -/
  acyclic : ∀ (x y : Fin numNT), Symbol.nonterminal y ∈ rhs x → y.val < x.val

/-- The start symbol `S` of an `SLGrammar` (the top-level nonterminal `numNT - 1`). -/
def SLGrammar.startSymbol (G : SLGrammar α) : Fin G.numNT :=
  ⟨G.numNT - 1, Nat.sub_lt G.numNT_pos Nat.one_pos⟩

/-- The grammar size `g`, defined as the sum of the lengths of all right-hand sides
(`main.tex:126`). -/
def SLGrammar.size (G : SLGrammar α) : ℕ :=
  (List.finRange G.numNT).foldl (fun acc x => acc + (G.rhs x).length) 0

/-- Helper: recursive expansion of a nonterminal by fuel `k` (`x.val < k`). -/
def SLGrammar.expandAux (G : SLGrammar α) : ℕ → Fin G.numNT → List α
  | 0, _ => []
  | k + 1, x =>
    ((G.rhs x).map fun s =>
      match s with
      | Symbol.terminal a => [a]
      | Symbol.nonterminal y => G.expandAux k y).flatten

/-- `expandAux` stabilizes once the fuel exceeds the nonterminal index. -/
private theorem SLGrammar.expandAux_eq_of_lt (G : SLGrammar α) :
    ∀ (k₁ k₂ : ℕ) (x : Fin G.numNT), x.val < k₁ → x.val < k₂ →
      G.expandAux k₁ x = G.expandAux k₂ x
  | 0, _, _, h1, _ => by omega
  | _, 0, _, _, h2 => by omega
  | k₁ + 1, k₂ + 1, x, h1, h2 => by
    simp only [SLGrammar.expandAux]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    cases s with
    | terminal a => rfl
    | nonterminal y =>
      have hy : y.val < x.val := G.acyclic x y hs
      exact G.expandAux_eq_of_lt k₁ k₂ y (by omega) (by omega)

/-- The unique terminal string recursively expanded from nonterminal `x`. -/
def SLGrammar.expandNT (G : SLGrammar α) (x : Fin G.numNT) : List α :=
  G.expandAux (x.val + 1) x

/-- Expansion of a single grammar symbol. -/
def SLGrammar.expandSym (G : SLGrammar α) : Symbol α (Fin G.numNT) → List α
  | Symbol.terminal a => [a]
  | Symbol.nonterminal x => G.expandNT x

/-- Expansion of a sentential form `w : List (Symbol α (Fin G.numNT))`. -/
def SLGrammar.expandWord (G : SLGrammar α) (w : List (Symbol α (Fin G.numNT))) : List α :=
  (w.map G.expandSym).flatten

/-- The unique terminal text generated by `G` from its start symbol. -/
def SLGrammar.expand (G : SLGrammar α) : List α :=
  G.expandNT G.startSymbol

/-- Unfolding equation for `SLGrammar.expandNT`. -/
theorem SLGrammar.expandNT_eq (G : SLGrammar α) (x : Fin G.numNT) :
    G.expandNT x = G.expandWord (G.rhs x) := by
  simp only [SLGrammar.expandNT, SLGrammar.expandWord, SLGrammar.expandAux]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  cases s with
  | terminal a => rfl
  | nonterminal y =>
    have hy : y.val < x.val := G.acyclic x y hs
    exact G.expandAux_eq_of_lt x.val (y.val + 1) y hy (by omega)

/-- `expandWord` on a terminal word returns that word. -/
@[simp] theorem SLGrammar.expandWord_map_terminal (G : SLGrammar α) (w : List α) :
    G.expandWord (w.map Symbol.terminal) = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    simp only [SLGrammar.expandWord, List.map_cons, SLGrammar.expandSym, List.flatten_cons,
      List.singleton_append] at ih ⊢
    exact congrArg (a :: ·) ih

/-- `expandWord` distributes over list concatenation. -/
theorem SLGrammar.expandWord_append (G : SLGrammar α)
    (u v : List (Symbol α (Fin G.numNT))) :
    G.expandWord (u ++ v) = G.expandWord u ++ G.expandWord v := by
  simp [SLGrammar.expandWord]

/-- Conversion from `SLGrammar α` to Mathlib's canonical `ContextFreeGrammar α`. -/
@[expose] def SLGrammar.toContextFreeGrammar (G : SLGrammar α) :
    ContextFreeGrammar α where
  NT := Fin G.numNT
  initial := G.startSymbol
  rules := Finset.univ.map ⟨fun x : Fin G.numNT => ⟨x, G.rhs x⟩,
    fun _ _ h => congrArg ContextFreeRule.input h⟩

/-- Every rule of `G` belongs to `(G.toContextFreeGrammar).rules`. -/
theorem SLGrammar.mem_rules_toContextFreeGrammar (G : SLGrammar α) (x : Fin G.numNT) :
    (⟨x, G.rhs x⟩ : ContextFreeRule α (Fin G.numNT)) ∈ G.toContextFreeGrammar.rules :=
  Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩

/-- One production step of `G.toContextFreeGrammar` preserves `expandWord`. -/
theorem SLGrammar.expandWord_eq_of_produces (G : SLGrammar α)
    {u v : List (Symbol α (Fin G.numNT))} (h : G.toContextFreeGrammar.Produces u v) :
    G.expandWord u = G.expandWord v := by
  rcases h with ⟨r, hr, hrew⟩
  obtain ⟨x, _, hrx⟩ := Finset.mem_map.mp hr
  have hrx' : r = ⟨x, G.rhs x⟩ := hrx.symm
  subst hrx'
  rcases ContextFreeRule.rewrites_iff.mp hrew with ⟨p, q, hpq1, hpq2⟩
  let p' : List (Symbol α (Fin G.numNT)) := p
  let q' : List (Symbol α (Fin G.numNT)) := q
  have hu : u = p' ++ [Symbol.nonterminal x] ++ q' := hpq1
  have hv : v = p' ++ G.rhs x ++ q' := hpq2
  rw [hu, hv, SLGrammar.expandWord_append, SLGrammar.expandWord_append,
    SLGrammar.expandWord_append, SLGrammar.expandWord_append]
  congr 1
  congr 1
  simp only [SLGrammar.expandWord, List.map_singleton, List.flatten_singleton,
    SLGrammar.expandSym, G.expandNT_eq x]

/-- Any derivation of `G.toContextFreeGrammar` preserves `expandWord`. -/
theorem SLGrammar.expandWord_eq_of_derives (G : SLGrammar α)
    {u v : List (Symbol α (Fin G.numNT))} (h : G.toContextFreeGrammar.Derives u v) :
    G.expandWord u = G.expandWord v := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (G.expandWord_eq_of_produces step)

/-- Every nonterminal `x` derives its terminal expansion `(G.expandNT x).map Symbol.terminal`. -/
theorem SLGrammar.derives_expandNT (G : SLGrammar α) (x : Fin G.numNT) :
    G.toContextFreeGrammar.Derives [Symbol.nonterminal x]
      ((G.expandNT x).map Symbol.terminal) := by
  suffices ∀ (k : ℕ) (x : Fin G.numNT), x.val < k →
      G.toContextFreeGrammar.Derives [Symbol.nonterminal x]
        ((G.expandNT x).map Symbol.terminal) from
    this (x.val + 1) x (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro x hx; omega
  | succ k ih =>
    intro x hx
    have hstep : G.toContextFreeGrammar.Produces [Symbol.nonterminal x] (G.rhs x) :=
      ⟨⟨x, G.rhs x⟩, G.mem_rules_toContextFreeGrammar x, ContextFreeRule.Rewrites.input_output⟩
    rw [G.expandNT_eq x]
    refine hstep.trans_derives ?_
    suffices ∀ (w : List (Symbol α (Fin G.numNT))),
        (∀ y, Symbol.nonterminal y ∈ w → y.val < k) →
        G.toContextFreeGrammar.Derives w ((G.expandWord w).map Symbol.terminal) from
      this (G.rhs x) fun y hy => Nat.lt_of_lt_of_le (G.acyclic x y hy) (Nat.le_of_lt_succ hx)
    intro w hw
    induction w with
    | nil =>
      rw [show (G.expandWord []).map Symbol.terminal = [] by simp [SLGrammar.expandWord]]
      exact ContextFreeGrammar.Derives.refl []
    | cons s rest ihw =>
      have hrest : G.toContextFreeGrammar.Derives rest ((G.expandWord rest).map Symbol.terminal) :=
        ihw fun y hy => hw y (List.mem_cons_of_mem s hy)
      have hs : G.toContextFreeGrammar.Derives [s] ((G.expandSym s).map Symbol.terminal) := by
        cases s with
        | terminal a =>
          rw [show (G.expandSym (Symbol.terminal a)).map Symbol.terminal = [Symbol.terminal a] by
            simp [SLGrammar.expandSym]]
          exact ContextFreeGrammar.Derives.refl _
        | nonterminal y => exact ih y (hw y (List.mem_cons_self ..))
      have h1 : G.toContextFreeGrammar.Derives (s :: rest)
          ((G.expandSym s).map Symbol.terminal ++ rest) :=
        hs.append_right rest
      have h2 : G.toContextFreeGrammar.Derives ((G.expandSym s).map Symbol.terminal ++ rest)
          ((G.expandSym s).map Symbol.terminal ++ (G.expandWord rest).map Symbol.terminal) :=
        hrest.append_left _
      have heq : (G.expandWord (s :: rest)).map (Symbol.terminal : α → Symbol α (Fin G.numNT)) =
          (G.expandSym s).map Symbol.terminal ++ (G.expandWord rest).map Symbol.terminal := by
        simp [SLGrammar.expandWord]
      exact heq.symm ▸ h1.trans h2

/-- **Grammar compression uniqueness (`main.tex:78,126`)**: the Mathlib `ContextFreeGrammar`
associated to `G : SLGrammar α` generates exclusively the singleton language `{G.expand}`. -/
theorem SLGrammar.language_toContextFreeGrammar (G : SLGrammar α) :
    G.toContextFreeGrammar.language = {G.expand} := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change G.toContextFreeGrammar.Derives [Symbol.nonterminal G.startSymbol]
    (w.map Symbol.terminal) ↔ w = G.expand
  constructor
  · intro hder
    have h : G.expandWord [Symbol.nonterminal G.startSymbol] =
        G.expandWord (w.map (Symbol.terminal : α → Symbol α (Fin G.numNT))) :=
      G.expandWord_eq_of_derives hder
    rw [SLGrammar.expandWord_map_terminal] at h
    simpa [SLGrammar.expand, SLGrammar.expandWord, SLGrammar.expandSym] using h.symm
  · rintro rfl
    exact G.derives_expandNT G.startSymbol

end StraightLineGrammar

section StringIndependenceAndLemma3

variable {α β : Type*}

/-- Recursive expansion of a phrase `F : List β` given symbol expansions `exp : β → List α`. -/
def expandPhrase (exp : β → List α) (F : List β) : List α :=
  (F.map exp).flatten

/-- `expandPhrase` on the empty phrase is empty. -/
@[simp] theorem expandPhrase_nil (exp : β → List α) : expandPhrase exp [] = [] := by
  simp [expandPhrase]

/-- `expandPhrase` on a singleton phrase `[b]` is `exp b`. -/
@[simp] theorem expandPhrase_singleton (exp : β → List α) (b : β) :
    expandPhrase exp [b] = exp b := by
  simp [expandPhrase]

/-- `expandPhrase` distributes over list concatenation. -/
theorem expandPhrase_append (exp : β → List α) (u v : List β) :
    expandPhrase exp (u ++ v) = expandPhrase exp u ++ expandPhrase exp v := by
  simp [expandPhrase]

/-- `expandPhrase` on a two-element list `[a, b]` is `exp a ++ exp b`. -/
theorem expandPhrase_pair (exp : β → List α) (a b : β) :
    expandPhrase exp [a, b] = exp a ++ exp b := by
  simp [expandPhrase]

/-- `expandPhrase` depends only on the values of `exp` on elements of `F`. -/
theorem expandPhrase_congr {exp₁ exp₂ : β → List α} {F : List β}
    (h : ∀ b ∈ F, exp₁ b = exp₂ b) :
    expandPhrase exp₁ F = expandPhrase exp₂ F := by
  simp only [expandPhrase]
  congr 1
  exact List.map_congr_left h

/-- Concatenation of a collection of reads `T₁$ T₂$ ... Tₘ$` separated and terminated by `sent`
(`main.tex:102`). -/
def concatReads (sent : α) (reads : List (List α)) : List α :=
  (reads.map (· ++ [sent])).flatten

/-- A terminal string `w` spans at most one read of a sentinel-separated collection iff the
sentinel `sent` never appears strictly before the last position of `w`. -/
def SpansAtMostOneRead (sent : α) (w : List α) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < w.length), w[k]'(by omega) ≠ sent

/-- Every contiguous substring of a single read `R ++ [sent]` (with `sent ∉ R`) satisfies
`SpansAtMostOneRead sent`. -/
theorem spansAtMostOneRead_of_infix_read {sent : α} {R w : List α}
    (hR : sent ∉ R) (hw : w <:+: R ++ [sent]) : SpansAtMostOneRead sent w := by
  rcases hw with ⟨p, q, hpq⟩
  intro k hk heq
  have hlen : (p ++ w ++ q).length = R.length + 1 := by
    have := congrArg List.length hpq
    simpa using this
  have hidx : p.length + k < R.length := by
    simp only [List.length_append] at hlen
    omega
  have hget : (p ++ w ++ q)[p.length + k]'(by simp; omega) = sent := by
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega)]
    simpa [Nat.add_sub_cancel_left] using heq
  have hget' : (R ++ [sent])[p.length + k]'(by simp; omega) = R[p.length + k]'hidx := by
    rw [List.getElem_append_left hidx]
  have hmem : R[p.length + k]'hidx = sent := by
    rw [← hget']
    have h1 := congrArg (fun l => l[p.length + k]?) hpq
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      Option.some.injEq] at h1
    exact h1.symm.trans hget
  exact hR (hmem ▸ List.getElem_mem hidx)

/-- Conversely, every nonempty contiguous substring of `concatReads sent reads` (where no read
contains `sent`) satisfying `SpansAtMostOneRead sent` is an infix of a single read `R ++ [sent]`. -/
theorem exists_read_infix_of_spansAtMostOneRead {sent : α} {reads : List (List α)} {w : List α}
    (hwne : w ≠ []) (hspan : SpansAtMostOneRead sent w)
    (hinfix : w <:+: concatReads sent reads) :
    ∃ R ∈ reads, w <:+: R ++ [sent] := by
  induction reads with
  | nil =>
    rcases hinfix with ⟨p, q, hpq⟩
    simp only [concatReads, List.map_nil, List.flatten_nil] at hpq
    have := congrArg List.length hpq
    simp only [List.length_append, List.length_nil] at this
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hwne
  | cons R rest ih =>
    have hcr : concatReads sent (R :: rest) = (R ++ [sent]) ++ concatReads sent rest := by
      simp [concatReads]
    rw [hcr] at hinfix
    rcases hinfix with ⟨p, q, hpq⟩
    by_cases h1 : p.length + w.length ≤ (R ++ [sent]).length
    · refine ⟨R, List.mem_cons_self .., p, (R ++ [sent]).drop (p.length + w.length), ?_⟩
      have htake := congrArg (List.take (R ++ [sent]).length) hpq
      rw [List.take_left' rfl] at htake
      have hpw : p ++ w <+: p ++ w ++ q := ⟨q, rfl⟩
      have hpw2 : (p ++ w ++ q).take (p.length + w.length) = p ++ w := by
        rw [← List.length_append, List.take_left' rfl]
      have htake2 : (p ++ w ++ q).take (R ++ [sent]).length =
          p ++ w ++ ((p ++ w ++ q).take (R ++ [sent]).length).drop (p.length + w.length) := by
        have hdrop := List.take_append_drop (p.length + w.length)
          ((p ++ w ++ q).take (R ++ [sent]).length)
        rw [List.take_take, Nat.min_eq_left h1, hpw2] at hdrop
        exact hdrop.symm
      rw [htake] at htake2
      exact htake2.symm
    · by_cases h2 : (R ++ [sent]).length ≤ p.length
      · have hpdrop : p.drop (R ++ [sent]).length ++ w ++ q = concatReads sent rest := by
          have hdrop := congrArg (List.drop (R ++ [sent]).length) hpq
          rw [List.drop_left' rfl, List.append_assoc, List.drop_append_of_le_length h2] at hdrop
          simpa only [List.append_assoc] using hdrop
        obtain ⟨R', hR', hw'⟩ := ih ⟨p.drop (R ++ [sent]).length, q, hpdrop⟩
        exact ⟨R', List.mem_cons_of_mem R hR', hw'⟩
      · exfalso
        have hlt1 : p.length < (R ++ [sent]).length := Nat.lt_of_not_ge h2
        have hlt2 : (R ++ [sent]).length < p.length + w.length := Nat.lt_of_not_ge h1
        set k := R.length - p.length with hk_def
        have hk_lt : k + 1 < w.length := by
          simp only [List.length_append, List.length_singleton] at hlt1 hlt2; omega
        have hlen_pwq : R.length < (p ++ w ++ q).length := by
          simp only [List.length_append, List.length_singleton] at hlt1 hlt2 ⊢; omega
        have hlen_rhs : R.length < ((R ++ [sent]) ++ concatReads sent rest).length := by simp
        have hget1 : (p ++ w ++ q)[R.length]'hlen_pwq = w[k]'(by omega) := by
          have hpR : p.length ≤ R.length := by
            simp only [List.length_append, List.length_singleton] at hlt1; omega
          rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_right hpR]
        have hget2 : ((R ++ [sent]) ++ concatReads sent rest)[R.length]'hlen_rhs = sent := by
          rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
          simp
        have h := congrArg (fun l => l[R.length]?) hpq
        rw [List.getElem?_eq_getElem hlen_pwq, List.getElem?_eq_getElem hlen_rhs,
          Option.some.injEq] at h
        exact hspan k hk_lt (hget1.symm.trans (h.trans hget2))

/-- **Definition 4 (`\label{def:strind}`, `main.tex:148-150`)**: a set of phrases `D` (forming a
partition of `T^i`) is string-independent with respect to `sent` and recursive expansion `exp`
iff the recursive expansion of every phrase in `D` spans at most one string `T_j$` of `T`. -/
def IsStringIndependent (sent : α) (exp : β → List α) (D : Set (List β)) : Prop :=
  ∀ F ∈ D, SpansAtMostOneRead sent (expandPhrase exp F)

/-- A phrase `S` is a *suffix phrase* (`main.tex:152`) if its recursive expansion terminates with
the read sentinel `sent` (equivalently, its last symbol expands to a suffix of some `T_j$`). -/
def IsSuffixPhrase (sent : α) (exp : β → List α) (S : List β) : Prop :=
  (expandPhrase exp S).getLast? = some sent

/-- **Lemma 3 (`\label{lem:suffs}`, `main.tex:154-160`)**: in a string-independent partition `D`
where every symbol expands to a nonempty string, a suffix phrase `S ∈ D` cannot be a prefix of
any other phrase `F' ∈ D`. -/
theorem lemma_suffs {sent : α} {exp : β → List α} {D : Set (List β)}
    (hnonempty : ∀ b : β, 0 < (exp b).length)
    (hind : IsStringIndependent sent exp D)
    {S F' : List β} (hS : IsSuffixPhrase sent exp S)
    (hF' : F' ∈ D) (hne : F' ≠ S) :
    ¬(S <+: F') := by
  intro hpre
  rcases hpre with ⟨R, rfl⟩
  have hRne : R ≠ [] := by
    intro h0; subst h0; simp at hne
  obtain ⟨b, R', rfl⟩ := List.exists_cons_of_ne_nil hRne
  have hS_pos : 0 < (expandPhrase exp S).length := by
    by_contra h0
    have hnil : expandPhrase exp S = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [IsSuffixPhrase, hnil] at hS
  have hR_pos : 0 < (expandPhrase exp (b :: R')).length := by
    simp only [expandPhrase, List.map_cons, List.flatten_cons, List.length_append]
    have := hnonempty b
    omega
  have hlast : (expandPhrase exp S)[(expandPhrase exp S).length - 1]'(by omega) = sent := by
    rw [IsSuffixPhrase, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at hS
    exact hS
  have hspan := hind (S ++ b :: R') hF'
  rw [expandPhrase_append] at hspan
  have hk : ((expandPhrase exp S).length - 1) + 1 <
      (expandPhrase exp S ++ expandPhrase exp (b :: R')).length := by
    simp only [List.length_append]; omega
  refine hspan ((expandPhrase exp S).length - 1) hk ?_
  rw [List.getElem_append_left (by omega)]
  exact hlast

end StringIndependenceAndLemma3

section LMSGAndLemma1

variable {α : Type*} [LinearOrder α]

/-- A valid non-overlapping phrase partition of `T` for one iteration of `LMSg`
(`main.tex:128,136,152`): contiguous closed ranges `(p, j)` covering `[0, T.length - 1]` with no
strictly internal LMS positions, such that whenever one phrase is a proper prefix of another phrase
in the partition, the shorter phrase has length `≥ 2`, ends at an LMS position, and its final
symbol differs from `T[T.length - 1]`. -/
structure ValidLMSPartition {β : Type*} [LinearOrder β] (T : List β)
    (ranges : List (ℕ × ℕ)) : Prop where
  /-- `T` is nonempty. -/
  nonempty : 0 < T.length
  /-- There is at least one phrase. -/
  ranges_nonempty : 0 < ranges.length
  /-- First phrase starts at index `0`. -/
  start_zero : (ranges[0]'ranges_nonempty).1 = 0
  /-- Last phrase ends at index `T.length - 1`. -/
  end_last : (ranges[ranges.length - 1]'(by omega)).2 = T.length - 1
  /-- Each range `(p, j)` is a valid closed interval inside `T`. -/
  bounds : ∀ r ∈ ranges, r.1 ≤ r.2 ∧ r.2 < T.length
  /-- Adjacent ranges meet contiguously: `ranges[i + 1].1 = ranges[i].2 + 1`. -/
  contiguous : ∀ (i : ℕ) (hi : i + 1 < ranges.length),
    (ranges[i + 1]'hi).1 = (ranges[i]'(by omega)).2 + 1
  /-- No phrase contains an LMS position strictly between its endpoints. -/
  no_internal_lms : ∀ r ∈ ranges, ∀ k, r.1 < k → k < r.2 → ¬IsLMS T k
  /-- Whenever one phrase is a proper prefix of another phrase in the partition, the shorter phrase
  has length `≥ 2`, ends at an LMS position, and its final symbol differs from `T[T.length - 1]`. -/
  proper_prefix_lms : ∀ (r₁ : ℕ × ℕ) (hr₁ : r₁ ∈ ranges) (r₂ : ℕ × ℕ) (_hr₂ : r₂ ∈ ranges),
    slice T r₁.1 r₁.2 ≠ slice T r₂.1 r₂.2 →
    slice T r₁.1 r₁.2 <+: slice T r₂.1 r₂.2 →
    r₁.1 < r₁.2 ∧ IsLMS T r₁.2 ∧
      T[r₁.2]'(bounds r₁ hr₁).2 ≠ T[T.length - 1]'(by omega)

/-- The list of phrases `slice T r.1 r.2` extracted from `ranges`. -/
def partitionPhrases {β : Type*} (T : List β) (ranges : List (ℕ × ℕ)) : List (List β) :=
  ranges.map fun r => slice T r.1 r.2

/-- The sorted, duplicate-free dictionary `D^i` of distinct phrases ordered by `lmsLt`
(`main.tex:128`). -/
def sortedDict {β : Type*} [LinearOrder β] (phrases : List (List β)) : List (List β) :=
  (phrases.dedup).mergeSort fun u v => decide (lmsKey u ≤ lmsKey v)

/-- `sortedDict` is a permutation of `phrases.dedup`. -/
theorem sortedDict_perm {β : Type*} [LinearOrder β] (phrases : List (List β)) :
    (sortedDict phrases).Perm phrases.dedup :=
  List.mergeSort_perm _ _

/-- Membership in `sortedDict phrases` coincides with membership in `phrases`. -/
theorem mem_sortedDict_iff {β : Type*} [LinearOrder β] {phrases : List (List β)} {u : List β} :
    u ∈ sortedDict phrases ↔ u ∈ phrases := by
  rw [(sortedDict_perm phrases).mem_iff, List.mem_dedup]

/-- `sortedDict phrases` is strictly sorted under `lmsLt`. -/
theorem pairwise_lmsLt_sortedDict {β : Type*} [LinearOrder β] (phrases : List (List β)) :
    (sortedDict phrases).Pairwise lmsLt := by
  have hle := List.pairwise_mergeSort (l := phrases.dedup)
    (le := fun u v => decide (lmsKey u ≤ lmsKey v))
    (fun _ _ _ hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by simp [le_total (lmsKey a) (lmsKey b)])
  have hnd : (sortedDict phrases).Nodup :=
    (sortedDict_perm phrases).nodup_iff.mpr (List.nodup_dedup phrases)
  refine (hle.and hnd).imp fun {u v} ⟨huv, hne⟩ => ?_
  exact lmsLt_iff_lmsKey_lt.mpr
    (lt_of_le_of_ne (of_decide_eq_true huv) (fun heq => hne (lmsKey_injective heq)))

/-- Nonterminal identifier `X = offset + rank` assigned to phrase `F` in iteration `i`
(`main.tex:128`). -/
def assignNT {β : Type*} [LinearOrder β] (offset : ℕ) (D : List (List β)) (F : List β) : ℕ :=
  offset + D.idxOf F

/-- Strictly smaller assigned nonterminal IDs correspond to `lmsLt`-smaller phrases in `D`. -/
theorem lmsLt_of_assignNT_lt {β : Type*} [LinearOrder β] {offset : ℕ} {D : List (List β)}
    (hD : D.Pairwise lmsLt) {F₁ F₂ : List β} (h1 : F₁ ∈ D) (h2 : F₂ ∈ D)
    (hlt : assignNT offset D F₁ < assignNT offset D F₂) : lmsLt F₁ F₂ := by
  simp only [assignNT] at hlt
  have hi1 : D.idxOf F₁ < D.length := List.idxOf_lt_length_of_mem h1
  have hi2 : D.idxOf F₂ < D.length := List.idxOf_lt_length_of_mem h2
  have hlt' : D.idxOf F₁ < D.idxOf F₂ := by omega
  have hpw := List.pairwise_iff_getElem.mp hD (D.idxOf F₁) (D.idxOf F₂) hi1 hi2 hlt'
  simpa [List.getElem_idxOf hi1, List.getElem_idxOf hi2] using hpw

/-- Strictly smaller `lmsLt` order implies strictly smaller assigned nonterminal ID in `D`. -/
theorem assignNT_lt_of_lmsLt {β : Type*} [LinearOrder β] {offset : ℕ} {D : List (List β)}
    (hD : D.Pairwise lmsLt) {F₁ F₂ : List β} (h1 : F₁ ∈ D) (h2 : F₂ ∈ D)
    (hlt : lmsLt F₁ F₂) : assignNT offset D F₁ < assignNT offset D F₂ := by
  simp only [assignNT]
  have hi1 : D.idxOf F₁ < D.length := List.idxOf_lt_length_of_mem h1
  have hi2 : D.idxOf F₂ < D.length := List.idxOf_lt_length_of_mem h2
  rcases lt_trichotomy (D.idxOf F₁) (D.idxOf F₂) with hlt' | heq | hgt
  · omega
  · exfalso
    have hF : F₁ = F₂ := by
      rw [← List.getElem_idxOf hi1, ← List.getElem_idxOf hi2]
      simp [heq]
    exact lmsLt_irrefl F₁ (hF ▸ hlt)
  · exfalso
    have hpw := List.pairwise_iff_getElem.mp hD (D.idxOf F₂) (D.idxOf F₁) hi2 hi1 hgt
    rw [List.getElem_idxOf hi2, List.getElem_idxOf hi1] at hpw
    exact lmsLt_irrefl F₁ (lmsLt_trans hlt hpw)

/-- The next-iteration text `T^{i+1}` produced by replacing each phrase in `phrases` by its
assigned nonterminal ID (`main.tex:128`). -/
def nextText {β : Type*} [LinearOrder β] (offset : ℕ) (T : List β) (ranges : List (ℕ × ℕ)) :
    List ℕ :=
  let phrases := partitionPhrases T ranges
  let D := sortedDict phrases
  phrases.map (assignNT offset D)

/-- Length of `nextText` equals `ranges.length`. -/
@[simp] theorem length_nextText {β : Type*} [LinearOrder β] (offset : ℕ) (T : List β)
    (ranges : List (ℕ × ℕ)) : (nextText offset T ranges).length = ranges.length := by
  simp [nextText, partitionPhrases]

/-- Single-step suffix-order preservation for `ValidLMSPartition`: if `T^{i+1}[q₁] < T^{i+1}[q₂]`,
then `T^i.drop ranges[q₁].1 < T^i.drop ranges[q₂].1`. -/
theorem validLMSPartition_drop_lt_of_nt_lt {β : Type*} [LinearOrder β] {offset : ℕ}
    {T : List β} {ranges : List (ℕ × ℕ)} (hv : ValidLMSPartition T ranges)
    {q₁ q₂ : ℕ} (hq₁ : q₁ < ranges.length) (hq₂ : q₂ < ranges.length)
    (hlt : (nextText offset T ranges)[q₁]'(by simpa using hq₁) <
      (nextText offset T ranges)[q₂]'(by simpa using hq₂)) :
    T.drop (ranges[q₁]'hq₁).1 < T.drop (ranges[q₂]'hq₂).1 := by
  set phrases := partitionPhrases T ranges
  set D := sortedDict phrases
  set r₁ := ranges[q₁]'hq₁
  set r₂ := ranges[q₂]'hq₂
  have hr₁_mem : r₁ ∈ ranges := List.getElem_mem hq₁
  have hr₂_mem : r₂ ∈ ranges := List.getElem_mem hq₂
  have hF₁_mem : slice T r₁.1 r₁.2 ∈ D :=
    mem_sortedDict_iff.mpr (List.mem_map_of_mem hr₁_mem)
  have hF₂_mem : slice T r₂.1 r₂.2 ∈ D :=
    mem_sortedDict_iff.mpr (List.mem_map_of_mem hr₂_mem)
  have hnt_lt : assignNT offset D (slice T r₁.1 r₁.2) < assignNT offset D (slice T r₂.1 r₂.2) := by
    simpa only [nextText, phrases, D, partitionPhrases, List.getElem_map] using hlt
  have hlms : lmsLt (slice T r₁.1 r₁.2) (slice T r₂.1 r₂.2) :=
    lmsLt_of_assignNT_lt (pairwise_lmsLt_sortedDict phrases) hF₁_mem hF₂_mem hnt_lt
  have hne : slice T r₁.1 r₁.2 ≠ slice T r₂.1 r₂.2 := fun heq => lmsLt_irrefl _ (heq ▸ hlms)
  have hb₁ := hv.bounds r₁ hr₁_mem
  have hb₂ := hv.bounds r₂ hr₂_mem
  exact (phrase_lmsLt_iff_drop_lt hb₁.1 hb₁.2 hb₂.1 hb₂.2
    (hv.no_internal_lms r₁ hr₁_mem) (hv.no_internal_lms r₂ hr₂_mem) hne
    (fun hpre => hv.proper_prefix_lms r₁ hr₁_mem r₂ hr₂_mem hne hpre)
    (fun hpre => hv.proper_prefix_lms r₂ hr₂_mem r₁ hr₁_mem hne.symm hpre)).mp hlms

/-- Helper: flattening contiguous slices from position `q` recovers `T.drop ranges[q].1`. -/
theorem flatten_drop_partitionPhrases {β : Type*} {T : List β} {ranges : List (ℕ × ℕ)}
    (hnonempty : 0 < T.length) (hr_pos : 0 < ranges.length)
    (hend : (ranges[ranges.length - 1]'(by omega)).2 = T.length - 1)
    (hbounds : ∀ r ∈ ranges, r.1 ≤ r.2 ∧ r.2 < T.length)
    (hcontig : ∀ (i : ℕ) (hi : i + 1 < ranges.length),
      (ranges[i + 1]'hi).1 = (ranges[i]'(by omega)).2 + 1)
    {q : ℕ} (hq : q < ranges.length) :
    ((partitionPhrases T ranges).drop q).flatten = T.drop (ranges[q]'hq).1 := by
  suffices ∀ (d q : ℕ), ranges.length - 1 - q = d → (hq : q < ranges.length) →
      ((partitionPhrases T ranges).drop q).flatten = T.drop (ranges[q]'hq).1 from
    this (ranges.length - 1 - q) q rfl hq
  intro d
  induction d with
  | zero =>
    intro q hd hq
    have hq_last : q = ranges.length - 1 := by omega
    have hlen_p : (partitionPhrases T ranges).length = ranges.length := by simp [partitionPhrases]
    have hdrop1 : (partitionPhrases T ranges).drop q =
        [slice T (ranges[q]'hq).1 (ranges[q]'hq).2] := by
      rw [List.drop_eq_getElem_cons (by omega)]
      have hnil : (partitionPhrases T ranges).drop (q + 1) = [] :=
        List.drop_eq_nil_of_le (by omega)
      rw [hnil]
      simp [partitionPhrases]
    rw [hdrop1, List.flatten_singleton]
    have hr2 : (ranges[q]'hq).2 = T.length - 1 := by simp only [hq_last]; exact hend
    have hb := hbounds (ranges[q]'hq) (List.getElem_mem hq)
    rw [hr2]
    exact slice_eq_drop_of_last hnonempty (by omega)
  | succ d ih =>
    intro q hd hq
    have hq1 : q + 1 < ranges.length := by omega
    have hlen_p : (partitionPhrases T ranges).length = ranges.length := by simp [partitionPhrases]
    rw [List.drop_eq_getElem_cons (by omega), List.flatten_cons, ih (q + 1) (by omega) hq1]
    simp only [partitionPhrases, List.getElem_map]
    rw [hcontig q hq1]
    have hb := hbounds (ranges[q]'hq) (List.getElem_mem hq)
    exact slice_append_drop hb.1

/-- Prepending any list `u` preserves strict lexicographical inequality. -/
private theorem append_left_lt_append_left {u v₁ v₂ : List α} (h : v₁ < v₂) :
    u ++ v₁ < u ++ v₂ := by
  induction u with
  | nil => exact h
  | cons a rest ih => exact List.Lex.cons ih

/-- Order-faithfulness of a symbol expansion map `exp : β → List α` on a text `T : List β`:
every symbol expands to a nonempty string, and strictly smaller symbols at positions `q₁, q₂`
produce strictly smaller expanded suffixes. -/
def IsOrderFaithful {β : Type*} [LinearOrder β] (T : List β) (exp : β → List α) : Prop :=
  (∀ b ∈ T, 0 < (exp b).length) ∧
    ∀ (q₁ q₂ : ℕ) (hq₁ : q₁ < T.length) (hq₂ : q₂ < T.length),
      T[q₁]'hq₁ < T[q₂]'hq₂ →
      expandPhrase exp (T.drop q₁) < expandPhrase exp (T.drop q₂)

/-- **Lifting lemma**: if `exp` is order-faithful on `T`, then `T.drop q₁ < T.drop q₂` implies
`expandPhrase exp (T.drop q₁) < expandPhrase exp (T.drop q₂)`. -/
theorem expandPhrase_drop_lt_of_drop_lt {β : Type*} [LinearOrder β] {T : List β}
    {exp : β → List α} (hf : IsOrderFaithful T exp) {q₁ q₂ : ℕ}
    (hq₁ : q₁ ≤ T.length) (hq₂ : q₂ ≤ T.length) (hlt : T.drop q₁ < T.drop q₂) :
    expandPhrase exp (T.drop q₁) < expandPhrase exp (T.drop q₂) := by
  suffices ∀ (k q₁ q₂ : ℕ), T.length - q₁ = k → q₁ ≤ T.length → q₂ ≤ T.length →
      T.drop q₁ < T.drop q₂ → expandPhrase exp (T.drop q₁) < expandPhrase exp (T.drop q₂) from
    this (T.length - q₁) q₁ q₂ rfl hq₁ hq₂ hlt
  intro k
  induction k with
  | zero =>
    intro q₁ q₂ hk hq₁ hq₂ hlt
    have h1 : T.drop q₁ = [] := List.drop_eq_nil_of_le (by omega)
    rw [h1, expandPhrase_nil]
    have hq2_lt : q₂ < T.length := by
      by_contra hge
      have h2 : T.drop q₂ = [] := List.drop_eq_nil_of_le (by omega)
      rw [h1, h2] at hlt
      exact lt_irrefl _ hlt
    rw [List.drop_eq_getElem_cons hq2_lt]
    have hne : exp (T[q₂]'hq2_lt) ≠ [] :=
      List.ne_nil_of_length_pos (hf.1 _ (List.getElem_mem hq2_lt))
    obtain ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil hne
    simp only [expandPhrase, List.map_cons, List.flatten_cons, hc, List.cons_append]
    exact List.Lex.nil
  | succ k ih =>
    intro q₁ q₂ hk hq₁ hq₂ hlt
    have hq1_lt : q₁ < T.length := by omega
    have hq2_lt : q₂ < T.length := by
      by_contra hge
      have h2 : T.drop q₂ = [] := List.drop_eq_nil_of_le (by omega)
      rw [List.drop_eq_getElem_cons hq1_lt, h2] at hlt
      exact (List.nil_lt_cons _ _).not_gt hlt
    rcases lt_trichotomy (T[q₁]'hq1_lt) (T[q₂]'hq2_lt) with hlt_c | heq_c | hgt_c
    · exact hf.2 q₁ q₂ hq1_lt hq2_lt hlt_c
    · have hdrop_lt : T.drop (q₁ + 1) < T.drop (q₂ + 1) := by
        rw [List.drop_eq_getElem_cons hq1_lt, List.drop_eq_getElem_cons hq2_lt, heq_c] at hlt
        exact List.lex_cons_iff.mp hlt
      have hsub := ih (q₁ + 1) (q₂ + 1) (by omega) (by omega) (by omega) hdrop_lt
      rw [List.drop_eq_getElem_cons hq1_lt, List.drop_eq_getElem_cons hq2_lt]
      simp only [expandPhrase, List.map_cons, List.flatten_cons]
      rw [heq_c]
      exact append_left_lt_append_left hsub
    · exfalso
      have hrev : T.drop q₂ < T.drop q₁ := by
        rw [List.drop_eq_getElem_cons hq2_lt, List.drop_eq_getElem_cons hq1_lt]
        exact List.Lex.rel hgt_c
      exact lt_asymm hlt hrev

/-- Recursive expansion for the next iteration's nonterminals: maps `offset + idx` to the expanded
phrase `expandPhrase exp D[idx]`. -/
def nextExpand {β : Type*} (offset : ℕ) (D : List (List β))
    (exp : β → List α) (nt : ℕ) : List α :=
  match D[nt - offset]? with
  | some F => expandPhrase exp F
  | none => []

omit [LinearOrder α] in
/-- `expandPhrase` of a suffix of `nextText` equals `expandPhrase` of the corresponding suffix
of `T`. -/
theorem expandPhrase_nextText_drop {β : Type*} [LinearOrder β] {offset : ℕ}
    {T : List β} {ranges : List (ℕ × ℕ)} {exp : β → List α}
    (hv : ValidLMSPartition T ranges) {q : ℕ} (hq : q < ranges.length) :
    expandPhrase (nextExpand offset (sortedDict (partitionPhrases T ranges)) exp)
      ((nextText offset T ranges).drop q) =
      expandPhrase exp (T.drop (ranges[q]'hq).1) := by
  set phrases := partitionPhrases T ranges
  set D := sortedDict phrases
  have hmap : ((nextText offset T ranges).drop q).map (nextExpand offset D exp) =
      (phrases.drop q).map (expandPhrase exp) := by
    simp only [nextText, ← List.map_drop, List.map_map]
    refine List.map_congr_left fun F hF => ?_
    have hF_mem : F ∈ phrases := List.mem_of_mem_drop hF
    have hF_D : F ∈ D := mem_sortedDict_iff.mpr hF_mem
    have hidx : D.idxOf F < D.length := List.idxOf_lt_length_of_mem hF_D
    simp only [Function.comp_def, nextExpand, assignNT, Nat.add_sub_cancel_left]
    change (match D[D.idxOf F]? with | some F => expandPhrase exp F | none => []) =
      expandPhrase exp F
    rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
  rw [expandPhrase, hmap]
  have hflat : ((phrases.drop q).map (expandPhrase exp)).flatten =
      expandPhrase exp (phrases.drop q).flatten := by
    induction (phrases.drop q) with
    | nil => simp [expandPhrase]
    | cons F rest ih =>
      simp only [List.map_cons, List.flatten_cons, expandPhrase_append, ih]
  rw [hflat, flatten_drop_partitionPhrases hv.nonempty hv.ranges_nonempty hv.end_last
    hv.bounds hv.contiguous hq]

/-- **Inductive preservation of `IsOrderFaithful`** across one iteration of `LMSg`: if `exp` is
order-faithful on `T^i`, then `nextExpand` is order-faithful on `T^{i+1}`. -/
theorem isOrderFaithful_nextText {β : Type*} [LinearOrder β] {offset : ℕ}
    {T : List β} {ranges : List (ℕ × ℕ)} {exp : β → List α}
    (hv : ValidLMSPartition T ranges) (hf : IsOrderFaithful T exp) :
    IsOrderFaithful (nextText offset T ranges)
      (nextExpand offset (sortedDict (partitionPhrases T ranges)) exp) := by
  set phrases := partitionPhrases T ranges
  set D := sortedDict phrases
  constructor
  · intro nt hnt
    simp only [nextText, List.mem_map] at hnt
    rcases hnt with ⟨F, hF, rfl⟩
    have hF_D : F ∈ D := mem_sortedDict_iff.mpr hF
    have hidx : D.idxOf F < D.length := List.idxOf_lt_length_of_mem hF_D
    simp only [nextExpand, assignNT, Nat.add_sub_cancel_left]
    change 0 < (match D[D.idxOf F]? with | some F => expandPhrase exp F | none => []).length
    rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
    simp only [partitionPhrases, List.mem_map] at hF
    rcases hF with ⟨r, hr, rfl⟩
    have hb := hv.bounds r hr
    have hpos : 0 < (slice T r.1 r.2).length := by rw [length_slice hb.1 hb.2]; omega
    obtain ⟨b, rest, hb_eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos)
    have hb_mem : b ∈ T := by
      have : b ∈ slice T r.1 r.2 := by rw [hb_eq]; exact List.mem_cons_self ..
      exact mem_of_mem_slice this
    rw [hb_eq]
    simp only [expandPhrase, List.map_cons, List.flatten_cons, List.length_append]
    have := hf.1 b hb_mem
    omega
  · intro q₁ q₂ hq₁ hq₂ hlt
    have hq₁' : q₁ < ranges.length := by simpa using hq₁
    have hq₂' : q₂ < ranges.length := by simpa using hq₂
    have hdrop := validLMSPartition_drop_lt_of_nt_lt hv hq₁' hq₂' hlt
    rw [expandPhrase_nextText_drop hv hq₁', expandPhrase_nextText_drop hv hq₂']
    have hb₁ := hv.bounds (ranges[q₁]'hq₁') (List.getElem_mem hq₁')
    have hb₂ := hv.bounds (ranges[q₂]'hq₂') (List.getElem_mem hq₂')
    exact expandPhrase_drop_lt_of_drop_lt hf (by omega) (by omega) hdrop

/-- Multi-iteration trace of `LMSg` starting from a base text `T₀ : List α` (`main.tex:128`):
at iteration `0` the working text is `T₀` with trivial expansion `a ↦ [a]`; each subsequent
iteration `i + 1` applies a `ValidLMSPartition` to the working text of iteration `i`. -/
inductive LMSGTrace (T₀ : List α) : ℕ → Type _ where
  /-- Iteration `0`: the original input text `T₀`. -/
  | base : LMSGTrace T₀ 0
  /-- Iteration `1`: first `LMSg` pass over `T₀`. -/
  | first (offset : ℕ) (ranges : List (ℕ × ℕ)) (hv : ValidLMSPartition T₀ ranges) :
      LMSGTrace T₀ 1
  /-- Iteration `i + 2`: subsequent `LMSg` pass over the `ℕ`-valued text produced at iteration
  `i + 1`. -/
  | step {i : ℕ} (prev : LMSGTrace T₀ (i + 1)) (offset : ℕ)
      (ranges : List (ℕ × ℕ)) :
      LMSGTrace T₀ (i + 2)

/-- The `ℕ`-valued text `T^{i+1}` produced at iteration `i ≥ 1` of an `LMSGTrace`. -/
def LMSGTrace.text {T₀ : List α} : ∀ {i : ℕ}, LMSGTrace T₀ (i + 1) → List ℕ
  | 0, LMSGTrace.first offset ranges _ => nextText offset T₀ ranges
  | _ + 1, LMSGTrace.step prev offset ranges => nextText offset prev.text ranges

/-- The terminal expansion function `ℕ → List α` of nonterminals produced at iteration `i ≥ 1`. -/
def LMSGTrace.expandSym {T₀ : List α} : ∀ {i : ℕ}, LMSGTrace T₀ (i + 1) → ℕ → List α
  | 0, LMSGTrace.first offset ranges _ =>
      nextExpand offset (sortedDict (partitionPhrases T₀ ranges)) (fun a => [a])
  | _ + 1, LMSGTrace.step prev offset ranges =>
      nextExpand offset (sortedDict (partitionPhrases prev.text ranges)) prev.expandSym

/-- Validity of every `step` partition in an `LMSGTrace`. -/
def LMSGTrace.IsValid {T₀ : List α} : ∀ {i : ℕ}, LMSGTrace T₀ (i + 1) → Prop
  | 0, LMSGTrace.first _ _ _ => True
  | _ + 1, LMSGTrace.step prev _ ranges => prev.IsValid ∧ ValidLMSPartition prev.text ranges

/-- **Base order-faithfulness**: the identity expansion `a ↦ [a]` on `T₀` is order-faithful. -/
theorem isOrderFaithful_base (T₀ : List α) : IsOrderFaithful T₀ (fun a => [a]) := by
  refine ⟨fun _ _ => by simp, fun q₁ q₂ hq₁ hq₂ hlt => ?_⟩
  have heq : ∀ q, expandPhrase (fun a : α => [a]) (T₀.drop q) = T₀.drop q := by
    intro q
    induction (T₀.drop q) with
    | nil => rfl
    | cons a rest ih => simpa [expandPhrase] using ih
  rw [heq q₁, heq q₂, List.drop_eq_getElem_cons hq₁, List.drop_eq_getElem_cons hq₂]
  exact List.Lex.rel hlt

omit [LinearOrder α] in
/-- Helper: expanding by singletons returns the original list. -/
private theorem expandPhrase_singleton_id (w : List α) :
    expandPhrase (fun a : α => [a]) w = w := by
  induction w with
  | nil => rfl
  | cons a rest ih => simpa [expandPhrase] using ih

/-- Every valid iteration `i ≥ 1` of an `LMSGTrace` preserves `IsOrderFaithful` down to `T₀`. -/
theorem LMSGTrace.isOrderFaithful {T₀ : List α} :
    ∀ {i : ℕ} (tr : LMSGTrace T₀ (i + 1)), tr.IsValid →
      IsOrderFaithful tr.text tr.expandSym
  | 0, LMSGTrace.first _ _ hv, _ =>
      isOrderFaithful_nextText hv (isOrderFaithful_base T₀)
  | _ + 1, LMSGTrace.step prev _ _, hvalid => by
      rcases hvalid with ⟨hprev, hv⟩
      exact isOrderFaithful_nextText hv (prev.isOrderFaithful hprev)

/-- The full terminal expansion of `tr.text` equals the original input text `T₀`. -/
theorem LMSGTrace.expand_text_eq {T₀ : List α} :
    ∀ {i : ℕ} (tr : LMSGTrace T₀ (i + 1)), tr.IsValid →
      expandPhrase tr.expandSym tr.text = T₀
  | 0, LMSGTrace.first offset ranges hv, _ => by
      have h0 := expandPhrase_nextText_drop (exp := fun a : α => [a]) (offset := offset)
        hv hv.ranges_nonempty
      simp only [LMSGTrace.text, LMSGTrace.expandSym, List.drop_zero, hv.start_zero] at h0 ⊢
      rw [h0, expandPhrase_singleton_id]
  | _ + 1, LMSGTrace.step prev offset ranges, hvalid => by
      rcases hvalid with ⟨hprev, hv⟩
      have h0 := expandPhrase_nextText_drop (exp := prev.expandSym) (offset := offset)
        hv hv.ranges_nonempty
      simp only [LMSGTrace.text, LMSGTrace.expandSym, List.drop_zero, hv.start_zero] at h0 ⊢
      rw [h0, prev.expand_text_eq hprev]

/-- **Lemma 1 (`\label{lem:gram}`, `main.tex:132-134`)**: for any valid iteration `i ≥ 1` of
`LMSg` and any two occurrences of distinct nonterminals `X, Y` produced in iteration `i` (at
positions `q₁, q₂` of `T^{i+1}`), if `X < Y`, then the suffix of `T₀` whose prefix is compressed
as `X` is strictly lexicographically smaller than the suffix of `T₀` whose prefix is compressed
as `Y`. -/
theorem lemma_gram {T₀ : List α} {i : ℕ} (tr : LMSGTrace T₀ (i + 1)) (hvalid : tr.IsValid)
    {q₁ q₂ : ℕ} (hq₁ : q₁ < tr.text.length) (hq₂ : q₂ < tr.text.length)
    (hlt : tr.text[q₁]'hq₁ < tr.text[q₂]'hq₂) :
    expandPhrase tr.expandSym (tr.text.drop q₁) <
      expandPhrase tr.expandSym (tr.text.drop q₂) :=
  (tr.isOrderFaithful hvalid).2 q₁ q₂ hq₁ hq₂ hlt

/-! ### Constructive non-overlapping LMS partitioner (`main.tex:128,136`) -/

/-- The sorted list of all LMS positions of `T`. -/
def lmsPositions {β : Type*} [LinearOrder β] (T : List β) : List ℕ :=
  (List.range T.length).filter (fun i => decide (IsLMS T i))

/-- Membership in `lmsPositions T` is equivalent to `IsLMS T i`. -/
theorem mem_lmsPositions_iff {β : Type*} [LinearOrder β] {T : List β} {i : ℕ} :
    i ∈ lmsPositions T ↔ IsLMS T i := by
  simp only [lmsPositions, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.lt_length, h⟩⟩

/-- `lmsPositions T` is strictly increasing. -/
theorem pairwise_lt_lmsPositions {β : Type*} [LinearOrder β] (T : List β) :
    (lmsPositions T).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- Helper turning a starting index `start` and remaining sorted LMS positions into contiguous
closed ranges up to `lastIdx = T.length - 1`. -/
def buildRangesFromLMS (start lastIdx : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(start, lastIdx)]
  | a :: rest =>
    if a = lastIdx then [(start, a)]
    else (start, a) :: buildRangesFromLMS (a + 1) lastIdx rest

/-- Constructive non-overlapping LMS phrase partition of `T` (`main.tex:136`): discards the first
character of every LMS substring after the first LMS position, covering `T` contiguously with
`T[0..a₁], T[a₁+1..a₂], ..., T[a_{k-1}+1..a_k]` (plus trailing `T[a_k+1..n-1]` if `a_k < n - 1`). -/
def lmsPartitionRanges {β : Type*} [LinearOrder β] (T : List β) : List (ℕ × ℕ) :=
  buildRangesFromLMS 0 (T.length - 1) (lmsPositions T)

/-- Auxiliary invariants for `buildRangesFromLMS`. -/
private theorem buildRangesFromLMS_spec {β : Type*} [LinearOrder β] {T : List β}
    (hT : 0 < T.length) :
    ∀ (ps : List ℕ) (start : ℕ),
      start ≤ T.length - 1 →
      ps.Pairwise (· < ·) →
      (∀ a ∈ ps, start < a ∧ IsLMS T a) →
      (∀ k, start < k → k < T.length → IsLMS T k → k ∈ ps) →
      let rs := buildRangesFromLMS start (T.length - 1) ps
      ∃ (hne : 0 < rs.length),
        (rs[0]'hne).1 = start ∧
        (rs[rs.length - 1]'(by omega)).2 = T.length - 1 ∧
        (∀ r ∈ rs, r.1 ≤ r.2 ∧ r.2 < T.length) ∧
        (∀ (i : ℕ) (hi : i + 1 < rs.length), (rs[i + 1]'hi).1 = (rs[i]'(by omega)).2 + 1) ∧
        (∀ r ∈ rs, ∀ k, r.1 < k → k < r.2 → ¬IsLMS T k) ∧
        (∀ r ∈ rs, r.2 < T.length - 1 → r.1 < r.2 ∧ IsLMS T r.2) := by
  intro ps
  induction ps with
  | nil =>
    intro start hstart _ _ hcov
    refine ⟨by simp [buildRangesFromLMS], rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro r hr
      simp only [buildRangesFromLMS, List.mem_singleton] at hr
      subst hr
      exact ⟨hstart, by omega⟩
    · intro i hi; simp [buildRangesFromLMS] at hi
    · intro r hr k hk1 hk2 hklms
      simp only [buildRangesFromLMS, List.mem_singleton] at hr
      subst hr
      have := hcov k hk1 (by omega) hklms
      simp at this
    · intro r hr hlt
      simp only [buildRangesFromLMS, List.mem_singleton] at hr
      subst hr
      omega
  | cons a rest ih =>
    intro start hstart hpw hall hcov
    have ha := hall a (List.mem_cons_self ..)
    have halt : a < T.length := ha.2.lt_length
    have hrest_pw : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hrest_gt : ∀ b ∈ rest, a < b := (List.pairwise_cons.mp hpw).1
    by_cases halast : a = T.length - 1
    · simp only [buildRangesFromLMS, halast, ↓reduceIte]
      refine ⟨by simp, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro r hr
        simp only [List.mem_singleton] at hr
        subst hr; exact ⟨hstart, by omega⟩
      · intro i hi; simp at hi
      · intro r hr k hk1 hk2 hklms
        simp only [List.mem_singleton] at hr
        subst hr
        have hmem := hcov k hk1 (by omega) hklms
        rcases List.mem_cons.mp hmem with rfl | hbrest
        · omega
        · have := hrest_gt k hbrest; omega
      · intro r hr hlt
        simp only [List.mem_singleton] at hr
        subst hr; omega
    · simp only [buildRangesFromLMS, halast, ↓reduceIte]
      have ha_lt_last : a < T.length - 1 := by omega
      have hrest_all : ∀ b ∈ rest, a + 1 < b ∧ IsLMS T b := by
        intro b hb
        have hb_lms := (hall b (List.mem_cons_of_mem a hb)).2
        have hab := hrest_gt b hb
        have h2 := two_le_sub_of_lms_lt hab ha.2 hb_lms
        exact ⟨by omega, hb_lms⟩
      have hrest_cov : ∀ k, a + 1 < k → k < T.length → IsLMS T k → k ∈ rest := by
        intro k hk1 hk2 hklms
        have hmem := hcov k (by omega) hk2 hklms
        rcases List.mem_cons.mp hmem with rfl | hbrest
        · omega
        · exact hbrest
      obtain ⟨hne_tail, hstart_tail, hend_tail, hb_tail, hc_tail, hno_tail, hlms_tail⟩ :=
        ih (a + 1) (by omega) hrest_pw hrest_all hrest_cov
      set tail := buildRangesFromLMS (a + 1) (T.length - 1) rest
      refine ⟨by simp, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · have hlen : ((start, a) :: tail).length - 1 = (tail.length - 1) + 1 := by simp; omega
        have hget : (((start, a) :: tail)[((start, a) :: tail).length - 1]'(by simp)).2 =
            (tail[tail.length - 1]'(by omega)).2 := by
          simp only [hlen, List.getElem_cons_succ]
        exact hget.trans hend_tail
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hrt
        · exact ⟨by omega, halt⟩
        · exact hb_tail r hrt
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact hstart_tail
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hc_tail j (by simpa using hi)
      · intro r hr k hk1 hk2 hklms
        rcases List.mem_cons.mp hr with rfl | hrt
        · have hmem := hcov k hk1 (by omega) hklms
          rcases List.mem_cons.mp hmem with rfl | hbrest
          · omega
          · have := hrest_gt k hbrest; omega
        · exact hno_tail r hrt k hk1 hk2 hklms
      · intro r hr hlt
        rcases List.mem_cons.mp hr with rfl | hrt
        · exact ⟨ha.1, ha.2⟩
        · exact hlms_tail r hrt hlt

/-- For any string `T` with a unique final symbol (`HasUniqueLast T`), the constructive partition
`lmsPartitionRanges T` is a `ValidLMSPartition T`. -/
theorem validLMSPartition_lmsPartitionRanges {β : Type*} [LinearOrder β] {T : List β}
    (huniq : HasUniqueLast T) : ValidLMSPartition T (lmsPartitionRanges T) := by
  have hall : ∀ a ∈ lmsPositions T, 0 < a ∧ IsLMS T a := by
    intro a ha
    have hlms := mem_lmsPositions_iff.mp ha
    exact ⟨hlms.pos, hlms⟩
  have hcov : ∀ k, 0 < k → k < T.length → IsLMS T k → k ∈ lmsPositions T := by
    intro k _ _ hlms
    exact mem_lmsPositions_iff.mpr hlms
  obtain ⟨hne, hstart, hend, hbounds, hcontig, hno, hlms_lt⟩ :=
    buildRangesFromLMS_spec huniq.nonempty (lmsPositions T) 0 (by have := huniq.nonempty; omega)
      (pairwise_lt_lmsPositions T) hall hcov
  refine ⟨huniq.nonempty, hne, hstart, hend, hbounds, hcontig, hno, ?_⟩
  intro r₁ hr₁ r₂ hr₂ hne_s hpre
  have hb₁ := hbounds r₁ hr₁
  have hb₂ := hbounds r₂ hr₂
  have hr1_lt_last : r₁.2 < T.length - 1 := by
    by_contra hge
    have hr1_eq : r₁.2 = T.length - 1 := by omega
    have hlen_le := hpre.length_le
    rw [length_slice hb₁.1 hb₁.2, length_slice hb₂.1 hb₂.2] at hlen_le
    have hlen_lt : r₁.2 + 1 - r₁.1 < r₂.2 + 1 - r₂.1 := by
      rcases hlen_le.eq_or_lt with heq | hlt
      · exact absurd (List.IsPrefix.eq_of_length hpre
          (by rw [length_slice hb₁.1 hb₁.2, length_slice hb₂.1 hb₂.2]; exact heq)) hne_s
      · exact hlt
    have hg := List.IsPrefix.getElem hpre (i := r₁.2 - r₁.1)
      (by rw [length_slice hb₁.1 hb₁.2]; omega)
    rw [getElem_slice, getElem_slice] at hg
    have hidx1 : r₁.1 + (r₁.2 - r₁.1) = T.length - 1 := by omega
    have hidx2 : r₂.1 + (r₁.2 - r₁.1) + 1 < T.length := by omega
    exact huniq.ne_last (r₂.1 + (r₁.2 - r₁.1)) hidx2 (by simpa [hidx1] using hg.symm)
  obtain ⟨h12, hlms1⟩ := hlms_lt r₁ hr₁ hr1_lt_last
  exact ⟨h12, hlms1, huniq.ne_last r₁.2 (by omega)⟩

/-- `HasUniqueLast` is preserved across `lmsPartitionRanges` and `nextText`: only the final
phrase contains the unique final character `T[T.length - 1]`, so its nonterminal ID appears only
at the last position of `nextText`. -/
theorem hasUniqueLast_nextText {β : Type*} [LinearOrder β] {offset : ℕ} {T : List β}
    (huniq : HasUniqueLast T) :
    HasUniqueLast (nextText offset T (lmsPartitionRanges T)) := by
  have hv := validLMSPartition_lmsPartitionRanges huniq
  set ranges := lmsPartitionRanges T
  set phrases := partitionPhrases T ranges
  set D := sortedDict phrases
  have hlen : (nextText offset T ranges).length = ranges.length := length_nextText offset T ranges
  refine ⟨by rw [hlen]; exact hv.ranges_nonempty, ?_⟩
  intro i hi heq
  have hi' : i < ranges.length := by omega
  have hlast : ranges.length - 1 < ranges.length := by omega
  have hnt_eq : assignNT offset D (slice T (ranges[i]'hi').1 (ranges[i]'hi').2) =
      assignNT offset D (slice T (ranges[ranges.length - 1]'hlast).1
        (ranges[ranges.length - 1]'hlast).2) := by
    have h1 : (nextText offset T ranges)[i]'(by omega) =
        assignNT offset D (slice T (ranges[i]'hi').1 (ranges[i]'hi').2) := by
      simp [nextText, phrases, D, partitionPhrases]
    have h2 : (nextText offset T ranges)[(nextText offset T ranges).length - 1]'(by omega) =
        assignNT offset D (slice T (ranges[ranges.length - 1]'hlast).1
          (ranges[ranges.length - 1]'hlast).2) := by
      simp [nextText, phrases, D, partitionPhrases]
    exact h1.symm.trans (heq.trans h2)
  have hF1 : slice T (ranges[i]'hi').1 (ranges[i]'hi').2 ∈ D :=
    mem_sortedDict_iff.mpr (List.mem_map_of_mem (List.getElem_mem hi'))
  have hF2 : slice T (ranges[ranges.length - 1]'hlast).1
      (ranges[ranges.length - 1]'hlast).2 ∈ D :=
    mem_sortedDict_iff.mpr (List.mem_map_of_mem (List.getElem_mem hlast))
  have hidx_eq : D.idxOf (slice T (ranges[i]'hi').1 (ranges[i]'hi').2) =
      D.idxOf (slice T (ranges[ranges.length - 1]'hlast).1
        (ranges[ranges.length - 1]'hlast).2) := by
    simp only [assignNT] at hnt_eq; omega
  have hslice_eq : slice T (ranges[i]'hi').1 (ranges[i]'hi').2 =
      slice T (ranges[ranges.length - 1]'hlast).1 (ranges[ranges.length - 1]'hlast).2 := by
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hF1)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hF2)
    rw [← h1, ← h2]
    congr 1
  -- Show `ranges[i].2 < T.length - 1` strictly, whereas the last slice contains `T[T.length - 1]`.
  have hlt_end : ∀ (j : ℕ) (hj : j + 1 < ranges.length),
      (ranges[j]'(by omega)).2 < (ranges[j + 1]'hj).2 := by
    intro j hj
    have hb := hv.bounds (ranges[j + 1]'hj) (List.getElem_mem hj)
    have hc := hv.contiguous j hj
    omega
  have hmono : ∀ (a b : ℕ) (ha : a < b) (hb : b < ranges.length),
      (ranges[a]'(by omega)).2 < (ranges[b]'hb).2 := by
    intro a b ha hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases (Nat.lt_succ_iff.mp ha).eq_or_lt with rfl | hlt
      · exact hlt_end a hb
      · exact lt_trans (ih hlt (by omega)) (hlt_end b hb)
  have hi_end_lt : (ranges[i]'hi').2 < T.length - 1 := by
    rw [← hv.end_last]
    exact hmono i (ranges.length - 1) (by omega) hlast
  have hb_last := hv.bounds (ranges[ranges.length - 1]'hlast) (List.getElem_mem hlast)
  have hlast_mem : T[T.length - 1]'(by omega) ∈
      slice T (ranges[ranges.length - 1]'hlast).1 (ranges[ranges.length - 1]'hlast).2 := by
    have hpos : (ranges[ranges.length - 1]'hlast).2 - (ranges[ranges.length - 1]'hlast).1 <
        (slice T (ranges[ranges.length - 1]'hlast).1
          (ranges[ranges.length - 1]'hlast).2).length := by
      rw [length_slice hb_last.1 hb_last.2]; omega
    have hg := getElem_slice hpos
    have hidx : (ranges[ranges.length - 1]'hlast).1 +
        ((ranges[ranges.length - 1]'hlast).2 - (ranges[ranges.length - 1]'hlast).1) =
        T.length - 1 := by
      rw [hv.end_last]; omega
    have hmem : T[(ranges[ranges.length - 1]'hlast).1 +
        ((ranges[ranges.length - 1]'hlast).2 - (ranges[ranges.length - 1]'hlast).1)]'(by omega) ∈
        slice T (ranges[ranges.length - 1]'hlast).1 (ranges[ranges.length - 1]'hlast).2 := by
      rw [← hg]
      exact List.getElem_mem hpos
    have hT_eq : T[(ranges[ranges.length - 1]'hlast).1 +
        ((ranges[ranges.length - 1]'hlast).2 - (ranges[ranges.length - 1]'hlast).1)]'(by omega) =
        T[T.length - 1]'(by omega) := by
      congr 1
    exact hT_eq ▸ hmem
  rw [← hslice_eq] at hlast_mem
  obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hlast_mem
  rw [getElem_slice] at hgk
  have hb_i := hv.bounds (ranges[i]'hi') (List.getElem_mem hi')
  rw [length_slice hb_i.1 hb_i.2] at hk
  exact huniq.ne_last ((ranges[i]'hi').1 + k) (by omega) hgk

/-- Constructive `k + 1`-iteration `LMSg` trace on any input `T₀` satisfying `HasUniqueLast T₀`. -/
def lmsgRun (T₀ : List α) (huniq : HasUniqueLast T₀) :
    ∀ (k : ℕ), { tr : LMSGTrace T₀ (k + 1) // tr.IsValid ∧ HasUniqueLast tr.text }
  | 0 =>
    let rs := lmsPartitionRanges T₀
    let hv := validLMSPartition_lmsPartitionRanges huniq
    ⟨LMSGTrace.first 0 rs hv, ⟨trivial, hasUniqueLast_nextText huniq⟩⟩
  | k + 1 =>
    let prev := lmsgRun T₀ huniq k
    let rs := lmsPartitionRanges prev.1.text
    let hv := validLMSPartition_lmsPartitionRanges prev.2.2
    let offset := (k + 1) * (T₀.length + 1)
    ⟨LMSGTrace.step prev.1 offset rs, ⟨⟨prev.2.1, hv⟩, hasUniqueLast_nextText prev.2.2⟩⟩

/-- **Constructive Lemma 1 (`\label{lem:gram}`, `main.tex:132-134`)**: for any text `T₀` with a
unique final symbol and any iteration `k ≥ 0` (i.e. iteration `i = k + 1 ≥ 1`) of `lmsgRun`,
if two nonterminals at positions `q₁, q₂` of `T^{i+1}` satisfy `X < Y`, then the expanded suffix
of `T₀` starting at `q₁` is strictly lexicographically smaller than the expanded suffix starting
at `q₂`. -/
theorem lemma_gram_lmsgRun {T₀ : List α} (huniq : HasUniqueLast T₀) (k : ℕ)
    {q₁ q₂ : ℕ}
    (hq₁ : q₁ < (lmsgRun T₀ huniq k).1.text.length)
    (hq₂ : q₂ < (lmsgRun T₀ huniq k).1.text.length)
    (hlt : (lmsgRun T₀ huniq k).1.text[q₁]'hq₁ < (lmsgRun T₀ huniq k).1.text[q₂]'hq₂) :
    expandPhrase (lmsgRun T₀ huniq k).1.expandSym ((lmsgRun T₀ huniq k).1.text.drop q₁) <
      expandPhrase (lmsgRun T₀ huniq k).1.expandSym ((lmsgRun T₀ huniq k).1.text.drop q₂) :=
  lemma_gram (lmsgRun T₀ huniq k).1 (lmsgRun T₀ huniq k).2.1 hq₁ hq₂ hlt

end LMSGAndLemma1

/-- If `T` contains an LMS position strictly before its final index, then `lmsPartitionRanges T`
produces at least 2 phrases. -/
theorem two_le_length_lmsPartitionRanges_of_isLMS {β : Type*} [LinearOrder β] {T : List β}
    {a : ℕ} (ha : IsLMS T a) (hlt : a < T.length - 1) :
    2 ≤ (lmsPartitionRanges T).length := by
  have hmem : a ∈ lmsPositions T := mem_lmsPositions_iff.mpr ha
  have hpw := pairwise_lt_lmsPositions T
  cases hps : lmsPositions T with
  | nil => simp [hps] at hmem
  | cons a₀ rest =>
    have ha₀_le : a₀ ≤ a := by
      rw [hps] at hmem hpw
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hpw).1 a hrest).le
    have hne : a₀ ≠ T.length - 1 := by omega
    have hpos : ∀ s l r, 0 < (buildRangesFromLMS s l r).length := by
      intro s l r
      cases r with
      | nil => simp [buildRangesFromLMS]
      | cons b rs =>
        simp only [buildRangesFromLMS]
        split <;> simp
    simp only [lmsPartitionRanges, hps, buildRangesFromLMS, hne, ↓reduceIte, List.length_cons]
    have := hpos (a₀ + 1) (T.length - 1) rest
    omega

/-- Helper: two strictly increasing lists of naturals with identical membership are equal. -/
private theorem eq_of_pairwise_lt_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr (List.mem_cons_self ..)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).mp (List.mem_cons_self ..)) (by simp)
  | a :: r₁, b :: r₂, hp₁, hp₂, h => by
    have ha_le : a ≤ b := by
      rcases List.mem_cons.mp ((h b).mpr (List.mem_cons_self ..)) with rfl | hbr
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hp₁).1 b hbr).le
    have hb_le : b ≤ a := by
      rcases List.mem_cons.mp ((h a).mp (List.mem_cons_self ..)) with rfl | har
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hp₂).1 a har).le
    have hab : a = b := le_antisymm ha_le hb_le
    subst hab
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff (List.pairwise_cons.mp hp₁).2
      (List.pairwise_cons.mp hp₂).2 fun x => ?_
    constructor
    · intro hx
      have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp hp₁).1 x hx)
      rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx)) with rfl | hx2
      · exact absurd rfl hne
      · exact hx2
    · intro hx
      have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp hp₂).1 x hx)
      rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx1
      · exact absurd rfl hne
      · exact hx1

/-- Helper: a length-2 slice `slice T i (i + 1)` equals `[T[i], T[i + 1]]`. -/
private theorem slice_pair_eq {β : Type*} {T : List β} {i : ℕ} (hi : i + 1 < T.length) :
    slice T i (i + 1) = [T[i], T[i + 1]] := by
  refine List.ext_getElem (by rw [length_slice (by omega) hi]; simp; omega) fun k hk _ => ?_
  rw [getElem_slice]
  have hk2 : k < 2 := by rw [length_slice (by omega) hi] at hk; omega
  rcases k with _ | _ | _ <;> first | omega | simp

/-- Concrete non-degenerate joint witness for `lemma_suffs` on a multi-read collection with
sentinel `0`. -/
theorem witness_lemma_suffs :
    let exp : ℕ → List ℕ := fun
      | 10 => [2, 1]
      | 11 => [0]
      | 12 => [3, 1]
      | _ => [1]
    let D : Set (List ℕ) := {[10, 11], [12, 11], [10]}
    IsStringIndependent 0 exp D ∧
      IsSuffixPhrase 0 exp [10, 11] ∧
      ¬([10, 11] <+: [12, 11]) := by
  intro exp D
  have hnonempty : ∀ b : ℕ, 0 < (exp b).length := by
    intro b
    rcases eq_or_ne b 10 with rfl | h10
    · simp [exp]
    · rcases eq_or_ne b 11 with rfl | h11
      · simp [exp]
      · rcases eq_or_ne b 12 with rfl | h12
        · simp [exp]
        · simp [exp]
  have hind : IsStringIndependent 0 exp D := by
    intro F hF k hk
    rcases hF with rfl | rfl | rfl
    · have hexp : expandPhrase exp [10, 11] = [2, 1, 0] := by
        rw [expandPhrase_pair]; simp [exp]
      simp only [hexp] at hk ⊢
      have hk' : k + 1 < 3 := by simpa using hk
      rcases k with _ | _ | _ <;> first | omega | simp
    · have hexp : expandPhrase exp [12, 11] = [3, 1, 0] := by
        rw [expandPhrase_pair]; simp [exp]
      simp only [hexp] at hk ⊢
      have hk' : k + 1 < 3 := by simpa using hk
      rcases k with _ | _ | _ <;> first | omega | simp
    · have hexp : expandPhrase exp [10] = [2, 1] := by
        rw [expandPhrase_singleton]; simp [exp]
      simp only [hexp] at hk ⊢
      have hk' : k + 1 < 2 := by simpa using hk
      rcases k with _ | _ <;> first | omega | simp
  have hsuf : IsSuffixPhrase 0 exp [10, 11] := by
    unfold IsSuffixPhrase
    rw [expandPhrase_pair]; simp [exp]
  exact ⟨hind, hsuf, lemma_suffs hnonempty hind hsuf (by simp [D]) (by decide)⟩

/-- Concrete non-degenerate joint witness for `lemma_gram_lmsgRun` across 2 iterations (`k = 1`,
i.e. iteration 2 of `LMSg`) on a repetitive sentinel-terminated text. -/
theorem witness_lemma_gram_two_iterations :
    let T₀ : List ℕ := [3, 1, 3, 2, 3, 1, 3, 2, 3, 1, 0]
    ∃ (huniq : HasUniqueLast T₀),
      2 ≤ (lmsgRun T₀ huniq 1).1.text.length ∧
      expandPhrase (lmsgRun T₀ huniq 1).1.expandSym (lmsgRun T₀ huniq 1).1.text = T₀ := by
  intro T₀
  have huniq : HasUniqueLast T₀ := by
    refine ⟨by simp [T₀], fun i hi => ?_⟩
    simp only [T₀, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | omega | (simp [T₀])
  refine ⟨huniq, ?_, (lmsgRun T₀ huniq 1).1.expand_text_eq (lmsgRun T₀ huniq 1).2.1⟩
  have hlen : (lmsgRun T₀ huniq 1).1.text.length =
      (lmsPartitionRanges (nextText 0 T₀ (lmsPartitionRanges T₀))).length := by
    simp [lmsgRun, LMSGTrace.text]
  rw [hlen]
  have hlms_pos : lmsPositions T₀ = [1, 3, 5, 7, 10] := by
    refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_lmsPositions T₀) (by decide) fun i => ?_
    rw [mem_lmsPositions_iff]
    constructor
    · intro hi
      have hlt : i < 11 := hi.lt_length
      have hpos : 0 < i := hi.pos
      have hpred := hi.lt_pred
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
      · omega
      · simp
      · simp [T₀] at hpred
      · simp
      · simp [T₀] at hpred
      · simp
      · simp [T₀] at hpred
      · simp
      · simp [T₀] at hpred
      · have hS := (isSType_iff_of_lt (T := T₀) (i := 9) (by simp [T₀])).mp hi.sType
        simp [T₀] at hS
      · simp
      · omega
    · intro hi
      have hmem : i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 10 := by simpa using hi
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by omega, by simp [T₀],
          (isSType_iff_of_lt (by simp [T₀])).mpr (Or.inl (by simp [T₀])),
          (isLType_iff_of_lt (by simp [T₀])).mpr (Or.inl (by simp [T₀]))⟩
      · exact ⟨by omega, by simp [T₀],
          (isSType_iff_of_lt (by simp [T₀])).mpr (Or.inl (by simp [T₀])),
          (isLType_iff_of_lt (by simp [T₀])).mpr (Or.inl (by simp [T₀]))⟩
      · exact ⟨by omega, by simp [T₀],
          (isSType_iff_of_lt (by simp [T₀])).mpr (Or.inl (by simp [T₀])),
          (isLType_iff_of_lt (by simp [T₀])).mpr (Or.inl (by simp [T₀]))⟩
      · exact ⟨by omega, by simp [T₀],
          (isSType_iff_of_lt (by simp [T₀])).mpr (Or.inl (by simp [T₀])),
          (isLType_iff_of_lt (by simp [T₀])).mpr (Or.inl (by simp [T₀]))⟩
      · exact ⟨by omega, by simp [T₀],
          by simpa [T₀] using isSType_last (T := T₀) (by simp [T₀]),
          (isLType_iff_of_lt (by simp [T₀])).mpr (Or.inl (by simp [T₀]))⟩
  have hranges : lmsPartitionRanges T₀ = [(0, 1), (2, 3), (4, 5), (6, 7), (8, 10)] := by
    simp [lmsPartitionRanges, hlms_pos, buildRangesFromLMS, T₀]
  set T₁ := nextText 0 T₀ (lmsPartitionRanges T₀)
  have hT₁_len : T₁.length = 5 := by simp [T₁, hranges]
  set D := sortedDict (partitionPhrases T₀ (lmsPartitionRanges T₀))
  have hs1 : slice T₀ 2 3 = [3, 2] := by
    simpa [T₀] using slice_pair_eq (T := T₀) (i := 2) (by simp [T₀])
  have hs2 : slice T₀ 4 5 = [3, 1] := by
    simpa [T₀] using slice_pair_eq (T := T₀) (i := 4) (by simp [T₀])
  have hs3 : slice T₀ 6 7 = [3, 2] := by
    simpa [T₀] using slice_pair_eq (T := T₀) (i := 6) (by simp [T₀])
  have hmem31 : ([3, 1] : List ℕ) ∈ D := by
    rw [mem_sortedDict_iff]
    refine List.mem_map.mpr ⟨(4, 5), ?_, hs2⟩
    simp [hranges]
  have hmem32 : ([3, 2] : List ℕ) ∈ D := by
    rw [mem_sortedDict_iff]
    refine List.mem_map.mpr ⟨(2, 3), ?_, hs1⟩
    simp [hranges]
  have hlms_lt : lmsLt ([3, 1] : List ℕ) [3, 2] := by
    refine lmsLt_of_first_diff (k := 1) (by simp) (by simp) (fun t ht => ?_) (by decide)
    have : t = 0 := by omega
    subst this; rfl
  have hnt_lt : assignNT 0 D [3, 1] < assignNT 0 D [3, 2] :=
    assignNT_lt_of_lmsLt (pairwise_lmsLt_sortedDict _) hmem31 hmem32 hlms_lt
  have hT₁_1 : T₁[1]'(by omega) = assignNT 0 D [3, 2] := by
    simp [T₁, nextText, partitionPhrases, hranges, D, hs1]
  have hT₁_2 : T₁[2]'(by omega) = assignNT 0 D [3, 1] := by
    simp [T₁, nextText, partitionPhrases, hranges, D, hs2]
  have hT₁_3 : T₁[3]'(by omega) = assignNT 0 D [3, 2] := by
    simp [T₁, nextText, partitionPhrases, hranges, D, hs3]
  have hlms2 : IsLMS T₁ 2 := by
    refine ⟨by omega, by omega, ?_, ?_⟩
    · exact (isSType_iff_of_lt (by omega)).mpr (Or.inl (by rw [hT₁_2, hT₁_3]; exact hnt_lt))
    · exact (isLType_iff_of_lt (by omega)).mpr (Or.inl (by rw [hT₁_1, hT₁_2]; exact hnt_lt))
  exact two_le_length_lmsPartitionRanges_of_isLMS hlms2 (by omega)

end Papers.arxiv_2011_07999
