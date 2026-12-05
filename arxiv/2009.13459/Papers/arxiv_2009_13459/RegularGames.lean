module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Markgraf, Chih-Duo Hong, Anthony W.
   Lin, Muhammad Najib, Daniel Neider, "Parameterized Synthesis with Safety Properties",
   arXiv:2009.13459, https://arxiv.org/abs/2009.13459. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Automata.Transducers.Transducer
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Data.Fintype.BigOperators
public import Papers.arxiv_2009_13459.SafetyGames

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.ByContra

/-!
# Length-Preserving Transducers, Regular Safety Games, and Decidable Membership Queries

This module formalizes Section 3 (Preliminaries: length-preserving transducers, regular arenas,
and regular safety games) and Section 4 (length-slice reduction and decidability of membership
queries, plus regularity of the equivalence-check languages) of Oliver Markgraf, Chih-Duo Hong,
Anthony W. Lin, Muhammad Najib, and Daniel Neider, *Parameterized Synthesis with Safety
Properties* (`arXiv:2009.13459`).

## Main definitions

- `Papers.arxiv_2009_13459.LengthPreservingTransducer`:
  length-preserving finite-state transducer $\mathcal{T}$ over $\Sigma \times \Sigma$ extending
  `Cslib.Automata.NA.FinAcc`, equipped with a `Cslib.Automata.Transducer` instance
  (`main.tex:700-705`).
- `Papers.arxiv_2009_13459.RegularArena`,
  `Papers.arxiv_2009_13459.RegularSafetyGame`:
  regular arenas $\mathcal{A}_{\mathcal{R}} = (L(\mathcal{A}_{V_0}), L(\mathcal{A}_{V_1}),
  R(\mathcal{T}_E))$ and regular safety games $\mathcal{G}_{\mathcal{R}}$ (`main.tex:760-762`).
- `Papers.arxiv_2009_13459.lengthSliceGame`,
  `Papers.arxiv_2009_13459.RegularSafetyGame.inducedFiniteGame`:
  the induced finite safety game on words of length $|w|$ (`main.tex:893-897`).

## Main results

- `Papers.arxiv_2009_13459.LengthPreservingTransducer.rel_iff_exists_run`:
  equivalence between `Translates` and accepting state-sequence runs (`main.tex:702-705`).
- `Papers.arxiv_2009_13459.mem_maxSafeRegion_iff_lengthSlice` and
  `Papers.arxiv_2009_13459.RegularSafetyGame.mem_maxSafeRegion_iff_inducedFiniteGame`:
  reduction of membership in the global maximal safe region to the induced finite safety game
  on words of length $|w|$ (`main.tex:893-897`).
- `Papers.arxiv_2009_13459.RegularSafetyGame.decidableMemMaxSafeRegion`:
  decidability of the membership query $Mem(w)$ for finite-state regular safety games
  (`main.tex:900-901`).
- `Papers.arxiv_2009_13459.LengthPreservingTransducer.isRegular_relPreimage`:
  regularity of $R(\mathcal{T})^{-1}(L)$ for any regular language $L$.
-/

public section

namespace Papers.arxiv_2009_13459

open Cslib Cslib.Automata Cslib.Automata.Acceptor

/-- View a `Language α` explicitly as a `Set (List α)` for clean set-theoretic operations. -/
def langSet {α : Type*} (L : Language α) : Set (List α) :=
  { w | w ∈ L }

/-- Membership in `langSet L` coincides with membership in `L`. -/
@[simp]
theorem mem_langSet {α : Type*} {L : Language α} {w : List α} :
    w ∈ langSet L ↔ w ∈ L :=
  Iff.rfl

/-- View a `Set (List α)` explicitly as a `Language α`. -/
def setLang {α : Type*} (S : Set (List α)) : Language α :=
  { w | w ∈ S }

/-- Membership in `setLang S` coincides with membership in `S`. -/
@[simp]
theorem mem_setLang {α : Type*} {S : Set (List α)} {w : List α} :
    w ∈ setLang S ↔ w ∈ S :=
  Iff.rfl

/-- Round-trip identity `langSet (setLang S) = S`. -/
@[simp]
theorem langSet_setLang {α : Type*} (S : Set (List α)) :
    langSet (setLang S) = S := by
  ext w
  rfl

/-- Round-trip identity `setLang (langSet L) = L`. -/
@[simp]
theorem setLang_langSet {α : Type*} (L : Language α) :
    setLang (langSet L) = L := by
  ext w
  rfl

/-! ### Finite-State NFA Utilities -/

section NFAUtils

variable {Q Q' α : Type*}

/-- Reindex the state type of a `Cslib.Automata.NA.FinAcc` along an equivalence. -/
def naReindex (e : Q ≃ Q') (A : NA.FinAcc Q α) : NA.FinAcc Q' α where
  Tr q₁ a q₂ := A.Tr (e.symm q₁) a (e.symm q₂)
  start := e '' A.start
  accept := e '' A.accept

private theorem naReindex_mtr_iff (e : Q ≃ Q') (A : NA.FinAcc Q α)
    {q₁ q₂ : Q'} {w : List α} :
    (naReindex e A).MTr q₁ w q₂ ↔ A.MTr (e.symm q₁) w (e.symm q₂) := by
  induction w generalizing q₁ with
  | nil =>
    simp only [LTS.MTr.nil_iff]
    exact ⟨fun h ↦ by rw [h], fun h ↦ e.symm.injective h⟩
  | cons a w ih =>
    simp only [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨q, htr, hmtr⟩
      exact ⟨e.symm q, htr, (ih (q₁ := q)).mp hmtr⟩
    · rintro ⟨p, htr, hmtr⟩
      refine ⟨e p, ?_, (ih (q₁ := e p)).mpr ?_⟩
      · simpa [naReindex] using htr
      · simpa using hmtr

/-- Reindexing an NFA preserves its recognized language. -/
theorem language_naReindex (e : Q ≃ Q') (A : NA.FinAcc Q α) :
    language (naReindex e A) = language A := by
  ext w
  simp only [mem_language, Acceptor.Accepts]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, hmtr⟩
    have h := (naReindex_mtr_iff e A).mp hmtr
    simp only [Equiv.symm_apply_apply] at h
    exact ⟨s, hs, t, ht, h⟩
  · rintro ⟨s, hs, t, ht, hmtr⟩
    refine ⟨e s, ⟨s, hs, rfl⟩, e t, ⟨t, ht, rfl⟩, (naReindex_mtr_iff e A).mpr ?_⟩
    simpa only [Equiv.symm_apply_apply] using hmtr

/-- Every finite-state `Cslib.Automata.NA.FinAcc` (in any universe) accepts a regular language. -/
theorem isRegular_language_na [Finite Q] (A : NA.FinAcc Q α) :
    Language.IsRegular (language A) := by
  have : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  rw [Cslib.Language.IsRegular.iff_nfa]
  exact ⟨Fin (Fintype.card Q), inferInstance, naReindex e A, language_naReindex e A⟩

/-- Computable subset-construction step on `Finset Q` for a finite-state NFA. -/
def naStepFinset [Fintype Q] (A : NA.FinAcc Q α)
    [∀ q a, DecidablePred (A.Tr q a)] (S : Finset Q) (a : α) : Finset Q :=
  Finset.univ.filter fun q' ↦ ∃ q ∈ S, A.Tr q a q'

/-- Computable subset-construction evaluation on `Finset Q` for a finite-state NFA. -/
def naEvalFinset [Fintype Q] (A : NA.FinAcc Q α)
    [∀ q a, DecidablePred (A.Tr q a)] : Finset Q → List α → Finset Q
  | S, [] => S
  | S, a :: w => naEvalFinset A (naStepFinset A S a) w

private theorem mem_naEvalFinset_iff [Fintype Q] (A : NA.FinAcc Q α)
    [∀ q a, DecidablePred (A.Tr q a)] (S : Finset Q) (w : List α) (q' : Q) :
    q' ∈ naEvalFinset A S w ↔ ∃ q ∈ S, A.MTr q w q' := by
  induction w generalizing S with
  | nil =>
    simp [naEvalFinset]
  | cons a w ih =>
    simp only [naEvalFinset, ih, naStepFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      LTS.MTr.cons_iff]
    constructor
    · rintro ⟨p, ⟨q, hqS, htr⟩, hmtr⟩
      exact ⟨q, hqS, p, htr, hmtr⟩
    · rintro ⟨q, hqS, p, htr, hmtr⟩
      exact ⟨p, ⟨q, hqS, htr⟩, hmtr⟩

/-- Computable decidability of word membership in a finite-state `NA.FinAcc`. -/
@[instance_reducible]
def decidableMemLanguageNA [Fintype Q] (A : NA.FinAcc Q α)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] :
    DecidablePred (· ∈ language A) := fun w ↦
  let S₀ : Finset Q := Finset.univ.filter (· ∈ A.start)
  decidable_of_iff (∃ q' ∈ naEvalFinset A S₀ w, q' ∈ A.accept) <| by
    simp only [mem_language, Acceptor.Accepts, mem_naEvalFinset_iff, S₀, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q', ⟨q, hq, hmtr⟩, hq'⟩
      exact ⟨q, hq, q', hq', hmtr⟩
    · rintro ⟨q, hq, q', hq', hmtr⟩
      exact ⟨q', ⟨q, hq, hmtr⟩, hq'⟩

end NFAUtils

/-! ### Length-Preserving Transducers -/

section Transducers

variable {Q α : Type*}

/-- A **length-preserving transducer** $\mathcal{T} = (Q, \Sigma, q_I, \delta, F)$
(`main.tex:700-705`), represented as an extension of `Cslib.Automata.NA.FinAcc Q (α × α)`
processing equal-length pairs of words synchronously symbol by symbol. -/
structure LengthPreservingTransducer (Q α : Type*)
    extends NA.FinAcc Q (α × α)

namespace LengthPreservingTransducer

/-- `LengthPreservingTransducer` implements `Cslib.Automata.Transducer`: it relates two words
$u, v \in \Sigma^*$ iff $|u| = |v|$ and $\mathrm{zip}(u, v)$ is accepted by the underlying NFA
(`main.tex:701-705`). -/
instance : Transducer (LengthPreservingTransducer Q α) α α where
  Translates T u v := u.length = v.length ∧ List.zip u v ∈ language T.toFinAcc

/-- The binary relation $R(\mathcal{T}) \subseteq \Sigma^* \times \Sigma^*$ defined by a
length-preserving transducer $\mathcal{T}$ (`main.tex:704-705`). -/
def rel (T : LengthPreservingTransducer Q α) (u v : List α) : Prop :=
  Transducer.Translates T u v

/-- Characterization of `T.rel u v`. -/
theorem rel_iff (T : LengthPreservingTransducer Q α) (u v : List α) :
    T.rel u v ↔ u.length = v.length ∧ List.zip u v ∈ language T.toFinAcc :=
  Iff.rfl

/-- Every pair $(u, v) \in R(\mathcal{T})$ has equal length (`main.tex:701`). -/
theorem rel_length_eq {T : LengthPreservingTransducer Q α} {u v : List α}
    (h : T.rel u v) : u.length = v.length :=
  h.1

private theorem mtr_zip_iff_exists_run (T : LengthPreservingTransducer Q α)
    {u v : List α} (hlen : u.length = v.length) {s t : Q} :
    T.MTr s (List.zip u v) t ↔
      ∃ run : Fin (u.length + 1) → Q,
        run 0 = s ∧
        run (Fin.last u.length) = t ∧
        ∀ i : Fin u.length,
          T.Tr (run i.castSucc) (u[i.1], v[i.1]'(hlen ▸ i.2)) (run i.succ) := by
  induction u generalizing v s with
  | nil =>
    cases v with
    | nil =>
      simp only [List.zip_nil_left, LTS.MTr.nil_iff, List.length_nil]
      constructor
      · rintro rfl
        exact ⟨fun _ ↦ s, rfl, rfl, fun i ↦ Fin.elim0 i⟩
      · rintro ⟨run, h0, hlast, -⟩
        rw [← h0, ← hlast]
        rfl
    | cons _ _ => cases hlen
  | cons a u ih =>
    cases v with
    | nil => cases hlen
    | cons b v =>
      have hlen' : u.length = v.length := Nat.succ.inj hlen
      simp only [List.zip_cons_cons, LTS.MTr.cons_iff, List.length_cons]
      constructor
      · rintro ⟨q, htr, hmtr⟩
        obtain ⟨run', h0', hlast', hstep'⟩ := (ih hlen').mp hmtr
        refine ⟨Fin.cons s run', rfl, ?_, ?_⟩
        · rw [← Fin.succ_last, Fin.cons_succ]
          exact hlast'
        · intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simpa [h0'] using htr
          · simpa using hstep' j
      · rintro ⟨run, h0, hlast, hstep⟩
        refine ⟨run 1, ?_, (ih hlen').mpr ⟨fun j ↦ run j.succ, rfl, ?_, ?_⟩⟩
        · have h0step := hstep 0
          simpa [h0] using h0step
        · simpa using hlast
        · intro j
          simpa using hstep j.succ

/-- Explicit run-sequence characterization of $R(\mathcal{T})$ (`main.tex:702-705`):
$(u, v) \in R(\mathcal{T})$ iff $|u| = |v|$ and there exists an accepting state sequence
$q_0 q_1 \dots q_n$ with $q_0 \in q_I$, $(q_{i-1}, (u_i, v_i), q_i) \in \delta$, and $q_n \in F$. -/
theorem rel_iff_exists_run (T : LengthPreservingTransducer Q α) (u v : List α) :
    T.rel u v ↔
      ∃ hlen : u.length = v.length,
        ∃ run : Fin (u.length + 1) → Q,
          run 0 ∈ T.start ∧
          run (Fin.last u.length) ∈ T.accept ∧
          ∀ i : Fin u.length,
            T.Tr (run i.castSucc) (u[i.1], v[i.1]'(hlen ▸ i.2)) (run i.succ) := by
  constructor
  · rintro ⟨hlen, s, hs, t, ht, hmtr⟩
    obtain ⟨run, h0, hlast, hstep⟩ := (T.mtr_zip_iff_exists_run hlen).mp hmtr
    exact ⟨hlen, run, h0 ▸ hs, hlast ▸ ht, hstep⟩
  · rintro ⟨hlen, run, h0, hlast, hstep⟩
    refine ⟨hlen, run 0, h0, run (Fin.last u.length), hlast, ?_⟩
    exact (T.mtr_zip_iff_exists_run hlen).mpr ⟨run, rfl, rfl, hstep⟩

/-- Decidability of `T.rel` for a finite-state length-preserving transducer with decidable
start, accept, and transition predicates. -/
@[instance_reducible]
def decidableRel [Fintype Q] (T : LengthPreservingTransducer Q α)
    [DecidablePred (· ∈ T.start)] [DecidablePred (· ∈ T.accept)]
    [∀ q p, DecidablePred (T.Tr q p)] :
    DecidableRel T.rel := fun u v ↦
  let hdec : DecidablePred (· ∈ language T.toFinAcc) := decidableMemLanguageNA T.toFinAcc
  @instDecidableAnd _ _ inferInstance (hdec (List.zip u v))

/-- Product NFA recognizing the preimage $R(\mathcal{T})^{-1}(L(\mathcal{A}))$. -/
def preimageNA {Q' : Type*} (T : LengthPreservingTransducer Q α)
    (A : NA.FinAcc Q' α) : NA.FinAcc (Q × Q') α where
  Tr p a p' := ∃ b : α, T.Tr p.1 (a, b) p'.1 ∧ A.Tr p.2 b p'.2
  start := T.start ×ˢ A.start
  accept := T.accept ×ˢ A.accept

private theorem preimageNA_mtr_iff {Q' : Type*} (T : LengthPreservingTransducer Q α)
    (A : NA.FinAcc Q' α) {p₁ p₂ : Q × Q'} {u : List α} :
    (T.preimageNA A).MTr p₁ u p₂ ↔
      ∃ v : List α, u.length = v.length ∧
        T.MTr p₁.1 (List.zip u v) p₂.1 ∧ A.MTr p₁.2 v p₂.2 := by
  induction u generalizing p₁ with
  | nil =>
    simp only [LTS.MTr.nil_iff, List.length_nil]
    constructor
    · rintro rfl
      exact ⟨[], rfl, .refl, .refl⟩
    · rintro ⟨v, hv, hT, hA⟩
      cases v with
      | nil =>
        cases p₁; cases p₂
        simp only [List.zip_nil_left, LTS.MTr.nil_iff] at hT hA
        exact Prod.ext hT hA
      | cons _ _ => cases hv
  | cons a u ih =>
    simp only [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨p, ⟨b, hT, hA⟩, hmtr⟩
      obtain ⟨v, hlen, hTm, hAm⟩ := (ih (p₁ := p)).mp hmtr
      exact ⟨b :: v, congrArg Nat.succ hlen, .stepL hT hTm, .stepL hA hAm⟩
    · rintro ⟨v, hlen, hTm, hAm⟩
      cases v with
      | nil => cases hlen
      | cons b v =>
        simp only [List.zip_cons_cons, LTS.MTr.cons_iff] at hTm hAm
        obtain ⟨qT, hT1, hT2⟩ := hTm
        obtain ⟨qA, hA1, hA2⟩ := hAm
        exact ⟨(qT, qA), ⟨b, hT1, hA1⟩, (ih (p₁ := (qT, qA))).mpr ⟨v, Nat.succ.inj hlen, hT2, hA2⟩⟩

/-- The product NFA `T.preimageNA A` recognizes exactly the relational preimage
$R(\mathcal{T})^{-1}(L(\mathcal{A}))$. -/
theorem language_preimageNA {Q' : Type*} (T : LengthPreservingTransducer Q α)
    (A : NA.FinAcc Q' α) :
    langSet (language (T.preimageNA A)) = relPreimage T.rel (langSet (language A)) := by
  ext u
  rw [mem_langSet, mem_language, mem_relPreimage]
  simp only [Acceptor.Accepts, mem_langSet, mem_language, rel_iff]
  constructor
  · rintro ⟨p₁, ⟨hsT, hsA⟩, p₂, ⟨haT, haA⟩, hmtr⟩
    obtain ⟨v, hlen, hTm, hAm⟩ := (T.preimageNA_mtr_iff A).mp hmtr
    exact ⟨v, ⟨p₁.2, hsA, p₂.2, haA, hAm⟩, hlen, p₁.1, hsT, p₂.1, haT, hTm⟩
  · rintro ⟨v, ⟨sA, hsA, tA, htA, hAm⟩, hlen, sT, hsT, tT, htT, hTm⟩
    refine ⟨(sT, sA), ⟨hsT, hsA⟩, (tT, tA), ⟨htT, htA⟩, ?_⟩
    exact (T.preimageNA_mtr_iff A).mpr ⟨v, hlen, hTm, hAm⟩

/-- The preimage of any regular language under a finite-state length-preserving transducer is
regular. -/
theorem isRegular_relPreimage [Finite Q] (T : LengthPreservingTransducer Q α)
    {L : Language α} (hL : Language.IsRegular L) :
    Language.IsRegular (setLang (relPreimage T.rel (langSet L))) := by
  obtain ⟨Q', hfin, A, rfl⟩ := Cslib.Language.IsRegular.iff_nfa.mp hL
  have heq : setLang (relPreimage T.rel (langSet (language A))) = language (T.preimageNA A) := by
    ext u
    rw [mem_setLang, ← T.language_preimageNA A, mem_langSet]
  rw [heq]
  exact isRegular_language_na (T.preimageNA A)

end LengthPreservingTransducer

end Transducers

/-! ### Length-Slice Decomposition of Length-Preserving Safety Games -/

section LengthSlice

variable {α : Type*}

/-- The finite sub-arena of a length-preserving arena on words of fixed length `k`
(`main.tex:893-897`). -/
def lengthSliceArena (A : Arena (List α)) (k : ℕ) : Arena (List.Vector α k) where
  V₀ := { v | v.val ∈ A.V₀ }
  V₁ := { v | v.val ∈ A.V₁ }
  disjoint := by
    rw [Set.disjoint_left]
    intro v hv₀ hv₁
    exact A.not_mem_V₁_of_mem_V₀ hv₀ hv₁
  edge u v := A.edge u.val v.val
  edge_mem := by
    intro u v huv
    exact A.edge_mem huv

/-- Membership in `(lengthSliceArena A k).vertices`. -/
theorem mem_lengthSliceArena_vertices (A : Arena (List α)) (k : ℕ) (v : List.Vector α k) :
    v ∈ (lengthSliceArena A k).vertices ↔ v.val ∈ A.vertices := by
  rw [Arena.mem_vertices, Arena.mem_vertices]
  rfl

/-- The finite induced safety game on words of fixed length `k`, obtained by restricting
a length-preserving safety game `G` to `List.Vector α k` (`main.tex:893-897`). -/
def lengthSliceGame (G : SafetyGame (List α)) (k : ℕ) : SafetyGame (List.Vector α k) where
  arena := lengthSliceArena G.arena k
  init := { v | v.val ∈ G.init }
  bad := { v | v.val ∈ G.bad }
  init_subset := fun v hv ↦ (mem_lengthSliceArena_vertices G.arena k v).mpr (G.init_subset hv)
  bad_subset := fun v hv ↦ (mem_lengthSliceArena_vertices G.arena k v).mpr (G.bad_subset hv)

/-- The number of words of length `k` over a finite alphabet $\Sigma$ is $|\Sigma|^k$
(`main.tex:894`). -/
theorem card_lengthSlice [Fintype α] (k : ℕ) :
    Fintype.card (List.Vector α k) = Fintype.card α ^ k :=
  card_vector k

private theorem mem_lengthSlice_cast {G : SafetyGame (List α)} {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) {v : List α} (hv₁ : v.length = k₁) (hv₂ : v.length = k₂) :
    (⟨v, hv₁⟩ : List.Vector α k₁) ∈ (lengthSliceGame G k₁).maxSafeRegion →
    (⟨v, hv₂⟩ : List.Vector α k₂) ∈ (lengthSliceGame G k₂).maxSafeRegion := by
  subst hk
  exact id

/-- **Length-slice equivalence** (`main.tex:893-897`):
In any safety game with a length-preserving edge relation, a word $w$ belongs to the global
greatest safe region `G.maxSafeRegion` iff the corresponding vertex `⟨w, rfl⟩` belongs to the
greatest safe region of the finite length-$|w|$ slice game. -/
theorem mem_maxSafeRegion_iff_lengthSlice (G : SafetyGame (List α))
    (hlen : ∀ ⦃u v⦄, G.arena.edge u v → u.length = v.length) (w : List α) :
    w ∈ G.maxSafeRegion ↔
      (⟨w, rfl⟩ : List.Vector α w.length) ∈ (lengthSliceGame G w.length).maxSafeRegion := by
  constructor
  · intro hw
    let S : Set (List.Vector α w.length) := { v | v.val ∈ G.maxSafeRegion }
    have hS : S ⊆ (lengthSliceGame G w.length).cpre₀ S := by
      intro v hv
      rw [SafetyGame.mem_cpre₀_iff]
      have hv' : v.val ∈ G.cpre₀ G.maxSafeRegion := by
        rw [G.cpre₀_maxSafeRegion]
        exact hv
      rw [G.mem_cpre₀_iff] at hv'
      refine ⟨(mem_lengthSliceArena_vertices G.arena w.length v).mpr hv'.1, hv'.2.1, ?_, ?_⟩
      · intro hv₀
        obtain ⟨u, hvu, huW⟩ := hv'.2.2.1 hv₀
        have hedge : G.arena.edge v.val u := mem_relImage_singleton.mp hvu
        have hul : u.length = w.length := (hlen hedge).symm.trans v.2
        exact ⟨⟨u, hul⟩, mem_relImage_singleton.mpr hedge, huW⟩
      · intro hv₁ u hvu
        have hedge : (lengthSliceGame G w.length).arena.edge v u :=
          mem_relImage_singleton.mp hvu
        exact hv'.2.2.2 hv₁ (mem_relImage_singleton.mpr hedge)
    exact (lengthSliceGame G w.length).subset_maxSafeRegion hS hw
  · intro hw
    let W : Set (List α) :=
      { u | (⟨u, rfl⟩ : List.Vector α u.length) ∈ (lengthSliceGame G u.length).maxSafeRegion }
    have hW : W ⊆ G.cpre₀ W := by
      intro u hu
      rw [G.mem_cpre₀_iff]
      have hu' : (⟨u, rfl⟩ : List.Vector α u.length) ∈
          (lengthSliceGame G u.length).cpre₀ (lengthSliceGame G u.length).maxSafeRegion := by
        rw [SafetyGame.cpre₀_maxSafeRegion]
        exact hu
      have hu'' := (SafetyGame.mem_cpre₀_iff (G := lengthSliceGame G u.length)).mp hu'
      refine ⟨(mem_lengthSliceArena_vertices G.arena u.length ⟨u, rfl⟩).mp hu''.1, hu''.2.1, ?_, ?_⟩
      · intro hu₀
        obtain ⟨v, huv, hvW⟩ := hu''.2.2.1 hu₀
        have hedge : (lengthSliceGame G u.length).arena.edge ⟨u, rfl⟩ v :=
          mem_relImage_singleton.mp huv
        refine ⟨v.val, mem_relImage_singleton.mpr hedge, ?_⟩
        exact mem_lengthSlice_cast v.2.symm v.2 rfl hvW
      · intro hu₁ v huv
        have hedge : G.arena.edge u v := mem_relImage_singleton.mp huv
        have hlv : v.length = u.length := (hlen hedge).symm
        have hvW : (⟨v, hlv⟩ : List.Vector α u.length) ∈
            (lengthSliceGame G u.length).maxSafeRegion :=
          hu''.2.2.2 hu₁ (mem_relImage_singleton.mpr hedge)
        exact mem_lengthSlice_cast hlv.symm hlv rfl hvW
    exact G.subset_maxSafeRegion hW hw

end LengthSlice

/-! ### Regular Arenas and Regular Safety Games -/

section RegularSafetyGames

variable {α Q₀ Q₁ QE QI QB : Type*}

/-- A **regular arena** $\mathcal{A}_{\mathcal{R}} = (L(\mathcal{A}_{V_0}),
L(\mathcal{A}_{V_1}), R(\mathcal{T}_E))$ (`main.tex:761`), given by finite-state NFAs for
$V_0$ and $V_1$ and a finite-state length-preserving transducer for the edge relation $E$. -/
structure RegularArena (α Q₀ Q₁ QE : Type*) [Fintype Q₀] [Fintype Q₁] [Fintype QE] where
  /-- NFA recognizing Player 0's vertices $V_0 = L(\mathcal{A}_{V_0})$. -/
  nfaV₀ : NA.FinAcc Q₀ α
  /-- NFA recognizing Player 1's vertices $V_1 = L(\mathcal{A}_{V_1})$. -/
  nfaV₁ : NA.FinAcc Q₁ α
  /-- Length-preserving transducer recognizing the edge relation $E = R(\mathcal{T}_E)$. -/
  transEdge : LengthPreservingTransducer QE α
  /-- Disjointness of $V_0$ and $V_1$. -/
  disjoint : Disjoint (langSet (language nfaV₀)) (langSet (language nfaV₁))
  /-- All edges lie within $V = V_0 \uplus V_1$. -/
  edge_mem : ∀ ⦃u v⦄, transEdge.rel u v →
    u ∈ langSet (language nfaV₀) ∪ langSet (language nfaV₁) ∧
    v ∈ langSet (language nfaV₀) ∪ langSet (language nfaV₁)

namespace RegularArena

/-- The underlying `Arena (List α)` of a regular arena. -/
def toArena [Fintype Q₀] [Fintype Q₁] [Fintype QE]
    (A : RegularArena α Q₀ Q₁ QE) : Arena (List α) where
  V₀ := langSet (language A.nfaV₀)
  V₁ := langSet (language A.nfaV₁)
  disjoint := A.disjoint
  edge := A.transEdge.rel
  edge_mem := A.edge_mem

/-- Player 0 vertices of `A.toArena`. -/
@[simp]
theorem toArena_V₀ [Fintype Q₀] [Fintype Q₁] [Fintype QE]
    (A : RegularArena α Q₀ Q₁ QE) : A.toArena.V₀ = langSet (language A.nfaV₀) := by
  rfl

/-- Player 1 vertices of `A.toArena`. -/
@[simp]
theorem toArena_V₁ [Fintype Q₀] [Fintype Q₁] [Fintype QE]
    (A : RegularArena α Q₀ Q₁ QE) : A.toArena.V₁ = langSet (language A.nfaV₁) := by
  rfl

/-- Edge relation of `A.toArena`. -/
@[simp]
theorem toArena_edge [Fintype Q₀] [Fintype Q₁] [Fintype QE]
    (A : RegularArena α Q₀ Q₁ QE) : A.toArena.edge = A.transEdge.rel := by
  rfl

/-- Every edge of a regular arena preserves word length. -/
theorem edge_length_eq [Fintype Q₀] [Fintype Q₁] [Fintype QE]
    (A : RegularArena α Q₀ Q₁ QE) {u v : List α} (h : A.toArena.edge u v) :
    u.length = v.length :=
  A.transEdge.rel_length_eq h

/-- The vertex set $V = V_0 \cup V_1$ of a regular arena is a regular language. -/
theorem isRegular_vertices [Fintype Q₀] [Fintype Q₁] [Fintype QE]
    (A : RegularArena α Q₀ Q₁ QE) :
    Language.IsRegular (setLang A.toArena.vertices) := by
  have h0 : Language.IsRegular (language A.nfaV₀) := isRegular_language_na A.nfaV₀
  have h1 : Language.IsRegular (language A.nfaV₁) := isRegular_language_na A.nfaV₁
  have heq : setLang A.toArena.vertices = language A.nfaV₀ + language A.nfaV₁ := by
    ext w
    rw [mem_setLang, Arena.mem_vertices]
    rfl
  rw [heq]
  exact Cslib.Language.IsRegular.add h0 h1

end RegularArena

/-- A **regular safety game** $\mathcal{G}_{\mathcal{R}} = (\mathcal{A}_{\mathcal{R}},
L(\mathcal{A}_I), L(\mathcal{A}_B))$ (`main.tex:762`), given by a regular arena together with
finite-state NFAs for the initial set $I$ and bad set $B$. -/
structure RegularSafetyGame (α Q₀ Q₁ QE QI QB : Type*)
    [Fintype Q₀] [Fintype Q₁] [Fintype QE] [Fintype QI] [Fintype QB] where
  /-- The underlying regular arena. -/
  arena : RegularArena α Q₀ Q₁ QE
  /-- NFA recognizing the initial vertices $I = L(\mathcal{A}_I)$. -/
  nfaInit : NA.FinAcc QI α
  /-- NFA recognizing the bad vertices $B = L(\mathcal{A}_B)$. -/
  nfaBad : NA.FinAcc QB α
  /-- Initial vertices lie inside the arena's vertex set. -/
  init_subset : langSet (language nfaInit) ⊆ arena.toArena.vertices
  /-- Bad vertices lie inside the arena's vertex set. -/
  bad_subset : langSet (language nfaBad) ⊆ arena.toArena.vertices

namespace RegularSafetyGame

variable [Fintype Q₀] [Fintype Q₁] [Fintype QE] [Fintype QI] [Fintype QB]

/-- The underlying `SafetyGame (List α)` of a regular safety game. -/
def toSafetyGame (G : RegularSafetyGame α Q₀ Q₁ QE QI QB) : SafetyGame (List α) where
  arena := G.arena.toArena
  init := langSet (language G.nfaInit)
  bad := langSet (language G.nfaBad)
  init_subset := G.init_subset
  bad_subset := G.bad_subset

/-- Underlying arena of `G.toSafetyGame`. -/
@[simp]
theorem toSafetyGame_arena (G : RegularSafetyGame α Q₀ Q₁ QE QI QB) :
    G.toSafetyGame.arena = G.arena.toArena := by
  rfl

/-- Initial vertices of `G.toSafetyGame`. -/
@[simp]
theorem toSafetyGame_init (G : RegularSafetyGame α Q₀ Q₁ QE QI QB) :
    G.toSafetyGame.init = langSet (language G.nfaInit) := by
  rfl

/-- Bad vertices of `G.toSafetyGame`. -/
@[simp]
theorem toSafetyGame_bad (G : RegularSafetyGame α Q₀ Q₁ QE QI QB) :
    G.toSafetyGame.bad = langSet (language G.nfaBad) := by
  rfl

/-- The induced finite safety game on words of length $|w|$ with initial set $I_w = \{w\}$
and bad set $B_w = \{w' \in L(\mathcal{A}_B) : |w'| = |w|\}$ (`main.tex:895-897`), for a vertex
$w \in V$. -/
def inducedFiniteGame (G : RegularSafetyGame α Q₀ Q₁ QE QI QB) {w : List α}
    (hw : w ∈ G.toSafetyGame.arena.vertices) : SafetyGame (List.Vector α w.length) where
  arena := lengthSliceArena G.toSafetyGame.arena w.length
  init := {⟨w, rfl⟩}
  bad := { v | v.val ∈ G.toSafetyGame.bad }
  init_subset :=
    Set.singleton_subset_iff.mpr ((mem_lengthSliceArena_vertices _ _ ⟨w, rfl⟩).mpr hw)
  bad_subset := fun v hv ↦
    (mem_lengthSliceArena_vertices _ _ v).mpr (G.bad_subset hv)

/-- **Membership query characterization via induced finite safety game** (`main.tex:895-897`):
For any vertex $w \in V$, $w$ lies in the maximal safe region $W^*$ iff the induced finite
safety game with $I_w = \{w\}$ and $B_w = \{w' \in L(\mathcal{A}_B) : |w'| = |w|\}$ admits a
winning set. -/
theorem mem_maxSafeRegion_iff_inducedFiniteGame (G : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {w : List α} (hw : w ∈ G.toSafetyGame.arena.vertices) :
    w ∈ G.toSafetyGame.maxSafeRegion ↔ ∃ W, (G.inducedFiniteGame hw).IsWinningSet W := by
  have hslice := mem_maxSafeRegion_iff_lengthSlice G.toSafetyGame
    (fun _ _ h ↦ G.arena.edge_length_eq h) w
  rw [hslice]
  have heq : (G.inducedFiniteGame hw).maxSafeRegion =
      (lengthSliceGame G.toSafetyGame w.length).maxSafeRegion :=
    SafetyGame.maxSafeRegion_eq_of_arena_bad_eq rfl rfl
  rw [(G.inducedFiniteGame hw).exists_isWinningSet_iff, heq]
  exact Set.singleton_subset_iff.symm

/-- **Decidability of membership queries** (`main.tex:900-901`):
For a regular safety game over a finite alphabet $\Sigma$ with decidable NFA/transducer
predicates, membership in the maximal safe region `G.toSafetyGame.maxSafeRegion` is decidable
via finite attractor iteration on the length-$|w|$ slice. -/
@[instance_reducible]
def decidableMemMaxSafeRegion [Fintype α] [DecidableEq α]
    (G : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    [DecidablePred (· ∈ G.arena.nfaV₀.start)] [DecidablePred (· ∈ G.arena.nfaV₀.accept)]
    [∀ q a, DecidablePred (G.arena.nfaV₀.Tr q a)]
    [DecidablePred (· ∈ G.arena.nfaV₁.start)] [DecidablePred (· ∈ G.arena.nfaV₁.accept)]
    [∀ q a, DecidablePred (G.arena.nfaV₁.Tr q a)]
    [DecidablePred (· ∈ G.arena.transEdge.start)] [DecidablePred (· ∈ G.arena.transEdge.accept)]
    [∀ q p, DecidablePred (G.arena.transEdge.Tr q p)]
    [DecidablePred (· ∈ G.nfaBad.start)] [DecidablePred (· ∈ G.nfaBad.accept)]
    [∀ q a, DecidablePred (G.nfaBad.Tr q a)] :
    DecidablePred (· ∈ G.toSafetyGame.maxSafeRegion) := fun w ↦
  let hlen : ∀ ⦃u v⦄, G.toSafetyGame.arena.edge u v → u.length = v.length :=
    fun _ _ h ↦ G.arena.edge_length_eq h
  let Gw := lengthSliceGame G.toSafetyGame w.length
  let dV₀ : DecidablePred (· ∈ Gw.arena.V₀) :=
    fun v ↦ decidableMemLanguageNA G.arena.nfaV₀ v.val
  let dV₁ : DecidablePred (· ∈ Gw.arena.V₁) :=
    fun v ↦ decidableMemLanguageNA G.arena.nfaV₁ v.val
  let dBad : DecidablePred (· ∈ Gw.bad) :=
    fun v ↦ decidableMemLanguageNA G.nfaBad v.val
  let dEdge : DecidableRel Gw.arena.edge :=
    fun u v ↦ G.arena.transEdge.decidableRel u.val v.val
  let dSafe : DecidablePred (· ∈ Gw.maxSafeRegion) :=
    @SafetyGame.decidableMemMaxSafeRegion _ _ _ Gw dV₀ dV₁ dBad dEdge
  @decidable_of_iff _ _ (mem_maxSafeRegion_iff_lengthSlice G.toSafetyGame hlen w).symm
    (dSafe ⟨w, rfl⟩)

/-! ### Regularity of Equivalence-Check Violation Languages (`main.tex:967-993`) -/

/-- The initial-condition violation language $L(\mathcal{A}_I) \setminus L$ is regular whenever
$L$ is regular. -/
theorem isRegular_init_sdiff (G : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {L : Language α} (hL : Language.IsRegular L) :
    Language.IsRegular (setLang (G.toSafetyGame.init \ langSet L)) := by
  have hI : Language.IsRegular (language G.nfaInit) := isRegular_language_na G.nfaInit
  have heq : setLang (G.toSafetyGame.init \ langSet L) = language G.nfaInit ⊓ Lᶜ := rfl
  rw [heq]
  exact Cslib.Language.IsRegular.inf hI (Cslib.Language.IsRegular.compl hL)

/-- The bad-condition violation language $L \cap L(\mathcal{A}_B)$ is regular whenever $L$ is
regular. -/
theorem isRegular_inter_bad (G : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {L : Language α} (hL : Language.IsRegular L) :
    Language.IsRegular (setLang (langSet L ∩ G.toSafetyGame.bad)) := by
  have hB : Language.IsRegular (language G.nfaBad) := isRegular_language_na G.nfaBad
  have heq : setLang (langSet L ∩ G.toSafetyGame.bad) = L ⊓ language G.nfaBad := rfl
  rw [heq]
  exact Cslib.Language.IsRegular.inf hL hB

/-- The existential-closedness violation language
$\{v \in V_0 \cap L \mid E(\{v\}) \cap L = \emptyset\}$ is regular whenever $L$ is regular. -/
theorem isRegular_existentialViolation (G : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {L : Language α} (hL : Language.IsRegular L) :
    Language.IsRegular
      (setLang { v : List α | v ∈ G.toSafetyGame.arena.V₀ ∩ langSet L ∧
        relImage G.toSafetyGame.arena.edge {v} ∩ langSet L = ∅ }) := by
  have heq :
      setLang { v : List α | v ∈ G.toSafetyGame.arena.V₀ ∩ langSet L ∧
          relImage G.toSafetyGame.arena.edge {v} ∩ langSet L = ∅ } =
      (language G.arena.nfaV₀ ⊓ L) ⊓
        (setLang (relPreimage G.toSafetyGame.arena.edge (langSet L)))ᶜ := by
    ext v
    change (v ∈ G.toSafetyGame.arena.V₀ ∩ langSet L ∧
      relImage G.toSafetyGame.arena.edge {v} ∩ langSet L = ∅) ↔
      (v ∈ G.toSafetyGame.arena.V₀ ∩ langSet L ∧
        v ∉ relPreimage G.toSafetyGame.arena.edge (langSet L))
    rw [← Set.not_nonempty_iff_eq_empty, ← mem_relPreimage_iff_inter_nonempty]
  rw [heq]
  have hV₀ : Language.IsRegular (language G.arena.nfaV₀) := isRegular_language_na G.arena.nfaV₀
  have hpre : Language.IsRegular
      (setLang (relPreimage G.toSafetyGame.arena.edge (langSet L))) :=
    G.arena.transEdge.isRegular_relPreimage hL
  exact Cslib.Language.IsRegular.inf (Cslib.Language.IsRegular.inf hV₀ hL)
    (Cslib.Language.IsRegular.compl hpre)

/-- The universal-closedness violation language
$\{v \in V_1 \cap L \mid E(\{v\}) \not\subseteq L\}$ is regular whenever $L$ is regular. -/
theorem isRegular_universalViolation (G : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {L : Language α} (hL : Language.IsRegular L) :
    Language.IsRegular
      (setLang { v : List α | v ∈ G.toSafetyGame.arena.V₁ ∩ langSet L ∧
        ¬ relImage G.toSafetyGame.arena.edge {v} ⊆ langSet L }) := by
  have heq :
      setLang { v : List α | v ∈ G.toSafetyGame.arena.V₁ ∩ langSet L ∧
          ¬ relImage G.toSafetyGame.arena.edge {v} ⊆ langSet L } =
      (language G.arena.nfaV₁ ⊓ L) ⊓
        setLang (relPreimage G.toSafetyGame.arena.edge (langSet Lᶜ)) := by
    ext v
    change (v ∈ G.toSafetyGame.arena.V₁ ∩ langSet L ∧
      ¬ relImage G.toSafetyGame.arena.edge {v} ⊆ langSet L) ↔
      (v ∈ G.toSafetyGame.arena.V₁ ∩ langSet L ∧
        v ∈ relPreimage G.toSafetyGame.arena.edge (langSet L)ᶜ)
    rw [relImage_singleton_subset_iff_not_mem_relPreimage_compl, not_not]
  rw [heq]
  have hV₁ : Language.IsRegular (language G.arena.nfaV₁) := isRegular_language_na G.arena.nfaV₁
  have hpre : Language.IsRegular
      (setLang (relPreimage G.toSafetyGame.arena.edge (langSet Lᶜ))) :=
    G.arena.transEdge.isRegular_relPreimage (Cslib.Language.IsRegular.compl hL)
  exact Cslib.Language.IsRegular.inf (Cslib.Language.IsRegular.inf hV₁ hL) hpre

/-- The domain violation language $L \setminus V$ is regular whenever $L$ is regular. -/
theorem isRegular_sdiff_vertices (G : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {L : Language α} (hL : Language.IsRegular L) :
    Language.IsRegular (setLang (langSet L \ G.toSafetyGame.arena.vertices)) := by
  have heq : setLang (langSet L \ G.toSafetyGame.arena.vertices) =
      L ⊓ (setLang G.toSafetyGame.arena.vertices)ᶜ := rfl
  rw [heq]
  exact Cslib.Language.IsRegular.inf hL
    (Cslib.Language.IsRegular.compl G.arena.isRegular_vertices)

end RegularSafetyGame

end RegularSafetyGames

end Papers.arxiv_2009_13459
