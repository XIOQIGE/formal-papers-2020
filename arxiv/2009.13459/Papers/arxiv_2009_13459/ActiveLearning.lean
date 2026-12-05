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
public import Cslib.Computability.Languages.MyhillNerode
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2009_13459.RegularGames

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Order.SymmDiff
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Active Automata Learning (Rivest–Schapire $L^*$) and Query Complexity

This module formalizes Section 4 ("An active automata learning algorithm", Figure 4,
observation tables, Rivest–Schapire binary search over counterexamples, and Proposition 1,
`\label{thm:lstar}`, `main.tex:807-869`) of Oliver Markgraf, Chih-Duo Hong, Anthony W. Lin,
Muhammad Najib, and Daniel Neider, *Parameterized Synthesis with Safety Properties*
(`arXiv:2009.13459`), built directly on `Cslib.Computability.Languages.MyhillNerode` and
`Cslib.Computability.Automata.DA.Basic`.

All results — including Rivest and Schapire's (1993) query complexity bound (Proposition 1) —
are proved unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2009_13459.GenerousTeacher`, `Papers.arxiv_2009_13459.ExactTeacher`:
  active-learning teachers supporting membership and equivalence queries (both exact teachers
  and strict-but-generous teachers that may accept valid non-maximal hypotheses early).
- `Papers.arxiv_2009_13459.ObsTable`, `Papers.arxiv_2009_13459.rowEquiv`,
  `Papers.arxiv_2009_13459.ObsTable.Valid`, `Papers.arxiv_2009_13459.ObsTable.IsClosed`,
  `Papers.arxiv_2009_13459.ObsTable.hypothesisDFA`:
  observation tables $(X, Y)$, row equivalence $\sim_Y$, consistency, closedness, and the
  induced hypothesis DFA $\mathcal{A}_H$ (`main.tex:841-855`).
- `Papers.arxiv_2009_13459.binarySearch`, `Papers.arxiv_2009_13459.lstar`:
  Rivest–Schapire binary search over counterexamples and the full $L^*$ learning algorithm with
  explicit equivalence-query and membership-query counters (`main.tex:857-864`).

## Main results

- `Papers.arxiv_2009_13459.lstar_generous_spec`:
  termination, teacher acceptance, and exact query bounds ($\le n$ equivalence queries and
  $\le n(n + n|\Sigma|) + n \log_2 m$ membership queries) for any generous teacher.
- `Papers.arxiv_2009_13459.lstar_exact_spec`:
  **Proposition 1** (`\label{thm:lstar}`, `main.tex:865-869`, Rivest–Schapire 1993):
  for any exact teacher and regular language $R$, `lstar` learns the unique minimal DFA of $R$
  (`Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`) using at most $n$ equivalence queries and
  $n(n + n|\Sigma|) + n \log_2 m$ membership queries.
-/

public section

namespace Papers.arxiv_2009_13459

open Cslib Cslib.Automata Cslib.Automata.Acceptor

/-! ### Active-Learning Teachers (Figure 4, `main.tex:772-827`) -/

section Teachers

/-- A **strict-but-generous teacher** for a target language $R \subseteq \Sigma^*$ answers
membership queries $Mem(w)$ exactly for $R$, and answers equivalence queries $Eq(\mathcal{A}_H)$
with either `none` ("yes", accepting $\mathcal{A}_H$) or `some w` ("no", returning a
counterexample $w \in L(\mathcal{A}_H) \ominus R$), always accepting when $L(\mathcal{A}_H) = R$.
Every exact teacher is a generous teacher. -/
structure GenerousTeacher (α : Type) (R : Language α) where
  /-- Membership query oracle $Mem(w)$ deciding $w \in R$. -/
  mem : List α → Bool
  /-- `mem` agrees with membership in $R$. -/
  mem_spec : ∀ w, mem w = true ↔ w ∈ R
  /-- Equivalence query oracle $Eq(\mathcal{A}_H)$ returning `none` ("yes") or `some w`
  ("no", counterexample $w$). -/
  equiv : ∀ {Q : Type} [Fintype Q], DA.FinAcc Q α → Option (List α)
  /-- Every returned counterexample lies in the symmetric difference
  $L(\mathcal{A}_H) \ominus R$. -/
  equiv_some_mem_symmDiff :
    ∀ {Q : Type} [Fintype Q] (H : DA.FinAcc Q α) {w : List α},
      equiv H = some w → w ∈ symmDiff (langSet (language H)) (langSet R)
  /-- The teacher always accepts a hypothesis whose language equals $R$. -/
  equiv_none_of_language_eq :
    ∀ {Q : Type} [Fintype Q] (H : DA.FinAcc Q α),
      language H = R → equiv H = none

/-- An **exact teacher** for a target language $R \subseteq \Sigma^*$ (`main.tex:813-818`) is a
teacher that accepts a hypothesis DFA $\mathcal{A}_H$ if and only if $L(\mathcal{A}_H) = R$. -/
structure ExactTeacher (α : Type) (R : Language α) extends GenerousTeacher α R where
  /-- Accepting an equivalence query guarantees $L(\mathcal{A}_H) = R$. -/
  language_eq_of_equiv_none :
    ∀ {Q : Type} [Fintype Q] (H : DA.FinAcc Q α),
      equiv H = none → language H = R

end Teachers

/-! ### Binary Search over Counterexamples (`main.tex:861-863`) -/

section BinarySearch

/-- Binary search on a Boolean predicate `P` over `[lo, hi]`, returning `(i, q)` where `i` is
a transition index and `q` is the number of predicate evaluations performed. -/
def binarySearch (P : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  if _h : hi - lo ≤ 1 then
    (lo, 0)
  else
    let mid := (lo + hi) / 2
    if P mid != P lo then
      let res := binarySearch P lo mid
      (res.1, res.2 + 1)
    else
      let res := binarySearch P mid hi
      (res.1, res.2 + 1)
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- If `lo < hi` and `P lo ≠ P hi`, then `binarySearch P lo hi` finds an index `i` with
`lo ≤ i`, `i + 1 ≤ hi`, and `P i ≠ P (i + 1)`, using at most `Nat.clog 2 (hi - lo)` queries. -/
theorem binarySearch_spec (P : ℕ → Bool) (lo hi : ℕ) (hlt : lo < hi) (hne : P lo ≠ P hi) :
    let res := binarySearch P lo hi
    lo ≤ res.1 ∧ res.1 + 1 ≤ hi ∧ P res.1 ≠ P (res.1 + 1) ∧
      res.2 ≤ Nat.clog 2 (hi - lo) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    unfold binarySearch
    split_ifs with hle
    · refine ⟨le_rfl, by omega, ?_, Nat.zero_le _⟩
      have heq : lo + 1 = hi := by omega
      rwa [heq]
    · dsimp only
      split_ifs with hmid
      · have hne' : P lo ≠ P ((lo + hi) / 2) := by
          intro heq
          simp [heq] at hmid
        have hlt' : lo < (lo + hi) / 2 := by omega
        have hdl : (lo + hi) / 2 - lo < d := by omega
        have hrec := ih ((lo + hi) / 2 - lo) hdl lo ((lo + hi) / 2) hlt' hne' rfl
        refine ⟨hrec.1, by omega, hrec.2.2.1, ?_⟩
        have hd1 : 1 < d := by omega
        have hclog : Nat.clog 2 d = Nat.clog 2 ((d + 2 - 1) / 2) + 1 :=
          Nat.clog_of_one_lt (by omega) hd1
        have hsub : (lo + hi) / 2 - lo ≤ (d + 2 - 1) / 2 := by omega
        have hmono := Nat.clog_mono_right 2 hsub
        omega
      · have heq : P ((lo + hi) / 2) = P lo := by
          cases h1 : P ((lo + hi) / 2) <;> cases h2 : P lo <;> simp_all
        have hne' : P ((lo + hi) / 2) ≠ P hi := by rwa [heq]
        have hlt' : (lo + hi) / 2 < hi := by omega
        have hdr : hi - (lo + hi) / 2 < d := by omega
        have hrec := ih (hi - (lo + hi) / 2) hdr ((lo + hi) / 2) hi hlt' hne' rfl
        refine ⟨by omega, hrec.2.1, hrec.2.2.1, ?_⟩
        have hd1 : 1 < d := by omega
        have hclog : Nat.clog 2 d = Nat.clog 2 ((d + 2 - 1) / 2) + 1 :=
          Nat.clog_of_one_lt (by omega) hd1
        have hsub : hi - (lo + hi) / 2 ≤ (d + 2 - 1) / 2 := by omega
        have hmono := Nat.clog_mono_right 2 hsub
        omega

private theorem nat_clog_le_log_add_one (m : ℕ) :
    Nat.clog 2 m ≤ Nat.log 2 m + 1 := by
  rw [Nat.clog_le_iff_le_pow (by omega)]
  exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) m)

end BinarySearch

/-! ### Observation Tables and Hypothesis Automata (`main.tex:841-855`) -/

section ObservationTables

variable {α : Type}

/-- Row equivalence $x_1 \sim_Y x_2$ with respect to target language $R$ and column set $Y$:
$x_1 y \in R \leftrightarrow x_2 y \in R$ for all $y \in Y$ (`main.tex:844-846`). -/
def rowEquiv (R : Language α) (Y : List (List α)) (x₁ x₂ : List α) : Prop :=
  ∀ y ∈ Y, (x₁ ++ y ∈ R ↔ x₂ ++ y ∈ R)

/-- Characterization of `rowEquiv`. -/
theorem rowEquiv_iff {R : Language α} {Y : List (List α)} {x₁ x₂ : List α} :
    rowEquiv R Y x₁ x₂ ↔ ∀ y ∈ Y, (x₁ ++ y ∈ R ↔ x₂ ++ y ∈ R) :=
  Iff.rfl

/-- `rowEquiv` is reflexive. -/
theorem rowEquiv_refl (R : Language α) (Y : List (List α)) (x : List α) :
    rowEquiv R Y x x :=
  fun _ _ ↦ Iff.rfl

/-- `rowEquiv` is symmetric. -/
theorem rowEquiv_symm {R : Language α} {Y : List (List α)} {x₁ x₂ : List α}
    (h : rowEquiv R Y x₁ x₂) : rowEquiv R Y x₂ x₁ :=
  fun y hy ↦ (h y hy).symm

/-- `rowEquiv` is transitive. -/
theorem rowEquiv_trans {R : Language α} {Y : List (List α)} {x₁ x₂ x₃ : List α}
    (h₁ : rowEquiv R Y x₁ x₂) (h₂ : rowEquiv R Y x₂ x₃) : rowEquiv R Y x₁ x₃ :=
  fun y hy ↦ (h₁ y hy).trans (h₂ y hy)

/-- Nerode equivalence implies row equivalence for every suffix list $Y$. -/
theorem rowEquiv_of_nerode {R : Language α} {Y : List (List α)} {x₁ x₂ : List α}
    (h : R.NerodeCongruence.r x₁ x₂) : rowEquiv R Y x₁ x₂ :=
  fun y _ ↦ h y

/-- Monotonicity of `rowEquiv` under subset inclusion of column lists. -/
theorem rowEquiv_of_subset {R : Language α} {Y₁ Y₂ : List (List α)}
    (hsub : ∀ y ∈ Y₁, y ∈ Y₂) {x₁ x₂ : List α} (h : rowEquiv R Y₂ x₁ x₂) :
    rowEquiv R Y₁ x₁ x₂ :=
  fun y hy ↦ h y (hsub y hy)

/-- An observation table maintaining representative row prefixes $X \subseteq \Sigma^*$ and
distinguishing column suffixes $Y \subseteq \Sigma^*$ (`main.tex:841-843`). -/
@[ext]
structure ObsTable (α : Type*) where
  /-- Representative access strings indexing the rows of the table. -/
  X : List (List α)
  /-- Distinguishing suffixes indexing the columns of the table. -/
  Y : List (List α)

namespace ObsTable

/-- The initial observation table $X = \{\varepsilon\}$, $Y = \{\varepsilon\}$. -/
def init : ObsTable α where
  X := [[]]
  Y := [[]]

/-- The rows of `ObsTable.init` are `[[]]`. -/
@[simp]
theorem init_X : (ObsTable.init (α := α)).X = [[]] := by
  rfl

/-- The columns of `ObsTable.init` are `[[]]`. -/
@[simp]
theorem init_Y : (ObsTable.init (α := α)).Y = [[]] := by
  rfl

/-- Validity invariant of an observation table for target language $R$:
`X` starts with `[]`, `[] ∈ Y`, both lists are duplicate-free, and distinct rows in `X` are
pairwise distinguishable by `Y` (consistency, `main.tex:847`). -/
structure Valid (R : Language α) (T : ObsTable α) : Prop where
  /-- `X` is nonempty. -/
  X_nonempty : 0 < T.X.length
  /-- The first representative in `X` is the empty word `[]`. -/
  X_head_nil : T.X[0]'X_nonempty = []
  /-- The empty suffix `[]` belongs to `Y`. -/
  nil_mem_Y : [] ∈ T.Y
  /-- Row representatives in `X` are pairwise distinct. -/
  nodup_X : T.X.Nodup
  /-- Column suffixes in `Y` are pairwise distinct. -/
  nodup_Y : T.Y.Nodup
  /-- Consistency (`main.tex:847`): distinct rows in `X` are not `rowEquiv R T.Y`. -/
  consistent : T.X.Pairwise (fun x₁ x₂ ↦ ¬ rowEquiv R T.Y x₁ x₂)

/-- Closedness of an observation table (`main.tex:848`): for every $x \in X$ and $a \in \Sigma$,
there exists $x' \in X$ with $x a \sim_Y x'$. -/
def IsClosed (R : Language α) (T : ObsTable α) : Prop :=
  ∀ x ∈ T.X, ∀ a : α, ∃ x' ∈ T.X, rowEquiv R T.Y (x ++ [a]) x'

/-- Characterization of `ObsTable.IsClosed`. -/
theorem isClosed_iff {R : Language α} {T : ObsTable α} :
    T.IsClosed R ↔ ∀ x ∈ T.X, ∀ a : α, ∃ x' ∈ T.X, rowEquiv R T.Y (x ++ [a]) x' :=
  Iff.rfl

/-- The initial table `ObsTable.init` is valid for every language $R$. -/
theorem valid_init (R : Language α) : (ObsTable.init (α := α)).Valid R where
  X_nonempty := by simp [ObsTable.init]
  X_head_nil := rfl
  nil_mem_Y := by simp [ObsTable.init]
  nodup_X := by simp [ObsTable.init]
  nodup_Y := by simp [ObsTable.init]
  consistent := by simp [ObsTable.init]

/-- Distinct indices in a valid observation table have non-equivalent rows. -/
theorem Valid.not_rowEquiv_of_ne {R : Language α} {T : ObsTable α} (hv : T.Valid R)
    {i j : Fin T.X.length} (hne : i ≠ j) :
    ¬ rowEquiv R T.Y T.X[i.1] T.X[j.1] := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hv.consistent i.1 j.1 i.2 j.2 hlt
  · intro h
    exact List.pairwise_iff_getElem.mp hv.consistent j.1 i.1 j.2 i.2 hgt (rowEquiv_symm h)

/-- Distinct indices in a valid observation table lie in distinct Nerode equivalence classes. -/
theorem Valid.nerode_injective {R : Language α} {T : ObsTable α} (hv : T.Valid R) :
    Function.Injective (fun i : Fin T.X.length ↦ (⟦T.X[i.1]⟧ : R.NerodeQuotient)) := by
  intro i j hij
  by_contra hne
  have hr : R.NerodeCongruence.r T.X[i.1] T.X[j.1] := Quotient.exact hij
  exact hv.not_rowEquiv_of_ne hne (rowEquiv_of_nerode hr)

/-- By the Myhill–Nerode theorem, the number of rows `|X|` in any consistent table is bounded
by the number of Nerode equivalence classes of `R` (`main.tex:863`). -/
theorem Valid.length_X_le_nerode {R : Language α} {T : ObsTable α} (hv : T.Valid R)
    (hreg : Language.IsRegular R) :
    T.X.length ≤ Nat.card R.NerodeQuotient := by
  have : Finite R.NerodeQuotient := Language.IsRegular.iff_finite_nerodeQuotient.mp hreg
  have : Fintype R.NerodeQuotient := Fintype.ofFinite R.NerodeQuotient
  rw [Nat.card_eq_fintype_card, ← Fintype.card_fin T.X.length]
  exact Fintype.card_le_of_injective _ hv.nerode_injective

/-- Appending a new row distinguishable from all existing rows in `X` preserves validity. -/
theorem Valid.append_row {R : Language α} {T : ObsTable α} (hv : T.Valid R)
    {x : List α} (hdist : ∀ x' ∈ T.X, ¬ rowEquiv R T.Y x x') :
    (ObsTable.mk (T.X ++ [x]) T.Y).Valid R where
  X_nonempty := by
    simp only [List.length_append, List.length_singleton]
    omega
  X_head_nil := by
    rw [List.getElem_append_left hv.X_nonempty]
    exact hv.X_head_nil
  nil_mem_Y := hv.nil_mem_Y
  nodup_X := by
    rw [List.nodup_append]
    refine ⟨hv.nodup_X, List.nodup_singleton x, ?_⟩
    intro u hu v hv' heq
    rw [List.mem_singleton] at hv'
    subst hv'; subst heq
    exact hdist u hu (rowEquiv_refl R T.Y u)
  nodup_Y := hv.nodup_Y
  consistent := by
    rw [List.pairwise_append]
    refine ⟨hv.consistent, List.pairwise_singleton _ _, ?_⟩
    intro u hu v hv'
    rw [List.mem_singleton] at hv'
    subst hv'
    intro h
    exact hdist u hu (rowEquiv_symm h)

/-- Appending a fresh suffix column `d ∉ T.Y` preserves validity. -/
theorem Valid.append_col {R : Language α} {T : ObsTable α} (hv : T.Valid R)
    {d : List α} (hd : d ∉ T.Y) :
    (ObsTable.mk T.X (T.Y ++ [d])).Valid R where
  X_nonempty := hv.X_nonempty
  X_head_nil := hv.X_head_nil
  nil_mem_Y := List.mem_append_left [d] hv.nil_mem_Y
  nodup_X := hv.nodup_X
  nodup_Y := by
    rw [List.nodup_append]
    refine ⟨hv.nodup_Y, List.nodup_singleton d, ?_⟩
    intro u hu v hv' heq
    rw [List.mem_singleton] at hv'
    subst hv'; subst heq
    exact hd hu
  consistent := by
    refine hv.consistent.imp ?_
    intro x₁ x₂ hne h
    exact hne (rowEquiv_of_subset (fun y hy ↦ List.mem_append_left [d] hy) h)

/-- In a valid and closed observation table, every transition `(i, a)` has a unique matching row
index `j : Fin T.X.length` with `T.X[i] ++ [a] ~_Y T.X[j]`. -/
theorem existsUnique_tr_index {R : Language α} {T : ObsTable α}
    (hv : T.Valid R) (hc : T.IsClosed R) (i : Fin T.X.length) (a : α) :
    ∃! j : Fin T.X.length, rowEquiv R T.Y (T.X[i.1] ++ [a]) T.X[j.1] := by
  obtain ⟨x', hx'mem, hrow⟩ := hc T.X[i.1] (List.getElem_mem i.2) a
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'mem
  refine ⟨⟨j, hj⟩, hrow, ?_⟩
  intro k hk
  by_contra hne
  exact hv.not_rowEquiv_of_ne hne (rowEquiv_trans (rowEquiv_symm hk) hrow)

/-- The **hypothesis DFA** $\mathcal{A}_H$ determined by a valid and closed observation table
$(X, Y)$ (`main.tex:849-853`), constructed as a `Cslib.Automata.DA.FinAcc (Fin T.X.length) α`. -/
noncomputable def hypothesisDFA (R : Language α) (T : ObsTable α)
    (hv : T.Valid R) (hc : T.IsClosed R) : DA.FinAcc (Fin T.X.length) α where
  tr i a := (existsUnique_tr_index hv hc i a).choose
  start := ⟨0, hv.X_nonempty⟩
  accept := { i | T.X[i.1] ∈ R }

/-- The start state of `hypothesisDFA` has index `0`. -/
theorem hypothesisDFA_start_val {R : Language α} {T : ObsTable α}
    (hv : T.Valid R) (hc : T.IsClosed R) :
    (T.hypothesisDFA R hv hc).start.1 = 0 := by
  rfl

/-- The start state of `hypothesisDFA` corresponds to the empty word `[]`. -/
theorem hypothesisDFA_start_word {R : Language α} {T : ObsTable α}
    (hv : T.Valid R) (hc : T.IsClosed R) :
    T.X[(T.hypothesisDFA R hv hc).start.1] = [] :=
  hv.X_head_nil

/-- Every transition of `hypothesisDFA` preserves row equivalence modulo `Y`. -/
theorem hypothesisDFA_tr_rowEquiv {R : Language α} {T : ObsTable α}
    (hv : T.Valid R) (hc : T.IsClosed R) (i : Fin T.X.length) (a : α) :
    rowEquiv R T.Y (T.X[i.1] ++ [a]) T.X[((T.hypothesisDFA R hv hc).tr i a).1] :=
  (existsUnique_tr_index hv hc i a).choose_spec.1

/-- Accepting states of `hypothesisDFA` are those whose representative word lies in `R`. -/
theorem hypothesisDFA_mem_accept {R : Language α} {T : ObsTable α}
    (hv : T.Valid R) (hc : T.IsClosed R) (i : Fin T.X.length) :
    i ∈ (T.hypothesisDFA R hv hc).accept ↔ T.X[i.1] ∈ R :=
  Iff.rfl

/-- The hypothesis DFA always agrees with the target language `R` on the empty word `[]`. -/
theorem hypothesisDFA_nil_mem_iff {R : Language α} {T : ObsTable α}
    (hv : T.Valid R) (hc : T.IsClosed R) :
    [] ∈ language (T.hypothesisDFA R hv hc) ↔ [] ∈ R := by
  change (T.hypothesisDFA R hv hc).mtr (T.hypothesisDFA R hv hc).start [] ∈
    (T.hypothesisDFA R hv hc).accept ↔ [] ∈ R
  rw [FLTS.mtr_nil_eq, hypothesisDFA_mem_accept, hypothesisDFA_start_word]

/-- When `|X|` reaches the number of Nerode equivalence classes of `R`, the hypothesis DFA
recognizes `R` exactly. -/
theorem hypothesisDFA_language_eq_of_length_eq {R : Language α} {T : ObsTable α}
    (hreg : Language.IsRegular R) (hv : T.Valid R) (hc : T.IsClosed R)
    (hcard : T.X.length = Nat.card R.NerodeQuotient) :
    language (T.hypothesisDFA R hv hc) = R := by
  have : Finite R.NerodeQuotient := Language.IsRegular.iff_finite_nerodeQuotient.mp hreg
  have : Fintype R.NerodeQuotient := Fintype.ofFinite R.NerodeQuotient
  let φ : Fin T.X.length → R.NerodeQuotient := fun i ↦ ⟦T.X[i.1]⟧
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hv.nerode_injective, ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  let H := T.hypothesisDFA R hv hc
  have hmtr : ∀ w : List α, (⟦T.X[(H.mtr H.start w).1]⟧ : R.NerodeQuotient) = ⟦w⟧ := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      simp only [FLTS.mtr_nil_eq]
      exact congrArg (Quotient.mk R.NerodeCongruence.eq) (hypothesisDFA_start_word hv hc)
    | append_singleton w a ih =>
      simp only [FLTS.mtr_concat_eq]
      have hner : R.NerodeCongruence.r T.X[(H.mtr H.start w).1] w := Quotient.exact ih
      have hner_ext : R.NerodeCongruence.r (T.X[(H.mtr H.start w).1] ++ [a]) (w ++ [a]) :=
        R.NerodeCongruence.right_cov.elim [a] hner
      obtain ⟨k, hk⟩ := hbij.2 ⟦T.X[(H.mtr H.start w).1] ++ [a]⟧
      have hk_ner : R.NerodeCongruence.r T.X[k.1] (T.X[(H.mtr H.start w).1] ++ [a]) :=
        Quotient.exact hk
      have hk_row : rowEquiv R T.Y (T.X[(H.mtr H.start w).1] ++ [a]) T.X[k.1] :=
        rowEquiv_symm (rowEquiv_of_nerode hk_ner)
      have htr_row : rowEquiv R T.Y (T.X[(H.mtr H.start w).1] ++ [a])
          T.X[(H.tr (H.mtr H.start w) a).1] :=
        hypothesisDFA_tr_rowEquiv hv hc (H.mtr H.start w) a
      have hkeq : H.tr (H.mtr H.start w) a = k := by
        by_contra hne
        exact hv.not_rowEquiv_of_ne hne (rowEquiv_trans (rowEquiv_symm htr_row) hk_row)
      simp only [hkeq]
      exact hk.trans (Quotient.sound hner_ext)
  ext w
  change H.mtr H.start w ∈ H.accept ↔ w ∈ R
  rw [hypothesisDFA_mem_accept]
  have hrel : R.NerodeCongruence.r T.X[(H.mtr H.start w).1] w := Quotient.exact (hmtr w)
  have h0 := hrel []
  simpa only [List.append_nil] using h0

end ObsTable

end ObservationTables

/-! ### Closing Loop, Counterexample Refinement, and Rivest–Schapire $L^*$ -/

section LStarAlgorithm

variable {α : Type}

/-- Bundled result of closing a valid observation table `(X, Y)`. -/
structure ClosedTable (R : Language α) (T : ObsTable α) where
  /-- The resulting closed observation table. -/
  table : ObsTable α
  /-- The closed table remains valid. -/
  valid : table.Valid R
  /-- The closed table is closed. -/
  closed : table.IsClosed R
  /-- Closing never modifies the suffix list `Y`. -/
  Y_eq : table.Y = T.Y
  /-- Closing never shrinks `X`. -/
  length_X_ge : T.X.length ≤ table.X.length
  /-- If `T` was not already closed, closing strictly increases `|X|`. -/
  length_X_gt_of_not_closed : ¬ T.IsClosed R → T.X.length < table.X.length

/-- Repeatedly extend `X` with unclosed transitions `x ++ [a]` until the table is closed. -/
noncomputable def closeTable (R : Language α) (hreg : Language.IsRegular R)
    (T : ObsTable α) (hv : T.Valid R) : ClosedTable R T := by
  classical
  by_cases hc : T.IsClosed R
  · exact ⟨T, hv, hc, rfl, le_rfl, fun h ↦ absurd hc h⟩
  · have hex : ∃ p : List α × α, p.1 ∈ T.X ∧ ∀ x' ∈ T.X, ¬ rowEquiv R T.Y (p.1 ++ [p.2]) x' := by
      unfold ObsTable.IsClosed at hc
      push Not at hc
      obtain ⟨x, hx, a, hdist⟩ := hc
      exact ⟨(x, a), hx, hdist⟩
    let p := hex.choose
    have hp_dist : ∀ x' ∈ T.X, ¬ rowEquiv R T.Y (p.1 ++ [p.2]) x' := hex.choose_spec.2
    let T₁ : ObsTable α := ⟨T.X ++ [p.1 ++ [p.2]], T.Y⟩
    have hv₁ : T₁.Valid R := hv.append_row hp_dist
    have hlen₁ : T₁.X.length = T.X.length + 1 := by
      simp [T₁]
    have hle_n : T₁.X.length ≤ Nat.card R.NerodeQuotient := hv₁.length_X_le_nerode hreg
    have _hdec : Nat.card R.NerodeQuotient - T₁.X.length <
        Nat.card R.NerodeQuotient - T.X.length := by
      omega
    let res := closeTable R hreg T₁ hv₁
    exact
      { table := res.table
        valid := res.valid
        closed := res.closed
        Y_eq := res.Y_eq
        length_X_ge := Nat.le_trans (by omega) res.length_X_ge
        length_X_gt_of_not_closed := fun _ ↦ lt_of_lt_of_le (by omega) res.length_X_ge }
termination_by Nat.card R.NerodeQuotient - T.X.length

/-- When `T` is already closed, `closeTable` returns `T` unchanged. -/
theorem closeTable_of_isClosed {R : Language α} (hreg : Language.IsRegular R)
    {T : ObsTable α} (hv : T.Valid R) (hc : T.IsClosed R) :
    (closeTable R hreg T hv).table = T := by
  unfold closeTable
  simp [hc]

/-- When `T` is not closed, every unclosed transition `x ++ [a]` equals a unique word `u`, and
appending `u` yields a closed table `⟨T.X ++ [u], T.Y⟩`, `closeTable` returns `⟨T.X ++ [u], T.Y⟩`
in a single closing step. -/
theorem closeTable_one_step_eq {R : Language α} (hreg : Language.IsRegular R)
    {T : ObsTable α} (hv : T.Valid R) (hnc : ¬ T.IsClosed R) {u : List α}
    (huniq : ∀ x ∈ T.X, ∀ a : α, (∀ x' ∈ T.X, ¬ rowEquiv R T.Y (x ++ [a]) x') → x ++ [a] = u)
    (hcl₁ : (ObsTable.mk (T.X ++ [u]) T.Y).IsClosed R) :
    (closeTable R hreg T hv).table = ObsTable.mk (T.X ++ [u]) T.Y := by
  unfold closeTable
  simp only [hnc, ↓reduceDIte]
  have hspec :=
    (show ∃ p : List α × α, p.1 ∈ T.X ∧ ∀ x' ∈ T.X, ¬ rowEquiv R T.Y (p.1 ++ [p.2]) x' by
      unfold ObsTable.IsClosed at hnc
      push Not at hnc
      obtain ⟨x, hx, a, hdist⟩ := hnc
      exact ⟨(x, a), hx, hdist⟩).choose_spec
  have heq : ObsTable.mk (T.X ++
      [(show ∃ p : List α × α, p.1 ∈ T.X ∧ ∀ x' ∈ T.X, ¬ rowEquiv R T.Y (p.1 ++ [p.2]) x' by
          unfold ObsTable.IsClosed at hnc
          push Not at hnc
          obtain ⟨x, hx, a, hdist⟩ := hnc
          exact ⟨(x, a), hx, hdist⟩).choose.1 ++
       [(show ∃ p : List α × α, p.1 ∈ T.X ∧ ∀ x' ∈ T.X, ¬ rowEquiv R T.Y (p.1 ++ [p.2]) x' by
          unfold ObsTable.IsClosed at hnc
          push Not at hnc
          obtain ⟨x, hx, a, hdist⟩ := hnc
          exact ⟨(x, a), hx, hdist⟩).choose.2]]) T.Y =
      ObsTable.mk (T.X ++ [u]) T.Y := by
    rw [huniq _ hspec.1 _ hspec.2]
  have hrec : ∀ (T' : ObsTable α) (hv' : T'.Valid R),
      T' = ObsTable.mk (T.X ++ [u]) T.Y →
      (closeTable R hreg T' hv').table = ObsTable.mk (T.X ++ [u]) T.Y := by
    intro T' hv' hT'
    subst hT'
    exact closeTable_of_isClosed hreg hv' hcl₁
  exact hrec _ _ heq

/-- Process a counterexample $w \in L(\mathcal{A}_H) \ominus R$ via Rivest–Schapire binary search,
returning the distinguishing suffix `d` and the number of binary-search membership queries `q`
(`main.tex:861-863`). -/
noncomputable def processCounterexample {R : Language α}
    (teacher : GenerousTeacher α R) (T : ObsTable α)
    (hv : T.Valid R) (hc : T.IsClosed R) (w : List α) : List α × ℕ :=
  let H := T.hypothesisDFA R hv hc
  let P : ℕ → Bool := fun k ↦ teacher.mem (T.X[(H.mtr H.start (w.take k)).1] ++ w.drop k)
  let res := binarySearch P 0 w.length
  (w.drop (res.1 + 1), res.2)

/-- Specification of `processCounterexample`: for any $w \in L(\mathcal{A}_H) \ominus R$,
binary search uses at most `Nat.clog 2 w.length` membership queries and finds a fresh suffix
`d ∉ T.Y` such that adding `d` to `T.Y` preserves validity and breaks closedness. -/
theorem processCounterexample_spec {R : Language α}
    (teacher : GenerousTeacher α R) {T : ObsTable α}
    (hv : T.Valid R) (hc : T.IsClosed R) {w : List α}
    (hw : w ∈ symmDiff (langSet (language (T.hypothesisDFA R hv hc))) (langSet R)) :
    let res := processCounterexample teacher T hv hc w
    1 ≤ w.length ∧
    res.2 ≤ Nat.clog 2 w.length ∧
    res.1 ∉ T.Y ∧
    (ObsTable.mk T.X (T.Y ++ [res.1])).Valid R ∧
    ¬ (ObsTable.mk T.X (T.Y ++ [res.1])).IsClosed R := by
  let H := T.hypothesisDFA R hv hc
  let P : ℕ → Bool := fun k ↦ teacher.mem (T.X[(H.mtr H.start (w.take k)).1] ++ w.drop k)
  have hP0 : P 0 = true ↔ w ∈ R := by
    simp only [P, List.take_zero, FLTS.mtr_nil_eq, List.drop_zero]
    rw [ObsTable.hypothesisDFA_start_word hv hc, List.nil_append]
    exact teacher.mem_spec w
  have hPm : P w.length = true ↔ w ∈ language H := by
    simp only [P, List.take_length, List.drop_length, List.append_nil]
    rw [teacher.mem_spec]
    change T.X[(H.mtr H.start w).1] ∈ R ↔ H.mtr H.start w ∈ H.accept
    exact (ObsTable.hypothesisDFA_mem_accept hv hc _).symm
  have hne : P 0 ≠ P w.length := by
    intro heq
    have hiff : w ∈ R ↔ w ∈ language H := by
      rw [← hP0, heq, hPm]
    rcases hw with ⟨hH, hnotR⟩ | ⟨hR, hnotH⟩
    · exact hnotR (mem_langSet.mpr (hiff.mpr (mem_langSet.mp hH)))
    · exact hnotH (mem_langSet.mpr (hiff.mp (mem_langSet.mp hR)))
  have hwpos : 0 < w.length := by
    by_contra h0
    have hlen : w.length = 0 := by omega
    rw [hlen] at hne
    exact hne rfl
  have hbs := binarySearch_spec P 0 w.length hwpos hne
  set i := (binarySearch P 0 w.length).1
  set q := (binarySearch P 0 w.length).2
  have hi_lt : i < w.length := by omega
  have hne_i : P i ≠ P (i + 1) := hbs.2.2.1
  have hq_le : q ≤ Nat.clog 2 w.length := by simpa using hbs.2.2.2
  let a : α := w[i]'hi_lt
  let d : List α := w.drop (i + 1)
  let s_i : Fin T.X.length := H.mtr H.start (w.take i)
  let s_next : Fin T.X.length := H.mtr H.start (w.take (i + 1))
  have htake : w.take (i + 1) = w.take i ++ [a] := List.take_add_one.trans (by simp [a, hi_lt])
  have hdrop : w.drop i = a :: d := List.cons_getElem_drop_succ (h := hi_lt) |>.symm
  have hs_next : s_next = H.tr s_i a := by
    change H.mtr H.start (w.take (i + 1)) = H.tr (H.mtr H.start (w.take i)) a
    rw [htake, FLTS.mtr_concat_eq]
  have hrow_step : rowEquiv R T.Y (T.X[s_i.1] ++ [a]) T.X[s_next.1] := by
    have hword : T.X[s_next.1] = T.X[(H.tr s_i a).1] := by simp only [hs_next]
    rw [hword]
    exact ObsTable.hypothesisDFA_tr_rowEquiv hv hc s_i a
  have hdiff_d : ¬ ((T.X[s_i.1] ++ [a]) ++ d ∈ R ↔ T.X[s_next.1] ++ d ∈ R) := by
    intro hiff
    apply hne_i
    have hPi : P i = true ↔ (T.X[s_i.1] ++ [a]) ++ d ∈ R := by
      simp only [P, s_i, hdrop, List.append_assoc, List.singleton_append]
      exact teacher.mem_spec _
    have hPi1 : P (i + 1) = true ↔ T.X[s_next.1] ++ d ∈ R := by
      simp only [P, s_next, d]
      exact teacher.mem_spec _
    cases h1 : P i <;> cases h2 : P (i + 1)
    · rfl
    · exact absurd (hiff.mpr (hPi1.mp h2)) (by rw [← hPi, h1]; decide)
    · exact absurd (hiff.mp (hPi.mp h1)) (by rw [← hPi1, h2]; decide)
    · rfl
  have hd_not_mem : d ∉ T.Y := fun hdY ↦ hdiff_d (hrow_step d hdY)
  have hv' : (ObsTable.mk T.X (T.Y ++ [d])).Valid R := hv.append_col hd_not_mem
  have hnot_closed : ¬ (ObsTable.mk T.X (T.Y ++ [d])).IsClosed R := by
    intro hcl'
    obtain ⟨x', hx'mem, hrow'⟩ := hcl' T.X[s_i.1] (List.getElem_mem s_i.2) a
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx'mem
    have hrow_old : rowEquiv R T.Y (T.X[s_i.1] ++ [a]) T.X[k] :=
      rowEquiv_of_subset (fun y hy ↦ List.mem_append_left [d] hy) hrow'
    have hkeq : (⟨k, hk⟩ : Fin T.X.length) = s_next := by
      by_contra hne_k
      exact hv.not_rowEquiv_of_ne hne_k (rowEquiv_trans (rowEquiv_symm hrow_old) hrow_step)
    have hword : T.X[k]'hk = T.X[s_next.1] := by
      have hval : k = s_next.1 := congrArg Fin.val hkeq
      simp only [hval]
    have hrow_d := hrow' d (List.mem_append_right T.Y (List.mem_singleton_self d))
    rw [hword] at hrow_d
    exact hdiff_d hrow_d
  exact ⟨hwpos, hq_le, hd_not_mem, hv', hnot_closed⟩

/-- Output of the Rivest–Schapire $L^*$ active learning algorithm, recording the learned DFA
together with exact equivalence-query, membership-query, and counterexample-length statistics. -/
structure LStarResult (α : Type) where
  /-- Number of states of the learned hypothesis DFA. -/
  numStates : ℕ
  /-- The learned hypothesis DFA over `Fin numStates`. -/
  dfa : DA.FinAcc (Fin numStates) α
  /-- Total number of equivalence queries made to the teacher. -/
  eqQueries : ℕ
  /-- Total number of membership queries made (observation table + counterexample search). -/
  memQueries : ℕ
  /-- Length of the longest counterexample returned by the teacher (`0` if none). -/
  maxCexLen : ℕ

private theorem mem_query_bound_arith (n s x y k c m : ℕ)
    (hn : 1 ≤ n) (hx : x ≤ n) (hy : y = k + 1) (hyx : y ≤ x)
    (hc : c ≤ k * Nat.clog 2 m) (hm : 0 < k → 1 ≤ m) :
    (1 + x * s) * y + c ≤ n * (n + n * s) + n * Nat.log 2 m := by
  by_cases hk : k = 0
  · subst hk
    have hy1 : y = 1 := hy
    have hc0 : c = 0 := by simpa using hc
    rw [hy1, hc0]
    have h1 : 1 + x * s ≤ n + n * s := by
      have hxs : x * s ≤ n * s := Nat.mul_le_mul_right s hx
      omega
    have h2 : n + n * s ≤ n * (n + n * s) := Nat.le_mul_of_pos_left _ hn
    omega
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have _hm1 : 1 ≤ m := hm hkpos
    have hclog : Nat.clog 2 m ≤ Nat.log 2 m + 1 := nat_clog_le_log_add_one m
    have hkn : k + 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hyn : y ≤ n := by omega
    have htab : (1 + x * s) * y ≤ (1 + n * s) * n :=
      Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_right s hx) 1) hyn
    have hcs : c ≤ (n - 1) * (Nat.log 2 m + 1) := by
      calc c ≤ k * Nat.clog 2 m := hc
        _ ≤ (n - 1) * (Nat.log 2 m + 1) := Nat.mul_le_mul (by omega) hclog
    have hlog : (n - 1) * Nat.log 2 m ≤ n * Nat.log 2 m :=
      Nat.mul_le_mul_right _ (Nat.sub_le n 1)
    have hsq : n + (n - 1) ≤ n * n := by
      have : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn2
      omega
    have hexpand : (1 + n * s) * n + (n - 1) * (Nat.log 2 m + 1) =
        (n + (n - 1)) + n * (n * s) + (n - 1) * Nat.log 2 m := by
      ring
    have hrhs : n * (n + n * s) + n * Nat.log 2 m =
        n * n + n * (n * s) + n * Nat.log 2 m := by
      ring
    omega

/-- Internal bundled output of `lstarLoop` carrying all correctness and complexity invariants. -/
private structure LStarRun [Fintype α] (R : Language α) (teacher : GenerousTeacher α R) where
  res : LStarResult α
  accepted : teacher.equiv res.dfa = none
  numStates_le : res.numStates ≤ Nat.card R.NerodeQuotient
  eq_le : res.eqQueries ≤ Nat.card R.NerodeQuotient
  mem_le : res.memQueries ≤
    Nat.card R.NerodeQuotient *
      (Nat.card R.NerodeQuotient + Nat.card R.NerodeQuotient * Fintype.card α) +
    Nat.card R.NerodeQuotient * Nat.log 2 res.maxCexLen

/-- Main loop of Rivest–Schapire $L^*$, maintaining a closed valid observation table and exact
query counters. -/
private noncomputable def lstarLoop [Fintype α] (R : Language α) (hreg : Language.IsRegular R)
    (teacher : GenerousTeacher α R)
    (T : ObsTable α) (hv : T.Valid R) (hc : T.IsClosed R)
    (eqSoFar bsMemSoFar maxCexSoFar : ℕ)
    (hY : T.Y.length = eqSoFar + 1)
    (hYX : T.Y.length ≤ T.X.length)
    (hbs : bsMemSoFar ≤ eqSoFar * Nat.clog 2 maxCexSoFar)
    (hpos : 0 < eqSoFar → 1 ≤ maxCexSoFar) :
    LStarRun R teacher :=
  let H := T.hypothesisDFA R hv hc
  match heq : teacher.equiv H with
  | none =>
    let res : LStarResult α :=
      { numStates := T.X.length
        dfa := H
        eqQueries := eqSoFar + 1
        memQueries := (1 + T.X.length * Fintype.card α) * T.Y.length + bsMemSoFar
        maxCexLen := maxCexSoFar }
    have hxle : T.X.length ≤ Nat.card R.NerodeQuotient := hv.length_X_le_nerode hreg
    have hn1 : 1 ≤ Nat.card R.NerodeQuotient := le_trans hv.X_nonempty hxle
    { res := res
      accepted := heq
      numStates_le := hxle
      eq_le := by dsimp only [res]; omega
      mem_le := mem_query_bound_arith (Nat.card R.NerodeQuotient) (Fintype.card α)
        T.X.length T.Y.length eqSoFar bsMemSoFar maxCexSoFar hn1 hxle hY hYX hbs hpos }
  | some w =>
    have hw_symm : w ∈ symmDiff (langSet (language H)) (langSet R) :=
      teacher.equiv_some_mem_symmDiff H heq
    have hspec := processCounterexample_spec teacher hv hc hw_symm
    let p := processCounterexample teacher T hv hc w
    let T_ref : ObsTable α := ⟨T.X, T.Y ++ [p.1]⟩
    have hv_ref : T_ref.Valid R := hspec.2.2.2.1
    have hnc_ref : ¬ T_ref.IsClosed R := hspec.2.2.2.2
    let closed := closeTable R hreg T_ref hv_ref
    have hX_gt : T.X.length < closed.table.X.length := closed.length_X_gt_of_not_closed hnc_ref
    have hX_le : closed.table.X.length ≤ Nat.card R.NerodeQuotient :=
      closed.valid.length_X_le_nerode hreg
    have _hdec : Nat.card R.NerodeQuotient - closed.table.X.length <
        Nat.card R.NerodeQuotient - T.X.length := by
      omega
    have hY_next : closed.table.Y.length = (eqSoFar + 1) + 1 := by
      rw [closed.Y_eq]
      simp [T_ref, hY]
    have hYX_next : closed.table.Y.length ≤ closed.table.X.length := by
      rw [hY_next]
      omega
    have hbs_next : bsMemSoFar + p.2 ≤ (eqSoFar + 1) * Nat.clog 2 (max maxCexSoFar w.length) := by
      have h1 : bsMemSoFar ≤ eqSoFar * Nat.clog 2 (max maxCexSoFar w.length) :=
        le_trans hbs (Nat.mul_le_mul_left eqSoFar (Nat.clog_mono_right 2 (le_max_left _ _)))
      have h2 : p.2 ≤ Nat.clog 2 (max maxCexSoFar w.length) :=
        le_trans hspec.2.1 (Nat.clog_mono_right 2 (le_max_right _ _))
      calc bsMemSoFar + p.2
          ≤ eqSoFar * Nat.clog 2 (max maxCexSoFar w.length) +
              Nat.clog 2 (max maxCexSoFar w.length) := Nat.add_le_add h1 h2
        _ = (eqSoFar + 1) * Nat.clog 2 (max maxCexSoFar w.length) := by ring
    have hpos_next : 0 < eqSoFar + 1 → 1 ≤ max maxCexSoFar w.length := fun _ ↦
      le_trans hspec.1 (le_max_right _ _)
    lstarLoop R hreg teacher closed.table closed.valid closed.closed
      (eqSoFar + 1) (bsMemSoFar + p.2) (max maxCexSoFar w.length)
      hY_next hYX_next hbs_next hpos_next
termination_by Nat.card R.NerodeQuotient - T.X.length

private noncomputable def lstarRun [Fintype α] (R : Language α) (hreg : Language.IsRegular R)
    (teacher : GenerousTeacher α R) : LStarRun R teacher :=
  let initClosed := closeTable R hreg ObsTable.init (ObsTable.valid_init R)
  have hY0 : initClosed.table.Y.length = 0 + 1 := by
    rw [initClosed.Y_eq]
    rfl
  have hYX0 : initClosed.table.Y.length ≤ initClosed.table.X.length := by
    rw [hY0]
    exact initClosed.valid.X_nonempty
  lstarLoop R hreg teacher initClosed.table initClosed.valid initClosed.closed
    0 0 0 hY0 hYX0 (Nat.zero_le _) (fun h ↦ absurd h (Nat.lt_irrefl 0))

/-- The **Rivest–Schapire $L^*$ active automata learning algorithm** (`main.tex:841-869`).
Given a finite alphabet $\Sigma$, a regular target language $R$, and a teacher answering
membership and equivalence queries, `lstar` computes a hypothesis DFA accepted by the teacher
along with exact query counts. -/
noncomputable def lstar [Fintype α] (R : Language α) (hreg : Language.IsRegular R)
    (teacher : GenerousTeacher α R) : LStarResult α :=
  (lstarRun R hreg teacher).res

/-- **Soundness and query complexity of $L^*$ with a generous teacher** (`main.tex:927-939`):
For any regular target language $R$ with minimal DFA size $n = |\Sigma^* / {\equiv_R}|$ and
any strict-but-generous teacher, `lstar` terminates with a teacher-accepted hypothesis DFA
using at most $n$ equivalence queries and at most $n(n + n|\Sigma|) + n \log_2 m$ membership
queries (in both natural-number and real-valued forms). -/
theorem lstar_generous_spec [Fintype α] (R : Language α) (hreg : Language.IsRegular R)
    (teacher : GenerousTeacher α R) :
    let res := lstar R hreg teacher
    let n := Nat.card R.NerodeQuotient
    teacher.equiv res.dfa = none ∧
    res.numStates ≤ n ∧
    res.eqQueries ≤ n ∧
    res.memQueries ≤ n * (n + n * Fintype.card α) + n * Nat.log 2 res.maxCexLen ∧
    (res.memQueries : ℝ) ≤
      (n : ℝ) * ((n : ℝ) + (n : ℝ) * (Fintype.card α : ℝ)) +
      (n : ℝ) * Real.logb 2 (res.maxCexLen : ℝ) := by
  let run := lstarRun R hreg teacher
  have hmem_nat : run.res.memQueries ≤
      Nat.card R.NerodeQuotient *
        (Nat.card R.NerodeQuotient + Nat.card R.NerodeQuotient * Fintype.card α) +
      Nat.card R.NerodeQuotient * Nat.log 2 run.res.maxCexLen := run.mem_le
  have hmem_real : (run.res.memQueries : ℝ) ≤
      (Nat.card R.NerodeQuotient : ℝ) *
        ((Nat.card R.NerodeQuotient : ℝ) +
          (Nat.card R.NerodeQuotient : ℝ) * (Fintype.card α : ℝ)) +
      (Nat.card R.NerodeQuotient : ℝ) * Real.logb 2 (run.res.maxCexLen : ℝ) := by
    have hcast : (run.res.memQueries : ℝ) ≤
        ((Nat.card R.NerodeQuotient *
            (Nat.card R.NerodeQuotient + Nat.card R.NerodeQuotient * Fintype.card α) +
          Nat.card R.NerodeQuotient * Nat.log 2 run.res.maxCexLen : ℕ) : ℝ) :=
      Nat.cast_le.mpr hmem_nat
    have hlog : (Nat.log 2 run.res.maxCexLen : ℝ) ≤ Real.logb 2 (run.res.maxCexLen : ℝ) :=
      Real.natLog_le_logb run.res.maxCexLen 2
    have hmul : (Nat.card R.NerodeQuotient : ℝ) * (Nat.log 2 run.res.maxCexLen : ℝ) ≤
        (Nat.card R.NerodeQuotient : ℝ) * Real.logb 2 (run.res.maxCexLen : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    push_cast at hcast
    linarith
  exact ⟨run.accepted, run.numStates_le, run.eq_le, hmem_nat, hmem_real⟩

/-- **Proposition 1** (`\label{thm:lstar}`, `main.tex:865-869`, Rivest & Schapire 1993):
With an exact teacher for a regular language $R$, the $L^*$ learning algorithm finds the
minimal DFA $\mathcal{A}_H$ recognizing $R$ (`Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`)
using at most $n$ equivalence queries and $n(n + n|\Sigma|) + n \log_2 m$ membership queries,
where $n$ is the number of states of the minimal DFA and $m$ is the length of the longest
counterexample returned by the teacher. -/
theorem lstar_exact_spec [Fintype α] (R : Language α) (hreg : Language.IsRegular R)
    (teacher : ExactTeacher α R) :
    let res := lstar R hreg teacher.toGenerousTeacher
    let n := Nat.card R.NerodeQuotient
    DA.FinAcc.IsMinimalAutomaton res.dfa R ∧
    res.numStates = n ∧
    res.eqQueries ≤ n ∧
    res.memQueries ≤ n * (n + n * Fintype.card α) + n * Nat.log 2 res.maxCexLen ∧
    (res.memQueries : ℝ) ≤
      (n : ℝ) * ((n : ℝ) + (n : ℝ) * (Fintype.card α : ℝ)) +
      (n : ℝ) * Real.logb 2 (res.maxCexLen : ℝ) := by
  have hgen := lstar_generous_spec R hreg teacher.toGenerousTeacher
  let res := lstar R hreg teacher.toGenerousTeacher
  have hlang : language res.dfa = R := teacher.language_eq_of_equiv_none res.dfa hgen.1
  have hge : Nat.card R.NerodeQuotient ≤ Nat.card (Fin res.numStates) := by
    rw [← hlang]
    exact Language.dfa_num_state_min (M := res.dfa)
  have hcard_fin : Nat.card (Fin res.numStates) = res.numStates := by
    simp
  have hnum_eq : res.numStates = Nat.card R.NerodeQuotient :=
    le_antisymm hgen.2.1 (hcard_fin ▸ hge)
  have hmin : DA.FinAcc.IsMinimalAutomaton res.dfa R :=
    ⟨hlang, hcard_fin.trans hnum_eq⟩
  exact ⟨hmin, hnum_eq, hgen.2.2.1, hgen.2.2.2.1, hgen.2.2.2.2⟩

private theorem lstarLoop_res_of_equiv_none [Fintype α] (R : Language α)
    (hreg : Language.IsRegular R) (teacher : GenerousTeacher α R)
    (T : ObsTable α) (hv : T.Valid R) (hc : T.IsClosed R)
    (eqSoFar bsMemSoFar maxCexSoFar : ℕ)
    (hY : T.Y.length = eqSoFar + 1) (hYX : T.Y.length ≤ T.X.length)
    (hbs : bsMemSoFar ≤ eqSoFar * Nat.clog 2 maxCexSoFar)
    (hpos : 0 < eqSoFar → 1 ≤ maxCexSoFar)
    (hacc : teacher.equiv (T.hypothesisDFA R hv hc) = none) :
    (lstarLoop R hreg teacher T hv hc eqSoFar bsMemSoFar maxCexSoFar hY hYX hbs hpos).res =
      { numStates := T.X.length
        dfa := T.hypothesisDFA R hv hc
        eqQueries := eqSoFar + 1
        memQueries := (1 + T.X.length * Fintype.card α) * T.Y.length + bsMemSoFar
        maxCexLen := maxCexSoFar } := by
  unfold lstarLoop
  dsimp only
  split
  · rfl
  · next w heq =>
    exact absurd (heq.symm.trans hacc) (by simp)

/-- If the teacher already accepts the first hypothesis DFA constructed from the initial closed
table, then `lstar` terminates immediately on iteration 1 and outputs that exact DFA. -/
theorem lstar_first_iter_eq [Fintype α] (R : Language α) (hreg : Language.IsRegular R)
    (teacher : GenerousTeacher α R)
    (hacc :
      let initClosed := closeTable R hreg ObsTable.init (ObsTable.valid_init R)
      teacher.equiv (initClosed.table.hypothesisDFA R initClosed.valid initClosed.closed) = none) :
    let initClosed := closeTable R hreg ObsTable.init (ObsTable.valid_init R)
    language (lstar R hreg teacher).dfa =
      language (initClosed.table.hypothesisDFA R initClosed.valid initClosed.closed) ∧
    (lstar R hreg teacher).eqQueries = 1 := by
  let initClosed := closeTable R hreg ObsTable.init (ObsTable.valid_init R)
  have hY0 : initClosed.table.Y.length = 0 + 1 := by
    rw [initClosed.Y_eq]
    rfl
  have hYX0 : initClosed.table.Y.length ≤ initClosed.table.X.length := by
    rw [hY0]
    exact initClosed.valid.X_nonempty
  have hres := lstarLoop_res_of_equiv_none R hreg teacher initClosed.table
    initClosed.valid initClosed.closed 0 0 0 hY0 hYX0 (Nat.zero_le _)
    (fun h ↦ absurd h (Nat.lt_irrefl 0)) hacc
  exact ⟨by rw [lstar, lstarRun, hres], by rw [lstar, lstarRun, hres]⟩

end LStarAlgorithm

end Papers.arxiv_2009_13459
