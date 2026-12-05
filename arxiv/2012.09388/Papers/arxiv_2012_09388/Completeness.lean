module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization, licensed under Apache-2.0) from: Jiatu Li,
   "Formalization of PAL$\cdot$S5 in Proof Assistant", arXiv:2012.09388v1,
   https://arxiv.org/abs/2012.09388v1. Original paper copyright (c) 2020 Jiatu Li,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Logic.Encodable.Basic
public import Papers.arxiv_2012_09388.Dynamic
public import Papers.arxiv_2012_09388.ProofSystem
import Mathlib.Order.Zorn
import Mathlib.Tactic.Ext

/-!
# Lindenbaum Construction, Henkin Model, and the S5 Completeness Theorem

This module formalizes Section 5 of Jiatu Li,
*Formalization of PAL·S5 in Proof Assistant* (`arXiv:2012.09388v1`), proving the Completeness
Theorem (Theorem 2) for multi-agent S5 via maximal consistent sets and the
Henkin canonical model, together with the PAL completeness corollary obtained by combining
Theorem 1 (`reduction_dynamics`) and Theorem 2 (`completeness`).

In addition to formalizing the paper's explicit `[Encodable (Sentence α agent)]` Lindenbaum chain
construction (`dcomplete_extension_lindenbaum`, Section 5.2), we also prove the general
uncountable maximal-consistent-set extension (`dcomplete_extension`) via Zorn's lemma, allowing
`henkin_correctness` and `completeness` to hold without any encodability assumption on `α` or
`agent`.

## Main definitions

* `Papers.arxiv_2012_09388.Decider`, `Papers.arxiv_2012_09388.ConsistentSet`,
  `Papers.arxiv_2012_09388.ConsistentDecider`, `Papers.arxiv_2012_09388.DeciderWorld`,
  `Papers.arxiv_2012_09388.decides` — consistent and maximal consistent sets of sentences
  (Section 5.1).
* `Papers.arxiv_2012_09388.lindenbaumStep`, `Papers.arxiv_2012_09388.lindenbaumChain` — the
  enumerated Lindenbaum chain construction (Section 5.2).
* `Papers.arxiv_2012_09388.access`, `Papers.arxiv_2012_09388.henkinWorlds` — the canonical
  Henkin S5 model on maximal consistent sets (Section 5.3).

## Main results

* `Papers.arxiv_2012_09388.dcomplete_extension_lindenbaum` — Lindenbaum extension of any
  consistent set for encodable languages (Section 5.2).
* `Papers.arxiv_2012_09388.dcomplete_extension` — general maximal consistent extension without
  encodability assumptions.
* `Papers.arxiv_2012_09388.neighborhood` — modal existence lemma for the Henkin accessibility
  relation (Section 5.4).
* `Papers.arxiv_2012_09388.henkin_correctness` — Truth Lemma for the Henkin model on all static
  sentences (Section 5.4).
* `Papers.arxiv_2012_09388.completeness` — **Theorem 2 (Completeness Theorem)**: every static
  S5 tautology is provable (Sections 1 and 5.5).
* `Papers.arxiv_2012_09388.tautology_iff_provable_reduce` — soundness and completeness for full
  PAL·S5 via Theorem 1 (`reduce`) and Theorem 2 (`completeness`).
-/

public section

namespace Papers.arxiv_2012_09388

universe u v w

variable {α : Type u} {agent : Type v}

section ConsistentSets

/-- A predicate over sentences representing a set of formulas (`arXiv:2012.09388`,
Section 5.1). -/
abbrev Decider (α : Type u) (agent : Type v) : Type (max u v) :=
  Sentence α agent → Prop

/-- A decider `d` is a *consistent set* if no finite subset of `d` implies contradiction `⊥`
(`arXiv:2012.09388`, Section 5.1). -/
def ConsistentSet (d : Decider α agent) : Prop :=
  ∀ l : List (Sentence α agent), (∀ φ ∈ l, d φ) → ¬ Provable (.imply (.bigAnd l) .perp)

/-- Characterization of `ConsistentSet`. -/
theorem consistentSet_iff (d : Decider α agent) :
    ConsistentSet d ↔
      ∀ l : List (Sentence α agent), (∀ φ ∈ l, d φ) → ¬ Provable (.imply (.bigAnd l) .perp) := by
  exact Iff.rfl

/-- A decider `d` is a *maximal consistent set* (`consistent_decider`) if it is consistent and
contains either `φ` or `¬φ` for every sentence `φ` (`arXiv:2012.09388`, Section 5.1). -/
def ConsistentDecider (d : Decider α agent) : Prop :=
  ConsistentSet d ∧ ∀ φ : Sentence α agent, d φ ∨ d φ.neg

/-- Characterization of `ConsistentDecider`. -/
theorem consistentDecider_iff (d : Decider α agent) :
    ConsistentDecider d ↔ ConsistentSet d ∧ ∀ φ : Sentence α agent, d φ ∨ d φ.neg := by
  exact Iff.rfl

/-- A world of the canonical Henkin model, pairing a decider with its maximal-consistency proof
(`arXiv:2012.09388`, Section 5.1, `decider_world`). -/
@[ext]
structure DeciderWorld (α : Type u) (agent : Type v) : Type (max u v) where
  /-- The underlying predicate of sentences belonging to this maximal consistent set. -/
  d : Decider α agent
  /-- Proof that `d` is maximally consistent. -/
  consistent : ConsistentDecider d

/-- Membership relation `decides w φ` asserting that sentence `φ` belongs to the maximal
consistent set `w` (`arXiv:2012.09388`, Section 5.1). -/
def decides (w : DeciderWorld α agent) (φ : Sentence α agent) : Prop :=
  w.d φ

/-- Unfolding `decides` on a constructed `DeciderWorld`. -/
@[simp]
theorem decides_mk (d : Decider α agent) (h : ConsistentDecider d) (φ : Sentence α agent) :
    decides ⟨d, h⟩ φ ↔ d φ := by
  exact Iff.rfl

/-- The empty decider is consistent (from soundness of the proof system). -/
theorem consistentSet_empty : ConsistentSet (fun _ : Sentence α agent ↦ False) := by
  rw [consistentSet_iff]
  intro l hl hprov
  cases l with
  | nil =>
    rw [Sentence.bigAnd_nil] at hprov
    exact not_provable_perp (Provable.mp hprov provable_verum)
  | cons φ _ =>
    exact hl φ List.mem_cons_self

/-- If `φ` is not provable, then the singleton set `{¬φ}` is consistent (`arXiv:2012.09388`,
Section 5.5). -/
theorem consistentSet_singleton_neg_of_not_provable {φ : Sentence α agent}
    (hnp : ¬ Provable φ) :
    ConsistentSet (fun ψ ↦ ψ = φ.neg) := by
  rw [consistentSet_iff]
  intro l hl hprov
  have hsub : ∀ x ∈ l, x ∈ [φ.neg] := fun x hx ↦ by
    rw [List.mem_singleton]
    exact hl x hx
  exact hnp (provable_of_bigAnd_singleton_neg_perp (Provable.conj hsub hprov))

/-- Extending any consistent set by either `φ` or `¬φ` preserves consistency. -/
theorem consistentSet_insert_or_neg {d : Decider α agent} (hd : ConsistentSet d)
    (φ : Sentence α agent) :
    ConsistentSet (fun ψ ↦ d ψ ∨ ψ = φ) ∨ ConsistentSet (fun ψ ↦ d ψ ∨ ψ = φ.neg) := by
  classical
  by_contra hboth
  have h1 : ¬ ConsistentSet (fun ψ ↦ d ψ ∨ ψ = φ) := fun h ↦ hboth (Or.inl h)
  have h2 : ¬ ConsistentSet (fun ψ ↦ d ψ ∨ ψ = φ.neg) := fun h ↦ hboth (Or.inr h)
  rw [consistentSet_iff] at h1 h2
  have hex1 : ∃ l₁ : List (Sentence α agent),
      (∀ ψ ∈ l₁, d ψ ∨ ψ = φ) ∧ Provable (.imply (.bigAnd l₁) .perp) := by
    apply Classical.byContradiction
    intro hne
    apply h1
    intro l₁ hl₁ hp₁
    exact hne ⟨l₁, hl₁, hp₁⟩
  have hex2 : ∃ l₂ : List (Sentence α agent),
      (∀ ψ ∈ l₂, d ψ ∨ ψ = φ.neg) ∧ Provable (.imply (.bigAnd l₂) .perp) := by
    apply Classical.byContradiction
    intro hne
    apply h2
    intro l₂ hl₂ hp₂
    exact hne ⟨l₂, hl₂, hp₂⟩
  rcases hex1 with ⟨l₁, hl₁, hp₁⟩
  rcases hex2 with ⟨l₂, hl₂, hp₂⟩
  let Δ₁ := l₁.filter (fun ψ ↦ decide (ψ ≠ φ))
  let Δ₂ := l₂.filter (fun ψ ↦ decide (ψ ≠ φ.neg))
  let Δ := Δ₁ ++ Δ₂
  have hΔ : ∀ ψ ∈ Δ, d ψ := by
    intro ψ hψ
    rcases List.mem_append.mp hψ with hψ₁ | hψ₂
    · have hf := List.mem_filter.mp hψ₁
      rcases hl₁ ψ hf.1 with hdψ | heq
      · exact hdψ
      · exact False.elim ((of_decide_eq_true hf.2) heq)
    · have hf := List.mem_filter.mp hψ₂
      rcases hl₂ ψ hf.1 with hdψ | heq
      · exact hdψ
      · exact False.elim ((of_decide_eq_true hf.2) heq)
  have hsub₁ : ∀ ψ ∈ l₁, ψ ∈ φ :: Δ := by
    intro ψ hψ
    by_cases hEq : ψ = φ
    · subst hEq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem φ
        (List.mem_append_left Δ₂ (List.mem_filter.mpr ⟨hψ, decide_eq_true hEq⟩))
  have hsub₂ : ∀ ψ ∈ l₂, ψ ∈ φ.neg :: Δ := by
    intro ψ hψ
    by_cases hEq : ψ = φ.neg
    · subst hEq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem φ.neg
        (List.mem_append_right Δ₁ (List.mem_filter.mpr ⟨hψ, decide_eq_true hEq⟩))
  have himp₁ : Provable (.imply φ (.imply (.bigAnd Δ) .perp)) :=
    Provable.curry (by simpa only [Sentence.bigAnd_cons] using Provable.conj hsub₁ hp₁)
  have himp₂ : Provable (.imply φ.neg (.imply (.bigAnd Δ) .perp)) :=
    Provable.curry (by simpa only [Sentence.bigAnd_cons] using Provable.conj hsub₂ hp₂)
  have hbot : Provable (.imply (.bigAnd Δ) .perp) :=
    Provable.mp (Provable.mp (provable_cases φ (.imply (.bigAnd Δ) .perp)) himp₁) himp₂
  exact (consistentSet_iff d).mp hd Δ hΔ hbot

namespace DeciderWorld

/-- Every `DeciderWorld` is consistent. -/
theorem isConsistent (s : DeciderWorld α agent) : ConsistentSet s.d :=
  (consistentDecider_iff s.d).mp s.consistent |>.1

/-- Every `DeciderWorld` contains either `φ` or `¬φ` for each sentence `φ`. -/
theorem total (s : DeciderWorld α agent) (φ : Sentence α agent) :
    decides s φ ∨ decides s φ.neg :=
  (consistentDecider_iff s.d).mp s.consistent |>.2 φ

/-- Closure of a maximal consistent set under provable implications from finite subsets. -/
theorem decides_of_provable_bigAnd_imply (s : DeciderWorld α agent)
    {l : List (Sentence α agent)} {ψ : Sentence α agent}
    (hl : ∀ φ ∈ l, decides s φ) (hprov : Provable (.imply (.bigAnd l) ψ)) :
    decides s ψ := by
  classical
  apply Classical.byContradiction
  intro hnψ
  have hneg : decides s ψ.neg := by
    rcases s.total ψ with hψ | hψneg
    · exact False.elim (hnψ hψ)
    · exact hψneg
  have hcontra : Provable (.imply ψ.neg (.imply (.bigAnd l) .perp)) := by
    have hc := Provable.mp (provable_contrapos (.bigAnd l) ψ) hprov
    rwa [Sentence.neg_eq (.bigAnd l)] at hc
  have hbot : Provable (.imply (.bigAnd (ψ.neg :: l)) .perp) := by
    rw [Sentence.bigAnd_cons]
    exact Provable.uncurry hcontra
  have hmem : ∀ φ ∈ ψ.neg :: l, s.d φ := by
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact hneg
    · exact hl φ hφ'
  exact (consistentSet_iff s.d).mp s.isConsistent (ψ.neg :: l) hmem hbot

/-- Every provable sentence belongs to every maximal consistent set. -/
theorem decides_of_provable (s : DeciderWorld α agent) {ψ : Sentence α agent}
    (h : Provable ψ) : decides s ψ := by
  apply s.decides_of_provable_bigAnd_imply (l := [])
  · intro _ hmem
    cases hmem
  · rw [Sentence.bigAnd_nil]
    exact Provable.mp (provable_ax1 ψ .verum) h

/-- Contradiction `⊥` never belongs to a maximal consistent set. -/
theorem decides_perp_false (s : DeciderWorld α agent) : ¬ decides s .perp := by
  intro hbot
  have hmem : ∀ φ ∈ ([Sentence.perp] : List (Sentence α agent)), s.d φ := by
    intro φ hφ
    rw [List.mem_singleton.mp hφ]
    exact hbot
  exact (consistentSet_iff s.d).mp s.isConsistent [.perp] hmem
    (provable_bigAnd_singleton_elim .perp)

/-- Maximal consistent sets are closed under modus ponens. -/
theorem mp (s : DeciderWorld α agent) {φ ψ : Sentence α agent}
    (h₁ : decides s (.imply φ ψ)) (h₂ : decides s φ) : decides s ψ := by
  apply s.decides_of_provable_bigAnd_imply (l := [.imply φ ψ, φ])
  · intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · exact h₁
    · rw [List.mem_singleton.mp hχ']
      exact h₂
  · exact provable_bigAnd_pair_mp φ ψ

/-- A maximal consistent set cannot contain both `φ` and `¬φ`. -/
theorem not_and_neg (s : DeciderWorld α agent) (φ : Sentence α agent) :
    ¬ (decides s φ ∧ decides s φ.neg) := by
  rintro ⟨hφ, hneg⟩
  rw [Sentence.neg_eq] at hneg
  exact s.decides_perp_false (s.mp hneg hφ)

/-- Negation characterization in a maximal consistent set. -/
theorem decides_neg_iff (s : DeciderWorld α agent) (φ : Sentence α agent) :
    decides s φ.neg ↔ ¬ decides s φ := by
  constructor
  · intro hneg hφ
    exact s.not_and_neg φ ⟨hφ, hneg⟩
  · intro hnφ
    rcases s.total φ with hφ | hneg
    · exact False.elim (hnφ hφ)
    · exact hneg

/-- Implication characterization in a maximal consistent set. -/
theorem decides_imply_iff (s : DeciderWorld α agent) (φ ψ : Sentence α agent) :
    decides s (.imply φ ψ) ↔ (decides s φ → decides s ψ) := by
  constructor
  · intro himp hφ
    exact s.mp himp hφ
  · intro h
    classical
    by_cases hφ : decides s φ
    · have hψ : decides s ψ := h hφ
      exact s.mp (s.decides_of_provable (provable_ax1 ψ φ)) hψ
    · have hnφ : decides s φ.neg := (s.decides_neg_iff φ).mpr hφ
      have hefq : Provable (.imply φ.neg (.imply φ ψ)) := by
        have h1 : Provable (.imply (.imply φ .perp) (.imply φ ψ)) := by
          have h2 := provable_ax2 φ .perp ψ
          have h3 := Provable.mp (provable_ax1 (.imply .perp ψ) φ) (provable_efq ψ)
          exact Provable.mp h2 h3
        rwa [← Sentence.neg_eq] at h1
      exact s.mp (s.decides_of_provable hefq) hnφ

end DeciderWorld

end ConsistentSets

section Extension

/-- Encoding of `Sentence α agent` into `ℕ` when `α` and `agent` are encodable. -/
def encodeSentence [Encodable α] [Encodable agent] : Sentence α agent → ℕ
  | .atomProp p => Nat.pair 0 (Encodable.encode p)
  | .perp => Nat.pair 1 0
  | .imply φ ψ => Nat.pair 2 (Nat.pair (encodeSentence φ) (encodeSentence ψ))
  | .box i φ => Nat.pair 3 (Nat.pair (Encodable.encode i) (encodeSentence φ))
  | .announce φ ψ => Nat.pair 4 (Nat.pair (encodeSentence φ) (encodeSentence ψ))

private theorem body_lt_pair_of_two_le {tag body : ℕ} (htag : 2 ≤ tag) :
    body < Nat.pair tag body := by
  rw [Nat.pair]
  split_ifs with hlt
  · have hmul : body ≤ body * body := Nat.le_mul_self body
    omega
  · have hmul : tag ≤ tag * tag := Nat.le_mul_self tag
    omega

private theorem unpair_left_lt_pair_pos {tag body : ℕ} (htag : 2 ≤ tag) :
    (Nat.unpair body).1 < Nat.pair tag body :=
  Nat.lt_of_le_of_lt (Nat.unpair_left_le body) (body_lt_pair_of_two_le htag)

private theorem unpair_right_lt_pair_pos {tag body : ℕ} (htag : 2 ≤ tag) :
    (Nat.unpair body).2 < Nat.pair tag body :=
  Nat.lt_of_le_of_lt (Nat.unpair_right_le body) (body_lt_pair_of_two_le htag)

/-- Decoding of `ℕ` into `Option (Sentence α agent)` inverting `encodeSentence`. -/
def decodeSentence [Encodable α] [Encodable agent] (n : ℕ) : Option (Sentence α agent) :=
  let p := Nat.unpair n
  if _h0 : p.1 = 0 then
    (Encodable.decode (α := α) p.2).map Sentence.atomProp
  else if _h1 : p.1 = 1 then
    if p.2 = 0 then some .perp else none
  else if h2 : p.1 = 2 then
    let q := Nat.unpair p.2
    have hq1 : q.1 < n := by
      have hlt := unpair_left_lt_pair_pos (tag := 2) (body := p.2) (by omega)
      rwa [← h2, Nat.pair_unpair] at hlt
    have hq2 : q.2 < n := by
      have hlt := unpair_right_lt_pair_pos (tag := 2) (body := p.2) (by omega)
      rwa [← h2, Nat.pair_unpair] at hlt
    match decodeSentence q.1, decodeSentence q.2 with
    | some φ, some ψ => some (.imply φ ψ)
    | _, _ => none
  else if h3 : p.1 = 3 then
    let q := Nat.unpair p.2
    have hq2 : q.2 < n := by
      have hlt := unpair_right_lt_pair_pos (tag := 3) (body := p.2) (by omega)
      rwa [← h3, Nat.pair_unpair] at hlt
    match Encodable.decode (α := agent) q.1, decodeSentence q.2 with
    | some i, some φ => some (.box i φ)
    | _, _ => none
  else if h4 : p.1 = 4 then
    let q := Nat.unpair p.2
    have hq1 : q.1 < n := by
      have hlt := unpair_left_lt_pair_pos (tag := 4) (body := p.2) (by omega)
      rwa [← h4, Nat.pair_unpair] at hlt
    have hq2 : q.2 < n := by
      have hlt := unpair_right_lt_pair_pos (tag := 4) (body := p.2) (by omega)
      rwa [← h4, Nat.pair_unpair] at hlt
    match decodeSentence q.1, decodeSentence q.2 with
    | some φ, some ψ => some (.announce φ ψ)
    | _, _ => none
  else
    none
termination_by n

/-- `decodeSentence` is a left inverse to `encodeSentence`. -/
theorem decodeSentence_encodeSentence [Encodable α] [Encodable agent]
    (φ : Sentence α agent) : decodeSentence (encodeSentence φ) = some φ := by
  induction φ with
  | atomProp p =>
    rw [encodeSentence, decodeSentence]
    simp only [Nat.unpair_pair, ↓reduceDIte, Encodable.encodek, Option.map_some]
  | perp =>
    rw [encodeSentence, decodeSentence]
    simp only [Nat.unpair_pair, Nat.reduceEqDiff, ↓reduceDIte, ↓reduceIte]
  | imply φ ψ ihφ ihψ =>
    rw [encodeSentence, decodeSentence]
    simp only [Nat.unpair_pair, Nat.reduceEqDiff, ↓reduceDIte, ihφ, ihψ]
  | box i φ ih =>
    rw [encodeSentence, decodeSentence]
    simp only [Nat.unpair_pair, Nat.reduceEqDiff, ↓reduceDIte, Encodable.encodek, ih]
  | announce φ ψ ihφ ihψ =>
    rw [encodeSentence, decodeSentence]
    simp only [Nat.unpair_pair, Nat.reduceEqDiff, ↓reduceDIte, ihφ, ihψ]

/-- Canonical `Encodable` instance on `Sentence α agent` whenever `α` and `agent` are encodable,
ensuring `[Encodable (Sentence α agent)]` is automatically synthesized for countable languages
(`arXiv:2012.09388`, Section 5.2). -/
instance instEncodableSentence [Encodable α] [Encodable agent] :
    Encodable (Sentence α agent) where
  encode := encodeSentence
  decode := decodeSentence
  encodek := decodeSentence_encodeSentence

/-- One step of the Lindenbaum enumeration construction (`arXiv:2012.09388`, Section 5.2):
if `n` decodes to a sentence `φ`, add `φ` if consistent with `d`, otherwise add `¬φ`. -/
noncomputable def lindenbaumStep [Encodable (Sentence α agent)]
    (n : ℕ) (d : Decider α agent) : Decider α agent :=
  match Encodable.decode (α := Sentence α agent) n with
  | none => d
  | some φ =>
      have := Classical.propDecidable
      if ConsistentSet (fun ψ ↦ d ψ ∨ ψ = φ) then
        fun ψ ↦ d ψ ∨ ψ = φ
      else
        fun ψ ↦ d ψ ∨ ψ = φ.neg

/-- The increasing Lindenbaum chain `Γ_n` starting from `Γ_0 = d`
(`arXiv:2012.09388`, Section 5.2). -/
noncomputable def lindenbaumChain [Encodable (Sentence α agent)]
    (d : Decider α agent) : ℕ → Decider α agent
  | 0 => d
  | n + 1 => lindenbaumStep n (lindenbaumChain d n)

/-- Every stage `Γ_n` of the Lindenbaum chain is consistent (`arXiv:2012.09388`, Section 5.2). -/
theorem lindenbaumChain_consistent [Encodable (Sentence α agent)]
    {d : Decider α agent} (hd : ConsistentSet d) (n : ℕ) :
    ConsistentSet (lindenbaumChain d n) := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    change ConsistentSet (lindenbaumStep n (lindenbaumChain d n))
    rw [lindenbaumStep]
    cases hdec : Encodable.decode (α := Sentence α agent) n with
    | none => exact ih
    | some φ =>
      dsimp only
      split_ifs with hcons
      · exact hcons
      · rcases consistentSet_insert_or_neg ih φ with h1 | h2
        · exact False.elim (hcons h1)
        · exact h2

/-- One-step monotonicity of `lindenbaumStep`. -/
private theorem lindenbaumStep_mono [Encodable (Sentence α agent)]
    (n : ℕ) (d : Decider α agent) {φ : Sentence α agent} (h : d φ) :
    lindenbaumStep n d φ := by
  rw [lindenbaumStep]
  cases Encodable.decode (α := Sentence α agent) n with
  | none => exact h
  | some ψ =>
    dsimp only
    split_ifs
    · exact Or.inl h
    · exact Or.inl h

/-- Monotonicity of the Lindenbaum chain: `m ≤ n → Γ_m ⊆ Γ_n` (`arXiv:2012.09388`,
Section 5.2). -/
theorem lindenbaumChain_mono [Encodable (Sentence α agent)]
    (d : Decider α agent) {m n : ℕ} (hmn : m ≤ n) {φ : Sentence α agent}
    (h : lindenbaumChain d m φ) : lindenbaumChain d n φ := by
  induction hmn with
  | refl => exact h
  | @step k _ ih => exact lindenbaumStep_mono k (lindenbaumChain d k) ih

/-- **Lindenbaum Extension Theorem** (`arXiv:2012.09388`, Section 5.2, `dcomplete_extension`):
for an encodable sentence language, every consistent set can be extended to a maximal consistent
set via the explicit Lindenbaum chain `⋃_n Γ_n`. -/
theorem dcomplete_extension_lindenbaum [Encodable (Sentence α agent)]
    (d : Decider α agent) (hd : ConsistentSet d) :
    ∃ d' : DeciderWorld α agent, ∀ φ : Sentence α agent, d φ → decides d' φ := by
  let U : Decider α agent := fun φ ↦ ∃ n : ℕ, lindenbaumChain d n φ
  have hcons : ConsistentSet U := by
    rw [consistentSet_iff]
    intro l hl hprov
    have hbound : ∀ l' : List (Sentence α agent),
        (∀ φ ∈ l', U φ) → ∃ N : ℕ, ∀ φ ∈ l', lindenbaumChain d N φ := by
      intro l'
      induction l' with
      | nil =>
        intro _
        exact ⟨0, fun _ hmem ↦ by cases hmem⟩
      | cons φ l' ih =>
        intro hmem
        obtain ⟨n₁, hn₁⟩ := hmem φ List.mem_cons_self
        obtain ⟨n₂, hn₂⟩ := ih fun ψ hψ ↦ hmem ψ (List.mem_cons_of_mem φ hψ)
        refine ⟨max n₁ n₂, fun ψ hψ ↦ ?_⟩
        rcases List.mem_cons.mp hψ with rfl | hψ'
        · exact lindenbaumChain_mono d (Nat.le_max_left n₁ n₂) hn₁
        · exact lindenbaumChain_mono d (Nat.le_max_right n₁ n₂) (hn₂ ψ hψ')
    obtain ⟨N, hN⟩ := hbound l hl
    exact (consistentSet_iff _).mp (lindenbaumChain_consistent hd N) l hN hprov
  have htot : ∀ φ : Sentence α agent, U φ ∨ U φ.neg := by
    intro φ
    let n := Encodable.encode φ
    have hdec : Encodable.decode (α := Sentence α agent) n = some φ := Encodable.encodek φ
    have hstep : lindenbaumChain d (n + 1) φ ∨ lindenbaumChain d (n + 1) φ.neg := by
      change lindenbaumStep n (lindenbaumChain d n) φ ∨
        lindenbaumStep n (lindenbaumChain d n) φ.neg
      rw [lindenbaumStep, hdec]
      dsimp only
      split_ifs
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hstep with h1 | h2
    · exact Or.inl ⟨n + 1, h1⟩
    · exact Or.inr ⟨n + 1, h2⟩
  refine ⟨⟨U, (consistentDecider_iff U).mpr ⟨hcons, htot⟩⟩, fun φ hφ ↦ ?_⟩
  exact ⟨0, hφ⟩

/-- **General Maximal Consistent Extension Theorem** (generalizing `dcomplete_extension` of
`arXiv:2012.09388`, Section 5.2 to arbitrary, possibly uncountable atom and agent types via
Zorn's lemma): every consistent set extends to a `DeciderWorld`. -/
theorem dcomplete_extension (d : Decider α agent) (hd : ConsistentSet d) :
    ∃ d' : DeciderWorld α agent, ∀ φ : Sentence α agent, d φ → decides d' φ := by
  let S : Set (Set (Sentence α agent)) := { s | ConsistentSet (fun φ ↦ φ ∈ s) }
  have hs₀ : { φ : Sentence α agent | d φ } ∈ S := hd
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ z ∈ c, z ⊆ ub := by
    rintro c hcS hch ⟨y, hy⟩
    refine ⟨⋃₀ c, ?_, fun z hz ↦ Set.subset_sUnion_of_mem hz⟩
    rw [Set.mem_ofPred_eq, consistentSet_iff]
    intro l hl hprov
    have hbound : ∀ l' : List (Sentence α agent),
        (∀ φ ∈ l', φ ∈ ⋃₀ c) → ∃ s ∈ c, ∀ φ ∈ l', φ ∈ s := by
      intro l'
      induction l' with
      | nil =>
        intro _
        exact ⟨y, hy, fun _ hmem ↦ by cases hmem⟩
      | cons φ l' ih =>
        intro hmem
        obtain ⟨s₁, hs₁c, hφs₁⟩ := hmem φ List.mem_cons_self
        obtain ⟨s₂, hs₂c, hl's₂⟩ := ih fun ψ hψ ↦ hmem ψ (List.mem_cons_of_mem φ hψ)
        rcases hch.total hs₁c hs₂c with hsub | hsub
        · refine ⟨s₂, hs₂c, fun ψ hψ ↦ ?_⟩
          rcases List.mem_cons.mp hψ with rfl | hψ'
          · exact hsub hφs₁
          · exact hl's₂ ψ hψ'
        · refine ⟨s₁, hs₁c, fun ψ hψ ↦ ?_⟩
          rcases List.mem_cons.mp hψ with rfl | hψ'
          · exact hφs₁
          · exact hsub (hl's₂ ψ hψ')
    obtain ⟨s, hsc, hls⟩ := hbound l hl
    exact (consistentSet_iff _).mp (hcS hsc) l hls hprov
  obtain ⟨m, hsub, hm⟩ := zorn_subset_nonempty S hchain { φ | d φ } hs₀
  have hmCons : ConsistentSet (fun φ ↦ φ ∈ m) := hm.prop
  have hmTot : ∀ φ : Sentence α agent, φ ∈ m ∨ φ.neg ∈ m := by
    intro φ
    rcases consistentSet_insert_or_neg hmCons φ with h1 | h2
    · have hmemS : (m ∪ {φ}) ∈ S := by
        rw [Set.mem_ofPred_eq, consistentSet_iff]
        intro l hl
        exact (consistentSet_iff _).mp h1 l fun ψ hψ ↦ by
          simpa only [Set.mem_union, Set.mem_singleton_iff] using hl ψ hψ
      have hle : m ∪ {φ} ⊆ m := hm.le_of_ge hmemS Set.subset_union_left
      exact Or.inl (hle (Set.mem_union_right m (Set.mem_singleton φ)))
    · have hmemS : (m ∪ {φ.neg}) ∈ S := by
        rw [Set.mem_ofPred_eq, consistentSet_iff]
        intro l hl
        exact (consistentSet_iff _).mp h2 l fun ψ hψ ↦ by
          simpa only [Set.mem_union, Set.mem_singleton_iff] using hl ψ hψ
      have hle : m ∪ {φ.neg} ⊆ m := hm.le_of_ge hmemS Set.subset_union_left
      exact Or.inr (hle (Set.mem_union_right m (Set.mem_singleton φ.neg)))
  refine ⟨⟨fun φ ↦ φ ∈ m, (consistentDecider_iff _).mpr ⟨hmCons, hmTot⟩⟩, fun φ hφ ↦ ?_⟩
  exact hsub hφ

end Extension

section HenkinModel

/-- Epistemic accessibility relation `s ~_i t` on maximal consistent sets (`arXiv:2012.09388`,
Section 5.3, `access`): every sentence known by agent `i` at `s` holds at `t`. -/
def access (i : agent) (s t : DeciderWorld α agent) : Prop :=
  ∀ φ : Sentence α agent, decides s (.box i φ) → decides t φ

/-- Characterization of `access`. -/
theorem access_iff (i : agent) (s t : DeciderWorld α agent) :
    access i s t ↔ ∀ φ : Sentence α agent, decides s (.box i φ) → decides t φ := by
  exact Iff.rfl

/-- For every agent `i`, the Henkin accessibility relation `access i` is an equivalence relation
(`arXiv:2012.09388`, Section 5.3), using axioms `Ref`, `Sym`, and derivable `Ax4`. -/
theorem access_equivalence (i : agent) :
    Equivalence (access (α := α) (agent := agent) i) where
  refl s φ hbox :=
    s.mp (s.decides_of_provable (provable_ref i φ)) hbox
  symm {s t} hst φ hboxt := by
    have hboxs : decides s (.box i φ) := by
      classical
      apply Classical.byContradiction
      intro hnboxs
      have hneg : decides s (Sentence.box i φ).neg :=
        (s.decides_neg_iff (.box i φ)).mpr hnboxs
      have hsym : decides s (.box i (Sentence.box i φ).neg) :=
        s.mp (s.decides_of_provable (provable_sym i φ)) hneg
      have hnegt : decides t (Sentence.box i φ).neg := hst _ hsym
      exact t.not_and_neg (.box i φ) ⟨hboxt, hnegt⟩
    exact s.mp (s.decides_of_provable (provable_ref i φ)) hboxs
  trans {s t r} hst htr φ hboxs := by
    have hboxbox : decides s (.box i (.box i φ)) :=
      s.mp (s.decides_of_provable (provable_ax4 i φ)) hboxs
    exact htr φ (hst (.box i φ) hboxbox)

/-- The canonical Henkin S5 Kripke model (`arXiv:2012.09388`, Section 5.3, `henkin_worlds`). -/
def henkinWorlds (α : Type u) (agent : Type v) : Worlds α agent (DeciderWorld α agent) where
  f s p := decides s (.atomProp p)
  view := access
  equiv := access_equivalence

/-- Atomic valuation of `henkinWorlds`. -/
@[simp]
theorem henkinWorlds_f (s : DeciderWorld α agent) (p : α) :
    (henkinWorlds α agent).f s p ↔ decides s (.atomProp p) := by
  exact Iff.rfl

/-- Epistemic accessibility in `henkinWorlds`. -/
@[simp]
theorem henkinWorlds_view (i : agent) (s t : DeciderWorld α agent) :
    (henkinWorlds α agent).view i s t ↔ access i s t := by
  exact Iff.rfl

/-- **Neighborhood Lemma** (`arXiv:2012.09388`, Section 5.4, `neighborhood`): if `□_i ψ` is not
in the maximal consistent set `s`, then there exists an `i`-accessible maximal consistent set `t`
containing `¬ψ`. -/
theorem neighborhood (i : agent) (s : DeciderWorld α agent) (ψ : Sentence α agent)
    (h : ¬ decides s (.box i ψ)) :
    ∃ t : DeciderWorld α agent, access i s t ∧ decides t ψ.neg := by
  classical
  let seed : Decider α agent := fun χ ↦ χ = ψ.neg ∨ decides s (.box i χ)
  by_cases hcons : ConsistentSet seed
  · obtain ⟨t, ht⟩ := dcomplete_extension seed hcons
    refine ⟨t, ?_, ht ψ.neg (Or.inl rfl)⟩
    rw [access_iff]
    intro γ hγ
    exact ht γ (Or.inr hγ)
  · exfalso
    rw [consistentSet_iff] at hcons
    have hex : ∃ Γ : List (Sentence α agent),
        (∀ χ ∈ Γ, seed χ) ∧ Provable (.imply (.bigAnd Γ) .perp) := by
      apply Classical.byContradiction
      intro hne
      apply hcons
      intro Γ hΓ hp
      exact hne ⟨Γ, hΓ, hp⟩
    rcases hex with ⟨Γ, hΓ, hprov⟩
    let Δ := Γ.filter (fun χ ↦ decide (χ ≠ ψ.neg))
    have hΔ : ∀ γ ∈ Δ, decides s (.box i γ) := by
      intro γ hγ
      have hf := List.mem_filter.mp hγ
      rcases hΓ γ hf.1 with heq | hbox
      · exact False.elim ((of_decide_eq_true hf.2) heq)
      · exact hbox
    have hsub : ∀ χ ∈ Γ, χ ∈ ψ.neg :: Δ := by
      intro χ hχ
      by_cases heq : χ = ψ.neg
      · subst heq
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem ψ.neg (List.mem_filter.mpr ⟨hχ, decide_eq_true heq⟩)
    have hbot : Provable (.imply (.bigAnd (ψ.neg :: Δ)) .perp) := Provable.conj hsub hprov
    have himp : Provable (.imply (.bigAnd Δ) ψ) := provable_bigAnd_imp_of_cons_neg_perp hbot
    have hboxImp : Provable (.imply (.bigAnd (Δ.map (.box i))) (.box i ψ)) :=
      provable_bigAnd_box_imply i himp
    have hmap : ∀ χ ∈ Δ.map (.box i), decides s χ := by
      intro χ hχ
      obtain ⟨γ, hγΔ, rfl⟩ := List.mem_map.mp hχ
      exact hΔ γ hγΔ
    exact h (s.decides_of_provable_bigAnd_imply hmap hboxImp)

/-- **Correctness of Henkin Model (Truth Lemma)** (`arXiv:2012.09388`, Section 5.4,
`henkin_correctness`, generalized without `[Encodable]`): for every static sentence `φ` and
maximal consistent set `s`, `φ ∈ s` iff `(henkinWorlds α agent, s) ⊨ φ`. -/
theorem henkin_correctness (φ : Sentence α agent) (hStatic : Sentence.Static φ) :
    ∀ s : DeciderWorld α agent, decides s φ ↔ evaluate (henkinWorlds α agent) s φ := by
  induction hStatic with
  | atomProp p =>
    intro s
    rw [evaluate_atomProp, henkinWorlds_f]
  | perp =>
    intro s
    rw [evaluate_perp]
    exact ⟨fun h ↦ s.decides_perp_false h, False.elim⟩
  | imply _ _ ihφ ihψ =>
    intro s
    rw [evaluate_imply, s.decides_imply_iff, ihφ s, ihψ s]
  | box i _ ih =>
    intro s
    rw [evaluate_box]
    constructor
    · intro hbox t hview
      rw [henkinWorlds_view] at hview
      exact (ih t).mp (hview _ hbox)
    · intro h
      classical
      apply Classical.byContradiction
      intro hnbox
      obtain ⟨t, hst, hneg⟩ := neighborhood i s _ hnbox
      have hψ : evaluate (henkinWorlds α agent) t _ :=
        h t ((henkinWorlds_view i s t).mpr hst)
      exact t.not_and_neg _ ⟨(ih t).mpr hψ, hneg⟩

end HenkinModel

section CompletenessTheorem

/-- Model-existence theorem (Step 4 of Section 5, `arXiv:2012.09388`): every consistent set is
simultaneously satisfied (on all its static formulas) at some world of the Henkin model. -/
theorem satisfiable_of_consistentSet (d : Decider α agent) (hd : ConsistentSet d) :
    ∃ s : DeciderWorld α agent,
      ∀ φ : Sentence α agent, Sentence.Static φ → d φ → evaluate (henkinWorlds α agent) s φ := by
  obtain ⟨s, hs⟩ := dcomplete_extension d hd
  exact ⟨s, fun φ hStatic hφ ↦ (henkin_correctness φ hStatic s).mp (hs φ hφ)⟩

/-- **Theorem 2 (Completeness Theorem)** (`arXiv:2012.09388`, `thm:completeness`, Sections 1 and
5.5, `completeness`, generalized without `[Encodable]`): every static S5 tautology is provable in
the Hilbert-style S5 proof system. -/
theorem completeness (φ : Sentence α agent) (hStatic : Sentence.Static φ)
    (hTaut : Tautology φ) : Provable φ := by
  classical
  apply Classical.byContradiction
  intro hnp
  have hcons : ConsistentSet (fun ψ ↦ ψ = φ.neg) :=
    consistentSet_singleton_neg_of_not_provable hnp
  obtain ⟨s, hs⟩ := dcomplete_extension (fun ψ ↦ ψ = φ.neg) hcons
  have hevalNeg : evaluate (henkinWorlds α agent) s φ.neg :=
    (henkin_correctness φ.neg hStatic.neg s).mp (hs φ.neg rfl)
  rw [evaluate_neg] at hevalNeg
  exact hevalNeg ((tautology_iff φ).mp hTaut (DeciderWorld α agent) (henkinWorlds α agent) s)

/-- Completeness for validity over models in any universe `Type (max u v w)`. -/
theorem completeness_univ (φ : Sentence α agent) (hStatic : Sentence.Static φ)
    (hValid : ∀ (W : Type (max u v w)) (M : Worlds α agent W) (s : W), evaluate M s φ) :
    Provable φ := by
  apply completeness φ hStatic
  rw [tautology_iff]
  intro W M s
  have hup := hValid (ULift.{w} W) M.ulift (ULift.up s)
  exact (evaluate_ulift φ M s).mp hup

/-- Combined soundness and completeness for static multi-agent S5 formulas. -/
theorem tautology_iff_provable (φ : Sentence α agent) (hStatic : Sentence.Static φ) :
    Tautology φ ↔ Provable φ :=
  ⟨completeness φ hStatic, soundness⟩

/-- Soundness and completeness for the minimal 7-axiom, 2-rule necessary S5 proof system
(`arXiv:2012.09388`, Appendix A). -/
theorem tautology_iff_provableNecessary (φ : Sentence α agent) (hStatic : Sentence.Static φ) :
    Tautology φ ↔ ProvableNecessary φ :=
  (tautology_iff_provable φ hStatic).trans (provable_iff_necessary φ)

/-- Soundness and completeness for full PAL·S5 (combining Theorem 1 `reduction_dynamics` and
Theorem 2 `completeness`, `arXiv:2012.09388`, Section 3.3): a PAL sentence `φ` is a tautology
iff its static reduction `reduce φ` is provable in S5. -/
theorem tautology_iff_provable_reduce (φ : Sentence α agent) :
    Tautology φ ↔ Provable (reduce φ) :=
  (logEquiv_reduce φ).tautology_iff.trans (tautology_iff_provable (reduce φ) (static_reduce φ))

/-- Universe-independence of PAL·S5 validity: every tautology holds at every world of every S5
model in *any* universe `Type w`. -/
theorem valid_all_universes_of_tautology (φ : Sentence α agent) (hTaut : Tautology φ)
    (W : Type w) (M : Worlds α agent W) (s : W) : evaluate M s φ := by
  have hprov : Provable (reduce φ) := (tautology_iff_provable_reduce φ).mp hTaut
  exact (evaluate_reduce φ M s).mpr (soundness_model M s hprov)

end CompletenessTheorem

end Papers.arxiv_2012_09388

end
