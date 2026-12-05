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
public import Cslib.Computability.Languages.MyhillNerode
public import Papers.arxiv_2009_13459.ActiveLearning
public import Papers.arxiv_2009_13459.RegularGames
public import Papers.arxiv_2009_13459.SafetyGames

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Card
import Mathlib.Order.SymmDiff
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases

/-!
# Algorithm 1 (Equivalence Query Teacher), Theorem 2, Counterexample, and Non-Vacuity Witness

This module formalizes Section 4 ("A teacher for learning winning set", Algorithm 1
`\label{alg:equiv-check}`, and Theorem 2, `main.tex:873-994`) of Oliver Markgraf, Chih-Duo
Hong, Anthony W. Lin, Muhammad Najib, and Daniel Neider, *Parameterized Synthesis with Safety
Properties* (`arXiv:2009.13459`).

## Main definitions

- `Papers.arxiv_2009_13459.literalEquivCheck`:
  exact 4-branch equivalence-query teacher of Algorithm 1 (`\label{alg:equiv-check}`,
  `main.tex:967-993`).
- `Papers.arxiv_2009_13459.domainCheckedEquivCheck`:
  domain-checked refinement of Algorithm 1 adding the vertex-set inclusion check
  $L(\mathcal{A}_H) \subseteq V = L(\mathcal{A}_{V_0}) \cup L(\mathcal{A}_{V_1})$.
- `Papers.arxiv_2009_13459.literalTeacher`, `Papers.arxiv_2009_13459.domainCheckedTeacher`:
  strict-but-generous `GenerousTeacher` instances targeting the maximal winning set.

## Main results

- `Papers.arxiv_2009_13459.synthesis_sound_of_literalEquivCheck` and
  `Papers.arxiv_2009_13459.synthesis_literal_theorem`:
  **Theorem 2** (`main.tex:934-939`) for literal Algorithm 1 (computing a regular winning set
  $L(\mathcal{A}_H) \cap V$, and $L(\mathcal{A}_H)$ itself when $V_0 \cup V_1 = \Sigma^*$,
  terminating in at most $n$ iterations when the maximal winning set $W$ is regular).
- `Papers.arxiv_2009_13459.synthesis_domainChecked_theorem`:
  **Theorem 2 (sharp domain-checked repair)** computing a literal winning set $L(\mathcal{A}_H)
  \subseteq V$ for arbitrary regular safety games (even when $V \subsetneq \Sigma^*$),
  terminating in at most $n$ iterations when $W$ is regular.
- `Papers.arxiv_2009_13459.literal_equiv_counterexample_outside_vertices`:
  compiling counterexample showing that when $V_0 \cup V_1 \subsetneq \Sigma^*$, literal
  Algorithm 1 can accept a hypothesis $\mathcal{A}_H$ with $L(\mathcal{A}_H) \not\subseteq V$,
  while intersecting with $V$ or adding the domain check yields a genuine winning set.
- `Papers.arxiv_2009_13459.nonvacuity_parameterized_safety_game`:
  joint non-vacuity witness on a concrete infinite parameterized two-player regular safety game
  over `Bool` with nonempty infinite $V_0, V_1, I, B$ and minimal DFA size $4$.
-/

public section

namespace Papers.arxiv_2009_13459

open Cslib Cslib.Automata Cslib.Automata.Acceptor

/-! ### Algorithm 1: Equivalence Query Teacher (`\label{alg:equiv-check}`, `main.tex:967-993`) -/

section EquivalenceTeacher

variable {α : Type} {Q₀ Q₁ QE QI QB : Type*}
variable [Fintype Q₀] [Fintype Q₁] [Fintype QE] [Fintype QI] [Fintype QB]

/-- **Algorithm 1** (`\label{alg:equiv-check}`, `main.tex:967-993`):
Literal 4-branch equivalence query check for a regular safety game $\mathcal{G}_{\mathcal{R}}$
and hypothesis DFA $\mathcal{A}_H$, using membership in the maximal safe region $W^*$ as
$Mem(v)$ (`main.tex:890-901`). -/
noncomputable def literalEquivCheck (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {Q : Type} (H : DA.FinAcc Q α) : Option (List α) := by
  classical
  let G := regG.toSafetyGame
  let LH := langSet (language H)
  let Wstar := G.maxSafeRegion
  if h₁ : (G.init \ LH).Nonempty then
    exact some h₁.choose
  else if h₂ : (LH ∩ G.bad).Nonempty then
    exact some h₂.choose
  else if h₃ : ∃ v ∈ G.arena.V₀ ∩ LH, relImage G.arena.edge {v} ∩ LH = ∅ then
    let v := h₃.choose
    have hv : v ∈ G.arena.V₀ ∩ LH := h₃.choose_spec.1
    if hmem : v ∈ Wstar then
      have hex : (relImage G.arena.edge {v} ∩ Wstar).Nonempty :=
        G.maxSafeRegion_existential_closed hmem hv.1
      exact some hex.choose
    else
      exact some v
  else if h₄ : ∃ v ∈ G.arena.V₁ ∩ LH, ¬ relImage G.arena.edge {v} ⊆ LH then
    let v := h₄.choose
    if _hmem : v ∈ Wstar then
      have hne : (relImage G.arena.edge {v} \ LH).Nonempty :=
        Set.not_subset.mp h₄.choose_spec.2
      exact some hne.choose
    else
      exact some v
  else
    exact none

/-- Domain-checked refinement of Algorithm 1: performs the four checks of Algorithm 1
(`main.tex:971-989`) and additionally verifies the vertex-domain inclusion
$L(\mathcal{A}_H) \subseteq V = L(\mathcal{A}_{V_0}) \cup L(\mathcal{A}_{V_1})$ of
Definition 1 (`main.tex:745`). -/
noncomputable def domainCheckedEquivCheck (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {Q : Type} (H : DA.FinAcc Q α) : Option (List α) := by
  classical
  match literalEquivCheck regG H with
  | some w => exact some w
  | none =>
    let G := regG.toSafetyGame
    let LH := langSet (language H)
    if hdom : (LH \ G.arena.vertices).Nonempty then
      exact some hdom.choose
    else
      exact none

/-- Exact characterization of when literal Algorithm 1 returns `"yes"` (`none`). -/
theorem literalEquivCheck_eq_none_iff (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {Q : Type} (H : DA.FinAcc Q α) :
    literalEquivCheck regG H = none ↔
      regG.toSafetyGame.init ⊆ langSet (language H) ∧
      regG.toSafetyGame.bad ∩ langSet (language H) = ∅ ∧
      (∀ v ∈ langSet (language H) ∩ regG.toSafetyGame.arena.V₀,
        (relImage regG.toSafetyGame.arena.edge {v} ∩ langSet (language H)).Nonempty) ∧
      (∀ v ∈ langSet (language H) ∩ regG.toSafetyGame.arena.V₁,
        relImage regG.toSafetyGame.arena.edge {v} ⊆ langSet (language H)) := by
  classical
  unfold literalEquivCheck
  dsimp only
  split_ifs with h₁ h₂ h₃ hmem₃ h₄ hmem₄
  · simp only [false_iff, not_and]
    intro hsub _ _ _
    obtain ⟨v, hvI, hvH⟩ := h₁
    exact hvH (hsub hvI)
  · simp only [false_iff, not_and]
    intro _ hbad _ _
    obtain ⟨v, hvH, hvB⟩ := h₂
    have hmem : v ∈ regG.toSafetyGame.bad ∩ langSet (language H) := ⟨hvB, hvH⟩
    rw [hbad] at hmem
    exact hmem
  · simp only [false_iff, not_and]
    intro _ _ hex _
    obtain ⟨v, ⟨hv₀, hvH⟩, hemp⟩ := h₃
    have hne := hex v ⟨hvH, hv₀⟩
    rw [hemp] at hne
    exact Set.not_nonempty_empty hne
  · simp only [false_iff, not_and]
    intro _ _ hex _
    obtain ⟨v, ⟨hv₀, hvH⟩, hemp⟩ := h₃
    have hne := hex v ⟨hvH, hv₀⟩
    rw [hemp] at hne
    exact Set.not_nonempty_empty hne
  · simp only [false_iff, not_and]
    intro _ _ _ huniv
    obtain ⟨v, ⟨hv₁, hvH⟩, hns⟩ := h₄
    exact hns (huniv v ⟨hvH, hv₁⟩)
  · simp only [false_iff, not_and]
    intro _ _ _ huniv
    obtain ⟨v, ⟨hv₁, hvH⟩, hns⟩ := h₄
    exact hns (huniv v ⟨hvH, hv₁⟩)
  · simp only [true_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hvI
      by_contra hvH
      exact h₁ ⟨v, hvI, hvH⟩
    · ext v
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hvB hvH
      exact h₂ ⟨v, hvH, hvB⟩
    · rintro v ⟨hvH, hv₀⟩
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      exact h₃ ⟨v, ⟨hv₀, hvH⟩, hne⟩
    · rintro v ⟨hvH, hv₁⟩
      by_contra hns
      exact h₄ ⟨v, ⟨hv₁, hvH⟩, hns⟩

/-- Whenever literal Algorithm 1 returns `"yes"` (`none`), the restriction
$L(\mathcal{A}_H) \cap V$ is always a genuine winning set of $\mathcal{G}_{\mathcal{R}}$. -/
theorem isWinningSet_inter_vertices_of_literalEquivCheck_eq_none
    (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB) {Q : Type} (H : DA.FinAcc Q α)
    (hnone : literalEquivCheck regG H = none) :
    regG.toSafetyGame.IsWinningSet
      (langSet (language H) ∩ regG.toSafetyGame.arena.vertices) := by
  obtain ⟨hinit, hbad, hex, huniv⟩ := (literalEquivCheck_eq_none_iff regG H).mp hnone
  rw [SafetyGame.isWinningSet_iff]
  refine ⟨Set.inter_subset_right, Set.subset_inter hinit regG.toSafetyGame.init_subset, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hvB hvH _
    have hmem : v ∈ regG.toSafetyGame.bad ∩ langSet (language H) := ⟨hvB, hvH⟩
    rw [hbad] at hmem
    exact hmem
  · rintro v ⟨⟨hvH, _⟩, hv₀⟩
    obtain ⟨u, hvu, huH⟩ := hex v ⟨hvH, hv₀⟩
    have huV : u ∈ regG.toSafetyGame.arena.vertices :=
      regG.toSafetyGame.arena.relImage_subset_vertices {v} hvu
    exact ⟨u, hvu, huH, huV⟩
  · rintro v ⟨⟨hvH, _⟩, hv₁⟩ u hvu
    exact ⟨huniv v ⟨hvH, hv₁⟩ hvu, regG.toSafetyGame.arena.relImage_subset_vertices {v} hvu⟩

/-- When $V_0 \cup V_1 = \Sigma^*$, literal Algorithm 1 returning `"yes"` directly guarantees
that $L(\mathcal{A}_H)$ is a winning set. -/
theorem isWinningSet_of_literalEquivCheck_eq_none_of_vertices_univ
    (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    (hunivV : regG.toSafetyGame.arena.vertices = Set.univ)
    {Q : Type} (H : DA.FinAcc Q α) (hnone : literalEquivCheck regG H = none) :
    regG.toSafetyGame.IsWinningSet (langSet (language H)) := by
  have hW := isWinningSet_inter_vertices_of_literalEquivCheck_eq_none regG H hnone
  rwa [hunivV, Set.inter_univ] at hW

/-- Exact characterization of `domainCheckedEquivCheck`: it returns `"yes"` (`none`) if and
only if $L(\mathcal{A}_H)$ is a winning set of $\mathcal{G}_{\mathcal{R}}$ (Definition 1). -/
theorem domainCheckedEquivCheck_eq_none_iff
    (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB) {Q : Type} (H : DA.FinAcc Q α) :
    domainCheckedEquivCheck regG H = none ↔
      regG.toSafetyGame.IsWinningSet (langSet (language H)) := by
  classical
  unfold domainCheckedEquivCheck
  cases hlit : literalEquivCheck regG H with
  | some w =>
    simp only [reduceCtorEq, false_iff]
    intro hW
    have hnone : literalEquivCheck regG H = none :=
      (literalEquivCheck_eq_none_iff regG H).mpr
        ⟨hW.init_subset, hW.bad_inter_eq_empty, hW.existential_closed_set,
          hW.universal_closed_set⟩
    rw [hnone] at hlit
    cases hlit
  | none =>
    dsimp only
    split_ifs with hdom
    · simp only [false_iff]
      intro hW
      obtain ⟨v, hvH, hvV⟩ := hdom
      exact hvV (hW.subset_vertices hvH)
    · simp only [true_iff]
      have hsub : langSet (language H) ⊆ regG.toSafetyGame.arena.vertices := by
        intro v hvH
        by_contra hvV
        exact hdom ⟨v, hvH, hvV⟩
      obtain ⟨hinit, hbad, hex, huniv⟩ := (literalEquivCheck_eq_none_iff regG H).mp hlit
      exact (SafetyGame.isWinningSet_iff _ _).mpr ⟨hsub, hinit, hbad, hex, huniv⟩

/-- **Counterexample soundness of Algorithm 1** (`main.tex:927-928`):
Whenever the game admits a winning set, every counterexample $w$ returned by literal
Algorithm 1 lies in the symmetric difference $L(\mathcal{A}_H) \ominus W_{\max}$. -/
theorem literalEquivCheck_some_mem_symmDiff
    (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    (hwin : ∃ W, regG.toSafetyGame.IsWinningSet W)
    {Q : Type} (H : DA.FinAcc Q α) {w : List α}
    (hsome : literalEquivCheck regG H = some w) :
    w ∈ symmDiff (langSet (language H)) regG.toSafetyGame.maxSafeRegion := by
  classical
  have hinitW : regG.toSafetyGame.init ⊆ regG.toSafetyGame.maxSafeRegion :=
    regG.toSafetyGame.exists_isWinningSet_iff.mp hwin
  unfold literalEquivCheck at hsome
  dsimp only at hsome
  split_ifs at hsome with h₁ h₂ h₃ hmem₃ h₄ hmem₄
  · have hw : w = h₁.choose := (Option.some.inj hsome).symm
    rw [hw]
    exact Or.inr ⟨hinitW h₁.choose_spec.1, h₁.choose_spec.2⟩
  · have hw : w = h₂.choose := (Option.some.inj hsome).symm
    rw [hw]
    refine Or.inl ⟨h₂.choose_spec.1, ?_⟩
    intro hW
    have hmem : h₂.choose ∈ regG.toSafetyGame.bad ∩ regG.toSafetyGame.maxSafeRegion :=
      ⟨h₂.choose_spec.2, hW⟩
    rw [regG.toSafetyGame.maxSafeRegion_bad_inter_eq_empty] at hmem
    exact hmem
  · have hex := regG.toSafetyGame.maxSafeRegion_existential_closed hmem₃ h₃.choose_spec.1.1
    have hw : w = hex.choose := (Option.some.inj hsome).symm
    rw [hw]
    refine Or.inr ⟨hex.choose_spec.2, ?_⟩
    intro huH
    have hmem : hex.choose ∈ relImage regG.toSafetyGame.arena.edge {h₃.choose} ∩
        langSet (language H) := ⟨hex.choose_spec.1, huH⟩
    rw [h₃.choose_spec.2] at hmem
    exact hmem
  · have hw : w = h₃.choose := (Option.some.inj hsome).symm
    rw [hw]
    exact Or.inl ⟨h₃.choose_spec.1.2, hmem₃⟩
  · have hne : (relImage regG.toSafetyGame.arena.edge {h₄.choose} \
        langSet (language H)).Nonempty := Set.not_subset.mp h₄.choose_spec.2
    have hw : w = hne.choose := (Option.some.inj hsome).symm
    rw [hw]
    have huW : hne.choose ∈ regG.toSafetyGame.maxSafeRegion :=
      regG.toSafetyGame.maxSafeRegion_universal_closed hmem₄ h₄.choose_spec.1.1 hne.choose_spec.1
    exact Or.inr ⟨huW, hne.choose_spec.2⟩
  · have hw : w = h₄.choose := (Option.some.inj hsome).symm
    rw [hw]
    exact Or.inl ⟨h₄.choose_spec.1.2, hmem₄⟩

/-- Counterexample soundness for `domainCheckedEquivCheck`. -/
theorem domainCheckedEquivCheck_some_mem_symmDiff
    (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    (hwin : ∃ W, regG.toSafetyGame.IsWinningSet W)
    {Q : Type} (H : DA.FinAcc Q α) {w : List α}
    (hsome : domainCheckedEquivCheck regG H = some w) :
    w ∈ symmDiff (langSet (language H)) regG.toSafetyGame.maxSafeRegion := by
  classical
  unfold domainCheckedEquivCheck at hsome
  cases hlit : literalEquivCheck regG H with
  | some w' =>
    rw [hlit] at hsome
    have hw : w = w' := (Option.some.inj hsome).symm
    rw [hw]
    exact literalEquivCheck_some_mem_symmDiff regG hwin H hlit
  | none =>
    rw [hlit] at hsome
    dsimp only at hsome
    split_ifs at hsome with hdom
    have hw : w = hdom.choose := (Option.some.inj hsome).symm
    rw [hw]
    exact Or.inl ⟨hdom.choose_spec.1,
      fun hW ↦ hdom.choose_spec.2 (regG.toSafetyGame.maxSafeRegion_subset_vertices hW)⟩

/-- Whenever a winning set exists, literal Algorithm 1 accepts the maximal winning set. -/
theorem literalEquivCheck_eq_none_of_language_eq_maxSafeRegion
    (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    (hwin : ∃ W, regG.toSafetyGame.IsWinningSet W)
    {Q : Type} (H : DA.FinAcc Q α)
    (hlang : language H = setLang regG.toSafetyGame.maxSafeRegion) :
    literalEquivCheck regG H = none := by
  have hW : regG.toSafetyGame.IsWinningSet (langSet (language H)) := by
    have heq : langSet (language H) = regG.toSafetyGame.maxSafeRegion := by
      rw [hlang, langSet_setLang]
    rw [heq]
    exact regG.toSafetyGame.isWinningSet_maxSafeRegion_iff.mpr
      (regG.toSafetyGame.exists_isWinningSet_iff.mp hwin)
  exact (literalEquivCheck_eq_none_iff regG H).mpr
    ⟨hW.init_subset, hW.bad_inter_eq_empty, hW.existential_closed_set, hW.universal_closed_set⟩

/-- Whenever a winning set exists, domain-checked Algorithm 1 accepts the maximal winning set. -/
theorem domainCheckedEquivCheck_eq_none_of_language_eq_maxSafeRegion
    (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    (hwin : ∃ W, regG.toSafetyGame.IsWinningSet W)
    {Q : Type} (H : DA.FinAcc Q α)
    (hlang : language H = setLang regG.toSafetyGame.maxSafeRegion) :
    domainCheckedEquivCheck regG H = none := by
  rw [domainCheckedEquivCheck_eq_none_iff, hlang, langSet_setLang]
  exact regG.toSafetyGame.isWinningSet_maxSafeRegion_iff.mpr
    (regG.toSafetyGame.exists_isWinningSet_iff.mp hwin)

/-- The **strict-but-generous teacher** (`main.tex:306,873-931`) induced by literal Algorithm 1
and membership queries $Mem(w) \iff w \in W_{\max}$. -/
noncomputable def literalTeacher (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    (hwin : ∃ W, regG.toSafetyGame.IsWinningSet W) :
    GenerousTeacher α (setLang regG.toSafetyGame.maxSafeRegion) where
  mem w := by
    classical
    exact decide (w ∈ regG.toSafetyGame.maxSafeRegion)
  mem_spec w := by
    classical
    simp [mem_setLang]
  equiv H := literalEquivCheck regG H
  equiv_some_mem_symmDiff := fun {_} _ H {_} hsome ↦
    langSet_setLang _ ▸ literalEquivCheck_some_mem_symmDiff regG hwin H hsome
  equiv_none_of_language_eq := fun {_} _ H hlang ↦
    literalEquivCheck_eq_none_of_language_eq_maxSafeRegion regG hwin H hlang

/-- The **domain-checked strict-but-generous teacher** induced by `domainCheckedEquivCheck` and
membership queries $Mem(w) \iff w \in W_{\max}$. -/
noncomputable def domainCheckedTeacher (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    (hwin : ∃ W, regG.toSafetyGame.IsWinningSet W) :
    GenerousTeacher α (setLang regG.toSafetyGame.maxSafeRegion) where
  mem w := by
    classical
    exact decide (w ∈ regG.toSafetyGame.maxSafeRegion)
  mem_spec w := by
    classical
    simp [mem_setLang]
  equiv H := domainCheckedEquivCheck regG H
  equiv_some_mem_symmDiff := fun {_} _ H {_} hsome ↦
    langSet_setLang _ ▸ domainCheckedEquivCheck_some_mem_symmDiff regG hwin H hsome
  equiv_none_of_language_eq := fun {_} _ H hlang ↦
    domainCheckedEquivCheck_eq_none_of_language_eq_maxSafeRegion regG hwin H hlang

/-! ### Theorem 2: Soundness and Completeness of Parameterized Safety Synthesis -/

/-- **Theorem 2 — Unconditional soundness on termination (literal Algorithm 1)**
(`main.tex:934-936`):
If literal Algorithm 1 accepts a hypothesis DFA $\mathcal{A}_H$, then $L(\mathcal{A}_H) \cap V$
is a regular winning set (and $L(\mathcal{A}_H)$ itself is a winning set whenever
$V_0 \cup V_1 = \Sigma^*$), and hence Player 0 has a positional winning strategy. -/
theorem synthesis_sound_of_literalEquivCheck
    (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {Q : Type} [Finite Q] (H : DA.FinAcc Q α)
    (hnone : literalEquivCheck regG H = none) :
    regG.toSafetyGame.IsWinningSet
      (langSet (language H) ∩ regG.toSafetyGame.arena.vertices) ∧
    Language.IsRegular (setLang (langSet (language H) ∩ regG.toSafetyGame.arena.vertices)) ∧
    (regG.toSafetyGame.arena.vertices = Set.univ →
      regG.toSafetyGame.IsWinningSet (langSet (language H))) ∧
    ∃ f : PositionalStrategy (List α),
      (∀ v ∈ (langSet (language H) ∩ regG.toSafetyGame.arena.vertices) ∩
          regG.toSafetyGame.arena.V₀,
        regG.toSafetyGame.arena.edge v (f v) ∧
          f v ∈ langSet (language H) ∩ regG.toSafetyGame.arena.vertices) ∧
      regG.toSafetyGame.IsWinningStrategy f.toStrategy ∧
      regG.toSafetyGame.IsPrefixWinningStrategyOn
        (langSet (language H) ∩ regG.toSafetyGame.arena.vertices) f.toStrategy := by
  have hW := isWinningSet_inter_vertices_of_literalEquivCheck_eq_none regG H hnone
  have hregH : Language.IsRegular (language H) :=
    Cslib.Language.IsRegular.iff_dfa.mpr ⟨Q, inferInstance, H, rfl⟩
  have hregInter : Language.IsRegular
      (setLang (langSet (language H) ∩ regG.toSafetyGame.arena.vertices)) := by
    have heq : setLang (langSet (language H) ∩ regG.toSafetyGame.arena.vertices) =
        language H ⊓ setLang regG.toSafetyGame.arena.vertices := by
      ext w
      simp only [mem_setLang, Set.mem_inter_iff, mem_langSet, Language.mem_inf]
    rw [heq, RegularSafetyGame.toSafetyGame_arena]
    exact Cslib.Language.IsRegular.inf hregH regG.arena.isRegular_vertices
  obtain ⟨f, hleg, -, hstrat, hpref⟩ :=
    SafetyGame.exists_positionalWinningStrategy_of_isWinningSet hW
  exact ⟨hW, hregInter, fun hu ↦
    isWinningSet_of_literalEquivCheck_eq_none_of_vertices_univ regG hu H hnone,
    ⟨f, hleg, hstrat, hpref⟩⟩

/-- **Theorem 2 — Unconditional soundness on termination (domain-checked Algorithm 1)**:
If `domainCheckedEquivCheck` accepts a hypothesis DFA $\mathcal{A}_H$, then $L(\mathcal{A}_H)$
is directly a winning set and Player 0 has a positional winning strategy. -/
theorem synthesis_sound_of_domainCheckedEquivCheck
    (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {Q : Type} (H : DA.FinAcc Q α)
    (hnone : domainCheckedEquivCheck regG H = none) :
    regG.toSafetyGame.IsWinningSet (langSet (language H)) ∧
    ∃ f : PositionalStrategy (List α),
      (∀ v ∈ langSet (language H) ∩ regG.toSafetyGame.arena.V₀,
        regG.toSafetyGame.arena.edge v (f v) ∧ f v ∈ langSet (language H)) ∧
      regG.toSafetyGame.IsWinningStrategy f.toStrategy ∧
      regG.toSafetyGame.IsPrefixWinningStrategyOn (langSet (language H)) f.toStrategy := by
  have hW := (domainCheckedEquivCheck_eq_none_iff regG H).mp hnone
  obtain ⟨f, hleg, -, hstrat, hpref⟩ :=
    SafetyGame.exists_positionalWinningStrategy_of_isWinningSet hW
  exact ⟨hW, ⟨f, hleg, hstrat, hpref⟩⟩

/-- **Theorem 2 (literal Algorithm 1)** (`main.tex:934-939`):
Given a regular safety game $\mathcal{G}_{\mathcal{R}}$ whose maximal winning set $W$ is
regular with minimal DFA size $n$, the active learning algorithm paired with literal
Algorithm 1 terminates in at most $n$ iterations (equivalence queries) and at most
$n(n + n|\Sigma|) + n \log_2 m$ membership queries, computing a DFA $\mathcal{A}_H$ such that
$L(\mathcal{A}_H) \cap V$ is a regular winning set (and $L(\mathcal{A}_H)$ itself is a winning
set whenever $V_0 \cup V_1 = \Sigma^*$), inducing a positional winning strategy for Player 0. -/
theorem synthesis_literal_theorem [Fintype α]
    (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {W : Set (List α)}
    (hmax : regG.toSafetyGame.IsMaximalWinningSet W)
    (hreg : Language.IsRegular (setLang W)) :
    have hWeq : W = regG.toSafetyGame.maxSafeRegion :=
      ((regG.toSafetyGame.isMaximalWinningSet_iff_eq_maxSafeRegion W).mp hmax).2
    let hreg' : Language.IsRegular (setLang regG.toSafetyGame.maxSafeRegion) := hWeq ▸ hreg
    let res := lstar (setLang regG.toSafetyGame.maxSafeRegion) hreg'
      (literalTeacher regG ⟨W, hmax.isWinningSet⟩)
    let n := Nat.card (setLang W).NerodeQuotient
    regG.toSafetyGame.IsWinningSet
      (langSet (language res.dfa) ∩ regG.toSafetyGame.arena.vertices) ∧
    (regG.toSafetyGame.arena.vertices = Set.univ →
      regG.toSafetyGame.IsWinningSet (langSet (language res.dfa))) ∧
    (∃ f : PositionalStrategy (List α),
      (∀ v ∈ (langSet (language res.dfa) ∩ regG.toSafetyGame.arena.vertices) ∩
          regG.toSafetyGame.arena.V₀,
        regG.toSafetyGame.arena.edge v (f v) ∧
          f v ∈ langSet (language res.dfa) ∩ regG.toSafetyGame.arena.vertices) ∧
      regG.toSafetyGame.IsWinningStrategy f.toStrategy ∧
      regG.toSafetyGame.IsPrefixWinningStrategyOn
        (langSet (language res.dfa) ∩ regG.toSafetyGame.arena.vertices) f.toStrategy) ∧
    res.eqQueries ≤ n ∧
    res.memQueries ≤ n * (n + n * Fintype.card α) + n * Nat.log 2 res.maxCexLen ∧
    (res.memQueries : ℝ) ≤
      (n : ℝ) * ((n : ℝ) + (n : ℝ) * (Fintype.card α : ℝ)) +
      (n : ℝ) * Real.logb 2 (res.maxCexLen : ℝ) := by
  have hWeq : W = regG.toSafetyGame.maxSafeRegion :=
    ((regG.toSafetyGame.isMaximalWinningSet_iff_eq_maxSafeRegion W).mp hmax).2
  have hreg' : Language.IsRegular (setLang regG.toSafetyGame.maxSafeRegion) := hWeq ▸ hreg
  have hgen := lstar_generous_spec (setLang regG.toSafetyGame.maxSafeRegion) hreg'
    (literalTeacher regG ⟨W, hmax.isWinningSet⟩)
  have hsound := synthesis_sound_of_literalEquivCheck regG _ hgen.1
  have hn : Nat.card (setLang regG.toSafetyGame.maxSafeRegion).NerodeQuotient =
      Nat.card (setLang W).NerodeQuotient := by
    rw [hWeq]
  exact ⟨hsound.1, hsound.2.2.1, hsound.2.2.2, hn ▸ hgen.2.2.1,
    hn ▸ hgen.2.2.2.1, hn ▸ hgen.2.2.2.2⟩

/-- **Theorem 2 (sharp domain-checked repair)** (`main.tex:934-939`):
For **any** regular safety game $\mathcal{G}_{\mathcal{R}}$ (without requiring
$V_0 \cup V_1 = \Sigma^*$) whose maximal winning set $W$ is regular with minimal DFA size $n$,
the active learning algorithm paired with `domainCheckedEquivCheck` terminates in at most $n$
iterations and at most $n(n + n|\Sigma|) + n \log_2 m$ membership queries, and directly
outputs a DFA $\mathcal{A}_H$ whose language $L(\mathcal{A}_H)$ is a winning set of
$\mathcal{G}_{\mathcal{R}}$. -/
theorem synthesis_domainChecked_theorem [Fintype α]
    (regG : RegularSafetyGame α Q₀ Q₁ QE QI QB)
    {W : Set (List α)}
    (hmax : regG.toSafetyGame.IsMaximalWinningSet W)
    (hreg : Language.IsRegular (setLang W)) :
    have hWeq : W = regG.toSafetyGame.maxSafeRegion :=
      ((regG.toSafetyGame.isMaximalWinningSet_iff_eq_maxSafeRegion W).mp hmax).2
    let hreg' : Language.IsRegular (setLang regG.toSafetyGame.maxSafeRegion) := hWeq ▸ hreg
    let res := lstar (setLang regG.toSafetyGame.maxSafeRegion) hreg'
      (domainCheckedTeacher regG ⟨W, hmax.isWinningSet⟩)
    let n := Nat.card (setLang W).NerodeQuotient
    regG.toSafetyGame.IsWinningSet (langSet (language res.dfa)) ∧
    (∃ f : PositionalStrategy (List α),
      (∀ v ∈ langSet (language res.dfa) ∩ regG.toSafetyGame.arena.V₀,
        regG.toSafetyGame.arena.edge v (f v) ∧ f v ∈ langSet (language res.dfa)) ∧
      regG.toSafetyGame.IsWinningStrategy f.toStrategy ∧
      regG.toSafetyGame.IsPrefixWinningStrategyOn (langSet (language res.dfa)) f.toStrategy) ∧
    res.eqQueries ≤ n ∧
    res.memQueries ≤ n * (n + n * Fintype.card α) + n * Nat.log 2 res.maxCexLen ∧
    (res.memQueries : ℝ) ≤
      (n : ℝ) * ((n : ℝ) + (n : ℝ) * (Fintype.card α : ℝ)) +
      (n : ℝ) * Real.logb 2 (res.maxCexLen : ℝ) := by
  have hWeq : W = regG.toSafetyGame.maxSafeRegion :=
    ((regG.toSafetyGame.isMaximalWinningSet_iff_eq_maxSafeRegion W).mp hmax).2
  have hreg' : Language.IsRegular (setLang regG.toSafetyGame.maxSafeRegion) := hWeq ▸ hreg
  have hgen := lstar_generous_spec (setLang regG.toSafetyGame.maxSafeRegion) hreg'
    (domainCheckedTeacher regG ⟨W, hmax.isWinningSet⟩)
  have hsound := synthesis_sound_of_domainCheckedEquivCheck regG _ hgen.1
  have hn : Nat.card (setLang regG.toSafetyGame.maxSafeRegion).NerodeQuotient =
      Nat.card (setLang W).NerodeQuotient := by
    rw [hWeq]
  exact ⟨hsound.1, hsound.2, hn ▸ hgen.2.2.1, hn ▸ hgen.2.2.2.1, hn ▸ hgen.2.2.2.2⟩

end EquivalenceTeacher

/-! ### Case-1 Counterexample: Literal Algorithm 1 when $V \subsetneq \Sigma^*$ -/

section Counterexample

private def capThreeStep : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 3

/-- NFA over `Fin 1` accepting words of length `0` or `2` (`[]` and `[0, 0]`). -/
def evenGapNfaV₀ : NA.FinAcc (Fin 4) (Fin 1) where
  Tr q _ q' := q' = capThreeStep q
  start := {0}
  accept := {0, 2}

/-- Empty NFA over `Fin 1` with single initial state `0` and no accepting states. -/
def emptyNfaFin1 : NA.FinAcc (Fin 1) (Fin 1) where
  Tr _ _ _ := False
  start := {0}
  accept := ∅

/-- Length-preserving transducer over `Fin 1` with self-loops on `[]` and `[0, 0]`. -/
def evenGapTrans : LengthPreservingTransducer (Fin 4) (Fin 1) where
  Tr q _ q' := q' = capThreeStep q
  start := {0}
  accept := {0, 2}

/-- NFA over `Fin 1` accepting only the empty word `[]`. -/
def nilNfaFin1 : NA.FinAcc (Fin 2) (Fin 1) where
  Tr _ _ q' := q' = 1
  start := {0}
  accept := {0}

private theorem evenGapNfaV₀_mtr_iff (q q' : Fin 4) (w : List (Fin 1)) :
    evenGapNfaV₀.MTr q w q' ↔ q' = capThreeStep^[w.length] q := by
  induction w generalizing q with
  | nil =>
    simp [LTS.MTr.nil_iff, eq_comm]
  | cons a w ih =>
    simp only [LTS.MTr.cons_iff, List.length_cons, Function.iterate_succ_apply]
    constructor
    · rintro ⟨p, rfl, hmtr⟩
      exact (ih _).mp hmtr
    · intro h
      exact ⟨capThreeStep q, rfl, (ih _).mpr h⟩

private theorem evenGapTrans_mtr_iff (q q' : Fin 4) (w : List (Fin 1 × Fin 1)) :
    evenGapTrans.MTr q w q' ↔ q' = capThreeStep^[w.length] q := by
  induction w generalizing q with
  | nil =>
    simp [LTS.MTr.nil_iff, eq_comm]
  | cons a w ih =>
    simp only [LTS.MTr.cons_iff, List.length_cons, Function.iterate_succ_apply]
    constructor
    · rintro ⟨p, rfl, hmtr⟩
      exact (ih _).mp hmtr
    · intro h
      exact ⟨capThreeStep q, rfl, (ih _).mpr h⟩

private theorem capThreeStep_iter_zero_mem (n : ℕ) :
    capThreeStep^[n] 0 ∈ ({0, 2} : Set (Fin 4)) ↔ n = 0 ∨ n = 2 := by
  match n with
  | 0 => simp
  | 1 => decide
  | 2 => decide
  | k + 3 =>
    have h3 : ∀ m : ℕ, capThreeStep^[m + 3] 0 = 3 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Nat.succ_add, Function.iterate_succ_apply', ih]
        rfl
    rw [h3 k]
    simp

private theorem mem_evenGapNfaV₀ (w : List (Fin 1)) :
    w ∈ language evenGapNfaV₀ ↔ w.length = 0 ∨ w.length = 2 := by
  simp only [mem_language, Acceptor.Accepts, evenGapNfaV₀_mtr_iff]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    have hs0 : s = 0 := hs
    rw [hs0] at ht
    exact (capThreeStep_iter_zero_mem w.length).mp ht
  · intro hlen
    exact ⟨0, rfl, capThreeStep^[w.length] 0, (capThreeStep_iter_zero_mem w.length).mpr hlen, rfl⟩

private theorem mem_emptyNfaFin1 (w : List (Fin 1)) : w ∉ language emptyNfaFin1 := by
  rintro ⟨_, _, _, ht, _⟩
  exact ht

private theorem mem_nilNfaFin1 (w : List (Fin 1)) : w ∈ language nilNfaFin1 ↔ w = [] := by
  cases w with
  | nil =>
    simp only [mem_language, Acceptor.Accepts, LTS.MTr.nil_iff, iff_true]
    exact ⟨0, rfl, 0, rfl, rfl⟩
  | cons a w =>
    simp only [mem_language, Acceptor.Accepts, LTS.MTr.cons_iff, reduceCtorEq, iff_false]
    rintro ⟨_, _, t, ht, p, rfl, hmtr⟩
    have h1 : ∀ u : List (Fin 1), ∀ r : Fin 2, nilNfaFin1.MTr 1 u r → r = 1 := by
      intro u
      induction u with
      | nil => intro r hr; exact (LTS.MTr.nil_iff _ _ _ |>.mp hr).symm
      | cons _ u ih =>
        intro r hr
        obtain ⟨q, rfl, hq⟩ := LTS.MTr.cons_iff.mp hr
        exact ih r hq
    have ht1 : t = 1 := h1 w t hmtr
    have ht0 : t = 0 := ht
    rw [ht1] at ht0
    exact Fin.zero_ne_one ht0.symm

private theorem evenGapTrans_rel_iff (u v : List (Fin 1)) :
    evenGapTrans.rel u v ↔ u = v ∧ (u.length = 0 ∨ u.length = 2) := by
  rw [LengthPreservingTransducer.rel_iff]
  simp only [mem_language, Acceptor.Accepts, evenGapTrans_mtr_iff]
  constructor
  · rintro ⟨hlen, s, hs, t, ht, rfl⟩
    have hs0 : s = 0 := hs
    rw [hs0, List.length_zip, hlen, min_self] at ht
    have huv : u = v := List.ext_getElem hlen fun i _ _ ↦ Subsingleton.elim _ _
    exact ⟨huv, hlen ▸ (capThreeStep_iter_zero_mem v.length).mp ht⟩
  · rintro ⟨rfl, hlen⟩
    refine ⟨rfl, 0, rfl, capThreeStep^[(List.zip u u).length] 0, ?_, rfl⟩
    rw [List.length_zip, min_self]
    exact (capThreeStep_iter_zero_mem u.length).mpr hlen

/-- Concrete regular safety game over `Fin 1` with proper vertex set
$V = V_0 = \{\varepsilon, 00\} \subsetneq \{0\}^*$, $V_1 = \emptyset$, $I = \{\varepsilon\}$,
$B = \emptyset$, and self-loop edges on $\varepsilon$ and $00$. -/
def evenGapGame : RegularSafetyGame (Fin 1) (Fin 4) (Fin 1) (Fin 4) (Fin 2) (Fin 1) where
  arena :=
    { nfaV₀ := evenGapNfaV₀
      nfaV₁ := emptyNfaFin1
      transEdge := evenGapTrans
      disjoint := by
        rw [Set.disjoint_right]
        intro w hw _
        exact mem_emptyNfaFin1 w (mem_langSet.mp hw)
      edge_mem := by
        intro u v huv
        obtain ⟨rfl, hlen⟩ := (evenGapTrans_rel_iff u v).mp huv
        have hu : u ∈ langSet (language evenGapNfaV₀) :=
          mem_langSet.mpr ((mem_evenGapNfaV₀ u).mpr hlen)
        exact ⟨Or.inl hu, Or.inl hu⟩ }
  nfaInit := nilNfaFin1
  nfaBad := emptyNfaFin1
  init_subset := by
    intro w hw
    have hw0 : w = [] := (mem_nilNfaFin1 w).mp (mem_langSet.mp hw)
    subst hw0
    exact Arena.V₀_subset_vertices _
      (by simp only [RegularArena.toArena_V₀, mem_langSet, mem_evenGapNfaV₀]; exact Or.inl rfl)
  bad_subset := by
    intro w hw
    exact False.elim (mem_emptyNfaFin1 w (mem_langSet.mp hw))

private theorem evenGapGame_maxSafeRegion :
    evenGapGame.toSafetyGame.maxSafeRegion = langSet (language evenGapNfaV₀) := by
  apply Set.Subset.antisymm
  · intro w hw
    have hV := evenGapGame.toSafetyGame.maxSafeRegion_subset_vertices hw
    rcases (Arena.mem_vertices.mp hV) with h₀ | h₁
    · rw [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₀] at h₀
      exact h₀
    · simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₁, mem_langSet] at h₁
      exact False.elim (mem_emptyNfaFin1 w h₁)
  · apply evenGapGame.toSafetyGame.subset_maxSafeRegion
    intro w hw
    rw [SafetyGame.mem_cpre₀_iff]
    refine ⟨Arena.V₀_subset_vertices _
        (by rw [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₀]; exact hw),
      fun hb ↦ by
        simp only [RegularSafetyGame.toSafetyGame_bad, mem_langSet] at hb
        exact mem_emptyNfaFin1 w hb, ?_, ?_⟩
    · intro _
      have hlen : w.length = 0 ∨ w.length = 2 := (mem_evenGapNfaV₀ w).mp (mem_langSet.mp hw)
      have hedge : evenGapGame.toSafetyGame.arena.edge w w := by
        simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_edge]
        exact (evenGapTrans_rel_iff w w).mpr ⟨rfl, hlen⟩
      exact ⟨w, mem_relImage_singleton.mpr hedge, hw⟩
    · intro h₁
      simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₁, mem_langSet] at h₁
      exact False.elim (mem_emptyNfaFin1 w h₁)

private theorem evenGapGame_isMaximalWinningSet :
    evenGapGame.toSafetyGame.IsMaximalWinningSet (langSet (language evenGapNfaV₀)) := by
  rw [evenGapGame.toSafetyGame.isMaximalWinningSet_iff_eq_maxSafeRegion,
    evenGapGame_maxSafeRegion]
  refine ⟨?_, rfl⟩
  intro w hw
  rw [RegularSafetyGame.toSafetyGame_init, mem_langSet] at hw
  have hw0 : w = [] := (mem_nilNfaFin1 w).mp hw
  subst hw0
  exact mem_langSet.mpr ((mem_evenGapNfaV₀ []).mpr (Or.inl rfl))

/-- **Case-1 counterexample to literal Algorithm 1 / Theorem 2 when $V \subsetneq \Sigma^*$**
(`main.tex:934-939`, `main.tex:967-993`):
On the valid regular safety game `evenGapGame` (where $V = \{\varepsilon, 00\} \subsetneq \{0\}^*$
and the maximal winning set $W = V$ is regular), running `lstar` with literal Algorithm 1
terminates on iteration 1 with a 2-state hypothesis DFA accepting all even-length words,
which contains `[0, 0, 0, 0] ∉ V` and therefore does not satisfy $W \subseteq V$ in
Definition 1. Meanwhile, both $L(\mathcal{A}_H) \cap V$ and the output of
`domainCheckedEquivCheck` are genuine winning sets. -/
theorem literal_equiv_counterexample_outside_vertices :
    ∃ (hreg : Language.IsRegular (setLang evenGapGame.toSafetyGame.maxSafeRegion))
      (hwin : ∃ W, evenGapGame.toSafetyGame.IsWinningSet W),
      let resLit := lstar (setLang evenGapGame.toSafetyGame.maxSafeRegion) hreg
        (literalTeacher evenGapGame hwin)
      let resFix := lstar (setLang evenGapGame.toSafetyGame.maxSafeRegion) hreg
        (domainCheckedTeacher evenGapGame hwin)
      resLit.eqQueries = 1 ∧
      ([0, 0, 0, 0] : List (Fin 1)) ∈ language resLit.dfa ∧
      ([0, 0, 0, 0] : List (Fin 1)) ∉ evenGapGame.toSafetyGame.arena.vertices ∧
      ¬ evenGapGame.toSafetyGame.IsWinningSet (langSet (language resLit.dfa)) ∧
      evenGapGame.toSafetyGame.IsWinningSet
        (langSet (language resLit.dfa) ∩ evenGapGame.toSafetyGame.arena.vertices) ∧
      evenGapGame.toSafetyGame.IsWinningSet (langSet (language resFix.dfa)) := by
  let R : Language (Fin 1) := setLang evenGapGame.toSafetyGame.maxSafeRegion
  have hR_iff : ∀ w : List (Fin 1), w ∈ R ↔ w.length = 0 ∨ w.length = 2 := by
    intro w
    rw [show w ∈ R ↔ w ∈ evenGapGame.toSafetyGame.maxSafeRegion from mem_setLang,
      evenGapGame_maxSafeRegion, mem_langSet]
    exact mem_evenGapNfaV₀ w
  have hreg : Language.IsRegular R := by
    have heq : R = language evenGapNfaV₀ := by
      ext w
      rw [hR_iff w, mem_evenGapNfaV₀]
    rw [heq]
    exact isRegular_language_na evenGapNfaV₀
  have hwin : ∃ W, evenGapGame.toSafetyGame.IsWinningSet W :=
    ⟨langSet (language evenGapNfaV₀), evenGapGame_isMaximalWinningSet.isWinningSet⟩
  refine ⟨hreg, hwin, ?_⟩
  let T₁ : ObsTable (Fin 1) := ⟨[[], [0]], [[]]⟩
  have hnot_closed₀ : ¬ (ObsTable.init (α := Fin 1)).IsClosed R := by
    rw [ObsTable.isClosed_iff]
    intro hcl
    obtain ⟨x', hx', hrow⟩ := hcl [] (by simp [ObsTable.init_X]) 0
    have hx0 : x' = [] := by simpa [ObsTable.init_X] using hx'
    subst hx0
    have h0 := (rowEquiv_iff.mp hrow) [] (by simp [ObsTable.init_Y])
    simp only [List.nil_append, List.append_nil, hR_iff, List.length_singleton,
      List.length_nil] at h0
    simp at h0
  have hT₁_closed : T₁.IsClosed R := by
    rw [ObsTable.isClosed_iff]
    intro x hx a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    rcases (by simpa [T₁] using hx : x = [] ∨ x = [0]) with rfl | rfl
    · refine ⟨[0], by simp [T₁], rowEquiv_iff.mpr fun y hy ↦ ?_⟩
      have hy0 : y = [] := by simpa [T₁] using hy
      subst hy0
      rfl
    · refine ⟨[], by simp [T₁], rowEquiv_iff.mpr fun y hy ↦ ?_⟩
      have hy0 : y = [] := by simpa [T₁] using hy
      subst hy0
      simp only [List.append_nil, hR_iff, List.length_nil]
      decide
  have hinitClosed_eq :
      (closeTable R hreg ObsTable.init (ObsTable.valid_init R)).table = T₁ := by
    have huniq : ∀ x ∈ (ObsTable.init (α := Fin 1)).X, ∀ a : Fin 1,
        (∀ x' ∈ (ObsTable.init (α := Fin 1)).X,
          ¬ rowEquiv R (ObsTable.init (α := Fin 1)).Y (x ++ [a]) x') →
        x ++ [a] = [0] := by
      intro x hx a _
      have hx0 : x = [] := by simpa [ObsTable.init_X] using hx
      have ha0 : a = 0 := Subsingleton.elim a 0
      rw [hx0, ha0]
      rfl
    have hT₁eq : ObsTable.mk ((ObsTable.init (α := Fin 1)).X ++ [[0]])
        (ObsTable.init (α := Fin 1)).Y = T₁ := by
      simp [ObsTable.init_X, ObsTable.init_Y, T₁]
    exact (closeTable_one_step_eq hreg (ObsTable.valid_init R) hnot_closed₀ huniq
      (hT₁eq.symm ▸ hT₁_closed)).trans hT₁eq
  let initClosed := closeTable R hreg ObsTable.init (ObsTable.valid_init R)
  let H₀ := initClosed.table.hypothesisDFA R initClosed.valid initClosed.closed
  have hH₀_lang : ∀ w : List (Fin 1), w ∈ language H₀ ↔ Even w.length := by
    have hlen2 : initClosed.table.X.length = 2 := by
      change (closeTable R hreg ObsTable.init (ObsTable.valid_init R)).table.X.length = 2
      rw [hinitClosed_eq]
      rfl
    have hX0 : initClosed.table.X[0]'(by omega) = [] := initClosed.valid.X_head_nil
    have hX1 : initClosed.table.X[1]'(by omega) = [0] := by
      have h1 : initClosed.table.X = [[], [0]] := congrArg ObsTable.X hinitClosed_eq
      simp [h1]
    have hYeq : initClosed.table.Y = [[]] := congrArg ObsTable.Y hinitClosed_eq
    have htr0 : (H₀.tr ⟨0, by omega⟩ 0).1 = 1 := by
      have hrow := ObsTable.hypothesisDFA_tr_rowEquiv initClosed.valid initClosed.closed
        ⟨0, by omega⟩ 0
      have hmem := (rowEquiv_iff.mp hrow) [] (by rw [hYeq]; simp)
      rw [hX0, List.nil_append, List.append_nil, List.append_nil] at hmem
      have h1 : (H₀.tr ⟨0, by omega⟩ 0).1 < 2 := hlen2 ▸ (H₀.tr ⟨0, by omega⟩ 0).2
      have hne0 : (H₀.tr ⟨0, by omega⟩ 0).1 ≠ 0 := by
        intro heq
        have hword : initClosed.table.X[(H₀.tr ⟨0, by omega⟩ 0).1] = [] := by
          simp only [heq, hX0]
        rw [hword, hR_iff, hR_iff] at hmem
        simp at hmem
      omega
    have htr1 : (H₀.tr ⟨1, by omega⟩ 0).1 = 0 := by
      have hrow := ObsTable.hypothesisDFA_tr_rowEquiv initClosed.valid initClosed.closed
        ⟨1, by omega⟩ 0
      have hmem := (rowEquiv_iff.mp hrow) [] (by rw [hYeq]; simp)
      rw [hX1, List.append_nil, List.append_nil] at hmem
      have h1 : (H₀.tr ⟨1, by omega⟩ 0).1 < 2 := hlen2 ▸ (H₀.tr ⟨1, by omega⟩ 0).2
      have hne1 : (H₀.tr ⟨1, by omega⟩ 0).1 ≠ 1 := by
        intro heq
        have hword : initClosed.table.X[(H₀.tr ⟨1, by omega⟩ 0).1] = [0] := by
          simp only [heq, hX1]
        rw [hword, hR_iff, hR_iff] at hmem
        simp at hmem
      omega
    have hmtr_mod : ∀ w : List (Fin 1), (H₀.mtr H₀.start w).1 = w.length % 2 := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        rw [FLTS.mtr_nil_eq, ObsTable.hypothesisDFA_start_val]
        rfl
      | append_singleton w a ih =>
        have ha : a = 0 := Subsingleton.elim a 0
        subst ha
        rw [FLTS.mtr_concat_eq, List.length_append, List.length_singleton]
        have hmod : w.length % 2 = 0 ∨ w.length % 2 = 1 := Nat.mod_two_eq_zero_or_one w.length
        rcases hmod with h0 | h1
        · have hs : H₀.mtr H₀.start w = ⟨0, by omega⟩ := Fin.ext (ih.trans h0)
          rw [hs, htr0]
          omega
        · have hs : H₀.mtr H₀.start w = ⟨1, by omega⟩ := Fin.ext (ih.trans h1)
          rw [hs, htr1]
          omega
    intro w
    change H₀.mtr H₀.start w ∈ H₀.accept ↔ Even w.length
    rw [ObsTable.hypothesisDFA_mem_accept]
    have hmod : w.length % 2 = 0 ∨ w.length % 2 = 1 := Nat.mod_two_eq_zero_or_one w.length
    rcases hmod with h0 | h1
    · have hval : (H₀.mtr H₀.start w).1 = 0 := (hmtr_mod w).trans h0
      have hword : initClosed.table.X[(H₀.mtr H₀.start w).1] = [] := by
        simp only [hval, hX0]
      rw [hword, hR_iff]
      simp [Nat.even_iff, h0]
    · have hval : (H₀.mtr H₀.start w).1 = 1 := (hmtr_mod w).trans h1
      have hword : initClosed.table.X[(H₀.mtr H₀.start w).1] = [0] := by
        simp only [hval, hX1]
      rw [hword, hR_iff]
      simp [Nat.even_iff, h1]
  have hacc : literalEquivCheck evenGapGame H₀ = none := by
    rw [literalEquivCheck_eq_none_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [RegularSafetyGame.toSafetyGame_init, mem_langSet] at hw
      have hw0 : w = [] := (mem_nilNfaFin1 w).mp hw
      subst hw0
      exact mem_langSet.mpr ((hH₀_lang []).mpr ⟨0, rfl⟩)
    · ext w
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and,
        RegularSafetyGame.toSafetyGame_bad, mem_langSet]
      intro hb _
      exact mem_emptyNfaFin1 w hb
    · rintro v ⟨hvH, hv₀⟩
      simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₀, mem_langSet] at hv₀
      have hlen : v.length = 0 ∨ v.length = 2 := (mem_evenGapNfaV₀ v).mp hv₀
      have hedge : evenGapGame.toSafetyGame.arena.edge v v := by
        simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_edge]
        exact (evenGapTrans_rel_iff v v).mpr ⟨rfl, hlen⟩
      exact ⟨v, mem_relImage_singleton.mpr hedge, hvH⟩
    · rintro v ⟨_, hv₁⟩
      simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₁, mem_langSet] at hv₁
      exact False.elim (mem_emptyNfaFin1 v hv₁)
  have hfirst := lstar_first_iter_eq R hreg (literalTeacher evenGapGame hwin) hacc
  have hmem4 : ([0, 0, 0, 0] : List (Fin 1)) ∈
      language (lstar R hreg (literalTeacher evenGapGame hwin)).dfa := by
    rw [hfirst.1]
    exact (hH₀_lang [0, 0, 0, 0]).mpr ⟨2, rfl⟩
  have hnotV4 : ([0, 0, 0, 0] : List (Fin 1)) ∉ evenGapGame.toSafetyGame.arena.vertices := by
    intro hV
    rcases Arena.mem_vertices.mp hV with h₀ | h₁
    · rw [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₀, mem_langSet] at h₀
      have hlen := (mem_evenGapNfaV₀ _).mp h₀
      simp at hlen
    · simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₁, mem_langSet] at h₁
      exact mem_emptyNfaFin1 [0, 0, 0, 0] h₁
  have hnotWin : ¬ evenGapGame.toSafetyGame.IsWinningSet
      (langSet (language (lstar R hreg (literalTeacher evenGapGame hwin)).dfa)) :=
    fun hW ↦ hnotV4 (hW.subset_vertices (mem_langSet.mpr hmem4))
  have hlitGen := lstar_generous_spec R hreg (literalTeacher evenGapGame hwin)
  have hfixGen := lstar_generous_spec R hreg (domainCheckedTeacher evenGapGame hwin)
  exact ⟨hfirst.2, hmem4, hnotV4, hnotWin,
    isWinningSet_inter_vertices_of_literalEquivCheck_eq_none evenGapGame _ hlitGen.1,
    (domainCheckedEquivCheck_eq_none_iff evenGapGame _).mp hfixGen.1⟩

end Counterexample

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuity

private def turnHeadStep : Fin 3 → Bool → Fin 3
  | 0, false => 1
  | 0, true => 2
  | 1, _ => 1
  | 2, _ => 2

/-- NFA over `Bool` accepting all words starting with `false` (Player 0's turn). -/
def turnBitNfaV₀ : NA.FinAcc (Fin 3) Bool where
  Tr q a q' := q' = turnHeadStep q a
  start := {0}
  accept := {1}

/-- NFA over `Bool` accepting `[]` and all words starting with `true` (Player 1's turn). -/
def turnBitNfaV₁ : NA.FinAcc (Fin 3) Bool where
  Tr q a q' := q' = turnHeadStep q a
  start := {0}
  accept := {0, 2}

private def twoBitStep (b₀ b₁ : Bool) : Fin 4 → Bool → Fin 4
  | 0, a => if a = b₀ then 1 else 3
  | 1, a => if a = b₁ then 2 else 3
  | 2, _ => 2
  | 3, _ => 3

/-- NFA over `Bool` accepting all words starting with `[false, false]` (initial states). -/
def turnBitNfaInit : NA.FinAcc (Fin 4) Bool where
  Tr q a q' := q' = twoBitStep false false q a
  start := {0}
  accept := {2}

/-- NFA over `Bool` accepting all words starting with `[true, true]` (bad states). -/
def turnBitNfaBad : NA.FinAcc (Fin 4) Bool where
  Tr q a q' := q' = twoBitStep true true q a
  start := {0}
  accept := {2}

/-- Length-preserving transducer over `Bool` for the parameterized 2-player turn-bit game:
Player 0 flips the turn bit `false → true` and controls the safety bit (`b ↦ b'`), while
Player 1 flips the turn bit `true → false` and preserves the safety bit (`b ↦ b`), leaving the
arbitrary-length parameter tail unchanged (with a self-loop on `[false]`). -/
def turnBitTrans : LengthPreservingTransducer (Fin 5) Bool where
  Tr q p q' :=
    (q = 0 ∧ p = (false, false) ∧ q' = 1) ∨
    (q = 0 ∧ p = (false, true) ∧ q' = 2) ∨
    (q = 0 ∧ p = (true, false) ∧ q' = 3) ∨
    (q = 2 ∧ q' = 4) ∨
    (q = 3 ∧ p.1 = p.2 ∧ q' = 4) ∨
    (q = 4 ∧ p.1 = p.2 ∧ q' = 4)
  start := {0}
  accept := {1, 4}

private theorem det_na_mtr_iff {Q α : Type*} (f : Q → α → Q) (A : NA.FinAcc Q α)
    (hTr : ∀ q a q', A.Tr q a q' ↔ q' = f q a) (q q' : Q) (w : List α) :
    A.MTr q w q' ↔ q' = w.foldl f q := by
  induction w generalizing q with
  | nil =>
    simp [LTS.MTr.nil_iff, eq_comm]
  | cons a w ih =>
    simp only [LTS.MTr.cons_iff, hTr, List.foldl_cons]
    constructor
    · rintro ⟨p, rfl, hmtr⟩
      exact (ih _).mp hmtr
    · intro h
      exact ⟨f q a, rfl, (ih _).mpr h⟩

private theorem det_na_mem_iff {Q α : Type*} (f : Q → α → Q) (q₀ : Q) (acc : Set Q)
    (A : NA.FinAcc Q α) (hTr : ∀ q a q', A.Tr q a q' ↔ q' = f q a)
    (hstart : A.start = {q₀}) (hacc : A.accept = acc) (w : List α) :
    w ∈ language A ↔ w.foldl f q₀ ∈ acc := by
  simp only [mem_language, Acceptor.Accepts, hstart, hacc, det_na_mtr_iff f A hTr,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, t, ht, rfl⟩
    exact ht
  · intro h
    exact ⟨q₀, rfl, w.foldl f q₀, h, rfl⟩

private theorem turnHeadStep_foldl_one (w : List Bool) :
    w.foldl turnHeadStep 1 = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem turnHeadStep_foldl_two (w : List Bool) :
    w.foldl turnHeadStep 2 = 2 := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem twoBitStep_foldl_two (b₀ b₁ : Bool) (w : List Bool) :
    w.foldl (twoBitStep b₀ b₁) 2 = 2 := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem twoBitStep_foldl_three (b₀ b₁ : Bool) (w : List Bool) :
    w.foldl (twoBitStep b₀ b₁) 3 = 3 := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem mem_turnBitNfaV₀ (w : List Bool) :
    w ∈ language turnBitNfaV₀ ↔ ∃ u, w = false :: u := by
  rw [det_na_mem_iff turnHeadStep 0 {1} turnBitNfaV₀ (fun _ _ _ ↦ Iff.rfl) rfl rfl]
  cases w with
  | nil => simp
  | cons a u =>
    cases a with
    | false =>
      change u.foldl turnHeadStep 1 ∈ ({1} : Set (Fin 3)) ↔ _
      simp [turnHeadStep_foldl_one]
    | true =>
      change u.foldl turnHeadStep 2 ∈ ({1} : Set (Fin 3)) ↔ _
      simp [turnHeadStep_foldl_two]

private theorem mem_turnBitNfaV₁ (w : List Bool) :
    w ∈ language turnBitNfaV₁ ↔ w = [] ∨ ∃ u, w = true :: u := by
  rw [det_na_mem_iff turnHeadStep 0 {0, 2} turnBitNfaV₁ (fun _ _ _ ↦ Iff.rfl) rfl rfl]
  cases w with
  | nil => simp
  | cons a u =>
    cases a with
    | false =>
      change u.foldl turnHeadStep 1 ∈ ({0, 2} : Set (Fin 3)) ↔ _
      simp [turnHeadStep_foldl_one]
    | true =>
      change u.foldl turnHeadStep 2 ∈ ({0, 2} : Set (Fin 3)) ↔ _
      simp [turnHeadStep_foldl_two]

private theorem mem_turnBitNfaInit (w : List Bool) :
    w ∈ language turnBitNfaInit ↔ ∃ u, w = false :: false :: u := by
  rw [det_na_mem_iff (twoBitStep false false) 0 {2} turnBitNfaInit (fun _ _ _ ↦ Iff.rfl) rfl rfl]
  cases w with
  | nil => simp
  | cons a rest =>
    cases a with
    | true =>
      change rest.foldl (twoBitStep false false) 3 ∈ ({2} : Set (Fin 4)) ↔ _
      simp [twoBitStep_foldl_three]
    | false =>
      cases rest with
      | nil =>
        change (1 : Fin 4) ∈ ({2} : Set (Fin 4)) ↔ _
        simp
      | cons b u =>
        cases b with
        | false =>
          change u.foldl (twoBitStep false false) 2 ∈ ({2} : Set (Fin 4)) ↔ _
          simp [twoBitStep_foldl_two]
        | true =>
          change u.foldl (twoBitStep false false) 3 ∈ ({2} : Set (Fin 4)) ↔ _
          simp [twoBitStep_foldl_three]

private theorem mem_turnBitNfaBad (w : List Bool) :
    w ∈ language turnBitNfaBad ↔ ∃ u, w = true :: true :: u := by
  rw [det_na_mem_iff (twoBitStep true true) 0 {2} turnBitNfaBad (fun _ _ _ ↦ Iff.rfl) rfl rfl]
  cases w with
  | nil => simp
  | cons a rest =>
    cases a with
    | false =>
      change rest.foldl (twoBitStep true true) 3 ∈ ({2} : Set (Fin 4)) ↔ _
      simp [twoBitStep_foldl_three]
    | true =>
      cases rest with
      | nil =>
        change (1 : Fin 4) ∈ ({2} : Set (Fin 4)) ↔ _
        simp
      | cons b u =>
        cases b with
        | true =>
          change u.foldl (twoBitStep true true) 2 ∈ ({2} : Set (Fin 4)) ↔ _
          simp [twoBitStep_foldl_two]
        | false =>
          change u.foldl (twoBitStep true true) 3 ∈ ({2} : Set (Fin 4)) ↔ _
          simp [twoBitStep_foldl_three]

private theorem turnBitTrans_mtr_four (ps : List (Bool × Bool)) (q : Fin 5) :
    turnBitTrans.MTr 4 ps q ↔ q = 4 ∧ ∀ p ∈ ps, p.1 = p.2 := by
  induction ps with
  | nil =>
    simp [LTS.MTr.nil_iff, eq_comm]
  | cons p ps ih =>
    simp only [LTS.MTr.cons_iff, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨r, htr, hmtr⟩
      have hr : p.1 = p.2 ∧ r = 4 := by
        rcases htr with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, hp, hr⟩
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact ⟨hp, hr⟩
      obtain ⟨rfl, htail⟩ := (ih.mp (hr.2 ▸ hmtr))
      exact ⟨rfl, hr.1, htail⟩
    · rintro ⟨rfl, hp, htail⟩
      exact ⟨4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hp, rfl⟩)))), ih.mpr ⟨rfl, htail⟩⟩

private theorem turnBitTrans_rel_iff (u v : List Bool) :
    turnBitTrans.rel u v ↔
      (u = [false] ∧ v = [false]) ∨
      (∃ b b' w, u = false :: b :: w ∧ v = true :: b' :: w) ∨
      (∃ b w, u = true :: b :: w ∧ v = false :: b :: w) := by
  rw [LengthPreservingTransducer.rel_iff]
  simp only [mem_language, Acceptor.Accepts]
  constructor
  · rintro ⟨hlen, s, hs, t, ht, hmtr⟩
    have hs0 : s = 0 := hs
    subst hs0
    cases u with
    | nil =>
      cases v with
      | nil =>
        have ht0 : t = 0 := (LTS.MTr.nil_iff _ _ _ |>.mp hmtr).symm
        subst ht0
        rcases ht with h1 | h4
        · exact absurd h1 (by decide)
        · exact absurd h4 (by decide)
      | cons _ _ => cases hlen
    | cons a u' =>
      cases v with
      | nil => cases hlen
      | cons a' v' =>
        have hlen' : u'.length = v'.length := Nat.succ.inj hlen
        obtain ⟨r, htr, hmtr'⟩ := LTS.MTr.cons_iff.mp hmtr
        rcases htr with ⟨-, hp, rfl⟩ | ⟨-, hp, rfl⟩ | ⟨-, hp, rfl⟩ |
          ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          cases u' with
          | nil =>
            cases v' with
            | nil => exact Or.inl ⟨rfl, rfl⟩
            | cons _ _ => cases hlen'
          | cons _ _ =>
            cases v' with
            | nil => cases hlen'
            | cons _ _ =>
              obtain ⟨_, htr1, -⟩ := LTS.MTr.cons_iff.mp hmtr'
              rcases htr1 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
                exact absurd h1 (by decide)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          cases u' with
          | nil =>
            cases v' with
            | nil =>
              have ht2 : t = 2 := (LTS.MTr.nil_iff _ _ _ |>.mp hmtr').symm
              subst ht2
              rcases ht with h1 | h4 <;> exact absurd (by assumption) (by decide)
            | cons _ _ => cases hlen'
          | cons b u'' =>
            cases v' with
            | nil => cases hlen'
            | cons b' v'' =>
              have hlen'' : u''.length = v''.length := Nat.succ.inj hlen'
              obtain ⟨r2, htr2, hmtr2⟩ := LTS.MTr.cons_iff.mp hmtr'
              have hr2 : r2 = 4 := by
                rcases htr2 with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨-, hr⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
                · exact absurd h2 (by decide)
                · exact absurd h2 (by decide)
                · exact absurd h2 (by decide)
                · exact hr
                · exact absurd h2 (by decide)
                · exact absurd h2 (by decide)
              subst hr2
              obtain ⟨-, hall⟩ := (turnBitTrans_mtr_four _ _).mp hmtr2
              have heq : u'' = v'' := List.ext_getElem hlen'' fun i hi1 hi2 ↦ by
                have hmem : (u''[i], v''[i]) ∈ List.zip u'' v'' := by
                  rw [List.mem_iff_getElem]
                  exact ⟨i, by rw [List.length_zip, hlen'', min_self]; exact hi2,
                    List.getElem_zip⟩
                exact hall _ hmem
              subst heq
              exact Or.inr (Or.inl ⟨b, b', u'', rfl, rfl⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          cases u' with
          | nil =>
            cases v' with
            | nil =>
              have ht3 : t = 3 := (LTS.MTr.nil_iff _ _ _ |>.mp hmtr').symm
              subst ht3
              rcases ht with h1 | h4 <;> exact absurd (by assumption) (by decide)
            | cons _ _ => cases hlen'
          | cons b u'' =>
            cases v' with
            | nil => cases hlen'
            | cons b' v'' =>
              have hlen'' : u''.length = v''.length := Nat.succ.inj hlen'
              obtain ⟨r2, htr2, hmtr2⟩ := LTS.MTr.cons_iff.mp hmtr'
              have hr2 : b = b' ∧ r2 = 4 := by
                rcases htr2 with ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨-, hbb, hr⟩ | ⟨h3, -⟩
                · exact absurd h3 (by decide)
                · exact absurd h3 (by decide)
                · exact absurd h3 (by decide)
                · exact absurd h3 (by decide)
                · exact ⟨hbb, hr⟩
                · exact absurd h3 (by decide)
              obtain ⟨rfl, rfl⟩ := hr2
              obtain ⟨-, hall⟩ := (turnBitTrans_mtr_four _ _).mp hmtr2
              have heq : u'' = v'' := List.ext_getElem hlen'' fun i hi1 hi2 ↦ by
                have hmem : (u''[i], v''[i]) ∈ List.zip u'' v'' := by
                  rw [List.mem_iff_getElem]
                  exact ⟨i, by rw [List.length_zip, hlen'', min_self]; exact hi2,
                    List.getElem_zip⟩
                exact hall _ hmem
              subst heq
              exact Or.inr (Or.inr ⟨b, u'', rfl, rfl⟩)
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨b, b', w, rfl, rfl⟩ | ⟨b, w, rfl, rfl⟩)
    · refine ⟨rfl, 0, rfl, 1, Or.inl rfl, .stepL (Or.inl ⟨rfl, rfl, rfl⟩) .refl⟩
    · refine ⟨rfl, 0, rfl, 4, Or.inr rfl, .stepL (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        (.stepL (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) ?_)⟩
      exact (turnBitTrans_mtr_four _ _).mpr ⟨rfl, fun p hp ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_zipWith]⟩
    · refine ⟨rfl, 0, rfl, 4, Or.inr rfl, .stepL (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        (.stepL (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) ?_)⟩
      exact (turnBitTrans_mtr_four _ _).mpr ⟨rfl, fun p hp ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_zipWith]⟩

/-- Concrete infinite parameterized two-player regular safety game over `Bool` with
$V_0 \uplus V_1 = \mathrm{Bool}^*$, infinite $V_0, V_1, I, B$, and regular maximal winning set
of minimal DFA size $4$. -/
def turnBitGame : RegularSafetyGame Bool (Fin 3) (Fin 3) (Fin 5) (Fin 4) (Fin 4) where
  arena :=
    { nfaV₀ := turnBitNfaV₀
      nfaV₁ := turnBitNfaV₁
      transEdge := turnBitTrans
      disjoint := by
        rw [Set.disjoint_left]
        intro w h₀ h₁
        obtain ⟨u, rfl⟩ := (mem_turnBitNfaV₀ w).mp (mem_langSet.mp h₀)
        rcases (mem_turnBitNfaV₁ _).mp (mem_langSet.mp h₁) with h | ⟨_, h⟩ <;> cases h
      edge_mem := by
        intro u v _
        have hall : ∀ x : List Bool,
            x ∈ langSet (language turnBitNfaV₀) ∪ langSet (language turnBitNfaV₁) := by
          intro x
          cases x with
          | nil => exact Or.inr (mem_langSet.mpr ((mem_turnBitNfaV₁ []).mpr (Or.inl rfl)))
          | cons b rest =>
            cases b with
            | false =>
              exact Or.inl (mem_langSet.mpr ((mem_turnBitNfaV₀ _).mpr ⟨rest, rfl⟩))
            | true =>
              exact Or.inr (mem_langSet.mpr ((mem_turnBitNfaV₁ _).mpr (Or.inr ⟨rest, rfl⟩)))
        exact ⟨hall u, hall v⟩ }
  nfaInit := turnBitNfaInit
  nfaBad := turnBitNfaBad
  init_subset := by
    intro w hw
    obtain ⟨u, rfl⟩ := (mem_turnBitNfaInit w).mp (mem_langSet.mp hw)
    exact Arena.V₀_subset_vertices _
      (by simp only [RegularArena.toArena_V₀, mem_langSet, mem_turnBitNfaV₀]
          exact ⟨false :: u, rfl⟩)
  bad_subset := by
    intro w hw
    obtain ⟨u, rfl⟩ := (mem_turnBitNfaBad w).mp (mem_langSet.mp hw)
    exact Arena.V₁_subset_vertices _
      (by simp only [RegularArena.toArena_V₁, mem_langSet, mem_turnBitNfaV₁]
          exact Or.inr ⟨true :: u, rfl⟩)

private theorem turnBitGame_vertices_univ :
    turnBitGame.toSafetyGame.arena.vertices = Set.univ := by
  ext w
  simp only [Set.mem_univ, iff_true]
  rw [Arena.mem_vertices]
  simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₀,
    RegularArena.toArena_V₁, mem_langSet]
  cases w with
  | nil => exact Or.inr ((mem_turnBitNfaV₁ []).mpr (Or.inl rfl))
  | cons b rest =>
    cases b with
    | false => exact Or.inl ((mem_turnBitNfaV₀ _).mpr ⟨rest, rfl⟩)
    | true => exact Or.inr ((mem_turnBitNfaV₁ _).mpr (Or.inr ⟨rest, rfl⟩))

private theorem turnBitGame_maxSafeRegion :
    turnBitGame.toSafetyGame.maxSafeRegion = (langSet (language turnBitNfaBad))ᶜ := by
  apply Set.Subset.antisymm
  · intro w hw hb
    have hmem : w ∈ turnBitGame.toSafetyGame.bad ∩ turnBitGame.toSafetyGame.maxSafeRegion :=
      ⟨by rw [RegularSafetyGame.toSafetyGame_bad]; exact hb, hw⟩
    rw [turnBitGame.toSafetyGame.maxSafeRegion_bad_inter_eq_empty] at hmem
    exact hmem
  · apply turnBitGame.toSafetyGame.subset_maxSafeRegion
    intro w hw
    rw [SafetyGame.mem_cpre₀_iff, turnBitGame_vertices_univ]
    refine ⟨trivial, by rw [RegularSafetyGame.toSafetyGame_bad]; exact hw, ?_, ?_⟩
    · intro hv₀
      simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₀, mem_langSet] at hv₀
      obtain ⟨rest, rfl⟩ := (mem_turnBitNfaV₀ w).mp hv₀
      cases rest with
      | nil =>
        have hedge : turnBitGame.toSafetyGame.arena.edge [false] [false] := by
          simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_edge]
          exact (turnBitTrans_rel_iff _ _).mpr (Or.inl ⟨rfl, rfl⟩)
        refine ⟨[false], mem_relImage_singleton.mpr hedge, ?_⟩
        intro hb
        obtain ⟨_, heq⟩ := (mem_turnBitNfaBad _).mp (mem_langSet.mp hb)
        cases heq
      | cons b u =>
        have hedge : turnBitGame.toSafetyGame.arena.edge (false :: b :: u) (true :: false :: u) :=
          by
            simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_edge]
            exact (turnBitTrans_rel_iff _ _).mpr (Or.inr (Or.inl ⟨b, false, u, rfl, rfl⟩))
        refine ⟨true :: false :: u, mem_relImage_singleton.mpr hedge, ?_⟩
        intro hb
        obtain ⟨_, heq⟩ := (mem_turnBitNfaBad _).mp (mem_langSet.mp hb)
        cases heq
    · intro hv₁ v hvu
      simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₁, mem_langSet] at hv₁
      have hedge₀ : turnBitGame.toSafetyGame.arena.edge w v := mem_relImage_singleton.mp hvu
      simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_edge] at hedge₀
      have hedge := (turnBitTrans_rel_iff w v).mp hedge₀
      rcases hedge with ⟨rfl, rfl⟩ | ⟨b, b', u, rfl, rfl⟩ | ⟨b, u, rfl, rfl⟩
      · rcases (mem_turnBitNfaV₁ [false]).mp hv₁ with h | ⟨_, h⟩ <;> cases h
      · rcases (mem_turnBitNfaV₁ _).mp hv₁ with h | ⟨_, h⟩ <;> cases h
      · intro hb
        obtain ⟨_, heq⟩ := (mem_turnBitNfaBad _).mp (mem_langSet.mp hb)
        cases heq

private def turnBitSafeDFA : DA.FinAcc (Fin 4) Bool where
  tr q a := twoBitStep true true q a
  start := 0
  accept := {0, 1, 3}

private theorem turnBitSafeDFA_language :
    language turnBitSafeDFA = (language turnBitNfaBad)ᶜ := by
  ext w
  change turnBitSafeDFA.mtr 0 w ∈ ({0, 1, 3} : Set (Fin 4)) ↔
    ¬ w ∈ language turnBitNfaBad
  rw [mem_turnBitNfaBad]
  have hmtr : turnBitSafeDFA.mtr 0 w = w.foldl (twoBitStep true true) 0 := rfl
  rw [hmtr]
  cases w with
  | nil => simp
  | cons a rest =>
    cases a with
    | false =>
      simp [twoBitStep, twoBitStep_foldl_three]
    | true =>
      cases rest with
      | nil => simp [twoBitStep]
      | cons b u =>
        cases b with
        | false => simp [twoBitStep, twoBitStep_foldl_three]
        | true => simp [twoBitStep, twoBitStep_foldl_two]

/-- **Joint non-vacuity witness** for Theorem 1, Proposition 1, and Theorem 2:
`turnBitGame` is a genuine infinite parameterized two-player regular safety game over `Bool`
with nonempty $V_0, V_1, I, B$, $V_0 \uplus V_1 = \mathrm{Bool}^*$, unique regular maximal
winning set $W$ whose minimal DFA has exactly $4$ states, and `lstar` with literal Algorithm 1
terminates in at most $4$ equivalence queries with a genuine winning set and winning strategy. -/
theorem nonvacuity_parameterized_safety_game :
    turnBitGame.toSafetyGame.arena.V₀.Nonempty ∧
    turnBitGame.toSafetyGame.arena.V₁.Nonempty ∧
    turnBitGame.toSafetyGame.init.Nonempty ∧
    turnBitGame.toSafetyGame.bad.Nonempty ∧
    turnBitGame.toSafetyGame.arena.vertices = Set.univ ∧
    ∃ W,
      turnBitGame.toSafetyGame.IsMaximalWinningSet W ∧
      Language.IsRegular (setLang W) ∧
      Nat.card (setLang W).NerodeQuotient = 4 := by
  refine ⟨⟨[false], by
      simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₀, mem_langSet]
      exact (mem_turnBitNfaV₀ _).mpr ⟨[], rfl⟩⟩,
    ⟨[], by
      simp only [RegularSafetyGame.toSafetyGame_arena, RegularArena.toArena_V₁, mem_langSet]
      exact (mem_turnBitNfaV₁ _).mpr (Or.inl rfl)⟩,
    ⟨[false, false], by
      simp only [RegularSafetyGame.toSafetyGame_init, mem_langSet]
      exact (mem_turnBitNfaInit _).mpr ⟨[], rfl⟩⟩,
    ⟨[true, true], by
      simp only [RegularSafetyGame.toSafetyGame_bad, mem_langSet]
      exact (mem_turnBitNfaBad _).mpr ⟨[], rfl⟩⟩,
    turnBitGame_vertices_univ, ?_⟩
  let W : Set (List Bool) := (langSet (language turnBitNfaBad))ᶜ
  have hmax : turnBitGame.toSafetyGame.IsMaximalWinningSet W := by
    rw [turnBitGame.toSafetyGame.isMaximalWinningSet_iff_eq_maxSafeRegion,
      turnBitGame_maxSafeRegion]
    refine ⟨?_, rfl⟩
    intro w hw hb
    simp only [RegularSafetyGame.toSafetyGame_init, mem_langSet] at hw
    obtain ⟨_, h1⟩ := (mem_turnBitNfaInit w).mp hw
    obtain ⟨_, h2⟩ := (mem_turnBitNfaBad w).mp (mem_langSet.mp hb)
    rw [h1] at h2
    cases h2
  have hlangW : setLang W = language turnBitSafeDFA := by
    rw [turnBitSafeDFA_language]
    ext w
    simp only [W, mem_setLang, Set.mem_compl_iff, mem_langSet]
    rfl
  have hreg : Language.IsRegular (setLang W) := by
    rw [hlangW]
    exact Cslib.Language.IsRegular.iff_dfa.mpr ⟨Fin 4, inferInstance, turnBitSafeDFA, rfl⟩
  have hle : Nat.card (setLang W).NerodeQuotient ≤ 4 := by
    rw [hlangW]
    have hmin := Language.dfa_num_state_min (M := turnBitSafeDFA)
    simpa using hmin
  have hge : 4 ≤ Nat.card (setLang W).NerodeQuotient := by
    let rep : Fin 4 → List Bool
      | 0 => []
      | 1 => [true]
      | 2 => [false]
      | 3 => [true, true]
    let f : Fin 4 → (setLang W).NerodeQuotient :=
      fun i ↦ Quotient.mk (setLang W).NerodeCongruence.eq (rep i)
    have hmemW : ∀ w : List Bool, w ∈ setLang W ↔ ¬ ∃ u, w = true :: true :: u := by
      intro w
      rw [mem_setLang]
      change w ∉ langSet (language turnBitNfaBad) ↔ _
      rw [mem_langSet, mem_turnBitNfaBad]
    have hinj : Function.Injective f := by
      intro i j hij
      have hrel : (setLang W).NerodeCongruence.r (rep i) (rep j) := Quotient.exact hij
      fin_cases i <;> fin_cases j <;> try rfl
      · exfalso; have h := hrel [true]; simp [rep, hmemW] at h
      · exfalso; have h := hrel [true, true]; simp [rep, hmemW] at h
      · exfalso; have h := hrel []; simp [rep, hmemW] at h
      · exfalso; have h := hrel [true]; simp [rep, hmemW] at h
      · exfalso; have h := hrel [true]; simp [rep, hmemW] at h
      · exfalso; have h := hrel []; simp [rep, hmemW] at h
      · exfalso; have h := hrel [true, true]; simp [rep, hmemW] at h
      · exfalso; have h := hrel [true]; simp [rep, hmemW] at h
      · exfalso; have h := hrel []; simp [rep, hmemW] at h
      · exfalso; have h := hrel []; simp [rep, hmemW] at h
      · exfalso; have h := hrel []; simp [rep, hmemW] at h
      · exfalso; have h := hrel []; simp [rep, hmemW] at h
    have : Finite (setLang W).NerodeQuotient :=
      Language.IsRegular.iff_finite_nerodeQuotient.mp hreg
    have : Fintype (setLang W).NerodeQuotient := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective f hinj
  exact ⟨W, hmax, hreg, le_antisymm hle hge⟩

end NonVacuity

end Papers.arxiv_2009_13459
