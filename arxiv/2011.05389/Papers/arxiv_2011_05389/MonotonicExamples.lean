module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Fisman, Hadar Frenkel, Sandra Zilles,
   "On the Complexity of Symbolic Finite-State Automata", arXiv:2011.05389,
   https://arxiv.org/abs/2011.05389. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2011_05389.Monotonic
import Mathlib.Tactic.Linarith

/-!
# Concrete Monotonic Algebras and Worked Examples

This module formalizes the concrete monotonic Boolean algebras and worked examples from
`arXiv:2011.05389`:

- `natIntervalAlgebra` (`ℕ`, endpoints `WithTop ℕ`, Example 3, `main.tex:290`).
- `intIntervalAlgebra` (`ℤ`, endpoints `WithBot (WithTop ℤ)`, Example 1, `main.tex:174-179`).
- `realIntervalAlgebra` (`ℝ`, endpoints `EReal`, §3, `main.tex:255`).
- The canonical-representation example (`main.tex:617-619`) over both `ℕ` and `ℤ`.
- Example 3 / Figure 1 (`exampleSFA`, `main.tex:257-293`): exact language characterization plus
  proofs that `exampleSFA` is neat, normalized, deterministic, complete, and feasible.
-/

public section

namespace Papers.arxiv_2011_05389

/-! ### Concrete Monotonic Algebras: `ℕ`, `ℤ` (Example 1), and `ℝ` (§3) -/

/-- The natural-number interval algebra `A_ℕ` with domain `ℕ` and endpoints `WithTop ℕ`
(Example 3, `main.tex:290`). -/
def natIntervalAlgebra : MonotonicAlgebra ℕ (WithTop ℕ) where
  emb n := (n : WithTop ℕ)
  emb_injective := WithTop.coe_injective
  emb_lt_top n := WithTop.coe_lt_top n
  exists_mem_Ico a b hab := by
    cases a with
    | top => exact absurd hab (not_lt.mpr le_top)
    | coe n => exact ⟨n, le_rfl, hab⟩

@[simp] theorem natIntervalAlgebra_emb (n : ℕ) :
    natIntervalAlgebra.emb n = (n : WithTop ℕ) := by rfl

/-- The integer interval algebra with domain `ℤ` and endpoints `WithBot (WithTop ℤ)`
(Example 1, `main.tex:174-179`). -/
def intIntervalAlgebra : MonotonicAlgebra ℤ (WithBot (WithTop ℤ)) where
  emb z := ((z : WithTop ℤ) : WithBot (WithTop ℤ))
  emb_injective _ _ h := WithTop.coe_injective (WithBot.coe_injective h)
  emb_lt_top z := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top z)
  exists_mem_Ico a b hab := by
    cases a with
    | bot =>
      cases b with
      | bot => exact absurd hab (lt_irrefl _)
      | coe b' =>
        cases b' with
        | top => exact ⟨0, bot_le, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 0)⟩
        | coe m =>
          refine ⟨m - 1, bot_le, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr ?_)⟩
          omega
    | coe a' =>
      cases a' with
      | top => exact absurd hab (not_lt.mpr le_top)
      | coe n => exact ⟨n, le_rfl, hab⟩

/-- The real interval algebra with domain `ℝ` and endpoints `EReal` (§3, `main.tex:255`). -/
noncomputable def realIntervalAlgebra : MonotonicAlgebra ℝ EReal where
  emb r := (r : EReal)
  emb_injective := EReal.coe_injective
  emb_lt_top r := EReal.coe_lt_top r
  exists_mem_Ico a b hab := by
    cases a using EReal.rec with
    | bot =>
      cases b using EReal.rec with
      | bot => exact absurd hab (lt_irrefl _)
      | coe r =>
        refine ⟨r - 1, bot_le, EReal.coe_lt_coe_iff.mpr ?_⟩
        linarith
      | top => exact ⟨0, bot_le, EReal.coe_lt_top 0⟩
    | coe r => exact ⟨r, le_rfl, hab⟩
    | top => exact absurd hab (not_lt.mpr le_top)

/-! ### Canonical Representation Example (`main.tex:617-619`) -/

/-- Example (`main.tex:617-619`): over the natural-number interval algebra, the canonical
representation of `[0, 100) ∧ ([50, 150) ∨ [20, 40))` is `[20, 40) ∨ [50, 100)`. -/
theorem canonical_example_nat :
    let mkN (n : ℕ) : WithTop ℕ := (n : WithTop ℕ)
    let i0_100 : IntervalAtom (WithTop ℕ) := ⟨mkN 0, mkN 100, by decide⟩
    let i50_150 : IntervalAtom (WithTop ℕ) := ⟨mkN 50, mkN 150, by decide⟩
    let i20_40 : IntervalAtom (WithTop ℕ) := ⟨mkN 20, mkN 40, by decide⟩
    let i50_100 : IntervalAtom (WithTop ℕ) := ⟨mkN 50, mkN 100, by decide⟩
    let ψ : BoolFormula (IntervalAtom (WithTop ℕ)) :=
      .and (.atom i0_100) (.or (.atom i50_150) (.atom i20_40))
    canonicalFormula ψ = .or (.atom i20_40) (.atom i50_100) := by
  intro mkN i0_100 i50_150 i20_40 i50_100 ψ
  have hcan : IsCanonicalIntervals [i20_40, i50_100] := by
    rw [isCanonicalIntervals_cons_iff]
    refine ⟨?_, isCanonicalIntervals_singleton _⟩
    intro J hJ
    simp only [List.mem_singleton] at hJ
    subst hJ
    decide
  have hden : denoteIntervals natIntervalAlgebra (toCanonicalIntervals ψ) =
      denoteIntervals natIntervalAlgebra [i20_40, i50_100] := by
    rw [denoteIntervals_toCanonicalIntervals]
    ext d
    simp only [ψ, BoolFormula.denote_and, BoolFormula.denote_or, BoolFormula.denote_atom,
      Set.mem_inter_iff, Set.mem_union, mem_denoteIntervals, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, MonotonicAlgebra.mem_intervalDenote,
      natIntervalAlgebra_emb, mkN, i0_100, i50_150, i20_40, i50_100,
      Nat.cast_le, Nat.cast_lt]
    omega
  have hlist : toCanonicalIntervals ψ = [i20_40, i50_100] :=
    canonicalIntervals_unique natIntervalAlgebra (isCanonicalIntervals_toCanonicalIntervals ψ)
      hcan hden
  rw [canonicalFormula_eq_disjList, hlist]
  rfl

/-- Example (`main.tex:617-619`) over the integer interval algebra: the canonical representation
of `[0, 100) ∧ ([50, 150) ∨ [20, 40))` is `[20, 40) ∨ [50, 100)`. -/
theorem canonical_example_int :
    let mkZ (z : ℤ) : WithBot (WithTop ℤ) := ((z : WithTop ℤ) : WithBot (WithTop ℤ))
    let i0_100 : IntervalAtom (WithBot (WithTop ℤ)) := ⟨mkZ 0, mkZ 100, by decide⟩
    let i50_150 : IntervalAtom (WithBot (WithTop ℤ)) := ⟨mkZ 50, mkZ 150, by decide⟩
    let i20_40 : IntervalAtom (WithBot (WithTop ℤ)) := ⟨mkZ 20, mkZ 40, by decide⟩
    let i50_100 : IntervalAtom (WithBot (WithTop ℤ)) := ⟨mkZ 50, mkZ 100, by decide⟩
    let ψ : BoolFormula (IntervalAtom (WithBot (WithTop ℤ))) :=
      .and (.atom i0_100) (.or (.atom i50_150) (.atom i20_40))
    canonicalFormula ψ = .or (.atom i20_40) (.atom i50_100) := by
  intro mkZ i0_100 i50_150 i20_40 i50_100 ψ
  have hcan : IsCanonicalIntervals [i20_40, i50_100] := by
    rw [isCanonicalIntervals_cons_iff]
    refine ⟨?_, isCanonicalIntervals_singleton _⟩
    intro J hJ
    simp only [List.mem_singleton] at hJ
    subst hJ
    decide
  have hden : denoteIntervals intIntervalAlgebra (toCanonicalIntervals ψ) =
      denoteIntervals intIntervalAlgebra [i20_40, i50_100] := by
    rw [denoteIntervals_toCanonicalIntervals]
    ext d
    simp only [ψ, BoolFormula.denote_and, BoolFormula.denote_or, BoolFormula.denote_atom,
      Set.mem_inter_iff, Set.mem_union, mem_denoteIntervals, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, MonotonicAlgebra.mem_intervalDenote,
      intIntervalAlgebra, mkZ, i0_100, i50_150, i20_40, i50_100,
      WithBot.coe_le_coe, WithBot.coe_lt_coe, WithTop.coe_le_coe, WithTop.coe_lt_coe]
    omega
  have hlist : toCanonicalIntervals ψ = [i20_40, i50_100] :=
    canonicalIntervals_unique intIntervalAlgebra (isCanonicalIntervals_toCanonicalIntervals ψ)
      hcan hden
  rw [canonicalFormula_eq_disjList, hlist]
  rfl

/-! ### Example 3 & Figure 1 (`ex:SFA`, `main.tex:257-293`) -/

/-- State type `{q₀, q₁}` for Example 3 (`fig:SFA`, `main.tex:257-283`). -/
inductive ExSFAState where
  /-- Initial non-accepting state `q₀`. -/
  | q0
  /-- Accepting state `q₁`. -/
  | q1
  deriving DecidableEq

instance : Fintype ExSFAState where
  elems := {.q0, .q1}
  complete q := by cases q <;> simp

/-- Interval `[0, 100)` in `WithTop ℕ`. -/
def exInt0_100 : IntervalAtom (WithTop ℕ) :=
  ⟨((0 : ℕ) : WithTop ℕ), ((100 : ℕ) : WithTop ℕ), WithTop.coe_lt_coe.mpr (by omega)⟩

/-- Interval `[100, ∞)` in `WithTop ℕ`. -/
def exInt100_inf : IntervalAtom (WithTop ℕ) :=
  ⟨((100 : ℕ) : WithTop ℕ), ⊤, WithTop.coe_lt_top 100⟩

/-- Interval `[0, 200)` in `WithTop ℕ`. -/
def exInt0_200 : IntervalAtom (WithTop ℕ) :=
  ⟨((0 : ℕ) : WithTop ℕ), ((200 : ℕ) : WithTop ℕ), WithTop.coe_lt_coe.mpr (by omega)⟩

/-- Interval `[200, ∞)` in `WithTop ℕ`. -/
def exInt200_inf : IntervalAtom (WithTop ℕ) :=
  ⟨((200 : ℕ) : WithTop ℕ), ⊤, WithTop.coe_lt_top 200⟩

/-- The SFA `M` of Example 3 / Figure 1 (`main.tex:257-293`) over `natIntervalAlgebra`. -/
def exampleSFA : SFA natIntervalAlgebra.toEBA ExSFAState where
  start := .q0
  transitions :=
    { ⟨.q0, .atom exInt0_100, .q1⟩,
      ⟨.q0, .atom exInt100_inf, .q0⟩,
      ⟨.q1, .atom exInt0_200, .q1⟩,
      ⟨.q1, .atom exInt200_inf, .q0⟩ }
  accept := {.q1}

/-- Helper: exact transition behavior of `exampleSFA` on one letter. -/
private theorem exampleSFA_step_iff (q q' : ExSFAState) (d : ℕ) :
    (∃ ψ, ⟨q, ψ, q'⟩ ∈ exampleSFA.transitions ∧ d ∈ natIntervalAlgebra.toEBA.denote ψ) ↔
      (q = .q0 ∧ q' = .q1 ∧ d < 100) ∨
      (q = .q0 ∧ q' = .q0 ∧ 100 ≤ d) ∨
      (q = .q1 ∧ q' = .q1 ∧ d < 200) ∨
      (q = .q1 ∧ q' = .q0 ∧ 200 ≤ d) := by
  simp only [exampleSFA, Finset.mem_insert, Finset.mem_singleton, Transition.ext_iff,
    MonotonicAlgebra.toEBA_denote]
  constructor
  · rintro ⟨ψ, (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩), hd⟩
    · simp only [BoolFormula.denote_atom, MonotonicAlgebra.mem_intervalDenote,
        natIntervalAlgebra_emb, exInt0_100] at hd
      exact Or.inl ⟨rfl, rfl, WithTop.coe_lt_coe.mp hd.2⟩
    · simp only [BoolFormula.denote_atom, MonotonicAlgebra.mem_intervalDenote,
        natIntervalAlgebra_emb, exInt100_inf] at hd
      exact Or.inr (Or.inl ⟨rfl, rfl, WithTop.coe_le_coe.mp hd.1⟩)
    · simp only [BoolFormula.denote_atom, MonotonicAlgebra.mem_intervalDenote,
        natIntervalAlgebra_emb, exInt0_200] at hd
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, WithTop.coe_lt_coe.mp hd.2⟩))
    · simp only [BoolFormula.denote_atom, MonotonicAlgebra.mem_intervalDenote,
        natIntervalAlgebra_emb, exInt200_inf] at hd
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, WithTop.coe_le_coe.mp hd.1⟩))
  · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
    · refine ⟨.atom exInt0_100, Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
      simp only [BoolFormula.denote_atom, MonotonicAlgebra.mem_intervalDenote,
        natIntervalAlgebra_emb, exInt0_100]
      exact ⟨WithTop.coe_le_coe.mpr (Nat.zero_le d), WithTop.coe_lt_coe.mpr h⟩
    · refine ⟨.atom exInt100_inf, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩
      simp only [BoolFormula.denote_atom, MonotonicAlgebra.mem_intervalDenote,
        natIntervalAlgebra_emb, exInt100_inf]
      exact ⟨WithTop.coe_le_coe.mpr h, WithTop.coe_lt_top d⟩
    · refine ⟨.atom exInt0_200, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), ?_⟩
      simp only [BoolFormula.denote_atom, MonotonicAlgebra.mem_intervalDenote,
        natIntervalAlgebra_emb, exInt0_200]
      exact ⟨WithTop.coe_le_coe.mpr (Nat.zero_le d), WithTop.coe_lt_coe.mpr h⟩
    · refine ⟨.atom exInt200_inf, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), ?_⟩
      simp only [BoolFormula.denote_atom, MonotonicAlgebra.mem_intervalDenote,
        natIntervalAlgebra_emb, exInt200_inf]
      exact ⟨WithTop.coe_le_coe.mpr h, WithTop.coe_lt_top d⟩

/-- Example 3 (`ex:SFA`, `main.tex:292`): `exampleSFA` is neat. -/
theorem exampleSFA_isNeat : exampleSFA.IsNeat := by
  rw [SFA.isNeat_iff]
  intro t ht
  simp only [exampleSFA, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> exact .atomic (.atom _)

/-- Example 3 (`ex:SFA`, `main.tex:292`): `exampleSFA` is normalized. -/
theorem exampleSFA_isNormalized : exampleSFA.IsNormalized := by
  rw [SFA.isNormalized_iff]
  intro t₁ ht₁ t₂ ht₂ hsrc hdst
  simp only [exampleSFA, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
  rcases ht₁ with rfl | rfl | rfl | rfl <;>
    rcases ht₂ with rfl | rfl | rfl | rfl <;>
    simp_all

/-- Example 3 (`ex:SFA`, `main.tex:292`): `exampleSFA` is deterministic. -/
theorem exampleSFA_isDeterministic : exampleSFA.IsDeterministic := by
  rw [SFA.isDeterministic_iff]
  intro t₁ ht₁ t₂ ht₂ hsrc d hd₁ hd₂
  simp only [exampleSFA, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
  rcases ht₁ with rfl | rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact ExSFAState.noConfusion hsrc
    | (simp only [MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom,
        MonotonicAlgebra.mem_intervalDenote, natIntervalAlgebra_emb,
        exInt0_100, exInt100_inf, exInt0_200, exInt200_inf] at hd₁ hd₂
       have h1 := WithTop.coe_le_coe.mp hd₁.1
       have h2 := WithTop.coe_le_coe.mp hd₂.1
       first
         | (have h3 := WithTop.coe_lt_coe.mp hd₁.2; omega)
         | (have h3 := WithTop.coe_lt_coe.mp hd₂.2; omega))

/-- Example 3 (`ex:SFA`, `main.tex:292`): `exampleSFA` is complete. -/
theorem exampleSFA_isComplete : exampleSFA.IsComplete := by
  rw [SFA.isComplete_iff]
  intro q d
  cases q with
  | q0 =>
    by_cases h : d < 100
    · obtain ⟨ψ, ht, hd⟩ := (exampleSFA_step_iff .q0 .q1 d).mpr (Or.inl ⟨rfl, rfl, h⟩)
      exact ⟨⟨.q0, ψ, .q1⟩, ht, rfl, hd⟩
    · obtain ⟨ψ, ht, hd⟩ :=
        (exampleSFA_step_iff .q0 .q0 d).mpr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
      exact ⟨⟨.q0, ψ, .q0⟩, ht, rfl, hd⟩
  | q1 =>
    by_cases h : d < 200
    · obtain ⟨ψ, ht, hd⟩ :=
        (exampleSFA_step_iff .q1 .q1 d).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩)))
      exact ⟨⟨.q1, ψ, .q1⟩, ht, rfl, hd⟩
    · obtain ⟨ψ, ht, hd⟩ :=
        (exampleSFA_step_iff .q1 .q0 d).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)))
      exact ⟨⟨.q1, ψ, .q0⟩, ht, rfl, hd⟩

/-- Example 3 (`ex:SFA`): `exampleSFA` is feasible. -/
theorem exampleSFA_isFeasible : exampleSFA.IsFeasible := by
  rw [SFA.isFeasible_iff]
  intro t ht
  simp only [exampleSFA, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · simpa using natIntervalAlgebra.intervalDenote_nonempty exInt0_100
  · simpa using natIntervalAlgebra.intervalDenote_nonempty exInt100_inf
  · simpa using natIntervalAlgebra.intervalDenote_nonempty exInt0_200
  · simpa using natIntervalAlgebra.intervalDenote_nonempty exInt200_inf

/-- Example 3 (`ex:SFA`, `main.tex:290-291`): exact language characterization of `exampleSFA`:
a word `w ∈ ℕ*` is accepted iff `w = w₁ ++ [d] ++ w₂` with `d < 100` and all elements of `w₂`
strictly smaller than `200`. -/
theorem mem_language_exampleSFA_iff (w : List ℕ) :
    w ∈ exampleSFA.language ↔
      ∃ (w₁ : List ℕ) (d : ℕ) (w₂ : List ℕ),
        w = w₁ ++ [d] ++ w₂ ∧ d < 100 ∧ ∀ x ∈ w₂, x < 200 := by
  have hstay : ∀ (w₂ : List ℕ), (∀ x ∈ w₂, x < 200) → exampleSFA.RunFrom .q1 w₂ .q1 := by
    intro w₂ hw₂
    induction w₂ with
    | nil => exact .nil ExSFAState.q1
    | cons x rest ih =>
      obtain ⟨ψ, ht, hd⟩ :=
        (exampleSFA_step_iff .q1 .q1 x).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hw₂ x (by simp)⟩)))
      exact .cons ht hd (ih (fun y hy ↦ hw₂ y (List.mem_cons_of_mem x hy)))
  have hrun_q0 : ∀ (u : List ℕ), exampleSFA.RunFrom .q0 u .q1 →
      ∃ (w₁ : List ℕ) (d : ℕ) (w₂ : List ℕ),
        u = w₁ ++ [d] ++ w₂ ∧ d < 100 ∧ ∀ x ∈ w₂, x < 200 := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro hrun
      cases hrun
    | append_singleton init a ih =>
      intro hrun
      obtain ⟨qMid, hinit, hstep⟩ := SFA.runFrom_append_iff.mp hrun
      cases hstep with
      | cons ht hd hnil =>
        cases hnil
        have htr := (exampleSFA_step_iff qMid .q1 a).mp ⟨_, ht, hd⟩
        rcases htr with ⟨rfl, _, ha⟩ | ⟨_, hne, _⟩ | ⟨rfl, _, ha⟩ | ⟨_, hne, _⟩
        · exact ⟨init, a, [], by simp, ha, by simp⟩
        · exact ExSFAState.noConfusion hne
        · obtain ⟨w₁, d, w₂, rfl, hd100, hw₂⟩ := ih hinit
          refine ⟨w₁, d, w₂ ++ [a], by simp [List.append_assoc], hd100, ?_⟩
          intro x hx
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hw₂ x hx'
          · simp only [List.mem_singleton] at hx'
            subst hx'
            exact ha
        · exact ExSFAState.noConfusion hne
  constructor
  · intro hmem
    obtain ⟨q, hq, hrun⟩ := (SFA.mem_language_iff exampleSFA w).mp hmem
    simp only [exampleSFA, Finset.mem_singleton] at hq
    subst hq
    exact hrun_q0 w hrun
  · rintro ⟨w₁, d, w₂, rfl, hd100, hw₂⟩
    refine (SFA.mem_language_iff exampleSFA _).mpr ⟨.q1, by simp [exampleSFA], ?_⟩
    obtain ⟨qMid, hrun1⟩ := SFA.exists_runFrom_of_complete exampleSFA_isComplete .q0 w₁
    have hstep : exampleSFA.RunFrom qMid [d] .q1 := by
      cases qMid with
      | q0 =>
        obtain ⟨ψ, ht, hd⟩ := (exampleSFA_step_iff .q0 .q1 d).mpr (Or.inl ⟨rfl, rfl, hd100⟩)
        exact .cons ht hd (.nil ExSFAState.q1)
      | q1 =>
        obtain ⟨ψ, ht, hd⟩ :=
          (exampleSFA_step_iff .q1 .q1 d).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))
        exact .cons ht hd (.nil ExSFAState.q1)
    exact (hrun1.append hstep).append (hstay w₂ hw₂)

end Papers.arxiv_2011_05389
