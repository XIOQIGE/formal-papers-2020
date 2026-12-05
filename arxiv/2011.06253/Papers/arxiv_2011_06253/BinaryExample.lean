module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Precise estimation on the
   order of local testability of deterministic finite automaton", arXiv:2011.06253,
   https://arxiv.org/abs/2011.06253. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06253.BetaBounds
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quadratic Lower Bound over a Binary Alphabet (Section 7)

This module formalizes Section 7 of A. N. Trahtman, *"Precise estimation on the order of local
testability of deterministic finite automaton"* (`arXiv:2011.06253`, LNCS 1436, 1998):

* `BinaryState n` (`Fintype.card = 5 * n + 8`) and `binaryAutomaton n` over `Bool` (`false = a`,
  `true = b`, `Fintype.card Bool = 2`) (`main.tex:931-986`).
* `lemma_7_1` (**Lemma 7.1**, `main.tex:988-992`): `binaryAutomaton n` (`n ≥ 1`) is strongly
  connected (and `binaryAutomaton_isReduced` proves it is reduced).
* `lemma_7_2` (**Lemma 7.2**, `main.tex:994-1062`): `binaryAutomaton n` (`n ≥ 1`) is locally
  testable (via an explicit single-step strictly increasing potential on `ΓΓ`).
* `lemma_7_3` (**Lemma 7.3**, `main.tex:1064-1084`): `ΓΓ` of `binaryAutomaton n` (`n ≥ 1`)
  contains an `SCC`-restricted path of length `2 * n^2 + 4 * n - 6`.
* `theorem_7_4` (**Theorem 7.4**, `main.tex:1086-1100`): the binary family `binaryAutomaton n`
  (`5n + 8` states) has exact order of local testability `K(n) = Θ((5n + 8)^2)` (specifically
  `2n^2 + 4n - 4 ≤ K(n) ≤ ((5n + 8)^2 - (5n + 8)) / 2 + 1`), disproving the `O(N^{1.5})`
  conjecture of Kim–McNaughton–McCloskey (`main.tex:112-116`).
-/

public section

namespace Papers.arxiv_2011_06253

/-! ## Binary Automaton `M` (`5n + 8` States, `main.tex:931-986`) -/

/-- The `5n + 8` states of Trahtman's binary locally testable automaton `M` (`main.tex:936-982`):
* `mid i` (`0 ≤ i ≤ 2n + 1`): middle line `p, p a, ..., p a^{2n+1}` (`2n + 2` states),
* `top i` (`0 ≤ i ≤ n + 2`): top line with `top 3 = r` and `top (3 + j) = r a^j` (`n + 3` states),
* `bot i` (`0 ≤ i ≤ n + 1`): bottom line `q, q a, ..., q a^{n+1}` (`n + 2` states),
* `upMid`: intermediate node on `p a^{2n+1} --b--> upMid --b--> top 0` (`1` state),
* `downMid k` (`0 ≤ k < n`): intermediate node on `p a^{n+1+k} --b--> downMid k --b--> q a^{n-1-k}`
  (`n` states). -/
inductive BinaryState (n : ℕ) where
  | mid (i : Fin (2 * n + 2))
  | top (i : Fin (n + 3))
  | bot (i : Fin (n + 2))
  | upMid
  | downMid (k : Fin n)
  deriving DecidableEq

/-- Explicit equivalence exhibiting `BinaryState n` as a finite sum of `5n + 8` elements. -/
def binaryStateEquiv (n : ℕ) :
    BinaryState n ≃ (Fin (2 * n + 2) ⊕ Fin (n + 3) ⊕ Fin (n + 2) ⊕ Unit ⊕ Fin n) where
  toFun
    | .mid i => Sum.inl i
    | .top i => Sum.inr (Sum.inl i)
    | .bot i => Sum.inr (Sum.inr (Sum.inl i))
    | .upMid => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .downMid k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
  invFun
    | Sum.inl i => .mid i
    | Sum.inr (Sum.inl i) => .top i
    | Sum.inr (Sum.inr (Sum.inl i)) => .bot i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .upMid
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => .downMid k
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | i | i | u | k
    · rfl
    · rfl
    · rfl
    · cases u; rfl
    · rfl

instance instFintypeBinaryState (n : ℕ) : Fintype (BinaryState n) :=
  Fintype.ofEquiv _ (binaryStateEquiv n).symm

/-- `BinaryState n` has cardinality `5 * n + 8` (`main.tex:1092`). -/
theorem binaryState_card (n : ℕ) : Fintype.card (BinaryState n) = 5 * n + 8 := by
  rw [Fintype.card_congr (binaryStateEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Trahtman's binary partial DFA `M` (`main.tex:936-982`), over `Bool` (`false = a`,
`true = b`). -/
def binaryAutomaton (n : ℕ) : PartialDFA Bool (BinaryState n) where
  step s σ :=
    match σ with
    | false =>
      match s with
      | .mid i => if h : i.val + 1 < 2 * n + 2 then some (.mid ⟨i.val + 1, h⟩) else none
      | .top i => if h : i.val + 1 < n + 3 then some (.top ⟨i.val + 1, h⟩) else none
      | .bot i => if h : i.val + 1 < n + 2 then some (.bot ⟨i.val + 1, h⟩) else none
      | .upMid => none
      | .downMid _ => none
    | true =>
      match s with
      | .mid i =>
        if h2 : i.val = 2 * n + 1 then some .upMid
        else if h : n + 1 ≤ i.val then
          some (.downMid ⟨i.val - (n + 1), by have := i.isLt; omega⟩)
        else none
      | .upMid => some (.top ⟨0, by omega⟩)
      | .downMid k => some (.bot ⟨n - 1 - k.val, by omega⟩)
      | .top i => if h : 3 ≤ i.val then some (.mid ⟨n + 3 - i.val, by omega⟩) else none
      | .bot i => if i.val = n + 1 then some (.mid ⟨0, by omega⟩) else none
  start := .mid ⟨0, by omega⟩
  accept := Set.univ

/-! ## Helper Evaluations along Horizontal `a`-Chains -/

private theorem bin_evalFrom_mid_a (n : ℕ) (i : Fin (2 * n + 2)) (k : ℕ)
    (hk : i.val + k < 2 * n + 2) :
    (binaryAutomaton n).evalFrom (.mid i) (List.replicate k false) =
      some (.mid ⟨i.val + k, hk⟩) := by
  induction k generalizing i with
  | zero =>
    rw [List.replicate_zero, PartialDFA.evalFrom_nil]
    rfl
  | succ k ih =>
    rw [List.replicate_succ, PartialDFA.evalFrom_cons]
    have h1 : i.val + 1 < 2 * n + 2 := by omega
    have hstep : (binaryAutomaton n).step (.mid i) false = some (.mid ⟨i.val + 1, h1⟩) := by
      simp only [binaryAutomaton, h1, ↓reduceDIte]
    rw [hstep, Option.bind_some, ih ⟨i.val + 1, h1⟩ (by dsimp; omega)]
    congr 2; ext; dsimp; omega

private theorem bin_evalFrom_top_a (n : ℕ) (i : Fin (n + 3)) (k : ℕ) (hk : i.val + k < n + 3) :
    (binaryAutomaton n).evalFrom (.top i) (List.replicate k false) =
      some (.top ⟨i.val + k, hk⟩) := by
  induction k generalizing i with
  | zero =>
    rw [List.replicate_zero, PartialDFA.evalFrom_nil]
    rfl
  | succ k ih =>
    rw [List.replicate_succ, PartialDFA.evalFrom_cons]
    have h1 : i.val + 1 < n + 3 := by omega
    have hstep : (binaryAutomaton n).step (.top i) false = some (.top ⟨i.val + 1, h1⟩) := by
      simp only [binaryAutomaton, h1, ↓reduceDIte]
    rw [hstep, Option.bind_some, ih ⟨i.val + 1, h1⟩ (by dsimp; omega)]
    congr 2; ext; dsimp; omega

private theorem bin_evalFrom_bot_a (n : ℕ) (i : Fin (n + 2)) (k : ℕ) (hk : i.val + k < n + 2) :
    (binaryAutomaton n).evalFrom (.bot i) (List.replicate k false) =
      some (.bot ⟨i.val + k, hk⟩) := by
  induction k generalizing i with
  | zero =>
    rw [List.replicate_zero, PartialDFA.evalFrom_nil]
    rfl
  | succ k ih =>
    rw [List.replicate_succ, PartialDFA.evalFrom_cons]
    have h1 : i.val + 1 < n + 2 := by omega
    have hstep : (binaryAutomaton n).step (.bot i) false = some (.bot ⟨i.val + 1, h1⟩) := by
      simp only [binaryAutomaton, h1, ↓reduceDIte]
    rw [hstep, Option.bind_some, ih ⟨i.val + 1, h1⟩ (by dsimp; omega)]
    congr 2; ext; dsimp; omega

/-! ## Lemma 7.1 (Strong Connectivity) and Reducedness -/

/-- **Lemma 7.1 (`main.tex:988-992`)**: the state transition graph `Γ` of `binaryAutomaton n`
(`n ≥ 1`) is strongly connected. -/
theorem lemma_7_1 {n : ℕ} (hn : 1 ≤ n) : (binaryAutomaton n).IsStronglyConnected := by
  let A := binaryAutomaton n
  let p0 : BinaryState n := .mid ⟨0, by omega⟩
  have hmid_le : ∀ {i j : Fin (2 * n + 2)}, i.val ≤ j.val → A.Reaches (.mid i) (.mid j) := by
    intro i j hle
    refine (A.reaches_iff).mpr ⟨List.replicate (j.val - i.val) false, ?_⟩
    rw [bin_evalFrom_mid_a n i (j.val - i.val) (by have := j.isLt; omega)]
    congr 2; ext; dsimp; omega
  have htop_le : ∀ {i j : Fin (n + 3)}, i.val ≤ j.val → A.Reaches (.top i) (.top j) := by
    intro i j hle
    refine (A.reaches_iff).mpr ⟨List.replicate (j.val - i.val) false, ?_⟩
    rw [bin_evalFrom_top_a n i (j.val - i.val) (by have := j.isLt; omega)]
    congr 2; ext; dsimp; omega
  have hbot_le : ∀ {i j : Fin (n + 2)}, i.val ≤ j.val → A.Reaches (.bot i) (.bot j) := by
    intro i j hle
    refine (A.reaches_iff).mpr ⟨List.replicate (j.val - i.val) false, ?_⟩
    rw [bin_evalFrom_bot_a n i (j.val - i.val) (by have := j.isLt; omega)]
    congr 2; ext; dsimp; omega
  have hmidLast_up : A.Reaches (.mid ⟨2 * n + 1, by omega⟩) .upMid :=
    A.reaches_of_step (a := true) (by simp [A, binaryAutomaton])
  have hup_top0 : A.Reaches .upMid (.top ⟨0, by omega⟩) :=
    A.reaches_of_step (a := true) (by simp [A, binaryAutomaton])
  have htopLast_mid1 : A.Reaches (.top ⟨n + 2, by omega⟩) (.mid ⟨1, by omega⟩) :=
    A.reaches_of_step (a := true) (by
      have h3 : 3 ≤ n + 2 := by omega
      simp [A, binaryAutomaton, h3])
  have hmid_down : ∀ k : Fin n, A.Reaches (.mid ⟨n + 1 + k.val, by omega⟩) (.downMid k) := by
    intro k
    refine A.reaches_of_step (a := true) ?_
    have hne : n + 1 + k.val ≠ 2 * n + 1 := by have := k.isLt; omega
    simp [A, binaryAutomaton, hne]
    omega
  have hdown_bot : ∀ k : Fin n, A.Reaches (.downMid k) (.bot ⟨n - 1 - k.val, by omega⟩) := fun k =>
    A.reaches_of_step (a := true) (by simp [A, binaryAutomaton])
  have hbotLast_p0 : A.Reaches (.bot ⟨n + 1, by omega⟩) p0 :=
    A.reaches_of_step (a := true) (by simp [A, binaryAutomaton, p0])
  have hp0_to : ∀ s : BinaryState n, A.Reaches p0 s := by
    intro s
    cases s with
    | mid i => exact hmid_le (Nat.zero_le _)
    | upMid => exact A.reaches_trans (hmid_le (Nat.zero_le _)) hmidLast_up
    | top i =>
      exact A.reaches_trans (hmid_le (Nat.zero_le _))
        (A.reaches_trans hmidLast_up (A.reaches_trans hup_top0 (htop_le (Nat.zero_le _))))
    | downMid k =>
      exact A.reaches_trans (hmid_le (Nat.zero_le _)) (hmid_down k)
    | bot i =>
      let kLast : Fin n := ⟨n - 1, by omega⟩
      have hbot0 : A.Reaches (.downMid kLast) (.bot ⟨0, by omega⟩) := by
        have h := hdown_bot kLast
        have heq : (⟨n - 1 - kLast.val, by omega⟩ : Fin (n + 2)) = ⟨0, by omega⟩ := by
          ext; dsimp [kLast]; omega
        rwa [heq] at h
      exact A.reaches_trans (hmid_le (Nat.zero_le _))
        (A.reaches_trans (hmid_down kLast) (A.reaches_trans hbot0 (hbot_le (Nat.zero_le _))))
  have hto_p0 : ∀ s : BinaryState n, A.Reaches s p0 := by
    intro s
    have hbot_p0 : ∀ i : Fin (n + 2), A.Reaches (.bot i) p0 := fun i =>
      A.reaches_trans (hbot_le (by dsimp; have := i.isLt; omega)) hbotLast_p0
    have hmid2n_p0 : A.Reaches (.mid ⟨2 * n, by omega⟩) p0 := by
      let kLast : Fin n := ⟨n - 1, by omega⟩
      have heq : (⟨n + 1 + kLast.val, by omega⟩ : Fin (2 * n + 2)) = ⟨2 * n, by omega⟩ := by
        ext; dsimp [kLast]; omega
      have h1 : A.Reaches (.mid ⟨2 * n, by omega⟩) (.downMid kLast) := by
        rw [← heq]; exact hmid_down kLast
      exact A.reaches_trans h1 (A.reaches_trans (hdown_bot kLast) (hbot_p0 _))
    have hmid1_p0 : A.Reaches (.mid ⟨1, by omega⟩) p0 :=
      A.reaches_trans (hmid_le (by dsimp only; omega)) hmid2n_p0
    have htop_p0 : ∀ i : Fin (n + 3), A.Reaches (.top i) p0 := fun i =>
      A.reaches_trans (htop_le (by dsimp; have := i.isLt; omega))
        (A.reaches_trans htopLast_mid1 hmid1_p0)
    cases s with
    | bot i => exact hbot_p0 i
    | downMid k => exact A.reaches_trans (hdown_bot k) (hbot_p0 _)
    | top i => exact htop_p0 i
    | upMid => exact A.reaches_trans hup_top0 (htop_p0 _)
    | mid i =>
      by_cases hlast : i.val = 2 * n + 1
      · have hi : i = ⟨2 * n + 1, by omega⟩ := Fin.ext hlast
        rw [hi]
        exact A.reaches_trans hmidLast_up (A.reaches_trans hup_top0 (htop_p0 _))
      · exact A.reaches_trans (hmid_le (by dsimp; have := i.isLt; omega)) hmid2n_p0
  rw [A.isStronglyConnected_iff]
  intro s t
  exact A.reaches_trans (hto_p0 s) (hp0_to t)

/-- Remaining `a`-steps available from a state of `binaryAutomaton n`. -/
private def aLen {n : ℕ} : BinaryState n → ℕ
  | .mid i => 2 * n + 1 - i.val
  | .top i => n + 2 - i.val
  | .bot i => n + 1 - i.val
  | .upMid => 0
  | .downMid _ => 0

private theorem bin_evalFrom_a_isSome_iff {n : ℕ} (s : BinaryState n) (k : ℕ) :
    ((binaryAutomaton n).evalFrom s (List.replicate k false)).isSome ↔ k ≤ aLen s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, PartialDFA.evalFrom_cons]
    cases s with
    | mid i =>
      by_cases h1 : i.val + 1 < 2 * n + 2
      · have hstep : (binaryAutomaton n).step (.mid i) false = some (.mid ⟨i.val + 1, h1⟩) := by
          simp only [binaryAutomaton, h1, ↓reduceDIte]
        rw [hstep, Option.bind_some, ih]
        dsimp [aLen]; omega
      · have hstep : (binaryAutomaton n).step (.mid i) false = none := by
          simp only [binaryAutomaton, h1, ↓reduceDIte]
        rw [hstep, Option.bind_none]
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, aLen]
        have := i.isLt; omega
    | top i =>
      by_cases h1 : i.val + 1 < n + 3
      · have hstep : (binaryAutomaton n).step (.top i) false = some (.top ⟨i.val + 1, h1⟩) := by
          simp only [binaryAutomaton, h1, ↓reduceDIte]
        rw [hstep, Option.bind_some, ih]
        dsimp [aLen]; omega
      · have hstep : (binaryAutomaton n).step (.top i) false = none := by
          simp only [binaryAutomaton, h1, ↓reduceDIte]
        rw [hstep, Option.bind_none]
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, aLen]
        have := i.isLt; omega
    | bot i =>
      by_cases h1 : i.val + 1 < n + 2
      · have hstep : (binaryAutomaton n).step (.bot i) false = some (.bot ⟨i.val + 1, h1⟩) := by
          simp only [binaryAutomaton, h1, ↓reduceDIte]
        rw [hstep, Option.bind_some, ih]
        dsimp [aLen]; omega
      · have hstep : (binaryAutomaton n).step (.bot i) false = none := by
          simp only [binaryAutomaton, h1, ↓reduceDIte]
        rw [hstep, Option.bind_none]
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, aLen]
        have := i.isLt; omega
    | upMid =>
      have hstep : (binaryAutomaton n).step .upMid false = none := rfl
      rw [hstep, Option.bind_none]; dsimp [aLen]; simp
    | downMid k' =>
      have hstep : (binaryAutomaton n).step (.downMid k') false = none := rfl
      rw [hstep, Option.bind_none]; dsimp [aLen]; simp

/-- `binaryAutomaton n` (`n ≥ 1`) is reduced (`IsReduced`). -/
theorem binaryAutomaton_isReduced {n : ℕ} (hn : 1 ≤ n) : (binaryAutomaton n).IsReduced := by
  let A := binaryAutomaton n
  have hsc := lemma_7_1 hn
  refine ⟨fun q => (A.reaches_iff).mp ((A.isStronglyConnected_iff).mp hsc A.start q), ?_,
    fun _ q => ⟨[], (A.mem_acceptsFrom_iff).mpr ⟨q, trivial, PartialDFA.evalFrom_nil _ _⟩⟩⟩
  have hmem_isSome : ∀ (s : BinaryState n) (w : List Bool),
      w ∈ A.acceptsFrom s ↔ (A.evalFrom s w).isSome := by
    intro s w
    rw [A.mem_acceptsFrom_iff, Option.isSome_iff_exists]
    exact ⟨fun ⟨r, _, hr⟩ => ⟨r, hr⟩, fun ⟨r, hr⟩ => ⟨r, trivial, hr⟩⟩
  have haLen_eq : ∀ {s t : BinaryState n}, A.acceptsFrom s = A.acceptsFrom t → aLen s = aLen t := by
    intro s t hacc
    have hiff : ∀ k : ℕ, k ≤ aLen s ↔ k ≤ aLen t := by
      intro k
      rw [← bin_evalFrom_a_isSome_iff, ← bin_evalFrom_a_isSome_iff,
        ← hmem_isSome, ← hmem_isSome, hacc]
    exact le_antisymm ((hiff (aLen s)).mp le_rfl) ((hiff (aLen t)).mpr le_rfl)
  have hacc_after : ∀ {s t s' t' : BinaryState n} (w : List Bool),
      A.acceptsFrom s = A.acceptsFrom t →
      A.evalFrom s w = some s' → A.evalFrom t w = some t' →
      A.acceptsFrom s' = A.acceptsFrom t' := by
    intro s t s' t' w hacc hs ht
    ext u
    rw [hmem_isSome, hmem_isSome]
    have hc : w ++ u ∈ A.acceptsFrom s ↔ w ++ u ∈ A.acceptsFrom t := by rw [hacc]
    rw [hmem_isSome, hmem_isSome, A.evalFrom_append, A.evalFrom_append, hs, ht,
      Option.bind_some, Option.bind_some] at hc
    exact hc
  -- Distinguish the three right endpoints `{mid (2n+1), top (n+2), bot (n+1)}`.
  let midLast : Fin (2 * n + 2) := ⟨2 * n + 1, Nat.lt_succ_self _⟩
  let topLast : Fin (n + 3) := ⟨n + 2, Nat.lt_succ_self _⟩
  let botLast : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self _⟩
  have hbb_mid : (A.evalFrom (.mid midLast) [true, true]).isSome := by
    simp [A, binaryAutomaton, midLast, PartialDFA.evalFrom_cons]
  have hbb_top : ¬ (A.evalFrom (.top topLast) [true, true]).isSome := by
    have h3 : 3 ≤ n + 2 := by omega
    have hn0 : n ≠ 0 := by omega
    simp [A, binaryAutomaton, topLast, PartialDFA.evalFrom_cons, h3, hn0]
  have hbb_bot : ¬ (A.evalFrom (.bot botLast) [true, true]).isSome := by
    simp [A, binaryAutomaton, botLast, PartialDFA.evalFrom_cons]
  have hba_bot : (A.evalFrom (.bot botLast)
      (true :: List.replicate (2 * n + 1) false)).isSome := by
    rw [PartialDFA.evalFrom_cons]
    have hstep : A.step (.bot botLast) true = some (.mid ⟨0, by omega⟩) := by
      simp [A, binaryAutomaton, botLast]
    rw [hstep, Option.bind_some, bin_evalFrom_a_isSome_iff]
    dsimp [aLen]; omega
  have hba_top : ¬ (A.evalFrom (.top topLast)
      (true :: List.replicate (2 * n + 1) false)).isSome := by
    rw [PartialDFA.evalFrom_cons]
    have h3 : 3 ≤ n + 2 := by omega
    have hstep : A.step (.top topLast) true =
        some (.mid ⟨n + 3 - (n + 2), by omega⟩) := by
      simp [A, binaryAutomaton, topLast, h3]
    rw [hstep, Option.bind_some, bin_evalFrom_a_isSome_iff]
    dsimp [aLen]; omega
  have hend_ne_mt : A.acceptsFrom (.mid midLast) ≠ A.acceptsFrom (.top topLast) := by
    intro h
    have hc : [true, true] ∈ A.acceptsFrom (.mid midLast) ↔
        [true, true] ∈ A.acceptsFrom (.top topLast) := by rw [h]
    rw [hmem_isSome, hmem_isSome] at hc
    exact hbb_top (hc.mp hbb_mid)
  have hend_ne_mb : A.acceptsFrom (.mid midLast) ≠ A.acceptsFrom (.bot botLast) := by
    intro h
    have hc : [true, true] ∈ A.acceptsFrom (.mid midLast) ↔
        [true, true] ∈ A.acceptsFrom (.bot botLast) := by rw [h]
    rw [hmem_isSome, hmem_isSome] at hc
    exact hbb_bot (hc.mp hbb_mid)
  have hend_ne_tb : A.acceptsFrom (.top topLast) ≠ A.acceptsFrom (.bot botLast) := by
    intro h
    have hc : (true :: List.replicate (2 * n + 1) false) ∈ A.acceptsFrom (.top topLast) ↔
        (true :: List.replicate (2 * n + 1) false) ∈ A.acceptsFrom (.bot botLast) := by rw [h]
    rw [hmem_isSome, hmem_isSome] at hc
    exact hba_top (hc.mpr hba_bot)
  -- Step 1: Any two states with `aLen > 0` and equal right languages are equal.
  have hpos_eq : ∀ {s t : BinaryState n}, 0 < aLen s → A.acceptsFrom s = A.acceptsFrom t →
      s = t := by
    intro s t hpos hacc
    have hlen := haLen_eq hacc
    have hmid_end : ∀ i : Fin (2 * n + 2),
        A.evalFrom (.mid i) (List.replicate (aLen (.mid i)) false) = some (.mid midLast) := by
      intro i
      rw [bin_evalFrom_mid_a n i _ (by dsimp [aLen]; have := i.isLt; omega)]
      congr 2; ext; dsimp [aLen, midLast]; have := i.isLt; omega
    have htop_end : ∀ i : Fin (n + 3),
        A.evalFrom (.top i) (List.replicate (aLen (.top i)) false) = some (.top topLast) := by
      intro i
      rw [bin_evalFrom_top_a n i _ (by dsimp [aLen]; have := i.isLt; omega)]
      congr 2; ext; dsimp [aLen, topLast]; have := i.isLt; omega
    have hbot_end : ∀ i : Fin (n + 2),
        A.evalFrom (.bot i) (List.replicate (aLen (.bot i)) false) = some (.bot botLast) := by
      intro i
      rw [bin_evalFrom_bot_a n i _ (by dsimp [aLen]; have := i.isLt; omega)]
      congr 2; ext; dsimp [aLen, botLast]; have := i.isLt; omega
    cases s with
    | upMid => simp [aLen] at hpos
    | downMid _ => simp [aLen] at hpos
    | mid i =>
      cases t with
      | upMid => dsimp [aLen] at hlen hpos; omega
      | downMid _ => dsimp [aLen] at hlen hpos; omega
      | mid j =>
        congr 1; ext; dsimp [aLen] at hlen; have := i.isLt; have := j.isLt; omega
      | top j =>
        exact absurd (hacc_after (List.replicate (aLen (.mid i)) false) hacc (hmid_end i)
          (by rw [hlen]; exact htop_end j)) hend_ne_mt
      | bot j =>
        exact absurd (hacc_after (List.replicate (aLen (.mid i)) false) hacc (hmid_end i)
          (by rw [hlen]; exact hbot_end j)) hend_ne_mb
    | top i =>
      cases t with
      | upMid => dsimp [aLen] at hlen hpos; omega
      | downMid _ => dsimp [aLen] at hlen hpos; omega
      | mid j =>
        exact absurd (hacc_after (List.replicate (aLen (.top i)) false) hacc (htop_end i)
          (by rw [hlen]; exact hmid_end j)).symm hend_ne_mt
      | top j =>
        congr 1; ext; dsimp [aLen] at hlen; have := i.isLt; have := j.isLt; omega
      | bot j =>
        exact absurd (hacc_after (List.replicate (aLen (.top i)) false) hacc (htop_end i)
          (by rw [hlen]; exact hbot_end j)) hend_ne_tb
    | bot i =>
      cases t with
      | upMid => dsimp [aLen] at hlen hpos; omega
      | downMid _ => dsimp [aLen] at hlen hpos; omega
      | mid j =>
        exact absurd (hacc_after (List.replicate (aLen (.bot i)) false) hacc (hbot_end i)
          (by rw [hlen]; exact hmid_end j)).symm hend_ne_mb
      | top j =>
        exact absurd (hacc_after (List.replicate (aLen (.bot i)) false) hacc (hbot_end i)
          (by rw [hlen]; exact htop_end j)).symm hend_ne_tb
      | bot j =>
        congr 1; ext; dsimp [aLen] at hlen; have := i.isLt; have := j.isLt; omega
  -- Step 2: Handle `aLen = 0` states by reading one `b` into `{s | 0 < aLen s}`.
  intro s t hacc
  by_cases hpos : 0 < aLen s
  · exact hpos_eq hpos hacc
  · have hlen := haLen_eq hacc
    have hs0 : aLen s = 0 := by omega
    have ht0 : aLen t = 0 := by omega
    have hnotbb_nonmid : ∀ u : BinaryState n, aLen u = 0 →
        u ≠ .mid midLast → ¬ (A.evalFrom u [true, true]).isSome := by
      intro u hu0 hne
      cases u with
      | mid i =>
        exfalso; apply hne; congr 1; ext; dsimp [aLen, midLast] at hu0 ⊢; have := i.isLt; omega
      | top i =>
        have hi : i = topLast := Fin.ext (by dsimp [aLen, topLast] at hu0 ⊢; have := i.isLt; omega)
        rw [hi]; exact hbb_top
      | bot i =>
        have hi : i = botLast := Fin.ext (by dsimp [aLen, botLast] at hu0 ⊢; have := i.isLt; omega)
        rw [hi]; exact hbb_bot
      | upMid => simp [A, binaryAutomaton, PartialDFA.evalFrom_cons]
      | downMid k =>
        have hlt : n - 1 - k.val ≠ n + 1 := by omega
        simp [A, binaryAutomaton, PartialDFA.evalFrom_cons, hlt]
    by_cases hsmid : s = .mid midLast
    · rw [hsmid] at hacc ⊢
      by_contra hne
      have hc : [true, true] ∈ A.acceptsFrom (.mid midLast) ↔
          [true, true] ∈ A.acceptsFrom t := by rw [hacc]
      rw [hmem_isSome, hmem_isSome] at hc
      exact hnotbb_nonmid t ht0 (Ne.symm hne) (hc.mp hbb_mid)
    · have htmid : t ≠ .mid midLast := by
        intro h
        rw [h] at hacc
        have hc : [true, true] ∈ A.acceptsFrom s ↔
            [true, true] ∈ A.acceptsFrom (.mid midLast) := by rw [hacc]
        rw [hmem_isSome, hmem_isSome] at hc
        exact hnotbb_nonmid s hs0 hsmid (hc.mpr hbb_mid)
      have hb_step : ∀ u : BinaryState n, aLen u = 0 → u ≠ .mid midLast →
          ∃ u', A.evalFrom u [true] = some u' ∧ 0 < aLen u' := by
        intro u hu0 hne
        cases u with
        | mid i =>
          exfalso; apply hne; congr 1; ext; dsimp [aLen, midLast] at hu0 ⊢; have := i.isLt; omega
        | top i =>
          have hi : i = topLast :=
            Fin.ext (by dsimp [aLen, topLast] at hu0 ⊢; have := i.isLt; omega)
          rw [hi]
          have h3 : 3 ≤ n + 2 := by omega
          refine ⟨.mid ⟨n + 3 - (n + 2), by omega⟩, ?_, by dsimp [aLen]; omega⟩
          simp [A, binaryAutomaton, topLast, h3]
        | bot i =>
          have hi : i = botLast :=
            Fin.ext (by dsimp [aLen, botLast] at hu0 ⊢; have := i.isLt; omega)
          rw [hi]
          refine ⟨.mid ⟨0, by omega⟩, ?_, by dsimp [aLen]; omega⟩
          simp [A, binaryAutomaton, botLast]
        | upMid =>
          refine ⟨.top ⟨0, by omega⟩, by simp [A, binaryAutomaton],
            by dsimp [aLen]; omega⟩
        | downMid k =>
          refine ⟨.bot ⟨n - 1 - k.val, by omega⟩,
            by simp [A, binaryAutomaton],
            by dsimp [aLen]; omega⟩
      obtain ⟨s', hs', hs'_pos⟩ := hb_step s hs0 hsmid
      obtain ⟨t', ht', _⟩ := hb_step t ht0 htmid
      have hst' : s' = t' := hpos_eq hs'_pos (hacc_after [true] hacc hs' ht')
      rw [hst'] at hs'
      -- Injectivity of `step · true` on `{u | aLen u = 0 ∧ u ≠ mid midLast}`.
      cases s with
      | mid i =>
        exfalso; apply hsmid; congr 1; ext; dsimp [aLen, midLast] at hs0 ⊢; have := i.isLt; omega
      | top i =>
        have hi : i = topLast :=
          Fin.ext (by dsimp [aLen, topLast] at hs0 ⊢; have := i.isLt; omega)
        rw [hi] at hs' ⊢
        have h3 : 3 ≤ n + 2 := by omega
        have hs1 : t' = .mid ⟨n + 3 - (n + 2), by omega⟩ := by
          have : A.evalFrom (.top topLast) [true] =
              some (.mid ⟨n + 3 - (n + 2), by omega⟩) := by
            simp [A, binaryAutomaton, topLast, h3]
          rw [this] at hs'; exact (Option.some.inj hs').symm
        cases t with
        | mid j =>
          exfalso; apply htmid; congr 1; ext; dsimp [aLen, midLast] at ht0 ⊢; have := j.isLt; omega
        | top j =>
          congr 1; ext; dsimp [aLen, topLast] at ht0 ⊢; have := j.isLt; omega
        | bot j =>
          have hj : j = botLast :=
            Fin.ext (by dsimp [aLen, botLast] at ht0 ⊢; have := j.isLt; omega)
          rw [hj] at ht'
          have ht1 : t' = .mid ⟨0, by omega⟩ := by
            have : A.evalFrom (.bot botLast) [true] = some (.mid ⟨0, by omega⟩) := by
              simp [A, binaryAutomaton, botLast]
            rw [this] at ht'; exact (Option.some.inj ht').symm
          rw [hs1] at ht1
          have hval : n + 3 - (n + 2) = 0 := congrArg Fin.val (BinaryState.mid.inj ht1)
          omega
        | upMid =>
          rw [hs1] at ht'; simp [A, binaryAutomaton] at ht'
        | downMid k =>
          rw [hs1] at ht'; simp [A, binaryAutomaton] at ht'
      | bot i =>
        have hi : i = botLast :=
          Fin.ext (by dsimp [aLen, botLast] at hs0 ⊢; have := i.isLt; omega)
        rw [hi] at hs' ⊢
        have hs1 : t' = .mid ⟨0, by omega⟩ := by
          have : A.evalFrom (.bot botLast) [true] = some (.mid ⟨0, by omega⟩) := by
            simp [A, binaryAutomaton, botLast]
          rw [this] at hs'; exact (Option.some.inj hs').symm
        cases t with
        | mid j =>
          exfalso; apply htmid; congr 1; ext; dsimp [aLen, midLast] at ht0 ⊢; have := j.isLt; omega
        | top j =>
          have hj : j = topLast :=
            Fin.ext (by dsimp [aLen, topLast] at ht0 ⊢; have := j.isLt; omega)
          rw [hj] at ht'
          have h3 : 3 ≤ n + 2 := by omega
          have ht1 : t' = .mid ⟨n + 3 - (n + 2), by omega⟩ := by
            have : A.evalFrom (.top topLast) [true] =
                some (.mid ⟨n + 3 - (n + 2), by omega⟩) := by
              simp [A, binaryAutomaton, topLast, h3]
            rw [this] at ht'; exact (Option.some.inj ht').symm
          rw [hs1] at ht1
          have hval : 0 = n + 3 - (n + 2) := congrArg Fin.val (BinaryState.mid.inj ht1)
          omega
        | bot j =>
          congr 1; ext; dsimp [aLen, botLast] at ht0 ⊢; have := j.isLt; omega
        | upMid =>
          rw [hs1] at ht'; simp [A, binaryAutomaton] at ht'
        | downMid k =>
          rw [hs1] at ht'; simp [A, binaryAutomaton] at ht'
      | upMid =>
        have hs1 : t' = .top ⟨0, by omega⟩ := by
          have : A.evalFrom .upMid [true] = some (.top ⟨0, by omega⟩) := by
            simp [A, binaryAutomaton]
          rw [this] at hs'; exact (Option.some.inj hs').symm
        cases t with
        | mid j =>
          exfalso; apply htmid; congr 1; ext; dsimp [aLen, midLast] at ht0 ⊢; have := j.isLt; omega
        | top j =>
          have hj : j = topLast :=
            Fin.ext (by dsimp [aLen, topLast] at ht0 ⊢; have := j.isLt; omega)
          rw [hj] at ht'; have h3 : 3 ≤ n + 2 := by omega
          rw [hs1] at ht'; simp [A, binaryAutomaton, topLast, h3] at ht'
        | bot j =>
          have hj : j = botLast :=
            Fin.ext (by dsimp [aLen, botLast] at ht0 ⊢; have := j.isLt; omega)
          rw [hj] at ht'
          rw [hs1] at ht'; simp [A, binaryAutomaton, botLast] at ht'
        | upMid => rfl
        | downMid k =>
          rw [hs1] at ht'; simp [A, binaryAutomaton] at ht'
      | downMid k =>
        have hs1 : t' = .bot ⟨n - 1 - k.val, by omega⟩ := by
          have : A.evalFrom (.downMid k) [true] = some (.bot ⟨n - 1 - k.val, by omega⟩) := by
            simp [A, binaryAutomaton]
          rw [this] at hs'; exact (Option.some.inj hs').symm
        cases t with
        | mid j =>
          exfalso; apply htmid; congr 1; ext; dsimp [aLen, midLast] at ht0 ⊢; have := j.isLt; omega
        | top j =>
          have hj : j = topLast :=
            Fin.ext (by dsimp [aLen, topLast] at ht0 ⊢; have := j.isLt; omega)
          rw [hj] at ht'; have h3 : 3 ≤ n + 2 := by omega
          rw [hs1] at ht'; simp [A, binaryAutomaton, topLast, h3] at ht'
        | bot j =>
          have hj : j = botLast :=
            Fin.ext (by dsimp [aLen, botLast] at ht0 ⊢; have := j.isLt; omega)
          rw [hj] at ht'
          rw [hs1] at ht'; simp [A, binaryAutomaton, botLast] at ht'
        | upMid =>
          rw [hs1] at ht'; simp [A, binaryAutomaton] at ht'
        | downMid k' =>
          have ht1 : t' = .bot ⟨n - 1 - k'.val, by omega⟩ := by
            have : A.evalFrom (.downMid k') [true] = some (.bot ⟨n - 1 - k'.val, by omega⟩) := by
              simp [A, binaryAutomaton]
            rw [this] at ht'; exact (Option.some.inj ht').symm
          rw [hs1] at ht1
          have hval : n - 1 - k.val = n - 1 - k'.val :=
            congrArg Fin.val (BinaryState.bot.inj ht1)
          congr 1; ext; have := k.isLt; have := k'.isLt; omega

/-! ## Lemma 7.2: Single-Step Potential and Local Testability (`main.tex:994-1062`) -/

/-- Major score and minor progress `(score, progress)` for an unordered pair of distinct states in
`binaryAutomaton n`, strictly increasing lexicographically along every edge of `ΓΓ`. -/
private def pairScore {n : ℕ} (x y : BinaryState n) : ℕ × ℕ :=
  match x, y with
  | .top u, .top v => (1, min u.val v.val)
  | .mid i, .mid j => (2 * (max i.val j.val - min i.val j.val), min i.val j.val)
  | .upMid, .downMid k => (2 * (n - k.val) + 1, 0)
  | .downMid k, .upMid => (2 * (n - k.val) + 1, 0)
  | .top t, .bot b =>
      if t.val ≤ b.val + 1 then (2 * (b.val + 1 - t.val) + 1, t.val + 1)
      else (4 * n + 8, t.val)
  | .bot b, .top t =>
      if t.val ≤ b.val + 1 then (2 * (b.val + 1 - t.val) + 1, t.val + 1)
      else (4 * n + 8, t.val)
  | .downMid _, .downMid _ => (4 * n + 6, 0)
  | .bot u, .bot v => (4 * n + 7, min u.val v.val)
  | .upMid, .top t => if 3 ≤ t.val then (4 * n + 9, 0) else (4 * n + 12, 0)
  | .top t, .upMid => if 3 ≤ t.val then (4 * n + 9, 0) else (4 * n + 12, 0)
  | .upMid, .bot b => if b.val = n + 1 then (4 * n + 9, 0) else (4 * n + 12, 0)
  | .bot b, .upMid => if b.val = n + 1 then (4 * n + 9, 0) else (4 * n + 12, 0)
  | .downMid _, .top t => if 3 ≤ t.val then (4 * n + 9, 0) else (4 * n + 12, 0)
  | .top t, .downMid _ => if 3 ≤ t.val then (4 * n + 9, 0) else (4 * n + 12, 0)
  | .downMid _, .bot b => if b.val = n + 1 then (4 * n + 9, 0) else (4 * n + 12, 0)
  | .bot b, .downMid _ => if b.val = n + 1 then (4 * n + 9, 0) else (4 * n + 12, 0)
  | .mid i, .top _ => (4 * n + 10, i.val)
  | .top _, .mid i => (4 * n + 10, i.val)
  | .mid i, .bot _ => (4 * n + 10, i.val)
  | .bot _, .mid i => (4 * n + 10, i.val)
  | .mid _, .upMid => (4 * n + 11, 0)
  | .upMid, .mid _ => (4 * n + 11, 0)
  | .mid _, .downMid _ => (4 * n + 11, 0)
  | .downMid _, .mid _ => (4 * n + 11, 0)
  | .upMid, .upMid => (0, 0)

private theorem pairScore_symm {n : ℕ} (x y : BinaryState n) :
    pairScore x y = pairScore y x := by
  cases x <;> cases y <;> simp [pairScore, min_comm, max_comm]

private theorem pairScore_snd_lt {n : ℕ} (x y : BinaryState n) :
    (pairScore x y).2 < 4 * n + 10 := by
  cases x <;> cases y <;> dsimp [pairScore] <;> (try split_ifs) <;> omega

/-- Scalar potential strictly increasing along every single edge of `ΓΓ` in `binaryAutomaton n`. -/
private def binPotential {n : ℕ} (x y : BinaryState n) : ℕ :=
  (pairScore x y).1 * (4 * n + 10) + (pairScore x y).2

private theorem binPotential_symm {n : ℕ} (x y : BinaryState n) :
    binPotential x y = binPotential y x := by
  simp [binPotential, pairScore_symm]

private theorem binPotential_lt_of_fst_lt {n : ℕ} {x y x' y' : BinaryState n}
    (h : (pairScore x y).1 < (pairScore x' y').1) :
    binPotential x y < binPotential x' y' := by
  unfold binPotential
  have h1 := pairScore_snd_lt x y
  have hmul : ((pairScore x y).1 + 1) * (4 * n + 10) ≤ (pairScore x' y').1 * (4 * n + 10) :=
    Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private theorem binPotential_lt_of_eq_snd_lt {n : ℕ} {x y x' y' : BinaryState n}
    (heq : (pairScore x y).1 = (pairScore x' y').1)
    (h : (pairScore x y).2 < (pairScore x' y').2) :
    binPotential x y < binPotential x' y' := by
  unfold binPotential
  rw [heq]; omega

private theorem bin_step_a_strictlyIncreases_potential {n : ℕ} {x y x' y' : BinaryState n}
    (hx : (binaryAutomaton n).step x false = some x')
    (hy : (binaryAutomaton n).step y false = some y') :
    binPotential x y < binPotential x' y' := by
  cases x <;> cases y <;>
    simp only [binaryAutomaton, reduceCtorEq] at hx hy
  all_goals
    split at hx <;> [skip; cases hx]
    split at hy <;> [skip; cases hy]
    cases hx; cases hy
  · -- `mid, mid`
    apply binPotential_lt_of_eq_snd_lt
    · dsimp [pairScore]; omega
    · dsimp [pairScore]; omega
  · -- `mid, top`
    exact binPotential_lt_of_eq_snd_lt rfl (by dsimp [pairScore]; omega)
  · -- `mid, bot`
    exact binPotential_lt_of_eq_snd_lt rfl (by dsimp [pairScore]; omega)
  · -- `top, mid`
    exact binPotential_lt_of_eq_snd_lt rfl (by dsimp [pairScore]; omega)
  · -- `top, top`
    exact binPotential_lt_of_eq_snd_lt rfl (by dsimp [pairScore]; omega)
  · -- `top, bot`
    apply binPotential_lt_of_eq_snd_lt <;> (dsimp [pairScore]; split_ifs <;> omega)
  · -- `bot, mid`
    exact binPotential_lt_of_eq_snd_lt rfl (by dsimp [pairScore]; omega)
  · -- `bot, top`
    apply binPotential_lt_of_eq_snd_lt <;> (dsimp [pairScore]; split_ifs <;> omega)
  · -- `bot, bot`
    exact binPotential_lt_of_eq_snd_lt rfl (by dsimp [pairScore]; omega)

private theorem bin_step_b_strictlyIncreases_potential {n : ℕ} {x y x' y' : BinaryState n}
    (hne : x ≠ y)
    (hx : (binaryAutomaton n).step x true = some x')
    (hy : (binaryAutomaton n).step y true = some y') :
    binPotential x y < binPotential x' y' := by
  cases x with
  | mid i =>
    cases y with
    | mid j =>
      have hij : i.val ≠ j.val := fun h => hne (congrArg BinaryState.mid (Fin.ext h))
      simp only [binaryAutomaton] at hx hy
      split at hx
      · split at hy
        · exfalso; omega
        · split at hy
          · cases hx; cases hy
            apply binPotential_lt_of_fst_lt
            dsimp [pairScore]; omega
          · cases hy
      · split at hx
        · split at hy
          · cases hx; cases hy
            apply binPotential_lt_of_fst_lt
            dsimp [pairScore]; omega
          · split at hy
            · cases hx; cases hy
              apply binPotential_lt_of_fst_lt
              dsimp [pairScore]; omega
            · cases hy
        · cases hx
    | top t =>
      simp only [binaryAutomaton] at hx hy
      split at hy
      · cases hy
        split at hx
        · cases hx; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)
        · split at hx
          · cases hx; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)
          · cases hx
      · cases hy
    | bot b =>
      simp only [binaryAutomaton] at hx hy
      split at hy
      · cases hy
        split at hx
        · cases hx; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)
        · split at hx
          · cases hx; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)
          · cases hx
      · cases hy
    | upMid =>
      simp only [binaryAutomaton] at hx hy
      cases hy
      split at hx
      · cases hx; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)
      · split at hx
        · cases hx; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)
        · cases hx
    | downMid k =>
      simp only [binaryAutomaton] at hx hy
      cases hy
      have hne_bot : n - 1 - k.val ≠ n + 1 := by omega
      split at hx
      · cases hx; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; simp [hne_bot])
      · split at hx
        · cases hx; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; simp [hne_bot])
        · cases hx
  | top t =>
    cases y with
    | mid j =>
      rw [binPotential_symm (.top t) (.mid j), binPotential_symm x' y']
      simp only [binaryAutomaton] at hx hy
      split at hx
      · cases hx
        split at hy
        · cases hy; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)
        · split at hy
          · cases hy; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)
          · cases hy
      · cases hx
    | top u =>
      have htu : t.val ≠ u.val := fun h => hne (congrArg BinaryState.top (Fin.ext h))
      simp only [binaryAutomaton] at hx hy
      split at hx
      · split at hy
        · cases hx; cases hy
          apply binPotential_lt_of_fst_lt
          dsimp [pairScore]; omega
        · cases hy
      · cases hx
    | bot b =>
      simp only [binaryAutomaton] at hx hy
      split at hx
      · split at hy
        · cases hx; cases hy
          apply binPotential_lt_of_fst_lt
          dsimp [pairScore]
          have hle : t.val ≤ b.val + 1 := by have := t.isLt; omega
          simp only [hle, ↓reduceIte]
          omega
        · cases hy
      · cases hx
    | upMid =>
      simp only [binaryAutomaton] at hx hy
      cases hy
      split at hx
      · cases hx
        apply binPotential_lt_of_fst_lt
        dsimp [pairScore]; simp_all
      · cases hx
    | downMid k =>
      simp only [binaryAutomaton] at hx hy
      cases hy
      split at hx
      · cases hx
        apply binPotential_lt_of_fst_lt
        dsimp [pairScore]; simp_all
      · cases hx
  | bot b =>
    cases y with
    | mid j =>
      simp only [binaryAutomaton] at hx hy
      split at hx
      · cases hx
        split at hy
        · cases hy; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)
        · split at hy
          · cases hy; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)
          · cases hy
      · cases hx
    | top t =>
      simp only [binaryAutomaton] at hx hy
      split at hx
      · split at hy
        · cases hx; cases hy
          apply binPotential_lt_of_fst_lt
          dsimp [pairScore]
          have hle : t.val ≤ b.val + 1 := by have := t.isLt; omega
          simp only [hle, ↓reduceIte]
          omega
        · cases hy
      · cases hx
    | bot c =>
      have hbc : b.val ≠ c.val := fun h => hne (congrArg BinaryState.bot (Fin.ext h))
      simp only [binaryAutomaton] at hx hy
      split at hx
      · split at hy
        · exfalso; omega
        · cases hy
      · cases hx
    | upMid =>
      simp only [binaryAutomaton] at hx hy
      cases hy
      split at hx
      · cases hx
        apply binPotential_lt_of_fst_lt
        dsimp [pairScore]; simp_all
      · cases hx
    | downMid k =>
      simp only [binaryAutomaton] at hx hy
      cases hy
      split at hx
      · cases hx
        apply binPotential_lt_of_fst_lt
        dsimp [pairScore]; simp_all
      · cases hx
  | upMid =>
    cases y with
    | mid j =>
      simp only [binaryAutomaton] at hx hy
      cases hx
      split at hy
      · cases hy; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)
      · split at hy
        · cases hy; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)
        · cases hy
    | top t =>
      simp only [binaryAutomaton] at hx hy
      cases hx
      split at hy
      · cases hy
        apply binPotential_lt_of_fst_lt
        dsimp [pairScore]; simp_all
      · cases hy
    | bot b =>
      simp only [binaryAutomaton] at hx hy
      cases hx
      split at hy
      · cases hy
        apply binPotential_lt_of_fst_lt
        dsimp [pairScore]; simp_all
      · cases hy
    | upMid => exact absurd rfl hne
    | downMid k =>
      simp only [binaryAutomaton] at hx hy
      cases hx; cases hy
      apply binPotential_lt_of_eq_snd_lt
      · dsimp [pairScore]; omega
      · dsimp [pairScore]; omega
  | downMid k =>
    cases y with
    | mid j =>
      simp only [binaryAutomaton] at hx hy
      cases hx
      have hne_bot : n - 1 - k.val ≠ n + 1 := by omega
      split at hy
      · cases hy; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; simp [hne_bot])
      · split at hy
        · cases hy; exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; simp [hne_bot])
        · cases hy
    | top t =>
      simp only [binaryAutomaton] at hx hy
      cases hx
      split at hy
      · cases hy
        apply binPotential_lt_of_fst_lt
        dsimp [pairScore]; simp_all
      · cases hy
    | bot b =>
      simp only [binaryAutomaton] at hx hy
      cases hx
      split at hy
      · cases hy
        apply binPotential_lt_of_fst_lt
        dsimp [pairScore]; simp_all
      · cases hy
    | upMid =>
      simp only [binaryAutomaton] at hx hy
      cases hx; cases hy
      apply binPotential_lt_of_eq_snd_lt
      · dsimp [pairScore]; omega
      · dsimp [pairScore]; omega
    | downMid k' =>
      simp only [binaryAutomaton] at hx hy
      cases hx; cases hy
      exact binPotential_lt_of_fst_lt (by dsimp [pairScore]; omega)

private theorem bin_evalFrom_strictlyIncreases_potential {n : ℕ}
    (w : List Bool) (hw : w ≠ []) {x y x' y' : BinaryState n} (hne : x ≠ y)
    (hx : (binaryAutomaton n).evalFrom x w = some x')
    (hy : (binaryAutomaton n).evalFrom y w = some y')
    (hne' : x' ≠ y') :
    binPotential x y < binPotential x' y' := by
  induction w generalizing x y with
  | nil => exact absurd rfl hw
  | cons σ t ih =>
    rw [PartialDFA.evalFrom_cons] at hx hy
    cases hsx : (binaryAutomaton n).step x σ with
    | none => rw [hsx] at hx; cases hx
    | some x₁ =>
      cases hsy : (binaryAutomaton n).step y σ with
      | none => rw [hsy] at hy; cases hy
      | some y₁ =>
        rw [hsx, Option.bind_some] at hx
        rw [hsy, Option.bind_some] at hy
        have hinc : binPotential x y < binPotential x₁ y₁ := by
          cases σ with
          | false => exact bin_step_a_strictlyIncreases_potential hsx hsy
          | true => exact bin_step_b_strictlyIncreases_potential hne hsx hsy
        cases t with
        | nil =>
          rw [PartialDFA.evalFrom_nil] at hx hy
          rw [← Option.some.inj hx, ← Option.some.inj hy]
          exact hinc
        | cons σ' t' =>
          have hne₁ : x₁ ≠ y₁ := by
            intro heq; subst heq
            rw [hx] at hy
            exact hne' (Option.some.inj hy)
          exact lt_trans hinc (ih (List.cons_ne_nil σ' t') hne₁ hx hy)

/-- **Lemma 7.2 (`main.tex:994-1062`)**: for every `n ≥ 1`, Trahtman's binary automaton
`binaryAutomaton n` is locally testable. -/
theorem lemma_7_2 {n : ℕ} (hn : 1 ≤ n) : (binaryAutomaton n).IsLocallyTestableAutomaton := by
  have hsc := lemma_7_1 hn
  have hred := binaryAutomaton_isReduced hn
  refine (isLocallyTestableAutomaton_iff_semigroup hred).mpr ?_
  rw [isLocallyTestable_iff_twoTuple_acyclic_of_stronglyConnected hsc]
  intro v hin
  obtain ⟨s, hs1, hs2⟩ := ((binaryAutomaton n).inTwoTupleSCC_iff).mp hin
  have hs1' : (binaryAutomaton n).evalFrom v.fst (semigpWord s) = some v.fst := by
    rw [evalFrom_semigpWord]; exact ((binaryAutomaton n).hasRightUnit_iff).mp hs1
  have hs2' : (binaryAutomaton n).evalFrom v.snd (semigpWord s) = some v.snd := by
    rw [evalFrom_semigpWord]; exact ((binaryAutomaton n).hasRightUnit_iff).mp hs2
  have hne : v.fst ≠ v.snd := (((binaryAutomaton n).strictlyReaches_iff).mp v.reaches).2
  exact lt_irrefl _
    (bin_evalFrom_strictlyIncreases_potential (semigpWord s) (semigpWord_ne_nil s)
      hne hs1' hs2' hne)

/-! ## Lemma 7.3: Explicit `SCC`-Restricted Path of Length `2n^2 + 4n - 6` (`main.tex:1064-1084`) -/

/-- Step word `w_i = a^{2n + 1 - i} b^2 a^{n + 2 - i} b` (`main.tex:1070`) taking
`(mid 0, mid i)` to `(mid 0, mid (i + 1))`. -/
private def binStepWord (n i : ℕ) : List Bool :=
  List.replicate (2 * n + 1 - i) false ++ [true, true] ++
    List.replicate (n + 2 - i) false ++ [true]

private theorem binStepWord_length {n i : ℕ} (hi : i < n) :
    (binStepWord n i).length = 3 * n + 6 - 2 * i := by
  unfold binStepWord
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

private theorem bin_evalFrom_stepWord_fst {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    (binaryAutomaton n).evalFrom (.mid ⟨0, by omega⟩) (binStepWord n i) =
      some (.mid ⟨0, by omega⟩) := by
  unfold binStepWord
  rw [PartialDFA.evalFrom_append, PartialDFA.evalFrom_append, PartialDFA.evalFrom_append]
  rw [bin_evalFrom_mid_a n ⟨0, by omega⟩ (2 * n + 1 - i) (by dsimp; omega), Option.bind_some]
  have hne : 0 + (2 * n + 1 - i) ≠ 2 * n + 1 := by omega
  have hge : n + 1 ≤ 0 + (2 * n + 1 - i) := by omega
  have hbb : (binaryAutomaton n).evalFrom (.mid ⟨0 + (2 * n + 1 - i), by omega⟩) [true, true] =
      some (.bot ⟨i - 1, by omega⟩) := by
    simp only [PartialDFA.evalFrom_cons, PartialDFA.evalFrom_nil, binaryAutomaton, hne,
      hge, ↓reduceDIte, Option.bind_some]
    congr 2; ext; dsimp; omega
  rw [hbb, Option.bind_some]
  rw [bin_evalFrom_bot_a n ⟨i - 1, by omega⟩ (n + 2 - i) (by dsimp; omega), Option.bind_some]
  have hlast : (i - 1) + (n + 2 - i) = n + 1 := by omega
  simp [binaryAutomaton, hlast]

private theorem bin_evalFrom_stepWord_snd {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    (binaryAutomaton n).evalFrom (.mid ⟨i, by omega⟩) (binStepWord n i) =
      some (.mid ⟨i + 1, by omega⟩) := by
  unfold binStepWord
  rw [PartialDFA.evalFrom_append, PartialDFA.evalFrom_append, PartialDFA.evalFrom_append]
  rw [bin_evalFrom_mid_a n ⟨i, by omega⟩ (2 * n + 1 - i) (by dsimp; omega), Option.bind_some]
  have heq : i + (2 * n + 1 - i) = 2 * n + 1 := by omega
  have hbb : (binaryAutomaton n).evalFrom (.mid ⟨i + (2 * n + 1 - i), by omega⟩) [true, true] =
      some (.top ⟨0, by omega⟩) := by
    simp [PartialDFA.evalFrom_cons, PartialDFA.evalFrom_nil, binaryAutomaton, heq]
  rw [hbb, Option.bind_some]
  rw [bin_evalFrom_top_a n ⟨0, by omega⟩ (n + 2 - i) (by dsimp; omega), Option.bind_some]
  have hge3 : 3 ≤ 0 + (n + 2 - i) := by omega
  simp only [PartialDFA.evalFrom_singleton, binaryAutomaton, hge3, ↓reduceDIte]
  congr 2; ext; dsimp; omega

/-- Concatenation `w_1 ++ w_2 ++ ... ++ w_k`. -/
private def binConcatWords (n : ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => binConcatWords n k ++ binStepWord n (k + 1)

private theorem binConcatWords_spec {n : ℕ} (hn : 1 ≤ n) :
    ∀ k (hk : k ≤ n - 1),
      (binConcatWords n k).length = k * (3 * n + 5 - k) ∧
      (binaryAutomaton n).evalFrom (.mid ⟨0, by omega⟩) (binConcatWords n k) =
        some (.mid ⟨0, by omega⟩) ∧
      (binaryAutomaton n).evalFrom (.mid ⟨1, by omega⟩) (binConcatWords n k) =
        some (.mid ⟨k + 1, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨by simp [binConcatWords], PartialDFA.evalFrom_nil _ _, PartialDFA.evalFrom_nil _ _⟩
  | succ k ih =>
    intro hk
    obtain ⟨hlen, hfst, hsnd⟩ := ih (by omega)
    refine ⟨?_, ?_, ?_⟩
    · have hstep_len := binStepWord_length (n := n) (i := k + 1) (by omega)
      simp only [binConcatWords, List.length_append, hlen, hstep_len]
      have hsub : 3 * n + 5 - (k + 1) = 3 * n + 4 - k := by omega
      have h1 : (k + 1) * (3 * n + 5 - (k + 1)) =
          k * (3 * n + 4 - k) + (3 * n + 4 - k) := by
        rw [hsub, Nat.add_mul, Nat.one_mul]
      have h2 : k * (3 * n + 5 - k) = k * (3 * n + 4 - k) + k := by
        have : 3 * n + 5 - k = (3 * n + 4 - k) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]
      omega
    · rw [binConcatWords, PartialDFA.evalFrom_append, hfst, Option.bind_some]
      exact bin_evalFrom_stepWord_fst (by omega) (by omega)
    · rw [binConcatWords, PartialDFA.evalFrom_append, hsnd, Option.bind_some]
      exact bin_evalFrom_stepWord_snd (by omega) (by omega)

/-- **Lemma 7.3 (`main.tex:1064-1084`)**: on the 2-tuple graph `ΓΓ` of `binaryAutomaton n`
(`n ≥ 1`), there exists an `SCC`-restricted path of length `2 * n^2 + 4 * n - 6`. -/
theorem lemma_7_3 {n : ℕ} (hn : 1 ≤ n) :
    ∃ Φ : PartialDFA.TwoTuplePath (binaryAutomaton n),
      Φ.IsSCCRestrictedPath ∧ Φ.length = 2 * n ^ 2 + 4 * n - 6 := by
  let A := binaryAutomaton n
  have hsc := lemma_7_1 hn
  obtain ⟨hlen, hfst, hsnd⟩ := binConcatWords_spec hn (n - 1) le_rfl
  let w := binConcatWords n (n - 1)
  have hne_end : (BinaryState.mid ⟨0, by omega⟩ : BinaryState n) ≠
      .mid ⟨(n - 1) + 1, by omega⟩ := by
    intro h; cases h
  have hsr0 : A.StrictlyReaches (.mid ⟨0, by omega⟩) (.mid ⟨1, by omega⟩) :=
    (A.strictlyReaches_iff).mpr
      ⟨(A.isStronglyConnected_iff).mp hsc _ _, by intro h; cases h⟩
  have hvalid : ∀ i ≤ w.length, ∃ a b : BinaryState n,
      A.evalFrom (.mid ⟨0, by omega⟩) (w.take i) = some a ∧
      A.evalFrom (.mid ⟨1, by omega⟩) (w.take i) = some b ∧
      A.StrictlyReaches a b := by
    intro i _
    obtain ⟨a, ha, ha_drop⟩ := evalFrom_prefix_isSome hfst i
    obtain ⟨b, hb, hb_drop⟩ := evalFrom_prefix_isSome hsnd i
    refine ⟨a, b, ha, hb, (A.strictlyReaches_iff).mpr
      ⟨(A.isStronglyConnected_iff).mp hsc a b, fun hab => ?_⟩⟩
    subst hab
    rw [ha_drop] at hb_drop
    exact hne_end (Option.some.inj hb_drop)
  let Φ : PartialDFA.TwoTuplePath A := ⟨⟨.mid ⟨0, by omega⟩, .mid ⟨1, by omega⟩, hsr0⟩, w, hvalid⟩
  have hlen_exact : Φ.length = 2 * n ^ 2 + 4 * n - 6 := by
    rw [Φ.length_eq]
    change w.length = 2 * n ^ 2 + 4 * n - 6
    rw [hlen]
    set m := n - 1
    have hn_eq : n = m + 1 := by omega
    rw [hn_eq]
    have hsub : 3 * (m + 1) + 5 - m = 2 * m + 8 := by omega
    rw [hsub]
    exact (Nat.sub_eq_of_eq_add (by ring)).symm
  refine ⟨Φ, ?_, hlen_exact⟩
  rw [PartialDFA.TwoTuplePath.isSCCRestrictedPath_iff]
  intro i hi
  exact ⟨(A.sameSCC_iff).mpr
      ⟨(A.isStronglyConnected_iff).mp hsc _ _, (A.isStronglyConnected_iff).mp hsc _ _⟩,
    (A.sameSCC_iff).mpr
      ⟨(A.isStronglyConnected_iff).mp hsc _ _, (A.isStronglyConnected_iff).mp hsc _ _⟩⟩

/-! ## Theorem 7.4: Exact Quadratic Asymptotics & Refutation of `O(N^{1.5})` -/

/-- Existence of exact testability order for any locally testable DFA. -/
private theorem exists_isPreciselyKTestable {α : Type*} {Q : Type*} {A : PartialDFA α Q}
    (hlt : A.IsLocallyTestableAutomaton) :
    ∃ k : ℕ, PartialDFA.IsPreciselyKTestable k A := by
  classical
  have hex : ∃ k : ℕ, PartialDFA.IsKTestableAutomaton k A :=
    A.isLocallyTestableAutomaton_iff.mp hlt
  refine ⟨Nat.find hex, ?_⟩
  rw [PartialDFA.isPreciselyKTestable_iff]
  exact ⟨Nat.find_spec hex, fun m _ hlt' => Nat.find_min hex hlt'⟩

/-- **Theorem 7.4 (`main.tex:1086-1100`)**: for every `n ≥ 1`, `binaryAutomaton n` is a reduced,
strongly connected, locally testable DFA over a 2-letter alphabet (`Bool`, `Fintype.card = 2`)
with `N(n) = 5 * n + 8` states whose exact order of local testability `K(n)` satisfies:
1. `2 * n^2 + 4 * n - 4 ≤ K(n) ≤ ((5 * n + 8)^2 - (5 * n + 8)) / 2 + 1`,
2. `K(n) = Θ(N(n)^2)` (`Asymptotics.IsTheta Filter.atTop`),
3. `K(n) ≠ O(N(n)^{3/2})` (`¬ Asymptotics.IsBigO Filter.atTop` against `N(n) * √N(n)`), refuting
   the `O(N^{1.5})` conjecture of Kim–McNaughton–McCloskey (`main.tex:112-116`). -/
theorem theorem_7_4 :
    ∃ K : ℕ → ℕ,
      (∀ n, 1 ≤ n →
        Fintype.card (BinaryState n) = 5 * n + 8 ∧
        Fintype.card Bool = 2 ∧
        (binaryAutomaton n).IsReduced ∧
        (binaryAutomaton n).IsStronglyConnected ∧
        (binaryAutomaton n).IsLocallyTestableAutomaton ∧
        PartialDFA.IsPreciselyKTestable (K n) (binaryAutomaton n) ∧
        2 * n ^ 2 + 4 * n - 4 ≤ K n ∧
        K n ≤ ((5 * n + 8) ^ 2 - (5 * n + 8)) / 2 + 1) ∧
      Asymptotics.IsTheta Filter.atTop
        (fun n : ℕ => (K n : ℝ))
        (fun n : ℕ => ((5 * n + 8 : ℕ) : ℝ) ^ 2) ∧
      ¬ Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => (K n : ℝ))
        (fun n : ℕ => ((5 * n + 8 : ℕ) : ℝ) * Real.sqrt ((5 * n + 8 : ℕ) : ℝ)) := by
  classical
  have hpoint : ∀ n : ℕ, 1 ≤ n →
      ∃ k : ℕ,
        PartialDFA.IsPreciselyKTestable k (binaryAutomaton n) ∧
        2 * n ^ 2 + 4 * n - 4 ≤ k ∧
        k ≤ ((5 * n + 8) ^ 2 - (5 * n + 8)) / 2 + 1 := by
    intro n hn
    have hred := binaryAutomaton_isReduced hn
    have hlt := lemma_7_2 hn
    obtain ⟨k, hk⟩ := exists_isPreciselyKTestable hlt
    have hk_test : PartialDFA.IsKTestableAutomaton k (binaryAutomaton n) :=
      (PartialDFA.isPreciselyKTestable_iff.mp hk).1
    have hk_ge1 : 1 ≤ k :=
      (isKTestableLanguage_iff.mp (PartialDFA.isKTestableAutomaton_iff.mp hk_test)).1
    have hlb : 2 * n ^ 2 + 4 * n - 4 ≤ k := by
      obtain ⟨Φ, hres, hlen⟩ := lemma_7_3 hn
      by_contra hlt_k
      push Not at hlt_k
      have hlen_ge : k - 1 ≤ Φ.length := by
        have : 1 ≤ n ^ 2 := by nlinarith
        omega
      have hnot := lemma_3_4_automaton hred hlt hk_ge1 (Φ.take (k - 1) hlen_ge)
        (hres.take hlen_ge) (by simp)
      exact hnot hk_test
    have hub : k ≤ ((5 * n + 8) ^ 2 - (5 * n + 8)) / 2 + 1 := by
      have h52 := (theorem_5_2_automaton hred hlt).2
      rw [binaryState_card n] at h52
      by_contra hgt
      push Not at hgt
      exact (PartialDFA.isPreciselyKTestable_iff.mp hk).2
        (((5 * n + 8) ^ 2 - (5 * n + 8)) / 2 + 1) (by omega) (by omega) h52
    exact ⟨k, hk, hlb, hub⟩
  let K : ℕ → ℕ := fun n => if h : 1 ≤ n then Classical.choose (hpoint n h) else 0
  have hK : ∀ n, 1 ≤ n →
      PartialDFA.IsPreciselyKTestable (K n) (binaryAutomaton n) ∧
      2 * n ^ 2 + 4 * n - 4 ≤ K n ∧
      K n ≤ ((5 * n + 8) ^ 2 - (5 * n + 8)) / 2 + 1 := by
    intro n hn
    simp only [K, hn, ↓reduceDIte]
    exact Classical.choose_spec (hpoint n hn)
  refine ⟨K, fun n hn => ?_, ?_, ?_⟩
  · obtain ⟨hprec, hlb, hub⟩ := hK n hn
    exact ⟨binaryState_card n, Fintype.card_bool, binaryAutomaton_isReduced hn,
      lemma_7_1 hn, lemma_7_2 hn, hprec, hlb, hub⟩
  · -- `IsTheta`: `K n = O((5n+8)^2)` and `(5n+8)^2 = O(K n)`.
    constructor
    · rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      obtain ⟨_, _, hub⟩ := hK n hn
      have hle_nat : K n ≤ (5 * n + 8) ^ 2 := by
        have hsq : 2 ≤ (5 * n + 8) ^ 2 - (5 * n + 8) := by
          have h1 : (5 * n + 8) ^ 2 = (5 * n + 8) * (5 * n + 8) := Nat.pow_two _
          have h2 : 2 * (5 * n + 8) ≤ (5 * n + 8) * (5 * n + 8) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        omega
      have hle_real : (K n : ℝ) ≤ ((5 * n + 8 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hle_nat
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _), one_mul]
      exact hle_real
    · rw [Asymptotics.isBigO_iff]
      refine ⟨25, Filter.eventually_atTop.mpr ⟨8, fun n hn => ?_⟩⟩
      obtain ⟨_, hlb, _⟩ := hK n (by omega)
      have hle_nat : (5 * n + 8) ^ 2 ≤ 25 * K n := by
        have h1 : (5 * n + 8) ^ 2 ≤ 25 * (2 * n ^ 2 + 4 * n - 4) := by
          have hsub : 4 ≤ 2 * n ^ 2 + 4 * n := by omega
          have hmul : 25 * (2 * n ^ 2 + 4 * n - 4) + 100 = 25 * (2 * n ^ 2 + 4 * n) := by
            rw [Nat.mul_sub, Nat.sub_add_cancel (by omega)]
          have h2 : (5 * n + 8) ^ 2 + 100 ≤ 25 * (2 * n ^ 2 + 4 * n) := by
            have hn2 : 64 ≤ n ^ 2 := by
              have : 8 * 8 ≤ n * n := Nat.mul_le_mul hn hn
              simpa [Nat.pow_two] using this
            have hlin : (5 * n + 8) ^ 2 + 100 = 25 * n ^ 2 + 80 * n + 164 := by ring
            have hrhs : 25 * (2 * n ^ 2 + 4 * n) = 50 * n ^ 2 + 100 * n := by ring
            omega
          omega
        exact le_trans h1 (Nat.mul_le_mul_left 25 hlb)
      have hle_real : ((5 * n + 8 : ℕ) : ℝ) ^ 2 ≤ 25 * (K n : ℝ) := by exact_mod_cast hle_nat
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact hle_real
  · -- Refutation of `O(N^{3/2})`: `K n ≥ n^2`, while `N * √N ≤ 13 * n * √(13 * n)`.
    intro hbigO
    rw [Asymptotics.isBigO_iff] at hbigO
    obtain ⟨C, hEv⟩ := hbigO
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hEv
    obtain ⟨M, hM⟩ := exists_nat_gt (max C 1)
    let n := max (max N₀ 10) (400 * M ^ 2)
    have hn_ge_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn_ge_10 : 10 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hn_ge_M : 400 * M ^ 2 ≤ n := le_max_right _ _
    have hineq := hN₀ n hn_ge_N₀
    obtain ⟨_, hlb, _⟩ := hK n (by omega)
    have hKn_ge : n ^ 2 ≤ K n := by
      have h1 : 4 ≤ 4 * n := by omega
      have : 2 * n ^ 2 + 4 * n - 4 = 2 * n ^ 2 + (4 * n - 4) := by omega
      omega
    have hKn_real : (n : ℝ) ^ 2 ≤ (K n : ℝ) := by exact_mod_cast hKn_ge
    have hC_lt : C < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
    have hM_pos : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
    have hN_le : ((5 * n + 8 : ℕ) : ℝ) ≤ 6 * (n : ℝ) := by
      have : 5 * n + 8 ≤ 6 * n := by omega
      exact_mod_cast this
    have hsqrt_le : Real.sqrt ((5 * n + 8 : ℕ) : ℝ) ≤ Real.sqrt (6 * (n : ℝ)) :=
      Real.sqrt_le_sqrt hN_le
    have hnn_rhs : 0 ≤ ((5 * n + 8 : ℕ) : ℝ) * Real.sqrt ((5 * n + 8 : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnn_rhs] at hineq
    have h1 : (n : ℝ) ^ 2 ≤ (M : ℝ) * (6 * (n : ℝ) * Real.sqrt (6 * (n : ℝ))) := by
      have hprod : ((5 * n + 8 : ℕ) : ℝ) * Real.sqrt ((5 * n + 8 : ℕ) : ℝ) ≤
          6 * (n : ℝ) * Real.sqrt (6 * (n : ℝ)) :=
        mul_le_mul hN_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      exact le_trans hKn_real (le_trans hineq
        (le_trans (mul_le_mul_of_nonneg_right (le_of_lt hC_lt) hnn_rhs)
          (mul_le_mul_of_nonneg_left hprod (by positivity))))
    -- Square both sides: `n^4 ≤ 216 * M^2 * n^3`, contradicting `n ≥ 400 * M^2`!
    have hsq : ((n : ℝ) ^ 2) ^ 2 ≤
        ((M : ℝ) * (6 * (n : ℝ) * Real.sqrt (6 * (n : ℝ)))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hsq_rhs : ((M : ℝ) * (6 * (n : ℝ) * Real.sqrt (6 * (n : ℝ)))) ^ 2 =
        216 * (M : ℝ) ^ 2 * (n : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq_rhs] at hsq
    have h400 : (400 : ℝ) * (M : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn_ge_M
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    have hcontra : 216 * (M : ℝ) ^ 2 * (n : ℝ) ^ 3 < ((n : ℝ) ^ 2) ^ 2 := by
      have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      have hlt1 : 216 * (M : ℝ) ^ 2 < (n : ℝ) := by linarith
      have hlt2 := mul_lt_mul_of_pos_right hlt1 hn3_pos
      have hpow : (n : ℝ) * (n : ℝ) ^ 3 = ((n : ℝ) ^ 2) ^ 2 := by ring
      rwa [hpow] at hlt2
    exact not_lt_of_ge hsq hcontra

end Papers.arxiv_2011_06253
