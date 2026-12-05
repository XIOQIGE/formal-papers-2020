module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Haase, Jakub Różycki, "On the Expressiveness of Büchi Arithmetic", arXiv:2010.12892
(v3), https://arxiv.org/abs/2010.12892. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.ModelTheory.Arithmetic.ParametricCounting
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2010_12892.BuchiSyntax

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Automata for Diophantine-Valuation Systems and Quasi-Polynomial Cycle Counting

Formalizes the first half of Section 3 (Lemma 1 `lem:reach-char` through Lemma 4
`lem:dfa-properties`, lines 536–730 of `main.tex`, `arXiv:2010.12892v3`) of Haase and Różycki
(2021):
- Linear Diophantine systems $S\colon \mat A \cdot \vec x = \vec c$ (`LinearDiophantineSystem`),
  the partial automaton $A(S)$ on $\mathbb{Z}^m$ with $\delta(\vec q, \vec u) = p \cdot \vec q +
  \mat A \cdot \vec u$, and its finite-state bounded restriction `linearSystemDFA`.
- Algebraic reachability characterization `reach_linearSystemPartialDFA_iff`
  ($\vec q \xrightarrow{w} \vec r \iff
  \vec r = p^n \vec q + \mat A \cdot \llbracket w \rrbracket_p$)
  and witness `erratum_reach_char_swapped_states` for the swapped $\vec q \leftrightarrow \vec r$
  equation in Lemma 1 (`lem:reach-char`, lines 562–568, equation at lines 566–567).
- Valuation constraint DFA $A(V_p(x_i, y_i))$ (`vpPairPartialDFA`) and product automaton $A(S_V)$
  for systems of linear Diophantine equations with valuation constraints (`SystemEqVal`).
- Cycle-projection counting function $C_{q, x}(n)$ (`cycleProjCount`), Woods quasi-polynomiality
  for linear Diophantine cycles (`cycleProjCount_linear_eventuallyQuasiPoly`, Lemma 2 `lem:eq-eqp`),
  lifting to valuation-constrained cycles (`cycleProjCount_val_eventuallyQuasiPoly`,
  Lemma 3 `lem:eqv-eqp`), and the bounded-vs-non-constant cycle dichotomy
  (`valDFA_cycle_dichotomy`, Lemma 4 `lem:dfa-properties`).

## Main declarations

- `Papers.arxiv_2010_12892.LinearDiophantineSystem`,
  `Papers.arxiv_2010_12892.linearSystemPartialDFA`,
  `Papers.arxiv_2010_12892.linearSystemDFA`,
  `Papers.arxiv_2010_12892.reach_linearSystemPartialDFA_iff`,
  `Papers.arxiv_2010_12892.erratum_reach_char_swapped_states`.
- `Papers.arxiv_2010_12892.vpPairPartialDFA`,
  `Papers.arxiv_2010_12892.accepts_vpPairPartialDFA_iff`,
  `Papers.arxiv_2010_12892.SystemEqVal`,
  `Papers.arxiv_2010_12892.SystemEqVal.toDFA`.
- `Papers.arxiv_2010_12892.cycleProjCount`,
  `Papers.arxiv_2010_12892.cycleProjCount_linear_eventuallyQuasiPoly`,
  `Papers.arxiv_2010_12892.cycleProjCount_val_eventuallyQuasiPoly`,
  `Papers.arxiv_2010_12892.valDFA_cycle_dichotomy`.

## Source correspondence

- `main.tex` (`arXiv:2010.12892v3`, Section 3, lines 536–730):
  Lemma 1 (`lem:reach-char`), Lemma 2 (`lem:eq-eqp`), Lemma 3 (`lem:eqv-eqp`), and
  Lemma 4 (`lem:dfa-properties`).

## Formalization notes

- In Lemma 1 (`lem:reach-char`, lines 562–568, equation at lines 566–567), the reachability
  equation for $\vec q \xrightarrow{w} \vec r$ under
  $\delta(\vec q, \vec u) = p \cdot \vec q + \mat A \cdot \vec u$ is written as
  $\vec q = \vec r \cdot y + \mat A \cdot \vec x$ with $\vec q$ and $\vec r$ swapped;
  the forward recurrence gives $\vec r = y \cdot \vec q + \mat A \cdot \vec x$.
  Verified via `erratum_reach_char_swapped_states` and proved in amended form in
  `reach_linearSystemPartialDFA_iff`.
- In the state-bound remark preceding Lemma 1 (lines 551–553), the text writes
  $\|\vec q\|_\infty \le \|\mat A\|_{1,\infty}$ and $\|\vec q\|_\infty \le \|\vec c\|_\infty$
  (which fails when $\vec c = \vec 0$); `BoundedLinearState` uses the valid additive bound
  $\|\vec q\|_\infty \le \|\mat A\|_{1,\infty} + \|\vec c\|_\infty$.
-/

@[expose] public section

namespace Papers.arxiv_2010_12892

open Finset FirstOrder FirstOrder.Language Polynomial

/-! ### 1. Linear Diophantine Systems and Reachability in $A(S)$ -/

/-- System of linear Diophantine equations $S\colon \mat A \cdot \vec x = \vec c$ with
$\mat A \in \mathbb{Z}^{m \times d}$ and $\vec c \in \mathbb{Z}^m$. -/
structure LinearDiophantineSystem (m d : ℕ) where
  /-- Constraint matrix $\mat A \in \mathbb{Z}^{m \times d}$. -/
  mat : Matrix (Fin m) (Fin d) ℤ
  /-- Right-hand side vector $\vec c \in \mathbb{Z}^m$. -/
  rhs : Fin m → ℤ

namespace LinearDiophantineSystem

variable {m d : ℕ} (S : LinearDiophantineSystem m d)

/-- Matrix-vector product $(\mat A \cdot \vec x)_i = \sum_{j < d} A_{ij} x_j$ over `ℤ`. -/
def mulVecInt (x : Fin d → ℤ) (i : Fin m) : ℤ :=
  ∑ j : Fin d, S.mat i j * x j

/-- Definitional unfolding of `LinearDiophantineSystem.mulVecInt`. -/
theorem mulVecInt_def (x : Fin d → ℤ) (i : Fin m) :
    S.mulVecInt x i = ∑ j : Fin d, S.mat i j * x j := rfl

/-- Satisfaction of $\mat A \cdot \vec x = \vec c$ by `x : Fin d → ℕ`. -/
def Solves (x : Fin d → ℕ) : Prop :=
  ∀ i : Fin m, S.mulVecInt (fun j ↦ (x j : ℤ)) i = S.rhs i

/-- One-infinity matrix norm $\norm{\mat A}_{1,\infty} = \max_{i < m} \sum_{j < d} |A_{ij}|$. -/
def matOneInfNorm : ℕ :=
  Finset.univ.sup fun i : Fin m ↦ ∑ j : Fin d, (S.mat i j).natAbs

/-- Infinity norm $\norm{\vec c}_\infty = \max_{i < m} |c_i|$. -/
def rhsInfNorm : ℕ :=
  Finset.univ.sup fun i : Fin m ↦ (S.rhs i).natAbs

/-- Row-sum bound `|(A x)_i| ≤ ‖A‖_{1,∞} * M` whenever `0 ≤ x_j ≤ M` for all `j`. -/
theorem abs_mulVecInt_le_of_le {x : Fin d → ℕ} {M : ℕ} (hx : ∀ j : Fin d, x j ≤ M) (i : Fin m) :
    (S.mulVecInt (fun j ↦ (x j : ℤ)) i).natAbs ≤ S.matOneInfNorm * M := by
  have h1 : (S.mulVecInt (fun j ↦ (x j : ℤ)) i).natAbs ≤
      ∑ j : Fin d, (S.mat i j).natAbs * x j := by
    dsimp only [mulVecInt]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.add_le_add_left ih _
  have h2 : ∑ j : Fin d, (S.mat i j).natAbs * x j ≤
      (∑ j : Fin d, (S.mat i j).natAbs) * M := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (hx j)
  have h3 : ∑ j : Fin d, (S.mat i j).natAbs ≤ S.matOneInfNorm :=
    Finset.le_sup (f := fun r : Fin m ↦ ∑ j : Fin d, (S.mat r j).natAbs) (Finset.mem_univ i)
  exact h1.trans (h2.trans (Nat.mul_le_mul_right M h3))

end LinearDiophantineSystem

/-- Partial automaton $A(S)$ on state space `Fin m → ℤ` with transition
$\delta(\vec q, \vec u) = p \cdot \vec q + \mat A \cdot \vec u$, initial state $\vec 0$, and
accepting state $\{\vec c\}$. -/
def linearSystemPartialDFA (p : ℕ) {m d : ℕ} (S : LinearDiophantineSystem m d) :
    PartialDFA (Fin m → ℤ) (Fin d → Fin p) where
  step q u := some fun i : Fin m ↦ (p : ℤ) * q i + S.mulVecInt (fun j ↦ ((u j).val : ℤ)) i
  start := fun _ ↦ 0
  accept := {S.rhs}

/-- **Amended Lemma 1** (`lem:reach-char`, lines 562–568 of `main.tex`): for any
$\vec q, \vec r \in \mathbb{Z}^m$ and $w \in (\Sigma_p^d)^n$ ($2 \le p$),
$\vec q \xrightarrow{w}_{A(S)} \vec r$ if and only if
$\vec r = p^n \cdot \vec q + \mat A \cdot \llbracket w \rrbracket_p$. -/
theorem reach_linearSystemPartialDFA_iff {p : ℕ} (hp : 2 ≤ p) {m d : ℕ}
    (S : LinearDiophantineSystem m d) (q r : Fin m → ℤ) (w : List (Fin d → Fin p)) :
    (linearSystemPartialDFA p S).Reaches q w r ↔
      ∃ y : ℕ, (∀ i : Fin m, r i = (y : ℤ) * q i +
        S.mulVecInt (fun j ↦ (evalTupleMSD p w j : ℤ)) i) ∧
        (∀ j : Fin d, evalTupleMSD p w j < y) ∧ y = p ^ w.length := by
  have hstep : ∀ (u : List (Fin d → Fin p)) (q₀ r₀ : Fin m → ℤ),
      (linearSystemPartialDFA p S).Reaches q₀ u r₀ ↔
        ∀ i : Fin m, r₀ i = ((p ^ u.length : ℕ) : ℤ) * q₀ i +
          S.mulVecInt (fun j ↦ (evalTupleMSD p u j : ℤ)) i := by
    intro u
    induction u with
    | nil =>
      intro q₀ r₀
      simp only [PartialDFA.reaches_nil, List.length_nil, pow_zero, Nat.cast_one, one_mul,
        evalTupleMSD, List.map_nil, evalWordMSD_nil, Nat.cast_zero,
        LinearDiophantineSystem.mulVecInt, mul_zero, Finset.sum_const_zero, add_zero]
      exact ⟨fun h i ↦ by rw [h], fun h ↦ funext fun i ↦ (h i).symm⟩
    | cons a u ih =>
      intro q₀ r₀
      rw [PartialDFA.reaches_cons]
      have hstep1 : ∀ q₁, (linearSystemPartialDFA p S).step q₀ a = some q₁ ↔
          q₁ = fun i : Fin m ↦ (p : ℤ) * q₀ i + S.mulVecInt (fun j ↦ ((a j).val : ℤ)) i := by
        intro q₁; simp [linearSystemPartialDFA, eq_comm]
      simp only [hstep1, ih]
      constructor
      · rintro ⟨s, rfl, h⟩ i
        have hi := h i
        simp only [List.length_cons, pow_succ', Nat.cast_mul, evalTupleMSD, List.map_cons,
          List.length_map, evalWordMSD_cons, Nat.cast_add, LinearDiophantineSystem.mulVecInt,
          mul_add, Finset.sum_add_distrib] at hi ⊢
        have hsum_eq : ∑ j : Fin d, S.mat i j * (((a j).val : ℤ) * ((p ^ u.length : ℕ) : ℤ)) =
            ((p ^ u.length : ℕ) : ℤ) * ∑ j : Fin d, S.mat i j * ((a j).val : ℤ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hgoal_eq : (↑p * ↑(p ^ u.length) * q₀ i +
            (∑ x : Fin d, S.mat i x * (((a x).val : ℤ) * ((p ^ u.length : ℕ) : ℤ)) +
              ∑ x : Fin d, S.mat i x * (evalWordMSD p (u.map (· x)) : ℤ))) =
            ((p ^ u.length : ℕ) : ℤ) * ((p : ℤ) * q₀ i) +
              ((p ^ u.length : ℕ) : ℤ) * ∑ x : Fin d, S.mat i x * ((a x).val : ℤ) +
              ∑ j : Fin d, S.mat i j * (evalWordMSD p (u.map (· j)) : ℤ) := by
          rw [hsum_eq]; ring
        rw [hgoal_eq]; exact hi
      · intro h
        refine ⟨_, rfl, fun i ↦ ?_⟩
        have hi := h i
        simp only [List.length_cons, pow_succ', Nat.cast_mul, evalTupleMSD, List.map_cons,
          List.length_map, evalWordMSD_cons, Nat.cast_add, LinearDiophantineSystem.mulVecInt,
          mul_add, Finset.sum_add_distrib] at hi ⊢
        have hsum_eq : ∑ j : Fin d, S.mat i j * (((a j).val : ℤ) * ((p ^ u.length : ℕ) : ℤ)) =
            ((p ^ u.length : ℕ) : ℤ) * ∑ j : Fin d, S.mat i j * ((a j).val : ℤ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hgoal_eq : (↑p * ↑(p ^ u.length) * q₀ i +
            (∑ x : Fin d, S.mat i x * (((a x).val : ℤ) * ((p ^ u.length : ℕ) : ℤ)) +
              ∑ x : Fin d, S.mat i x * (evalWordMSD p (u.map (· x)) : ℤ))) =
            ((p ^ u.length : ℕ) : ℤ) * ((p : ℤ) * q₀ i) +
              ((p ^ u.length : ℕ) : ℤ) * ∑ x : Fin d, S.mat i x * ((a x).val : ℤ) +
              ∑ j : Fin d, S.mat i j * (evalWordMSD p (u.map (· j)) : ℤ) := by
          rw [hsum_eq]; ring
        rw [← hgoal_eq]; exact hi
  rw [hstep]
  constructor
  · intro h
    exact ⟨p ^ w.length, h, fun j ↦ evalTupleMSD_lt_pow hp w j, rfl⟩
  · rintro ⟨y, hy, _, rfl⟩
    exact hy

/-- **Witness for Lemma 1** (`lem:reach-char`, lines 566–567 of `main.tex`): for $m = 1, d = 1$,
$\mat A = (1)$, $p = 2$, $w = [1]$, $\vec q = (0)$, and $\vec r = (1)$, we have
$\vec q \xrightarrow{w}_{A(S)} \vec r$ and $\llbracket w \rrbracket_2 = (1)$, whereas the source
equation $\vec q = 2 \cdot \vec r + \mat A \cdot \vec x$ gives $(0) = 2 \cdot (1) + 1 \cdot (1) =
(3)$, which is false. -/
theorem erratum_reach_char_swapped_states :
    let S : LinearDiophantineSystem 1 1 := ⟨fun _ _ ↦ 1, fun _ ↦ 1⟩
    let q : Fin 1 → ℤ := fun _ ↦ 0
    let r : Fin 1 → ℤ := fun _ ↦ 1
    let w : List (Fin 1 → Fin 2) := [fun _ ↦ 1]
    (linearSystemPartialDFA 2 S).Reaches q w r ∧
      evalTupleMSD 2 w 0 = 1 ∧
      q 0 ≠ (2 ^ w.length : ℤ) * r 0 + S.mulVecInt (fun j ↦ (evalTupleMSD 2 w j : ℤ)) 0 := by
  refine ⟨⟨fun _ ↦ 1, rfl, rfl⟩, rfl, ?_⟩
  decide

/-- Bounded state space $\{\vec q \in \mathbb{Z}^m \mid \norm{\vec q}_\infty \le
\norm{\mat A}_{1,\infty} + \norm{\vec c}_\infty\}$ for $A(S)$. -/
abbrev BoundedLinearState {m d : ℕ} (S : LinearDiophantineSystem m d) : Type :=
  {q : Fin m → ℤ // ∀ i : Fin m, (q i).natAbs ≤ S.matOneInfNorm + S.rhsInfNorm}

/-- Finite-state restriction `linearSystemDFA p S` of $A(S)$ to `BoundedLinearState S`. -/
def linearSystemDFA (p : ℕ) {m d : ℕ} (S : LinearDiophantineSystem m d) :
    PartialDFA (BoundedLinearState S) (Fin d → Fin p) where
  step q u :=
    let q' : Fin m → ℤ := fun i ↦ (p : ℤ) * q.1 i + S.mulVecInt (fun j ↦ ((u j).val : ℤ)) i
    if h : ∀ i : Fin m, (q' i).natAbs ≤ S.matOneInfNorm + S.rhsInfNorm then
      some ⟨q', h⟩
    else none
  start := ⟨fun _ ↦ 0, fun _ ↦ by simp⟩
  accept := {q : BoundedLinearState S | q.1 = S.rhs}

/-- Every state along an accepting run of `linearSystemPartialDFA p S` remains inside
`BoundedLinearState S` (`2 ≤ p`). -/
theorem mem_boundedLinearState_of_reaches_rhs {p : ℕ} (hp : 2 ≤ p) {m d : ℕ}
    (S : LinearDiophantineSystem m d) {q : Fin m → ℤ} {v : List (Fin d → Fin p)}
    (hv : (linearSystemPartialDFA p S).Reaches q v S.rhs) (i : Fin m) :
    (q i).natAbs ≤ S.matOneInfNorm + S.rhsInfNorm := by
  obtain ⟨y, hy, hxlt, rfl⟩ := (reach_linearSystemPartialDFA_iff hp S q S.rhs v).mp hv
  have hyi := hy i
  have hp_pos : 0 < p ^ v.length := Nat.pow_pos (by omega)
  have hmul : (p ^ v.length) * (q i).natAbs ≤
      S.rhsInfNorm + S.matOneInfNorm * (p ^ v.length - 1) := by
    have heq_sub : ((p ^ v.length : ℕ) : ℤ) * q i =
        S.rhs i - S.mulVecInt (fun j ↦ (evalTupleMSD p v j : ℤ)) i := by linarith
    have habs : (((p ^ v.length : ℕ) : ℤ) * q i).natAbs = (p ^ v.length) * (q i).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [← habs, heq_sub]
    refine (Int.natAbs_sub_le _ _).trans ?_
    have hrhs : (S.rhs i).natAbs ≤ S.rhsInfNorm :=
      Finset.le_sup (f := fun r : Fin m ↦ (S.rhs r).natAbs) (Finset.mem_univ i)
    have hmat := S.abs_mulVecInt_le_of_le (fun j ↦ Nat.le_pred_of_lt (hxlt j)) i
    exact Nat.add_le_add hrhs hmat
  have hlt_rhs : S.rhsInfNorm < (p ^ v.length) * (S.rhsInfNorm + 1) := by
    have h1 : 1 ≤ p ^ v.length := hp_pos
    nlinarith
  have hlt_mat : S.matOneInfNorm * (p ^ v.length - 1) ≤ (p ^ v.length) * S.matOneInfNorm := by
    nlinarith [Nat.sub_le (p ^ v.length) 1]
  have htot : (p ^ v.length) * (q i).natAbs <
      (p ^ v.length) * (S.matOneInfNorm + S.rhsInfNorm + 1) := by
    calc (p ^ v.length) * (q i).natAbs
        ≤ S.rhsInfNorm + S.matOneInfNorm * (p ^ v.length - 1) := hmul
      _ < (p ^ v.length) * (S.rhsInfNorm + 1) + (p ^ v.length) * S.matOneInfNorm := by omega
      _ = (p ^ v.length) * (S.matOneInfNorm + S.rhsInfNorm + 1) := by ring
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left htot)

/-- Acceptance in `linearSystemDFA p S` coincides with solving `S` (`2 ≤ p`). -/
theorem mem_linearSystemDFA_accepts_iff {p : ℕ} (hp : 2 ≤ p) {m d : ℕ}
    (S : LinearDiophantineSystem m d) (w : List (Fin d → Fin p)) :
    w ∈ (linearSystemDFA p S).accepts ↔ S.Solves (evalTupleMSD p w) := by
  have hreach_iff : ∀ (q : BoundedLinearState S) (u : List (Fin d → Fin p)),
      (∃ r ∈ (linearSystemDFA p S).accept, (linearSystemDFA p S).Reaches q u r) ↔
        (linearSystemPartialDFA p S).Reaches q.1 u S.rhs := by
    intro q u
    induction u generalizing q with
    | nil =>
      simp only [PartialDFA.reaches_nil, linearSystemDFA, Set.mem_ofPred_eq]
      exact ⟨fun ⟨r, hr, hqr⟩ ↦ hqr ▸ hr, fun hq ↦ ⟨q, hq, rfl⟩⟩
    | cons a u ih =>
      have hstep_iff : ∀ (s : BoundedLinearState S),
          (linearSystemDFA p S).step q a = some s ↔
            ∃ hbd : ∀ i : Fin m,
              ((p : ℤ) * q.1 i + S.mulVecInt (fun j ↦ ((a j).val : ℤ)) i).natAbs ≤
                S.matOneInfNorm + S.rhsInfNorm,
              s = ⟨fun i : Fin m ↦ (p : ℤ) * q.1 i + S.mulVecInt (fun j ↦ ((a j).val : ℤ)) i,
                hbd⟩ := by
        intro s
        dsimp only [linearSystemDFA]
        rw [Option.dite_none_right_eq_some]
        simp only [Option.some.injEq, eq_comm]
      simp only [PartialDFA.reaches_cons]
      constructor
      · rintro ⟨r, hr_acc, s, hstep, hr⟩
        obtain ⟨hbd, hs_eq⟩ := (hstep_iff s).mp hstep
        rw [hs_eq] at hr
        exact ⟨_, rfl, (ih _).mp ⟨r, hr_acc, hr⟩⟩
      · rintro ⟨q', hstep, hreach⟩
        have hq'_eq : q' = fun i : Fin m ↦
            (p : ℤ) * q.1 i + S.mulVecInt (fun j ↦ ((a j).val : ℤ)) i :=
          Option.some.inj hstep.symm
        subst hq'_eq
        have hbd : ∀ i : Fin m,
            ((p : ℤ) * q.1 i + S.mulVecInt (fun j ↦ ((a j).val : ℤ)) i).natAbs ≤
              S.matOneInfNorm + S.rhsInfNorm :=
          mem_boundedLinearState_of_reaches_rhs hp S hreach
        let s' : BoundedLinearState S :=
          ⟨fun i : Fin m ↦ (p : ℤ) * q.1 i + S.mulVecInt (fun j ↦ ((a j).val : ℤ)) i, hbd⟩
        obtain ⟨r, hr_acc, hr_reach⟩ := (ih s').mpr hreach
        exact ⟨r, hr_acc, s', (hstep_iff s').mpr ⟨hbd, rfl⟩, hr_reach⟩
  rw [PartialDFA.mem_accepts_iff, hreach_iff, reach_linearSystemPartialDFA_iff hp]
  constructor
  · rintro ⟨y, hy, _, rfl⟩ i
    have hyi := hy i
    simp only [linearSystemDFA, mul_zero, zero_add] at hyi
    exact hyi.symm
  · intro hsol
    refine ⟨p ^ w.length, fun i ↦ ?_, fun j ↦ evalTupleMSD_lt_pow hp w j, rfl⟩
    simp only [linearSystemDFA, mul_zero, zero_add]
    exact (hsol i).symm

/-! ### 2. Valuation Automaton $A(V_p(x, y))$ and Product Automaton $A(S_V)$ -/

/-- Two-state DFA $A(V_p(x_i, y_i))$ on `{0, 1}` (`Fin 2`) recognizing MSD words where
$V_p(x_i, y_i)$ holds (lines 645–658 of `main.tex`). -/
def vpPairPartialDFA (p d : ℕ) (ix iy : Fin d) : PartialDFA (Fin 2) (Fin d → Fin p) where
  step
    | 0, u =>
      if (u ix).val = 0 then some 0
      else if (u ix).val = 1 ∧ 0 < (u iy).val then some 1
      else none
    | 1, u =>
      if (u ix).val = 0 ∧ (u iy).val = 0 then some 1
      else none
  start := 0
  accept := {1}

private lemma reaches_vpPair_one_iff (p d : ℕ) (ix iy : Fin d) (w : List (Fin d → Fin p)) :
    (vpPairPartialDFA p d ix iy).Reaches 1 w 1 ↔
      ∀ u ∈ w, (u ix).val = 0 ∧ (u iy).val = 0 := by
  induction w with
  | nil => simp [vpPairPartialDFA]
  | cons a w ih =>
    rw [PartialDFA.reaches_cons]
    have hstep1 : ∀ s : Fin 2, (vpPairPartialDFA p d ix iy).step 1 a = some s ↔
        ((a ix).val = 0 ∧ (a iy).val = 0) ∧ s = 1 := by
      intro s
      dsimp only [vpPairPartialDFA]
      split_ifs with ha <;> simp [ha, eq_comm]
    simp only [hstep1, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨s, ⟨ha, hs1⟩, hw⟩ ↦ ⟨ha, ih.mp (hs1 ▸ hw)⟩,
      fun ⟨ha, hw⟩ ↦ ⟨1, ⟨ha, rfl⟩, ih.mpr hw⟩⟩

private lemma powVal_mul_pow_add_of_lt {p : ℕ} (hp : 2 ≤ p) {k q r : ℕ}
    (hr : 0 < r) (hrk : r < p ^ k) :
    Nat.powVal p (q * p ^ k + r) = Nat.powVal p r := by
  induction k generalizing q r with
  | zero => simp at hrk; omega
  | succ k ih =>
    have hp0 : 0 < p := by omega
    by_cases hmod : r % p = 0
    · obtain ⟨r', rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hr'pos : 0 < r' := Nat.pos_of_mul_pos_left hr
      have hr'lt : r' < p ^ k := by
        rw [pow_succ'] at hrk
        exact Nat.lt_of_mul_lt_mul_left hrk
      have hsplit : q * p ^ (k + 1) + p * r' = p * (q * p ^ k + r') := by
        rw [pow_succ']; ring
      rw [hsplit, Nat.powVal_mul_left hp, Nat.powVal_mul_left hp, ih hr'pos hr'lt]
    · have hmod_pos : 0 < r % p := Nat.pos_of_ne_zero hmod
      have hmod_lt : r % p < p := Nat.mod_lt r hp0
      have hsplit : q * p ^ (k + 1) + r = p * (q * p ^ k + r / p) + r % p := by
        have hdiv := Nat.div_add_mod r p
        rw [pow_succ']; linarith
      rw [hsplit, Nat.powVal_mul_add_of_lt hp (q * p ^ k + r / p) hmod_pos hmod_lt,
        Nat.powVal_eq_one_of_not_dvd (Nat.dvd_iff_mod_eq_zero.not.mpr hmod)]

private lemma evalTupleMSD_def (p : ℕ) {d : ℕ} (w : List (Fin d → Fin p)) (j : Fin d) :
    evalTupleMSD p w j = evalWordMSD p (w.map (· j)) := rfl

/-- Exact language characterization of `vpPairPartialDFA p d ix iy` (`2 ≤ p`): a word `w` is
accepted iff `0 < evalTupleMSD p w iy` and
`evalTupleMSD p w ix = Nat.powVal p (evalTupleMSD p w iy)`. -/
theorem accepts_vpPairPartialDFA_iff {p : ℕ} (hp : 2 ≤ p) (d : ℕ) (ix iy : Fin d)
    (w : List (Fin d → Fin p)) :
    w ∈ (vpPairPartialDFA p d ix iy).accepts ↔
      0 < evalTupleMSD p w iy ∧
        evalTupleMSD p w ix = Nat.powVal p (evalTupleMSD p w iy) := by
  have hp0 : 0 < p := by omega
  have hpow_mul : ∀ (c m : ℕ), ¬ p ∣ c → Nat.powVal p (c * p ^ m) = p ^ m := by
    intro c m hc
    induction m with
    | zero => simp [Nat.powVal_eq_one_of_not_dvd hc]
    | succ k ihk =>
      rw [pow_succ', ← Nat.mul_assoc, Nat.mul_comm c p, Nat.mul_assoc,
        Nat.powVal_mul_left hp, ihk]
  have hzero_all : ∀ l : List (Fin d → Fin p),
      (∀ u ∈ l, (u ix).val = 0 ∧ (u iy).val = 0) →
        evalWordMSD p (l.map (· ix)) = 0 ∧ evalWordMSD p (l.map (· iy)) = 0 := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons b t iht =>
      intro hall
      obtain ⟨hx, hy⟩ := iht fun c hc ↦ hall c (List.mem_cons_of_mem b hc)
      rw [List.map_cons, List.map_cons, evalWordMSD_cons, evalWordMSD_cons,
        (hall b List.mem_cons_self).1, (hall b List.mem_cons_self).2]
      simp [hx, hy]
  simp only [PartialDFA.mem_accepts_iff, vpPairPartialDFA, Set.mem_singleton_iff,
    exists_eq_left]
  induction w with
  | nil =>
    simp [evalTupleMSD_def]
  | cons a w ih =>
    rw [PartialDFA.reaches_cons]
    dsimp only [vpPairPartialDFA]
    split_ifs with h0 h1
    · simp only [Option.some.injEq]
      simp only [evalTupleMSD_def, List.map_cons, List.length_map, evalWordMSD_cons, h0,
        Nat.zero_mul, Nat.zero_add]
      have hlt_x : evalWordMSD p (w.map (· ix)) < p ^ w.length := by
        simpa using evalWordMSD_lt_pow hp (w.map (· ix))
      have hlt_y : evalWordMSD p (w.map (· iy)) < p ^ w.length := by
        simpa using evalWordMSD_lt_pow hp (w.map (· iy))
      constructor
      · rintro ⟨s, rfl, hw⟩
        obtain ⟨hy_rem_pos, heq_rem⟩ := ih.mp hw
        simp only [evalTupleMSD_def] at hy_rem_pos heq_rem
        refine ⟨by omega, ?_⟩
        rw [powVal_mul_pow_add_of_lt hp hy_rem_pos hlt_y]
        exact heq_rem
      · rintro ⟨hypos, heq⟩
        have hnot_dvd : ¬ p ^ w.length ∣
            (a iy).val * p ^ w.length + evalWordMSD p (w.map (· iy)) := by
          rw [Nat.pow_dvd_iff_le_powVal hp hypos w.length]
          omega
        have hy_rem_pos : 0 < evalWordMSD p (w.map (· iy)) := by
          by_contra hzero
          push Not at hzero
          have hy0 : evalWordMSD p (w.map (· iy)) = 0 := Nat.eq_zero_of_le_zero hzero
          apply hnot_dvd
          rw [hy0, Nat.add_zero]
          exact dvd_mul_left _ _
        rw [powVal_mul_pow_add_of_lt hp hy_rem_pos hlt_y] at heq
        exact ⟨0, rfl, ih.mpr ⟨hy_rem_pos, heq⟩⟩
    · simp only [Option.some.injEq]
      have h1_reach : (vpPairPartialDFA p d ix iy).Reaches 1 w 1 ↔
          ∀ u ∈ w, (u ix).val = 0 ∧ (u iy).val = 0 := reaches_vpPair_one_iff p d ix iy w
      dsimp only [vpPairPartialDFA] at h1_reach
      simp only [evalTupleMSD_def, List.map_cons, List.length_map, evalWordMSD_cons, h1.1,
        Nat.one_mul]
      constructor
      · rintro ⟨s, rfl, hw⟩
        have hall := h1_reach.mp hw
        obtain ⟨hx0, hy0⟩ := hzero_all w hall
        rw [hx0, hy0, Nat.add_zero, Nat.add_zero]
        have ha_not_dvd : ¬ p ∣ (a iy).val := Nat.not_dvd_of_pos_of_lt h1.2 (a iy).isLt
        exact ⟨Nat.mul_pos h1.2 (Nat.pow_pos hp0), (hpow_mul (a iy).val w.length ha_not_dvd).symm⟩
      · rintro ⟨hypos, heq⟩
        have hlt_x : evalWordMSD p (w.map (· ix)) < p ^ w.length := by
          simpa using evalWordMSD_lt_pow hp (w.map (· ix))
        have hlt_y : evalWordMSD p (w.map (· iy)) < p ^ w.length := by
          simpa using evalWordMSD_lt_pow hp (w.map (· iy))
        have hdvd : p ^ w.length ∣ (a iy).val * p ^ w.length + evalWordMSD p (w.map (· iy)) := by
          have hle : p ^ w.length ≤ Nat.powVal p
              ((a iy).val * p ^ w.length + evalWordMSD p (w.map (· iy))) := by
            rw [← heq]; exact Nat.le_add_right _ _
          exact (Nat.pow_dvd_iff_le_powVal hp hypos w.length).mpr hle
        have hy0 : evalWordMSD p (w.map (· iy)) = 0 :=
          Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (dvd_mul_left _ _)).mp hdvd) hlt_y
        rw [hy0, Nat.add_zero] at heq hypos
        have ha_pos : 0 < (a iy).val := by
          by_contra h0'; push Not at h0'
          have : (a iy).val = 0 := by omega
          rw [this, Nat.zero_mul] at hypos; omega
        have ha_not_dvd : ¬ p ∣ (a iy).val := Nat.not_dvd_of_pos_of_lt ha_pos (a iy).isLt
        rw [hpow_mul (a iy).val w.length ha_not_dvd] at heq
        have hx0 : evalWordMSD p (w.map (· ix)) = 0 := by omega
        refine ⟨1, rfl, h1_reach.mpr fun u hu ↦ ?_⟩
        have hmem := List.mem_iff_getElem.mp hu
        obtain ⟨idx, hidx, rfl⟩ := hmem
        have hzero_list : ∀ (l : List (Fin p)), evalWordMSD p l = 0 → ∀ d ∈ l, d.val = 0 := by
          intro l hl
          induction l with
          | nil => intro _ hd; cases hd
          | cons c t ihl =>
            rw [evalWordMSD_cons] at hl
            have hc0 : c.val = 0 := by
              by_contra hcne
              have : 1 * p ^ t.length ≤ c.val * p ^ t.length :=
                Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hcne)
              have : 0 < p ^ t.length := Nat.pow_pos hp0
              omega
            intro d hd; rcases List.mem_cons.mp hd with rfl | hdt
            · exact hc0
            · exact ihl (by omega) d hdt
        exact ⟨hzero_list _ hx0 _ (List.mem_map_of_mem (List.getElem_mem hidx)),
          hzero_list _ hy0 _ (List.mem_map_of_mem (List.getElem_mem hidx))⟩
    · simp only [false_and, exists_false, false_iff]
      rintro ⟨hypos, heq⟩
      have hlt_x : evalWordMSD p (w.map (· ix)) < p ^ w.length := by
        simpa using evalWordMSD_lt_pow hp (w.map (· ix))
      have hlt_y : evalWordMSD p (w.map (· iy)) < p ^ w.length := by
        simpa using evalWordMSD_lt_pow hp (w.map (· iy))
      simp only [evalTupleMSD_def, List.map_cons, List.length_map, evalWordMSD_cons] at hypos heq
      have hpow_ge : (a ix).val * p ^ w.length ≤
          (a iy).val * p ^ w.length + evalWordMSD p (w.map (· iy)) := by
        calc (a ix).val * p ^ w.length
            ≤ (a ix).val * p ^ w.length + evalWordMSD p (w.map (· ix)) := Nat.le_add_right _ _
          _ = Nat.powVal p ((a iy).val * p ^ w.length + evalWordMSD p (w.map (· iy))) := heq
          _ ≤ (a iy).val * p ^ w.length + evalWordMSD p (w.map (· iy)) :=
            Nat.le_of_dvd hypos (Nat.powVal_dvd p _)
      have ha_le : (a ix).val ≤ (a iy).val := by
        by_contra hgt; push Not at hgt
        have : ((a iy).val + 1) * p ^ w.length ≤ (a ix).val * p ^ w.length :=
          Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have h2_le : 2 ≤ (a ix).val := by
        have : (a ix).val ≠ 0 := h0
        have : ¬ ((a ix).val = 1 ∧ 0 < (a iy).val) := h1
        omega
      have hdvd : p ^ w.length ∣ (a iy).val * p ^ w.length + evalWordMSD p (w.map (· iy)) := by
        have hle : p ^ w.length ≤ Nat.powVal p
            ((a iy).val * p ^ w.length + evalWordMSD p (w.map (· iy))) := by
          rw [← heq]
          exact (Nat.le_mul_of_pos_left _ (by omega : 0 < (a ix).val)).trans (Nat.le_add_right _ _)
        exact (Nat.pow_dvd_iff_le_powVal hp hypos w.length).mpr hle
      have hy0 : evalWordMSD p (w.map (· iy)) = 0 :=
        Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (dvd_mul_left _ _)).mp hdvd) hlt_y
      rw [hy0, Nat.add_zero] at heq hypos
      have ha_pos : 0 < (a iy).val := by omega
      have ha_not_dvd : ¬ p ∣ (a iy).val := Nat.not_dvd_of_pos_of_lt ha_pos (a iy).isLt
      rw [hpow_mul (a iy).val w.length ha_not_dvd] at heq
      have : 2 * p ^ w.length ≤ (a ix).val * p ^ w.length := Nat.mul_le_mul_right _ h2_le
      have : 0 < p ^ w.length := Nat.pow_pos hp0
      omega

/-- System of linear Diophantine equations with valuation constraints
$S\colon \mat A \cdot \vec x = \vec c \wedge \bigwedge_{1 \le i \le \ell} V_p(x_i, y_i)$. -/
structure SystemEqVal (m d ℓ : ℕ) where
  /-- Linear Diophantine part $\mat A \cdot \vec x = \vec c$. -/
  sys : LinearDiophantineSystem m d
  /-- Valuation constraint variable index pairs $(x_i, y_i)$. -/
  vpPairs : Fin ℓ → Fin d × Fin d

namespace SystemEqVal

variable {m d ℓ : ℕ} (S : SystemEqVal m d ℓ)

/-- Satisfaction of $S$ in base `p` by `x : Fin d → ℕ`. -/
def Solves (p : ℕ) (x : Fin d → ℕ) : Prop :=
  S.sys.Solves x ∧
    ∀ i : Fin ℓ, 0 < x (S.vpPairs i).2 ∧ x (S.vpPairs i).1 = Nat.powVal p (x (S.vpPairs i).2)

/-- Product finite-state `PartialDFA` $A(S)$ on state space
`BoundedLinearState S.sys × (Fin ℓ → Fin 2)`. -/
def toDFA (p : ℕ) :
    PartialDFA (BoundedLinearState S.sys × (Fin ℓ → Fin 2)) (Fin d → Fin p) where
  step q u :=
    match (linearSystemDFA p S.sys).step q.1 u with
    | none => none
    | some q₁ =>
      if h : ∀ i : Fin ℓ, ((vpPairPartialDFA p d (S.vpPairs i).1 (S.vpPairs i).2).step
          (q.2 i) u).isSome then
        some (q₁, fun i ↦ ((vpPairPartialDFA p d (S.vpPairs i).1 (S.vpPairs i).2).step
          (q.2 i) u).get (h i))
      else none
  start := ((linearSystemDFA p S.sys).start, fun _ ↦ 0)
  accept := {q | q.1 ∈ (linearSystemDFA p S.sys).accept ∧ ∀ i : Fin ℓ, q.2 i = 1}

private lemma reaches_toDFA_iff (p : ℕ) (q r : BoundedLinearState S.sys × (Fin ℓ → Fin 2))
    (w : List (Fin d → Fin p)) :
    (S.toDFA p).Reaches q w r ↔
      (linearSystemDFA p S.sys).Reaches q.1 w r.1 ∧
        ∀ i : Fin ℓ, (vpPairPartialDFA p d (S.vpPairs i).1 (S.vpPairs i).2).Reaches
          (q.2 i) w (r.2 i) := by
  induction w generalizing q with
  | nil =>
    simp only [PartialDFA.reaches_nil, Prod.ext_iff, funext_iff]
  | cons a w ih =>
    rw [PartialDFA.reaches_cons]
    have hstep_match : ∀ s : BoundedLinearState S.sys × (Fin ℓ → Fin 2),
        (S.toDFA p).step q a = some s ↔
          ∃ q₁, (linearSystemDFA p S.sys).step q.1 a = some q₁ ∧
            ∃ h2 : ∀ i : Fin ℓ, ((vpPairPartialDFA p d (S.vpPairs i).1 (S.vpPairs i).2).step
              (q.2 i) a).isSome,
              s = (q₁, fun i ↦ ((vpPairPartialDFA p d (S.vpPairs i).1 (S.vpPairs i).2).step
                (q.2 i) a).get (h2 i)) := by
      intro s
      dsimp only [toDFA]
      cases h1 : (linearSystemDFA p S.sys).step q.1 a with
      | none => simp
      | some q₁ =>
        dsimp only
        split_ifs with h2
        · simp [h2, eq_comm]
        · simp [h2]
    simp only [hstep_match, ih]
    constructor
    · rintro ⟨s, ⟨q₁, h1, h2, rfl⟩, hlin, hvp⟩
      refine ⟨⟨q₁, h1, hlin⟩, fun i ↦ ⟨_, (Option.some_get (h2 i)).symm, hvp i⟩⟩
    · rintro ⟨⟨q₁, h1, hlin⟩, hvp⟩
      have h2 : ∀ i : Fin ℓ, ((vpPairPartialDFA p d (S.vpPairs i).1 (S.vpPairs i).2).step
          (q.2 i) a).isSome := fun i ↦ by
        obtain ⟨sᵢ, hsᵢ, _⟩ := hvp i; simp [hsᵢ]
      refine ⟨(q₁, fun i ↦ ((vpPairPartialDFA p d (S.vpPairs i).1 (S.vpPairs i).2).step
        (q.2 i) a).get (h2 i)), ⟨q₁, h1, h2, rfl⟩, hlin, fun i ↦ ?_⟩
      obtain ⟨sᵢ, hsᵢ, hreachᵢ⟩ := hvp i
      have hs_eq : ((vpPairPartialDFA p d (S.vpPairs i).1 (S.vpPairs i).2).step
          (q.2 i) a).get (h2 i) = sᵢ := by
        apply Option.some.inj; rw [Option.some_get (h2 i), hsᵢ]
      dsimp only
      rwa [hs_eq]

/-- `S.toDFA p` accepts a word `w` iff `evalTupleMSD p w` solves `S` (`2 ≤ p`). -/
theorem mem_toDFA_accepts_iff {p : ℕ} (hp : 2 ≤ p) (w : List (Fin d → Fin p)) :
    w ∈ (S.toDFA p).accepts ↔ S.Solves p (evalTupleMSD p w) := by
  rw [PartialDFA.mem_accepts_iff]
  simp only [S.reaches_toDFA_iff p]
  simp only [toDFA, Set.mem_ofPred_eq, Solves]
  constructor
  · rintro ⟨⟨qf₁, qf₂⟩, ⟨hqf₁, hqf₂⟩, hlin, hvp⟩
    dsimp only at hqf₁ hqf₂
    refine ⟨(mem_linearSystemDFA_accepts_iff hp S.sys w).mp ⟨qf₁, hqf₁, hlin⟩, fun i ↦ ?_⟩
    rw [← accepts_vpPairPartialDFA_iff hp]
    exact ⟨qf₂ i, by simp [vpPairPartialDFA, hqf₂ i], hvp i⟩
  · rintro ⟨hlin, hvp⟩
    obtain ⟨qf₁, hqf₁, hreach₁⟩ := (mem_linearSystemDFA_accepts_iff hp S.sys w).mpr hlin
    refine ⟨(qf₁, fun _ ↦ 1), ⟨hqf₁, fun _ ↦ rfl⟩, hreach₁, fun i ↦ ?_⟩
    obtain ⟨qf₂, hqf₂, hreach₂⟩ := (accepts_vpPairPartialDFA_iff hp d (S.vpPairs i).1
      (S.vpPairs i).2 w).mpr (hvp i)
    have hqf₂_eq : qf₂ = 1 := hqf₂
    rwa [hqf₂_eq] at hreach₂

end SystemEqVal

/-! ### 3. Cycle-Projection Counting $C_{q, x}(n)$ and Quasi-Polynomiality -/

/-- Cycle-projection counting function $C_{q, x}(n) := \#\{\pi_x(w) : q \xrightarrow{w} q,
w \in (\Sigma_p^d)^n\}$ (line 591 of `main.tex`). -/
noncomputable def cycleProjCount {Q : Type*} {p d : ℕ}
    (A : PartialDFA Q (Fin d → Fin p)) (q : Q) (jx : Fin d) (n : ℕ) : ℕ :=
  {v : List (Fin p) | ∃ w : List (Fin d → Fin p),
    w.length = n ∧ A.Reaches q w q ∧ w.map (· jx) = v}.ncard

/-- `cycleProjCount A q jx n ≤ p ^ n` for all `2 ≤ p` and `n : ℕ`. -/
theorem cycleProjCount_le_pow {Q : Type*} {p d : ℕ} (hp : 2 ≤ p)
    (A : PartialDFA Q (Fin d → Fin p)) (q : Q) (jx : Fin d) (n : ℕ) :
    cycleProjCount A q jx n ≤ p ^ n := by
  let S : Set (List (Fin p)) := {v : List (Fin p) | ∃ w : List (Fin d → Fin p),
    w.length = n ∧ A.Reaches q w q ∧ w.map (· jx) = v}
  have hinj : S.InjOn (evalWordMSD p) := by
    rintro v₁ ⟨w₁, hlen₁, _, rfl⟩ v₂ ⟨w₂, hlen₂, _, rfl⟩ heq
    apply evalWordMSD_injective_of_length_eq hp (by simp [hlen₁, hlen₂]) heq
  have himg : evalWordMSD p '' S ⊆ (Finset.range (p ^ n) : Set ℕ) := by
    rintro _ ⟨v, ⟨w, hlen, _, rfl⟩, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range]
    simpa [hlen] using evalWordMSD_lt_pow hp (w.map (· jx))
  calc cycleProjCount A q jx n = S.ncard := rfl
    _ = (evalWordMSD p '' S).ncard := hinj.ncard_image.symm
    _ ≤ (Finset.range (p ^ n) : Set ℕ).ncard := Set.ncard_le_ncard himg (Finset.finite_toSet _)
    _ = p ^ n := by rw [Set.ncard_coe_finset, Finset.card_range]

private def presZeroTerm {α : Type*} : Language.presburger.Term α := .func .zero ![]
private def presOneTerm {α : Type*} : Language.presburger.Term α := .func .one ![]
private def presAddTerm {α : Type*} (t₁ t₂ : Language.presburger.Term α) :
    Language.presburger.Term α := .func .add ![t₁, t₂]

private def presNsmulTerm {α : Type*} : ℕ → Language.presburger.Term α →
    Language.presburger.Term α
  | 0, _ => presZeroTerm
  | k + 1, t => presAddTerm (presNsmulTerm k t) t

private def presSumFin {α : Type*} : ∀ {n : ℕ},
    (Fin n → Language.presburger.Term α) → Language.presburger.Term α
  | 0, _ => presZeroTerm
  | _ + 1, f => presAddTerm (f 0) (presSumFin (fun i ↦ f i.succ))

private def presConjFin {α : Type*} {b : ℕ} : ∀ {n : ℕ},
    (Fin n → Language.presburger.BoundedFormula α b) → Language.presburger.BoundedFormula α b
  | 0, _ => ⊤
  | _ + 1, f => f 0 ⊓ presConjFin (fun i ↦ f i.succ)

@[simp] private lemma realize_presZeroTerm {α : Type*} (v : α → ℕ) :
    (presZeroTerm : Language.presburger.Term α).realize v = 0 := by
  simp [presZeroTerm, Language.Term.realize, Language.presburger.funMap_zero]

@[simp] private lemma realize_presOneTerm {α : Type*} (v : α → ℕ) :
    (presOneTerm : Language.presburger.Term α).realize v = 1 := by
  simp [presOneTerm, Language.Term.realize, Language.presburger.funMap_one]

@[simp] private lemma realize_presAddTerm {α : Type*}
    (t₁ t₂ : Language.presburger.Term α) (v : α → ℕ) :
    (presAddTerm t₁ t₂).realize v = t₁.realize v + t₂.realize v := by
  simp [presAddTerm, Language.Term.realize, Language.presburger.funMap_add]

@[simp] private lemma realize_presNsmulTerm {α : Type*} (k : ℕ)
    (t : Language.presburger.Term α) (v : α → ℕ) :
    (presNsmulTerm k t).realize v = k * t.realize v := by
  induction k with
  | zero => simp [presNsmulTerm]
  | succ k ih =>
    simp only [presNsmulTerm, realize_presAddTerm, ih]
    ring

@[simp] private lemma realize_presSumFin {α : Type*} {n : ℕ}
    (f : Fin n → Language.presburger.Term α) (v : α → ℕ) :
    (presSumFin f).realize v = ∑ i : Fin n, (f i).realize v := by
  induction n with
  | zero => simp [presSumFin]
  | succ n ih =>
    simp only [presSumFin, realize_presAddTerm, ih, Fin.sum_univ_succ]

@[simp] private lemma realize_presConjFin {α : Type*} {b n : ℕ}
    (f : Fin n → Language.presburger.BoundedFormula α b) (v : α → ℕ) (xs : Fin b → ℕ) :
    (presConjFin f).Realize v xs ↔ ∀ i : Fin n, (f i).Realize v xs := by
  induction n with
  | zero => simp [presConjFin]
  | succ n ih =>
    simp only [presConjFin, BoundedFormula.realize_inf, ih, Fin.forall_fin_succ]

private noncomputable def linearCycleFormula {m d : ℕ} (S : LinearDiophantineSystem m d)
    (q : Fin m → ℤ) (jx : Fin d) : Language.presburger.Formula (Fin (1 + 1)) :=
  let yTerm : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d) := .var (.inl 0)
  let xTerm : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d) := .var (.inl 1)
  let xVecTerm (j : Fin d) : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d) := .var (.inr j)
  let eqCoord : Language.presburger.BoundedFormula (Fin (1 + 1)) d :=
    xTerm =' xVecTerm jx
  let yExt : Language.presburger.Term (Fin (1 + 1) ⊕ Fin (d + 1)) := .var (.inl 0)
  let xjExt (j : Fin d) : Language.presburger.Term (Fin (1 + 1) ⊕ Fin (d + 1)) :=
    .var (.inr (Fin.castSucc j))
  let zExt : Language.presburger.Term (Fin (1 + 1) ⊕ Fin (d + 1)) :=
    .var (.inr (Fin.last d))
  let ltBounds : Language.presburger.BoundedFormula (Fin (1 + 1)) d :=
    presConjFin fun j : Fin d ↦
      ∃' (presAddTerm (presAddTerm (xjExt j) presOneTerm) zExt =' yExt)
  let rowEq (i : Fin m) : Language.presburger.BoundedFormula (Fin (1 + 1)) d :=
    let lhsFull : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d) :=
      presAddTerm
        (if 0 ≤ q i then presNsmulTerm (q i).natAbs yTerm
          else presNsmulTerm (q i).natAbs presOneTerm)
        (presSumFin fun j : Fin d ↦
          if 0 ≤ S.mat i j then presNsmulTerm (S.mat i j).natAbs (xVecTerm j) else presZeroTerm)
    let rhsFull : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d) :=
      presAddTerm
        (if q i < 0 then presNsmulTerm (q i).natAbs yTerm
          else presNsmulTerm (q i).natAbs presOneTerm)
        (presSumFin fun j : Fin d ↦
          if S.mat i j < 0 then presNsmulTerm (S.mat i j).natAbs (xVecTerm j) else presZeroTerm)
    lhsFull =' rhsFull
  let matEqs : Language.presburger.BoundedFormula (Fin (1 + 1)) d :=
    presConjFin rowEq
  (eqCoord ⊓ ltBounds ⊓ matEqs).exs

private lemma realize_presExs {n : ℕ} (φ : Language.presburger.BoundedFormula (Fin (1 + 1)) n)
    (v : Fin (1 + 1) → ℕ) :
    φ.exs.Realize v ↔ ∃ xs : Fin n → ℕ, φ.Realize v xs := by
  induction n with
  | zero =>
    simp only [BoundedFormula.exs, Language.Formula.Realize]
    exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨xs, h⟩ ↦ by convert h⟩
  | succ n ih =>
    simp only [BoundedFormula.exs, ih, BoundedFormula.realize_ex]
    exact ⟨fun ⟨xs, x, h⟩ ↦ ⟨Fin.snoc xs x, h⟩,
      fun ⟨xs, h⟩ ↦ ⟨Fin.init xs, xs (Fin.last n), by simpa using h⟩⟩

private lemma realize_linearCycleFormula_iff {m d : ℕ} (S : LinearDiophantineSystem m d)
    (q : Fin m → ℤ) (jx : Fin d) (y x : ℕ) :
    (linearCycleFormula S q jx).Realize ![y, x] ↔
      ∃ xvec : Fin d → ℕ, x = xvec jx ∧ (∀ j : Fin d, xvec j < y) ∧
        ∀ i : Fin m, q i = (y : ℤ) * q i + S.mulVecInt (fun j ↦ (xvec j : ℤ)) i := by
  dsimp only [linearCycleFormula]
  rw [realize_presExs]
  refine exists_congr fun xvec ↦ ?_
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_presConjFin,
    BoundedFormula.realize_ex, realize_presAddTerm, realize_presOneTerm, realize_presSumFin,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hlt_iff : (∀ j : Fin d, ∃ z : ℕ, xvec j + 1 + z = y) ↔ ∀ j : Fin d, xvec j < y := by
    refine forall_congr' fun j ↦ ?_
    constructor
    · rintro ⟨z, hz⟩; omega
    · intro hlt; exact ⟨y - (xvec j + 1), by omega⟩
  have hrow_iff : (∀ i : Fin m,
      ((if 0 ≤ q i then presNsmulTerm (q i).natAbs (.var (.inl 0))
          else presNsmulTerm (q i).natAbs presOneTerm).realize (Sum.elim ![y, x] xvec) +
        ∑ j : Fin d, (if 0 ≤ S.mat i j then presNsmulTerm (S.mat i j).natAbs
          (.var (.inr j) : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d))
          else presZeroTerm).realize (Sum.elim ![y, x] xvec)) =
      ((if q i < 0 then presNsmulTerm (q i).natAbs (.var (.inl 0))
          else presNsmulTerm (q i).natAbs presOneTerm).realize (Sum.elim ![y, x] xvec) +
        ∑ j : Fin d, (if S.mat i j < 0 then presNsmulTerm (S.mat i j).natAbs
          (.var (.inr j) : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d))
          else presZeroTerm).realize (Sum.elim ![y, x] xvec))) ↔
      ∀ i : Fin m, q i = (y : ℤ) * q i + S.mulVecInt (fun j ↦ (xvec j : ℤ)) i := by
    refine forall_congr' fun i ↦ ?_
    have hq_split :
        (((if 0 ≤ q i then presNsmulTerm (q i).natAbs (.var (.inl 0))
            else presNsmulTerm (q i).natAbs presOneTerm).realize (Sum.elim ![y, x] xvec) : ℕ) : ℤ) -
        (((if q i < 0 then presNsmulTerm (q i).natAbs (.var (.inl 0))
            else presNsmulTerm (q i).natAbs presOneTerm).realize (Sum.elim ![y, x] xvec) : ℕ) : ℤ) =
        (y : ℤ) * q i - q i := by
      split_ifs with h1 h2
      · omega
      · simp only [realize_presNsmulTerm, Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero,
          realize_presOneTerm, Nat.cast_mul, Nat.cast_one]
        have hq : ((q i).natAbs : ℤ) = q i := Int.ofNat_natAbs_of_nonneg h1
        rw [hq]; ring
      · simp only [realize_presNsmulTerm, Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero,
          realize_presOneTerm, Nat.cast_mul, Nat.cast_one]
        have hq : ((q i).natAbs : ℤ) = -q i := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [hq]; ring
      · omega
    have hsum_split :
        ((∑ j : Fin d, (if 0 ≤ S.mat i j then presNsmulTerm (S.mat i j).natAbs
            (.var (.inr j) : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d))
            else presZeroTerm).realize (Sum.elim ![y, x] xvec) : ℕ) : ℤ) -
        ((∑ j : Fin d, (if S.mat i j < 0 then presNsmulTerm (S.mat i j).natAbs
            (.var (.inr j) : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d))
            else presZeroTerm).realize (Sum.elim ![y, x] xvec) : ℕ) : ℤ) =
        S.mulVecInt (fun j ↦ (xvec j : ℤ)) i := by
      simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, LinearDiophantineSystem.mulVecInt]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h1 h2
      · omega
      · simp only [realize_presNsmulTerm, Term.realize_var, Sum.elim_inr, realize_presZeroTerm,
          Nat.cast_mul, Nat.cast_zero, sub_zero]
        have ha : ((S.mat i j).natAbs : ℤ) = S.mat i j := Int.ofNat_natAbs_of_nonneg h1
        rw [ha]
      · simp only [realize_presZeroTerm, realize_presNsmulTerm, Term.realize_var, Sum.elim_inr,
          Nat.cast_zero, Nat.cast_mul, zero_sub]
        have ha : ((S.mat i j).natAbs : ℤ) = -S.mat i j := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [ha]; ring
      · omega
    constructor
    · intro h
      have hZ :
          ((((if 0 ≤ q i then presNsmulTerm (q i).natAbs (.var (.inl 0))
              else presNsmulTerm (q i).natAbs presOneTerm).realize (Sum.elim ![y, x] xvec) +
            ∑ j : Fin d, (if 0 ≤ S.mat i j then presNsmulTerm (S.mat i j).natAbs
              (.var (.inr j) : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d))
              else presZeroTerm).realize (Sum.elim ![y, x] xvec)) : ℕ) : ℤ) =
          ((((if q i < 0 then presNsmulTerm (q i).natAbs (.var (.inl 0))
              else presNsmulTerm (q i).natAbs presOneTerm).realize (Sum.elim ![y, x] xvec) +
            ∑ j : Fin d, (if S.mat i j < 0 then presNsmulTerm (S.mat i j).natAbs
              (.var (.inr j) : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d))
              else presZeroTerm).realize (Sum.elim ![y, x] xvec)) : ℕ) : ℤ) :=
        congrArg Nat.cast h
      simp only [Nat.cast_add] at hZ
      linarith
    · intro h
      have hZ :
          ((((if 0 ≤ q i then presNsmulTerm (q i).natAbs (.var (.inl 0))
              else presNsmulTerm (q i).natAbs presOneTerm).realize (Sum.elim ![y, x] xvec) +
            ∑ j : Fin d, (if 0 ≤ S.mat i j then presNsmulTerm (S.mat i j).natAbs
              (.var (.inr j) : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d))
              else presZeroTerm).realize (Sum.elim ![y, x] xvec)) : ℕ) : ℤ) =
          ((((if q i < 0 then presNsmulTerm (q i).natAbs (.var (.inl 0))
              else presNsmulTerm (q i).natAbs presOneTerm).realize (Sum.elim ![y, x] xvec) +
            ∑ j : Fin d, (if S.mat i j < 0 then presNsmulTerm (S.mat i j).natAbs
              (.var (.inr j) : Language.presburger.Term (Fin (1 + 1) ⊕ Fin d))
              else presZeroTerm).realize (Sum.elim ![y, x] xvec)) : ℕ) : ℤ) := by
        simp only [Nat.cast_add]; linarith
      exact Int.ofNat.inj hZ
  rw [hlt_iff, hrow_iff, and_assoc]

/-- **Lemma 2** (`lem:eq-eqp`, lines 602–608 of `main.tex`): for the automaton $A(S)$ of a linear
Diophantine system $S\colon \mat A \cdot \vec x = \vec c$ (`2 ≤ p`),
`cycleProjCount (linearSystemPartialDFA p S) q jx n` equals $f(p^n)$ for an eventually
quasi-polynomial sequence $f : \mathbb{N} \to \mathbb{Q}$ whose constituent polynomials at $p^n$
are linear (`natDegree ≤ 1`) for all sufficiently large `n`. -/
theorem cycleProjCount_linear_eventuallyQuasiPoly {p : ℕ} (hp : 2 ≤ p) {m d : ℕ}
    (S : LinearDiophantineSystem m d) (q : Fin m → ℤ) (jx : Fin d) :
    ∃ f : ℕ → ℚ, EventuallyIsQuasiPolynomial ℚ f ∧
      (∀ n : ℕ, (cycleProjCount (linearSystemPartialDFA p S) q jx n : ℚ) = f (p ^ n)) ∧
      ∃ (T : ℕ) (hT : 0 < T) (N₀ : ℕ) (P : Fin T → ℚ[X]),
        (∀ y : ℕ, N₀ ≤ y → f y = (P ⟨y % T, Nat.mod_lt y hT⟩).eval (y : ℚ)) ∧
        (∀ n : ℕ, N₀ ≤ p ^ n → (P ⟨p ^ n % T, Nat.mod_lt _ hT⟩).natDegree ≤ 1) := by
  let φ := linearCycleFormula S q jx
  let f : ℕ → ℚ := fun y ↦ ({x : Fin 1 → ℕ | φ.Realize (Fin.cons y x)}.ncard : ℚ)
  have hfin : ∀ y : ℕ, {x : Fin 1 → ℕ | φ.Realize (Fin.cons y x)}.Finite := by
    intro y
    have hsub : {x : Fin 1 → ℕ | φ.Realize (Fin.cons y x)} ⊆
        Set.univ.pi (fun _ : Fin 1 ↦ Set.Iio y) := by
      intro x hx
      rw [Set.mem_ofPred_eq] at hx
      have hcons : Fin.cons y x = ![y, x 0] := by
        ext i; fin_cases i <;> rfl
      rw [hcons, realize_linearCycleFormula_iff] at hx
      obtain ⟨xvec, hx0, hlt, _⟩ := hx
      intro i _; fin_cases i; simp [hx0, hlt jx]
    exact (Set.Finite.pi fun _ ↦ Set.finite_lt_nat y).subset hsub
  have hf_qp : EventuallyIsQuasiPolynomial ℚ f :=
    FirstOrder.Language.presburger.eventuallyIsQuasiPolynomial_ncard_fiber_id φ 0
      (fun y _ ↦ hfin y)
  have hf_eq : ∀ n : ℕ, (cycleProjCount (linearSystemPartialDFA p S) q jx n : ℚ) = f (p ^ n) := by
    intro n
    dsimp only [f]
    congr 1
    let S_words : Set (List (Fin p)) := {v : List (Fin p) | ∃ w : List (Fin d → Fin p),
      w.length = n ∧ (linearSystemPartialDFA p S).Reaches q w q ∧ w.map (· jx) = v}
    let S_nums : Set (Fin 1 → ℕ) := {x : Fin 1 → ℕ | φ.Realize (Fin.cons (p ^ n) x)}
    have hinj : S_words.InjOn (fun v (_ : Fin 1) ↦ evalWordMSD p v) := by
      rintro v₁ ⟨w₁, hlen₁, _, rfl⟩ v₂ ⟨w₂, hlen₂, _, rfl⟩ heq
      have h0 := congrFun heq 0
      exact evalWordMSD_injective_of_length_eq hp (by simp [hlen₁, hlen₂]) h0
    have himg : (fun v (_ : Fin 1) ↦ evalWordMSD p v) '' S_words = S_nums := by
      ext x
      simp only [Set.mem_image, S_words, S_nums, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, ⟨w, hlen, hreach, rfl⟩, rfl⟩
        have hcons : Fin.cons (p ^ n) (fun _ : Fin 1 ↦ evalWordMSD p (w.map (· jx))) =
            ![p ^ n, evalWordMSD p (w.map (· jx))] := by ext i; fin_cases i <;> rfl
        rw [hcons, realize_linearCycleFormula_iff]
        obtain ⟨y, hy, hlt, rfl⟩ := (reach_linearSystemPartialDFA_iff hp S q q w).mp hreach
        exact ⟨evalTupleMSD p w, rfl, fun j ↦ hlen ▸ hlt j, fun i ↦ by simpa [hlen] using hy i⟩
      · intro hx
        have hcons : Fin.cons (p ^ n) x = ![p ^ n, x 0] := by ext i; fin_cases i <;> rfl
        rw [hcons, realize_linearCycleFormula_iff] at hx
        obtain ⟨xvec, hx0, hlt, hy⟩ := hx
        obtain ⟨w, hwlen, hweq⟩ := exists_evalTupleMSD_eq_of_forall_lt_pow hp hlt
        refine ⟨w.map (· jx), ⟨w, hwlen, ?_, rfl⟩, ?_⟩
        · exact (reach_linearSystemPartialDFA_iff hp S q q w).mpr
            ⟨p ^ n, by simpa [hweq] using hy, by simpa [hweq] using hlt,
              congrArg (p ^ ·) hwlen.symm⟩
        · ext i; fin_cases i
          change evalWordMSD p (w.map (· jx)) = x 0
          rw [hx0]
          exact congrFun hweq jx
    change S_words.ncard = S_nums.ncard
    rw [← himg]
    exact hinj.ncard_image.symm
  obtain ⟨T, hT, N₀, P, hP⟩ := hf_qp
  obtain ⟨a₀, _, b₀, _, hne, heq_mod⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (T + 1)) (t := range T) (f := fun k ↦ p ^ k % T)
    (by simp) (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ hT))
  obtain ⟨a, b, hab, heq'⟩ : ∃ a b : ℕ, a < b ∧ p ^ a % T = p ^ b % T := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a₀, b₀, h, heq_mod⟩
    · exact ⟨b₀, a₀, h, heq_mod.symm⟩
  set N₁ : ℕ := max N₀ (p ^ a)
  have hP₁ : ∀ y : ℕ, N₁ ≤ y → f y = (P ⟨y % T, Nat.mod_lt y hT⟩).eval (y : ℚ) := fun y hy ↦
    hP y ((le_max_left N₀ (p ^ a)).trans hy)
  refine ⟨f, ⟨T, hT, N₁, P, hP₁⟩, hf_eq, T, hT, N₁, P, hP₁, ?_⟩
  intro n hn
  have ha_le_n : a ≤ n :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < p)).mp ((le_max_right N₀ (p ^ a)).trans hn)
  by_contra hdeg
  push Not at hdeg
  have hdeg2 : 2 ≤ (P ⟨p ^ n % T, Nat.mod_lt _ hT⟩).natDegree := hdeg
  set step : ℕ := b - a
  have hstep_pos : 0 < step := Nat.sub_pos_of_lt hab
  have hmod_step : ∀ k : ℕ, a ≤ k → p ^ (k + step) % T = p ^ k % T := fun k hk ↦ by
    have h1 : k + step = (k - a) + b := by omega
    have h2 : k = (k - a) + a := by omega
    conv_lhs => rw [h1, pow_add]
    conv_rhs => rw [h2, pow_add]
    exact (Nat.ModEq.mul_left (p ^ (k - a)) heq').symm
  have hmod_prog : ∀ k t : ℕ, a ≤ k → p ^ (k + t * step) % T = p ^ k % T := fun k t hk ↦ by
    induction t with
    | zero => simp
    | succ t iht => rw [add_mul, one_mul, ← add_assoc, hmod_step _ (by omega), iht]
  set Q : ℚ[X] := P ⟨p ^ n % T, Nat.mod_lt _ hT⟩
  have hQ0 : Q ≠ 0 := fun h0 ↦ by simp [Q, h0] at hdeg2
  have hlc0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hlc_pos : 0 < |Q.leadingCoeff| := abs_pos.mpr hlc0
  set B₀ : ℚ := ∑ i ∈ range Q.natDegree, |Q.coeff i|
  set M : ℕ := ((2 * (B₀ + 1) / |Q.leadingCoeff|).num.natAbs + 2)
  set e : ℕ := n + M * step
  have he_ge_n : n ≤ e := by dsimp only [e]; omega
  have hpe_ge_N₁ : N₁ ≤ p ^ e :=
    hn.trans (Nat.pow_le_pow_right (by omega) he_ge_n)
  have hrem_e : (⟨p ^ e % T, Nat.mod_lt _ hT⟩ : Fin T) = ⟨p ^ n % T, Nat.mod_lt _ hT⟩ := by
    apply Fin.ext
    exact hmod_prog n M ha_le_n
  have hfe : f (p ^ e) = Q.eval ((p ^ e : ℕ) : ℚ) := by
    rw [hP₁ (p ^ e) hpe_ge_N₁, hrem_e]
  have hfe_le : f (p ^ e) ≤ ((p ^ e : ℕ) : ℚ) := by
    rw [← hf_eq e]
    exact_mod_cast cycleProjCount_le_pow hp (linearSystemPartialDFA p S) q jx e
  have hfe_nonneg : 0 ≤ f (p ^ e) := by
    rw [← hf_eq e]; exact Nat.cast_nonneg _
  set x : ℚ := ((p ^ e : ℕ) : ℚ)
  have hx_ge_e : (e : ℚ) ≤ x := Nat.cast_le.mpr (Nat.lt_pow_self (by omega : 1 < p)).le
  have he_ge1 : 1 ≤ e := by
    have : 2 ≤ M := by dsimp only [M]; omega
    have : 2 ≤ M * step := Nat.mul_le_mul this hstep_pos
    dsimp only [e]; omega
  have hx_ge1 : (1 : ℚ) ≤ x := by
    have : (1 : ℚ) ≤ (e : ℚ) := Nat.cast_le.mpr he_ge1
    linarith
  have hx0 : 0 ≤ x := zero_le_one.trans hx_ge1
  have he_ge_M : M ≤ e := by
    have : M ≤ M * step := Nat.le_mul_of_pos_right M hstep_pos
    dsimp only [e]; omega
  have hx_ge_M : (M : ℚ) ≤ x := by
    have : (M : ℚ) ≤ (e : ℚ) := Nat.cast_le.mpr he_ge_M
    linarith
  have hsum_bd : |∑ i ∈ range Q.natDegree, Q.coeff i * x ^ i| ≤ B₀ * x ^ (Q.natDegree - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine sum_le_sum fun i hi ↦ ?_
    rw [abs_mul, abs_pow, abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx_ge1 (Nat.le_pred_of_lt (mem_range.mp hi))) (abs_nonneg _)
  have htri : |Q.leadingCoeff * x ^ Q.natDegree| -
      |∑ i ∈ range Q.natDegree, Q.coeff i * x ^ i| ≤ |Q.eval x| := by
    rw [show Q.eval x = Q.leadingCoeff * x ^ Q.natDegree +
        ∑ i ∈ range Q.natDegree, Q.coeff i * x ^ i by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]; rfl]
    exact abs_sub_abs_le_abs_add _ _
  have hM_bound : 2 * (B₀ + 1) / |Q.leadingCoeff| ≤ (M : ℚ) := by
    set R : ℚ := 2 * (B₀ + 1) / |Q.leadingCoeff|
    have hden : (1 : ℚ) ≤ (R.den : ℚ) := by exact_mod_cast R.pos
    have hnum : R ≤ |(R.num : ℚ)| := by
      calc R = (R.num : ℚ) / (R.den : ℚ) := (Rat.num_div_den R).symm
        _ ≤ |(R.num : ℚ)| / (R.den : ℚ) :=
          div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
        _ ≤ |(R.num : ℚ)| := div_le_self (abs_nonneg _) hden
    have hnat : |(R.num : ℚ)| = (R.num.natAbs : ℚ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hM_ge : R.num.natAbs ≤ M := by dsimp only [M, R]; omega
    exact (hnat ▸ hnum).trans (Nat.cast_le.mpr hM_ge)
  have hdeg_split : x ^ Q.natDegree = x * x ^ (Q.natDegree - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Q.natDegree), pow_succ']
  have hdom : (B₀ + 1) * x ^ (Q.natDegree - 1) ≤ (|Q.leadingCoeff| / 2) * x ^ Q.natDegree := by
    have hmul := mul_le_mul_of_nonneg_left (hM_bound.trans hx_ge_M) hlc_pos.le
    rw [mul_div_cancel₀ _ hlc_pos.ne'] at hmul
    rw [hdeg_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0 _)
  have hpow_ge_x : x ≤ x ^ (Q.natDegree - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hx_ge1 (show 1 ≤ Q.natDegree - 1 by omega)
  rw [abs_mul, abs_pow, abs_of_nonneg hx0] at htri
  have habs_fe : |Q.eval x| ≤ x := by
    rw [← hfe, abs_of_nonneg hfe_nonneg]; exact hfe_le
  have hring : |Q.leadingCoeff| * x ^ Q.natDegree =
      (|Q.leadingCoeff| / 2) * x ^ Q.natDegree + (|Q.leadingCoeff| / 2) * x ^ Q.natDegree := by
    ring
  have hB_split : (B₀ + 1) * x ^ (Q.natDegree - 1) =
      B₀ * x ^ (Q.natDegree - 1) + x ^ (Q.natDegree - 1) := by ring
  have hhalf_ge_x : x ≤ (|Q.leadingCoeff| / 2) * x ^ Q.natDegree := by
    have hB0 : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : x ^ (Q.natDegree - 1) ≤ (B₀ + 1) * x ^ (Q.natDegree - 1) := by
      have : 0 ≤ B₀ * x ^ (Q.natDegree - 1) := mul_nonneg hB0 (pow_nonneg hx0 _)
      linarith
    exact hpow_ge_x.trans (h1.trans hdom)
  have hdiff_ge : B₀ * x ^ (Q.natDegree - 1) + x ≤ (|Q.leadingCoeff| / 2) * x ^ Q.natDegree := by
    linarith [hdom, hB_split, hpow_ge_x]
  have h2x_le : x + x ≤ |Q.eval x| := by
    linarith [htri, hsum_bd, hring, hhalf_ge_x, hdiff_ge]
  linarith [habs_fe, h2x_le, hx_ge1]

/-! ### 4. Lifting Cycle Counting to Valuation Constraints (Lemma 3 `lem:eqv-eqp`) and Dichotomy
(Lemma 4 `lem:dfa-properties`) -/

/-- Augmented linear Diophantine system $S'$ for state $q = (\vec q, b) \in Q$ of $A(S_V)$
(lines 686–690 of `main.tex`), enforcing $x_i = 0$ for all $i < \ell$ and $y_i = 0$ whenever
$b_i = 1$. -/
def SystemEqVal.augmentForState {m d ℓ : ℕ} (S : SystemEqVal m d ℓ)
    (b : Fin ℓ → Fin 2) : LinearDiophantineSystem ((m + ℓ) + ℓ) d where
  mat i j :=
    let k := i.val
    have hk := i.isLt
    if h1 : k < m then S.sys.mat ⟨k, h1⟩ j
    else if h2 : k < m + ℓ then
      if j = (S.vpPairs ⟨k - m, by omega⟩).1 then 1 else 0
    else
      if b ⟨k - (m + ℓ), by omega⟩ = 1 ∧ j = (S.vpPairs ⟨k - (m + ℓ), by omega⟩).2 then 1 else 0
  rhs i :=
    let k := i.val
    if h1 : k < m then S.sys.rhs ⟨k, h1⟩ else 0

/-- Augmented state $(\vec q, \vec 0, \vec 0) \in \mathbb{Z}^{m + \ell + \ell}$ for state
$q = (\vec q, b)$. -/
def SystemEqVal.augmentStateVec {m d ℓ : ℕ} (S : SystemEqVal m d ℓ)
    (q : BoundedLinearState S.sys) (i : Fin ((m + ℓ) + ℓ)) : ℤ :=
  if h1 : i.val < m then q.1 ⟨i.val, h1⟩ else 0

private lemma selfLoop_toDFA_iff_augment {p : ℕ} (hp : 2 ≤ p) {m d ℓ : ℕ}
    (S : SystemEqVal m d ℓ) (q : BoundedLinearState S.sys × (Fin ℓ → Fin 2))
    (w : List (Fin d → Fin p)) :
    (S.toDFA p).Reaches q w q ↔
      (linearSystemPartialDFA p (S.augmentForState q.2)).Reaches
        (S.augmentStateVec q.1) w (S.augmentStateVec q.1) := by
  rw [S.reaches_toDFA_iff p, reach_linearSystemPartialDFA_iff hp]
  have hlin_self : (linearSystemDFA p S.sys).Reaches q.1 w q.1 ↔
      (linearSystemPartialDFA p S.sys).Reaches q.1.1 w q.1.1 := by
    induction w with
    | nil => simp
    | cons a w _ =>
      have hgen : ∀ (s₁ s₂ : BoundedLinearState S.sys) (u : List (Fin d → Fin p)),
          (linearSystemDFA p S.sys).Reaches s₁ u s₂ ↔
            (linearSystemPartialDFA p S.sys).Reaches s₁.1 u s₂.1 := by
        intro s₁ s₂ u
        induction u generalizing s₁ with
        | nil => simp [Subtype.ext_iff]
        | cons c u ihu =>
          have hstep_iff : ∀ (s : BoundedLinearState S.sys),
              (linearSystemDFA p S.sys).step s₁ c = some s ↔
                ∃ hbd : ∀ i : Fin m,
                  ((p : ℤ) * s₁.1 i + S.sys.mulVecInt (fun j ↦ ((c j).val : ℤ)) i).natAbs ≤
                    S.sys.matOneInfNorm + S.sys.rhsInfNorm,
                  s = ⟨fun i : Fin m ↦ (p : ℤ) * s₁.1 i +
                    S.sys.mulVecInt (fun j ↦ ((c j).val : ℤ)) i, hbd⟩ := by
            intro s
            dsimp only [linearSystemDFA]
            rw [Option.dite_none_right_eq_some]
            simp only [Option.some.injEq, eq_comm]
          simp only [PartialDFA.reaches_cons, hstep_iff]
          constructor
          · rintro ⟨s', ⟨hbd, rfl⟩, hr⟩
            exact ⟨_, rfl, (ihu _).mp hr⟩
          · rintro ⟨q', hstep, hreach⟩
            have hq'_eq : q' = fun i : Fin m ↦
                (p : ℤ) * s₁.1 i + S.sys.mulVecInt (fun j ↦ ((c j).val : ℤ)) i :=
              Option.some.inj hstep.symm
            subst hq'_eq
            have hbd : ∀ i : Fin m,
                ((p : ℤ) * s₁.1 i + S.sys.mulVecInt (fun j ↦ ((c j).val : ℤ)) i).natAbs ≤
                  S.sys.matOneInfNorm + S.sys.rhsInfNorm := by
              intro i
              obtain ⟨y, hy, hxlt, rfl⟩ :=
                (reach_linearSystemPartialDFA_iff hp S.sys _ s₂.1 u).mp hreach
              have hyi := hy i
              have hs₂ := s₂.2 i
              have hmul : (p ^ u.length) *
                  ((p : ℤ) * s₁.1 i + S.sys.mulVecInt (fun j ↦ ((c j).val : ℤ)) i).natAbs ≤
                  (S.sys.matOneInfNorm + S.sys.rhsInfNorm) +
                    S.sys.matOneInfNorm * (p ^ u.length - 1) := by
                have heq_sub : ((p ^ u.length : ℕ) : ℤ) *
                    ((p : ℤ) * s₁.1 i + S.sys.mulVecInt (fun j ↦ ((c j).val : ℤ)) i) =
                    s₂.1 i - S.sys.mulVecInt (fun j ↦ (evalTupleMSD p u j : ℤ)) i := by linarith
                have habs : (((p ^ u.length : ℕ) : ℤ) *
                    ((p : ℤ) * s₁.1 i + S.sys.mulVecInt (fun j ↦ ((c j).val : ℤ)) i)).natAbs =
                    (p ^ u.length) * ((p : ℤ) * s₁.1 i +
                      S.sys.mulVecInt (fun j ↦ ((c j).val : ℤ)) i).natAbs := by
                  rw [Int.natAbs_mul, Int.natAbs_natCast]
                rw [← habs, heq_sub]
                exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hs₂
                  (S.sys.abs_mulVecInt_le_of_le (fun j ↦ Nat.le_pred_of_lt (hxlt j)) i))
              rcases Nat.eq_zero_or_pos u.length with hu0 | hupos
              · have hu_nil : u = [] := List.length_eq_zero_iff.mp hu0
                subst hu_nil
                simp only [PartialDFA.reaches_nil] at hreach
                have hreach_i := congrFun hreach i
                rw [hreach_i]; exact s₂.2 i
              · have hp_ge2 : 2 ≤ p ^ u.length := by
                  calc 2 ≤ p ^ 1 := by simp [hp]
                    _ ≤ p ^ u.length := Nat.pow_le_pow_right (by omega) hupos
                have htot' : (p ^ u.length) *
                    ((p : ℤ) * s₁.1 i + S.sys.mulVecInt (fun j ↦ ((c j).val : ℤ)) i).natAbs <
                    (p ^ u.length) * (S.sys.matOneInfNorm + S.sys.rhsInfNorm + 1) := by
                  have hsub_add : S.sys.matOneInfNorm +
                      S.sys.matOneInfNorm * (p ^ u.length - 1) =
                      (p ^ u.length) * S.sys.matOneInfNorm := by
                    calc S.sys.matOneInfNorm + S.sys.matOneInfNorm * (p ^ u.length - 1)
                        = S.sys.matOneInfNorm * (1 + (p ^ u.length - 1)) := by ring
                      _ = S.sys.matOneInfNorm * p ^ u.length := by
                          congr 1; omega
                      _ = p ^ u.length * S.sys.matOneInfNorm := Nat.mul_comm _ _
                  have hB_le : S.sys.rhsInfNorm ≤ (p ^ u.length) * S.sys.rhsInfNorm :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  have hdist : (p ^ u.length) *
                      (S.sys.matOneInfNorm + S.sys.rhsInfNorm + 1) =
                      (p ^ u.length) * S.sys.matOneInfNorm +
                        (p ^ u.length) * S.sys.rhsInfNorm + p ^ u.length := by ring
                  calc (p ^ u.length) *
                        ((p : ℤ) * s₁.1 i + S.sys.mulVecInt (fun j ↦ ((c j).val : ℤ)) i).natAbs
                      ≤ (S.sys.matOneInfNorm + S.sys.rhsInfNorm) +
                          S.sys.matOneInfNorm * (p ^ u.length - 1) := hmul
                    _ = (p ^ u.length) * S.sys.matOneInfNorm + S.sys.rhsInfNorm := by
                          linarith [hsub_add]
                    _ < (p ^ u.length) * (S.sys.matOneInfNorm + S.sys.rhsInfNorm + 1) := by
                          linarith [hdist, hB_le, hp_ge2]
                exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left htot')
            exact ⟨⟨_, hbd⟩, ⟨hbd, rfl⟩, (ihu _).mpr hreach⟩
      exact hgen q.1 q.1 (a :: w)
  have hvp_self : ∀ i : Fin ℓ,
      (vpPairPartialDFA p d (S.vpPairs i).1 (S.vpPairs i).2).Reaches (q.2 i) w (q.2 i) ↔
        evalTupleMSD p w (S.vpPairs i).1 = 0 ∧
          (q.2 i = 1 → evalTupleMSD p w (S.vpPairs i).2 = 0) := by
    intro i
    have hzero_word : ∀ (u : List (Fin p)),
        (∀ d ∈ u, d.val = 0) ↔ evalWordMSD p u = 0 := by
      intro u
      induction u with
      | nil => simp
      | cons c t ihu =>
        rw [List.forall_mem_cons, evalWordMSD_cons, ihu]
        have hp_pos : 0 < p ^ t.length := Nat.pow_pos (by omega)
        constructor
        · rintro ⟨hc0, ht0⟩; simp [hc0, ht0]
        · intro hsum
          have hc0 : c.val = 0 := by
            by_contra hcne
            have : 1 * p ^ t.length ≤ c.val * p ^ t.length :=
              Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hcne)
            omega
          rw [hc0, Nat.zero_mul, Nat.zero_add] at hsum
          exact ⟨hc0, hsum⟩
    have hbi : q.2 i = 0 ∨ q.2 i = 1 := by
      rcases q.2 i with ⟨_ | _ | k, hk⟩
      · left; rfl
      · right; rfl
      · omega
    rcases hbi with hbi | hbi <;> rw [hbi]
    · -- state 0: self-loop iff all digits of x_i are 0
      have hnot10 : ∀ v : List (Fin d → Fin p),
          ¬ (vpPairPartialDFA p d (S.vpPairs i).1 (S.vpPairs i).2).Reaches 1 v 0 := by
        intro v
        induction v with
        | nil => simp [vpPairPartialDFA]
        | cons b t iht =>
          rw [PartialDFA.reaches_cons]
          rintro ⟨s, hs, hreach⟩
          dsimp only [vpPairPartialDFA] at hs
          split_ifs at hs with hb
          cases hs
          exact iht hreach
      have h0 : ∀ u : List (Fin d → Fin p),
          (vpPairPartialDFA p d (S.vpPairs i).1 (S.vpPairs i).2).Reaches 0 u 0 ↔
            ∀ a ∈ u, (a (S.vpPairs i).1).val = 0 := by
        intro u
        induction u with
        | nil => simp [vpPairPartialDFA]
        | cons a u ihu =>
          rw [PartialDFA.reaches_cons]
          simp only [List.mem_cons, forall_eq_or_imp]
          constructor
          · rintro ⟨s, hs, hreach⟩
            dsimp only [vpPairPartialDFA] at hs
            split_ifs at hs with ha0 ha1
            · cases hs
              exact ⟨ha0, ihu.mp hreach⟩
            · cases hs
              exact absurd hreach (hnot10 u)
          · rintro ⟨ha0, hall⟩
            refine ⟨0, ?_, ihu.mpr hall⟩
            simp [vpPairPartialDFA, ha0]
      rw [h0]
      simp only [evalTupleMSD_def, ← hzero_word, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      simp
    · -- state 1: self-loop iff all digits of x_i and y_i are 0
      rw [reaches_vpPair_one_iff]
      simp only [evalTupleMSD_def, ← hzero_word, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      constructor
      · intro h
        exact ⟨fun a ha ↦ (h a ha).1, fun _ a ha ↦ (h a ha).2⟩
      · rintro ⟨hx, hy⟩ a ha
        exact ⟨hx a ha, hy trivial a ha⟩
  rw [hlin_self, reach_linearSystemPartialDFA_iff hp]
  simp only [hvp_self]
  constructor
  · rintro ⟨⟨y, hy, hlt, rfl⟩, hvp⟩
    refine ⟨p ^ w.length, fun idx ↦ ?_, hlt, rfl⟩
    rcases idx with ⟨k, hk⟩
    dsimp only [SystemEqVal.augmentStateVec, SystemEqVal.augmentForState,
      LinearDiophantineSystem.mulVecInt]
    split_ifs with h1 h2
    · exact hy ⟨k, h1⟩
    · simp only [mul_zero, zero_add]
      have hx0 : ((evalTupleMSD p w (S.vpPairs ⟨k - m, by omega⟩).1 : ℕ) : ℤ) = 0 := by
        exact_mod_cast (hvp ⟨k - m, by omega⟩).1
      rw [Finset.sum_eq_single (S.vpPairs ⟨k - m, by omega⟩).1]
      · simp [hx0]
      · intro j _ hj; simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [mul_zero, zero_add]
      by_cases hb1 : q.2 ⟨k - (m + ℓ), by omega⟩ = 1
      · have hy0 : ((evalTupleMSD p w (S.vpPairs ⟨k - (m + ℓ), by omega⟩).2 : ℕ) : ℤ) = 0 := by
          exact_mod_cast (hvp ⟨k - (m + ℓ), by omega⟩).2 hb1
        rw [Finset.sum_eq_single (S.vpPairs ⟨k - (m + ℓ), by omega⟩).2]
        · simp [hb1, hy0]
        · intro j _ hj; simp [hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp [hb1]
  · rintro ⟨y, hy, hlt, rfl⟩
    refine ⟨⟨p ^ w.length, fun i ↦ ?_, hlt, rfl⟩, fun i ↦ ?_⟩
    · have hyi := hy ⟨i.val, by omega⟩
      dsimp only [SystemEqVal.augmentStateVec, SystemEqVal.augmentForState,
        LinearDiophantineSystem.mulVecInt] at hyi
      simp only [i.isLt, ↓reduceDIte] at hyi
      exact hyi
    · constructor
      · have hyi := hy ⟨m + i.val, by omega⟩
        dsimp only [SystemEqVal.augmentStateVec, SystemEqVal.augmentForState,
          LinearDiophantineSystem.mulVecInt] at hyi
        have hnot1 : ¬ (m + i.val < m) := by omega
        have hlt2 : m + i.val < m + ℓ := by omega
        simp only [hnot1, hlt2, ↓reduceDIte, mul_zero, zero_add,
          Nat.add_sub_cancel_left] at hyi
        rw [Finset.sum_eq_single (S.vpPairs i).1] at hyi
        · simp only [↓reduceIte, one_mul] at hyi
          exact Int.ofNat.inj hyi.symm
        · intro j _ hj; simp [hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro hb1
        have hyi := hy ⟨m + ℓ + i.val, by omega⟩
        dsimp only [SystemEqVal.augmentStateVec, SystemEqVal.augmentForState,
          LinearDiophantineSystem.mulVecInt] at hyi
        have hnot1 : ¬ (m + ℓ + i.val < m) := by omega
        have hnot2 : ¬ (m + ℓ + i.val < m + ℓ) := by omega
        simp only [hnot1, hnot2, ↓reduceDIte, mul_zero, zero_add,
          Nat.add_sub_cancel_left] at hyi
        rw [Finset.sum_eq_single (S.vpPairs i).2] at hyi
        · simp only [hb1, true_and, ↓reduceIte, one_mul] at hyi
          exact Int.ofNat.inj hyi.symm
        · intro j _ hj; simp [hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Lemma 3** (`lem:eqv-eqp`, lines 668–674 of `main.tex`): for any system `S : SystemEqVal m d ℓ`
(`2 ≤ p`), state `q` of `S.toDFA p`, and variable `jx : Fin d`, `cycleProjCount (S.toDFA p) q jx n`
equals `f (p ^ n)` for an eventually quasi-polynomial sequence `f` whose constituent polynomials at
`p ^ n` have degree `≤ 1` for all sufficiently large `n`. -/
theorem cycleProjCount_val_eventuallyQuasiPoly {p : ℕ} (hp : 2 ≤ p) {m d ℓ : ℕ}
    (S : SystemEqVal m d ℓ) (q : BoundedLinearState S.sys × (Fin ℓ → Fin 2)) (jx : Fin d) :
    ∃ f : ℕ → ℚ, EventuallyIsQuasiPolynomial ℚ f ∧
      (∀ n : ℕ, (cycleProjCount (S.toDFA p) q jx n : ℚ) = f (p ^ n)) ∧
      ∃ (T : ℕ) (hT : 0 < T) (N₀ : ℕ) (P : Fin T → ℚ[X]),
        (∀ y : ℕ, N₀ ≤ y → f y = (P ⟨y % T, Nat.mod_lt y hT⟩).eval (y : ℚ)) ∧
        (∀ n : ℕ, N₀ ≤ p ^ n → (P ⟨p ^ n % T, Nat.mod_lt _ hT⟩).natDegree ≤ 1) := by
  obtain ⟨f, hqp, heq, T, hT, N₀, P, hP, hdeg⟩ :=
    cycleProjCount_linear_eventuallyQuasiPoly hp (S.augmentForState q.2) (S.augmentStateVec q.1) jx
  have hcount_eq : ∀ n : ℕ,
      cycleProjCount (S.toDFA p) q jx n =
        cycleProjCount (linearSystemPartialDFA p (S.augmentForState q.2))
          (S.augmentStateVec q.1) jx n := by
    intro n
    dsimp only [cycleProjCount]
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, selfLoop_toDFA_iff_augment hp S q]
  refine ⟨f, hqp, fun n ↦ ?_, T, hT, N₀, P, hP, hdeg⟩
  rw [hcount_eq n]; exact heq n

/-- **Lemma 4** (`lem:dfa-properties`, lines 702–714 of `main.tex`): for `S : SystemEqVal m d ℓ`
(`2 ≤ p`) and `jx : Fin d`, either (i) there exists a state `q` of `S.toDFA p` and an eventually
quasi-polynomial `f` representing `cycleProjCount (S.toDFA p) q jx n = f (p ^ n)` whose
constituent polynomial at `p ^ n` has `natDegree = 1` for infinitely many `n : ℕ`, or (ii) there
is a uniform bound `B : ℕ` such that `cycleProjCount (S.toDFA p) q jx n ≤ B` for all states `q`
and all `n : ℕ`. -/
theorem valDFA_cycle_dichotomy {p : ℕ} (hp : 2 ≤ p) {m d ℓ : ℕ}
    (S : SystemEqVal m d ℓ) (jx : Fin d) :
    (∃ (q : BoundedLinearState S.sys × (Fin ℓ → Fin 2)) (f : ℕ → ℚ)
        (T : ℕ) (hT : 0 < T) (N₀ : ℕ) (P : Fin T → ℚ[X]),
      (∀ n : ℕ, (cycleProjCount (S.toDFA p) q jx n : ℚ) = f (p ^ n)) ∧
      (∀ y : ℕ, N₀ ≤ y → f y = (P ⟨y % T, Nat.mod_lt y hT⟩).eval (y : ℚ)) ∧
      ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ N₀ ≤ p ^ n ∧
        (P ⟨p ^ n % T, Nat.mod_lt _ hT⟩).natDegree = 1) ∨
    (∃ B : ℕ, ∀ (q : BoundedLinearState S.sys × (Fin ℓ → Fin 2)) (n : ℕ),
      cycleProjCount (S.toDFA p) q jx n ≤ B) := by
  classical
  have _ : Fintype (BoundedLinearState S.sys) := by
    let box := Fin m → Set.Icc (-(S.sys.matOneInfNorm + S.sys.rhsInfNorm : ℤ))
      (S.sys.matOneInfNorm + S.sys.rhsInfNorm : ℤ)
    refine Fintype.ofEquiv box
      { toFun := fun g ↦ ⟨fun i ↦ (g i).1, fun i ↦ by
          obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp (g i).2
          change (g i).1.natAbs ≤ S.sys.matOneInfNorm + S.sys.rhsInfNorm
          omega⟩
        invFun := fun q i ↦ ⟨q.1 i, Set.mem_Icc.mpr (by have := q.2 i; omega)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  by_cases hprop1 : ∃ (q : BoundedLinearState S.sys × (Fin ℓ → Fin 2)) (f : ℕ → ℚ)
      (T : ℕ) (hT : 0 < T) (N₀ : ℕ) (P : Fin T → ℚ[X]),
    (∀ n : ℕ, (cycleProjCount (S.toDFA p) q jx n : ℚ) = f (p ^ n)) ∧
    (∀ y : ℕ, N₀ ≤ y → f y = (P ⟨y % T, Nat.mod_lt y hT⟩).eval (y : ℚ)) ∧
    ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ N₀ ≤ p ^ n ∧
      (P ⟨p ^ n % T, Nat.mod_lt _ hT⟩).natDegree = 1
  · exact Or.inl hprop1
  · right
    have hq_bd : ∀ q : BoundedLinearState S.sys × (Fin ℓ → Fin 2),
        ∃ Bq : ℕ, ∀ n : ℕ, cycleProjCount (S.toDFA p) q jx n ≤ Bq := by
      intro q
      obtain ⟨f, _, heq, T, hT, N₀, P, hP, hdeg⟩ :=
        cycleProjCount_val_eventuallyQuasiPoly hp S q jx
      have hnot_inf : ¬ ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ N₀ ≤ p ^ n ∧
          (P ⟨p ^ n % T, Nat.mod_lt _ hT⟩).natDegree = 1 := fun hall ↦
        hprop1 ⟨q, f, T, hT, N₀, P, heq, hP, hall⟩
      push Not at hnot_inf
      obtain ⟨M₀, hM₀⟩ := hnot_inf
      set L₀ : ℕ := max M₀ N₀
      set C_const : ℕ := Finset.univ.sup fun r : Fin T ↦ ((P r).coeff 0).num.natAbs
      refine ⟨(∑ n ∈ range L₀, cycleProjCount (S.toDFA p) q jx n) + C_const, fun n ↦ ?_⟩
      by_cases hn : n < L₀
      · exact Nat.le_add_right_of_le
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hn))
      · rw [not_lt] at hn
        have hp_ge : N₀ ≤ p ^ n :=
          (le_max_right M₀ N₀).trans (hn.trans (Nat.lt_pow_self (by omega : 1 < p)).le)
        have hdeg_ne1 := hM₀ n ((le_max_left M₀ N₀).trans hn) hp_ge
        have hdeg_le1 := hdeg n hp_ge
        have hdeg0 : (P ⟨p ^ n % T, Nat.mod_lt _ hT⟩).natDegree = 0 := by omega
        obtain ⟨c₀, hc₀⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
        have hc₀_val : c₀ = (P ⟨p ^ n % T, Nat.mod_lt _ hT⟩).coeff 0 := by rw [← hc₀]; simp
        have hfe : (cycleProjCount (S.toDFA p) q jx n : ℚ) = c₀ := by
          rw [heq n, hP (p ^ n) hp_ge, ← hc₀, Polynomial.eval_C]
        have hc₀_nat : cycleProjCount (S.toDFA p) q jx n ≤ c₀.num.natAbs := by
          have hc₀_eq : (cycleProjCount (S.toDFA p) q jx n : ℚ) = c₀ := hfe
          have hden1 : c₀.den = 1 := by
            have := congrArg Rat.den hc₀_eq
            simpa using this.symm
          have hnum_eq : (cycleProjCount (S.toDFA p) q jx n : ℤ) = c₀.num := by
            have := congrArg Rat.num hc₀_eq
            simpa using this
          omega
        have hc₀_le : c₀.num.natAbs ≤ C_const := by
          rw [hc₀_val]
          exact Finset.le_sup (f := fun r : Fin T ↦ ((P r).coeff 0).num.natAbs) (Finset.mem_univ _)
        omega
    choose Bq hBq using hq_bd
    refine ⟨Finset.univ.sup Bq, fun q n ↦ ?_⟩
    exact (hBq q n).trans (Finset.le_sup (f := Bq) (Finset.mem_univ q))

end Papers.arxiv_2010_12892
