module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niel de Beaudrap, Aleks Kissinger,
   Konstantinos Meichanetzidis, "Tensor Network Rewriting Strategies for Satisfiability and
   Counting", arXiv:2004.06455, https://arxiv.org/abs/2004.06455, DOI:
   https://doi.org/10.4204/EPTCS.340.3. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_06455.ResolutionRewriting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# `2SAT`, `#SAT`, and `SAT` Clause Simplification Strategies (§4.3–§4.4)

This module formalizes §4.3 (`zh-sat.tex:871–936`) and §4.4 (`zh-sat.tex:938–965`) of
`arXiv:2004.06455`:
* **§4.3 `2SAT` (`zh-sat.tex:871–936`)**:
  - Boolean `2SAT` variable-elimination rule `eq_2sat_rule_boolSemiring` (`eq:2sat-rule`,
    `2sat-rule.tikz`) preserving binary `H(0)`-box arity.
  - Tidy-up rewrites: duplicate binary `H(0)`-box removal (`parallel-edge.tikz`) and both binary
    `H(0)` self-loop rules (`0box-loop-rules.tikz`).
  - Iterative `2SAT` variable-elimination procedure `TwoSATNetState.fullSimplify`, proving Boolean
    soundness, arity-`≤ 2` preservation, quadratic clause bound `≤ 2 * k + 4 * k ^ 2`, linear
    white-dot degree bound `≤ 2 + 8 * k`, and full termination to a `0`-variable scalar.
* **§4.4 `#SAT` and `SAT` (`zh-sat.tex:938–965`)**:
  - Unconditional Boolean `SAT` rule `eq_sat_rule_boolSemiring` (`eq:sat-rule`, `sat-rule.tikz`).
  - Analysis of the unnumbered `#SAT` diagram (`sharpsat-rule.tikz`, `zh-sat.tex:950`): exact
    agreement when external residual clause arities equal `1` (`#2SAT`), public counterexample over
    `ℕ` and `ℂ` for higher-arity clauses, and sharp pure-`NatZH` Tseitin-`NAND` + `H(2)` repair
    `sharpSat_rule_repaired` holding over every commutative semiring `S`.
  - Unbounded `H(0)`-box arity growth under `eq:sat-rule` on `k`-SAT (`k ≥ 3`).
-/

public section

namespace Papers.arxiv_2004_06455

open Cslib.Logic.PL

/-! ### §4.3 Boolean `2SAT` Rule, Tidy-Up Rules & Polynomial Iterative Simplification -/

private theorem sum_zSpider_ket' (S : Type*) [CommSemiring S] {k : ℕ}
    (f : (Fin k → Bool) → S) (y : Fin 0 → Bool) :
    (∑ w : Fin k → Bool, f w * QubitMatrix.zSpiderMat S 0 k w y) =
      f (fun _ ↦ false) + f (fun _ ↦ true) := by
  simp only [QubitMatrix.zSpiderMat_apply, IsEmpty.forall_iff, and_true, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_bool]
  have hcol : ∀ b : Bool,
      (∑ w : Fin k → Bool, f w * if ∀ i : Fin k, w i = b then 1 else 0) =
        f (fun _ ↦ b) := by
    intro b
    rw [Finset.sum_eq_single (fun _ ↦ b)]
    · simp
    · intro w _ hw
      have hne : ¬ ∀ i : Fin k, w i = b := fun h ↦ hw (funext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcol false, hcol true, add_comm]

/-- **Boolean `2SAT` rule (`eq:2sat-rule`, `2sat-rule.tikz`, `zh-sat.tex:880–882`)**:
over `BoolSemiring`, `sharp2satLHS m n` equals `twoSatRHS m n` (with the `H(2)`-box omitted) for
all `m, n ≥ 0`. -/
theorem eq_2sat_rule_boolSemiring (m n : ℕ) :
    (sharp2satLHS m n).eval BoolSemiring = (twoSatRHS m n).eval BoolSemiring := by
  ext u v
  rw [eval_sharp2satLHS, eval_twoSatRHS]
  by_cases hu : ∀ a : Fin n, u a = false <;>
    by_cases hv : ∀ b : Fin m, v b = false <;> simp [hu, hv]

/-- Single binary `H(0)`-box edge with top negation `b` and bottom negation `a`
(`parallel-edge.tikz`, `zh-sat.tex:924`). -/
def signedBinaryHZero (a b : Bool) : NatZHDiagram 1 1 :=
  NatZHDiagram.comp (NatZHDiagram.maybeNot b)
    (NatZHDiagram.comp (NatZHDiagram.hBox 0 1 1) (NatZHDiagram.maybeNot a))

/-- Parallel duplicate binary `H(0)`-box removal (`parallel-edge.tikz`, `zh-sat.tex:924`):
two parallel `(a, b)`-signed binary `H(0)`-boxes between the same pair of white dots equal a
single `(a, b)`-signed binary `H(0)`-box over every commutative semiring `S`. -/
theorem rule_parallel_hBox_zero (S : Type*) [CommSemiring S] (a b : Bool) :
    (NatZHDiagram.comp (NatZHDiagram.zSpider 2 1)
      (NatZHDiagram.comp
        (NatZHDiagram.tensor (signedBinaryHZero a b) (signedBinaryHZero a b))
        (NatZHDiagram.zSpider 1 2))).eval S =
    (signedBinaryHZero a b).eval S := by
  have hsingle : ∀ x y : Fin 1 → Bool,
      (signedBinaryHZero a b).eval S x y =
        if xor (x 0) b = true ∧ xor (y 0) a = true then 0 else 1 := by
    intro x y
    simp only [signedBinaryHZero, NatZHDiagram.eval_comp, QubitMatrix.comp_apply,
      NatZHDiagram.eval_maybeNot, NatZHDiagram.eval_hBox, QubitMatrix.hBoxMat_apply,
      Nat.cast_zero, Fin.forall_fin_one]
    have hinner : ∀ u : Fin 1 → Bool,
        (∑ v : Fin 1 → Bool,
          (if u 0 = true ∧ v 0 = true then (0 : S) else 1) *
          if v 0 = xor (y 0) a then 1 else 0) =
        if u 0 = true ∧ xor (y 0) a = true then 0 else 1 := by
      intro u
      rw [Finset.sum_eq_single (fun _ ↦ xor (y 0) a)]
      · simp
      · intro v _ hv
        have hne : v 0 ≠ xor (y 0) a := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single (fun _ ↦ xor (x 0) b)]
    · cases x 0 <;> cases b <;> cases y 0 <;> cases a <;> simp
    · intro u _ hu
      have hne : x 0 ≠ xor (u 0) b := by
        intro h; apply hu; funext i; fin_cases i
        cases hx0 : x 0 <;> cases hu0 : u 0 <;> cases b <;> simp_all
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext x y
  simp only [NatZHDiagram.eval_comp, QubitMatrix.comp_apply, NatZHDiagram.eval_zSpider,
    NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply, hsingle, QubitMatrix.zSpiderMat_apply,
    Fin.forall_fin_one, Fin.forall_fin_two, splitLeft_apply, splitRight_apply]
  rw [Finset.sum_eq_single (fun _ ↦ x 0)]
  · rw [Finset.mul_sum, Finset.sum_eq_single (fun _ ↦ y 0)]
    · simp only [Fintype.sum_bool]
      cases x 0 <;> cases b <;> cases y 0 <;> cases a <;> simp
    · intro w _ hw
      have hne : ¬ (w 0 = y 0 ∧ w 1 = y 0) := by
        rintro ⟨h0, h1⟩; apply hw; funext i; fin_cases i <;> assumption
      simp only [Fintype.sum_bool]
      cases hy0 : y 0 <;> cases hw0 : w 0 <;> cases hw1 : w 1 <;> simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    have hne : ¬ (z 0 = x 0 ∧ z 1 = x 0) := by
      rintro ⟨h0, h1⟩; apply hz; funext i; fin_cases i <;> assumption
    simp only [Fintype.sum_bool]
    cases hx0 : x 0 <;> cases hz0 : z 0 <;> cases hz1 : z 1 <;> simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

/-- First binary `H(0)` self-loop rule (`0box-loop-rules.tikz` left, `zh-sat.tex:925`):
a binary `H(0)` self-loop with identical negation `a` on both legs of a white dot with `m` bottom
wires evaluates to `|a⟩^⊗m` over every commutative semiring `S`. -/
theorem rule_hBox_zero_loop_same (S : Type*) [CommSemiring S] (a : Bool) (m : ℕ)
    (x : Fin m → Bool) (y : Fin 0 → Bool) :
    (NatZHDiagram.comp
      (NatZHDiagram.tensor (NatZHDiagram.idWires m)
        (NatZHDiagram.comp (NatZHDiagram.hBox 0 2 0)
          (NatZHDiagram.tensor (NatZHDiagram.maybeNot a) (NatZHDiagram.maybeNot a))))
      (NatZHDiagram.zSpider 0 (m + 2))).eval S x y =
      if ∀ i : Fin m, x i = a then 1 else 0 := by
  simp only [NatZHDiagram.eval_comp, QubitMatrix.comp_apply, NatZHDiagram.eval_zSpider]
  rw [sum_zSpider_ket']
  have hloop : ∀ c : Bool,
      (NatZHDiagram.comp (NatZHDiagram.hBox 0 2 0)
        (NatZHDiagram.tensor (NatZHDiagram.maybeNot a) (NatZHDiagram.maybeNot a))).eval S
        (fun i ↦ Fin.elim0 i) (fun _ : Fin 2 ↦ c) =
      if c = a then 1 else 0 := by
    intro c
    simp only [NatZHDiagram.eval_comp, QubitMatrix.comp_apply, NatZHDiagram.eval_hBox,
      NatZHDiagram.eval_tensor, NatZHDiagram.eval_maybeNot, QubitMatrix.hBoxMat_apply,
      QubitMatrix.tensor_apply, Nat.cast_zero, IsEmpty.forall_iff, true_and, Fin.forall_fin_two,
      splitLeft_apply, splitRight_apply]
    rw [Finset.sum_eq_single (fun _ ↦ xor c a)]
    · cases c <;> cases a <;> simp
    · intro z _ hz
      have hcast0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
      have hnat0 : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := rfl
      simp only [hcast0, hnat0]
      by_cases h0 : z 0 = xor c a <;> by_cases h1 : z 1 = xor c a
      · exfalso
        apply hz; funext i; fin_cases i <;> assumption
      · simp [h1]
      · simp [h0]
      · simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply, NatZHDiagram.eval_idWires]
  have hyR : splitRight (m := m) (n := 0) x = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
  have hxL : splitLeft (m := m) (n := 0) x = x := by
    funext i; rw [splitLeft_apply]; exact congrArg x (Fin.ext (by simp))
  have hcL : ∀ c : Bool, splitLeft (m := m) (n := 2) (fun _ ↦ c) = fun _ ↦ c :=
    fun _ ↦ funext fun _ ↦ by simp [splitLeft_apply]
  have hcR : ∀ c : Bool, splitRight (m := m) (n := 2) (fun _ ↦ c) = fun _ ↦ c :=
    fun _ ↦ funext fun _ ↦ by simp [splitRight_apply]
  rw [hyR, hxL, hcL false, hcR false, hcL true, hcR true, hloop false, hloop true]
  have hfx : ∀ c : Bool, (x = fun _ ↦ c) ↔ (∀ i : Fin m, x i = c) :=
    fun c ↦ ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
  simp only [hfx false, hfx true]
  cases a <;> simp

/-- Second binary `H(0)` self-loop rule (`0box-loop-rules.tikz` right, `zh-sat.tex:925`):
a binary `H(0)` self-loop with one `NOT`-dot and one naked leg on a white dot with `m` bottom
wires evaluates to `Z(0, m)` over every commutative semiring `S`. -/
theorem rule_hBox_zero_loop_diff (S : Type*) [CommSemiring S] (m : ℕ) :
    (NatZHDiagram.comp
      (NatZHDiagram.tensor (NatZHDiagram.idWires m)
        (NatZHDiagram.comp (NatZHDiagram.hBox 0 2 0)
          (NatZHDiagram.tensor NatZHDiagram.notGate NatZHDiagram.idWire)))
      (NatZHDiagram.zSpider 0 (m + 2))).eval S =
    (NatZHDiagram.zSpider 0 m).eval S := by
  ext x y
  simp only [NatZHDiagram.eval_comp, QubitMatrix.comp_apply, NatZHDiagram.eval_zSpider]
  rw [sum_zSpider_ket']
  have hloop : ∀ c : Bool,
      (NatZHDiagram.comp (NatZHDiagram.hBox 0 2 0)
        (NatZHDiagram.tensor NatZHDiagram.notGate NatZHDiagram.idWire)).eval S
        (fun i ↦ Fin.elim0 i) (fun _ : Fin 2 ↦ c) = 1 := by
    intro c
    simp only [NatZHDiagram.eval_comp, QubitMatrix.comp_apply, NatZHDiagram.eval_hBox,
      NatZHDiagram.eval_tensor, NatZHDiagram.eval_notGate, NatZHDiagram.eval_idWire,
      QubitMatrix.hBoxMat_apply, QubitMatrix.tensor_apply, QubitMatrix.notMat_apply,
      QubitMatrix.idWireMat_apply, Nat.cast_zero, IsEmpty.forall_iff, true_and,
      Fin.forall_fin_two, splitLeft_apply, splitRight_apply]
    rw [Finset.sum_eq_single ![!c, c]]
    · have hcast0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
      have hnat0 : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := rfl
      simp only [hcast0, hnat0]
      cases c <;> simp
    · intro z _ hz
      have hcast0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
      have hnat0 : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := rfl
      simp only [hcast0, hnat0]
      by_cases h0 : z 0 = !c <;> by_cases h1 : z 1 = c
      · exfalso
        apply hz; funext i; fin_cases i <;> assumption
      · simp [h1]
      · simp [h0]
      · simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply, NatZHDiagram.eval_idWires,
    QubitMatrix.zSpiderMat_apply, Fintype.sum_bool, IsEmpty.forall_iff, and_true]
  have hyR : splitRight (m := m) (n := 0) x = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
  have hxL : splitLeft (m := m) (n := 0) x = x := by
    funext i; rw [splitLeft_apply]; exact congrArg x (Fin.ext (by simp))
  have hcL : ∀ c : Bool, splitLeft (m := m) (n := 2) (fun _ ↦ c) = fun _ ↦ c :=
    fun _ ↦ funext fun _ ↦ by simp [splitLeft_apply]
  have hcR : ∀ c : Bool, splitRight (m := m) (n := 2) (fun _ ↦ c) = fun _ ↦ c :=
    fun _ ↦ funext fun _ ↦ by simp [splitRight_apply]
  rw [hyR, hxL, hcL false, hcR false, hcL true, hcR true, hloop false, hloop true]
  rw [mul_one, mul_one, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · split_ifs <;> first | rfl | (exfalso; simp_all [funext_iff])
  · split_ifs <;> first | rfl | (exfalso; simp_all [funext_iff])

/-- Iterative state of a Boolean `2SAT` bipartite ZH diagram (`zh-sat.tex:901–936`):
* `numVars`: number of remaining variable white dots.
* `unsatFlag`: `true` if a `0`-legged `H(0)`-box (`0_𝔹`) has been produced.
* `clauses`: deduplicated non-empty clauses of arity `1` or `2` on `Fin numVars`. -/
@[ext]
structure TwoSATNetState where
  /-- Remaining variable white dots. -/
  numVars : ℕ
  /-- Whether an unsatisfiable `H(0)` scalar `0` has been derived. -/
  unsatFlag : Bool
  /-- Remaining clauses of arity `1` or `2` on `Fin numVars`. -/
  clauses : CNF (Fin numVars)
  deriving DecidableEq

namespace TwoSATNetState

/-- Canonical list of all `2 * nv` literals on `Fin nv`. -/
def allTwoLits (nv : ℕ) : List (Literal (Fin nv)) :=
  (List.finRange nv).flatMap fun v ↦ [(v, false), (v, true)]

/-- Canonical list of all `2 * nv + 4 * nv ^ 2` clauses of length `1` or `2` on `Fin nv`. -/
def allTwoClauses (nv : ℕ) : CNF (Fin nv) :=
  ((allTwoLits nv).map fun l ↦ [l]) ++
  ((allTwoLits nv).flatMap fun l₁ ↦ (allTwoLits nv).map fun l₂ ↦ [l₁, l₂])

theorem length_allTwoLits (nv : ℕ) : (allTwoLits nv).length = 2 * nv := by
  have h : ∀ l : List (Fin nv),
      (l.flatMap fun v ↦ [(v, false), (v, true)]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ ls ih => simp [List.flatMap_cons, ih]; omega
  rw [allTwoLits, h, List.length_finRange]

theorem length_allTwoClauses (nv : ℕ) :
    (allTwoClauses nv).length = 2 * nv + 4 * nv ^ 2 := by
  have hprod : ∀ (L₁ L₂ : List (Literal (Fin nv))),
      (L₁.flatMap fun l₁ ↦ L₂.map fun l₂ ↦ [l₁, l₂]).length = L₁.length * L₂.length := by
    intro L₁ L₂
    induction L₁ with
    | nil => simp
    | cons _ ls ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; omega
  simp only [allTwoClauses, List.length_append, List.length_map, hprod, length_allTwoLits]
  ring

private theorem mem_allTwoLits {nv : ℕ} (l : Literal (Fin nv)) : l ∈ allTwoLits nv := by
  rcases l with ⟨v, b⟩
  simp only [allTwoLits, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨v, ?_⟩
  cases b <;> simp

theorem mem_allTwoClauses {nv : ℕ} {c : Clause (Fin nv)} :
    c ∈ allTwoClauses nv ↔ c.length = 1 ∨ c.length = 2 := by
  constructor
  · intro hc
    simp only [allTwoClauses, List.mem_append, List.mem_map, List.mem_flatMap] at hc
    rcases hc with ⟨l, _, rfl⟩ | ⟨l₁, _, l₂, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h1 | h2)
    · rcases c with _ | ⟨l, _ | _⟩ <;> simp at h1
      exact List.mem_append_left _ (List.mem_map.mpr ⟨l, mem_allTwoLits l, rfl⟩)
    · rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | _⟩⟩ <;> simp at h2
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l₁, mem_allTwoLits l₁, ?_⟩)
      exact List.mem_map.mpr ⟨l₂, mem_allTwoLits l₂, rfl⟩

/-- Deduplicate a list of arity-`1`/`2` clauses (`parallel-edge.tikz`, `zh-sat.tex:924`). -/
def dedupTwoCNF {nv : ℕ} (φ : CNF (Fin nv)) : CNF (Fin nv) :=
  (allTwoClauses nv).filter fun c ↦ decide (c ∈ φ)

/-- Structural invariant of `TwoSATNetState`: every clause has arity `1` or `2` and `clauses` is
a sublist of `allTwoClauses numVars` (no duplicate `H(0)`-boxes). -/
def WellFormed (st : TwoSATNetState) : Prop :=
  st.clauses.Sublist (allTwoClauses st.numVars)

/-- Number of clauses incident to variable white dot `v` (`zh-sat.tex:931`). -/
def varDegree (st : TwoSATNetState) (v : Fin st.numVars) : ℕ :=
  (st.clauses.filter fun c ↦ c.any fun l ↦ decide (l.1 = v)).length

/-- Exact Boolean tensor evaluation of `st` over `BoolSemiring`. -/
def evalBool (st : TwoSATNetState) : BoolSemiring :=
  if st.unsatFlag then 0
  else ∑ x : Fin st.numVars → Bool, if st.clauses.eval x = true then 1 else 0

theorem evalBool_eq_one_iff (st : TwoSATNetState) :
    st.evalBool = 1 ↔ st.unsatFlag = false ∧ st.clauses.Satisfiable := by
  unfold evalBool
  cases st.unsatFlag
  · rw [ite_eq_right Bool.false_ne_true, BoolSemiring.sum_eq_one_iff]
    constructor
    · rintro ⟨x, _, hx⟩
      refine ⟨rfl, x, ?_⟩
      cases h : st.clauses.eval x <;> simp_all
    · rintro ⟨_, x, hx⟩
      exact ⟨x, Finset.mem_univ x, by simp [hx]⟩
  · simp

private theorem filter_allTwoLits_var_le {nv : ℕ} (v : Fin nv) :
    ((allTwoLits nv).filter fun l ↦ decide (l.1 = v)).length ≤ 2 := by
  have h : ∀ L : List (Fin nv), L.Nodup →
      ((L.flatMap fun w ↦ [(w, false), (w, true)]).filter fun l ↦ decide (l.1 = v)).length ≤ 2 := by
    intro L hnd
    induction L with
    | nil => simp
    | cons w ws ih =>
      rcases List.nodup_cons.mp hnd with ⟨hw_not_mem, hnd_ws⟩
      by_cases hwv : w = v
      · subst hwv
        have hzero : ((ws.flatMap fun u ↦ [(u, false), (u, true)]).filter
            fun l ↦ decide (l.1 = w)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro l hl
          simp only [List.mem_flatMap] at hl
          obtain ⟨u, hu, hl'⟩ := hl
          have hne : u ≠ w := fun h ↦ hw_not_mem (h ▸ hu)
          rcases List.mem_cons.mp hl' with rfl | hl''
          · simp [hne]
          · simp only [List.mem_singleton] at hl''; subst hl''; simp [hne]
        simp [List.flatMap_cons, List.filter, hzero]
      · simp [List.flatMap_cons, List.filter, hwv, ih hnd_ws]
  exact h (List.finRange nv) (List.nodup_finRange nv)

/-- Quadratic clause-count bound and linear white-dot degree bound (`zh-sat.tex:930–935`):
every `WellFormed` `2SAT` state with `k = st.numVars` remaining variables has at most
`2 * k + 4 * k ^ 2` `H(0)`-boxes, every clause has arity `1` or `2`, and every variable white dot
has incident clause degree `≤ 2 + 8 * k`. -/
theorem wellFormed_poly_bounds (st : TwoSATNetState) (hwf : st.WellFormed) :
    (∀ c ∈ st.clauses, c.length = 1 ∨ c.length = 2) ∧
    st.clauses.length ≤ 2 * st.numVars + 4 * st.numVars ^ 2 ∧
    ∀ v : Fin st.numVars, st.varDegree v ≤ 2 + 8 * st.numVars := by
  refine ⟨fun c hc ↦ mem_allTwoClauses.mp (hwf.subset hc),
    hwf.length_le.trans (le_of_eq (length_allTwoClauses st.numVars)), fun v ↦ ?_⟩
  unfold varDegree
  have hsub : (st.clauses.filter fun c ↦ c.any fun l ↦ decide (l.1 = v)).Sublist
      ((allTwoClauses st.numVars).filter fun c ↦ c.any fun l ↦ decide (l.1 = v)) :=
    hwf.filter _
  refine hsub.length_le.trans ?_
  simp only [allTwoClauses, List.filter_append, List.length_append]
  have hunit : (((allTwoLits st.numVars).map fun l ↦ [l]).filter
      fun c ↦ c.any fun l ↦ decide (l.1 = v)).length ≤ 2 := by
    rw [List.filter_map, List.length_map]
    have hcomp : ((fun c : Clause (Fin st.numVars) ↦ c.any fun l ↦ decide (l.1 = v)) ∘
        fun l ↦ [l]) = fun l ↦ decide (l.1 = v) := by
      funext l; simp [List.any_cons]
    rw [hcomp]
    exact filter_allTwoLits_var_le v
  have hbin : (((allTwoLits st.numVars).flatMap fun l₁ ↦
        (allTwoLits st.numVars).map fun l₂ ↦ [l₁, l₂]).filter
      fun c ↦ c.any fun l ↦ decide (l.1 = v)).length ≤ 8 * st.numVars := by
    let L := allTwoLits st.numVars
    have hL : L.length = 2 * st.numVars := length_allTwoLits st.numVars
    have hsplit_bin : ∀ L₁ : List (Literal (Fin st.numVars)),
        ((L₁.flatMap fun l₁ ↦ L.map fun l₂ ↦ [l₁, l₂]).filter
          fun c ↦ c.any fun l ↦ decide (l.1 = v)).length ≤
        (L₁.filter fun l₁ ↦ decide (l₁.1 = v)).length * L.length +
        L₁.length * (L.filter fun l₂ ↦ decide (l₂.1 = v)).length := by
      intro L₁
      induction L₁ with
      | nil => simp
      | cons l₁ ls ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
          List.length_map, List.length_cons]
        by_cases hl1 : l₁.1 = v
        · have hmap_le : (L.filter
              ((fun c : Clause (Fin st.numVars) ↦ c.any fun l ↦ decide (l.1 = v)) ∘
                fun l₂ ↦ [l₁, l₂])).length ≤ L.length :=
            List.length_filter_le _ _
          rw [List.filter_cons_of_pos (by simp [hl1]), List.length_cons]
          nlinarith
        · have hpred : ((fun c : Clause (Fin st.numVars) ↦ c.any fun l ↦ decide (l.1 = v)) ∘
              fun l₂ ↦ [l₁, l₂]) = fun l₂ ↦ decide (l₂.1 = v) := by
            funext l₂; simp [List.any_cons, hl1]
          rw [List.filter_cons_of_neg (by simp [hl1]), hpred]
          nlinarith
    have hb := hsplit_bin L
    have hv2 := filter_allTwoLits_var_le v
    change _ ≤ 8 * st.numVars
    nlinarith
  linarith [hunit, hbin]

/-- Remove all occurrences of the last variable `Fin.last nv` from a clause on `Fin (nv + 1)`. -/
def stripPivot {nv : ℕ} : Clause (Fin (nv + 1)) → Clause (Fin nv)
  | [] => []
  | (v, b) :: ls =>
    if h : v.val < nv then (⟨v.val, h⟩, b) :: stripPivot ls else stripPivot ls

private theorem length_stripPivot_le {nv : ℕ} :
    ∀ c : Clause (Fin (nv + 1)), (stripPivot c).length ≤ c.length
  | [] => le_rfl
  | (_, _) :: ls => by
    have ih := length_stripPivot_le ls
    simp only [stripPivot]
    split_ifs <;> simp <;> omega

private theorem length_stripPivot_lt_of_mem {nv : ℕ} {b₀ : Bool} :
    ∀ {c : Clause (Fin (nv + 1))}, (Fin.last nv, b₀) ∈ c →
      (stripPivot c).length + 1 ≤ c.length
  | [], h => absurd h List.not_mem_nil
  | (v, b) :: ls, h => by
    rcases List.mem_cons.mp h with heq | hmem
    · cases heq
      simp only [stripPivot, Fin.val_last, lt_self_iff_false, ↓reduceDIte, List.length_cons]
      exact Nat.succ_le_succ (length_stripPivot_le ls)
    · have ih := length_stripPivot_lt_of_mem hmem
      simp only [stripPivot, List.length_cons]
      split_ifs <;> simp <;> omega

private theorem eval_snoc_eq_pivot_split {nv : ℕ} (y : Fin nv → Bool) (x₀ : Bool) :
    ∀ c : Clause (Fin (nv + 1)),
      c.eval (Fin.snoc y x₀) =
        ((decide ((Fin.last nv, true) ∈ c) && x₀) ||
         (decide ((Fin.last nv, false) ∈ c) && !x₀) ||
         (stripPivot c).eval y)
  | [] => rfl
  | (v, b) :: ls => by
    have ih := eval_snoc_eq_pivot_split y x₀ ls
    by_cases hv : v.val < nv
    · have hv_ne : v ≠ Fin.last nv := fun h ↦ by subst h; simp at hv
      have hnt : (Fin.last nv, true) ∈ (v, b) :: ls ↔ (Fin.last nv, true) ∈ ls := by
        simp [hv_ne.symm]
      have hnf : (Fin.last nv, false) ∈ (v, b) :: ls ↔ (Fin.last nv, false) ∈ ls := by
        simp [hv_ne.symm]
      have hsnoc : Fin.snoc (α := fun _ ↦ Bool) y x₀ v = y ⟨v.val, hv⟩ := by
        have hvc : v = (⟨v.val, hv⟩ : Fin nv).castSucc := Fin.ext rfl
        conv_lhs => rw [hvc]
        rw [Fin.snoc_castSucc]
      simp only [Clause.eval_cons, ih, stripPivot, hv, ↓reduceDIte, hnt, hnf, Literal.eval, hsnoc]
      cases g1 : (y ⟨v.val, hv⟩ == b) <;>
        cases g2 : (decide ((Fin.last nv, true) ∈ ls) && x₀) <;>
        cases g3 : (decide ((Fin.last nv, false) ∈ ls) && !x₀) <;>
        cases g4 : (stripPivot ls).eval y <;> rfl
    · have hv_eq : v = Fin.last nv := by
        have hlt := v.isLt
        exact Fin.ext (by simp [Fin.val_last]; omega)
      subst hv_eq
      simp only [Clause.eval_cons, ih, stripPivot, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        Literal.eval, Fin.snoc_last]
      cases b
      · have hnt : (Fin.last nv, true) ∈ (Fin.last nv, false) :: ls ↔ (Fin.last nv, true) ∈ ls :=
          by simp
        simp only [hnt, List.mem_cons, true_or, decide_true, Bool.true_and]
        cases x₀ <;>
          cases g2 : decide ((Fin.last nv, true) ∈ ls) <;>
          cases g3 : decide ((Fin.last nv, false) ∈ ls) <;>
          cases g4 : (stripPivot ls).eval y <;> rfl
      · have hnf : (Fin.last nv, false) ∈ (Fin.last nv, true) :: ls ↔ (Fin.last nv, false) ∈ ls :=
          by simp
        simp only [hnf, List.mem_cons, true_or, decide_true, Bool.true_and]
        cases x₀ <;>
          cases g2 : decide ((Fin.last nv, true) ∈ ls) <;>
          cases g3 : decide ((Fin.last nv, false) ∈ ls) <;>
          cases g4 : (stripPivot ls).eval y <;> rfl

private theorem clause_eval_append {V : Type*} (σ : V → Bool) :
    ∀ c₁ c₂ : Clause V, (c₁ ++ c₂).eval σ = (c₁.eval σ || c₂.eval σ)
  | [], _ => by simp [Clause.eval]
  | l :: c₁, c₂ => by simp [Clause.eval_cons, clause_eval_append σ c₁ c₂, Bool.or_assoc]

/-- Eliminate one variable white dot from a `2SAT` network using `eq:2sat-rule` (`2sat-rule.tikz`),
self-loop tidy-up (`0box-loop-rules.tikz`), and duplicate `H(0)` removal (`parallel-edge.tikz`). -/
def elimVarStep (st : TwoSATNetState) : TwoSATNetState :=
  match st.numVars, st.clauses with
  | 0, _ => st
  | nv + 1, cs =>
    let nonTaut := cs.filter fun c ↦
      !(decide ((Fin.last nv, true) ∈ c) && decide ((Fin.last nv, false) ∈ c))
    let posRes := (nonTaut.filter fun c ↦ decide ((Fin.last nv, true) ∈ c)).map stripPivot
    let negRes := (nonTaut.filter fun c ↦ decide ((Fin.last nv, false) ∈ c)).map stripPivot
    let untouched := (nonTaut.filter fun c ↦
      !decide ((Fin.last nv, true) ∈ c) && !decide ((Fin.last nv, false) ∈ c)).map stripPivot
    let resolvents := posRes.flatMap fun α ↦ negRes.map fun β ↦ α ++ β
    let raw := untouched ++ resolvents
    let hasEmpty := raw.any List.isEmpty
    { numVars := nv
      unsatFlag := st.unsatFlag || hasEmpty
      clauses := dedupTwoCNF (raw.filter fun d ↦ !d.isEmpty) }

/-- `elimVarStep` preserves `WellFormed`, decreases `numVars` by `1` (when positive), and
preserves `evalBool` (`1_𝔹` iff satisfiable, `0_𝔹` iff unsatisfiable). -/
theorem elimVarStep_spec (st : TwoSATNetState) (hwf : st.WellFormed) :
    (elimVarStep st).WellFormed ∧
    (elimVarStep st).numVars = st.numVars - 1 ∧
    (elimVarStep st).evalBool = st.evalBool := by
  rcases st with ⟨nv, uf, cs⟩
  cases nv with
  | zero => exact ⟨hwf, rfl, rfl⟩
  | succ nv =>
    have hcs_len : ∀ c ∈ cs, c.length = 1 ∨ c.length = 2 :=
      fun c hc ↦ mem_allTwoClauses.mp (hwf.subset hc)
    let nonTaut := cs.filter fun c ↦
      !(decide ((Fin.last nv, true) ∈ c) && decide ((Fin.last nv, false) ∈ c))
    let posRes := (nonTaut.filter fun c ↦ decide ((Fin.last nv, true) ∈ c)).map stripPivot
    let negRes := (nonTaut.filter fun c ↦ decide ((Fin.last nv, false) ∈ c)).map stripPivot
    let untouched := (nonTaut.filter fun c ↦
      !decide ((Fin.last nv, true) ∈ c) && !decide ((Fin.last nv, false) ∈ c)).map stripPivot
    let resolvents := posRes.flatMap fun α ↦ negRes.map fun β ↦ α ++ β
    let raw := untouched ++ resolvents
    have hwf' : (elimVarStep ⟨nv + 1, uf, cs⟩).WellFormed := by
      unfold elimVarStep WellFormed dedupTwoCNF
      exact List.filter_sublist
    refine ⟨hwf', rfl, ?_⟩
    have hraw_len : ∀ d ∈ raw, d.length ≤ 2 := by
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
        have hc_cs : c ∈ cs := List.mem_of_mem_filter (List.mem_of_mem_filter hc)
        have h12 := hcs_len c hc_cs
        have hle := length_stripPivot_le c
        omega
      · simp only [resolvents, posRes, negRes, List.mem_flatMap, List.mem_map] at hd
        obtain ⟨α, ⟨c₁, hc₁, rfl⟩, β, ⟨c₂, hc₂, rfl⟩, rfl⟩ := hd
        have hp1 : (Fin.last nv, true) ∈ c₁ := of_decide_eq_true (List.mem_filter.mp hc₁).2
        have hn2 : (Fin.last nv, false) ∈ c₂ := of_decide_eq_true (List.mem_filter.mp hc₂).2
        have hc1_cs : c₁ ∈ cs :=
          List.mem_of_mem_filter (List.mem_of_mem_filter hc₁)
        have hc2_cs : c₂ ∈ cs :=
          List.mem_of_mem_filter (List.mem_of_mem_filter hc₂)
        have hl1 := length_stripPivot_lt_of_mem hp1
        have hl2 := length_stripPivot_lt_of_mem hn2
        have h12_1 := hcs_len c₁ hc1_cs
        have h12_2 := hcs_len c₂ hc2_cs
        rw [List.length_append]
        omega
    have hraw_equiv : ∀ y : Fin nv → Bool,
        (∃ x₀ : Bool, cs.eval (Fin.snoc y x₀) = true) ↔
        (∀ d ∈ raw, d.eval y = true) := by
      intro y
      have hcs_all : ∀ x₀ : Bool,
          (cs.eval (Fin.snoc y x₀) = true) ↔
          (∀ d ∈ untouched, d.eval y = true) ∧
          (∀ α ∈ posRes, (x₀ || α.eval y) = true) ∧
          (∀ β ∈ negRes, (!x₀ || β.eval y) = true) := by
        intro x₀
        simp only [CNF.eval, List.all_eq_true, untouched, posRes, negRes, nonTaut,
          List.mem_map, List.mem_filter]
        constructor
        · intro h
          refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨c, ⟨⟨hc, _⟩, h0⟩, rfl⟩
            have hev := h c hc
            rw [eval_snoc_eq_pivot_split] at hev
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
            rw [h0.1, h0.2] at hev
            simpa using hev
          · rintro _ ⟨c, ⟨⟨hc, hnt⟩, hp⟩, rfl⟩
            have hev := h c hc
            rw [eval_snoc_eq_pivot_split, hp] at hev
            have hnf : decide ((Fin.last nv, false) ∈ c) = false := by
              rw [hp] at hnt; simpa using hnt
            rw [hnf] at hev
            cases x₀ <;> cases hs : (stripPivot c).eval y <;> simp_all
          · rintro _ ⟨c, ⟨⟨hc, hnt⟩, hn⟩, rfl⟩
            have hev := h c hc
            rw [eval_snoc_eq_pivot_split, hn] at hev
            have hnp : decide ((Fin.last nv, true) ∈ c) = false := by
              rw [hn] at hnt; simpa using hnt
            rw [hnp] at hev
            cases x₀ <;> cases hs : (stripPivot c).eval y <;> simp_all
        · rintro ⟨hu, hp, hn⟩ c hc
          rw [eval_snoc_eq_pivot_split]
          cases g1 : decide ((Fin.last nv, true) ∈ c) <;>
            cases g2 : decide ((Fin.last nv, false) ∈ c)
          · have hd := hu (stripPivot c) ⟨c, ⟨⟨hc, by simp [g1, g2]⟩, by simp [g1, g2]⟩, rfl⟩
            simp [hd]
          · have hd := hn (stripPivot c) ⟨c, ⟨⟨hc, by simp [g1, g2]⟩, g2⟩, rfl⟩
            cases x₀ <;> cases hs : (stripPivot c).eval y <;> simp_all
          · have hd := hp (stripPivot c) ⟨c, ⟨⟨hc, by simp [g1, g2]⟩, g1⟩, rfl⟩
            cases x₀ <;> cases hs : (stripPivot c).eval y <;> simp_all
          · cases x₀ <;> simp
      simp_rw [hcs_all]
      have hres_mem : (∀ d ∈ raw, d.eval y = true) ↔
          (∀ d ∈ untouched, d.eval y = true) ∧
          (∀ α ∈ posRes, ∀ β ∈ negRes, (α.eval y || β.eval y) = true) := by
        simp only [raw, resolvents, List.mem_append, List.mem_flatMap, List.mem_map]
        constructor
        · intro h
          refine ⟨fun d hd ↦ h d (Or.inl hd), fun α hα β hβ ↦ ?_⟩
          have hab := h (α ++ β) (Or.inr ⟨α, hα, β, hβ, rfl⟩)
          rwa [clause_eval_append] at hab
        · rintro ⟨hu, hr⟩ d (hd | ⟨α, hα, β, hβ, rfl⟩)
          · exact hu d hd
          · rw [clause_eval_append]; exact hr α hα β hβ
      rw [hres_mem]
      constructor
      · rintro ⟨x₀, hu, hp, hn⟩
        refine ⟨hu, fun α hα β hβ ↦ ?_⟩
        cases x₀
        · have := hp α hα; simp at this; simp [this]
        · have := hn β hβ; simp at this; simp [this]
      · rintro ⟨hu, hr⟩
        by_cases hp_all : ∀ α ∈ posRes, α.eval y = true
        · exact ⟨false, hu, fun α hα ↦ by simp [hp_all α hα], fun _ _ ↦ rfl⟩
        · obtain ⟨α₀, hα₀, hα_f⟩ : ∃ α ∈ posRes, α.eval y = false := by
            simpa [Bool.not_eq_true] using hp_all
          refine ⟨true, hu, fun _ _ ↦ rfl, fun β hβ ↦ ?_⟩
          have := hr α₀ hα₀ β hβ
          simpa [hα_f] using this
    suffices hiff_one : (elimVarStep ⟨nv + 1, uf, cs⟩).evalBool = 1 ↔
        (⟨nv + 1, uf, cs⟩ : TwoSATNetState).evalBool = 1 by
      rcases BoolSemiring.eq_zero_or_eq_one (elimVarStep ⟨nv + 1, uf, cs⟩).evalBool with hL | hL <;>
        rcases BoolSemiring.eq_zero_or_eq_one (⟨nv + 1, uf, cs⟩ : TwoSATNetState).evalBool
          with hR | hR <;> simp_all
    rw [evalBool_eq_one_iff, evalBool_eq_one_iff]
    unfold elimVarStep
    dsimp only
    change ((uf || raw.any List.isEmpty) = false ∧
        (dedupTwoCNF (raw.filter fun d ↦ !d.isEmpty)).Satisfiable) ↔
      uf = false ∧ cs.Satisfiable
    cases uf
    · simp only [Bool.false_or, true_and]
      by_cases hemp : raw.any List.isEmpty = true
      · simp only [hemp, Bool.true_eq_false, false_and, false_iff]
        obtain ⟨d, hd_mem, hd_emp⟩ := List.any_eq_true.mp hemp
        have hd_nil : d = [] := List.isEmpty_iff.mp hd_emp
        subst hd_nil
        rintro ⟨x, hx⟩
        have hsnoc : Fin.snoc (fun i : Fin nv ↦ x i.castSucc) (x (Fin.last nv)) = x := by
          funext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j
        rw [← hsnoc] at hx
        have hnil := (hraw_equiv (fun i ↦ x i.castSucc)).mp ⟨x (Fin.last nv), hx⟩ [] hd_mem
        simp [Clause.eval] at hnil
      · have hemp' : raw.any List.isEmpty = false := Bool.eq_false_iff.mpr hemp
        simp only [hemp', true_and]
        have hdedup_eval : ∀ y : Fin nv → Bool,
            (dedupTwoCNF (raw.filter fun d ↦ !d.isEmpty)).eval y = true ↔
              ∀ d ∈ raw, d.eval y = true := by
          intro y
          simp only [CNF.eval, List.all_eq_true, dedupTwoCNF, List.mem_filter,
            decide_eq_true_eq]
          constructor
          · intro h d hd
            have hne : d ≠ [] := by
              rintro rfl
              exact Bool.false_ne_true (hemp'.symm.trans (List.any_eq_true.mpr ⟨[], hd, rfl⟩))
            have hd_ne : (!d.isEmpty) = true := by
              cases d with
              | nil => exact absurd rfl hne
              | cons _ _ => rfl
            have h12 : d.length = 1 ∨ d.length = 2 := by
              have hle := hraw_len d hd
              have hpos : 0 < d.length := List.length_pos_iff.mpr hne
              omega
            exact h d ⟨mem_allTwoClauses.mpr h12, hd, hd_ne⟩
          · rintro h d ⟨_, hd, _⟩
            exact h d hd
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨x₀, hx₀⟩ := (hraw_equiv y).mpr ((hdedup_eval y).mp hy)
          exact ⟨Fin.snoc y x₀, hx₀⟩
        · rintro ⟨x, hx⟩
          have hsnoc : Fin.snoc (fun i : Fin nv ↦ x i.castSucc) (x (Fin.last nv)) = x := by
            funext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j
          rw [← hsnoc] at hx
          exact ⟨fun i ↦ x i.castSucc,
            (hdedup_eval _).mpr ((hraw_equiv _).mp ⟨x (Fin.last nv), hx⟩)⟩
    · simp

/-- Iterate `elimVarStep` for `t` steps. -/
def elimSteps : ℕ → TwoSATNetState → TwoSATNetState
  | 0, st => st
  | t + 1, st => elimVarStep (elimSteps t st)

/-- Full Boolean `2SAT` variable-elimination procedure (`zh-sat.tex:901–936`). -/
def fullSimplify (st : TwoSATNetState) : TwoSATNetState :=
  elimSteps st.numVars st

/-- At every step `t` of `elimSteps`, `WellFormed` holds, `numVars = st.numVars - t`, the number
of remaining `H(0)`-boxes is `≤ 2 * k + 4 * k ^ 2`, every white dot has degree `≤ 2 + 8 * k`
(`k = st.numVars - t`), and `evalBool` is preserved. -/
theorem elimSteps_invariants (t : ℕ) (st : TwoSATNetState) (hwf : st.WellFormed) :
    let st_t := elimSteps t st
    st_t.WellFormed ∧
    st_t.numVars = st.numVars - t ∧
    st_t.clauses.length ≤ 2 * (st.numVars - t) + 4 * (st.numVars - t) ^ 2 ∧
    (∀ v : Fin st_t.numVars, st_t.varDegree v ≤ 2 + 8 * (st.numVars - t)) ∧
    st_t.evalBool = st.evalBool := by
  induction t with
  | zero =>
    have hb := wellFormed_poly_bounds st hwf
    simpa [elimSteps] using ⟨hwf, hb.2.1, hb.2.2⟩
  | succ t ih =>
    obtain ⟨hwf_t, hnv_t, _, _, hev_t⟩ := ih
    obtain ⟨hwf_s, hnv_s, hev_s⟩ := elimVarStep_spec (elimSteps t st) hwf_t
    have hnv_eq : (elimSteps (t + 1) st).numVars = st.numVars - (t + 1) := by
      simp only [elimSteps, hnv_s, hnv_t]; omega
    have hb := wellFormed_poly_bounds (elimSteps (t + 1) st) hwf_s
    refine ⟨hwf_s, hnv_eq, ?_, fun v ↦ ?_, hev_s.trans hev_t⟩
    · simpa [hnv_eq] using hb.2.1
    · simpa [hnv_eq] using hb.2.2 v

/-- After `fullSimplify`, zero variables and zero clauses remain, and `evalBool` equals `1_𝔹` iff
the initial state was satisfiable (`zh-sat.tex:901–936`). -/
theorem fullSimplify_sound (st : TwoSATNetState) (hwf : st.WellFormed) :
    st.fullSimplify.numVars = 0 ∧
    st.fullSimplify.clauses = [] ∧
    st.fullSimplify.evalBool = st.evalBool := by
  have h := elimSteps_invariants st.numVars st hwf
  have hnv : st.fullSimplify.numVars = 0 := by
    unfold fullSimplify; rw [h.2.1, Nat.sub_self]
  have hcl : st.fullSimplify.clauses = [] := by
    unfold fullSimplify
    have hlen := h.2.2.1
    rw [Nat.sub_self] at hlen
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (by simpa using hlen))
  exact ⟨hnv, hcl, h.2.2.2.2⟩

/-- Compile any `2-CNF` formula `φ : CNF (Fin n)` (`∀ c ∈ φ, c.length ≤ 2`) into a `WellFormed`
`TwoSATNetState`. -/
def ofTwoCNF {n : ℕ} (φ : CNF (Fin n)) : TwoSATNetState :=
  { numVars := n
    unsatFlag := φ.any List.isEmpty
    clauses := dedupTwoCNF (φ.filter fun c ↦ !c.isEmpty) }

theorem wellFormed_ofTwoCNF {n : ℕ} (φ : CNF (Fin n)) : (ofTwoCNF φ).WellFormed :=
  List.filter_sublist

theorem fullSimplify_ofTwoCNF_iff_satisfiable {n : ℕ} (φ : CNF (Fin n))
    (h2 : ∀ c ∈ φ, c.length ≤ 2) :
    (ofTwoCNF φ).fullSimplify.evalBool = 1 ↔ φ.Satisfiable := by
  rw [(fullSimplify_sound _ (wellFormed_ofTwoCNF φ)).2.2, evalBool_eq_one_iff]
  unfold ofTwoCNF
  dsimp only
  by_cases hemp : φ.any List.isEmpty = true
  · simp only [hemp, Bool.true_eq_false, false_and, false_iff]
    obtain ⟨c, hc, hc_emp⟩ := List.any_eq_true.mp hemp
    rw [List.isEmpty_iff] at hc_emp; subst hc_emp
    rintro ⟨x, hx⟩
    have := (List.all_eq_true.mp hx) [] hc
    simp [Clause.eval] at this
  · have hemp' : φ.any List.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hemp', true_and, CNF.Satisfiable]
    refine exists_congr fun x ↦ ?_
    simp only [CNF.eval, List.all_eq_true, dedupTwoCNF, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro h c hc
      have hne : c ≠ [] := by
        rintro rfl
        exact Bool.false_ne_true (hemp'.symm.trans (List.any_eq_true.mpr ⟨[], hc, rfl⟩))
      have h12 : c.length = 1 ∨ c.length = 2 := by
        have hle := h2 c hc
        have hpos : 0 < c.length := List.length_pos_iff.mpr hne
        omega
      exact h c ⟨mem_allTwoClauses.mpr h12, hc, by simp [hne]⟩
    · rintro h c ⟨_, hc, _⟩
      exact h c hc

/-- Non-degenerate satisfiable and unsatisfiable `2SAT` rewriting witnesses on `3` variables. -/
theorem twoSat_fullSimplify_witnesses :
    let φSat : CNF (Fin 3) :=
      [[(0, true), (1, true)], [(0, false), (2, true)], [(1, false), (2, false)]]
    let φUnsat : CNF (Fin 3) :=
      [[(0, true), (1, true)], [(0, true), (1, false)],
       [(0, false), (2, true)], [(0, false), (2, false)]]
    (ofTwoCNF φSat).fullSimplify.evalBool = 1 ∧
    (ofTwoCNF φUnsat).fullSimplify.evalBool = 0 := by
  refine ⟨?_, ?_⟩
  · rw [fullSimplify_ofTwoCNF_iff_satisfiable _ (by decide)]
    exact ⟨![true, false, true], by decide⟩
  · let φUnsat : CNF (Fin 3) :=
      [[(0, true), (1, true)], [(0, true), (1, false)],
       [(0, false), (2, true)], [(0, false), (2, false)]]
    have hnsat : ¬ CNF.Satisfiable φUnsat := by
      rintro ⟨x, hx⟩
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
        simp [φUnsat, CNF.eval, Clause.eval, Literal.eval, hx0, hx1, hx2] at hx
    rcases BoolSemiring.eq_zero_or_eq_one (ofTwoCNF φUnsat).fullSimplify.evalBool with h0 | h1
    · exact h0
    · exfalso
      exact hnsat ((fullSimplify_ofTwoCNF_iff_satisfiable φUnsat (by decide)).mp h1)

end TwoSATNetState

/-! ### §4.4 General `#SAT` and `SAT` Variable-Elimination Rules (`zh-sat.tex:938–965`) -/

/-- Left-hand side of the `#SAT` / `SAT` variable-elimination rule (`sharpsat-rule.tikz`,
`zh-sat.tex:950`; `sat-rule.tikz`, `zh-sat.tex:955`):
a central variable white dot `x₀` connected via `NOT`-dots to `l` top `H(0)`-boxes of residual
arities `m s` and via naked wires to `k` bottom `H(0)`-boxes of residual arities `n r`. -/
def sharpSatRuleLHS (S : Type*) [CommSemiring S] {l k : ℕ} {m : Fin l → ℕ} {n : Fin k → ℕ}
    (u : ∀ s : Fin l, Fin (m s) → Bool) (v : ∀ r : Fin k, Fin (n r) → Bool) : S :=
  ∑ x₀ : Bool,
    (∏ s : Fin l, if (!x₀ = true) ∧ (∀ a : Fin (m s), u s a = true) then (0 : S) else 1) *
    (∏ r : Fin k, if (x₀ = true) ∧ (∀ b : Fin (n r), v r b = true) then (0 : S) else 1)

/-- Right-hand side of the Boolean `SAT` rule (`eq:sat-rule`, `sat-rule.tikz`, `zh-sat.tex:955`):
`l * k` resolved `H(0)`-boxes of arities `m s + n r`. -/
def satRuleRHS (S : Type*) [CommSemiring S] {l k : ℕ} {m : Fin l → ℕ} {n : Fin k → ℕ}
    (u : ∀ s : Fin l, Fin (m s) → Bool) (v : ∀ r : Fin k, Fin (n r) → Bool) : S :=
  ∏ s : Fin l, ∏ r : Fin k,
    if (∀ a : Fin (m s), u s a = true) ∧ (∀ b : Fin (n r), v r b = true) then (0 : S) else 1

/-- Literal right-hand side of the unnumbered `#SAT` diagram (`sharpsat-rule.tikz`,
`zh-sat.tex:950`), where the `H(2)`-box is connected via `NOT`-dots directly to every external
white dot `(u s a, v r b)`. -/
def sharpSatRuleLiteralRHS (S : Type*) [CommSemiring S] {l k : ℕ} {m : Fin l → ℕ}
    {n : Fin k → ℕ} (u : ∀ s : Fin l, Fin (m s) → Bool)
    (v : ∀ r : Fin k, Fin (n r) → Bool) : S :=
  satRuleRHS S u v *
    if (∀ s : Fin l, ∀ a : Fin (m s), u s a = false) ∧
       (∀ r : Fin k, ∀ b : Fin (n r), v r b = false) then 2 else 1

/-- Sharp pure-`NatZH` right-hand side for `#SAT`: `satRuleRHS` multiplied by `l + k` auxiliary
clause-satisfaction white dots `(t, w)` constrained by `⟨Z, H(0), NOT⟩` Tseitin-`NAND` gadgets and
fed into a single `(l + k)`-legged `H(2)`-box. -/
def sharpSatRuleRepairedRHS (S : Type*) [CommSemiring S] {l k : ℕ} {m : Fin l → ℕ}
    {n : Fin k → ℕ} (u : ∀ s : Fin l, Fin (m s) → Bool)
    (v : ∀ r : Fin k, Fin (n r) → Bool) : S :=
  satRuleRHS S u v *
    ∑ t : Fin l → Bool, ∑ w : Fin k → Bool,
      (∏ s : Fin l,
        (if t s = true ∧ (∀ a : Fin (m s), u s a = true) then (0 : S) else 1) *
        (∏ a : Fin (m s), if (!t s = true) ∧ (!u s a = true) then (0 : S) else 1)) *
      (∏ r : Fin k,
        (if w r = true ∧ (∀ b : Fin (n r), v r b = true) then (0 : S) else 1) *
        (∏ b : Fin (n r), if (!w r = true) ∧ (!v r b = true) then (0 : S) else 1)) *
      (if (∀ s : Fin l, t s = true) ∧ (∀ r : Fin k, w r = true) then 2 else 1)

/-- Closed-form evaluation of `sharpSatRuleLHS S u v` over any commutative semiring `S`. -/
theorem eval_sharpSatRuleLHS (S : Type*) [CommSemiring S] {l k : ℕ} {m : Fin l → ℕ}
    {n : Fin k → ℕ} (u : ∀ s : Fin l, Fin (m s) → Bool)
    (v : ∀ r : Fin k, Fin (n r) → Bool) :
    sharpSatRuleLHS S u v =
      if (∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true) ∧
         (∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true) then 2
      else if (∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true) ∨
              (∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true) then 1
      else 0 := by
  classical
  unfold sharpSatRuleLHS
  rw [Fintype.sum_bool]
  have htop : (∏ s : Fin l, if ∀ a : Fin (m s), u s a = true then (0 : S) else 1) =
      if ∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true then 1 else 0 := by
    by_cases ht : ∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true
    · rw [ite_eq_left ht]
      exact Finset.prod_eq_one fun s _ ↦ ite_eq_right (ht s)
    · rw [ite_eq_right ht]
      obtain ⟨s₀, hs₀⟩ : ∃ s : Fin l, ∀ a : Fin (m s), u s a = true := by simpa using ht
      exact Finset.prod_eq_zero (Finset.mem_univ s₀) (ite_eq_left hs₀)
  have hbot : (∏ r : Fin k, if ∀ b : Fin (n r), v r b = true then (0 : S) else 1) =
      if ∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true then 1 else 0 := by
    by_cases hb : ∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true
    · rw [ite_eq_left hb]
      exact Finset.prod_eq_one fun r _ ↦ ite_eq_right (hb r)
    · rw [ite_eq_right hb]
      obtain ⟨r₀, hr₀⟩ : ∃ r : Fin k, ∀ b : Fin (n r), v r b = true := by simpa using hb
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_left hr₀)
  have h_true :
      (∏ s : Fin l, if (!true = true) ∧ (∀ a : Fin (m s), u s a = true) then (0 : S) else 1) *
      (∏ r : Fin k, if (true = true) ∧ (∀ b : Fin (n r), v r b = true) then (0 : S) else 1) =
      if ∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true then 1 else 0 := by
    have h1 : (∏ s : Fin l,
        if (!true = true) ∧ (∀ a : Fin (m s), u s a = true) then (0 : S) else 1) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by simp
    have h2 : (∏ r : Fin k,
        if (true = true) ∧ (∀ b : Fin (n r), v r b = true) then (0 : S) else 1) =
        ∏ r : Fin k, if ∀ b : Fin (n r), v r b = true then (0 : S) else 1 :=
      Finset.prod_congr rfl fun _ _ ↦ by simp
    rw [h1, one_mul, h2, hbot]
  have h_false :
      (∏ s : Fin l, if (!false = true) ∧ (∀ a : Fin (m s), u s a = true) then (0 : S) else 1) *
      (∏ r : Fin k, if (false = true) ∧ (∀ b : Fin (n r), v r b = true) then (0 : S) else 1) =
      if ∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true then 1 else 0 := by
    have h1 : (∏ s : Fin l,
        if (!false = true) ∧ (∀ a : Fin (m s), u s a = true) then (0 : S) else 1) =
        ∏ s : Fin l, if ∀ a : Fin (m s), u s a = true then (0 : S) else 1 :=
      Finset.prod_congr rfl fun _ _ ↦ by simp
    have h2 : (∏ r : Fin k,
        if (false = true) ∧ (∀ b : Fin (n r), v r b = true) then (0 : S) else 1) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by simp
    rw [h1, h2, mul_one, htop]
  rw [h_true, h_false]
  by_cases ht : ∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true <;>
    by_cases hb : ∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true
  · rw [ite_eq_left hb, ite_eq_left ht, ite_eq_left ⟨ht, hb⟩, one_add_one_eq_two]
  · rw [ite_eq_right hb, ite_eq_left ht, ite_eq_right (fun h ↦ hb h.2),
      ite_eq_left (Or.inl ht), zero_add]
  · rw [ite_eq_left hb, ite_eq_right ht, ite_eq_right (fun h ↦ ht h.1),
      ite_eq_left (Or.inr hb), add_zero]
  · rw [ite_eq_right hb, ite_eq_right ht, ite_eq_right (fun h ↦ ht h.1),
      ite_eq_right (fun h ↦ h.elim ht hb), add_zero]

/-- Closed-form evaluation of `satRuleRHS S u v` over any commutative semiring `S`. -/
theorem eval_satRuleRHS (S : Type*) [CommSemiring S] {l k : ℕ} {m : Fin l → ℕ}
    {n : Fin k → ℕ} (u : ∀ s : Fin l, Fin (m s) → Bool)
    (v : ∀ r : Fin k, Fin (n r) → Bool) :
    satRuleRHS S u v =
      if (∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true) ∨
         (∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true) then 1 else 0 := by
  classical
  unfold satRuleRHS
  by_cases hor : (∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true) ∨
      (∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true)
  · rw [ite_eq_left hor]
    refine Finset.prod_eq_one fun s _ ↦ Finset.prod_eq_one fun r _ ↦ ?_
    rcases hor with ht | hb
    · exact ite_eq_right fun h ↦ ht s h.1
    · exact ite_eq_right fun h ↦ hb r h.2
  · rw [ite_eq_right hor]
    push Not at hor
    obtain ⟨⟨s₀, hs₀⟩, ⟨r₀, hr₀⟩⟩ := hor
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_left ⟨hs₀, hr₀⟩)

/-- **Boolean `SAT` rule (`eq:sat-rule`, `sat-rule.tikz`, `zh-sat.tex:954–957`)**:
over `BoolSemiring`, `sharpSatRuleLHS`, `sharpSatRuleLiteralRHS`, and `satRuleRHS` agree
unconditionally for all `l, k, m, n`. -/
theorem eq_sat_rule_boolSemiring {l k : ℕ} {m : Fin l → ℕ} {n : Fin k → ℕ}
    (u : ∀ s : Fin l, Fin (m s) → Bool) (v : ∀ r : Fin k, Fin (n r) → Bool) :
    sharpSatRuleLHS BoolSemiring u v = satRuleRHS BoolSemiring u v ∧
    sharpSatRuleLiteralRHS BoolSemiring u v = satRuleRHS BoolSemiring u v := by
  refine ⟨?_, ?_⟩
  · rw [eval_sharpSatRuleLHS, eval_satRuleRHS]
    by_cases hPQ : (∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true) ∧
        (∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true)
    · rw [ite_eq_left hPQ, ite_eq_left (Or.inl hPQ.1), BoolSemiring.two_eq_one]
    · rw [ite_eq_right hPQ]
  · unfold sharpSatRuleLiteralRHS
    split_ifs <;> simp

/-- When every external residual arity equals `1` (the `#2SAT` regime of Theorem 4.1), literal
`sharpsat-rule.tikz` holds identically over every commutative semiring `S`. -/
theorem sharpSat_rule_literal_of_arity_one (S : Type*) [CommSemiring S] {l k : ℕ}
    {m : Fin l → ℕ} {n : Fin k → ℕ} (hm : ∀ s, m s = 1) (hn : ∀ r, n r = 1)
    (u : ∀ s : Fin l, Fin (m s) → Bool) (v : ∀ r : Fin k, Fin (n r) → Bool) :
    sharpSatRuleLHS S u v = sharpSatRuleLiteralRHS S u v := by
  classical
  unfold sharpSatRuleLiteralRHS
  rw [eval_sharpSatRuleLHS, eval_satRuleRHS]
  have htop_iff : (∀ s : Fin l, ∀ a : Fin (m s), u s a = false) ↔
      (∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true) := by
    constructor
    · intro h s hall
      have hms := hm s
      let a0 : Fin (m s) := ⟨0, by omega⟩
      exact Bool.false_ne_true ((h s a0).symm.trans (hall a0))
    · intro h s a
      have hms := hm s
      cases hua : u s a
      · rfl
      · exfalso
        refine h s fun a' ↦ ?_
        have heq : a' = a := Fin.ext (by omega)
        rw [heq, hua]
  have hbot_iff : (∀ r : Fin k, ∀ b : Fin (n r), v r b = false) ↔
      (∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true) := by
    constructor
    · intro h r hall
      have hnr := hn r
      let b0 : Fin (n r) := ⟨0, by omega⟩
      exact Bool.false_ne_true ((h r b0).symm.trans (hall b0))
    · intro h r b
      have hnr := hn r
      cases hvb : v r b
      · rfl
      · exfalso
        refine h r fun b' ↦ ?_
        have heq : b' = b := Fin.ext (by omega)
        rw [heq, hvb]
  by_cases hPQ : (∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true) ∧
      (∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true)
  · have hP'Q' : (∀ s : Fin l, ∀ a : Fin (m s), u s a = false) ∧
        (∀ r : Fin k, ∀ b : Fin (n r), v r b = false) :=
      ⟨htop_iff.mpr hPQ.1, hbot_iff.mpr hPQ.2⟩
    rw [ite_eq_left hPQ, ite_eq_left (Or.inl hPQ.1), ite_eq_left hP'Q', one_mul]
  · have hnotP'Q' : ¬ ((∀ s : Fin l, ∀ a : Fin (m s), u s a = false) ∧
        (∀ r : Fin k, ∀ b : Fin (n r), v r b = false)) :=
      fun h ↦ hPQ ⟨htop_iff.mp h.1, hbot_iff.mp h.2⟩
    rw [ite_eq_right hPQ, ite_eq_right hnotP'Q', mul_one]

/-- Public counterexample to literal `sharpsat-rule.tikz` (`zh-sat.tex:950`) over `ℕ` and `ℂ`
when a clause has residual arity `2` (`l = 1, k = 1, m 0 = 1, n 0 = 2`, `u 0 = ![false]`,
`v 0 = ![true, false]`): `sharpSatRuleLHS` evaluates to `2` whereas `sharpSatRuleLiteralRHS`
evaluates to `1`. -/
theorem sharpSat_rule_literal_counterexample :
    let m : Fin 1 → ℕ := ![1]
    let n : Fin 1 → ℕ := ![2]
    let u : ∀ s : Fin 1, Fin (m s) → Bool := fun _ _ ↦ false
    let v : ∀ r : Fin 1, Fin (n r) → Bool := fun _ b ↦ if b.val = 0 then true else false
    sharpSatRuleLHS ℕ u v = 2 ∧
    sharpSatRuleLiteralRHS ℕ u v = 1 ∧
    sharpSatRuleLHS ℕ u v ≠ sharpSatRuleLiteralRHS ℕ u v ∧
    sharpSatRuleLHS ℂ u v ≠ sharpSatRuleLiteralRHS ℂ u v := by
  let m : Fin 1 → ℕ := ![1]
  let n : Fin 1 → ℕ := ![2]
  let u : ∀ s : Fin 1, Fin (m s) → Bool := fun _ _ ↦ false
  let v : ∀ r : Fin 1, Fin (n r) → Bool := fun _ b ↦ if b.val = 0 then true else false
  have ht : ∀ s : Fin 1, ¬ ∀ a : Fin (m s), u s a = true := by
    intro s hall
    fin_cases s
    exact Bool.false_ne_true (hall ⟨0, by decide⟩)
  have hb : ∀ r : Fin 1, ¬ ∀ b : Fin (n r), v r b = true := by
    intro r hall
    fin_cases r
    exact Bool.false_ne_true (hall ⟨1, by decide⟩)
  have hnot_all0 : ¬ ((∀ s : Fin 1, ∀ a : Fin (m s), u s a = false) ∧
      (∀ r : Fin 1, ∀ b : Fin (n r), v r b = false)) := by
    rintro ⟨_, hbv⟩
    exact Bool.false_ne_true (hbv 0 ⟨0, by decide⟩).symm
  have hL_nat : sharpSatRuleLHS ℕ u v = 2 := by
    rw [eval_sharpSatRuleLHS, ite_eq_left ⟨ht, hb⟩]
  have hR_nat : sharpSatRuleLiteralRHS ℕ u v = 1 := by
    unfold sharpSatRuleLiteralRHS
    rw [eval_satRuleRHS, ite_eq_left (Or.inl ht), ite_eq_right hnot_all0, mul_one]
  have hL_cpx : sharpSatRuleLHS ℂ u v = 2 := by
    rw [eval_sharpSatRuleLHS, ite_eq_left ⟨ht, hb⟩]
  have hR_cpx : sharpSatRuleLiteralRHS ℂ u v = 1 := by
    unfold sharpSatRuleLiteralRHS
    rw [eval_satRuleRHS, ite_eq_left (Or.inl ht), ite_eq_right hnot_all0, mul_one]
  refine ⟨hL_nat, hR_nat, ?_, ?_⟩
  · rw [hL_nat, hR_nat]; decide
  · rw [hL_cpx, hR_cpx]
    intro hc
    have hc' : ((2 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by simp [hc]
    exact absurd (Nat.cast_injective hc') (by decide)

private theorem tseitinNand_factor (S : Type*) [CommSemiring S] {p : ℕ}
    (t : Bool) (w : Fin p → Bool) :
    (if t = true ∧ (∀ a : Fin p, w a = true) then (0 : S) else 1) *
    (∏ a : Fin p, if (!t = true) ∧ (!w a = true) then (0 : S) else 1) =
      if t = decide (¬ ∀ a : Fin p, w a = true) then 1 else 0 := by
  classical
  by_cases hall : ∀ a : Fin p, w a = true
  · cases t
    · have hp1 : (∏ a : Fin p, if (!false = true) ∧ (!w a = true) then (0 : S) else 1) = 1 :=
        Finset.prod_eq_one fun a _ ↦ by simp [hall a]
      rw [hp1]
      simp [hall]
    · simp [hall]
  · obtain ⟨a₀, ha₀⟩ : ∃ a : Fin p, w a = false := by simpa [Bool.not_eq_true] using hall
    cases t
    · have hp0 : (∏ a : Fin p, if (!false = true) ∧ (!w a = true) then (0 : S) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
      rw [hp0]
      simp [hall]
    · simp [hall]

/-- Sharp pure-`NatZH` `#SAT` rule: `sharpSatRuleLHS S u v = sharpSatRuleRepairedRHS S u v`
unconditionally for all `l, k, m, n` over every commutative semiring `S`. -/
theorem sharpSat_rule_repaired (S : Type*) [CommSemiring S] {l k : ℕ} {m : Fin l → ℕ}
    {n : Fin k → ℕ} (u : ∀ s : Fin l, Fin (m s) → Bool)
    (v : ∀ r : Fin k, Fin (n r) → Bool) :
    sharpSatRuleLHS S u v = sharpSatRuleRepairedRHS S u v := by
  classical
  unfold sharpSatRuleRepairedRHS
  simp_rw [tseitinNand_factor]
  let t₀ : Fin l → Bool := fun s ↦ decide (¬ ∀ a : Fin (m s), u s a = true)
  let w₀ : Fin k → Bool := fun r ↦ decide (¬ ∀ b : Fin (n r), v r b = true)
  have hsum_t :
      (∑ t : Fin l → Bool, ∑ w : Fin k → Bool,
        (∏ s : Fin l, if t s = t₀ s then (1 : S) else 0) *
        (∏ r : Fin k, if w r = w₀ r then (1 : S) else 0) *
        (if (∀ s : Fin l, t s = true) ∧ (∀ r : Fin k, w r = true) then (2 : S) else 1)) =
      if (∀ s : Fin l, t₀ s = true) ∧ (∀ r : Fin k, w₀ r = true) then 2 else 1 := by
    rw [Finset.sum_eq_single t₀]
    · rw [Finset.sum_eq_single w₀]
      · simp
      · intro w _ hw
        obtain ⟨r₀, hr₀⟩ : ∃ r : Fin k, w r ≠ w₀ r := by
          by_contra hall; push Not at hall; exact hw (funext hall)
        have hp0 : (∏ r : Fin k, if w r = w₀ r then (1 : S) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)
        simp [hp0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t _ ht
      obtain ⟨s₀, hs₀⟩ : ∃ s : Fin l, t s ≠ t₀ s := by
        by_contra hall; push Not at hall; exact ht (funext hall)
      have hp0 : (∏ s : Fin l, if t s = t₀ s then (1 : S) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s₀) (ite_eq_right hs₀)
      simp [hp0]
    · intro h; exact absurd (Finset.mem_univ _) h
  change sharpSatRuleLHS S u v =
    satRuleRHS S u v *
      ∑ t : Fin l → Bool, ∑ w : Fin k → Bool,
        (∏ s : Fin l, if t s = t₀ s then (1 : S) else 0) *
        (∏ r : Fin k, if w r = w₀ r then (1 : S) else 0) *
        (if (∀ s : Fin l, t s = true) ∧ (∀ r : Fin k, w r = true) then (2 : S) else 1)
  rw [hsum_t, eval_sharpSatRuleLHS, eval_satRuleRHS]
  have ht0_iff :
      (∀ s : Fin l, t₀ s = true) ↔ (∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true) := by
    simp [t₀]
  have hw0_iff :
      (∀ r : Fin k, w₀ r = true) ↔ (∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true) := by
    simp [w₀]
  by_cases hPQ : (∀ s : Fin l, ¬ ∀ a : Fin (m s), u s a = true) ∧
      (∀ r : Fin k, ¬ ∀ b : Fin (n r), v r b = true)
  · have htw : (∀ s : Fin l, t₀ s = true) ∧ (∀ r : Fin k, w₀ r = true) :=
      ⟨ht0_iff.mpr hPQ.1, hw0_iff.mpr hPQ.2⟩
    rw [ite_eq_left hPQ, ite_eq_left (Or.inl hPQ.1), ite_eq_left htw, one_mul]
  · have hnottw : ¬ ((∀ s : Fin l, t₀ s = true) ∧ (∀ r : Fin k, w₀ r = true)) :=
      fun h ↦ hPQ ⟨ht0_iff.mp h.1, hw0_iff.mp h.2⟩
    rw [ite_eq_right hPQ, ite_eq_right hnottw, mul_one]

/-- `H(0)`-box arity growth under `eq:sat-rule` on `k`-SAT (`k ≥ 3`, `zh-sat.tex:958`):
* Resolving two clauses of arities `k₁ ≥ 3` and `k₂ ≥ 3` sharing one pivot variable yields a
  resolved `H(0)`-box of arity `(k₁ - 1) + (k₂ - 1) = k₁ + k₂ - 2`, strictly exceeding both `k₁`
  and `k₂`.
* Iterating `t` disjoint `3`-SAT pivot eliminations produces an `H(0)`-box of arity `t + 3`.
* Concrete `Cslib.Logic.PL.Clause.resolvent` witness: resolving two `3`-clauses sharing `x₀`
  yields a `4`-clause. -/
theorem sat_rule_arity_growth :
    (∀ k₁ k₂ : ℕ, 3 ≤ k₁ → 3 ≤ k₂ →
      k₁ < (k₁ - 1) + (k₂ - 1) ∧ k₂ < (k₁ - 1) + (k₂ - 1)) ∧
    (∀ t : ℕ, ((fun a : ℕ ↦ (a - 1) + (3 - 1))^[t]) 3 = t + 3) ∧
    (Clause.resolvent ([((0 : ℕ), true), (1, true), (2, true)] : Clause ℕ)
      [(0, false), (3, true), (4, true)] 0).length = 4 := by
  refine ⟨fun k₁ k₂ hk₁ hk₂ ↦ by omega, fun t ↦ ?_, by decide⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    omega

end Papers.arxiv_2004_06455
