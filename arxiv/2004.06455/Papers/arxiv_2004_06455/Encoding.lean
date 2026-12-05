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

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import CslibFrontier.Computability.Complexity.CookLevin.Completeness
public import CslibFrontier.Computability.Complexity.CookLevin.Counting
public import CslibFrontier.Computability.Complexity.Problems.SharpTwoSAT
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime
public import CslibFrontier.Computability.Complexity.Problems.XORSAT
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
public import Papers.arxiv_2004_06455.Calculus
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Encoding SAT and `#SAT` Instances as ZH-Calculus Tensor Networks

This module formalizes §1 (Problems 1.1 and 1.2 together with the recalled complexity results),
§2.2 (Theorem 2.1 and Example 2.2), and §3.2 (from counting to deciding by change of semiring) of
`arXiv:2004.06455`.

## Main definitions

* `sharpSatCount`: exact solution count `[#φ] = #{x ∈ {0,1}^n : φ(x)}` for `φ : CNF (Fin n)`,
  bridged to `Cslib.Logic.PL.CNF.modelCountOn`.
* `cnfToTensorNetwork`: bipartite `Cslib.Circuits.Frontier.TensorNetwork` representation of a
  CNF formula `φ` over any commutative semiring `S`, with one Z-spider vertex per variable and one
  negated `H(0)`-box vertex per clause.
* `cnfToNatZH`: closed `NatZHDiagram 0 0` representing any CNF formula `φ` via the
  postselected-circuit construction of Proof 2.1 (`zh-sat.tex:421–466`), built strictly from
  `⟨Z-spider, H(0), NOT⟩`.
* `exampleCNF`: the 6-variable, 4-clause CNF formula of Example 2.2 (Eq. (3)).

## Main results

* `sat_npComplete`, `twoSat_mem_P`, `threeSat_npComplete`, `xorsat_mem_P`,
  `sharpSat_sharpPComplete`, `sharpTwoSat_countingTuringComplete`: §1 complexity recalls from
  `CslibFrontier`.
* `thm_zh_sat_rep_nat`, `thm_zh_sat_rep_complex`, `thm_zh_sat_rep_boolSemiring`: Theorem 2.1 and
  §3.2 change of semiring for `cnfToNatZH` (`UsesOnlySATGenerators`, evaluates to `[#φ]` over `ℕ`
  and `ℂ`, and evaluates to `1_𝔹` iff `φ.Satisfiable` over `𝔹`).
* `contraction_cnfToTensorNetwork`, `contraction_cnfToTensorNetwork_boolSemiring`,
  `isBipartite_cnfToTensorNetwork`: identical counting, decision, and bipartiteness results for
  the `Cslib.Circuits.Frontier.TensorNetwork` representation.
* `exampleCNF_sharpSatCount`, `exampleCNF_zh_eval`: exact verification of Example 2.2.
-/

public section

namespace Papers.arxiv_2004_06455

open Cslib.Logic.PL
open Cslib.Circuits.Frontier

/-! ### §1 Problem Definitions and Upstream Complexity Recalls (`CslibFrontier`) -/

/-- Exact solution count `[#φ] = #{x ∈ {0, 1}^n : φ(x)}` of a CNF formula on `n` variables
(Problem 1.2, `zh-sat.tex:183–198`). -/
def sharpSatCount {n : ℕ} (φ : CNF (Fin n)) : ℕ :=
  (Finset.univ.filter fun x : Fin n → Bool ↦ φ.eval x = true).card

/-- `sharpSatCount` agrees with `Cslib.Logic.PL.CNF.modelCountOn` on `Finset.univ`. -/
theorem sharpSatCount_eq_modelCountOn {n : ℕ} (φ : CNF (Fin n)) :
    sharpSatCount φ = φ.modelCountOn Finset.univ := by
  classical
  unfold sharpSatCount CNF.modelCountOn
  refine Finset.card_bij (fun x _ ↦ fun v ↦ x v.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    convert hx using 2
    funext v
    simp
  · intro x₁ _ x₂ _ h
    funext v
    exact congrFun h ⟨v, Finset.mem_univ v⟩
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨fun v ↦ σ ⟨v, Finset.mem_univ v⟩, ?_, by funext v; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    convert hσ using 2
    funext v
    simp

/-- Decision problem `SAT` (Problem 1.1) holds iff the counting problem `#SAT` (Problem 1.2)
returns a nonzero count (`zh-sat.tex:540`). -/
theorem satisfiable_iff_sharpSatCount_ne_zero {n : ℕ} (φ : CNF (Fin n)) :
    φ.Satisfiable ↔ sharpSatCount φ ≠ 0 := by
  simp only [CNF.Satisfiable, sharpSatCount, ne_eq, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_forall, not_not]

/-- Background complexity recall (§1, line 151): `SAT` is NP-complete. -/
theorem sat_npComplete : Cslib.Complexity.NPComplete Cslib.Complexity.encCNF Cslib.Complexity.SAT :=
  Cslib.Complexity.CookLevin.SAT_npComplete

/-- Background complexity recall (§1, line 155): `2SAT ∈ P`. -/
theorem twoSat_mem_P : Cslib.Complexity.TwoSAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF :=
  Cslib.Complexity.TwoSAT.mem_P

/-- Background complexity recall (§1, line 156): `3SAT` is NP-complete. -/
theorem threeSat_npComplete :
    Cslib.Complexity.NPComplete Cslib.Complexity.encCNF Cslib.Complexity.ThreeSAT :=
  Cslib.Complexity.ThreeSAT_npComplete

/-- Background complexity recall (§1, line 175): `XORSAT ∈ P`. -/
theorem xorsat_mem_P :
    Cslib.Complexity.XORSAT ∈ Cslib.Complexity.P Cslib.Complexity.XORSAT.encoding :=
  Cslib.Complexity.XORSAT.mem_P

/-- Background complexity recall (§1, line 206): `#SAT` is `#P`-complete. -/
theorem sharpSat_sharpPComplete :
    Cslib.Complexity.SharpPComplete Cslib.Complexity.encCNF Cslib.Complexity.SharpSAT :=
  Cslib.Complexity.CookLevin.SharpSAT_sharpPComplete

/-- Background complexity recall (§1, line 211): `#2SAT` is counting-Turing complete for `#P`. -/
theorem sharpTwoSat_countingTuringComplete :
    Cslib.Complexity.CountingTuringComplete Cslib.Complexity.encCNF Cslib.Complexity.SharpTwoSAT :=
  Cslib.Complexity.SharpTwoSAT_countingTuringComplete

/-! ### §2.2 & §3.2 Bipartite `TensorNetwork` Representation of CNF Formulae -/

/-- Edge index of the bipartite ZH tensor network of a CNF formula `φ`: one wire per literal
occurrence `(i, j)` connecting variable `φ[i][j].1`'s Z-spider to clause `i`'s `H(0)`-box. -/
abbrev CNFOccurrence {n : ℕ} (φ : CNF (Fin n)) :=
  Sigma fun i : Fin φ.length ↦ Fin (φ[i].length)

/-- Bipartite `Cslib.Circuits.Frontier.TensorNetwork` representation of a CNF formula `φ` over any
commutative semiring `S` (§2.2, Proof 2.1, `zh-sat.tex:461–466`):
* Left vertices `Sum.inl v` (`v : Fin n`) are Z-spiders copying variable `x_v` across all
  incident literal-occurrence wires.
* Right vertices `Sum.inr i` (`i : Fin φ.length`) are `H(0)`-boxes with a NOT-dot on positive
  literal wires (`b = true`) and a naked wire on negative literal wires (`b = false`). -/
def cnfToTensorNetwork (S : Type*) [CommSemiring S] {n : ℕ} (φ : CNF (Fin n)) :
    TensorNetwork S Bool (Fin n ⊕ Fin φ.length) (CNFOccurrence φ) where
  src e := Sum.inl (φ[e.1][e.2]).1
  tgt e := Sum.inr e.1
  tensor
    | Sum.inl v, α =>
      ∑ b : Bool, if ∀ e : CNFOccurrence φ, (φ[e.1][e.2]).1 = v → α e = b then (1 : S) else 0
    | Sum.inr i, α =>
      if ∀ j : Fin φ[i].length, (if (φ[i][j]).2 then !α ⟨i, j⟩ else α ⟨i, j⟩) = true
      then (0 : S) else 1
  tensor_congr := by
    rintro (v | i) α β h
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hiff : (∀ e : CNFOccurrence φ, (φ[e.1][e.2]).1 = v → α e = b) ↔
          (∀ e : CNFOccurrence φ, (φ[e.1][e.2]).1 = v → β e = b) := by
        constructor <;> intro hall e he
        · rw [← h e (Or.inl (congrArg Sum.inl he))]; exact hall e he
        · rw [h e (Or.inl (congrArg Sum.inl he))]; exact hall e he
      simp only [hiff]
    · have hiff : (∀ j : Fin φ[i].length,
          (if (φ[i][j]).2 then !α ⟨i, j⟩ else α ⟨i, j⟩) = true) ↔
        (∀ j : Fin φ[i].length,
          (if (φ[i][j]).2 then !β ⟨i, j⟩ else β ⟨i, j⟩) = true) := by
        constructor <;> intro hall j
        · rw [← h ⟨i, j⟩ (Or.inr rfl)]; exact hall j
        · rw [h ⟨i, j⟩ (Or.inr rfl)]; exact hall j
      simp only [hiff]

/-- The CNF ZH tensor network is bipartite (variables on the left, clauses on the right). -/
theorem isBipartite_cnfToTensorNetwork (S : Type*) [CommSemiring S] {n : ℕ} (φ : CNF (Fin n)) :
    (cnfToTensorNetwork S φ).IsBipartite :=
  ⟨Sum.isLeft, fun _ ↦ by simp [cnfToTensorNetwork]⟩

private theorem forall_lit_falsified_iff {n : ℕ} (x : Fin n → Bool) (c : Clause (Fin n)) :
    (∀ j : Fin c.length, (if (c[j]).2 then !x (c[j]).1 else x (c[j]).1) = true) ↔
      c.eval x = false := by
  induction c with
  | nil => simp
  | cons l c ih =>
    simp only [List.length_cons]
    rw [Fin.forall_fin_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, Clause.eval_cons, Bool.or_eq_false_iff, Literal.eval]
    have hl : ((if l.2 = true then !x l.1 else x l.1) = true) ↔ ((x l.1 == l.2) = false) := by
      cases l.2 <;> cases x l.1 <;> decide
    exact and_congr hl ih

/-- Contraction of `cnfToTensorNetwork S φ` over any commutative semiring `S` equals
`(sharpSatCount φ : S)` (Theorem 2.1 & §3.2, `zh-sat.tex:390–403, 588–596`). -/
theorem contraction_cnfToTensorNetwork (S : Type*) [CommSemiring S] {n : ℕ} (φ : CNF (Fin n)) :
    (cnfToTensorNetwork S φ).contraction = (sharpSatCount φ : S) := by
  classical
  unfold TensorNetwork.contraction cnfToTensorNetwork sharpSatCount
  simp only [Fintype.prod_sum_type]
  have hswap : ∀ α : CNFOccurrence φ → Bool,
      (∏ v : Fin n,
        ∑ b : Bool, if ∀ e : CNFOccurrence φ, (φ[e.1][e.2]).1 = v → α e = b then (1 : S) else 0) =
      ∑ x : Fin n → Bool,
        if ∀ e : CNFOccurrence φ, α e = x (φ[e.1][e.2]).1 then (1 : S) else 0 := by
    intro α
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hiff : (∀ v : Fin n, ∀ e : CNFOccurrence φ, (φ[e.1][e.2]).1 = v → α e = x v) ↔
        (∀ e : CNFOccurrence φ, α e = x (φ[e.1][e.2]).1) := by
      constructor
      · intro h e; exact h _ e rfl
      · intro h v e hv; subst hv; exact h e
    split_ifs with hc
    · refine Finset.prod_eq_one fun v _ ↦ ?_
      have hv := hiff.mpr hc v
      split_ifs; rfl
    · have hne : ¬ ∀ v : Fin n, ∀ e : CNFOccurrence φ, (φ[e.1][e.2]).1 = v → α e = x v :=
        fun h ↦ hc (hiff.mp h)
      obtain ⟨v₀, hv₀⟩ : ∃ v : Fin n, ¬ ∀ e : CNFOccurrence φ, (φ[e.1][e.2]).1 = v → α e = x v :=
        by simpa using hne
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      split_ifs; rfl
  have hmain : (∑ α : CNFOccurrence φ → Bool,
      (∏ v : Fin n,
        ∑ b : Bool, if ∀ e : CNFOccurrence φ, (φ[e.1][e.2]).1 = v → α e = b then (1 : S) else 0) *
      (∏ i : Fin φ.length,
        if ∀ j : Fin φ[i].length, (if (φ[i][j]).2 then !α ⟨i, j⟩ else α ⟨i, j⟩) = true
        then (0 : S) else 1)) =
      ∑ x : Fin n → Bool,
        (∏ i : Fin φ.length,
          if ∀ j : Fin φ[i].length, (if (φ[i][j]).2 then !x (φ[i][j]).1 else x (φ[i][j]).1) = true
          then (0 : S) else 1) := by
    simp_rw [hswap, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (fun e : CNFOccurrence φ ↦ x (φ[e.1][e.2]).1)]
    · simp
    · intro α _ hα
      have hne : ¬ ∀ e : CNFOccurrence φ, α e = x (φ[e.1][e.2]).1 := fun h ↦ hα (funext h)
      split_ifs; exact zero_mul _
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmain]
  have hclause : ∀ (x : Fin n → Bool) (i : Fin φ.length),
      (if ∀ j : Fin φ[i].length, (if (φ[i][j]).2 then !x (φ[i][j]).1 else x (φ[i][j]).1) = true
       then (0 : S) else 1) =
      if φ[i].eval x = true then 1 else 0 := by
    intro x i
    have hiff := forall_lit_falsified_iff x φ[i]
    split_ifs with h1 h2 h2
    · exfalso
      have := hiff.mp h1
      rw [h2] at this
      exact Bool.false_ne_true this.symm
    · rfl
    · rfl
    · exfalso
      exact h1 (hiff.mpr (Bool.eq_false_iff.mpr h2))
  simp_rw [hclause]
  have hprod : ∀ x : Fin n → Bool,
      (∏ i : Fin φ.length, if φ[i].eval x = true then (1 : S) else 0) =
      if φ.eval x = true then 1 else 0 := by
    intro x
    have hiff : (∀ i : Fin φ.length, φ[i].eval x = true) ↔ φ.eval x = true := by
      rw [CNF.eval_eq_true_iff]
      constructor
      · intro h c hc
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
        exact h ⟨i.val, i.isLt⟩
      · intro h i
        exact h φ[i] (List.getElem_mem i.isLt)
    split_ifs with hφ
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi := hiff.mpr hφ i
      split_ifs; rfl
    · have hne : ¬ ∀ i : Fin φ.length, φ[i].eval x = true := fun h ↦ hφ (hiff.mp h)
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin φ.length, ¬ φ[i].eval x = true := by simpa using hne
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      split_ifs; rfl
  simp_rw [hprod]
  simp [Finset.sum_boole]

/-- Over `BoolSemiring`, `cnfToTensorNetwork` evaluates to `1_𝔹` iff `φ` is satisfiable (§3.2). -/
theorem contraction_cnfToTensorNetwork_boolSemiring {n : ℕ} (φ : CNF (Fin n)) :
    (cnfToTensorNetwork BoolSemiring φ).contraction = 1 ↔ φ.Satisfiable := by
  rw [contraction_cnfToTensorNetwork, satisfiable_iff_sharpSatCount_ne_zero,
    ← map_natCast boolProj, boolProj_eq_one_iff, Nat.cast_id]

/-! ### §2.2 Theorem 2.1: Closed `NatZHDiagram` Representation via Postselected Circuit -/

/-- Copy variable wire `i : Fin n` to a fresh `(n + 1)`-th output wire while preserving all `n`
wires, built strictly from `⟨zSpider, idWire, swap⟩`. -/
def copyWireAt {n : ℕ} (i : Fin n) : NatZHDiagram n (n + 1) :=
  match n, i with
  | 0, i => Fin.elim0 i
  | m + 1, i =>
    if _h : i.val = m then
      NatZHDiagram.tensor (n₁ := m) (n₂ := 2) (NatZHDiagram.idWires m) (NatZHDiagram.zSpider 1 2)
    else
      NatZHDiagram.comp
        (NatZHDiagram.tensor (n₁ := m) (n₂ := 2) (NatZHDiagram.idWires m) NatZHDiagram.swap)
        (NatZHDiagram.tensor (n₁ := m + 1) (n₂ := 1)
          (copyWireAt ⟨i.val, by omega⟩) NatZHDiagram.idWire)

theorem usesOnlySATGenerators_copyWireAt {n : ℕ} (i : Fin n) :
    (copyWireAt i).UsesOnlySATGenerators := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold copyWireAt
    split_ifs
    · simp [NatZHDiagram.usesOnlySATGenerators_idWires]
    · simp [NatZHDiagram.usesOnlySATGenerators_idWires, ih]

/-- Exact evaluation of `copyWireAt i`: outputs `(y, y i)`. -/
theorem eval_copyWireAt (S : Type*) [CommSemiring S] {n : ℕ} (i : Fin n)
    (x : Fin (n + 1) → Bool) (y : Fin n → Bool) :
    (copyWireAt i).eval S x y =
      if (∀ j : Fin n, x j.castSucc = y j) ∧ x (Fin.last n) = y i then 1 else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold copyWireAt
    by_cases hi : i.val = m
    · simp only [hi, ↓reduceDIte]
      have hlast : i = Fin.last m := Fin.ext hi
      subst hlast
      simp only [NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply, NatZHDiagram.eval_idWires,
        NatZHDiagram.eval_zSpider, QubitMatrix.zSpiderMat_apply]
      have hEq : splitLeft (m := m) (n := 2) x = splitLeft (m := m) (n := 1) y ↔
          ∀ j : Fin m, x j.castSucc.castSucc = y j.castSucc := by
        simp [funext_iff, splitLeft_apply, Fin.castAdd, Fin.castSucc]
      rw [Fintype.sum_bool]
      by_cases hL : ∀ j : Fin m, x j.castSucc.castSucc = y j.castSucc
      · have hL' : splitLeft (m := m) (n := 2) x = splitLeft (m := m) (n := 1) y := hEq.mpr hL
        simp only [hL', ↓reduceIte, one_mul]
        have hall : ((∀ j : Fin (m + 1), x j.castSucc = y j) ∧
            x (Fin.last (m + 1)) = y (Fin.last m)) ↔
            (x (Fin.last m).castSucc = y (Fin.last m) ∧
            x (Fin.last (m + 1)) = y (Fin.last m)) := by
          rw [Fin.forall_fin_succ']
          simp [hL]
        have h0 : Fin.natAdd m (0 : Fin 2) = (Fin.last m).castSucc := Fin.ext (by simp)
        have h1 : Fin.natAdd m (1 : Fin 2) = Fin.last (m + 1) := Fin.ext (by simp)
        have h2 : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
        by_cases hR : x (Fin.last m).castSucc = y (Fin.last m) ∧
            x (Fin.last (m + 1)) = y (Fin.last m)
        · have hrhs : (if (∀ j : Fin (m + 1), x j.castSucc = y j) ∧
              x (Fin.last (m + 1)) = y (Fin.last m) then (1 : S) else 0) = 1 := by
            simp [hall.mpr hR]
          rw [hrhs]
          cases hy : y (Fin.last m) <;>
            simp [splitRight_apply, Fin.forall_fin_one, Fin.forall_fin_two,
              h0, h1, h2, hy, hR.1, hR.2]
        · have hrhs : (if (∀ j : Fin (m + 1), x j.castSucc = y j) ∧
              x (Fin.last (m + 1)) = y (Fin.last m) then (1 : S) else 0) = 0 := by
            have hnot : ¬ ((∀ j : Fin (m + 1), x j.castSucc = y j) ∧
                x (Fin.last (m + 1)) = y (Fin.last m)) := fun h ↦ hR (hall.mp h)
            simp [hnot]
          rw [hrhs]
          simp only [splitRight_apply, Fin.forall_fin_one, Fin.forall_fin_two, h0, h1, h2]
          cases hy : y (Fin.last m) <;>
            cases hx1 : x (Fin.last m).castSucc <;>
            cases hx2 : x (Fin.last (m + 1)) <;>
            simp_all
      · have hL' : splitLeft (m := m) (n := 2) x ≠ splitLeft (m := m) (n := 1) y :=
          fun h ↦ hL (hEq.mp h)
        have hnot : ¬ ((∀ j : Fin (m + 1), x j.castSucc = y j) ∧
            x (Fin.last (m + 1)) = y (Fin.last m)) := by
          rintro ⟨h, _⟩
          exact hL fun j ↦ h j.castSucc
        simp only [hL', hnot, ↓reduceIte, zero_mul]
    · simp only [hi, ↓reduceDIte, NatZHDiagram.eval_comp, QubitMatrix.comp_apply,
        NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply, NatZHDiagram.eval_idWires,
        NatZHDiagram.eval_swap, QubitMatrix.swapMat_apply, NatZHDiagram.eval_idWire,
        QubitMatrix.idWireMat_apply, ih]
      let z0 : Fin (m + 1 + 1) → Bool :=
        Fin.snoc (Fin.snoc (fun j : Fin m ↦ y j.castSucc)
          (y (⟨i.val, by omega⟩ : Fin m).castSucc)) (y (Fin.last m))
      have hz0_left : splitLeft (m := m + 1) (n := 1) z0 =
          Fin.snoc (fun j : Fin m ↦ y j.castSucc) (y (⟨i.val, by omega⟩ : Fin m).castSucc) := by
        funext k
        have hk : Fin.castAdd 1 k = k.castSucc := rfl
        simp [z0, splitLeft_apply, hk]
      have hz0_right : splitRight (m := m + 1) (n := 1) z0 0 = y (Fin.last m) := by
        have hk : Fin.natAdd (m + 1) (0 : Fin 1) = Fin.last (m + 1) := Fin.ext (by simp)
        simp [z0, splitRight_apply, hk]
      have hz_uniq : ∀ z : Fin (m + 1 + 1) → Bool,
          ((∀ j : Fin m, splitLeft (m := m + 1) (n := 1) z j.castSucc =
              splitLeft (m := m) (n := 1) y j) ∧
            splitLeft (m := m + 1) (n := 1) z (Fin.last m) =
              splitLeft (m := m) (n := 1) y ⟨i.val, by omega⟩) ∧
            splitRight (m := m + 1) (n := 1) z 0 = splitRight (m := m) (n := 1) y 0 ↔
            z = z0 := by
        intro z
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          funext k
          refine Fin.lastCases ?_ (fun k₁ ↦ ?_) k
          · have hk : Fin.last (m + 1) = Fin.natAdd (m + 1) (0 : Fin 1) := Fin.ext (by simp)
            have hy0 : y (Fin.natAdd m (0 : Fin 1)) = y (Fin.last m) :=
              congrArg y (Fin.ext (by simp))
            simp only [z0, Fin.snoc_last]
            rw [hk]
            simp only [splitRight_apply] at h3
            exact h3.trans hy0
          · refine Fin.lastCases ?_ (fun k₂ ↦ ?_) k₁
            · simp only [splitLeft_apply] at h2
              have hcast1 : Fin.castAdd 1 (Fin.last m) = (Fin.last m).castSucc := rfl
              have hcast2 : Fin.castAdd 1 (⟨i.val, by omega⟩ : Fin m) =
                  (⟨i.val, by omega⟩ : Fin m).castSucc := rfl
              rw [hcast1, hcast2] at h2
              simpa [z0] using h2
            · have hk2 := h1 k₂
              simp only [splitLeft_apply] at hk2
              have hcast1 : Fin.castAdd 1 k₂.castSucc = k₂.castSucc.castSucc := rfl
              have hcast2 : Fin.castAdd 1 k₂ = k₂.castSucc := rfl
              rw [hcast1, hcast2] at hk2
              simpa [z0] using hk2
        · rintro rfl
          refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
          · rw [hz0_left, Fin.snoc_castSucc, splitLeft_apply]; rfl
          · rw [hz0_left, Fin.snoc_last, splitLeft_apply]; rfl
          · rw [hz0_right, splitRight_apply]; exact congrArg y (Fin.ext (by simp))
      rw [Finset.sum_eq_single z0]
      · have hc := (hz_uniq z0).mpr rfl
        simp only [hc.1.1, hc.1.2, hc.2, implies_true, ↓reduceIte, mul_one]
        have hxL : splitLeft (m := m) (n := 2) x = splitLeft (m := m) (n := 2) z0 ↔
            ∀ j : Fin m, x j.castSucc.castSucc = y j.castSucc := by
          constructor
          · intro h j
            have hj := congrFun h j
            simp only [splitLeft_apply] at hj
            have hcast : Fin.castAdd 2 j = j.castSucc.castSucc := rfl
            rw [hcast] at hj
            simpa [z0] using hj
          · intro h
            funext j
            simp only [splitLeft_apply]
            have hcast : Fin.castAdd 2 j = j.castSucc.castSucc := rfl
            rw [hcast]
            simp [z0, h j]
        have hxR0 : splitRight (m := m) (n := 2) x 0 = splitRight (m := m) (n := 2) z0 1 ↔
            x (Fin.last m).castSucc = y (Fin.last m) := by
          have h1 : Fin.natAdd m (0 : Fin 2) = (Fin.last m).castSucc := Fin.ext (by simp)
          have h2 : Fin.natAdd m (1 : Fin 2) = Fin.last (m + 1) := Fin.ext (by simp)
          simp [splitRight_apply, h1, h2, z0]
        have hxR1 : splitRight (m := m) (n := 2) x 1 = splitRight (m := m) (n := 2) z0 0 ↔
            x (Fin.last (m + 1)) = y i := by
          have h1 : Fin.natAdd m (1 : Fin 2) = Fin.last (m + 1) := Fin.ext (by simp)
          have h2 : Fin.natAdd m (0 : Fin 2) = (Fin.last m).castSucc := Fin.ext (by simp)
          have hi' : (⟨i.val, by omega⟩ : Fin m).castSucc = i := Fin.ext rfl
          simp [splitRight_apply, h1, h2, z0, hi']
        by_cases h1 : splitLeft (m := m) (n := 2) x = splitLeft (m := m) (n := 2) z0
        · have hall : (∀ j : Fin (m + 1), x j.castSucc = y j) ↔
              x (Fin.last m).castSucc = y (Fin.last m) := by
            rw [Fin.forall_fin_succ']
            simp [hxL.mp h1]
          have hiff_rhs : (splitRight (m := m) (n := 2) x 0 = splitRight (m := m) (n := 2) z0 1 ∧
              splitRight (m := m) (n := 2) x 1 = splitRight (m := m) (n := 2) z0 0) ↔
              ((∀ j : Fin (m + 1), x j.castSucc = y j) ∧ x (Fin.last (m + 1)) = y i) :=
            and_congr hxR0 hxR1 |>.trans (and_congr_left' hall.symm)
          split_ifs <;> simp_all
        · have hnot : ¬ ((∀ j : Fin (m + 1), x j.castSucc = y j) ∧
              x (Fin.last (m + 1)) = y i) := by
            rintro ⟨ha, _⟩
            exact h1 (hxL.mpr fun j ↦ ha j.castSucc)
          split_ifs <;> simp_all
      · intro z _ hz
        have hnot := mt (hz_uniq z).mp hz
        clear hz_uniq
        split_ifs <;> simp_all
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Extract negated/naked copies of all literals in a clause `c` onto `c.length` fresh wires
(preserving the `n` variable wires), in reverse list order. -/
def extractClauseLits {n : ℕ} : (c : Clause (Fin n)) → NatZHDiagram n (n + c.length)
  | [] => NatZHDiagram.idWires n
  | l :: c =>
    NatZHDiagram.comp
      (NatZHDiagram.tensor (m₁ := n + c.length) (n₁ := n + c.length) (m₂ := 1) (n₂ := 1)
        (NatZHDiagram.idWires (n + c.length)) (NatZHDiagram.maybeNot l.2))
      (NatZHDiagram.comp (copyWireAt (Fin.castAdd c.length l.1)) (extractClauseLits c))

theorem usesOnlySATGenerators_extractClauseLits {n : ℕ} (c : Clause (Fin n)) :
    (extractClauseLits c).UsesOnlySATGenerators := by
  induction c with
  | nil => exact NatZHDiagram.usesOnlySATGenerators_idWires n
  | cons l c ih =>
    simp [extractClauseLits, NatZHDiagram.usesOnlySATGenerators_idWires,
      NatZHDiagram.usesOnlySATGenerators_maybeNot, usesOnlySATGenerators_copyWireAt, ih]

/-- Postselected `OR`-constraint diagram for a single clause `c` (`zh-sat.tex:448–465`):
takes `n` variable wires as inputs and outputs the same `n` wires with weight `1` if
`c.eval y = true` and `0` otherwise. Built strictly from `⟨Z-spider, H(0), NOT⟩`. -/
def clauseEffect {n : ℕ} (c : Clause (Fin n)) : NatZHDiagram n n :=
  NatZHDiagram.comp
    (NatZHDiagram.tensor (NatZHDiagram.idWires n) (NatZHDiagram.hBox 0 c.length 0))
    (extractClauseLits c)

theorem usesOnlySATGenerators_clauseEffect {n : ℕ} (c : Clause (Fin n)) :
    (clauseEffect c).UsesOnlySATGenerators := by
  simp [clauseEffect, NatZHDiagram.usesOnlySATGenerators_idWires,
    usesOnlySATGenerators_extractClauseLits]

/-- Deterministic wire values emitted by `extractClauseLits c` on input assignment `y`. -/
def clauseWireVals {n : ℕ} (y : Fin n → Bool) : (c : Clause (Fin n)) → Fin c.length → Bool
  | [] => fun k ↦ Fin.elim0 k
  | l :: c => Fin.snoc (clauseWireVals y c) (xor (y l.1) l.2)

theorem forall_clauseWireVals_eq_true_iff {n : ℕ} (y : Fin n → Bool) (c : Clause (Fin n)) :
    (∀ k : Fin c.length, clauseWireVals y c k = true) ↔ c.eval y = false := by
  induction c with
  | nil => simp [clauseWireVals]
  | cons l c ih =>
    simp only [List.length_cons, clauseWireVals, Clause.eval_cons, Bool.or_eq_false_iff,
      Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, ih, Literal.eval]
    have hl : (xor (y l.1) l.2 = true) ↔ ((y l.1 == l.2) = false) := by
      cases y l.1 <;> cases l.2 <;> decide
    rw [hl, and_comm]

theorem eval_extractClauseLits (S : Type*) [CommSemiring S] {n : ℕ} (c : Clause (Fin n))
    (x : Fin (n + c.length) → Bool) (y : Fin n → Bool) :
    (extractClauseLits c).eval S x y =
      if x = Fin.append y (clauseWireVals y c) then 1 else 0 := by
  induction c with
  | nil =>
    simp only [extractClauseLits, NatZHDiagram.eval_idWires, List.length_nil]
    have h : Fin.append y (clauseWireVals y []) = y := by
      funext i
      simp only [Fin.append, Fin.addCases]
      split_ifs with hi
      · exact congrArg y (Fin.ext rfl)
      · exact absurd i.isLt hi
    rw [h]
  | cons l c ih =>
    simp only [extractClauseLits, NatZHDiagram.eval_comp, QubitMatrix.comp_apply,
      NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply, NatZHDiagram.eval_idWires,
      NatZHDiagram.eval_maybeNot, eval_copyWireAt, ih]
    let z0 : Fin (n + c.length) → Bool := Fin.append y (clauseWireVals y c)
    let w0 : Fin (n + c.length + 1) → Bool := Fin.append z0 (fun _ : Fin 1 ↦ y l.1)
    have hstep1 : ∀ w : Fin (n + c.length + 1) → Bool,
        (∑ z : Fin (n + c.length) → Bool,
          (if (∀ j : Fin (n + c.length), w j.castSucc = z j) ∧
              w (Fin.last (n + c.length)) = z (Fin.castAdd c.length l.1) then (1 : S) else 0) *
          (if z = Fin.append y (clauseWireVals y c) then 1 else 0)) =
        if w = w0 then 1 else 0 := by
      intro w
      rw [Finset.sum_eq_single z0]
      · simp only [z0, ↓reduceIte, mul_one]
        have hw0 : ((∀ j : Fin (n + c.length), w j.castSucc = z0 j) ∧
            w (Fin.last (n + c.length)) = z0 (Fin.castAdd c.length l.1)) ↔ w = w0 := by
          constructor
          · rintro ⟨ha, hb⟩
            funext t
            refine Fin.lastCases ?_ (fun j ↦ ?_) t
            · simpa [w0, z0, Fin.append, Fin.addCases] using hb
            · simpa [w0, Fin.append, Fin.addCases] using ha j
          · intro hw; subst hw
            exact ⟨fun j ↦ by simp [w0, Fin.append, Fin.addCases],
              by simp [w0, z0, Fin.append, Fin.addCases]⟩
        change (if (∀ j : Fin (n + c.length), w j.castSucc = z0 j) ∧
            w (Fin.last (n + c.length)) = z0 (Fin.castAdd c.length l.1) then (1 : S) else 0) =
            if w = w0 then 1 else 0
        split_ifs <;> simp_all
      · intro z _ hz
        have hz' : z ≠ Fin.append y (clauseWireVals y c) := hz
        simp [hz']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hstep1]
    rw [Finset.sum_eq_single w0]
    · simp only [↓reduceIte, mul_one]
      have hiff : (splitLeft (m := n + c.length) (n := 1) x =
            splitLeft (m := n + c.length) (n := 1) w0 ∧
          splitRight (m := n + c.length) (n := 1) x 0 =
            xor (splitRight (m := n + c.length) (n := 1) w0 0) l.2) ↔
          x = Fin.append y (clauseWireVals y (l :: c)) := by
        constructor
        · rintro ⟨hL, hR⟩
          funext t
          have ht : t.val < n ∨ (n ≤ t.val ∧ t.val < n + c.length) ∨ t.val = n + c.length := by
            have := t.isLt; simp only [List.length_cons] at this; omega
          rcases ht with ht1 | ⟨ht2, ht3⟩ | ht4
          · have hj := congrFun hL ⟨t.val, by omega⟩
            simp only [splitLeft_apply, w0, z0] at hj
            have h1 : Fin.castAdd 1 (⟨t.val, by omega⟩ : Fin (n + c.length)) = t := Fin.ext rfl
            have h2 : (⟨t.val, by omega⟩ : Fin (n + c.length)) =
                Fin.castAdd c.length ⟨t.val, ht1⟩ := Fin.ext rfl
            have h3 : t = Fin.castAdd (l :: c).length ⟨t.val, ht1⟩ := Fin.ext rfl
            rw [Fin.append_left, h1, h2, Fin.append_left] at hj
            rw [h3, Fin.append_left]
            exact hj
          · let k' : Fin c.length := ⟨t.val - n, by omega⟩
            have hk := congrFun hL (Fin.natAdd n k')
            simp only [splitLeft_apply, w0, z0] at hk
            have h1 : Fin.castAdd 1 (Fin.natAdd n k') = t := Fin.ext (by simp [k']; omega)
            have h2 : t = Fin.natAdd n (k'.castSucc : Fin (l :: c).length) :=
              Fin.ext (by simp [k']; omega)
            rw [Fin.append_left, h1, Fin.append_right] at hk
            rw [h2] at hk ⊢
            rw [Fin.append_right]
            simpa [clauseWireVals] using hk
          · have h1 : Fin.natAdd (n + c.length) (0 : Fin 1) = t := Fin.ext (by simp [ht4])
            have h2 : t = Fin.natAdd n (Fin.last c.length : Fin (l :: c).length) :=
              Fin.ext (by simp [ht4])
            simp only [splitRight_apply, w0] at hR
            rw [Fin.append_right, h1] at hR
            rw [h2] at hR ⊢
            rw [Fin.append_right, clauseWireVals, Fin.snoc_last]
            exact hR
        · intro hx; subst hx
          refine ⟨?_, ?_⟩
          · funext t
            simp only [splitLeft_apply, w0, z0, Fin.append_left]
            refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) t
            · have h1 : Fin.castAdd 1 (Fin.castAdd c.length j) =
                  Fin.castAdd (l :: c).length j := Fin.ext rfl
              rw [h1, Fin.append_left, Fin.append_left]
            · have h1 : Fin.castAdd 1 (Fin.natAdd n k) =
                  Fin.natAdd n (k.castSucc : Fin (l :: c).length) := Fin.ext (by simp)
              rw [h1, Fin.append_right, Fin.append_right]
              simp [clauseWireVals]
          · simp only [splitRight_apply, w0, Fin.append_right]
            have h1 : Fin.natAdd (n + c.length) (0 : Fin 1) =
                Fin.natAdd n (Fin.last c.length : Fin (l :: c).length) := Fin.ext (by simp)
            rw [h1, Fin.append_right]
            simp [clauseWireVals]
      clear hstep1
      split_ifs <;> simp_all
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact evaluation of `clauseEffect c`: preserves `y` and multiplies by `[c.eval y = true]`. -/
theorem eval_clauseEffect (S : Type*) [CommSemiring S] {n : ℕ} (c : Clause (Fin n))
    (x y : Fin n → Bool) :
    (clauseEffect c).eval S x y = if x = y ∧ c.eval y = true then 1 else 0 := by
  simp only [clauseEffect, NatZHDiagram.eval_comp, QubitMatrix.comp_apply,
    NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply, NatZHDiagram.eval_idWires,
    NatZHDiagram.eval_hBox, QubitMatrix.hBoxMat_apply, Nat.cast_zero, eval_extractClauseLits]
  rw [Finset.sum_eq_single (Fin.append y (clauseWireVals y c))]
  · simp only [↓reduceIte, mul_one, splitLeft_append, splitRight_append,
      IsEmpty.forall_iff, true_and, forall_clauseWireVals_eq_true_iff]
    have hxL : splitLeft (m := n) (n := 0) x = x := by
      funext i; rw [splitLeft_apply]; exact congrArg x (Fin.ext (by simp))
    rw [hxL]
    by_cases hxy : x = y
    · subst hxy
      cases c.eval x <;> simp
    · simp [hxy]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Sequential composition of `clauseEffect` over all clauses of a CNF formula `φ`. -/
def cnfEffect {n : ℕ} : CNF (Fin n) → NatZHDiagram n n
  | [] => NatZHDiagram.idWires n
  | c :: φ => NatZHDiagram.comp (cnfEffect φ) (clauseEffect c)

theorem usesOnlySATGenerators_cnfEffect {n : ℕ} (φ : CNF (Fin n)) :
    (cnfEffect φ).UsesOnlySATGenerators := by
  induction φ with
  | nil => exact NatZHDiagram.usesOnlySATGenerators_idWires n
  | cons c φ ih => simp [cnfEffect, ih, usesOnlySATGenerators_clauseEffect]

theorem eval_cnfEffect (S : Type*) [CommSemiring S] {n : ℕ} (φ : CNF (Fin n))
    (x y : Fin n → Bool) :
    (cnfEffect φ).eval S x y = if x = y ∧ φ.eval y = true then 1 else 0 := by
  induction φ generalizing x y with
  | nil =>
    simp [cnfEffect, NatZHDiagram.eval_idWires]
  | cons c φ ih =>
    simp only [cnfEffect, NatZHDiagram.eval_comp, QubitMatrix.comp_apply, ih, eval_clauseEffect,
      CNF.eval_cons]
    rw [Finset.sum_eq_single y]
    · by_cases hxy : x = y
      · subst hxy
        simp only [true_and]
        cases c.eval x <;> cases CNF.eval x φ <;> simp
      · simp [hxy]
    · intro z _ hzy
      have hne : ¬ (z = y ∧ c.eval y = true) := fun h ↦ hzy h.1
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- State preparation `Z(0, 1)^⊗n` initializing `n` variables to all assignments
(`zh-sat.tex:459`). -/
def zStateWires : (n : ℕ) → NatZHDiagram 0 n
  | 0 => NatZHDiagram.scalarOne
  | n + 1 => NatZHDiagram.tensor (zStateWires n) (NatZHDiagram.zSpider 0 1)

/-- Effect `Z(1, 0)^⊗n` closing all `n` variable wires. -/
def zCapWires : (n : ℕ) → NatZHDiagram n 0
  | 0 => NatZHDiagram.scalarOne
  | n + 1 => NatZHDiagram.tensor (zCapWires n) (NatZHDiagram.zSpider 1 0)

theorem usesOnlySATGenerators_zStateWires (n : ℕ) : (zStateWires n).UsesOnlySATGenerators := by
  induction n with
  | zero => exact NatZHDiagram.usesOnlySATGenerators_scalarOne
  | succ n ih => simp [zStateWires, ih]

theorem usesOnlySATGenerators_zCapWires (n : ℕ) : (zCapWires n).UsesOnlySATGenerators := by
  induction n with
  | zero => exact NatZHDiagram.usesOnlySATGenerators_scalarOne
  | succ n ih => simp [zCapWires, ih]

theorem eval_zStateWires (S : Type*) [CommSemiring S] (n : ℕ)
    (x : Fin n → Bool) (y : Fin 0 → Bool) :
    (zStateWires n).eval S x y = 1 := by
  induction n with
  | zero =>
    have hx : x = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
    have hy : y = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
    subst hx; subst hy
    simp [zStateWires]
  | succ n ih =>
    simp only [zStateWires, NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply,
      NatZHDiagram.eval_zSpider, QubitMatrix.zSpiderMat_apply, Fintype.sum_bool,
      Fin.forall_fin_one, IsEmpty.forall_iff, and_true]
    have hy : splitLeft (m := 0) (n := 0) y = y := funext fun i ↦ Fin.elim0 i
    rw [hy, ih (splitLeft (m := n) (n := 1) x), one_mul]
    cases splitRight (m := n) (n := 1) x 0 <;> simp

theorem eval_zCapWires (S : Type*) [CommSemiring S] (n : ℕ)
    (x : Fin 0 → Bool) (y : Fin n → Bool) :
    (zCapWires n).eval S x y = 1 := by
  induction n with
  | zero =>
    have hx : x = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
    have hy : y = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
    subst hx; subst hy
    simp [zCapWires]
  | succ n ih =>
    simp only [zCapWires, NatZHDiagram.eval_tensor, QubitMatrix.tensor_apply,
      NatZHDiagram.eval_zSpider, QubitMatrix.zSpiderMat_apply, Fintype.sum_bool,
      Fin.forall_fin_one, IsEmpty.forall_iff, true_and]
    have hx : splitLeft (m := 0) (n := 0) x = x := funext fun i ↦ Fin.elim0 i
    rw [hx, ih (splitLeft (m := n) (n := 1) y), one_mul]
    cases splitRight (m := n) (n := 1) y 0 <;> simp

/-- Closed `NatZHDiagram 0 0` representing a CNF formula `φ` (Theorem 2.1, `zh-sat.tex:390–403`). -/
def cnfToNatZH {n : ℕ} (φ : CNF (Fin n)) : NatZHDiagram 0 0 :=
  NatZHDiagram.comp (zCapWires n) (NatZHDiagram.comp (cnfEffect φ) (zStateWires n))

/-- Theorem 2.1 (generator fragment): `cnfToNatZH φ` is built strictly from
`⟨Z-spider, H(0), NOT⟩` (`zh-sat.tex:394–402`). -/
theorem usesOnlySATGenerators_cnfToNatZH {n : ℕ} (φ : CNF (Fin n)) :
    (cnfToNatZH φ).UsesOnlySATGenerators := by
  simp [cnfToNatZH, usesOnlySATGenerators_zCapWires, usesOnlySATGenerators_cnfEffect,
    usesOnlySATGenerators_zStateWires]

/-- Theorem 2.1 (semiring-parametric evaluation): over any commutative semiring `S`, the closed
ZH diagram `cnfToNatZH φ` evaluates to `(sharpSatCount φ : S)` (`zh-sat.tex:390–403`). -/
theorem thm_zh_sat_rep (S : Type*) [CommSemiring S] {n : ℕ} (φ : CNF (Fin n)) :
    (cnfToNatZH φ).eval S (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) =
      (sharpSatCount φ : S) := by
  simp only [cnfToNatZH, NatZHDiagram.eval_comp, QubitMatrix.comp_apply, eval_zCapWires,
    eval_zStateWires, eval_cnfEffect, one_mul, mul_one]
  have hinner : ∀ x : Fin n → Bool,
      (∑ y : Fin n → Bool, if x = y ∧ φ.eval y = true then (1 : S) else 0) =
      if φ.eval x = true then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      have hne : ¬ (x = y ∧ φ.eval y = true) := fun h ↦ hyx h.1.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  simp [sharpSatCount, Finset.sum_boole]

/-- Theorem 2.1 over `ℕ`: `cnfToNatZH φ` evaluates to `[#φ]`. -/
theorem thm_zh_sat_rep_nat {n : ℕ} (φ : CNF (Fin n)) :
    (cnfToNatZH φ).eval ℕ (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) = sharpSatCount φ := by
  simpa using thm_zh_sat_rep ℕ φ

/-- Theorem 2.1 over `ℂ`: the embedded ZH diagram `(cnfToNatZH φ).toZHDiagram` evaluates to
`([#φ] : ℂ)`. -/
theorem thm_zh_sat_rep_complex {n : ℕ} (φ : CNF (Fin n)) :
    (cnfToNatZH φ).toZHDiagram.eval (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) =
      (sharpSatCount φ : ℂ) := by
  rw [eval_toZHDiagram, Matrix.map_apply, thm_zh_sat_rep_nat, natToComplex_apply]

/-- §3.2 Change of semiring: over `BoolSemiring`, `cnfToNatZH φ` evaluates to `1_𝔹` iff `φ`
is satisfiable (`zh-sat.tex:588–596`). -/
theorem thm_zh_sat_rep_boolSemiring {n : ℕ} (φ : CNF (Fin n)) :
    (cnfToNatZH φ).eval BoolSemiring (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) = 1 ↔
      φ.Satisfiable := by
  rw [thm_zh_sat_rep BoolSemiring φ, satisfiable_iff_sharpSatCount_ne_zero,
    ← map_natCast boolProj, boolProj_eq_one_iff, Nat.cast_id]

/-! ### §2.2 Example 2.2 (`ex:cnf-zh`, Eq. (3)) -/

/-- The 6-variable, 4-clause CNF formula of Example 2.2 (`zh-sat.tex:474`):
`(¬x₁ ∨ x₂ ∨ ¬x₃ ∨ x₄) ∧ (x₁ ∨ ¬x₃ ∨ x₅) ∧ (¬x₃ ∨ x₅ ∨ x₆) ∧ (x₂ ∨ ¬x₆)`. -/
def exampleCNF : CNF (Fin 6) :=
  [ [(0, false), (1, true), (2, false), (3, true)],
    [(0, true), (2, false), (4, true)],
    [(2, false), (4, true), (5, true)],
    [(1, true), (5, false)] ]

/-- Exact model count of Example 2.2 (`37` satisfying assignments out of `64`). -/
theorem exampleCNF_sharpSatCount : sharpSatCount exampleCNF = 37 := by
  decide

/-- Example 2.2 is satisfiable. -/
theorem exampleCNF_satisfiable : exampleCNF.Satisfiable :=
  (satisfiable_iff_sharpSatCount_ne_zero exampleCNF).mpr (by rw [exampleCNF_sharpSatCount]; decide)

/-- The closed ZH diagram of Example 2.2 evaluates to `37` over `ℕ` and `1_𝔹` over `𝔹`. -/
theorem exampleCNF_zh_eval :
    (cnfToNatZH exampleCNF).eval ℕ (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) = 37 ∧
    (cnfToNatZH exampleCNF).eval BoolSemiring (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) = 1 :=
  ⟨by rw [thm_zh_sat_rep_nat, exampleCNF_sharpSatCount],
   (thm_zh_sat_rep_boolSemiring exampleCNF).mpr exampleCNF_satisfiable⟩

theorem hasAtMostBinaryHZero_copyWireAt {n : ℕ} (i : Fin n) :
    HasAtMostBinaryHZero (copyWireAt i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold copyWireAt
    split_ifs <;> simp [hasAtMostBinaryHZero_idWires, ih]

theorem hasAtMostBinaryHZero_extractClauseLits {n : ℕ} (c : Clause (Fin n)) :
    HasAtMostBinaryHZero (extractClauseLits c) := by
  induction c with
  | nil => exact hasAtMostBinaryHZero_idWires n
  | cons l c ih =>
    simp [extractClauseLits, hasAtMostBinaryHZero_idWires, hasAtMostBinaryHZero_maybeNot,
      hasAtMostBinaryHZero_copyWireAt, ih]

theorem hasAtMostBinaryHZero_cnfEffect {n : ℕ} {φ : CNF (Fin n)}
    (h2 : ∀ c ∈ φ, c.length ≤ 2) :
    HasAtMostBinaryHZero (cnfEffect φ) := by
  induction φ with
  | nil => exact hasAtMostBinaryHZero_idWires n
  | cons c φ ih =>
    have hc : c.length ≤ 2 := h2 c List.mem_cons_self
    simp [cnfEffect, clauseEffect, ih fun d hd ↦ h2 d (List.mem_cons_of_mem _ hd),
      hasAtMostBinaryHZero_idWires, hc, hasAtMostBinaryHZero_extractClauseLits]

theorem hasAtMostBinaryHZero_zStateWires (n : ℕ) :
    HasAtMostBinaryHZero (zStateWires n) := by
  induction n with
  | zero => exact hasAtMostBinaryHZero_scalarOne
  | succ n ih => simp [zStateWires, ih]

theorem hasAtMostBinaryHZero_zCapWires (n : ℕ) :
    HasAtMostBinaryHZero (zCapWires n) := by
  induction n with
  | zero => exact hasAtMostBinaryHZero_scalarOne
  | succ n ih => simp [zCapWires, ih]

theorem hasAtMostBinaryHZero_cnfToNatZH {n : ℕ} {φ : CNF (Fin n)}
    (h2 : ∀ c ∈ φ, c.length ≤ 2) :
    HasAtMostBinaryHZero (cnfToNatZH φ) := by
  simp [cnfToNatZH, hasAtMostBinaryHZero_zCapWires, hasAtMostBinaryHZero_cnfEffect h2,
    hasAtMostBinaryHZero_zStateWires]

end Papers.arxiv_2004_06455

