module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Or Meir, Avishay Tal,
   "Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$",
   arXiv:2012.02210 (v3), https://arxiv.org/abs/2012.02210, DOI:
   https://doi.org/10.4086/toc.2023.v019a007. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02210.ShrinkageSingleLiteral
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shrinkage under Fixing Projections (`arXiv:2012.02210v3`, Section 4.3, Theorem 3.6, Corollary 3.8)

This module proves Subsection 4.3, Theorem 3.6, and Corollary 3.8 of Filmus, Meir, and Tal
(`arXiv:2012.02210v3`):

* **Lemma 4.3 (`lemma_reduction_to_size_2`)** and **Lemma 4.6
  (`lemma_reduction_to_size_2_with_substitution`)**: reduction of $L(\phi|_\pi)$ to internal-gate
  size-2 events.
* **Corollary 4.7 (`cor_shrinkage_to_two_literals`)**:
  $\Pr[\mathcal{E}_{g, \boldsymbol{\pi}}] \le q^2 \sqrt{L(\mathrm{left}(g)) \cdot
  L(\mathrm{right}(g))}$.
* **Theorem 3.6 (`thm_shrinkage_fixing`)**:
  $\mathbb{E}[L(\phi|_{\boldsymbol{\pi}})] \le 3 (q^2 d^2 s + q \sqrt{s})$.
* **Corollary 3.8 (`cor_shrinkage_without_depth_fixing`)**: depth-independent shrinkage under fixing
  projections via Bonet–Buss formula balancing.
-/

public section

namespace Papers.arxiv_2012_02210

open Cslib.Circuits Cslib.Circuits.Boolean
open Finset
open scoped BigOperators ENNReal

/-! ## Subsection 4.3: Internal-Gate Decomposition (Lemmas 4.3 & 4.6, Corollary 4.7, Theorem 3.6) -/

/-- Record for an internal binary gate (AND/OR) of an NNF De Morgan formula, carrying its binary
depth from the root and its left and right child subformulas (`v019a007.tex:1117-1127`). -/
structure InternalGate (n : ℕ) where
  /-- Whether the gate is an `AND` (`true`) or an `OR` (`false`) gate. -/
  isAnd : Bool
  /-- Binary depth of the gate from the root of the formula. -/
  depth : ℕ
  /-- Left child subformula. -/
  left : DeMorganFormula n
  /-- Right child subformula. -/
  right : DeMorganFormula n

/-- Enumerate internal binary gates of a De Morgan formula `F` starting at binary depth `d`. -/
def internalGatesFrom {n : ℕ} (d : ℕ) : DeMorganFormula n → List (InternalGate n)
  | .input _ => []
  | .gate op args =>
    match op with
    | .const _ => []
    | .not => internalGatesFrom d (args 0)
    | .and =>
      ⟨true, d, args 0, args 1⟩ ::
        (internalGatesFrom (d + 1) (args 0) ++ internalGatesFrom (d + 1) (args 1))
    | .or =>
      ⟨false, d, args 0, args 1⟩ ::
        (internalGatesFrom (d + 1) (args 0) ++ internalGatesFrom (d + 1) (args 1))

/-- List of all internal binary gates of `F` with root depth `0` (`v019a007.tex:1117-1127`). -/
def internalGates {n : ℕ} (F : DeMorganFormula n) : List (InternalGate n) :=
  internalGatesFrom 0 F

private theorem sup_fin_one (f : Fin 1 → ℕ) : Finset.univ.sup f = f 0 :=
  le_antisymm (Finset.sup_le fun j _ => by rw [Subsingleton.elim j 0])
    (Finset.le_sup (Finset.mem_univ 0))

private theorem sup_fin_two (f : Fin 2 → ℕ) : Finset.univ.sup f = max (f 0) (f 1) :=
  le_antisymm
    (Finset.sup_le fun j _ => by
      rcases j with ⟨_ | _ | _, hj⟩
      · exact le_max_left _ _
      · exact le_max_right _ _
      · omega)
    (max_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1)))

private theorem internalGatesFrom_succ {n : ℕ} (F : DeMorganFormula n) (d : ℕ) :
    internalGatesFrom (d + 1) F =
      (internalGatesFrom d F).map fun g => { g with depth := g.depth + 1 } := by
  induction F generalizing d with
  | input _ => simp [internalGatesFrom]
  | gate op args ih =>
    cases op with
    | const _ => simp [internalGatesFrom]
    | not => exact ih 0 d
    | and =>
      simp only [internalGatesFrom, List.map_cons, List.map_append]
      rw [ih 0 (d + 1), ih 1 (d + 1)]
    | or =>
      simp only [internalGatesFrom, List.map_cons, List.map_append]
      rw [ih 0 (d + 1), ih 1 (d + 1)]

theorem depth_lt_depthWith_of_mem_internalGates {n : ℕ} {F : DeMorganFormula n}
    {g : InternalGate n} (hg : g ∈ internalGates F) :
    g.depth < F.depthWith binaryCost := by
  unfold internalGates at hg
  induction F generalizing g with
  | input _ => simp [internalGatesFrom] at hg
  | gate op args ih =>
    cases op with
    | const _ => simp [internalGatesFrom] at hg
    | not =>
      have h0 := ih 0 hg
      exact h0.trans_le (by
        rw [Formula.depthWith_gate, binaryCost_not, add_zero, sup_fin_one])
    | and | or =>
      rw [internalGatesFrom, internalGatesFrom_succ, internalGatesFrom_succ] at hg
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hg
      have hle0 : (args 0).depthWith binaryCost ≤
          Finset.univ.sup fun j => (args j).depthWith binaryCost :=
        Finset.le_sup (f := fun j => (args j).depthWith binaryCost) (Finset.mem_univ 0)
      have hle1 : (args 1).depthWith binaryCost ≤
          Finset.univ.sup fun j => (args j).depthWith binaryCost :=
        Finset.le_sup (f := fun j => (args j).depthWith binaryCost) (Finset.mem_univ 1)
      simp only [Formula.depthWith_gate, binaryCost_and, binaryCost_or]
      rcases hg with rfl | ⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩
      · dsimp only; omega
      · exact Nat.add_lt_add_right ((ih 0 hg').trans_le hle0) 1
      · exact Nat.add_lt_add_right ((ih 1 hg').trans_le hle1) 1

/-- Ancestor-leaf counting identity (`v019a007.tex:1186-1193`):
$\sum_{g} (\mathrm{size}(\mathrm{left}(g)) + \mathrm{size}(\mathrm{right}(g))) \le d \cdot s$. -/
theorem sum_internalGates_leafSize_le {n : ℕ} (F : DeMorganFormula n) :
    ((internalGates F).map fun g => (g.left.leafSize + g.right.leafSize : ℕ)).sum ≤
      F.depthWith binaryCost * F.leafSize := by
  unfold internalGates
  induction F with
  | input _ => simp [internalGatesFrom]
  | gate op args ih =>
    cases op with
    | const _ => simp [internalGatesFrom]
    | not =>
      rw [internalGatesFrom, Formula.depthWith_gate, binaryCost_not, add_zero, sup_fin_one,
        Formula.leafSize_gate, Fin.sum_univ_one]
      exact ih 0
    | and | or =>
      rw [internalGatesFrom, internalGatesFrom_succ, internalGatesFrom_succ]
      simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def,
        List.sum_cons, List.sum_append]
      have hle0 : (args 0).depthWith binaryCost ≤
          Finset.univ.sup fun j => (args j).depthWith binaryCost :=
        Finset.le_sup (f := fun j => (args j).depthWith binaryCost) (Finset.mem_univ 0)
      have hle1 : (args 1).depthWith binaryCost ≤
          Finset.univ.sup fun j => (args j).depthWith binaryCost :=
        Finset.le_sup (f := fun j => (args j).depthWith binaryCost) (Finset.mem_univ 1)
      have ih0 := (ih 0).trans (Nat.mul_le_mul_right _ hle0)
      have ih1 := (ih 1).trans (Nat.mul_le_mul_right _ hle1)
      simp only [Formula.depthWith_gate, binaryCost_and, binaryCost_or,
        Formula.leafSize_gate, Fin.sum_univ_two]
      nlinarith

/-- Event $\mathcal{E}_{g, \pi}$ for an internal gate $g$ and projection $\pi$
(`v019a007.tex:1236-1243`). -/
def gateSubstEvent {n m : ℕ} (g : InternalGate n) (π : Projection n m) : Prop :=
  ∃ (j : Fin m) (σ : Bool),
    projFun (g.left.eval interpretation) π = (fun y => litEval (y j) σ) ∧
    formulaComplexity
      (projFun (g.right.eval interpretation) (π.substVar j (if g.isAnd then !σ else σ))) = 1

/-- Unsubstituted two-literal event for Lemma 4.3 (`v019a007.tex:1133-1139`). -/
def gateSizeOneEvent {n m : ℕ} (g : InternalGate n) (π : Projection n m) : Prop :=
  formulaComplexity (projFun (g.left.eval interpretation) π) = 1 ∧
  formulaComplexity (projFun (g.right.eval interpretation) π) = 1

/-- **Lemma 4.3** (`lemma:reduction-to-size-2`, `v019a007.tex:1133-1139`):
for every NNF De Morgan formula $\phi$ and projection $\pi$,
$L(\phi|_\pi) \le \sum_{g} (\mathrm{depth}(g) + 2) \cdot 1_{L(\mathrm{left}(g)|_\pi) =
  1 \wedge L(\mathrm{right}(g)|_\pi) = 1} + 1_{L(\phi|_\pi) = 1}$. -/
theorem lemma_reduction_to_size_2 {n m : ℕ} {F : DeMorganFormula n} (hNNF : F.IsNNF)
    (π : Projection n m) :
    formulaComplexity (projFun (F.eval interpretation) π) ≤
      ((internalGates F).map fun g =>
        @ite ℕ (gateSizeOneEvent g π) (Classical.propDecidable _) (g.depth + 2) 0).sum +
      (if formulaComplexity (projFun (F.eval interpretation) π) = 1 then 1 else 0) := by
  classical
  induction hNNF with
  | input i =>
    simp only [internalGates, internalGatesFrom, List.map_nil, List.sum_nil, zero_add]
    have hle1 : formulaComplexity (projFun ((Formula.input i).eval interpretation) π) ≤ 1 := by
      have := formulaComplexity_projFun_le ((Formula.input i).eval interpretation) π
      have h1 : formulaComplexity ((Formula.input i).eval interpretation) ≤ 1 :=
        (formulaSize_le (F := Formula.input i) fun _ => rfl).trans_eq (by simp)
      omega
    split_ifs <;> omega
  | not_input i =>
    have hg0 : ((internalGates ((Formula.input i).not)).map fun g =>
        if gateSizeOneEvent g π then g.depth + 2 else 0).sum = 0 := rfl
    rw [hg0, zero_add]
    have hle1 : formulaComplexity (projFun (((Formula.input i).not).eval interpretation) π) ≤ 1 :=
      (formulaComplexity_projFun_le _ π).trans
        ((formulaSize_le (F := (Formula.input i).not) fun _ => rfl).trans_eq (by simp))
    split_ifs <;> omega
  | const b =>
    have h0 : formulaComplexity (projFun ((Formula.const b).eval interpretation) π) = 0 :=
      formulaComplexity_eq_zero_iff.mpr ⟨b, fun y => by simp [projFun_apply, Formula.const,
        interpretation]⟩
    have hg0 : ((internalGates (Formula.const b)).map fun g =>
        if gateSizeOneEvent g π then g.depth + 2 else 0).sum = 0 := rfl
    simp [h0, hg0]
  | @and L R hL hR ihL ihR =>
    have hsplit : ((internalGates (L.and R)).map fun g =>
        if gateSizeOneEvent g π then g.depth + 2 else 0).sum =
        (if gateSizeOneEvent ⟨true, 0, L, R⟩ π then 2 else 0) +
        ((internalGates L).map fun g =>
          if gateSizeOneEvent g π then g.depth + 3 else 0).sum +
        ((internalGates R).map fun g =>
          if gateSizeOneEvent g π then g.depth + 3 else 0).sum := by
      simp only [Formula.and, internalGates, internalGatesFrom, Matrix.cons_val_zero,
        Matrix.cons_val_one, internalGatesFrom_succ, List.map_cons,
        List.map_append, List.map_map, Function.comp_def, List.sum_cons, List.sum_append]
      have heq : (fun x : InternalGate n =>
          if gateSizeOneEvent { x with depth := x.depth + 1 } π then x.depth + 1 + 2 else 0) =
          (fun x => if gateSizeOneEvent x π then x.depth + 3 else 0) :=
        funext fun _ => rfl
      rw [heq, Nat.add_assoc]
    rw [hsplit]
    have hsubadd : formulaComplexity (projFun ((L.and R).eval interpretation) π) ≤
        formulaComplexity (projFun (L.eval interpretation) π) +
          formulaComplexity (projFun (R.eval interpretation) π) := by
      have heq : projFun ((L.and R).eval interpretation) π =
          fun y => projFun (L.eval interpretation) π y &&
            projFun (R.eval interpretation) π y := funext fun _ => rfl
      rw [heq]
      exact (fact_subadditivity _ _).1
    have hmono_list : ∀ ls : List (InternalGate n),
        (ls.map fun g => if gateSizeOneEvent g π then g.depth + 2 else 0).sum ≤
          (ls.map fun g => if gateSizeOneEvent g π then g.depth + 3 else 0).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons g ls ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega
    have hstrict_list : ∀ ls : List (InternalGate n),
        1 ≤ (ls.map fun g => if gateSizeOneEvent g π then g.depth + 2 else 0).sum →
        (ls.map fun g => if gateSizeOneEvent g π then g.depth + 2 else 0).sum + 1 ≤
          (ls.map fun g => if gateSizeOneEvent g π then g.depth + 3 else 0).sum := by
      intro ls hpos
      induction ls with
      | nil => simp at hpos
      | cons g ls ih =>
        simp only [List.map_cons, List.sum_cons] at hpos ⊢
        by_cases hg : gateSizeOneEvent g π
        · have := hmono_list ls; simp only [hg, ↓reduceIte]; omega
        · simp only [hg, ↓reduceIte, zero_add] at hpos ⊢; exact ih hpos
    by_cases hF1 : formulaComplexity (projFun ((L.and R).eval interpretation) π) ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF1 with h0 | h1
      · omega
      · simp only [h1, ↓reduceIte]; omega
    · by_cases hL2 : 2 ≤ formulaComplexity (projFun (L.eval interpretation) π)
      · have hL_ne1 : formulaComplexity (projFun (L.eval interpretation) π) ≠ 1 := by omega
        simp only [hL_ne1, ↓reduceIte, add_zero] at ihL
        have hposL := hstrict_list (internalGates L) (by omega)
        have hR_le := hmono_list (internalGates R)
        have hR_ind : (if formulaComplexity (projFun (R.eval interpretation) π) = 1 then 1 else 0) ≤
            1 := by split_ifs <;> omega
        omega
      · by_cases hR2 : 2 ≤ formulaComplexity (projFun (R.eval interpretation) π)
        · have hR_ne1 : formulaComplexity (projFun (R.eval interpretation) π) ≠ 1 := by omega
          simp only [hR_ne1, ↓reduceIte, add_zero] at ihR
          have hposR := hstrict_list (internalGates R) (by omega)
          have hL_le := hmono_list (internalGates L)
          have hL_ind : (if formulaComplexity (projFun (L.eval interpretation) π) =
            1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        · have hL1 : formulaComplexity (projFun (L.eval interpretation) π) = 1 := by omega
          have hR1 : formulaComplexity (projFun (R.eval interpretation) π) = 1 := by omega
          have hroot : gateSizeOneEvent ⟨true, 0, L, R⟩ π := ⟨hL1, hR1⟩
          simp only [hroot, ↓reduceIte]; omega
  | @or L R hL hR ihL ihR =>
    have hsplit : ((internalGates (L.or R)).map fun g =>
        if gateSizeOneEvent g π then g.depth + 2 else 0).sum =
        (if gateSizeOneEvent ⟨false, 0, L, R⟩ π then 2 else 0) +
        ((internalGates L).map fun g =>
          if gateSizeOneEvent g π then g.depth + 3 else 0).sum +
        ((internalGates R).map fun g =>
          if gateSizeOneEvent g π then g.depth + 3 else 0).sum := by
      simp only [Formula.or, internalGates, internalGatesFrom, Matrix.cons_val_zero,
        Matrix.cons_val_one, internalGatesFrom_succ, List.map_cons,
        List.map_append, List.map_map, Function.comp_def, List.sum_cons, List.sum_append]
      have heq : (fun x : InternalGate n =>
          if gateSizeOneEvent { x with depth := x.depth + 1 } π then x.depth + 1 + 2 else 0) =
          (fun x => if gateSizeOneEvent x π then x.depth + 3 else 0) :=
        funext fun _ => rfl
      rw [heq, Nat.add_assoc]
    rw [hsplit]
    have hsubadd : formulaComplexity (projFun ((L.or R).eval interpretation) π) ≤
        formulaComplexity (projFun (L.eval interpretation) π) +
          formulaComplexity (projFun (R.eval interpretation) π) := by
      have heq : projFun ((L.or R).eval interpretation) π =
          fun y => projFun (L.eval interpretation) π y ||
            projFun (R.eval interpretation) π y := funext fun _ => rfl
      rw [heq]
      exact (fact_subadditivity _ _).2
    have hmono_list : ∀ ls : List (InternalGate n),
        (ls.map fun g => if gateSizeOneEvent g π then g.depth + 2 else 0).sum ≤
          (ls.map fun g => if gateSizeOneEvent g π then g.depth + 3 else 0).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons g ls ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega
    have hstrict_list : ∀ ls : List (InternalGate n),
        1 ≤ (ls.map fun g => if gateSizeOneEvent g π then g.depth + 2 else 0).sum →
        (ls.map fun g => if gateSizeOneEvent g π then g.depth + 2 else 0).sum + 1 ≤
          (ls.map fun g => if gateSizeOneEvent g π then g.depth + 3 else 0).sum := by
      intro ls hpos
      induction ls with
      | nil => simp at hpos
      | cons g ls ih =>
        simp only [List.map_cons, List.sum_cons] at hpos ⊢
        by_cases hg : gateSizeOneEvent g π
        · have := hmono_list ls; simp only [hg, ↓reduceIte]; omega
        · simp only [hg, ↓reduceIte, zero_add] at hpos ⊢; exact ih hpos
    by_cases hF1 : formulaComplexity (projFun ((L.or R).eval interpretation) π) ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF1 with h0 | h1
      · omega
      · simp only [h1, ↓reduceIte]; omega
    · by_cases hL2 : 2 ≤ formulaComplexity (projFun (L.eval interpretation) π)
      · have hL_ne1 : formulaComplexity (projFun (L.eval interpretation) π) ≠ 1 := by omega
        simp only [hL_ne1, ↓reduceIte, add_zero] at ihL
        have hposL := hstrict_list (internalGates L) (by omega)
        have hR_le := hmono_list (internalGates R)
        have hR_ind : (if formulaComplexity (projFun (R.eval interpretation) π) = 1 then 1 else 0) ≤
            1 := by split_ifs <;> omega
        omega
      · by_cases hR2 : 2 ≤ formulaComplexity (projFun (R.eval interpretation) π)
        · have hR_ne1 : formulaComplexity (projFun (R.eval interpretation) π) ≠ 1 := by omega
          simp only [hR_ne1, ↓reduceIte, add_zero] at ihR
          have hposR := hstrict_list (internalGates R) (by omega)
          have hL_le := hmono_list (internalGates L)
          have hL_ind : (if formulaComplexity (projFun (L.eval interpretation) π) =
            1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        · have hL1 : formulaComplexity (projFun (L.eval interpretation) π) = 1 := by omega
          have hR1 : formulaComplexity (projFun (R.eval interpretation) π) = 1 := by omega
          have hroot : gateSizeOneEvent ⟨false, 0, L, R⟩ π := ⟨hL1, hR1⟩
          simp only [hroot, ↓reduceIte]; omega

/-- **Lemma 4.6** (`lemma:reduction-to-size-2-with-substitution`, `v019a007.tex:1244-1250`,
`1548-1632`): for every NNF De Morgan formula $\phi$ and projection $\pi$,
$L(\phi|_\pi) \le \sum_{g} (\mathrm{depth}(g) + 2) \cdot 1_{\mathcal{E}_{g, \pi}} +
  1_{L(\phi|_\pi) = 1}$. -/
theorem lemma_reduction_to_size_2_with_substitution {n m : ℕ} {F : DeMorganFormula n}
    (hNNF : F.IsNNF) (π : Projection n m) :
    formulaComplexity (projFun (F.eval interpretation) π) ≤
      ((internalGates F).map fun g =>
        @ite ℕ (gateSubstEvent g π) (Classical.propDecidable _) (g.depth + 2) 0).sum +
      (if formulaComplexity (projFun (F.eval interpretation) π) = 1 then 1 else 0) := by
  classical
  induction hNNF with
  | input i =>
    simp only [internalGates, internalGatesFrom, List.map_nil, List.sum_nil, zero_add]
    have hle1 : formulaComplexity (projFun ((Formula.input i).eval interpretation) π) ≤ 1 := by
      have := formulaComplexity_projFun_le ((Formula.input i).eval interpretation) π
      have h1 : formulaComplexity ((Formula.input i).eval interpretation) ≤ 1 :=
        (formulaSize_le (F := Formula.input i) fun _ => rfl).trans_eq (by simp)
      omega
    split_ifs <;> omega
  | not_input i =>
    have hg0 : ((internalGates ((Formula.input i).not)).map fun g =>
        if gateSubstEvent g π then g.depth + 2 else 0).sum = 0 := rfl
    rw [hg0, zero_add]
    have hle1 : formulaComplexity (projFun (((Formula.input i).not).eval interpretation) π) ≤ 1 :=
      (formulaComplexity_projFun_le _ π).trans
        ((formulaSize_le (F := (Formula.input i).not) fun _ => rfl).trans_eq (by simp))
    split_ifs <;> omega
  | const b =>
    have h0 : formulaComplexity (projFun ((Formula.const b).eval interpretation) π) = 0 :=
      formulaComplexity_eq_zero_iff.mpr ⟨b, fun y => by simp [projFun_apply, Formula.const,
        interpretation]⟩
    have hg0 : ((internalGates (Formula.const b)).map fun g =>
        if gateSubstEvent g π then g.depth + 2 else 0).sum = 0 := rfl
    simp [h0, hg0]
  | @and L R hL hR ihL ihR =>
    have hsplit : ((internalGates (L.and R)).map fun g =>
        if gateSubstEvent g π then g.depth + 2 else 0).sum =
        (if gateSubstEvent ⟨true, 0, L, R⟩ π then 2 else 0) +
        ((internalGates L).map fun g =>
          if gateSubstEvent g π then g.depth + 3 else 0).sum +
        ((internalGates R).map fun g =>
          if gateSubstEvent g π then g.depth + 3 else 0).sum := by
      simp only [Formula.and, internalGates, internalGatesFrom, Matrix.cons_val_zero,
        Matrix.cons_val_one, internalGatesFrom_succ, List.map_cons,
        List.map_append, List.map_map, Function.comp_def, List.sum_cons, List.sum_append]
      have heq : (fun x : InternalGate n =>
          if gateSubstEvent { x with depth := x.depth + 1 } π then x.depth + 1 + 2 else 0) =
          (fun x => if gateSubstEvent x π then x.depth + 3 else 0) :=
        funext fun _ => rfl
      rw [heq, Nat.add_assoc]
    rw [hsplit]
    have hsubadd : formulaComplexity (projFun ((L.and R).eval interpretation) π) ≤
        formulaComplexity (projFun (L.eval interpretation) π) +
          formulaComplexity (projFun (R.eval interpretation) π) := by
      have heq : projFun ((L.and R).eval interpretation) π =
          fun y => projFun (L.eval interpretation) π y &&
            projFun (R.eval interpretation) π y := funext fun _ => rfl
      rw [heq]
      exact (fact_subadditivity _ _).1
    have hmono_list : ∀ ls : List (InternalGate n),
        (ls.map fun g => if gateSubstEvent g π then g.depth + 2 else 0).sum ≤
          (ls.map fun g => if gateSubstEvent g π then g.depth + 3 else 0).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons g ls ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega
    have hstrict_list : ∀ ls : List (InternalGate n),
        1 ≤ (ls.map fun g => if gateSubstEvent g π then g.depth + 2 else 0).sum →
        (ls.map fun g => if gateSubstEvent g π then g.depth + 2 else 0).sum + 1 ≤
          (ls.map fun g => if gateSubstEvent g π then g.depth + 3 else 0).sum := by
      intro ls hpos
      induction ls with
      | nil => simp at hpos
      | cons g ls ih =>
        simp only [List.map_cons, List.sum_cons] at hpos ⊢
        by_cases hg : gateSubstEvent g π
        · have := hmono_list ls; simp only [hg, ↓reduceIte]; omega
        · simp only [hg, ↓reduceIte, zero_add] at hpos ⊢; exact ih hpos
    by_cases hF1 : formulaComplexity (projFun ((L.and R).eval interpretation) π) ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF1 with h0 | h1
      · omega
      · simp only [h1, ↓reduceIte]; omega
    · by_cases hL2 : 2 ≤ formulaComplexity (projFun (L.eval interpretation) π)
      · have hL_ne1 : formulaComplexity (projFun (L.eval interpretation) π) ≠ 1 := by omega
        simp only [hL_ne1, ↓reduceIte, add_zero] at ihL
        have hposL := hstrict_list (internalGates L) (by omega)
        have hR_le := hmono_list (internalGates R)
        have hR_ind : (if formulaComplexity (projFun (R.eval interpretation) π) = 1 then 1 else 0) ≤
            1 := by split_ifs <;> omega
        omega
      · by_cases hR2 : 2 ≤ formulaComplexity (projFun (R.eval interpretation) π)
        · have hR_ne1 : formulaComplexity (projFun (R.eval interpretation) π) ≠ 1 := by omega
          simp only [hR_ne1, ↓reduceIte, add_zero] at ihR
          have hposR := hstrict_list (internalGates R) (by omega)
          have hL_le := hmono_list (internalGates L)
          have hL_ind : (if formulaComplexity (projFun (L.eval interpretation) π) =
            1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        · have hL1 : formulaComplexity (projFun (L.eval interpretation) π) = 1 := by omega
          have hR1 : formulaComplexity (projFun (R.eval interpretation) π) = 1 := by omega
          obtain ⟨j, σ, hjσ⟩ := formulaComplexity_eq_one_iff.mp hL1
          have hsimp_eq : projFun ((L.and R).eval interpretation) π =
              fun y => litEval (y j) σ &&
                projFun (R.eval interpretation) (π.substVar j (!σ)) y := by
            have h1 : projFun ((L.and R).eval interpretation) π =
                fun y => litEval (y j) σ && projFun (R.eval interpretation) π y := by
              funext y
              change (projFun (L.eval interpretation) π y &&
                projFun (R.eval interpretation) π y) = _
              rw [hjσ]
            rw [h1, fact_simplification_and]
            funext y
            rw [projFun_substVar]
          have hsub_ge : 1 ≤ formulaComplexity
              (projFun (R.eval interpretation) (π.substVar j (!σ))) := by
            have := (fact_subadditivity (fun y => litEval (y j) σ)
              (projFun (R.eval interpretation) (π.substVar j (!σ)))).1
            rw [← hsimp_eq, ← hjσ, hL1] at this
            omega
          have hsub_le : formulaComplexity
              (projFun (R.eval interpretation) (π.substVar j (!σ))) ≤ 1 := by
            let ρ_j : Cslib.BitString.PartialAssignment (Fin m) :=
              Function.update Cslib.BitString.PartialAssignment.empty j (some (!σ))
            have heq_fill : projFun (R.eval interpretation) (π.substVar j (!σ)) =
                projFun (R.eval interpretation) π ∘ ρ_j.fill := by
              funext y
              simp [projFun_substVar, ρ_j]
            rw [heq_fill]
            exact (formulaSize_comp_fill_le _ _).trans hR1.le
          have hroot : gateSubstEvent ⟨true, 0, L, R⟩ π :=
            ⟨j, σ, hjσ, le_antisymm hsub_le hsub_ge⟩
          simp only [hroot, ↓reduceIte]
          omega
  | @or L R hL hR ihL ihR =>
    have hsplit : ((internalGates (L.or R)).map fun g =>
        if gateSubstEvent g π then g.depth + 2 else 0).sum =
        (if gateSubstEvent ⟨false, 0, L, R⟩ π then 2 else 0) +
        ((internalGates L).map fun g =>
          if gateSubstEvent g π then g.depth + 3 else 0).sum +
        ((internalGates R).map fun g =>
          if gateSubstEvent g π then g.depth + 3 else 0).sum := by
      simp only [Formula.or, internalGates, internalGatesFrom, Matrix.cons_val_zero,
        Matrix.cons_val_one, internalGatesFrom_succ, List.map_cons,
        List.map_append, List.map_map, Function.comp_def, List.sum_cons, List.sum_append]
      have heq : (fun x : InternalGate n =>
          if gateSubstEvent { x with depth := x.depth + 1 } π then x.depth + 1 + 2 else 0) =
          (fun x => if gateSubstEvent x π then x.depth + 3 else 0) :=
        funext fun _ => rfl
      rw [heq, Nat.add_assoc]
    rw [hsplit]
    have hsubadd : formulaComplexity (projFun ((L.or R).eval interpretation) π) ≤
        formulaComplexity (projFun (L.eval interpretation) π) +
          formulaComplexity (projFun (R.eval interpretation) π) := by
      have heq : projFun ((L.or R).eval interpretation) π =
          fun y => projFun (L.eval interpretation) π y ||
            projFun (R.eval interpretation) π y := funext fun _ => rfl
      rw [heq]
      exact (fact_subadditivity _ _).2
    have hmono_list : ∀ ls : List (InternalGate n),
        (ls.map fun g => if gateSubstEvent g π then g.depth + 2 else 0).sum ≤
          (ls.map fun g => if gateSubstEvent g π then g.depth + 3 else 0).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons g ls ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega
    have hstrict_list : ∀ ls : List (InternalGate n),
        1 ≤ (ls.map fun g => if gateSubstEvent g π then g.depth + 2 else 0).sum →
        (ls.map fun g => if gateSubstEvent g π then g.depth + 2 else 0).sum + 1 ≤
          (ls.map fun g => if gateSubstEvent g π then g.depth + 3 else 0).sum := by
      intro ls hpos
      induction ls with
      | nil => simp at hpos
      | cons g ls ih =>
        simp only [List.map_cons, List.sum_cons] at hpos ⊢
        by_cases hg : gateSubstEvent g π
        · have := hmono_list ls; simp only [hg, ↓reduceIte]; omega
        · simp only [hg, ↓reduceIte, zero_add] at hpos ⊢; exact ih hpos
    by_cases hF1 : formulaComplexity (projFun ((L.or R).eval interpretation) π) ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF1 with h0 | h1
      · omega
      · simp only [h1, ↓reduceIte]; omega
    · by_cases hL2 : 2 ≤ formulaComplexity (projFun (L.eval interpretation) π)
      · have hL_ne1 : formulaComplexity (projFun (L.eval interpretation) π) ≠ 1 := by omega
        simp only [hL_ne1, ↓reduceIte, add_zero] at ihL
        have hposL := hstrict_list (internalGates L) (by omega)
        have hR_le := hmono_list (internalGates R)
        have hR_ind : (if formulaComplexity (projFun (R.eval interpretation) π) = 1 then 1 else 0) ≤
            1 := by split_ifs <;> omega
        omega
      · by_cases hR2 : 2 ≤ formulaComplexity (projFun (R.eval interpretation) π)
        · have hR_ne1 : formulaComplexity (projFun (R.eval interpretation) π) ≠ 1 := by omega
          simp only [hR_ne1, ↓reduceIte, add_zero] at ihR
          have hposR := hstrict_list (internalGates R) (by omega)
          have hL_le := hmono_list (internalGates L)
          have hL_ind : (if formulaComplexity (projFun (L.eval interpretation) π) =
            1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        · have hL1 : formulaComplexity (projFun (L.eval interpretation) π) = 1 := by omega
          have hR1 : formulaComplexity (projFun (R.eval interpretation) π) = 1 := by omega
          obtain ⟨j, σ, hjσ⟩ := formulaComplexity_eq_one_iff.mp hL1
          have hsimp_eq : projFun ((L.or R).eval interpretation) π =
              fun y => litEval (y j) σ ||
                projFun (R.eval interpretation) (π.substVar j σ) y := by
            have h1 : projFun ((L.or R).eval interpretation) π =
                fun y => litEval (y j) σ || projFun (R.eval interpretation) π y := by
              funext y
              change (projFun (L.eval interpretation) π y ||
                projFun (R.eval interpretation) π y) = _
              rw [hjσ]
            rw [h1, fact_simplification_or]
            funext y
            rw [projFun_substVar]
          have hsub_ge : 1 ≤ formulaComplexity
              (projFun (R.eval interpretation) (π.substVar j σ)) := by
            have := (fact_subadditivity (fun y => litEval (y j) σ)
              (projFun (R.eval interpretation) (π.substVar j σ))).2
            rw [← hsimp_eq, ← hjσ, hL1] at this
            omega
          have hsub_le : formulaComplexity
              (projFun (R.eval interpretation) (π.substVar j σ)) ≤ 1 := by
            let ρ_j : Cslib.BitString.PartialAssignment (Fin m) :=
              Function.update Cslib.BitString.PartialAssignment.empty j (some σ)
            have heq_fill : projFun (R.eval interpretation) (π.substVar j σ) =
                projFun (R.eval interpretation) π ∘ ρ_j.fill := by
              funext y
              simp [projFun_substVar, ρ_j]
            rw [heq_fill]
            exact (formulaSize_comp_fill_le _ _).trans hR1.le
          have hroot : gateSubstEvent ⟨false, 0, L, R⟩ π :=
            ⟨j, σ, hjσ, le_antisymm hsub_le hsub_ge⟩
          simp only [hroot, ↓reduceIte]
          omega

/-- **Corollary 4.7** (`cor:shrinkage-to-two-literals`, `v019a007.tex:1254-1275`):
for every internal gate $g$ and $q$-fixing projection $\boldsymbol{\pi}$,
$\Pr[\mathcal{E}_{g,
  \boldsymbol{\pi}}] \le q^2 \cdot \sqrt{L(\mathrm{left}(g)) \cdot L(\mathrm{right}(g))}$. -/
theorem cor_shrinkage_to_two_literals {n m : ℕ} {q : ℝ} {μ : PMF (Projection n m)}
    (hμ : IsFixingProjection q μ) (g : InternalGate n) :
    probPMF μ {π | gateSubstEvent g π} ≤
      q ^ 2 * Real.sqrt
        ((formulaComplexity (g.left.eval interpretation) : ℝ) *
          formulaComplexity (g.right.eval interpretation)) := by
  classical
  have hq0 : 0 ≤ q := hμ.nonneg
  let f₁ := g.left.eval interpretation
  let f₂ := g.right.eval interpretation
  have hunion : {π : Projection n m | gateSubstEvent g π} =
      ⋃ p ∈ (Finset.univ : Finset (Fin m × Bool)),
        {π | formulaComplexity
            (projFun f₂ (π.substVar p.1 (if g.isAnd then !p.2 else p.2))) = 1 ∧
          projFun f₁ π = fun y => litEval (y p.1) p.2} := by
    ext π
    constructor
    · rintro ⟨j, σ, h1, h2⟩
      exact Set.mem_iUnion₂.mpr ⟨(j, σ), Finset.mem_univ _, h2, h1⟩
    · intro h
      obtain ⟨⟨j, σ⟩, -, h2, h1⟩ := Set.mem_iUnion₂.mp h
      exact ⟨j, σ, h1, h2⟩
  have hdisj_sum : ∑ p : Fin m × Bool,
      probPMF μ {π | projFun f₁ π = fun y => litEval (y p.1) p.2} =
      probPMF μ {π | formulaComplexity (projFun f₁ π) = 1} := by
    simp only [probPMF_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Set.mem_ofPred_eq]
    by_cases h1 : formulaComplexity (projFun f₁ π) = 1
    · obtain ⟨j₀, σ₀, hj₀⟩ := formulaComplexity_eq_one_iff.mp h1
      rw [ite_eq_left h1, Finset.sum_eq_single (j₀, σ₀)]
      · simp [hj₀]
      · rintro ⟨j', σ'⟩ _ hne
        have hfun_ne : projFun f₁ π ≠ fun y => litEval (y j') σ' := by
          intro heq
          apply hne
          have hboth := hj₀.symm.trans heq
          by_cases hjj : j' = j₀
          · subst hjj
            have := congrFun hboth (fun _ => false)
            cases σ' <;> cases σ₀ <;> simp at this <;> rfl
          · have := congrFun hboth (Function.update (fun _ => σ₀) j' (!σ'))
            have hleft : litEval ((Function.update (fun _ : Fin m => σ₀) j' (!σ')) j₀) σ₀ =
                false := by
              rw [Function.update_of_ne (Ne.symm hjj)]
              cases σ₀ <;> rfl
            have hright : litEval ((Function.update (fun _ : Fin m => σ₀) j' (!σ')) j') σ' =
                true := by
              rw [Function.update_self]
              cases σ' <;> rfl
            rw [hleft, hright] at this
            exact Bool.noConfusion this
        simp [hfun_ne]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    · rw [ite_eq_right h1]
      refine (Finset.sum_eq_zero fun ⟨j', σ'⟩ _ => ?_)
      have hfun_ne : projFun f₁ π ≠ fun y => litEval (y j') σ' := fun heq =>
        h1 (formulaComplexity_eq_one_iff.mpr ⟨j', σ', heq⟩)
      simp [hfun_ne]
  calc probPMF μ {π | gateSubstEvent g π}
      ≤ ∑ p : Fin m × Bool, probPMF μ {π |
          formulaComplexity (projFun f₂ (π.substVar p.1 (if g.isAnd then !p.2 else p.2))) = 1 ∧
          projFun f₁ π = fun y => litEval (y p.1) p.2} := by
        rw [hunion]
        exact probPMF_biUnion_le μ Finset.univ _
    _ ≤ ∑ p : Fin m × Bool,
          (q * Real.sqrt (formulaComplexity f₂)) *
            probPMF μ {π | projFun f₁ π = fun y => litEval (y p.1) p.2} :=
        Finset.sum_le_sum fun p _ =>
          lemma_shrinkage_with_conditioning_mul hμ f₁ f₂ p.1 (if g.isAnd then !p.2 else p.2) p.2
    _ = (q * Real.sqrt (formulaComplexity f₂)) *
          probPMF μ {π | formulaComplexity (projFun f₁ π) = 1} := by
        rw [← Finset.mul_sum, hdisj_sum]
    _ ≤ (q * Real.sqrt (formulaComplexity f₂)) * (q * Real.sqrt (formulaComplexity f₁)) :=
        mul_le_mul_of_nonneg_left (lemma_shrinkage_to_single_literal f₁ hμ) (by positivity)
    _ = q ^ 2 * (Real.sqrt (formulaComplexity f₁) * Real.sqrt (formulaComplexity f₂)) := by ring
    _ = q ^ 2 * Real.sqrt ((formulaComplexity f₁ : ℝ) * formulaComplexity f₂) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]

private theorem depthWith_nnf_eq {n : ℕ} (F : DeMorganFormula n) (b : Bool) :
    (F.nnf b).depthWith binaryCost = F.depthWith binaryCost := by
  induction F generalizing b with
  | input _ => cases b <;> simp [Formula.nnf]
  | gate op args ih =>
    cases op with
    | const _ => simp [Formula.nnf]
    | not => simpa [Formula.nnf, Formula.depthWith_gate, sup_fin_one] using ih 0 (!b)
    | and | or =>
      cases b <;>
        simp [Formula.nnf, Formula.depthWith_gate, binaryCost_and, binaryCost_or,
          ih 0, ih 1, sup_fin_two]

/-- **Theorem 3.6** (`thm:shrinkage-fixing`, `v019a007.tex:687-693`, `1276-1288`):
for every De Morgan formula $\phi$ of leaf size $s$ and binary-gate depth $d$, and every $q$-fixing
projection $\boldsymbol{\pi}$,
$\mathbb{E}[L(\phi|_{\boldsymbol{\pi}})] \le 3 \cdot (q^2 \cdot d^2 \cdot s + q \cdot \sqrt{s})$. -/
theorem thm_shrinkage_fixing {n m : ℕ} (F : DeMorganFormula n) {s d : ℕ}
    (hs : F.leafSize = s) (hd : F.depthWith binaryCost = d) {q : ℝ}
    {μ : PMF (Projection n m)} (hμ : IsFixingProjection q μ) :
    expectPMF μ (fun π => (formulaComplexity (projFun (F.eval interpretation) π) : ℝ)) ≤
      3 * (q ^ 2 * (d : ℝ) ^ 2 * s + q * Real.sqrt s) := by
  classical
  have hq0 : 0 ≤ q := hμ.nonneg
  let H := F.nnf false
  have hH_nnf : H.IsNNF := F.isNNF_nnf false
  have hH_eval : H.eval interpretation = F.eval interpretation :=
    funext fun x => by simp [H]
  have hH_leaf : H.leafSize = s := (F.leafSize_nnf false).trans hs
  have hH_depth : H.depthWith binaryCost = d := (depthWith_nnf_eq F false).trans hd
  rw [← hH_eval]
  have hpt : ∀ π : Projection n m,
      (formulaComplexity (projFun (H.eval interpretation) π) : ℝ) ≤
        ((internalGates H).map fun g =>
          if gateSubstEvent g π then (d + 2 : ℝ) else 0).sum +
        (if formulaComplexity (projFun (H.eval interpretation) π) = 1 then (1 : ℝ) else 0) := by
    intro π
    have h46 := lemma_reduction_to_size_2_with_substitution hH_nnf π
    have hgate_le : (((internalGates H).map fun g =>
        if gateSubstEvent g π then g.depth + 2 else 0).sum : ℝ) ≤
        ((internalGates H).map fun g =>
          if gateSubstEvent g π then (d + 2 : ℝ) else 0).sum := by
      have hmem_le : ∀ g ∈ internalGates H, g.depth ≤ d := fun g hg =>
        (depth_lt_depthWith_of_mem_internalGates hg).le.trans hH_depth.le
      have aux : ∀ (ls : List (InternalGate n)), (∀ g ∈ ls, g.depth ≤ d) →
          ((ls.map fun g => if gateSubstEvent g π then g.depth + 2 else 0).sum : ℝ) ≤
            (ls.map fun g => if gateSubstEvent g π then (d + 2 : ℝ) else 0).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons g ls ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          have hg_le := hls g List.mem_cons_self
          have ih' := ih fun g' hg' => hls g' (List.mem_cons_of_mem _ hg')
          by_cases hg : gateSubstEvent g π
          · simp only [hg, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]
            have hg_r : (g.depth : ℝ) ≤ d := by exact_mod_cast hg_le
            linarith
          · simp only [hg, ↓reduceIte, Nat.cast_zero, zero_add]
            exact ih'
      exact aux (internalGates H) hmem_le
    have h46_real : (formulaComplexity (projFun (H.eval interpretation) π) : ℝ) ≤
        (((internalGates H).map fun g =>
          if gateSubstEvent g π then g.depth + 2 else 0).sum : ℝ) +
        (if formulaComplexity (projFun (H.eval interpretation) π) = 1 then (1 : ℝ) else 0) := by
      have : (if formulaComplexity (projFun (H.eval interpretation) π) =
        1 then (1 : ℕ) else 0 : ℝ) =
          if formulaComplexity (projFun (H.eval interpretation) π) = 1 then (1 : ℝ) else 0 := by
        split_ifs <;> simp
      rw [← this]
      exact_mod_cast h46
    linarith
  have hexp_gates : expectPMF μ (fun π =>
      ((internalGates H).map fun g => if gateSubstEvent g π then (d + 2 : ℝ) else 0).sum) ≤
      (d + 2 : ℝ) * q ^ 2 *
        (((internalGates H).map fun g => (g.left.leafSize + g.right.leafSize : ℕ)).sum : ℝ) := by
    have aux : ∀ ls : List (InternalGate n),
        expectPMF μ (fun π => (ls.map fun g => if gateSubstEvent g π then (d + 2 : ℝ) else 0).sum) ≤
          (d + 2 : ℝ) * q ^ 2 *
            ((ls.map fun g => (g.left.leafSize + g.right.leafSize : ℕ)).sum : ℝ) := by
      intro ls
      induction ls with
      | nil =>
        simp
      | cons g ls ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        rw [expectPMF_add]
        have hhead : expectPMF μ (fun π => if gateSubstEvent g π then (d + 2 : ℝ) else 0) =
            (d + 2 : ℝ) * probPMF μ {π | gateSubstEvent g π} := by
          have : (fun π : Projection n m => if gateSubstEvent g π then (d + 2 : ℝ) else 0) =
              fun π => (d + 2 : ℝ) * (if π ∈ {π | gateSubstEvent g π} then (1 : ℝ) else 0) :=
            funext fun π => by by_cases h : gateSubstEvent g π <;> simp [h]
          rw [this, expectPMF_const_mul, expectPMF_indicator_eq_probPMF]
        have hcor := cor_shrinkage_to_two_literals hμ g
        have hamgm : Real.sqrt
            ((formulaComplexity (g.left.eval interpretation) : ℝ) *
              formulaComplexity (g.right.eval interpretation)) ≤
            (g.left.leafSize : ℝ) + g.right.leafSize := by
          have hLle : formulaComplexity (g.left.eval interpretation) ≤ g.left.leafSize :=
            formulaSize_le fun _ => rfl
          have hRle : formulaComplexity (g.right.eval interpretation) ≤ g.right.leafSize :=
            formulaSize_le fun _ => rfl
          have h1 := fact_am_gm
            (Nat.cast_nonneg (formulaComplexity (g.left.eval interpretation)))
            (Nat.cast_nonneg (formulaComplexity (g.right.eval interpretation)))
          have hLreal : (formulaComplexity (g.left.eval interpretation) : ℝ) ≤ g.left.leafSize := by
            exact_mod_cast hLle
          have hRreal : (formulaComplexity (g.right.eval interpretation) : ℝ) ≤
              g.right.leafSize := by
            exact_mod_cast hRle
          linarith
        have hterm : (d + 2 : ℝ) * probPMF μ {π | gateSubstEvent g π} ≤
            (d + 2 : ℝ) * q ^ 2 * ((g.left.leafSize : ℝ) + g.right.leafSize) := by
          calc (d + 2 : ℝ) * probPMF μ {π | gateSubstEvent g π}
              ≤ (d + 2 : ℝ) * (q ^ 2 * Real.sqrt
                  ((formulaComplexity (g.left.eval interpretation) : ℝ) *
                    formulaComplexity (g.right.eval interpretation))) :=
                mul_le_mul_of_nonneg_left hcor (by positivity)
            _ ≤ (d + 2 : ℝ) * (q ^ 2 * ((g.left.leafSize : ℝ) + g.right.leafSize)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hamgm (sq_nonneg q)) (by positivity)
            _ = (d + 2 : ℝ) * q ^ 2 * ((g.left.leafSize : ℝ) + g.right.leafSize) := by ring
        rw [hhead]
        linarith
    exact aux (internalGates H)
  have hanc :
      (((internalGates H).map fun g => (g.left.leafSize + g.right.leafSize : ℕ)).sum : ℝ) ≤
      (d : ℝ) * s := by
    have := sum_internalGates_leafSize_le H
    rw [hH_depth, hH_leaf] at this
    exact_mod_cast this
  have hsingle : expectPMF μ (fun π =>
      if formulaComplexity (projFun (H.eval interpretation) π) = 1 then (1 : ℝ) else 0) ≤
      q * Real.sqrt s := by
    have hind : (fun π : Projection n m =>
        if formulaComplexity (projFun (H.eval interpretation) π) = 1 then (1 : ℝ) else 0) =
        fun π => if π ∈ {π | formulaComplexity (projFun (H.eval interpretation) π) = 1} then (1 : ℝ)
          else 0 := rfl
    rw [hind, expectPMF_indicator_eq_probPMF]
    have h41 := lemma_shrinkage_to_single_literal (H.eval interpretation) hμ
    have hLs : formulaComplexity (H.eval interpretation) ≤ s :=
      (formulaSize_le fun _ => rfl).trans hH_leaf.le
    exact h41.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast hLs)) hq0)
  have hd_quad : (d + 2 : ℝ) * d ≤ 3 * (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd1
    · norm_num
    · have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      nlinarith
  calc expectPMF μ (fun π => (formulaComplexity (projFun (H.eval interpretation) π) : ℝ))
      ≤ expectPMF μ (fun π =>
          ((internalGates H).map fun g => if gateSubstEvent g π then (d + 2 : ℝ) else 0).sum +
          (if formulaComplexity (projFun (H.eval interpretation) π) = 1 then (1 : ℝ) else 0)) :=
        expectPMF_mono μ hpt
    _ = expectPMF μ (fun π =>
          ((internalGates H).map fun g => if gateSubstEvent g π then (d + 2 : ℝ) else 0).sum) +
        expectPMF μ (fun π =>
          if formulaComplexity (projFun (H.eval interpretation) π) = 1 then (1 : ℝ) else 0) :=
        expectPMF_add μ _ _
    _ ≤ (d + 2 : ℝ) * q ^ 2 * ((d : ℝ) * s) + q * Real.sqrt s := by
        have : (d + 2 : ℝ) * q ^ 2 *
            (((internalGates H).map fun g => (g.left.leafSize + g.right.leafSize : ℕ)).sum : ℝ) ≤
            (d + 2 : ℝ) * q ^ 2 * ((d : ℝ) * s) :=
          mul_le_mul_of_nonneg_left hanc (by positivity)
        linarith
    _ = q ^ 2 * ((d + 2 : ℝ) * d) * s + q * Real.sqrt s := by ring
    _ ≤ q ^ 2 * (3 * (d : ℝ) ^ 2) * s + 3 * (q * Real.sqrt s) := by
        have : 0 ≤ q ^ 2 * (s : ℝ) := by positivity
        have : 0 ≤ q * Real.sqrt s := by positivity
        nlinarith
    _ = 3 * (q ^ 2 * (d : ℝ) ^ 2 * s + q * Real.sqrt s) := by ring

/-- Subpolynomial exponent $\varepsilon_C(s) = C / \sqrt{\log_2 s}$ for $s \ge 2$ (and `0` for
$s \le 1$, avoiding division by zero when $\log_2 s = 0$). -/
@[expose] noncomputable def balanceExp (C : ℝ) (s : ℕ) : ℝ :=
  if s ≤ 1 then 0 else C / Real.sqrt (Real.logb 2 s)

theorem balanceExp_of_le_one (C : ℝ) {s : ℕ} (hs : s ≤ 1) : balanceExp C s = 0 := by
  simp [balanceExp, hs]

theorem balanceExp_of_two_le (C : ℝ) {s : ℕ} (hs : 2 ≤ s) :
    balanceExp C s = C / Real.sqrt (Real.logb 2 s) := by
  have hnot : ¬ s ≤ 1 := by omega
  simp [balanceExp, hnot]

/-- **Corollary 3.8** (`cor:shrinkage-without-depth-fixing`, `v019a007.tex:716-734`):
for every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ with formula complexity $s = L(f)$ and
every $q$-fixing projection $\boldsymbol{\pi}$,
$\mathbb{E}[L(f|_{\boldsymbol{\pi}})] \le q^2 \cdot s^{1 + \varepsilon_{21}(s)} + q \cdot s^{1/2 +
\varepsilon_{21}(s)}$,
where $\varepsilon_{21}(s) = 21 / \sqrt{\log_2 s}$ for $s \ge 2$ and $0$ for $s \le 1$. -/
theorem cor_shrinkage_without_depth_fixing {n m : ℕ} (f : BoolFun n) {s : ℕ}
    (hs : formulaComplexity f = s) {q : ℝ} {μ : PMF (Projection n m)}
    (hμ : IsFixingProjection q μ) :
    expectPMF μ (fun π => (formulaComplexity (projFun f π) : ℝ)) ≤
      q ^ 2 * (s : ℝ) ^ (1 + balanceExp 21 s) + q * (s : ℝ) ^ (1 / 2 + balanceExp 21 s) := by
  classical
  have hq0 : 0 ≤ q := hμ.nonneg
  by_cases hs1 : s ≤ 1
  · simp only [balanceExp, hs1, ↓reduceIte, add_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs1 with rfl | rfl
    · have hf_const : IsConstant f := formulaComplexity_eq_zero_iff.mp hs
      have hzero : ∀ π : Projection n m, (formulaComplexity (projFun f π) : ℝ) = 0 := by
        intro π
        obtain ⟨b, hb⟩ := hf_const
        have : IsConstant (projFun f π) := ⟨b, fun y => hb _⟩
        simp [formulaComplexity_eq_zero_iff.mpr this]
      simp [hzero]
    · have hle_ind : ∀ π : Projection n m,
          (formulaComplexity (projFun f π) : ℝ) ≤
            if π ∈ {π | formulaComplexity (projFun f π) = 1} then 1 else 0 := by
        intro π
        have hle1 : formulaComplexity (projFun f π) ≤ 1 :=
          (formulaComplexity_projFun_le f π).trans hs.le
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · simp [h0]
        · simp [h1]
      calc expectPMF μ (fun π => (formulaComplexity (projFun f π) : ℝ))
          ≤ expectPMF μ (fun π =>
              if π ∈ {π | formulaComplexity (projFun f π) = 1} then (1 : ℝ) else 0) :=
            expectPMF_mono μ hle_ind
        _ = probPMF μ {π | formulaComplexity (projFun f π) = 1} :=
            expectPMF_indicator_eq_probPMF μ _
        _ ≤ q * Real.sqrt (formulaComplexity f) := lemma_shrinkage_to_single_literal f hμ
        _ = q := by rw [hs, Nat.cast_one, Real.sqrt_one, mul_one]
        _ ≤ q ^ 2 * ((1 : ℕ) : ℝ) ^ (1 : ℝ) + q * ((1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
            simp only [Nat.cast_one, Real.one_rpow, mul_one]
            nlinarith [sq_nonneg q]
  · have hs2 : 2 ≤ s := by omega
    have hs_pos : (0 : ℝ) < s := by positivity
    let L : ℝ := Real.logb 2 s
    have hL1 : 1 ≤ L := by
      have : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (s : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hs2)
      rwa [Real.logb_self_eq_one (by norm_num)] at this
    let x : ℝ := Real.sqrt L
    have hx1 : 1 ≤ x := by
      have := Real.sqrt_le_sqrt hL1
      rwa [Real.sqrt_one] at this
    have hx_pos : 0 < x := by linarith
    let α : ℝ := 1 / x
    have hα_pos : 0 < α := by positivity
    obtain ⟨F, hF_comp, hF_size⟩ := exists_computes_leafSize_eq f
    have hF_size' : F.leafSize = s := hF_size.trans hs
    obtain ⟨F', hF'_eval, hF'_depth, hF'_size⟩ := thm_size_depth_tradeoff s hα_pos F hF_size'
    have hF'_f : F'.eval interpretation = f := funext fun y => (hF'_eval y).trans (hF_comp y)
    have h36 := thm_shrinkage_fixing F' rfl rfl hμ
    rw [hF'_f] at h36
    have h2L : (2 : ℝ) ^ L = s := Real.rpow_logb (by norm_num) (by norm_num) hs_pos
    have hs_pow_eq : ∀ c : ℝ, (s : ℝ) ^ (c / x) = (2 : ℝ) ^ (c * x) := by
      intro c
      rw [← h2L, ← Real.rpow_mul (by norm_num)]
      congr 1
      have hx2 : x * x = L := Real.mul_self_sqrt (by linarith)
      calc L * (c / x) = (c * x) * x / x := by rw [← hx2]; ring
        _ = c * x := mul_div_cancel_right₀ (c * x) hx_pos.ne'
    have h9_le : (9 : ℝ) ≤ (2 : ℝ) ^ (4 * x) := by
      calc (9 : ℝ) ≤ 16 := by norm_num
        _ = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (4 * x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hL_le : L ≤ (2 : ℝ) ^ (4 * x) := by
      let m : ℕ := ⌊x⌋₊
      have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hx1)
      have hm_le_pow : m + 1 ≤ 2 ^ (2 * m) :=
        (by omega : m + 1 ≤ 2 * m).trans (2 * m).lt_two_pow_self.le
      have hx_le_22x : x ≤ (2 : ℝ) ^ (2 * x) := by
        calc x ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_floor_add_one x).le
          _ ≤ ((2 ^ (2 * m) : ℕ) : ℝ) := by exact_mod_cast hm_le_pow
          _ = (2 : ℝ) ^ (2 * (m : ℝ)) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
          _ ≤ (2 : ℝ) ^ (2 * x) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by linarith [Nat.floor_le hx_pos.le])
      calc L = x ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ ≤ ((2 : ℝ) ^ (2 * x)) ^ 2 := sq_le_sq' (by linarith) hx_le_22x
        _ = ((2 : ℝ) ^ (2 * x)) ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ = (2 : ℝ) ^ (4 * x) := by rw [← Real.rpow_mul (by norm_num)]; ring_nf
    have hd'_le : (F'.depthWith binaryCost : ℝ) ≤ (s : ℝ) ^ (9 / x) := by
      have h1divα : 1 / α = x := one_div_one_div x
      rw [h1divα] at hF'_depth
      calc (F'.depthWith binaryCost : ℝ)
          ≤ 9 * (2 : ℝ) ^ x * L := hF'_depth
        _ ≤ (2 : ℝ) ^ (4 * x) * (2 : ℝ) ^ x * (2 : ℝ) ^ (4 * x) := by
            have h1 : 9 * (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (4 * x) * (2 : ℝ) ^ x :=
              mul_le_mul_of_nonneg_right h9_le (by positivity)
            exact mul_le_mul h1 hL_le (by linarith) (by positivity)
        _ = (2 : ℝ) ^ (9 * x) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; ring
        _ = (s : ℝ) ^ (9 / x) := (hs_pow_eq 9).symm
    have h3_le : (3 : ℝ) ≤ (s : ℝ) ^ (2 / x) := by
      rw [hs_pow_eq 2]
      calc (3 : ℝ) ≤ 4 := by norm_num
        _ = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hterm1 : 3 * (q ^ 2 * (F'.depthWith binaryCost : ℝ) ^ 2 * F'.leafSize) ≤
        q ^ 2 * (s : ℝ) ^ (1 + 21 / x) := by
      have hd'_sq : (F'.depthWith binaryCost : ℝ) ^ 2 ≤ (s : ℝ) ^ (18 / x) := by
        have hnn_rhs : (0 : ℝ) ≤ (s : ℝ) ^ (9 / x) := by positivity
        have hnn_lhs : (0 : ℝ) ≤ (F'.depthWith binaryCost : ℝ) := Nat.cast_nonneg _
        calc (F'.depthWith binaryCost : ℝ) ^ 2
            ≤ ((s : ℝ) ^ (9 / x)) ^ 2 := sq_le_sq' (by linarith) hd'_le
          _ = ((s : ℝ) ^ (9 / x)) ^ (2 : ℝ) := (Real.rpow_two _).symm
          _ = (s : ℝ) ^ (18 / x) := by rw [← Real.rpow_mul hs_pos.le]; congr 1; ring
      have hprod : 3 * (F'.depthWith binaryCost : ℝ) ^ 2 * F'.leafSize ≤
          (s : ℝ) ^ (2 / x) * (s : ℝ) ^ (18 / x) * (s : ℝ) ^ (1 + 1 / x) := by
        have hm1 : 3 * (F'.depthWith binaryCost : ℝ) ^ 2 ≤
            (s : ℝ) ^ (2 / x) * (s : ℝ) ^ (18 / x) :=
          mul_le_mul h3_le hd'_sq (by positivity) (by positivity)
        exact mul_le_mul hm1 hF'_size (Nat.cast_nonneg _) (by positivity)
      have hexp_sum : (s : ℝ) ^ (2 / x) * (s : ℝ) ^ (18 / x) * (s : ℝ) ^ (1 + 1 / x) =
          (s : ℝ) ^ (1 + 21 / x) := by
        rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
        congr 1; ring
      calc 3 * (q ^ 2 * (F'.depthWith binaryCost : ℝ) ^ 2 * F'.leafSize)
          = q ^ 2 * (3 * (F'.depthWith binaryCost : ℝ) ^ 2 * F'.leafSize) := by ring
        _ ≤ q ^ 2 * ((s : ℝ) ^ (2 / x) * (s : ℝ) ^ (18 / x) * (s : ℝ) ^ (1 + 1 / x)) :=
            mul_le_mul_of_nonneg_left hprod (sq_nonneg q)
        _ = q ^ 2 * (s : ℝ) ^ (1 + 21 / x) := by rw [hexp_sum]
    have hterm2 : 3 * (q * Real.sqrt F'.leafSize) ≤ q * (s : ℝ) ^ (1 / 2 + 21 / x) := by
      have hsqrt_size : Real.sqrt F'.leafSize ≤ (s : ℝ) ^ ((1 + 1 / x) / 2) := by
        rw [Real.sqrt_eq_rpow]
        calc (F'.leafSize : ℝ) ^ (1 / 2 : ℝ)
            ≤ ((s : ℝ) ^ (1 + 1 / x)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hF'_size (by norm_num)
          _ = (s : ℝ) ^ ((1 + 1 / x) / 2) := by rw [← Real.rpow_mul hs_pos.le]; congr 1; ring
      have hprod2 : 3 * Real.sqrt F'.leafSize ≤ (s : ℝ) ^ (1 / 2 + 21 / x) := by
        calc 3 * Real.sqrt F'.leafSize
            ≤ (s : ℝ) ^ (2 / x) * (s : ℝ) ^ ((1 + 1 / x) / 2) :=
              mul_le_mul h3_le hsqrt_size (Real.sqrt_nonneg _) (by positivity)
          _ = (s : ℝ) ^ (1 / 2 + 5 / (2 * x)) := by
              rw [← Real.rpow_add hs_pos]
              congr 1; ring
          _ ≤ (s : ℝ) ^ (1 / 2 + 21 / x) := by
              refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ s)) ?_
              have : 5 / (2 * x) ≤ 21 / x := by
                rw [div_le_div_iff₀ (by positivity) hx_pos]
                linarith
              linarith
      calc 3 * (q * Real.sqrt F'.leafSize)
          = q * (3 * Real.sqrt F'.leafSize) := by ring
        _ ≤ q * (s : ℝ) ^ (1 / 2 + 21 / x) := mul_le_mul_of_nonneg_left hprod2 hq0
    have hbe : balanceExp 21 s = 21 / x := by simp [balanceExp, hs1, x, L]
    rw [hbe]
    linarith

end Papers.arxiv_2012_02210
