module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Lemonnier, John van de Wetering,
   Aleks Kissinger, "Hypergraph Simplification: Linking the Path-sum Approach to the
   ZH-calculus", arXiv:2003.13564, https://arxiv.org/abs/2003.13564, DOI:
   https://doi.org/10.4204/EPTCS.340.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2003_13564.BoolPoly
public import Papers.arxiv_2003_13564.ZHDiagram
public import Papers.arxiv_2003_13564.HypergraphNormalForm
public import Papers.arxiv_2003_13564.PathSum
public import Papers.arxiv_2003_13564.Bijection
public import Papers.arxiv_2003_13564.GraphOps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier Hyper-Pivot, Case Hyper-Pivot, and Helper Lemmas

This module formalizes Section 4.2 (`thm:fhp`), Section 4.3 (`s:case`), Appendix A
(`lem:fhp-helper`), and Appendix C (`sec:case-rule`, `lem:case-helper`) of Lemonnier,
van de Wetering, and Kissinger,
*"Hypergraph Simplification: Linking the Path-sum Approach to the ZH-calculus"*
(`arXiv:2003.13564`, EPTCS 340.10).

## Main definitions

* `Papers.arxiv_2003_13564.fhpLHS`, `Papers.arxiv_2003_13564.fhpRHS`:
  LHS and RHS ZH-diagrams of the Fourier hyper-pivot rule (Theorem 4.7, `thm:fhp`).
* `Papers.arxiv_2003_13564.fhpHelperLHS`, `Papers.arxiv_2003_13564.fhpHelperRHS`:
  LHS and RHS ZH-diagrams of the inductive helper lemma (Lemma A.1, `lem:fhp-helper`).
* `Papers.arxiv_2003_13564.caseHelperLHS`, `Papers.arxiv_2003_13564.caseHelperRHS`:
  LHS and RHS ZH-diagrams of the NOT-cancellation helper lemma (Lemma C.1, `lem:case-helper`).
* `Papers.arxiv_2003_13564.caseHyperPivotLHS`, `Papers.arxiv_2003_13564.caseHyperPivotRHS`:
  LHS and RHS ZH-diagrams of the Case hyper-pivot rule (Theorem 4.13, `s:case`).

## Main results

* `Papers.arxiv_2003_13564.fhp_helper_single_bit`, `Papers.arxiv_2003_13564.lem_fhp_helper`:
  Equation `eq:fhp-helper` and Lemma A.1 (`lem:fhp-helper`), proved by induction on `m`.
* `Papers.arxiv_2003_13564.thm_fourier_hyper_pivot`,
  `Papers.arxiv_2003_13564.thm_fourier_hyper_pivot_complex`,
  `Papers.arxiv_2003_13564.fhp_corresponds_hh`:
  Theorem 4.7 (`thm:fhp`, exponential and nonzero complex forms) and correspondence with `[HH]`.
* `Papers.arxiv_2003_13564.lem_case_helper`,
  `Papers.arxiv_2003_13564.case_step5_not_decompose`:
  Lemma C.1 (`lem:case-helper`) and the Appendix C final NOT-gate decomposition step.
* `Papers.arxiv_2003_13564.thm_case_hyper_pivot`,
  `Papers.arxiv_2003_13564.thm_case_hyper_pivot_complex`:
  Theorem 4.13 (Case hyper-pivot, exponential and nonzero complex forms).
-/

public section

namespace Papers.arxiv_2003_13564

open Cslib Finset BigOperators Matrix

/-! ### Helper: Union of Spider Groups Selected by a Bitstring -/

/-- The union of all groups `groups i` for which `b i = true`. -/
@[expose] def selectedUnion {k n : ℕ} (groups : Fin n → Finset (Fin k)) (b : BitString n) :
    Finset (Fin k) :=
  (Finset.univ.filter fun i : Fin n ↦ b i = true).biUnion groups

theorem monomialBool_selectedUnion {k n : ℕ} (groups : Fin n → Finset (Fin k)) (b : BitString n)
    (x : BitString k) :
    monomialBool (selectedUnion groups b) x =
      decide (∀ i : Fin n, b i = true → monomialBool (groups i) x = true) := by
  simp only [monomialBool_eq_decide, selectedUnion, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, decide_eq_true_eq]
  apply decide_eq_decide.mpr
  constructor
  · intro hall i hbi s hs
    exact hall s ⟨i, hbi, hs⟩
  · rintro hall s ⟨i, hbi, hs⟩
    exact hall i hbi s hs

/-! ### Lemma A.1 (`lem:fhp-helper`, `main.tex:1143-1167`) -/

/-- Equation `eq:fhp-helper` (`main.tex:1155-1160`): for any Boolean `b`, a Z-spider connected to an
$a$-labelled H-box by both a direct wire and a `b`-disconnect-box wire equals a single direct wire.
Proved by checking both `b = false` and `b = true` (using `lem:sv`). -/
theorem fhp_helper_single_bit (m : ℕ) (a : ℂ) (b : Bool) (r : Bool) (other : BitString m) :
    (∑ u : Bool,
      disconnectBoxMatrix b (fun _ ↦ u) (fun _ ↦ r) *
      (if r = true ∧ u = true ∧ ∀ i : Fin m, other i = true then a else 1)) =
    (if r = true ∧ ∀ i : Fin m, other i = true then a else 1) := by
  cases b with
  | false =>
    simp only [disconnectBoxMatrix_false, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
      one_mul, zero_mul, add_zero, true_and]
  | true =>
    simp only [disconnectBoxMatrix_true, Fintype.sum_bool]
    cases r <;> simp

/-- Left-hand side ZH-diagram of Lemma A.1 (`lem:fhp-helper`, `main.tex:1146`):
for each $\mathbf{b} \in \mathbb{B}^m_*$, the $\chi(\lambda, \mathbf{b})$ H-box is connected to
the `n` top spiders via `m` wires passing through disconnect boxes `b_1, ..., b_m` (plus the
`m` bottom spiders `i` with `b_i = true`). -/
@[expose] noncomputable def fhpHelperLHS (n m : ℕ) (a : ℂ) : ZHDiagram (n + m) 0 where
  numWires := n + m
  inWire := id
  outWire := Fin.elim0
  nodes :=
    (nonzeroBitStrings m).toList.map fun b ↦
      ZHNode.hBox (ZHDiagram.chiComplex a b) (
        ((List.finRange m).filter (fun i ↦ b i)).flatMap (fun _ ↦
          (List.finRange n).map (Fin.castAdd m)) ++
        ((List.finRange m).filter (fun i ↦ b i)).map (Fin.natAdd n))

/-- Right-hand side ZH-diagram of Lemma A.1 (`lem:fhp-helper`, `main.tex:1146`):
for each $\mathbf{b} \in \mathbb{B}^m_*$, the $\chi(\lambda, \mathbf{b})$ H-box is connected
directly once to each of the `n` top spiders (without disconnect boxes) and to the bottom spiders
`i` with `b_i = true`. -/
@[expose] noncomputable def fhpHelperRHS (n m : ℕ) (a : ℂ) : ZHDiagram (n + m) 0 where
  numWires := n + m
  inWire := id
  outWire := Fin.elim0
  nodes :=
    (nonzeroBitStrings m).toList.map fun b ↦
      ZHNode.hBox (ZHDiagram.chiComplex a b) (
        (List.finRange n).map (Fin.castAdd m) ++
        ((List.finRange m).filter (fun i ↦ b i)).map (Fin.natAdd n))

/-- Inductive core of Lemma A.1 (`main.tex:1148-1167`): for any nonzero bitstring
$\mathbf{b} \in \mathbb{B}^m_*$, checking all top spiders `r_j` once for every `i` with `b i = true`
is equivalent to checking each `r_j` once. Proved by induction on `m`. -/
private theorem fhp_helper_inductive_step (n : ℕ) :
    ∀ (m : ℕ) (b : BitString m), b ∈ nonzeroBitStrings m →
      ∀ (top : BitString n),
        (∀ i : Fin m, b i = true → ∀ j : Fin n, top j = true) ↔
        (∀ j : Fin n, top j = true)
  | 0, b, hb, _ => by
    rw [mem_nonzeroBitStrings_iff] at hb
    rcases hb with ⟨i, _⟩
    exact Fin.elim0 i
  | m + 1, b, hb, top => by
    -- Expand the `(m + 1)`-st bit `b (Fin.last m)` and apply induction hypothesis to `Fin.init b`.
    by_cases hlast : b (Fin.last m) = true
    · constructor
      · intro hall j; exact hall (Fin.last m) hlast j
      · intro htop _ _ j; exact htop j
    · have hinit : Fin.init b ∈ nonzeroBitStrings m := by
        rw [mem_nonzeroBitStrings_iff] at hb ⊢
        rcases hb with ⟨i, hi⟩
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i hi
        · intro h; exact absurd h hlast
        · intro h; exact ⟨i', by simpa [Fin.init] using h⟩
      have ih := fhp_helper_inductive_step n m (Fin.init b) hinit top
      constructor
      · intro hall
        exact ih.mp fun i' hi' j ↦ hall i'.castSucc (by simpa [Fin.init] using hi') j
      · intro htop _ _ j; exact htop j

/-- Lemma A.1 (`lem:fhp-helper`, `main.tex:1143-1167`):
for all `n, m : ℕ` and any complex label `a : ℂ`, redundant `b_i`-disconnected wires from the
top spiders to each $\chi(a, \mathbf{b})$ H-box collapse to a single direct wire. -/
theorem lem_fhp_helper (n m : ℕ) (a : ℂ) :
    (fhpHelperLHS n m a).eval = (fhpHelperRHS n m a).eval := by
  classical
  ext y x
  dsimp only [fhpHelperLHS, fhpHelperRHS]
  rw [ZHDiagram.eval_apply, ZHDiagram.eval_apply]
  have hcond : ∀ assign : BitString (n + m),
      ((∀ i : Fin (n + m), assign i = x i) ∧ (∀ j : Fin 0, assign (Fin.elim0 j) = y j)) ↔
      assign = x := fun assign ↦ by simp [funext_iff]
  simp_rw [id_eq, hcond]
  rw [Finset.sum_ite_eq' Finset.univ x, Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ↓reduceIte, List.map_map]
  congr 1
  refine List.map_congr_left fun b hb ↦ ?_
  have hb_mem : b ∈ nonzeroBitStrings m := Finset.mem_toList.mp hb
  simp only [Function.comp_apply, ZHNode.weight_hBox]
  have hiff :
      (∀ u ∈ ((List.finRange m).filter (fun i ↦ b i)).flatMap
          (fun _ ↦ (List.finRange n).map (Fin.castAdd m)) ++
          ((List.finRange m).filter (fun i ↦ b i)).map (Fin.natAdd n), x u = true) ↔
      (∀ u ∈ (List.finRange n).map (Fin.castAdd m) ++
          ((List.finRange m).filter (fun i ↦ b i)).map (Fin.natAdd n), x u = true) := by
    simp only [List.mem_append, or_imp, forall_and]
    refine and_congr ?_ Iff.rfl
    have hcore := fhp_helper_inductive_step n m b hb_mem (fun j ↦ x (Fin.castAdd m j))
    constructor
    · intro h u hu
      rcases List.mem_map.mp hu with ⟨j, _, rfl⟩
      exact hcore.mp (fun i hi j' ↦ h _ (List.mem_flatMap.mpr
        ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩,
          List.mem_map.mpr ⟨j', List.mem_finRange j', rfl⟩⟩)) j
    · intro h u hu
      rcases List.mem_flatMap.mp hu with ⟨_, _, hu'⟩
      exact h u hu'
  rw [if_congr hiff rfl rfl]

/-! ### Theorem 4.7 (`thm:fhp`, `main.tex:881-886` & Appendix A `main.tex:1100-1141`):
Fourier Hyper-Pivot -/

/-- Left-hand side ZH-diagram of the Fourier hyper-pivot rule (Theorem 4.7, `thm:fhp`):
two internal spiders $y_0, y_1$ joined by an unlabeled H-box $(-1)$, `n` left unlabeled H-boxes
connecting $y_0$ to `leftGroups i`, and `m` right H-boxes with labels `labels j` connecting $y_1$
to `rightGroups j`. -/
@[expose] noncomputable def fhpLHS (k n m : ℕ) (leftGroups : Fin n → Finset (Fin k))
    (rightGroups : Fin m → Finset (Fin k)) (labels : Fin m → ℂ) : ZHDiagram k 0 where
  numWires := k + 2
  inWire := Fin.castAdd 2
  outWire := Fin.elim0
  nodes :=
    ZHNode.hBox (-1) [⟨k, by omega⟩, ⟨k + 1, by omega⟩] ::
    ((List.finRange n).map fun i ↦
      ZHNode.hBox (-1) (⟨k, by omega⟩ :: (leftGroups i).toList.map (Fin.castAdd 2))) ++
    ((List.finRange m).map fun j ↦
      ZHNode.hBox (labels j) (⟨k + 1, by omega⟩ :: (rightGroups j).toList.map (Fin.castAdd 2)))

/-- Right-hand side ZH-diagram of the Fourier hyper-pivot rule (Theorem 4.7, `thm:fhp`):
scalar `2`, and for each `j : Fin m` and each non-zero bitstring $\mathbf{b} \in \mathbb{B}^n_*$,
an H-box with label `chiLabels j b` connected to `rightGroups j ∪ selectedUnion leftGroups b`. -/
@[expose] noncomputable def fhpRHS (k n m : ℕ) (leftGroups : Fin n → Finset (Fin k))
    (rightGroups : Fin m → Finset (Fin k)) (chiLabels : Fin m → BitString n → ℂ) :
    ZHDiagram k 0 where
  numWires := k
  inWire := id
  outWire := Fin.elim0
  nodes :=
    ZHNode.hBox 2 [] ::
    ((List.finRange m).flatMap fun j ↦
      (nonzeroBitStrings n).toList.map fun b ↦
        ZHNode.hBox (chiLabels j b) (rightGroups j ∪ selectedUnion leftGroups b).toList)

/-- Common LHS evaluation formula for `fhpLHS`. -/
private theorem eval_fhpLHS (k n m : ℕ) (leftGroups : Fin n → Finset (Fin k))
    (rightGroups : Fin m → Finset (Fin k)) (labels : Fin m → ℂ)
    (y : BitString 0) (x : BitString k) :
    (fhpLHS k n m leftGroups rightGroups labels).eval y x =
      2 * ∏ j : Fin m,
        powBit (labels j)
          (monomialBool (rightGroups j) x &&
            BoolPoly.boolXorFin fun i ↦ monomialBool (leftGroups i) x) := by
  classical
  dsimp only [fhpLHS]
  rw [ZHDiagram.eval_apply]
  let eqv : BitString (k + 2) ≃ BitString k × (Bool × Bool) :=
    { toFun := fun a ↦ (fun i ↦ a (Fin.castAdd 2 i), (a ⟨k, by omega⟩, a ⟨k + 1, by omega⟩))
      invFun := fun p ↦ fun w ↦
        if h1 : w.val < k then p.1 ⟨w.val, h1⟩
        else if w.val = k then p.2.1
        else p.2.2
      left_inv := fun a ↦ by
        funext w
        dsimp only
        by_cases h1 : w.val < k
        · simp only [h1, ↓reduceDIte, Fin.castAdd_mk, Fin.eta]
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : w.val = k
          · simp only [h2, ↓reduceIte]
            congr 1; ext; exact h2.symm
          · simp only [h2, ↓reduceIte]
            congr 1; ext; dsimp; omega
      right_inv := fun ⟨g, ⟨b0, b1⟩⟩ ↦ by
        ext i
        · simp [i.isLt]
        · simp
        · simp }
  rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
  have hcondL : ∀ (g : BitString k) (b : Bool × Bool),
      ((∀ i : Fin k, eqv.symm (g, b) (Fin.castAdd 2 i) = x i) ∧
       (∀ j : Fin 0, eqv.symm (g, b) (Fin.elim0 j) = y j)) ↔ g = x := fun g b ↦ by
    simp [eqv, funext_iff]
  simp_rw [hcondL]
  rw [Finset.sum_comm]
  have hcoll : ∀ b : Bool × Bool,
      (∑ g : BitString k,
        if g = x then
          ((ZHNode.hBox (-1) [⟨k, by omega⟩, ⟨k + 1, by omega⟩] ::
            ((List.finRange n).map fun i ↦
              ZHNode.hBox (-1) (⟨k, by omega⟩ :: (leftGroups i).toList.map (Fin.castAdd 2))) ++
            ((List.finRange m).map fun j ↦
              ZHNode.hBox (labels j)
                (⟨k + 1, by omega⟩ :: (rightGroups j).toList.map (Fin.castAdd 2)))).map
            fun v ↦ v.weight (eqv.symm (g, b))).prod
        else 0) =
      negOneBit (b.1 && b.2) *
      (∏ i : Fin n, negOneBit (b.1 && monomialBool (leftGroups i) x)) *
      (∏ j : Fin m, powBit (labels j) (b.2 && monomialBool (rightGroups j) x)) := by
    intro ⟨y0, y1⟩
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp only [Finset.mem_univ, ↓reduceIte, List.map_cons, List.prod_cons, List.map_append,
      List.prod_append, prod_list_hbox_weight, prod_map_finRange]
    congr 1
    · congr 1
      · simp only [ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, eqv, Equiv.coe_fn_symm_mk, lt_self_iff_false, ↓reduceDIte,
          show ¬(k + 1 < k) by omega, Nat.add_eq_left, one_ne_zero, ↓reduceIte]
        cases y0 <;> cases y1 <;> simp
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hiff : (∀ u ∈ ⟨k, by omega⟩ :: (leftGroups i).toList.map (Fin.castAdd 2),
            eqv.symm (x, (y0, y1)) u = true) ↔
            (y0 && monomialBool (leftGroups i) x) = true := by
          simp [eqv, monomialBool_eq_true_iff]
        rw [if_congr hiff rfl rfl]
        cases y0 && monomialBool (leftGroups i) x <;> simp
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hiff : (∀ u ∈ ⟨k + 1, by omega⟩ :: (rightGroups j).toList.map (Fin.castAdd 2),
          eqv.symm (x, (y0, y1)) u = true) ↔
          (y1 && monomialBool (rightGroups j) x) = true := by
        simp [eqv, monomialBool_eq_true_iff]
      rw [if_congr hiff rfl rfl]
      cases y1 && monomialBool (rightGroups j) x <;> simp
  simp_rw [hcoll, Fintype.sum_prod_type]
  set qL := BoolPoly.boolXorFin fun i ↦ monomialBool (leftGroups i) x
  have hpL : ∀ y0 : Bool,
      (∏ i : Fin n, negOneBit (y0 && monomialBool (leftGroups i) x)) = negOneBit (qL && y0) := by
    intro y0
    have h1 : (∏ i : Fin n, negOneBit (y0 && monomialBool (leftGroups i) x)) =
        ∏ i : Fin n, negOneBit (monomialBool (leftGroups i) x && y0) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [Bool.and_comm]
    rw [h1]
    exact prod_negOneBit_and_fin (fun i ↦ monomialBool (leftGroups i) x) y0
  simp_rw [hpL]
  rw [Finset.sum_comm]
  have hinner : ∀ y1 : Bool,
      (∑ y0 : Bool, negOneBit (y0 && y1) * negOneBit (qL && y0) *
        ∏ j : Fin m, powBit (labels j) (y1 && monomialBool (rightGroups j) x)) =
      if y1 = qL then
        2 * ∏ j : Fin m, powBit (labels j) (monomialBool (rightGroups j) x && qL)
      else 0 := by
    intro y1
    rw [Fintype.sum_bool]
    cases y1 <;> cases qL <;> simp <;> ring
  simp_rw [hinner, Fintype.sum_bool]
  cases qL <;> simp

/-- Common RHS evaluation formula for `fhpRHS`. -/
private theorem eval_fhpRHS (k n m : ℕ) (leftGroups : Fin n → Finset (Fin k))
    (rightGroups : Fin m → Finset (Fin k)) (chiLabels : Fin m → BitString n → ℂ)
    (y : BitString 0) (x : BitString k) :
    (fhpRHS k n m leftGroups rightGroups chiLabels).eval y x =
      2 * ∏ j : Fin m, ∏ b ∈ nonzeroBitStrings n,
        powBit (chiLabels j b)
          (monomialBool (rightGroups j) x &&
            decide (∀ i : Fin n, b i = true → monomialBool (leftGroups i) x = true)) := by
  classical
  dsimp only [fhpRHS]
  rw [ZHDiagram.eval_apply]
  have hcond : ∀ g : BitString k,
      ((∀ i : Fin k, g i = x i) ∧ (∀ j : Fin 0, g (Fin.elim0 j) = y j)) ↔ g = x := fun g ↦ by
    simp [funext_iff]
  simp only [id_eq]
  simp_rw [hcond]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ↓reduceIte, List.map_cons, List.prod_cons]
  have hsc : (ZHNode.hBox 2 []).weight x = 2 := by simp [ZHNode.weight_hBox]
  rw [hsc]
  congr 1
  have hflat : ∀ l : List (Fin m),
      ((l.flatMap fun j ↦
          (nonzeroBitStrings n).toList.map fun b ↦
            ZHNode.hBox (chiLabels j b) (rightGroups j ∪ selectedUnion leftGroups b).toList).map
        fun v ↦ v.weight x).prod =
      (l.map fun j ↦
        ∏ b ∈ nonzeroBitStrings n,
          powBit (chiLabels j b)
            (monomialBool (rightGroups j) x &&
              decide (∀ i : Fin n, b i = true → monomialBool (leftGroups i) x = true))).prod := by
    intro l
    induction l with
    | nil => simp
    | cons j t ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
        List.prod_cons, List.map_map]
      congr 1
      have hnd : (nonzeroBitStrings n).toList.Nodup := Finset.nodup_toList _
      rw [← List.prod_toFinset _ hnd, Finset.toList_toFinset]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      simp only [Function.comp_apply, ZHNode.weight_hBox]
      have hiff :
          (∀ u ∈ (rightGroups j ∪ selectedUnion leftGroups b).toList, x u = true) ↔
          (monomialBool (rightGroups j) x &&
            decide (∀ i : Fin n, b i = true → monomialBool (leftGroups i) x = true)) = true := by
        rw [← monomialBool_selectedUnion]
        have h1 : (∀ u ∈ (rightGroups j ∪ selectedUnion leftGroups b).toList, x u = true) ↔
            monomialBool (rightGroups j ∪ selectedUnion leftGroups b) x = true := by
          simp [monomialBool_eq_true_iff]
        rw [h1, monomialBool_union]
      rw [if_congr hiff rfl rfl]
      cases monomialBool (rightGroups j) x &&
          decide (∀ i : Fin n, b i = true → monomialBool (leftGroups i) x = true) <;> simp
  rw [hflat, prod_map_finRange]

/-- Theorem 4.7 (`thm:fhp`, Fourier hyper-pivot, `main.tex:881-886`):
the Fourier hyper-pivot rule holds for any real phases $\alpha_1, \dots, \alpha_m \in \mathbb{R}$
and any boundary spider groups `leftGroups` and `rightGroups`. -/
theorem thm_fourier_hyper_pivot (k n m : ℕ) (leftGroups : Fin n → Finset (Fin k))
    (rightGroups : Fin m → Finset (Fin k)) (α : Fin m → ℝ) :
    (fhpLHS k n m leftGroups rightGroups (fun j ↦ Complex.exp (Complex.I * α j))).eval =
      (fhpRHS k n m leftGroups rightGroups (fun j b ↦ ZHDiagram.chiExp (α j) b)).eval := by
  ext y x
  rw [eval_fhpLHS, eval_fhpRHS]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases hR : monomialBool (rightGroups j) x with
  | false =>
    simp only [Bool.false_and, powBit_false]
    symm
    exact Finset.prod_eq_one fun b _ ↦ rfl
  | true =>
    simp only [Bool.true_and]
    have hL : powBit (Complex.exp (Complex.I * α j))
        (BoolPoly.boolXorFin fun i ↦ monomialBool (leftGroups i) x) =
        Complex.exp (Complex.I * (α j * (bitToInt (BoolPoly.boolXorFin fun i ↦
          monomialBool (leftGroups i) x) : ℂ))) := by
      cases BoolPoly.boolXorFin fun i ↦ monomialBool (leftGroups i) x <;> simp
    rw [hL, bitToInt_boolXorFin_eq_sum_bitStrings]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hprod : (∏ i : Fin n, if b i = true then
          (bitToInt (monomialBool (leftGroups i) x) : ℂ) else 1) =
        if ∀ i : Fin n, b i = true → monomialBool (leftGroups i) x = true then 1 else 0 := by
      split_ifs with h
      · exact Finset.prod_eq_one fun i _ ↦ by
          by_cases hb : b i = true
          · simp [hb, h i hb]
          · simp [hb]
      · push Not at h
        rcases h with ⟨i, hbi, hmi⟩
        have hmf : monomialBool (leftGroups i) x = false := Bool.eq_false_iff.mpr hmi
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hbi, hmf])
    rw [hprod]
    split_ifs with h
    · have hd : decide (∀ i : Fin n, b i = true → monomialBool (leftGroups i) x = true) = true :=
        decide_eq_true h
      rw [hd, powBit_true, ZHDiagram.chiExp_eq_exp]
      congr 1; push_cast; ring
    · have hd : decide (∀ i : Fin n, b i = true → monomialBool (leftGroups i) x = true) = false :=
        decide_eq_false h
      rw [hd, powBit_false]
      simp

/-- Appendix A generalization of Theorem 4.7 (`main.tex:1100-1102`):
the Fourier hyper-pivot rule holds for regular H-boxes with any nonzero complex labels
$\lambda_1, \dots, \lambda_m \in \mathbb{C}^\times$. -/
theorem thm_fourier_hyper_pivot_complex (k n m : ℕ) (leftGroups : Fin n → Finset (Fin k))
    (rightGroups : Fin m → Finset (Fin k)) (lam : Fin m → ℂ) (hlam : ∀ j, lam j ≠ 0) :
    (fhpLHS k n m leftGroups rightGroups lam).eval =
      (fhpRHS k n m leftGroups rightGroups (fun j b ↦ ZHDiagram.chiComplex (lam j) b)).eval := by
  ext y x
  rw [eval_fhpLHS, eval_fhpRHS]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases hR : monomialBool (rightGroups j) x with
  | false =>
    simp only [Bool.false_and, powBit_false]
    symm
    exact Finset.prod_eq_one fun b _ ↦ rfl
  | true =>
    simp only [Bool.true_and]
    have hL : powBit (lam j) (BoolPoly.boolXorFin fun i ↦ monomialBool (leftGroups i) x) =
        (lam j) ^ bitToInt (BoolPoly.boolXorFin fun i ↦ monomialBool (leftGroups i) x) := by
      cases BoolPoly.boolXorFin fun i ↦ monomialBool (leftGroups i) x <;> simp
    rw [hL, bitToInt_boolXorFin_eq_sum_bitStrings, zpow_finset_sum (hlam j)]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hprod : (∏ i : Fin n, if b i = true then
          bitToInt (monomialBool (leftGroups i) x) else 1) =
        if ∀ i : Fin n, b i = true → monomialBool (leftGroups i) x = true then 1 else 0 := by
      split_ifs with h
      · exact Finset.prod_eq_one fun i _ ↦ by
          by_cases hb : b i = true
          · simp [hb, h i hb]
          · simp [hb]
      · push Not at h
        rcases h with ⟨i, hbi, hmi⟩
        have hmf : monomialBool (leftGroups i) x = false := Bool.eq_false_iff.mpr hmi
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hbi, hmf])
    rw [hprod]
    split_ifs with h
    · have hd : decide (∀ i : Fin n, b i = true → monomialBool (leftGroups i) x = true) = true :=
        decide_eq_true h
      rw [hd, powBit_true, ZHDiagram.chiComplex_eq_zpow]
      simp
    · have hd : decide (∀ i : Fin n, b i = true → monomialBool (leftGroups i) x = true) = false :=
        decide_eq_false h
      rw [hd, powBit_false]
      simp

/-- Section 4.2 correspondence (`main.tex:858-879`): the RHS of `[HH]` for
$R(y_1, \mathbf{x}) = y_1 \sum_j \frac{\alpha_j}{2\pi} m_j(\mathbf{x})$ matches `fhpRHS`. -/
theorem fhp_corresponds_hh (k n m : ℕ) (leftGroups : Fin n → Finset (Fin k))
    (rightGroups : Fin m → Finset (Fin k)) (α : Fin m → ℝ) (x : BitString k) :
    2 * phaseExp ((∑ j : Fin m, (α j / (2 * Real.pi)) * monomialReal (rightGroups j) x) *
        (BoolPoly.bigXor (fun i ↦ BoolPoly.ofMonomial (leftGroups i))).evalLiftReal x) =
      (fhpRHS k n m leftGroups rightGroups (fun j b ↦ ZHDiagram.chiExp (α j) b)).eval
        Fin.elim0 x := by
  rw [← thm_fourier_hyper_pivot, eval_fhpLHS]
  congr 1
  rw [BoolPoly.eval_lift_real, BoolPoly.evalBool_bigXor]
  have hf : (fun i ↦ (BoolPoly.ofMonomial (leftGroups i)).evalBool x) =
      fun i ↦ monomialBool (leftGroups i) x := by
    funext i; exact BoolPoly.evalBool_ofMonomial (leftGroups i) x
  rw [hf, Finset.sum_mul]
  simp only [phaseExp_eq_exp, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  cases hR : monomialBool (rightGroups j) x <;>
  cases BoolPoly.boolXorFin (fun i ↦ monomialBool (leftGroups i) x)
  · simp [monomialReal_eq_bitToReal, hR]
  · simp [monomialReal_eq_bitToReal, hR]
  · simp [monomialReal_eq_bitToReal, hR]
  · simp only [monomialReal_eq_bitToReal, hR, bitToReal_true, mul_one, Bool.true_and, powBit_true]
    congr 1
    push_cast
    field_simp [h2pi]

/-! ### Lemma C.1 (`lem:case-helper`, `main.tex:1244-1251`) and Case Hyper-Pivot
(Theorem 4.13, `main.tex:1006-1008`, Appendix C `main.tex:1240-1310`) -/

/-- Left-hand side ZH-diagram of Lemma C.1 (`lem:case-helper`, `main.tex:1244-1247`):
boundary spiders `Fin k` (with control spider `ctrl`), an output spider `w = ¬ctrl` joined to
`ctrl` via a NOT gate, and a family of `m` H-boxes `labels j` each connected to BOTH `ctrl` and
`w` (plus arbitrary boundary spiders `groups j`). -/
@[expose] noncomputable def caseHelperLHS (k m : ℕ) (ctrl : Fin k) (groups : Fin m → Finset (Fin k))
    (labels : Fin m → ℂ) : ZHDiagram k 1 where
  numWires := k + 1
  inWire := Fin.castAdd 1
  outWire := fun _ ↦ Fin.last k
  nodes :=
    ZHNode.notGate (Fin.castAdd 1 ctrl) (Fin.last k) ::
    ((List.finRange m).map fun j ↦
      ZHNode.hBox (labels j)
        (Fin.castAdd 1 ctrl :: Fin.last k :: (groups j).toList.map (Fin.castAdd 1)))

/-- Right-hand side ZH-diagram of Lemma C.1 (`lem:case-helper`):
all H-boxes attached to both `ctrl` and `¬ctrl` cancel completely, leaving just the NOT gate. -/
@[expose] def caseHelperRHS (k : ℕ) (ctrl : Fin k) : ZHDiagram k 1 where
  numWires := k + 1
  inWire := Fin.castAdd 1
  outWire := fun _ ↦ Fin.last k
  nodes := [ZHNode.notGate (Fin.castAdd 1 ctrl) (Fin.last k)]

/-- Algebraic cancellation identity in the proof of Lemma C.1 (`main.tex:1249-1250`):
for any nonzero $\lambda \in \mathbb{C}^\times$, $\lambda \cdot \lambda \cdot \lambda^{-2} = 1$. -/
theorem case_helper_cancel_identity {a : ℂ} (ha : a ≠ 0) :
    a * a * a ^ (-2 : ℤ) = 1 := by
  have h : a ^ (-2 : ℤ) = (a * a)⁻¹ := by
    rw [_root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq]
  rw [h, mul_inv_cancel₀ (mul_ne_zero ha ha)]

/-- Lemma C.1 (`lem:case-helper`, `main.tex:1244-1251`):
for any complex numbers $\lambda_1, \dots, \lambda_m \in \mathbb{C}$, any family of H-boxes
connected to both a Z-spider `ctrl` and its NOT-negated wire cancels out completely. -/
theorem lem_case_helper (k m : ℕ) (ctrl : Fin k) (groups : Fin m → Finset (Fin k))
    (labels : Fin m → ℂ) :
    (caseHelperLHS k m ctrl groups labels).eval = (caseHelperRHS k ctrl).eval := by
  classical
  ext y x
  dsimp only [caseHelperLHS, caseHelperRHS]
  rw [ZHDiagram.eval_apply, ZHDiagram.eval_apply]
  refine Finset.sum_congr rfl fun assign _ ↦ ?_
  split_ifs
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    by_cases hnot : assign (Fin.castAdd 1 ctrl) ≠ assign (Fin.last k)
    · have hprod1 :
          (((List.finRange m).map fun j ↦
            ZHNode.hBox (labels j)
              (Fin.castAdd 1 ctrl :: Fin.last k :: (groups j).toList.map (Fin.castAdd 1))).map
            fun v ↦ v.weight assign).prod = 1 := by
        rw [prod_list_hbox_weight]
        refine List.prod_eq_one fun c hc ↦ ?_
        rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
        have hfalse : ¬∀ u ∈ Fin.castAdd 1 ctrl :: Fin.last k ::
            (groups j).toList.map (Fin.castAdd 1), assign u = true := by
          intro hall
          have h1 : assign (Fin.castAdd 1 ctrl) = true := hall _ (List.mem_cons_self ..)
          have h2 : assign (Fin.last k) = true :=
            hall _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          exact hnot (h1.trans h2.symm)
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hfalse
      rw [hprod1, mul_one]
    · simp [ZHNode.weight_notGate, hnot]
  · rfl

/-- Appendix C final NOT-gate decomposition step (`eq:c` → `caseHyperPivotStep5`,
`main.tex:1304-1310`): for any nonzero $\nu \in \mathbb{C}^\times$, a $\nu$-labelled H-box
connected to $\neg x$ and spider group $S$ equals a $\nu$-labelled H-box on $S$ together with a
$\nu^{-1}$-labelled H-box on $\{x\} \cup S$. -/
theorem case_step5_not_decompose {k : ℕ} (ctrl : Fin k) (S : Finset (Fin k))
    {ν : ℂ} (hν : ν ≠ 0) (x : BitString k) :
    powBit ν (!(x ctrl) && monomialBool S x) =
      powBit ν (monomialBool S x) * powBit ν⁻¹ (x ctrl && monomialBool S x) := by
  cases x ctrl <;> cases monomialBool S x <;> simp [mul_inv_cancel₀ hν]

/-- Left-hand side ZH-diagram of the Case hyper-pivot rule (Theorem 4.13, `s:case`,
`main.tex:1006-1008`, `eq:a` at `main.tex:1256`):
boundary spiders `Fin k` (including control spider `ctrl`), internal spiders $y_0, y_1$ joined by
$H(-1)$, internal wire $w = \neg\mathrm{ctrl}$, `n` unlabeled H-boxes on $y_0$ and `qGroups`,
`n'` unlabeled H-boxes on $y_1$ and `q'Groups`, `m` H-boxes `lLabels` on
$(y_0, \mathrm{ctrl}, L_t)$, and `m'` H-boxes `rLabels` on $(y_1, w, M_j)$. -/
@[expose] noncomputable def caseHyperPivotLHS (k n n' m m' : ℕ) (ctrl : Fin k)
    (qGroups : Fin n → Finset (Fin k)) (q'Groups : Fin n' → Finset (Fin k))
    (lGroups : Fin m → Finset (Fin k)) (rGroups : Fin m' → Finset (Fin k))
    (lLabels : Fin m → ℂ) (rLabels : Fin m' → ℂ) : ZHDiagram k 0 where
  numWires := k + 3
  inWire := Fin.castAdd 3
  outWire := Fin.elim0
  nodes :=
    ZHNode.notGate (Fin.castAdd 3 ctrl) ⟨k + 2, by omega⟩ ::
    ZHNode.hBox (-1) [⟨k, by omega⟩, ⟨k + 1, by omega⟩] ::
    ((List.finRange n).map fun i ↦
      ZHNode.hBox (-1) (⟨k, by omega⟩ :: (qGroups i).toList.map (Fin.castAdd 3))) ++
    ((List.finRange n').map fun i' ↦
      ZHNode.hBox (-1) (⟨k + 1, by omega⟩ :: (q'Groups i').toList.map (Fin.castAdd 3))) ++
    ((List.finRange m).map fun t ↦
      ZHNode.hBox (lLabels t)
        (⟨k, by omega⟩ :: Fin.castAdd 3 ctrl :: (lGroups t).toList.map (Fin.castAdd 3))) ++
    ((List.finRange m').map fun j ↦
      ZHNode.hBox (rLabels j)
        (⟨k + 1, by omega⟩ :: ⟨k + 2, by omega⟩ :: (rGroups j).toList.map (Fin.castAdd 3)))

/-- Right-hand side ZH-diagram of the Case hyper-pivot rule (Theorem 4.13, `s:case`,
`main.tex:1006-1008`, `caseHyperPivotStep5` at `main.tex:1309`):
internal wire $w = \neg\mathrm{ctrl}$, scalar `2`, `n × n'` unlabeled H-boxes on
`qGroups i ∪ q'Groups i'`, Fourier-transformed `lChi` H-boxes on `ctrl`, `lGroups t`, and
`q'Groups` selected by `b' ∈ B^{n'}_*`, and Fourier-transformed `rChi` H-boxes on `w = ¬ctrl`,
`rGroups j`, and `qGroups` selected by `b ∈ B^n_*`. -/
@[expose] noncomputable def caseHyperPivotRHS (k n n' m m' : ℕ) (ctrl : Fin k)
    (qGroups : Fin n → Finset (Fin k)) (q'Groups : Fin n' → Finset (Fin k))
    (lGroups : Fin m → Finset (Fin k)) (rGroups : Fin m' → Finset (Fin k))
    (lChi : Fin m → BitString n' → ℂ) (rChi : Fin m' → BitString n → ℂ) : ZHDiagram k 0 where
  numWires := k + 1
  inWire := Fin.castSucc
  outWire := Fin.elim0
  nodes :=
    ZHNode.notGate (Fin.castSucc ctrl) (Fin.last k) ::
    ZHNode.hBox 2 [] ::
    ((List.finRange n).flatMap fun i ↦
      (List.finRange n').map fun i' ↦
        ZHNode.hBox (-1) ((qGroups i ∪ q'Groups i').toList.map Fin.castSucc)) ++
    ((List.finRange m).flatMap fun t ↦
      (nonzeroBitStrings n').toList.map fun b' ↦
        ZHNode.hBox (lChi t b')
          (Fin.castSucc ctrl ::
            (lGroups t ∪ selectedUnion q'Groups b').toList.map Fin.castSucc)) ++
    ((List.finRange m').flatMap fun j ↦
      (nonzeroBitStrings n).toList.map fun b ↦
        ZHNode.hBox (rChi j b)
          (Fin.last k ::
            (rGroups j ∪ selectedUnion qGroups b).toList.map Fin.castSucc))

/-- Common LHS evaluation of `caseHyperPivotLHS`. -/
private theorem eval_caseHyperPivotLHS (k n n' m m' : ℕ) (ctrl : Fin k)
    (qGroups : Fin n → Finset (Fin k)) (q'Groups : Fin n' → Finset (Fin k))
    (lGroups : Fin m → Finset (Fin k)) (rGroups : Fin m' → Finset (Fin k))
    (lLabels : Fin m → ℂ) (rLabels : Fin m' → ℂ)
    (y : BitString 0) (x : BitString k) :
    (caseHyperPivotLHS k n n' m m' ctrl qGroups q'Groups lGroups rGroups lLabels rLabels).eval y x =
      2 * negOneBit
          ((BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) &&
           (BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x)) *
        powBit (∏ t : Fin m, powBit (lLabels t)
          ((BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x) &&
            monomialBool (lGroups t) x)) (x ctrl) *
        powBit (∏ j : Fin m', powBit (rLabels j)
          ((BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) &&
            monomialBool (rGroups j) x)) (!(x ctrl)) := by
  classical
  dsimp only [caseHyperPivotLHS]
  rw [ZHDiagram.eval_apply]
  let eqv : BitString (k + 3) ≃ BitString k × ((Bool × Bool) × Bool) :=
    { toFun := fun a ↦
        (fun i ↦ a (Fin.castAdd 3 i),
          ((a ⟨k, by omega⟩, a ⟨k + 1, by omega⟩), a ⟨k + 2, by omega⟩))
      invFun := fun p ↦ fun w ↦
        if h1 : w.val < k then p.1 ⟨w.val, h1⟩
        else if w.val = k then p.2.1.1
        else if w.val = k + 1 then p.2.1.2
        else p.2.2
      left_inv := fun a ↦ by
        funext w
        dsimp only
        by_cases h1 : w.val < k
        · simp only [h1, ↓reduceDIte, Fin.castAdd_mk, Fin.eta]
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : w.val = k
          · simp only [h2, ↓reduceIte]
            congr 1; ext; exact h2.symm
          · simp only [h2, ↓reduceIte]
            by_cases h3 : w.val = k + 1
            · simp only [h3, ↓reduceIte]
              congr 1; ext; exact h3.symm
            · simp only [h3, ↓reduceIte]
              congr 1; ext; dsimp; omega
      right_inv := fun ⟨g, ⟨⟨b0, b1⟩, w⟩⟩ ↦ by
        ext i
        · simp [i.isLt]
        · simp
        · simp
        · simp }
  rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
  have hcond : ∀ (g : BitString k) (p : (Bool × Bool) × Bool),
      ((∀ i : Fin k, eqv.symm (g, p) (Fin.castAdd 3 i) = x i) ∧
       (∀ j : Fin 0, eqv.symm (g, p) (Fin.elim0 j) = y j)) ↔ g = x := fun g p ↦ by
    simp [eqv, funext_iff]
  simp_rw [hcond]
  rw [Finset.sum_comm]
  have hcoll : ∀ p : (Bool × Bool) × Bool,
      (∑ g : BitString k,
        if g = x then
          ((ZHNode.notGate (Fin.castAdd 3 ctrl) ⟨k + 2, by omega⟩ ::
            ZHNode.hBox (-1) [⟨k, by omega⟩, ⟨k + 1, by omega⟩] ::
            ((List.finRange n).map fun i ↦
              ZHNode.hBox (-1) (⟨k, by omega⟩ :: (qGroups i).toList.map (Fin.castAdd 3))) ++
            ((List.finRange n').map fun i' ↦
              ZHNode.hBox (-1) (⟨k + 1, by omega⟩ :: (q'Groups i').toList.map (Fin.castAdd 3))) ++
            ((List.finRange m).map fun t ↦
              ZHNode.hBox (lLabels t)
                (⟨k, by omega⟩ :: Fin.castAdd 3 ctrl :: (lGroups t).toList.map (Fin.castAdd 3))) ++
            ((List.finRange m').map fun j ↦
              ZHNode.hBox (rLabels j)
                (⟨k + 1, by omega⟩ :: ⟨k + 2, by omega⟩ ::
                  (rGroups j).toList.map (Fin.castAdd 3)))).map
            fun v ↦ v.weight (eqv.symm (g, p))).prod
        else 0) =
      (if p.2 = !(x ctrl) then
        negOneBit (p.1.1 && p.1.2) *
        (∏ i : Fin n, negOneBit (p.1.1 && monomialBool (qGroups i) x)) *
        (∏ i' : Fin n', negOneBit (p.1.2 && monomialBool (q'Groups i') x)) *
        (∏ t : Fin m, powBit (lLabels t) (p.1.1 && x ctrl && monomialBool (lGroups t) x)) *
        (∏ j : Fin m', powBit (rLabels j) (p.1.2 && !(x ctrl) && monomialBool (rGroups j) x))
       else 0) := by
    intro ⟨⟨y0, y1⟩, w⟩
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp only [Finset.mem_univ, ↓reduceIte, List.map_cons, List.prod_cons, List.map_append,
      List.prod_append, prod_list_hbox_weight, prod_map_finRange]
    have hnot : (ZHNode.notGate (Fin.castAdd 3 ctrl) ⟨k + 2, by omega⟩).weight
        (eqv.symm (x, ((y0, y1), w))) = if w = !(x ctrl) then 1 else 0 := by
      simp only [ZHNode.weight_notGate, eqv, Equiv.coe_fn_symm_mk, Fin.val_castAdd, ctrl.isLt,
        ↓reduceDIte, show ¬(k + 2 < k) by omega, show ¬(k + 2 = k) by omega,
        show ¬(k + 2 = k + 1) by omega]
      cases x ctrl <;> cases w <;> simp
    rw [hnot]
    by_cases hw : w = !(x ctrl)
    · subst hw
      simp only [↓reduceIte, one_mul, ← mul_assoc]
      congr 1
      · congr 1
        · congr 1
          · congr 1
            · simp only [ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, eqv, Equiv.coe_fn_symm_mk, lt_self_iff_false,
                ↓reduceDIte, show ¬(k + 1 < k) by omega, show ¬(k + 1 = k) by omega, ↓reduceIte]
              cases y0 <;> cases y1 <;> simp
            · refine Finset.prod_congr rfl fun i _ ↦ ?_
              have hiff : (∀ u ∈ ⟨k, by omega⟩ :: (qGroups i).toList.map (Fin.castAdd 3),
                  eqv.symm (x, ((y0, y1), !(x ctrl))) u = true) ↔
                  (y0 && monomialBool (qGroups i) x) = true := by
                simp [eqv, monomialBool_eq_true_iff]
              rw [if_congr hiff rfl rfl]
              cases y0 && monomialBool (qGroups i) x <;> simp
          · refine Finset.prod_congr rfl fun i' _ ↦ ?_
            have hiff : (∀ u ∈ ⟨k + 1, by omega⟩ :: (q'Groups i').toList.map (Fin.castAdd 3),
                eqv.symm (x, ((y0, y1), !(x ctrl))) u = true) ↔
                (y1 && monomialBool (q'Groups i') x) = true := by
              simp [eqv, monomialBool_eq_true_iff, show ¬(k + 1 < k) by omega]
            rw [if_congr hiff rfl rfl]
            cases y1 && monomialBool (q'Groups i') x <;> simp
        · refine Finset.prod_congr rfl fun t _ ↦ ?_
          have hiff : (∀ u ∈ ⟨k, by omega⟩ :: Fin.castAdd 3 ctrl ::
              (lGroups t).toList.map (Fin.castAdd 3),
              eqv.symm (x, ((y0, y1), !(x ctrl))) u = true) ↔
              (y0 && x ctrl && monomialBool (lGroups t) x) = true := by
            simp [eqv, monomialBool_eq_true_iff, ctrl.isLt, and_assoc]
          rw [if_congr hiff rfl rfl]
          cases y0 && x ctrl && monomialBool (lGroups t) x <;> simp
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hiff : (∀ u ∈ ⟨k + 1, by omega⟩ :: ⟨k + 2, by omega⟩ ::
            (rGroups j).toList.map (Fin.castAdd 3),
            eqv.symm (x, ((y0, y1), !(x ctrl))) u = true) ↔
            (y1 && !(x ctrl) && monomialBool (rGroups j) x) = true := by
          simp [eqv, monomialBool_eq_true_iff, show ¬(k + 1 < k) by omega,
            show ¬(k + 2 < k) by omega, and_assoc]
        rw [if_congr hiff rfl rfl]
        cases y1 && !(x ctrl) && monomialBool (rGroups j) x <;> simp
    · simp [hw]
  simp_rw [hcoll, Fintype.sum_prod_type]
  -- Eliminate `w` (forced to `!(x ctrl)`), then apply `pps_rule_case_general_pointwise`!
  have hsumw : ∀ b0 b1 : Bool,
      (∑ w : Bool, if w = !(x ctrl) then
        negOneBit (b0 && b1) *
        (∏ i : Fin n, negOneBit (b0 && monomialBool (qGroups i) x)) *
        (∏ i' : Fin n', negOneBit (b1 && monomialBool (q'Groups i') x)) *
        (∏ t : Fin m, powBit (lLabels t) (b0 && x ctrl && monomialBool (lGroups t) x)) *
        (∏ j : Fin m', powBit (rLabels j) (b1 && !(x ctrl) && monomialBool (rGroups j) x))
       else 0) =
      powBit (∏ t : Fin m, powBit (lLabels t) (b0 && monomialBool (lGroups t) x)) (x ctrl) *
      negOneBit (b0 && BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) *
      negOneBit (b0 && b1) *
      negOneBit (b1 && BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x) *
      powBit (∏ j : Fin m', powBit (rLabels j) (b1 && monomialBool (rGroups j) x)) (!(x ctrl)) := by
    intro b0 b1
    rw [Finset.sum_ite_eq' Finset.univ (!(x ctrl))]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hq : (∏ i : Fin n, negOneBit (b0 && monomialBool (qGroups i) x)) =
        negOneBit (b0 && BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) := by
      rw [Bool.and_comm]
      have h1 : (∏ i : Fin n, negOneBit (b0 && monomialBool (qGroups i) x)) =
          ∏ i : Fin n, negOneBit (monomialBool (qGroups i) x && b0) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [Bool.and_comm]
      rw [h1]
      exact prod_negOneBit_and_fin _ b0
    have hq' : (∏ i' : Fin n', negOneBit (b1 && monomialBool (q'Groups i') x)) =
        negOneBit (b1 && BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x) := by
      rw [Bool.and_comm]
      have h1 : (∏ i' : Fin n', negOneBit (b1 && monomialBool (q'Groups i') x)) =
          ∏ i' : Fin n', negOneBit (monomialBool (q'Groups i') x && b1) :=
        Finset.prod_congr rfl fun i' _ ↦ by rw [Bool.and_comm]
      rw [h1]
      exact prod_negOneBit_and_fin _ b1
    have hl : (∏ t : Fin m, powBit (lLabels t) (b0 && x ctrl && monomialBool (lGroups t) x)) =
        powBit (∏ t : Fin m, powBit (lLabels t) (b0 && monomialBool (lGroups t) x)) (x ctrl) := by
      cases x ctrl <;> simp
    have hr : (∏ j : Fin m', powBit (rLabels j) (b1 && !(x ctrl) && monomialBool (rGroups j) x)) =
        powBit (∏ j : Fin m', powBit (rLabels j) (b1 && monomialBool (rGroups j) x))
          (!(x ctrl)) := by
      cases x ctrl <;> simp
    rw [hq, hq', hl, hr]
    ring
  simp_rw [hsumw]
  have hcase := pps_rule_case_general_pointwise
    (fun b0 _ ↦ ∏ t : Fin m, powBit (lLabels t) (b0 && monomialBool (lGroups t) x))
    (fun b1 _ ↦ ∏ j : Fin m', powBit (rLabels j) (b1 && monomialBool (rGroups j) x))
    (BoolPoly.var ctrl)
    (BoolPoly.bigXor fun i ↦ BoolPoly.ofMonomial (qGroups i))
    (BoolPoly.bigXor fun i' ↦ BoolPoly.ofMonomial (q'Groups i')) x
  have hQeval : (BoolPoly.bigXor fun i ↦ BoolPoly.ofMonomial (qGroups i)).evalBool x =
      BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x := by
    rw [BoolPoly.evalBool_bigXor]; congr 1; funext i; exact BoolPoly.evalBool_ofMonomial _ x
  have hQ'eval : (BoolPoly.bigXor fun i' ↦ BoolPoly.ofMonomial (q'Groups i')).evalBool x =
      BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x := by
    rw [BoolPoly.evalBool_bigXor]; congr 1; funext i'; exact BoolPoly.evalBool_ofMonomial _ x
  simpa only [BoolPoly.evalBool_var, hQeval, hQ'eval] using hcase

/-- Common RHS evaluation of `caseHyperPivotRHS`. -/
private theorem eval_caseHyperPivotRHS (k n n' m m' : ℕ) (ctrl : Fin k)
    (qGroups : Fin n → Finset (Fin k)) (q'Groups : Fin n' → Finset (Fin k))
    (lGroups : Fin m → Finset (Fin k)) (rGroups : Fin m' → Finset (Fin k))
    (lChi : Fin m → BitString n' → ℂ) (rChi : Fin m' → BitString n → ℂ)
    (y : BitString 0) (x : BitString k) :
    (caseHyperPivotRHS k n n' m m' ctrl qGroups q'Groups lGroups rGroups lChi rChi).eval y x =
      2 * negOneBit
          ((BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) &&
           (BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x)) *
        powBit (∏ t : Fin m, ∏ b' ∈ nonzeroBitStrings n',
          powBit (lChi t b') (monomialBool (lGroups t) x &&
            decide (∀ i' : Fin n', b' i' = true → monomialBool (q'Groups i') x = true))) (x ctrl) *
        powBit (∏ j : Fin m', ∏ b ∈ nonzeroBitStrings n,
          powBit (rChi j b) (monomialBool (rGroups j) x &&
            decide (∀ i : Fin n, b i = true → monomialBool (qGroups i) x = true))) (!(x ctrl)) := by
  classical
  dsimp only [caseHyperPivotRHS]
  rw [ZHDiagram.eval_apply]
  let eqv : BitString (k + 1) ≃ BitString k × Bool :=
    { toFun := fun f ↦ (Fin.init f, f (Fin.last k))
      invFun := fun p ↦ Fin.snoc (α := fun _ ↦ Bool) p.1 p.2
      left_inv := fun f ↦ Fin.snoc_init_self f
      right_inv := fun ⟨g, c⟩ ↦
        Prod.ext (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) c g i)
          (Fin.snoc_last (α := fun _ ↦ Bool) c g) }
  rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
  have hcond : ∀ (g : BitString k) (w : Bool),
      ((∀ i : Fin k, Fin.snoc (α := fun _ ↦ Bool) g w i.castSucc = x i) ∧
       (∀ j : Fin 0, Fin.snoc (α := fun _ ↦ Bool) g w (Fin.elim0 j) = y j)) ↔ g = x := fun g w ↦ by
    simp only [Fin.snoc_castSucc, IsEmpty.forall_iff, and_true, funext_iff]
  simp only [eqv, Equiv.coe_fn_symm_mk]
  simp_rw [hcond]
  rw [Finset.sum_comm]
  have hcoll : ∀ w : Bool,
      (∑ g : BitString k, if g = x then
        ((ZHNode.notGate (Fin.castSucc ctrl) (Fin.last k) ::
          ZHNode.hBox 2 [] ::
          ((List.finRange n).flatMap fun i ↦
            (List.finRange n').map fun i' ↦
              ZHNode.hBox (-1) ((qGroups i ∪ q'Groups i').toList.map Fin.castSucc)) ++
          ((List.finRange m).flatMap fun t ↦
            (nonzeroBitStrings n').toList.map fun b' ↦
              ZHNode.hBox (lChi t b')
                (Fin.castSucc ctrl ::
                  (lGroups t ∪ selectedUnion q'Groups b').toList.map Fin.castSucc)) ++
          ((List.finRange m').flatMap fun j ↦
            (nonzeroBitStrings n).toList.map fun b ↦
              ZHNode.hBox (rChi j b)
                (Fin.last k ::
                  (rGroups j ∪ selectedUnion qGroups b).toList.map Fin.castSucc))).map
          fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) g w)).prod
       else 0) =
      if w = !(x ctrl) then
        2 * negOneBit
            ((BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) &&
             (BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x)) *
          powBit (∏ t : Fin m, ∏ b' ∈ nonzeroBitStrings n',
            powBit (lChi t b') (monomialBool (lGroups t) x &&
              decide (∀ i' : Fin n', b' i' = true → monomialBool (q'Groups i') x = true)))
            (x ctrl) *
          powBit (∏ j : Fin m', ∏ b ∈ nonzeroBitStrings n,
            powBit (rChi j b) (monomialBool (rGroups j) x &&
              decide (∀ i : Fin n, b i = true → monomialBool (qGroups i) x = true))) (!(x ctrl))
      else 0 := by
    intro w
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp only [Finset.mem_univ, ↓reduceIte, List.map_cons, List.prod_cons, List.map_append,
      List.prod_append]
    have hnot : (ZHNode.notGate (Fin.castSucc ctrl) (Fin.last k)).weight
        (Fin.snoc (α := fun _ ↦ Bool) x w) = if w = !(x ctrl) then 1 else 0 := by
      simp only [ZHNode.weight_notGate, Fin.snoc_castSucc, Fin.snoc_last]
      cases x ctrl <;> cases w <;> simp
    rw [hnot]
    by_cases hw : w = !(x ctrl)
    · subst hw
      simp only [↓reduceIte, one_mul, ← mul_assoc]
      have hsc : (ZHNode.hBox 2 []).weight (Fin.snoc (α := fun _ ↦ Bool) x (!(x ctrl))) = 2 := by
        simp [ZHNode.weight_hBox]
      rw [hsc]
      -- Simplify the three flatMap products cleanly.
      have hp1 :
          (((List.finRange n).flatMap fun i ↦
              (List.finRange n').map fun i' ↦
                ZHNode.hBox (-1) ((qGroups i ∪ q'Groups i').toList.map Fin.castSucc)).map
            fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) x (!(x ctrl)))).prod =
          negOneBit
            ((BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) &&
             (BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x)) := by
        have hstep : ∀ l : List (Fin n),
            ((l.flatMap fun i ↦
              (List.finRange n').map fun i' ↦
                ZHNode.hBox (-1) ((qGroups i ∪ q'Groups i').toList.map Fin.castSucc)).map
              fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) x (!(x ctrl)))).prod =
            (l.map fun i ↦ ∏ i' : Fin n',
              negOneBit (monomialBool (qGroups i) x && monomialBool (q'Groups i') x)).prod := by
          intro l
          induction l with
          | nil => simp
          | cons i t ih =>
            simp only [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
              List.prod_cons, prod_list_hbox_weight, prod_map_finRange]
            congr 1
            refine Finset.prod_congr rfl fun i' _ ↦ ?_
            have hiff :
                (∀ u ∈ (qGroups i ∪ q'Groups i').toList.map Fin.castSucc,
                  Fin.snoc (α := fun _ ↦ Bool) x (!(x ctrl)) u = true) ↔
                (monomialBool (qGroups i) x && monomialBool (q'Groups i') x) = true := by
              simp [monomialBool_eq_true_iff, or_imp, forall_and]
            rw [if_congr hiff rfl rfl]
            cases monomialBool (qGroups i) x && monomialBool (q'Groups i') x <;> simp
        rw [hstep, prod_map_finRange]
        have hinner : ∀ i : Fin n,
            (∏ i' : Fin n',
              negOneBit (monomialBool (qGroups i) x && monomialBool (q'Groups i') x)) =
            negOneBit ((BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x) &&
              monomialBool (qGroups i) x) := by
          intro i
          have h1 : (∏ i' : Fin n',
              negOneBit (monomialBool (qGroups i) x && monomialBool (q'Groups i') x)) =
              ∏ i' : Fin n',
                negOneBit (monomialBool (q'Groups i') x && monomialBool (qGroups i) x) :=
            Finset.prod_congr rfl fun i' _ ↦ by rw [Bool.and_comm]
          rw [h1]
          exact prod_negOneBit_and_fin _ _
        simp_rw [hinner]
        have h2 : (∏ i : Fin n,
            negOneBit ((BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x) &&
              monomialBool (qGroups i) x)) =
            ∏ i : Fin n, negOneBit (monomialBool (qGroups i) x &&
              BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [Bool.and_comm]
        rw [h2]
        exact prod_negOneBit_and_fin _ _
      have hp2 :
          (((List.finRange m).flatMap fun t ↦
              (nonzeroBitStrings n').toList.map fun b' ↦
                ZHNode.hBox (lChi t b')
                  (Fin.castSucc ctrl ::
                    (lGroups t ∪ selectedUnion q'Groups b').toList.map Fin.castSucc)).map
            fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) x (!(x ctrl)))).prod =
          powBit (∏ t : Fin m, ∏ b' ∈ nonzeroBitStrings n',
            powBit (lChi t b') (monomialBool (lGroups t) x &&
              decide (∀ i' : Fin n', b' i' = true → monomialBool (q'Groups i') x = true)))
            (x ctrl) := by
        have hstep : ∀ l : List (Fin m),
            ((l.flatMap fun t ↦
              (nonzeroBitStrings n').toList.map fun b' ↦
                ZHNode.hBox (lChi t b')
                  (Fin.castSucc ctrl ::
                    (lGroups t ∪ selectedUnion q'Groups b').toList.map Fin.castSucc)).map
              fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) x (!(x ctrl)))).prod =
            (l.map fun t ↦ ∏ b' ∈ nonzeroBitStrings n',
              powBit (lChi t b') (x ctrl && (monomialBool (lGroups t) x &&
                decide (∀ i' : Fin n',
                  b' i' = true → monomialBool (q'Groups i') x = true)))).prod := by
          intro l
          induction l with
          | nil => simp
          | cons t rest ih =>
            simp only [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
              List.prod_cons, List.map_map]
            congr 1
            have hnd : (nonzeroBitStrings n').toList.Nodup := Finset.nodup_toList _
            rw [← List.prod_toFinset _ hnd, Finset.toList_toFinset]
            refine Finset.prod_congr rfl fun b' _ ↦ ?_
            simp only [Function.comp_apply, ZHNode.weight_hBox]
            have hiff :
                (∀ u ∈ Fin.castSucc ctrl ::
                    (lGroups t ∪ selectedUnion q'Groups b').toList.map Fin.castSucc,
                  Fin.snoc (α := fun _ ↦ Bool) x (!(x ctrl)) u = true) ↔
                (x ctrl && (monomialBool (lGroups t) x &&
                  decide (∀ i' : Fin n',
                    b' i' = true → monomialBool (q'Groups i') x = true))) = true := by
              rw [← monomialBool_selectedUnion]
              have hu : (∀ u ∈ (lGroups t ∪ selectedUnion q'Groups b').toList.map Fin.castSucc,
                  Fin.snoc (α := fun _ ↦ Bool) x (!(x ctrl)) u = true) ↔
                  monomialBool (lGroups t ∪ selectedUnion q'Groups b') x = true := by
                simp [monomialBool_eq_true_iff]
              simp only [List.mem_cons, forall_eq_or_imp,
                Fin.snoc_castSucc, hu, monomialBool_union, Bool.and_eq_true]
            rw [if_congr hiff rfl rfl]
            cases x ctrl && (monomialBool (lGroups t) x &&
              decide (∀ i' : Fin n', b' i' = true → monomialBool (q'Groups i') x = true)) <;>
              simp
        rw [hstep, prod_map_finRange]
        cases x ctrl <;> simp
      have hp3 :
          (((List.finRange m').flatMap fun j ↦
              (nonzeroBitStrings n).toList.map fun b ↦
                ZHNode.hBox (rChi j b)
                  (Fin.last k ::
                    (rGroups j ∪ selectedUnion qGroups b).toList.map Fin.castSucc)).map
            fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) x (!(x ctrl)))).prod =
          powBit (∏ j : Fin m', ∏ b ∈ nonzeroBitStrings n,
            powBit (rChi j b) (monomialBool (rGroups j) x &&
              decide (∀ i : Fin n, b i = true → monomialBool (qGroups i) x = true)))
            (!(x ctrl)) := by
        have hstep : ∀ l : List (Fin m'),
            ((l.flatMap fun j ↦
              (nonzeroBitStrings n).toList.map fun b ↦
                ZHNode.hBox (rChi j b)
                  (Fin.last k ::
                    (rGroups j ∪ selectedUnion qGroups b).toList.map Fin.castSucc)).map
              fun v ↦ v.weight (Fin.snoc (α := fun _ ↦ Bool) x (!(x ctrl)))).prod =
            (l.map fun j ↦ ∏ b ∈ nonzeroBitStrings n,
              powBit (rChi j b) (!(x ctrl) && (monomialBool (rGroups j) x &&
                decide (∀ i : Fin n, b i = true → monomialBool (qGroups i) x = true)))).prod := by
          intro l
          induction l with
          | nil => simp
          | cons j rest ih =>
            simp only [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
              List.prod_cons, List.map_map]
            congr 1
            have hnd : (nonzeroBitStrings n).toList.Nodup := Finset.nodup_toList _
            rw [← List.prod_toFinset _ hnd, Finset.toList_toFinset]
            refine Finset.prod_congr rfl fun b _ ↦ ?_
            simp only [Function.comp_apply, ZHNode.weight_hBox]
            have hiff :
                (∀ u ∈ Fin.last k ::
                    (rGroups j ∪ selectedUnion qGroups b).toList.map Fin.castSucc,
                  Fin.snoc (α := fun _ ↦ Bool) x (!(x ctrl)) u = true) ↔
                (!(x ctrl) && (monomialBool (rGroups j) x &&
                  decide (∀ i : Fin n,
                    b i = true → monomialBool (qGroups i) x = true))) = true := by
              rw [← monomialBool_selectedUnion]
              have hu : (∀ u ∈ (rGroups j ∪ selectedUnion qGroups b).toList.map Fin.castSucc,
                  Fin.snoc (α := fun _ ↦ Bool) x (!(x ctrl)) u = true) ↔
                  monomialBool (rGroups j ∪ selectedUnion qGroups b) x = true := by
                simp [monomialBool_eq_true_iff]
              simp only [List.mem_cons, forall_eq_or_imp, Fin.snoc_last, hu, monomialBool_union,
                Bool.and_eq_true]
            rw [if_congr hiff rfl rfl]
            cases !(x ctrl) && (monomialBool (rGroups j) x &&
              decide (∀ i : Fin n, b i = true → monomialBool (qGroups i) x = true)) <;>
              simp
        rw [hstep, prod_map_finRange]
        cases x ctrl <;> simp
      rw [hp1, hp2, hp3]
    · simp [hw]
  simp_rw [hcoll]
  rw [Finset.sum_ite_eq' Finset.univ (!(x ctrl))]
  simp

/-- Theorem 4.13 (Case hyper-pivot, `s:case`, `main.tex:1006-1008`):
the Case hyper-pivot rewrite rule holds in the ZH-calculus for all real phases
$\alpha_1, \dots, \alpha_m \in \mathbb{R}$ and $\beta_1, \dots, \beta_{m'} \in \mathbb{R}$. -/
theorem thm_case_hyper_pivot (k n n' m m' : ℕ) (ctrl : Fin k)
    (qGroups : Fin n → Finset (Fin k)) (q'Groups : Fin n' → Finset (Fin k))
    (lGroups : Fin m → Finset (Fin k)) (rGroups : Fin m' → Finset (Fin k))
    (α : Fin m → ℝ) (β : Fin m' → ℝ) :
    (caseHyperPivotLHS k n n' m m' ctrl qGroups q'Groups lGroups rGroups
      (fun t ↦ Complex.exp (Complex.I * α t))
      (fun j ↦ Complex.exp (Complex.I * β j))).eval =
    (caseHyperPivotRHS k n n' m m' ctrl qGroups q'Groups lGroups rGroups
      (fun t b' ↦ ZHDiagram.chiExp (α t) b')
      (fun j b ↦ ZHDiagram.chiExp (β j) b)).eval := by
  ext y x
  rw [eval_caseHyperPivotLHS, eval_caseHyperPivotRHS]
  have h1 := congrFun (congrFun (thm_fourier_hyper_pivot k n' m q'Groups lGroups α) Fin.elim0) x
  have h2 := congrFun (congrFun (thm_fourier_hyper_pivot k n m' qGroups rGroups β) Fin.elim0) x
  rw [eval_fhpLHS, eval_fhpRHS] at h1 h2
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hL :
      (∏ t : Fin m, powBit (Complex.exp (Complex.I * α t))
        ((BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x) &&
          monomialBool (lGroups t) x)) =
      ∏ t : Fin m, ∏ b' ∈ nonzeroBitStrings n',
        powBit (ZHDiagram.chiExp (α t) b') (monomialBool (lGroups t) x &&
          decide (∀ i' : Fin n', b' i' = true → monomialBool (q'Groups i') x = true)) := by
    have hcomm :
        (∏ t : Fin m, powBit (Complex.exp (Complex.I * α t))
          ((BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x) &&
            monomialBool (lGroups t) x)) =
        ∏ t : Fin m, powBit (Complex.exp (Complex.I * α t))
          (monomialBool (lGroups t) x &&
            BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x) :=
      Finset.prod_congr rfl fun t _ ↦ by rw [Bool.and_comm]
    rw [hcomm]
    exact mul_left_cancel₀ h2ne h1
  have hR :
      (∏ j : Fin m', powBit (Complex.exp (Complex.I * β j))
        ((BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) &&
          monomialBool (rGroups j) x)) =
      ∏ j : Fin m', ∏ b ∈ nonzeroBitStrings n,
        powBit (ZHDiagram.chiExp (β j) b) (monomialBool (rGroups j) x &&
          decide (∀ i : Fin n, b i = true → monomialBool (qGroups i) x = true)) := by
    have hcomm :
        (∏ j : Fin m', powBit (Complex.exp (Complex.I * β j))
          ((BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) &&
            monomialBool (rGroups j) x)) =
        ∏ j : Fin m', powBit (Complex.exp (Complex.I * β j))
          (monomialBool (rGroups j) x &&
            BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [Bool.and_comm]
    rw [hcomm]
    exact mul_left_cancel₀ h2ne h2
  rw [hL, hR]

/-- Appendix C complex generalization of Theorem 4.13 (`main.tex:1241`):
the Case hyper-pivot rule holds for regular H-boxes with arbitrary nonzero complex labels
$\lambda_1, \dots, \lambda_m, \mu_1, \dots, \mu_{m'} \in \mathbb{C}^\times$. -/
theorem thm_case_hyper_pivot_complex (k n n' m m' : ℕ) (ctrl : Fin k)
    (qGroups : Fin n → Finset (Fin k)) (q'Groups : Fin n' → Finset (Fin k))
    (lGroups : Fin m → Finset (Fin k)) (rGroups : Fin m' → Finset (Fin k))
    (lam : Fin m → ℂ) (mu : Fin m' → ℂ)
    (hlam : ∀ t, lam t ≠ 0) (hmu : ∀ j, mu j ≠ 0) :
    (caseHyperPivotLHS k n n' m m' ctrl qGroups q'Groups lGroups rGroups lam mu).eval =
    (caseHyperPivotRHS k n n' m m' ctrl qGroups q'Groups lGroups rGroups
      (fun t b' ↦ ZHDiagram.chiComplex (lam t) b')
      (fun j b ↦ ZHDiagram.chiComplex (mu j) b)).eval := by
  ext y x
  rw [eval_caseHyperPivotLHS, eval_caseHyperPivotRHS]
  have h1 := congrFun (congrFun
    (thm_fourier_hyper_pivot_complex k n' m q'Groups lGroups lam hlam) Fin.elim0) x
  have h2 := congrFun (congrFun
    (thm_fourier_hyper_pivot_complex k n m' qGroups rGroups mu hmu) Fin.elim0) x
  rw [eval_fhpLHS, eval_fhpRHS] at h1 h2
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hL :
      (∏ t : Fin m, powBit (lam t)
        ((BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x) &&
          monomialBool (lGroups t) x)) =
      ∏ t : Fin m, ∏ b' ∈ nonzeroBitStrings n',
        powBit (ZHDiagram.chiComplex (lam t) b') (monomialBool (lGroups t) x &&
          decide (∀ i' : Fin n', b' i' = true → monomialBool (q'Groups i') x = true)) := by
    have hcomm :
        (∏ t : Fin m, powBit (lam t)
          ((BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x) &&
            monomialBool (lGroups t) x)) =
        ∏ t : Fin m, powBit (lam t)
          (monomialBool (lGroups t) x &&
            BoolPoly.boolXorFin fun i' ↦ monomialBool (q'Groups i') x) :=
      Finset.prod_congr rfl fun t _ ↦ by rw [Bool.and_comm]
    rw [hcomm]
    exact mul_left_cancel₀ h2ne h1
  have hR :
      (∏ j : Fin m', powBit (mu j)
        ((BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) &&
          monomialBool (rGroups j) x)) =
      ∏ j : Fin m', ∏ b ∈ nonzeroBitStrings n,
        powBit (ZHDiagram.chiComplex (mu j) b) (monomialBool (rGroups j) x &&
          decide (∀ i : Fin n, b i = true → monomialBool (qGroups i) x = true)) := by
    have hcomm :
        (∏ j : Fin m', powBit (mu j)
          ((BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) &&
            monomialBool (rGroups j) x)) =
        ∏ j : Fin m', powBit (mu j)
          (monomialBool (rGroups j) x &&
            BoolPoly.boolXorFin fun i ↦ monomialBool (qGroups i) x) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [Bool.and_comm]
    rw [hcomm]
    exact mul_left_cancel₀ h2ne h2
  rw [hL, hR]

end Papers.arxiv_2003_13564
