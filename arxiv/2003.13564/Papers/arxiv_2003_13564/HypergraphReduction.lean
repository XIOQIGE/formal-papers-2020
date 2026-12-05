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
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2003_13564.BoolPoly
public import Papers.arxiv_2003_13564.ZHDiagram
public import Papers.arxiv_2003_13564.HypergraphNormalForm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Efficient Reduction to Hypergraph-Like Form (Lemma 2.6)

This module formalizes Lemma 2.6 (`lem:ZH-to-hypergraph`, `main.tex:421-426`) of Lemonnier,
van de Wetering, and Kissinger, *"Hypergraph Simplification: Linking the Path-sum Approach to the
ZH-calculus"* (`arXiv:2003.13564`, EPTCS 340.10).

## Main definitions

* `Papers.arxiv_2003_13564.ZHDiagram.toHypergraphData`:
  constructive linear-size reduction of an arbitrary ZH-diagram into combinatorial hypergraph-like
  data (`ComplexHypergraphZHData`).
* `Papers.arxiv_2003_13564.ZHDiagram.toHypergraphLike`:
  the resulting open `ZHDiagram` in hypergraph-like normal form.

## Main results

* `Papers.arxiv_2003_13564.ZHDiagram.lem_zh_to_hypergraph`:
  every ZH-diagram can be efficiently transformed into an equivalent hypergraph-like ZH-diagram
  preserving exact linear-map semantics, satisfying all 5 conditions of Definition 2.3, with
  linearly bounded spider and H-box counts.
-/

public section

namespace Papers.arxiv_2003_13564

open Cslib Finset BigOperators Matrix

namespace ZHDiagram

/-! ### Step 1: Expanding Derived Nodes (`xSpider`, `notGate`) -/

/-- Step 1 of Lemma 2.6: expand every grey X-spider `(XS)` and NOT gate `(N)` into Z-spiders
and H-boxes, introducing at most one fresh internal wire per expanded node. -/
private noncomputable def expandDerivedStep {w : ℕ} (v : ZHNode w) :
    Σ extra : ℕ, List (ZHNode (w + extra)) :=
  match v with
  | .zSpider legs => ⟨0, [.zSpider (legs.map (Fin.castAdd 0))]⟩
  | .hBox a legs => ⟨0, [.hBox a (legs.map (Fin.castAdd 0))]⟩
  | .xSpider legs =>
      ⟨1,
        (.hBox (1 / 2 : ℂ) []) ::
        legs.map fun u ↦ ZHNode.hBox (-1) [Fin.castAdd 1 u, Fin.last w]⟩
  | .notGate src dst =>
      ⟨1,
        [.hBox (1 / 2 : ℂ) [],
         .hBox (-1) [Fin.last w],
         .hBox (-1) [Fin.castAdd 1 src, Fin.last w],
         .hBox (-1) [Fin.castAdd 1 dst, Fin.last w]]⟩

private theorem addCases_last {w : ℕ} (a : BitString w) (f : BitString 1) :
    Fin.addCases a f (Fin.last w) = f 0 := by
  have h : (Fin.last w : Fin (w + 1)) = Fin.natAdd w (0 : Fin 1) := Fin.ext (by simp)
  rw [h, Fin.addCases_right]

private theorem expandDerivedStep_sum_weight {w : ℕ} (v : ZHNode w) (a : BitString w) :
    (∑ extraAssign : BitString (expandDerivedStep v).1,
      ((expandDerivedStep v).2.map fun u ↦
        u.weight (Fin.addCases a extraAssign)).prod) =
      v.weight a := by
  cases v with
  | zSpider legs =>
    dsimp only [expandDerivedStep]
    change (∑ extraAssign : BitString 0,
      (([ZHNode.zSpider (legs.map (Fin.castAdd 0))]).map fun u ↦
        u.weight (Fin.addCases a extraAssign)).prod) = _
    rw [Fintype.sum_unique]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [show ZHNode.zSpider (legs.map (Fin.castAdd 0)) =
      (ZHNode.zSpider legs).mapWires (Fin.castAdd 0) from rfl, ZHNode.weight_mapWires]
    congr 1; funext u
    dsimp only [Function.comp_apply]
    exact Fin.addCases_left u
  | hBox c legs =>
    dsimp only [expandDerivedStep]
    change (∑ extraAssign : BitString 0,
      (([ZHNode.hBox c (legs.map (Fin.castAdd 0))]).map fun u ↦
        u.weight (Fin.addCases a extraAssign)).prod) = _
    rw [Fintype.sum_unique]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [show ZHNode.hBox c (legs.map (Fin.castAdd 0)) =
      (ZHNode.hBox c legs).mapWires (Fin.castAdd 0) from rfl, ZHNode.weight_mapWires]
    congr 1; funext u
    dsimp only [Function.comp_apply]
    exact Fin.addCases_left u
  | xSpider legs =>
    dsimp only [expandDerivedStep]
    change (∑ extraAssign : BitString 1,
      ((ZHNode.hBox (1 / 2 : ℂ) [] ::
        legs.map fun u ↦ ZHNode.hBox (-1) [Fin.castAdd 1 u, Fin.last w]).map fun u ↦
        u.weight (Fin.addCases a extraAssign)).prod) = _
    simp only [List.map_cons, List.prod_cons, List.map_map]
    have hsum :
        (∑ extraAssign : BitString 1,
          (ZHNode.hBox (1 / 2 : ℂ) []).weight (Fin.addCases a extraAssign) *
          (legs.map ((fun u : ZHNode (w + 1) ↦ u.weight (Fin.addCases a extraAssign)) ∘
            fun u ↦ ZHNode.hBox (-1) [Fin.castAdd 1 u, Fin.last w])).prod) =
        ∑ b : Bool,
          (1 / 2 : ℂ) *
          (legs.map fun u ↦ negOneBit (a u && b)).prod := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun f ↦ ?_
      congr 1
      · simp [ZHNode.weight_hBox]
      · congr 1
        refine List.map_congr_left fun u _ ↦ ?_
        simp only [Function.comp_apply, ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, Fin.addCases_left, addCases_last,
          Equiv.funUnique_apply, Fin.default_eq_zero]
        cases a u <;> cases f 0 <;> simp
    rw [hsum]
    have hprod_legs : ∀ (l : List (Fin w)) (b : Bool),
        (l.map fun u ↦ negOneBit (a u && b)).prod =
          negOneBit ((l.foldl (fun acc u ↦ Bool.xor acc (a u)) false) && b) := by
      intro l b
      have hgen : ∀ (init : Bool),
          negOneBit (init && b) * (l.map fun u ↦ negOneBit (a u && b)).prod =
            negOneBit ((l.foldl (fun acc u ↦ Bool.xor acc (a u)) init) && b) := by
        induction l with
        | nil => intro init; simp
        | cons u t ih =>
          intro init
          simp only [List.map_cons, List.prod_cons, List.foldl_cons]
          rw [← mul_assoc, ← ih (Bool.xor init (a u))]
          congr 1
          cases init <;> cases a u <;> cases b <;> norm_num
      simpa using hgen false
    simp_rw [hprod_legs]
    simp only [ZHNode.weight_xSpider, Fintype.sum_bool]
    cases legs.foldl (fun acc u ↦ Bool.xor acc (a u)) false <;> norm_num
  | notGate src dst =>
    dsimp only [expandDerivedStep]
    change (∑ f : BitString 1,
      (([ZHNode.hBox (1 / 2 : ℂ) [],
         ZHNode.hBox (-1) [Fin.last w],
         ZHNode.hBox (-1) [Fin.castAdd 1 src, Fin.last w],
         ZHNode.hBox (-1) [Fin.castAdd 1 dst, Fin.last w]]).map fun u ↦
        u.weight (Fin.addCases a f)).prod) = _
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hsum :
        (∑ f : BitString 1,
          (ZHNode.hBox (1 / 2 : ℂ) []).weight (Fin.addCases a f) *
          ((ZHNode.hBox (-1) [Fin.last w]).weight (Fin.addCases a f) *
           ((ZHNode.hBox (-1) [Fin.castAdd 1 src, Fin.last w]).weight (Fin.addCases a f) *
            (ZHNode.hBox (-1) [Fin.castAdd 1 dst, Fin.last w]).weight (Fin.addCases a f)))) =
        ∑ b : Bool,
          (1 / 2 : ℂ) * (negOneBit b * (negOneBit (a src && b) * negOneBit (a dst && b))) := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun f ↦ ?_
      simp only [ZHNode.weight_hBox, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Fin.addCases_left, addCases_last, IsEmpty.forall_iff, Equiv.funUnique_apply,
        Fin.default_eq_zero]
      cases a src <;> cases a dst <;> cases f 0 <;> simp
    rw [hsum]
    simp only [ZHNode.weight_notGate, Fintype.sum_bool]
    cases a src <;> cases a dst <;> norm_num

/-- Accumulator loop expanding all derived nodes (`xSpider`, `notGate`) into Z-spiders and
H-boxes. -/
private noncomputable def expandDerivedAcc {m n : ℕ} :
    ∀ {w : ℕ}, (Fin m → Fin w) → (Fin n → Fin w) →
      List (ZHNode w) → List (ZHNode w) → ZHDiagram m n
  | w, inW, outW, done, [] => ⟨w, inW, outW, done⟩
  | w, inW, outW, done, v :: rest =>
      let step := expandDerivedStep v
      expandDerivedAcc
        (fun i ↦ Fin.castAdd step.1 (inW i))
        (fun j ↦ Fin.castAdd step.1 (outW j))
        (done.map (ZHNode.mapWires (Fin.castAdd step.1)) ++ step.2)
        (rest.map (ZHNode.mapWires (Fin.castAdd step.1)))
termination_by _ _ _ _ rest => rest.length
decreasing_by simp

/-- Expand all derived nodes (`xSpider`, `notGate`) in a `ZHDiagram` into pure Z-spider and
H-box nodes, preserving exact linear-map semantics. -/
private noncomputable def expandAllDerived {m n : ℕ} (D : ZHDiagram m n) : ZHDiagram m n :=
  expandDerivedAcc D.inWire D.outWire [] D.nodes

private theorem expandDerivedAcc_eval {m n : ℕ} :
    ∀ {w : ℕ} (rest : List (ZHNode w)) (inW : Fin m → Fin w) (outW : Fin n → Fin w)
      (done : List (ZHNode w)),
      (expandDerivedAcc inW outW done rest).eval =
        (⟨w, inW, outW, done ++ rest⟩ : ZHDiagram m n).eval
  | _, [], _, _, _ => by simp [expandDerivedAcc]
  | w, v :: rest, inW, outW, done => by
    classical
    simp only [expandDerivedAcc]
    rw [expandDerivedAcc_eval]
    ext y x
    dsimp only [ZHDiagram.eval]
    set step := expandDerivedStep v
    let heqEquiv : BitString (w + step.1) ≃ BitString w × BitString step.1 :=
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).symm.trans
        (Equiv.sumArrowEquivProdArrow _ _ _)
    rw [← Equiv.sum_comp heqEquiv.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcomp_eq : ∀ b : BitString step.1,
        heqEquiv.symm (a, b) = Fin.addCases a b := by
      intro b; funext u
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
      · simp [heqEquiv, Equiv.sumArrowEquivProdArrow, finSumFinEquiv, Fin.addCases_left]
      · simp [heqEquiv, Equiv.sumArrowEquivProdArrow, finSumFinEquiv, Fin.addCases_right]
    simp_rw [hcomp_eq, Fin.addCases_left]
    by_cases hbd : (∀ i, a (inW i) = x i) ∧ (∀ j, a (outW j) = y j)
    · simp only [hbd, implies_true, and_self, ↓reduceIte, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons, List.map_map]
      have hdone : ∀ b : BitString step.1,
          (done.map ((fun u : ZHNode (w + step.1) ↦ u.weight (Fin.addCases a b)) ∘
            ZHNode.mapWires (Fin.castAdd step.1))).prod =
          (done.map fun u ↦ u.weight a).prod := by
        intro b; congr 1; refine List.map_congr_left fun u _ ↦ ?_
        simp only [Function.comp_apply, ZHNode.weight_mapWires]
        congr 1; funext t; dsimp only [Function.comp_apply]; exact Fin.addCases_left t
      have hrest : ∀ b : BitString step.1,
          (rest.map ((fun u : ZHNode (w + step.1) ↦ u.weight (Fin.addCases a b)) ∘
            ZHNode.mapWires (Fin.castAdd step.1))).prod =
          (rest.map fun u ↦ u.weight a).prod := by
        intro b; congr 1; refine List.map_congr_left fun u _ ↦ ?_
        simp only [Function.comp_apply, ZHNode.weight_mapWires]
        congr 1; funext t; dsimp only [Function.comp_apply]; exact Fin.addCases_left t
      simp_rw [hdone, hrest]
      calc
        ∑ b : BitString step.1,
            ((done.map fun u ↦ u.weight a).prod *
              (step.2.map fun u ↦ u.weight (Fin.addCases a b)).prod) *
            (rest.map fun u ↦ u.weight a).prod
            = (done.map fun u ↦ u.weight a).prod *
              (∑ b : BitString step.1,
                (step.2.map fun u ↦ u.weight (Fin.addCases a b)).prod) *
              (rest.map fun u ↦ u.weight a).prod := by
                rw [Finset.mul_sum, Finset.sum_mul]
        _ = (done.map fun u ↦ u.weight a).prod *
              (v.weight a * (rest.map fun u ↦ u.weight a).prod) := by
                rw [expandDerivedStep_sum_weight v a, mul_assoc]
    · simp [hbd]
termination_by _ rest _ _ _ => rest.length
decreasing_by simp

private theorem expandDerivedStep_onlyZH {w : ℕ} (v : ZHNode w) :
    ∀ u ∈ (expandDerivedStep v).2, isZSpiderNode u ∨ isHBoxNode u := by
  cases v with
  | zSpider legs =>
    change ∀ u ∈ [ZHNode.zSpider (legs.map (Fin.castAdd 0))], isZSpiderNode u ∨ isHBoxNode u
    intro u hu
    rw [List.mem_singleton] at hu
    subst hu; exact Or.inl trivial
  | hBox a legs =>
    change ∀ u ∈ [ZHNode.hBox a (legs.map (Fin.castAdd 0))], isZSpiderNode u ∨ isHBoxNode u
    intro u hu
    rw [List.mem_singleton] at hu
    subst hu; exact Or.inr trivial
  | xSpider legs =>
    change ∀ u ∈ ZHNode.hBox (1 / 2 : ℂ) [] ::
      legs.map (fun u ↦ ZHNode.hBox (-1) [Fin.castAdd 1 u, Fin.last w]),
      isZSpiderNode u ∨ isHBoxNode u
    intro u hu
    simp only [List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | ⟨_, _, rfl⟩ <;> exact Or.inr trivial
  | notGate src dst =>
    change ∀ u ∈ [ZHNode.hBox (1 / 2 : ℂ) [], ZHNode.hBox (-1) [Fin.last w],
      ZHNode.hBox (-1) [Fin.castAdd 1 src, Fin.last w],
      ZHNode.hBox (-1) [Fin.castAdd 1 dst, Fin.last w]],
      isZSpiderNode u ∨ isHBoxNode u
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> exact Or.inr trivial

private theorem expandDerivedAcc_onlyZH {m n : ℕ} :
    ∀ {w : ℕ} (rest : List (ZHNode w)) (inW : Fin m → Fin w) (outW : Fin n → Fin w)
      (done : List (ZHNode w)),
      (∀ u ∈ done, isZSpiderNode u ∨ isHBoxNode u) →
      ∀ u ∈ (expandDerivedAcc inW outW done rest).nodes,
        isZSpiderNode u ∨ isHBoxNode u
  | _, [], _, _, _, hdone => by
    rw [expandDerivedAcc]
    exact hdone
  | _, v :: rest, inW, outW, done, hdone => by
    rw [expandDerivedAcc]
    apply expandDerivedAcc_onlyZH
    intro u hu
    rw [List.mem_append] at hu
    rcases hu with hu | hu
    · rw [List.mem_map] at hu
      rcases hu with ⟨u', hu', rfl⟩
      rcases hdone u' hu' with hZ | hH
      · cases u' <;> simp [ZHNode.mapWires, isZSpiderNode] at hZ ⊢
      · cases u' <;> simp [ZHNode.mapWires, isHBoxNode] at hH ⊢
    · exact expandDerivedStep_onlyZH v u hu
termination_by _ rest _ _ _ _ => rest.length
decreasing_by simp

private theorem expandDerivedAcc_numWires_le {m n : ℕ} :
    ∀ {w : ℕ} (rest : List (ZHNode w)) (inW : Fin m → Fin w) (outW : Fin n → Fin w)
      (done : List (ZHNode w)),
      (expandDerivedAcc inW outW done rest).numWires ≤ w + rest.length
  | _, [], _, _, _ => by rw [expandDerivedAcc]; simp
  | _, v :: rest, inW, outW, done => by
    rw [expandDerivedAcc]
    have ih := expandDerivedAcc_numWires_le
      (rest.map (ZHNode.mapWires (Fin.castAdd (expandDerivedStep v).1)))
      (fun i ↦ Fin.castAdd _ (inW i)) (fun j ↦ Fin.castAdd _ (outW j))
      (done.map (ZHNode.mapWires (Fin.castAdd _)) ++ (expandDerivedStep v).2)
    rw [List.length_map] at ih
    have hstep : (expandDerivedStep v).1 ≤ 1 := by
      cases v <;> simp [expandDerivedStep]
    simp only [List.length_cons]
    omega
termination_by _ rest _ _ _ => rest.length
decreasing_by simp

private theorem expandDerivedAcc_nodes_length_le {m n : ℕ} :
    ∀ {w : ℕ} (rest : List (ZHNode w)) (inW : Fin m → Fin w) (outW : Fin n → Fin w)
      (done : List (ZHNode w)),
      (expandDerivedAcc inW outW done rest).nodes.length ≤
        done.length + (rest.map fun v ↦ v.wires.length + 2).sum
  | _, [], _, _, _ => by rw [expandDerivedAcc]; simp
  | _, v :: rest, inW, outW, done => by
    rw [expandDerivedAcc]
    have ih := expandDerivedAcc_nodes_length_le
      (rest.map (ZHNode.mapWires (Fin.castAdd (expandDerivedStep v).1)))
      (fun i ↦ Fin.castAdd _ (inW i)) (fun j ↦ Fin.castAdd _ (outW j))
      (done.map (ZHNode.mapWires (Fin.castAdd _)) ++ (expandDerivedStep v).2)
    rw [List.length_append, List.length_map, List.map_map] at ih
    have hmap_len : (rest.map ((fun u : ZHNode _ ↦ u.wires.length + 2) ∘
        ZHNode.mapWires (Fin.castAdd (expandDerivedStep v).1))) =
        rest.map (fun u ↦ u.wires.length + 2) := by
      refine List.map_congr_left fun u _ ↦ ?_
      simp [ZHNode.wires_mapWires]
    rw [hmap_len] at ih
    have hstep : (expandDerivedStep v).2.length ≤ v.wires.length + 2 := by
      cases v <;> simp [expandDerivedStep, ZHNode.wires_zSpider, ZHNode.wires_hBox,
        ZHNode.wires_xSpider, ZHNode.wires_notGate]
    simp only [List.map_cons, List.sum_cons]
    omega
termination_by _ rest _ _ _ => rest.length
decreasing_by simp

/-! ### Steps 2–5: Quotienting Z-Spider Equivalence Classes and Merging H-Boxes -/

/-- Wire equivalence relation generated by Z-spider incidence in `E`. -/
private def wireEqv {m n : ℕ} (E : ZHDiagram m n) : Fin E.numWires → Fin E.numWires → Prop :=
  Relation.EqvGen fun u v ↦ ∃ legs, ZHNode.zSpider legs ∈ E.nodes ∧ u ∈ legs ∧ v ∈ legs

/-- Quotient of wires by Z-spider fusion equivalence classes. -/
private abbrev WireQuot {m n : ℕ} (E : ZHDiagram m n) : Type := Quot (wireEqv E)

private noncomputable local instance instFintypeWireQuot {m n : ℕ} (E : ZHDiagram m n) :
    Fintype (WireQuot E) := by
  classical
  exact Fintype.ofSurjective (Quot.mk (wireEqv E)) Quot.exists_rep

/-- Steps 2–5 of Lemma 2.6: given a pure Z-spider / H-box diagram `E`, fuse Z-spiders via
wire equivalence classes `(ZS1)`/`(ZS2)`, collapse parallel edges via `lem:sv`, and multiply
H-boxes sharing the same spider set via `(M)`. -/
private noncomputable def compressPureZH {m n : ℕ} (E : ZHDiagram m n) :
    ComplexHypergraphZHData m n :=
  let eQ := Fintype.equivFin (WireQuot E)
  let emptySpiders := E.nodes.countP fun v ↦ match v with | .zSpider [] => true | _ => false
  let k := Fintype.card (WireQuot E) + emptySpiders
  let classOf : Fin E.numWires → Fin k :=
    fun u ↦ Fin.castAdd emptySpiders (eQ (Quot.mk (wireEqv E) u))
  let rawH : List (Finset (Fin k) × ℂ) :=
    E.nodes.filterMap fun v ↦
      match v with
      | .hBox a legs => some (legs.toFinset.image classOf, a)
      | _ => none
  let supports : List (Finset (Fin k)) := (rawH.map Prod.fst).dedup
  { spiders := k
    hboxes := supports.length
    conn := fun h ↦ supports[h]
    label := fun h ↦
      ((rawH.filter fun p ↦ decide (p.1 = supports[h])).map Prod.snd).prod
    inFn := fun i ↦ classOf (E.inWire i)
    outFn := fun j ↦ classOf (E.outWire j)
    conn_injective := fun h₁ h₂ heq ↦ by
      have hnd : supports.Nodup := List.nodup_dedup _
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq) }

private theorem compressPureZH_spiders_le {m n : ℕ} (E : ZHDiagram m n) :
    (compressPureZH E).spiders ≤ E.numWires + E.nodes.length := by
  dsimp only [compressPureZH]
  have hcardQ : Fintype.card (WireQuot E) ≤ E.numWires := by
    simpa using Fintype.card_le_of_surjective (Quot.mk (wireEqv E)) Quot.exists_rep
  have hempty : (E.nodes.countP fun v ↦ match v with | .zSpider [] => true | _ => false) ≤
      E.nodes.length := List.countP_le_length
  omega

private theorem compressPureZH_hboxes_le {m n : ℕ} (E : ZHDiagram m n) :
    (compressPureZH E).hboxes ≤ E.nodes.length := by
  dsimp only [compressPureZH]
  have h1 : ∀ {k : ℕ} (l : List (Finset (Fin k) × ℂ)),
      (l.map Prod.fst).dedup.length ≤ l.length := fun l ↦
    (List.Sublist.length_le (List.dedup_sublist _)).trans (by simp)
  exact (h1 _).trans (List.length_filterMap_le _ E.nodes)

private theorem prod_powBit_filter_partition {α : Type*} [DecidableEq α]
    (raw : List (α × ℂ)) (pred : α → Bool) :
    (raw.map fun p ↦ powBit p.2 (pred p.1)).prod =
      ((raw.map Prod.fst).dedup.map fun S ↦
        powBit (((raw.filter fun p ↦ decide (p.1 = S)).map Prod.snd).prod) (pred S)).prod := by
  have hgen : ∀ (keys : List α), keys.Nodup → (∀ p ∈ raw, p.1 ∈ keys) →
      (keys.map fun S ↦
        powBit (((raw.filter fun p ↦ decide (p.1 = S)).map Prod.snd).prod) (pred S)).prod =
        (raw.map fun p ↦ powBit p.2 (pred p.1)).prod := by
    intro keys hnd hcov
    induction raw with
    | nil =>
      simp only [List.filter_nil, List.map_nil, List.prod_nil]
      exact List.prod_eq_one fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨S, _, rfl⟩
        cases pred S <;> simp
    | cons p t ih =>
      simp only [List.map_cons, List.prod_cons]
      have hcov_t : ∀ q ∈ t, q.1 ∈ keys := fun q hq ↦ hcov q (List.mem_cons_of_mem p hq)
      have hp_mem : p.1 ∈ keys := hcov p (List.mem_cons_self ..)
      rw [← ih hcov_t]
      have hsplit : ∀ (ks : List α), ks.Nodup →
          (ks.map fun S ↦
            powBit ((((p :: t).filter fun q ↦ decide (q.1 = S)).map Prod.snd).prod) (pred S)).prod =
          (if p.1 ∈ ks then powBit p.2 (pred p.1) else 1) *
          (ks.map fun S ↦
            powBit (((t.filter fun q ↦ decide (q.1 = S)).map Prod.snd).prod) (pred S)).prod := by
        intro ks hks
        induction ks with
        | nil => simp
        | cons S ks' ihk =>
          rw [List.nodup_cons] at hks
          simp only [List.map_cons, List.prod_cons, List.mem_cons]
          rw [ihk hks.2, List.filter_cons]
          by_cases hpS : p.1 = S
          · subst hpS
            simp only [decide_true, ↓reduceIte, List.map_cons, List.prod_cons, powBit_mul,
              hks.1, true_or]
            ring
          · simp only [hpS, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
            ring
      rw [hsplit keys hnd]
      simp [hp_mem]
  exact (hgen (raw.map Prod.fst).dedup (List.nodup_dedup _)
    (fun p hp ↦ List.mem_dedup.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))).symm

private theorem compressPureZH_eval {m n : ℕ} (E : ZHDiagram m n)
    (hpure : ∀ v ∈ E.nodes, isZSpiderNode v ∨ isHBoxNode v) :
    (compressPureZH E).eval = E.eval := by
  classical
  ext y x
  dsimp only [compressPureZH]
  rw [ComplexHypergraphZHData.eval_apply, ZHDiagram.eval_apply]
  set eQ := Fintype.equivFin (WireQuot E)
  set emptySpiders := E.nodes.countP fun v ↦ match v with | .zSpider [] => true | _ => false
  set k := Fintype.card (WireQuot E) + emptySpiders
  let classOf : Fin E.numWires → Fin k :=
    fun u ↦ Fin.castAdd emptySpiders (eQ (Quot.mk (wireEqv E) u))
  let hsplitK : BitString k ≃ (WireQuot E → Bool) × BitString emptySpiders :=
    ((Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      (Equiv.prodCongr (Equiv.arrowCongr eQ.symm (Equiv.refl Bool)) (Equiv.refl _))
  rw [← Equiv.sum_comp hsplitK.symm, Fintype.sum_prod_type]
  have happly_class : ∀ (qA : WireQuot E → Bool) (eA : BitString emptySpiders) (u : Fin E.numWires),
      hsplitK.symm (qA, eA) (classOf u) = qA (Quot.mk (wireEqv E) u) := by
    intro qA eA u
    simp [hsplitK, classOf, Equiv.sumArrowEquivProdArrow, finSumFinEquiv]
  set rawH : List (Finset (Fin k) × ℂ) :=
    E.nodes.filterMap fun v ↦
      match v with
      | .hBox a legs => some (legs.toFinset.image classOf, a)
      | _ => none
  set supports : List (Finset (Fin k)) := (rawH.map Prod.fst).dedup
  have hH_prod : ∀ (qA : WireQuot E → Bool) (eA : BitString emptySpiders),
      (∏ h : Fin supports.length,
        if ∀ s ∈ supports[h], hsplitK.symm (qA, eA) s = true
        then ((rawH.filter fun p ↦ decide (p.1 = supports[h])).map Prod.snd).prod else 1) =
      ((E.nodes.filterMap fun v ↦ match v with
        | .hBox a legs => some (ZHNode.hBox a legs)
        | _ => none).map fun v ↦ v.weight (fun u ↦ qA (Quot.mk (wireEqv E) u))).prod := by
    intro qA eA
    have hLHS :
        (∏ h : Fin supports.length,
          if ∀ s ∈ supports[h], hsplitK.symm (qA, eA) s = true
          then ((rawH.filter fun p ↦ decide (p.1 = supports[h])).map Prod.snd).prod else 1) =
        (supports.map fun S ↦
          powBit (((rawH.filter fun p ↦ decide (p.1 = S)).map Prod.snd).prod)
            (decide (∀ s ∈ S, hsplitK.symm (qA, eA) s = true))).prod := by
      rw [← prod_map_finRange]
      have hlist : (supports.map fun S ↦
          powBit (((rawH.filter fun p ↦ decide (p.1 = S)).map Prod.snd).prod)
            (decide (∀ s ∈ S, hsplitK.symm (qA, eA) s = true))) =
          (List.finRange supports.length).map fun h ↦
            if ∀ s ∈ supports[h], hsplitK.symm (qA, eA) s = true
            then ((rawH.filter fun p ↦ decide (p.1 = supports[h])).map Prod.snd).prod else 1 := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp [powBit_decide]
      rw [hlist]
    rw [hLHS, ← prod_powBit_filter_partition rawH
      (fun S ↦ decide (∀ s ∈ S, hsplitK.symm (qA, eA) s = true))]
    have hmap : ∀ l : List (ZHNode E.numWires),
        ((l.filterMap fun v ↦ match v with
          | .hBox a legs => some (legs.toFinset.image classOf, a)
          | _ => none).map fun p ↦
            powBit p.2 (decide (∀ s ∈ p.1, hsplitK.symm (qA, eA) s = true))) =
        ((l.filterMap fun v ↦ match v with
          | .hBox a legs => some (ZHNode.hBox a legs)
          | _ => none).map fun v ↦ v.weight (fun u ↦ qA (Quot.mk (wireEqv E) u))) := by
      intro l
      induction l with
      | nil => simp
      | cons v t ih =>
        cases v with
        | zSpider _ => simp [ih]
        | xSpider _ => simp [ih]
        | notGate _ _ => simp [ih]
        | hBox a legs =>
          dsimp only [List.filterMap]
          simp only [List.map_cons, ih]
          congr 1
          simp only [ZHNode.weight_hBox, powBit_decide, Finset.mem_image,
            List.mem_toFinset, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
            happly_class]
    exact congrArg List.prod (hmap E.nodes)
  have hLHS_simp :
      (∑ qA : WireQuot E → Bool, ∑ eA : BitString emptySpiders,
        if (∀ i, hsplitK.symm (qA, eA) (classOf (E.inWire i)) = x i) ∧
           (∀ j, hsplitK.symm (qA, eA) (classOf (E.outWire j)) = y j)
        then ∏ h : Fin supports.length,
          if ∀ s ∈ supports[h], hsplitK.symm (qA, eA) s = true
          then ((rawH.filter fun p ↦ decide (p.1 = supports[h])).map Prod.snd).prod else 1
        else 0) =
      ∑ qA : WireQuot E → Bool,
        if (∀ i, qA (Quot.mk (wireEqv E) (E.inWire i)) = x i) ∧
           (∀ j, qA (Quot.mk (wireEqv E) (E.outWire j)) = y j)
        then (2 : ℂ) ^ emptySpiders *
          ((E.nodes.filterMap fun v ↦ match v with
            | .hBox a legs => some (ZHNode.hBox a legs)
            | _ => none).map fun v ↦ v.weight (fun u ↦ qA (Quot.mk (wireEqv E) u))).prod
        else 0 := by
    refine Finset.sum_congr rfl fun qA _ ↦ ?_
    simp_rw [happly_class, hH_prod]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> simp
  rw [hLHS_simp]
  have hZ_split : ∀ assign : BitString E.numWires,
      (E.nodes.map fun v ↦ v.weight assign).prod =
      (if ∀ u v, wireEqv E u v → assign u = assign v then (2 : ℂ) ^ emptySpiders else 0) *
      ((E.nodes.filterMap fun v ↦ match v with
        | .hBox a legs => some (ZHNode.hBox a legs)
        | _ => none).map fun v ↦ v.weight assign).prod := by
    intro assign
    have hZ_eval : ∀ (l : List (ZHNode E.numWires)),
        (∀ v ∈ l, isZSpiderNode v ∨ isHBoxNode v) →
        (l.map fun v ↦ v.weight assign).prod =
        (if ∀ legs, ZHNode.zSpider legs ∈ l → ∀ u ∈ legs, ∀ u' ∈ legs, assign u = assign u'
          then (2 : ℂ) ^ (l.countP fun v ↦ match v with | .zSpider [] => true | _ => false)
          else 0) *
        ((l.filterMap fun v ↦ match v with
          | .hBox a legs => some (ZHNode.hBox a legs)
          | _ => none).map fun v ↦ v.weight assign).prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons v t ih =>
        have hvt : isZSpiderNode v ∨ isHBoxNode v := hl v (List.mem_cons_self ..)
        have ht : ∀ u ∈ t, isZSpiderNode u ∨ isHBoxNode u :=
          fun u hu ↦ hl u (List.mem_cons_of_mem v hu)
        rw [List.map_cons, List.prod_cons, ih ht]
        cases v with
        | xSpider _ =>
          rcases hvt with h | h
          · exact absurd h (not_isZSpiderNode_xSpider _)
          · exact absurd h (not_isHBoxNode_xSpider _)
        | notGate _ _ =>
          rcases hvt with h | h
          · exact absurd h (not_isZSpiderNode_notGate _ _)
          · exact absurd h (not_isHBoxNode_notGate _ _)
        | hBox a legs =>
          dsimp only [List.filterMap]
          simp only [List.countP_cons, Bool.false_eq_true, ↓reduceIte, add_zero,
            List.map_cons, List.prod_cons, List.mem_cons, reduceCtorEq, false_or]
          ring
        | zSpider legs =>
          cases legs with
          | nil =>
            simp only [List.countP_cons, ↓reduceIte, List.filterMap_cons_none, List.mem_cons]
            have hw0 : (ZHNode.zSpider ([] : List (Fin E.numWires))).weight assign = 2 := by
              simp [ZHNode.weight_zSpider]; norm_num
            rw [hw0, pow_succ]
            have hiff :
                (∀ l', (ZHNode.zSpider l' = ZHNode.zSpider [] ∨ ZHNode.zSpider l' ∈ t) →
                  ∀ u ∈ l', ∀ u' ∈ l', assign u = assign u') ↔
                (∀ l', ZHNode.zSpider l' ∈ t → ∀ u ∈ l', ∀ u' ∈ l', assign u = assign u') := by
              constructor
              · intro h l' hl'; exact h l' (Or.inr hl')
              · rintro h l' (heq | hl')
                · cases heq; intro u hu; cases hu
                · exact h l' hl'
            rw [if_congr hiff rfl rfl]
            split_ifs <;> ring
          | cons u0 rest =>
            simp only [List.countP_cons, Bool.false_eq_true, ↓reduceIte, add_zero,
              List.filterMap_cons_none, List.mem_cons]
            have hw1 : (ZHNode.zSpider (u0 :: rest)).weight assign =
                if ∀ u ∈ u0 :: rest, ∀ u' ∈ u0 :: rest, assign u = assign u' then 1 else 0 := by
              simp only [ZHNode.weight_zSpider]
              by_cases hc : ∀ u ∈ u0 :: rest, ∀ u' ∈ u0 :: rest, assign u = assign u'
              · simp only [iff_true_intro hc, ↓reduceIte]
                cases h0 : assign u0 with
                | false =>
                  have hF : ∀ u ∈ u0 :: rest, assign u = false := fun u hu ↦
                    (hc u hu u0 (List.mem_cons_self ..)).trans h0
                  have hT : ¬∀ u ∈ u0 :: rest, assign u = true := fun h ↦ by
                    have := h u0 (List.mem_cons_self ..); rw [h0] at this; cases this
                  simp only [show (∀ u ∈ u0 :: rest, assign u = false) ↔ True from
                    iff_true_intro hF, show (∀ u ∈ u0 :: rest, assign u = true) ↔ False from
                    iff_false_intro hT, ↓reduceIte, add_zero]
                | true =>
                  have hT : ∀ u ∈ u0 :: rest, assign u = true := fun u hu ↦
                    (hc u hu u0 (List.mem_cons_self ..)).trans h0
                  have hF : ¬∀ u ∈ u0 :: rest, assign u = false := fun h ↦ by
                    have := h u0 (List.mem_cons_self ..); rw [h0] at this; cases this
                  simp only [show (∀ u ∈ u0 :: rest, assign u = true) ↔ True from
                    iff_true_intro hT, show (∀ u ∈ u0 :: rest, assign u = false) ↔ False from
                    iff_false_intro hF, ↓reduceIte, zero_add]
              · simp only [iff_false_intro hc, ↓reduceIte]
                have hF : ¬∀ u ∈ u0 :: rest, assign u = false := fun h ↦
                  hc fun u hu u' hu' ↦ (h u hu).trans (h u' hu').symm
                have hT : ¬∀ u ∈ u0 :: rest, assign u = true := fun h ↦
                  hc fun u hu u' hu' ↦ (h u hu).trans (h u' hu').symm
                simp only [show (∀ u ∈ u0 :: rest, assign u = false) ↔ False from
                  iff_false_intro hF, show (∀ u ∈ u0 :: rest, assign u = true) ↔ False from
                  iff_false_intro hT, ↓reduceIte, add_zero]
            rw [hw1]
            have hiff :
                (∀ l', (ZHNode.zSpider l' = ZHNode.zSpider (u0 :: rest) ∨ ZHNode.zSpider l' ∈ t) →
                  ∀ u ∈ l', ∀ u' ∈ l', assign u = assign u') ↔
                (∀ u ∈ u0 :: rest, ∀ u' ∈ u0 :: rest, assign u = assign u') ∧
                (∀ l', ZHNode.zSpider l' ∈ t → ∀ u ∈ l', ∀ u' ∈ l', assign u = assign u') := by
              constructor
              · intro h
                exact ⟨h (u0 :: rest) (Or.inl rfl), fun l' hl' ↦ h l' (Or.inr hl')⟩
              · rintro ⟨h1, h2⟩ l' (heq | hl')
                · cases heq; exact h1
                · exact h2 l' hl'
            rw [if_congr hiff rfl rfl]
            split_ifs <;> first | (exfalso; tauto) | ring
    rw [hZ_eval E.nodes hpure]
    have heqv_iff : (∀ u v, wireEqv E u v → assign u = assign v) ↔
        (∀ legs, ZHNode.zSpider legs ∈ E.nodes →
          ∀ u ∈ legs, ∀ u' ∈ legs, assign u = assign u') := by
      constructor
      · intro h legs hmem u hu u' hu'
        exact h u u' (Relation.EqvGen.rel u u' ⟨legs, hmem, hu, hu'⟩)
      · intro h u v huv
        induction huv with
        | rel _ _ hr => rcases hr with ⟨legs, hmem, hu, hv⟩; exact h legs hmem _ hu _ hv
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    rw [if_congr heqv_iff rfl rfl]
  simp_rw [hZ_split]
  symm
  rw [← Finset.sum_filter]
  have hRHS_filt :
      (∑ assign ∈ Finset.univ.filter (fun assign : BitString E.numWires ↦
          (∀ i, assign (E.inWire i) = x i) ∧ (∀ j, assign (E.outWire j) = y j)),
        (if ∀ u v, wireEqv E u v → assign u = assign v then (2 : ℂ) ^ emptySpiders else 0) *
        ((E.nodes.filterMap fun v ↦ match v with
          | .hBox a legs => some (ZHNode.hBox a legs)
          | _ => none).map fun v ↦ v.weight assign).prod) =
      ∑ assign ∈ Finset.univ.filter (fun assign : BitString E.numWires ↦
          ((∀ i, assign (E.inWire i) = x i) ∧ (∀ j, assign (E.outWire j) = y j)) ∧
          (∀ u v, wireEqv E u v → assign u = assign v)),
        (2 : ℂ) ^ emptySpiders *
        ((E.nodes.filterMap fun v ↦ match v with
          | .hBox a legs => some (ZHNode.hBox a legs)
          | _ => none).map fun v ↦ v.weight assign).prod := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun assign _ ↦ ?_
    split_ifs <;> first | (exfalso; tauto) | simp
  rw [hRHS_filt]
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun qA u ↦ qA (Quot.mk (wireEqv E) u)) ?_ ?_ ?_ ?_
  · intro qA hqA
    rw [Finset.mem_filter] at hqA ⊢
    exact ⟨Finset.mem_univ _, hqA.2, fun u v huv ↦ congrArg qA (Quot.sound huv)⟩
  · intro q₁ _ q₂ _ h
    funext q
    induction q using Quot.ind with
    | _ u => exact congrFun h u
  · intro assign hassign
    rw [Finset.mem_coe, Finset.mem_filter] at hassign
    refine ⟨Quot.lift assign hassign.2.2, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hassign.2.1⟩
  · intro _ _; rfl

/-! ### Lemma 2.6 (`lem:ZH-to-hypergraph`, `main.tex:421-426`) -/

/-- Constructive algorithm of Lemma 2.6 (`lem:ZH-to-hypergraph`, `main.tex:421-426`) producing
combinatorial hypergraph-like ZH data from any open `ZHDiagram`. -/
noncomputable def toHypergraphData {m n : ℕ} (D : ZHDiagram m n) :
    ComplexHypergraphZHData m n :=
  compressPureZH (expandAllDerived D)

/-- Constructive algorithm of Lemma 2.6 (`lem:ZH-to-hypergraph`) producing an open `ZHDiagram`
in hypergraph-like normal form. -/
noncomputable def toHypergraphLike {m n : ℕ} (D : ZHDiagram m n) : ZHDiagram m n :=
  (toHypergraphData D).toZHDiagram

/-- Lemma 2.6 (`lem:ZH-to-hypergraph`, `main.tex:421-426`):
every ZH-diagram can be efficiently transformed into an equivalent hypergraph-like ZH-diagram
(preserving exact linear-map semantics, satisfying all 5 conditions of Definition 2.3, with
number of spiders and H-boxes bounded linearly in the input wires and node arities). -/
theorem lem_zh_to_hypergraph {m n : ℕ} (D : ZHDiagram m n) :
    D.toHypergraphLike.IsHypergraphLike ∧
    D.toHypergraphLike.eval = D.eval ∧
    (D.toHypergraphData).spiders ≤
      D.numWires + D.nodes.length + (D.nodes.map fun v ↦ v.wires.length + 2).sum ∧
    (D.toHypergraphData).hboxes ≤ (D.nodes.map fun v ↦ v.wires.length + 2).sum := by
  set E := expandAllDerived D
  have hpure : ∀ v ∈ E.nodes, isZSpiderNode v ∨ isHBoxNode v :=
    expandDerivedAcc_onlyZH D.nodes D.inWire D.outWire [] (fun _ h ↦ by cases h)
  have hEeval : E.eval = D.eval := by
    simpa only [E, expandAllDerived, List.nil_append] using
      expandDerivedAcc_eval D.nodes D.inWire D.outWire []
  have hWle : E.numWires ≤ D.numWires + D.nodes.length :=
    expandDerivedAcc_numWires_le D.nodes D.inWire D.outWire []
  have hNle : E.nodes.length ≤ (D.nodes.map fun v ↦ v.wires.length + 2).sum := by
    simpa only [E, expandAllDerived, List.length_nil, zero_add] using
      expandDerivedAcc_nodes_length_le D.nodes D.inWire D.outWire []
  refine ⟨ComplexHypergraphZHData.toZHDiagram_isHypergraphLike _, ?_, ?_, ?_⟩
  · rw [toHypergraphLike, ComplexHypergraphZHData.eval_toZHDiagram, toHypergraphData,
      compressPureZH_eval E hpure, hEeval]
  · have hs := compressPureZH_spiders_le E
    change (compressPureZH E).spiders ≤ _
    omega
  · have hh := compressPureZH_hboxes_le E
    change (compressPureZH E).hboxes ≤ _
    omega

end ZHDiagram

end Papers.arxiv_2003_13564
