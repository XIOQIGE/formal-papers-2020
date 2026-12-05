module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Gordeev, E. H. Haeusler, "Proof
   Compression and NP Versus PSPACE II: Addendum", arXiv:2011.09262,
   https://arxiv.org/abs/2011.09262, DOI: https://doi.org/10.18788/0138-0680.2022.01. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup

/-!
# Core Definitions for Gordeev–Haeusler (arXiv:2011.09262)

Foundational definitions for *Proof Compression and NP Versus PSPACE II: Addendum*
(`arXiv:2011.09262`):

- Purely implicational formulas `ImpFormula`, tree-like `NMTree` and DAG-like `NMDag`
  natural deduction systems for minimal logic (`NM_→`), weight, height, distinct-formula
  weight, quasi-polynomiality (Definition 1), and closed-thread proofs (Definition 2).
- The statement of Theorem 3 (`Theorem3Compression`), later refuted under standard Lean axioms
  in `HrubesDisproof.lean`.
- Classical semantics, symbol weight, subformulas, height, normality, minimality, and balanced
  conjunctions/disjunctions on `Cslib.Logic.PL.Proposition` and
  `Cslib.Logic.PL.NaturalDeduction.Derivation`.
-/

public section

namespace Papers.arxiv_2011_09262

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

/-! ### 1. Purely Implicational Minimal Logic (`NM_→`) — Definitions 1 and 2 -/

/-- Purely implicational propositional formulas (built from atoms and `→`). -/
inductive ImpFormula (α : Type*) : Type _ where
  /-- Propositional variable / atom. -/
  | atom (a : α) : ImpFormula α
  /-- Implication `A → B`. -/
  | imp (A B : ImpFormula α) : ImpFormula α
deriving DecidableEq, Repr

namespace ImpFormula

variable {α β : Type*}

/-- Total number of symbols (atoms and implication connectives) in an implicational formula. -/
@[expose] def weight : ImpFormula α → ℕ
  | atom _ => 1
  | imp A B => A.weight + B.weight + 1

@[simp] theorem weight_atom (a : α) : (atom a).weight = 1 := rfl
@[simp] theorem weight_imp (A B : ImpFormula α) :
    (imp A B).weight = A.weight + B.weight + 1 := rfl

theorem weight_pos (A : ImpFormula α) : 0 < A.weight := by
  cases A <;> simp [weight]

/-- Embed an implicational formula into `Cslib.Logic.PL.Proposition`. -/
@[expose] def toProp : ImpFormula α → Proposition α
  | atom a => .atom a
  | imp A B => .imp A.toProp B.toProp

@[simp] theorem toProp_atom (a : α) : (atom a).toProp = .atom a := rfl
@[simp] theorem toProp_imp (A B : ImpFormula α) :
    (imp A B).toProp = .imp A.toProp B.toProp := rfl

/-- Map atoms across a function. -/
@[expose] def map (f : α → β) : ImpFormula α → ImpFormula β
  | atom a => atom (f a)
  | imp A B => imp (A.map f) (B.map f)

@[simp] theorem map_atom (f : α → β) (a : α) : (atom a).map f = atom (f a) := rfl
@[simp] theorem map_imp (f : α → β) (A B : ImpFormula α) :
    (imp A B).map f = imp (A.map f) (B.map f) := rfl

@[simp] theorem weight_map (f : α → β) (A : ImpFormula α) : (A.map f).weight = A.weight := by
  induction A with
  | atom _ => rfl
  | imp A B ihA ihB => simp [weight, ihA, ihB]

/-- Substitute atoms by implicational formulas. -/
@[expose] def subst (f : α → ImpFormula β) : ImpFormula α → ImpFormula β
  | atom a => f a
  | imp A B => imp (A.subst f) (B.subst f)

/-- Right-associated chain of implications `A₁ → A₂ → ... → Aₖ → B`. -/
@[expose] def imps : List (ImpFormula α) → ImpFormula α → ImpFormula α
  | [], B => B
  | A :: As, B => imp A (imps As B)

@[simp] theorem imps_nil (B : ImpFormula α) : imps [] B = B := rfl
@[simp] theorem imps_cons (A : ImpFormula α) (As : List (ImpFormula α)) (B : ImpFormula α) :
    imps (A :: As) B = imp A (imps As B) := rfl

theorem weight_imps (As : List (ImpFormula α)) (B : ImpFormula α) :
    (imps As B).weight = (As.map weight).sum + B.weight + As.length := by
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [imps_cons, weight_imp, List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

/-- All subformulas of an implicational formula (as a list). -/
@[expose] def subformulas : ImpFormula α → List (ImpFormula α)
  | atom a => [atom a]
  | imp A B => imp A B :: (A.subformulas ++ B.subformulas)

@[simp] theorem subformulas_atom (a : α) : (atom a).subformulas = [atom a] := rfl
@[simp] theorem subformulas_imp (A B : ImpFormula α) :
    (imp A B).subformulas = imp A B :: (A.subformulas ++ B.subformulas) := rfl

theorem self_mem_subformulas (A : ImpFormula α) : A ∈ A.subformulas := by
  cases A <;> simp [subformulas]

theorem subformulas_length_le_weight (A : ImpFormula α) :
    A.subformulas.length ≤ A.weight := by
  induction A with
  | atom _ => simp [subformulas]
  | imp A B ihA ihB =>
    simp only [subformulas, List.length_cons, List.length_append, weight_imp]
    omega

theorem weight_le_of_mem_subformulas {A B : ImpFormula α} (h : A ∈ B.subformulas) :
    A.weight ≤ B.weight := by
  induction B with
  | atom _ =>
    simp only [subformulas, List.mem_singleton] at h
    subst h; exact le_rfl
  | imp C D ihC ihD =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h
    rcases h with rfl | hC | hD
    · exact le_rfl
    · have := ihC hC; simp only [weight_imp]; omega
    · have := ihD hD; simp only [weight_imp]; omega

theorem mem_subformulas_of_mem_imps {As : List (ImpFormula α)} {B C : ImpFormula α}
    (h : C ∈ As) : C ∈ (imps As B).subformulas := by
  induction As with
  | nil => cases h
  | cons A As ih =>
    simp only [imps_cons, subformulas, List.mem_cons, List.mem_append]
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr (Or.inl (self_mem_subformulas C))
    · exact Or.inr (Or.inr (ih h))

theorem subformulas_imps_tail {As : List (ImpFormula α)} {B C : ImpFormula α}
    (h : C ∈ B.subformulas) : C ∈ (imps As B).subformulas := by
  induction As with
  | nil => exact h
  | cons A As ih =>
    simp only [imps_cons, subformulas, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr ih)

theorem subformulas_trans {A B C : ImpFormula α} (h1 : A ∈ B.subformulas)
    (h2 : B ∈ C.subformulas) : A ∈ C.subformulas := by
  induction C with
  | atom _ =>
    simp only [subformulas, List.mem_singleton] at h2
    subst h2; exact h1
  | imp D E ihD ihE =>
    simp only [subformulas, List.mem_cons, List.mem_append] at h2 ⊢
    rcases h2 with rfl | hD | hE
    · simp only [subformulas, List.mem_cons, List.mem_append] at h1
      exact h1
    · exact Or.inr (Or.inl (ihD hD))
    · exact Or.inr (Or.inr (ihE hE))

end ImpFormula

/-- Tree-like `NM_→`-deduction (Prawitz-style natural deduction for purely implicational
minimal logic). -/
inductive NMTree (α : Type*) : Type _ where
  /-- Assumption leaf with formula `A`. -/
  | leaf (A : ImpFormula α) : NMTree α
  /-- Implication introduction `(→I)` discharging assumption `A` to conclude `A → B`. -/
  | impI (A : ImpFormula α) (d : NMTree α) : NMTree α
  /-- Implication elimination `(→E)` with major premise `d₁` (`A → B`) and minor `d₂` (`A`). -/
  | impE (d₁ d₂ : NMTree α) : NMTree α
deriving Repr

namespace NMTree

variable {α β : Type*}

/-- Root formula (conclusion) of a tree-like `NM_→`-deduction. -/
@[expose] def conclusion : NMTree α → ImpFormula α
  | leaf A => A
  | impI A d => .imp A d.conclusion
  | impE d₁ _ =>
    match d₁.conclusion with
    | .imp _ B => B
    | A => A

@[simp] theorem conclusion_leaf (A : ImpFormula α) : (leaf A).conclusion = A := rfl
@[simp] theorem conclusion_impI (A : ImpFormula α) (d : NMTree α) :
    (impI A d).conclusion = .imp A d.conclusion := rfl
@[simp] theorem conclusion_impE (d₁ d₂ : NMTree α) :
    (impE d₁ d₂).conclusion =
      match d₁.conclusion with
      | .imp _ B => B
      | A => A := rfl
theorem conclusion_impE_of_eq {d₁ d₂ : NMTree α} {A B : ImpFormula α}
    (h : d₁.conclusion = .imp A B) : (impE d₁ d₂).conclusion = B := by
  simp [h]

/-- Local rule soundness of a tree-like `NM_→`-deduction: every `(→E)` has major premise
`A → B` and minor premise `A`. -/
@[expose] def LocallyCorrect : NMTree α → Prop
  | leaf _ => True
  | impI _ d => d.LocallyCorrect
  | impE d₁ d₂ =>
    d₁.LocallyCorrect ∧ d₂.LocallyCorrect ∧
      ∃ B, d₁.conclusion = .imp d₂.conclusion B

@[simp] theorem locallyCorrect_leaf (A : ImpFormula α) : (leaf A).LocallyCorrect := trivial
theorem locallyCorrect_impI (A : ImpFormula α) (d : NMTree α) :
    (impI A d).LocallyCorrect ↔ d.LocallyCorrect := Iff.rfl
theorem locallyCorrect_impE (d₁ d₂ : NMTree α) :
    (impE d₁ d₂).LocallyCorrect ↔
      d₁.LocallyCorrect ∧ d₂.LocallyCorrect ∧ ∃ B, d₁.conclusion = .imp d₂.conclusion B :=
  Iff.rfl

/-- Height of a tree-like `NM_→`-deduction (leaves have height `0`). -/
@[expose] def height : NMTree α → ℕ
  | leaf _ => 0
  | impI _ d => d.height + 1
  | impE d₁ d₂ => max d₁.height d₂.height + 1

@[simp] theorem height_leaf (A : ImpFormula α) : (leaf A).height = 0 := rfl
@[simp] theorem height_impI (A : ImpFormula α) (d : NMTree α) :
    (impI A d).height = d.height + 1 := rfl
@[simp] theorem height_impE (d₁ d₂ : NMTree α) :
    (impE d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

/-- Weight (total number of symbols across all node formulas) of a tree-like deduction. -/
@[expose] def weight : NMTree α → ℕ
  | leaf A => A.weight
  | impI A d => (ImpFormula.imp A d.conclusion).weight + d.weight
  | impE d₁ d₂ => (impE d₁ d₂).conclusion.weight + d₁.weight + d₂.weight

/-- List of all formula occurrences in a tree-like deduction. -/
@[expose] def formulas : NMTree α → List (ImpFormula α)
  | leaf A => [A]
  | impI A d => ImpFormula.imp A d.conclusion :: d.formulas
  | impE d₁ d₂ => (impE d₁ d₂).conclusion :: (d₁.formulas ++ d₂.formulas)

@[simp] theorem formulas_leaf (A : ImpFormula α) : (leaf A).formulas = [A] := rfl
@[simp] theorem formulas_impI (A : ImpFormula α) (d : NMTree α) :
    (impI A d).formulas = ImpFormula.imp A d.conclusion :: d.formulas := rfl
@[simp] theorem formulas_impE (d₁ d₂ : NMTree α) :
    (impE d₁ d₂).formulas = (impE d₁ d₂).conclusion :: (d₁.formulas ++ d₂.formulas) := rfl

/-- Total weight of distinct formulas occurring in a tree-like deduction (Definition 1). -/
@[expose] def distinctFormulaWeight [DecidableEq α] (d : NMTree α) : ℕ :=
  ∑ φ ∈ d.formulas.toFinset, φ.weight

/-- Quasi-polynomiality measure `height + distinctFormulaWeight` from Definition 1. -/
@[expose] def quasiWeight [DecidableEq α] (d : NMTree α) : ℕ :=
  d.height + d.distinctFormulaWeight

theorem quasiWeight_eq [DecidableEq α] (d : NMTree α) :
    d.quasiWeight = d.height + d.distinctFormulaWeight := rfl

/-- Whether every maximal thread from the root to a leaf `A` is closed by an `(→I)` node
with conclusion `A → B` discharging `A` (Definition 2, parameterized by the list `discharged`
of assumptions already discharged below the current node). -/
@[expose] def ThreadsClosed (discharged : List (ImpFormula α)) : NMTree α → Prop
  | leaf A => A ∈ discharged
  | impI A d => d.ThreadsClosed (A :: discharged)
  | impE d₁ d₂ => d₁.ThreadsClosed discharged ∧ d₂.ThreadsClosed discharged

@[simp] theorem threadsClosed_leaf (dis : List (ImpFormula α)) (A : ImpFormula α) :
    (leaf A).ThreadsClosed dis ↔ A ∈ dis := Iff.rfl
theorem threadsClosed_impI (dis : List (ImpFormula α)) (A : ImpFormula α) (d : NMTree α) :
    (impI A d).ThreadsClosed dis ↔ d.ThreadsClosed (A :: dis) := Iff.rfl
theorem threadsClosed_impE (dis : List (ImpFormula α)) (d₁ d₂ : NMTree α) :
    (impE d₁ d₂).ThreadsClosed dis ↔ d₁.ThreadsClosed dis ∧ d₂.ThreadsClosed dis := Iff.rfl

/-- Definition 2: a tree-like `NM_→`-deduction is a *proof* of its root-formula iff it is
locally correct and every maximal thread connecting the root with a leaf is closed. -/
@[expose] def IsProof (d : NMTree α) : Prop :=
  d.LocallyCorrect ∧ d.ThreadsClosed []

theorem isProof_iff (d : NMTree α) :
    d.IsProof ↔ d.LocallyCorrect ∧ d.ThreadsClosed [] := Iff.rfl

/-- Prawitz normality for tree-like `NM_→`-deductions: no `(→I)` is the major premise of
an `(→E)`. -/
@[expose] def IsNormal : NMTree α → Prop
  | leaf _ => True
  | impI _ d => d.IsNormal
  | impE d₁ d₂ =>
    d₁.IsNormal ∧ d₂.IsNormal ∧
      match d₁ with
      | impI _ _ => False
      | _ => True

@[simp] theorem isNormal_leaf (A : ImpFormula α) : (leaf A).IsNormal := trivial
theorem isNormal_impI (A : ImpFormula α) (d : NMTree α) :
    (impI A d).IsNormal ↔ d.IsNormal := Iff.rfl
theorem isNormal_impE (d₁ d₂ : NMTree α) :
    (impE d₁ d₂).IsNormal ↔
      d₁.IsNormal ∧ d₂.IsNormal ∧ (match d₁ with | impI _ _ => False | _ => True) :=
  Iff.rfl

/-- Map atoms across an `NMTree`. -/
@[expose] def map (f : α → β) : NMTree α → NMTree β
  | leaf A => leaf (A.map f)
  | impI A d => impI (A.map f) (d.map f)
  | impE d₁ d₂ => impE (d₁.map f) (d₂.map f)

theorem conclusion_map (f : α → β) (d : NMTree α) :
    (d.map f).conclusion = d.conclusion.map f := by
  induction d with
  | leaf _ => rfl
  | impI _ _ ih => simp [map, conclusion, ih]
  | impE d₁ d₂ ih₁ _ =>
    simp only [map, conclusion, ih₁]
    cases h : d₁.conclusion <;> simp [ImpFormula.map]

theorem height_map (f : α → β) (d : NMTree α) : (d.map f).height = d.height := by
  induction d <;> simp [map, height, *]

theorem formulas_map (f : α → β) (d : NMTree α) :
    (d.map f).formulas = d.formulas.map (ImpFormula.map f) := by
  induction d with
  | leaf _ => rfl
  | impI A d ih => simp [map, formulas, conclusion_map, ih]
  | impE d₁ d₂ ih₁ ih₂ =>
    simp only [map, formulas, ih₁, ih₂, List.map_cons, List.map_append]
    congr 1
    simpa [map] using conclusion_map f (impE d₁ d₂)

theorem locallyCorrect_map (f : α → β) {d : NMTree α} (h : d.LocallyCorrect) :
    (d.map f).LocallyCorrect := by
  induction d with
  | leaf _ => trivial
  | impI _ _ ih => exact ih h
  | impE d₁ d₂ ih₁ ih₂ =>
    rcases h with ⟨h1, h2, B, hB⟩
    exact ⟨ih₁ h1, ih₂ h2, B.map f, by rw [conclusion_map, conclusion_map, hB]; rfl⟩

theorem threadsClosed_map (f : α → β) {dis : List (ImpFormula α)} {d : NMTree α}
    (h : d.ThreadsClosed dis) : (d.map f).ThreadsClosed (dis.map (ImpFormula.map f)) := by
  induction d generalizing dis with
  | leaf A => exact List.mem_map_of_mem h
  | impI A d ih => exact ih h
  | impE d₁ d₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

theorem isProof_map (f : α → β) {d : NMTree α} (h : d.IsProof) : (d.map f).IsProof :=
  ⟨locallyCorrect_map f h.1, threadsClosed_map f h.2⟩

theorem isNormal_map (f : α → β) {d : NMTree α} (h : d.IsNormal) : (d.map f).IsNormal := by
  induction d with
  | leaf _ => trivial
  | impI _ _ ih => exact ih h
  | impE d₁ d₂ ih₁ ih₂ =>
    refine ⟨ih₁ h.1, ih₂ h.2.1, ?_⟩
    cases d₁ <;> simp_all [map, IsNormal]

theorem distinctFormulaWeight_le_of_subformulas [DecidableEq α] {d : NMTree α}
    {ρ : ImpFormula α} (hsub : ∀ φ ∈ d.formulas, φ ∈ ρ.subformulas) :
    d.distinctFormulaWeight ≤ ρ.weight * ρ.weight := by
  unfold distinctFormulaWeight
  have hsubF : d.formulas.toFinset ⊆ ρ.subformulas.toFinset := by
    intro φ hφ
    exact List.mem_toFinset.mpr (hsub φ (List.mem_toFinset.mp hφ))
  calc
    ∑ φ ∈ d.formulas.toFinset, φ.weight
      ≤ ∑ φ ∈ ρ.subformulas.toFinset, φ.weight :=
        Finset.sum_le_sum_of_subset hsubF
    _ ≤ ∑ _φ ∈ ρ.subformulas.toFinset, ρ.weight :=
        Finset.sum_le_sum fun φ hφ =>
          ImpFormula.weight_le_of_mem_subformulas (List.mem_toFinset.mp hφ)
    _ = ρ.subformulas.toFinset.card * ρ.weight := by simp
    _ ≤ ρ.subformulas.length * ρ.weight :=
        Nat.mul_le_mul_right _ (List.toFinset_card_le _)
    _ ≤ ρ.weight * ρ.weight :=
        Nat.mul_le_mul_right _ (ImpFormula.subformulas_length_le_weight ρ)

theorem distinctFormulaWeight_map_le [DecidableEq α] [DecidableEq β] (f : α → β) (d : NMTree α) :
    (d.map f).distinctFormulaWeight ≤ d.distinctFormulaWeight := by
  unfold distinctFormulaWeight
  have himg : (d.map f).formulas.toFinset = d.formulas.toFinset.image (ImpFormula.map f) := by
    ext φ
    simp [formulas_map]
  rw [himg]
  calc
    ∑ φ ∈ d.formulas.toFinset.image (ImpFormula.map f), φ.weight
      ≤ ∑ φ ∈ d.formulas.toFinset, (φ.map f).weight :=
        Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = ∑ φ ∈ d.formulas.toFinset, φ.weight := by simp

end NMTree

/-- Local rule at a node of a DAG-like `NM_→`-deduction. -/
inductive DagRule (n : ℕ) (α : Type*) : Type _ where
  /-- Assumption leaf. -/
  | leaf : DagRule n α
  /-- `(→I)` discharging `A` from premise `p` (with formula `B`) to conclude `A → B`. -/
  | impI (p : Fin n) (A B : ImpFormula α) : DagRule n α
  /-- `(→E)` from major premise `major` (`A → B`) and minor premise `minor` (`A`). -/
  | impE (major minor : Fin n) (A B : ImpFormula α) : DagRule n α
deriving Repr

/-- DAG-like `NM_→`-deduction (Definitions 1 and 2). -/
structure NMDag (α : Type*) where
  /-- Number of nodes in the DAG. -/
  numNodes : ℕ
  /-- Root node (conclusion). -/
  root : Fin numNodes
  /-- Formula labelling each node. -/
  formula : Fin numNodes → ImpFormula α
  /-- Local inference rule at each node. -/
  rule : Fin numNodes → DagRule numNodes α
  /-- Every node's formula and premises match its rule. -/
  valid : ∀ u : Fin numNodes, match rule u with
    | .leaf => True
    | .impI p A B => formula u = .imp A B ∧ formula p = B
    | .impE major minor A B =>
        formula u = B ∧ formula major = .imp A B ∧ formula minor = A
  /-- Acyclicity: premises have strictly smaller topological rank. -/
  acyclic : ∃ rank : Fin numNodes → ℕ,
    ∀ u : Fin numNodes, match rule u with
      | .leaf => True
      | .impI p _ _ => rank p < rank u
      | .impE major minor _ _ => rank major < rank u ∧ rank minor < rank u

namespace NMDag

variable {α : Type*}

/-- Conclusion (root formula) of a DAG-like `NM_→`-deduction. -/
@[expose] def conclusion (G : NMDag α) : ImpFormula α :=
  G.formula G.root

theorem conclusion_eq (G : NMDag α) : G.conclusion = G.formula G.root := rfl

/-- Weight (total number of symbols across all nodes) of a DAG-like deduction. -/
@[expose] def weight (G : NMDag α) : ℕ :=
  ∑ u : Fin G.numNodes, (G.formula u).weight

/-- Immediate premise relation: `G.Edge u v` holds when `v` is a premise of `u`. -/
@[expose] def Edge (G : NMDag α) (u v : Fin G.numNodes) : Prop :=
  match G.rule u with
  | .leaf => False
  | .impI p _ _ => v = p
  | .impE major minor _ _ => v = major ∨ v = minor

theorem edge_of_impI {G : NMDag α} {u p : Fin G.numNodes} {A B : ImpFormula α}
    (hr : G.rule u = .impI p A B) : G.Edge u p := by simp [Edge, hr]

theorem edge_of_impE_left {G : NMDag α} {u maj min : Fin G.numNodes} {A B : ImpFormula α}
    (hr : G.rule u = .impE maj min A B) : G.Edge u maj := by simp [Edge, hr]

theorem edge_of_impE_right {G : NMDag α} {u maj min : Fin G.numNodes} {A B : ImpFormula α}
    (hr : G.rule u = .impE maj min A B) : G.Edge u min := by simp [Edge, hr]

theorem exists_rank_lt_of_edge (G : NMDag α) :
    ∃ rank : Fin G.numNodes → ℕ, ∀ u v : Fin G.numNodes, G.Edge u v → rank v < rank u := by
  rcases G.acyclic with ⟨rank, hrank⟩
  refine ⟨rank, fun u v he => ?_⟩
  have hu := hrank u
  unfold Edge at he
  revert he hu
  cases G.rule u with
  | leaf => intro he _; exact False.elim he
  | impI p _ _ => rintro rfl hu; exact hu
  | impE maj min _ _ =>
    rintro (rfl | rfl) ⟨h1, h2⟩
    · exact h1
    · exact h2

/-- Inductive characterization of whether there exists an undischarged thread from `u` to
a leaf labelled `A` that never passes through an `(→I)` node with conclusion `A → B`. -/
inductive UndischargedPath (G : NMDag α) (A : ImpFormula α) : Fin G.numNodes → Prop where
  | leaf (u : Fin G.numNodes) (hleaf : G.rule u = .leaf) (hform : G.formula u = A) :
      UndischargedPath G A u
  | impI {u p : Fin G.numNodes} {C B : ImpFormula α}
      (hrule : G.rule u = .impI p C B) (hne : C ≠ A)
      (hp : UndischargedPath G A p) : UndischargedPath G A u
  | impE_left {u major minor : Fin G.numNodes} {C B : ImpFormula α}
      (hrule : G.rule u = .impE major minor C B)
      (hm : UndischargedPath G A major) : UndischargedPath G A u
  | impE_right {u major minor : Fin G.numNodes} {C B : ImpFormula α}
      (hrule : G.rule u = .impE major minor C B)
      (hm : UndischargedPath G A minor) : UndischargedPath G A u

/-- Map atoms across a `DagRule`. -/
@[expose] def DagRule.map {n : ℕ} {α β : Type*} (f : α → β) : DagRule n α → DagRule n β
  | .leaf => .leaf
  | .impI p A B => .impI p (A.map f) (B.map f)
  | .impE major minor A B => .impE major minor (A.map f) (B.map f)

/-- Definition 2: a DAG-like `NM_→`-deduction is a *proof* of its root-formula iff every
maximal thread from `root` to a leaf `A` is closed by an `(→I)` node discharging `A`, i.e.,
no leaf formula `A` has an undischarged path from `root`. -/
@[expose] def IsProof (G : NMDag α) : Prop :=
  ∀ A : ImpFormula α, ¬ G.UndischargedPath A G.root

/-- Map atoms across an `NMDag`. -/
@[expose] def map {β : Type*} (f : α → β) (G : NMDag α) : NMDag β where
  numNodes := G.numNodes
  root := G.root
  formula u := (G.formula u).map f
  rule u := DagRule.map f (G.rule u)
  valid u := by
    have hv := G.valid u
    cases hr : G.rule u <;> simp_all [DagRule.map]
  acyclic := by
    rcases G.acyclic with ⟨rank, hrank⟩
    refine ⟨rank, fun u => ?_⟩
    have hr0 := hrank u
    cases hr : G.rule u <;> simp_all [DagRule.map]

@[simp] theorem conclusion_map {β : Type*} (f : α → β) (G : NMDag α) :
    (G.map f).conclusion = G.conclusion.map f := rfl

@[simp] theorem weight_map {β : Type*} (f : α → β) (G : NMDag α) :
    (G.map f).weight = G.weight := by
  simp only [weight, map, ImpFormula.weight_map]
  rfl

theorem undischargedPath_of_map {β : Type*} (f : α → β) (G : NMDag α)
    {B : ImpFormula β} {u : Fin (G.map f).numNodes}
    (hp : (G.map f).UndischargedPath B u) :
    ∃ A : ImpFormula α, A.map f = B ∧ G.UndischargedPath A u := by
  induction hp with
  | leaf u hleaf hform =>
    refine ⟨G.formula u, hform, ?_⟩
    refine UndischargedPath.leaf (G := G) u ?_ rfl
    change DagRule.map f (G.rule u) = .leaf at hleaf
    revert hleaf
    cases G.rule u <;> intro hleaf <;> dsimp only [DagRule.map] at hleaf <;> cases hleaf
    rfl
  | @impI u p' C' B' hrule hne _ ih =>
    rcases ih with ⟨A, rfl, hA⟩
    refine ⟨A, rfl, ?_⟩
    change DagRule.map f (G.rule u) = .impI p' C' B' at hrule
    revert hrule
    cases hr : G.rule u <;> intro hrule <;> dsimp only [DagRule.map] at hrule <;> cases hrule
    exact UndischargedPath.impI (G := G) hr (fun h => hne (congrArg (ImpFormula.map f) h)) hA
  | @impE_left u maj' min' C' B' hrule _ ih =>
    rcases ih with ⟨A, rfl, hA⟩
    refine ⟨A, rfl, ?_⟩
    change DagRule.map f (G.rule u) = .impE maj' min' C' B' at hrule
    revert hrule
    cases hr : G.rule u <;> intro hrule <;> dsimp only [DagRule.map] at hrule <;> cases hrule
    exact UndischargedPath.impE_left (G := G) hr hA
  | @impE_right u maj' min' C' B' hrule _ ih =>
    rcases ih with ⟨A, rfl, hA⟩
    refine ⟨A, rfl, ?_⟩
    change DagRule.map f (G.rule u) = .impE maj' min' C' B' at hrule
    revert hrule
    cases hr : G.rule u <;> intro hrule <;> dsimp only [DagRule.map] at hrule <;> cases hrule
    exact UndischargedPath.impE_right (G := G) hr hA

theorem isProof_map {β : Type*} (f : α → β) {G : NMDag α} (hG : G.IsProof) :
    (G.map f).IsProof := by
  intro B hp
  rcases undischargedPath_of_map f G hp with ⟨A, _, hA⟩
  exact hG A hA

end NMDag

/-- Statement of **Theorem 3** (Addendum, L113–116 & Appendix L454–459):
every quasi-polynomial family of tree-like `NM_→`-proofs is compressible into polynomial
DAG-like `NM_→`-proofs. Refuted under standard Lean axioms in `HrubesDisproof.lean`. -/
@[expose] def Theorem3Compression : Prop :=
  ∀ p : Polynomial ℕ, ∃ q : Polynomial ℕ,
    ∀ {α : Type} [DecidableEq α] (ρ : ImpFormula α) (d : NMTree α),
      d.conclusion = ρ → d.IsProof → d.quasiWeight ≤ p.eval ρ.weight →
      ∃ G : NMDag α, G.conclusion = ρ ∧ G.IsProof ∧ G.weight ≤ q.eval ρ.weight

/-- Specialization of Theorem 3 to countable atom type `ℕ`. -/
@[expose] def Theorem3CompressionNat : Prop :=
  ∀ p : Polynomial ℕ, ∃ q : Polynomial ℕ,
    ∀ (ρ : ImpFormula ℕ) (d : NMTree ℕ),
      d.conclusion = ρ → d.IsProof → d.quasiWeight ≤ p.eval ρ.weight →
      ∃ G : NMDag ℕ, G.conclusion = ρ ∧ G.IsProof ∧ G.weight ≤ q.eval ρ.weight

/-! ### 2. Classical Semantics, Height, and Normality for `Cslib` Natural Deduction -/

/-- Classical Boolean evaluation of a `Cslib.Logic.PL.Proposition`. -/
@[expose] def propEval {α : Type*} (σ : α → Bool) : Proposition α → Bool
  | .atom a => σ a
  | .falsum => false
  | .and A B => propEval σ A && propEval σ B
  | .or A B => propEval σ A || propEval σ B
  | .imp A B => !propEval σ A || propEval σ B

@[simp] theorem propEval_atom {α : Type*} (σ : α → Bool) (a : α) :
    propEval σ (.atom a) = σ a := rfl
@[simp] theorem propEval_falsum {α : Type*} (σ : α → Bool) :
    propEval σ .falsum = false := rfl
@[simp] theorem propEval_bot {α : Type*} (σ : α → Bool) :
    propEval σ (⊥ : Proposition α) = false := rfl
@[simp] theorem propEval_top {α : Type*} (σ : α → Bool) :
    propEval σ (⊤ : Proposition α) = true := rfl
@[simp] theorem propEval_and {α : Type*} (σ : α → Bool) (A B : Proposition α) :
    propEval σ (.and A B) = (propEval σ A && propEval σ B) := rfl
@[simp] theorem propEval_or {α : Type*} (σ : α → Bool) (A B : Proposition α) :
    propEval σ (.or A B) = (propEval σ A || propEval σ B) := rfl
@[simp] theorem propEval_imp {α : Type*} (σ : α → Bool) (A B : Proposition α) :
    propEval σ (.imp A B) = (!propEval σ A || propEval σ B) := rfl
@[simp] theorem propEval_hasAnd {α : Type*} (σ : α → Bool) (A B : Proposition α) :
    propEval σ (Cslib.Logic.HasAnd.and A B) = (propEval σ A && propEval σ B) := rfl
@[simp] theorem propEval_hasOr {α : Type*} (σ : α → Bool) (A B : Proposition α) :
    propEval σ (Cslib.Logic.HasOr.or A B) = (propEval σ A || propEval σ B) := rfl
@[simp] theorem propEval_hasImp {α : Type*} (σ : α → Bool) (A B : Proposition α) :
    propEval σ (Cslib.Logic.HasImp.imp A B) = (!propEval σ A || propEval σ B) := rfl

/-- Symbol weight of a `Cslib.Logic.PL.Proposition`. -/
@[expose] def propWeight {α : Type*} : Proposition α → ℕ
  | .atom _ => 1
  | .falsum => 1
  | .and A B => propWeight A + propWeight B + 1
  | .or A B => propWeight A + propWeight B + 1
  | .imp A B => propWeight A + propWeight B + 1

@[simp] theorem propWeight_atom {α : Type*} (a : α) : propWeight (.atom a) = 1 := rfl
@[simp] theorem propWeight_falsum {α : Type*} : propWeight (.falsum : Proposition α) = 1 := rfl
@[simp] theorem propWeight_bot {α : Type*} : propWeight (⊥ : Proposition α) = 1 := rfl
theorem propWeight_top {α : Type*} : propWeight (⊤ : Proposition α) = 3 := rfl
@[simp] theorem propWeight_and {α : Type*} (A B : Proposition α) :
    propWeight (.and A B) = propWeight A + propWeight B + 1 := rfl
@[simp] theorem propWeight_or {α : Type*} (A B : Proposition α) :
    propWeight (.or A B) = propWeight A + propWeight B + 1 := rfl
@[simp] theorem propWeight_imp {α : Type*} (A B : Proposition α) :
    propWeight (.imp A B) = propWeight A + propWeight B + 1 := rfl
@[simp] theorem propWeight_hasAnd {α : Type*} (A B : Proposition α) :
    propWeight (Cslib.Logic.HasAnd.and A B) = propWeight A + propWeight B + 1 := rfl
@[simp] theorem propWeight_hasOr {α : Type*} (A B : Proposition α) :
    propWeight (Cslib.Logic.HasOr.or A B) = propWeight A + propWeight B + 1 := rfl
@[simp] theorem propWeight_hasImp {α : Type*} (A B : Proposition α) :
    propWeight (Cslib.Logic.HasImp.imp A B) = propWeight A + propWeight B + 1 := rfl

theorem propWeight_pos {α : Type*} (A : Proposition α) : 0 < propWeight A := by
  cases A <;> simp [propWeight]

/-- All subformulas of a `Cslib.Logic.PL.Proposition`. -/
@[expose] def propSubformulas {α : Type*} : Proposition α → List (Proposition α)
  | .atom a => [.atom a]
  | .falsum => [.falsum]
  | .and A B => .and A B :: (propSubformulas A ++ propSubformulas B)
  | .or A B => .or A B :: (propSubformulas A ++ propSubformulas B)
  | .imp A B => .imp A B :: (propSubformulas A ++ propSubformulas B)

@[simp] theorem propSubformulas_atom {α : Type*} (a : α) :
    propSubformulas (.atom a) = [.atom a] := rfl
@[simp] theorem propSubformulas_falsum {α : Type*} :
    propSubformulas (.falsum : Proposition α) = [.falsum] := rfl
@[simp] theorem propSubformulas_bot {α : Type*} :
    propSubformulas (⊥ : Proposition α) = [.falsum] := rfl
@[simp] theorem propSubformulas_and {α : Type*} (A B : Proposition α) :
    propSubformulas (.and A B) = .and A B :: (propSubformulas A ++ propSubformulas B) := rfl
@[simp] theorem propSubformulas_or {α : Type*} (A B : Proposition α) :
    propSubformulas (.or A B) = .or A B :: (propSubformulas A ++ propSubformulas B) := rfl
@[simp] theorem propSubformulas_imp {α : Type*} (A B : Proposition α) :
    propSubformulas (.imp A B) = .imp A B :: (propSubformulas A ++ propSubformulas B) := rfl
@[simp] theorem propSubformulas_hasAnd {α : Type*} (A B : Proposition α) :
    propSubformulas (Cslib.Logic.HasAnd.and A B) =
      .and A B :: (propSubformulas A ++ propSubformulas B) := rfl
@[simp] theorem propSubformulas_hasOr {α : Type*} (A B : Proposition α) :
    propSubformulas (Cslib.Logic.HasOr.or A B) =
      .or A B :: (propSubformulas A ++ propSubformulas B) := rfl
@[simp] theorem propSubformulas_hasImp {α : Type*} (A B : Proposition α) :
    propSubformulas (Cslib.Logic.HasImp.imp A B) =
      .imp A B :: (propSubformulas A ++ propSubformulas B) := rfl

theorem self_mem_propSubformulas {α : Type*} (A : Proposition α) : A ∈ propSubformulas A := by
  cases A <;> simp [propSubformulas]

theorem propSubformulas_trans {α : Type*} {A B C : Proposition α}
    (h1 : A ∈ propSubformulas B) (h2 : B ∈ propSubformulas C) : A ∈ propSubformulas C := by
  induction C with
  | atom _ =>
    simp only [propSubformulas, List.mem_singleton] at h2; subst h2; exact h1
  | falsum =>
    simp only [propSubformulas, List.mem_singleton] at h2; subst h2; exact h1
  | and D E ihD ihE =>
    simp only [propSubformulas, List.mem_cons, List.mem_append] at h2 ⊢
    rcases h2 with rfl | hD | hE
    · simp only [propSubformulas, List.mem_cons, List.mem_append] at h1; exact h1
    · exact Or.inr (Or.inl (ihD hD))
    · exact Or.inr (Or.inr (ihE hE))
  | or D E ihD ihE =>
    simp only [propSubformulas, List.mem_cons, List.mem_append] at h2 ⊢
    rcases h2 with rfl | hD | hE
    · simp only [propSubformulas, List.mem_cons, List.mem_append] at h1; exact h1
    · exact Or.inr (Or.inl (ihD hD))
    · exact Or.inr (Or.inr (ihE hE))
  | imp D E ihD ihE =>
    simp only [propSubformulas, List.mem_cons, List.mem_append] at h2 ⊢
    rcases h2 with rfl | hD | hE
    · simp only [propSubformulas, List.mem_cons, List.mem_append] at h1; exact h1
    · exact Or.inr (Or.inl (ihD hD))
    · exact Or.inr (Or.inr (ihE hE))

theorem propSubformulas_length_le_weight {α : Type*} (A : Proposition α) :
    (propSubformulas A).length ≤ propWeight A := by
  induction A with
  | atom _ => simp [propSubformulas, propWeight]
  | falsum => simp [propSubformulas, propWeight]
  | and A B ihA ihB =>
    simp only [propSubformulas, List.length_cons, List.length_append, propWeight]; omega
  | or A B ihA ihB =>
    simp only [propSubformulas, List.length_cons, List.length_append, propWeight]; omega
  | imp A B ihA ihB =>
    simp only [propSubformulas, List.length_cons, List.length_append, propWeight]; omega

/-- Height of a `Cslib.Logic.PL.NaturalDeduction.Derivation`. -/
@[expose] def derivHeight {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} : Derivation T Γ A → ℕ
  | .ax _ => 0
  | .ass _ => 0
  | .efq _ d => derivHeight d + 1
  | .andI d₁ d₂ => max (derivHeight d₁) (derivHeight d₂) + 1
  | .andE₁ d => derivHeight d + 1
  | .andE₂ d => derivHeight d + 1
  | .orI₁ d => derivHeight d + 1
  | .orI₂ d => derivHeight d + 1
  | .orE d d₁ d₂ => max (derivHeight d) (max (derivHeight d₁) (derivHeight d₂)) + 1
  | .impI _ d => derivHeight d + 1
  | .impE d₁ d₂ => max (derivHeight d₁) (derivHeight d₂) + 1

@[simp] theorem derivHeight_ax {Atom : Type*} {i : DecidableEq Atom}
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A : Proposition Atom} (h : A ∈ T) :
    @derivHeight Atom i T Γ A (@Derivation.ax Atom i T Γ A h) = 0 := rfl
@[simp] theorem derivHeight_ass {Atom : Type*} {i : DecidableEq Atom}
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A : Proposition Atom} (h : A ∈ Γ) :
    @derivHeight Atom i T Γ A (@Derivation.ass Atom i T Γ A h) = 0 := rfl
@[simp] theorem derivHeight_efq {Atom : Type*} {i : DecidableEq Atom}
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} (A : Proposition Atom) (d) :
    @derivHeight Atom i T Γ A (@Derivation.efq Atom i T Γ A d) =
      @derivHeight Atom i T Γ ⊥ d + 1 := rfl
@[simp] theorem derivHeight_andI {Atom : Type*} {i : DecidableEq Atom}
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A B : Proposition Atom} (d₁ d₂) :
    @derivHeight Atom i T Γ _ (@Derivation.andI Atom i T Γ A B d₁ d₂) =
      max (@derivHeight Atom i T Γ A d₁) (@derivHeight Atom i T Γ B d₂) + 1 := rfl
@[simp] theorem derivHeight_andE₁ {Atom : Type*} {i : DecidableEq Atom}
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A B : Proposition Atom} (d) :
    @derivHeight Atom i T Γ A (@Derivation.andE₁ Atom i T Γ A B d) =
      @derivHeight Atom i T Γ _ d + 1 := rfl
@[simp] theorem derivHeight_andE₂ {Atom : Type*} {i : DecidableEq Atom}
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A B : Proposition Atom} (d) :
    @derivHeight Atom i T Γ B (@Derivation.andE₂ Atom i T Γ A B d) =
      @derivHeight Atom i T Γ _ d + 1 := rfl
@[simp] theorem derivHeight_orI₁ {Atom : Type*} {i : DecidableEq Atom}
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A B : Proposition Atom} (d) :
    @derivHeight Atom i T Γ _ (@Derivation.orI₁ Atom i T Γ A B d) =
      @derivHeight Atom i T Γ A d + 1 := rfl
@[simp] theorem derivHeight_orI₂ {Atom : Type*} {i : DecidableEq Atom}
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A B : Proposition Atom} (d) :
    @derivHeight Atom i T Γ _ (@Derivation.orI₂ Atom i T Γ A B d) =
      @derivHeight Atom i T Γ B d + 1 := rfl
@[simp] theorem derivHeight_orE {Atom : Type*} {i : DecidableEq Atom}
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A B C : Proposition Atom} (d d₁ d₂) :
    @derivHeight Atom i T Γ C (@Derivation.orE Atom i T Γ A B C d d₁ d₂) =
      max (@derivHeight Atom i T Γ _ d)
        (max (@derivHeight Atom i T _ C d₁) (@derivHeight Atom i T _ C d₂)) + 1 := rfl
@[simp] theorem derivHeight_impI {Atom : Type*} {i : DecidableEq Atom}
    {T : Set (Proposition Atom)} {A B : Proposition Atom} (Γ : Ctx Atom) (d) :
    @derivHeight Atom i T Γ _ (@Derivation.impI Atom i T A B Γ d) =
      @derivHeight Atom i T _ B d + 1 := rfl
@[simp] theorem derivHeight_impE {Atom : Type*} {i : DecidableEq Atom}
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} {A B : Proposition Atom} (d₁ d₂) :
    @derivHeight Atom i T Γ B (@Derivation.impE Atom i T Γ A B d₁ d₂) =
      max (@derivHeight Atom i T Γ _ d₁) (@derivHeight Atom i T Γ A d₂) + 1 := rfl

/-- Whether a `Derivation` ends in a pure elimination-head (assumption or elimination rule,
neither an introduction rule nor `orE`/`efq`/`ax`). -/
@[expose] def derivIsElimChain {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} : Derivation T Γ A → Prop
  | .ass _ => True
  | .andE₁ _ => True
  | .andE₂ _ => True
  | .impE _ _ => True
  | _ => False

/-- Full Prawitz normality for `Cslib.Logic.PL.NaturalDeduction.Derivation`: every elimination
major premise is a pure elimination chain (no introduction rule, `orE`, `efq`, or `ax`
is the major premise of any elimination rule). -/
@[expose] def derivIsNormal {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} : Derivation T Γ A → Prop
  | .ax _ => True
  | .ass _ => True
  | .efq _ d => derivIsNormal d
  | .andI d₁ d₂ => derivIsNormal d₁ ∧ derivIsNormal d₂
  | .andE₁ d => derivIsNormal d ∧ derivIsElimChain d
  | .andE₂ d => derivIsNormal d ∧ derivIsElimChain d
  | .orI₁ d => derivIsNormal d
  | .orI₂ d => derivIsNormal d
  | .orE d d₁ d₂ => derivIsNormal d ∧ derivIsNormal d₁ ∧ derivIsNormal d₂ ∧ derivIsElimChain d
  | .impI _ d => derivIsNormal d
  | .impE d₁ d₂ => derivIsNormal d₁ ∧ derivIsNormal d₂ ∧ derivIsElimChain d₁

/-- Minimal-logic fragment predicate: the derivation uses neither `ax` nor `efq`. -/
@[expose] def derivIsMinimal {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {A : Proposition Atom} : Derivation T Γ A → Prop
  | .ax _ => False
  | .ass _ => True
  | .efq _ _ => False
  | .andI d₁ d₂ => derivIsMinimal d₁ ∧ derivIsMinimal d₂
  | .andE₁ d => derivIsMinimal d
  | .andE₂ d => derivIsMinimal d
  | .orI₁ d => derivIsMinimal d
  | .orI₂ d => derivIsMinimal d
  | .orE d d₁ d₂ => derivIsMinimal d ∧ derivIsMinimal d₁ ∧ derivIsMinimal d₂
  | .impI _ d => derivIsMinimal d
  | .impE d₁ d₂ => derivIsMinimal d₁ ∧ derivIsMinimal d₂

theorem derivIsNormal_impI {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {A B : Proposition Atom} (Γ : Ctx Atom) (d : Derivation T (insert A Γ) B) :
    derivIsNormal (Derivation.impI Γ d) ↔ derivIsNormal d := Iff.rfl

theorem derivIsMinimal_impI {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {A B : Proposition Atom} (Γ : Ctx Atom) (d : Derivation T (insert A Γ) B) :
    derivIsMinimal (Derivation.impI Γ d) ↔ derivIsMinimal d := Iff.rfl

/-- Classical soundness of `Cslib` intuitionistic natural deduction `Derivation (IPL Atom)`. -/
theorem derivation_sound {Atom : Type*} [DecidableEq Atom] {Γ : Ctx Atom} {A : Proposition Atom}
    (d : Derivation (IPL Atom) Γ A) (σ : Atom → Bool)
    (hΓ : ∀ B ∈ Γ, propEval σ B = true) : propEval σ A = true := by
  induction d with
  | ax h => exact False.elim h
  | ass h => exact hΓ _ h
  | efq _ _ ih =>
    have hbot := ih hΓ
    simp [propEval_bot] at hbot
  | andI _ _ ih₁ ih₂ =>
    simp [propEval_hasAnd, ih₁ hΓ, ih₂ hΓ]
  | andE₁ _ ih =>
    have h := ih hΓ
    simp only [propEval_hasAnd, Bool.and_eq_true] at h
    exact h.1
  | andE₂ _ ih =>
    have h := ih hΓ
    simp only [propEval_hasAnd, Bool.and_eq_true] at h
    exact h.2
  | orI₁ _ ih =>
    simp [propEval_hasOr, ih hΓ]
  | orI₂ _ ih =>
    simp [propEval_hasOr, ih hΓ]
  | orE _ _ _ ih ih₁ ih₂ =>
    have h := ih hΓ
    simp only [propEval_hasOr, Bool.or_eq_true] at h
    rcases h with hA | hB
    · refine ih₁ fun C hC => ?_
      simp only [Finset.mem_insert] at hC
      rcases hC with rfl | hC
      · exact hA
      · exact hΓ C hC
    · refine ih₂ fun C hC => ?_
      simp only [Finset.mem_insert] at hC
      rcases hC with rfl | hC
      · exact hB
      · exact hΓ C hC
  | @impI A₁ _ _ _ ih =>
    simp only [propEval_hasImp, Bool.or_eq_true, Bool.not_eq_true']
    by_cases hA : propEval σ A₁ = true
    · right
      refine ih fun C hC => ?_
      simp only [Finset.mem_insert] at hC
      rcases hC with rfl | hC
      · exact hA
      · exact hΓ C hC
    · left; exact Bool.eq_false_iff.mpr hA
  | impE _ _ ih₁ ih₂ =>
    have h1 := ih₁ hΓ
    have h2 := ih₂ hΓ
    simp only [propEval_hasImp, h2, Bool.not_true, Bool.false_or] at h1
    exact h1

/-! ### 3. Balanced Conjunctions & Disjunctions on `Proposition` -/

/-- Balanced binary conjunction over a list of propositions (returns `⊤` on `[]`). -/
@[expose] def balAnd {Atom : Type*} : List (Proposition Atom) → Proposition Atom
  | [] => ⊤
  | [A] => A
  | A :: B :: rest =>
    let half := (A :: B :: rest).length / 2
    .and (balAnd ((A :: B :: rest).take half)) (balAnd ((A :: B :: rest).drop half))
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- Balanced binary disjunction over a list of propositions (returns `⊥` on `[]`). -/
@[expose] def balOr {Atom : Type*} : List (Proposition Atom) → Proposition Atom
  | [] => ⊥
  | [A] => A
  | A :: B :: rest =>
    let half := (A :: B :: rest).length / 2
    .or (balOr ((A :: B :: rest).take half)) (balOr ((A :: B :: rest).drop half))
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

@[simp] theorem balAnd_nil {Atom : Type*} : balAnd ([] : List (Proposition Atom)) = ⊤ :=
  balAnd.eq_1
@[simp] theorem balAnd_singleton {Atom : Type*} (A : Proposition Atom) : balAnd [A] = A :=
  balAnd.eq_2 A
theorem balAnd_cons_cons {Atom : Type*} (A B : Proposition Atom)
    (rest : List (Proposition Atom)) :
    balAnd (A :: B :: rest) =
      .and (balAnd ((A :: B :: rest).take ((A :: B :: rest).length / 2)))
        (balAnd ((A :: B :: rest).drop ((A :: B :: rest).length / 2))) :=
  balAnd.eq_3 A B rest

private theorem balList_ind {α : Type*} {P : List α → Prop} (l : List α)
    (hnil : P []) (hsing : ∀ a, P [a])
    (hsplit : ∀ a b (rest : List α),
      (a :: b :: rest).take ((a :: b :: rest).length / 2) ≠ [] →
      (a :: b :: rest).drop ((a :: b :: rest).length / 2) ≠ [] →
      P ((a :: b :: rest).take ((a :: b :: rest).length / 2)) →
      P ((a :: b :: rest).drop ((a :: b :: rest).length / 2)) →
      P (a :: b :: rest)) : P l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind k ih =>
    match l with
    | [] => exact hnil
    | [a] => exact hsing a
    | a :: b :: rest =>
      let half := (a :: b :: rest).length / 2
      have h1 : ((a :: b :: rest).take half).length < k := by
        simp only [half, List.length_take, List.length_cons] at *; omega
      have h2 : ((a :: b :: rest).drop half).length < k := by
        simp only [half, List.length_drop, List.length_cons] at *; omega
      have hne1 : (a :: b :: rest).take half ≠ [] := by
        intro he; have := congrArg List.length he
        simp only [List.length_take, List.length_cons, List.length_nil, half] at this; omega
      have hne2 : (a :: b :: rest).drop half ≠ [] := by
        intro he; have := congrArg List.length he
        simp only [List.length_drop, List.length_cons, List.length_nil, half] at this; omega
      exact hsplit a b rest hne1 hne2 (ih _ h1 _ rfl) (ih _ h2 _ rfl)

theorem propEval_balAnd {Atom : Type*} (σ : Atom → Bool) (l : List (Proposition Atom)) :
    propEval σ (balAnd l) = true ↔ ∀ A ∈ l, propEval σ A = true := by
  refine balList_ind (P := fun l => propEval σ (balAnd l) = true ↔ ∀ A ∈ l, propEval σ A = true)
    l (by simp) (by simp) fun A B rest _ _ ih1 ih2 => ?_
  rw [balAnd.eq_3, propEval_and, Bool.and_eq_true, ih1, ih2]
  constructor
  · rintro ⟨ht, hd⟩ C hC
    have hsplit := List.take_append_drop ((A :: B :: rest).length / 2) (A :: B :: rest)
    rw [← hsplit, List.mem_append] at hC
    exact hC.elim (ht C) (hd C)
  · intro hall
    exact ⟨fun C hC => hall C (List.mem_of_mem_take hC),
      fun C hC => hall C (List.mem_of_mem_drop hC)⟩

theorem propEval_balOr {Atom : Type*} (σ : Atom → Bool) (l : List (Proposition Atom)) :
    propEval σ (balOr l) = true ↔ ∃ A ∈ l, propEval σ A = true := by
  refine balList_ind (P := fun l => propEval σ (balOr l) = true ↔ ∃ A ∈ l, propEval σ A = true)
    l (by simp [balOr]) (by simp [balOr]) fun A B rest _ _ ih1 ih2 => ?_
  rw [balOr.eq_3, propEval_or, Bool.or_eq_true, ih1, ih2]
  constructor
  · rintro (⟨C, hC, hv⟩ | ⟨C, hC, hv⟩)
    · exact ⟨C, List.mem_of_mem_take hC, hv⟩
    · exact ⟨C, List.mem_of_mem_drop hC, hv⟩
  · rintro ⟨C, hC, hv⟩
    have hsplit := List.take_append_drop ((A :: B :: rest).length / 2) (A :: B :: rest)
    rw [← hsplit, List.mem_append] at hC
    exact hC.elim (fun h => Or.inl ⟨C, h, hv⟩) (fun h => Or.inr ⟨C, h, hv⟩)

theorem propWeight_balAnd_of_ne_nil {Atom : Type*} {l : List (Proposition Atom)} (hl : l ≠ []) :
    propWeight (balAnd l) + 1 = (l.map propWeight).sum + l.length := by
  revert hl
  refine balList_ind
    (P := fun l => l ≠ [] → propWeight (balAnd l) + 1 = (l.map propWeight).sum + l.length)
    l (fun h => absurd rfl h) (fun A _ => by simp) fun A B rest hne1 hne2 ih1 ih2 _ => ?_
  let half := (A :: B :: rest).length / 2
  have hsum : (((A :: B :: rest).take half).map propWeight).sum +
      (((A :: B :: rest).drop half).map propWeight).sum =
      ((A :: B :: rest).map propWeight).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have hlen : ((A :: B :: rest).take half).length +
      ((A :: B :: rest).drop half).length = (A :: B :: rest).length := by
    rw [← List.length_append, List.take_append_drop]
  have r1 := ih1 hne1
  have r2 := ih2 hne2
  dsimp only [half] at hsum hlen
  rw [balAnd.eq_3, propWeight_and]
  omega

theorem propWeight_balAnd_le {Atom : Type*} (l : List (Proposition Atom)) :
    propWeight (balAnd l) ≤ (l.map propWeight).sum + l.length + 3 := by
  by_cases hl : l = []
  · subst hl; simp [propWeight_top]
  · have := propWeight_balAnd_of_ne_nil hl; omega

theorem propWeight_balOr_of_ne_nil {Atom : Type*} {l : List (Proposition Atom)} (hl : l ≠ []) :
    propWeight (balOr l) + 1 = (l.map propWeight).sum + l.length := by
  revert hl
  refine balList_ind
    (P := fun l => l ≠ [] → propWeight (balOr l) + 1 = (l.map propWeight).sum + l.length)
    l (fun h => absurd rfl h) (fun A _ => by simp [balOr]) fun A B rest hne1 hne2 ih1 ih2 _ => ?_
  let half := (A :: B :: rest).length / 2
  have hsum : (((A :: B :: rest).take half).map propWeight).sum +
      (((A :: B :: rest).drop half).map propWeight).sum =
      ((A :: B :: rest).map propWeight).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have hlen : ((A :: B :: rest).take half).length +
      ((A :: B :: rest).drop half).length = (A :: B :: rest).length := by
    rw [← List.length_append, List.take_append_drop]
  have r1 := ih1 hne1
  have r2 := ih2 hne2
  dsimp only [half] at hsum hlen
  rw [balOr.eq_3, propWeight_or]
  omega

theorem propWeight_balOr_le {Atom : Type*} (l : List (Proposition Atom)) :
    propWeight (balOr l) ≤ (l.map propWeight).sum + l.length + 1 := by
  by_cases hl : l = []
  · subst hl; simp [balOr]
  · have := propWeight_balOr_of_ne_nil hl; omega

private theorem deriv_cast_spec {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {X Y : Proposition Atom} (h : X = Y) (d : Derivation T Γ X) :
    derivIsNormal (h ▸ d) = derivIsNormal d ∧
    derivIsMinimal (h ▸ d) = derivIsMinimal d ∧
    derivIsElimChain (h ▸ d) = derivIsElimChain d ∧
    derivHeight (h ▸ d) = derivHeight d := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Raw data function extracting any member `A ∈ l` from `balAnd l` via `andE₁`/`andE₂`. -/
def derivBalAndElimRaw {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} : (l : List (Proposition Atom)) → {A : Proposition Atom} →
    Derivation T Γ (balAnd l) → A ∈ l → Derivation T Γ A
  | [], _, _, hA => nomatch hA
  | [B], A, d, hA => ((balAnd.eq_2 B).trans (List.mem_singleton.mp hA).symm) ▸ d
  | B :: C :: rest, A, d, hA =>
    let l := B :: C :: rest
    let half := l.length / 2
    have hEq : balAnd l = Cslib.Logic.HasAnd.and (balAnd (l.take half)) (balAnd (l.drop half)) :=
      balAnd.eq_3 B C rest
    let d0 : Derivation T Γ
        (Cslib.Logic.HasAnd.and (balAnd (l.take half)) (balAnd (l.drop half))) := hEq ▸ d
    if ht : A ∈ l.take half then
      derivBalAndElimRaw (l.take half) (Derivation.andE₁ d0) ht
    else
      have hd : A ∈ l.drop half := by
        have hsplit := List.take_append_drop half l
        have hA' : A ∈ l := hA
        rw [← hsplit, List.mem_append] at hA'
        exact hA'.resolve_left ht
      derivBalAndElimRaw (l.drop half) (Derivation.andE₂ d0) hd
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

theorem derivBalAndElimRaw_spec {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} (l : List (Proposition Atom)) {A : Proposition Atom}
    (d : Derivation T Γ (balAnd l)) (hA : A ∈ l)
    (hn : derivIsNormal d) (hm : derivIsMinimal d) (he : derivIsElimChain d) :
    derivIsNormal (derivBalAndElimRaw l d hA) ∧
      derivIsMinimal (derivBalAndElimRaw l d hA) ∧
      derivIsElimChain (derivBalAndElimRaw l d hA) ∧
      derivHeight (derivBalAndElimRaw l d hA) ≤ derivHeight d + Nat.clog 2 l.length := by
  induction hk : l.length using Nat.strong_induction_on generalizing l Γ with
  | ind k ih =>
    match l with
    | [] => cases hA
    | [B] =>
      have hEq : balAnd [B] = A := (balAnd.eq_2 B).trans (List.mem_singleton.mp hA).symm
      have hs := deriv_cast_spec hEq d
      simp only [derivBalAndElimRaw]
      exact ⟨hs.1.symm ▸ hn, hs.2.1.symm ▸ hm, hs.2.2.1.symm ▸ he,
        by rw [hs.2.2.2]; exact Nat.le_add_right _ _⟩
    | B :: C :: rest =>
      subst hk
      have h1 : ((B :: C :: rest).take ((B :: C :: rest).length / 2)).length <
          (B :: C :: rest).length := by
        simp only [List.length_take, List.length_cons]; omega
      have h2 : ((B :: C :: rest).drop ((B :: C :: rest).length / 2)).length <
          (B :: C :: rest).length := by
        simp only [List.length_drop, List.length_cons]; omega
      have hclog : Nat.clog 2 (((B :: C :: rest).length + 1) / 2) + 1 ≤
          Nat.clog 2 (B :: C :: rest).length := by
        have hl2 : 1 < (B :: C :: rest).length := by simp
        have hc := Nat.clog_of_one_lt (b := 2) (n := (B :: C :: rest).length) (by omega) hl2
        rw [show ((B :: C :: rest).length + 2 - 1) / 2 =
          ((B :: C :: rest).length + 1) / 2 by omega] at hc
        omega
      have hEq : balAnd (B :: C :: rest) =
          Cslib.Logic.HasAnd.and
            (balAnd ((B :: C :: rest).take ((B :: C :: rest).length / 2)))
            (balAnd ((B :: C :: rest).drop ((B :: C :: rest).length / 2))) :=
        balAnd.eq_3 B C rest
      have hs0 := deriv_cast_spec hEq d
      let d0 : Derivation T Γ
          (Cslib.Logic.HasAnd.and
            (balAnd ((B :: C :: rest).take ((B :: C :: rest).length / 2)))
            (balAnd ((B :: C :: rest).drop ((B :: C :: rest).length / 2)))) := hEq ▸ d
      rw [derivBalAndElimRaw]
      split_ifs with ht
      · have hstep := ih _ h1 _
          (Derivation.andE₁ d0) ht
          (by simp only [derivIsNormal, d0]; exact ⟨hs0.1.symm ▸ hn, hs0.2.2.1.symm ▸ he⟩)
          (by simp only [derivIsMinimal, d0]; exact hs0.2.1.symm ▸ hm)
          (by simp [derivIsElimChain]) rfl
        refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_⟩
        have hh := hstep.2.2.2
        have hlt : ((B :: C :: rest).take ((B :: C :: rest).length / 2)).length ≤
            ((B :: C :: rest).length + 1) / 2 := by
          simp only [List.length_take, List.length_cons]; omega
        have hcm := Nat.clog_mono_right 2 hlt
        refine le_trans hh ?_
        simp only [derivHeight, d0]
        rw [hs0.2.2.2]
        omega
      · have hd : A ∈ (B :: C :: rest).drop ((B :: C :: rest).length / 2) := by
          have hsplit := List.take_append_drop ((B :: C :: rest).length / 2) (B :: C :: rest)
          rw [← hsplit, List.mem_append] at hA
          exact hA.resolve_left ht
        have hstep := ih _ h2 _
          (Derivation.andE₂ d0) hd
          (by simp only [derivIsNormal, d0]; exact ⟨hs0.1.symm ▸ hn, hs0.2.2.1.symm ▸ he⟩)
          (by simp only [derivIsMinimal, d0]; exact hs0.2.1.symm ▸ hm)
          (by simp [derivIsElimChain]) rfl
        refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_⟩
        have hh := hstep.2.2.2
        have hlt : ((B :: C :: rest).drop ((B :: C :: rest).length / 2)).length ≤
            ((B :: C :: rest).length + 1) / 2 := by
          simp only [List.length_drop, List.length_cons]; omega
        have hcm := Nat.clog_mono_right 2 hlt
        refine le_trans hh ?_
        simp only [derivHeight, d0]
        rw [hs0.2.2.2]
        omega

/-- Bundled extraction of any member `A ∈ l` from `balAnd l` via `andE₁`/`andE₂`. -/
def derivBalAndElim {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} (l : List (Proposition Atom)) {A : Proposition Atom}
    (d : Derivation T Γ (balAnd l)) (hA : A ∈ l)
    (hn : derivIsNormal d) (hm : derivIsMinimal d) (he : derivIsElimChain d) :
    { e : Derivation T Γ A //
      derivIsNormal e ∧ derivIsMinimal e ∧ derivIsElimChain e ∧
        derivHeight e ≤ derivHeight d + Nat.clog 2 l.length } :=
  ⟨derivBalAndElimRaw l d hA, derivBalAndElimRaw_spec l d hA hn hm he⟩

/-- Weakening preserves normality, minimality, elimination-chain head, and height. -/
theorem derivWeaken_spec {Atom : Type*} [DecidableEq Atom] {T T' : Set (Proposition Atom)}
    {Γ Δ : Ctx Atom} {A : Proposition Atom} (hAx : T ⊆ T') (hCtx : Γ ⊆ Δ)
    (d : Derivation T Γ A) :
    (derivIsNormal d → derivIsNormal (d.weaken hAx hCtx)) ∧
    (derivIsMinimal d → derivIsMinimal (d.weaken hAx hCtx)) ∧
    (derivIsElimChain d → derivIsElimChain (d.weaken hAx hCtx)) ∧
    derivHeight (d.weaken hAx hCtx) = derivHeight d := by
  induction d generalizing T' Δ with
  | ax _ => exact ⟨id, id, id, rfl⟩
  | ass _ => exact ⟨id, id, id, rfl⟩
  | efq _ _ ih =>
    have h := ih hAx hCtx
    exact ⟨h.1, id, id, congrArg (· + 1) h.2.2.2⟩
  | andI _ _ ih₁ ih₂ =>
    have h1 := ih₁ hAx hCtx; have h2 := ih₂ hAx hCtx
    exact ⟨fun ⟨a, b⟩ => ⟨h1.1 a, h2.1 b⟩, fun ⟨a, b⟩ => ⟨h1.2.1 a, h2.2.1 b⟩, id,
      show max _ _ + 1 = max _ _ + 1 by rw [h1.2.2.2, h2.2.2.2]⟩
  | andE₁ _ ih =>
    have h := ih hAx hCtx
    exact ⟨fun ⟨a, b⟩ => ⟨h.1 a, h.2.2.1 b⟩, h.2.1, fun _ => trivial,
      congrArg (· + 1) h.2.2.2⟩
  | andE₂ _ ih =>
    have h := ih hAx hCtx
    exact ⟨fun ⟨a, b⟩ => ⟨h.1 a, h.2.2.1 b⟩, h.2.1, fun _ => trivial,
      congrArg (· + 1) h.2.2.2⟩
  | orI₁ _ ih =>
    have h := ih hAx hCtx
    exact ⟨h.1, h.2.1, id, congrArg (· + 1) h.2.2.2⟩
  | orI₂ _ ih =>
    have h := ih hAx hCtx
    exact ⟨h.1, h.2.1, id, congrArg (· + 1) h.2.2.2⟩
  | orE _ _ _ ih ih₁ ih₂ =>
    have h := ih hAx hCtx
    have h1 := ih₁ hAx (Finset.insert_subset_insert _ hCtx)
    have h2 := ih₂ hAx (Finset.insert_subset_insert _ hCtx)
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨h.1 a, h1.1 b, h2.1 c, h.2.2.1 d⟩,
      fun ⟨a, b, c⟩ => ⟨h.2.1 a, h1.2.1 b, h2.2.1 c⟩, id,
      show max _ (max _ _) + 1 = max _ (max _ _) + 1 by rw [h.2.2.2, h1.2.2.2, h2.2.2.2]⟩
  | impI _ _ ih =>
    have h := ih hAx (Finset.insert_subset_insert _ hCtx)
    exact ⟨h.1, h.2.1, id, congrArg (· + 1) h.2.2.2⟩
  | impE _ _ ih₁ ih₂ =>
    have h1 := ih₁ hAx hCtx; have h2 := ih₂ hAx hCtx
    exact ⟨fun ⟨a, b, c⟩ => ⟨h1.1 a, h2.1 b, h1.2.2.1 c⟩, fun ⟨a, b⟩ => ⟨h1.2.1 a, h2.2.1 b⟩,
      fun _ => trivial,
      show max _ _ + 1 = max _ _ + 1 by rw [h1.2.2.2, h2.2.2.2]⟩

/-- Weakening context preserves normality, minimality, elimination-chain head, and height. -/
theorem derivWeakenCtx_spec {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ Δ : Ctx Atom} {A : Proposition Atom} (hCtx : Γ ⊆ Δ) (d : Derivation T Γ A) :
    (derivIsNormal d → derivIsNormal (d.weakenCtx hCtx)) ∧
    (derivIsMinimal d → derivIsMinimal (d.weakenCtx hCtx)) ∧
    (derivIsElimChain d → derivIsElimChain (d.weakenCtx hCtx)) ∧
    derivHeight (d.weakenCtx hCtx) = derivHeight d :=
  derivWeaken_spec subset_rfl hCtx d

private theorem insert_subset_insert_swap {α : Type*} [DecidableEq α] {A X : α} {Δ Γ : Finset α}
    (hsub : Δ ⊆ insert A Γ) : insert X Δ ⊆ insert A (insert X Γ) := by
  intro Z hZ; simp only [Finset.mem_insert] at hZ ⊢
  rcases hZ with rfl | hZ
  · exact Or.inr (Or.inl rfl)
  · exact (Finset.mem_insert.mp (hsub hZ)).elim Or.inl (Or.inr ∘ Or.inr)

private theorem insert_subset_insert_right {α : Type*} [DecidableEq α] (X Y : α) (Γ : Finset α) :
    insert X Γ ⊆ insert X (insert Y Γ) :=
  Finset.insert_subset_insert X (Finset.subset_insert Y Γ)

/-- Raw data function substituting `d : Γ ⊢ A` for assumption leaves `A` in `e : Δ ⊢ C`
(`Δ ⊆ insert A Γ`). -/
def derivSubstElimRaw {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {A : Proposition Atom} :
    ∀ {Δ : Ctx Atom} {C : Proposition Atom}, Derivation T Δ C →
      ∀ {Γ : Ctx Atom}, Derivation T Γ A → Δ ⊆ insert A Γ → Derivation T Γ C
  | _, _, .ax h, _, _, _ => .ax h
  | _, B, .ass hB, _, d, hsub =>
    if hEq : B = A then hEq.symm ▸ d
    else .ass ((Finset.mem_insert.mp (hsub hB)).resolve_left hEq)
  | _, C, .efq _ e₁, _, d, hsub => .efq C (derivSubstElimRaw e₁ d hsub)
  | _, _, .andI e₁ e₂, _, d, hsub =>
    .andI (derivSubstElimRaw e₁ d hsub) (derivSubstElimRaw e₂ d hsub)
  | _, _, .andE₁ e₁, _, d, hsub => .andE₁ (derivSubstElimRaw e₁ d hsub)
  | _, _, .andE₂ e₁, _, d, hsub => .andE₂ (derivSubstElimRaw e₁ d hsub)
  | _, _, .orI₁ e₁, _, d, hsub => .orI₁ (derivSubstElimRaw e₁ d hsub)
  | _, _, .orI₂ e₁, _, d, hsub => .orI₂ (derivSubstElimRaw e₁ d hsub)
  | _, _, .orE (A := X) (B := Y) e₀ e₁ e₂, Γ, d, hsub =>
    .orE (derivSubstElimRaw e₀ d hsub)
      (derivSubstElimRaw e₁ (d.weakenCtx (Finset.subset_insert X Γ))
        (insert_subset_insert_swap hsub))
      (derivSubstElimRaw e₂ (d.weakenCtx (Finset.subset_insert Y Γ))
        (insert_subset_insert_swap hsub))
  | _, _, .impI (A := X) _ e₁, Γ, d, hsub =>
    .impI Γ (derivSubstElimRaw e₁ (d.weakenCtx (Finset.subset_insert X Γ))
      (insert_subset_insert_swap hsub))
  | _, _, .impE e₁ e₂, _, d, hsub =>
    .impE (derivSubstElimRaw e₁ d hsub) (derivSubstElimRaw e₂ d hsub)

theorem derivSubstElimRaw_spec {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {A : Proposition Atom} {Δ : Ctx Atom} {C : Proposition Atom}
    (e : Derivation T Δ C) {Γ : Ctx Atom} (d : Derivation T Γ A)
    (hdn : derivIsNormal d) (hdm : derivIsMinimal d) (hde : derivIsElimChain d)
    (hsub : Δ ⊆ insert A Γ) (hn : derivIsNormal e) (hm : derivIsMinimal e) :
    derivIsNormal (derivSubstElimRaw e d hsub) ∧
      derivIsMinimal (derivSubstElimRaw e d hsub) ∧
      (derivIsElimChain e → derivIsElimChain (derivSubstElimRaw e d hsub)) ∧
      derivHeight (derivSubstElimRaw e d hsub) ≤ derivHeight d + derivHeight e := by
  induction e generalizing Γ with
  | ax _ => exact absurd hm False.elim
  | ass hB =>
    rename_i _ B
    simp only [derivSubstElimRaw]
    split_ifs with hEq
    · subst hEq; exact ⟨hdn, hdm, fun _ => hde, by simp [derivHeight]⟩
    · exact ⟨trivial, trivial, fun _ => trivial, by simp [derivHeight]⟩
  | efq _ _ _ => exact absurd hm False.elim
  | andI e₁ e₂ ih₁ ih₂ =>
    have h1 := ih₁ d hdn hdm hde hsub hn.1 hm.1
    have h2 := ih₂ d hdn hdm hde hsub hn.2 hm.2
    refine ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, False.elim, ?_⟩
    have hh1 := h1.2.2.2; have hh2 := h2.2.2.2
    simp only [derivSubstElimRaw, derivHeight] at *; omega
  | andE₁ e₁ ih₁ =>
    have h1 := ih₁ d hdn hdm hde hsub hn.1 hm
    refine ⟨⟨h1.1, h1.2.2.1 hn.2⟩, h1.2.1, fun _ => trivial, ?_⟩
    have hh1 := h1.2.2.2; simp only [derivSubstElimRaw, derivHeight] at *; omega
  | andE₂ e₁ ih₁ =>
    have h1 := ih₁ d hdn hdm hde hsub hn.1 hm
    refine ⟨⟨h1.1, h1.2.2.1 hn.2⟩, h1.2.1, fun _ => trivial, ?_⟩
    have hh1 := h1.2.2.2; simp only [derivSubstElimRaw, derivHeight] at *; omega
  | orI₁ e₁ ih₁ =>
    have h1 := ih₁ d hdn hdm hde hsub hn hm
    refine ⟨h1.1, h1.2.1, False.elim, ?_⟩
    have hh1 := h1.2.2.2; simp only [derivSubstElimRaw, derivHeight] at *; omega
  | orI₂ e₁ ih₁ =>
    have h1 := ih₁ d hdn hdm hde hsub hn hm
    refine ⟨h1.1, h1.2.1, False.elim, ?_⟩
    have hh1 := h1.2.2.2; simp only [derivSubstElimRaw, derivHeight] at *; omega
  | @orE Γ₀ X Y _ e₀ e₁ e₂ ih₀ ih₁ ih₂ =>
    have h0 := ih₀ d hdn hdm hde hsub hn.1 hm.1
    have hwX := derivWeakenCtx_spec (Finset.subset_insert X Γ) d
    have h1 := ih₁ (d.weakenCtx (Finset.subset_insert X Γ))
      (hwX.1 hdn) (hwX.2.1 hdm) (hwX.2.2.1 hde) (insert_subset_insert_swap hsub) hn.2.1 hm.2.1
    have hwY := derivWeakenCtx_spec (Finset.subset_insert Y Γ) d
    have h2 := ih₂ (d.weakenCtx (Finset.subset_insert Y Γ))
      (hwY.1 hdn) (hwY.2.1 hdm) (hwY.2.2.1 hde) (insert_subset_insert_swap hsub) hn.2.2.1 hm.2.2
    refine ⟨⟨h0.1, h1.1, h2.1, h0.2.2.1 hn.2.2.2⟩, ⟨h0.2.1, h1.2.1, h2.2.1⟩, False.elim, ?_⟩
    have hh0 := h0.2.2.2; have hh1 := h1.2.2.2; have hh2 := h2.2.2.2
    rw [hwX.2.2.2] at hh1; rw [hwY.2.2.2] at hh2
    simp only [derivSubstElimRaw, derivHeight] at *; omega
  | @impI X _ Γ₀ e₁ ih₁ =>
    have hwX := derivWeakenCtx_spec (Finset.subset_insert X Γ) d
    have h1 := ih₁ (d.weakenCtx (Finset.subset_insert X Γ))
      (hwX.1 hdn) (hwX.2.1 hdm) (hwX.2.2.1 hde) (insert_subset_insert_swap hsub) hn hm
    refine ⟨h1.1, h1.2.1, False.elim, ?_⟩
    have hh1 := h1.2.2.2; rw [hwX.2.2.2] at hh1
    simp only [derivSubstElimRaw, derivHeight] at *; omega
  | impE e₁ e₂ ih₁ ih₂ =>
    have h1 := ih₁ d hdn hdm hde hsub hn.1 hm.1
    have h2 := ih₂ d hdn hdm hde hsub hn.2.1 hm.2
    refine ⟨⟨h1.1, h2.1, h1.2.2.1 hn.2.2⟩, ⟨h1.2.1, h2.2.1⟩, fun _ => trivial, ?_⟩
    have hh1 := h1.2.2.2; have hh2 := h2.2.2.2
    simp only [derivSubstElimRaw, derivHeight] at *; omega

/-- Bundled wrapper around `derivSubstElimRaw`. -/
def derivSubstElim {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {A : Proposition Atom} {Δ : Ctx Atom} {C : Proposition Atom}
    (e : Derivation T Δ C) {Γ : Ctx Atom} (d : Derivation T Γ A)
    (hdn : derivIsNormal d) (hdm : derivIsMinimal d) (hde : derivIsElimChain d)
    (hsub : Δ ⊆ insert A Γ) (hn : derivIsNormal e) (hm : derivIsMinimal e) :
    { r : Derivation T Γ C //
      derivIsNormal r ∧ derivIsMinimal r ∧
        (derivIsElimChain e → derivIsElimChain r) ∧
        derivHeight r ≤ derivHeight d + derivHeight e } :=
  ⟨derivSubstElimRaw e d hsub, derivSubstElimRaw_spec e d hdn hdm hde hsub hn hm⟩

/-- Raw data function unfolding an `n`-ary disjunction elimination over `balOr l` (`l ≠ []`)
into binary `orE` steps. -/
def derivBalOrElimRaw {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {C : Proposition Atom} :
    (l : List (Proposition Atom)) → (hne : l ≠ []) →
    (major : Derivation T Γ (balOr l)) →
    (branches : ∀ A ∈ l, Derivation T (insert A Γ) C) →
    Derivation T Γ C
  | [], hne, _, _ => absurd rfl hne
  | [A], _, major, branches =>
    derivSubstElimRaw (branches A (List.mem_singleton_self A)) major (by simp [balOr])
  | A :: B :: rest, _, major, branches =>
    let l := A :: B :: rest
    let half := l.length / 2
    have hne1 : l.take half ≠ [] := by
      intro heq; have := congrArg List.length heq
      simp only [l, half, List.length_take, List.length_cons, List.length_nil] at this; omega
    have hne2 : l.drop half ≠ [] := by
      intro heq; have := congrArg List.length heq
      simp only [l, half, List.length_drop, List.length_cons, List.length_nil] at this; omega
    have hEq : balOr l = Cslib.Logic.HasOr.or (balOr (l.take half)) (balOr (l.drop half)) :=
      balOr.eq_3 A B rest
    let m0 : Derivation T Γ
        (Cslib.Logic.HasOr.or (balOr (l.take half)) (balOr (l.drop half))) := hEq ▸ major
    let a1 : Derivation T (insert (balOr (l.take half)) Γ) (balOr (l.take half)) :=
      Derivation.ass (by simp)
    let r1 := derivBalOrElimRaw (l.take half) hne1 a1 fun X hX =>
      (branches X (List.mem_of_mem_take hX)).weakenCtx (insert_subset_insert_right X _ Γ)
    let a2 : Derivation T (insert (balOr (l.drop half)) Γ) (balOr (l.drop half)) :=
      Derivation.ass (by simp)
    let r2 := derivBalOrElimRaw (l.drop half) hne2 a2 fun X hX =>
      (branches X (List.mem_of_mem_drop hX)).weakenCtx (insert_subset_insert_right X _ Γ)
    Derivation.orE m0 r1 r2
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

theorem derivBalOrElimRaw_spec {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {C : Proposition Atom}
    (l : List (Proposition Atom)) (hne : l ≠ [])
    (major : Derivation T Γ (balOr l))
    (hn : derivIsNormal major) (hm : derivIsMinimal major) (he : derivIsElimChain major)
    (bH : ℕ)
    (branches : ∀ A ∈ l, Derivation T (insert A Γ) C)
    (hbn : ∀ A (hA : A ∈ l), derivIsNormal (branches A hA))
    (hbm : ∀ A (hA : A ∈ l), derivIsMinimal (branches A hA))
    (hbh : ∀ A (hA : A ∈ l), derivHeight (branches A hA) ≤ bH) :
    derivIsNormal (derivBalOrElimRaw l hne major branches) ∧
      derivIsMinimal (derivBalOrElimRaw l hne major branches) ∧
      derivHeight (derivBalOrElimRaw l hne major branches) ≤
        derivHeight major + bH + Nat.clog 2 l.length := by
  induction hk : l.length using Nat.strong_induction_on generalizing l Γ with
  | ind k ih =>
    match l with
    | [] => exact absurd rfl hne
    | [A] =>
      simp only [derivBalOrElimRaw]
      have hA := List.mem_singleton_self A
      have hs := derivSubstElimRaw_spec (branches A hA) major hn hm he
        (by simp [balOr]) (hbn A hA) (hbm A hA)
      have hb := hbh A hA
      exact ⟨hs.1, hs.2.1, by have := hs.2.2.2; omega⟩
    | A :: B :: rest =>
      subst hk
      have h1 : ((A :: B :: rest).take ((A :: B :: rest).length / 2)).length <
          (A :: B :: rest).length := by
        simp only [List.length_take, List.length_cons]; omega
      have h2 : ((A :: B :: rest).drop ((A :: B :: rest).length / 2)).length <
          (A :: B :: rest).length := by
        simp only [List.length_drop, List.length_cons]; omega
      have hne1 : (A :: B :: rest).take ((A :: B :: rest).length / 2) ≠ [] := by
        intro heq; have := congrArg List.length heq
        simp only [List.length_take, List.length_cons, List.length_nil] at this; omega
      have hne2 : (A :: B :: rest).drop ((A :: B :: rest).length / 2) ≠ [] := by
        intro heq; have := congrArg List.length heq
        simp only [List.length_drop, List.length_cons, List.length_nil] at this; omega
      have hclog : Nat.clog 2 (((A :: B :: rest).length + 1) / 2) + 1 ≤
          Nat.clog 2 (A :: B :: rest).length := by
        have hl2 : 1 < (A :: B :: rest).length := by simp
        have hc := Nat.clog_of_one_lt (b := 2) (n := (A :: B :: rest).length) (by omega) hl2
        rw [show ((A :: B :: rest).length + 2 - 1) / 2 =
          ((A :: B :: rest).length + 1) / 2 by omega] at hc
        omega
      have hEq : balOr (A :: B :: rest) =
          Cslib.Logic.HasOr.or
            (balOr ((A :: B :: rest).take ((A :: B :: rest).length / 2)))
            (balOr ((A :: B :: rest).drop ((A :: B :: rest).length / 2))) :=
        balOr.eq_3 A B rest
      have hms := deriv_cast_spec hEq major
      let a1 : Derivation T
          (insert (balOr ((A :: B :: rest).take ((A :: B :: rest).length / 2))) Γ)
          (balOr ((A :: B :: rest).take ((A :: B :: rest).length / 2))) :=
        Derivation.ass (by simp)
      let a2 : Derivation T
          (insert (balOr ((A :: B :: rest).drop ((A :: B :: rest).length / 2))) Γ)
          (balOr ((A :: B :: rest).drop ((A :: B :: rest).length / 2))) :=
        Derivation.ass (by simp)
      have hstep1 := ih _ h1 _ hne1 a1
        (by simp [a1, derivIsNormal])
        (by simp [a1, derivIsMinimal])
        (by simp [a1, derivIsElimChain])
        (fun X hX => (branches X (List.mem_of_mem_take hX)).weakenCtx
          (insert_subset_insert_right X _ Γ))
        (fun X hX => (derivWeakenCtx_spec _ _).1 (hbn X (List.mem_of_mem_take hX)))
        (fun X hX => (derivWeakenCtx_spec _ _).2.1 (hbm X (List.mem_of_mem_take hX)))
        (fun X hX => by rw [(derivWeakenCtx_spec _ _).2.2.2]; exact hbh X (List.mem_of_mem_take hX))
        rfl
      have hstep2 := ih _ h2 _ hne2 a2
        (by simp [a2, derivIsNormal])
        (by simp [a2, derivIsMinimal])
        (by simp [a2, derivIsElimChain])
        (fun X hX => (branches X (List.mem_of_mem_drop hX)).weakenCtx
          (insert_subset_insert_right X _ Γ))
        (fun X hX => (derivWeakenCtx_spec _ _).1 (hbn X (List.mem_of_mem_drop hX)))
        (fun X hX => (derivWeakenCtx_spec _ _).2.1 (hbm X (List.mem_of_mem_drop hX)))
        (fun X hX => by rw [(derivWeakenCtx_spec _ _).2.2.2]; exact hbh X (List.mem_of_mem_drop hX))
        rfl
      rw [derivBalOrElimRaw.eq_3]
      refine ⟨⟨hms.1.symm ▸ hn, hstep1.1, hstep2.1, hms.2.2.1.symm ▸ he⟩,
        ⟨hms.2.1.symm ▸ hm, hstep1.2.1, hstep2.2.1⟩, ?_⟩
      have hh1 := hstep1.2.2; have hh2 := hstep2.2.2
      have hlt1 : ((A :: B :: rest).take ((A :: B :: rest).length / 2)).length ≤
          ((A :: B :: rest).length + 1) / 2 := by
        simp only [List.length_take, List.length_cons]; omega
      have hlt2 : ((A :: B :: rest).drop ((A :: B :: rest).length / 2)).length ≤
          ((A :: B :: rest).length + 1) / 2 := by
        simp only [List.length_drop, List.length_cons]; omega
      have hc1 := Nat.clog_mono_right 2 hlt1
      have hc2 := Nat.clog_mono_right 2 hlt2
      simp only [derivHeight, a1, a2] at hh1 hh2 ⊢
      have hm0 : derivHeight (hEq ▸ major) = derivHeight major := hms.2.2.2
      omega

/-- Bundled wrapper around `derivBalOrElimRaw`. -/
def derivBalOrElim {Atom : Type*} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {Γ : Ctx Atom} {C : Proposition Atom}
    (l : List (Proposition Atom)) (hne : l ≠ [])
    (major : Derivation T Γ (balOr l))
    (hn : derivIsNormal major) (hm : derivIsMinimal major) (he : derivIsElimChain major)
    (bH : ℕ)
    (branches : ∀ A ∈ l, { d : Derivation T (insert A Γ) C //
      derivIsNormal d ∧ derivIsMinimal d ∧ derivHeight d ≤ bH }) :
    { e : Derivation T Γ C //
      derivIsNormal e ∧ derivIsMinimal e ∧
        derivHeight e ≤ derivHeight major + bH + Nat.clog 2 l.length } :=
  ⟨derivBalOrElimRaw l hne major (fun A hA => (branches A hA).1),
    derivBalOrElimRaw_spec l hne major hn hm he bH
      (fun A hA => (branches A hA).1)
      (fun A hA => (branches A hA).2.1)
      (fun A hA => (branches A hA).2.2.1)
      (fun A hA => (branches A hA).2.2.2)⟩

end Papers.arxiv_2011_09262
