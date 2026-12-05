module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Garg, Mika Göös, Pritish Kamath,
   Dmitry Sokolov, "Monotone Circuit Lower Bounds from Resolution", toc-v016a013, DOI:
   https://doi.org/10.4086/toc.2020.v016a013. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Lifting.Density
public import CslibFrontier.Computability.Communication.Lifting.Gadget
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Probability.MinEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core definitions for DAG-like communication models and structured rectangles

This module formalizes the foundational definitions of Sections 2, 3.1, and 4.1 of
*Monotone Circuit Lower Bounds from Resolution* (Garg, Göös, Kamath, and Sokolov,
Theory of Computing 16(13), 2020, doi:10.4086/toc.2020.v016a013):

* Search problems, monotone Karchmer–Wigderson (`mKWSearch`), CNF search (`cnfSearch`), and
  index-gadget composition (`composeInd`, reusing `Cslib.Communication.Lifting.ind` and `lift`).
* Top-down `F`-DAGs (`FDAG`) and bottom-up semantic `G`-refutations (`GRefutation`).
* Concrete families: combinatorial rectangles (`Rectangles`), combinatorial triangles (`Triangles`),
  partial assignments (`PartialAssign`), and width-bounded conjunctions (`ConjunctionsOfWidth`).
* Complexity measures: `rectDAG`, `triDAG`, `conjDAG`, and `conjWidth`.
* Subcube covering dichotomy (`PartialAssign.subcube_subset_union_subcube`) and
  rectangle-in-triangle inclusion (`rectangle_mem_triangles`).
* Min-entropy density (`IsDeltaDense`), `ρ`-like sets (`IsRhoLike`), and `ρ`-structured rectangles
  (`IsRhoStructured`, Definitions 4.1–4.2).
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib.Communication Cslib.Communication.Lifting Cslib.Logic.PL

/-! ### Section 2: Search problems -/

/-- A search problem is a relation `S ⊆ I × O` between inputs `I` and outputs `O`. -/
abbrev SearchProblem (I O : Type*) := I → O → Prop

/-- A search problem `S` is total if every input `x` admits at least one valid output. -/
@[expose] def IsTotal {I O : Type*} (S : SearchProblem I O) : Prop :=
  ∀ x : I, ∃ o : O, S x o

/-- The monotone Karchmer–Wigderson search problem `S_f` for a Boolean function
`f : (Fin n → Bool) → Bool`: given `(x, y) ∈ f⁻¹(1) × f⁻¹(0)`, find `i : Fin n` with
`x i = true` and `y i = false` (`paper.md:36-37`). -/
@[expose] def mKWSearch {n : ℕ} (f : (Fin n → Bool) → Bool) :
    SearchProblem ({x : Fin n → Bool // f x = true} × {y : Fin n → Bool // f y = false})
      (Fin n) :=
  fun p i => ExceedsAt p.1.1 p.2.1 i

/-- For any monotone Boolean function `f`, the mKW search problem `S_f` is total. -/
theorem isTotal_mKWSearch {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f) :
    IsTotal (mKWSearch f) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  by_contra h
  push Not at h
  have hxy : x ≤ y := by
    intro i
    have hi := h i
    simp only [mKWSearch, exceedsAt_iff, not_and] at hi
    cases hxi : x i
    · exact Bool.false_le _
    · cases hyi : y i
      · exact absurd hyi (hi hxi)
      · exact le_rfl
  have hle := hf hxy
  rw [hx, hy] at hle
  exact absurd hle (by decide)

/-- The CNF search problem `S_F` for a CNF formula `F`: given `z : Fin n → Bool`,
find a clause `D ∈ F` falsified by `z` (`paper.md:38-39`). -/
@[expose] def cnfSearch {n : ℕ} (F : CNF (Fin n)) :
    SearchProblem (Fin n → Bool) (Clause (Fin n)) :=
  fun z D => D ∈ F ∧ D.eval z = false

/-- For any unsatisfiable CNF formula `F`, the CNF search problem `S_F` is total. -/
theorem isTotal_cnfSearch {n : ℕ} {F : CNF (Fin n)} (hF : ¬ F.Satisfiable) :
    IsTotal (cnfSearch F) := by
  intro z
  have hne : F.eval z ≠ true := fun h => hF ⟨z, h⟩
  by_contra h
  simp only [cnfSearch, not_exists, not_and] at h
  have hall : ∀ c ∈ F, c.eval z = true := fun c hc => by
    cases hcz : c.eval z
    · exact absurd hcz (h c hc)
    · rfl
  exact hne ((CNF.eval_eq_true_iff z F).mpr hall)

/-- Composed search problem `S ∘ IND_m^n`: Alice holds `x : Fin n → Fin m`, Bob holds
`y : Fin n → Fin m → Bool`, and the goal is to find `o ∈ S (ind x y)` (`paper.md:95-97`). -/
@[expose] def composeInd {n : ℕ} (m : ℕ) {O : Type*} (S : SearchProblem (Fin n → Bool) O) :
    SearchProblem ((Fin n → Fin m) × (Fin n → Fin m → Bool)) O :=
  fun p o => lift S p.1 p.2 o

/-- Composing a total search problem with `IND_m^n` yields a total search problem. -/
theorem isTotal_composeInd {n m : ℕ} {O : Type*} {S : SearchProblem (Fin n → Bool) O}
    (hS : IsTotal S) : IsTotal (composeInd m S) :=
  fun p => hS (ind p.1 p.2)

/-- The `n`-fold index gadget `G = IND_m^n : [m]^n × {0,1}^{mn} → {0,1}^n` on product inputs. -/
@[expose] def indGadget {n m : ℕ} (p : (Fin n → Fin m) × (Fin n → Fin m → Bool)) :
    Fin n → Bool :=
  ind p.1 p.2

@[simp] theorem indGadget_apply {n m : ℕ} (x : Fin n → Fin m) (y : Fin n → Fin m → Bool)
    (i : Fin n) : indGadget (x, y) i = y i (x i) :=
  rfl

/-- For `0 < m`, the `n`-fold index gadget is surjective onto `{0,1}^n`. -/
theorem indGadget_surjective {n m : ℕ} (hm : 0 < m) :
    Function.Surjective (indGadget (n := n) (m := m)) := by
  intro z
  refine ⟨(fun _ => ⟨0, hm⟩, fun i _ => z i), ?_⟩
  funext i
  rfl

/-! ### Section 2.1: Abstract top-down `F`-DAGs and bottom-up `G`-refutations -/

/-- Node kind at topological index `j`: either a leaf labeled by `o : O`, or an internal node
with two children at strictly smaller indices (fan-out at most 2). -/
inductive NodeKind (O : Type*) (j : ℕ) where
  | leaf (out : O)
  | internal (left right : Fin j)

/-- A top-down `F`-DAG solving a search problem `S : SearchProblem I O` (`paper.md:46-51`).
Nodes are ordered in reverse topological order `0, ..., size - 1` so children have strictly
smaller indices than parents. -/
structure FDAG {I O : Type*} (F : Set (Set I)) (S : SearchProblem I O) where
  /-- Number of nodes in the DAG. -/
  size : ℕ
  /-- Distinguished root node. -/
  root : Fin size
  /-- Feasible set `f_v⁻¹(1)` associated with each node `v`. -/
  feasible : Fin size → Set I
  /-- Each node's feasible set belongs to `F`. -/
  mem_family : ∀ v, feasible v ∈ F
  /-- Root feasible set is the entire domain (`f_r ≡ 1`). -/
  root_eq : feasible root = Set.univ
  /-- Leaf label or pair of child indices (`< v`). -/
  kind : (v : Fin size) → NodeKind O v.val
  /-- Internal covering condition: `f_v⁻¹(1) ⊆ f_u⁻¹(1) ∪ f_{u'}⁻¹(1)`. -/
  internal_subset : ∀ (v : Fin size) (l r : Fin v.val),
    kind v = .internal l r →
    feasible v ⊆ feasible ⟨l.val, l.isLt.trans v.isLt⟩ ∪
      feasible ⟨r.val, r.isLt.trans v.isLt⟩
  /-- Leaf correctness condition: `f_v⁻¹(1) ⊆ S⁻¹(o_v)`. -/
  leaf_subset : ∀ (v : Fin size) (o : O),
    kind v = .leaf o → feasible v ⊆ {x | S x o}

/-- Every `FDAG` has positive size because it contains a root node. -/
theorem FDAG.size_pos {I O : Type*} {F : Set (Set I)} {S : SearchProblem I O}
    (D : FDAG F S) : 0 < D.size :=
  Fin.pos D.root

/-- Every input in the feasible set of a node in an `FDAG` admits a valid solution to `S`. -/
theorem FDAG.exists_solution_of_mem {I O : Type*} {F : Set (Set I)} {S : SearchProblem I O}
    (D : FDAG F S) : ∀ (v : Fin D.size) {x : I}, x ∈ D.feasible v → ∃ o : O, S x o := by
  intro v
  obtain ⟨k, hk⟩ := v
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx
    cases hkind : D.kind ⟨k, hk⟩ with
    | leaf o => exact ⟨o, D.leaf_subset ⟨k, hk⟩ o hkind hx⟩
    | internal l r =>
      rcases D.internal_subset ⟨k, hk⟩ l r hkind hx with hl | hr
      · exact ih l.val l.isLt (l.isLt.trans hk) hl
      · exact ih r.val r.isLt (r.isLt.trans hk) hr

/-- Any search problem solved by an `FDAG` is total. -/
theorem FDAG.isTotal {I O : Type*} {F : Set (Set I)} {S : SearchProblem I O}
    (D : FDAG F S) : IsTotal S := by
  intro x
  have hmem : x ∈ D.feasible D.root := by rw [D.root_eq]; trivial
  exact D.exists_solution_of_mem D.root hmem

/-- Enlarging the allowed family `F` preserves `FDAG`s without changing size. -/
@[expose] def FDAG.monoFamily {I O : Type*} {F₁ F₂ : Set (Set I)} {S : SearchProblem I O}
    (hF : F₁ ⊆ F₂) (D : FDAG F₁ S) : FDAG F₂ S where
  size := D.size
  root := D.root
  feasible := D.feasible
  mem_family v := hF (D.mem_family v)
  root_eq := D.root_eq
  kind := D.kind
  internal_subset := D.internal_subset
  leaf_subset := D.leaf_subset

/-- Pulling back an `FDAG` along a reduction `φ : I' → I` and output map `ψ : O → O'`. -/
@[expose] def FDAG.comap {I I' O O' : Type*} {F : Set (Set I)} {F' : Set (Set I')}
    {S : SearchProblem I O} {S' : SearchProblem I' O'}
    (φ : I' → I) (ψ : O → O')
    (hF : ∀ A ∈ F, φ ⁻¹' A ∈ F')
    (hS : ∀ x o, S (φ x) o → S' x (ψ o))
    (D : FDAG F S) : FDAG F' S' where
  size := D.size
  root := D.root
  feasible v := φ ⁻¹' (D.feasible v)
  mem_family v := hF _ (D.mem_family v)
  root_eq := by rw [D.root_eq, Set.preimage_univ]
  kind v := match D.kind v with
    | .leaf o => .leaf (ψ o)
    | .internal l r => .internal l r
  internal_subset v l r hkind := by
    cases hk : D.kind v with
    | leaf o => simp [hk] at hkind
    | internal l' r' =>
      simp only [hk, NodeKind.internal.injEq] at hkind
      rcases hkind with ⟨rfl, rfl⟩
      exact Set.preimage_mono (D.internal_subset v l' r' hk)
  leaf_subset v o hkind := by
    cases hk : D.kind v with
    | leaf o' =>
      simp only [hk, NodeKind.leaf.injEq] at hkind
      subst hkind
      intro x hx
      exact hS x o' (D.leaf_subset v o' hk hx)
    | internal l' r' => simp [hk] at hkind

/-- Pulling back an `FDAG` along a reduction preserves its size. -/
theorem FDAG.comap_size {I I' O O' : Type*} {F : Set (Set I)} {F' : Set (Set I')}
    {S : SearchProblem I O} {S' : SearchProblem I' O'}
    (φ : I' → I) (ψ : O → O')
    (hF : ∀ A ∈ F, φ ⁻¹' A ∈ F')
    (hS : ∀ x o, S (φ x) o → S' x (ψ o))
    (D : FDAG F S) :
    (D.comap φ ψ hF hS).size = D.size :=
  rfl

/-- A rooted sub-`F`-DAG covering a given subset `A ⊆ I`. Useful for recursive tree/DAG
constructions. -/
structure SubFDAG {I O : Type*} (F : Set (Set I)) (S : SearchProblem I O) (A : Set I) where
  /-- Number of nodes in the sub-DAG. -/
  size : ℕ
  /-- Root node of the sub-DAG. -/
  root : Fin size
  /-- Feasible set associated with each node. -/
  feasible : Fin size → Set I
  /-- Each feasible set belongs to `F`. -/
  mem_family : ∀ v, feasible v ∈ F
  /-- The root feasible set equals `A`. -/
  root_eq : feasible root = A
  /-- Leaf or internal node kind. -/
  kind : (v : Fin size) → NodeKind O v.val
  /-- Internal covering condition. -/
  internal_subset : ∀ (v : Fin size) (l r : Fin v.val),
    kind v = .internal l r →
    feasible v ⊆ feasible ⟨l.val, l.isLt.trans v.isLt⟩ ∪
      feasible ⟨r.val, r.isLt.trans v.isLt⟩
  /-- Leaf correctness condition. -/
  leaf_subset : ∀ (v : Fin size) (o : O),
    kind v = .leaf o → feasible v ⊆ {x | S x o}

/-- A single-node leaf `SubFDAG` for a monochromatic feasible set `A ∈ F`. -/
def SubFDAG.leaf {I O : Type*} {F : Set (Set I)} {S : SearchProblem I O} {A : Set I}
    (hA : A ∈ F) (o : O) (ho : A ⊆ {x | S x o}) : SubFDAG F S A where
  size := 1
  root := ⟨0, Nat.zero_lt_one⟩
  feasible _ := A
  mem_family _ := hA
  root_eq := rfl
  kind _ := .leaf o
  internal_subset _ _ _ hk := by cases hk
  leaf_subset _ o' hk := by cases hk; exact ho

/-- Shift internal child indices in a `NodeKind` by `+ offset`. -/
private def NodeKind.shift {O : Type*} {k n : ℕ} (offset : ℕ) (h : offset + k ≤ n) :
    NodeKind O k → NodeKind O n
  | .leaf o => .leaf o
  | .internal l r =>
    .internal ⟨offset + l.val, by have := l.isLt; omega⟩ ⟨offset + r.val, by have := r.isLt; omega⟩

/-- Glue two `SubFDAG`s under a new root node covering `A ⊆ A₁ ∪ A₂`. -/
def SubFDAG.join {I O : Type*} {F : Set (Set I)} {S : SearchProblem I O} {A A₁ A₂ : Set I}
    (hA : A ∈ F) (hcov : A ⊆ A₁ ∪ A₂)
    (D₁ : SubFDAG F S A₁) (D₂ : SubFDAG F S A₂) : SubFDAG F S A where
  size := D₁.size + D₂.size + 1
  root := ⟨D₁.size + D₂.size, by omega⟩
  feasible v :=
    if h1 : v.val < D₁.size then D₁.feasible ⟨v.val, h1⟩
    else if h2 : v.val < D₁.size + D₂.size then D₂.feasible ⟨v.val - D₁.size, by omega⟩
    else A
  mem_family v := by
    split_ifs with h1 h2
    · exact D₁.mem_family _
    · exact D₂.mem_family _
    · exact hA
  root_eq := by simp
  kind v :=
    if h1 : v.val < D₁.size then D₁.kind ⟨v.val, h1⟩
    else if h2 : v.val < D₁.size + D₂.size then
      NodeKind.shift (k := v.val - D₁.size) D₁.size (by omega)
        (D₂.kind ⟨v.val - D₁.size, by omega⟩)
    else .internal ⟨D₁.root.val, by have := D₁.root.isLt; omega⟩
      ⟨D₁.size + D₂.root.val, by have := D₂.root.isLt; omega⟩
  internal_subset v l r hk := by
    by_cases h1 : v.val < D₁.size
    · simp only [h1, ↓reduceDIte] at hk ⊢
      have hl : l.val < D₁.size := l.isLt.trans h1
      have hr : r.val < D₁.size := r.isLt.trans h1
      simpa [hl, hr] using D₁.internal_subset ⟨v.val, h1⟩ l r hk
    · by_cases h2 : v.val < D₁.size + D₂.size
      · simp only [h1, h2, ↓reduceDIte] at hk ⊢
        cases hk2 : D₂.kind ⟨v.val - D₁.size, by omega⟩ with
        | leaf o => simp [hk2, NodeKind.shift] at hk
        | internal l₂ r₂ =>
          simp only [hk2, NodeKind.shift, NodeKind.internal.injEq] at hk
          rcases hk with ⟨rfl, rfl⟩
          have hl₂ : l₂.val < v.val - D₁.size := l₂.isLt
          have hr₂ : r₂.val < v.val - D₁.size := r₂.isLt
          have h1l : ¬ D₁.size + l₂.val < D₁.size := by omega
          have h2l : D₁.size + l₂.val < D₁.size + D₂.size := by omega
          have h1r : ¬ D₁.size + r₂.val < D₁.size := by omega
          have h2r : D₁.size + r₂.val < D₁.size + D₂.size := by omega
          simpa [h1l, h2l, h1r, h2r, Nat.add_sub_cancel_left] using
            D₂.internal_subset ⟨v.val - D₁.size, by omega⟩ l₂ r₂ hk2
      · simp only [h1, h2, ↓reduceDIte, NodeKind.internal.injEq] at hk ⊢
        rcases hk with ⟨rfl, rfl⟩
        have hr1 : D₁.root.val < D₁.size := D₁.root.isLt
        have h1r2 : ¬ D₁.size + D₂.root.val < D₁.size := by omega
        have h2r2 : D₁.size + D₂.root.val < D₁.size + D₂.size := by have := D₂.root.isLt; omega
        simpa [hr1, h1r2, h2r2, Nat.add_sub_cancel_left, D₁.root_eq, D₂.root_eq] using hcov
  leaf_subset v o hk := by
    by_cases h1 : v.val < D₁.size
    · simp only [h1, ↓reduceDIte] at hk ⊢
      exact D₁.leaf_subset ⟨v.val, h1⟩ o hk
    · by_cases h2 : v.val < D₁.size + D₂.size
      · simp only [h1, h2, ↓reduceDIte] at hk ⊢
        cases hk2 : D₂.kind ⟨v.val - D₁.size, by omega⟩ with
        | leaf o' =>
          simp only [hk2, NodeKind.shift, NodeKind.leaf.injEq] at hk
          subst hk
          exact D₂.leaf_subset ⟨v.val - D₁.size, by omega⟩ o' hk2
        | internal _ _ => simp [hk2, NodeKind.shift] at hk
      · simp only [h1, h2, ↓reduceDIte] at hk
        cases hk

/-- Promote a `SubFDAG` covering `Set.univ` to a full `FDAG`. -/
@[expose] def SubFDAG.toFDAG {I O : Type*} {F : Set (Set I)} {S : SearchProblem I O}
    (D : SubFDAG F S Set.univ) : FDAG F S where
  size := D.size
  root := D.root
  feasible := D.feasible
  mem_family := D.mem_family
  root_eq := D.root_eq
  kind := D.kind
  internal_subset := D.internal_subset
  leaf_subset := D.leaf_subset

/-- A bottom-up semantic `G`-refutation of an `n`-variable CNF formula `F` (`paper.md:54-58`). -/
structure GRefutation {n : ℕ} (G : Set (Set (Fin n → Bool))) (F : CNF (Fin n)) where
  /-- Number of lines in the refutation. -/
  size : ℕ
  /-- Distinguished root line (constant false). -/
  root : Fin size
  /-- Satisfying set `g_v⁻¹(1)` of each line `v`. -/
  line : Fin size → Set (Fin n → Bool)
  /-- Each line belongs to the semantic family `G`. -/
  mem_family : ∀ v, line v ∈ G
  /-- The root line is unsatisfiable (`g_r ≡ 0`). -/
  root_eq : line root = ∅
  /-- Each line is either an axiom leaf (clause of `F`) or derived from two earlier lines. -/
  kind : (v : Fin size) → NodeKind (Clause (Fin n)) v.val
  /-- Soundness of internal inference: `g_u⁻¹(1) ∩ g_{u'}⁻¹(1) ⊆ g_v⁻¹(1)`. -/
  internal_sound : ∀ (v : Fin size) (l r : Fin v.val),
    kind v = .internal l r →
    line ⟨l.val, l.isLt.trans v.isLt⟩ ∩ line ⟨r.val, r.isLt.trans v.isLt⟩ ⊆ line v
  /-- Soundness of axiom leaves: `D ∈ F` and `D⁻¹(1) ⊆ g_v⁻¹(1)`. -/
  leaf_sound : ∀ (v : Fin size) (D : Clause (Fin n)),
    kind v = .leaf D → D ∈ F ∧ {z | D.eval z = true} ⊆ line v

/-! ### Section 2.2 & 3.1: Rectangles, triangles, partial assignments, and conjunctions -/

/-- The family of combinatorial rectangles `A × B ⊆ X × Y` (`paper.md:64`). -/
@[expose] def Rectangles (X Y : Type*) : Set (Set (X × Y)) :=
  {R | ∃ (A : Set X) (B : Set Y), R = A ×ˢ B}

/-- The family of combinatorial triangles `{(x, y) | a x < b y} ⊆ X × Y` (`paper.md:121`). -/
@[expose] def Triangles (X Y : Type*) : Set (Set (X × Y)) :=
  {T | ∃ (a : X → ℝ) (b : Y → ℝ), T = {p : X × Y | a p.1 < b p.2}}

/-- Every combinatorial rectangle is a combinatorial triangle (`paper.md:121`). -/
theorem rectangle_mem_triangles {X Y : Type*} {R : Set (X × Y)} (hR : R ∈ Rectangles X Y) :
    R ∈ Triangles X Y := by
  classical
  rcases hR with ⟨A, B, rfl⟩
  refine ⟨fun x => if x ∈ A then 0 else 2, fun y => if y ∈ B then 1 else -1, ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_prod, Set.mem_ofPred_eq]
  split_ifs <;> norm_num <;> simp_all

/-- The inclusion `Rectangles X Y ⊆ Triangles X Y`. -/
theorem rectangles_subset_triangles (X Y : Type*) : Rectangles X Y ⊆ Triangles X Y :=
  fun _ hR => rectangle_mem_triangles hR

/-- Removing a set of error rows `X_err` and error columns `Y_err` from a triangle leaves a
triangle (`paper.md:282`). -/
theorem triangle_sdiff_rows_cols {X Y : Type*} {T : Set (X × Y)} (hT : T ∈ Triangles X Y)
    (Xerr : Set X) (Yerr : Set Y) :
    T \ (Xerr ×ˢ Set.univ ∪ Set.univ ×ˢ Yerr) ∈ Triangles X Y := by
  classical
  rcases hT with ⟨a, b, rfl⟩
  -- Map `a` and `b` via `x ↦ x / (1 + |x|)` into `(-1, 1)` to preserve strict order,
  -- then send `Xerr` to `+2` and `Yerr` to `-2`.
  let φ : ℝ → ℝ := fun t => t / (1 + |t|)
  have hφ_lt_one : ∀ t : ℝ, φ t < 1 := fun t => by
    have hpos : 0 < 1 + |t| := by positivity
    rw [div_lt_one hpos]
    linarith [le_abs_self t]
  have hφ_gt_neg_one : ∀ t : ℝ, -1 < φ t := fun t => by
    have hpos : 0 < 1 + |t| := by positivity
    rw [lt_div_iff₀ hpos]
    linarith [neg_abs_le t]
  have hφ_strictMono : StrictMono φ := by
    intro s t hst
    have hs : 0 < 1 + |s| := by positivity
    have ht : 0 < 1 + |t| := by positivity
    rw [div_lt_div_iff₀ hs ht]
    rcases le_or_gt 0 s with hs0 | hs0
    · have ht0 : 0 ≤ t := hs0.trans hst.le
      rw [abs_of_nonneg hs0, abs_of_nonneg ht0]; nlinarith
    · rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_neg hs0, abs_of_nonneg ht0]; nlinarith
      · rw [abs_of_neg hs0, abs_of_neg ht0]; nlinarith
  refine ⟨fun x => if x ∈ Xerr then 2 else φ (a x),
    fun y => if y ∈ Yerr then -2 else φ (b y), ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ,
    and_true, true_and, not_or]
  by_cases hx : x ∈ Xerr <;> by_cases hy : y ∈ Yerr
  · simp [hx, hy]
  · simp only [hx, hy, ↓reduceIte, not_true_eq_false, false_and, and_false, false_iff, not_lt]
    linarith [hφ_lt_one (b y)]
  · simp only [hx, hy, ↓reduceIte, not_true_eq_false, and_false, false_iff, not_lt]
    linarith [hφ_gt_neg_one (a x)]
  · simp only [hx, hy, ↓reduceIte, not_false_eq_true, and_true]
    exact hφ_strictMono.lt_iff_lt.symm

/-- A partial assignment `ρ ∈ {0, 1, *}^n`, where `none` represents `*` (`paper.md:154`). -/
abbrev PartialAssign (n : ℕ) := Fin n → Option Bool

namespace PartialAssign

/-- The all-free partial assignment `*ⁿ`. -/
@[expose] def empty (n : ℕ) : PartialAssign n := fun _ => none

/-- The set of free coordinates `free ρ = ρ⁻¹(*)` (`paper.md:154`). -/
@[expose] def free {n : ℕ} (ρ : PartialAssign n) : Finset (Fin n) :=
  univ.filter fun i => ρ i = none

/-- The set of fixed coordinates `fix ρ = [n] \ free ρ` (`paper.md:154`). -/
@[expose] def fix {n : ℕ} (ρ : PartialAssign n) : Finset (Fin n) :=
  univ.filter fun i => (ρ i).isSome

/-- The width `|fix ρ|` of a partial assignment (`paper.md:154`). -/
@[expose] def width {n : ℕ} (ρ : PartialAssign n) : ℕ :=
  (fix ρ).card

/-- Whether a total assignment `z : Fin n → Bool` is consistent with `ρ` (`paper.md:154`). -/
@[expose] def Consistent {n : ℕ} (ρ : PartialAssign n) (z : Fin n → Bool) : Prop :=
  ∀ i b, ρ i = some b → z i = b

/-- The subcube `C_ρ⁻¹(1) = {z ∈ {0,1}^n | z consistent with ρ}` (`paper.md:154`). -/
@[expose] def subcube {n : ℕ} (ρ : PartialAssign n) : Set (Fin n → Bool) :=
  {z | Consistent ρ z}

/-- Partial assignment `ρ₂` extends `ρ₁` if `ρ₂` agrees with `ρ₁` on every coordinate fixed by
`ρ₁`. -/
@[expose] def Extends {n : ℕ} (ρ₁ ρ₂ : PartialAssign n) : Prop :=
  ∀ i b, ρ₁ i = some b → ρ₂ i = some b

/-- Update `ρ` at coordinate `i` to `v : Option Bool`. -/
@[expose] def set {n : ℕ} (ρ : PartialAssign n) (i : Fin n) (v : Option Bool) :
    PartialAssign n :=
  Function.update ρ i v

@[simp] theorem mem_free {n : ℕ} (ρ : PartialAssign n) (i : Fin n) :
    i ∈ free ρ ↔ ρ i = none := by
  simp [free]

@[simp] theorem mem_fix {n : ℕ} (ρ : PartialAssign n) (i : Fin n) :
    i ∈ fix ρ ↔ (ρ i).isSome := by
  simp [fix]

theorem compl_fix {n : ℕ} (ρ : PartialAssign n) : (fix ρ)ᶜ = free ρ := by
  ext i
  cases h : ρ i <;> simp [fix, free, h]

theorem compl_free {n : ℕ} (ρ : PartialAssign n) : (free ρ)ᶜ = fix ρ := by
  rw [← compl_fix, compl_compl]

theorem disjoint_fix_free {n : ℕ} (ρ : PartialAssign n) : Disjoint (fix ρ) (free ρ) := by
  rw [← compl_fix]
  exact disjoint_compl_right

/-- Every coordinate is unassigned under `PartialAssign.empty`. -/
theorem empty_apply (n : ℕ) (i : Fin n) : empty n i = none :=
  rfl

/-- Width of a partial assignment equals the cardinality of its fixed coordinates. -/
theorem width_eq_card_fix {n : ℕ} (ρ : PartialAssign n) : width ρ = (fix ρ).card :=
  rfl

/-- Membership in `ρ.subcube` is agreement with `ρ` on every fixed coordinate. -/
theorem mem_subcube_iff {n : ℕ} {ρ : PartialAssign n} {z : Fin n → Bool} :
    z ∈ subcube ρ ↔ ∀ i b, ρ i = some b → z i = b :=
  Iff.rfl

/-- Updating a partial assignment at coordinate `i` sets coordinate `i` to the new value. -/
@[simp] theorem set_self {n : ℕ} (ρ : PartialAssign n) (i : Fin n) (v : Option Bool) :
    ρ.set i v i = v := by
  simp [set]

/-- Updating a partial assignment at coordinate `i` leaves every other coordinate unchanged. -/
theorem set_ne {n : ℕ} (ρ : PartialAssign n) {i j : Fin n} (hji : j ≠ i) (v : Option Bool) :
    ρ.set i v j = ρ j := by
  simp [set, hji]

/-- Forgetting coordinate `i` erases `i` from `fix ρ`. -/
theorem fix_set_none {n : ℕ} (ρ : PartialAssign n) (i : Fin n) :
    (ρ.set i none).fix = ρ.fix.erase i := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [mem_fix, set_self]
  · simp [mem_fix, set_ne ρ hji, hji]

/-- Fixing coordinate `i` to `some b` inserts `i` into `fix ρ`. -/
theorem fix_set_some {n : ℕ} (ρ : PartialAssign n) (i : Fin n) (b : Bool) :
    (ρ.set i (some b)).fix = insert i ρ.fix := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [mem_fix, set_self]
  · simp [mem_fix, set_ne ρ hji, hji]

theorem width_le {n : ℕ} (ρ : PartialAssign n) : width ρ ≤ n := by
  simpa [width] using card_le_univ (fix ρ)

@[simp] theorem fix_empty (n : ℕ) : fix (empty n) = ∅ := by
  ext i; simp [fix, empty]

@[simp] theorem free_empty (n : ℕ) : free (empty n) = univ := by
  ext i; simp [free, empty]

@[simp] theorem width_empty (n : ℕ) : width (empty n) = 0 := by
  simp [width]

@[simp] theorem subcube_empty (n : ℕ) : subcube (empty n) = Set.univ := by
  ext z; simp [subcube, Consistent, empty]

/-- Every subcube `C_ρ⁻¹(1)` is nonempty. -/
theorem subcube_nonempty {n : ℕ} (ρ : PartialAssign n) : (subcube ρ).Nonempty := by
  refine ⟨fun i => (ρ i).getD false, ?_⟩
  intro i b h
  simp [h]

/-- `C_{ρ₂}⁻¹(1) ⊆ C_{ρ₁}⁻¹(1)` if and only if `ρ₂` extends `ρ₁`. -/
theorem subcube_subset_iff {n : ℕ} {ρ₁ ρ₂ : PartialAssign n} :
    subcube ρ₂ ⊆ subcube ρ₁ ↔ Extends ρ₁ ρ₂ := by
  constructor
  · intro h i b h1
    cases h2 : ρ₂ i with
    | some b' =>
      obtain ⟨z, hz⟩ := subcube_nonempty ρ₂
      have hb1 := h hz i b h1
      have hb2 := hz i b' h2
      rw [← hb2, hb1]
    | none =>
      let z : Fin n → Bool := fun j => if j = i then !b else (ρ₂ j).getD false
      have hz : z ∈ subcube ρ₂ := by
        intro j c hj
        by_cases hji : j = i
        · subst hji; rw [h2] at hj; cases hj
        · simp [z, hji, hj]
      have := h hz i b h1
      simp [z] at this
  · intro h z hz i b h1
    exact hz i b (h i b h1)

/-- Equality of subcubes implies equality of partial assignments. -/
theorem subcube_injective {n : ℕ} : Function.Injective (subcube (n := n)) := by
  intro ρ₁ ρ₂ h
  have h12 : Extends ρ₂ ρ₁ := subcube_subset_iff.mp h.subset
  have h21 : Extends ρ₁ ρ₂ := subcube_subset_iff.mp h.symm.subset
  funext i
  cases hi1 : ρ₁ i with
  | none =>
    cases hi2 : ρ₂ i with
    | none => rfl
    | some b => exact absurd (h12 i b hi2) (by rw [hi1]; simp)
  | some b => exact (h21 i b hi1).symm

/-- **Subcube binary covering dichotomy**: if `C_ρ ⊆ C_{ρ₁} ∪ C_{ρ₂}`, then either `C_ρ ⊆ C_{ρ₁}`,
or `C_ρ ⊆ C_{ρ₂}`, or there is a single coordinate `i ∈ free ρ` on which `ρ₁` and `ρ₂` take
opposite values and fix no other coordinates outside `fix ρ`. -/
theorem subcube_subset_union_subcube {n : ℕ} {ρ ρ₁ ρ₂ : PartialAssign n}
    (hcov : subcube ρ ⊆ subcube ρ₁ ∪ subcube ρ₂) :
    subcube ρ ⊆ subcube ρ₁ ∨ subcube ρ ⊆ subcube ρ₂ ∨
      ∃ (i : Fin n) (b : Bool), ρ i = none ∧
        ρ₁ i = some b ∧ ρ₂ i = some (!b) ∧
        (∀ j c, j ≠ i → ρ₁ j = some c → ρ j = some c) ∧
        (∀ j c, j ≠ i → ρ₂ j = some c → ρ j = some c) := by
  by_cases h1 : subcube ρ ⊆ subcube ρ₁
  · exact .inl h1
  by_cases h2 : subcube ρ ⊆ subcube ρ₂
  · exact .inr (.inl h2)
  right; right
  have hcomp1 : ∀ j c₁ c₂, ρ j = some c₁ → ρ₁ j = some c₂ → c₁ = c₂ := by
    intro j c₁ c₂ hj1 hj2
    by_contra hne
    apply h2
    intro z hz
    rcases hcov hz with hz1 | hz2
    · exact absurd ((hz j c₁ hj1).symm.trans (hz1 j c₂ hj2)) hne
    · exact hz2
  have hcomp2 : ∀ j c₁ c₂, ρ j = some c₁ → ρ₂ j = some c₂ → c₁ = c₂ := by
    intro j c₁ c₂ hj1 hj2
    by_contra hne
    apply h1
    intro z hz
    rcases hcov hz with hz1 | hz2
    · exact hz1
    · exact absurd ((hz j c₁ hj1).symm.trans (hz2 j c₂ hj2)) hne
  have hex : ∃ i b, ρ i = none ∧ ρ₁ i = some b ∧ ρ₂ i = some (!b) := by
    by_contra hno
    push Not at hno
    let z : Fin n → Bool := fun j =>
      match ρ j with
      | some c => c
      | none =>
        match ρ₁ j with
        | some c => !c
        | none =>
          match ρ₂ j with
          | some c => !c
          | none => false
    have hz : z ∈ subcube ρ := by
      intro j c hj; simp [z, hj]
    rcases hcov hz with hz1 | hz2
    · apply h1
      rw [subcube_subset_iff]
      intro j c hj1
      cases hj : ρ j with
      | some c' => rw [hcomp1 j c' c hj hj1]
      | none =>
        have := hz1 j c hj1
        simp [z, hj, hj1] at this
    · apply h2
      rw [subcube_subset_iff]
      intro j c hj2
      cases hj : ρ j with
      | some c' => rw [hcomp2 j c' c hj hj2]
      | none =>
        cases hj1 : ρ₁ j with
        | none =>
          have := hz2 j c hj2
          simp [z, hj, hj1, hj2] at this
        | some c₁ =>
          have hne := hno j c₁ hj hj1
          have hc : c₁ = c := by
            cases c₁ <;> cases c <;> simp_all
          subst hc
          have := hz2 j c₁ hj2
          simp [z, hj, hj1] at this
  obtain ⟨i, b, hi, hi1, hi2⟩ := hex
  refine ⟨i, b, hi, hi1, hi2, ?_, ?_⟩
  · intro j c hji hj1
    cases hj : ρ j with
    | some c' => rw [hcomp1 j c' c hj hj1]
    | none =>
      let z : Fin n → Bool := fun k =>
        if k = j then !c
        else if k = i then b
        else (ρ k).getD false
      have hz : z ∈ subcube ρ := by
        intro k d hk
        have hkj : k ≠ j := fun h => by subst h; rw [hj] at hk; cases hk
        have hki : k ≠ i := fun h => by subst h; rw [hi] at hk; cases hk
        simp [z, hkj, hki, hk]
      rcases hcov hz with hz1 | hz2
      · have := hz1 j c hj1; simp [z] at this
      · have := hz2 i (!b) hi2; simp [z, hji.symm] at this
  · intro j c hji hj2
    cases hj : ρ j with
    | some c' => rw [hcomp2 j c' c hj hj2]
    | none =>
      let z : Fin n → Bool := fun k =>
        if k = j then !c
        else if k = i then !b
        else (ρ k).getD false
      have hz : z ∈ subcube ρ := by
        intro k d hk
        have hkj : k ≠ j := fun h => by subst h; rw [hj] at hk; cases hk
        have hki : k ≠ i := fun h => by subst h; rw [hi] at hk; cases hk
        simp [z, hkj, hki, hk]
      rcases hcov hz with hz1 | hz2
      · have := hz1 i b hi1; simp [z, hji.symm] at this
      · have := hz2 j c hj2; simp [z] at this

/-- Width after fixing one variable increases by at most 1. -/
theorem width_set_some_le {n : ℕ} (ρ : PartialAssign n) (i : Fin n) (b : Bool) :
    (ρ.set i (some b)).width ≤ ρ.width + 1 := by
  have hsub : fix (ρ.set i (some b)) ⊆ insert i (fix ρ) := by
    intro j hj
    rw [mem_insert, mem_fix]
    by_cases hji : j = i
    · exact .inl hji
    · right
      rw [mem_fix, set, Function.update_of_ne hji] at hj
      exact hj
  exact (card_le_card hsub).trans (card_insert_le i (fix ρ))

/-- Width after forgetting one variable does not increase. -/
theorem width_set_none_le {n : ℕ} (ρ : PartialAssign n) (i : Fin n) :
    (ρ.set i none).width ≤ ρ.width := by
  have hsub : fix (ρ.set i none) ⊆ fix ρ := by
    intro j hj
    rw [mem_fix] at hj ⊢
    by_cases hji : j = i
    · subst hji; simp [set] at hj
    · rwa [set, Function.update_of_ne hji] at hj
  exact card_le_card hsub

/-- Updating `ρ` to `some b` on `i` restricts the subcube to `{z ∈ C_ρ | z i = b}`. -/
theorem subcube_set_some {n : ℕ} (ρ : PartialAssign n) (i : Fin n) (b : Bool) (hi : ρ i = none) :
    (ρ.set i (some b)).subcube = {z ∈ ρ.subcube | z i = b} := by
  ext z
  simp only [subcube, Consistent, Set.mem_ofPred_eq, set]
  constructor
  · intro h
    refine ⟨fun j c hj => ?_, h i b (by simp)⟩
    have hji : j ≠ i := fun h' => by subst h'; rw [hi] at hj; cases hj
    exact h j c (by rwa [Function.update_of_ne hji])
  · rintro ⟨hz, hzi⟩ j c hj
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, Option.some.injEq] at hj
      exact hj ▸ hzi
    · rw [Function.update_of_ne hji] at hj
      exact hz j c hj

/-- Every point of `C_ρ` falls in either `C_{ρ[i ↦ false]}` or `C_{ρ[i ↦ true]}`. -/
theorem subcube_subset_set_union {n : ℕ} (ρ : PartialAssign n) (i : Fin n) (hi : ρ i = none) :
    ρ.subcube ⊆ (ρ.set i (some false)).subcube ∪ (ρ.set i (some true)).subcube := by
  intro z hz
  rw [Set.mem_union, subcube_set_some ρ i false hi, subcube_set_some ρ i true hi]
  cases hzi : z i
  · exact .inl ⟨hz, hzi⟩
  · exact .inr ⟨hz, hzi⟩

/-- Extending `ρ` on a set `J` by a total assignment `z` produces a partial assignment of width
at most `|fix ρ ∪ J|`. -/
@[expose] def extendBy {n : ℕ} (ρ : PartialAssign n) (J : Finset (Fin n)) (z : Fin n → Bool) :
    PartialAssign n :=
  fun i => if i ∈ J then some (z i) else ρ i

theorem fix_extendBy {n : ℕ} (ρ : PartialAssign n) (J : Finset (Fin n)) (z : Fin n → Bool) :
    (extendBy ρ J z).fix = ρ.fix ∪ J := by
  ext i
  simp only [PartialAssign.mem_fix, extendBy, mem_union]
  by_cases hi : i ∈ J <;> simp [hi]

theorem width_extendBy {n : ℕ} (ρ : PartialAssign n) (J : Finset (Fin n)) (z : Fin n → Bool) :
    (extendBy ρ J z).width = (ρ.fix ∪ J).card := by
  rw [width, fix_extendBy]

/-- On coordinates in `J`, `extendBy ρ J z` takes the value `some (z i)`. -/
theorem extendBy_of_mem {n : ℕ} (ρ : PartialAssign n) {J : Finset (Fin n)} {z : Fin n → Bool}
    {i : Fin n} (hi : i ∈ J) :
    extendBy ρ J z i = some (z i) := by
  simp [extendBy, hi]

/-- Outside `J`, `extendBy ρ J z` agrees with `ρ`. -/
theorem extendBy_of_notMem {n : ℕ} (ρ : PartialAssign n) {J : Finset (Fin n)} {z : Fin n → Bool}
    {i : Fin n} (hi : i ∉ J) :
    extendBy ρ J z i = ρ i := by
  simp [extendBy, hi]

end PartialAssign

/-- The family of feasible sets of width-`≤ w` conjunctions of literals over `{0, 1}^n`
(`paper.md:72-79`). Includes `∅` (unsatisfiable conjunctions) and all subcubes `C_ρ⁻¹(1)`
with `|fix ρ| ≤ w`. -/
@[expose] def ConjunctionsOfWidth (n w : ℕ) : Set (Set (Fin n → Bool)) :=
  {A | A = ∅ ∨ ∃ ρ : PartialAssign n, ρ.width ≤ w ∧ A = ρ.subcube}

/-- The family of all conjunctions of literals over `{0, 1}^n` (`paper.md:72`). -/
@[expose] def Conjunctions (n : ℕ) : Set (Set (Fin n → Bool)) :=
  ConjunctionsOfWidth n n

theorem conjunctionsOfWidth_mono {n w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    ConjunctionsOfWidth n w₁ ⊆ ConjunctionsOfWidth n w₂ := by
  rintro A (rfl | ⟨ρ, hρ, rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨ρ, hρ.trans hw, rfl⟩

theorem conjunctionsOfWidth_subset_conjunctions (n w : ℕ) :
    ConjunctionsOfWidth n w ⊆ Conjunctions n := by
  rintro A (rfl | ⟨ρ, _, rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨ρ, ρ.width_le, rfl⟩

/-- Feasible set of a syntactic conjunction of literals `c : List (Literal (Fin n))`. -/
@[expose] def conjunctionSet {n : ℕ} (c : List (Literal (Fin n))) : Set (Fin n → Bool) :=
  {z | ∀ l ∈ c, Literal.eval z l = true}

/-- Membership in `conjunctionSet c` means every literal of `c` evaluates to `true`. -/
theorem mem_conjunctionSet_iff {n : ℕ} {c : List (Literal (Fin n))} {z : Fin n → Bool} :
    z ∈ conjunctionSet c ↔ ∀ l ∈ c, Literal.eval z l = true :=
  Iff.rfl

/-- Width of a syntactic conjunction of literals: number of distinct literals. -/
@[expose] def conjunctionLitWidth {n : ℕ} (c : List (Literal (Fin n))) : ℕ :=
  c.toFinset.card

/-- The feasible set of any syntactic conjunction of width `≤ w` belongs to
`ConjunctionsOfWidth n w`. -/
theorem conjunctionSet_mem_conjunctionsOfWidth {n w : ℕ} (c : List (Literal (Fin n)))
    (hw : conjunctionLitWidth c ≤ w) :
    conjunctionSet c ∈ ConjunctionsOfWidth n w := by
  classical
  by_cases hcon : ∃ i : Fin n, (i, true) ∈ c ∧ (i, false) ∈ c
  · left
    ext z
    simp only [conjunctionSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hz
    obtain ⟨i, ht, hf⟩ := hcon
    have h1 := (Literal.eval_eq_true_iff z (i, true)).mp (hz _ ht)
    have h2 := (Literal.eval_eq_true_iff z (i, false)).mp (hz _ hf)
    exact Bool.noConfusion (h1.symm.trans h2)
  · right
    push Not at hcon
    let ρ : PartialAssign n := fun i =>
      if (i, true) ∈ c then some true
      else if (i, false) ∈ c then some false
      else none
    have hwidth : ρ.width ≤ conjunctionLitWidth c := by
      have hinj : Set.InjOn (fun i : Fin n => (i, (ρ i).getD false)) (ρ.fix : Set (Fin n)) :=
        fun i _ j _ h => (Prod.mk.inj h).1
      have hmaps : Set.MapsTo (fun i : Fin n => (i, (ρ i).getD false))
          (ρ.fix : Set (Fin n)) (c.toFinset : Set (Literal (Fin n))) := by
        intro i hi
        have hi' : (ρ i).isSome = true := (PartialAssign.mem_fix ρ i).mp hi
        simp only [SetLike.mem_coe, List.mem_toFinset]
        by_cases h1 : (i, true) ∈ c
        · simp [ρ, h1]
        · by_cases h2 : (i, false) ∈ c
          · simp [ρ, h1, h2]
          · simp [ρ, h1, h2] at hi'
      exact card_le_card_of_injOn _ hmaps hinj
    refine ⟨ρ, hwidth.trans hw, ?_⟩
    ext z
    simp only [conjunctionSet, PartialAssign.subcube, PartialAssign.Consistent, Set.mem_ofPred_eq]
    constructor
    · intro hz i b hρ
      dsimp only [ρ] at hρ
      split_ifs at hρ with h1 h2
      · cases hρ
        exact (Literal.eval_eq_true_iff z (i, true)).mp (hz _ h1)
      · cases hρ
        exact (Literal.eval_eq_true_iff z (i, false)).mp (hz _ h2)
    · intro hz ⟨i, b⟩ hl
      rw [Literal.eval_eq_true_iff]
      cases b
      · have hnt : (i, true) ∉ c := fun ht => hcon i ht hl
        exact hz i false (by simp [ρ, hnt, hl])
      · exact hz i true (by simp [ρ, hl])

/-- Every nonempty `A ∈ ConjunctionsOfWidth n w` is the feasible set of a syntactic conjunction
of width at most `w`. -/
theorem exists_conjunction_of_mem_conjunctionsOfWidth {n w : ℕ} {A : Set (Fin n → Bool)}
    (hA : A ∈ ConjunctionsOfWidth n w) (hne : A.Nonempty) :
    ∃ c : List (Literal (Fin n)), conjunctionLitWidth c ≤ w ∧ conjunctionSet c = A := by
  classical
  rcases hA with rfl | ⟨ρ, hρ, rfl⟩
  · exact absurd hne Set.not_nonempty_empty
  let c : List (Literal (Fin n)) :=
    (ρ.fix.toList).map fun i => (i, (ρ i).getD false)
  refine ⟨c, ?_, ?_⟩
  · calc conjunctionLitWidth c ≤ c.length := List.toFinset_card_le c
      _ = ρ.width := by simp [c, PartialAssign.width]
      _ ≤ w := hρ
  · ext z
    simp only [conjunctionSet, PartialAssign.subcube, PartialAssign.Consistent, Set.mem_ofPred_eq,
      c, List.mem_map, mem_toList, PartialAssign.mem_fix]
    constructor
    · intro hz i b hρi
      have hmem : ∃ a, (ρ a).isSome = true ∧ (a, (ρ a).getD false) = (i, b) :=
        ⟨i, by simp [hρi], by simp [hρi]⟩
      exact (Literal.eval_eq_true_iff z (i, b)).mp (hz _ hmem)
    · rintro hz l ⟨i, hi, rfl⟩
      cases hρi : ρ i with
      | none => simp [hρi] at hi
      | some b =>
        rw [Literal.eval_eq_true_iff]
        simpa [hρi] using hz i b hρi

/-! ### Existence of DAGs and complexity measures -/

/-- Any total search problem on a finite product domain `X × Y` with nonempty output type admits
a rectangle-DAG. -/
theorem exists_rectDAG_of_isTotal {X Y O : Type*} [Finite X] [Finite Y] [Nonempty O]
    {S : SearchProblem (X × Y) O} (hS : IsTotal S) :
    Nonempty (FDAG (Rectangles X Y) S) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  obtain ⟨o₀⟩ := ‹Nonempty O›
  have hrow : ∀ (x : X) (B : Finset Y),
      Nonempty (SubFDAG (Rectangles X Y) S (({x} : Set X) ×ˢ (B : Set Y))) := by
    intro x B
    induction B using Finset.induction_on with
    | empty =>
      refine ⟨SubFDAG.leaf ⟨{x}, ∅, by simp⟩ o₀ fun p hp => by simp at hp⟩
    | @insert y B _ ih =>
      obtain ⟨D₂⟩ := ih
      obtain ⟨o, ho⟩ := hS (x, y)
      refine ⟨SubFDAG.join ⟨{x}, (insert y B : Finset Y), rfl⟩ ?_
        (SubFDAG.leaf ⟨{x}, {y}, rfl⟩ o fun p hp => by
          rcases hp with ⟨rfl, rfl⟩; exact ho) D₂⟩
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hb
      rcases hb with rfl | hb
      · exact .inl ⟨ha, rfl⟩
      · exact .inr ⟨ha, hb⟩
  have hrect : ∀ (A : Finset X) (B : Finset Y),
      Nonempty (SubFDAG (Rectangles X Y) S ((A : Set X) ×ˢ (B : Set Y))) := by
    intro A B
    induction A using Finset.induction_on with
    | empty =>
      refine ⟨SubFDAG.leaf ⟨∅, (B : Set Y), by simp⟩ o₀ fun p hp => by simp at hp⟩
    | @insert x A _ ih =>
      obtain ⟨D₁⟩ := hrow x B
      obtain ⟨D₂⟩ := ih
      refine ⟨SubFDAG.join ⟨(insert x A : Finset X), (B : Set Y), rfl⟩ ?_ D₁ D₂⟩
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff] at ha
      rcases ha with rfl | ha
      · exact .inl ⟨rfl, hb⟩
      · exact .inr ⟨ha, hb⟩
  obtain ⟨D⟩ := hrect univ univ
  have huniv : ((univ : Finset X) : Set X) ×ˢ ((univ : Finset Y) : Set Y) = Set.univ := by simp
  rw [huniv] at D
  exact ⟨D.toFDAG⟩

/-- Any total search problem on a finite nonempty product domain admits a rectangle-DAG. -/
theorem exists_rectDAG_of_isTotal_nonempty {X Y O : Type*} [Finite X] [Finite Y]
    [Nonempty X] [Nonempty Y] {S : SearchProblem (X × Y) O} (hS : IsTotal S) :
    Nonempty (FDAG (Rectangles X Y) S) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨o, _⟩ := hS (x, y)
  have : Nonempty O := ⟨o⟩
  exact exists_rectDAG_of_isTotal hS

/-- Any total search problem on `{0, 1}^n` admits a width-`n` conjunction-DAG. -/
theorem exists_conjDAG_of_isTotal {n : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O} (hS : IsTotal S) :
    Nonempty (FDAG (Conjunctions n) S) := by
  have hsub : ∀ k (ρ : PartialAssign n), ρ.free.card = k →
      Nonempty (SubFDAG (Conjunctions n) S ρ.subcube) := by
    intro k
    induction k with
    | zero =>
      intro ρ hk
      have hfree : ρ.free = ∅ := card_eq_zero.mp hk
      let z₀ : Fin n → Bool := fun i => (ρ i).getD false
      obtain ⟨o, ho⟩ := hS z₀
      refine ⟨SubFDAG.leaf (.inr ⟨ρ, ρ.width_le, rfl⟩) o ?_⟩
      intro z hz
      have hzeq : z = z₀ := by
        funext i
        cases hi : ρ i with
        | none =>
          have : i ∈ ρ.free := (PartialAssign.mem_free ρ i).mpr hi
          rw [hfree] at this
          exact (notMem_empty i this).elim
        | some b =>
          simpa [z₀, hi] using hz i b hi
      rwa [hzeq]
    | succ k ih =>
      intro ρ hk
      have hne : ρ.free.Nonempty := card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      have hri : ρ i = none := (PartialAssign.mem_free ρ i).mp hi
      have hcard (b : Bool) : (ρ.set i (some b)).free.card = k := by
        have hfeq : (ρ.set i (some b)).free = ρ.free.erase i := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [PartialAssign.set]
          · simp [PartialAssign.set, hji]
        rw [hfeq, card_erase_of_mem hi, hk]
        omega
      obtain ⟨D₀⟩ := ih (ρ.set i (some false)) (hcard false)
      obtain ⟨D₁⟩ := ih (ρ.set i (some true)) (hcard true)
      exact ⟨SubFDAG.join (.inr ⟨ρ, ρ.width_le, rfl⟩)
        (PartialAssign.subcube_subset_set_union ρ i hri) D₀ D₁⟩
  obtain ⟨D⟩ := hsub (PartialAssign.empty n).free.card (PartialAssign.empty n) rfl
  rw [PartialAssign.subcube_empty] at D
  exact ⟨D.toFDAG⟩

/-- Rectangle-DAG complexity `rect-DAG(S)`: least size of a rectangle-DAG solving `S`
(`paper.md:65`). -/
noncomputable def rectDAG {X Y O : Type*} (S : SearchProblem (X × Y) O) : ℕ :=
  sInf {s | ∃ D : FDAG (Rectangles X Y) S, D.size = s}

/-- Triangle-DAG complexity `tri-DAG(S)`: least size of a triangle-DAG solving `S`
(`paper.md:125`). -/
noncomputable def triDAG {X Y O : Type*} (S : SearchProblem (X × Y) O) : ℕ :=
  sInf {s | ∃ D : FDAG (Triangles X Y) S, D.size = s}

/-- Conjunction-DAG size complexity `conj-DAG(S)`: least size of a conjunction-DAG solving `S`
(`paper.md:76`). -/
noncomputable def conjDAG {n : ℕ} {O : Type*} (S : SearchProblem (Fin n → Bool) O) : ℕ :=
  sInf {s | ∃ D : FDAG (Conjunctions n) S, D.size = s}

/-- Conjunction-DAG width complexity `w(S)`: least width of a conjunction-DAG solving `S`
(`paper.md:77`). -/
noncomputable def conjWidth {n : ℕ} {O : Type*} (S : SearchProblem (Fin n → Bool) O) : ℕ :=
  sInf {w | Nonempty (FDAG (ConjunctionsOfWidth n w) S)}

theorem rectDAG_le_of_dag {X Y O : Type*} {S : SearchProblem (X × Y) O}
    (D : FDAG (Rectangles X Y) S) : rectDAG S ≤ D.size :=
  Nat.sInf_le ⟨D, rfl⟩

theorem triDAG_le_of_dag {X Y O : Type*} {S : SearchProblem (X × Y) O}
    (D : FDAG (Triangles X Y) S) : triDAG S ≤ D.size :=
  Nat.sInf_le ⟨D, rfl⟩

theorem conjDAG_le_of_dag {n : ℕ} {O : Type*} {S : SearchProblem (Fin n → Bool) O}
    (D : FDAG (Conjunctions n) S) : conjDAG S ≤ D.size :=
  Nat.sInf_le ⟨D, rfl⟩

theorem conjWidth_le_of_dag {n w : ℕ} {O : Type*} {S : SearchProblem (Fin n → Bool) O}
    (D : FDAG (ConjunctionsOfWidth n w) S) : conjWidth S ≤ w :=
  Nat.sInf_le ⟨D⟩

theorem exists_rectDAG_eq {X Y O : Type*} {S : SearchProblem (X × Y) O}
    (h : Nonempty (FDAG (Rectangles X Y) S)) :
    ∃ D : FDAG (Rectangles X Y) S, D.size = rectDAG S :=
  Nat.sInf_mem (s := {s | ∃ D : FDAG (Rectangles X Y) S, D.size = s})
    ⟨h.some.size, h.some, rfl⟩

theorem exists_triDAG_eq {X Y O : Type*} {S : SearchProblem (X × Y) O}
    (h : Nonempty (FDAG (Triangles X Y) S)) :
    ∃ D : FDAG (Triangles X Y) S, D.size = triDAG S :=
  Nat.sInf_mem (s := {s | ∃ D : FDAG (Triangles X Y) S, D.size = s})
    ⟨h.some.size, h.some, rfl⟩

theorem exists_conjDAG_eq {n : ℕ} {O : Type*} {S : SearchProblem (Fin n → Bool) O}
    (h : Nonempty (FDAG (Conjunctions n) S)) :
    ∃ D : FDAG (Conjunctions n) S, D.size = conjDAG S :=
  Nat.sInf_mem (s := {s | ∃ D : FDAG (Conjunctions n) S, D.size = s})
    ⟨h.some.size, h.some, rfl⟩

theorem exists_conjDAG_of_conjWidth {n : ℕ} {O : Type*} {S : SearchProblem (Fin n → Bool) O}
    (hS : IsTotal S) :
    Nonempty (FDAG (ConjunctionsOfWidth n (conjWidth S)) S) :=
  Nat.sInf_mem (s := {w | Nonempty (FDAG (ConjunctionsOfWidth n w) S)})
    ⟨n, exists_conjDAG_of_isTotal hS⟩

theorem conjWidth_le_n {n : ℕ} {O : Type*} {S : SearchProblem (Fin n → Bool) O}
    (hS : IsTotal S) : conjWidth S ≤ n :=
  conjWidth_le_of_dag (exists_conjDAG_of_isTotal hS).some

/-- Every rectangle-DAG is a triangle-DAG, so `tri-DAG(S) ≤ rect-DAG(S)` (`paper.md:121`). -/
theorem triDAG_le_rectDAG {X Y O : Type*} {S : SearchProblem (X × Y) O}
    (h : Nonempty (FDAG (Rectangles X Y) S)) : triDAG S ≤ rectDAG S := by
  obtain ⟨D, hD⟩ := exists_rectDAG_eq h
  rw [← hD]
  exact triDAG_le_of_dag (D.monoFamily (rectangles_subset_triangles X Y))

/-! ### Section 4.1: Min-entropy, `δ`-density, `ρ`-like sets, and `ρ`-structured rectangles -/

/-- Definition 4.1 (`paper.md:162`): a uniform random variable on a finite set `X ⊆ [m]^n` is
`δ`-dense on coordinates `J ⊆ [n]` if for every nonempty `I ⊆ J`, the marginal `X_I` has
min-entropy at least `δ · |I| log₂ m` (equivalently `IsDense (m ^ δ) J X` for nonempty `X`). -/
@[expose] def IsDeltaDense {n m : ℕ} (δ : ℝ) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) : Prop :=
  IsDense ((m : ℝ) ^ δ) J X

/-- Equivalence between `IsDeltaDense δ J X` and the min-entropy condition of Definition 4.1
using `Cslib.Probability.PMF.minEntropy` (`paper.md:162`). -/
theorem isDeltaDense_iff_minEntropy {n m : ℕ} (hm : 1 ≤ m) (δ : ℝ) (J : Finset (Fin n))
    {X : Finset (Fin n → Fin m)} (hX : X.Nonempty) :
    IsDeltaDense δ J X ↔
      ∀ (I : Finset (Fin n)), I ⊆ J → I.Nonempty →
        δ * (I.card : ℝ) * Real.logb 2 m ≤
          Cslib.Probability.PMF.minEntropy
            ((Cslib.Probability.PMF.uniformOfFinset X hX).map fun x (i : I) => x i) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow_pos : ∀ k : ℕ, (0 : ℝ) < ((m : ℝ) ^ δ) ^ k := fun k => by positivity
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hrpow_eq (I : Finset (Fin n)) :
      (2 : ℝ) ^ (-(δ * (I.card : ℝ) * Real.logb 2 m)) = (((m : ℝ) ^ δ) ^ I.card)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast ((m : ℝ) ^ δ) I.card,
      ← Real.rpow_mul hm0.le]
    congr 1
    rw [mul_comm (δ * (I.card : ℝ)) (Real.logb 2 m), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hm0]
  have hmass_fn (I : Finset (Fin n)) (a : I → Fin m) (α : Fin n → Fin m)
      (hα : ∀ i : I, α i.1 = a i) :
      (((Cslib.Probability.PMF.uniformOfFinset X hX).map fun x (i : I) => x i) a).toReal =
        ((X.filter fun x => ∀ i ∈ I, x i = α i).card : ℝ) / X.card := by
    rw [_root_.PMF.map_apply, tsum_fintype]
    have hsum :
        (∑ x : Fin n → Fin m,
          if a = (fun i : I => x i) then
            Cslib.Probability.PMF.uniformOfFinset X hX x
          else 0) =
        ((X.filter fun x => ∀ i ∈ I, x i = α i).card : ENNReal) * (X.card : ENNReal)⁻¹ := by
      rw [← Finset.sum_filter]
      have hfilt : (univ.filter fun x : Fin n → Fin m => a = fun i : I => x i) ∩ X =
          X.filter fun x => ∀ i ∈ I, x i = α i := by
        ext x
        simp only [mem_inter, mem_filter, mem_univ, true_and, funext_iff, Subtype.forall]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h2, fun i hi => (h1 i hi).symm.trans (hα ⟨i, hi⟩).symm⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun i hi => (hα ⟨i, hi⟩).symm.trans (h2 i hi).symm, h1⟩
      have hterm : ∀ x ∈ univ.filter (fun x : Fin n → Fin m => a = fun i : I => x i),
          Cslib.Probability.PMF.uniformOfFinset X hX x =
            if x ∈ X then (X.card : ENNReal)⁻¹ else 0 := fun x _ => by
        by_cases hx : x ∈ X <;> simp [Cslib.Probability.PMF.uniformOfFinset_apply, hx]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
        show (univ.filter fun x : Fin n → Fin m => a = fun i : I => x i).filter (· ∈ X) =
          (univ.filter fun x : Fin n → Fin m => a = fun i : I => x i) ∩ X from by
            ext x; simp,
        hfilt, Finset.sum_const, nsmul_eq_mul]
    trans (((X.filter fun x => ∀ i ∈ I, x i = α i).card : ENNReal) * (X.card : ENNReal)⁻¹).toReal
    · congr 1
      convert hsum using 2
      split_ifs <;> rfl
    · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, div_eq_mul_inv]
  constructor
  · intro hdense I hIJ hIne
    rw [Cslib.Probability.PMF.le_minEntropy_iff]
    intro a
    let α : Fin n → Fin m := fun i => if hi : i ∈ I then a ⟨i, hi⟩ else hX.choose i
    have hmass := hmass_fn I a α (fun i => by simp [α, i.2])
    rw [hmass, hrpow_eq, div_le_iff₀ hXpos, mul_comm, ← div_eq_mul_inv,
      le_div_iff₀ (hpow_pos I.card)]
    exact hdense I hIJ hIne α
  · intro hmin I hIJ hIne α
    have hI := (Cslib.Probability.PMF.le_minEntropy_iff _).mp (hmin I hIJ hIne)
      (fun i : I => α i.1)
    have hmass := hmass_fn I (fun i : I => α i.1) α (fun _ => rfl)
    rw [hmass, hrpow_eq, div_le_iff₀ hXpos, mul_comm, ← div_eq_mul_inv,
      le_div_iff₀ (hpow_pos I.card)] at hI
    exact hI

/-- A subset `R ⊆ [m]^n × {0,1}^{mn}` is `ρ`-like if its image under `G = IND_m^n` equals the
subcube `C_ρ⁻¹(1)` (`paper.md:157`). -/
@[expose] def IsRhoLike {n m : ℕ} (ρ : PartialAssign n)
    (R : Set ((Fin n → Fin m) × (Fin n → Fin m → Bool))) : Prop :=
  indGadget '' R = ρ.subcube

/-- Definition 4.2 (`paper.md:164-168`): a finite rectangle `X × Y ⊆ [m]^n × {0,1}^{mn}` is
`ρ`-structured if:
1. `X` is nonempty, fixed on `fix ρ`, and `G(X × Y) ⊆ C_ρ⁻¹(1)`;
2. `X` is `0.9`-dense on `free ρ`;
3. `Y` has min-entropy at least `mn - n³`, i.e., `2 ^ (m * n) ≤ 2 ^ (n ^ 3) * |Y|`. -/
structure IsRhoStructured {n m : ℕ} (ρ : PartialAssign n)
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)) : Prop where
  /-- `X` is nonempty. -/
  row_nonempty : X.Nonempty
  /-- All rows in `X` agree on `fix ρ`. -/
  fixed_rows : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ ρ.fix, x i = x' i
  /-- Every pair in `X × Y` maps into `C_ρ⁻¹(1)` under `G`. -/
  consistent : ∀ x ∈ X, ∀ y ∈ Y, ind x y ∈ ρ.subcube
  /-- `X` is `0.9`-dense on `free ρ`. -/
  dense : IsDeltaDense (9 / 10 : ℝ) ρ.free X
  /-- `Y` has min-entropy at least `m * n - n³`, written without `ℕ` subtraction. -/
  col_large : (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (n ^ 3) * (Y.card : ℝ)

/-- Every `ρ`-structured rectangle has nonempty column set `Y`. -/
theorem IsRhoStructured.col_nonempty {n m : ℕ} {ρ : PartialAssign n}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (h : IsRhoStructured ρ X Y) : Y.Nonempty := by
  by_contra hY
  rw [Finset.not_nonempty_iff_eq_empty] at hY
  have hc := h.col_large
  rw [hY, card_empty, Nat.cast_zero, mul_zero] at hc
  linarith [show (0 : ℝ) < (2 : ℝ) ^ (m * n) by positivity]

/-- The `col_large` condition is equivalent to `m * n - n³ ≤ H_∞(Y)` via
`Cslib.Probability.PMF.minEntropy`. -/
theorem col_large_iff_minEntropy {n m : ℕ} {Y : Finset (Fin n → Fin m → Bool)}
    (hY : Y.Nonempty) :
    (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (n ^ 3) * (Y.card : ℝ) ↔
      (m * n : ℝ) - (n ^ 3 : ℝ) ≤
        Cslib.Probability.PMF.minEntropy (Cslib.Probability.PMF.uniformOfFinset Y hY) := by
  rw [Cslib.Probability.PMF.minEntropy_uniformOfFinset Y hY]
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  rw [Real.le_logb_iff_rpow_le (by norm_num) hYpos, Real.rpow_sub (by norm_num),
    div_le_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ^ ((m * n : ℝ)) = (2 : ℝ) ^ (m * n) := by
    exact_mod_cast Real.rpow_natCast (2 : ℝ) (m * n)
  have h2 : (2 : ℝ) ^ ((n ^ 3 : ℝ)) = (2 : ℝ) ^ (n ^ 3) := by
    exact_mod_cast Real.rpow_natCast (2 : ℝ) (n ^ 3)
  rw [h1, h2, mul_comm (Y.card : ℝ)]

end Papers.toc_v016a013
