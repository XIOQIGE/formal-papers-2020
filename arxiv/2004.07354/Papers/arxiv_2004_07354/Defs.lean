module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Crombez, Guilherme D. da Fonseca, Yan
   Gerard, "Efficient Algorithms for Battleship", arXiv:2004.07354,
   https://arxiv.org/abs/2004.07354. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Leaves
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.GCD
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Efficient Algorithms for Battleship

This module defines the mathematical objects of *Efficient Algorithms for Battleship*
(`arXiv:2004.07354`) by Loïc Crombez, Guilherme D. da Fonseca, and Yan Gerard:

* Battleship decision trees built directly on `Cslib.DecisionTree (ℤ × ℤ) (ℤ × ℤ)`, miss counts
  `misses`, worst-case algorithm complexity `treeComplexity`, and the Battleship complexity
  `battleshipComplexity` (`c(S)`).
* Parallelogram-free finite lattice sets (`IsParallelogramFree`).
* The 4-connected integer grid graph `grid4Graph`, 4-connected lattice sets (`IsFourConnected`),
  polyominoes (`IsPolyomino`), horizontal/vertical convexity (`IsHConvex`, `IsVConvex`,
  `IsHVConvex`), and HV-convex polyominoes (`IsHVConvexPolyomino`).
* Digital convex sets (`IsDigitalConvex`), convex-hull lattice points (`hullLatticePoints`),
  lattice diameter (`latticeDiameter`, `d(S)`), and lattice width (`latticeWidth`, `w(S)`).
-/

public section

namespace Papers.arxiv_2004_07354

open Cslib

/-! ### Lattice points and real embedding -/

/-- Canonical embedding of the integer lattice `ℤ × ℤ` into `ℝ × ℝ`. -/
@[expose] def toReal (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

@[simp] theorem toReal_fst (p : ℤ × ℤ) : (toReal p).1 = (p.1 : ℝ) := rfl

@[simp] theorem toReal_snd (p : ℤ × ℤ) : (toReal p).2 = (p.2 : ℝ) := rfl

theorem toReal_mk (x y : ℤ) : toReal (x, y) = ((x : ℝ), (y : ℝ)) := by rfl

theorem toReal_eq_pair (p : ℤ × ℤ) : toReal p = ((p.1 : ℝ), (p.2 : ℝ)) := by rfl

@[simp] theorem toReal_zero : toReal (0 : ℤ × ℤ) = (0 : ℝ × ℝ) := by
  ext <;> simp [toReal]

@[simp] theorem toReal_add (p q : ℤ × ℤ) : toReal (p + q) = toReal p + toReal q := by
  ext <;> simp [toReal]

@[simp] theorem toReal_sub (p q : ℤ × ℤ) : toReal (p - q) = toReal p - toReal q := by
  ext <;> simp [toReal]

@[simp] theorem toReal_neg (p : ℤ × ℤ) : toReal (-p) = -toReal p := by
  ext <;> simp [toReal]

theorem toReal_smul (k : ℤ) (p : ℤ × ℤ) :
    toReal (k • p) = (k : ℝ) • toReal p := by
  ext <;> simp [toReal]

theorem toReal_injective : Function.Injective toReal := by
  intro p q h
  have h1 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Prod.fst h
  have h2 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Prod.snd h
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

@[simp] theorem toReal_inj {p q : ℤ × ℤ} : toReal p = toReal q ↔ p = q :=
  toReal_injective.eq_iff

/-- Integer dot product on `ℤ × ℤ`. -/
@[expose] def dot (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.1 + u.2 * v.2

theorem dot_comm (u v : ℤ × ℤ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

theorem dot_add_right (u v w : ℤ × ℤ) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

theorem dot_sub_right (u v w : ℤ × ℤ) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem dot_neg_left (u v : ℤ × ℤ) : dot (-u) v = -dot u v := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]
  ring

theorem dot_neg_right (u v : ℤ × ℤ) : dot u (-v) = -dot u v := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]
  ring

theorem dot_smul_left (k : ℤ) (u v : ℤ × ℤ) : dot (k • u) v = k * dot u v := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem dot_smul_right (k : ℤ) (u v : ℤ × ℤ) : dot u (k • v) = k * dot u v := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem dot_eq_sum (u v : ℤ × ℤ) : dot u v = u.1 * v.1 + u.2 * v.2 := by rfl

theorem dot_zero_right (u : ℤ × ℤ) : dot u 0 = 0 := by simp [dot]

theorem dot_one_zero (v : ℤ × ℤ) : dot (1, 0) v = v.1 := by simp [dot]

theorem dot_zero_one (v : ℤ × ℤ) : dot (0, 1) v = v.2 := by simp [dot]

theorem dot_one_neg_one (v : ℤ × ℤ) : dot (1, -1) v = v.1 - v.2 := by simp [dot]; ring

/-- Counterclockwise rotation by `π / 2` on `ℤ × ℤ`: `(x, y) ↦ (-y, x)`. -/
@[expose] def rot90 (v : ℤ × ℤ) : ℤ × ℤ :=
  (-v.2, v.1)

@[simp] theorem dot_rot90_self (v : ℤ × ℤ) : dot (rot90 v) v = 0 := by
  simp only [dot, rot90]
  ring

@[simp] theorem dot_self_rot90 (v : ℤ × ℤ) : dot v (rot90 v) = 0 := by
  rw [dot_comm, dot_rot90_self]

theorem dot_rot90_rot90 (u v : ℤ × ℤ) : dot (rot90 (rot90 u)) v = -dot u v := by
  simp only [dot, rot90]
  ring

/-- A lattice vector `v ∈ ℤ × ℤ` is primitive if `gcd(|v.1|, |v.2|) = 1`. -/
def IsPrimitive (v : ℤ × ℤ) : Prop :=
  Nat.gcd v.1.natAbs v.2.natAbs = 1

theorem isPrimitive_iff {v : ℤ × ℤ} : IsPrimitive v ↔ Nat.gcd v.1.natAbs v.2.natAbs = 1 :=
  Iff.rfl

theorem IsPrimitive.ne_zero {v : ℤ × ℤ} (hv : IsPrimitive v) : v ≠ 0 := by
  intro h
  simp only [IsPrimitive, h, Prod.fst_zero, Prod.snd_zero, Int.natAbs_zero, Nat.gcd_zero_left] at hv
  omega

theorem IsPrimitive.rot90 {v : ℤ × ℤ} (hv : IsPrimitive v) :
    IsPrimitive (Papers.arxiv_2004_07354.rot90 v) := by
  simpa only [IsPrimitive, Papers.arxiv_2004_07354.rot90, Int.natAbs_neg, Nat.gcd_comm] using hv

/-! ### Battleship decision trees and complexity (Section 2) -/

/-- Oracle for ship shape `S` at unknown position `p ∈ S`: a shot `x ∈ ℤ × ℤ` is a hit iff
`x ∈ S - p`, equivalently `p + x ∈ S`. -/
@[expose] def hitOracle (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : (ℤ × ℤ) → Bool :=
  fun x ↦ decide (p + x ∈ S)

@[simp] theorem hitOracle_apply (S : Finset (ℤ × ℤ)) (p x : ℤ × ℤ) :
    hitOracle S p x = decide (p + x ∈ S) := rfl

theorem hitOracle_eq_true_iff (S : Finset (ℤ × ℤ)) (p x : ℤ × ℤ) :
    hitOracle S p x = true ↔ p + x ∈ S := by
  simp [hitOracle]

theorem hitOracle_eq_false_iff (S : Finset (ℤ × ℤ)) (p x : ℤ × ℤ) :
    hitOracle S p x = false ↔ p + x ∉ S := by
  simp [hitOracle]

/-- The number of misses (`false` branches) taken by a decision tree `T` on Boolean oracle `o`.
This matches `m_T(p)` in Section 2 of `arXiv:2004.07354`. -/
@[expose] def misses {ι β : Type*} : DecisionTree ι β → (ι → Bool) → ℕ
  | .leaf _, _ => 0
  | .node x tMiss tHit, o => cond (o x) (misses tHit o) (misses tMiss o + 1)

@[simp] theorem misses_leaf {ι β : Type*} (b : β) (o : ι → Bool) :
    misses (.leaf b : DecisionTree ι β) o = 0 := rfl

@[simp] theorem misses_node {ι β : Type*} (x : ι) (tMiss tHit : DecisionTree ι β) (o : ι → Bool) :
    misses (.node x tMiss tHit) o = cond (o x) (misses tHit o) (misses tMiss o + 1) := rfl

/-- The miss count equals the number of `false` answers along `Cslib.DecisionTree.path`. -/
theorem misses_eq_count_path {ι β : Type*} (T : DecisionTree ι β) (o : ι → Bool) :
    misses T o = (T.path o).count false := by
  induction T with
  | leaf b => rfl
  | node x tMiss tHit ihMiss ihHit =>
    simp only [misses_node, DecisionTree.path]
    cases hx : o x <;> simp [ihMiss, ihHit, Nat.add_comm]

/-- A decision tree `T` determines a subset of candidate positions `P ⊆ S` for ship shape `S`
when evaluating `T` against `hitOracle S p` outputs `p` for every `p ∈ P`. -/
def DeterminesOn (S P : Finset (ℤ × ℤ)) (T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)) : Prop :=
  ∀ p ∈ P, T.eval (hitOracle S p) = p

theorem determinesOn_iff {S P : Finset (ℤ × ℤ)} {T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)} :
    DeterminesOn S P T ↔ ∀ p ∈ P, T.eval (hitOracle S p) = p := Iff.rfl

theorem DeterminesOn.eval {S P : Finset (ℤ × ℤ)} {T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)}
    (h : DeterminesOn S P T) {p : ℤ × ℤ} (hp : p ∈ P) : T.eval (hitOracle S p) = p :=
  h p hp

/-- A decision tree `T` determines the ship position for shape `S` when it identifies every
position `p ∈ S`. -/
def Determines (S : Finset (ℤ × ℤ)) (T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)) : Prop :=
  DeterminesOn S S T

theorem determines_iff (S : Finset (ℤ × ℤ)) (T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)) :
    Determines S T ↔ ∀ p ∈ S, T.eval (hitOracle S p) = p := Iff.rfl

theorem determines_iff_determinesOn {S : Finset (ℤ × ℤ)} {T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)} :
    Determines S T ↔ DeterminesOn S S T := Iff.rfl

theorem Determines.determinesOn {S : Finset (ℤ × ℤ)} {T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)}
    (h : Determines S T) : DeterminesOn S S T := h

theorem Determines.eval {S : Finset (ℤ × ℤ)} {T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)}
    (h : Determines S T) {p : ℤ × ℤ} (hp : p ∈ S) : T.eval (hitOracle S p) = p :=
  h p hp

/-- Worst-case number of misses of algorithm `T` over candidate positions `P`:
`max_{p ∈ P} m_T(p)` (or `0` when `P = ∅`). -/
def treeComplexityOn (S P : Finset (ℤ × ℤ)) (T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)) : ℕ :=
  P.sup (fun p ↦ misses T (hitOracle S p))

/-- Worst-case number of misses of algorithm `T` for shape `S`: `max_{p ∈ S} m_T(p)`. -/
def treeComplexity (S : Finset (ℤ × ℤ)) (T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)) : ℕ :=
  treeComplexityOn S S T

theorem treeComplexity_eq_treeComplexityOn (S : Finset (ℤ × ℤ))
    (T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)) :
    treeComplexity S T = treeComplexityOn S S T := by rfl

theorem misses_le_treeComplexityOn {S P : Finset (ℤ × ℤ)}
    {T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ P) :
    misses T (hitOracle S p) ≤ treeComplexityOn S P T :=
  Finset.le_sup (f := fun q ↦ misses T (hitOracle S q)) hp

theorem treeComplexityOn_le_iff {S P : Finset (ℤ × ℤ)}
    {T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)} {k : ℕ} :
    treeComplexityOn S P T ≤ k ↔ ∀ p ∈ P, misses T (hitOracle S p) ≤ k :=
  Finset.sup_le_iff

@[simp] theorem treeComplexityOn_empty (S : Finset (ℤ × ℤ))
    (T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)) :
    treeComplexityOn S ∅ T = 0 :=
  Finset.sup_empty

theorem misses_le_treeComplexity {S : Finset (ℤ × ℤ)}
    {T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ S) :
    misses T (hitOracle S p) ≤ treeComplexity S T :=
  misses_le_treeComplexityOn hp

theorem treeComplexity_le_iff {S : Finset (ℤ × ℤ)}
    {T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)} {k : ℕ} :
    treeComplexity S T ≤ k ↔ ∀ p ∈ S, misses T (hitOracle S p) ≤ k :=
  treeComplexityOn_le_iff

/-- The Battleship complexity `c(S) = min_T max_{p ∈ S} m_T(p)` of a finite lattice shape `S`. -/
noncomputable def battleshipComplexity (S : Finset (ℤ × ℤ)) : ℕ :=
  sInf {k : ℕ | ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ), Determines S T ∧ treeComplexity S T ≤ k}

theorem battleshipComplexity_le_of_determines {S : Finset (ℤ × ℤ)}
    {T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)} (hdet : Determines S T) {k : ℕ}
    (hk : treeComplexity S T ≤ k) :
    battleshipComplexity S ≤ k :=
  Nat.sInf_le ⟨T, hdet, hk⟩

theorem battleshipComplexity_le_treeComplexity {S : Finset (ℤ × ℤ)}
    {T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)} (hdet : Determines S T) :
    battleshipComplexity S ≤ treeComplexity S T :=
  battleshipComplexity_le_of_determines hdet le_rfl

theorem exists_tree_eq_battleshipComplexity {S : Finset (ℤ × ℤ)}
    (hne : ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ), Determines S T) :
    ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ),
      Determines S T ∧ treeComplexity S T = battleshipComplexity S := by
  obtain ⟨T₀, hdet₀⟩ := hne
  have hsne : {k : ℕ | ∃ T, Determines S T ∧ treeComplexity S T ≤ k}.Nonempty :=
    ⟨treeComplexity S T₀, T₀, hdet₀, le_rfl⟩
  obtain ⟨T, hdet, hle⟩ := Nat.sInf_mem hsne
  exact ⟨T, hdet, le_antisymm hle (battleshipComplexity_le_treeComplexity hdet)⟩

/-! ### Parallelogram-free shapes (Section 2.2) -/

/-- A finite lattice set `S` is parallelogram-free if every ordered pair of distinct points in `S`
defines a unique difference vector. -/
def IsParallelogramFree (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S, ∀ s₄ ∈ S,
    s₁ ≠ s₂ → s₃ ≠ s₄ → s₂ - s₁ = s₄ - s₃ → s₁ = s₃ ∧ s₂ = s₄

theorem isParallelogramFree_iff {S : Finset (ℤ × ℤ)} :
    IsParallelogramFree S ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S, ∀ s₄ ∈ S,
        s₁ ≠ s₂ → s₃ ≠ s₄ → s₂ - s₁ = s₄ - s₃ → s₁ = s₃ ∧ s₂ = s₄ := Iff.rfl

theorem IsParallelogramFree.eq_of_sub_eq {S : Finset (ℤ × ℤ)} (h : IsParallelogramFree S)
    {s₁ s₂ s₃ s₄ : ℤ × ℤ} (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S) (h₃ : s₃ ∈ S) (h₄ : s₄ ∈ S)
    (hne₁ : s₁ ≠ s₂) (hne₂ : s₃ ≠ s₄) (hdiff : s₂ - s₁ = s₄ - s₃) :
    s₁ = s₃ ∧ s₂ = s₄ :=
  h s₁ h₁ s₂ h₂ s₃ h₃ s₄ h₄ hne₁ hne₂ hdiff

/-! ### 4-connectivity, polyominoes, and HV-convexity (Section 3.1) -/

/-- The 4-neighbor grid graph on `ℤ × ℤ`: two lattice points are adjacent iff their `L¹` (and
equivalently Euclidean) distance is `1`. -/
def grid4Graph : SimpleGraph (ℤ × ℤ) where
  Adj a b := (a.1 - b.1).natAbs + (a.2 - b.2).natAbs = 1
  symm := ⟨fun a b h ↦ by
    have h1 : (b.1 - a.1).natAbs = (a.1 - b.1).natAbs := by
      rw [← Int.natAbs_neg, neg_sub]
    have h2 : (b.2 - a.2).natAbs = (a.2 - b.2).natAbs := by
      rw [← Int.natAbs_neg, neg_sub]
    rw [h1, h2]
    exact h⟩
  loopless := ⟨fun a h ↦ by simp at h⟩

theorem grid4Graph_adj_iff (a b : ℤ × ℤ) :
    grid4Graph.Adj a b ↔ (a.1 - b.1).natAbs + (a.2 - b.2).natAbs = 1 := Iff.rfl

/-- A lattice set `S` is 4-connected if every pair of points in `S` is connected by a walk (and
equivalently a simple 4-connected path) in the induced subgraph `grid4Graph.induce S`. -/
def IsFourConnected (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ a : (S : Set (ℤ × ℤ)), ∀ b : (S : Set (ℤ × ℤ)),
    (grid4Graph.induce (S : Set (ℤ × ℤ))).Reachable a b

theorem isFourConnected_iff {S : Finset (ℤ × ℤ)} :
    IsFourConnected S ↔
      ∀ a : (S : Set (ℤ × ℤ)), ∀ b : (S : Set (ℤ × ℤ)),
        (grid4Graph.induce (S : Set (ℤ × ℤ))).Reachable a b := Iff.rfl

theorem IsFourConnected.reachable {S : Finset (ℤ × ℤ)} (h : IsFourConnected S)
    {a b : ℤ × ℤ} (ha : a ∈ S) (hb : b ∈ S) :
    (grid4Graph.induce (S : Set (ℤ × ℤ))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  h ⟨a, ha⟩ ⟨b, hb⟩

/-- A polyomino is a nonempty finite 4-connected lattice set. -/
def IsPolyomino (S : Finset (ℤ × ℤ)) : Prop :=
  S.Nonempty ∧ IsFourConnected S

theorem isPolyomino_iff {S : Finset (ℤ × ℤ)} :
    IsPolyomino S ↔ S.Nonempty ∧ IsFourConnected S := Iff.rfl

theorem IsPolyomino.nonempty {S : Finset (ℤ × ℤ)} (h : IsPolyomino S) : S.Nonempty := h.1

theorem IsPolyomino.fourConnected {S : Finset (ℤ × ℤ)} (h : IsPolyomino S) :
    IsFourConnected S := h.2

/-- A lattice set `S` is horizontally convex if every row intersection consists of consecutive
integer points. -/
def IsHConvex (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ y x₁ x x₂ : ℤ, (x₁, y) ∈ S → (x₂, y) ∈ S → x₁ ≤ x → x ≤ x₂ → (x, y) ∈ S

theorem isHConvex_iff {S : Finset (ℤ × ℤ)} :
    IsHConvex S ↔
      ∀ y x₁ x x₂ : ℤ, (x₁, y) ∈ S → (x₂, y) ∈ S → x₁ ≤ x → x ≤ x₂ → (x, y) ∈ S := Iff.rfl

theorem IsHConvex.mem_between {S : Finset (ℤ × ℤ)} (h : IsHConvex S) {y x₁ x x₂ : ℤ}
    (h₁ : (x₁, y) ∈ S) (h₂ : (x₂, y) ∈ S) (hl : x₁ ≤ x) (hr : x ≤ x₂) : (x, y) ∈ S :=
  h y x₁ x x₂ h₁ h₂ hl hr

/-- A lattice set `S` is vertically convex if every column intersection consists of consecutive
integer points. -/
def IsVConvex (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ x y₁ y y₂ : ℤ, (x, y₁) ∈ S → (x, y₂) ∈ S → y₁ ≤ y → y ≤ y₂ → (x, y) ∈ S

theorem isVConvex_iff {S : Finset (ℤ × ℤ)} :
    IsVConvex S ↔
      ∀ x y₁ y y₂ : ℤ, (x, y₁) ∈ S → (x, y₂) ∈ S → y₁ ≤ y → y ≤ y₂ → (x, y) ∈ S := Iff.rfl

theorem IsVConvex.mem_between {S : Finset (ℤ × ℤ)} (h : IsVConvex S) {x y₁ y y₂ : ℤ}
    (h₁ : (x, y₁) ∈ S) (h₂ : (x, y₂) ∈ S) (hl : y₁ ≤ y) (hr : y ≤ y₂) : (x, y) ∈ S :=
  h x y₁ y y₂ h₁ h₂ hl hr

/-- A lattice set `S` is HV-convex if it is both horizontally and vertically convex. -/
def IsHVConvex (S : Finset (ℤ × ℤ)) : Prop :=
  IsHConvex S ∧ IsVConvex S

theorem isHVConvex_iff {S : Finset (ℤ × ℤ)} :
    IsHVConvex S ↔ IsHConvex S ∧ IsVConvex S := Iff.rfl

theorem IsHVConvex.hConvex {S : Finset (ℤ × ℤ)} (h : IsHVConvex S) : IsHConvex S := h.1

theorem IsHVConvex.vConvex {S : Finset (ℤ × ℤ)} (h : IsHVConvex S) : IsVConvex S := h.2

/-- An HV-convex polyomino is a polyomino that is both horizontally and vertically convex. -/
def IsHVConvexPolyomino (S : Finset (ℤ × ℤ)) : Prop :=
  IsPolyomino S ∧ IsHVConvex S

theorem isHVConvexPolyomino_iff {S : Finset (ℤ × ℤ)} :
    IsHVConvexPolyomino S ↔ IsPolyomino S ∧ IsHVConvex S := Iff.rfl

theorem IsHVConvexPolyomino.polyomino {S : Finset (ℤ × ℤ)} (h : IsHVConvexPolyomino S) :
    IsPolyomino S := h.1

theorem IsHVConvexPolyomino.hvConvex {S : Finset (ℤ × ℤ)} (h : IsHVConvexPolyomino S) :
    IsHVConvex S := h.2

theorem IsHVConvexPolyomino.nonempty {S : Finset (ℤ × ℤ)} (h : IsHVConvexPolyomino S) :
    S.Nonempty := h.1.1

theorem IsHVConvexPolyomino.fourConnected {S : Finset (ℤ × ℤ)} (h : IsHVConvexPolyomino S) :
    IsFourConnected S := h.1.2

theorem IsHVConvexPolyomino.hConvex {S : Finset (ℤ × ℤ)} (h : IsHVConvexPolyomino S) :
    IsHConvex S := h.2.1

theorem IsHVConvexPolyomino.vConvex {S : Finset (ℤ × ℤ)} (h : IsHVConvexPolyomino S) :
    IsVConvex S := h.2.2

/-- Row `y` of a finite lattice set `S`, as a `Finset ℤ` of `x`-coordinates. -/
def rowFinset (S : Finset (ℤ × ℤ)) (y : ℤ) : Finset ℤ :=
  (S.filter (fun p ↦ p.2 = y)).image Prod.fst

theorem mem_rowFinset {S : Finset (ℤ × ℤ)} {y x : ℤ} :
    x ∈ rowFinset S y ↔ (x, y) ∈ S := by
  simp only [rowFinset, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨x', y', ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  · intro h
    exact ⟨x, y, ⟨h, rfl⟩, rfl⟩

/-- The `y`-coordinates of rows of `S` having exactly `ℓ` points. -/
def rowsOfLength (S : Finset (ℤ × ℤ)) (ℓ : ℕ) : Finset ℤ :=
  (S.image Prod.snd).filter (fun y ↦ (rowFinset S y).card = ℓ)

theorem mem_rowsOfLength {S : Finset (ℤ × ℤ)} {ℓ : ℕ} (hℓ : 0 < ℓ) {y : ℤ} :
    y ∈ rowsOfLength S ℓ ↔ (rowFinset S y).card = ℓ := by
  simp only [rowsOfLength, Finset.mem_filter, Finset.mem_image, Prod.exists]
  constructor
  · exact fun h ↦ h.2
  · intro hcard
    refine ⟨?_, hcard⟩
    have hne : (rowFinset S y).Nonempty := Finset.card_pos.mp (hcard ▸ hℓ)
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, y, mem_rowFinset.mp hx, rfl⟩

/-! ### Digital convex sets, lattice diameter, and lattice width (Section 4) -/

/-- A finite lattice set `S` is digital convex if `conv(S) ∩ ℤ² = S`. -/
def IsDigitalConvex (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ z : ℤ × ℤ, toReal z ∈ convexHull ℝ (toReal '' (S : Set (ℤ × ℤ))) → z ∈ S

theorem isDigitalConvex_iff {S : Finset (ℤ × ℤ)} :
    IsDigitalConvex S ↔
      ∀ z : ℤ × ℤ, toReal z ∈ convexHull ℝ (toReal '' (S : Set (ℤ × ℤ))) → z ∈ S := Iff.rfl

theorem IsDigitalConvex.mem_of_mem_convexHull {S : Finset (ℤ × ℤ)} (hS : IsDigitalConvex S)
    {z : ℤ × ℤ} (hz : toReal z ∈ convexHull ℝ (toReal '' (S : Set (ℤ × ℤ)))) : z ∈ S :=
  hS z hz

theorem isDigitalConvex_iff_exists_convex (S : Finset (ℤ × ℤ)) :
    IsDigitalConvex S ↔
      ∃ K : Set (ℝ × ℝ), Convex ℝ K ∧ ∀ z : ℤ × ℤ, toReal z ∈ K ↔ z ∈ S := by
  constructor
  · intro hS
    refine ⟨convexHull ℝ (toReal '' (S : Set (ℤ × ℤ))), convex_convexHull ℝ _, ?_⟩
    intro z
    exact ⟨hS z, fun hz ↦ subset_convexHull ℝ _ ⟨z, hz, rfl⟩⟩
  · rintro ⟨K, hK, hKS⟩ z hz
    have hsub : convexHull ℝ (toReal '' (S : Set (ℤ × ℤ))) ⊆ K :=
      convexHull_min (by rintro _ ⟨p, hp, rfl⟩; exact (hKS p).mpr hp) hK
    exact (hKS z).mp (hsub hz)

/-- The set of integer lattice points in `conv(P)` for a finite set `P ⊂ ℤ²`. -/
noncomputable def hullLatticePoints (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := by
  classical
  let xs := P.image Prod.fst
  let ys := P.image Prod.snd
  let box : Finset (ℤ × ℤ) :=
    if h : P.Nonempty then
      (Finset.Icc (xs.min' (h.image _)) (xs.max' (h.image _))) ×ˢ
        (Finset.Icc (ys.min' (h.image _)) (ys.max' (h.image _)))
    else ∅
  exact box.filter (fun z ↦ toReal z ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))))

private theorem convexHull_mem_bounds {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) {z : ℝ × ℝ}
    (hz : z ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ)))) :
    ((P.image Prod.fst).min' (hP.image _) : ℝ) ≤ z.1 ∧
      z.1 ≤ ((P.image Prod.fst).max' (hP.image _) : ℝ) ∧
      ((P.image Prod.snd).min' (hP.image _) : ℝ) ≤ z.2 ∧
      z.2 ≤ ((P.image Prod.snd).max' (hP.image _) : ℝ) := by
  let a₁ : ℝ := ((P.image Prod.fst).min' (hP.image _) : ℝ)
  let b₁ : ℝ := ((P.image Prod.fst).max' (hP.image _) : ℝ)
  let a₂ : ℝ := ((P.image Prod.snd).min' (hP.image _) : ℝ)
  let b₂ : ℝ := ((P.image Prod.snd).max' (hP.image _) : ℝ)
  let R : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  have hconv : Convex ℝ R := (convex_Icc a₁ b₁).prod (convex_Icc a₂ b₂)
  have hsub : toReal '' (P : Set (ℤ × ℤ)) ⊆ R := by
    rintro _ ⟨p, hp, rfl⟩
    have hpx : p.1 ∈ P.image Prod.fst := Finset.mem_image_of_mem _ hp
    have hpy : p.2 ∈ P.image Prod.snd := Finset.mem_image_of_mem _ hp
    exact ⟨⟨Int.cast_le.mpr (Finset.min'_le _ _ hpx),
        Int.cast_le.mpr (Finset.le_max' _ _ hpx)⟩,
      ⟨Int.cast_le.mpr (Finset.min'_le _ _ hpy),
        Int.cast_le.mpr (Finset.le_max' _ _ hpy)⟩⟩
  have hzR : z ∈ R := convexHull_min hsub hconv hz
  exact ⟨hzR.1.1, hzR.1.2, hzR.2.1, hzR.2.2⟩

theorem mem_hullLatticePoints {P : Finset (ℤ × ℤ)} {z : ℤ × ℤ} :
    z ∈ hullLatticePoints P ↔ toReal z ∈ convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
  classical
  simp only [hullLatticePoints, Finset.mem_filter]
  constructor
  · exact fun h ↦ h.2
  · intro hz
    refine ⟨?_, hz⟩
    by_cases hP : P.Nonempty
    · simp only [hP, ↓reduceDIte, Finset.mem_product, Finset.mem_Icc]
      obtain ⟨h1, h2, h3, h4⟩ := convexHull_mem_bounds hP hz
      exact ⟨⟨Int.cast_le.mp h1, Int.cast_le.mp h2⟩,
        ⟨Int.cast_le.mp h3, Int.cast_le.mp h4⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      simp [hP] at hz

theorem subset_hullLatticePoints (P : Finset (ℤ × ℤ)) : P ⊆ hullLatticePoints P := by
  intro p hp
  exact mem_hullLatticePoints.mpr (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)

theorem hullLatticePoints_mono {P Q : Finset (ℤ × ℤ)} (hPQ : P ⊆ Q) :
    hullLatticePoints P ⊆ hullLatticePoints Q := by
  intro z hz
  rw [mem_hullLatticePoints] at hz ⊢
  exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hPQ)) hz

theorem hullLatticePoints_eq_self_of_isDigitalConvex {S : Finset (ℤ × ℤ)}
    (hS : IsDigitalConvex S) : hullLatticePoints S = S := by
  ext z
  rw [mem_hullLatticePoints]
  exact ⟨hS z, fun hz ↦ subset_convexHull ℝ _ ⟨z, hz, rfl⟩⟩

theorem isDigitalConvex_hullLatticePoints (P : Finset (ℤ × ℤ)) :
    IsDigitalConvex (hullLatticePoints P) := by
  intro z hz
  rw [mem_hullLatticePoints]
  have hsub : toReal '' (hullLatticePoints P : Set (ℤ × ℤ)) ⊆
      convexHull ℝ (toReal '' (P : Set (ℤ × ℤ))) := by
    rintro _ ⟨q, hq, rfl⟩
    exact mem_hullLatticePoints.mp hq
  exact convexHull_min hsub (convex_convexHull ℝ _) hz

/-- The directional lattice span of `S` along a direction `u ∈ ℤ × ℤ`:
`max_{a, b ∈ S} u · (b - a)` (as a natural number; `0` when `S` is empty). -/
def dirWidth (S : Finset (ℤ × ℤ)) (u : ℤ × ℤ) : ℕ :=
  (S ×ˢ S).sup (fun ab ↦ (dot u (ab.2 - ab.1)).toNat)

theorem dot_sub_le_dirWidth {S : Finset (ℤ × ℤ)} {u a b : ℤ × ℤ} (ha : a ∈ S) (hb : b ∈ S) :
    dot u (b - a) ≤ (dirWidth S u : ℤ) := by
  have hmem : (a, b) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨ha, hb⟩
  have hle : (dot u (b - a)).toNat ≤ dirWidth S u :=
    Finset.le_sup (f := fun ab : (ℤ × ℤ) × (ℤ × ℤ) ↦ (dot u (ab.2 - ab.1)).toNat) hmem
  have h2 : dot u (b - a) ≤ ((dot u (b - a)).toNat : ℤ) := Int.self_le_toNat _
  exact h2.trans (Int.ofNat_le.mpr hle)

theorem dirWidth_le_iff {S : Finset (ℤ × ℤ)} {u : ℤ × ℤ} {k : ℕ} :
    dirWidth S u ≤ k ↔ ∀ a ∈ S, ∀ b ∈ S, dot u (b - a) ≤ (k : ℤ) := by
  simp only [dirWidth, Finset.sup_le_iff]
  constructor
  · intro h a ha b hb
    have hmem : (a, b) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨ha, hb⟩
    exact (Int.self_le_toNat _).trans (Int.ofNat_le.mpr (h (a, b) hmem))
  · intro h ab hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact Int.toNat_le.mpr (h ab.1 ha ab.2 hb)

theorem exists_pair_dot_sub_eq_dirWidth {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) (u : ℤ × ℤ) :
    ∃ a ∈ S, ∃ b ∈ S, dot u (b - a) = (dirWidth S u : ℤ) := by
  have hne : (S ×ˢ S).Nonempty := hS.product hS
  obtain ⟨⟨a, b⟩, hab, hmax⟩ :=
    Finset.exists_mem_eq_sup (S ×ˢ S) hne (fun ab : (ℤ × ℤ) × (ℤ × ℤ) ↦ (dot u (ab.2 - ab.1)).toNat)
  have ha : a ∈ S := (Finset.mem_product.mp hab).1
  have hb : b ∈ S := (Finset.mem_product.mp hab).2
  by_cases hnonneg : 0 ≤ dot u (b - a)
  · refine ⟨a, ha, b, hb, ?_⟩
    have hdw : dirWidth S u = (dot u (b - a)).toNat := hmax
    rw [hdw, Int.toNat_of_nonneg hnonneg]
  · obtain ⟨p, hp⟩ := hS
    have hzero : dirWidth S u = 0 := by
      have hdw : dirWidth S u = (dot u (b - a)).toNat := hmax
      rw [hdw]
      exact Int.toNat_eq_zero.mpr (le_of_not_ge hnonneg)
    refine ⟨p, hp, p, hp, ?_⟩
    simp [hzero, dot]

theorem dirWidth_neg (S : Finset (ℤ × ℤ)) (u : ℤ × ℤ) : dirWidth S (-u) = dirWidth S u := by
  apply le_antisymm
  · rw [dirWidth_le_iff]
    intro a ha b hb
    have : dot (-u) (b - a) = dot u (a - b) := by
      simp only [dot, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [this]
    exact dot_sub_le_dirWidth hb ha
  · rw [dirWidth_le_iff]
    intro a ha b hb
    have : dot u (b - a) = dot (-u) (a - b) := by
      simp only [dot, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [this]
    exact dot_sub_le_dirWidth hb ha

theorem dirWidth_smul (S : Finset (ℤ × ℤ)) (k : ℤ) (u : ℤ × ℤ) :
    dirWidth S (k • u) = k.natAbs * dirWidth S u := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [dirWidth]
  apply le_antisymm
  · rw [dirWidth_le_iff]
    intro a ha b hb
    rw [dot_smul_left]
    by_cases hk : 0 ≤ k
    · have hkn : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
      rw [Nat.cast_mul, hkn]
      exact mul_le_mul_of_nonneg_left (dot_sub_le_dirWidth ha hb) hk
    · have hkn : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hk)
      rw [Nat.cast_mul, hkn]
      have h1 : k * dot u (b - a) = (-k) * dot u (a - b) := by
        simp only [dot, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (dot_sub_le_dirWidth hb ha) (by omega)
  · obtain ⟨a, ha, b, hb, hab⟩ := exists_pair_dot_sub_eq_dirWidth hS u
    by_cases hk : 0 ≤ k
    · have hkn : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
      have hle : dot (k • u) (b - a) ≤ (dirWidth S (k • u) : ℤ) := dot_sub_le_dirWidth ha hb
      rw [dot_smul_left, hab] at hle
      have : ((k.natAbs * dirWidth S u : ℕ) : ℤ) ≤ (dirWidth S (k • u) : ℤ) := by
        rw [Nat.cast_mul, hkn]
        exact hle
      exact Int.ofNat_le.mp this
    · have hkn : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hk)
      have hle : dot (k • u) (a - b) ≤ (dirWidth S (k • u) : ℤ) := dot_sub_le_dirWidth hb ha
      have h1 : dot (k • u) (a - b) = (-k) * dot u (b - a) := by
        rw [dot_smul_left]
        simp only [dot, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [h1, hab] at hle
      have : ((k.natAbs * dirWidth S u : ℕ) : ℤ) ≤ (dirWidth S (k • u) : ℤ) := by
        rw [Nat.cast_mul, hkn]
        exact hle
      exact Int.ofNat_le.mp this

theorem dirWidth_add_le (S : Finset (ℤ × ℤ)) (u v : ℤ × ℤ) :
    dirWidth S (u + v) ≤ dirWidth S u + dirWidth S v := by
  rw [dirWidth_le_iff]
  intro a ha b hb
  have h : dot (u + v) (b - a) = dot u (b - a) + dot v (b - a) := by
    simp only [dot, Prod.fst_add, Prod.snd_add]
    ring
  rw [h, Nat.cast_add]
  exact add_le_add (dot_sub_le_dirWidth ha hb) (dot_sub_le_dirWidth ha hb)

/-- The lattice width of a finite lattice set `S` (Section 4.1):
`w(S) = min_{u ∈ ℤ² \ {(0,0)}} max_{a, b ∈ S} u · (b - a)`. -/
noncomputable def latticeWidth (S : Finset (ℤ × ℤ)) : ℕ :=
  sInf {w : ℕ | ∃ u : ℤ × ℤ, u ≠ 0 ∧ dirWidth S u = w}

theorem latticeWidth_le_dirWidth (S : Finset (ℤ × ℤ)) {u : ℤ × ℤ} (hu : u ≠ 0) :
    latticeWidth S ≤ dirWidth S u :=
  Nat.sInf_le ⟨u, hu, rfl⟩

theorem exists_dirWidth_eq_latticeWidth (S : Finset (ℤ × ℤ)) :
    ∃ u : ℤ × ℤ, u ≠ 0 ∧ dirWidth S u = latticeWidth S := by
  have hne : {w : ℕ | ∃ u : ℤ × ℤ, u ≠ 0 ∧ dirWidth S u = w}.Nonempty :=
    ⟨dirWidth S (1, 0), (1, 0), by decide, rfl⟩
  exact Nat.sInf_mem hne

theorem exists_primitive_dirWidth_eq_latticeWidth (S : Finset (ℤ × ℤ)) :
    ∃ u : ℤ × ℤ, IsPrimitive u ∧ dirWidth S u = latticeWidth S := by
  obtain ⟨u, hu, hwu⟩ := exists_dirWidth_eq_latticeWidth S
  let g : ℕ := Nat.gcd u.1.natAbs u.2.natAbs
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have h1 : u.1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
    have h2 : u.2.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).2
    exact hu (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
  have hg1 : (g : ℤ) ∣ u.1 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hg2 : (g : ℤ) ∣ u.2 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨a, ha⟩ := hg1
  obtain ⟨b, hb⟩ := hg2
  let u₀ : ℤ × ℤ := (a, b)
  have hu_eq : u = (g : ℤ) • u₀ := by
    ext <;> simp [u₀, ha, hb]
  have hprim : IsPrimitive u₀ := by
    change Nat.gcd a.natAbs b.natAbs = 1
    have h1 : u.1.natAbs = g * a.natAbs := by
      rw [ha, Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : u.2.natAbs = g * b.natAbs := by
      rw [hb, Int.natAbs_mul, Int.natAbs_natCast]
    have hg_eq : g = g * Nat.gcd a.natAbs b.natAbs := by
      calc g = Nat.gcd u.1.natAbs u.2.natAbs := rfl
        _ = Nat.gcd (g * a.natAbs) (g * b.natAbs) := by rw [h1, h2]
        _ = g * Nat.gcd a.natAbs b.natAbs := Nat.gcd_mul_left g _ _
    have : g * 1 = g * Nat.gcd a.natAbs b.natAbs := by omega
    exact (Nat.mul_left_cancel hg_pos this).symm
  refine ⟨u₀, hprim, le_antisymm ?_ (latticeWidth_le_dirWidth S hprim.ne_zero)⟩
  have hsmul : dirWidth S u = g * dirWidth S u₀ := by
    rw [hu_eq, dirWidth_smul, Int.natAbs_natCast]
  have hle : dirWidth S u₀ ≤ g * dirWidth S u₀ := Nat.le_mul_of_pos_left _ hg_pos
  omega

/-- A subset `T ⊆ S` is collinear in `ℝ²` if its image under `toReal` lies on an affine line
(equivalently, all triples have zero 2D cross product). -/
def IsCollinear (T : Finset (ℤ × ℤ)) : Prop :=
  Collinear ℝ (toReal '' (T : Set (ℤ × ℤ)))

theorem isCollinear_iff {T : Finset (ℤ × ℤ)} :
    IsCollinear T ↔ Collinear ℝ (toReal '' (T : Set (ℤ × ℤ))) := Iff.rfl

/-- The lattice diameter `d(S)` of a finite lattice set `S` (Section 4.1): the maximum number of
points of `S` on a line, minus `1` (`0` for empty or singleton sets). -/
noncomputable def latticeDiameter (S : Finset (ℤ × ℤ)) : ℕ := by
  classical
  exact (S.powerset.filter (fun T ↦ IsCollinear T)).sup (fun T ↦ T.card - 1)

theorem card_sub_one_le_latticeDiameter {S T : Finset (ℤ × ℤ)} (hTS : T ⊆ S)
    (hcol : IsCollinear T) : T.card - 1 ≤ latticeDiameter S := by
  classical
  have hmem : T ∈ S.powerset.filter (fun T ↦ IsCollinear T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTS, hcol⟩
  exact Finset.le_sup (f := fun U : Finset (ℤ × ℤ) ↦ U.card - 1) hmem

theorem latticeDiameter_le_iff {S : Finset (ℤ × ℤ)} {k : ℕ} :
    latticeDiameter S ≤ k ↔ ∀ T ⊆ S, IsCollinear T → T.card - 1 ≤ k := by
  classical
  simp only [latticeDiameter, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_powerset, and_imp]

end Papers.arxiv_2004_07354
