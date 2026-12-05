module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, "Balanced flows for
   transshipment problems", arXiv:2011.05481v1, https://arxiv.org/abs/2011.05481v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Combinatorics.Network.Hoffman
public import TauCeti.Combinatorics.Network.Nonnegative

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset

/-!
# Transshipment Problems, Feasibility, and Cuts

This module formalizes the foundational network definitions from Section 2 of Vladimir Gurvich,
*Balanced flows for transshipment problems* (`arXiv:2011.05481v1`), built directly on
`TauCeti`'s directed network assignment and excess calculus (`TauCeti.Assignment`,
`TauCeti.excessAt`, `TauCeti.arrowSum`, and `TauCeti.ExcessFlow`).

## Main declarations

* `Papers.arxiv_2011_05481.Arrow`, `flowToVec`, `vecToFlow`, `flowVecEquiv`: arrow index type
  and its equivalence between `TauCeti.Assignment Q ℝ` and `Arrow Q → ℝ`.
* `Papers.arxiv_2011_05481.TransshipmentProblem`: directed transshipment problem `(G, d, λ)`
  with balanced demands (`∑ v, demand v = 0`) and strictly positive arc capacities.
* `Papers.arxiv_2011_05481.incMatrix`: vertex-arc incidence matrix `A_G`, together with
  `mulVec_incMatrix_eq_neg_excessAt` relating `A_G *ᵥ flowToVec x` to `- TauCeti.excessAt x`.
* `Papers.arxiv_2011_05481.IsWeaklyFeasible` and `Papers.arxiv_2011_05481.IsFeasible`:
  weakly feasible flows (`x ≥ 0`, `A_G x = d`) and capacity-feasible flows (`x ≤ λ`), with the
  characterization `exists_isFeasible_iff_nonempty_excessFlow`.
* `Papers.arxiv_2011_05481.ProperCut`: proper vertex bipartitions `C = (V', V'')`, with cut
  deficiency `cutDeficiency`, cut capacity `cutCapacity`, cut flow `cutFlow`, cut ratio `cutRatio`,
  fatal cuts `IsFatalCut`, and deficient cuts `IsDeficientCut`.

## Source correspondence

* Section 2 (Lexmin Transshipment Problems), eqs. (1)–(3) of `arXiv:2011.05481v1`.
-/

public section

namespace Papers.arxiv_2011_05481

open Finset

/-! ### Arrow vectors and incidence matrix -/

section Arrows

variable {V : Type*} {Q : V → V → Type*}

/-- The sigma type of all directed arcs `(u, v, e)` of an arrow family `Q`. -/
abbrev Arrow (Q : V → V → Type*) := Σ u v, Q u v

/-- View a `TauCeti.Assignment Q ℝ` as a vector indexed by `Arrow Q`. -/
def flowToVec (x : TauCeti.Assignment Q ℝ) : Arrow Q → ℝ :=
  fun e ↦ x e.2.2

theorem flowToVec_def (x : TauCeti.Assignment Q ℝ) :
    flowToVec x = fun e ↦ x e.2.2 :=
  (rfl)

@[simp, grind =]
theorem flowToVec_apply (x : TauCeti.Assignment Q ℝ) {u v : V} (e : Q u v) :
    flowToVec x ⟨u, v, e⟩ = x e :=
  (rfl)

/-- View a vector indexed by `Arrow Q` as a `TauCeti.Assignment Q ℝ`. -/
def vecToFlow (v : Arrow Q → ℝ) : TauCeti.Assignment Q ℝ :=
  fun a b e ↦ v ⟨a, b, e⟩

theorem vecToFlow_def (v : Arrow Q → ℝ) :
    vecToFlow v = fun a b e ↦ v ⟨a, b, e⟩ :=
  (rfl)

@[simp, grind =]
theorem vecToFlow_apply (v : Arrow Q → ℝ) {a b : V} (e : Q a b) :
    vecToFlow v e = v ⟨a, b, e⟩ :=
  (rfl)

@[simp]
theorem vecToFlow_flowToVec (x : TauCeti.Assignment Q ℝ) : vecToFlow (flowToVec x) = x :=
  (rfl)

@[simp]
theorem flowToVec_vecToFlow (v : Arrow Q → ℝ) : flowToVec (vecToFlow v) = v :=
  (rfl)

theorem flowToVec_injective : Function.Injective (flowToVec (V := V) (Q := Q)) := by
  intro x y h
  simpa using congrArg vecToFlow h

theorem vecToFlow_injective : Function.Injective (vecToFlow (V := V) (Q := Q)) := by
  intro u v h
  simpa using congrArg flowToVec h

theorem vecToFlow_smul_add_smul (a b : ℝ) (u w : Arrow Q → ℝ) :
    vecToFlow (a • u + b • w) = a • vecToFlow u + b • vecToFlow w :=
  (rfl)

@[simp]
theorem flowToVec_nonneg_iff (x : TauCeti.Assignment Q ℝ) :
    0 ≤ flowToVec x ↔ 0 ≤ x := by
  constructor
  · intro h u v e
    exact h ⟨u, v, e⟩
  · rintro h ⟨u, v, e⟩
    exact h u v e

@[simp]
theorem vecToFlow_nonneg_iff (v : Arrow Q → ℝ) :
    0 ≤ vecToFlow v ↔ 0 ≤ v := by
  constructor
  · rintro h ⟨u, w, e⟩
    exact h u w e
  · intro h u w e
    exact h ⟨u, w, e⟩

/-- Equivalence between `TauCeti.Assignment Q ℝ` and vectors `Arrow Q → ℝ`. -/
def flowVecEquiv (Q : V → V → Type*) : TauCeti.Assignment Q ℝ ≃ (Arrow Q → ℝ) where
  toFun := flowToVec
  invFun := vecToFlow
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem flowVecEquiv_apply (x : TauCeti.Assignment Q ℝ) :
    flowVecEquiv Q x = flowToVec x :=
  (rfl)

@[simp]
theorem flowVecEquiv_symm_apply (v : Arrow Q → ℝ) :
    (flowVecEquiv Q).symm v = vecToFlow v :=
  (rfl)

end Arrows

/-! ### Transshipment problems -/

/-- A directed transshipment problem `(G, d, λ)` with balanced vertex demands
(`∑ v, demand v = 0`) and strictly positive arc capacities (`0 < cap e`). -/
@[ext]
structure TransshipmentProblem (V : Type*) (Q : V → V → Type*) [Fintype V] where
  /-- Net production (`> 0`), consumption (`< 0`), or transition (`= 0`) at each vertex. -/
  demand : V → ℝ
  /-- Capacity on each directed arc. -/
  cap : TauCeti.Assignment Q ℝ
  /-- Stationarity / balance condition on demands. -/
  sum_demand_eq_zero : ∑ v, demand v = 0
  /-- Every arc has strictly positive capacity. -/
  cap_pos : ∀ {u v} (e : Q u v), 0 < cap e

namespace TransshipmentProblem

variable {V : Type*} {Q : V → V → Type*} [Fintype V]

/-- Capacities of a transshipment problem are nonnegative on every arc. -/
theorem cap_nonneg (P : TransshipmentProblem V Q) : 0 ≤ P.cap :=
  fun _ _ e ↦ (P.cap_pos e).le

end TransshipmentProblem

/-! ### Vertex-arc incidence matrix -/

section IncidenceMatrix

open Matrix

variable (V : Type*) (Q : V → V → Type*) [DecidableEq V]

/-- The vertex-arc incidence matrix `A_G` of the directed network `Q`: entry `(v, ⟨u, w, e⟩)` is
`+1` if `v` is the tail (`v = u ≠ w`), `-1` if `v` is the head (`v = w ≠ u`), and `0` otherwise
(in particular `0` on loops `u = w`). -/
def incMatrix : Matrix V (Arrow Q) ℝ :=
  Matrix.of fun v e ↦
    if v = e.1 ∧ v ≠ e.2.1 then 1
    else if v = e.2.1 ∧ v ≠ e.1 then -1
    else 0

theorem incMatrix_def :
    incMatrix V Q = Matrix.of fun v e ↦
      if v = e.1 ∧ v ≠ e.2.1 then 1
      else if v = e.2.1 ∧ v ≠ e.1 then -1
      else 0 :=
  (rfl)

@[simp, grind =]
theorem incMatrix_apply (v : V) {u w : V} (e : Q u w) :
    incMatrix V Q v ⟨u, w, e⟩ =
      if v = u ∧ v ≠ w then 1 else if v = w ∧ v ≠ u then -1 else 0 :=
  (rfl)

variable {V Q}

private theorem incMatrix_mul_eq_ite_sub {v u w : V} (r : ℝ) :
    (if v = u ∧ v ≠ w then (1 : ℝ) else if v = w ∧ v ≠ u then -1 else 0) * r =
      (if v = u then r else 0) - (if v = w then r else 0) := by
  by_cases hvu : v = u <;> by_cases hvw : v = w
  · subst hvu; simp [hvw]
  · subst hvu; simp [hvw]
  · subst hvw; simp [hvu]
  · simp [hvu, hvw]

/-- Multiplying the incidence matrix by `flowToVec x` gives minus the `TauCeti.excessAt` vector
(outgoing minus incoming flow at each vertex). -/
theorem mulVec_incMatrix_eq_neg_excessAt [Fintype V] [∀ u w, Fintype (Q u w)]
    (x : TauCeti.Assignment Q ℝ) (v : V) :
    (incMatrix V Q *ᵥ flowToVec x) v = - TauCeti.excessAt x v := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma, incMatrix_apply, flowToVec_apply, incMatrix_mul_eq_ite_sub,
    Finset.sum_sub_distrib]
  have hout : (∑ u : V, ∑ w : V, ∑ e : Q u w, if v = u then x e else 0) =
      ∑ w : V, ∑ e : Q v w, x e := by
    have hterm : ∀ u : V,
        (∑ w : V, ∑ e : Q u w, if v = u then x e else 0) =
          if v = u then ∑ w : V, ∑ e : Q v w, x e else 0 := by
      intro u
      split_ifs with hvu
      · subst hvu
        simp
      · simp
    simp_rw [hterm]
    simp
  have hin : (∑ u : V, ∑ w : V, ∑ e : Q u w, if v = w then x e else 0) =
      ∑ u : V, ∑ e : Q u v, x e := by
    rw [Finset.sum_comm]
    have hterm : ∀ w : V,
        (∑ u : V, ∑ e : Q u w, if v = w then x e else 0) =
          if v = w then ∑ u : V, ∑ e : Q u v, x e else 0 := by
      intro w
      split_ifs with hvw
      · subst hvw
        simp
      · simp
    simp_rw [hterm]
    simp
  rw [hout, hin, TauCeti.excessAt_def, neg_sub]

end IncidenceMatrix

/-! ### Weakly feasible and feasible flows -/

section Feasibility

open Matrix

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u w, Fintype (Q u w)]

/-- A flow `x` is *weakly feasible* for demands `d` if it is nonnegative and has outgoing minus
incoming sum `d v` (equivalently `TauCeti.excessAt x v = - d v`) at every vertex `v`. -/
def IsWeaklyFeasible (d : V → ℝ) (x : TauCeti.Assignment Q ℝ) : Prop :=
  0 ≤ x ∧ ∀ v, TauCeti.excessAt x v = - d v

theorem isWeaklyFeasible_def (d : V → ℝ) (x : TauCeti.Assignment Q ℝ) :
    IsWeaklyFeasible d x = (0 ≤ x ∧ ∀ v, TauCeti.excessAt x v = - d v) :=
  (rfl)

theorem isWeaklyFeasible_iff (d : V → ℝ) (x : TauCeti.Assignment Q ℝ) :
    IsWeaklyFeasible d x ↔ 0 ≤ x ∧ ∀ v, TauCeti.excessAt x v = - d v :=
  Iff.rfl

theorem IsWeaklyFeasible.nonneg {d : V → ℝ} {x : TauCeti.Assignment Q ℝ}
    (hx : IsWeaklyFeasible d x) : 0 ≤ x :=
  hx.1

theorem IsWeaklyFeasible.excessAt_eq {d : V → ℝ} {x : TauCeti.Assignment Q ℝ}
    (hx : IsWeaklyFeasible d x) (v : V) : TauCeti.excessAt x v = - d v :=
  hx.2 v

/-- Existence of a weakly feasible flow forces total demand to be zero. -/
theorem IsWeaklyFeasible.sum_demand_eq_zero {d : V → ℝ} {x : TauCeti.Assignment Q ℝ}
    (hx : IsWeaklyFeasible d x) : ∑ v, d v = 0 := by
  have h : ∑ v, - d v = 0 := by
    simpa only [← hx.2] using TauCeti.sum_excessAt x
  simpa [Finset.sum_neg_distrib] using h

/-- Matrix characterization of weak feasibility: `0 ≤ x` and `A_G x = d`. -/
theorem isWeaklyFeasible_iff_mulVec [DecidableEq V] (d : V → ℝ)
    (x : TauCeti.Assignment Q ℝ) :
    IsWeaklyFeasible d x ↔ 0 ≤ x ∧ incMatrix V Q *ᵥ flowToVec x = d := by
  rw [isWeaklyFeasible_iff, funext_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [mulVec_incMatrix_eq_neg_excessAt, neg_eq_iff_eq_neg]

/-- A flow `x` is *feasible* for demands `d` and capacities `lam` if it is weakly feasible and
satisfies `x ≤ lam`. -/
def IsFeasible (d : V → ℝ) (lam x : TauCeti.Assignment Q ℝ) : Prop :=
  IsWeaklyFeasible d x ∧ x ≤ lam

theorem isFeasible_def (d : V → ℝ) (lam x : TauCeti.Assignment Q ℝ) :
    IsFeasible d lam x = (IsWeaklyFeasible d x ∧ x ≤ lam) :=
  (rfl)

theorem isFeasible_iff (d : V → ℝ) (lam x : TauCeti.Assignment Q ℝ) :
    IsFeasible d lam x ↔ IsWeaklyFeasible d x ∧ x ≤ lam :=
  Iff.rfl

theorem IsFeasible.isWeaklyFeasible {d : V → ℝ} {lam x : TauCeti.Assignment Q ℝ}
    (hx : IsFeasible d lam x) : IsWeaklyFeasible d x :=
  hx.1

theorem IsFeasible.le_cap {d : V → ℝ} {lam x : TauCeti.Assignment Q ℝ}
    (hx : IsFeasible d lam x) : x ≤ lam :=
  hx.2

theorem IsFeasible.nonneg {d : V → ℝ} {lam x : TauCeti.Assignment Q ℝ}
    (hx : IsFeasible d lam x) : 0 ≤ x :=
  hx.1.1

theorem IsFeasible.mem_Icc {d : V → ℝ} {lam x : TauCeti.Assignment Q ℝ}
    (hx : IsFeasible d lam x) : x ∈ Set.Icc 0 lam :=
  ⟨hx.nonneg, hx.le_cap⟩

/-- Equivalence between feasible flows for `(d, lam)` and `TauCeti.ExcessFlow 0 lam (-d)`. -/
def isFeasibleEquivExcessFlow (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) :
    {x : TauCeti.Assignment Q ℝ // IsFeasible d lam x} ≃ TauCeti.ExcessFlow 0 lam (-d) where
  toFun x := ⟨x.1, ⟨x.2.nonneg, x.2.le_cap⟩, funext x.2.isWeaklyFeasible.excessAt_eq⟩
  invFun f := ⟨f.1, ⟨f.mem_Icc.1, fun v ↦ f.excessAt_eq v⟩, f.mem_Icc.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Feasibility of `(d, lam)` is equivalent to nonemptiness of `TauCeti.ExcessFlow 0 lam (-d)`. -/
theorem exists_isFeasible_iff_nonempty_excessFlow (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) :
    (∃ x, IsFeasible d lam x) ↔ Nonempty (TauCeti.ExcessFlow 0 lam (-d)) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨isFeasibleEquivExcessFlow d lam ⟨x, hx⟩⟩
  · rintro ⟨f⟩
    have hf := (isFeasibleEquivExcessFlow d lam).symm f
    exact ⟨hf.1, hf.2⟩

end Feasibility

/-! ### Proper cuts and cut quantities -/

/-- A proper cut `C = (V', V'')` in `V` is a vertex subset `left = V'` such that both `V'` and
its complement `V'' = V'ᶜ` are nonempty. -/
@[ext]
structure ProperCut (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The source side `V'` of the cut. -/
  left : Finset V
  /-- The source side is nonempty. -/
  left_nonempty : left.Nonempty
  /-- The sink side `V'' = leftᶜ` is nonempty. -/
  right_nonempty : leftᶜ.Nonempty

namespace ProperCut

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable instance instFintype : Fintype (ProperCut V) := by
  classical
  exact Fintype.ofEquiv {S : Finset V // S.Nonempty ∧ Sᶜ.Nonempty}
    ⟨fun S ↦ ⟨S.1, S.2.1, S.2.2⟩,
     fun C ↦ ⟨C.left, C.left_nonempty, C.right_nonempty⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The sink side `V'' = C.leftᶜ` of a proper cut `C`. -/
def right (C : ProperCut V) : Finset V :=
  C.leftᶜ

@[simp]
theorem right_def (C : ProperCut V) : C.right = C.leftᶜ :=
  (rfl)

theorem disjoint_left_right (C : ProperCut V) : Disjoint C.left C.right :=
  disjoint_compl_right

theorem mem_right_iff (C : ProperCut V) {v : V} : v ∈ C.right ↔ v ∉ C.left :=
  Finset.mem_compl

/-- Reverse a proper cut `(V', V'')` to `(V'', V')`. -/
def flip (C : ProperCut V) : ProperCut V where
  left := C.right
  left_nonempty := C.right_nonempty
  right_nonempty := by simpa [ProperCut.right] using C.left_nonempty

@[simp]
theorem flip_left (C : ProperCut V) : C.flip.left = C.right :=
  (rfl)

theorem flip_right (C : ProperCut V) : C.flip.right = C.left := by
  simp [ProperCut.right, flip]

@[simp]
theorem flip_flip (C : ProperCut V) : C.flip.flip = C := by
  ext v
  simp [flip, right]

/-- The singleton proper cut separating `u` from `v` when `u ≠ v`. -/
def ofMemNotMem {u v : V} (h : u ≠ v) : ProperCut V where
  left := {u}
  left_nonempty := Finset.singleton_nonempty u
  right_nonempty := ⟨v, Finset.mem_compl.2 (by simpa using h.symm)⟩

@[simp]
theorem ofMemNotMem_left {u v : V} (h : u ≠ v) : (ofMemNotMem h).left = {u} :=
  (rfl)

theorem nonempty_iff : Nonempty (ProperCut V) ↔ 1 < Fintype.card V := by
  constructor
  · rintro ⟨C⟩
    have hsub : C.left ∪ C.right = Finset.univ := by simp
    have hcard : C.left.card + C.right.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint C.disjoint_left_right, hsub, Finset.card_univ]
    have h1 := Finset.Nonempty.card_pos C.left_nonempty
    have h2 := Finset.Nonempty.card_pos C.right_nonempty
    rw [← ProperCut.right_def] at h2
    omega
  · intro hcard
    rw [← Finset.card_univ, Finset.one_lt_card] at hcard
    obtain ⟨u, _, v, _, huv⟩ := hcard
    exact ⟨ofMemNotMem huv⟩

end ProperCut

section CutQuantities

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]

/-- The *deficiency* `d_C = ∑ v ∈ C.left, d v` of a proper cut `C`. -/
def cutDeficiency (d : V → ℝ) (C : ProperCut V) : ℝ :=
  ∑ v ∈ C.left, d v

theorem cutDeficiency_def (d : V → ℝ) (C : ProperCut V) :
    cutDeficiency d C = ∑ v ∈ C.left, d v :=
  (rfl)

/-- For balanced demands (`∑ v, d v = 0`), `d_C = - ∑ v ∈ C.right, d v`. -/
theorem cutDeficiency_eq_neg_sum_right {d : V → ℝ} (hd : ∑ v, d v = 0) (C : ProperCut V) :
    cutDeficiency d C = - ∑ v ∈ C.right, d v := by
  have hsum : (∑ v ∈ C.left, d v) + ∑ v ∈ C.right, d v = 0 := by
    rw [ProperCut.right_def, Finset.sum_add_sum_compl, hd]
  exact eq_neg_of_add_eq_zero_left hsum

/-- Reversing a cut negates its deficiency when demands are balanced. -/
theorem cutDeficiency_flip {d : V → ℝ} (hd : ∑ v, d v = 0) (C : ProperCut V) :
    cutDeficiency d C.flip = - cutDeficiency d C := by
  rw [cutDeficiency_def, ProperCut.flip_left, cutDeficiency_eq_neg_sum_right hd, neg_neg]

variable [∀ u v, Fintype (Q u v)]

/-- The *capacity* `λ_C` of a proper cut `C`, summing `lam` over all arcs from `C.left` to
`C.right`. -/
def cutCapacity (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) : ℝ :=
  TauCeti.arrowSum lam C.left C.right

theorem cutCapacity_def (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    cutCapacity lam C = TauCeti.arrowSum lam C.left C.right :=
  (rfl)

theorem cutCapacity_nonneg {lam : TauCeti.Assignment Q ℝ} (hlam : 0 ≤ lam) (C : ProperCut V) :
    0 ≤ cutCapacity lam C :=
  TauCeti.arrowSum_nonneg hlam C.left C.right

/-- For strictly positive capacities, a cut has capacity zero if and only if no arc crosses from
`C.left` to `C.right`. -/
theorem cutCapacity_eq_zero_iff {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) (C : ProperCut V) :
    cutCapacity lam C = 0 ↔ ∀ u ∈ C.left, ∀ v ∈ C.right, IsEmpty (Q u v) := by
  have hnonneg : 0 ≤ lam := fun _ _ e ↦ (hlam e).le
  rw [cutCapacity_def, TauCeti.arrowSum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h u hu v hv
    exact ⟨fun e ↦ (hlam e).ne' (h u hu v hv e)⟩
  · intro h u hu v hv e
    exact (h u hu v hv).false e |>.elim

/-- For strictly positive capacities, a cut has positive capacity if and only if at least one arc
crosses from `C.left` to `C.right`. -/
theorem cutCapacity_pos_iff {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) (C : ProperCut V) :
    0 < cutCapacity lam C ↔ ∃ u ∈ C.left, ∃ v ∈ C.right, Nonempty (Q u v) := by
  have hnonneg : 0 ≤ lam := fun _ _ e ↦ (hlam e).le
  rw [lt_iff_le_and_ne, ne_comm]
  simp only [cutCapacity_nonneg hnonneg C, true_and, ne_eq, cutCapacity_eq_zero_iff hlam C]
  push Not
  rfl

/-- The *cut flow* `x_C` of an assignment `x` across `C`, summing `x` over arcs from `C.left` to
`C.right`. -/
def cutFlow (x : TauCeti.Assignment Q ℝ) (C : ProperCut V) : ℝ :=
  TauCeti.arrowSum x C.left C.right

theorem cutFlow_def (x : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    cutFlow x C = TauCeti.arrowSum x C.left C.right :=
  (rfl)

theorem cutFlow_nonneg {x : TauCeti.Assignment Q ℝ} (hx : 0 ≤ x) (C : ProperCut V) :
    0 ≤ cutFlow x C :=
  TauCeti.arrowSum_nonneg hx C.left C.right

theorem cutFlow_le_cutCapacity {x lam : TauCeti.Assignment Q ℝ} (hx : x ≤ lam)
    (C : ProperCut V) : cutFlow x C ≤ cutCapacity lam C :=
  TauCeti.arrowSum_mono hx C.left C.right

/-- The *cut ratio* `r_C = d_C / λ_C`. Note that in Lean division by `0` evaluates to `0`; fatal
and deficient cuts are defined below without division. -/
noncomputable def cutRatio (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) : ℝ :=
  cutDeficiency d C / cutCapacity lam C

theorem cutRatio_def (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    cutRatio d lam C = cutDeficiency d C / cutCapacity lam C :=
  (rfl)

/-- A cut `C` is *fatal* if `d_C > 0` while `λ_C = 0`. -/
def IsFatalCut (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) : Prop :=
  0 < cutDeficiency d C ∧ cutCapacity lam C = 0

theorem isFatalCut_def (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    IsFatalCut d lam C = (0 < cutDeficiency d C ∧ cutCapacity lam C = 0) :=
  (rfl)

theorem isFatalCut_iff (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    IsFatalCut d lam C ↔ 0 < cutDeficiency d C ∧ cutCapacity lam C = 0 :=
  Iff.rfl

/-- A cut `C` is *deficient* if `λ_C < d_C`. -/
def IsDeficientCut (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) : Prop :=
  cutCapacity lam C < cutDeficiency d C

theorem isDeficientCut_def (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    IsDeficientCut d lam C = (cutCapacity lam C < cutDeficiency d C) :=
  (rfl)

theorem isDeficientCut_iff (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    IsDeficientCut d lam C ↔ cutCapacity lam C < cutDeficiency d C :=
  Iff.rfl

/-- When `λ_C > 0`, `r_C > 1` holds if and only if `C` is deficient. -/
theorem one_lt_cutRatio_iff {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ} {C : ProperCut V}
    (hcap : 0 < cutCapacity lam C) :
    1 < cutRatio d lam C ↔ IsDeficientCut d lam C := by
  rw [cutRatio_def, one_lt_div hcap, isDeficientCut_iff]

/-- Every fatal cut is deficient. -/
theorem IsFatalCut.isDeficientCut {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ} {C : ProperCut V}
    (hC : IsFatalCut d lam C) : IsDeficientCut d lam C := by
  rw [isDeficientCut_iff, hC.2]
  exact hC.1

/-- Flow conservation across a cut: for any weakly feasible flow `x`, the net flow `x_C - x_{C'}`
across `C` equals the cut deficiency `d_C`. -/
theorem cutFlow_sub_flip_eq_cutDeficiency {d : V → ℝ} {x : TauCeti.Assignment Q ℝ}
    (hx : IsWeaklyFeasible d x) (C : ProperCut V) :
    cutFlow x C - cutFlow x C.flip = cutDeficiency d C := by
  have hsum : ∑ v ∈ C.left, TauCeti.excessAt x v =
      TauCeti.arrowSum x C.right C.left - TauCeti.arrowSum x C.left C.right := by
    simpa [ProperCut.right_def] using TauCeti.sum_excessAt_eq_arrowSum_sub x C.left
  have hex : ∑ v ∈ C.left, TauCeti.excessAt x v = - cutDeficiency d C := by
    simp [hx.excessAt_eq, cutDeficiency_def, Finset.sum_neg_distrib]
  rw [hex] at hsum
  rw [cutFlow_def, cutFlow_def, ProperCut.flip_left, ProperCut.flip_right]
  linarith

/-- For any weakly feasible flow `x`, `d_C ≤ x_C`. -/
theorem cutDeficiency_le_cutFlow {d : V → ℝ} {x : TauCeti.Assignment Q ℝ}
    (hx : IsWeaklyFeasible d x) (C : ProperCut V) :
    cutDeficiency d C ≤ cutFlow x C := by
  have h := cutFlow_sub_flip_eq_cutDeficiency hx C
  have hnonneg : 0 ≤ cutFlow x C.flip := cutFlow_nonneg hx.nonneg C.flip
  linarith

/-- Under strictly positive capacities, a fatal cut rules out any weakly feasible flow. -/
theorem not_exists_isWeaklyFeasible_of_isFatalCut {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) {C : ProperCut V} (hC : IsFatalCut d lam C) :
    ¬ ∃ x : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d x := by
  rintro ⟨x, hx⟩
  have hzero : cutFlow x C = 0 := by
    have hempty := (cutCapacity_eq_zero_iff hlam C).1 hC.2
    rw [cutFlow_def, TauCeti.arrowSum_def]
    exact Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦
      Finset.sum_eq_zero fun e _ ↦ (hempty u hu v hv).false e |>.elim
  have hle := cutDeficiency_le_cutFlow hx C
  rw [hzero] at hle
  exact not_lt_of_ge hle hC.1

/-- A deficient cut rules out any feasible flow. -/
theorem not_exists_isFeasible_of_isDeficientCut {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    {C : ProperCut V} (hC : IsDeficientCut d lam C) :
    ¬ ∃ x : TauCeti.Assignment Q ℝ, IsFeasible d lam x := by
  rintro ⟨x, hx⟩
  have h1 : cutDeficiency d C ≤ cutFlow x C := cutDeficiency_le_cutFlow hx.isWeaklyFeasible C
  have h2 : cutFlow x C ≤ cutCapacity lam C := cutFlow_le_cutCapacity hx.le_cap C
  exact not_lt_of_ge (h1.trans h2) hC

end CutQuantities

end Papers.arxiv_2011_05481
