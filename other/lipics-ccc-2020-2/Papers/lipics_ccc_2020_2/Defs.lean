module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prerona Chatterjee, Mrinal Kumar, Adrian
   She, Ben Lee Volk, "A Quadratic Lower Bound for Algebraic Branching Programs",
   lipics-ccc-2020-2, DOI: https://doi.org/10.4230/LIPIcs.CCC.2020.2. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import PaperLib.Computability.Circuit.AffineBranchingProgram

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Algebraic Branching Program Lower Bounds

This module defines the algebraic branching program (ABP) models, target polynomials, and affine
variety dimension used throughout the formalization of Chatterjee, Kumar, She, and Volk
(*A Quadratic Lower Bound for Algebraic Branching Programs*, LIPIcs CCC 2020,
`doi:10.4230/LIPIcs.CCC.2020.2`).

## Main definitions

* `Papers.lipics_ccc_2020_2.powerSumPoly`: the target polynomial `∑_{i=1}^n x_i^n`.
* `Papers.lipics_ccc_2020_2.HasZeroConstTerm`: predicate that a polynomial has constant term `0`.
* `Papers.lipics_ccc_2020_2.affineVariety` and `Papers.lipics_ccc_2020_2.affineDim`: the affine
  zero locus `V(S) ⊆ K^n` and its Krull dimension `ringKrullDim (K[x₁,…,xₙ] ⧸ I(V))`.
* `Papers.lipics_ccc_2020_2.UnlayeredABP`: unlayered algebraic branching program with arbitrary
  polynomial edge labels, together with `polyBetween` (`[u, v]`), `toMvPolynomial`, `fdeg`,
  `maxPathLenTo`, `depth`, `mapScalars`, and the canonical embedding `ofPaperLibABP` from
  `PaperLib.AlgebraicBranchingProgram`.
* `Papers.lipics_ccc_2020_2.LayeredABP`: layered algebraic branching program (Definition 1) with
  `numLayers`, `size`, `polyTo`, `polyFrom`, `toMvPolynomial`, and `mapScalars`.
* `Papers.lipics_ccc_2020_2.MultilayeredABP`: parallel sum of layered ABPs sharing start and end
  vertices (Definition 8), with `numLayers`, `size`, `toMvPolynomial`, and `layerWidth`.
-/

public section

namespace Papers.lipics_ccc_2020_2

open PaperLib

/-! ### 1. Target polynomial and constant-term predicate -/

/-- The `n`-variate power-sum polynomial `∑_{i=1}^n x_i^n ∈ F[x₁, …, xₙ]`. -/
noncomputable def powerSumPoly (F : Type*) [CommSemiring F] (n : ℕ) : MvPolynomial (Fin n) F :=
  ∑ i : Fin n, MvPolynomial.X i ^ n

@[simp]
theorem powerSumPoly_eq (F : Type*) [CommSemiring F] (n : ℕ) :
    powerSumPoly F n = ∑ i : Fin n, MvPolynomial.X i ^ n := by rfl

theorem map_powerSumPoly {F K : Type*} [CommSemiring F] [CommSemiring K] (f : F →+* K) (n : ℕ) :
    MvPolynomial.map f (powerSumPoly F n) = powerSumPoly K n := by
  simp [powerSumPoly, map_sum, map_pow]

/-- Mapping a multivariate polynomial along a ring homomorphism cannot increase its total degree. -/
theorem totalDegree_map_le {F K σ : Type*} [CommSemiring F] [CommSemiring K]
    (f : F →+* K) (p : MvPolynomial σ F) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e)
    (MvPolynomial.support_map_subset (f := f) p hs)

/-- Predicate asserting that a multivariate polynomial has zero constant term (`P(0) = 0`). -/
def HasZeroConstTerm {F σ : Type*} [CommSemiring F] (P : MvPolynomial σ F) : Prop :=
  MvPolynomial.constantCoeff P = 0

theorem hasZeroConstTerm_iff {F σ : Type*} [CommSemiring F] (P : MvPolynomial σ F) :
    HasZeroConstTerm P ↔ MvPolynomial.constantCoeff P = 0 := by rfl

theorem hasZeroConstTerm_iff_eval_zero {F σ : Type*} [CommSemiring F] (P : MvPolynomial σ F) :
    HasZeroConstTerm P ↔ MvPolynomial.eval (0 : σ → F) P = 0 := by
  rw [HasZeroConstTerm, MvPolynomial.eval_zero]

theorem hasZeroConstTerm_zero {F σ : Type*} [CommSemiring F] :
    HasZeroConstTerm (0 : MvPolynomial σ F) := by
  simp [HasZeroConstTerm]

theorem hasZeroConstTerm_sub_C {F σ : Type*} [CommRing F] (P : MvPolynomial σ F) :
    HasZeroConstTerm (P - MvPolynomial.C (MvPolynomial.constantCoeff P)) := by
  simp [HasZeroConstTerm]

theorem hasZeroConstTerm_neg {F σ : Type*} [CommRing F] {P : MvPolynomial σ F}
    (hP : HasZeroConstTerm P) : HasZeroConstTerm (-P) := by
  rw [HasZeroConstTerm, map_neg, neg_eq_zero]
  exact hP

theorem hasZeroConstTerm_map {F K σ : Type*} [CommSemiring F] [CommSemiring K]
    (f : F →+* K) {P : MvPolynomial σ F} (hP : HasZeroConstTerm P) :
    HasZeroConstTerm (MvPolynomial.map f P) := by
  rw [HasZeroConstTerm, MvPolynomial.constantCoeff_map, hP, map_zero]

/-! ### 2. Affine varieties and Krull dimension -/

/-- The affine algebraic variety `V(S) = {a ∈ K^n | ∀ f ∈ S, f(a) = 0}` defined by a set of
polynomials `S ⊆ K[x₁, …, xₙ]`. -/
noncomputable def affineVariety (K : Type*) [Field K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) K)) : Set (Fin n → K) :=
  MvPolynomial.zeroLocus K (Ideal.span S)

theorem affineVariety_eq (K : Type*) [Field K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) K)) :
    affineVariety K S = MvPolynomial.zeroLocus K (Ideal.span S) := by rfl

theorem mem_affineVariety_iff {K : Type*} [Field K] {n : ℕ}
    {S : Set (MvPolynomial (Fin n) K)} {a : Fin n → K} :
    a ∈ affineVariety K S ↔ ∀ f ∈ S, MvPolynomial.eval a f = 0 := by
  change (∀ p ∈ Ideal.span S, MvPolynomial.eval a p = 0) ↔ ∀ f ∈ S, MvPolynomial.eval a f = 0
  constructor
  · intro ha f hf
    exact ha f (Ideal.subset_span hf)
  · intro ha p hp
    refine Submodule.span_induction (fun f hf => ha f hf) (by simp)
      (fun x y _ _ hx hy => by simp [hx, hy])
      (fun c x _ hx => by simp [hx]) hp

/-- The dimension of an affine variety `V ⊆ K^n`, defined canonically as the Krull dimension of its
coordinate ring `K[x₁, …, xₙ] ⧸ I(V)`. -/
noncomputable def affineDim (K : Type*) [Field K] {n : ℕ} (V : Set (Fin n → K)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K V)

theorem affineDim_eq (K : Type*) [Field K] {n : ℕ} (V : Set (Fin n → K)) :
    affineDim K V =
      ringKrullDim (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K V) := by rfl

/-! ### 3. Unlayered Algebraic Branching Programs (Definition 1, unlayered variant) -/

/-- An unlayered algebraic branching program over `F` in variables `σ` with arbitrary polynomial
edge labels. Its underlying DAG has `internalVerts + 2` topologically ordered vertices
`Fin (internalVerts + 2)` with designated start vertex `source = 0` (in-degree `0`) and end vertex
`sink = Fin.last (internalVerts + 1)` (out-degree `0`), forward edge set `edges`, and edge labels
`label`. -/
@[ext]
structure UnlayeredABP (F σ : Type*) [CommSemiring F] where
  /-- Number of internal vertices strictly between `source` and `sink`. -/
  internalVerts : ℕ
  /-- Finite set of directed edges of the underlying DAG. -/
  edges : Finset (Fin (internalVerts + 2) × Fin (internalVerts + 2))
  /-- Topological ordering ensuring acyclicity, `inDegree(source) = 0`, and
  `outDegree(sink) = 0`. -/
  isForward : ∀ e ∈ edges, e.1 < e.2
  /-- Polynomial labeling each directed edge. -/
  label : Fin (internalVerts + 2) × Fin (internalVerts + 2) → MvPolynomial σ F

namespace UnlayeredABP

section Basic

variable {F σ : Type*} [CommSemiring F]

/-- Designated start vertex `0`. -/
@[expose]
def source (B : UnlayeredABP F σ) : Fin (B.internalVerts + 2) := 0

/-- Designated end vertex `Fin.last (B.internalVerts + 1)`. -/
@[expose]
def sink (B : UnlayeredABP F σ) : Fin (B.internalVerts + 2) := Fin.last (B.internalVerts + 1)

/-- Number of vertices in `B`. -/
@[expose]
def size (B : UnlayeredABP F σ) : ℕ := B.internalVerts + 2

/-- Number of edges in `B`. -/
@[expose]
def edgeSize (B : UnlayeredABP F σ) : ℕ := B.edges.card

theorem two_le_size (B : UnlayeredABP F σ) : 2 ≤ B.size := Nat.le_add_left 2 B.internalVerts

theorem source_ne_sink (B : UnlayeredABP F σ) : B.source ≠ B.sink := by
  intro h
  have := congrArg Fin.val h
  simp [source, sink] at this

theorem no_in_source (B : UnlayeredABP F σ) {e : Fin (B.internalVerts + 2) × _}
    (he : e ∈ B.edges) : e.2 ≠ B.source := by
  have hlt := B.isForward e he
  intro h
  rw [h] at hlt
  exact Nat.not_lt_zero _ hlt

theorem no_out_sink (B : UnlayeredABP F σ) {e : Fin (B.internalVerts + 2) × _}
    (he : e ∈ B.edges) : e.1 ≠ B.sink := by
  have hlt : e.1.val < e.2.val := B.isForward e he
  intro h
  have h1 : e.1.val = B.internalVerts + 1 := by
    simpa [sink] using congrArg Fin.val h
  have : e.2.val < B.internalVerts + 2 := e.2.isLt
  omega

/-- Edge-label degree bound `≤ Δ` on all edges of `B`. -/
def HasDegLe (B : UnlayeredABP F σ) (Δ : ℕ) : Prop :=
  ∀ e ∈ B.edges, (B.label e).totalDegree ≤ Δ

theorem hasDegLe_iff (B : UnlayeredABP F σ) (Δ : ℕ) :
    B.HasDegLe Δ ↔ ∀ e ∈ B.edges, (B.label e).totalDegree ≤ Δ := by rfl

/-- Polynomial `[u, v]` computed between vertices `u` and `v`: sum of weights of all directed paths
from `u` to `v` in `B`. -/
noncomputable def polyBetween (B : UnlayeredABP F σ) (u v : Fin (B.internalVerts + 2)) :
    MvPolynomial σ F :=
  if u = v then 1
  else
    ∑ w : Fin v.val,
      let w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt v.isLt⟩
      if (w', v) ∈ B.edges then B.polyBetween u w' * B.label (w', v) else 0
termination_by v.val

theorem polyBetween_self (B : UnlayeredABP F σ) (u : Fin (B.internalVerts + 2)) :
    B.polyBetween u u = 1 := by
  rw [polyBetween]
  simp

theorem polyBetween_ne (B : UnlayeredABP F σ) {u v : Fin (B.internalVerts + 2)} (h : u ≠ v) :
    B.polyBetween u v =
      ∑ w : Fin v.val,
        let w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt v.isLt⟩
        if (w', v) ∈ B.edges then B.polyBetween u w' * B.label (w', v) else 0 := by
  conv_lhs => rw [polyBetween]
  simp [h]

theorem polyBetween_eq_sum_inEdges (B : UnlayeredABP F σ) {u v : Fin (B.internalVerts + 2)}
    (h : u ≠ v) :
    B.polyBetween u v =
      ∑ e ∈ B.edges.filter (·.2 = v), B.polyBetween u e.1 * B.label e := by
  classical
  rw [polyBetween_ne B h]
  refine Finset.sum_bij_ne_zero (fun w _ _ => (⟨w.val, Nat.lt_trans w.isLt v.isLt⟩, v)) ?_ ?_ ?_ ?_
  · intro w _ hne
    have hmem : (⟨w.val, Nat.lt_trans w.isLt v.isLt⟩, v) ∈ B.edges := by
      by_contra hnot
      simp [hnot] at hne
    exact Finset.mem_filter.mpr ⟨hmem, rfl⟩
  · intro w₁ _ _ w₂ _ _ heq
    exact Fin.ext (congrArg (fun p => p.1.val) heq)
  · intro e he hne0
    rcases Finset.mem_filter.mp he with ⟨heE, hev⟩
    have hlt : e.1.val < v.val := by
      have := B.isForward e heE
      simpa [hev] using this
    refine ⟨⟨e.1.val, hlt⟩, Finset.mem_univ _, ?_, ?_⟩
    · have hpair : ((⟨e.1.val, Nat.lt_trans hlt v.isLt⟩ : Fin (B.internalVerts + 2)), v) = e :=
        Prod.ext (Fin.ext rfl) hev.symm
      dsimp only
      rw [hpair]
      simp only [heE, ↓reduceIte]
      exact hne0
    · exact Prod.ext (Fin.ext rfl) hev.symm
  · intro w _ hne
    have hmem : (⟨w.val, Nat.lt_trans w.isLt v.isLt⟩, v) ∈ B.edges := by
      by_contra hnot
      simp [hnot] at hne
    simp [hmem]

theorem polyBetween_eq_zero_of_lt (B : UnlayeredABP F σ) {u v : Fin (B.internalVerts + 2)}
    (h : v < u) : B.polyBetween u v = 0 := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rw [polyBetween_ne B (ne_of_gt h)]
    apply Finset.sum_eq_zero
    intro w _
    dsimp only
    split_ifs with hmem
    · have hwu : (⟨w.val, Nat.lt_trans w.isLt v.isLt⟩ : Fin (B.internalVerts + 2)) < u :=
        lt_trans (by exact w.isLt) h
      have hlt : w.val < k := by rw [← hv]; exact w.isLt
      rw [ih w.val hlt hwu rfl, zero_mul]
    · rfl

/-- The polynomial `[source, sink]` computed by the unlayered ABP `B`. -/
@[expose]
noncomputable def toMvPolynomial (B : UnlayeredABP F σ) : MvPolynomial σ F :=
  B.polyBetween B.source B.sink

/-- Formal degree `fdeg(u)` of vertex `u` in `B` (`⊥` if `u` is unreachable from `source` via
nonzero-labeled edges; `some 0` at `source`). -/
noncomputable def fdeg (B : UnlayeredABP F σ) (u : Fin (B.internalVerts + 2)) : WithBot ℕ :=
  if u = B.source then (0 : ℕ)
  else
    Finset.univ.sup fun w : Fin u.val =>
      let w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt u.isLt⟩
      @ite _ ((w', u) ∈ B.edges ∧ B.label (w', u) ≠ 0) (Classical.propDecidable _)
        (match B.fdeg w' with
        | ⊥ => ⊥
        | (d : ℕ) => ((d + (B.label (w', u)).totalDegree : ℕ) : WithBot ℕ))
        ⊥
termination_by u.val

theorem fdeg_source (B : UnlayeredABP F σ) : B.fdeg B.source = (0 : ℕ) := by
  rw [fdeg]
  simp

theorem fdeg_ne_source (B : UnlayeredABP F σ) {u : Fin (B.internalVerts + 2)} (hu : u ≠ B.source) :
    B.fdeg u =
      Finset.univ.sup fun w : Fin u.val =>
        let w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt u.isLt⟩
        @ite _ ((w', u) ∈ B.edges ∧ B.label (w', u) ≠ 0) (Classical.propDecidable _)
          (match B.fdeg w' with
          | ⊥ => ⊥
          | (d : ℕ) => ((d + (B.label (w', u)).totalDegree : ℕ) : WithBot ℕ))
          ⊥ := by
  conv_lhs => rw [fdeg]
  simp only [hu, ↓reduceIte]
  rfl

/-- Predicate asserting that every vertex of `B` has formal degree at most `d`. -/
def HasFormalDegLe (B : UnlayeredABP F σ) (d : ℕ) : Prop :=
  ∀ u : Fin (B.internalVerts + 2), B.fdeg u ≤ (d : WithBot ℕ)

theorem hasFormalDegLe_iff (B : UnlayeredABP F σ) (d : ℕ) :
    B.HasFormalDegLe d ↔ ∀ u : Fin (B.internalVerts + 2), B.fdeg u ≤ (d : WithBot ℕ) := by rfl

/-- Length of a longest directed path in `B` ending at vertex `u`. -/
def maxPathLenTo (B : UnlayeredABP F σ) (u : Fin (B.internalVerts + 2)) : ℕ :=
  Finset.univ.sup fun w : Fin u.val =>
    let w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt u.isLt⟩
    if (w', u) ∈ B.edges then B.maxPathLenTo w' + 1 else 0
termination_by u.val

theorem maxPathLenTo_eq (B : UnlayeredABP F σ) (u : Fin (B.internalVerts + 2)) :
    B.maxPathLenTo u =
      Finset.univ.sup fun w : Fin u.val =>
        let w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt u.isLt⟩
        if (w', u) ∈ B.edges then B.maxPathLenTo w' + 1 else 0 := by
  conv_lhs => rw [maxPathLenTo]

theorem maxPathLenTo_source (B : UnlayeredABP F σ) : B.maxPathLenTo B.source = 0 := by
  rw [maxPathLenTo_eq]
  simp [source]

theorem maxPathLenTo_lt_of_edge (B : UnlayeredABP F σ)
    {u v : Fin (B.internalVerts + 2)} (he : (u, v) ∈ B.edges) :
    B.maxPathLenTo u + 1 ≤ B.maxPathLenTo v := by
  rw [maxPathLenTo_eq B v]
  have hlt : u.val < v.val := B.isForward (u, v) he
  have hle := Finset.le_sup (f := fun w : Fin v.val =>
    let w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt v.isLt⟩
    if (w', v) ∈ B.edges then B.maxPathLenTo w' + 1 else 0) (Finset.mem_univ ⟨u.val, hlt⟩)
  simpa [he] using hle

/-- Depth of `B`: length of a longest directed path in the underlying DAG of `B`. -/
def depth (B : UnlayeredABP F σ) : ℕ :=
  Finset.univ.sup B.maxPathLenTo

theorem depth_eq (B : UnlayeredABP F σ) : B.depth = Finset.univ.sup B.maxPathLenTo := by rfl

theorem depth_le_iff (B : UnlayeredABP F σ) {d : ℕ} :
    B.depth ≤ d ↔ ∀ u : Fin (B.internalVerts + 2), B.maxPathLenTo u ≤ d := by
  simp [depth]

theorem maxPathLenTo_le_depth (B : UnlayeredABP F σ) (u : Fin (B.internalVerts + 2)) :
    B.maxPathLenTo u ≤ B.depth :=
  Finset.le_sup (f := B.maxPathLenTo) (Finset.mem_univ u)

/-- Base change of an unlayered ABP along a ring homomorphism `f : F →+* K`. -/
noncomputable abbrev mapScalars {K : Type*} [CommSemiring K] (f : F →+* K)
    (B : UnlayeredABP F σ) : UnlayeredABP K σ :=
  { internalVerts := B.internalVerts
    edges := B.edges
    isForward := B.isForward
    label := fun e => MvPolynomial.map f (B.label e) }

@[simp]
theorem size_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K) (B : UnlayeredABP F σ) :
    (B.mapScalars f).size = B.size := by rfl

@[simp]
theorem edgeSize_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K) (B : UnlayeredABP F σ) :
    (B.mapScalars f).edgeSize = B.edgeSize := by rfl

theorem hasDegLe_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K) {B : UnlayeredABP F σ}
    {Δ : ℕ} (hΔ : B.HasDegLe Δ) : (B.mapScalars f).HasDegLe Δ := by
  intro e he
  exact le_trans (totalDegree_map_le f (B.label e)) (hΔ e he)

theorem polyBetween_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K)
    (B : UnlayeredABP F σ) (u v : Fin (B.internalVerts + 2)) :
    (B.mapScalars f).polyBetween u v = MvPolynomial.map f (B.polyBetween u v) := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases huv : u = v
    · subst huv
      rw [polyBetween_self (B.mapScalars f) u, polyBetween_self B u, map_one]
    · rw [polyBetween_ne (B.mapScalars f) huv, polyBetween_ne B huv, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only
      split_ifs with hmem
      · have hlt : w.val < k := by rw [← hv]; exact w.isLt
        rw [ih w.val hlt ⟨w.val, Nat.lt_trans w.isLt v.isLt⟩ rfl, map_mul]
      · simp

theorem toMvPolynomial_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K)
    (B : UnlayeredABP F σ) :
    (B.mapScalars f).toMvPolynomial = MvPolynomial.map f B.toMvPolynomial :=
  B.polyBetween_mapScalars f B.source B.sink

theorem fdeg_mapScalars_le {K : Type*} [CommSemiring K] (f : F →+* K) (B : UnlayeredABP F σ)
    (u : Fin (B.internalVerts + 2)) :
    (B.mapScalars f).fdeg u ≤ B.fdeg u := by
  classical
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases hus : u = B.source
    · subst hus
      change (B.mapScalars f).fdeg (B.mapScalars f).source ≤ B.fdeg B.source
      rw [fdeg_source (B.mapScalars f), fdeg_source B]
    · rw [fdeg_ne_source (B.mapScalars f) hus, fdeg_ne_source B hus]
      apply Finset.sup_le
      intro w _
      dsimp only
      set w' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt u.isLt⟩
      split_ifs with hcond
      · rcases hcond with ⟨hmem, hne⟩
        have hneB : B.label (w', u) ≠ 0 := by
          intro h0
          apply hne
          simp [h0]
        have hlt : w.val < k := by rw [← hu]; exact w.isLt
        have hwle := ih w.val hlt w' rfl
        have hsup := Finset.le_sup (f := fun w : Fin u.val =>
          let w'' : Fin (B.internalVerts + 2) := ⟨w.val, Nat.lt_trans w.isLt u.isLt⟩
          @ite _ ((w'', u) ∈ B.edges ∧ B.label (w'', u) ≠ 0) (Classical.propDecidable _)
            (match B.fdeg w'' with
            | ⊥ => ⊥
            | (d : ℕ) => ((d + (B.label (w'', u)).totalDegree : ℕ) : WithBot ℕ))
            ⊥) (Finset.mem_univ w)
        refine le_trans ?_ hsup
        dsimp only
        split_ifs with hnot
        · cases h1 : (B.mapScalars f).fdeg w' with
          | bot => exact bot_le
          | coe d₁ =>
            rw [h1] at hwle
            cases h2 : B.fdeg w' with
            | bot => rw [h2] at hwle; exact absurd hwle (by simp)
            | coe d₂ =>
              rw [h2] at hwle
              have hd : d₁ ≤ d₂ := WithBot.coe_le_coe.mp hwle
              have hdeg : (MvPolynomial.map f (B.label (w', u))).totalDegree ≤
                  (B.label (w', u)).totalDegree := totalDegree_map_le f (B.label (w', u))
              exact WithBot.coe_le_coe.mpr (Nat.add_le_add hd hdeg)
        · exact absurd ⟨hmem, hneB⟩ hnot
      · exact bot_le

theorem hasFormalDegLe_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K)
    {B : UnlayeredABP F σ} {d : ℕ} (hd : B.HasFormalDegLe d) :
    (B.mapScalars f).HasFormalDegLe d :=
  fun u => le_trans (B.fdeg_mapScalars_le f u) (hd u)

/-- Canonical embedding of `PaperLib.AlgebraicBranchingProgram` (affine edge labels, degree `≤ 1`)
into `UnlayeredABP`. -/
noncomputable abbrev ofPaperLibABP (B : PaperLib.AlgebraicBranchingProgram F σ) :
    UnlayeredABP F σ :=
  { internalVerts := B.internalVerts
    edges := B.edges
    isForward := B.isForward
    label := fun e => (B.label e).toMvPolynomial }

@[simp]
theorem size_ofPaperLibABP (B : PaperLib.AlgebraicBranchingProgram F σ) :
    (ofPaperLibABP B).size = B.internalVerts + 2 := by rfl

@[simp]
theorem edgeSize_ofPaperLibABP (B : PaperLib.AlgebraicBranchingProgram F σ) :
    (ofPaperLibABP B).edgeSize = B.edgeSize := by rfl

theorem hasDegLe_one_ofPaperLibABP (B : PaperLib.AlgebraicBranchingProgram F σ) :
    (ofPaperLibABP B).HasDegLe 1 :=
  fun e _ => PaperLib.AffineForm.totalDegree_toMvPolynomial_le_one (B.label e)

theorem polyBetween_source_ofPaperLibABP (B : PaperLib.AlgebraicBranchingProgram F σ)
    (k : Fin (B.internalVerts + 2)) :
    (ofPaperLibABP B).polyBetween (ofPaperLibABP B).source k = B.nodePoly k := by
  induction hk : k.val using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    rw [PaperLib.AlgebraicBranchingProgram.nodePoly_eq]
    by_cases h0 : k.val = 0
    · have hks : k = (ofPaperLibABP B).source := Fin.ext h0
      subst hks
      simp [polyBetween_self, source]
    · have hne : (ofPaperLibABP B).source ≠ k := by
        intro h; exact h0 (congrArg Fin.val h).symm
      rw [polyBetween_ne (ofPaperLibABP B) hne]
      simp only [h0, ↓reduceIte]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hlt : w.val < m := by rw [← hk]; exact w.isLt
      have hi := ih w.val hlt ⟨w.val, Nat.lt_trans w.isLt k.isLt⟩ rfl
      split_ifs with hmem
      · rw [hi]
      · have hzero : B.label (⟨w.val, Nat.lt_trans w.isLt k.isLt⟩, k) = 0 :=
          B.label_zero_of_notMem _ hmem
        simp [hzero, PaperLib.AffineForm.toMvPolynomial_zero]

theorem toMvPolynomial_ofPaperLibABP (B : PaperLib.AlgebraicBranchingProgram F σ) :
    (ofPaperLibABP B).toMvPolynomial = B.toMvPolynomial :=
  polyBetween_source_ofPaperLibABP B B.sink

end Basic

end UnlayeredABP

/-! ### 4. Layered Algebraic Branching Programs (Definition 1, layered model) -/

/-- A layered algebraic branching program (Definition 1) with `numEdgeLayers + 1 ≥ 2` layers:
layer `0` contains the unique start vertex, layer `numEdgeLayers` contains the unique end vertex,
and edges go strictly between consecutive layers `i` and `i + 1`. -/
@[ext]
structure LayeredABP (F σ : Type*) [CommSemiring F] where
  /-- Number of edge layers (`numLayers = numEdgeLayers + 1 ≥ 2`). -/
  numEdgeLayers : ℕ
  /-- At least one edge layer so start and end vertices are distinct. -/
  hpos : 1 ≤ numEdgeLayers
  /-- Number of vertices in each layer `0, 1, …, numEdgeLayers`. -/
  width : Fin (numEdgeLayers + 1) → ℕ
  /-- The first layer has a single start vertex. -/
  width_start : width 0 = 1
  /-- The last layer has a single end vertex. -/
  width_end : width (Fin.last numEdgeLayers) = 1
  /-- Edge label from vertex `u` in layer `i` to vertex `v` in layer `i + 1`. -/
  weight : (i : Fin numEdgeLayers) → Fin (width i.castSucc) → Fin (width i.succ) →
    MvPolynomial σ F

namespace LayeredABP

section Basic

variable {F σ : Type*} [CommSemiring F]

/-- Total number of layers `d = numEdgeLayers + 1 ≥ 2`. -/
@[expose]
def numLayers (A : LayeredABP F σ) : ℕ := A.numEdgeLayers + 1

theorem two_le_numLayers (A : LayeredABP F σ) : 2 ≤ A.numLayers :=
  Nat.succ_le_succ A.hpos

/-- Total number of vertices `|A| = ∑_{i=0}^{d-1} width(i)`. -/
def size (A : LayeredABP F σ) : ℕ := ∑ i : Fin (A.numEdgeLayers + 1), A.width i

theorem size_eq_sum (A : LayeredABP F σ) :
    A.size = ∑ i : Fin (A.numEdgeLayers + 1), A.width i := by rfl

theorem two_le_size (A : LayeredABP F σ) : 2 ≤ A.size := by
  have hne : (0 : Fin (A.numEdgeLayers + 1)) ≠ Fin.last A.numEdgeLayers := by
    intro h
    have hval := congrArg Fin.val h
    have hpos := A.hpos
    rw [Fin.val_zero, Fin.val_last] at hval
    omega
  have hsub : ({0, Fin.last A.numEdgeLayers} : Finset (Fin (A.numEdgeLayers + 1))) ⊆
      Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset hsub (f := A.width)
  rw [Finset.sum_pair hne, A.width_start, A.width_end] at hle
  exact hle

/-- Edge-label degree bound `≤ Δ` on all edges of `A`. -/
def HasDegLe (A : LayeredABP F σ) (Δ : ℕ) : Prop :=
  ∀ (i : Fin A.numEdgeLayers) (u : Fin (A.width i.castSucc)) (v : Fin (A.width i.succ)),
    (A.weight i u v).totalDegree ≤ Δ

theorem hasDegLe_iff (A : LayeredABP F σ) (Δ : ℕ) :
    A.HasDegLe Δ ↔
      ∀ (i : Fin A.numEdgeLayers) (u : Fin (A.width i.castSucc)) (v : Fin (A.width i.succ)),
        (A.weight i u v).totalDegree ≤ Δ := by rfl

/-- Polynomial `[s, (i, u)]` computed from the start vertex to vertex `u` in layer `i`. -/
noncomputable def polyTo (A : LayeredABP F σ) :
    (i : Fin (A.numEdgeLayers + 1)) → Fin (A.width i) → MvPolynomial σ F :=
  Fin.induction
    (fun _ => 1)
    (fun i ih v => ∑ u : Fin (A.width i.castSucc), ih u * A.weight i u v)

theorem polyTo_zero (A : LayeredABP F σ) (u : Fin (A.width 0)) :
    A.polyTo 0 u = 1 := by
  simp [polyTo]

theorem polyTo_succ (A : LayeredABP F σ) (i : Fin A.numEdgeLayers) (v : Fin (A.width i.succ)) :
    A.polyTo i.succ v = ∑ u : Fin (A.width i.castSucc), A.polyTo i.castSucc u * A.weight i u v := by
  simp [polyTo]

/-- Polynomial `[(i, u), t]` computed from vertex `u` in layer `i` to the end vertex. -/
noncomputable def polyFrom (A : LayeredABP F σ) :
    (i : Fin (A.numEdgeLayers + 1)) → Fin (A.width i) → MvPolynomial σ F :=
  Fin.reverseInduction
    (fun _ => 1)
    (fun i ih u => ∑ v : Fin (A.width i.succ), A.weight i u v * ih v)

theorem polyFrom_last (A : LayeredABP F σ) (u : Fin (A.width (Fin.last A.numEdgeLayers))) :
    A.polyFrom (Fin.last A.numEdgeLayers) u = 1 := by
  simp [polyFrom]

theorem polyFrom_castSucc (A : LayeredABP F σ) (i : Fin A.numEdgeLayers)
    (u : Fin (A.width i.castSucc)) :
    A.polyFrom i.castSucc u =
      ∑ v : Fin (A.width i.succ), A.weight i u v * A.polyFrom i.succ v := by
  simp [polyFrom]

/-- The polynomial `[s, t]` computed by the layered ABP `A`. -/
noncomputable def toMvPolynomial (A : LayeredABP F σ) : MvPolynomial σ F :=
  A.polyTo (Fin.last A.numEdgeLayers) ⟨0, by rw [A.width_end]; exact Nat.zero_lt_one⟩

theorem toMvPolynomial_eq_sum_layer (A : LayeredABP F σ) (ℓ : Fin (A.numEdgeLayers + 1)) :
    A.toMvPolynomial = ∑ u : Fin (A.width ℓ), A.polyTo ℓ u * A.polyFrom ℓ u := by
  induction ℓ using Fin.reverseInduction with
  | last =>
    rw [toMvPolynomial]
    have hcard : A.width (Fin.last A.numEdgeLayers) = 1 := A.width_end
    have huniq : ∀ u : Fin (A.width (Fin.last A.numEdgeLayers)),
        u = ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩ := by
      intro u; ext; have := u.isLt; omega
    rw [Finset.sum_eq_single ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩]
    · rw [polyFrom_last, mul_one]
    · intro b _ hb; exact absurd (huniq b) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  | cast i ih =>
    rw [ih]
    simp_rw [polyTo_succ, polyFrom_castSucc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring

theorem toMvPolynomial_eq_polyFrom_zero (A : LayeredABP F σ) :
    A.toMvPolynomial = A.polyFrom 0 ⟨0, by rw [A.width_start]; exact Nat.zero_lt_one⟩ := by
  rw [toMvPolynomial_eq_sum_layer A 0]
  have hcard : A.width 0 = 1 := A.width_start
  have huniq : ∀ u : Fin (A.width 0), u = ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩ := by
    intro u; ext; have := u.isLt; omega
  rw [Finset.sum_eq_single ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩]
  · rw [polyTo_zero, one_mul]
  · intro b _ hb; exact absurd (huniq b) hb
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Base change of a layered ABP along a ring homomorphism `f : F →+* K`. -/
noncomputable abbrev mapScalars {K : Type*} [CommSemiring K] (f : F →+* K) (A : LayeredABP F σ) :
    LayeredABP K σ :=
  { numEdgeLayers := A.numEdgeLayers
    hpos := A.hpos
    width := A.width
    width_start := A.width_start
    width_end := A.width_end
    weight := fun i u v => MvPolynomial.map f (A.weight i u v) }

@[simp]
theorem numLayers_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K) (A : LayeredABP F σ) :
    (A.mapScalars f).numLayers = A.numLayers := by rfl

@[simp]
theorem size_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K) (A : LayeredABP F σ) :
    (A.mapScalars f).size = A.size := by rfl

theorem hasDegLe_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K) {A : LayeredABP F σ}
    {Δ : ℕ} (hΔ : A.HasDegLe Δ) : (A.mapScalars f).HasDegLe Δ :=
  fun i u v => le_trans (totalDegree_map_le f (A.weight i u v)) (hΔ i u v)

theorem polyTo_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K) (A : LayeredABP F σ)
    (i : Fin (A.numEdgeLayers + 1)) (u : Fin (A.width i)) :
    (A.mapScalars f).polyTo i u = MvPolynomial.map f (A.polyTo i u) := by
  induction i using Fin.induction with
  | zero =>
    rw [polyTo_zero (A.mapScalars f) u, polyTo_zero A u, map_one]
  | succ i ih =>
    rw [polyTo_succ (A.mapScalars f) i u, polyTo_succ A i u, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih w, map_mul]

theorem toMvPolynomial_mapScalars {K : Type*} [CommSemiring K] (f : F →+* K) (A : LayeredABP F σ) :
    (A.mapScalars f).toMvPolynomial = MvPolynomial.map f A.toMvPolynomial :=
  A.polyTo_mapScalars f _ _

end Basic

end LayeredABP

/-! ### 5. Multilayered Algebraic Branching Programs (Definition 8) -/

/-- A multilayered algebraic branching program (Definition 8): a finite parallel sum
`A = ∑_{i=1}^k A_i` of layered ABPs whose start and end vertices are identified. -/
@[ext]
structure MultilayeredABP (F σ : Type*) [CommSemiring F] where
  /-- Component layered ABPs placed in parallel. -/
  components : List (LayeredABP F σ)

namespace MultilayeredABP

section Basic

variable {F σ : Type*} [CommSemiring F]

/-- Polynomial `∑_{i=1}^k [A_i]` computed by a multilayered ABP. -/
noncomputable def toMvPolynomial (M : MultilayeredABP F σ) : MvPolynomial σ F :=
  (M.components.map LayeredABP.toMvPolynomial).sum

theorem toMvPolynomial_eq (M : MultilayeredABP F σ) :
    M.toMvPolynomial = (M.components.map LayeredABP.toMvPolynomial).sum := by rfl

/-- Number of layers `max {d_1, …, d_k}` (at least `2` when empty). -/
def numLayers (M : MultilayeredABP F σ) : ℕ :=
  M.components.foldr (fun A acc => max A.numLayers acc) 2

/-- Size `|M| = 2 + ∑_i (|A_i| - 2)` of a multilayered ABP (Definition 8). -/
def size (M : MultilayeredABP F σ) : ℕ :=
  2 + (M.components.map (fun A => A.size - 2)).sum

theorem size_eq (M : MultilayeredABP F σ) :
    M.size = 2 + (M.components.map (fun A => A.size - 2)).sum := by rfl

/-- Edge-label degree bound `≤ Δ` across all components. -/
def HasDegLe (M : MultilayeredABP F σ) (Δ : ℕ) : Prop :=
  ∀ A ∈ M.components, A.HasDegLe Δ

theorem hasDegLe_iff (M : MultilayeredABP F σ) (Δ : ℕ) :
    M.HasDegLe Δ ↔ ∀ A ∈ M.components, A.HasDegLe Δ := by rfl

/-- Total number of vertices in `0`-indexed layer `j` across all components (`0` for components with
`numLayers ≤ j`). -/
def layerWidth (M : MultilayeredABP F σ) (j : ℕ) : ℕ :=
  (M.components.map fun A => if h : j < A.numLayers then A.width ⟨j, h⟩ else 0).sum

theorem layerWidth_eq (M : MultilayeredABP F σ) (j : ℕ) :
    M.layerWidth j =
      (M.components.map fun A => if h : j < A.numLayers then A.width ⟨j, h⟩ else 0).sum := by rfl

/-- Embed a single layered ABP as a one-component multilayered ABP. -/
def ofLayered (A : LayeredABP F σ) : MultilayeredABP F σ := ⟨[A]⟩

@[simp]
theorem ofLayered_components (A : LayeredABP F σ) :
    (ofLayered A).components = [A] := by rfl

/-- Parallel sum `M₁ + M₂` of two multilayered ABPs. -/
def add (M₁ M₂ : MultilayeredABP F σ) : MultilayeredABP F σ :=
  ⟨M₁.components ++ M₂.components⟩

@[simp]
theorem add_components (M₁ M₂ : MultilayeredABP F σ) :
    (M₁.add M₂).components = M₁.components ++ M₂.components := by rfl

theorem layerWidth_add (M₁ M₂ : MultilayeredABP F σ) (j : ℕ) :
    (M₁.add M₂).layerWidth j = M₁.layerWidth j + M₂.layerWidth j := by
  simp [layerWidth, add]

theorem two_le_numLayers (M : MultilayeredABP F σ) : 2 ≤ M.numLayers := by
  rcases M with ⟨cs⟩
  induction cs with
  | nil => simp [numLayers]
  | cons A cs ih =>
    simp only [numLayers, List.foldr_cons]
    exact le_trans ih (le_max_right _ _)

theorem numLayers_le_of_mem {M : MultilayeredABP F σ} {A : LayeredABP F σ}
    (hA : A ∈ M.components) : A.numLayers ≤ M.numLayers := by
  rcases M with ⟨cs⟩
  induction cs with
  | nil => simp at hA
  | cons B cs ih =>
    simp only [numLayers, List.foldr_cons]
    rcases List.mem_cons.mp hA with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

theorem numLayers_le_iff {M : MultilayeredABP F σ} {d : ℕ} (hd : 2 ≤ d) :
    M.numLayers ≤ d ↔ ∀ A ∈ M.components, A.numLayers ≤ d := by
  constructor
  · intro h A hA; exact le_trans (numLayers_le_of_mem hA) h
  · intro h
    rcases M with ⟨cs⟩
    induction cs with
    | nil => simpa [numLayers] using hd
    | cons B cs ih =>
      simp only [numLayers, List.foldr_cons]
      exact max_le (h B (List.mem_cons_self ..)) (ih fun A hA => h A (List.mem_cons_of_mem _ hA))

@[simp]
theorem toMvPolynomial_ofLayered (A : LayeredABP F σ) :
    (ofLayered A).toMvPolynomial = A.toMvPolynomial := by
  simp [ofLayered, toMvPolynomial]

@[simp]
theorem numLayers_ofLayered (A : LayeredABP F σ) :
    (ofLayered A).numLayers = A.numLayers := by
  simp [ofLayered, numLayers, A.two_le_numLayers]

@[simp]
theorem size_ofLayered (A : LayeredABP F σ) :
    (ofLayered A).size = A.size := by
  have h2 := A.two_le_size
  simp only [ofLayered, size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

theorem hasDegLe_ofLayered {A : LayeredABP F σ} {Δ : ℕ} (hΔ : A.HasDegLe Δ) :
    (ofLayered A).HasDegLe Δ := by
  intro B hB
  simp only [ofLayered, List.mem_singleton] at hB
  simpa [hB] using hΔ

@[simp]
theorem toMvPolynomial_add (M₁ M₂ : MultilayeredABP F σ) :
    (M₁.add M₂).toMvPolynomial = M₁.toMvPolynomial + M₂.toMvPolynomial := by
  simp [add, toMvPolynomial]

@[simp]
theorem numLayers_add (M₁ M₂ : MultilayeredABP F σ) :
    (M₁.add M₂).numLayers = max M₁.numLayers M₂.numLayers := by
  apply le_antisymm
  · rw [numLayers_le_iff (le_trans M₁.two_le_numLayers (le_max_left _ _))]
    intro A hA
    rcases List.mem_append.mp hA with h1 | h2
    · exact le_trans (numLayers_le_of_mem h1) (le_max_left _ _)
    · exact le_trans (numLayers_le_of_mem h2) (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [numLayers_le_iff (M₁.add M₂).two_le_numLayers]
      intro A hA
      exact numLayers_le_of_mem (List.mem_append_left _ hA)
    · rw [numLayers_le_iff (M₁.add M₂).two_le_numLayers]
      intro A hA
      exact numLayers_le_of_mem (List.mem_append_right _ hA)

theorem size_add (M₁ M₂ : MultilayeredABP F σ) :
    (M₁.add M₂).size + 2 = M₁.size + M₂.size := by
  simp only [add, size, List.map_append, List.sum_append]
  omega

theorem hasDegLe_add {M₁ M₂ : MultilayeredABP F σ} {Δ : ℕ}
    (h1 : M₁.HasDegLe Δ) (h2 : M₂.HasDegLe Δ) : (M₁.add M₂).HasDegLe Δ := by
  intro A hA
  rcases List.mem_append.mp hA with hA1 | hA2
  · exact h1 A hA1
  · exact h2 A hA2

end Basic

end MultilayeredABP

end Papers.lipics_ccc_2020_2
