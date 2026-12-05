module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumaira Hafeez, Rashid Farooq, "On energy
   ordering of vertex-disjoint bicyclic sidigraphs", arXiv:2004.04032 (v1),
   https://arxiv.org/abs/2004.04032. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Quiver.StronglyConnectedComponent

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.Extension.Linear

/-!
# Signed Digraphs, Spectral Energy, Strong-Component Additivity, and Directed Cycle Energies

This module formalizes the foundational definitions and spectral results from Sections 1 and 2 of
Hafeez and Farooq (`arXiv:2004.04032v1`):

1. **Signed digraphs (`Sidigraph V`) and spectral energy**:
   directed graphs `digraph : Digraph V` equipped with arc signs `sign : V → V → ℤˣ` (`±1`),
   signed adjacency matrices `Sidigraph.adjMatrix : Matrix V V ℝ`, complex characteristic-root
   energy `matrixEnergy` / `Sidigraph.energy` (`∑ |Re(ρ)|`), negation invariance, and
   isomorphism invariance.
2. **Strong-component additivity (Lemma 2.1, Pirzada–Bhat)**:
   block-triangular factorization of `charpoly` across any topological linear extension of
   `@Quiver.StronglyConnectedComponent V ⟨S.digraph.AdjHom⟩`, yielding
   `Sidigraph.energy_eq_sum_scc`: `S.energy = ∑ Q : S.SCC, (S.induce Q.carrier).energy`.
3. **Signed directed cycle characteristic polynomials and closed-form energy formulas**:
   gauge-equivalence (diagonal `ℤˣ` similarity) reducing any signed directed `n`-cycle (`2 ≤ n`)
   to the canonical companion-cycle matrix `stdCycleMatrix n σ` with characteristic polynomial
   `X ^ n - C (σ : ℝ)` (`σ ∈ {1, -1}`), together with complete closed-form evaluations of
   `posCycleEnergy n` (`E(C_n)`) and `negCycleEnergy n` (`E(\boldsymbol{C}_n)`) via trigonometric
   telescoping.

## Main declarations

* `Papers.arxiv_2004_04032.Sidigraph`, `Papers.arxiv_2004_04032.Sidigraph.adjMatrix`,
  `Papers.arxiv_2004_04032.Sidigraph.energy`, `Papers.arxiv_2004_04032.Sidigraph.induce`,
  `Papers.arxiv_2004_04032.Sidigraph.Iso`, `Papers.arxiv_2004_04032.Sidigraph.negate`.
* `Papers.arxiv_2004_04032.matrixEnergy`, `Papers.arxiv_2004_04032.matrixEnergy_nonneg`,
  `Papers.arxiv_2004_04032.matrixEnergy_neg`,
  `Papers.arxiv_2004_04032.matrixEnergy_of_blockTriangular`,
  `Papers.arxiv_2004_04032.Sidigraph.energy_eq_sum_scc`.
* `Papers.arxiv_2004_04032.cycleDigraph`, `Papers.arxiv_2004_04032.stdCycleMatrix`,
  `Papers.arxiv_2004_04032.charpoly_stdCycleMatrix`,
  `Papers.arxiv_2004_04032.posCycleEnergy`, `Papers.arxiv_2004_04032.negCycleEnergy`,
  `Papers.arxiv_2004_04032.cycleEnergy`,
  `Papers.arxiv_2004_04032.energy_eq_cycleEnergy_of_iso_cycleDigraph`.

## Source correspondence

* `main.tex` (Sections 1–2, `arXiv:2004.04032v1`):
  - Section 1 definitions (`a_{ij}`, `E(S)`): `Sidigraph`, `Sidigraph.adjMatrix`, `matrixEnergy`,
    `Sidigraph.energy`.
  - Lemma 2.1 (Pirzada–Bhat): `Sidigraph.energy_eq_sum_scc`.
  - Equations (2.1)–(2.2): `posCycleEnergy`, `negCycleEnergy`,
    `cycleEnergy`, `energy_eq_cycleEnergy_of_iso_cycleDigraph`.

## Formalization notes

None in the definitions, Lemma 2.1, or Equations (2.1)–(2.2).
-/

@[expose] public section

open scoped Matrix Polynomial Real

namespace Papers.arxiv_2004_04032

/-! ### Signed Digraphs and Spectral Energy -/

/-- A signed digraph (sidigraph) on vertex type `V`, consisting of an underlying directed graph
`digraph` and an arc sign map `sign : V → V → ℤˣ` (`±1`). -/
@[ext]
structure Sidigraph (V : Type*) where
  /-- The underlying unsigned directed graph. -/
  digraph : Digraph V
  /-- The sign (`+1` or `-1`) assigned to each ordered vertex pair `(u, v)`. -/
  sign : V → V → ℤˣ

namespace Sidigraph

section Basic
variable {V W : Type*}

/-- The signed adjacency matrix `A(S)` of a sidigraph `S` over `ℝ`. -/
noncomputable def adjMatrix (S : Sidigraph V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun u v ↦ if S.digraph.Adj u v then ((S.sign u v : ℤ) : ℝ) else 0

/-- Definitional unfolding of `Sidigraph.adjMatrix`. -/
lemma adjMatrix_def (S : Sidigraph V) :
    S.adjMatrix = by
      classical
      exact Matrix.of fun u v ↦ if S.digraph.Adj u v then ((S.sign u v : ℤ) : ℝ) else 0 :=
  rfl

/-- Entry of `S.adjMatrix` when `S.digraph.Adj u v` holds. -/
@[simp]
theorem adjMatrix_apply_of_adj (S : Sidigraph V) {u v : V} (h : S.digraph.Adj u v) :
    S.adjMatrix u v = ((S.sign u v : ℤ) : ℝ) := by
  classical
  simp [adjMatrix, h]

/-- Entry of `S.adjMatrix` when `¬ S.digraph.Adj u v`. -/
@[simp]
theorem adjMatrix_apply_of_not_adj (S : Sidigraph V) {u v : V} (h : ¬ S.digraph.Adj u v) :
    S.adjMatrix u v = 0 := by
  classical
  simp [adjMatrix, h]

/-- Induced sub-sidigraph of `S` on a vertex subset `U : Set V`. -/
def induce (S : Sidigraph V) (U : Set V) : Sidigraph U where
  digraph := S.digraph.induce U
  sign u v := S.sign u.1 v.1

/-- Definitional unfolding of `Sidigraph.induce`. -/
lemma induce_def (S : Sidigraph V) (U : Set V) :
    S.induce U = ⟨S.digraph.induce U, fun u v ↦ S.sign u.1 v.1⟩ :=
  rfl

/-- Adjacency in `S.induce U` agrees with `S.digraph.Adj` on underlying vertices. -/
@[simp, grind =]
theorem induce_adj (S : Sidigraph V) (U : Set V) (u v : U) :
    (S.induce U).digraph.Adj u v ↔ S.digraph.Adj u.1 v.1 :=
  Digraph.induce_adj

/-- Sign negation `S ↦ -S` reversing the sign of every arc while preserving `digraph`. -/
def negate (S : Sidigraph V) : Sidigraph V where
  digraph := S.digraph
  sign u v := - S.sign u v

/-- Definitional unfolding of `Sidigraph.negate`. -/
lemma negate_def (S : Sidigraph V) :
    S.negate = ⟨S.digraph, fun u v ↦ - S.sign u v⟩ :=
  rfl

/-- Negating all signs negates the signed adjacency matrix `S.adjMatrix`. -/
@[simp]
theorem adjMatrix_negate (S : Sidigraph V) : S.negate.adjMatrix = - S.adjMatrix := by
  classical
  ext u v
  by_cases h : S.digraph.Adj u v
  · simp [negate, h]
  · simp [negate, h]

/-- A sign-preserving isomorphism between two sidigraphs `S₁` and `S₂`. -/
structure Iso (S₁ : Sidigraph V) (S₂ : Sidigraph W) where
  /-- The underlying vertex bijection. -/
  toEquiv : V ≃ W
  /-- Preservation and reflection of directed adjacency. -/
  map_adj_iff' : ∀ u v : V, S₂.digraph.Adj (toEquiv u) (toEquiv v) ↔ S₁.digraph.Adj u v
  /-- Agreement of arc signs on corresponding arcs. -/
  map_sign' : ∀ u v : V, S₁.digraph.Adj u v → S₂.sign (toEquiv u) (toEquiv v) = S₁.sign u v

/-- Inverse of a sidigraph isomorphism. -/
def Iso.symm {S₁ : Sidigraph V} {S₂ : Sidigraph W} (φ : S₁.Iso S₂) : S₂.Iso S₁ where
  toEquiv := φ.toEquiv.symm
  map_adj_iff' u v := by
    simpa only [Equiv.apply_symm_apply] using (φ.map_adj_iff' (φ.toEquiv.symm u)
      (φ.toEquiv.symm v)).symm
  map_sign' u v huv := by
    have huv' : S₁.digraph.Adj (φ.toEquiv.symm u) (φ.toEquiv.symm v) :=
      (φ.map_adj_iff' _ _).mp (by simpa using huv)
    have hs := φ.map_sign' (φ.toEquiv.symm u) (φ.toEquiv.symm v) huv'
    simpa using hs.symm

/-- Reindexing `S₂.adjMatrix` along a sidigraph isomorphism `φ : S₁.Iso S₂` recovers
`S₁.adjMatrix`. -/
theorem Iso.submatrix_adjMatrix {S₁ : Sidigraph V} {S₂ : Sidigraph W} (φ : S₁.Iso S₂) :
    S₂.adjMatrix.submatrix φ.toEquiv φ.toEquiv = S₁.adjMatrix := by
  ext u v
  simp only [Matrix.submatrix_apply]
  by_cases huv : S₁.digraph.Adj u v
  · have h2 : S₂.digraph.Adj (φ.toEquiv u) (φ.toEquiv v) := (φ.map_adj_iff' u v).mpr huv
    rw [S₂.adjMatrix_apply_of_adj h2, S₁.adjMatrix_apply_of_adj huv, φ.map_sign' u v huv]
  · have h2 : ¬ S₂.digraph.Adj (φ.toEquiv u) (φ.toEquiv v) := by
      simpa [φ.map_adj_iff' u v] using huv
    rw [S₂.adjMatrix_apply_of_not_adj h2, S₁.adjMatrix_apply_of_not_adj huv]

end Basic

end Sidigraph

/-- Complex-root real-part energy `∑ |Re(ρ)|` of a square real matrix `A`, summing over the
complex roots of `A.charpoly.map Complex.ofRealHom` counted with algebraic multiplicity. -/
noncomputable def matrixEnergy {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : ℝ :=
  ((A.charpoly.map Complex.ofRealHom).roots.map fun z : ℂ ↦ |z.re|).sum

/-- Definitional unfolding of `matrixEnergy`. -/
lemma matrixEnergy_def {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    matrixEnergy A =
      ((A.charpoly.map Complex.ofRealHom).roots.map fun z : ℂ ↦ |z.re|).sum :=
  rfl

/-- `matrixEnergy` is always nonnegative. -/
theorem matrixEnergy_nonneg {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    0 ≤ matrixEnergy A :=
  Multiset.sum_nonneg fun _ hx ↦ by
    obtain ⟨_, -, rfl⟩ := Multiset.mem_map.mp hx
    exact abs_nonneg _

/-- Equal characteristic polynomials yield equal `matrixEnergy`. -/
theorem matrixEnergy_eq_of_charpoly_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (h : A.charpoly = B.charpoly) :
    matrixEnergy A = matrixEnergy B := by
  simp only [matrixEnergy_def, h]

/-- `matrixEnergy` of the zero matrix is `0`. -/
@[simp]
theorem matrixEnergy_zero {V : Type*} [Fintype V] [DecidableEq V] :
    matrixEnergy (0 : Matrix V V ℝ) = 0 := by
  simp [matrixEnergy_def, Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul]

/-- `matrixEnergy` on an empty index type is `0`. -/
theorem matrixEnergy_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (A : Matrix V V ℝ) : matrixEnergy A = 0 := by
  simp [matrixEnergy_def]

/-- Principal reindexing along a bijection preserves `matrixEnergy`. -/
theorem matrixEnergy_reindex {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (A : Matrix V V ℝ) :
    matrixEnergy (Matrix.reindex e e A) = matrixEnergy A :=
  matrixEnergy_eq_of_charpoly_eq (Matrix.charpoly_reindex e A)

/-- Submatrix conjugation along a bijection preserves `matrixEnergy`. -/
theorem matrixEnergy_submatrix_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : W ≃ V) (A : Matrix V V ℝ) :
    matrixEnergy (A.submatrix e e) = matrixEnergy A := by
  have h : A.submatrix e e = Matrix.reindex e.symm e.symm A := rfl
  rw [h, matrixEnergy_reindex]

/-- Characteristic-polynomial roots of `X - C (-r)` versus `comp (-X)`. -/
private lemma prod_X_sub_C_neg_eq (rs : Multiset ℂ) :
    (rs.map fun r ↦ Polynomial.X - Polynomial.C (-r)).prod =
      Polynomial.C ((-1 : ℂ) ^ rs.card) *
        ((rs.map fun r ↦ Polynomial.X - Polynomial.C r).prod.comp (-Polynomial.X)) := by
  induction rs using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ,
      Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, ih]
    have hca : Polynomial.C (-1 : ℂ) * (Polynomial.X - Polynomial.C (-a)) =
        (-Polynomial.X - Polynomial.C a) := by
      simp only [map_neg, map_one]
      ring
    rw [← hca]
    simp only [map_mul, map_neg, map_one]
    ring

private lemma charpoly_neg_eq {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    ((-A).charpoly).map Complex.ofRealHom =
      Polynomial.C ((-1 : ℂ) ^ Fintype.card V) *
        ((A.charpoly.map Complex.ofRealHom).comp (-Polynomial.X)) := by
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  set B : Matrix V V ℂ := A.map Complex.ofRealHom
  have hnegB : (-A).map Complex.ofRealHom = -B := by
    refine Matrix.ext fun i j ↦ ?_
    simp [B]
  rw [hnegB]
  let f : ℂ[X] →+* ℂ[X] := Polynomial.compRingHom (-Polynomial.X)
  have hf_charm : (-B).charmatrix = -(B.charmatrix.map f) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [f, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      ring
    · simp [f, hij]
  rw [Matrix.charpoly, hf_charm, Matrix.det_neg,
    show (-1 : ℂ[X]) ^ Fintype.card V = Polynomial.C ((-1 : ℂ) ^ Fintype.card V) by
      simp only [map_pow, map_neg, map_one]]
  have hdet : (B.charmatrix.map f).det = f B.charmatrix.det := (RingHom.map_det f B.charmatrix).symm
  rw [hdet]
  rfl

/-- Negating a real matrix preserves `matrixEnergy`. -/
theorem matrixEnergy_neg {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    matrixEnergy (-A) = matrixEnergy A := by
  classical
  set p : ℂ[X] := A.charpoly.map Complex.ofRealHom
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hp_monic : p.Monic := (Matrix.charpoly_monic A).map Complex.ofRealHom
  have hcard : p.roots.card = Fintype.card V := by
    rw [← hp_splits.natDegree_eq_card_roots]
    change (A.charpoly.map Complex.ofRealHom).natDegree = Fintype.card V
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective,
      Matrix.charpoly_natDegree_eq_dim]
  have hp_prod : p = (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
    hp_splits.eq_prod_roots_of_monic hp_monic
  have hcomp : p.comp (-Polynomial.X) =
      (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.comp (-Polynomial.X) :=
    congrArg (·.comp (-Polynomial.X)) hp_prod
  have hq : ((-A).charpoly).map Complex.ofRealHom =
      (p.roots.map fun r ↦ Polynomial.X - Polynomial.C (-r)).prod := by
    rw [charpoly_neg_eq, prod_X_sub_C_neg_eq, hcard]
    change Polynomial.C ((-1 : ℂ) ^ Fintype.card V) * (p.comp (-Polynomial.X)) = _
    rw [hcomp]
  have hmap_neg : (p.roots.map fun r ↦ Polynomial.X - Polynomial.C (-r)) =
      (p.roots.map Neg.neg).map fun r ↦ Polynomial.X - Polynomial.C r :=
    (Multiset.map_map (fun r : ℂ ↦ Polynomial.X - Polynomial.C r) Neg.neg p.roots).symm
  have hroots : ((-A).charpoly.map Complex.ofRealHom).roots = p.roots.map Neg.neg := by
    rw [hq, hmap_neg, Polynomial.roots_multiset_prod_X_sub_C]
  simp only [matrixEnergy_def, hroots, Multiset.map_map, Function.comp_apply,
    Complex.neg_re, abs_neg]
  rfl

/-- `matrixEnergy` of a product of nonzero polynomials in `ℂ[X]` equals the sum of their
root real-part absolute sums. -/
private lemma sum_abs_re_roots_map_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ a ∈ s, f a ≠ 0) :
    (((∏ a ∈ s, f a).map Complex.ofRealHom).roots.map fun z : ℂ ↦ |z.re|).sum =
      ∑ a ∈ s, (((f a).map Complex.ofRealHom).roots.map fun z : ℂ ↦ |z.re|).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∀ b ∈ s, f b ≠ 0 := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hprod_ne : ∏ b ∈ s, f b ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
    have hca : (f a).map Complex.ofRealHom ≠ 0 :=
      (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr ha_ne
    have hcs : (∏ b ∈ s, f b).map Complex.ofRealHom ≠ 0 :=
      (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hprod_ne
    rw [Finset.prod_insert has, Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hca hcs),
      Multiset.map_add, Multiset.sum_add, Finset.sum_insert has, ih hs_ne]

/-- Block-triangular additivity of `matrixEnergy`: if `M.BlockTriangular b`, then
`matrixEnergy M` is the sum of `matrixEnergy` over the diagonal square blocks `M.toSquareBlock b a`
for `a ∈ Finset.univ.image b`. -/
theorem matrixEnergy_of_blockTriangular {V α : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder α] {M : Matrix V V ℝ} {b : V → α}
    (hM : M.BlockTriangular b) :
    matrixEnergy M = ∑ a ∈ Finset.univ.image b, matrixEnergy (M.toSquareBlock b a) := by
  rw [matrixEnergy_def, hM.charpoly]
  exact sum_abs_re_roots_map_prod _ _ fun a _ ↦ (Matrix.charpoly_monic _).ne_zero

private lemma matrixEnergy_decEq_congr {V : Type*} [Fintype V] (d₁ d₂ : DecidableEq V)
    (A : Matrix V V ℝ) :
    @matrixEnergy V ‹_› d₁ A = @matrixEnergy V ‹_› d₂ A := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim d₁ d₂
  rfl

/-- The spectral energy `E(S) = ∑ |Re(ρ)|` of a finite sidigraph `S`. -/
noncomputable def Sidigraph.energy {V : Type*} [Fintype V] (S : Sidigraph V) : ℝ :=
  @matrixEnergy V _ (Classical.decEq V) S.adjMatrix

/-- Equivalence between `S.energy` and `matrixEnergy S.adjMatrix` for any `[DecidableEq V]`. -/
theorem Sidigraph.energy_eq_matrixEnergy {V : Type*} [Fintype V] [inst : DecidableEq V]
    (S : Sidigraph V) : S.energy = matrixEnergy S.adjMatrix :=
  matrixEnergy_decEq_congr (Classical.decEq V) inst S.adjMatrix

/-- `S.energy` is always nonnegative. -/
theorem Sidigraph.energy_nonneg {V : Type*} [Fintype V] (S : Sidigraph V) : 0 ≤ S.energy := by
  classical
  rw [S.energy_eq_matrixEnergy]
  exact matrixEnergy_nonneg S.adjMatrix

/-- Every loopless sidigraph on a subsingleton vertex type has energy `0`. -/
theorem Sidigraph.energy_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (S : Sidigraph V) (hloop : ∀ v : V, ¬ S.digraph.Adj v v) : S.energy = 0 := by
  classical
  have hzero : S.adjMatrix = 0 := by
    ext u v
    rw [Subsingleton.elim v u]
    simp [hloop u]
  rw [S.energy_eq_matrixEnergy, hzero, matrixEnergy_zero]

/-- Negating all arc signs preserves the energy of a sidigraph. -/
@[simp]
theorem Sidigraph.energy_negate {V : Type*} [Fintype V] (S : Sidigraph V) :
    S.negate.energy = S.energy := by
  classical
  rw [S.negate.energy_eq_matrixEnergy, S.energy_eq_matrixEnergy, S.adjMatrix_negate,
    matrixEnergy_neg]

/-- Sidigraph isomorphisms preserve spectral energy. -/
theorem Sidigraph.Iso.energy_eq {V W : Type*} [Fintype V] [Fintype W]
    {S₁ : Sidigraph V} {S₂ : Sidigraph W} (φ : S₁.Iso S₂) : S₁.energy = S₂.energy := by
  classical
  rw [S₁.energy_eq_matrixEnergy, S₂.energy_eq_matrixEnergy, ← φ.submatrix_adjMatrix,
    matrixEnergy_submatrix_equiv]

/-! ### Lemma 2.1 (Pirzada–Bhat): Strong-Component Additivity -/

section StrongComponents

/-- The strongly connected components of a sidigraph `S` (as quiver SCCs of `S.digraph.AdjHom`). -/
abbrev Sidigraph.SCC {V : Type*} (S : Sidigraph V) : Type _ :=
  @Quiver.StronglyConnectedComponent V ⟨S.digraph.AdjHom⟩

/-- Quotient map sending each vertex `v : V` to its strong component `S.toSCC v`. -/
def Sidigraph.toSCC {V : Type*} (S : Sidigraph V) (v : V) : S.SCC :=
  @Quiver.StronglyConnectedComponent.mk V ⟨S.digraph.AdjHom⟩ v

/-- Vertex set (carrier) of a strong component `Q : S.SCC`. -/
def Sidigraph.SCC.carrier {V : Type*} {S : Sidigraph V} (Q : S.SCC) : Set V :=
  {v | S.toSCC v = Q}

@[simp]
theorem Sidigraph.SCC.mem_carrier {V : Type*} {S : Sidigraph V} {Q : S.SCC} {v : V} :
    v ∈ Q.carrier ↔ S.toSCC v = Q :=
  Iff.rfl

/-- Each strong component carrier of a finite sidigraph is finite. -/
instance Sidigraph.SCC.instFintypeCarrier {V : Type*} {S : Sidigraph V} (Q : S.SCC)
    [Fintype V] [DecidableEq S.SCC] : Fintype Q.carrier :=
  Subtype.fintype fun v ↦ S.toSCC v = Q

private lemma toSCC_le_toSCC_of_adj {V : Type*} {S : Sidigraph V} {u v : V}
    (h : S.digraph.Adj u v) :
    @LE.le S.SCC (@Quiver.StronglyConnectedComponent.instPartialOrder V ⟨S.digraph.AdjHom⟩).toLE
      (S.toSCC u) (S.toSCC v) := by
  let _ : Quiver V := ⟨S.digraph.AdjHom⟩
  exact Quiver.StronglyConnectedComponent.mk_le_mk.mpr ⟨Quiver.Path.nil.cons ⟨h⟩⟩

private structure SCCWrap {V : Type*} (S : Sidigraph V) where
  val : S.SCC

private lemma energy_eq_sum_scc_of_lin {V : Type*} [Fintype V] (S : Sidigraph V)
    [Fintype S.SCC] [DecidableEq S.SCC] [LinearOrder (SCCWrap S)]
    (hord : ∀ u v : V, S.digraph.Adj u v → (⟨S.toSCC u⟩ : SCCWrap S) ≤ ⟨S.toSCC v⟩) :
    S.energy = ∑ Q : S.SCC, (S.induce Q.carrier).energy := by
  let _ : Quiver V := ⟨S.digraph.AdjHom⟩
  let b : V → SCCWrap S := fun v ↦ ⟨S.toSCC v⟩
  have hbt : S.adjMatrix.BlockTriangular b := by
    intro u v hlt
    by_contra hne
    have hadj : S.digraph.Adj u v := by
      by_contra hnot
      exact hne (S.adjMatrix_apply_of_not_adj hnot)
    exact not_le_of_gt hlt (hord u v hadj)
  classical
  have hblock := matrixEnergy_of_blockTriangular hbt
  rw [← S.energy_eq_matrixEnergy] at hblock
  rw [hblock]
  have heq : ∑ a ∈ Finset.univ.image b, matrixEnergy (S.adjMatrix.toSquareBlock b a) =
      ∑ Q : S.SCC, matrixEnergy (S.adjMatrix.toSquareBlock b ⟨Q⟩) := by
    refine (Finset.sum_bij (fun (Q : S.SCC) _ ↦ (⟨Q⟩ : SCCWrap S))
      (fun Q _ ↦ ?_) (fun Q₁ _ Q₂ _ h ↦ congrArg SCCWrap.val h)
      (fun a ha ↦ ?_) (fun _ _ ↦ rfl)).symm
    · obtain ⟨v, rfl⟩ := Quiver.StronglyConnectedComponent.mk_surjective Q
      exact Finset.mem_image_of_mem b (Finset.mem_univ v)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨S.toSCC v, Finset.mem_univ _, rfl⟩
  rw [heq]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  let e : Q.carrier ≃ {v // b v = ⟨Q⟩} :=
    { toFun := fun x ↦ ⟨x.1, congrArg SCCWrap.mk x.2⟩
      invFun := fun x ↦ ⟨x.1, congrArg SCCWrap.val x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmat : (S.adjMatrix.toSquareBlock b ⟨Q⟩).submatrix e e = (S.induce Q.carrier).adjMatrix := by
    refine Matrix.ext fun i j ↦ ?_
    change S.adjMatrix i.1 j.1 = (S.induce Q.carrier).adjMatrix i j
    by_cases hij : S.digraph.Adj i.1 j.1
    · have hij' : (S.induce Q.carrier).digraph.Adj i j := (S.induce_adj Q.carrier i j).mpr hij
      rw [S.adjMatrix_apply_of_adj hij, (S.induce Q.carrier).adjMatrix_apply_of_adj hij']
      rfl
    · have hij' : ¬ (S.induce Q.carrier).digraph.Adj i j :=
        fun h ↦ hij ((S.induce_adj Q.carrier i j).mp h)
      rw [S.adjMatrix_apply_of_not_adj hij, (S.induce Q.carrier).adjMatrix_apply_of_not_adj hij']
  rw [← matrixEnergy_submatrix_equiv e, hmat, ← (S.induce Q.carrier).energy_eq_matrixEnergy]

/-- The spectral energy of any finite sidigraph `S` equals the sum of the energies of its strong
components. -/
theorem Sidigraph.energy_eq_sum_scc {V : Type*} [Fintype V] (S : Sidigraph V) [Fintype S.SCC]
    [DecidableEq S.SCC] :
    S.energy = ∑ Q : S.SCC, (S.induce Q.carrier).energy := by
  classical
  let _ : Quiver V := ⟨S.digraph.AdjHom⟩
  let po : PartialOrder S.SCC := Quiver.StronglyConnectedComponent.instPartialOrder
  have hr : IsPartialOrder S.SCC po.le :=
    { refl := po.le_refl, trans := po.le_trans, antisymm := po.le_antisymm }
  obtain ⟨s, hs, hrs⟩ := @extend_partialOrder S.SCC po.le hr
  let lin : LinearOrder (SCCWrap S) :=
    { le := fun a b ↦ s a.val b.val
      lt := fun a b ↦ s a.val b.val ∧ ¬ s b.val a.val
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_refl := fun a ↦ hs.1.1.1.1 a.val
      le_trans := fun a b c ↦ hs.1.1.2.1 a.val b.val c.val
      le_antisymm := fun a b h1 h2 ↦ by
        rcases a with ⟨a⟩; rcases b with ⟨b⟩; exact congrArg SCCWrap.mk (hs.1.2.1 a b h1 h2)
      le_total := fun a b ↦ hs.2.1 a.val b.val
      toDecidableLE := Classical.decRel fun a b : SCCWrap S ↦ s a.val b.val }
  exact @energy_eq_sum_scc_of_lin V _ S _ _ lin
    fun u v h ↦ hrs _ _ (toSCC_le_toSCC_of_adj h)

end StrongComponents

/-! ### Signed Directed Cycles and Characteristic Polynomials -/

section CycleCharpoly

/-- The canonical directed `n`-cycle `0 → 1 → ⋯ → n - 1 → 0` on `Fin n`. -/
def cycleDigraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := (i.val + 1) % n = j.val

/-- Definitional unfolding of `cycleDigraph`. -/
lemma cycleDigraph_def (n : ℕ) :
    cycleDigraph n = ⟨fun i j ↦ (i.val + 1) % n = j.val⟩ :=
  rfl

/-- Adjacency characterization for `cycleDigraph`. -/
@[simp, grind =]
theorem cycleDigraph_adj (n : ℕ) (i j : Fin n) :
    (cycleDigraph n).Adj i j ↔ (i.val + 1) % n = j.val :=
  Iff.rfl

/-- For `2 ≤ n`, `cycleDigraph n` is loopless. -/
theorem cycleDigraph_loopless {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ¬ (cycleDigraph n).Adj i i := by
  rw [cycleDigraph_adj]
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi]
    omega
  · have hlast : i.val + 1 = n := by omega
    rw [hlast, Nat.mod_self]
    omega

/-- The standard signed directed cycle matrix of order `n` and total cycle sign `σ : ℤˣ`,
having `+1` on `i → i + 1` for `i < n - 1` and `σ` on `(n - 1) → 0`. -/
noncomputable def stdCycleMatrix (n : ℕ) (σ : ℤˣ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (i.val + 1) % n = j.val then
      if i.val + 1 = n then ((σ : ℤ) : ℝ) else 1
    else 0

private def cycleShift (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  invFun j := ⟨(j.val + (n - 1)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  left_inv i := by
    ext
    have hi := i.isLt
    have hn : 1 ≤ n := by omega
    calc ((i.val + 1) % n + (n - 1)) % n
        = ((i.val + 1) + (n - 1)) % n := by simp [Nat.add_mod]
      _ = (i.val + n) % n := by congr 1; omega
      _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv j := by
    ext
    have hj := j.isLt
    have hn : 1 ≤ n := by omega
    calc ((j.val + (n - 1)) % n + 1) % n
        = ((j.val + (n - 1)) + 1) % n := by simp [Nat.add_mod]
      _ = (j.val + n) % n := by congr 1; omega
      _ = j.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma cycleShift_apply_val (n : ℕ) (i : Fin n) :
    (cycleShift n i).val = (i.val + 1) % n :=
  rfl

private lemma cycleShift_pow_zero_val {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (((cycleShift n) ^ k) ⟨0, hn⟩).val = k % n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cycleShift_apply_val, ih]
    simp [Nat.add_mod]

private lemma cycleShift_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    cycleShift n i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [cycleShift_apply_val] at hv
  exact cycleDigraph_loopless hn i hv

private lemma isCycle_cycleShift {n : ℕ} (hn : 2 ≤ n) :
    (cycleShift n).IsCycle := by
  have hpos : 0 < n := by omega
  refine ⟨⟨0, hpos⟩, cycleShift_ne_self hn ⟨0, hpos⟩, fun x _ ↦ ?_⟩
  refine ⟨x.val, ?_⟩
  ext
  rw [zpow_natCast, cycleShift_pow_zero_val hpos x.val, Nat.mod_eq_of_lt x.isLt]

private lemma support_cycleShift {n : ℕ} (hn : 2 ≤ n) :
    (cycleShift n).support = Finset.univ := by
  ext x
  simp [Equiv.Perm.mem_support, cycleShift_ne_self hn x]

private lemma sign_cycleShift {n : ℕ} (hn : 2 ≤ n) :
    Equiv.Perm.sign (cycleShift n) = -((-1 : ℤˣ) ^ n) := by
  rw [(isCycle_cycleShift hn).sign, support_cycleShift hn, Finset.card_univ, Fintype.card_fin]

private lemma perm_eq_one_or_cycleShift {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin n))
    (hτ : ∀ i : Fin n, τ i = i ∨ τ i = cycleShift n i) :
    τ = 1 ∨ τ = cycleShift n := by
  by_cases hone : τ = 1
  · exact .inl hone
  · right
    have hstep : ∀ i : Fin n, τ i = i → τ (cycleShift n i) = cycleShift n i := by
      intro i hi
      let j := τ⁻¹ (cycleShift n i)
      have hj : τ j = cycleShift n i := Equiv.apply_symm_apply τ _
      rcases hτ j with hj_fix | hj_shift
      · have hji : j = cycleShift n i := hj_fix.symm.trans hj
        exact hji ▸ hj_fix
      · have heq : j = i := (cycleShift n).injective (hj_shift.symm.trans hj)
        rw [heq, hi] at hj
        exact absurd hj.symm (cycleShift_ne_self hn i)
    have hpow : ∀ i : Fin n, τ i = i →
        ∀ k : ℕ, τ ((cycleShift n ^ k) i) = (cycleShift n ^ k) i := by
      intro i hi k
      induction k with
      | zero => simpa using hi
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hstep _ ih
    have hnofix : ∀ i : Fin n, τ i ≠ i := by
      intro i hi
      apply hone
      refine Equiv.Perm.ext fun x ↦ ?_
      have hreach : ∃ k : ℕ, (cycleShift n ^ k) i = x := by
        let k := (x.val + (n - i.val)) % n
        refine ⟨k, ?_⟩
        have hpow_val : ∀ m : ℕ, ((cycleShift n ^ m) i).val = (i.val + m) % n := by
          intro m
          induction m with
          | zero => simp [Nat.mod_eq_of_lt i.isLt]
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply, cycleShift_apply_val, ihm, Nat.mod_add_mod,
              add_assoc]
        ext
        rw [hpow_val k]
        have hi_lt := i.isLt
        have hx_lt := x.isLt
        calc (i.val + (x.val + (n - i.val)) % n) % n
            = (i.val + (x.val + (n - i.val))) % n := by simp [Nat.add_mod]
          _ = (x.val + n) % n := by congr 1; omega
          _ = x.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]
      obtain ⟨k, rfl⟩ := hreach
      rw [hpow i hi k, Equiv.Perm.one_apply]
    exact Equiv.Perm.ext fun i ↦ (hτ i).resolve_left (hnofix i)

/-- **Characteristic polynomial of `stdCycleMatrix n σ`**: `X ^ n - C (σ : ℝ)` for `2 ≤ n`. -/
theorem charpoly_stdCycleMatrix {n : ℕ} (hn : 2 ≤ n) (σ : ℤˣ) :
    (stdCycleMatrix n σ).charpoly = Polynomial.X ^ n - Polynomial.C ((σ : ℤ) : ℝ) := by
  classical
  rw [Matrix.charpoly, Matrix.det_apply']
  have hterm : ∀ τ : Equiv.Perm (Fin n),
      τ ≠ 1 → τ ≠ (cycleShift n)⁻¹ →
        (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℝ[X]) *
          ∏ i : Fin n, (stdCycleMatrix n σ).charmatrix (τ i) i = 0 := by
    intro τ h1 hs
    have h1' : τ⁻¹ ≠ 1 := fun h ↦ h1 (inv_eq_one.mp h)
    have hs' : τ⁻¹ ≠ cycleShift n := fun h ↦ hs (by rw [← h, inv_inv])
    have hnot : ¬ ∀ j : Fin n, τ⁻¹ j = j ∨ τ⁻¹ j = cycleShift n j := fun hall ↦
      (perm_eq_one_or_cycleShift hn τ⁻¹ hall).elim h1' hs'
    push Not at hnot
    obtain ⟨j, hj1, hj2⟩ := hnot
    let i : Fin n := τ⁻¹ j
    have hij : τ i = j := Equiv.apply_symm_apply τ j
    have hne_self : τ i ≠ i := by rw [hij]; exact hj1.symm
    have hj2' : i ≠ cycleShift n (τ i) := by rw [hij]; exact hj2
    have hne_mod : ((τ i).val + 1) % n ≠ i.val := by
      intro heq
      apply hj2'
      ext
      exact heq.symm
    have hzero : (stdCycleMatrix n σ).charmatrix (τ i) i = 0 := by
      simp [hne_self, stdCycleMatrix, hne_mod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
  have hone_ne : (1 : Equiv.Perm (Fin n)) ≠ (cycleShift n)⁻¹ := by
    intro h
    have hpos : 0 < n := by omega
    have h' : (1 : Equiv.Perm (Fin n)) = cycleShift n := by
      rw [← inv_one, h, inv_inv]
    have hv := congrFun (congrArg DFunLike.coe h') ⟨0, hpos⟩
    exact cycleShift_ne_self hn ⟨0, hpos⟩ hv.symm
  rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin n)) (cycleShift n)⁻¹ hone_ne
    (fun τ _ h ↦ hterm τ h.1 h.2)
    (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hprod_one :
      ∏ i : Fin n, (stdCycleMatrix n σ).charmatrix ((1 : Equiv.Perm (Fin n)) i) i =
        Polynomial.X ^ n := by
    have hfactor : ∀ i : Fin n, (stdCycleMatrix n σ).charmatrix i i = Polynomial.X := by
      intro i
      have hne : (i.val + 1) % n ≠ i.val := fun heq ↦ cycleDigraph_loopless hn i heq
      simp [stdCycleMatrix, hne]
    simp only [Equiv.Perm.one_apply, hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_shift :
      ∏ i : Fin n, (stdCycleMatrix n σ).charmatrix ((cycleShift n)⁻¹ i) i =
        (-1 : ℝ[X]) ^ n * Polynomial.C ((σ : ℤ) : ℝ) := by
    have hreindex :
        ∏ i : Fin n, (stdCycleMatrix n σ).charmatrix ((cycleShift n)⁻¹ i) i =
          ∏ j : Fin n, (stdCycleMatrix n σ).charmatrix j (cycleShift n j) := by
      refine Fintype.prod_equiv (cycleShift n)⁻¹ _ _ fun j ↦ ?_
      change (stdCycleMatrix n σ).charmatrix ((cycleShift n)⁻¹ j) j =
        (stdCycleMatrix n σ).charmatrix ((cycleShift n)⁻¹ j)
          ((cycleShift n * (cycleShift n)⁻¹) j)
      simp
    rw [hreindex]
    let lastIdx : Fin n := ⟨n - 1, by omega⟩
    have hfactor_last :
        (stdCycleMatrix n σ).charmatrix lastIdx (cycleShift n lastIdx) =
          -Polynomial.C ((σ : ℤ) : ℝ) := by
      have hne : lastIdx ≠ cycleShift n lastIdx := (cycleShift_ne_self hn lastIdx).symm
      have hlast : lastIdx.val + 1 = n := by simp [lastIdx]; omega
      have hzero : (cycleShift n lastIdx).val = 0 := by
        rw [cycleShift_apply_val, hlast, Nat.mod_self]
      simp [hne, stdCycleMatrix, hzero, hlast]
    have hfactor_other : ∀ i ∈ Finset.univ.erase lastIdx,
        (stdCycleMatrix n σ).charmatrix i (cycleShift n i) = -1 := by
      intro i hi
      have hine : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
      have hne : i ≠ cycleShift n i := (cycleShift_ne_self hn i).symm
      have hmod : (i.val + 1) % n = (cycleShift n i).val := rfl
      have hnotlast : i.val + 1 ≠ n := by
        intro h
        apply hine
        ext
        simp [lastIdx]
        omega
      simp [hne, stdCycleMatrix, hmod, hnotlast]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx), hfactor_last,
      Finset.prod_congr rfl hfactor_other, Finset.prod_const, Finset.card_erase_of_mem
        (Finset.mem_univ lastIdx), Finset.card_univ, Fintype.card_fin]
    have hn_eq : n = (n - 1) + 1 := by omega
    nth_rw 2 [hn_eq]
    rw [pow_succ]
    ring
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, hprod_one,
    Equiv.Perm.sign_inv, sign_cycleShift hn, hprod_shift]
  have hsign_cast : (((-((-1 : ℤˣ) ^ n) : ℤˣ) : ℤ) : ℝ[X]) = -((-1 : ℝ[X]) ^ n) := by
    push_cast
    rfl
  rw [hsign_cast]
  have hsq : (-1 : ℝ[X]) ^ n * (-1 : ℝ[X]) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc Polynomial.X ^ n + -((-1 : ℝ[X]) ^ n) * ((-1 : ℝ[X]) ^ n * Polynomial.C ((σ : ℤ) : ℝ))
      = Polynomial.X ^ n - ((-1 : ℝ[X]) ^ n * (-1 : ℝ[X]) ^ n) * Polynomial.C ((σ : ℤ) : ℝ) := by
        ring
    _ = Polynomial.X ^ n - Polynomial.C ((σ : ℤ) : ℝ) := by rw [hsq, one_mul]

/-- Diagonal `ℤˣ`-conjugation preserves characteristic polynomials. -/
private lemma charpoly_diagonal_units_conj {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℤˣ) (A : Matrix V V ℝ) :
    (Matrix.diagonal (fun v ↦ ((d v : ℤ) : ℝ)) * A *
      Matrix.diagonal (fun v ↦ ((d v : ℤ) : ℝ))).charpoly = A.charpoly := by
  let D : Matrix V V ℝ := Matrix.diagonal (fun v ↦ ((d v : ℤ) : ℝ))
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hsq : (d i : ℤ) * (d i : ℤ) = 1 := by
        rcases Int.units_eq_one_or (d i) with h | h <;> simp [h]
      exact_mod_cast hsq
    · rfl
  have hinv : D⁻¹ = D := Matrix.inv_eq_right_inv hDD
  have hcomm := Matrix.charpoly_mul_comm D (A * D⁻¹)
  rw [← Matrix.mul_assoc, hinv, Matrix.mul_assoc A D D, hDD, Matrix.mul_one] at hcomm
  exact hcomm

/-- Any sidigraph on `Fin n` (`2 ≤ n`) whose underlying digraph is `cycleDigraph n` has
characteristic polynomial `X ^ n - C (σ : ℝ)`, where `σ` is the product of arc signs around the
cycle. -/
theorem charpoly_cycleSidigraph {n : ℕ} (hn : 2 ≤ n) (S : Sidigraph (Fin n))
    (hd : S.digraph = cycleDigraph n) :
    S.adjMatrix.charpoly =
      Polynomial.X ^ n -
        Polynomial.C (((∏ i : Fin n,
          S.sign i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : ℤˣ) : ℤ) : ℝ) := by
  classical
  let σ : ℤˣ := ∏ i : Fin n, S.sign i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let d : Fin n → ℤˣ := fun k ↦
    ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k.val),
      S.sign i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hconj : Matrix.diagonal (fun v ↦ ((d v : ℤ) : ℝ)) * S.adjMatrix *
      Matrix.diagonal (fun v ↦ ((d v : ℤ) : ℝ)) = stdCycleMatrix n σ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    by_cases hadj : (cycleDigraph n).Adj i j
    · have hadjS : S.digraph.Adj i j := hd ▸ hadj
      rw [S.adjMatrix_apply_of_adj hadjS]
      have hmod : (i.val + 1) % n = j.val := hadj
      have hj_eq : j = ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by ext; exact hmod.symm
      simp only [stdCycleMatrix, Matrix.of_apply, hmod, ↓reduceIte]
      by_cases hlast : i.val + 1 = n
      · have hj0 : j.val = 0 := by rw [← hmod, hlast, Nat.mod_self]
        have hd_j : d j = 1 := by
          have hempty : Finset.univ.filter (fun x : Fin n ↦ x.val < j.val) = ∅ := by
            ext x
            simp [hj0]
          dsimp only [d]
          rw [hempty, Finset.prod_empty]
        have hflt : Finset.univ.filter (fun x : Fin n ↦ x.val < i.val) =
            Finset.univ.erase i := by
          ext x
          have hle : x.val ≤ i.val := Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq x.isLt hlast.symm)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            Fin.ext_iff, Nat.lt_iff_le_and_ne, hle, and_true]
        have hprod : d i * S.sign i j = σ := by
          rw [hj_eq]
          simp only [d, hflt]
          rw [mul_comm, Finset.mul_prod_erase Finset.univ
            (fun x : Fin n ↦ S.sign x ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
            (Finset.mem_univ i)]
        simp only [hlast, ↓reduceIte, hd_j, Units.val_one, Int.cast_one, mul_one]
        exact_mod_cast congrArg (fun u : ℤˣ ↦ (u : ℤ)) hprod
      · have hj_lt : i.val + 1 < n := by omega
        have hj_val : j.val = i.val + 1 := by rw [← hmod, Nat.mod_eq_of_lt hj_lt]
        have hflt : Finset.univ.filter (fun x : Fin n ↦ x.val < j.val) =
            insert i (Finset.univ.filter (fun x : Fin n ↦ x.val < i.val)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : i ∉ Finset.univ.filter (fun x : Fin n ↦ x.val < i.val) := by simp
        have hdj : d j = S.sign i j * d i := by
          dsimp only [d]
          rw [hflt, Finset.prod_insert hnotmem, hj_eq]
        have hprod : d i * S.sign i j * d j = 1 := by
          rw [hdj]
          have hsq1 : d i * d i = 1 := by
            rcases Int.units_eq_one_or (d i) with h | h <;> simp [h]
          have hsq2 : S.sign i j * S.sign i j = 1 := by
            rcases Int.units_eq_one_or (S.sign i j) with h | h <;> simp [h]
          rw [mul_assoc (d i) (S.sign i j), ← mul_assoc (S.sign i j) (S.sign i j) (d i),
            hsq2, one_mul, hsq1]
        simp only [hlast, ↓reduceIte]
        have hcast : (((d i * S.sign i j * d j : ℤˣ) : ℤ) : ℝ) = 1 := by rw [hprod]; simp
        simpa only [Units.val_mul, Int.cast_mul] using hcast
    · have hnotS : ¬ S.digraph.Adj i j := hd ▸ hadj
      have hmod : ¬ (i.val + 1) % n = j.val := hadj
      rw [S.adjMatrix_apply_of_not_adj hnotS]
      simp [stdCycleMatrix, hmod]
  rw [← charpoly_diagonal_units_conj d S.adjMatrix, hconj, charpoly_stdCycleMatrix hn σ]

end CycleCharpoly

/-! ### Equations (2.1) and (2.2): Closed-Form Cycle Energy Formulas -/

section CycleEnergyFormulas

/-- Closed-form energy of a positive directed cycle `C_n` (`2 ≤ n`). -/
noncomputable def posCycleEnergy (n : ℕ) : ℝ :=
  if n % 4 = 0 then 2 * Real.cot (Real.pi / n)
  else if n % 4 = 2 then 2 / Real.sin (Real.pi / n)
  else 1 / Real.sin (Real.pi / (2 * n))

/-- Closed-form energy of a negative directed cycle `\boldsymbol{C}_n` (`2 ≤ n`). -/
noncomputable def negCycleEnergy (n : ℕ) : ℝ :=
  if n % 4 = 0 then 2 / Real.sin (Real.pi / n)
  else if n % 4 = 2 then 2 * Real.cot (Real.pi / n)
  else 1 / Real.sin (Real.pi / (2 * n))

/-- Energy of a directed `n`-cycle of sign `σ : ℤˣ` (`1` for positive, `-1` for negative). -/
noncomputable def cycleEnergy (n : ℕ) (σ : ℤˣ) : ℝ :=
  if σ = 1 then posCycleEnergy n else negCycleEnergy n

/-- Definitional unfolding of `posCycleEnergy`. -/
lemma posCycleEnergy_def (n : ℕ) :
    posCycleEnergy n =
      if n % 4 = 0 then 2 * Real.cot (Real.pi / n)
      else if n % 4 = 2 then 2 / Real.sin (Real.pi / n)
      else 1 / Real.sin (Real.pi / (2 * n)) := rfl
/-- Definitional unfolding of `negCycleEnergy`. -/
lemma negCycleEnergy_def (n : ℕ) :
    negCycleEnergy n =
      if n % 4 = 0 then 2 / Real.sin (Real.pi / n)
      else if n % 4 = 2 then 2 * Real.cot (Real.pi / n)
      else 1 / Real.sin (Real.pi / (2 * n)) := rfl
/-- Definitional unfolding of `cycleEnergy`. -/
lemma cycleEnergy_def (n : ℕ) (σ : ℤˣ) :
    cycleEnergy n σ = if σ = 1 then posCycleEnergy n else negCycleEnergy n := rfl
@[simp] theorem cycleEnergy_one (n : ℕ) : cycleEnergy n 1 = posCycleEnergy n := rfl
@[simp] theorem cycleEnergy_neg_one (n : ℕ) : cycleEnergy n (-1) = negCycleEnergy n := by
  simp [cycleEnergy_def]
/-- Negative and positive directed cycles of odd order have equal energy. -/
theorem negCycleEnergy_eq_posCycleEnergy_of_odd {n : ℕ} (hn : n % 2 = 1) :
    negCycleEnergy n = posCycleEnergy n := by
  have h0 : n % 4 ≠ 0 := by omega
  have h2 : n % 4 ≠ 2 := by omega
  simp [negCycleEnergy_def, posCycleEnergy_def, h0, h2]
/-- Closed form `2 cot(π / n)` for `posCycleEnergy n` when `n ≡ 0 (mod 4)`. -/
theorem posCycleEnergy_eq_cot_of_mod_four_eq_zero {n : ℕ} (h : n % 4 = 0) :
    posCycleEnergy n = 2 * Real.cot (Real.pi / n) := by simp [posCycleEnergy_def, h]
/-- Closed form `2 csc(π / n)` for `posCycleEnergy n` when `n ≡ 2 (mod 4)`. -/
theorem posCycleEnergy_eq_csc_of_mod_four_eq_two {n : ℕ} (h : n % 4 = 2) :
    posCycleEnergy n = 2 / Real.sin (Real.pi / n) := by simp [posCycleEnergy_def, h]
/-- Closed form `csc(π / (2n))` for `posCycleEnergy n` when `n` is odd. -/
theorem posCycleEnergy_eq_csc_of_odd {n : ℕ} (h : n % 2 = 1) :
    posCycleEnergy n = 1 / Real.sin (Real.pi / (2 * n)) := by
  have h0 : n % 4 ≠ 0 := by omega
  have h2 : n % 4 ≠ 2 := by omega
  simp [posCycleEnergy_def, h0, h2]
/-- Closed form `2 csc(π / n)` for `negCycleEnergy n` when `n ≡ 0 (mod 4)`. -/
theorem negCycleEnergy_eq_csc_of_mod_four_eq_zero {n : ℕ} (h : n % 4 = 0) :
    negCycleEnergy n = 2 / Real.sin (Real.pi / n) := by simp [negCycleEnergy_def, h]
/-- Closed form `2 cot(π / n)` for `negCycleEnergy n` when `n ≡ 2 (mod 4)`. -/
theorem negCycleEnergy_eq_cot_of_mod_four_eq_two {n : ℕ} (h : n % 4 = 2) :
    negCycleEnergy n = 2 * Real.cot (Real.pi / n) := by simp [negCycleEnergy_def, h]
/-- Closed form `csc(π / (2n))` for `negCycleEnergy n` when `n` is odd. -/
theorem negCycleEnergy_eq_csc_of_odd {n : ℕ} (h : n % 2 = 1) :
    negCycleEnergy n = 1 / Real.sin (Real.pi / (2 * n)) := by
  rw [negCycleEnergy_eq_posCycleEnergy_of_odd h, posCycleEnergy_eq_csc_of_odd h]
@[simp] theorem posCycleEnergy_two : posCycleEnergy 2 = 2 := by
  rw [posCycleEnergy_eq_csc_of_mod_four_eq_two (by decide)]; norm_num
@[simp] theorem negCycleEnergy_two : negCycleEnergy 2 = 0 := by
  rw [negCycleEnergy_eq_cot_of_mod_four_eq_two (by decide)]; norm_num [Real.cot_eq_cos_div_sin]
@[simp] theorem posCycleEnergy_three : posCycleEnergy 3 = 2 := by
  rw [posCycleEnergy_eq_csc_of_odd (by decide)]
  rw [show Real.pi / (2 * (3 : ℕ)) = Real.pi / 6 by push_cast; ring, Real.sin_pi_div_six]; norm_num
@[simp] theorem negCycleEnergy_three : negCycleEnergy 3 = 2 := by
  rw [negCycleEnergy_eq_posCycleEnergy_of_odd (by decide), posCycleEnergy_three]
@[simp] theorem posCycleEnergy_four : posCycleEnergy 4 = 2 := by
  rw [posCycleEnergy_eq_cot_of_mod_four_eq_zero (by decide)]; norm_num [Real.cot_eq_cos_div_sin]
@[simp] theorem negCycleEnergy_four : negCycleEnergy 4 = 2 * √2 := by
  rw [negCycleEnergy_eq_csc_of_mod_four_eq_zero (by decide)]
  rw [show Real.pi / (4 : ℕ) = Real.pi / 4 by push_cast; ring, Real.sin_pi_div_four]
  have hsq : √2 ≠ 0 := by positivity
  calc 2 / (√2 / 2) = 2 * ((√2) ^ 2 / √2) := by rw [Real.sq_sqrt (by norm_num)]; ring
    _ = 2 * √2 := by field_simp [hsq]

private lemma two_mul_sin_mul_sum_cos (θ₀ δ : ℝ) {a b : ℕ} (hab : a ≤ b) :
    2 * Real.sin δ * (∑ k ∈ Finset.Ico a b, Real.cos (θ₀ + 2 * (k : ℝ) * δ)) =
      Real.sin (θ₀ + (2 * (b : ℝ) - 1) * δ) - Real.sin (θ₀ + (2 * (a : ℝ) - 1) * δ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hle ih =>
    rw [Finset.sum_Ico_succ_top hle, mul_add, ih]
    have hstep : 2 * Real.sin δ * Real.cos (θ₀ + 2 * (b : ℝ) * δ) =
        Real.sin (θ₀ + (2 * ((b + 1 : ℕ) : ℝ) - 1) * δ) -
          Real.sin (θ₀ + (2 * (b : ℝ) - 1) * δ) := by
      have ha : θ₀ + (2 * ((b + 1 : ℕ) : ℝ) - 1) * δ = (θ₀ + 2 * (b : ℝ) * δ) + δ := by
        push_cast; ring
      have hs : θ₀ + (2 * (b : ℝ) - 1) * δ = (θ₀ + 2 * (b : ℝ) * δ) - δ := by ring
      rw [ha, hs, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma sum_abs_cos_three_blocks (θ₀ δ : ℝ) {m₁ m₂ n : ℕ} (hm1 : m₁ ≤ m₂) (hm2 : m₂ ≤ n)
    (h1_nn : ∀ k ∈ Finset.Ico 0 m₁, 0 ≤ θ₀ + 2 * (k : ℝ) * δ)
    (h1_hi : ∀ k ∈ Finset.Ico 0 m₁, θ₀ + 2 * (k : ℝ) * δ ≤ Real.pi / 2)
    (h2_lo : ∀ k ∈ Finset.Ico m₁ m₂, Real.pi / 2 ≤ θ₀ + 2 * (k : ℝ) * δ)
    (h2_hi : ∀ k ∈ Finset.Ico m₁ m₂, θ₀ + 2 * (k : ℝ) * δ ≤ 3 * Real.pi / 2)
    (h3_lo : ∀ k ∈ Finset.Ico m₂ n, 3 * Real.pi / 2 ≤ θ₀ + 2 * (k : ℝ) * δ)
    (h3_hi : ∀ k ∈ Finset.Ico m₂ n, θ₀ + 2 * (k : ℝ) * δ ≤ 2 * Real.pi) :
    2 * Real.sin δ * (∑ k ∈ Finset.range n, |Real.cos (θ₀ + 2 * (k : ℝ) * δ)|) =
      2 * Real.sin (θ₀ + (2 * (m₁ : ℝ) - 1) * δ) -
        Real.sin (θ₀ - δ) -
        2 * Real.sin (θ₀ + (2 * (m₂ : ℝ) - 1) * δ) +
        Real.sin (θ₀ + (2 * (n : ℝ) - 1) * δ) := by
  have hsplit : ∑ k ∈ Finset.range n, |Real.cos (θ₀ + 2 * (k : ℝ) * δ)| =
      (∑ k ∈ Finset.Ico 0 m₁, |Real.cos (θ₀ + 2 * (k : ℝ) * δ)|) +
      (∑ k ∈ Finset.Ico m₁ m₂, |Real.cos (θ₀ + 2 * (k : ℝ) * δ)|) +
      (∑ k ∈ Finset.Ico m₂ n, |Real.cos (θ₀ + 2 * (k : ℝ) * δ)|) := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le m₁) (hm1.trans hm2),
      ← Finset.sum_Ico_consecutive _ hm1 hm2, add_assoc]
  have s1 : ∑ k ∈ Finset.Ico 0 m₁, |Real.cos (θ₀ + 2 * (k : ℝ) * δ)| =
      ∑ k ∈ Finset.Ico 0 m₁, Real.cos (θ₀ + 2 * (k : ℝ) * δ) := by
    refine Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [h1_nn k hk, Real.pi_pos], h1_hi k hk⟩)
  have s2 : ∑ k ∈ Finset.Ico m₁ m₂, |Real.cos (θ₀ + 2 * (k : ℝ) * δ)| =
      -∑ k ∈ Finset.Ico m₁ m₂, Real.cos (θ₀ + 2 * (k : ℝ) * δ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦
      abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (h2_lo k hk) (by linarith [h2_hi k hk]))
  have s3 : ∑ k ∈ Finset.Ico m₂ n, |Real.cos (θ₀ + 2 * (k : ℝ) * δ)| =
      ∑ k ∈ Finset.Ico m₂ n, Real.cos (θ₀ + 2 * (k : ℝ) * δ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hcos : 0 ≤ Real.cos (2 * Real.pi - (θ₀ + 2 * (k : ℝ) * δ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [h3_hi k hk, Real.pi_pos], by linarith [h3_lo k hk]⟩
    have hrew : Real.cos (θ₀ + 2 * (k : ℝ) * δ) =
        Real.cos (2 * Real.pi - (θ₀ + 2 * (k : ℝ) * δ)) := (Real.cos_two_pi_sub _).symm
    rw [hrew, abs_of_nonneg hcos]
  rw [hsplit, s1, s2, s3]
  have t1 := two_mul_sin_mul_sum_cos θ₀ δ (Nat.zero_le m₁)
  have t2 := two_mul_sin_mul_sum_cos θ₀ δ hm1
  have t3 := two_mul_sin_mul_sum_cos θ₀ δ hm2
  have ha0 : θ₀ + (2 * ((0 : ℕ) : ℝ) - 1) * δ = θ₀ - δ := by push_cast; ring
  rw [ha0] at t1
  calc 2 * Real.sin δ * ((∑ k ∈ Finset.Ico 0 m₁, Real.cos (θ₀ + 2 * (k : ℝ) * δ)) +
        (-∑ k ∈ Finset.Ico m₁ m₂, Real.cos (θ₀ + 2 * (k : ℝ) * δ)) +
        ∑ k ∈ Finset.Ico m₂ n, Real.cos (θ₀ + 2 * (k : ℝ) * δ))
      = (2 * Real.sin δ * ∑ k ∈ Finset.Ico 0 m₁, Real.cos (θ₀ + 2 * (k : ℝ) * δ)) -
        (2 * Real.sin δ * ∑ k ∈ Finset.Ico m₁ m₂, Real.cos (θ₀ + 2 * (k : ℝ) * δ)) +
        (2 * Real.sin δ * ∑ k ∈ Finset.Ico m₂ n, Real.cos (θ₀ + 2 * (k : ℝ) * δ)) := by ring
    _ = _ := by linarith

private lemma exp_two_pi_div_eq_imp {n a b : ℕ} (hn : 0 < n) (ha : a < n) (hb : b < n)
    (hdiff : Complex.exp (2 * Real.pi * Complex.I * (((a : ℂ) - b) / n)) = 1) : a = b := by
  rw [Complex.exp_eq_one_iff] at hdiff
  obtain ⟨m, hm⟩ := hdiff
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : 2 * Real.pi * Complex.I * (((a : ℂ) - b) / n) =
      2 * Real.pi * Complex.I * (m : ℂ) := by rw [hm, mul_comm]
  have hdiv := mul_left_cancel₀ hpi hmul
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsubZ : (a : ℤ) - b = m * n := by exact_mod_cast (div_eq_iff hn_ne).mp hdiv
  have hlt : -(n : ℤ) < m * n ∧ m * n < n := by rw [← hsubZ]; omega
  have hm0 : m = 0 := by nlinarith
  rw [hm0, zero_mul] at hsubZ
  omega

private lemma roots_X_pow_sub_one {n : ℕ} (hn : 0 < n) :
    ((Polynomial.X ^ n - 1 : ℂ[X]).roots) =
      (Finset.range n).val.map fun k : ℕ ↦
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / n)) := by
  let f : ℕ → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / n))
  have hinj : Set.InjOn f (Finset.range n : Set ℕ) := by
    intro a ha b hb heq
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    refine exp_two_pi_div_eq_imp hn ha hb ?_
    have harg : 2 * Real.pi * Complex.I * (((a : ℂ) - b) / n) =
        2 * Real.pi * Complex.I * ((a : ℂ) / n) - 2 * Real.pi * Complex.I * ((b : ℂ) / n) := by
      ring
    rw [harg, Complex.exp_sub]
    change f a / f b = 1
    rw [heq, div_self (Complex.exp_ne_zero _)]
  have hcard : ((Finset.range n).image f).card = n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hroots : ((Polynomial.X ^ n - 1 : ℂ[X]).roots) = ((Finset.range n).image f).val := by
    refine Polynomial.roots_eq_of_degree_eq_card ?_ ?_
    · intro z hz
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
      simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, sub_eq_zero, ← Complex.exp_nat_mul]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * ((k : ℂ) / n)) =
          (k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hn_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    · rw [hcard, show (1 : ℂ[X]) = Polynomial.C 1 from rfl, Polynomial.degree_X_pow_sub_C hn 1]
  rw [hroots, Finset.image_val_of_injOn hinj]

private lemma roots_X_pow_add_one {n : ℕ} (hn : 0 < n) :
    ((Polynomial.X ^ n + 1 : ℂ[X]).roots) =
      (Finset.range n).val.map fun k : ℕ ↦
        Complex.exp (Real.pi * Complex.I * (((2 * k + 1 : ℕ) : ℂ) / n)) := by
  let f : ℕ → ℂ := fun k ↦ Complex.exp (Real.pi * Complex.I * (((2 * k + 1 : ℕ) : ℂ) / n))
  have hinj : Set.InjOn f (Finset.range n : Set ℕ) := by
    intro a ha b hb heq
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    refine exp_two_pi_div_eq_imp hn ha hb ?_
    have harg : 2 * Real.pi * Complex.I * (((a : ℂ) - b) / n) =
        Real.pi * Complex.I * (((2 * a + 1 : ℕ) : ℂ) / n) -
          Real.pi * Complex.I * (((2 * b + 1 : ℕ) : ℂ) / n) := by push_cast; ring
    rw [harg, Complex.exp_sub]
    change f a / f b = 1
    rw [heq, div_self (Complex.exp_ne_zero _)]
  have hcard : ((Finset.range n).image f).card = n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hroots : ((Polynomial.X ^ n + 1 : ℂ[X]).roots) = ((Finset.range n).image f).val := by
    refine Polynomial.roots_eq_of_degree_eq_card ?_ ?_
    · intro z hz
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
      simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, add_eq_zero_iff_eq_neg, ← Complex.exp_nat_mul]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have harg : (n : ℂ) * (Real.pi * Complex.I * (((2 * k + 1 : ℕ) : ℂ) / n)) =
          Real.pi * Complex.I + (k : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hn_ne]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_mul_I]
    · have hadd : (Polynomial.X ^ n + 1 : ℂ[X]) = Polynomial.X ^ n - Polynomial.C (-1 : ℂ) := by
        simp [sub_neg_eq_add]
      rw [hcard, hadd, Polynomial.degree_X_pow_sub_C hn (-1)]
  rw [hroots, Finset.image_val_of_injOn hinj]

private lemma exp_re_div_eq_cos (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma sin_pi_div_two_add_eq (x : ℝ) : Real.sin (Real.pi / 2 + x) = Real.cos x := by
  rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring

private lemma sin_three_pi_div_two_sub_eq (x : ℝ) :
    Real.sin (3 * Real.pi / 2 - x) = -Real.cos x := by
  have h : 3 * Real.pi / 2 - x = Real.pi + (Real.pi / 2 - x) := by ring
  rw [h, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two_sub]; ring

private lemma sin_three_pi_div_two_add_eq (x : ℝ) :
    Real.sin (3 * Real.pi / 2 + x) = -Real.cos x := by
  have h : 3 * Real.pi / 2 + x = Real.pi + (Real.pi / 2 + x) := by ring
  rw [h, Real.sin_add, Real.sin_pi, Real.cos_pi, sin_pi_div_two_add_eq]; ring

private lemma sin_pi_div_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.sin (Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos) ?_
  rw [div_lt_iff₀ hn_pos]
  nlinarith [Real.pi_pos, show (2 : ℝ) ≤ n by exact_mod_cast hn]

private lemma sin_pi_div_eq_two_mul_half {n : ℕ} (hn : 2 ≤ n) :
    Real.sin (Real.pi / n) =
      2 * Real.sin (Real.pi / (2 * n)) * Real.cos (Real.pi / (2 * n)) ∧
      Real.sin (Real.pi / (2 * n)) ≠ 0 ∧ Real.cos (Real.pi / (2 * n)) ≠ 0 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsin_pos := sin_pi_div_pos hn
  have hdub : Real.sin (Real.pi / n) =
      2 * Real.sin (Real.pi / (2 * n)) * Real.cos (Real.pi / (2 * n)) := by
    have h := Real.sin_two_mul (Real.pi / (2 * n))
    rwa [show 2 * (Real.pi / (2 * (n : ℝ))) = Real.pi / (n : ℝ) by ring] at h
  have hhalf_sin : Real.sin (Real.pi / (2 * n)) ≠ 0 := by
    have hpos1 : 0 < Real.pi / (2 * n) := by positivity [Real.pi_pos]
    have hlt1 : Real.pi / (2 * n) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      exact lt_mul_of_one_lt_right Real.pi_pos (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn])
    exact (Real.sin_pos_of_pos_of_lt_pi hpos1 hlt1).ne'
  have hhalf_cos : Real.cos (Real.pi / (2 * n)) ≠ 0 := by
    intro hc; rw [hc, mul_zero] at hdub; exact hsin_pos.ne' hdub
  exact ⟨hdub, hhalf_sin, hhalf_cos⟩

private lemma pos_arc_le (a n c d : ℝ) (hn : 0 < n) (hd : 0 < d) (h : a * d ≤ c * n) :
    0 + a * (Real.pi / n) ≤ c * Real.pi / d := by
  have hdiv : a / n ≤ c / d := (div_le_div_iff₀ hn hd).mpr h
  calc 0 + a * (Real.pi / n) = (a / n) * Real.pi := by ring
    _ ≤ (c / d) * Real.pi := mul_le_mul_of_nonneg_right hdiv Real.pi_pos.le
    _ = c * Real.pi / d := by ring

private lemma pos_arc_ge (c d a n : ℝ) (hd : 0 < d) (hn : 0 < n) (h : c * n ≤ a * d) :
    c * Real.pi / d ≤ 0 + a * (Real.pi / n) := by
  have hdiv : c / d ≤ a / n := (div_le_div_iff₀ hd hn).mpr h
  calc c * Real.pi / d = (c / d) * Real.pi := by ring
    _ ≤ (a / n) * Real.pi := mul_le_mul_of_nonneg_right hdiv Real.pi_pos.le
    _ = 0 + a * (Real.pi / n) := by ring

private lemma neg_arc_le (k n c d : ℝ) (hn : 0 < n) (hd : 0 < d) (h : (2 * k + 1) * d ≤ c * n) :
    Real.pi / n + 2 * k * (Real.pi / n) ≤ c * Real.pi / d := by
  have heq : Real.pi / n + 2 * k * (Real.pi / n) = (2 * k + 1) * Real.pi / n := by ring
  rw [heq, div_le_div_iff₀ hn hd]; nlinarith [Real.pi_pos]

private lemma neg_arc_ge (c d k n : ℝ) (hd : 0 < d) (hn : 0 < n) (h : c * n ≤ (2 * k + 1) * d) :
    c * Real.pi / d ≤ Real.pi / n + 2 * k * (Real.pi / n) := by
  have heq : Real.pi / n + 2 * k * (Real.pi / n) = (2 * k + 1) * Real.pi / n := by ring
  rw [heq, div_le_div_iff₀ hd hn]; nlinarith [Real.pi_pos]

private lemma odd_csc_finish {n : ℕ} (hn : 2 ≤ n) (S : ℝ)
    (h2sin : 2 * Real.sin (Real.pi / n) * S = 4 * Real.cos (Real.pi / (2 * n))) :
    S = 1 / Real.sin (Real.pi / (2 * n)) := by
  have hsin_pos := sin_pi_div_pos hn
  obtain ⟨hdub, hhalf_sin, hhalf_cos⟩ := sin_pi_div_eq_two_mul_half hn
  refine mul_left_cancel₀ (by linarith : 2 * Real.sin (Real.pi / n) ≠ 0) ?_
  rw [h2sin, hdub, one_div]
  calc 4 * Real.cos (Real.pi / (2 * n))
      = 4 * Real.cos (Real.pi / (2 * n)) *
          (Real.sin (Real.pi / (2 * n)) * (Real.sin (Real.pi / (2 * n)))⁻¹) := by
        rw [mul_inv_cancel₀ hhalf_sin, mul_one]
    _ = 2 * (2 * Real.sin (Real.pi / (2 * n)) * Real.cos (Real.pi / (2 * n))) *
          (Real.sin (Real.pi / (2 * n)))⁻¹ := by ring

private lemma sum_abs_cos_pos_reduce {n m₁ m₂ : ℕ} (hn_pos : (0 : ℝ) < n)
    (hm1 : m₁ ≤ m₂) (hm2 : m₂ ≤ n)
    (h1 : ∀ k, k < m₁ → 2 * k * 2 ≤ n)
    (h2l : ∀ k, m₁ ≤ k → k < m₂ → n ≤ 2 * k * 2)
    (h2h : ∀ k, m₁ ≤ k → k < m₂ → 2 * k * 2 ≤ 3 * n)
    (h3l : ∀ k, m₂ ≤ k → k < n → 3 * n ≤ 2 * k * 2)
    (h3h : ∀ k, m₂ ≤ k → k < n → 2 * k * 1 ≤ 2 * n) :
    2 * Real.sin (Real.pi / n) *
      (∑ k ∈ Finset.range n, |Real.cos (0 + 2 * (k : ℝ) * (Real.pi / n))|) =
      2 * Real.sin (0 + (2 * (m₁ : ℝ) - 1) * (Real.pi / n)) -
        Real.sin (0 - Real.pi / n) -
        2 * Real.sin (0 + (2 * (m₂ : ℝ) - 1) * (Real.pi / n)) +
        Real.sin (0 + (2 * (n : ℝ) - 1) * (Real.pi / n)) := by
  refine sum_abs_cos_three_blocks 0 (Real.pi / n) hm1 hm2
    (fun k _ ↦ by positivity [Real.pi_pos])
    (fun k hk ↦ by
      have hk' := Finset.mem_Ico.mp hk
      simpa using pos_arc_le (2 * k) n 1 2 hn_pos (by norm_num)
        (by rw [one_mul]; exact_mod_cast h1 k hk'.2))
    (fun k hk ↦ by
      have hk' := Finset.mem_Ico.mp hk
      simpa using pos_arc_ge 1 2 (2 * k) n (by norm_num) hn_pos
        (by rw [one_mul]; exact_mod_cast h2l k hk'.1 hk'.2))
    (fun k hk ↦ by
      have hk' := Finset.mem_Ico.mp hk
      exact pos_arc_le (2 * k) n 3 2 hn_pos (by norm_num) (by exact_mod_cast h2h k hk'.1 hk'.2))
    (fun k hk ↦ by
      have hk' := Finset.mem_Ico.mp hk
      exact pos_arc_ge 3 2 (2 * k) n (by norm_num) hn_pos (by exact_mod_cast h3l k hk'.1 hk'.2))
    (fun k hk ↦ by
      have hk' := Finset.mem_Ico.mp hk
      simpa using pos_arc_le (2 * k) n 2 1 hn_pos (by norm_num)
        (by exact_mod_cast h3h k hk'.1 hk'.2))

private lemma sum_abs_cos_neg_reduce {n m₁ m₂ : ℕ} (hn_pos : (0 : ℝ) < n)
    (hm1 : m₁ ≤ m₂) (hm2 : m₂ ≤ n)
    (h1 : ∀ k, k < m₁ → (2 * k + 1) * 2 ≤ n)
    (h2l : ∀ k, m₁ ≤ k → k < m₂ → n ≤ (2 * k + 1) * 2)
    (h2h : ∀ k, m₁ ≤ k → k < m₂ → (2 * k + 1) * 2 ≤ 3 * n)
    (h3l : ∀ k, m₂ ≤ k → k < n → 3 * n ≤ (2 * k + 1) * 2)
    (h3h : ∀ k, m₂ ≤ k → k < n → (2 * k + 1) * 1 ≤ 2 * n) :
    2 * Real.sin (Real.pi / n) *
      (∑ k ∈ Finset.range n, |Real.cos (Real.pi / n + 2 * (k : ℝ) * (Real.pi / n))|) =
      2 * Real.sin (Real.pi / n + (2 * (m₁ : ℝ) - 1) * (Real.pi / n)) -
        Real.sin (Real.pi / n - Real.pi / n) -
        2 * Real.sin (Real.pi / n + (2 * (m₂ : ℝ) - 1) * (Real.pi / n)) +
        Real.sin (Real.pi / n + (2 * (n : ℝ) - 1) * (Real.pi / n)) := by
  refine sum_abs_cos_three_blocks (Real.pi / n) (Real.pi / n) hm1 hm2
    (fun k _ ↦ by positivity [Real.pi_pos])
    (fun k hk ↦ by
      have hk' := Finset.mem_Ico.mp hk
      simpa using neg_arc_le k n 1 2 hn_pos (by norm_num)
        (by rw [one_mul]; exact_mod_cast h1 k hk'.2))
    (fun k hk ↦ by
      have hk' := Finset.mem_Ico.mp hk
      simpa using neg_arc_ge 1 2 k n (by norm_num) hn_pos
        (by rw [one_mul]; exact_mod_cast h2l k hk'.1 hk'.2))
    (fun k hk ↦ by
      have hk' := Finset.mem_Ico.mp hk
      exact neg_arc_le k n 3 2 hn_pos (by norm_num) (by exact_mod_cast h2h k hk'.1 hk'.2))
    (fun k hk ↦ by
      have hk' := Finset.mem_Ico.mp hk
      exact neg_arc_ge 3 2 k n (by norm_num) hn_pos (by exact_mod_cast h3l k hk'.1 hk'.2))
    (fun k hk ↦ by
      have hk' := Finset.mem_Ico.mp hk
      simpa using neg_arc_le k n 2 1 hn_pos (by norm_num) (by exact_mod_cast h3h k hk'.1 hk'.2))

private lemma sum_abs_cos_pos_cycle {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Finset.range n, |Real.cos (2 * Real.pi * (k : ℝ) / n)|) = posCycleEnergy n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsin_pos := sin_pi_div_pos hn
  have h2sin_ne : 2 * Real.sin (Real.pi / n) ≠ 0 := by linarith
  have hrew : ∀ k : ℕ, 2 * Real.pi * (k : ℝ) / n = 0 + 2 * (k : ℝ) * (Real.pi / n) := fun _ ↦ by
    ring
  simp_rw [hrew]
  rcases Nat.lt_trichotomy (n % 4) 2 with hlt | h2 | hgt
  · have hmod : n % 4 = 0 ∨ n % 4 = 1 := by omega
    rcases hmod with h0 | h1
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hm := sum_abs_cos_pos_reduce hn_pos (by omega : q ≤ 3 * q) (by omega : 3 * q ≤ 4 * q)
        (fun _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
        (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      have ha0 : (0 : ℝ) - Real.pi / (4 * q : ℕ) = -(Real.pi / (4 * q : ℕ)) := by ring
      have ha1 : (0 : ℝ) + (2 * (q : ℝ) - 1) * (Real.pi / (4 * q : ℕ)) =
          Real.pi / 2 - Real.pi / (4 * q : ℕ) := by push_cast; field_simp [hq_ne]; ring
      have ha2 : (0 : ℝ) + (2 * ((3 * q : ℕ) : ℝ) - 1) * (Real.pi / (4 * q : ℕ)) =
          3 * Real.pi / 2 - Real.pi / (4 * q : ℕ) := by push_cast; field_simp [hq_ne]; ring
      have ha3 : (0 : ℝ) + (2 * ((4 * q : ℕ) : ℝ) - 1) * (Real.pi / (4 * q : ℕ)) =
          2 * Real.pi - Real.pi / (4 * q : ℕ) := by push_cast; field_simp [hq_ne]; ring
      rw [ha0, ha1, ha2, ha3, Real.sin_pi_div_two_sub, Real.sin_neg,
        sin_three_pi_div_two_sub_eq, Real.sin_two_pi_sub] at hm
      rw [posCycleEnergy_eq_cot_of_mod_four_eq_zero h0, Real.cot_eq_cos_div_sin]
      refine mul_left_cancel₀ h2sin_ne ?_
      rw [hm]; field_simp [hsin_pos.ne']; ring
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
      have hodd : (4 * q + 1) % 2 = 1 := by omega
      have hm := sum_abs_cos_pos_reduce hn_pos (by omega : q + 1 ≤ 3 * q + 1)
        (by omega : 3 * q + 1 ≤ 4 * q + 1) (fun _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
        (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      have ha0 : (0 : ℝ) - Real.pi / (4 * q + 1 : ℕ) = -(Real.pi / (4 * q + 1 : ℕ)) := by ring
      have ha1 : (0 : ℝ) + (2 * ((q + 1 : ℕ) : ℝ) - 1) * (Real.pi / (4 * q + 1 : ℕ)) =
          Real.pi / 2 + Real.pi / (2 * (4 * q + 1 : ℕ)) := by
        push_cast; field_simp [hn_pos.ne']; ring
      have ha2 : (0 : ℝ) + (2 * ((3 * q + 1 : ℕ) : ℝ) - 1) * (Real.pi / (4 * q + 1 : ℕ)) =
          3 * Real.pi / 2 - Real.pi / (2 * (4 * q + 1 : ℕ)) := by
        push_cast; field_simp [hn_pos.ne']; ring
      have ha3 : (0 : ℝ) + (2 * ((4 * q + 1 : ℕ) : ℝ) - 1) * (Real.pi / (4 * q + 1 : ℕ)) =
          2 * Real.pi - Real.pi / (4 * q + 1 : ℕ) := by
        push_cast; field_simp [hn_pos.ne']; ring
      rw [ha0, ha1, ha2, ha3, sin_pi_div_two_add_eq, Real.sin_neg,
        sin_three_pi_div_two_sub_eq, Real.sin_two_pi_sub] at hm
      rw [posCycleEnergy_eq_csc_of_odd hodd]
      exact odd_csc_finish hn _ (by linarith)
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
    have hm := sum_abs_cos_pos_reduce hn_pos (by omega : q + 1 ≤ 3 * q + 2)
      (by omega : 3 * q + 2 ≤ 4 * q + 2) (fun _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
    have ha0 : (0 : ℝ) - Real.pi / (4 * q + 2 : ℕ) = -(Real.pi / (4 * q + 2 : ℕ)) := by ring
    have ha1 : (0 : ℝ) + (2 * ((q + 1 : ℕ) : ℝ) - 1) * (Real.pi / (4 * q + 2 : ℕ)) =
        Real.pi / 2 := by push_cast; field_simp [hn_pos.ne']; ring
    have ha2 : (0 : ℝ) + (2 * ((3 * q + 2 : ℕ) : ℝ) - 1) * (Real.pi / (4 * q + 2 : ℕ)) =
        3 * Real.pi / 2 := by push_cast; field_simp [hn_pos.ne']; ring
    have ha3 : (0 : ℝ) + (2 * ((4 * q + 2 : ℕ) : ℝ) - 1) * (Real.pi / (4 * q + 2 : ℕ)) =
        2 * Real.pi - Real.pi / (4 * q + 2 : ℕ) := by push_cast; field_simp [hn_pos.ne']; ring
    rw [ha0, ha1, ha2, ha3, Real.sin_pi_div_two, Real.sin_neg, Real.sin_two_pi_sub] at hm
    have h3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by simpa using sin_three_pi_div_two_sub_eq 0
    rw [h3pi2] at hm
    rw [posCycleEnergy_eq_csc_of_mod_four_eq_two h2]
    refine mul_left_cancel₀ h2sin_ne ?_
    rw [hm]; field_simp [hsin_pos.ne']; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    have hodd : (4 * q + 3) % 2 = 1 := by omega
    have hm := sum_abs_cos_pos_reduce hn_pos (by omega : q + 1 ≤ 3 * q + 3)
      (by omega : 3 * q + 3 ≤ 4 * q + 3) (fun _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
    have ha0 : (0 : ℝ) - Real.pi / (4 * q + 3 : ℕ) = -(Real.pi / (4 * q + 3 : ℕ)) := by ring
    have ha1 : (0 : ℝ) + (2 * ((q + 1 : ℕ) : ℝ) - 1) * (Real.pi / (4 * q + 3 : ℕ)) =
        Real.pi / 2 - Real.pi / (2 * (4 * q + 3 : ℕ)) := by
      push_cast; field_simp [hn_pos.ne']; ring
    have ha2 : (0 : ℝ) + (2 * ((3 * q + 3 : ℕ) : ℝ) - 1) * (Real.pi / (4 * q + 3 : ℕ)) =
        3 * Real.pi / 2 + Real.pi / (2 * (4 * q + 3 : ℕ)) := by
      push_cast; field_simp [hn_pos.ne']; ring
    have ha3 : (0 : ℝ) + (2 * ((4 * q + 3 : ℕ) : ℝ) - 1) * (Real.pi / (4 * q + 3 : ℕ)) =
        2 * Real.pi - Real.pi / (4 * q + 3 : ℕ) := by
      push_cast; field_simp [hn_pos.ne']; ring
    rw [ha0, ha1, ha2, ha3, Real.sin_pi_div_two_sub, Real.sin_neg,
      sin_three_pi_div_two_add_eq, Real.sin_two_pi_sub] at hm
    rw [posCycleEnergy_eq_csc_of_odd hodd]
    exact odd_csc_finish hn _ (by linarith)

private lemma sum_abs_cos_neg_cycle_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    (∑ k ∈ Finset.range n, |Real.cos (Real.pi * ((2 * k + 1 : ℕ) : ℝ) / n)|) =
      negCycleEnergy n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsin_pos := sin_pi_div_pos hn
  have h2sin_ne : 2 * Real.sin (Real.pi / n) ≠ 0 := by linarith
  have hrew : ∀ k : ℕ, Real.pi * ((2 * k + 1 : ℕ) : ℝ) / n =
      Real.pi / n + 2 * (k : ℝ) * (Real.pi / n) := fun k ↦ by push_cast; ring
  simp_rw [hrew]
  have hmod : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases hmod with h0 | h2
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hm := sum_abs_cos_neg_reduce hn_pos (by omega : q ≤ 3 * q) (by omega : 3 * q ≤ 4 * q)
      (fun _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
    have ha0 : Real.pi / (4 * q : ℕ) - Real.pi / (4 * q : ℕ) = 0 := sub_self _
    have ha1 : Real.pi / (4 * q : ℕ) + (2 * (q : ℝ) - 1) * (Real.pi / (4 * q : ℕ)) =
        Real.pi / 2 := by push_cast; field_simp [hq_ne]; ring
    have ha2 : Real.pi / (4 * q : ℕ) + (2 * ((3 * q : ℕ) : ℝ) - 1) * (Real.pi / (4 * q : ℕ)) =
        3 * Real.pi / 2 := by push_cast; field_simp [hq_ne]; ring
    have ha3 : Real.pi / (4 * q : ℕ) + (2 * ((4 * q : ℕ) : ℝ) - 1) * (Real.pi / (4 * q : ℕ)) =
        2 * Real.pi := by push_cast; field_simp [hq_ne]; ring
    rw [ha0, ha1, ha2, ha3, Real.sin_zero, Real.sin_pi_div_two, Real.sin_two_pi] at hm
    have h3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by simpa using sin_three_pi_div_two_sub_eq 0
    rw [h3pi2] at hm
    rw [negCycleEnergy_eq_csc_of_mod_four_eq_zero h0]
    refine mul_left_cancel₀ h2sin_ne ?_
    rw [hm]; field_simp [hsin_pos.ne']; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
    have hm := sum_abs_cos_neg_reduce hn_pos (by omega : q + 1 ≤ 3 * q + 2)
      (by omega : 3 * q + 2 ≤ 4 * q + 2) (fun _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
    have ha0 : Real.pi / (4 * q + 2 : ℕ) - Real.pi / (4 * q + 2 : ℕ) = 0 := sub_self _
    have ha1 : Real.pi / (4 * q + 2 : ℕ) +
        (2 * ((q + 1 : ℕ) : ℝ) - 1) * (Real.pi / (4 * q + 2 : ℕ)) =
        Real.pi / 2 + Real.pi / (4 * q + 2 : ℕ) := by push_cast; field_simp [hn_pos.ne']; ring
    have ha2 : Real.pi / (4 * q + 2 : ℕ) +
        (2 * ((3 * q + 2 : ℕ) : ℝ) - 1) * (Real.pi / (4 * q + 2 : ℕ)) =
        3 * Real.pi / 2 + Real.pi / (4 * q + 2 : ℕ) := by push_cast; field_simp [hn_pos.ne']; ring
    have ha3 : Real.pi / (4 * q + 2 : ℕ) +
        (2 * ((4 * q + 2 : ℕ) : ℝ) - 1) * (Real.pi / (4 * q + 2 : ℕ)) =
        2 * Real.pi := by push_cast; field_simp [hn_pos.ne']; ring
    rw [ha0, ha1, ha2, ha3, Real.sin_zero, sin_pi_div_two_add_eq,
      sin_three_pi_div_two_add_eq, Real.sin_two_pi] at hm
    rw [negCycleEnergy_eq_cot_of_mod_four_eq_two h2, Real.cot_eq_cos_div_sin]
    refine mul_left_cancel₀ h2sin_ne ?_
    rw [hm]; field_simp [hsin_pos.ne']; ring

private lemma matrixEnergy_stdCycleMatrix_one {n : ℕ} (hn : 2 ≤ n) :
    matrixEnergy (stdCycleMatrix n 1) = posCycleEnergy n := by
  have hn_pos : 0 < n := by omega
  rw [matrixEnergy_def, charpoly_stdCycleMatrix hn 1]
  have hmap : ((Polynomial.X ^ n - Polynomial.C (((1 : ℤˣ) : ℤ) : ℝ) : ℝ[X]).map
      Complex.ofRealHom) = Polynomial.X ^ n - 1 := by simp
  rw [hmap, roots_X_pow_sub_one hn_pos, Multiset.map_map]
  simp_rw [Function.comp_def, ← Finset.sum_eq_multiset_sum]
  convert sum_abs_cos_pos_cycle hn using 2 with k _
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / n) =
      ((2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, exp_re_div_eq_cos]

/-- Energy of a standard signed cycle matrix `stdCycleMatrix n σ` (`2 ≤ n`, `σ ∈ {1, -1}`) equals
`cycleEnergy n σ`. -/
theorem matrixEnergy_stdCycleMatrix {n : ℕ} (hn : 2 ≤ n) (σ : ℤˣ) :
    matrixEnergy (stdCycleMatrix n σ) = cycleEnergy n σ := by
  have hn_pos : 0 < n := by omega
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [cycleEnergy_one, matrixEnergy_stdCycleMatrix_one hn]
  · by_cases heven : n % 2 = 0
    · rw [cycleEnergy_neg_one, matrixEnergy_def, charpoly_stdCycleMatrix hn (-1)]
      have hmap : ((Polynomial.X ^ n - Polynomial.C (((-1 : ℤˣ) : ℤ) : ℝ) : ℝ[X]).map
          Complex.ofRealHom) = Polynomial.X ^ n + 1 := by simp [sub_neg_eq_add]
      rw [hmap, roots_X_pow_add_one hn_pos, Multiset.map_map]
      simp_rw [Function.comp_def, ← Finset.sum_eq_multiset_sum]
      convert sum_abs_cos_neg_cycle_even hn heven using 2 with k _
      have harg : (Real.pi : ℂ) * Complex.I * (((2 * k + 1 : ℕ) : ℂ) / n) =
          ((Real.pi * ((2 * k + 1 : ℕ) : ℝ) / n : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, exp_re_div_eq_cos]
    · have hodd : n % 2 = 1 := by omega
      rw [cycleEnergy_neg_one, negCycleEnergy_eq_posCycleEnergy_of_odd hodd,
        ← matrixEnergy_neg (stdCycleMatrix n (-1))]
      have hcp : (-stdCycleMatrix n (-1)).charpoly = (stdCycleMatrix n 1).charpoly := by
        apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
        rw [charpoly_neg_eq, charpoly_stdCycleMatrix hn (-1), charpoly_stdCycleMatrix hn 1]
        have hodd' : Odd n := Nat.odd_iff.mpr hodd
        have hmap1 : (Polynomial.X ^ n - Polynomial.C (((-1 : ℤˣ) : ℤ) : ℝ)).map
            Complex.ofRealHom = Polynomial.X ^ n + 1 := by simp [sub_neg_eq_add]
        have hmap2 : (Polynomial.X ^ n - Polynomial.C (((1 : ℤˣ) : ℤ) : ℝ)).map
            Complex.ofRealHom = Polynomial.X ^ n - 1 := by simp
        rw [hmap1, hmap2, Fintype.card_fin, hodd'.neg_one_pow, Polynomial.add_comp,
          Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, hodd'.neg_pow]
        simp only [map_neg, map_one]
        ring
      rw [matrixEnergy_eq_of_charpoly_eq hcp, matrixEnergy_stdCycleMatrix_one hn]

/-- For `2 ≤ n`, `posCycleEnergy n` is nonnegative. -/
theorem posCycleEnergy_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ posCycleEnergy n := by
  rw [← cycleEnergy_one, ← matrixEnergy_stdCycleMatrix hn 1]
  exact matrixEnergy_nonneg _

/-- For `2 ≤ n`, `negCycleEnergy n` is nonnegative. -/
theorem negCycleEnergy_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ negCycleEnergy n := by
  rw [← cycleEnergy_neg_one, ← matrixEnergy_stdCycleMatrix hn (-1)]
  exact matrixEnergy_nonneg _

/-- For `2 ≤ n` and any `σ : ℤˣ`, `cycleEnergy n σ` is nonnegative. -/
theorem cycleEnergy_nonneg {n : ℕ} (hn : 2 ≤ n) (σ : ℤˣ) : 0 ≤ cycleEnergy n σ := by
  rw [← matrixEnergy_stdCycleMatrix hn σ]
  exact matrixEnergy_nonneg _

/-- Energy of any sidigraph on `Fin n` (`2 ≤ n`) whose underlying digraph is `cycleDigraph n`. -/
theorem energy_eq_cycleEnergy_of_eq_cycleDigraph {n : ℕ} (hn : 2 ≤ n) (S : Sidigraph (Fin n))
    (hd : S.digraph = cycleDigraph n) :
    S.energy =
      cycleEnergy n
        (∏ i : Fin n, S.sign i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  let σ : ℤˣ := ∏ i : Fin n, S.sign i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  rw [S.energy_eq_matrixEnergy, matrixEnergy_eq_of_charpoly_eq
    ((charpoly_cycleSidigraph hn S hd).trans (charpoly_stdCycleMatrix hn σ).symm)]
  exact matrixEnergy_stdCycleMatrix hn σ

/-- Energy of any finite sidigraph `S : Sidigraph V` whose underlying digraph is isomorphic to
`cycleDigraph n` (`2 ≤ n`) via `e : V ≃ Fin n`. -/
theorem energy_eq_cycleEnergy_of_iso_cycleDigraph {V : Type*} [Fintype V] {n : ℕ} (hn : 2 ≤ n)
    (S : Sidigraph V) (e : V ≃ Fin n)
    (he : ∀ u v : V, S.digraph.Adj u v ↔ (cycleDigraph n).Adj (e u) (e v)) :
    S.energy =
      cycleEnergy n
        (∏ i : Fin n,
          S.sign (e.symm i) (e.symm ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) := by
  let S' : Sidigraph (Fin n) :=
    { digraph := cycleDigraph n
      sign := fun i j ↦ S.sign (e.symm i) (e.symm j) }
  let φ : S.Iso S' :=
    { toEquiv := e
      map_adj_iff' := fun u v ↦ by simpa [S'] using (he u v).symm
      map_sign' := fun u v _ ↦ by simp [S'] }
  rw [φ.energy_eq]
  exact energy_eq_cycleEnergy_of_eq_cycleDigraph hn S' rfl

end CycleEnergyFormulas

end Papers.arxiv_2004_04032
