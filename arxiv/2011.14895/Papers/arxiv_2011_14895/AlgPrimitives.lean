module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hinz, Sara van de Geer, "Deep ReLU
   Programming", arXiv:2011.14895, https://arxiv.org/abs/2011.14895. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MoorePenroseProjection
public import PaperLib.RingTheory.HilbertBurch.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2011_14895.NetworkAndPatterns
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Positivity

/-!
# Algorithmic Primitives for Deep ReLU Programming

This module formalizes the algorithmic primitives, rank-one pseudoinverse updates, single-neuron
activation flips, and adjacent-region axis updates from Peter Hinz and Sara van de Geer,
*Deep ReLU Programming* (`arXiv:2011.14895`), proved under standard Lean axioms.

## Main declarations

- `ReLUNetwork.subjLinearOut`, `ReLUNetwork.multipleInnerVec`,
  `ReLUNetwork.multipleInnerOriented`, `ReLUNetwork.orientedNormalMatrix`: zero-bias forward pass
  computing inner products with all subjective normal and oriented normal vectors simultaneously.
- `col_mem_colSubspace`, `colSubspace_eq_range_toEuclideanLin`, `IsFullColRank`,
  `IsFullRankLeftPinv`, `leftPinv_unique`, `leftPinv_eq_moorePenroseInverse`: column-space
  characterization (reusing `Matrix.colSubspace`) and uniqueness of the full-column-rank left
  pseudoinverse `(Aᵀ A)⁻¹ Aᵀ`, bridged to `LinearMap.moorePenroseInverse`.
- `project`, `project_eq_starProjection`, `inner_sub_project_nonpos`,
  `ReLUNetwork.projectNormal`, `ReLUNetwork.projectNormal_eq_starProjection`: orthogonal projection
  onto the span of oriented normal vectors using the left pseudoinverse.
- `colSubspace_le_colSubspace_appendCol`, `self_mem_colSubspace_appendCol`, `addPseudorow`,
  `addPseudorow_isFullRankLeftPinv`, `ReLUNetwork.addAxis`,
  `ReLUNetwork.addAxis_isFullRankLeftPinv`: rank-one pseudoinverse update for appending an
  independent column (reusing `Matrix.appendCol`).
- `removeCol`, `removePseudorow`, `removePseudorow_isFullRankLeftPinv`: rank-one pseudoinverse
  update for omitting a column.
- `flipPattern`, `ReLUNetwork.flipPattern_mem_compatiblePatterns`: toggling a single hidden-neuron
  activation and preserving compatibility on zero-argument hyperplanes.
- `updateAxisNewRegionVec`, `updateAxisNewRegionMatrix`,
  `updateAxisNewRegionMatrix_isFullRankLeftPinv`, `ReLUNetwork.updateAxisNewRegion`,
  `ReLUNetwork.updateAxisNewRegion_isFullRankLeftPinv`: single-row inverse update when crossing
  into an adjacent affine region.

## Source correspondence

Formalizes `DRLProgramming.tex`:
- §3.1–§3.3 (`eq:normalvectors`): `ReLUNetwork.gradient` and `ReLUNetwork.orientedNormalVec`
  (in `NetworkAndPatterns.lean`), with `ReLUNetwork.multipleInnerVec`,
  `ReLUNetwork.multipleInnerOriented`, `ReLUNetwork.multipleInnerVec_eq_inner_normalVec`, and
  `ReLUNetwork.multipleInnerOriented_eq_inner_orientedNormalVec`.
- §3.4 (`Project`): `col_mem_colSubspace`, `colSubspace_eq_range_toEuclideanLin`,
  `IsFullColRank`, `IsFullRankLeftPinv`, `leftPinv_unique`, `leftPinv_eq_moorePenroseInverse`,
  `project`, `project_eq_starProjection`, `inner_sub_project_nonpos`, `ReLUNetwork.projectNormal`,
  `ReLUNetwork.projectNormal_eq_starProjection` (reusing `Matrix.colSubspace`).
- §3.5 (`AddPseudorow`, Algorithm 1 `alg:addAxis`): `colSubspace_le_colSubspace_appendCol`,
  `self_mem_colSubspace_appendCol`, `addPseudorow`, `addPseudorow_isFullRankLeftPinv`,
  `ReLUNetwork.addAxis`, `ReLUNetwork.addAxis_isFullRankLeftPinv` (reusing `Matrix.appendCol`).
- §3.6 (`RemovePseudorow`): `removeCol`, `removePseudorow`, `removePseudorow_isFullRankLeftPinv`.
- §3.7 (`Flip`, `eq:flip`): `flipPattern`, `flipPattern_self`, `flipPattern_ne`,
  `flipPattern_flipPattern`, `ReLUNetwork.flipPattern_mem_compatiblePatterns`.
- §3.8 (`UpdateAxisNewRegion`, `eq:additionalAxis`): `updateAxisNewRegionVec`,
  `updateAxisNewRegionMatrix`, `updateAxisNewRegionMatrix_isFullRankLeftPinv`,
  `ReLUNetwork.updateAxisNewRegion`, `ReLUNetwork.updateAxisNewRegion_isFullRankLeftPinv`.
-/

public section

open Matrix

namespace Papers.arxiv_2011_14895

/-! ### Simultaneous Inner Products with Normal Vectors -/

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Zero-bias linearized forward pass of a direction vector `w` through the network under fixed
activation pattern `s`: `u_0 = w`, `u_{l+1} = \mathrm{diag}(s_l) W_l u_l`. -/
def subjLinearOut (f : ReLUNetwork n) (s : ActivationPattern n)
    (w : EuclideanSpace ℝ (Fin (n 0))) : (k : Fin (L + 1)) → Fin (n k) → ℝ :=
  Fin.induction w.ofLp (fun l h ↦ actDiag (s l) *ᵥ (f.weight l *ᵥ h))

/-- At layer `0`, the linearized forward pass returns the input coordinate vector. -/
@[simp] theorem subjLinearOut_zero (f : ReLUNetwork n) (s : ActivationPattern n)
    (w : EuclideanSpace ℝ (Fin (n 0))) :
    f.subjLinearOut s w 0 = w.ofLp :=
  Fin.induction_zero ..

/-- Recursive formula for the linearized forward pass at hidden layer `l.succ`. -/
@[simp] theorem subjLinearOut_succ (f : ReLUNetwork n) (s : ActivationPattern n)
    (w : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) :
    f.subjLinearOut s w l.succ =
      actDiag (s l) *ᵥ (f.weight l *ᵥ f.subjLinearOut s w l.castSucc) :=
  Fin.induction_succ ..

/-- Explicit matrix representation of the zero-bias linearized forward pass. -/
theorem subjLinearOut_eq_mulVec (f : ReLUNetwork n) (s : ActivationPattern n)
    (w : EuclideanSpace ℝ (Fin (n 0))) (k : Fin (L + 1)) :
    f.subjLinearOut s w k = f.subjLayerMatrix s k *ᵥ w.ofLp := by
  induction k using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [subjLinearOut_succ, ih, subjLayerMatrix_succ]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Zero-bias forward pass reading pre-activation entries `(W_l u_{l-1})_j` for all hidden neurons
`(l, j)`, simultaneously computing `⟨w, ṽ_{s,l,j}⟩`. -/
def multipleInnerVec (f : ReLUNetwork n) (s : ActivationPattern n)
    (w : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) : Fin (n l.succ) → ℝ :=
  f.weight l *ᵥ f.subjLinearOut s w l.castSucc

/-- Definitional unfolding lemma for `ReLUNetwork.multipleInnerVec`. -/
theorem multipleInnerVec_def (f : ReLUNetwork n) (s : ActivationPattern n)
    (w : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) :
    f.multipleInnerVec s w l = f.weight l *ᵥ f.subjLinearOut s w l.castSucc := by rfl

/-- The zero-bias forward pass entry `(l, j)` equals the inner product `⟨w, ṽ_{s,l,j}⟩`. -/
theorem multipleInnerVec_eq_inner_normalVec (f : ReLUNetwork n) (s : ActivationPattern n)
    (w : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) (j : Fin (n l.succ)) :
    f.multipleInnerVec s w l j = inner ℝ w (f.normalVec s l j) := by
  rw [multipleInnerVec, subjLinearOut_eq_mulVec, Matrix.mulVec_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.mulVec, dotProduct, star_trivial, f.normalVec_apply]

/-- Oriented simultaneous inner products obtained from `multipleInnerVec` by flipping the sign at
inactive neurons. -/
def multipleInnerOriented (f : ReLUNetwork n) (s : ActivationPattern n)
    (w : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) (j : Fin (n l.succ)) : ℝ :=
  if s l j then f.multipleInnerVec s w l j else -f.multipleInnerVec s w l j

/-- Definitional unfolding lemma for `ReLUNetwork.multipleInnerOriented`. -/
theorem multipleInnerOriented_def (f : ReLUNetwork n) (s : ActivationPattern n)
    (w : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) (j : Fin (n l.succ)) :
    f.multipleInnerOriented s w l j =
      if s l j then f.multipleInnerVec s w l j else -f.multipleInnerVec s w l j := by rfl

/-- The oriented zero-bias forward pass entry `(l, j)` equals `⟨w, ũ_{s,l,j}⟩`. -/
theorem multipleInnerOriented_eq_inner_orientedNormalVec (f : ReLUNetwork n)
    (s : ActivationPattern n) (w : EuclideanSpace ℝ (Fin (n 0)))
    (l : Fin L) (j : Fin (n l.succ)) :
    f.multipleInnerOriented s w l j = inner ℝ w (f.orientedNormalVec s l j) := by
  rw [multipleInnerOriented, f.orientedNormalVec_def]
  cases s l j <;> simp [multipleInnerVec_eq_inner_normalVec]

/-- The matrix whose columns are the oriented normal vectors `ũ_{s,C(k)}` for an indexed family
`C : Fin m → NeuronIdx n` of hidden neurons. -/
def orientedNormalMatrix (f : ReLUNetwork n) (s : ActivationPattern n) {m : ℕ}
    (C : Fin m → NeuronIdx n) : Matrix (Fin (n 0)) (Fin m) ℝ :=
  Matrix.of fun r k ↦ (f.orientedNormalVec s (C k).1 (C k).2).ofLp r

/-- Entrywise formula for `ReLUNetwork.orientedNormalMatrix`. -/
@[simp] theorem orientedNormalMatrix_apply (f : ReLUNetwork n) (s : ActivationPattern n) {m : ℕ}
    (C : Fin m → NeuronIdx n) (r : Fin (n 0)) (k : Fin m) :
    f.orientedNormalMatrix s C r k = (f.orientedNormalVec s (C k).1 (C k).2).ofLp r := by rfl

/-- Multiplying the transpose of `orientedNormalMatrix` by `v` computes the tuple of oriented
inner products via `multipleInnerOriented`. -/
theorem orientedNormalMatrix_transpose_mulVec (f : ReLUNetwork n) (s : ActivationPattern n)
    {m : ℕ} (C : Fin m → NeuronIdx n) (v : EuclideanSpace ℝ (Fin (n 0))) :
    (f.orientedNormalMatrix s C)ᵀ *ᵥ v.ofLp =
      fun k ↦ f.multipleInnerOriented s v (C k).1 (C k).2 := by
  funext k
  rw [f.multipleInnerOriented_eq_inner_orientedNormalVec,
    EuclideanSpace.inner_eq_star_dotProduct]
  rfl

end ReLUNetwork

/-! ### Full-Column-Rank Left Pseudoinverse, Moore–Penrose Bridge, and Projection -/

/-- Every column of `A` belongs to `Matrix.colSubspace A`. -/
theorem col_mem_colSubspace {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ) (j : Fin m) :
    WithLp.toLp 2 (fun i ↦ A i j) ∈ Matrix.colSubspace A := by
  rw [Matrix.mem_colSubspace_iff]
  refine ⟨Pi.single j (1 : ℝ), ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The column space of `A` coincides with the range of `Matrix.toEuclideanLin A`. -/
theorem colSubspace_eq_range_toEuclideanLin {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ) :
    Matrix.colSubspace A = LinearMap.range (Matrix.toEuclideanLin A) := by
  ext v
  rw [Matrix.mem_colSubspace_iff, LinearMap.mem_range]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨WithLp.toLp 2 c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c.ofLp, hc.symm⟩⟩

/-- Matrix product `(P * A) i j` is the inner product of row `i` of `P` with column `j` of `A`. -/
private theorem mul_apply_eq_inner_row_col {n₀ m k : ℕ} (P : Matrix (Fin k) (Fin n₀) ℝ)
    (A : Matrix (Fin n₀) (Fin m) ℝ) (i : Fin k) (j : Fin m) :
    (P * A) i j = inner ℝ (WithLp.toLp 2 (P i)) (WithLp.toLp 2 (fun r ↦ A r j)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
  simp only [star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- A matrix `A ∈ ℝ^{n₀ × m}` has full column rank when its `m` columns are linearly independent
in `EuclideanSpace ℝ (Fin n₀)`. -/
def IsFullColRank {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ) : Prop :=
  LinearIndependent ℝ (fun j : Fin m ↦ WithLp.toLp 2 (fun i ↦ A i j))

/-- Definitional unfolding lemma for `IsFullColRank`. -/
theorem isFullColRank_def {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ) :
    IsFullColRank A ↔ LinearIndependent ℝ (fun j : Fin m ↦ WithLp.toLp 2 (fun i ↦ A i j)) := by
  exact Iff.rfl

/-- Full column rank is equivalent to injectivity of `A.mulVec`. -/
theorem isFullColRank_iff_injective_mulVec {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ) :
    IsFullColRank A ↔ Function.Injective A.mulVec := by
  rw [IsFullColRank, Fintype.linearIndependent_iff]
  constructor
  · intro h c₁ c₂ heq
    have hdiff : A *ᵥ (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    have hsum : ∑ j : Fin m, (c₁ - c₂) j • WithLp.toLp 2 (fun i ↦ A i j) = 0 := by
      ext i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hdiff i
    funext j
    exact sub_eq_zero.mp (h (c₁ - c₂) hsum j)
  · intro hinj c hsum j
    have hmv : A *ᵥ c = A *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      funext i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using
        congrArg (fun v : EuclideanSpace ℝ (Fin n₀) ↦ v.ofLp i) hsum
    exact congrFun (hinj hmv) j

/-- Full column rank is equivalent to injectivity of `Matrix.toEuclideanLin A`. -/
theorem isFullColRank_iff_injective_toEuclideanLin {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ) :
    IsFullColRank A ↔ Function.Injective (Matrix.toEuclideanLin A) := by
  rw [isFullColRank_iff_injective_mulVec]
  constructor
  · intro h x y hxy
    exact WithLp.ofLp_injective 2 (h (congrArg WithLp.ofLp hxy))
  · intro h c₁ c₂ hc
    exact congrArg WithLp.ofLp (h (congrArg (WithLp.toLp 2) hc))

/-- The Gram matrix quadratic form equals the squared Euclidean norm of `A *ᵥ c`. -/
private theorem dotProduct_gram_mulVec {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ)
    (c : Fin m → ℝ) :
    c ⬝ᵥ ((Aᵀ * A) *ᵥ c) = ‖WithLp.toLp 2 (A *ᵥ c)‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq, abs_mul_abs_self, dotProduct]

/-- `A` has full column rank if and only if its Gram matrix `Aᵀ * A` is positive definite. -/
theorem isFullColRank_iff_gram_posDef {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ) :
    IsFullColRank A ↔ (Aᵀ * A).PosDef := by
  rw [isFullColRank_iff_injective_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  have hherm : (Aᵀ * A).IsHermitian := by
    change (Aᵀ * A)ᴴ = Aᵀ * A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  constructor
  · intro hinj
    refine ⟨hherm, fun c hc ↦ ?_⟩
    rw [star_trivial, dotProduct_gram_mulVec]
    have hne : WithLp.toLp 2 (A *ᵥ c) ≠ 0 := fun h0 ↦
      hc (hinj (by rw [Matrix.mulVec_zero]; exact congrArg WithLp.ofLp h0))
    positivity
  · rintro ⟨_, hpos⟩ c₁ c₂ heq
    by_contra hne
    have hlt := hpos (sub_ne_zero.mpr hne)
    rw [star_trivial, dotProduct_gram_mulVec, Matrix.mulVec_sub, heq, sub_self] at hlt
    simp at hlt

/-- `A` has full column rank if and only if its Gram matrix `Aᵀ * A` is invertible (`IsUnit`). -/
theorem isFullColRank_iff_isUnit_gram {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ) :
    IsFullColRank A ↔ IsUnit (Aᵀ * A) := by
  constructor
  · exact fun h ↦ ((isFullColRank_iff_gram_posDef A).mp h).isUnit
  · intro hu
    rw [isFullColRank_iff_injective_mulVec]
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu
    intro c₁ c₂ heq
    exact hinj (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heq])

/-- `A` has full column rank if and only if `det (Aᵀ * A)` is a unit. -/
theorem isFullColRank_iff_isUnit_det_gram {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ) :
    IsFullColRank A ↔ IsUnit (Aᵀ * A).det := by
  rw [isFullColRank_iff_isUnit_gram, Matrix.isUnit_iff_isUnit_det]

/-- `A` has full column rank if and only if `det (Aᵀ * A) ≠ 0`. -/
theorem isFullColRank_iff_det_gram_ne_zero {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ) :
    IsFullColRank A ↔ (Aᵀ * A).det ≠ 0 := by
  rw [isFullColRank_iff_isUnit_det_gram, isUnit_iff_ne_zero]

/-- `P ∈ ℝ^{m × n₀}` is the full-rank left pseudoinverse of `A ∈ ℝ^{n₀ × m}` when `P * A = 1`
and every row of `P` lies in the column space of `A`. -/
def IsFullRankLeftPinv {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin n₀) ℝ) : Prop :=
  P * A = 1 ∧ ∀ i : Fin m, WithLp.toLp 2 (P i) ∈ Matrix.colSubspace A

/-- Definitional unfolding lemma for `IsFullRankLeftPinv`. -/
theorem isFullRankLeftPinv_def {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin n₀) ℝ) :
    IsFullRankLeftPinv A P ↔
      P * A = 1 ∧ ∀ i : Fin m, WithLp.toLp 2 (P i) ∈ Matrix.colSubspace A := by
  exact Iff.rfl

/-- Characterization of `IsFullRankLeftPinv`. -/
@[simp, grind =]
theorem isFullRankLeftPinv_iff {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin n₀) ℝ) :
    IsFullRankLeftPinv A P ↔
      P * A = 1 ∧ ∀ i : Fin m, WithLp.toLp 2 (P i) ∈ Matrix.colSubspace A := by
  exact Iff.rfl

/-- Existence of a full-rank left pseudoinverse implies `A` has full column rank. -/
theorem IsFullRankLeftPinv.isFullColRank {n₀ m : ℕ} {A : Matrix (Fin n₀) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin n₀) ℝ} (hP : IsFullRankLeftPinv A P) : IsFullColRank A := by
  rw [isFullColRank_iff_injective_mulVec]
  intro c₁ c₂ heq
  have h1 : (P * A) *ᵥ c₁ = (P * A) *ᵥ c₂ := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heq]
  simpa [hP.1] using h1

/-- Inner product of row `i` of a full-rank left pseudoinverse `P` with column `j` of `A` equals
the Kronecker delta `δ_{ij}`. -/
theorem IsFullRankLeftPinv.inner_row_col {n₀ m : ℕ} {A : Matrix (Fin n₀) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin n₀) ℝ} (hP : IsFullRankLeftPinv A P) (i j : Fin m) :
    inner ℝ (WithLp.toLp 2 (P i)) (WithLp.toLp 2 (fun r ↦ A r j)) = if i = j then 1 else 0 := by
  rw [← mul_apply_eq_inner_row_col, hP.1, Matrix.one_apply]

/-- Uniqueness and explicit formula for the full-rank left pseudoinverse: when `A` has full column
rank, `P` satisfies `IsFullRankLeftPinv A P` if and only if `P = (Aᵀ * A)⁻¹ * Aᵀ`. -/
theorem leftPinv_unique {n₀ m : ℕ} {A : Matrix (Fin n₀) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin n₀) ℝ} (hFull : IsFullColRank A) :
    IsFullRankLeftPinv A P ↔ P = (Aᵀ * A)⁻¹ * Aᵀ := by
  have hdet : IsUnit (Aᵀ * A).det := (isFullColRank_iff_isUnit_det_gram A).mp hFull
  constructor
  · intro hP
    have hrows : ∀ i : Fin m, ∃ c : Fin m → ℝ, WithLp.toLp 2 (P i) = WithLp.toLp 2 (A *ᵥ c) :=
      fun i ↦ (Matrix.mem_colSubspace_iff A _).mp (hP.2 i)
    classical
    let C : Matrix (Fin m) (Fin m) ℝ := fun i ↦ (hrows i).choose
    have hCA : P = C * Aᵀ := by
      ext i r
      have hi : A *ᵥ C i = P i := (congrArg WithLp.ofLp (hrows i).choose_spec).symm
      rw [← hi, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hCmul : C * (Aᵀ * A) = 1 := by rw [← Matrix.mul_assoc, ← hCA, hP.1]
    have hCeq : C = (Aᵀ * A)⁻¹ := by
      calc C = C * (Aᵀ * A) * (Aᵀ * A)⁻¹ := (Matrix.mul_nonsing_inv_cancel_right _ C hdet).symm
        _ = 1 * (Aᵀ * A)⁻¹ := by rw [hCmul]
        _ = (Aᵀ * A)⁻¹ := Matrix.one_mul _
    rw [hCA, hCeq]
  · rintro rfl
    refine ⟨by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet], fun i ↦ ?_⟩
    rw [Matrix.mem_colSubspace_iff]
    refine ⟨(Aᵀ * A)⁻¹ i, ?_⟩
    ext r
    simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Every full-column-rank matrix `A` admits `(Aᵀ * A)⁻¹ * Aᵀ` as its full-rank left pseudoinverse.
-/
theorem leftPinv_isFullRankLeftPinv {n₀ m : ℕ} {A : Matrix (Fin n₀) (Fin m) ℝ}
    (hFull : IsFullColRank A) :
    IsFullRankLeftPinv A ((Aᵀ * A)⁻¹ * Aᵀ) :=
  (leftPinv_unique hFull).mpr rfl

/-- The full-rank left pseudoinverse `P` of `A` satisfies the four Moore–Penrose equations as a
linear map between Euclidean spaces. -/
theorem leftPinv_isMoorePenroseInverse {n₀ m : ℕ} {A : Matrix (Fin n₀) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin n₀) ℝ} (hP : IsFullRankLeftPinv A P) :
    (Matrix.toEuclideanLin A).IsMoorePenroseInverse (Matrix.toEuclideanLin P) := by
  have hPeq : P = (Aᵀ * A)⁻¹ * Aᵀ := (leftPinv_unique hP.isFullColRank).mp hP
  have h1 : A * P * A = A := by rw [Matrix.mul_assoc, hP.1, Matrix.mul_one]
  have h2 : P * A * P = P := by rw [hP.1, Matrix.one_mul]
  have h3 : (A * P).IsHermitian := by
    change (A * P)ᴴ = A * P
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPeq, ← Matrix.mul_assoc,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have h4 : (P * A).IsHermitian := by rw [hP.1]; exact Matrix.isHermitian_one
  exact Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h1 h2 h3 h4

/-- Bridge to `LinearMap.moorePenroseInverse`: when `P` is the full-rank left pseudoinverse of `A`,
`y ↦ P *ᵥ y` coincides pointwise with `(Matrix.toEuclideanLin A).moorePenroseInverse`. -/
theorem leftPinv_eq_moorePenroseInverse {n₀ m : ℕ} {A : Matrix (Fin n₀) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin n₀) ℝ} (hP : IsFullRankLeftPinv A P)
    (y : EuclideanSpace ℝ (Fin n₀)) :
    WithLp.toLp 2 (P *ᵥ y.ofLp) = (Matrix.toEuclideanLin A).moorePenroseInverse y :=
  LinearMap.congr_fun
    ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp
      (leftPinv_isMoorePenroseInverse hP)) y

/-- Projection routine computing `Pᵀ *ᵥ w ∈ ℝ^{n₀}` from a pseudoinverse `P` and inner-product
vector `w`. -/
def project {n₀ m : ℕ} (P : Matrix (Fin m) (Fin n₀) ℝ) (w : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin n₀) :=
  WithLp.toLp 2 (Pᵀ *ᵥ w)

/-- Definitional unfolding lemma for `project`. -/
theorem project_def {n₀ m : ℕ} (P : Matrix (Fin m) (Fin n₀) ℝ) (w : Fin m → ℝ) :
    project P w = WithLp.toLp 2 (Pᵀ *ᵥ w) := by rfl

/-- Expansion of `project P w` as a linear combination of the rows of `P`. -/
theorem project_eq_sum_rows {n₀ m : ℕ} (P : Matrix (Fin m) (Fin n₀) ℝ) (w : Fin m → ℝ) :
    project P w = ∑ i : Fin m, w i • WithLp.toLp 2 (P i) := by
  ext r
  simp [project, Matrix.mulVec, dotProduct, mul_comm]

/-- `project P (Aᵀ *ᵥ v.ofLp)` computes the exact orthogonal projection
`(Matrix.colSubspace A).starProjection v` whenever `P` is the full-rank left pseudoinverse of
`A`. -/
theorem project_eq_starProjection {n₀ m : ℕ} {A : Matrix (Fin n₀) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin n₀) ℝ} (hP : IsFullRankLeftPinv A P)
    (v : EuclideanSpace ℝ (Fin n₀)) :
    project P (Aᵀ *ᵥ v.ofLp) = (Matrix.colSubspace A).starProjection v := by
  refine ((Matrix.colSubspace A).eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
  · rw [project_eq_sum_rows]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hP.2 i)
  · intro u hu
    rcases (Matrix.mem_colSubspace_iff A u).mp hu with ⟨c, rfl⟩
    have hAtp : Aᵀ *ᵥ (project P (Aᵀ *ᵥ v.ofLp)).ofLp = Aᵀ *ᵥ v.ofLp := by
      change Aᵀ *ᵥ (Pᵀ *ᵥ (Aᵀ *ᵥ v.ofLp)) = Aᵀ *ᵥ v.ofLp
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hP.1, Matrix.transpose_one,
        Matrix.one_mulVec]
    have hsub : Aᵀ *ᵥ (v - project P (Aᵀ *ᵥ v.ofLp)).ofLp = 0 := by
      change Aᵀ *ᵥ (v.ofLp - (project P (Aᵀ *ᵥ v.ofLp)).ofLp) = 0
      rw [Matrix.mulVec_sub, hAtp, sub_self]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsub,
      zero_dotProduct]

/-- For any subspace `K`, the orthogonal residual `v - K.starProjection v` has nonpositive inner
product with `-v`. -/
theorem inner_sub_starProjection_neg_nonpos {n₀ : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n₀))) (v : EuclideanSpace ℝ (Fin n₀)) :
    inner ℝ (v - K.starProjection v) (-v) ≤ 0 := by
  have horth := K.starProjection_inner_eq_zero v (K.starProjection v) (K.starProjection_apply_mem v)
  have h1 : inner ℝ (v - K.starProjection v) v =
      inner ℝ (v - K.starProjection v) (K.starProjection v + (v - K.starProjection v)) := by
    congr 1; abel
  rw [inner_neg_right, h1, inner_add_right, horth, zero_add]
  exact neg_nonpos.mpr real_inner_self_nonneg

/-- For any subspace `K`, the orthogonal projection `K.starProjection v` has nonpositive inner
product with `-v`. -/
theorem inner_starProjection_neg_nonpos {n₀ : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n₀))) (v : EuclideanSpace ℝ (Fin n₀)) :
    inner ℝ (K.starProjection v) (-v) ≤ 0 := by
  have horth : inner ℝ (K.starProjection v) (v - K.starProjection v) = 0 := by
    rw [real_inner_comm]
    exact K.starProjection_inner_eq_zero v (K.starProjection v) (K.starProjection_apply_mem v)
  have h1 : inner ℝ (K.starProjection v) v =
      inner ℝ (K.starProjection v) (K.starProjection v + (v - K.starProjection v)) := by
    congr 1; abel
  rw [inner_neg_right, h1, inner_add_right, horth, add_zero]
  exact neg_nonpos.mpr real_inner_self_nonneg

/-- Direction-update monotonicity inequality used in vertex finding:
`⟨v - project P (Aᵀ *ᵥ v), -v⟩ ≤ 0`. -/
theorem inner_sub_project_nonpos {n₀ m : ℕ} {A : Matrix (Fin n₀) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin n₀) ℝ} (hP : IsFullRankLeftPinv A P)
    (v : EuclideanSpace ℝ (Fin n₀)) :
    inner ℝ (v - project P (Aᵀ *ᵥ v.ofLp)) (-v) ≤ 0 := by
  rw [project_eq_starProjection hP]
  exact inner_sub_starProjection_neg_nonpos (Matrix.colSubspace A) v

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Network specialization of `project`: projects `v` onto the span of the oriented normal vectors
indexed by `C` using `multipleInnerOriented` and the pseudoinverse `P`. -/
def projectNormal (f : ReLUNetwork n) {m : ℕ} (P : Matrix (Fin m) (Fin (n 0)) ℝ)
    (C : Fin m → NeuronIdx n) (s : ActivationPattern n)
    (v : EuclideanSpace ℝ (Fin (n 0))) : EuclideanSpace ℝ (Fin (n 0)) :=
  project P (fun k ↦ f.multipleInnerOriented s v (C k).1 (C k).2)

/-- Definitional unfolding lemma for `ReLUNetwork.projectNormal`. -/
theorem projectNormal_def (f : ReLUNetwork n) {m : ℕ} (P : Matrix (Fin m) (Fin (n 0)) ℝ)
    (C : Fin m → NeuronIdx n) (s : ActivationPattern n)
    (v : EuclideanSpace ℝ (Fin (n 0))) :
    f.projectNormal P C s v = project P (fun k ↦ f.multipleInnerOriented s v (C k).1 (C k).2) := by
  rfl

/-- `ReLUNetwork.projectNormal` equals the orthogonal projection onto the span of the oriented
normal vectors indexed by `C`. -/
theorem projectNormal_eq_starProjection (f : ReLUNetwork n) {m : ℕ}
    {P : Matrix (Fin m) (Fin (n 0)) ℝ} {C : Fin m → NeuronIdx n} {s : ActivationPattern n}
    (hP : IsFullRankLeftPinv (f.orientedNormalMatrix s C) P)
    (v : EuclideanSpace ℝ (Fin (n 0))) :
    f.projectNormal P C s v =
      (Matrix.colSubspace (f.orientedNormalMatrix s C)).starProjection v := by
  rw [projectNormal, ← f.orientedNormalMatrix_transpose_mulVec s C v]
  exact project_eq_starProjection hP v

/-- Direction-update monotonicity for `ReLUNetwork.projectNormal`. -/
theorem inner_sub_projectNormal_nonpos (f : ReLUNetwork n) {m : ℕ}
    {P : Matrix (Fin m) (Fin (n 0)) ℝ} {C : Fin m → NeuronIdx n} {s : ActivationPattern n}
    (hP : IsFullRankLeftPinv (f.orientedNormalMatrix s C) P)
    (v : EuclideanSpace ℝ (Fin (n 0))) :
    inner ℝ (v - f.projectNormal P C s v) (-v) ≤ 0 := by
  rw [f.projectNormal_eq_starProjection hP]
  exact inner_sub_starProjection_neg_nonpos _ v

end ReLUNetwork

/-! ### Updating the Pseudoinverse for an Additional Column (`AddPseudorow`, `AddAxis`) -/

/-- Appending a column can only enlarge the column space. -/
theorem colSubspace_le_colSubspace_appendCol {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin n₀)) :
    Matrix.colSubspace A ≤ Matrix.colSubspace (Matrix.appendCol A w.ofLp) := by
  intro v hv
  rcases (Matrix.mem_colSubspace_iff A v).mp hv with ⟨c, rfl⟩
  rw [Matrix.mem_colSubspace_iff]
  refine ⟨Fin.snoc c 0, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- The appended vector `w` lies in `Matrix.colSubspace (Matrix.appendCol A w.ofLp)`. -/
theorem self_mem_colSubspace_appendCol {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin n₀)) :
    w ∈ Matrix.colSubspace (Matrix.appendCol A w.ofLp) := by
  have hcol : WithLp.toLp 2 (fun i ↦ Matrix.appendCol A w.ofLp i (Fin.last m)) = w := by
    ext i; simp
  have h := col_mem_colSubspace (Matrix.appendCol A w.ofLp) (Fin.last m)
  rwa [hcol] at h

/-- Rank-one update `AddPseudorow` constructing the left pseudoinverse for
`Matrix.appendCol A w.ofLp` from `P`, the projection `wPar` of `w` onto `Matrix.colSubspace A`, and
the new column `w`. -/
noncomputable def addPseudorow {n₀ m : ℕ} (P : Matrix (Fin m) (Fin n₀) ℝ)
    (wPar w : EuclideanSpace ℝ (Fin n₀)) : Matrix (Fin (m + 1)) (Fin n₀) ℝ :=
  let wPerp := w - wPar
  let invDenom := (inner ℝ wPerp w)⁻¹
  Fin.snoc
    (fun i ↦ (WithLp.toLp 2 (P i) -
      (inner ℝ (WithLp.toLp 2 (P i)) w * invDenom) • wPerp).ofLp)
    (invDenom • wPerp).ofLp

/-- Formula for an existing row `i.castSucc` of `addPseudorow`. -/
theorem addPseudorow_castSucc {n₀ m : ℕ} (P : Matrix (Fin m) (Fin n₀) ℝ)
    (wPar w : EuclideanSpace ℝ (Fin n₀)) (i : Fin m) :
    WithLp.toLp 2 (addPseudorow P wPar w i.castSucc) =
      WithLp.toLp 2 (P i) -
        (inner ℝ (WithLp.toLp 2 (P i)) w * (inner ℝ (w - wPar) w)⁻¹) • (w - wPar) := by
  simp [addPseudorow]

/-- Formula for the newly appended row `Fin.last m` of `addPseudorow`. -/
theorem addPseudorow_last {n₀ m : ℕ} (P : Matrix (Fin m) (Fin n₀) ℝ)
    (wPar w : EuclideanSpace ℝ (Fin n₀)) :
    WithLp.toLp 2 (addPseudorow P wPar w (Fin.last m)) =
      (inner ℝ (w - wPar) w)⁻¹ • (w - wPar) := by
  simp [addPseudorow]

/-- Algebraic correctness of `AddPseudorow`: appending a vector `w ∉ Matrix.colSubspace A`
preserves full column rank, and `addPseudorow P (project P (Aᵀ *ᵥ w.ofLp)) w` is the exact
full-rank left pseudoinverse of `Matrix.appendCol A w.ofLp`. -/
theorem addPseudorow_isFullRankLeftPinv {n₀ m : ℕ} {A : Matrix (Fin n₀) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin n₀) ℝ} {w : EuclideanSpace ℝ (Fin n₀)}
    (hP : IsFullRankLeftPinv A P) (hw : w ∉ Matrix.colSubspace A) :
    IsFullColRank (Matrix.appendCol A w.ofLp) ∧
      IsFullRankLeftPinv (Matrix.appendCol A w.ofLp)
        (addPseudorow P (project P (Aᵀ *ᵥ w.ofLp)) w) := by
  set wPar := project P (Aᵀ *ᵥ w.ofLp)
  have hwPar_eq : wPar = (Matrix.colSubspace A).starProjection w :=
    project_eq_starProjection hP w
  have hwPar_mem : wPar ∈ Matrix.colSubspace A :=
    hwPar_eq ▸ (Matrix.colSubspace A).starProjection_apply_mem w
  have hwPerp_orth : ∀ u ∈ Matrix.colSubspace A, inner ℝ (w - wPar) u = 0 := fun u hu ↦ by
    rw [hwPar_eq]
    exact (Matrix.colSubspace A).starProjection_inner_eq_zero w u hu
  have hwPerp_ne : w - wPar ≠ 0 := fun h0 ↦ hw ((sub_eq_zero.mp h0) ▸ hwPar_mem)
  have hdenom_eq : inner ℝ (w - wPar) w = inner ℝ (w - wPar) (w - wPar) := by
    have h1 : inner ℝ (w - wPar) w = inner ℝ (w - wPar) (wPar + (w - wPar)) := by
      congr 1; abel
    rw [h1, inner_add_right, hwPerp_orth wPar hwPar_mem, zero_add]
  have hinv_mul : (inner ℝ (w - wPar) w)⁻¹ * inner ℝ (w - wPar) w = 1 :=
    inv_mul_cancel₀ (hdenom_eq ▸ ne_of_gt (real_inner_self_pos.mpr hwPerp_ne))
  have hP' : IsFullRankLeftPinv (Matrix.appendCol A w.ofLp) (addPseudorow P wPar w) := by
    refine ⟨?_, ?_⟩
    · ext i j
      rw [mul_apply_eq_inner_row_col, Matrix.one_apply]
      refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · have hcol : WithLp.toLp 2 (fun t ↦ Matrix.appendCol A w.ofLp t (Fin.last m)) = w := by
          ext t; simp
        rw [addPseudorow_last, hcol, inner_smul_left]
        simp only [RCLike.conj_to_real, ite_true]
        exact hinv_mul
      · have hcol : WithLp.toLp 2 (fun t ↦ Matrix.appendCol A w.ofLp t k.castSucc) =
            WithLp.toLp 2 (fun t ↦ A t k) := by ext t; simp
        have hne : (Fin.last m : Fin (m + 1)) ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
        rw [addPseudorow_last, hcol, inner_smul_left, hwPerp_orth _ (col_mem_colSubspace A k)]
        simp [hne]
      · have hcol : WithLp.toLp 2 (fun t ↦ Matrix.appendCol A w.ofLp t (Fin.last m)) = w := by
          ext t; simp
        have hne : r.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last r).ne
        rw [addPseudorow_castSucc, hcol, inner_sub_left, inner_smul_left]
        simp only [RCLike.conj_to_real, hne, ite_false]
        rw [mul_assoc, hinv_mul, mul_one, sub_self]
      · have hcol : WithLp.toLp 2 (fun t ↦ Matrix.appendCol A w.ofLp t k.castSucc) =
            WithLp.toLp 2 (fun t ↦ A t k) := by ext t; simp
        rw [addPseudorow_castSucc, hcol, inner_sub_left, inner_smul_left,
          hwPerp_orth _ (col_mem_colSubspace A k), hP.inner_row_col r k]
        simp [Fin.castSucc_inj]
    · intro i
      have hle := colSubspace_le_colSubspace_appendCol A w
      have hwPerp_mem : w - wPar ∈ Matrix.colSubspace (Matrix.appendCol A w.ofLp) :=
        Submodule.sub_mem _ (self_mem_colSubspace_appendCol A w) (hle hwPar_mem)
      refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · rw [addPseudorow_last]
        exact Submodule.smul_mem _ _ hwPerp_mem
      · rw [addPseudorow_castSucc]
        exact Submodule.sub_mem _ (hle (hP.2 r)) (Submodule.smul_mem _ _ hwPerp_mem)
  exact ⟨hP'.isFullColRank, hP'⟩

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Appending a neuron index to `C` appends its oriented normal vector as the last column of
`orientedNormalMatrix`. -/
theorem orientedNormalMatrix_snoc (f : ReLUNetwork n) (s : ActivationPattern n) {m : ℕ}
    (C : Fin m → NeuronIdx n) (c : NeuronIdx n) :
    f.orientedNormalMatrix s (Fin.snoc C c) =
      Matrix.appendCol (f.orientedNormalMatrix s C) (f.orientedNormalVec s c.1 c.2).ofLp := by
  ext r j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp only [orientedNormalMatrix_apply, Matrix.appendCol_last]
    rw [Fin.snoc_last]
  · simp only [orientedNormalMatrix_apply, Matrix.appendCol_castSucc]
    rw [Fin.snoc_castSucc]

/-- The `AddAxis` procedure: computes the oriented normal vector of neuron `c` under activation
pattern `s` and updates the pseudoinverse `P` via `projectNormal` and `addPseudorow`. -/
noncomputable def addAxis (f : ReLUNetwork n) {m : ℕ} (P : Matrix (Fin m) (Fin (n 0)) ℝ)
    (C : Fin m → NeuronIdx n) (s : ActivationPattern n) (c : NeuronIdx n) :
    Matrix (Fin (m + 1)) (Fin (n 0)) ℝ :=
  let u := f.orientedNormalVec s c.1 c.2
  addPseudorow P (f.projectNormal P C s u) u

/-- Definitional unfolding lemma for `ReLUNetwork.addAxis`. -/
theorem addAxis_def (f : ReLUNetwork n) {m : ℕ} (P : Matrix (Fin m) (Fin (n 0)) ℝ)
    (C : Fin m → NeuronIdx n) (s : ActivationPattern n) (c : NeuronIdx n) :
    f.addAxis P C s c =
      addPseudorow P (f.projectNormal P C s (f.orientedNormalVec s c.1 c.2))
        (f.orientedNormalVec s c.1 c.2) := by rfl

/-- Correctness of `AddAxis`: when `ũ_{s,c}` lies outside the span of the oriented normal vectors
in `C`, `f.addAxis P C s c` is the exact full-rank left pseudoinverse for `Fin.snoc C c`. -/
theorem addAxis_isFullRankLeftPinv (f : ReLUNetwork n) {m : ℕ}
    {P : Matrix (Fin m) (Fin (n 0)) ℝ} {C : Fin m → NeuronIdx n} {s : ActivationPattern n}
    {c : NeuronIdx n}
    (hP : IsFullRankLeftPinv (f.orientedNormalMatrix s C) P)
    (hc : f.orientedNormalVec s c.1 c.2 ∉ Matrix.colSubspace (f.orientedNormalMatrix s C)) :
    IsFullColRank (f.orientedNormalMatrix s (Fin.snoc C c)) ∧
      IsFullRankLeftPinv (f.orientedNormalMatrix s (Fin.snoc C c)) (f.addAxis P C s c) := by
  rw [f.orientedNormalMatrix_snoc, addAxis, projectNormal,
    ← f.orientedNormalMatrix_transpose_mulVec]
  exact addPseudorow_isFullRankLeftPinv hP hc

end ReLUNetwork

/-! ### Updating the Pseudoinverse for an Omitted Column (`RemovePseudorow`) -/

/-- Omit column `idx` from `A ∈ ℝ^{n₀ × (m + 1)}`, reindexing remaining columns by
`idx.succAbove`. -/
def removeCol {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin (m + 1)) ℝ) (idx : Fin (m + 1)) :
    Matrix (Fin n₀) (Fin m) ℝ :=
  fun r k ↦ A r (idx.succAbove k)

/-- Entrywise formula for `removeCol`. -/
@[simp] theorem removeCol_apply {n₀ m : ℕ} (A : Matrix (Fin n₀) (Fin (m + 1)) ℝ)
    (idx : Fin (m + 1)) (r : Fin n₀) (k : Fin m) :
    removeCol A idx r k = A r (idx.succAbove k) := by rfl

/-- Rank-one update `RemovePseudorow` constructing the left pseudoinverse of `removeCol A idx`
solely from the pseudoinverse `P` of `A` and the omitted column index `idx`. -/
noncomputable def removePseudorow {n₀ m : ℕ} (P : Matrix (Fin (m + 1)) (Fin n₀) ℝ)
    (idx : Fin (m + 1)) : Matrix (Fin m) (Fin n₀) ℝ :=
  let aIdx := WithLp.toLp 2 (P idx)
  let invNormSq := (inner ℝ aIdx aIdx)⁻¹
  fun k ↦
    let aJ := WithLp.toLp 2 (P (idx.succAbove k))
    (aJ - (inner ℝ aIdx aJ * invNormSq) • aIdx).ofLp

/-- Row formula for `removePseudorow`. -/
theorem removePseudorow_row {n₀ m : ℕ} (P : Matrix (Fin (m + 1)) (Fin n₀) ℝ)
    (idx : Fin (m + 1)) (k : Fin m) :
    WithLp.toLp 2 (removePseudorow P idx k) =
      WithLp.toLp 2 (P (idx.succAbove k)) -
        (inner ℝ (WithLp.toLp 2 (P idx)) (WithLp.toLp 2 (P (idx.succAbove k))) *
          (inner ℝ (WithLp.toLp 2 (P idx)) (WithLp.toLp 2 (P idx)))⁻¹) •
          WithLp.toLp 2 (P idx) := by
  rfl

/-- Algebraic correctness of `RemovePseudorow`: omitting column `idx` preserves full column rank,
and `removePseudorow P idx` is the exact full-rank left pseudoinverse of `removeCol A idx`. -/
theorem removePseudorow_isFullRankLeftPinv {n₀ m : ℕ}
    {A : Matrix (Fin n₀) (Fin (m + 1)) ℝ} {P : Matrix (Fin (m + 1)) (Fin n₀) ℝ}
    (hP : IsFullRankLeftPinv A P) (idx : Fin (m + 1)) :
    IsFullColRank (removeCol A idx) ∧
      IsFullRankLeftPinv (removeCol A idx) (removePseudorow P idx) := by
  set aIdx := WithLp.toLp 2 (P idx)
  have haIdx_ne : aIdx ≠ 0 := by
    intro h0
    have h1 := hP.inner_row_col idx idx
    simp only [ite_true] at h1
    change inner ℝ aIdx (WithLp.toLp 2 (fun r ↦ A r idx)) = 1 at h1
    rw [h0, inner_zero_left] at h1
    norm_num at h1
  have hinv_mul : (inner ℝ aIdx aIdx)⁻¹ * inner ℝ aIdx aIdx = 1 :=
    inv_mul_cancel₀ (ne_of_gt (real_inner_self_pos.mpr haIdx_ne))
  have hP' : IsFullRankLeftPinv (removeCol A idx) (removePseudorow P idx) := by
    refine ⟨?_, ?_⟩
    · ext k l
      rw [mul_apply_eq_inner_row_col, Matrix.one_apply, removePseudorow_row]
      have hcol : WithLp.toLp 2 (fun r ↦ removeCol A idx r l) =
          WithLp.toLp 2 (fun r ↦ A r (idx.succAbove l)) := rfl
      have hne : idx ≠ idx.succAbove l := (Fin.succAbove_ne idx l).symm
      rw [hcol, inner_sub_left, inner_smul_left, hP.inner_row_col (idx.succAbove k),
        hP.inner_row_col idx]
      simp [hne]
    · intro k
      set rk := WithLp.toLp 2 (removePseudorow P idx k)
      have hrk_mem : rk ∈ Matrix.colSubspace A := by
        rw [show rk = WithLp.toLp 2 (removePseudorow P idx k) from rfl, removePseudorow_row]
        exact Submodule.sub_mem _ (hP.2 (idx.succAbove k)) (Submodule.smul_mem _ _ (hP.2 idx))
      have hrk_orth : inner ℝ aIdx rk = 0 := by
        rw [show rk = WithLp.toLp 2 (removePseudorow P idx k) from rfl, removePseudorow_row,
          inner_sub_right, inner_smul_right, mul_assoc, hinv_mul, mul_one, sub_self]
      rcases (Matrix.mem_colSubspace_iff A rk).mp hrk_mem with ⟨c, hc⟩
      have hc_idx : c idx = 0 := by
        have hdot : inner ℝ aIdx (WithLp.toLp 2 (A *ᵥ c)) = c idx := by
          have hlin : WithLp.toLp 2 (A *ᵥ c) =
              ∑ q : Fin (m + 1), c q • WithLp.toLp 2 (fun r ↦ A r q) := by
            ext r
            simp [Matrix.mulVec, dotProduct, mul_comm]
          rw [hlin, inner_sum]
          simp only [inner_smul_right]
          have hterm : ∀ q : Fin (m + 1),
              c q * inner ℝ aIdx (WithLp.toLp 2 (fun r ↦ A r q)) =
                if idx = q then c q else 0 := by
            intro q
            rw [show aIdx = WithLp.toLp 2 (P idx) from rfl, hP.inner_row_col idx q]
            split_ifs <;> simp
          simp_rw [hterm]
          simp
        rw [← hdot, ← hc, hrk_orth]
      rw [Matrix.mem_colSubspace_iff]
      refine ⟨fun l ↦ c (idx.succAbove l), ?_⟩
      rw [hc]
      ext r
      simp only [Matrix.mulVec, dotProduct, removeCol_apply]
      rw [Fin.sum_univ_succAbove (fun q ↦ A r q * c q) idx, hc_idx, mul_zero, zero_add]
  exact ⟨hP'.isFullColRank, hP'⟩

/-! ### Single-Neuron Activation Flip (`Flip`) -/

/-- Flip the Boolean activation of neuron `c` in activation pattern `s`, leaving all other
neurons unchanged. -/
def flipPattern {L : ℕ} {n : Fin (L + 1) → ℕ} (s : ActivationPattern n) (c : NeuronIdx n) :
    ActivationPattern n :=
  fun l j ↦ if (⟨l, j⟩ : NeuronIdx n) = c then !(s l j) else s l j

/-- Definitional unfolding lemma for `flipPattern`. -/
theorem flipPattern_def {L : ℕ} {n : Fin (L + 1) → ℕ} (s : ActivationPattern n) (c : NeuronIdx n) :
    flipPattern s c = fun l j ↦ if (⟨l, j⟩ : NeuronIdx n) = c then !(s l j) else s l j := by rfl

/-- At the flipped neuron `c`, `flipPattern s c` negates the Boolean activation of `s`. -/
@[simp] theorem flipPattern_self {L : ℕ} {n : Fin (L + 1) → ℕ}
    (s : ActivationPattern n) (c : NeuronIdx n) :
    flipPattern s c c.1 c.2 = !(s c.1 c.2) := by
  simp [flipPattern]

/-- At any neuron other than `c`, `flipPattern s c` agrees with `s`. -/
@[simp] theorem flipPattern_ne {L : ℕ} {n : Fin (L + 1) → ℕ}
    (s : ActivationPattern n) {c : NeuronIdx n} {l : Fin L} {j : Fin (n l.succ)}
    (h : (⟨l, j⟩ : NeuronIdx n) ≠ c) :
    flipPattern s c l j = s l j := by
  simp [flipPattern, h]

/-- Flipping the same neuron twice recovers the original activation pattern. -/
@[simp] theorem flipPattern_flipPattern {L : ℕ} {n : Fin (L + 1) → ℕ}
    (s : ActivationPattern n) (c : NeuronIdx n) :
    flipPattern (flipPattern s c) c = s := by
  funext l j
  by_cases h : (⟨l, j⟩ : NeuronIdx n) = c
  · rcases c with ⟨lc, jc⟩; cases h; simp [flipPattern]
  · simp [flipPattern, h]

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Flipping a neuron whose hyperplane sign at `x` is `0` preserves compatibility with `x`. -/
theorem flipPattern_mem_compatiblePatterns (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n} {c : NeuronIdx n}
    (hs : s ∈ f.compatiblePatterns x) (hzero : f.hyperplanePattern x c.1 c.2 = 0) :
    flipPattern s c ∈ f.compatiblePatterns x := by
  rw [mem_compatiblePatterns_iff, isCompatible_iff] at hs ⊢
  intro l j
  by_cases h : (⟨l, j⟩ : NeuronIdx n) = c
  · rcases c with ⟨lc, jc⟩; cases h; simp [hzero]
  · rw [flipPattern_ne s h]; exact hs l j

/-- Flipping a neuron whose subjective ReLU argument at `x` is `0` preserves compatibility with `x`.
-/
theorem flipPattern_mem_compatiblePatterns_of_subjReluArgs (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n} {c : NeuronIdx n}
    (hs : s ∈ f.compatiblePatterns x) (hzero : f.subjReluArgs s x c.1 c.2 = 0) :
    flipPattern s c ∈ f.compatiblePatterns x := by
  apply f.flipPattern_mem_compatiblePatterns hs
  rw [f.hyperplanePattern_eq_subjHyperplanePattern_of_mem hs, subjHyperplanePattern_apply,
    hzero, sign_zero]

/-- Flipping neuron `c` leaves every normal vector at layers `l ≤ c.1` unchanged. -/
theorem normalVec_flipPattern_of_le (f : ReLUNetwork n) (s : ActivationPattern n)
    {c : NeuronIdx n} {l : Fin L} (hl : l ≤ c.1) (j : Fin (n l.succ)) :
    f.normalVec (flipPattern s c) l j = f.normalVec s l j := by
  refine f.normalVec_congr_lt j fun m hm ↦ ?_
  funext k
  refine flipPattern_ne s fun h ↦ absurd ((congrArg Sigma.fst h) ▸ hm) (not_lt_of_ge hl)

/-- Flipping neuron `c` negates the oriented normal vector at `c` itself. -/
theorem orientedNormalVec_flipPattern_self (f : ReLUNetwork n) (s : ActivationPattern n)
    (c : NeuronIdx n) :
    f.orientedNormalVec (flipPattern s c) c.1 c.2 = -f.orientedNormalVec s c.1 c.2 := by
  rw [f.orientedNormalVec_def, f.orientedNormalVec_def, flipPattern_self,
    f.normalVec_flipPattern_of_le s le_rfl c.2]
  cases s c.1 c.2 <;> simp

end ReLUNetwork

/-! ### Updating the Feasible Axes in an Adjacent Region (`UpdateAxisNewRegion`) -/

/-- Auxiliary vector `w = u_idx - ∑_{k ≠ idx} ⟨u_k, u_idx⟩ a_k` used by `UpdateAxisNewRegion` to
recompute the single changed row of the inverse matrix when crossing into an adjacent affine region.
-/
noncomputable def updateAxisNewRegionVec {n₀ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ) (idx : Fin n₀)
    (u : Fin n₀ → EuclideanSpace ℝ (Fin n₀)) : EuclideanSpace ℝ (Fin n₀) :=
  u idx - ∑ k : Fin n₀, if k = idx then 0 else inner ℝ (u k) (u idx) • WithLp.toLp 2 (P k)

/-- Definitional unfolding lemma for `updateAxisNewRegionVec`. -/
theorem updateAxisNewRegionVec_def {n₀ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ) (idx : Fin n₀)
    (u : Fin n₀ → EuclideanSpace ℝ (Fin n₀)) :
    updateAxisNewRegionVec P idx u =
      u idx -
        ∑ k : Fin n₀, if k = idx then 0 else inner ℝ (u k) (u idx) • WithLp.toLp 2 (P k) := by
  rfl

/-- Matrix form of `UpdateAxisNewRegion`: replaces row `idx` of `P` with `⟨w, u_idx⟩⁻¹ • w` while
preserving all other rows. -/
noncomputable def updateAxisNewRegionMatrix {n₀ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (idx : Fin n₀) (u : Fin n₀ → EuclideanSpace ℝ (Fin n₀)) : Matrix (Fin n₀) (Fin n₀) ℝ :=
  let w := updateAxisNewRegionVec P idx u
  fun i r ↦ if i = idx then ((inner ℝ w (u idx))⁻¹ • w).ofLp r else P i r

/-- Row `idx` of `updateAxisNewRegionMatrix` equals `⟨w, u_idx⟩⁻¹ • w`. -/
theorem updateAxisNewRegionMatrix_row_self {n₀ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (idx : Fin n₀) (u : Fin n₀ → EuclideanSpace ℝ (Fin n₀)) :
    WithLp.toLp 2 (updateAxisNewRegionMatrix P idx u idx) =
      (inner ℝ (updateAxisNewRegionVec P idx u) (u idx))⁻¹ •
        updateAxisNewRegionVec P idx u := by
  ext r; simp [updateAxisNewRegionMatrix]

/-- Non-`idx` rows of `updateAxisNewRegionMatrix` agree with `P`. -/
theorem updateAxisNewRegionMatrix_row_ne {n₀ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    {idx i : Fin n₀} (hi : i ≠ idx) (u : Fin n₀ → EuclideanSpace ℝ (Fin n₀)) :
    WithLp.toLp 2 (updateAxisNewRegionMatrix P idx u i) = WithLp.toLp 2 (P i) := by
  ext r; simp [updateAxisNewRegionMatrix, hi]

/-- Under the dual-basis equations on rows `k ≠ idx`, `⟨w, u_idx⟩ = ‖u_idx‖²`. -/
theorem updateAxisNewRegionVec_inner_self {n₀ : ℕ} {P : Matrix (Fin n₀) (Fin n₀) ℝ}
    {idx : Fin n₀} {u : Fin n₀ → EuclideanSpace ℝ (Fin n₀)}
    (hDual : ∀ k : Fin n₀, k ≠ idx → ∀ j : Fin n₀,
      inner ℝ (WithLp.toLp 2 (P k)) (u j) = if k = j then 1 else 0) :
    inner ℝ (updateAxisNewRegionVec P idx u) (u idx) = ‖u idx‖ ^ 2 := by
  rw [updateAxisNewRegionVec, inner_sub_left, sum_inner]
  have hsum : ∑ k : Fin n₀, inner ℝ
      (if k = idx then 0 else inner ℝ (u k) (u idx) • WithLp.toLp 2 (P k)) (u idx) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = idx
    · simp [hk]
    · simp only [hk, ite_false, inner_smul_left, RCLike.conj_to_real]
      rw [hDual k hk idx]
      simp [hk]
  rw [hsum, sub_zero, real_inner_self_eq_norm_sq]

/-- Under the dual-basis equations on rows `k ≠ idx`, `w` is orthogonal to `u j` for `j ≠ idx`. -/
theorem updateAxisNewRegionVec_inner_ne {n₀ : ℕ} {P : Matrix (Fin n₀) (Fin n₀) ℝ}
    {idx j : Fin n₀} {u : Fin n₀ → EuclideanSpace ℝ (Fin n₀)} (hj : j ≠ idx)
    (hDual : ∀ k : Fin n₀, k ≠ idx → ∀ q : Fin n₀,
      inner ℝ (WithLp.toLp 2 (P k)) (u q) = if k = q then 1 else 0) :
    inner ℝ (updateAxisNewRegionVec P idx u) (u j) = 0 := by
  rw [updateAxisNewRegionVec, inner_sub_left, sum_inner]
  have hterm : ∀ k : Fin n₀,
      inner ℝ (if k = idx then 0 else inner ℝ (u k) (u idx) • WithLp.toLp 2 (P k)) (u j) =
        if k = j then inner ℝ (u j) (u idx) else 0 := by
    intro k
    by_cases hk : k = idx
    · subst hk; simp [hj.symm]
    · simp only [hk, ite_false, inner_smul_left, RCLike.conj_to_real, hDual k hk j]
      by_cases hkj : k = j <;> simp [hkj]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ j (fun _ ↦ inner ℝ (u j) (u idx))]
  simp [real_inner_comm]

/-- Algebraic correctness of `UpdateAxisNewRegion`: when `u` is a basis of `ℝ^{n₀}` and every row
`k ≠ idx` of `P` already satisfies the dual-basis equations for `u`, the normalization denominator
satisfies `⟨w, u_idx⟩ = ‖u_idx‖² > 0`, and `updateAxisNewRegionMatrix P idx u` is the exact inverse
and full-rank left pseudoinverse of the column matrix of `u`. -/
theorem updateAxisNewRegionMatrix_isFullRankLeftPinv {n₀ : ℕ}
    {P : Matrix (Fin n₀) (Fin n₀) ℝ} {idx : Fin n₀}
    {u : Fin n₀ → EuclideanSpace ℝ (Fin n₀)}
    (hIndep : IsFullColRank (Matrix.of fun r k ↦ (u k).ofLp r))
    (hDual : ∀ k : Fin n₀, k ≠ idx → ∀ j : Fin n₀,
      inner ℝ (WithLp.toLp 2 (P k)) (u j) = if k = j then 1 else 0) :
    (inner ℝ (updateAxisNewRegionVec P idx u) (u idx) = ‖u idx‖ ^ 2 ∧ 0 < ‖u idx‖ ^ 2) ∧
      IsFullRankLeftPinv (Matrix.of fun r k ↦ (u k).ofLp r)
        (updateAxisNewRegionMatrix P idx u) ∧
      updateAxisNewRegionMatrix P idx u = (Matrix.of fun r k ↦ (u k).ofLp r)⁻¹ := by
  set U : Matrix (Fin n₀) (Fin n₀) ℝ := Matrix.of fun r k ↦ (u k).ofLp r
  set P' := updateAxisNewRegionMatrix P idx u
  have hcolU : ∀ j : Fin n₀, WithLp.toLp 2 (fun r ↦ U r j) = u j := fun _ ↦ rfl
  have hu_ne : u idx ≠ 0 := by
    have hli : LinearIndependent ℝ u := by simpa [IsFullColRank, hcolU] using hIndep
    exact hli.ne_zero idx
  have hnorm_pos : 0 < ‖u idx‖ ^ 2 := by positivity
  have hinner_self : inner ℝ (updateAxisNewRegionVec P idx u) (u idx) = ‖u idx‖ ^ 2 :=
    updateAxisNewRegionVec_inner_self hDual
  have hmul : P' * U = 1 := by
    ext i j
    rw [mul_apply_eq_inner_row_col, hcolU, Matrix.one_apply]
    rcases eq_or_ne i idx with rfl | hi
    · rw [updateAxisNewRegionMatrix_row_self, inner_smul_left]
      simp only [RCLike.conj_to_real]
      rcases eq_or_ne i j with rfl | hj
      · simp only [ite_true]
        exact inv_mul_cancel₀ (hinner_self ▸ hnorm_pos.ne')
      · simp only [hj, ite_false]
        rw [updateAxisNewRegionVec_inner_ne hj.symm hDual, mul_zero]
    · rw [updateAxisNewRegionMatrix_row_ne P hi u]
      exact hDual i hi j
  have hdet : IsUnit U.det := Matrix.isUnit_det_of_left_inverse hmul
  have hP'eq : P' = U⁻¹ := by
    calc P' = P' * U * U⁻¹ := (Matrix.mul_nonsing_inv_cancel_right U P' hdet).symm
      _ = 1 * U⁻¹ := by rw [hmul]
      _ = U⁻¹ := Matrix.one_mul _
  have hmem : ∀ i : Fin n₀, WithLp.toLp 2 (P' i) ∈ Matrix.colSubspace U := fun i ↦ by
    rw [Matrix.mem_colSubspace_iff]
    refine ⟨U⁻¹ *ᵥ P' i, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  exact ⟨⟨hinner_self, hnorm_pos⟩, ⟨hmul, hmem⟩, hP'eq⟩

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Network specialization of `UpdateAxisNewRegion`: given the already-flipped activation pattern
`s'`, neuron index `c`, row index `idx`, and critical-neuron tuple `C`, updates row `idx` of `P`
using `orientedNormalVec` and `multipleInnerOriented`. -/
noncomputable def updateAxisNewRegion (f : ReLUNetwork n) (P : Matrix (Fin (n 0)) (Fin (n 0)) ℝ)
    (idx : Fin (n 0)) (C : Fin (n 0) → NeuronIdx n) (s' : ActivationPattern n)
    (c : NeuronIdx n) : Matrix (Fin (n 0)) (Fin (n 0)) ℝ :=
  let uC := f.orientedNormalVec s' c.1 c.2
  let w := uC - ∑ k : Fin (n 0),
    if k = idx then 0
    else f.multipleInnerOriented s' uC (C k).1 (C k).2 • WithLp.toLp 2 (P k)
  fun i r ↦ if i = idx then ((inner ℝ w uC)⁻¹ • w).ofLp r else P i r

/-- Definitional unfolding lemma for `ReLUNetwork.updateAxisNewRegion`. -/
theorem updateAxisNewRegion_def (f : ReLUNetwork n) (P : Matrix (Fin (n 0)) (Fin (n 0)) ℝ)
    (idx : Fin (n 0)) (C : Fin (n 0) → NeuronIdx n) (s' : ActivationPattern n)
    (c : NeuronIdx n) :
    f.updateAxisNewRegion P idx C s' c =
      let uC := f.orientedNormalVec s' c.1 c.2
      let w := uC - ∑ k : Fin (n 0),
        if k = idx then 0
        else f.multipleInnerOriented s' uC (C k).1 (C k).2 • WithLp.toLp 2 (P k)
      fun i r ↦ if i = idx then ((inner ℝ w uC)⁻¹ • w).ofLp r else P i r := by
  rfl

/-- Non-`idx` rows of `ReLUNetwork.updateAxisNewRegion` agree with `P`. -/
theorem updateAxisNewRegion_row_ne (f : ReLUNetwork n) (P : Matrix (Fin (n 0)) (Fin (n 0)) ℝ)
    {idx i : Fin (n 0)} (hi : i ≠ idx) (C : Fin (n 0) → NeuronIdx n) (s' : ActivationPattern n)
    (c : NeuronIdx n) :
    f.updateAxisNewRegion P idx C s' c i = P i := by
  ext r
  simp [updateAxisNewRegion, hi]

/-- When `C idx = c`, `ReLUNetwork.updateAxisNewRegion` coincides with `updateAxisNewRegionMatrix`
applied to the family of oriented normal vectors under `s'`. -/
theorem updateAxisNewRegion_eq_matrix (f : ReLUNetwork n)
    (P : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (idx : Fin (n 0))
    (C : Fin (n 0) → NeuronIdx n) (s' : ActivationPattern n) {c : NeuronIdx n}
    (hc : C idx = c) :
    f.updateAxisNewRegion P idx C s' c =
      updateAxisNewRegionMatrix P idx (fun k ↦ f.orientedNormalVec s' (C k).1 (C k).2) := by
  have hw :
      f.orientedNormalVec s' c.1 c.2 -
        ∑ k : Fin (n 0),
          (if k = idx then 0
          else f.multipleInnerOriented s' (f.orientedNormalVec s' c.1 c.2) (C k).1 (C k).2 •
            WithLp.toLp 2 (P k)) =
      updateAxisNewRegionVec P idx (fun k ↦ f.orientedNormalVec s' (C k).1 (C k).2) := by
    subst hc
    rw [updateAxisNewRegionVec]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rfl
    · rw [f.multipleInnerOriented_eq_inner_orientedNormalVec, real_inner_comm]
  ext i r
  unfold updateAxisNewRegion updateAxisNewRegionMatrix
  dsimp only
  rw [hw, hc]

/-- Correctness of `ReLUNetwork.updateAxisNewRegion`: when `C idx = c`, the new oriented normal
vectors under `s'` are linearly independent, and rows `k ≠ idx` of `P` satisfy the dual-basis
equations, the updated matrix is the exact inverse and full-rank left pseudoinverse of
`f.orientedNormalMatrix s' C`. -/
theorem updateAxisNewRegion_isFullRankLeftPinv (f : ReLUNetwork n)
    {P : Matrix (Fin (n 0)) (Fin (n 0)) ℝ} {idx : Fin (n 0)}
    {C : Fin (n 0) → NeuronIdx n} {s' : ActivationPattern n} {c : NeuronIdx n}
    (hc : C idx = c)
    (hIndep : IsFullColRank (f.orientedNormalMatrix s' C))
    (hDual : ∀ k : Fin (n 0), k ≠ idx → ∀ j : Fin (n 0),
      inner ℝ (WithLp.toLp 2 (P k)) (f.orientedNormalVec s' (C j).1 (C j).2) =
        if k = j then 1 else 0) :
    IsFullRankLeftPinv (f.orientedNormalMatrix s' C) (f.updateAxisNewRegion P idx C s' c) ∧
      f.updateAxisNewRegion P idx C s' c = (f.orientedNormalMatrix s' C)⁻¹ := by
  rw [f.updateAxisNewRegion_eq_matrix P idx C s' hc]
  have h := updateAxisNewRegionMatrix_isFullRankLeftPinv (P := P) (idx := idx)
    (u := fun k ↦ f.orientedNormalVec s' (C k).1 (C k).2) hIndep hDual
  exact ⟨h.2.1, h.2.2⟩

end ReLUNetwork

end Papers.arxiv_2011_14895
