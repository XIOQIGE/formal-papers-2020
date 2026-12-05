module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Cockayne, Ilse C. F. Ipsen, Chris J.
   Oates, Tim W. Reid, "Probabilistic Iterative Methods for Linear Systems", arXiv:2012.12615
   (v1), https://arxiv.org/abs/2012.12615v1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12615.StrongCalibration

import Mathlib.Tactic.FinCases

/-!
# Strong Calibration Analysis for Second-Degree Linear Methods

Formalizes the calibration behavior of second-degree linear methods (`main_text.tex:540–578,
820–824, 898`) under `arXiv:2012.12615v1`, proved under standard Lean axioms:

* Reindexed `Fin (d + d)` companion formulation (`secondDegreeAugGFin`, `augFin`, `augDiagMat`,
  `corrAugCov`, `augBlockDiag`, `kAug`) with `stationaryIterate_secondDegreeAugFin`,
  `isFixedPointConsistent_secondDegreeAugFin_iff`, `isUnit_secondDegreeAugGFin_iff`,
  `isComplexDiagonalizable_secondDegreeAugGFin_iff`, and `rank_secondDegreeAugGFin`.
* Impossibility `not_ae_isFixedPointConsistent_secondDegreeAugFin_zero` showing that no
  positive-definite initial covariance on `ℝ^{2d}` (`d > 0`) can satisfy a.s. fixed-point
  consistency for the second-degree shift `(0, k)`.
* `Fin 2` (`d = 1`) counterexamples `exists_counterexample_secondDegree_iid_not_calibrated` and
  `exists_counterexample_secondDegree_corr_not_nonsingular` refuting nonsingular strong calibration
  under both `IID` (full `ℝ²` at `m = 1` and marginal 1D at `m = 2`) and `CORR` (`rank = 1 < 2`).
* Positive `CORR` calibration theorems: rank-`d` singular strong calibration
  `isStronglyCalibratedSingular_secondDegreeAug_corr` on `ℝ^{2d}` (`IsUnit H`, `S₀.PosDef`) and
  marginal `d`-dimensional nonsingular strong calibration
  `isStronglyCalibratedNonsingular_secondDegreeIterate_corr` via `secondDegreeCorrProp`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter
open scoped RealInnerProductSpace Topology BigOperators ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2012_12615

section SecondDegreeStrongCalibration

variable {d : ℕ}

private lemma matrix_mul_inv_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : IsUnit U) : U * U⁻¹ = 1 :=
  Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU)

private lemma matrix_inv_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : IsUnit U) : U⁻¹ * U = 1 :=
  Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det U).mp hU)

private lemma matrix_mul_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι ℝ} (hU : IsUnit U) (hV : IsUnit V) : (U * V)⁻¹ = V⁻¹ * U⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc V,
    matrix_mul_inv_self hV, Matrix.one_mul, matrix_mul_inv_self hU])

private lemma toEuclideanLin_comp_apply {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ν κ ℝ) (B : Matrix κ ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  ext i; change (A *ᵥ (B *ᵥ v.ofLp)) i = ((A * B) *ᵥ v.ofLp) i; rw [mulVec_mulVec]

private lemma isUnit_transpose_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) : IsUnit Mᵀ := by
  obtain ⟨u, rfl⟩ := hM
  exact ⟨⟨(u : Matrix α α ℝ)ᵀ, ((u⁻¹ : Units (Matrix α α ℝ)) : Matrix α α ℝ)ᵀ,
    by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩, rfl⟩

private lemma measurable_stationaryIterate_comp {α : Type*} [MeasurableSpace α] {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {f : α → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (x₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    Measurable (fun b ↦ stationaryIterate G (f b) x₀ m) := by
  simp_rw [stationaryIterate_eq_pow_add_geomSum]
  exact measurable_const.add (Finset.measurable_sum _ fun _ _ ↦ by fun_prop)

/-- Reindexed `Fin (d + d)` companion matrix $\tilde{G}$ of a second-degree linear method. -/
def secondDegreeAugGFin (G H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (secondDegreeAugG G H)

/-- Definitional unfolding of `secondDegreeAugGFin`. -/
theorem secondDegreeAugGFin_def (G H : Matrix (Fin d) (Fin d) ℝ) :
    secondDegreeAugGFin G H =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (secondDegreeAugG G H) := by rfl

/-- Embed `(x, y)` into `EuclideanSpace ℝ (Fin (d + d))` via `finSumFinEquiv`. -/
noncomputable def augFin (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + d)) :=
  WithLp.toLp 2 (fun i ↦ (augVec x y).ofLp (finSumFinEquiv.symm i))

/-- Definitional unfolding of `augFin`. -/
theorem augFin_def (x y : EuclideanSpace ℝ (Fin d)) :
    augFin x y = WithLp.toLp 2 (fun i ↦ (augVec x y).ofLp (finSumFinEquiv.symm i)) := by rfl

@[fun_prop] theorem continuous_augFin :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ augFin p.1 p.2) := by
  have hpi : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fun i : Fin (d + d) ↦ (augVec p.1 p.2).ofLp (finSumFinEquiv.symm i)) :=
    continuous_pi fun i ↦
      (EuclideanSpace.proj (finSumFinEquiv.symm i)).continuous.comp continuous_augVec
  exact (EuclideanSpace.equiv (Fin (d + d)) ℝ).symm.continuous.comp hpi

@[fun_prop] theorem measurable_augFin :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ augFin p.1 p.2) :=
  continuous_augFin.measurable

private lemma augFin_add (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)) :
    augFin x₁ y₁ + augFin x₂ y₂ = augFin (x₁ + x₂) (y₁ + y₂) := by
  ext i; simp [augFin_def, augVec_def]; cases finSumFinEquiv.symm i <;> rfl

private lemma toEuclideanCLM_secondDegreeAugGFin_augFin (G H : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    toEuclideanCLM (𝕜 := ℝ) (secondDegreeAugGFin G H) (augFin x y) =
      augFin y (toEuclideanCLM (𝕜 := ℝ) G y + toEuclideanCLM (𝕜 := ℝ) H x) := by
  ext i
  change ((secondDegreeAugGFin G H) *ᵥ (augFin x y).ofLp) i = _
  rw [secondDegreeAugGFin_def, mulVec, dotProduct]
  have hsum : ∑ j : Fin (d + d),
      Matrix.reindex finSumFinEquiv finSumFinEquiv (secondDegreeAugG G H) i j *
        (augFin x y).ofLp j =
      ∑ s : Fin d ⊕ Fin d, secondDegreeAugG G H (finSumFinEquiv.symm i) s *
        (augVec x y).ofLp s :=
    Fintype.sum_equiv finSumFinEquiv.symm _ _ fun j ↦ by
      simp [Matrix.reindex_apply, augFin_def]
  rw [hsum, ← dotProduct, ← mulVec]
  have hmul : secondDegreeAugG G H *ᵥ (augVec x y).ofLp =
      Sum.elim y.ofLp (G *ᵥ y.ofLp + H *ᵥ x.ofLp) := by
    simpa [augVec_def, secondDegreeAugK_def] using
      secondDegreeAugG_mulVec_add_augK G H 0 x.ofLp y.ofLp
  rw [hmul]; simp only [augFin_def, augVec_def, WithLp.ofLp_toLp]
  cases finSumFinEquiv.symm i <;> rfl

/-- Multi-step equivalence between `stationaryIterate` for `secondDegreeAugGFin G H` on
`EuclideanSpace ℝ (Fin (d + d))` and `secondDegreeIterate G H`. -/
theorem stationaryIterate_secondDegreeAugFin (G H : Matrix (Fin d) (Fin d) ℝ)
    (k x₀ x₁ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    stationaryIterate (secondDegreeAugGFin G H) (augFin 0 k) (augFin x₀ x₁) m =
      augFin (secondDegreeIterate G H k x₀ x₁ m)
        (secondDegreeIterate G H k x₀ x₁ (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [stationaryIterate_succ, ih, toEuclideanCLM_secondDegreeAugGFin_augFin, augFin_add,
      add_zero, secondDegreeIterate_succ_succ, secondDegreeStep_def]

/-- Fixed-point consistency of `secondDegreeAugGFin G H` at `(x, x)` holds iff
$k = (I_d - G - H) x$. -/
theorem isFixedPointConsistent_secondDegreeAugFin_iff (G H : Matrix (Fin d) (Fin d) ℝ)
    (k x : EuclideanSpace ℝ (Fin d)) :
    IsFixedPointConsistent (secondDegreeAugGFin G H) (augFin 0 k) (augFin x x) ↔
      k = toEuclideanCLM (𝕜 := ℝ) (1 - G - H) x := by
  rw [← stationaryAffineMap_fixed_iff_isFixedPointConsistent, stationaryAffineMap_def,
    toEuclideanCLM_secondDegreeAugGFin_augFin, augFin_add, add_zero]
  constructor
  · intro h
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin (d + d)) ↦
      v (finSumFinEquiv (Sum.inr i))) h
    simp only [augFin_def, augVec_def, PiLp.toLp_apply, Equiv.symm_apply_apply,
      Sum.elim_inr, PiLp.add_apply, toEuclideanCLM_apply] at hi
    simp only [map_sub, map_one, sub_apply, one_apply_eq_self, toEuclideanCLM_apply,
      PiLp.sub_apply]
    linarith
  · intro hk
    rw [hk]
    ext j
    simp only [augFin_def, augVec_def, PiLp.toLp_apply]
    rcases finSumFinEquiv.symm j with i | i
    · simp
    · simp [map_sub, map_one]

/-- `secondDegreeAugGFin G H` is nonsingular if and only if $H$ is nonsingular. -/
theorem isUnit_secondDegreeAugGFin_iff (G H : Matrix (Fin d) (Fin d) ℝ) :
    IsUnit (secondDegreeAugGFin G H) ↔ IsUnit H := by
  rw [secondDegreeAugGFin_def, Matrix.isUnit_iff_isUnit_det]
  change IsUnit (Matrix.reindexLinearEquiv ℝ ℝ finSumFinEquiv finSumFinEquiv
    (secondDegreeAugG G H)).det ↔ IsUnit H
  rw [Matrix.det_reindexLinearEquiv_self, ← Matrix.isUnit_iff_isUnit_det,
    isUnit_secondDegreeAugG_iff]

/-- `secondDegreeAugGFin G H` is complex-diagonalizable iff `secondDegreeAugG G H` is. -/
theorem isComplexDiagonalizable_secondDegreeAugGFin_iff (G H : Matrix (Fin d) (Fin d) ℝ) :
    IsComplexDiagonalizable (secondDegreeAugGFin G H) ↔
      IsComplexDiagonalizable (secondDegreeAugG G H) := by
  simp only [isComplexDiagonalizable_iff, secondDegreeAugGFin_def]
  rw [show (Matrix.reindex finSumFinEquiv finSumFinEquiv (secondDegreeAugG G H)).map
        (algebraMap ℝ ℂ) = Matrix.reindex finSumFinEquiv finSumFinEquiv
          ((secondDegreeAugG G H).map (algebraMap ℝ ℂ)) by
      ext i j; simp [Matrix.reindex_apply],
    Matrix.isDiagonalizable_reindex_iff]

/-- Rank of `secondDegreeAugGFin G H` equals rank of `secondDegreeAugG G H`. -/
theorem rank_secondDegreeAugGFin (G H : Matrix (Fin d) (Fin d) ℝ) :
    (secondDegreeAugGFin G H).rank = (secondDegreeAugG G H).rank :=
  Matrix.rank_reindex finSumFinEquiv finSumFinEquiv (secondDegreeAugG G H)

/-- Block column matrix `[I_d; I_d]` reindexed to `Fin (d + d) × Fin d`,
lifting `x ↦ augFin x x`. -/
def augDiagMat (d : ℕ) : Matrix (Fin (d + d)) (Fin d) ℝ :=
  Matrix.of fun i j ↦ match finSumFinEquiv.symm i with
    | Sum.inl k => if k = j then 1 else 0
    | Sum.inr k => if k = j then 1 else 0

/-- Degenerate `CORR` covariance `(I_d; I_d) S₀ (I_d; I_d)ᵀ` on `Fin (d + d)`. -/
def corrAugCov {d : ℕ} (S₀ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  augDiagMat d * S₀ * (augDiagMat d)ᵀ

/-- Block-diagonal lifted system matrix `diag(A, A)` on `Fin (d + d)`. -/
def augBlockDiag {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 A)

/-- Second-degree shift `bAug ↦ (0, k bAug₂)` on `EuclideanSpace ℝ (Fin (d + d))`. -/
noncomputable def kAug {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (bAug : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin (d + d)) :=
  augFin 0 (k (WithLp.toLp 2 fun i ↦ bAug.ofLp (finSumFinEquiv (Sum.inr i))))

private lemma augDiagMat_toEuclideanLin (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (augDiagMat d).toEuclideanLin x = augFin x x := by
  ext i
  change ((augDiagMat d) *ᵥ x.ofLp) i = _
  rw [mulVec, dotProduct]
  simp only [augDiagMat, Matrix.of_apply, augFin_def, augVec_def, PiLp.toLp_apply]
  rcases finSumFinEquiv.symm i with k | k <;> simp

private lemma augBlockDiag_augFin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    toEuclideanCLM (𝕜 := ℝ) (augBlockDiag A) (augFin x y) =
      augFin (toEuclideanCLM (𝕜 := ℝ) A x) (toEuclideanCLM (𝕜 := ℝ) A y) := by
  ext i
  change ((augBlockDiag A) *ᵥ (augFin x y).ofLp) i = _
  rw [augBlockDiag, mulVec, dotProduct]
  have hsum : ∑ j : Fin (d + d),
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 A) i j *
        (augFin x y).ofLp j =
      ∑ s : Fin d ⊕ Fin d, Matrix.fromBlocks A 0 0 A (finSumFinEquiv.symm i) s *
        (augVec x y).ofLp s :=
    Fintype.sum_equiv finSumFinEquiv.symm _ _ fun j ↦ by
      simp [Matrix.reindex_apply, augFin_def]
  rw [hsum, ← dotProduct, ← mulVec]
  have hmul : Matrix.fromBlocks A 0 0 A *ᵥ (augVec x y).ofLp =
      Sum.elim (A *ᵥ x.ofLp) (A *ᵥ y.ofLp) := by
    ext (r | r) <;> simp [augVec_def, fromBlocks_mulVec]
  rw [hmul]; simp only [augFin_def, augVec_def, WithLp.ofLp_toLp]
  cases finSumFinEquiv.symm i <;> rfl

private lemma kAug_augBlockDiag_diag {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kAug k (toEuclideanCLM (𝕜 := ℝ) (augBlockDiag A) (augFin x x)) =
      augFin 0 (k (toEuclideanCLM (𝕜 := ℝ) A x)) := by
  rw [augBlockDiag_augFin, kAug]
  congr 1; congr 1; ext i
  change (augFin (toEuclideanCLM (𝕜 := ℝ) A x) (toEuclideanCLM (𝕜 := ℝ) A x)).ofLp
    (finSumFinEquiv (Sum.inr i)) = (toEuclideanCLM (𝕜 := ℝ) A x).ofLp i
  rw [augFin_def, augVec_def, WithLp.ofLp_toLp, Equiv.symm_apply_apply]; rfl

@[fun_prop] private lemma measurable_kAug {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hk : Measurable k) :
    Measurable (kAug k) := by
  have hproj : Measurable (fun bAug : EuclideanSpace ℝ (Fin (d + d)) ↦
      WithLp.toLp 2 fun i ↦ bAug.ofLp (finSumFinEquiv (Sum.inr i))) :=
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _))
  exact measurable_augFin.comp (measurable_const.prodMk (hk.comp hproj))

/-- For any `0 < d`, positive-definite `S₀ : Matrix (Fin (d + d)) (Fin (d + d)) ℝ`, and
second-degree shift `augFin 0 (k z)`, almost-sure fixed-point consistency under
`multivariateGaussian (augFin x₀ x₁) S₀` fails because `z_fst = z_snd` holds only on a proper
hyperplane of measure zero. -/
theorem not_ae_isFixedPointConsistent_secondDegreeAugFin_zero {d : ℕ} (hd : 0 < d)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin (d + d)) (Fin (d + d)) ℝ}
    (hS₀ : S₀.PosDef) (G H : Matrix (Fin d) (Fin d) ℝ)
    (k : EuclideanSpace ℝ (Fin (d + d)) → EuclideanSpace ℝ (Fin d)) :
    ¬ ∀ᵐ z ∂multivariateGaussian (augFin x₀ x₁) S₀,
        IsFixedPointConsistent (secondDegreeAugGFin G H) (augFin 0 (k z)) z := by
  intro hae
  let i₀ : Fin d := ⟨0, hd⟩
  let a : Fin (d + d) := finSumFinEquiv (Sum.inl i₀)
  let b : Fin (d + d) := finSumFinEquiv (Sum.inr i₀)
  have hab : a ≠ b := fun h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h)
  have hdiag_ae : ∀ᵐ z : EuclideanSpace ℝ (Fin (d + d)) ∂multivariateGaussian (augFin x₀ x₁) S₀,
      z a = z b := by
    filter_upwards [hae] with z hz
    let z₁ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ z.ofLp (finSumFinEquiv (Sum.inl i)))
    let z₂ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ z.ofLp (finSumFinEquiv (Sum.inr i)))
    have hzz : augFin z₁ z₂ = z := by
      ext idx
      rw [augFin_def, augVec_def, WithLp.ofLp_toLp]
      cases hs : finSumFinEquiv.symm idx with
      | inl j =>
        have hj : idx = finSumFinEquiv (Sum.inl j) := (Equiv.symm_apply_eq _).mp hs
        simp [z₁, hj]
      | inr j =>
        have hj : idx = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq _).mp hs
        simp [z₂, hj]
    have hsub := hz.eq_sub
    rw [← hzz, toEuclideanCLM_secondDegreeAugGFin_augFin] at hsub
    have hcoord := congr_arg (fun w : EuclideanSpace ℝ (Fin (d + d)) ↦ w a) hsub
    simp only [augFin_def, augVec_def, PiLp.toLp_apply, a, Equiv.symm_apply_apply,
      Sum.elim_inl, PiLp.sub_apply] at hcoord
    change 0 = z a - z b at hcoord
    exact sub_eq_zero.mp hcoord.symm
  let L : Matrix (Fin 1) (Fin (d + d)) ℝ :=
    Matrix.of fun _ j ↦ if j = a then 1 else if j = b then -1 else 0
  have hL_eval : ∀ z : EuclideanSpace ℝ (Fin (d + d)), (L.toEuclideanLin z) 0 = z a - z b := by
    intro z
    change (L *ᵥ z.ofLp) 0 = z a - z b
    rw [mulVec, dotProduct]
    have hite : (fun j : Fin (d + d) ↦ L 0 j * z.ofLp j) =
        fun j ↦ (if j = a then z a else 0) + (if j = b then -z b else 0) := by
      funext j; dsimp [L]; by_cases hja : j = a
      · subst hja; simp [hab]
      · by_cases hjb : j = b <;> simp [hja, hjb, hab.symm]
    rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [sub_eq_add_neg]
  have hLt_inj : Function.Injective Lᵀ.mulVecLin := by
    intro u v huv
    have ha0 := congr_fun huv a
    simp only [mulVecLin_apply, mulVec, dotProduct, transpose_apply, L, Matrix.of_apply,
      Fintype.sum_unique, Fin.default_eq_zero, ite_true, one_mul] at ha0
    ext i; rw [Fin.eq_zero i]; exact ha0
  have hC₁ : (L * S₀ * Lᵀ).PosDef := by
    simpa [Matrix.mul_assoc] using posDef_transpose_mul_posDef_mul_of_injective hS₀ hLt_inj
  let Q₁ := CFC.sqrt (L * S₀ * Lᵀ)
  let M₁ : Matrix (Fin 1) (Fin (d + d)) ℝ := Q₁⁻¹ * L
  let m₁ : EuclideanSpace ℝ (Fin 1) := -(M₁.toEuclideanLin (augFin x₀ x₁))
  let proj0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ w.ofLp 0
  let φ : EuclideanSpace ℝ (Fin (d + d)) → ℝ := fun z ↦ proj0 (M₁.toEuclideanLin z + m₁)
  have hpush_vec : (multivariateGaussian (augFin x₀ x₁) S₀).map
      (fun z ↦ M₁.toEuclideanLin z + m₁) = multivariateGaussian 0 1 := by
    rw [multivariateGaussian_map_toEuclideanLin_add (augFin x₀ x₁) hS₀.posSemidef M₁ m₁,
      show M₁.toEuclideanLin (augFin x₀ x₁) + m₁ = 0 from add_neg_cancel _,
      show M₁ * S₀ * M₁ᵀ = Q₁⁻¹ * (L * S₀ * Lᵀ) * (Q₁⁻¹)ᵀ by
        simp [M₁, transpose_mul, Matrix.mul_assoc],
      (isLeftSqrtFactor_cfc_sqrt hC₁.posSemidef).inv_mul_mul_inv_transpose hC₁]
  have hpush : (multivariateGaussian (augFin x₀ x₁) S₀).map φ = gaussianReal 0 1 := by
    have hφ : φ = proj0 ∘ (fun z ↦ M₁.toEuclideanLin z + m₁) := rfl
    have hproj0 : Measurable proj0 :=
      (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)
    have haff : Measurable (fun z ↦ M₁.toEuclideanLin z + m₁) :=
      M₁.toEuclideanLin.toContinuousLinearMap.measurable.add measurable_const
    rw [hφ, ← Measure.map_map hproj0 haff, hpush_vec,
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map hproj0 (WithLp.measurable_toLp 2 _)]
    simpa [proj0, Function.comp_def] using
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
  have hae_const : φ =ᵐ[multivariateGaussian (augFin x₀ x₁) S₀] fun _ ↦ m₁.ofLp 0 := by
    filter_upwards [hdiag_ae] with z hz
    have hLz : L.toEuclideanLin z = 0 := by
      ext i; rw [Fin.eq_zero i, hL_eval z, hz, sub_self]; rfl
    have hMz : M₁.toEuclideanLin z = 0 := by
      have hcomp : M₁.toEuclideanLin z = Q₁⁻¹.toEuclideanLin (L.toEuclideanLin z) :=
        (toEuclideanLin_comp_apply Q₁⁻¹ L z).symm
      rw [hcomp, hLz, map_zero]
    change (M₁.toEuclideanLin z + m₁).ofLp 0 = m₁.ofLp 0
    rw [hMz, zero_add]
  have hdirac : gaussianReal 0 1 = Measure.dirac (m₁.ofLp 0) := by
    rw [← hpush, Measure.map_congr hae_const, Measure.map_const, measure_univ, one_smul]
  have h0 : (gaussianReal 0 1) ({m₁.ofLp 0} : Set ℝ) = 0 := by
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero,
      MeasureTheory.setIntegral_measure_zero _ Real.volume_singleton, ENNReal.ofReal_zero]
  have h1 : (gaussianReal 0 1) ({m₁.ofLp 0} : Set ℝ) = 1 := by
    rw [hdirac, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  exact zero_ne_one (h0.symm.trans h1)

/-- Error-propagation matrix $U_m$ of the second-degree method under diagonal (`CORR`)
initialization $x_1 = x_0$: $U_0 = U_1 = I_d$ and $U_{m+2} = G U_{m+1} + H U_m$. -/
def secondDegreeCorrProp {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | 1 => 1
  | m + 2 => G * secondDegreeCorrProp G H (m + 1) + H * secondDegreeCorrProp G H m

private lemma secondDegreeIterate_corr_sub {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ)
    {k x : EuclideanSpace ℝ (Fin d)} (hk : k = toEuclideanCLM (𝕜 := ℝ) (1 - G - H) x)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    x - secondDegreeIterate G H k x₀ x₀ m =
      toEuclideanCLM (𝕜 := ℝ) (secondDegreeCorrProp G H m) (x - x₀) := by
  have hpair : ∀ n,
      (x - secondDegreeIterate G H k x₀ x₀ n =
        toEuclideanCLM (𝕜 := ℝ) (secondDegreeCorrProp G H n) (x - x₀)) ∧
      (x - secondDegreeIterate G H k x₀ x₀ (n + 1) =
        toEuclideanCLM (𝕜 := ℝ) (secondDegreeCorrProp G H (n + 1)) (x - x₀)) := by
    intro n
    induction n with
    | zero => simp [secondDegreeCorrProp]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hstep : secondDegreeIterate G H k x₀ x₀ (n + 1 + 1) =
          toEuclideanCLM (𝕜 := ℝ) G (secondDegreeIterate G H k x₀ x₀ (n + 1)) +
            toEuclideanCLM (𝕜 := ℝ) H (secondDegreeIterate G H k x₀ x₀ n) +
            (x - toEuclideanCLM (𝕜 := ℝ) G x - toEuclideanCLM (𝕜 := ℝ) H x) := by
        rw [secondDegreeIterate_succ_succ, secondDegreeStep_def, hk, map_sub, map_sub, map_one,
          sub_apply, sub_apply, one_apply_eq_self]
      have hlin : x - (toEuclideanCLM (𝕜 := ℝ) G (secondDegreeIterate G H k x₀ x₀ (n + 1)) +
          toEuclideanCLM (𝕜 := ℝ) H (secondDegreeIterate G H k x₀ x₀ n) +
          (x - toEuclideanCLM (𝕜 := ℝ) G x - toEuclideanCLM (𝕜 := ℝ) H x)) =
          toEuclideanCLM (𝕜 := ℝ) G (x - secondDegreeIterate G H k x₀ x₀ (n + 1)) +
          toEuclideanCLM (𝕜 := ℝ) H (x - secondDegreeIterate G H k x₀ x₀ n) := by
        rw [map_sub, map_sub]; abel
      rw [hstep, hlin, ih.1, ih.2, secondDegreeCorrProp, map_add, map_mul, map_mul, add_apply,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
  exact (hpair m).1

/-- Marginal $d$-dimensional nonsingular strong calibration of the second-degree method under `CORR`
initialization $x_1 = x_0 \sim \mathcal{N}(x_0, S_0)$ whenever each propagation matrix
`secondDegreeCorrProp G H m` ($m > 0$) is a unit. -/
theorem isStronglyCalibratedNonsingular_secondDegreeIterate_corr {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    (A G H : Matrix (Fin d) (Fin d) ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hfp : ∀ᵐ x ∂multivariateGaussian x₀ S₀,
      k (toEuclideanCLM (𝕜 := ℝ) A x) = toEuclideanCLM (𝕜 := ℝ) (1 - G - H) x)
    (hU : ∀ m > 0, IsUnit (secondDegreeCorrProp G H m)) :
    IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A
      (fun m b ↦ secondDegreeIterate G H (k b) x₀ x₀ m)
      (fun m _ ↦ secondDegreeCorrProp G H m * S₀ * (secondDegreeCorrProp G H m)ᵀ) := by
  rw [isStronglyCalibratedNonsingular_iff]; intro m hm
  let U := secondDegreeCorrProp G H m
  have hU_m := hU m hm
  have hpd : (U * S₀ * Uᵀ).PosDef := by
    simpa [stationaryCov_def] using posDef_stationaryCov hS₀ hU_m 1
  have hL : IsLeftSqrtFactor (U * CFC.sqrt S₀) (U * S₀ * Uᵀ) := by
    simpa [stationaryCov_def] using isLeftSqrtFactor_pow_mul_cfc_sqrt U hS₀.posSemidef 1
  let Z := fun x ↦ x - secondDegreeIterate G H (k (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ x₀ m
  have hae_Z : Z =ᵐ[multivariateGaussian x₀ S₀]
      fun x ↦ toEuclideanCLM (𝕜 := ℝ) U (x - x₀) :=
    hfp.mono fun x hx ↦ secondDegreeIterate_corr_sub G H hx x₀ m
  have hZ : AEMeasurable Z (multivariateGaussian x₀ S₀) :=
    ((toEuclideanCLM (𝕜 := ℝ) U).measurable.comp
      (measurable_id.sub measurable_const)).aemeasurable.congr hae_Z.symm
  refine ⟨fun _ ↦ hpd, (map_inv_sqrtFactor_eq_stdGaussian_iff _ hZ hpd hL).mp ?_⟩
  have hae : (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (U * CFC.sqrt S₀)⁻¹ (Z x)) =ᵐ[
      multivariateGaussian x₀ S₀] fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)⁻¹ (x - x₀) := by
    filter_upwards [hfp] with x hx
    rw [show Z x = x - secondDegreeIterate G H (k (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ x₀ m
        from rfl,
      secondDegreeIterate_corr_sub G H hx x₀ m,
      matrix_mul_inv_of_isUnit hU_m ((isLeftSqrtFactor_cfc_sqrt hS₀.posSemidef).isUnit hS₀),
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.mul_assoc, matrix_inv_mul_self hU_m, Matrix.mul_one]
  rw [Measure.map_congr hae, multivariateGaussian_map_inv_cfc_sqrt_sub x₀ hS₀]

private lemma reindex_mul_reindex {d : ℕ} (X Y : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    Matrix.reindex (finSumFinEquiv (m := d) (n := d)) (finSumFinEquiv (m := d) (n := d)) X *
      Matrix.reindex (finSumFinEquiv (m := d) (n := d)) (finSumFinEquiv (m := d) (n := d)) Y =
      Matrix.reindex (finSumFinEquiv (m := d) (n := d)) (finSumFinEquiv (m := d) (n := d))
        (X * Y) := by
  simp only [Matrix.reindex_apply]
  exact Matrix.submatrix_mul_equiv X Y _ (finSumFinEquiv (m := d) (n := d)).symm _

private lemma corrAug_Jext_mul (d : ℕ) :
    Matrix.reindex (finSumFinEquiv (m := d) (n := d)) (finSumFinEquiv (m := d) (n := d))
        (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 1 1) *
      Matrix.reindex (finSumFinEquiv (m := d) (n := d)) (finSumFinEquiv (m := d) (n := d))
        (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 (-1) 1) = 1 := by
  have hblk : Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 1 1 *
      Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 (-1) 1 =
      (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) := by
    rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  rw [reindex_mul_reindex, hblk]
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma corrAug_R₀_inj {d : ℕ} {Q : Matrix (Fin (d + d)) (Fin (d + d)) ℝ} (hQ : IsUnit Q)
    (R₀ : Matrix (Fin (d + d)) (Fin d) ℝ)
    (hR₀ : ∀ i j, R₀ i j = Q i (finSumFinEquiv (Sum.inl j))) :
    Function.Injective R₀.mulVecLin := by
  intro u v huv
  change R₀ *ᵥ u = R₀ *ᵥ v at huv
  have huv' : R₀ *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  let w : Fin (d + d) → ℝ := fun idx ↦ match finSumFinEquiv.symm idx with
    | Sum.inl j => (u - v) j
    | Sum.inr _ => 0
  have hQw : Q *ᵥ w = 0 := by
    ext i
    rw [mulVec, dotProduct]
    have hsum : (∑ idx : Fin (d + d), Q i idx * w idx) = (R₀ *ᵥ (u - v)) i := by
      rw [← Fintype.sum_equiv finSumFinEquiv (fun s : Fin d ⊕ Fin d ↦
          Q i (finSumFinEquiv s) * w (finSumFinEquiv s))
          (fun idx ↦ Q i idx * w idx) fun _ ↦ rfl, Fintype.sum_sum_type]
      simp only [w, Equiv.symm_apply_apply, mul_zero, Finset.sum_const_zero, add_zero]
      simp_rw [← hR₀ i]; rfl
    rw [hsum, huv']
  have hw0 := Matrix.mulVec_injective_of_isUnit hQ (hQw.trans (mulVec_zero _).symm)
  ext j
  have hj := congr_fun hw0 (finSumFinEquiv (Sum.inl j))
  simp only [w, Equiv.symm_apply_apply, Pi.zero_apply] at hj
  exact sub_eq_zero.mp hj

private lemma corrAug_N₀_inj {d : ℕ} {Q : Matrix (Fin (d + d)) (Fin (d + d)) ℝ}
    (hQinv : IsUnit Q⁻¹) (N₀ : Matrix (Fin (d + d)) (Fin ((d + d) - d)) ℝ)
    (hN₀ : ∀ i j, N₀ i j = Q⁻¹ (finSumFinEquiv (Sum.inr (Fin.cast (by omega) j))) i) :
    Function.Injective N₀.mulVecLin := by
  intro u v huv
  change N₀ *ᵥ u = N₀ *ᵥ v at huv
  have huv' : N₀ *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  let w : Fin (d + d) → ℝ := fun idx ↦ match finSumFinEquiv.symm idx with
    | Sum.inl _ => 0
    | Sum.inr k => (u - v) (Fin.cast (by omega) k)
  have hQw : (Q⁻¹)ᵀ *ᵥ w = 0 := by
    ext i
    rw [mulVec, dotProduct]
    have hsum : (∑ idx : Fin (d + d), (Q⁻¹)ᵀ i idx * w idx) = (N₀ *ᵥ (u - v)) i := by
      rw [← Fintype.sum_equiv finSumFinEquiv (fun s : Fin d ⊕ Fin d ↦
          (Q⁻¹)ᵀ i (finSumFinEquiv s) * w (finSumFinEquiv s))
          (fun idx ↦ (Q⁻¹)ᵀ i idx * w idx) fun _ ↦ rfl, Fintype.sum_sum_type]
      simp only [w, Equiv.symm_apply_apply, mul_zero, Finset.sum_const_zero, zero_add]
      rw [mulVec, dotProduct]
      refine Fintype.sum_equiv (Fin.castOrderIso (by omega : d = (d + d) - d)).toEquiv
        _ _ fun k ↦ ?_
      simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
        transpose_apply, hN₀ i, Fin.cast_cast, Fin.cast_eq_self]
    rw [hsum, huv']
  have hw0 := Matrix.mulVec_injective_of_isUnit (isUnit_transpose_of_isUnit hQinv)
    (hQw.trans (mulVec_zero _).symm)
  ext j
  have hj := congr_fun hw0 (finSumFinEquiv (Sum.inr (Fin.cast (by omega) j)))
  simp only [w, Equiv.symm_apply_apply, Fin.cast_cast, Fin.cast_eq_self, Pi.zero_apply] at hj
  exact sub_eq_zero.mp hj

private lemma corrAug_NR_zero {d : ℕ} {Q : Matrix (Fin (d + d)) (Fin (d + d)) ℝ} (hQ : IsUnit Q)
    (R₀ : Matrix (Fin (d + d)) (Fin d) ℝ) (N₀ : Matrix (Fin (d + d)) (Fin ((d + d) - d)) ℝ)
    (hR₀ : ∀ i j, R₀ i j = Q i (finSumFinEquiv (Sum.inl j)))
    (hN₀ : ∀ i j, N₀ i j = Q⁻¹ (finSumFinEquiv (Sum.inr (Fin.cast (by omega) j))) i) :
    N₀ᵀ * R₀ = 0 := by
  ext j l
  rw [Matrix.mul_apply]
  have hmul : (∑ i : Fin (d + d), (N₀ᵀ) j i * R₀ i l) =
      (Q⁻¹ * Q) (finSumFinEquiv (Sum.inr (Fin.cast (by omega) j)))
        (finSumFinEquiv (Sum.inl l)) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [transpose_apply, hN₀ i j, hR₀ i l]
  rw [hmul, matrix_inv_mul_self hQ,
    one_apply_ne (fun h ↦ Sum.inr_ne_inl (finSumFinEquiv.injective h))]
  rfl

private lemma corrAug_basis_rank_ker {d : ℕ}
    {GAug : Matrix (Fin (d + d)) (Fin (d + d)) ℝ} (hGAug : IsUnit GAug)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (m : ℕ) :
    ∃ (R₀ : Matrix (Fin (d + d)) (Fin d) ℝ)
      (N₀ : Matrix (Fin (d + d)) (Fin ((d + d) - d)) ℝ),
      R₀ = GAug ^ m * augDiagMat d ∧
      Function.Injective R₀.mulVecLin ∧
      (stationaryCov GAug (corrAugCov S₀) m).PosSemidef ∧
      (stationaryCov GAug (corrAugCov S₀) m).rank = d ∧
      LinearMap.range R₀.mulVecLin =
        LinearMap.range (stationaryCov GAug (corrAugCov S₀) m).mulVecLin ∧
      LinearMap.range N₀.mulVecLin =
        LinearMap.ker (stationaryCov GAug (corrAugCov S₀) m).mulVecLin ∧
      N₀ᵀ * R₀ = 0 := by
  let Jext : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 1 1)
  let Jinv : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 (-1) 1)
  let Q := GAug ^ m * Jext
  have hQ_unit : IsUnit Q :=
    (hGAug.pow m).mul (isUnit_iff_exists_inv.mpr ⟨Jinv, corrAug_Jext_mul d⟩)
  have hQinv_unit : IsUnit Q⁻¹ := isUnit_iff_exists_inv.mpr ⟨Q, matrix_inv_mul_self hQ_unit⟩
  let R₀ : Matrix (Fin (d + d)) (Fin d) ℝ := GAug ^ m * augDiagMat d
  let N₀ : Matrix (Fin (d + d)) (Fin ((d + d) - d)) ℝ :=
    Matrix.of fun i j ↦ (Q⁻¹) (finSumFinEquiv (Sum.inr (Fin.cast (by omega) j))) i
  have hR₀_eq : ∀ i j, R₀ i j = Q i (finSumFinEquiv (Sum.inl j)) := fun i j ↦ by
    simp only [R₀, Q, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ congrArg _ ?_
    cases hs : finSumFinEquiv.symm t with
    | inl u => simp [Jext, augDiagMat, Matrix.reindex_apply, hs, Matrix.one_apply]
    | inr u => simp [Jext, augDiagMat, Matrix.reindex_apply, hs, Matrix.one_apply]
  have hN₀_eq : ∀ i j, N₀ i j = Q⁻¹ (finSumFinEquiv (Sum.inr (Fin.cast (by omega) j))) i :=
    fun _ _ ↦ rfl
  have hR₀_inj : Function.Injective R₀.mulVecLin := corrAug_R₀_inj hQ_unit R₀ hR₀_eq
  have hN₀_inj : Function.Injective N₀.mulVecLin := corrAug_N₀_inj hQinv_unit N₀ hN₀_eq
  have hcov_eq : stationaryCov GAug (corrAugCov S₀) m = R₀ * S₀ * R₀ᵀ := by
    simp only [stationaryCov_def, corrAugCov, R₀, transpose_mul, Matrix.mul_assoc]
  have hpsd : (stationaryCov GAug (corrAugCov S₀) m).PosSemidef := by
    rw [hcov_eq]; exact posSemidef_mul_mul_transpose hS₀.posSemidef R₀
  have hrange : LinearMap.range R₀.mulVecLin =
      LinearMap.range (stationaryCov GAug (corrAugCov S₀) m).mulVecLin := by
    rw [hcov_eq, range_mul_posDef_mul_transpose hS₀ R₀]
  have hrank : (stationaryCov GAug (corrAugCov S₀) m).rank = d := by
    rw [Matrix.rank, ← hrange, LinearMap.finrank_range_of_inj hR₀_inj, Module.finrank_fin_fun]
  have hNR : N₀ᵀ * R₀ = 0 := corrAug_NR_zero hQ_unit R₀ N₀ hR₀_eq hN₀_eq
  have hRN : R₀ᵀ * N₀ = 0 := by
    have ht := congrArg transpose hNR
    rw [transpose_mul, transpose_transpose, transpose_zero] at ht
    exact ht
  have hker : LinearMap.range N₀.mulVecLin =
      LinearMap.ker (stationaryCov GAug (corrAugCov S₀) m).mulVecLin := by
    rw [hcov_eq, ker_mul_posDef_mul_transpose hS₀ R₀]
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hRN, zero_mulVec]
    · rw [LinearMap.finrank_range_of_inj hN₀_inj, Module.finrank_fin_fun]
      have hadd := LinearMap.finrank_range_add_finrank_ker R₀ᵀ.mulVecLin
      rw [Module.finrank_fin_fun] at hadd
      change R₀ᵀ.rank + Module.finrank ℝ (LinearMap.ker R₀ᵀ.mulVecLin) = d + d at hadd
      have hR₀_rank : R₀ᵀ.rank = d := by
        rw [Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hR₀_inj,
          Module.finrank_fin_fun]
      omega
  exact ⟨R₀, N₀, rfl, hR₀_inj, hpsd, hrank, hrange, hker, hNR⟩

private lemma corrAug_step_props {d : ℕ}
    {GAug : Matrix (Fin (d + d)) (Fin (d + d)) ℝ} (hGAug : IsUnit GAug)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (m : ℕ) :
    ∃ (R₀ : Matrix (Fin (d + d)) (Fin d) ℝ)
      (N₀ : Matrix (Fin (d + d)) (Fin ((d + d) - d)) ℝ)
      (L : Matrix (Fin d) (Fin d) ℝ),
      R₀ = GAug ^ m * augDiagMat d ∧
      (stationaryCov GAug (corrAugCov S₀) m).PosSemidef ∧
      (stationaryCov GAug (corrAugCov S₀) m).rank = d ∧
      LinearMap.range R₀.mulVecLin =
        LinearMap.range (stationaryCov GAug (corrAugCov S₀) m).mulVecLin ∧
      LinearMap.range N₀.mulVecLin =
        LinearMap.ker (stationaryCov GAug (corrAugCov S₀) m).mulVecLin ∧
      (R₀ᵀ * stationaryCov GAug (corrAugCov S₀) m * R₀).PosDef ∧
      IsLeftSqrtFactor L (R₀ᵀ * stationaryCov GAug (corrAugCov S₀) m * R₀) ∧
      N₀ᵀ * R₀ = 0 ∧
      L⁻¹ * (R₀ᵀ * R₀) = (CFC.sqrt S₀)⁻¹ := by
  obtain ⟨R₀, N₀, hR₀_def, hR₀_inj, hpsd, hrank, hrange, hker, hNR⟩ :=
    corrAug_basis_rank_ker hGAug hS₀ m
  have hcov_eq : stationaryCov GAug (corrAugCov S₀) m = R₀ * S₀ * R₀ᵀ := by
    rw [hR₀_def]
    simp only [stationaryCov_def, corrAugCov, transpose_mul, Matrix.mul_assoc]
  have hGmat : (R₀ᵀ * R₀).PosDef := by
    have h1 : (R₀ᵀ * (1 : Matrix (Fin (d + d)) (Fin (d + d)) ℝ) * R₀).PosDef :=
      posDef_transpose_mul_posDef_mul_of_injective Matrix.PosDef.one hR₀_inj
    rwa [Matrix.mul_one] at h1
  have hpd_proj : (R₀ᵀ * stationaryCov GAug (corrAugCov S₀) m * R₀).PosDef := by
    let B := (R₀ᵀ * R₀)ᵀ
    have hB_inj : Function.Injective B.mulVecLin :=
      mulVec_injective_of_isUnit (isUnit_transpose_of_isUnit hGmat.isUnit)
    have hcov_proj : R₀ᵀ * stationaryCov GAug (corrAugCov S₀) m * R₀ = Bᵀ * S₀ * B := by
      rw [hcov_eq]
      simp [B, transpose_mul, Matrix.mul_assoc]
    rw [hcov_proj]
    exact posDef_transpose_mul_posDef_mul_of_injective hS₀ hB_inj
  let L := (R₀ᵀ * R₀) * CFC.sqrt S₀
  have hL : IsLeftSqrtFactor L (R₀ᵀ * stationaryCov GAug (corrAugCov S₀) m * R₀) := by
    rw [isLeftSqrtFactor_iff, hcov_eq]
    have hSS : CFC.sqrt S₀ * (CFC.sqrt S₀)ᵀ = S₀ :=
      (isLeftSqrtFactor_iff _ _).mp (isLeftSqrtFactor_cfc_sqrt hS₀.posSemidef)
    calc L * Lᵀ = (R₀ᵀ * R₀) * (CFC.sqrt S₀ * (CFC.sqrt S₀)ᵀ) * (R₀ᵀ * R₀) := by
          simp [L, transpose_mul, Matrix.mul_assoc]
      _ = R₀ᵀ * (R₀ * S₀ * R₀ᵀ) * R₀ := by rw [hSS]; simp [Matrix.mul_assoc]
  have hL_inv : L⁻¹ * (R₀ᵀ * R₀) = (CFC.sqrt S₀)⁻¹ := by
    dsimp [L]
    rw [matrix_mul_inv_of_isUnit hGmat.isUnit
        ((isLeftSqrtFactor_cfc_sqrt hS₀.posSemidef).isUnit hS₀),
      Matrix.mul_assoc, matrix_inv_mul_self hGmat.isUnit, Matrix.mul_one]
  exact ⟨R₀, N₀, L, hR₀_def, hpsd, hrank, hrange, hker, hpd_proj, hL, hNR, hL_inv⟩

/-- Singular strong calibration (`rank = d < d + d`) of the augmented second-degree method under
the `CORR` prior `(multivariateGaussian x₀ S₀).map (fun x ↦ augFin x x)` whenever `0 < d`,
`S₀.PosDef`, `IsUnit H`, and `k (A x) = (1 - G - H) x` a.s. -/
theorem isStronglyCalibratedSingular_secondDegreeAug_corr {d : ℕ} (hd : 0 < d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    (A G H : Matrix (Fin d) (Fin d) ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hfp : ∀ᵐ x ∂multivariateGaussian x₀ S₀,
      k (toEuclideanCLM (𝕜 := ℝ) A x) = toEuclideanCLM (𝕜 := ℝ) (1 - G - H) x)
    (hH : IsUnit H) :
    IsStronglyCalibratedSingular (r := d)
      ((multivariateGaussian x₀ S₀).map (fun x ↦ augFin x x))
      (augBlockDiag A)
      (fun m bAug ↦ stationaryIterate (secondDegreeAugGFin G H) (kAug k bAug) (augFin x₀ x₀) m)
      (stationaryCov (secondDegreeAugGFin G H) (corrAugCov S₀)) := by
  let μ₀ := multivariateGaussian x₀ S₀
  let diag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + d)) := fun x ↦ augFin x x
  let fstProj : EuclideanSpace ℝ (Fin (d + d)) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (fun i ↦ z.ofLp (finSumFinEquiv (Sum.inl i)))
  let μcorr := μ₀.map diag
  let GAug := secondDegreeAugGFin G H
  have hGAug : IsUnit GAug := (isUnit_secondDegreeAugGFin_iff G H).mpr hH
  have hdiag_cont : Continuous diag := continuous_augFin.comp (continuous_id.prodMk continuous_id)
  have hfst_cont : Continuous fstProj :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (EuclideanSpace.proj (finSumFinEquiv (Sum.inl i))).continuous)
  have hfst_diag : ∀ x, fstProj (diag x) = x := fun x ↦ by
    ext i
    change (augFin x x).ofLp (finSumFinEquiv (Sum.inl i)) = x.ofLp i
    rw [augFin_def, augVec_def, WithLp.ofLp_toLp, Equiv.symm_apply_apply]; rfl
  have hrange_eq : Set.range diag = {z | diag (fstProj z) = z} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩; simp [hfst_diag]
    · intro hz; exact ⟨fstProj z, hz⟩
  have hrange_meas : MeasurableSet (Set.range diag) := by
    rw [hrange_eq]
    exact (isClosed_eq (hdiag_cont.comp hfst_cont) continuous_id).measurableSet
  obtain ⟨B, hB_sub, hB_meas, hB_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hfp)
  let B' : Set (EuclideanSpace ℝ (Fin (d + d))) := (fstProj ⁻¹' B) ∪ (Set.range diag)ᶜ
  have hB'_meas : MeasurableSet B' :=
    (hB_meas.preimage hfst_cont.measurable).union hrange_meas.compl
  have hpre_B' : diag ⁻¹' B' = B := by
    ext x
    constructor
    · rintro (hx | hx)
      · simpa [hfst_diag] using hx
      · exact False.elim (hx ⟨x, rfl⟩)
    · intro hx; exact Or.inl (by simpa [hfst_diag] using hx)
  have hB'_null : μcorr B' = 0 := by
    rw [show μcorr = μ₀.map diag from rfl, Measure.map_apply hdiag_cont.measurable hB'_meas,
      hpre_B', hB_null]
  refine isStronglyCalibratedSingular_of_basis hd (by omega) μcorr (augBlockDiag A)
    _ (stationaryCov GAug (corrAugCov S₀)) fun m _ ↦ ?_
  obtain ⟨R₀, N₀, L, hR₀_def, hpsd, hrank, hrange, hker, hpd_proj, hL, hNR, hL_inv⟩ :=
    corrAug_step_props hGAug hS₀ m
  have herr_outside : ∀ z, z ∉ B' →
      z - stationaryIterate GAug
        (kAug k (toEuclideanCLM (𝕜 := ℝ) (augBlockDiag A) z)) (augFin x₀ x₀) m =
        R₀.toEuclideanLin (fstProj z - x₀) := by
    intro z hz
    have hz_range : z ∈ Set.range diag := by
      by_contra hnot; exact hz (Or.inr hnot)
    have hzx : z = diag (fstProj z) := by
      rw [hrange_eq, Set.mem_ofPred_eq] at hz_range
      exact hz_range.symm
    have hfst_not : fstProj z ∉ B := fun hmem ↦ hz (Or.inl hmem)
    have hx : k (toEuclideanCLM (𝕜 := ℝ) A (fstProj z)) =
        toEuclideanCLM (𝕜 := ℝ) (1 - G - H) (fstProj z) := by
      by_contra hne
      exact hfst_not (hB_sub hne)
    conv_lhs => rw [hzx]
    dsimp only [diag]
    rw [kAug_augBlockDiag_diag]
    have hfp_x : IsFixedPointConsistent GAug
        (augFin 0 (k (toEuclideanCLM (𝕜 := ℝ) A (fstProj z)))) (augFin (fstProj z) (fstProj z)) :=
      (isFixedPointConsistent_secondDegreeAugFin_iff G H _ (fstProj z)).mpr hx
    rw [stationaryIterate_error_eq hfp_x (augFin x₀ x₀) m,
      show augFin (fstProj z) (fstProj z) - augFin x₀ x₀ =
          augFin (fstProj z - x₀) (fstProj z - x₀) by
        ext i; simp [augFin_def, augVec_def]; cases finSumFinEquiv.symm i <;> rfl,
      ← augDiagMat_toEuclideanLin d (fstProj z - x₀), hR₀_def]
    exact toEuclideanLin_comp_apply (GAug ^ m) (augDiagMat d) (fstProj z - x₀)
  have hz_not_B'_ae : ∀ᵐ z ∂μcorr, z ∉ B' := compl_mem_ae_iff.mpr hB'_null
  have hae_Z : (fun z : EuclideanSpace ℝ (Fin (d + d)) ↦
      R₀ᵀ.toEuclideanLin (z - stationaryIterate GAug
        (kAug k (toEuclideanCLM (𝕜 := ℝ) (augBlockDiag A) z)) (augFin x₀ x₀) m)) =ᵐ[μcorr]
      fun z ↦ R₀ᵀ.toEuclideanLin (R₀.toEuclideanLin (fstProj z - x₀)) := by
    filter_upwards [hz_not_B'_ae] with z hz
    rw [herr_outside z hz]
  have hZ_cont : Continuous (fun z : EuclideanSpace ℝ (Fin (d + d)) ↦
      R₀ᵀ.toEuclideanLin (R₀.toEuclideanLin (fstProj z - x₀))) :=
    R₀ᵀ.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (R₀.toEuclideanLin.toContinuousLinearMap.continuous.comp (hfst_cont.sub continuous_const))
  have hZ_aemeas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin (d + d)) ↦
      R₀ᵀ.toEuclideanLin (z - stationaryIterate GAug
        (kAug k (toEuclideanCLM (𝕜 := ℝ) (augBlockDiag A) z)) (augFin x₀ x₀) m)) μcorr :=
    hZ_cont.measurable.aemeasurable.congr hae_Z.symm
  refine ⟨hpsd, hrank, R₀, N₀, hrange, hker, hpd_proj, ?_, ?_⟩
  · rw [← map_inv_sqrtFactor_eq_stdGaussian_iff μcorr hZ_aemeas hpd_proj hL]
    have hae_L : (fun z : EuclideanSpace ℝ (Fin (d + d)) ↦ toEuclideanCLM (𝕜 := ℝ) L⁻¹
        (R₀ᵀ.toEuclideanLin (z - stationaryIterate GAug
          (kAug k (toEuclideanCLM (𝕜 := ℝ) (augBlockDiag A) z)) (augFin x₀ x₀) m))) =ᵐ[μcorr]
        fun z ↦ toEuclideanCLM (𝕜 := ℝ) L⁻¹
          (R₀ᵀ.toEuclideanLin (R₀.toEuclideanLin (fstProj z - x₀))) :=
      hae_Z.mono fun z hz ↦ congrArg (toEuclideanCLM (𝕜 := ℝ) L⁻¹) hz
    have hL_meas : Measurable (fun z : EuclideanSpace ℝ (Fin (d + d)) ↦
        toEuclideanCLM (𝕜 := ℝ) L⁻¹
          (R₀ᵀ.toEuclideanLin (R₀.toEuclideanLin (fstProj z - x₀)))) :=
      (toEuclideanCLM (𝕜 := ℝ) L⁻¹).measurable.comp hZ_cont.measurable
    rw [Measure.map_congr hae_L,
      show μcorr = μ₀.map diag from rfl,
      Measure.map_map hL_meas hdiag_cont.measurable]
    have hcomp_eq : (fun z ↦ toEuclideanCLM (𝕜 := ℝ) L⁻¹
        (R₀ᵀ.toEuclideanLin (R₀.toEuclideanLin (fstProj z - x₀)))) ∘ diag =
        fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)⁻¹ (x - x₀) := by
      funext x
      dsimp only [Function.comp_apply]
      rw [hfst_diag, toEuclideanLin_comp_apply]
      change L⁻¹.toEuclideanLin ((R₀ᵀ * R₀).toEuclideanLin (x - x₀)) =
        (CFC.sqrt S₀)⁻¹.toEuclideanLin (x - x₀)
      rw [toEuclideanLin_comp_apply, hL_inv]
    rw [hcomp_eq, multivariateGaussian_map_inv_cfc_sqrt_sub x₀ hS₀]
  · refine ae_iff.mpr (measure_mono_null (fun z hz ↦ ?_) hB'_null)
    by_contra hnot
    apply hz
    rw [herr_outside z hnot, toEuclideanLin_comp_apply, hNR, map_zero, LinearMap.zero_apply]


private lemma d1_secondDegree_aug_props :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let G : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let H : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
    IsUnit A ∧ IsUnit H ∧ IsUnit (secondDegreeAugGFin G H) ∧
      (secondDegreeAugGFin G H).IsDiagonalizable ∧
      IsComplexDiagonalizable (secondDegreeAugGFin G H) ∧
      spectralRadius ℂ ((secondDegreeAugGFin G H).map Complex.ofReal) < 1 := by
  let G : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let H : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
  let M := secondDegreeAugGFin G H
  have hH : IsUnit H :=
    ⟨⟨(1 / 4 : ℝ) • 1, (4 : ℝ) • 1, by simp [smul_smul], by simp [smul_smul]⟩, rfl⟩
  have hM : IsUnit M := (isUnit_secondDegreeAugGFin_iff G H).mpr hH
  have hM_entries : M 0 0 = 0 ∧ M 0 1 = 1 ∧ M 1 0 = 1 / 4 ∧ M 1 1 = 1 / 2 := by
    have hs0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
    have hs1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [M, secondDegreeAugGFin_def, secondDegreeAugG_def, Matrix.reindex_apply,
        hs0, hs1, G, H]
  let r₁ : ℝ := (1 + Real.sqrt 5) / 4
  let r₂ : ℝ := (1 - Real.sqrt 5) / 4
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr₁_eq : r₁ ^ 2 = (1 / 2 : ℝ) * r₁ + 1 / 4 := by dsimp [r₁]; nlinarith [hsq5]
  have hr₂_eq : r₂ ^ 2 = (1 / 2 : ℝ) * r₂ + 1 / 4 := by dsimp [r₂]; nlinarith [hsq5]
  let P : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ := Matrix.of ![![1, 1], ![r₁, r₂]]
  let Pinv : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ :=
    (-(2 / Real.sqrt 5) : ℝ) • Matrix.of ![![r₂, -1], ![-r₁, 1]]
  have hsqrt5_ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hP_mul : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two, r₁, r₂] <;>
      field_simp [hsqrt5_ne] <;> linarith [hsq5]
  have hM_diag : M.IsDiagonalizable := by
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mpr ⟨Pinv, hP_mul⟩
    refine ⟨u, ![r₁, r₂], ?_⟩
    have hPM : M * (u : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) =
        (u : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) * Matrix.diagonal ![r₁, r₂] := by
      rw [hu]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two, hM_entries.1, hM_entries.2.1,
          hM_entries.2.2.1, hM_entries.2.2.2]
      · simpa [pow_two, one_div, add_comm] using hr₁_eq.symm
      · simpa [pow_two, one_div, add_comm] using hr₂_eq.symm
    rw [Matrix.mul_assoc, hPM, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul]
  have hCD : IsComplexDiagonalizable M := IsDiagonalizable.isComplexDiagonalizable hM_diag
  have hsr : spectralRadius ℂ (M.map Complex.ofReal) < 1 := by
    have hlt_56 : ∀ c : ℝ, c = r₁ ∨ c = r₂ → |c| ≤ 5 / 6 := by
      have h5_lt : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      rintro c (rfl | rfl) <;> rw [abs_le] <;> dsimp [r₁, r₂] <;> constructor <;> linarith
    rw [spectralRadius_eq_of_unital]
    have hsup : (⨆ k ∈ spectrum ℂ (M.map Complex.ofReal), (‖k‖₊ : ℝ≥0∞)) ≤
        ENNReal.ofReal (5 / 6) := by
      refine iSup₂_le fun k hk ↦ ?_
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not, Matrix.det_fin_two] at hk
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        sub_zero, Matrix.map_apply, hM_entries.1, hM_entries.2.1,
        hM_entries.2.2.1, hM_entries.2.2.2, Complex.ofReal_zero, Complex.ofReal_one] at hk
      push_cast at hk
      norm_num at hk
      have hfac : (k - (r₁ : ℂ)) * (k - (r₂ : ℂ)) = 0 := by
        have hsum_r : r₁ + r₂ = 1 / 2 := by dsimp [r₁, r₂]; ring
        have hprod_r : r₁ * r₂ = -(1 / 4) := by dsimp [r₁, r₂]; nlinarith [hsq5]
        have hsum : (r₁ : ℂ) + (r₂ : ℂ) = 1 / 2 := by
          rw [← Complex.ofReal_add, hsum_r]; norm_num
        have hprod : (r₁ : ℂ) * (r₂ : ℂ) = -(1 / 4 : ℂ) := by
          rw [← Complex.ofReal_mul, hprod_r]; norm_num
        calc (k - (r₁ : ℂ)) * (k - (r₂ : ℂ))
            = k ^ 2 - ((r₁ : ℂ) + (r₂ : ℂ)) * k + (r₁ : ℂ) * (r₂ : ℂ) := by ring
          _ = k * (k - (1 / 2 : ℂ)) - (1 / 4 : ℂ) := by rw [hsum, hprod]; ring
          _ = 0 := by simpa [pow_two] using hk
      have hk_norm : ‖k‖ ≤ 5 / 6 := by
        rcases mul_eq_zero.mp hfac with h1 | h2
        · rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs]
          exact hlt_56 r₁ (Or.inl rfl)
        · rw [sub_eq_zero.mp h2, Complex.norm_real, Real.norm_eq_abs]
          exact hlt_56 r₂ (Or.inr rfl)
      rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num), ENNReal.coe_le_coe]
      exact Subtype.mk_le_mk.mpr hk_norm
    exact hsup.trans_lt <| by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      norm_num
  exact ⟨isUnit_one, hH, hM, hM_diag, hCD, hsr⟩

/-- Concrete `d = 1` (`Fin 2`) witness showing that under the `IID` second-degree prior
`x₀, x₁ ~ N(0, 1)` (with `IsUnit A`, `S₀ ≻ 0`, `IsUnit H`, real-diagonalizable `G̃`, and
`ρ(G̃) < 1`), both the lifted `ℝ²` augmented iteration (`m = 1`) and the marginal `1`-dimensional
iterate (`m = 2`) fail nonsingular strong calibration. -/
theorem exists_counterexample_secondDegree_iid_not_calibrated :
    ∃ (A S₀ G H : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : EuclideanSpace ℝ (Fin 1))
      (k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsUnit A ∧ S₀.PosDef ∧ IsUnit H ∧ IsUnit (secondDegreeAugGFin G H) ∧
      (secondDegreeAugGFin G H).IsDiagonalizable ∧
      IsComplexDiagonalizable (secondDegreeAugGFin G H) ∧
      spectralRadius ℂ ((secondDegreeAugGFin G H).map Complex.ofReal) < 1 ∧
      (∀ x, k (toEuclideanCLM (𝕜 := ℝ) A x) = toEuclideanCLM (𝕜 := ℝ) (1 - G - H) x) ∧
      ¬ IsStronglyCalibratedNonsingular ((multivariateGaussian x₀ S₀).map (fun x ↦ augFin x x))
          (augBlockDiag A)
          (fun m bAug ↦ stationaryIterate (secondDegreeAugGFin G H) (kAug k bAug) (augFin x₀ x₀) m)
          (fun m _ ↦ stationaryCov (secondDegreeAugGFin G H)
            (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks S₀ 0 0 S₀)) m) ∧
      ¬ IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A
          (fun m b ↦ secondDegreeIterate G H (k b) x₀ x₀ m)
          (fun m _ ↦ (stationaryCov (secondDegreeAugGFin G H)
            (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks S₀ 0 0 S₀))
            m).submatrix
            (fun i ↦ finSumFinEquiv (Sum.inl i)) (fun j ↦ finSumFinEquiv (Sum.inl j))) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let G : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let H : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun b ↦ (1 / 4 : ℝ) • b
  obtain ⟨hA, hH, hGAug, hdiag, hCD, hsr⟩ := d1_secondDegree_aug_props
  have hfp : ∀ x, k (toEuclideanCLM (𝕜 := ℝ) A x) = toEuclideanCLM (𝕜 := ℝ) (1 - G - H) x := by
    intro x; ext i; simp [A, G, H, k]; ring
  have hS₀_iid : Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks S₀ 0 0 S₀) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hs0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
    have hs1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₀, Matrix.reindex_apply, hs0, hs1]
  refine ⟨A, S₀, G, H, x₀, k, hA, Matrix.PosDef.one, hH, hGAug, hdiag, hCD, hsr, hfp, ?_, ?_⟩
  · intro hcal
    rw [hS₀_iid] at hcal
    obtain ⟨_, hwhite1⟩ := (isStronglyCalibratedNonsingular_iff _ _ _ _).mp hcal 1 Nat.one_pos
    let S₁ := stationaryCov (secondDegreeAugGFin G H) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
    let L : Matrix (Fin 2) (Fin 1) ℝ :=
      (CFC.sqrt S₁)⁻¹ * (secondDegreeAugGFin G H * augDiagMat 1)
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁)⁻¹
        (z - stationaryIterate (secondDegreeAugGFin G H)
          (kAug k (toEuclideanCLM (𝕜 := ℝ) (augBlockDiag A) z)) (augFin x₀ x₀) 1)) ∘
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ augFin x x) =
        fun x ↦ L.toEuclideanLin x := by
      funext x
      have haug0 : augFin x₀ x₀ = 0 := by
        ext i; simp [x₀, augFin_def, augVec_def]
      simp only [Function.comp_apply, stationaryIterate_succ, stationaryIterate_zero, haug0,
        map_zero, zero_add, kAug_augBlockDiag_diag]
      have hax : augFin x x - augFin 0 (k (toEuclideanCLM (𝕜 := ℝ) A x)) =
          (secondDegreeAugGFin G H * augDiagMat 1).toEuclideanLin x := by
        have hfp_x := (isFixedPointConsistent_secondDegreeAugFin_iff G H _ x).mpr (hfp x)
        rw [hfp_x.eq_sub, ← augDiagMat_toEuclideanLin 1 x, toEuclideanCLM_apply,
          toEuclideanLin_comp_apply, sub_sub_cancel]
      rw [hax]
      change ((CFC.sqrt S₁)⁻¹).toEuclideanLin _ = L.toEuclideanLin x
      rw [toEuclideanLin_comp_apply]
    have hmap : (multivariateGaussian x₀ S₀).map (fun x ↦ L.toEuclideanLin x) =
        multivariateGaussian 0 1 := by
      have hmeas1 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
          toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁)⁻¹ (z - stationaryIterate
            (secondDegreeAugGFin G H) (kAug k (toEuclideanCLM (𝕜 := ℝ) (augBlockDiag A) z))
            (augFin x₀ x₀) 1)) :=
        (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁)⁻¹).measurable.comp (measurable_id.sub
          ((measurable_stationaryIterate_comp (measurable_kAug (by fun_prop))
            (augFin x₀ x₀) 1).comp (toEuclideanCLM (𝕜 := ℝ) (augBlockDiag A)).measurable))
      have hmeas2 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ augFin x x) :=
        measurable_augFin.comp (measurable_id.prodMk measurable_id)
      rw [← hfun, ← Measure.map_map hmeas1 hmeas2]
      exact hwhite1
    have hcov := congrArg TauCeti.covMatrix hmap
    rw [show (fun x ↦ L.toEuclideanLin x) = fun x ↦ L.toEuclideanLin x + 0 from funext fun _ ↦
        by simp, multivariateGaussian_map_toEuclideanLin_add x₀ Matrix.PosSemidef.one L 0,
      TauCeti.Probability.covMatrix_multivariateGaussian _ (posSemidef_mul_mul_transpose
        Matrix.PosSemidef.one L),
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one,
      Matrix.mul_one] at hcov
    have hrank_le : (L * Lᵀ).rank ≤ 1 := by
      have hle : LinearMap.range (L * Lᵀ).mulVecLin ≤ LinearMap.range L.mulVecLin := by
        rw [mulVecLin_mul]
        exact LinearMap.range_comp_le_range Lᵀ.mulVecLin L.mulVecLin
      exact (Submodule.finrank_mono hle).trans
        (by simpa [Matrix.rank] using Matrix.rank_le_width L)
    have hrank_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
      rw [Matrix.rank_one, Fintype.card_fin]
    rw [hcov, hrank_one] at hrank_le
    omega
  · intro hcal
    rw [hS₀_iid] at hcal
    obtain ⟨_, hwhite2⟩ := (isStronglyCalibratedNonsingular_iff _ _ _ _).mp hcal 2 (by norm_num)
    let T : Matrix (Fin 1) (Fin 1) ℝ := (stationaryCov (secondDegreeAugGFin G H)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 2).submatrix
      (fun i ↦ finSumFinEquiv (Sum.inl i)) (fun j ↦ finSumFinEquiv (Sum.inl j))
    have hT : T = (5 / 16 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      let M := secondDegreeAugGFin G H
      have hM : M 0 0 = 0 ∧ M 0 1 = 1 ∧ M 1 0 = 1 / 4 ∧ M 1 1 = 1 / 2 := by
        have hs0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
        have hs1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [M, secondDegreeAugGFin_def, secondDegreeAugG_def, Matrix.reindex_apply,
            hs0, hs1, G, H]
      have hM00 : (M * M) 0 0 = 1 / 4 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2.1, hM.2.2.1]; norm_num
      have hM01 : (M * M) 0 1 = 1 / 2 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2.1, hM.2.2.2]; norm_num
      have hf0 : ∀ k : Fin 1, finSumFinEquiv (m := 1) (n := 1) (Sum.inl k) = 0 := by
        intro k; fin_cases k; rfl
      ext i j; fin_cases i; fin_cases j
      dsimp only [T]
      rw [Matrix.submatrix_apply, hf0, stationaryCov_def, Matrix.mul_one, pow_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      change (M * M) 0 0 * (M * M) 0 0 + (M * M) 0 1 * (M * M) 0 1 = (5 / 16 : ℝ)
      rw [hM00, hM01]; norm_num
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)⁻¹
          (x - secondDegreeIterate G H (k (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ x₀ 2)) =
        fun x ↦ toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt T)⁻¹ * ((3 / 4 : ℝ) • 1)) x := by
      funext x
      have herr : x - secondDegreeIterate G H (k (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ x₀ 2 =
          toEuclideanCLM (𝕜 := ℝ) ((3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x := by
        rw [secondDegreeIterate_corr_sub G H (hfp x) x₀ 2, show x₀ = 0 from rfl, sub_zero]
        exact congrArg (fun M ↦ toEuclideanCLM (𝕜 := ℝ) M x) <| by
          ext i j; fin_cases i; fin_cases j; simp [secondDegreeCorrProp, G, H]; norm_num
      rw [herr, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]
    have hmap : (multivariateGaussian x₀ S₀).map (fun x ↦ toEuclideanCLM (𝕜 := ℝ)
        ((CFC.sqrt T)⁻¹ * ((3 / 4 : ℝ) • 1)) x) = multivariateGaussian 0 1 := by
      rw [← hfun]; exact hwhite2
    have hcov := congrArg TauCeti.covMatrix hmap
    let K := (CFC.sqrt T)⁻¹ * ((3 / 4 : ℝ) • 1)
    rw [show (fun x ↦ toEuclideanCLM (𝕜 := ℝ) K x) = fun x ↦ toEuclideanCLM (𝕜 := ℝ) K x + 0 from
        funext fun _ ↦ by simp,
      multivariateGaussian_map_affine x₀ Matrix.PosSemidef.one K 0,
      TauCeti.Probability.covMatrix_multivariateGaussian _ (posSemidef_mul_mul_transpose
        Matrix.PosSemidef.one K),
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one,
      Matrix.mul_one] at hcov
    have hpd_T : T.PosDef := by rw [hT]; exact Matrix.PosDef.one.smul (by norm_num)
    have hQ_unit := (isLeftSqrtFactor_cfc_sqrt hpd_T.posSemidef).isUnit hpd_T
    have hcfc_sq : (CFC.sqrt T)⁻¹ * ((CFC.sqrt T)⁻¹)ᵀ =
        (16 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [transpose_nonsing_inv, transpose_cfc_sqrt, ← matrix_mul_inv_of_isUnit hQ_unit hQ_unit,
        CFC.sqrt_mul_sqrt_self T hpd_T.posSemidef.nonneg, hT]
      exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp)
    have hK_eq : K * Kᵀ = (9 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      calc K * Kᵀ = ((CFC.sqrt T)⁻¹ * ((3 / 4 : ℝ) • 1)) *
            (((3 / 4 : ℝ) • 1)ᵀ * ((CFC.sqrt T)⁻¹)ᵀ) := by simp [K]
        _ = (9 / 16 : ℝ) • ((CFC.sqrt T)⁻¹ * ((CFC.sqrt T)⁻¹)ᵀ) := by
            ext i j; simp; ring
        _ = (9 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
            rw [hcfc_sq, smul_smul]; norm_num
    rw [hK_eq] at hcov
    have h00 : (9 / 5 : ℝ) = 1 := by
      simpa using congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hcov
    norm_num at h00

/-- Concrete `d = 1` (`Fin 2`) witness showing that under the `CORR` prior
`(multivariateGaussian x₀ S₀).map (fun x ↦ augFin x x)` (with `IsUnit A`, `S₀ ≻ 0`, `IsUnit H`,
real-diagonalizable `G̃`, `ρ(G̃) < 1`, and a.s. consistency), the augmented covariance has rank
`1 < 2` and fails `IsStronglyCalibratedNonsingular`, while simultaneously satisfying `rank = 1`
singular calibration on `ℝ²` and marginal 1D nonsingular calibration. -/
theorem exists_counterexample_secondDegree_corr_not_nonsingular :
    ∃ (A S₀ G H : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : EuclideanSpace ℝ (Fin 1))
      (k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsUnit A ∧ S₀.PosDef ∧ IsUnit H ∧ IsUnit (secondDegreeAugGFin G H) ∧
      (secondDegreeAugGFin G H).IsDiagonalizable ∧
      IsComplexDiagonalizable (secondDegreeAugGFin G H) ∧
      spectralRadius ℂ ((secondDegreeAugGFin G H).map Complex.ofReal) < 1 ∧
      (∀ x, k (toEuclideanCLM (𝕜 := ℝ) A x) = toEuclideanCLM (𝕜 := ℝ) (1 - G - H) x) ∧
      (∀ m, (stationaryCov (secondDegreeAugGFin G H) (corrAugCov S₀) m).rank ≤ 1) ∧
      ¬ (stationaryCov (secondDegreeAugGFin G H) (corrAugCov S₀) 1).PosDef ∧
      ¬ IsStronglyCalibratedNonsingular ((multivariateGaussian x₀ S₀).map (fun x ↦ augFin x x))
          (augBlockDiag A)
          (fun m bAug ↦ stationaryIterate (secondDegreeAugGFin G H) (kAug k bAug) (augFin x₀ x₀) m)
          (fun m _ ↦ stationaryCov (secondDegreeAugGFin G H) (corrAugCov S₀) m) ∧
      IsStronglyCalibratedSingular (r := 1)
          ((multivariateGaussian x₀ S₀).map (fun x ↦ augFin x x))
          (augBlockDiag A)
          (fun m bAug ↦ stationaryIterate (secondDegreeAugGFin G H) (kAug k bAug) (augFin x₀ x₀) m)
          (stationaryCov (secondDegreeAugGFin G H) (corrAugCov S₀)) ∧
      IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A
          (fun m b ↦ secondDegreeIterate G H (k b) x₀ x₀ m)
          (fun m _ ↦ secondDegreeCorrProp G H m * S₀ * (secondDegreeCorrProp G H m)ᵀ) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let G : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let H : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun b ↦ (1 / 4 : ℝ) • b
  obtain ⟨hA, hH, hGAug, hdiag, hCD, hsr⟩ := d1_secondDegree_aug_props
  have hfp : ∀ x, k (toEuclideanCLM (𝕜 := ℝ) A x) = toEuclideanCLM (𝕜 := ℝ) (1 - G - H) x := by
    intro x; ext i; simp [A, G, H, k]; ring
  have hrank_le : ∀ m, (stationaryCov (secondDegreeAugGFin G H) (corrAugCov S₀) m).rank ≤ 1 := by
    intro m
    let R := (secondDegreeAugGFin G H) ^ m * augDiagMat 1
    have hcov : stationaryCov (secondDegreeAugGFin G H) (corrAugCov S₀) m = R * S₀ * Rᵀ := by
      simp only [stationaryCov_def, corrAugCov, R, transpose_mul, Matrix.mul_assoc]
    rw [hcov]
    have hle : LinearMap.range (R * S₀ * Rᵀ).mulVecLin ≤ LinearMap.range R.mulVecLin := by
      rw [Matrix.mul_assoc, mulVecLin_mul]
      exact LinearMap.range_comp_le_range (S₀ * Rᵀ).mulVecLin R.mulVecLin
    exact (Submodule.finrank_mono hle).trans
      (by simpa [Matrix.rank] using Matrix.rank_le_width R)
  have hnot_pd : ¬ (stationaryCov (secondDegreeAugGFin G H) (corrAugCov S₀) 1).PosDef := by
    intro hpd
    have hrank2 : (stationaryCov (secondDegreeAugGFin G H) (corrAugCov S₀) 1).rank = 2 := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj
        (Matrix.mulVec_injective_of_isUnit hpd.isUnit), Module.finrank_fin_fun]
    have hle1 := hrank_le 1
    omega
  have hprop_pos : ∀ m, 0 < (secondDegreeCorrProp G H m) 0 0 := by
    have hpair : ∀ n, 0 < (secondDegreeCorrProp G H n) 0 0 ∧
        0 < (secondDegreeCorrProp G H (n + 1)) 0 0 := by
      intro n; induction n with
      | zero => simp [secondDegreeCorrProp]
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have hG_mul : G * secondDegreeCorrProp G H (n + 1) =
            (1 / 2 : ℝ) • secondDegreeCorrProp G H (n + 1) := by simp [G]
        have hH_mul : H * secondDegreeCorrProp G H n =
            (1 / 4 : ℝ) • secondDegreeCorrProp G H n := by simp [H]
        rw [secondDegreeCorrProp, hG_mul, hH_mul, Matrix.add_apply, Matrix.smul_apply,
          Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
        linarith [ih.1, ih.2]
    exact fun m ↦ (hpair m).1
  have hU : ∀ m > 0, IsUnit (secondDegreeCorrProp G H m) := fun m _ ↦ by
    let c := (secondDegreeCorrProp G H m) 0 0
    have hc : c ≠ 0 := (hprop_pos m).ne'
    refine ⟨⟨secondDegreeCorrProp G H m, c⁻¹ • 1, ?_, ?_⟩, rfl⟩ <;>
      · ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, c, hc]
  refine ⟨A, S₀, G, H, x₀, k, hA, Matrix.PosDef.one, hH, hGAug, hdiag, hCD, hsr, hfp, hrank_le,
    hnot_pd, fun hcal ↦ hnot_pd (((isStronglyCalibratedNonsingular_iff _ _ _ _).mp hcal 1
      Nat.one_pos).1 0),
    isStronglyCalibratedSingular_secondDegreeAug_corr Nat.one_pos x₀ Matrix.PosDef.one A G H
      k (Filter.Eventually.of_forall hfp) hH,
    isStronglyCalibratedNonsingular_secondDegreeIterate_corr x₀ Matrix.PosDef.one A G H k
      (Filter.Eventually.of_forall hfp) hU⟩

end SecondDegreeStrongCalibration

end Papers.arxiv_2012_12615
