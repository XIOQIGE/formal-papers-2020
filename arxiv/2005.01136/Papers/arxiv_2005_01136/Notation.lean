module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Coey, Lea Kapelevich, Juan Pablo
   Vielma, "Solving natural conic formulations with Hypatia.jl", arXiv:2005.01136,
   https://arxiv.org/abs/2005.01136. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SymmetricKronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Vectorization Operators, Matrix Vectorizations, and Product Proper Cones

This module formalizes under standard Lean axioms the Euclidean coordinate splittings, rectangular
and symmetric matrix vectorizations (`vecRect`, `matRect`, `vecSymm`, `matSymm`), finite product
proper cones (`piProperCone`), and primitive (irreducible) proper cone duality from Coey,
Kapelevich, and Vielma, *Solving natural conic formulations with Hypatia.jl* (`arXiv:2005.01136`,
Sections 2–3).

## Main declarations

- `Papers.arxiv_2005_01136.onesVec`, `Papers.arxiv_2005_01136.pairVec`,
  `Papers.arxiv_2005_01136.splitOneEquiv`, `Papers.arxiv_2005_01136.tripleVec`,
  `Papers.arxiv_2005_01136.splitTwoEquiv`, `Papers.arxiv_2005_01136.appendVec`,
  `Papers.arxiv_2005_01136.splitAddEquiv`.
- `Papers.arxiv_2005_01136.vecRect`, `Papers.arxiv_2005_01136.matRect`,
  `Papers.arxiv_2005_01136.inner_vecRect_eq_trace`, `Papers.arxiv_2005_01136.sdim`,
  `Papers.arxiv_2005_01136.upperTriFinEquiv`, `Papers.arxiv_2005_01136.vecSymm`,
  `Papers.arxiv_2005_01136.matSymm`, `Papers.arxiv_2005_01136.symmFrobeniusEquiv`,
  `Papers.arxiv_2005_01136.inner_vecSymm_eq_trace`, `Papers.arxiv_2005_01136.vecSymm_fin_three`.
- `Papers.arxiv_2005_01136.piProperCone`, `Papers.arxiv_2005_01136.innerDual_piProperCone`,
  `Papers.arxiv_2005_01136.IsReducibleCone`, `Papers.arxiv_2005_01136.IsPrimitiveCone`,
  `Papers.arxiv_2005_01136.isReducibleCone_innerDual_iff`,
  `Papers.arxiv_2005_01136.isPrimitiveRegular_innerDual_iff`.

## Source correspondence

- `sections/notation.tex` (, lines 13–23): `onesVec`, `pairVec`,
  `tripleVec`, `appendVec`, `vecRect`, `matRect`, `inner_vecRect_eq_trace`, `sdim`,
  `upperTriFinEquiv`, `vecSymm`, `matSymm`, `symmFrobeniusEquiv`, `inner_vecSymm_eq_trace`,
  `vecSymm_fin_three`.
- `sections/form.tex` (, lines 4–11, ): `piProperCone`,
  `innerDual_piProperCone`, `IsReducibleCone`, `IsPrimitiveCone`,
  `isPrimitiveRegular_innerDual_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2005_01136

/-! ### 1. All-ones vector and Euclidean coordinate splittings -/

/-- The all-ones vector $e = (1, \dots, 1) \in \mathbb{R}^d$. -/
def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1)

lemma onesVec_def (d : ℕ) : onesVec d = WithLp.toLp 2 (fun _ ↦ 1) := rfl

@[simp, grind =] lemma onesVec_apply {d : ℕ} (i : Fin d) : onesVec d i = 1 := rfl

@[simp] theorem inner_onesVec_left {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (onesVec d) x = ∑ i : Fin d, x i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp

@[simp] theorem inner_onesVec_right {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x (onesVec d) = ∑ i : Fin d, x i := by
  rw [real_inner_comm, inner_onesVec_left]

theorem norm_onesVec_sq (d : ℕ) : ‖onesVec d‖ ^ 2 = (d : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_onesVec_left]; simp

/-- Prepends scalar `u` at index `0` to `w : EuclideanSpace ℝ (Fin d)` in `ℝ^(1 + d)`. -/
def pairVec {d : ℕ} (u : ℝ) (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (1 + d)) :=
  WithLp.toLp 2 fun k : Fin (1 + d) ↦ if hk : k.1 = 0 then u else w ⟨k.1 - 1, by omega⟩

lemma pairVec_def {d : ℕ} (u : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    pairVec u w = WithLp.toLp 2 fun k : Fin (1 + d) ↦
      if hk : k.1 = 0 then u else w ⟨k.1 - 1, by omega⟩ := rfl

/-- Extracts the leading scalar coordinate at index `0` of `z : ℝ^(1 + d)`. -/
def headCoord {d : ℕ} (z : EuclideanSpace ℝ (Fin (1 + d))) : ℝ := z ⟨0, by omega⟩

lemma headCoord_def {d : ℕ} (z : EuclideanSpace ℝ (Fin (1 + d))) :
    headCoord z = z ⟨0, by omega⟩ := rfl

/-- Extracts the trailing `d`-vector `z_{1..d}` of `z : ℝ^(1 + d)`. -/
def tailVec {d : ℕ} (z : EuclideanSpace ℝ (Fin (1 + d))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ z (Fin.natAdd 1 i)

lemma tailVec_def {d : ℕ} (z : EuclideanSpace ℝ (Fin (1 + d))) :
    tailVec z = WithLp.toLp 2 fun i : Fin d ↦ z (Fin.natAdd 1 i) := rfl

@[simp, grind =] lemma tailVec_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (1 + d))) (i : Fin d) :
    tailVec z i = z (Fin.natAdd 1 i) := rfl

lemma pairVec_apply_zero {d : ℕ} (u : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    pairVec u w ⟨0, by omega⟩ = u := rfl

@[simp] lemma pairVec_apply_natAdd {d : ℕ} (u : ℝ) (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pairVec u w (Fin.natAdd 1 i) = w i := by
  change (if hk : (1 + i.1) = 0 then u else w ⟨(1 + i.1) - 1, _⟩) = w i
  simp [Fin.eta]

@[simp, grind =] lemma headCoord_pairVec {d : ℕ} (u : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    headCoord (pairVec u w) = u := rfl

@[simp, grind =] lemma tailVec_pairVec {d : ℕ} (u : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    tailVec (pairVec u w) = w := by ext i; simp

@[simp] lemma pairVec_headCoord_tailVec {d : ℕ} (z : EuclideanSpace ℝ (Fin (1 + d))) :
    pairVec (headCoord z) (tailVec z) = z := by
  ext k
  change (if hk : k.1 = 0 then headCoord z else tailVec z ⟨k.1 - 1, _⟩) = z k
  split_ifs with hk
  · rw [headCoord_def]; exact congrArg z (Fin.ext hk.symm)
  · rw [tailVec_apply]; exact congrArg z (Fin.ext (by change 1 + (k.1 - 1) = k.1; omega))

@[simp] lemma pairVec_inj {d : ℕ} {u₁ u₂ : ℝ} {w₁ w₂ : EuclideanSpace ℝ (Fin d)} :
    pairVec u₁ w₁ = pairVec u₂ w₂ ↔ u₁ = u₂ ∧ w₁ = w₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg headCoord h, by simpa using congrArg tailVec h⟩,
    fun ⟨hu, hw⟩ ↦ by rw [hu, hw]⟩

@[simp] lemma pairVec_zero (d : ℕ) : pairVec 0 (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext k; change (if hk : k.1 = 0 then (0 : ℝ) else 0) = 0; split_ifs <;> rfl

@[simp] lemma pairVec_add {d : ℕ} (u₁ u₂ : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    pairVec (u₁ + u₂) (w₁ + w₂) = pairVec u₁ w₁ + pairVec u₂ w₂ := by
  ext k; dsimp [pairVec]; split_ifs <;> rfl

@[simp] lemma pairVec_neg {d : ℕ} (u : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    pairVec (-u) (-w) = -pairVec u w := by
  ext k; dsimp [pairVec]; split_ifs <;> rfl

@[simp] lemma pairVec_sub {d : ℕ} (u₁ u₂ : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    pairVec (u₁ - u₂) (w₁ - w₂) = pairVec u₁ w₁ - pairVec u₂ w₂ := by
  ext k; dsimp [pairVec]; split_ifs <;> rfl

@[simp] lemma pairVec_smul {d : ℕ} (c u : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    pairVec (c * u) (c • w) = c • pairVec u w := by
  ext k; dsimp [pairVec]; split_ifs <;> rfl

@[simp] theorem inner_pairVec {d : ℕ} (u₁ u₂ : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (pairVec u₁ w₁) (pairVec u₂ w₂) = u₁ * u₂ + inner ℝ w₁ w₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add, Fin.sum_univ_one]
  have h0 : Fin.castAdd d (0 : Fin 1) = ⟨0, by omega⟩ := rfl
  rw [h0, pairVec_apply_zero, pairVec_apply_zero]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm u₂ u₁]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pairVec_apply_natAdd, pairVec_apply_natAdd]

theorem norm_pairVec_sq {d : ℕ} (u : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖pairVec u w‖ ^ 2 = u ^ 2 + ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_pairVec, sq, real_inner_self_eq_norm_sq]

/-- Linear isometry equivalence `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] ℝ^(1 + d)`. -/
def splitOneEquiv (d : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (1 + d)) where
  toFun z := pairVec z.fst z.snd
  invFun v := WithLp.toLp 2 (headCoord v, tailVec v)
  map_add' x y := by simp
  map_smul' c x := by simp [smul_eq_mul]
  left_inv z := (WithLp.equiv 2 _).injective (Prod.ext (by simp) (by simp))
  right_inv v := by simp
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖pairVec z.fst z.snd‖ ^ 2 = ‖z‖ ^ 2
    rw [norm_pairVec_sq, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

lemma splitOneEquiv_def (d : ℕ) (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    splitOneEquiv d z = pairVec z.fst z.snd := rfl

@[simp, grind =] lemma splitOneEquiv_apply {d : ℕ}
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    splitOneEquiv d z = pairVec z.fst z.snd := rfl

@[simp, grind =] lemma splitOneEquiv_symm_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin (1 + d))) :
    (splitOneEquiv d).symm v = WithLp.toLp 2 (headCoord v, tailVec v) := rfl

/-- Prepends scalars `u, v : ℝ` at indices `0, 1` to `w : EuclideanSpace ℝ (Fin d)`. -/
def tripleVec {d : ℕ} (u v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (2 + d)) :=
  WithLp.toLp 2 fun k : Fin (2 + d) ↦
    if hk0 : k.1 = 0 then u else if hk1 : k.1 = 1 then v else w ⟨k.1 - 2, by omega⟩

lemma tripleVec_def {d : ℕ} (u v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    tripleVec u v w = WithLp.toLp 2 fun k : Fin (2 + d) ↦
      if hk0 : k.1 = 0 then u else if hk1 : k.1 = 1 then v else w ⟨k.1 - 2, by omega⟩ := rfl

/-- Extracts the leading scalar coordinate at index `0` of `z : ℝ^(2 + d)`. -/
def fstCoord {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 + d))) : ℝ := z ⟨0, by omega⟩

lemma fstCoord_def {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 + d))) :
    fstCoord z = z ⟨0, by omega⟩ := rfl

/-- Extracts the second scalar coordinate at index `1` of `z : ℝ^(2 + d)`. -/
def sndCoord {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 + d))) : ℝ := z ⟨1, by omega⟩

lemma sndCoord_def {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 + d))) :
    sndCoord z = z ⟨1, by omega⟩ := rfl

/-- Extracts the trailing `d`-vector `z_{2..d+1}` of `z : ℝ^(2 + d)`. -/
def restVec {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 + d))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ z (Fin.natAdd 2 i)

lemma restVec_def {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 + d))) :
    restVec z = WithLp.toLp 2 fun i : Fin d ↦ z (Fin.natAdd 2 i) := rfl

@[simp, grind =] lemma restVec_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 + d))) (i : Fin d) :
    restVec z i = z (Fin.natAdd 2 i) := rfl

lemma tripleVec_apply_zero {d : ℕ} (u v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    tripleVec u v w ⟨0, by omega⟩ = u := rfl

@[simp] lemma tripleVec_apply_one {d : ℕ} (u v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    tripleVec u v w ⟨1, by omega⟩ = v := rfl

@[simp] lemma tripleVec_apply_natAdd {d : ℕ} (u v : ℝ) (w : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    tripleVec u v w (Fin.natAdd 2 i) = w i := by
  change (if hk0 : (2 + i.1) = 0 then u
    else if hk1 : (2 + i.1) = 1 then v else w ⟨(2 + i.1) - 2, _⟩) = w i
  split_ifs with h0 h1
  · omega
  · omega
  · simp [Fin.eta]

@[simp, grind =] lemma fstCoord_tripleVec {d : ℕ} (u v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    fstCoord (tripleVec u v w) = u := rfl

@[simp, grind =] lemma sndCoord_tripleVec {d : ℕ} (u v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    sndCoord (tripleVec u v w) = v := rfl

@[simp, grind =] lemma restVec_tripleVec {d : ℕ} (u v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    restVec (tripleVec u v w) = w := by ext i; simp

@[simp] lemma tripleVec_eta {d : ℕ} (z : EuclideanSpace ℝ (Fin (2 + d))) :
    tripleVec (fstCoord z) (sndCoord z) (restVec z) = z := by
  ext k
  change (if hk0 : k.1 = 0 then fstCoord z
    else if hk1 : k.1 = 1 then sndCoord z else restVec z ⟨k.1 - 2, _⟩) = z k
  split_ifs with hk0 hk1
  · rw [fstCoord_def]; exact congrArg z (Fin.ext hk0.symm)
  · rw [sndCoord_def]; exact congrArg z (Fin.ext hk1.symm)
  · rw [restVec_apply]; exact congrArg z (Fin.ext (by change 2 + (k.1 - 2) = k.1; omega))

@[simp] lemma tripleVec_inj {d : ℕ} {u₁ u₂ v₁ v₂ : ℝ} {w₁ w₂ : EuclideanSpace ℝ (Fin d)} :
    tripleVec u₁ v₁ w₁ = tripleVec u₂ v₂ w₂ ↔ u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg fstCoord h, by simpa using congrArg sndCoord h,
      by simpa using congrArg restVec h⟩,
    fun ⟨hu, hv, hw⟩ ↦ by rw [hu, hv, hw]⟩

@[simp] lemma tripleVec_zero (d : ℕ) : tripleVec 0 0 (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext k; change (if hk0 : k.1 = 0 then (0 : ℝ) else if hk1 : k.1 = 1 then 0 else 0) = 0
  split_ifs <;> rfl

@[simp] lemma tripleVec_add {d : ℕ} (u₁ u₂ v₁ v₂ : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    tripleVec (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) = tripleVec u₁ v₁ w₁ + tripleVec u₂ v₂ w₂ := by
  ext k; dsimp [tripleVec]; split_ifs <;> rfl

@[simp] lemma tripleVec_neg {d : ℕ} (u v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    tripleVec (-u) (-v) (-w) = -tripleVec u v w := by
  ext k; dsimp [tripleVec]; split_ifs <;> rfl

@[simp] lemma tripleVec_sub {d : ℕ} (u₁ u₂ v₁ v₂ : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    tripleVec (u₁ - u₂) (v₁ - v₂) (w₁ - w₂) = tripleVec u₁ v₁ w₁ - tripleVec u₂ v₂ w₂ := by
  ext k; dsimp [tripleVec]; split_ifs <;> rfl

@[simp] lemma tripleVec_smul {d : ℕ} (c u v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    tripleVec (c * u) (c * v) (c • w) = c • tripleVec u v w := by
  ext k; dsimp [tripleVec]; split_ifs <;> rfl

@[simp] theorem inner_tripleVec {d : ℕ} (u₁ u₂ v₁ v₂ : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (tripleVec u₁ v₁ w₁) (tripleVec u₂ v₂ w₂) = u₁ * u₂ + v₁ * v₂ + inner ℝ w₁ w₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add, Fin.sum_univ_two]
  have h0 : Fin.castAdd d (0 : Fin 2) = ⟨0, by omega⟩ := rfl
  have h1 : Fin.castAdd d (1 : Fin 2) = ⟨1, by omega⟩ := rfl
  rw [h0, h1, tripleVec_apply_zero, tripleVec_apply_zero, tripleVec_apply_one, tripleVec_apply_one]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm u₂ u₁, mul_comm v₂ v₁]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [tripleVec_apply_natAdd, tripleVec_apply_natAdd]

theorem norm_tripleVec_sq {d : ℕ} (u v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖tripleVec u v w‖ ^ 2 = u ^ 2 + v ^ 2 + ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_tripleVec, sq, sq, real_inner_self_eq_norm_sq]

/-- Linear isometry equivalence `WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ^d) ≃ₗᵢ[ℝ] ℝ^(2 + d)`. -/
def splitTwoEquiv (d : ℕ) :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 + d)) where
  toFun z := tripleVec z.fst.fst z.fst.snd z.snd
  invFun v := WithLp.toLp 2 (WithLp.toLp 2 (fstCoord v, sndCoord v), restVec v)
  map_add' x y := by simp
  map_smul' c x := by simp [smul_eq_mul]
  left_inv z := (WithLp.equiv 2 _).injective
    (Prod.ext ((WithLp.equiv 2 _).injective (Prod.ext (by simp) (by simp))) (by simp))
  right_inv v := by simp
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖tripleVec z.fst.fst z.fst.snd z.snd‖ ^ 2 = ‖z‖ ^ 2
    rw [norm_tripleVec_sq, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

lemma splitTwoEquiv_def (d : ℕ)
    (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin d))) :
    splitTwoEquiv d z = tripleVec z.fst.fst z.fst.snd z.snd := rfl

@[simp, grind =] lemma splitTwoEquiv_apply {d : ℕ}
    (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin d))) :
    splitTwoEquiv d z = tripleVec z.fst.fst z.fst.snd z.snd := rfl

@[simp, grind =] lemma splitTwoEquiv_symm_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin (2 + d))) :
    (splitTwoEquiv d).symm v =
      WithLp.toLp 2 (WithLp.toLp 2 (fstCoord v, sndCoord v), restVec v) := rfl

/-- Concatenates `x : ℝ^m` and `y : ℝ^n` into `ℝ^(m + n)`. -/
def appendVec {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (m + n)) := WithLp.toLp 2 (Fin.addCases x.ofLp y.ofLp)

/-- Extracts the first `m` coordinates of `z : ℝ^(m + n)`. -/
def leftVec {m n : ℕ} (z : EuclideanSpace ℝ (Fin (m + n))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ z (Fin.castAdd n i)

/-- Extracts the last `n` coordinates of `z : ℝ^(m + n)`. -/
def rightVec {m n : ℕ} (z : EuclideanSpace ℝ (Fin (m + n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ z (Fin.natAdd m j)

@[simp] lemma appendVec_apply_castAdd {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    appendVec x y (Fin.castAdd n i) = x i := by
  change Fin.addCases x.ofLp y.ofLp (Fin.castAdd n i) = x.ofLp i
  exact Fin.addCases_left i

@[simp] lemma appendVec_apply_natAdd {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    appendVec x y (Fin.natAdd m j) = y j := by
  change Fin.addCases x.ofLp y.ofLp (Fin.natAdd m j) = y.ofLp j
  exact Fin.addCases_right j

@[simp, grind =] lemma leftVec_appendVec {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : leftVec (appendVec x y) = x := by
  ext i; exact appendVec_apply_castAdd x y i

@[simp, grind =] lemma rightVec_appendVec {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : rightVec (appendVec x y) = y := by
  ext j; exact appendVec_apply_natAdd x y j

@[simp] lemma appendVec_leftVec_rightVec {m n : ℕ} (z : EuclideanSpace ℝ (Fin (m + n))) :
    appendVec (leftVec z) (rightVec z) = z := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · exact appendVec_apply_castAdd (leftVec z) (rightVec z) i
  · exact appendVec_apply_natAdd (leftVec z) (rightVec z) j

@[simp] lemma appendVec_inj {m n : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin m)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)} :
    appendVec x₁ y₁ = appendVec x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg leftVec h, by simpa using congrArg rightVec h⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

@[simp] lemma appendVec_zero (m n : ℕ) :
    appendVec (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp] lemma appendVec_eq_zero_iff {m n : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin n)} :
    appendVec x y = 0 ↔ x = 0 ∧ y = 0 := by rw [← appendVec_zero m n, appendVec_inj]

@[simp] lemma appendVec_add {m n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m))
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    appendVec (x₁ + x₂) (y₁ + y₂) = appendVec x₁ y₁ + appendVec x₂ y₂ := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp] lemma appendVec_sub {m n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m))
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    appendVec (x₁ - x₂) (y₁ - y₂) = appendVec x₁ y₁ - appendVec x₂ y₂ := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp] lemma appendVec_neg {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    appendVec (-x) (-y) = -appendVec x y := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp] lemma appendVec_smul {m n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    appendVec (c • x) (c • y) = c • appendVec x y := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp] theorem inner_appendVec {m n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m))
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (appendVec x₁ y₁) (appendVec x₂ y₂) = inner ℝ x₁ x₂ + inner ℝ y₁ y₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [appendVec_apply_castAdd, appendVec_apply_castAdd]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [appendVec_apply_natAdd, appendVec_apply_natAdd]

/-- Linear isometry equivalence `WithLp 2 (ℝ^m × ℝ^n) ≃ₗᵢ[ℝ] ℝ^(m + n)`. -/
def splitAddEquiv (m n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + n)) where
  toFun z := appendVec z.fst z.snd
  invFun v := WithLp.toLp 2 (leftVec v, rightVec v)
  map_add' x y := by simp
  map_smul' c x := by simp
  left_inv z := (WithLp.equiv 2 _).injective (Prod.ext (by simp) (by simp))
  right_inv v := by simp
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖appendVec z.fst z.snd‖ ^ 2 = ‖z‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, inner_appendVec, WithLp.prod_norm_sq_eq_of_L2,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Continuous linear projection onto the first `m` coordinates of `ℝ^(m + n)`. -/
noncomputable def leftVecCLM (m n : ℕ) :
    EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))).comp
    (splitAddEquiv m n).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp, grind =] lemma leftVecCLM_apply {m n : ℕ} (z : EuclideanSpace ℝ (Fin (m + n))) :
    leftVecCLM m n z = leftVec z := rfl

/-- Continuous linear projection onto the last `n` coordinates of `ℝ^(m + n)`. -/
noncomputable def rightVecCLM (m n : ℕ) :
    EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))).comp
    (splitAddEquiv m n).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp, grind =] lemma rightVecCLM_apply {m n : ℕ} (z : EuclideanSpace ℝ (Fin (m + n))) :
    rightVecCLM m n z = rightVec z := rfl

/-- Continuous linear concatenation of two Euclidean-valued maps into `ℝ^(m + n)`. -/
noncomputable def appendCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    (f : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (g : E →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    E →L[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
  (splitAddEquiv m n).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (f.prod g))

@[simp, grind =] lemma appendCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (f : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (g : E →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : E) :
    appendCLM f g x = appendVec (f x) (g x) := rfl

/-! ### 2. Rectangular and symmetric matrix vectorization and finite product cones -/

lemma colStackIdx_lt {d₁ d₂ : ℕ} (i : Fin d₁) (j : Fin d₂) : j.1 * d₁ + i.1 < d₁ * d₂ := by
  calc j.1 * d₁ + i.1 < j.1 * d₁ + d₁ := Nat.add_lt_add_left i.2 _
    _ = (j.1 + 1) * d₁ := (Nat.succ_mul j.1 d₁).symm
    _ ≤ d₂ * d₁ := Nat.mul_le_mul_right d₁ (Nat.succ_le_of_lt j.2)
    _ = d₁ * d₂ := Nat.mul_comm d₂ d₁

/-- Column-major index bijection `(j, i) ↦ j * d₁ + i` for `d₁ × d₂` matrices. -/
def rectIdxEquiv (d₁ d₂ : ℕ) : Fin d₂ × Fin d₁ ≃ Fin (d₁ * d₂) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm d₂ d₁))

lemma rectIdxEquiv_apply {d₁ d₂ : ℕ} (j : Fin d₂) (i : Fin d₁) :
    rectIdxEquiv d₁ d₂ (j, i) = ⟨j.1 * d₁ + i.1, colStackIdx_lt i j⟩ := by
  ext
  change i.1 + d₁ * j.1 = j.1 * d₁ + i.1
  rw [Nat.add_comm, Nat.mul_comm]

/-- Column-stacking vectorization $\mathrm{vec}(A) \in \mathbb{R}^{d_1 d_2}$. -/
def vecRect {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₂) ℝ) : EuclideanSpace ℝ (Fin (d₁ * d₂)) :=
  WithLp.toLp 2 (A.vec ∘ (rectIdxEquiv d₁ d₂).symm)

lemma vecRect_def {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₂) ℝ) :
    vecRect A = WithLp.toLp 2 (A.vec ∘ (rectIdxEquiv d₁ d₂).symm) := rfl

@[simp, grind =] lemma vecRect_apply_colStack {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₂) ℝ)
    (i : Fin d₁) (j : Fin d₂) :
    vecRect A ⟨j.1 * d₁ + i.1, colStackIdx_lt i j⟩ = A i j := by
  rw [← rectIdxEquiv_apply j i]
  change A.vec ((rectIdxEquiv d₁ d₂).symm (rectIdxEquiv d₁ d₂ (j, i))) = A i j
  rw [Equiv.symm_apply_apply]; rfl

/-- Inverse rectangular matricization $\mathrm{mat}_{d_1, d_2}(v) \in \mathbb{R}^{d_1 \times d_2}$.
-/
def matRect {d₁ d₂ : ℕ} (v : EuclideanSpace ℝ (Fin (d₁ * d₂))) : Matrix (Fin d₁) (Fin d₂) ℝ :=
  Matrix.of fun i j ↦ v ⟨j.1 * d₁ + i.1, colStackIdx_lt i j⟩

lemma matRect_def {d₁ d₂ : ℕ} (v : EuclideanSpace ℝ (Fin (d₁ * d₂))) :
    matRect v = Matrix.of fun i j ↦ v ⟨j.1 * d₁ + i.1, colStackIdx_lt i j⟩ := rfl

@[simp, grind =] lemma matRect_apply {d₁ d₂ : ℕ} (v : EuclideanSpace ℝ (Fin (d₁ * d₂)))
    (i : Fin d₁) (j : Fin d₂) :
    matRect v i j = v ⟨j.1 * d₁ + i.1, colStackIdx_lt i j⟩ := rfl

@[simp] theorem matRect_vecRect {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₂) ℝ) :
    matRect (vecRect A) = A := by ext i j; simp

@[simp] theorem vecRect_matRect {d₁ d₂ : ℕ} (v : EuclideanSpace ℝ (Fin (d₁ * d₂))) :
    vecRect (matRect v) = v := by
  ext k
  obtain ⟨⟨j, i⟩, rfl⟩ := (rectIdxEquiv d₁ d₂).surjective k
  rw [rectIdxEquiv_apply, vecRect_apply_colStack, matRect_apply]

/-- Linear equivalence `Matrix (Fin d₁) (Fin d₂) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d₁ * d₂))`. -/
def vecRectLinearEquiv (d₁ d₂ : ℕ) :
    Matrix (Fin d₁) (Fin d₂) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d₁ * d₂)) where
  toFun := vecRect
  invFun := matRect
  map_add' A B := by
    ext k; obtain ⟨⟨j, i⟩, rfl⟩ := (rectIdxEquiv d₁ d₂).surjective k
    simp [rectIdxEquiv_apply]
  map_smul' c A := by
    ext k; obtain ⟨⟨j, i⟩, rfl⟩ := (rectIdxEquiv d₁ d₂).surjective k
    simp [rectIdxEquiv_apply]
  left_inv := matRect_vecRect
  right_inv := vecRect_matRect

/-- Continuous linear column-stacking vectorization `vecRect` on `d₁ × d₂` matrices. -/
noncomputable def vecRectCLM (d₁ d₂ : ℕ) :
    Matrix (Fin d₁) (Fin d₂) ℝ →L[ℝ] EuclideanSpace ℝ (Fin (d₁ * d₂)) :=
  (vecRectLinearEquiv d₁ d₂).toLinearMap.toContinuousLinearMap

@[simp, grind =] lemma vecRectCLM_apply {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₂) ℝ) :
    vecRectCLM d₁ d₂ A = vecRect A := rfl

/-- Continuous linear inverse rectangular matricization `matRect` from `ℝ^(d₁ * d₂)`. -/
noncomputable def matRectCLM (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin (d₁ * d₂)) →L[ℝ] Matrix (Fin d₁) (Fin d₂) ℝ :=
  (vecRectLinearEquiv d₁ d₂).symm.toLinearMap.toContinuousLinearMap

@[simp, grind =] lemma matRectCLM_apply {d₁ d₂ : ℕ} (v : EuclideanSpace ℝ (Fin (d₁ * d₂))) :
    matRectCLM d₁ d₂ v = matRect v := rfl

/-- $\mathrm{vec}(S)^\top \mathrm{vec}(Z) = \mathrm{tr}(S^\top Z)$ for rectangular matrices. -/
theorem inner_vecRect_eq_trace {d₁ d₂ : ℕ} (S Z : Matrix (Fin d₁) (Fin d₂) ℝ) :
    inner ℝ (vecRect S) (vecRect Z) = (Sᵀ * Z).trace := by
  rw [PiLp.inner_apply, ← Matrix.vec_dotProduct_vec S Z, dotProduct,
    ← (rectIdxEquiv d₁ d₂).sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change inner ℝ (S.vec ((rectIdxEquiv d₁ d₂).symm (rectIdxEquiv d₁ d₂ p)))
    (Z.vec ((rectIdxEquiv d₁ d₂).symm (rectIdxEquiv d₁ d₂ p))) = S.vec p * Z.vec p
  rw [Equiv.symm_apply_apply]; simp [mul_comm]

theorem norm_vecRect_sq_eq_trace {d₁ d₂ : ℕ} (S : Matrix (Fin d₁) (Fin d₂) ℝ) :
    ‖vecRect S‖ ^ 2 = (Sᵀ * S).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_vecRect_eq_trace]

/-- Dimension $\mathrm{sd}(d) = d (d + 1) / 2$ of symmetric `d × d` matrices. -/
def sdim (d : ℕ) : ℕ := d * (d + 1) / 2

lemma sdim_def (d : ℕ) : sdim d = d * (d + 1) / 2 := rfl
@[simp] lemma sdim_zero : sdim 0 = 0 := rfl
@[simp] lemma sdim_one : sdim 1 = 1 := rfl
lemma sdim_two : sdim 2 = 3 := rfl
lemma sdim_three : sdim 3 = 6 := rfl

lemma sdim_succ (d : ℕ) : sdim (d + 1) = sdim d + (d + 1) := by
  simp only [sdim_def]
  have hmul : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by ring
  rw [hmul, Nat.add_mul_div_left _ _ zero_lt_two]

lemma sdim_mono {a b : ℕ} (hab : a ≤ b) : sdim a ≤ sdim b :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.add_le_add_right hab 1))

theorem sdim_pos {d : ℕ} (hd : 0 < d) : 0 < sdim d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [sdim_succ]; omega

lemma upperTriFin_lt {d : ℕ} (u : Matrix.UpperTriIdx d) : sdim u.1.2.1 + u.1.1.1 < sdim d := by
  have hij : u.1.1.1 ≤ u.1.2.1 := u.2
  calc sdim u.1.2.1 + u.1.1.1 < sdim u.1.2.1 + (u.1.2.1 + 1) := by omega
    _ = sdim (u.1.2.1 + 1) := (sdim_succ u.1.2.1).symm
    _ ≤ sdim d := sdim_mono (Nat.succ_le_of_lt u.1.2.2)

/-- Column-major index map `(i, j) ↦ sdim j + i` on upper-triangular indices `i ≤ j`. -/
def upperTriFinFun (d : ℕ) (u : Matrix.UpperTriIdx d) : Fin (sdim d) :=
  ⟨sdim u.1.2.1 + u.1.1.1, upperTriFin_lt u⟩

lemma upperTriFinFun_injective (d : ℕ) : Function.Injective (upperTriFinFun d) := by
  intro u₁ u₂ h
  have hval : sdim u₁.1.2.1 + u₁.1.1.1 = sdim u₂.1.2.1 + u₂.1.1.1 := congrArg Fin.val h
  have hi₁ : u₁.1.1.1 ≤ u₁.1.2.1 := u₁.2
  have hi₂ : u₂.1.1.1 ≤ u₂.1.2.1 := u₂.2
  rcases lt_trichotomy u₁.1.2.1 u₂.1.2.1 with hlt | heq | hgt
  · have hle : sdim (u₁.1.2.1 + 1) ≤ sdim u₂.1.2.1 := sdim_mono (Nat.succ_le_of_lt hlt)
    rw [sdim_succ] at hle; omega
  · have hsd : sdim u₁.1.2.1 = sdim u₂.1.2.1 := congrArg sdim heq
    have hi : u₁.1.1.1 = u₂.1.1.1 := by omega
    exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext heq))
  · have hle : sdim (u₂.1.2.1 + 1) ≤ sdim u₁.1.2.1 := sdim_mono (Nat.succ_le_of_lt hgt)
    rw [sdim_succ] at hle; omega

/-- Column-major upper-triangular bijection `Matrix.UpperTriIdx d ≃ Fin (sdim d)`. -/
noncomputable def upperTriFinEquiv (d : ℕ) : Matrix.UpperTriIdx d ≃ Fin (sdim d) :=
  Equiv.ofBijective (upperTriFinFun d) <|
    (Fintype.bijective_iff_injective_and_card (upperTriFinFun d)).mpr
      ⟨upperTriFinFun_injective d, by rw [Matrix.card_upperTriIdx, Fintype.card_fin, sdim_def]⟩

@[simp, grind =] lemma upperTriFinEquiv_val {d : ℕ} (u : Matrix.UpperTriIdx d) :
    (upperTriFinEquiv d u).1 = u.1.2.1 * (u.1.2.1 + 1) / 2 + u.1.1.1 := by
  change (upperTriFinFun d u).1 = _; rfl

/-- Symmetric upper-triangle vectorization $\mathrm{vec}(S) \in \mathbb{R}^{\mathrm{sd}(d)}$. -/
noncomputable def vecSymm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin (sdim d)) :=
  WithLp.toLp 2 (S.svec ∘ (upperTriFinEquiv d).symm)

lemma vecSymm_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    vecSymm S = WithLp.toLp 2 (S.svec ∘ (upperTriFinEquiv d).symm) := rfl

@[simp, grind =] lemma vecSymm_apply_upperTriFinEquiv {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (u : Matrix.UpperTriIdx d) :
    vecSymm S (upperTriFinEquiv d u) = S.svec u := by
  change S.svec ((upperTriFinEquiv d).symm (upperTriFinEquiv d u)) = S.svec u
  rw [Equiv.symm_apply_apply]

/-- Inverse symmetric matricization $\mathrm{mat}(w) \in \mathbb{S}^d$. -/
noncomputable def matSymm {d : ℕ} (w : EuclideanSpace ℝ (Fin (sdim d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.svecInv (w.ofLp ∘ upperTriFinEquiv d)

lemma matSymm_def {d : ℕ} (w : EuclideanSpace ℝ (Fin (sdim d))) :
    matSymm w = Matrix.svecInv (w.ofLp ∘ upperTriFinEquiv d) := rfl

theorem isSymm_matSymm {d : ℕ} (w : EuclideanSpace ℝ (Fin (sdim d))) : (matSymm w).IsSymm :=
  Matrix.isSymm_svecInv _

@[simp] lemma transpose_matSymm {d : ℕ} (w : EuclideanSpace ℝ (Fin (sdim d))) :
    (matSymm w)ᵀ = matSymm w := isSymm_matSymm w

@[simp] theorem vecSymm_matSymm {d : ℕ} (w : EuclideanSpace ℝ (Fin (sdim d))) :
    vecSymm (matSymm w) = w := by
  ext k; obtain ⟨u, rfl⟩ := (upperTriFinEquiv d).surjective k
  rw [vecSymm_apply_upperTriFinEquiv, matSymm_def, Matrix.svec_svecInv]; rfl

theorem matSymm_vecSymm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    matSymm (vecSymm S) = S := by
  rw [matSymm_def]
  have hcomp : (vecSymm S).ofLp ∘ upperTriFinEquiv d = S.svec := by
    ext u; exact vecSymm_apply_upperTriFinEquiv S u
  rw [hcomp]; exact Matrix.svecInv_svec hS

/-- Linear isometry equivalence `Matrix.SymmFrobenius (Fin d) ≃ₗᵢ[ℝ] ℝ^(sdim d)`. -/
noncomputable def symmFrobeniusEquiv (d : ℕ) :
    Matrix.SymmFrobenius (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (sdim d)) where
  toFun X := vecSymm X.toMatrix
  invFun w := Matrix.SymmFrobenius.ofIsSymm (matSymm w) (isSymm_matSymm w)
  map_add' X Y := by
    ext k; obtain ⟨u, rfl⟩ := (upperTriFinEquiv d).surjective k
    change vecSymm (X + Y).toMatrix (upperTriFinEquiv d u) =
      vecSymm X.toMatrix (upperTriFinEquiv d u) + vecSymm Y.toMatrix (upperTriFinEquiv d u)
    rw [vecSymm_apply_upperTriFinEquiv, vecSymm_apply_upperTriFinEquiv,
      vecSymm_apply_upperTriFinEquiv]
    change (X.toMatrix + Y.toMatrix).svec u = X.toMatrix.svec u + Y.toMatrix.svec u
    rw [Matrix.svec_add, Pi.add_apply]
  map_smul' c X := by
    ext k; obtain ⟨u, rfl⟩ := (upperTriFinEquiv d).surjective k
    change vecSymm (c • X).toMatrix (upperTriFinEquiv d u) =
      c * vecSymm X.toMatrix (upperTriFinEquiv d u)
    rw [vecSymm_apply_upperTriFinEquiv, vecSymm_apply_upperTriFinEquiv]
    change (c • X.toMatrix).svec u = c * X.toMatrix.svec u
    rw [Matrix.svec_smul, Pi.smul_apply, smul_eq_mul]
  left_inv X := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    simpa using matSymm_vecSymm X.isSymm_toMatrix
  right_inv w := vecSymm_matSymm w
  norm_map' X := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖vecSymm X.toMatrix‖ ^ 2 = ‖X‖ ^ 2
    rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq, EuclideanSpace.norm_sq_eq,
      ← Matrix.dotProduct_svec_eq_trace_mul X.isSymm_toMatrix X.isSymm_toMatrix, dotProduct,
      ← (upperTriFinEquiv d).sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [vecSymm_apply_upperTriFinEquiv, Real.norm_eq_abs, sq_abs, sq]

lemma symmFrobeniusEquiv_def (d : ℕ) (X : Matrix.SymmFrobenius (Fin d)) :
    symmFrobeniusEquiv d X = vecSymm X.toMatrix := rfl

@[simp, grind =] lemma symmFrobeniusEquiv_apply {d : ℕ} (X : Matrix.SymmFrobenius (Fin d)) :
    symmFrobeniusEquiv d X = vecSymm X.toMatrix := rfl

@[simp, grind =] lemma symmFrobeniusEquiv_symm_toMatrix {d : ℕ}
    (w : EuclideanSpace ℝ (Fin (sdim d))) :
    ((symmFrobeniusEquiv d).symm w).toMatrix = matSymm w := rfl

/-- Continuous linear symmetric upper-triangle vectorization `vecSymm` on `d × d` matrices. -/
noncomputable def vecSymmCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin (sdim d)) :=
  LinearMap.toContinuousLinearMap
    { toFun := vecSymm
      map_add' := fun A B ↦ by
        ext k; obtain ⟨u, rfl⟩ := (upperTriFinEquiv d).surjective k
        change vecSymm (A + B) (upperTriFinEquiv d u) =
          vecSymm A (upperTriFinEquiv d u) + vecSymm B (upperTriFinEquiv d u)
        rw [vecSymm_apply_upperTriFinEquiv, vecSymm_apply_upperTriFinEquiv,
          vecSymm_apply_upperTriFinEquiv, Matrix.svec_add, Pi.add_apply]
      map_smul' := fun c A ↦ by
        ext k; obtain ⟨u, rfl⟩ := (upperTriFinEquiv d).surjective k
        change vecSymm (c • A) (upperTriFinEquiv d u) = c * vecSymm A (upperTriFinEquiv d u)
        rw [vecSymm_apply_upperTriFinEquiv, vecSymm_apply_upperTriFinEquiv, Matrix.svec_smul,
          Pi.smul_apply, smul_eq_mul] }

@[simp, grind =] lemma vecSymmCLM_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    vecSymmCLM d S = vecSymm S := rfl

/-- Continuous linear inverse symmetric matricization `matSymm` from `ℝ^(sdim d)`. -/
noncomputable def matSymmCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (sdim d)) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := matSymm
      map_add' := fun u v ↦ by
        rw [matSymm_def, matSymm_def, matSymm_def]; exact Matrix.svecInv_add _ _
      map_smul' := fun c v ↦ by
        rw [matSymm_def, matSymm_def]; exact Matrix.svecInv_smul c _ }

@[simp, grind =] lemma matSymmCLM_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin (sdim d))) :
    matSymmCLM d w = matSymm w := rfl

/-- $\mathrm{vec}(S)^\top \mathrm{vec}(Z) = \mathrm{tr}(S^\top Z)$ for symmetric $S, Z$. -/
theorem inner_vecSymm_eq_trace {d : ℕ} {S Z : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) (hZ : Z.IsSymm) :
    inner ℝ (vecSymm S) (vecSymm Z) = (Sᵀ * Z).trace := by
  let X := Matrix.SymmFrobenius.ofIsSymm S hS
  let Y := Matrix.SymmFrobenius.ofIsSymm Z hZ
  have hiso := (symmFrobeniusEquiv d).inner_map_map X Y
  rw [symmFrobeniusEquiv_apply, symmFrobeniusEquiv_apply,
    Matrix.SymmFrobenius.inner_eq_trace_mul] at hiso
  simpa [X, Y, hS.eq] using hiso

theorem inner_matSymm_eq_trace {d : ℕ} (w z : EuclideanSpace ℝ (Fin (sdim d))) :
    (matSymm w * matSymm z).trace = inner ℝ w z := by
  have h := inner_vecSymm_eq_trace (isSymm_matSymm w) (isSymm_matSymm z)
  rw [vecSymm_matSymm, vecSymm_matSymm, transpose_matSymm] at h; exact h.symm

/-- Explicit `d = 3` (`sdim 3 = 6`) coordinate benchmark for `vecSymm S`. -/
theorem vecSymm_fin_three (S : Matrix (Fin 3) (Fin 3) ℝ) :
    vecSymm S ⟨0, by decide⟩ = S 0 0 ∧
      vecSymm S ⟨1, by decide⟩ = √2 * S 0 1 ∧
      vecSymm S ⟨2, by decide⟩ = S 1 1 ∧
      vecSymm S ⟨3, by decide⟩ = √2 * S 0 2 ∧
      vecSymm S ⟨4, by decide⟩ = √2 * S 1 2 ∧
      vecSymm S ⟨5, by decide⟩ = S 2 2 := by
  have h0 : (⟨0, by decide⟩ : Fin (sdim 3)) = upperTriFinEquiv 3 ⟨(0, 0), by decide⟩ := by
    ext; decide
  have h1 : (⟨1, by decide⟩ : Fin (sdim 3)) = upperTriFinEquiv 3 ⟨(0, 1), by decide⟩ := by
    ext; decide
  have h2 : (⟨2, by decide⟩ : Fin (sdim 3)) = upperTriFinEquiv 3 ⟨(1, 1), by decide⟩ := by
    ext; decide
  have h3 : (⟨3, by decide⟩ : Fin (sdim 3)) = upperTriFinEquiv 3 ⟨(0, 2), by decide⟩ := by
    ext; decide
  have h4 : (⟨4, by decide⟩ : Fin (sdim 3)) = upperTriFinEquiv 3 ⟨(1, 2), by decide⟩ := by
    ext; decide
  have h5 : (⟨5, by decide⟩ : Fin (sdim 3)) = upperTriFinEquiv 3 ⟨(2, 2), by decide⟩ := by
    ext; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, vecSymm_apply_upperTriFinEquiv]; simp
  · rw [h1, vecSymm_apply_upperTriFinEquiv]; simp
  · rw [h2, vecSymm_apply_upperTriFinEquiv]; simp
  · rw [h3, vecSymm_apply_upperTriFinEquiv]; simp
  · rw [h4, vecSymm_apply_upperTriFinEquiv]; simp
  · rw [h5, vecSymm_apply_upperTriFinEquiv]; simp

/-- `PiLp 2` Cartesian product $\prod_i \mathcal{K}_i$ of proper cones. -/
def piProperCone {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (K : ∀ i, ProperCone ℝ (E i)) : ProperCone ℝ (PiLp 2 E) where
  carrier := {x | ∀ i, x i ∈ K i}
  add_mem' ha hb i := (K i).add_mem (ha i) (hb i)
  zero_mem' i := (K i).zero_mem
  smul_mem' c _ ha i := (K i).smul_mem (ha i) c.2
  isClosed' := by
    rw [show {x : PiLp 2 E | ∀ i, x i ∈ K i} = ⋂ i, {x : PiLp 2 E | x i ∈ K i} by ext; simp]
    exact isClosed_iInter fun i ↦ (K i).isClosed.preimage (PiLp.continuous_apply 2 E i)

lemma piProperCone_def {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (K : ∀ i, ProperCone ℝ (E i)) :
    (piProperCone K : Set (PiLp 2 E)) = {x | ∀ i, x i ∈ K i} := rfl

@[simp, grind =] lemma mem_piProperCone_iff {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {K : ∀ i, ProperCone ℝ (E i)} {x : PiLp 2 E} :
    x ∈ piProperCone K ↔ ∀ i, x i ∈ K i := .rfl

theorem mem_interior_piProperCone_iff {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {K : ∀ i, ProperCone ℝ (E i)} {x : PiLp 2 E} :
    x ∈ interior (piProperCone K : Set (PiLp 2 E)) ↔ ∀ i, x i ∈ interior (K i : Set (E i)) := by
  let e : PiLp 2 E ≃ₜ (∀ i, E i) := PiLp.homeomorph 2 E
  have hset : (piProperCone K : Set (PiLp 2 E)) =
      e ⁻¹' Set.pi Set.univ (fun i ↦ (K i : Set (E i))) := by
    ext y; simp [e, PiLp.homeomorph]
  rw [hset, ← e.preimage_interior, Set.mem_preimage, interior_pi_set Set.finite_univ,
    Set.mem_univ_pi]
  rfl

theorem isSalient_piProperCone_iff {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {K : ∀ i, ProperCone ℝ (E i)} :
    (piProperCone K).IsSalient ↔ ∀ i, (K i).IsSalient := by
  classical
  refine ⟨fun h i u hu hnu ↦ ?_, fun h x hx hnx ↦ ?_⟩
  · let z : PiLp 2 E := WithLp.toLp 2 (Function.update 0 i u)
    have hz : z ∈ piProperCone K := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa [z] using hu
      · simp [z, hne]
    have hnz : -z ∈ piProperCone K := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa [z] using hnu
      · simp [z, hne]
    simpa [z] using congrArg (fun w : PiLp 2 E ↦ w i) (h hz hnz)
  · ext i; exact h i (hx i) (hnx i)

theorem isSolid_piProperCone_iff {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {K : ∀ i, ProperCone ℝ (E i)} :
    (piProperCone K).IsSolid ↔ ∀ i, (K i).IsSolid :=
  ⟨fun ⟨z, hz⟩ i ↦ ⟨z i, (mem_interior_piProperCone_iff.mp hz) i⟩,
    fun h ↦ ⟨WithLp.toLp 2 fun i ↦ (h i).some,
      mem_interior_piProperCone_iff.mpr fun i ↦ (h i).some_mem⟩⟩

theorem isRegular_piProperCone_iff {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {K : ∀ i, ProperCone ℝ (E i)} :
    (piProperCone K).IsRegular ↔ ∀ i, (K i).IsRegular := by
  simp only [ProperCone.isRegular_iff, isSalient_piProperCone_iff, isSolid_piProperCone_iff,
    forall_and]

@[simp] theorem innerDual_piProperCone {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (K : ∀ i, ProperCone ℝ (E i)) :
    ProperCone.innerDual (piProperCone K : Set (PiLp 2 E)) =
      piProperCone (fun i ↦ ProperCone.innerDual (K i : Set (E i))) := by
  classical
  ext z
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_piProperCone_iff]
  refine ⟨fun h i u hu ↦ ?_, fun hz x hx ↦ ?_⟩
  · let w : PiLp 2 E := WithLp.toLp 2 (Function.update 0 i u)
    have hw : ∀ j, w j ∈ K j := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa [w] using hu
      · simp [w, hne]
    have h0 : 0 ≤ inner ℝ w z := h hw
    rw [PiLp.inner_apply] at h0
    have hsum : (∑ j : ι, inner ℝ (w j) (z j)) = inner ℝ u (z i) := by
      rw [Finset.sum_eq_single i]
      · simp [w]
      · intro j _ hne; simp [w, hne]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rwa [hsum] at h0
  · change 0 ≤ inner ℝ x z
    rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ hz i (hx i)

/-! ### 3. Primitive (irreducible) proper cones and duality -/

/-- A proper cone `K` is *reducible* if it decomposes as a product of two positive-dimensional
proper cones along a linear equivalence `E ≃ₗ[ℝ] ℝ^q₁ × ℝ^q₂`. -/
def IsReducibleCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ProperCone ℝ E) : Prop :=
  ∃ (q₁ q₂ : ℕ) (_ : 0 < q₁) (_ : 0 < q₂)
    (T : E ≃ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin q₁) × EuclideanSpace ℝ (Fin q₂)))
    (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₁)))
    (K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₂))),
    ∀ x : E, x ∈ K ↔ (T x).fst ∈ K₁ ∧ (T x).snd ∈ K₂

lemma isReducibleCone_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ProperCone ℝ E) :
    IsReducibleCone K =
      ∃ (q₁ q₂ : ℕ) (_ : 0 < q₁) (_ : 0 < q₂)
        (T : E ≃ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin q₁) × EuclideanSpace ℝ (Fin q₂)))
        (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₁)))
        (K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₂))),
        ∀ x : E, x ∈ K ↔ (T x).fst ∈ K₁ ∧ (T x).snd ∈ K₂ := rfl

/-- A proper cone `K` is *primitive* (irreducible) if it is not reducible. -/
def IsPrimitiveCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ProperCone ℝ E) : Prop := ¬ IsReducibleCone K

lemma isPrimitiveCone_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ProperCone ℝ E) :
    IsPrimitiveCone K = ¬ IsReducibleCone K := rfl

@[simp, grind =] lemma isPrimitiveCone_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ProperCone ℝ E} :
    IsPrimitiveCone K ↔ ¬ IsReducibleCone K := .rfl

theorem isReducibleCone_iff_exists_sets {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ProperCone ℝ E} :
    IsReducibleCone K ↔
      ∃ (q₁ q₂ : ℕ) (_ : 0 < q₁) (_ : 0 < q₂)
        (T : E ≃ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin q₁) × EuclideanSpace ℝ (Fin q₂)))
        (S₁ : Set (EuclideanSpace ℝ (Fin q₁))) (S₂ : Set (EuclideanSpace ℝ (Fin q₂))),
        ∀ x : E, x ∈ K ↔ (T x).fst ∈ S₁ ∧ (T x).snd ∈ S₂ := by
  refine ⟨fun ⟨q₁, q₂, hq₁, hq₂, T, K₁, K₂, hK⟩ ↦ ⟨q₁, q₂, hq₁, hq₂, T, K₁, K₂, hK⟩, ?_⟩
  rintro ⟨q₁, q₂, hq₁, hq₂, T, S₁, S₂, hK⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin q₁)) ∈ S₁ ∧ (0 : EuclideanSpace ℝ (Fin q₂)) ∈ S₂ := by
    simpa using (hK 0).mp K.zero_mem
  let M : WithLp 2 (EuclideanSpace ℝ (Fin q₁) × EuclideanSpace ℝ (Fin q₂)) ≃L[ℝ] E :=
    T.symm.toContinuousLinearEquiv
  let ι₁ : EuclideanSpace ℝ (Fin q₁) →L[ℝ] E :=
    M.toContinuousLinearMap.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin q₁)) (EuclideanSpace ℝ (Fin q₂))))
  let ι₂ : EuclideanSpace ℝ (Fin q₂) →L[ℝ] E :=
    M.toContinuousLinearMap.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin q₁)) (EuclideanSpace ℝ (Fin q₂))))
  refine ⟨q₁, q₂, hq₁, hq₂, T, K.comap ι₁, K.comap ι₂, fun x ↦ ?_⟩
  rw [hK x, ProperCone.mem_comap, ProperCone.mem_comap]
  have h₁ : T (ι₁ (T x).fst) = WithLp.toLp 2 ((T x).fst, 0) := T.apply_symm_apply _
  have h₂ : T (ι₂ (T x).snd) = WithLp.toLp 2 (0, (T x).snd) := T.apply_symm_apply _
  rw [hK (ι₁ (T x).fst), hK (ι₂ (T x).snd), h₁, h₂]
  simp [h0.1, h0.2]

theorem isReducibleCone_iff_exists_pi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ProperCone ℝ E} :
    IsReducibleCone K ↔
      ∃ (m : ℕ) (_ : 2 ≤ m) (q : Fin m → ℕ) (_ : ∀ i, 0 < q i)
        (T : E ≃ₗ[ℝ] PiLp 2 (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (q i))))
        (C : ∀ i : Fin m, ProperCone ℝ (EuclideanSpace ℝ (Fin (q i)))),
        ∀ x : E, x ∈ K ↔ ∀ i, T x i ∈ C i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q₁, q₂, hq₁, hq₂, T, K₁, K₂, hK⟩
    let q : Fin 2 → ℕ := Fin.cases q₁ (fun _ ↦ q₂)
    have hq : ∀ i : Fin 2, 0 < q i := Fin.forall_fin_two.mpr ⟨hq₁, hq₂⟩
    let e : WithLp 2 (EuclideanSpace ℝ (Fin q₁) × EuclideanSpace ℝ (Fin q₂)) ≃ₗ[ℝ]
        PiLp 2 (fun i : Fin 2 ↦ EuclideanSpace ℝ (Fin (q i))) :=
      { toFun := fun z ↦ WithLp.toLp 2 (Fin.cases z.fst (fun _ ↦ z.snd))
        invFun := fun p ↦ WithLp.toLp 2 (p 0, p 1)
        map_add' := fun a b ↦ (WithLp.equiv 2 _).injective (by
          funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl)
        map_smul' := fun c a ↦ (WithLp.equiv 2 _).injective (by
          funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl)
        left_inv := fun z ↦ (WithLp.equiv 2 _).injective rfl
        right_inv := fun p ↦ (WithLp.equiv 2 _).injective (by
          funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl) }
    let C : ∀ i : Fin 2, ProperCone ℝ (EuclideanSpace ℝ (Fin (q i))) := Fin.cases K₁ (fun _ ↦ K₂)
    refine ⟨2, le_rfl, q, hq, T.trans e, C, fun x ↦ ?_⟩
    rw [hK x, Fin.forall_fin_two]; rfl
  · rintro ⟨m, hm, q, hq, T, C, hK⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hk : 1 ≤ k := by omega
    let F₂ := PiLp 2 (fun j : Fin k ↦ EuclideanSpace ℝ (Fin (q j.succ)))
    let q₂ : ℕ := Module.finrank ℝ F₂
    have hq₂ : 0 < q₂ := by
      let j₀ : Fin k := ⟨0, hk⟩
      let proj₀ : F₂ →ₗ[ℝ] EuclideanSpace ℝ (Fin (q j₀.succ)) :=
        (PiLp.proj (p := 2) (𝕜 := ℝ)
          (fun j : Fin k ↦ EuclideanSpace ℝ (Fin (q j.succ))) j₀).toLinearMap
      have hsurj : Function.Surjective proj₀ := fun v ↦
        ⟨WithLp.toLp 2 (Function.update (0 : ∀ j : Fin k, EuclideanSpace ℝ (Fin (q j.succ))) j₀ v),
          by change Function.update (0 : ∀ j : Fin k, EuclideanSpace ℝ (Fin (q j.succ))) j₀ v j₀ = v
             simp⟩
      have hle := LinearMap.finrank_range_le proj₀
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin] at hle
      exact lt_of_lt_of_le (hq j₀.succ) hle
    have hfin : Module.finrank ℝ F₂ = Module.finrank ℝ (EuclideanSpace ℝ (Fin q₂)) := by
      rw [finrank_euclideanSpace_fin]
    let e₂ : F₂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin q₂) := LinearEquiv.ofFinrankEq F₂ _ hfin
    let splitPi : PiLp 2 (fun i : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin (q i))) ≃ₗ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (q 0)) × EuclideanSpace ℝ (Fin q₂)) :=
      { toFun := fun p ↦ WithLp.toLp 2 (p 0, e₂ (WithLp.toLp 2 fun j ↦ p j.succ))
        invFun := fun z ↦ WithLp.toLp 2 (Fin.cases z.fst (fun j ↦ (e₂.symm z.snd) j))
        map_add' := fun a b ↦ (WithLp.equiv 2 _).injective
          (Prod.ext rfl (by change e₂ _ = e₂ _ + e₂ _; rw [← map_add]; rfl))
        map_smul' := fun c a ↦ (WithLp.equiv 2 _).injective
          (Prod.ext rfl (by change e₂ _ = c • e₂ _; rw [← map_smul]; rfl))
        left_inv := fun p ↦ (WithLp.equiv 2 _).injective (by
          funext i
          refine Fin.cases rfl (fun j ↦ ?_) i
          change (e₂.symm (e₂ (WithLp.toLp 2 fun j' ↦ p.ofLp j'.succ))).ofLp j = p.ofLp j.succ
          rw [LinearEquiv.symm_apply_apply])
        right_inv := fun z ↦ (WithLp.equiv 2 _).injective (Prod.ext rfl (by simp)) }
    let K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin q₂)) :=
      (piProperCone fun j : Fin k ↦ C j.succ).comap
        e₂.symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨q 0, q₂, hq 0, hq₂, T.trans splitPi, C 0, K₂, fun x ↦ ?_⟩
    rw [hK x, Fin.forall_fin_succ]
    refine and_congr Iff.rfl ?_
    change (∀ i : Fin k, (T x).ofLp i.succ ∈ C i.succ) ↔
      e₂ (WithLp.toLp 2 fun j ↦ (T x).ofLp j.succ) ∈ K₂
    rw [show K₂ = (piProperCone fun j : Fin k ↦ C j.succ).comap
      e₂.symm.toContinuousLinearEquiv.toContinuousLinearMap from rfl, ProperCone.mem_comap]
    change (∀ i : Fin k, (T x).ofLp i.succ ∈ C i.succ) ↔
      (e₂.symm (e₂ (WithLp.toLp 2 fun j ↦ (T x).ofLp j.succ))) ∈ piProperCone fun j ↦ C j.succ
    rw [LinearEquiv.symm_apply_apply]
    rfl

private theorem IsReducibleCone.innerDual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E}
    (h : IsReducibleCone K) : IsReducibleCone (ProperCone.innerDual (K : Set E)) := by
  obtain ⟨q₁, q₂, hq₁, hq₂, T, K₁, K₂, hK⟩ := h
  let F := WithLp 2 (EuclideanSpace ℝ (Fin q₁) × EuclideanSpace ℝ (Fin q₂))
  let M : F ≃L[ℝ] E := T.symm.toContinuousLinearEquiv
  let T' : E ≃ₗ[ℝ] F :=
    { toFun := (M : F →L[ℝ] E).adjoint
      invFun := (M.symm : E →L[ℝ] F).adjoint
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun y ↦ by
        have hcomp : ((M : F →L[ℝ] E).comp (M.symm : E →L[ℝ] F)).adjoint y = y := by
          have hid : (M : F →L[ℝ] E).comp (M.symm : E →L[ℝ] F) = ContinuousLinearMap.id ℝ E := by
            ext z; simp
          rw [hid, ContinuousLinearMap.adjoint_id]; rfl
        rwa [ContinuousLinearMap.adjoint_comp] at hcomp
      right_inv := fun u ↦ by
        have hcomp : ((M.symm : E →L[ℝ] F).comp (M : F →L[ℝ] E)).adjoint u = u := by
          have hid : (M.symm : E →L[ℝ] F).comp (M : F →L[ℝ] E) = ContinuousLinearMap.id ℝ F := by
            ext z; simp
          rw [hid, ContinuousLinearMap.adjoint_id]; rfl
        rwa [ContinuousLinearMap.adjoint_comp] at hcomp }
  refine ⟨q₁, q₂, hq₁, hq₂, T',
    ProperCone.innerDual (K₁ : Set _), ProperCone.innerDual (K₂ : Set _), fun y ↦ ?_⟩
  rw [← ProperCone.mem_prodLp_iff, ← ProperCone.innerDual_prodLp, ProperCone.mem_innerDual,
    ProperCone.mem_innerDual]
  refine ⟨fun hy u hu ↦ ?_, fun hy x hx ↦ ?_⟩
  · have hMu : M u ∈ K := (hK (M u)).mpr (by simpa [M] using hu)
    change 0 ≤ inner ℝ u ((M : F →L[ℝ] E).adjoint y)
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hy hMu
  · have hTx : T x ∈ K₁.prodLp K₂ := (hK x).mp hx
    have hle : 0 ≤ inner ℝ (T x) (T' y) := hy hTx
    change 0 ≤ inner ℝ (T x) ((M : F →L[ℝ] E).adjoint y) at hle
    rw [ContinuousLinearMap.adjoint_inner_right] at hle
    simpa [M] using hle

theorem isReducibleCone_innerDual_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E} :
    IsReducibleCone (ProperCone.innerDual (K : Set E)) ↔ IsReducibleCone K :=
  ⟨fun h ↦ by simpa only [ProperCone.innerDual_innerDual] using h.innerDual, fun h ↦ h.innerDual⟩

theorem isPrimitiveCone_innerDual_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E} :
    IsPrimitiveCone (ProperCone.innerDual (K : Set E)) ↔ IsPrimitiveCone K :=
  not_congr isReducibleCone_innerDual_iff

/-- $\mathcal{K}^\ast$ is a primitive regular cone iff $\mathcal{K}$ is primitive regular. -/
theorem isPrimitiveRegular_innerDual_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E} :
    (ProperCone.innerDual (K : Set E)).IsRegular ∧
        IsPrimitiveCone (ProperCone.innerDual (K : Set E)) ↔
      K.IsRegular ∧ IsPrimitiveCone K :=
  and_congr ProperCone.isRegular_innerDual_iff isPrimitiveCone_innerDual_iff

theorem isPrimitiveCone_of_finrank_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ProperCone ℝ E}
    (hdim : Module.finrank ℝ E ≤ 1) : IsPrimitiveCone K := by
  rintro ⟨q₁, q₂, hq₁, hq₂, T, -, -, -⟩
  have hfin := T.finrank_eq
  rw [show Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin q₁) × EuclideanSpace ℝ (Fin q₂))) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin q₁) × EuclideanSpace ℝ (Fin q₂)) from
    (WithLp.linearEquiv 2 ℝ _).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hfin
  omega

theorem isPrimitiveRegular_nonnegOrthant_fin_one :
    (ProperCone.nonnegOrthant (Fin 1)).IsRegular ∧
      IsPrimitiveCone (ProperCone.nonnegOrthant (Fin 1)) :=
  ⟨ProperCone.isRegular_nonnegOrthant (Fin 1),
    isPrimitiveCone_of_finrank_le_one (by simp)⟩

theorem isReducibleCone_nonnegOrthant_fin_two :
    IsReducibleCone (ProperCone.nonnegOrthant (Fin 2)) := by
  let T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    { toFun := fun x ↦ WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ x 0), WithLp.toLp 2 (fun _ ↦ x 1))
      invFun := fun z ↦ !₂[z.fst 0, z.snd 0]
      map_add' := fun x y ↦ (WithLp.equiv 2 _).injective (Prod.ext (by ext; simp) (by ext; simp))
      map_smul' := fun c x ↦ (WithLp.equiv 2 _).injective (Prod.ext (by ext; simp) (by ext; simp))
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦
        (WithLp.equiv 2 _).injective
          (Prod.ext (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)) }
  refine ⟨1, 1, zero_lt_one, zero_lt_one, T,
    ProperCone.nonnegOrthant (Fin 1), ProperCone.nonnegOrthant (Fin 1), fun x ↦ ?_⟩
  simp only [ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_two, Fin.forall_fin_one]
  rfl

theorem not_isPrimitiveCone_nonnegOrthant_fin_two :
    ¬ IsPrimitiveCone (ProperCone.nonnegOrthant (Fin 2)) :=
  not_not.mpr isReducibleCone_nonnegOrthant_fin_two

end Papers.arxiv_2005_01136
