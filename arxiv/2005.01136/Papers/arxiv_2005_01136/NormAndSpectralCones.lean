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

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Optimization.Conic.ExponentialCone
public import PaperLib.Optimization.Conic.PowerCone
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Papers.arxiv_2005_01136.Form

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Standard Cones, Infinity-Norm Cones, and Spectral-Norm Cones

This module formalizes under standard Lean axioms the standard MOSEK/Hypatia cones
($\mathcal{K}_{\ge}$, $\mathcal{K}_{\ell_2}$, $\mathcal{K}_{\mathrm{sqr}}$,
$\mathcal{K}_{\succeq}$, $3$-dimensional $\mathcal{K}_{\exp}$ and $\mathcal{K}_{\mathrm{pow}}$),
the $\ell_\infty$/$\ell_1$ norm cones and their linear-program extended formulations, and the matrix
spectral/nuclear norm cones ($\mathcal{K}_{\ell_{\mathrm{spec}}(r, s)}$ and
$\mathcal{K}_{\ell_{\mathrm{spec}}(r, s)}^\ast$) together with their positive-semidefinite extended
formulations from Coey, Kapelevich, and Vielma, *Solving natural conic formulations with Hypatia.jl*
(`arXiv:2005.01136`, Section 4 preamble and Subsections 4.1–4.2).

## Main declarations

- `Papers.arxiv_2005_01136.nonnegCone`, `Papers.arxiv_2005_01136.nonnegScalarCone`,
  `Papers.arxiv_2005_01136.socCone`, `Papers.arxiv_2005_01136.rsocCone`,
  `Papers.arxiv_2005_01136.psdVecCone`, `Papers.arxiv_2005_01136.expCone3`,
  `Papers.arxiv_2005_01136.powerCone3`.
- `Papers.arxiv_2005_01136.linfCone`, `Papers.arxiv_2005_01136.l1Cone`,
  `Papers.arxiv_2005_01136.innerDual_linfCone`, `Papers.arxiv_2005_01136.linfConeEF`,
  `Papers.arxiv_2005_01136.l1ConeEF`, `Papers.arxiv_2005_01136.isRegular_linfCone`.
- `Papers.arxiv_2005_01136.singularVals`, `Papers.arxiv_2005_01136.spectralNormMat`,
  `Papers.arxiv_2005_01136.nuclearNormMat`, `Papers.arxiv_2005_01136.spectralNormCone`,
  `Papers.arxiv_2005_01136.nuclearNormCone`,
  `Papers.arxiv_2005_01136.innerDual_spectralNormCone`,
  `Papers.arxiv_2005_01136.pairVec_mem_spectralNormCone_iff_blockPSD`,
  `Papers.arxiv_2005_01136.spectralNormConeEF`,
  `Papers.arxiv_2005_01136.pairVec_mem_nuclearNormCone_iff_exists_blockPSD`,
  `Papers.arxiv_2005_01136.nuclearNormConeEF`.

## Source correspondence

- `sections/cones.tex` (, lines 4–41): `nonnegCone`, `socCone`, `rsocCone`,
  `psdVecCone`, `expCone3`, `powerCone3` and their self-duality / regularity theorems.
- `sections/cones.tex`:
  `linfCone`, `l1Cone`, `innerDual_linfCone`, `innerDual_l1Cone`, `linfConeEF`, `l1ConeEF`.
- `sections/cones.tex`:
  `spectralNormCone`, `nuclearNormCone`, `innerDual_spectralNormCone`,
  `innerDual_nuclearNormCone`, `pairVec_mem_spectralNormCone_iff_blockPSD`, `spectralNormConeEF`,
  `pairVec_mem_nuclearNormCone_iff_exists_blockPSD`, `nuclearNormConeEF`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2005_01136

/-! ### 1. Standard cones: nonnegative, second-order, rotated SOC, PSD, 3D exp, 3D power -/

/-- Nonnegative scalar cone $\mathbb{R}_{\ge 0} \subset \mathbb{R}$. -/
def nonnegScalarCone : ProperCone ℝ ℝ where
  carrier := {x : ℝ | 0 ≤ x}
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; exact add_nonneg ha hb
  zero_mem' := by simp only [Set.mem_ofPred_eq]; exact le_rfl
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢; exact mul_nonneg c.2 ha
  isClosed' := isClosed_le continuous_const continuous_id

lemma nonnegScalarCone_def : (nonnegScalarCone : Set ℝ) = {x : ℝ | 0 ≤ x} := rfl

@[simp, grind =] lemma mem_nonnegScalarCone_iff {x : ℝ} : x ∈ nonnegScalarCone ↔ 0 ≤ x := .rfl

/-- Nonnegative scalar cone $\mathcal{K}_{\ge} = \mathbb{R}_{\ge 0} \subset \mathbb{R}^1$. -/
noncomputable def nonnegCone : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)) :=
  ProperCone.nonnegOrthant (Fin 1)

lemma nonnegCone_def : nonnegCone = ProperCone.nonnegOrthant (Fin 1) := rfl

@[simp, grind =] lemma mem_nonnegCone_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ nonnegCone ↔ 0 ≤ x 0 := by
  change x ∈ ProperCone.nonnegOrthant (Fin 1) ↔ 0 ≤ x 0
  rw [ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_one]

@[simp] theorem innerDual_nonnegCone :
    ProperCone.innerDual (nonnegCone : Set (EuclideanSpace ℝ (Fin 1))) = nonnegCone :=
  (ProperCone.isSelfDual_nonnegOrthant (Fin 1)).innerDual_eq

theorem isRegular_nonnegCone : nonnegCone.IsRegular := ProperCone.isRegular_nonnegOrthant (Fin 1)

/-- Second-order cone $\mathcal{K}_{\ell_2} \subset \mathbb{R}^{1 + d}$. -/
noncomputable def socCone (d : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + d))) :=
  (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))).comap
    (splitOneEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma socCone_def (d : ℕ) :
    socCone d = (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))).comap
      (splitOneEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl

@[simp, grind =] lemma mem_socCone_iff {d : ℕ} {z : EuclideanSpace ℝ (Fin (1 + d))} :
    z ∈ socCone d ↔ ‖tailVec z‖ ≤ headCoord z := by
  rw [socCone_def, ProperCone.mem_comap]
  change (splitOneEquiv d).symm z ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) ↔ _
  rw [ProperCone.mem_secondOrderCone_iff]; rfl

lemma pairVec_mem_socCone_iff {d : ℕ} {u : ℝ} {w : EuclideanSpace ℝ (Fin d)} :
    pairVec u w ∈ socCone d ↔ ‖w‖ ≤ u := by simp

@[simp] theorem innerDual_socCone (d : ℕ) :
    ProperCone.innerDual (socCone d : Set (EuclideanSpace ℝ (Fin (1 + d)))) = socCone d := by
  let e : EuclideanSpace ℝ (Fin (1 + d)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (splitOneEquiv d).symm
  ext z
  rw [ProperCone.mem_innerDual]
  change (∀ x ∈ socCone d, 0 ≤ inner ℝ x z) ↔ z ∈ socCone d
  have heq : (∀ x ∈ socCone d, 0 ≤ inner ℝ x z) ↔
      ∀ y ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)), 0 ≤ inner ℝ y (e z) := by
    refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
    · have hmem : e.symm y ∈ socCone d := by
        change e (e.symm y) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))
        rwa [LinearIsometryEquiv.apply_symm_apply]
      have h0 := h (e.symm y) hmem
      rwa [← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply] at h0
    · have hy : e x ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) := hx
      simpa [e.inner_map_map] using h (e x) hy
  rw [heq]
  have hdual :
      (∀ y ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)), 0 ≤ inner ℝ y (e z)) ↔
      e z ∈ ProperCone.innerDual
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := by
    rw [ProperCone.mem_innerDual]; rfl
  rw [hdual, ProperCone.innerDual_secondOrderCone]; rfl

theorem mem_interior_socCone_iff {d : ℕ} {z : EuclideanSpace ℝ (Fin (1 + d))} :
    z ∈ interior (socCone d : Set (EuclideanSpace ℝ (Fin (1 + d)))) ↔
      ‖tailVec z‖ < headCoord z := by
  let e : EuclideanSpace ℝ (Fin (1 + d)) ≃ₜ WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (splitOneEquiv d).symm.toContinuousLinearEquiv.toHomeomorph
  have hset : (socCone d : Set (EuclideanSpace ℝ (Fin (1 + d)))) =
      e ⁻¹' (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := rfl
  rw [hset, ← e.preimage_interior, Set.mem_preimage, ProperCone.mem_interior_secondOrderCone_iff]
  rfl

theorem isRegular_socCone (d : ℕ) : (socCone d).IsRegular := by
  refine ⟨fun x hx hnx ↦ ?_, ⟨pairVec 1 0, mem_interior_socCone_iff.mpr (by simp)⟩⟩
  have h1 : ‖tailVec x‖ ≤ headCoord x := mem_socCone_iff.mp hx
  have h2 : ‖tailVec (-x)‖ ≤ headCoord (-x) := mem_socCone_iff.mp hnx
  have hhead : headCoord (-x) = -headCoord x := rfl
  have htail : tailVec (-x) = -tailVec x := by
    ext i; rw [tailVec_apply, PiLp.neg_apply, PiLp.neg_apply, tailVec_apply]
  rw [hhead, htail, norm_neg] at h2
  have hz1 : headCoord x = 0 := by linarith [norm_nonneg (tailVec x)]
  have hz2 : tailVec x = 0 := norm_le_zero_iff.mp (by linarith)
  rw [← pairVec_headCoord_tailVec x, hz1, hz2, pairVec_zero]

/-- Rotated second-order cone $\mathcal{K}_{\mathrm{sqr}} \subset \mathbb{R}^{2 + d}$. -/
noncomputable def rsocCone (d : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin (2 + d))) :=
  (ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin d))).comap
    (splitTwoEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma rsocCone_def (d : ℕ) :
    rsocCone d = (ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin d))).comap
      (splitTwoEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl

@[simp, grind =] lemma mem_rsocCone_iff {d : ℕ} {z : EuclideanSpace ℝ (Fin (2 + d))} :
    z ∈ rsocCone d ↔ 0 ≤ fstCoord z ∧ 0 ≤ sndCoord z ∧
      ‖restVec z‖ ^ 2 ≤ 2 * fstCoord z * sndCoord z := by
  rw [rsocCone_def, ProperCone.mem_comap]
  change (splitTwoEquiv d).symm z ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin d)) ↔ _
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]; rfl

lemma tripleVec_mem_rsocCone_iff {d : ℕ} {u v : ℝ} {w : EuclideanSpace ℝ (Fin d)} :
    tripleVec u v w ∈ rsocCone d ↔ 0 ≤ u ∧ 0 ≤ v ∧ ‖w‖ ^ 2 ≤ 2 * u * v := by simp

@[simp] theorem innerDual_rsocCone (d : ℕ) :
    ProperCone.innerDual (rsocCone d : Set (EuclideanSpace ℝ (Fin (2 + d)))) = rsocCone d := by
  let e : EuclideanSpace ℝ (Fin (2 + d)) ≃ₗᵢ[ℝ]
      WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin d)) := (splitTwoEquiv d).symm
  ext z
  rw [ProperCone.mem_innerDual]
  change (∀ x ∈ rsocCone d, 0 ≤ inner ℝ x z) ↔ z ∈ rsocCone d
  have heq : (∀ x ∈ rsocCone d, 0 ≤ inner ℝ x z) ↔
      ∀ y ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin d)), 0 ≤ inner ℝ y (e z) := by
    refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
    · have hmem : e.symm y ∈ rsocCone d := by
        change e (e.symm y) ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin d))
        rwa [LinearIsometryEquiv.apply_symm_apply]
      have h0 := h (e.symm y) hmem
      rwa [← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply] at h0
    · have hy : e x ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin d)) := hx
      simpa [e.inner_map_map] using h (e x) hy
  rw [heq]
  have hdual : (∀ y ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin d)),
        0 ≤ inner ℝ y (e z)) ↔
      e z ∈ ProperCone.innerDual
        (ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := by
    rw [ProperCone.mem_innerDual]; rfl
  rw [hdual, ProperCone.innerDual_rotatedSecondOrderCone]; rfl

theorem mem_interior_rsocCone_iff {d : ℕ} {z : EuclideanSpace ℝ (Fin (2 + d))} :
    z ∈ interior (rsocCone d : Set (EuclideanSpace ℝ (Fin (2 + d)))) ↔
      0 < fstCoord z ∧ 0 < sndCoord z ∧ ‖restVec z‖ ^ 2 < 2 * fstCoord z * sndCoord z := by
  let e : EuclideanSpace ℝ (Fin (2 + d)) ≃ₜ
      WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin d)) :=
    (splitTwoEquiv d).symm.toContinuousLinearEquiv.toHomeomorph
  have hset : (rsocCone d : Set (EuclideanSpace ℝ (Fin (2 + d)))) =
      e ⁻¹' (ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := rfl
  rw [hset, ← e.preimage_interior, Set.mem_preimage,
    ProperCone.mem_interior_rotatedSecondOrderCone_iff]
  rfl

theorem isRegular_rsocCone (d : ℕ) : (rsocCone d).IsRegular := by
  refine ⟨fun x hx hnx ↦ ?_, ⟨tripleVec 1 1 0, mem_interior_rsocCone_iff.mpr (by norm_num)⟩⟩
  have h1 := mem_rsocCone_iff.mp hx
  have h2 := mem_rsocCone_iff.mp hnx
  have hf : fstCoord (-x) = -fstCoord x := rfl
  have hs : sndCoord (-x) = -sndCoord x := rfl
  rw [hf, hs] at h2
  have hz1 : fstCoord x = 0 := by linarith
  have hz2 : sndCoord x = 0 := by linarith
  have hw : restVec x = 0 := by
    have hsq : ‖restVec x‖ ^ 2 ≤ 0 := by
      have hle := h1.2.2
      rw [hz1, hz2] at hle
      linarith
    exact norm_le_zero_iff.mp (by nlinarith [sq_nonneg ‖restVec x‖])
  rw [← tripleVec_eta x, hz1, hz2, hw, tripleVec_zero]

/-- Vectorized positive semidefinite cone $\mathcal{K}_{\succeq} \subset
\mathbb{R}^{\mathrm{sd}(d)}$. -/
noncomputable def psdVecCone (d : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin (sdim d))) :=
  (ProperCone.psdCone (Fin d)).comap
    (symmFrobeniusEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma psdVecCone_def (d : ℕ) :
    psdVecCone d = (ProperCone.psdCone (Fin d)).comap
      (symmFrobeniusEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl

@[simp, grind =] lemma mem_psdVecCone_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin (sdim d))} :
    w ∈ psdVecCone d ↔ (matSymm w).PosSemidef := by
  rw [psdVecCone_def, ProperCone.mem_comap]
  change ((symmFrobeniusEquiv d).symm w) ∈ ProperCone.psdCone (Fin d) ↔ _
  rw [ProperCone.mem_psdCone_iff, symmFrobeniusEquiv_symm_toMatrix]

lemma vecSymm_mem_psdVecCone_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) :
    vecSymm S ∈ psdVecCone d ↔ S.PosSemidef := by
  rw [mem_psdVecCone_iff, matSymm_vecSymm hS]

@[simp] theorem innerDual_psdVecCone (d : ℕ) :
    ProperCone.innerDual (psdVecCone d : Set (EuclideanSpace ℝ (Fin (sdim d)))) = psdVecCone d := by
  let e : EuclideanSpace ℝ (Fin (sdim d)) ≃ₗᵢ[ℝ] Matrix.SymmFrobenius (Fin d) :=
    (symmFrobeniusEquiv d).symm
  ext z
  rw [ProperCone.mem_innerDual]
  change (∀ x ∈ psdVecCone d, 0 ≤ inner ℝ x z) ↔ z ∈ psdVecCone d
  have heq : (∀ x ∈ psdVecCone d, 0 ≤ inner ℝ x z) ↔
      ∀ y ∈ ProperCone.psdCone (Fin d), 0 ≤ inner ℝ y (e z) := by
    refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
    · have hmem : e.symm y ∈ psdVecCone d := by
        change e (e.symm y) ∈ ProperCone.psdCone (Fin d)
        rwa [LinearIsometryEquiv.apply_symm_apply]
      have h0 := h (e.symm y) hmem
      rwa [← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply] at h0
    · have hy : e x ∈ ProperCone.psdCone (Fin d) := hx
      simpa [e.inner_map_map] using h (e x) hy
  rw [heq]
  have hdual : (∀ y ∈ ProperCone.psdCone (Fin d), 0 ≤ inner ℝ y (e z)) ↔
      e z ∈ ProperCone.innerDual (ProperCone.psdCone (Fin d) : Set _) := by
    rw [ProperCone.mem_innerDual]; rfl
  rw [hdual, ProperCone.innerDual_psdCone]; rfl

theorem mem_interior_psdVecCone_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin (sdim d))} :
    w ∈ interior (psdVecCone d : Set (EuclideanSpace ℝ (Fin (sdim d)))) ↔ (matSymm w).PosDef := by
  let e : EuclideanSpace ℝ (Fin (sdim d)) ≃ₜ Matrix.SymmFrobenius (Fin d) :=
    (symmFrobeniusEquiv d).symm.toContinuousLinearEquiv.toHomeomorph
  have hset : (psdVecCone d : Set (EuclideanSpace ℝ (Fin (sdim d)))) =
      e ⁻¹' (ProperCone.psdCone (Fin d) : Set _) := rfl
  rw [hset, ← e.preimage_interior, Set.mem_preimage, ProperCone.mem_interior_psdCone_iff]
  rfl

theorem isRegular_psdVecCone (d : ℕ) : (psdVecCone d).IsRegular := by
  let e : EuclideanSpace ℝ (Fin (sdim d)) ≃ₗᵢ[ℝ] Matrix.SymmFrobenius (Fin d) :=
    (symmFrobeniusEquiv d).symm
  refine ⟨fun x hx hnx ↦ ?_, ?_⟩
  · have h1 : e x ∈ ProperCone.psdCone (Fin d) := hx
    have h2 : -(e x) ∈ ProperCone.psdCone (Fin d) := by
      have hmem : -x ∈ psdVecCone d := hnx
      change e (-x) ∈ ProperCone.psdCone (Fin d) at hmem
      rwa [map_neg] at hmem
    have hex0 : e x = 0 := (ProperCone.isSalient_psdCone (n := Fin d)) h1 h2
    exact e.injective (by simpa using hex0)
  · refine ⟨vecSymm (1 : Matrix (Fin d) (Fin d) ℝ), mem_interior_psdVecCone_iff.mpr ?_⟩
    rw [matSymm_vecSymm Matrix.isSymm_one]
    exact Matrix.PosDef.one

/-- Standard 3D exponential cone in `EuclideanSpace ℝ (Fin 3)` (`ProperCone.exponentialCone`). -/
noncomputable def expCone3 : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ProperCone.exponentialCone

lemma expCone3_def : expCone3 = ProperCone.exponentialCone := rfl

theorem isRegular_expCone3 : expCone3.IsRegular := ProperCone.isRegular_exponentialCone

/-- Standard 3D power cone in `EuclideanSpace ℝ (Fin 3)` (`ProperCone.powerCone`). -/
noncomputable def powerCone3 (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ProperCone.powerCone α hα₀ hα₁

lemma powerCone3_def (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    powerCone3 α hα₀ hα₁ = ProperCone.powerCone α hα₀ hα₁ := rfl

theorem isRegular_powerCone3 {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (powerCone3 α hα₀ hα₁).IsRegular := ProperCone.isRegular_powerCone hα₀ hα₁

/-! ### 2. Infinity-norm cone, $\ell_1$-norm cone, duality, and LP extended formulations -/

/-- Coordinatewise $\ell_1$ norm $\sum_i |w_i|$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def l1NormVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin d, |w i|

lemma l1NormVec_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    l1NormVec w = ∑ i : Fin d, |w i| := rfl

theorem l1NormVec_nonneg {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1NormVec w :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i)

theorem l1NormVec_add_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    l1NormVec (u + v) ≤ l1NormVec u + l1NormVec v := by
  simp only [l1NormVec_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

theorem l1NormVec_smul {d : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    l1NormVec (c • w) = |c| * l1NormVec w := by
  simp only [l1NormVec_def, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

@[simp] lemma l1NormVec_neg {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    l1NormVec (-w) = l1NormVec w := by simp [l1NormVec_def]

@[simp] lemma l1NormVec_zero (d : ℕ) : l1NormVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [l1NormVec_def]

@[simp] theorem l1NormVec_eq_zero_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    l1NormVec w = 0 ↔ w = 0 := by
  rw [l1NormVec_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (w i)]
  simp only [Finset.mem_univ, true_implies, abs_eq_zero]
  exact ⟨fun h ↦ by ext i; exact h i, fun hw i ↦ by rw [hw]; rfl⟩

theorem continuous_l1NormVec (d : ℕ) : Continuous (l1NormVec (d := d)) := by
  unfold l1NormVec
  fun_prop

theorem continuous_linfNormVec (d : ℕ) : Continuous (linfNormVec (m := d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hc : (linfNormVec (m := 0)) = fun _ ↦ 0 := by
      ext v; rw [Subsingleton.elim v 0, linfNormVec_zero]
    rw [hc]; exact continuous_const
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have heq : (linfNormVec (m := d)) = fun v ↦ (Finset.univ.sup' hne fun i ↦ |v i|) := by
      ext v
      refine le_antisymm ((linfNormVec_le_iff (le_trans (abs_nonneg _)
        (Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ ⟨0, hd⟩)))).mpr fun i ↦
          Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)) ?_
      rw [Finset.sup'_le_iff]
      intro i _; exact abs_apply_le_linfNormVec v i
    rw [heq]
    have hfin : ∀ s : Finset (Fin d), (hs : s.Nonempty) →
        Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ s.sup' hs fun i ↦ |v i|) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        have hc : (fun v : EuclideanSpace ℝ (Fin d) ↦
            ({a} : Finset (Fin d)).sup' (Finset.singleton_nonempty a) fun i ↦ |v i|) =
            fun v ↦ |v a| := by ext v; simp
        rw [hc]
        exact continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a)
      | cons a t ha ht ih =>
        have hc : (fun v : EuclideanSpace ℝ (Fin d) ↦
            (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) fun i ↦ |v i|) =
            fun v ↦ max |v a| (t.sup' ht fun i ↦ |v i|) := by
          ext v; exact Finset.sup'_cons ht (fun i ↦ |v i|)
        rw [hc]
        exact (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a)).max ih
    exact hfin Finset.univ hne

theorem inner_le_linf_mul_l1 {d : ℕ} (w z : EuclideanSpace ℝ (Fin d)) :
    |inner ℝ w z| ≤ linfNormVec w * l1NormVec z := by
  rw [PiLp.inner_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin d, |inner ℝ (w i) (z i)|
      = ∑ i : Fin d, |w i| * |z i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [abs_mul, mul_comm]
    _ ≤ ∑ i : Fin d, linfNormVec w * |z i| := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (abs_apply_le_linfNormVec w i) (abs_nonneg _)
    _ = linfNormVec w * l1NormVec z := by rw [← Finset.mul_sum, l1NormVec_def]

/-- Continuous linear projection `headCoord` onto index `0` of `ℝ^(1 + d)`. -/
noncomputable def headCoordCLM (d : ℕ) : EuclideanSpace ℝ (Fin (1 + d)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := headCoord
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Continuous linear projection `tailVec` onto trailing `d` coordinates of `ℝ^(1 + d)`. -/
noncomputable def tailVecCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (1 + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := tailVec
      map_add' := fun x y ↦ by
        ext i; rw [tailVec_apply, PiLp.add_apply, PiLp.add_apply, tailVec_apply, tailVec_apply]
      map_smul' := fun c x ↦ by
        ext i
        rw [tailVec_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply,
          smul_eq_mul, tailVec_apply] }

@[simp, grind =] lemma headCoordCLM_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (1 + d))) :
    headCoordCLM d z = headCoord z := rfl

@[simp, grind =] lemma tailVecCLM_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (1 + d))) :
    tailVecCLM d z = tailVec z := rfl

lemma tailVec_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin (1 + d))) :
    tailVec (x + y) = tailVec x + tailVec y := (tailVecCLM d).map_add x y

lemma tailVec_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (1 + d))) :
    tailVec (c • x) = c • tailVec x := (tailVecCLM d).map_smul c x

lemma tailVec_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin (1 + d))) :
    tailVec (-x) = -tailVec x := (tailVecCLM d).map_neg x

lemma tailVec_zero (d : ℕ) :
    tailVec (0 : EuclideanSpace ℝ (Fin (1 + d))) = 0 := (tailVecCLM d).map_zero

lemma tailVec_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin (1 + d))) :
    tailVec (x - y) = tailVec x - tailVec y := (tailVecCLM d).map_sub x y

lemma leftVec_add {m n : ℕ} (x y : EuclideanSpace ℝ (Fin (m + n))) :
    leftVec (x + y) = leftVec x + leftVec y := by
  rw [← leftVecCLM_apply, map_add, leftVecCLM_apply, leftVecCLM_apply]

lemma leftVec_smul {m n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (m + n))) :
    leftVec (c • x) = c • leftVec x := by
  rw [← leftVecCLM_apply, map_smul, leftVecCLM_apply]

lemma rightVec_add {m n : ℕ} (x y : EuclideanSpace ℝ (Fin (m + n))) :
    rightVec (x + y) = rightVec x + rightVec y := by
  rw [← rightVecCLM_apply, map_add, rightVecCLM_apply, rightVecCLM_apply]

lemma rightVec_smul {m n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (m + n))) :
    rightVec (c • x) = c • rightVec x := by
  rw [← rightVecCLM_apply, map_smul, rightVecCLM_apply]

lemma matRect_tailVec_add {r s : ℕ} (x y : EuclideanSpace ℝ (Fin (1 + r * s))) :
    matRect (tailVec (x + y)) = matRect (tailVec x) + matRect (tailVec y) := by
  rw [tailVec_add, ← matRectCLM_apply, map_add, matRectCLM_apply, matRectCLM_apply]

lemma matRect_tailVec_smul {r s : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (1 + r * s))) :
    matRect (tailVec (c • x)) = c • matRect (tailVec x) := by
  rw [tailVec_smul, ← matRectCLM_apply, map_smul, matRectCLM_apply]

lemma matRect_tailVec_neg {r s : ℕ} (x : EuclideanSpace ℝ (Fin (1 + r * s))) :
    matRect (tailVec (-x)) = -matRect (tailVec x) := by
  rw [tailVec_neg, ← matRectCLM_apply, map_neg, matRectCLM_apply]

lemma matRect_tailVec_zero (r s : ℕ) :
    matRect (tailVec (0 : EuclideanSpace ℝ (Fin (1 + r * s)))) = 0 := by
  rw [tailVec_zero, ← matRectCLM_apply, map_zero]

/-- The $\ell_\infty$ norm cone $\mathcal{K}_{\ell_\infty} = \{(u, w) \in \mathbb{R}_{\ge 0} \times
\mathbb{R}^d : u \ge \lVert w \rVert_\infty\}$. -/
noncomputable def linfCone (d : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + d))) where
  carrier := {z | 0 ≤ headCoord z ∧ linfNormVec (tailVec z) ≤ headCoord z}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    refine ⟨add_nonneg ha.1 hb.1, ?_⟩
    have hh : headCoord (a + b) = headCoord a + headCoord b := rfl
    rw [tailVec_add, hh]
    exact (linfNormVec_add_le _ _).trans (add_le_add ha.2 hb.2)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨le_rfl, by rw [tailVec_zero, linfNormVec_zero]; rfl⟩
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change 0 ≤ headCoord ((c : ℝ) • a) ∧
      linfNormVec (tailVec ((c : ℝ) • a)) ≤ headCoord ((c : ℝ) • a)
    refine ⟨mul_nonneg c.2 ha.1, ?_⟩
    have hh : headCoord ((c : ℝ) • a) = (c : ℝ) * headCoord a := rfl
    rw [tailVec_smul, hh, linfNormVec_le_iff (mul_nonneg c.2 ha.1)]
    intro i
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg c.2]
    exact mul_le_mul_of_nonneg_left ((abs_apply_le_linfNormVec (tailVec a) i).trans ha.2) c.2
  isClosed' := by
    have h1 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + d)) | 0 ≤ headCoord z} :=
      isClosed_le continuous_const (headCoordCLM d).continuous
    have h2 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + d)) |
        linfNormVec (tailVec z) ≤ headCoord z} :=
      isClosed_le ((continuous_linfNormVec d).comp (tailVecCLM d).continuous)
        (headCoordCLM d).continuous
    simpa [Set.ofPred_and] using h1.inter h2

lemma linfCone_def (d : ℕ) :
    (linfCone d : Set (EuclideanSpace ℝ (Fin (1 + d)))) =
      {z | 0 ≤ headCoord z ∧ linfNormVec (tailVec z) ≤ headCoord z} := rfl

@[simp, grind =] lemma mem_linfCone_iff {d : ℕ} {z : EuclideanSpace ℝ (Fin (1 + d))} :
    z ∈ linfCone d ↔ 0 ≤ headCoord z ∧ linfNormVec (tailVec z) ≤ headCoord z := .rfl

lemma pairVec_mem_linfCone_iff {d : ℕ} {u : ℝ} {w : EuclideanSpace ℝ (Fin d)} :
    pairVec u w ∈ linfCone d ↔ 0 ≤ u ∧ linfNormVec w ≤ u := by simp

/-- The $\ell_1$ norm cone $\mathcal{K}_{\ell_\infty}^\ast = \{(u, w) \in \mathbb{R}_{\ge 0} \times
\mathbb{R}^d : u \ge \lVert w \rVert_1\}$. -/
noncomputable def l1Cone (d : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + d))) where
  carrier := {z | 0 ≤ headCoord z ∧ l1NormVec (tailVec z) ≤ headCoord z}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    refine ⟨add_nonneg ha.1 hb.1, ?_⟩
    have hh : headCoord (a + b) = headCoord a + headCoord b := rfl
    rw [tailVec_add, hh]
    exact (l1NormVec_add_le _ _).trans (add_le_add ha.2 hb.2)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨le_rfl, by rw [tailVec_zero, l1NormVec_zero]; rfl⟩
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change 0 ≤ headCoord ((c : ℝ) • a) ∧ l1NormVec (tailVec ((c : ℝ) • a)) ≤ headCoord ((c : ℝ) • a)
    refine ⟨mul_nonneg c.2 ha.1, ?_⟩
    have hh : headCoord ((c : ℝ) • a) = (c : ℝ) * headCoord a := rfl
    rw [tailVec_smul, hh, l1NormVec_smul, abs_of_nonneg c.2]
    exact mul_le_mul_of_nonneg_left ha.2 c.2
  isClosed' := by
    have h1 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + d)) | 0 ≤ headCoord z} :=
      isClosed_le continuous_const (headCoordCLM d).continuous
    have h2 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + d)) |
        l1NormVec (tailVec z) ≤ headCoord z} :=
      isClosed_le ((continuous_l1NormVec d).comp (tailVecCLM d).continuous)
        (headCoordCLM d).continuous
    simpa [Set.ofPred_and] using h1.inter h2

lemma l1Cone_def (d : ℕ) :
    (l1Cone d : Set (EuclideanSpace ℝ (Fin (1 + d)))) =
      {z | 0 ≤ headCoord z ∧ l1NormVec (tailVec z) ≤ headCoord z} := rfl

@[simp, grind =] lemma mem_l1Cone_iff {d : ℕ} {z : EuclideanSpace ℝ (Fin (1 + d))} :
    z ∈ l1Cone d ↔ 0 ≤ headCoord z ∧ l1NormVec (tailVec z) ≤ headCoord z := .rfl

lemma pairVec_mem_l1Cone_iff {d : ℕ} {u : ℝ} {w : EuclideanSpace ℝ (Fin d)} :
    pairVec u w ∈ l1Cone d ↔ 0 ≤ u ∧ l1NormVec w ≤ u := by simp

@[simp] theorem innerDual_linfCone (d : ℕ) :
    ProperCone.innerDual (linfCone d : Set (EuclideanSpace ℝ (Fin (1 + d)))) = l1Cone d := by
  ext z
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_l1Cone_iff]
  refine ⟨fun hz ↦ ?_, fun ⟨hz0, hz1⟩ x hx ↦ ?_⟩
  · have hu : 0 ≤ headCoord z := by
      have h0 := hz (x := pairVec 1 0) (by simp)
      rw [← pairVec_headCoord_tailVec z, inner_pairVec, inner_zero_left, add_zero, one_mul] at h0
      exact h0
    refine ⟨hu, ?_⟩
    let w : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i ↦ if 0 ≤ tailVec z i then -1 else 1
    have hw_mem : pairVec 1 w ∈ linfCone d := by
      refine pairVec_mem_linfCone_iff.mpr
        ⟨zero_le_one, (linfNormVec_le_iff zero_le_one).mpr fun i ↦ ?_⟩
      change |if 0 ≤ tailVec z i then (-1 : ℝ) else 1| ≤ 1
      split_ifs <;> norm_num
    have hinner := hz (x := pairVec 1 w) hw_mem
    rw [← pairVec_headCoord_tailVec z, inner_pairVec, one_mul, PiLp.inner_apply] at hinner
    have hsum : (∑ i : Fin d, inner ℝ (w i) (tailVec z i)) = -l1NormVec (tailVec z) := by
      rw [l1NormVec_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]
      change tailVec z i * (if 0 ≤ tailVec z i then (-1 : ℝ) else 1) = -|tailVec z i|
      split_ifs with hi
      · rw [abs_of_nonneg hi]; ring
      · rw [abs_of_neg (not_le.mp hi)]; ring
    rw [hsum] at hinner; linarith
  · obtain ⟨hx0, hxinf⟩ := mem_linfCone_iff.mp hx
    rw [← pairVec_headCoord_tailVec x, ← pairVec_headCoord_tailVec z, inner_pairVec]
    have hpair := neg_le_of_abs_le (inner_le_linf_mul_l1 (tailVec x) (tailVec z))
    have hprod : linfNormVec (tailVec x) * l1NormVec (tailVec z) ≤ headCoord x * headCoord z :=
      mul_le_mul hxinf hz1 (l1NormVec_nonneg _) hx0
    linarith

@[simp] theorem innerDual_l1Cone (d : ℕ) :
    ProperCone.innerDual (l1Cone d : Set (EuclideanSpace ℝ (Fin (1 + d)))) = linfCone d := by
  rw [← innerDual_linfCone, ProperCone.innerDual_innerDual]

theorem isSalient_linfCone (d : ℕ) : (linfCone d).IsSalient := by
  intro z hz hnz
  have h1 := mem_linfCone_iff.mp hz
  have h2 := mem_linfCone_iff.mp hnz
  have hh : headCoord (-z) = -headCoord z := rfl
  rw [hh] at h2
  have hz0 : headCoord z = 0 := by linarith
  have htw : tailVec z = 0 := linfNormVec_eq_zero_iff.mp
    (le_antisymm (hz0 ▸ h1.2) (linfNormVec_nonneg _))
  rw [← pairVec_headCoord_tailVec z, hz0, htw, pairVec_zero]

theorem isSolid_linfCone (d : ℕ) : (linfCone d).IsSolid := by
  refine ⟨pairVec 1 0, ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin (1 + d))) :=
    {z | 0 < headCoord z ∧ ∀ i : Fin d, |tailVec z i| < headCoord z}
  have hS_open : IsOpen S := by
    have ho1 : IsOpen {z : EuclideanSpace ℝ (Fin (1 + d)) | 0 < headCoord z} :=
      isOpen_lt continuous_const (headCoordCLM d).continuous
    have ho2 : IsOpen {z : EuclideanSpace ℝ (Fin (1 + d)) |
        ∀ i : Fin d, |tailVec z i| < headCoord z} := by
      rw [show {z : EuclideanSpace ℝ (Fin (1 + d)) |
          ∀ i : Fin d, |tailVec z i| < headCoord z} =
        ⋂ i : Fin d, {z | |tailVec z i| < headCoord z} by ext; simp]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt (continuous_abs.comp ((PiLp.continuous_apply 2 _ i).comp
          (tailVecCLM d).continuous)) (headCoordCLM d).continuous
    simpa [S, Set.ofPred_and] using ho1.inter ho2
  have hS_sub : S ⊆ linfCone d := by
    intro z hz
    change 0 < headCoord z ∧ ∀ i : Fin d, |tailVec z i| < headCoord z at hz
    exact mem_linfCone_iff.mpr
      ⟨hz.1.le, (linfNormVec_le_iff hz.1.le).mpr fun i ↦ (hz.2 i).le⟩
  exact interior_maximal hS_sub hS_open ⟨by simp, fun i ↦ by simp⟩

theorem isRegular_linfCone (d : ℕ) : (linfCone d).IsRegular :=
  ⟨isSalient_linfCone d, isSolid_linfCone d⟩

theorem isRegular_l1Cone (d : ℕ) : (l1Cone d).IsRegular := by
  rw [← innerDual_linfCone, ProperCone.isRegular_innerDual_iff]
  exact isRegular_linfCone d

/-- `eq:cones:linf`: `(u, w) ∈ K_{ℓ∞}` iff `(u e - w, u e + w) ∈ ℝ_{≥0}^{2d}` (for `d ≥ 1`). -/
theorem pairVec_mem_linfCone_iff_appendVec {d : ℕ} (hd : 0 < d) (u : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    pairVec u w ∈ linfCone d ↔
      appendVec (u • onesVec d - w) (u • onesVec d + w) ∈
        ProperCone.nonnegOrthant (Fin (d + d)) := by
  rw [pairVec_mem_linfCone_iff, ProperCone.mem_nonnegOrthant_iff]
  refine ⟨fun ⟨_, hinf⟩ k ↦ ?_, fun h ↦ ?_⟩
  · have hi (i : Fin d) : |w i| ≤ u := (abs_apply_le_linfNormVec w i).trans hinf
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · rw [appendVec_apply_castAdd]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        onesVec_apply, mul_one]; linarith [le_abs_self (w i), hi i]
    · rw [appendVec_apply_natAdd]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        onesVec_apply, mul_one]; linarith [neg_le_abs (w i), hi i]
  · have hpair (i : Fin d) : -u ≤ w i ∧ w i ≤ u := by
      have h1 := h (Fin.castAdd d i)
      have h2 := h (Fin.natAdd d i)
      rw [appendVec_apply_castAdd] at h1
      rw [appendVec_apply_natAdd] at h2
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply,
        mul_one] at h1 h2
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hneg, hpos⟩ := hpair ⟨0, hd⟩
    have hu : 0 ≤ u := by linarith
    exact ⟨hu, (linfNormVec_le_iff hu).mpr fun i ↦ abs_le.mpr (hpair i)⟩

/-- Extended formulation `eq:cones:linf` of `linfCone d` into `nonnegOrthant (Fin (d + d))`. -/
noncomputable def linfConeEF (d : ℕ) (hd : 0 < d) :
    ExtendedFormulation (linfCone d) 0 0 (d + d) where
  C := 0
  D := 0
  H₀ := 0
  Hs := appendCLM
    (LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ headCoord z • onesVec d - tailVec z
        map_add' := fun x y ↦ by
          rw [show headCoord (x + y) = headCoord x + headCoord y from rfl, tailVec_add, add_smul]
          abel
        map_smul' := fun c x ↦ by
          rw [show headCoord (c • x) = c * headCoord x from rfl, tailVec_smul, mul_smul, smul_sub]
          rfl })
    (LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ headCoord z • onesVec d + tailVec z
        map_add' := fun x y ↦ by
          rw [show headCoord (x + y) = headCoord x + headCoord y from rfl, tailVec_add, add_smul]
          abel
        map_smul' := fun c x ↦ by
          rw [show headCoord (c • x) = c * headCoord x from rfl, tailVec_smul, mul_smul, smul_add]
          rfl })
  Hu := 0
  KBar := ProperCone.nonnegOrthant (Fin (d + d))
  equiv_iff s := by
    refine ⟨fun hs ↦ ⟨0, by simp, ?_⟩, fun ⟨_, _, hmem⟩ ↦ ?_⟩
    · simp only [zero_add, add_zero, zero_apply]
      change appendVec (headCoord s • onesVec d - tailVec s)
        (headCoord s • onesVec d + tailVec s) ∈ ProperCone.nonnegOrthant (Fin (d + d))
      rw [← pairVec_headCoord_tailVec s, pairVec_mem_linfCone_iff_appendVec hd] at hs
      exact hs
    · simp only [zero_add, add_zero, zero_apply] at hmem
      change appendVec (headCoord s • onesVec d - tailVec s)
        (headCoord s • onesVec d + tailVec s) ∈ ProperCone.nonnegOrthant (Fin (d + d)) at hmem
      rw [← pairVec_headCoord_tailVec s, pairVec_mem_linfCone_iff_appendVec hd]
      exact hmem

/-- `eq:cones:l1`: `(u, w) ∈ K_{ℓ₁}` iff `∃ θ, λ ≥ 0, w = θ - λ ∧ u - eᵀ(θ + λ) ≥ 0`. -/
theorem pairVec_mem_l1Cone_iff_exists {d : ℕ} (u : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    pairVec u w ∈ l1Cone d ↔
      ∃ θ lmd : EuclideanSpace ℝ (Fin d),
        (∀ i, 0 ≤ θ i) ∧ (∀ i, 0 ≤ lmd i) ∧
          w = θ - lmd ∧ 0 ≤ u - inner ℝ (onesVec d) (θ + lmd) := by
  rw [pairVec_mem_l1Cone_iff]
  refine ⟨fun ⟨hu, hl1⟩ ↦ ?_, fun ⟨θ, lmd, hθ, hl, hw, hsum⟩ ↦ ?_⟩
  · let θ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ max (w i) 0
    let lmd : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ max (-w i) 0
    refine ⟨θ, lmd, fun i ↦ le_max_right _ _, fun i ↦ le_max_right _ _, ?_, ?_⟩
    · ext i
      change w i = max (w i) 0 - max (-w i) 0
      rcases le_total 0 (w i) with hi | hi
      · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
      · simp [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]
    · rw [inner_onesVec_left]
      have hadd : (∑ i : Fin d, (θ + lmd) i) = l1NormVec w := by
        rw [l1NormVec_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change max (w i) 0 + max (-w i) 0 = |w i|
        rcases le_total 0 (w i) with hi | hi
        · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), abs_of_nonneg hi]
        · simp [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), abs_of_nonpos hi]
      rw [hadd]; linarith
  · rw [inner_onesVec_left] at hsum
    have hnn : 0 ≤ ∑ i : Fin d, (θ + lmd) i :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg (hθ i) (hl i)
    refine ⟨by linarith, ?_⟩
    have hle : l1NormVec w ≤ ∑ i : Fin d, (θ + lmd) i := by
      rw [l1NormVec_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hw]; change |θ i - lmd i| ≤ θ i + lmd i
      rw [abs_le]; constructor <;> linarith [hθ i, hl i]
    linarith

/-- Extended formulation `eq:cones:l1` of `l1Cone d` into `nonnegOrthant (Fin (d + d + 1))`. -/
noncomputable def l1ConeEF (d : ℕ) : ExtendedFormulation (l1Cone d) (d + d) d (d + d + 1) where
  C := tailVecCLM d
  D := LinearMap.toContinuousLinearMap
    { toFun := fun tl ↦ rightVec tl - leftVec tl
      map_add' := fun x y ↦ by rw [leftVec_add, rightVec_add]; abel
      map_smul' := fun c x ↦ by rw [leftVec_smul, rightVec_smul, RingHom.id_apply, smul_sub] }
  H₀ := 0
  Hs := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ appendVec 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ headCoord z)
      map_add' := fun x y ↦ by
        ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by
          simp only [appendVec_apply_natAdd, PiLp.add_apply]; rfl) k
      map_smul' := fun c x ↦ by
        ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by
          simp only [appendVec_apply_natAdd, PiLp.smul_apply, smul_eq_mul]; rfl) k }
  Hu := LinearMap.toContinuousLinearMap
    { toFun := fun tl ↦ appendVec tl
        (WithLp.toLp 2 fun _ : Fin 1 ↦ -inner ℝ (onesVec d) (leftVec tl + rightVec tl))
      map_add' := fun x y ↦ by
        ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) k
        simp only [appendVec_apply_natAdd, PiLp.add_apply]
        change -inner ℝ (onesVec d) (leftVec (x + y) + rightVec (x + y)) =
          -inner ℝ (onesVec d) (leftVec x + rightVec x) +
            -inner ℝ (onesVec d) (leftVec y + rightVec y)
        rw [leftVec_add, rightVec_add, add_add_add_comm, inner_add_right]; ring
      map_smul' := fun c x ↦ by
        ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) k
        simp only [appendVec_apply_natAdd, PiLp.smul_apply, smul_eq_mul]
        change -inner ℝ (onesVec d) (leftVec (c • x) + rightVec (c • x)) =
          c * -inner ℝ (onesVec d) (leftVec x + rightVec x)
        rw [leftVec_smul, rightVec_smul, ← smul_add, inner_smul_right]; ring }
  KBar := ProperCone.nonnegOrthant (Fin (d + d + 1))
  equiv_iff s := by
    have hsplit : ∀ tl : EuclideanSpace ℝ (Fin (d + d)),
        tailVec s + (rightVec tl - leftVec tl) = 0 ↔
          tailVec s = leftVec tl - rightVec tl := fun tl ↦ by
      constructor <;> intro h
      · calc tailVec s = -(rightVec tl - leftVec tl) := eq_neg_of_add_eq_zero_left h
          _ = leftVec tl - rightVec tl := by abel
      · rw [h]; abel
    have hcone : ∀ tl : EuclideanSpace ℝ (Fin (d + d)),
        0 + appendVec 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ headCoord s) +
            appendVec tl
              (WithLp.toLp 2 fun _ : Fin 1 ↦ -inner ℝ (onesVec d) (leftVec tl + rightVec tl)) ∈
            ProperCone.nonnegOrthant (Fin (d + d + 1)) ↔
          (∀ i, 0 ≤ leftVec tl i) ∧ (∀ i, 0 ≤ rightVec tl i) ∧
            0 ≤ headCoord s - inner ℝ (onesVec d) (leftVec tl + rightVec tl) := by
      intro tl
      rw [zero_add, ProperCone.mem_nonnegOrthant_iff]
      refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩, fun ⟨h1, h2, h3⟩ k ↦ ?_⟩
      · have hk := h (Fin.castAdd 1 (Fin.castAdd d i))
        simp only [PiLp.add_apply, appendVec_apply_castAdd, PiLp.zero_apply, zero_add] at hk
        exact hk
      · have hk := h (Fin.castAdd 1 (Fin.natAdd d i))
        simp only [PiLp.add_apply, appendVec_apply_castAdd, PiLp.zero_apply, zero_add] at hk
        exact hk
      · have hk := h (Fin.natAdd (d + d) 0)
        simp only [PiLp.add_apply, appendVec_apply_natAdd] at hk
        change 0 ≤ headCoord s + -inner ℝ (onesVec d) (leftVec tl + rightVec tl) at hk
        linarith
      · refine Fin.addCases (fun ij ↦ ?_) (fun _ ↦ ?_) k
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij
          · simp only [PiLp.add_apply, appendVec_apply_castAdd, PiLp.zero_apply, zero_add]
            exact h1 i
          · simp only [PiLp.add_apply, appendVec_apply_castAdd, PiLp.zero_apply, zero_add]
            exact h2 j
        · simp only [PiLp.add_apply, appendVec_apply_natAdd]
          change 0 ≤ headCoord s + -inner ℝ (onesVec d) (leftVec tl + rightVec tl)
          linarith
    have hs_eq : s = pairVec (headCoord s) (tailVec s) := (pairVec_headCoord_tailVec s).symm
    conv_lhs => rw [hs_eq]
    rw [pairVec_mem_l1Cone_iff_exists]
    refine ⟨fun ⟨θ, lmd, hθ, hl, hw, hsum⟩ ↦ ?_, fun ⟨tl, heq, hmem⟩ ↦ ?_⟩
    · refine ⟨appendVec θ lmd, ?_, ?_⟩
      · change tailVec s + (rightVec (appendVec θ lmd) - leftVec (appendVec θ lmd)) = 0
        rw [leftVec_appendVec, rightVec_appendVec]
        have hts : tailVec s = θ - lmd := by simpa using hw
        rw [hts]; abel
      · change 0 + appendVec 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ headCoord s) +
            appendVec (appendVec θ lmd) (WithLp.toLp 2 fun _ : Fin 1 ↦
              -inner ℝ (onesVec d) (leftVec (appendVec θ lmd) + rightVec (appendVec θ lmd))) ∈
            ProperCone.nonnegOrthant (Fin (d + d + 1))
        rw [hcone, leftVec_appendVec, rightVec_appendVec]
        exact ⟨hθ, hl, by simpa using hsum⟩
    · change tailVec s + (rightVec tl - leftVec tl) = 0 at heq
      change 0 + appendVec 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ headCoord s) +
            appendVec tl (WithLp.toLp 2 fun _ : Fin 1 ↦
              -inner ℝ (onesVec d) (leftVec tl + rightVec tl)) ∈
            ProperCone.nonnegOrthant (Fin (d + d + 1)) at hmem
      have h1 := (hsplit tl).mp heq
      have h2 := (hcone tl).mp hmem
      refine ⟨leftVec tl, rightVec tl, h2.1, h2.2.1, ?_, ?_⟩
      · simpa using h1
      · simpa using h2.2.2

/-! ### 3. Matrix spectral norm cone, nuclear norm cone, duality, and PSD formulations -/

/-- Singular values of `W : Matrix (Fin r) (Fin s) ℝ` via `W.toEuclideanLin`. -/
noncomputable def singularVals {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) (i : ℕ) : ℝ :=
  W.toEuclideanLin.singularValues i

lemma singularVals_def {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) (i : ℕ) :
    singularVals W i = W.toEuclideanLin.singularValues i := rfl

theorem singularVals_nonneg {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) (i : ℕ) :
    0 ≤ singularVals W i := LinearMap.singularValues_nonneg _ i

theorem singularVals_antitone {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) :
    Antitone (singularVals W) := LinearMap.singularValues_antitone _

/-- Spectral norm $\sigma_1(W) = \lVert W \rVert_2$ of `W : Matrix (Fin r) (Fin s) ℝ`. -/
noncomputable def spectralNormMat {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) : ℝ :=
  singularVals W 0

lemma spectralNormMat_def {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) :
    spectralNormMat W = singularVals W 0 := rfl

open scoped Matrix.Norms.L2Operator in
theorem spectralNormMat_eq_l2OpNorm {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) :
    spectralNormMat W = ‖W‖ := by
  rw [spectralNormMat_def, singularVals_def, Matrix.l2_opNorm_def]
  exact (LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero W.toEuclideanLin).symm

theorem spectralNormMat_eq_opNorm {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) :
    spectralNormMat W = ‖W.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNormMat_eq_l2OpNorm, Matrix.l2_opNorm_def]; rfl

theorem spectralNormMat_nonneg {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) :
    0 ≤ spectralNormMat W := singularVals_nonneg W 0

theorem spectralNormMat_le_frobenius {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) :
    spectralNormMat W ≤ ‖vecRect W‖ := by
  rw [spectralNormMat_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hsq : ‖W.toEuclideanLin.toContinuousLinearMap x‖ ^ 2 ≤ ‖vecRect W‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_vecRect_sq_eq_trace, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hterm (i : Fin r) : ‖(W.toEuclideanLin.toContinuousLinearMap x) i‖ ^ 2 ≤
        (∑ j : Fin s, W i j ^ 2) * ∑ j : Fin s, ‖x j‖ ^ 2 := by
      have hval : (W.toEuclideanLin.toContinuousLinearMap x) i = ∑ j : Fin s, W i j * x j := by
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      rw [hval, Real.norm_eq_abs, sq_abs]
      simpa [← sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s))
        (fun j ↦ W i j) (fun j ↦ x j)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [← Finset.sum_mul] at hsum
    have htr : (Wᵀ * W).trace = ∑ i : Fin r, ∑ j : Fin s, W i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      exact Finset.sum_comm
    rwa [htr]
  exact le_of_sq_le_sq (by simpa [mul_pow] using hsq) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem continuous_spectralNormMat (r s : ℕ) :
    Continuous (spectralNormMat (r := r) (s := s)) := by
  let L : Matrix (Fin r) (Fin s) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    { toFun := fun W ↦ W.toEuclideanLin.toContinuousLinearMap
      map_add' := fun A B ↦ by ext x i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      map_smul' := fun c A ↦ by
        ext x i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Finset.mul_sum] }
  have heq : (spectralNormMat (r := r) (s := s)) = fun W ↦ ‖L W‖ := by
    ext W; exact spectralNormMat_eq_opNorm W
  rw [heq]
  exact continuous_norm.comp L.continuous_of_finiteDimensional

/-- Nuclear norm $\sum_{i < \min r s} \sigma_i(W)$ of `W : Matrix (Fin r) (Fin s) ℝ`. -/
noncomputable def nuclearNormMat {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) : ℝ :=
  ∑ i : Fin (min r s), singularVals W i.1

lemma nuclearNormMat_def {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) :
    nuclearNormMat W = ∑ i : Fin (min r s), singularVals W i.1 := rfl

theorem nuclearNormMat_eq_nuclearNorm {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) :
    nuclearNormMat W = Matrix.nuclearNorm W := by
  rw [nuclearNormMat_def, Matrix.nuclearNorm_eq_sum_singularValues]
  simp only [singularVals_def]
  have hrhs : (∑ i : Fin (Fintype.card (Fin s)), W.toEuclideanLin.singularValues i) =
      ∑ i : Fin s, W.toEuclideanLin.singularValues i :=
    Finset.sum_equiv (finCongr (Fintype.card_fin s)) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [hrhs, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  rcases le_total r s with hrs | hsr
  · rw [min_eq_left hrs]
    refine Finset.sum_subset (f := fun i ↦ W.toEuclideanLin.singularValues i)
      (Finset.range_subset_range.mpr hrs) fun i his hi ↦ ?_
    simp only [Finset.mem_range, not_lt] at his hi
    exact W.toEuclideanLin.singularValues_of_finrank_le_right
      (by simpa [finrank_euclideanSpace_fin] using hi)
  · rw [min_eq_right hsr]

theorem nuclearNormMat_nonneg {r s : ℕ} (W : Matrix (Fin r) (Fin s) ℝ) :
    0 ≤ nuclearNormMat W := Finset.sum_nonneg fun i _ ↦ singularVals_nonneg W i.1

/-- Spectral norm cone $\mathcal{K}_{\ell_{\mathrm{spec}}(r, s)} \subset \mathbb{R}^{1 + r s}$
(`sec:cones:spec`). -/
noncomputable def spectralNormCone (r s : ℕ) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + r * s))) where
  carrier := {z | spectralNormMat (matRect (tailVec z)) ≤ headCoord z}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [matRect_tailVec_add, show headCoord (a + b) = headCoord a + headCoord b from rfl]
    rw [spectralNormMat_eq_opNorm] at ha hb ⊢
    rw [show (matRect (tailVec a) + matRect (tailVec b)).toEuclideanLin.toContinuousLinearMap =
      (matRect (tailVec a)).toEuclideanLin.toContinuousLinearMap +
        (matRect (tailVec b)).toEuclideanLin.toContinuousLinearMap by
      ext x i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [matRect_tailVec_zero, spectralNormMat_eq_opNorm]
    change ‖(0 : Matrix (Fin r) (Fin s) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ (0 : ℝ)
    simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change spectralNormMat (matRect (tailVec ((c : ℝ) • a))) ≤ headCoord ((c : ℝ) • a)
    rw [matRect_tailVec_smul, show headCoord ((c : ℝ) • a) = (c : ℝ) * headCoord a from rfl]
    rw [spectralNormMat_eq_opNorm] at ha ⊢
    rw [show ((c : ℝ) • matRect (tailVec a)).toEuclideanLin.toContinuousLinearMap =
      (c : ℝ) • (matRect (tailVec a)).toEuclideanLin.toContinuousLinearMap by
      ext x i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.smul_apply, smul_eq_mul, FunLike.coe_smul,
        LinearMap.coe_toContinuousLinearMap']
      change (∑ j : Fin s, (c : ℝ) * matRect (tailVec a) i j * x j) =
        (c : ℝ) * ∑ j : Fin s, matRect (tailVec a) i j * x j
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      norm_smul, Real.norm_of_nonneg c.2]
    exact mul_le_mul_of_nonneg_left ha c.2
  isClosed' :=
    isClosed_le ((continuous_spectralNormMat r s).comp
      ((matRectCLM r s).continuous.comp (tailVecCLM (r * s)).continuous))
      (headCoordCLM (r * s)).continuous

lemma spectralNormCone_def (r s : ℕ) :
    (spectralNormCone r s : Set (EuclideanSpace ℝ (Fin (1 + r * s)))) =
      {z | spectralNormMat (matRect (tailVec z)) ≤ headCoord z} := rfl

@[simp, grind =] lemma mem_spectralNormCone_iff {r s : ℕ}
    {z : EuclideanSpace ℝ (Fin (1 + r * s))} :
    z ∈ spectralNormCone r s ↔ spectralNormMat (matRect (tailVec z)) ≤ headCoord z := .rfl

lemma pairVec_vecRect_mem_spectralNormCone_iff {r s : ℕ} (u : ℝ)
    (W : Matrix (Fin r) (Fin s) ℝ) :
    pairVec u (vecRect W) ∈ spectralNormCone r s ↔ spectralNormMat W ≤ u := by
  simp [mem_spectralNormCone_iff]

/-- Nuclear norm cone $\mathcal{K}_{\ell_{\mathrm{spec}}(r, s)}^\ast \subset \mathbb{R}^{1 + r s}$
(`sec:cones:spec`). -/
noncomputable def nuclearNormCone (r s : ℕ) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + r * s))) where
  carrier := {z | nuclearNormMat (matRect (tailVec z)) ≤ headCoord z}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [matRect_tailVec_add, show headCoord (a + b) = headCoord a + headCoord b from rfl]
    simp only [nuclearNormMat_eq_nuclearNorm] at ha hb ⊢
    exact (Matrix.nuclearNorm_add_le _ _).trans (add_le_add ha hb)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [matRect_tailVec_zero, nuclearNormMat_eq_nuclearNorm]
    change Matrix.nuclearNorm (0 : Matrix (Fin r) (Fin s) ℝ) ≤ (0 : ℝ)
    simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change nuclearNormMat (matRect (tailVec ((c : ℝ) • a))) ≤ headCoord ((c : ℝ) • a)
    rw [matRect_tailVec_smul, show headCoord ((c : ℝ) • a) = (c : ℝ) * headCoord a from rfl]
    simp only [nuclearNormMat_eq_nuclearNorm] at ha ⊢
    rw [Matrix.nuclearNorm_smul, abs_of_nonneg c.2]
    exact mul_le_mul_of_nonneg_left ha c.2
  isClosed' := by
    have heq : {z : EuclideanSpace ℝ (Fin (1 + r * s)) |
        nuclearNormMat (matRect (tailVec z)) ≤ headCoord z} =
        {z | Matrix.nuclearNorm (matRect (tailVec z)) ≤ headCoord z} := by
      ext z; simp [nuclearNormMat_eq_nuclearNorm]
    rw [heq]
    exact isClosed_le (Matrix.continuous_nuclearNorm.comp
      ((matRectCLM r s).continuous.comp (tailVecCLM (r * s)).continuous))
      (headCoordCLM (r * s)).continuous

lemma nuclearNormCone_def (r s : ℕ) :
    (nuclearNormCone r s : Set (EuclideanSpace ℝ (Fin (1 + r * s)))) =
      {z | nuclearNormMat (matRect (tailVec z)) ≤ headCoord z} := rfl

@[simp, grind =] lemma mem_nuclearNormCone_iff {r s : ℕ}
    {z : EuclideanSpace ℝ (Fin (1 + r * s))} :
    z ∈ nuclearNormCone r s ↔ nuclearNormMat (matRect (tailVec z)) ≤ headCoord z := .rfl

lemma pairVec_vecRect_mem_nuclearNormCone_iff {r s : ℕ} (u : ℝ)
    (W : Matrix (Fin r) (Fin s) ℝ) :
    pairVec u (vecRect W) ∈ nuclearNormCone r s ↔ nuclearNormMat W ≤ u := by
  simp [mem_nuclearNormCone_iff]

open scoped Matrix.Norms.L2Operator in
@[simp] theorem innerDual_spectralNormCone (r s : ℕ) :
    ProperCone.innerDual (spectralNormCone r s : Set (EuclideanSpace ℝ (Fin (1 + r * s)))) =
      nuclearNormCone r s := by
  ext z
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_nuclearNormCone_iff,
    nuclearNormMat_eq_nuclearNorm]
  let B := matRect (tailVec z)
  have hz_eq : z = pairVec (headCoord z) (vecRect B) := by
    rw [vecRect_matRect, pairVec_headCoord_tailVec]
  refine ⟨fun hz ↦ ?_, fun hB x hx ↦ ?_⟩
  · obtain ⟨G, hG_norm, hG_tr⟩ := Matrix.exists_polar_factor_trace_eq B
    have hmem : pairVec 1 (vecRect (-G)) ∈ spectralNormCone r s := by
      rw [pairVec_vecRect_mem_spectralNormCone_iff, spectralNormMat_eq_l2OpNorm, norm_neg]
      exact hG_norm
    have h0 := hz hmem
    conv_rhs at h0 => rw [hz_eq]
    rw [inner_pairVec, one_mul, inner_vecRect_eq_trace, Matrix.transpose_neg,
      Matrix.neg_mul, Matrix.trace_neg, hG_tr] at h0
    linarith
  · let A := matRect (tailVec x)
    have hx_eq : x = pairVec (headCoord x) (vecRect A) := by
      rw [vecRect_matRect, pairVec_headCoord_tailVec]
    have hA : ‖A‖ ≤ headCoord x := by
      rw [← spectralNormMat_eq_l2OpNorm]; exact mem_spectralNormCone_iff.mp hx
    have hAbs := Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm A B
    have hprod : ‖A‖ * Matrix.nuclearNorm B ≤ headCoord x * headCoord z :=
      mul_le_mul hA hB (Matrix.nuclearNorm_nonneg B)
        ((norm_nonneg A).trans hA)
    have hneg : -(headCoord x * headCoord z) ≤ (Aᵀ * B).trace :=
      neg_le_of_abs_le (hAbs.trans hprod)
    rw [hx_eq, hz_eq, inner_pairVec, inner_vecRect_eq_trace]
    linarith

@[simp] theorem innerDual_nuclearNormCone (r s : ℕ) :
    ProperCone.innerDual (nuclearNormCone r s : Set (EuclideanSpace ℝ (Fin (1 + r * s)))) =
      spectralNormCone r s := by
  rw [← innerDual_spectralNormCone, ProperCone.innerDual_innerDual]

theorem isSalient_spectralNormCone (r s : ℕ) : (spectralNormCone r s).IsSalient := by
  intro z hz hnz
  have h1 := mem_spectralNormCone_iff.mp hz
  have h2 := mem_spectralNormCone_iff.mp hnz
  have hh : headCoord (-z) = -headCoord z := rfl
  rw [matRect_tailVec_neg, hh, spectralNormMat_eq_opNorm] at h2
  rw [spectralNormMat_eq_opNorm] at h1
  rw [show (-matRect (tailVec z)).toEuclideanLin.toContinuousLinearMap =
      -(matRect (tailVec z)).toEuclideanLin.toContinuousLinearMap by
    ext x i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct],
    norm_neg] at h2
  have hu0 : headCoord z = 0 := by
    linarith [norm_nonneg (matRect (tailVec z)).toEuclideanLin.toContinuousLinearMap]
  have hnorm0 : (matRect (tailVec z)).toEuclideanLin.toContinuousLinearMap = 0 :=
    norm_le_zero_iff.mp (hu0 ▸ h1)
  have hmat0 : matRect (tailVec z) = 0 := by
    ext i j
    have h := congrArg (fun T : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin r) ↦
      (T (WithLp.toLp 2 fun k : Fin s ↦ if k = j then (1 : ℝ) else 0)) i) hnorm0
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      LinearMap.coe_toContinuousLinearMap', zero_apply, PiLp.zero_apply] at h
    change (∑ k : Fin s, matRect (tailVec z) i k * if k = j then (1 : ℝ) else 0) = 0 at h
    simpa using h
  have htw0 : tailVec z = 0 := by
    rw [← vecRect_matRect (tailVec z), hmat0, ← vecRectCLM_apply, map_zero]
  rw [← pairVec_headCoord_tailVec z, hu0, htw0, pairVec_zero]

theorem isSolid_spectralNormCone (r s : ℕ) : (spectralNormCone r s).IsSolid := by
  refine ⟨pairVec 1 0, ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin (1 + r * s))) :=
    Metric.ball (pairVec 1 (0 : EuclideanSpace ℝ (Fin (r * s)))) (1 / 2)
  refine interior_maximal (fun z hz ↦ ?_) Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hcomp : ∀ k : Fin (1 + r * s),
      |z k - pairVec (1 : ℝ) (0 : EuclideanSpace ℝ (Fin (r * s))) k| ≤
        ‖z - pairVec 1 (0 : EuclideanSpace ℝ (Fin (r * s)))‖ := fun k ↦ by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le
      (z - pairVec 1 (0 : EuclideanSpace ℝ (Fin (r * s)))) k
  have hh : 1 / 2 < headCoord z := by
    have h0 := hcomp ⟨0, by omega⟩
    rw [pairVec_apply_zero] at h0
    have hlt := lt_of_le_of_lt h0 hz
    change |headCoord z - 1| < 1 / 2 at hlt
    linarith [(abs_lt.mp hlt).1]
  have ht : ‖tailVec z‖ < 1 / 2 := by
    have hsq : ‖tailVec z‖ ^ 2 ≤
        ‖z - pairVec 1 (0 : EuclideanSpace ℝ (Fin (r * s)))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← pairVec_headCoord_tailVec (z - pairVec 1 (0 : EuclideanSpace ℝ (Fin (r * s)))),
        inner_pairVec, tailVec_sub, tailVec_pairVec, sub_zero]
      linarith [sq_nonneg (headCoord (z - pairVec 1 (0 : EuclideanSpace ℝ (Fin (r * s)))))]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans_lt hz
  rw [SetLike.mem_coe, mem_spectralNormCone_iff]
  refine (spectralNormMat_le_frobenius _).trans ?_
  rw [vecRect_matRect]
  exact (ht.trans hh).le

theorem isRegular_spectralNormCone (r s : ℕ) : (spectralNormCone r s).IsRegular :=
  ⟨isSalient_spectralNormCone r s, isSolid_spectralNormCone r s⟩

theorem isRegular_nuclearNormCone (r s : ℕ) : (nuclearNormCone r s).IsRegular := by
  rw [← innerDual_spectralNormCone, ProperCone.isRegular_innerDual_iff]
  exact isRegular_spectralNormCone r s

open scoped Matrix.Norms.L2Operator in
/-- `eq:cones:spec`: `(u, vec(W)) ∈ K_{ℓ_spec(r, s)}` iff `0 ≤ u` and
`[[u I_r, W], [Wᵀ, u I_s]] ⪰ 0`. -/
theorem pairVec_mem_spectralNormCone_iff_blockPSD {r s : ℕ} (u : ℝ)
    (W : Matrix (Fin r) (Fin s) ℝ) :
    pairVec u (vecRect W) ∈ spectralNormCone r s ↔
      0 ≤ u ∧ (Matrix.fromBlocks (u • (1 : Matrix (Fin r) (Fin r) ℝ)) W
        Wᵀ (u • (1 : Matrix (Fin s) (Fin s) ℝ))).PosSemidef := by
  rw [pairVec_vecRect_mem_spectralNormCone_iff, spectralNormMat_eq_l2OpNorm]
  refine ⟨fun huW ↦ ?_, fun ⟨hu, hpsd⟩ ↦ ?_⟩
  · have hu : 0 ≤ u := (norm_nonneg W).trans huW
    refine ⟨hu, ?_⟩
    rcases eq_or_lt_of_le hu with rfl | hpos
    · have hW : W = 0 := norm_le_zero_iff.mp huW
      simp only [zero_smul, hW, Matrix.transpose_zero]
      have h0 : Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) 0 0
          (0 : Matrix (Fin s) (Fin s) ℝ) = 0 := by ext (i | i) (j | j) <;> rfl
      rw [h0]; exact Matrix.PosSemidef.zero
    · have hinv : ‖u⁻¹ • W‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu)]
        exact (inv_mul_le_iff₀ hpos).mpr (by simpa [mul_one] using huW)
      have h1 := (Matrix.posSemidef_fromBlocks_one_iff_opNorm_le_one (u⁻¹ • W)).mpr hinv
      have hscale : Matrix.fromBlocks (u • (1 : Matrix (Fin r) (Fin r) ℝ)) W Wᵀ
            (u • (1 : Matrix (Fin s) (Fin s) ℝ)) =
          u • Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (u⁻¹ • W) (u⁻¹ • W)ᵀ
            (1 : Matrix (Fin s) (Fin s) ℝ) := by
        ext (i | i) (j | j) <;>
          simp [Matrix.smul_apply, mul_inv_cancel_left₀ hpos.ne']
      rw [hscale]
      exact h1.smul hu
  · rcases eq_or_lt_of_le hu with rfl | hpos
    · simp only [zero_smul] at hpsd
      have hW : W = 0 := by
        ext i j
        simp only [Matrix.zero_apply]
        have hdot : ∀ (x : Fin r → ℝ) (y : Fin s → ℝ),
            (x ⊕ᵥ y) ⬝ᵥ Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) W Wᵀ
                (0 : Matrix (Fin s) (Fin s) ℝ) *ᵥ (x ⊕ᵥ y) =
              2 * ∑ a : Fin r, ∑ b : Fin s, x a * W a b * y b := by
          intro x y
          rw [Matrix.fromBlocks_mulVec]
          simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec, Matrix.transpose_apply]
          change (∑ a₁ : Fin r, x a₁ * ∑ b₁ : Fin s, W a₁ b₁ * y b₁) +
              (∑ a₂ : Fin s, y a₂ * ∑ b₂ : Fin r, W b₂ a₂ * x b₂) =
            2 * ∑ a : Fin r, ∑ b : Fin s, x a * W a b * y b
          have hswap : ∑ a₂ : Fin s, y a₂ * ∑ b₂ : Fin r, W b₂ a₂ * x b₂ =
              ∑ a : Fin r, ∑ b : Fin s, x a * W a b * y b := by
            simp only [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          have h1 : ∑ a₁ : Fin r, x a₁ * ∑ b₁ : Fin s, W a₁ b₁ * y b₁ =
              ∑ a : Fin r, ∑ b : Fin s, x a * W a b * y b := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [h1, hswap]; ring
        have hd := hpsd.dotProduct_mulVec_nonneg
          ((Pi.single i (1 : ℝ)) ⊕ᵥ (-W i j • Pi.single j (1 : ℝ)))
        rw [star_trivial, hdot] at hd
        have hval : ∑ a : Fin r, ∑ b : Fin s,
            (Pi.single i (1 : ℝ) : Fin r → ℝ) a * W a b *
              ((-W i j • Pi.single j (1 : ℝ) : Fin s → ℝ) b) = -(W i j ^ 2) := by
          simp [Pi.single_apply, sq]
        rw [hval] at hd
        exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg (W i j)))
      rw [hW, norm_zero]
    · have h1 : (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (u⁻¹ • W) (u⁻¹ • W)ᵀ
          (1 : Matrix (Fin s) (Fin s) ℝ)).PosSemidef := by
        have hscale : Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (u⁻¹ • W) (u⁻¹ • W)ᵀ
              (1 : Matrix (Fin s) (Fin s) ℝ) =
            u⁻¹ • Matrix.fromBlocks (u • (1 : Matrix (Fin r) (Fin r) ℝ)) W Wᵀ
              (u • (1 : Matrix (Fin s) (Fin s) ℝ)) := by
          ext (i | i) (j | j) <;>
            simp [Matrix.smul_apply, inv_mul_cancel_left₀ hpos.ne']
        rw [hscale]
        exact hpsd.smul (inv_nonneg.mpr hu)
      have hnorm := (Matrix.posSemidef_fromBlocks_one_iff_opNorm_le_one (u⁻¹ • W)).mp h1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu), inv_mul_le_iff₀ hpos,
        mul_one] at hnorm
      exact hnorm

theorem posSemidef_fromBlocks_nonneg_of_pos {r s : ℕ} (hrs : 0 < r ∨ 0 < s) (u : ℝ)
    (W : Matrix (Fin r) (Fin s) ℝ)
    (hpsd : (Matrix.fromBlocks (u • (1 : Matrix (Fin r) (Fin r) ℝ)) W
      Wᵀ (u • (1 : Matrix (Fin s) (Fin s) ℝ))).PosSemidef) : 0 ≤ u := by
  rcases hrs with hr | hs
  · have hd := hpsd.dotProduct_mulVec_nonneg (Sum.elim (Pi.single ⟨0, hr⟩ (1 : ℝ)) 0)
    rw [star_trivial, Matrix.fromBlocks_mulVec] at hd
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hd
  · have hd := hpsd.dotProduct_mulVec_nonneg (Sum.elim 0 (Pi.single ⟨0, hs⟩ (1 : ℝ)))
    rw [star_trivial, Matrix.fromBlocks_mulVec] at hd
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hd

/-- Re-indexes the symmetric `2 × 2` block matrix `[[Θ, W], [Wᵀ, Λ]]` onto `Fin (r + s)`. -/
def blockMatrixFromParts {r s : ℕ}
    (Θ : Matrix (Fin r) (Fin r) ℝ) (W : Matrix (Fin r) (Fin s) ℝ)
    (Λ : Matrix (Fin s) (Fin s) ℝ) : Matrix (Fin (r + s)) (Fin (r + s)) ℝ :=
  (Matrix.fromBlocks Θ W Wᵀ Λ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma blockMatrixFromParts_add {r s : ℕ}
    (Θ₁ Θ₂ : Matrix (Fin r) (Fin r) ℝ) (W₁ W₂ : Matrix (Fin r) (Fin s) ℝ)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin s) ℝ) :
    blockMatrixFromParts (Θ₁ + Θ₂) (W₁ + W₂) (Λ₁ + Λ₂) =
      blockMatrixFromParts Θ₁ W₁ Λ₁ + blockMatrixFromParts Θ₂ W₂ Λ₂ := by
  ext a b
  simp only [blockMatrixFromParts, Matrix.submatrix_apply, Matrix.add_apply]
  rcases finSumFinEquiv.symm a with a₁ | a₂ <;> rcases finSumFinEquiv.symm b with b₁ | b₂ <;>
    simp

lemma blockMatrixFromParts_smul {r s : ℕ} (c : ℝ)
    (Θ : Matrix (Fin r) (Fin r) ℝ) (W : Matrix (Fin r) (Fin s) ℝ)
    (Λ : Matrix (Fin s) (Fin s) ℝ) :
    blockMatrixFromParts (c • Θ) (c • W) (c • Λ) = c • blockMatrixFromParts Θ W Λ := by
  ext a b
  simp only [blockMatrixFromParts, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rcases finSumFinEquiv.symm a with a₁ | a₂ <;> rcases finSumFinEquiv.symm b with b₁ | b₂ <;>
    simp

lemma isSymm_blockMatrixFromParts {r s : ℕ}
    {Θ : Matrix (Fin r) (Fin r) ℝ} {W : Matrix (Fin r) (Fin s) ℝ}
    {Λ : Matrix (Fin s) (Fin s) ℝ} (hΘ : Θ.IsSymm) (hΛ : Λ.IsSymm) :
    (blockMatrixFromParts Θ W Λ).IsSymm := by
  rw [blockMatrixFromParts]
  ext a b
  rw [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm a with a₁ | a₂ <;> rcases finSumFinEquiv.symm b with b₁ | b₂
  · simpa using congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M b₁ a₁) hΘ.symm
  · simp
  · simp
  · simpa using congrArg (fun M : Matrix (Fin s) (Fin s) ℝ ↦ M b₂ a₂) hΛ.symm

lemma posSemidef_blockMatrixFromParts_iff {r s : ℕ}
    {Θ : Matrix (Fin r) (Fin r) ℝ} {W : Matrix (Fin r) (Fin s) ℝ}
    {Λ : Matrix (Fin s) (Fin s) ℝ} :
    (blockMatrixFromParts Θ W Λ).PosSemidef ↔ (Matrix.fromBlocks Θ W Wᵀ Λ).PosSemidef :=
  Matrix.posSemidef_submatrix_equiv finSumFinEquiv.symm

/-- Extended formulation `eq:cones:spec` of `spectralNormCone r s` into `psdVecCone (r + s)`
(for `0 < r ∨ 0 < s`). -/
noncomputable def spectralNormConeEF (r s : ℕ) (hrs : 0 < r ∨ 0 < s) :
    ExtendedFormulation (spectralNormCone r s) 0 0 (sdim (r + s)) where
  C := 0
  D := 0
  H₀ := 0
  Hs := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ vecSymm (blockMatrixFromParts
        (headCoord z • (1 : Matrix (Fin r) (Fin r) ℝ)) (matRect (tailVec z))
        (headCoord z • (1 : Matrix (Fin s) (Fin s) ℝ)))
      map_add' := fun x y ↦ by
        rw [show headCoord (x + y) = headCoord x + headCoord y from rfl, matRect_tailVec_add,
          add_smul, add_smul, blockMatrixFromParts_add, ← vecSymmCLM_apply, map_add,
          vecSymmCLM_apply, vecSymmCLM_apply]
      map_smul' := fun c x ↦ by
        rw [show headCoord (c • x) = c * headCoord x from rfl, matRect_tailVec_smul,
          mul_smul, mul_smul, blockMatrixFromParts_smul, ← vecSymmCLM_apply, map_smul,
          vecSymmCLM_apply]; rfl }
  Hu := 0
  KBar := psdVecCone (r + s)
  equiv_iff z := by
    let M := blockMatrixFromParts (headCoord z • (1 : Matrix (Fin r) (Fin r) ℝ))
      (matRect (tailVec z)) (headCoord z • (1 : Matrix (Fin s) (Fin s) ℝ))
    have hM_symm : M.IsSymm := isSymm_blockMatrixFromParts
      (Matrix.isSymm_one.smul (headCoord z)) (Matrix.isSymm_one.smul (headCoord z))
    have hmem : (0 + vecSymm M + 0) ∈ psdVecCone (r + s) ↔
        (Matrix.fromBlocks (headCoord z • (1 : Matrix (Fin r) (Fin r) ℝ))
          (matRect (tailVec z)) (matRect (tailVec z))ᵀ
          (headCoord z • (1 : Matrix (Fin s) (Fin s) ℝ))).PosSemidef := by
      rw [zero_add, add_zero, vecSymm_mem_psdVecCone_iff hM_symm,
        posSemidef_blockMatrixFromParts_iff]
    refine ⟨fun hz ↦ ⟨0, by simp, ?_⟩, fun ⟨_, _, hpsd⟩ ↦ ?_⟩
    · rw [← pairVec_headCoord_tailVec z, ← vecRect_matRect (tailVec z),
        pairVec_mem_spectralNormCone_iff_blockPSD] at hz
      simpa [M] using hmem.mpr hz.2
    · have hpsd' : (Matrix.fromBlocks (headCoord z • (1 : Matrix (Fin r) (Fin r) ℝ))
          (matRect (tailVec z)) (matRect (tailVec z))ᵀ
          (headCoord z • (1 : Matrix (Fin s) (Fin s) ℝ))).PosSemidef :=
        hmem.mp (by simpa [M] using hpsd)
      have hu : 0 ≤ headCoord z :=
        posSemidef_fromBlocks_nonneg_of_pos hrs (headCoord z) (matRect (tailVec z)) hpsd'
      rw [← pairVec_headCoord_tailVec z, ← vecRect_matRect (tailVec z),
        pairVec_mem_spectralNormCone_iff_blockPSD]
      exact ⟨hu, hpsd'⟩

/-- `eq:cones:nuc`: `(u, vec(W)) ∈ K_{ℓ_spec(r,s)}^*` iff there exist symmetric `Θ, Λ` with
`[[Θ, W], [Wᵀ, Λ]] ⪰ 0` and `(tr Θ + tr Λ) / 2 ≤ u`. -/
theorem pairVec_mem_nuclearNormCone_iff_exists_blockPSD {r s : ℕ} (u : ℝ)
    (W : Matrix (Fin r) (Fin s) ℝ) :
    pairVec u (vecRect W) ∈ nuclearNormCone r s ↔
      ∃ (θ : EuclideanSpace ℝ (Fin (sdim r))) (lmd : EuclideanSpace ℝ (Fin (sdim s))),
        (Matrix.fromBlocks (matSymm θ) W Wᵀ (matSymm lmd)).PosSemidef ∧
          0 ≤ u - ((matSymm θ).trace + (matSymm lmd).trace) / 2 := by
  rw [pairVec_vecRect_mem_nuclearNormCone_iff, nuclearNormMat_eq_nuclearNorm]
  refine ⟨fun huW ↦ ?_, fun ⟨θ, lmd, hpsd, htr⟩ ↦ ?_⟩
  · obtain ⟨W₁, W₂, hpsd, htr⟩ := Matrix.exists_posSemidef_fromBlocks_half_trace_eq_nuclearNorm W
    have hW₁ : W₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp
      (Matrix.isHermitian_fromBlocks_iff.mp hpsd.1).1
    have hW₂ : W₂.IsSymm := Matrix.isHermitian_iff_isSymm.mp
      (Matrix.isHermitian_fromBlocks_iff.mp hpsd.1).2.2.2
    refine ⟨vecSymm W₁, vecSymm W₂, ?_, ?_⟩
    · rwa [matSymm_vecSymm hW₁, matSymm_vecSymm hW₂]
    · rw [matSymm_vecSymm hW₁, matSymm_vecSymm hW₂]; linarith
  · have hle := Matrix.nuclearNorm_le_half_trace_add_of_posSemidef_fromBlocks hpsd
    linarith

/-- Extended formulation `eq:cones:nuc` of `nuclearNormCone r s` into `ℝ_{≥0} × psdVecCone (r + s)`.
-/
noncomputable def nuclearNormConeEF (r s : ℕ) :
    ExtendedFormulation (nuclearNormCone r s) (sdim r + sdim s) 0 (1 + sdim (r + s)) where
  C := 0
  D := 0
  H₀ := 0
  Hs := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ pairVec (headCoord z)
        (vecSymm (blockMatrixFromParts 0 (matRect (tailVec z)) 0))
      map_add' := fun x y ↦ by
        have hb : blockMatrixFromParts (0 : Matrix (Fin r) (Fin r) ℝ)
            (matRect (tailVec x) + matRect (tailVec y)) (0 : Matrix (Fin s) (Fin s) ℝ) =
            blockMatrixFromParts 0 (matRect (tailVec x)) 0 +
            blockMatrixFromParts 0 (matRect (tailVec y)) 0 := by
          simpa using blockMatrixFromParts_add (0 : Matrix (Fin r) (Fin r) ℝ) 0
            (matRect (tailVec x)) (matRect (tailVec y)) (0 : Matrix (Fin s) (Fin s) ℝ) 0
        rw [show headCoord (x + y) = headCoord x + headCoord y from rfl, matRect_tailVec_add, hb,
          ← vecSymmCLM_apply, map_add, vecSymmCLM_apply, vecSymmCLM_apply, ← pairVec_add]
      map_smul' := fun c x ↦ by
        have hb : blockMatrixFromParts (0 : Matrix (Fin r) (Fin r) ℝ)
            (c • matRect (tailVec x)) (0 : Matrix (Fin s) (Fin s) ℝ) =
            c • blockMatrixFromParts 0 (matRect (tailVec x)) 0 := by
          simpa using blockMatrixFromParts_smul c (0 : Matrix (Fin r) (Fin r) ℝ)
            (matRect (tailVec x)) (0 : Matrix (Fin s) (Fin s) ℝ)
        rw [show headCoord (c • x) = c * headCoord x from rfl, matRect_tailVec_smul, hb,
          ← vecSymmCLM_apply, map_smul, vecSymmCLM_apply, ← pairVec_smul]; rfl }
  Hu := LinearMap.toContinuousLinearMap
    { toFun := fun tl ↦ pairVec
        (-((matSymm (leftVec tl)).trace + (matSymm (rightVec tl)).trace) / 2)
        (vecSymm (blockMatrixFromParts (matSymm (leftVec tl)) 0 (matSymm (rightVec tl))))
      map_add' := fun x y ↦ by
        have hm1 : matSymm (leftVec (x + y)) = matSymm (leftVec x) + matSymm (leftVec y) := by
          rw [leftVec_add]; exact (matSymmCLM r).map_add _ _
        have hm2 : matSymm (rightVec (x + y)) = matSymm (rightVec x) + matSymm (rightVec y) := by
          rw [rightVec_add]; exact (matSymmCLM s).map_add _ _
        have hb : blockMatrixFromParts (matSymm (leftVec x) + matSymm (leftVec y))
            (0 : Matrix (Fin r) (Fin s) ℝ) (matSymm (rightVec x) + matSymm (rightVec y)) =
            blockMatrixFromParts (matSymm (leftVec x)) 0 (matSymm (rightVec x)) +
            blockMatrixFromParts (matSymm (leftVec y)) 0 (matSymm (rightVec y)) := by
          simpa using blockMatrixFromParts_add (matSymm (leftVec x)) (matSymm (leftVec y))
            (0 : Matrix (Fin r) (Fin s) ℝ) 0 (matSymm (rightVec x)) (matSymm (rightVec y))
        rw [hm1, hm2, Matrix.trace_add, Matrix.trace_add, hb,
          ← vecSymmCLM_apply, map_add, vecSymmCLM_apply, vecSymmCLM_apply,
          show -((matSymm (leftVec x)).trace + (matSymm (leftVec y)).trace +
            ((matSymm (rightVec x)).trace + (matSymm (rightVec y)).trace)) / 2 =
            -((matSymm (leftVec x)).trace + (matSymm (rightVec x)).trace) / 2 +
            (-((matSymm (leftVec y)).trace + (matSymm (rightVec y)).trace) / 2) by ring,
          ← pairVec_add]
      map_smul' := fun c x ↦ by
        have hm1 : matSymm (leftVec (c • x)) = c • matSymm (leftVec x) := by
          rw [leftVec_smul]; exact (matSymmCLM r).map_smul _ _
        have hm2 : matSymm (rightVec (c • x)) = c • matSymm (rightVec x) := by
          rw [rightVec_smul]; exact (matSymmCLM s).map_smul _ _
        have hb : blockMatrixFromParts (c • matSymm (leftVec x))
            (0 : Matrix (Fin r) (Fin s) ℝ) (c • matSymm (rightVec x)) =
            c • blockMatrixFromParts (matSymm (leftVec x)) 0 (matSymm (rightVec x)) := by
          simpa using blockMatrixFromParts_smul c (matSymm (leftVec x))
            (0 : Matrix (Fin r) (Fin s) ℝ) (matSymm (rightVec x))
        rw [hm1, hm2, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hb,
          ← vecSymmCLM_apply, map_smul, vecSymmCLM_apply,
          show -(c * (matSymm (leftVec x)).trace + c * (matSymm (rightVec x)).trace) / 2 =
            c * (-((matSymm (leftVec x)).trace + (matSymm (rightVec x)).trace) / 2) by ring,
          ← pairVec_smul]; rfl }
  KBar := (nonnegScalarCone.prodLp (psdVecCone (r + s))).comap
    (splitOneEquiv (sdim (r + s))).symm.toContinuousLinearEquiv.toContinuousLinearMap
  equiv_iff z := by
    have hsum : ∀ (tl : EuclideanSpace ℝ (Fin (sdim r + sdim s))),
        (0 : EuclideanSpace ℝ (Fin (1 + sdim (r + s)))) +
          pairVec (headCoord z) (vecSymm (blockMatrixFromParts 0 (matRect (tailVec z)) 0)) +
          pairVec (-((matSymm (leftVec tl)).trace + (matSymm (rightVec tl)).trace) / 2)
            (vecSymm (blockMatrixFromParts (matSymm (leftVec tl)) 0 (matSymm (rightVec tl)))) =
          pairVec
            (headCoord z - ((matSymm (leftVec tl)).trace + (matSymm (rightVec tl)).trace) / 2)
            (vecSymm (blockMatrixFromParts (matSymm (leftVec tl)) (matRect (tailVec z))
              (matSymm (rightVec tl)))) := by
      intro tl
      have hb : blockMatrixFromParts (0 : Matrix (Fin r) (Fin r) ℝ) (matRect (tailVec z)) 0 +
          blockMatrixFromParts (matSymm (leftVec tl)) (0 : Matrix (Fin r) (Fin s) ℝ)
            (matSymm (rightVec tl)) =
          blockMatrixFromParts (matSymm (leftVec tl)) (matRect (tailVec z))
            (matSymm (rightVec tl)) := by
        rw [← blockMatrixFromParts_add, zero_add, add_zero, zero_add]
      rw [zero_add, ← pairVec_add, sub_eq_add_neg]
      simp_rw [← vecSymmCLM_apply]
      rw [← map_add, hb, neg_div]
    have hKBar : ∀ (a : ℝ) (M : Matrix (Fin (r + s)) (Fin (r + s)) ℝ), M.IsSymm →
        (pairVec a (vecSymm M) ∈
          (nonnegScalarCone.prodLp (psdVecCone (r + s))).comap
            (splitOneEquiv (sdim (r + s))).symm.toContinuousLinearEquiv.toContinuousLinearMap ↔
          0 ≤ a ∧ M.PosSemidef) := by
      intro a M hM
      rw [ProperCone.mem_comap]
      change (splitOneEquiv (sdim (r + s))).symm (pairVec a (vecSymm M)) ∈
          nonnegScalarCone.prodLp (psdVecCone (r + s)) ↔ _
      rw [splitOneEquiv_symm_apply, headCoord_pairVec, tailVec_pairVec, ProperCone.mem_prodLp_iff]
      change 0 ≤ a ∧ vecSymm M ∈ psdVecCone (r + s) ↔ 0 ≤ a ∧ M.PosSemidef
      rw [vecSymm_mem_psdVecCone_iff hM]
    have hz_eq : z = pairVec (headCoord z) (vecRect (matRect (tailVec z))) := by
      rw [vecRect_matRect, pairVec_headCoord_tailVec]
    conv_lhs => rw [hz_eq]
    rw [pairVec_mem_nuclearNormCone_iff_exists_blockPSD]
    refine ⟨fun ⟨θ, lmd, hpsd, htr⟩ ↦ ⟨appendVec θ lmd, by simp, ?_⟩,
      fun ⟨tl, _, hmem⟩ ↦ ?_⟩
    · change (0 : EuclideanSpace ℝ (Fin (1 + sdim (r + s)))) +
          pairVec (headCoord z) (vecSymm (blockMatrixFromParts 0 (matRect (tailVec z)) 0)) +
          pairVec (-((matSymm (leftVec (appendVec θ lmd))).trace +
              (matSymm (rightVec (appendVec θ lmd))).trace) / 2)
            (vecSymm (blockMatrixFromParts (matSymm (leftVec (appendVec θ lmd))) 0
              (matSymm (rightVec (appendVec θ lmd))))) ∈ _
      rw [hsum (appendVec θ lmd)]
      have hsym : (blockMatrixFromParts (matSymm (leftVec (appendVec θ lmd)))
          (matRect (tailVec z)) (matSymm (rightVec (appendVec θ lmd)))).IsSymm :=
        isSymm_blockMatrixFromParts (isSymm_matSymm _) (isSymm_matSymm _)
      rw [hKBar _ _ hsym, leftVec_appendVec, rightVec_appendVec,
        posSemidef_blockMatrixFromParts_iff]
      exact ⟨by simpa using htr, by simpa using hpsd⟩
    · change (0 : EuclideanSpace ℝ (Fin (1 + sdim (r + s)))) +
          pairVec (headCoord z) (vecSymm (blockMatrixFromParts 0 (matRect (tailVec z)) 0)) +
          pairVec (-((matSymm (leftVec tl)).trace + (matSymm (rightVec tl)).trace) / 2)
            (vecSymm (blockMatrixFromParts (matSymm (leftVec tl)) 0 (matSymm (rightVec tl)))) ∈ _
        at hmem
      rw [hsum tl] at hmem
      have hsym : (blockMatrixFromParts (matSymm (leftVec tl))
          (matRect (tailVec z)) (matSymm (rightVec tl))).IsSymm :=
        isSymm_blockMatrixFromParts (isSymm_matSymm _) (isSymm_matSymm _)
      rw [hKBar _ _ hsym, posSemidef_blockMatrixFromParts_iff] at hmem
      exact ⟨leftVec tl, rightVec tl, by simpa using hmem.2, by simpa using hmem.1⟩

end Papers.arxiv_2005_01136
