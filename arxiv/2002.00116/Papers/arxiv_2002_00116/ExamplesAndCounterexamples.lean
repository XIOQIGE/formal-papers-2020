module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy E. Kozdon, Brittany A. Erickson,
   Lucas C. Wilcox, "Hybridized Summation-by-Parts Finite Difference Methods", arXiv:2002.00116,
   https://arxiv.org/abs/2002.00116, DOI: https://doi.org/10.1007/s10915-021-01448-5. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2002_00116.GlobalProblem
public import Papers.arxiv_2002_00116.NarrowStencil

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvilinear Multi-Block Joint Witness and Errata Counterexamples

This module verifies the narrow-stencil curvilinear operator hypotheses from
`NarrowStencil.lean` on `Fin 3 × Fin 3` (`N = 2`), constructs a single joint non-vacuity witness
on a genuine two-block curvilinear anisotropic problem satisfying Theorems 1–3 and Corollary 2
simultaneously, and formalizes four exact counterexamples demonstrating the necessity of the
repairs and the Appendix A.3 eigenvalue correction in `arXiv:2002.00116`:

* **Narrow-stencil operator verification** (`mattsson2_isRemainderCompatibleFamily`,
  `mattsson2_hasBorrowingEqualitiesFamily`, `mattsson2_isCoeffLinear2D`,
  `one_lt_gridPsiMin_curv`, `tauLowerBound_curv_lt_250`).
* **Joint two-block curvilinear witness** (`twoBlockMesh`,
  `twoBlockMesh_hasDirichletReachable`, `witness_thm1_localMatrix_posDef`,
  `witness_thm2_localMatrixNeumann_posDef`, `witness_thm3_globalSchurD_posDef`,
  `witness_cor2_globalMonolithic_posDef`).
* **Errata counterexamples**:
  1. Lemma 2 literal $\theta = 1$ nullspace collapse (`lemma2_literal_nullspace_counterexample`).
  2. Theorem 3a literal local positive definiteness insufficiency
     (`thm3_literal_localPosDef_counterexample`).
  3. Theorem 3b and Corollary 2 pure-Neumann constant-mode nullspace failure
     (`thm3_pureNeumann_counterexample`).
  4. Appendix A.3 interface coupling eigenvalue typo
     (`appendix_A3_eigval_formula_counterexample`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2002_00116

open scoped Matrix Kronecker

/-! ## 1. Narrow-Stencil Curvilinear Operator Verification (`N = 2`, `Fin 3 × Fin 3`) -/

/-- Family-level remainder compatibility of the second-order Strand–Mattsson narrow-stencil
operator on `Fin 3 × Fin 3`. -/
theorem mattsson2_isRemainderCompatibleFamily :
    IsRemainderCompatibleFamily strandNorm2 strandDiff2 mattssonStiff2 :=
  isRemainderCompatibleFamily_of_1d strandNorm2_def strandWeights2_nonneg
    (fun _ hc ↦ mattssonRemainder2_posSemidef (hc 1))
    (fun c _ ↦ mattssonStiff2_mulVec_ones1D c)

/-- Family-level Virta–Mattsson boundary-derivative borrowing (`l = 2`, `h = 1 / 2`,
`β = 4 / 11`) for `mattssonStiff2`. -/
theorem mattsson2_hasBorrowingEqualitiesFamily :
    HasBorrowingEqualitiesFamily table1Order2L strandStep2 table1Order2Beta
      strandNorm2 strandBndD0 strandBndDN mattssonStiff2 := by
  rw [hasBorrowingEqualitiesFamily_iff]
  exact fun _ _ hcRR hcSS ↦ borrowing_lemma strandNorm2_def strandWeights2_nonneg
    (mattssonStiff2_borrowR_posSemidef hcRR) (mattssonStiff2_borrowS_posSemidef hcSS)

/-- Two-dimensional coefficient additivity of `mattssonStiff2`. -/
theorem mattsson2_isCoeffLinear2D : IsCoeffLinear2D strandNorm2 mattssonStiff2 :=
  isCoeffLinear2D_of_add strandNorm2 mattssonStiff2_add

/-- Strict lower bound `1 < gridPsiMin curvCRR curvCSS curvCRS i j` across all grid nodes. -/
theorem one_lt_gridPsiMin_curv (i j : Fin 3) :
    1 < gridPsiMin curvCRR curvCSS curvCRS i j := by
  have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  have hi2 : (i.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
  have hj2 : (j.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  rw [gridPsiMin_apply, psiMin_eq]
  simp only [curvCRR_apply, curvCSS_apply, curvCRS_apply]
  have hSumPos : 0 < (33 / 16 + (i.1 : ℝ) / 2 + (j.1 : ℝ) / 32) +
      (3 + (j.1 : ℝ) / 2) - 2 := by linarith
  have hDiscLt : ((33 / 16 + (i.1 : ℝ) / 2 + (j.1 : ℝ) / 32) -
        (3 + (j.1 : ℝ) / 2)) ^ 2 + 4 * (-(2 : ℝ)⁻¹ - (j.1 : ℝ) / 8) ^ 2 <
      ((33 / 16 + (i.1 : ℝ) / 2 + (j.1 : ℝ) / 32) + (3 + (j.1 : ℝ) / 2) - 2) ^ 2 := by
    nlinarith
  have hSqrt : √(((33 / 16 + (i.1 : ℝ) / 2 + (j.1 : ℝ) / 32) -
        (3 + (j.1 : ℝ) / 2)) ^ 2 + 4 * (-(2 : ℝ)⁻¹ - (j.1 : ℝ) / 8) ^ 2) <
      (33 / 16 + (i.1 : ℝ) / 2 + (j.1 : ℝ) / 32) + (3 + (j.1 : ℝ) / 2) - 2 :=
    (Real.sqrt_lt' hSumPos).mpr hDiscLt
  linarith

private theorem cornerAlpha_strand2_eq :
    cornerAlpha strandStep2 strandNorm2 = 1 / 2 := by
  rw [cornerAlpha_apply, strandNorm2_apply, strandNorm2_apply, strandStep2_def]
  norm_num [Fin.last]

private theorem borrowMinR0_curv_gt_one (m : Fin 3) :
    1 < borrowMinR0 table1Order2L (gridPsiMin curvCRR curvCSS curvCRS) m m := by
  simp only [borrowMinR0_apply, ↓reduceIte]
  exact (Finset.lt_inf'_iff _).mpr fun k _ ↦ one_lt_gridPsiMin_curv k m

private theorem borrowMinRN_curv_gt_one (m : Fin 3) :
    1 < borrowMinRN table1Order2L (gridPsiMin curvCRR curvCSS curvCRS) m m := by
  simp only [borrowMinRN_apply, ↓reduceIte]
  exact (Finset.lt_inf'_iff _).mpr fun k _ ↦ one_lt_gridPsiMin_curv k m

private theorem borrowMinS0_curv_gt_one (m : Fin 3) :
    1 < borrowMinS0 table1Order2L (gridPsiMin curvCRR curvCSS curvCRS) m m := by
  simp only [borrowMinS0_apply, ↓reduceIte]
  exact (Finset.lt_inf'_iff _).mpr fun k _ ↦ one_lt_gridPsiMin_curv m k

private theorem borrowMinSN_curv_gt_one (m : Fin 3) :
    1 < borrowMinSN table1Order2L (gridPsiMin curvCRR curvCSS curvCRS) m m := by
  simp only [borrowMinSN_apply, ↓reduceIte]
  exact (Finset.lt_inf'_iff _).mpr fun k _ ↦ one_lt_gridPsiMin_curv m k

private theorem curvCRR_le (i j : Fin 3) : curvCRR i j ≤ 25 / 8 := by
  have hi : (i.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hj : (j.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  rw [curvCRR_apply]; linarith

private theorem curvCSS_le (i j : Fin 3) : curvCSS i j ≤ 4 := by
  have hj : (j.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  rw [curvCSS_apply]; linarith

private theorem curvCRS_sq_le (i j : Fin 3) : curvCRS i j ^ 2 ≤ 9 / 16 := by
  have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
  have hj2 : (j.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  rw [curvCRS_apply]; nlinarith

/-- Uniform upper bound `tauLowerBound ... < 250` for the curvilinear shear grid coefficients. -/
theorem tauLowerBound_curv_lt_250 :
    ∀ k m, tauLowerBound table1Order2L strandStep2 table1Order2Beta
      (cornerAlpha strandStep2 strandNorm2) curvCRR curvCSS curvCRS k m < 250 := by
  intro k m
  have hStep : strandStep2 = 1 / 2 := strandStep2_def
  have hBeta : table1Order2Beta = 4 / 11 := table1Order2Beta_def
  have hAlpha : cornerAlpha strandStep2 strandNorm2 = 1 / 2 := cornerAlpha_strand2_eq
  fin_cases k <;> dsimp
  · rw [tauLowerBound_zero, hAlpha, hStep, hBeta]
    have hB := borrowMinR0_curv_gt_one m
    have h1 : 2 * curvCRR 0 m ^ 2 / (1 / 2 * (4 / 11) *
          borrowMinR0 table1Order2L (gridPsiMin curvCRR curvCSS curvCRS) m m) ≤
        2 * (25 / 8 : ℝ) ^ 2 / (1 / 2 * (4 / 11) * 1) :=
      div_le_div₀ (by positivity)
        (by nlinarith [curvCRR_nonneg 0 m, curvCRR_le 0 m]) (by positivity) (by linarith)
    have h2 : 2 * curvCRS 0 m ^ 2 / (1 / 2 * (1 / 2) *
          borrowMinR0 table1Order2L (gridPsiMin curvCRR curvCSS curvCRS) m m) ≤
        2 * (9 / 16 : ℝ) / (1 / 2 * (1 / 2) * 1) :=
      div_le_div₀ (by positivity)
        (by nlinarith [curvCRS_sq_le 0 m]) (by positivity) (by linarith)
    norm_num at h1 h2 ⊢; linarith
  · rw [tauLowerBound_one, hAlpha, hStep, hBeta]
    have hB := borrowMinRN_curv_gt_one m
    have h1 : 2 * curvCRR (Fin.last 2) m ^ 2 / (1 / 2 * (4 / 11) *
          borrowMinRN table1Order2L (gridPsiMin curvCRR curvCSS curvCRS) m m) ≤
        6875 / 64 :=
      le_trans (div_le_div₀ (by positivity)
        (by nlinarith [curvCRR_nonneg (Fin.last 2) m, curvCRR_le (Fin.last 2) m])
        (by positivity) (by linarith) :
        _ ≤ 2 * (25 / 8 : ℝ) ^ 2 / (1 / 2 * (4 / 11) * 1)) (by norm_num)
    have h2 : 2 * curvCRS (Fin.last 2) m ^ 2 / (1 / 2 * (1 / 2) *
          borrowMinRN table1Order2L (gridPsiMin curvCRR curvCSS curvCRS) m m) ≤
        9 / 2 :=
      le_trans (div_le_div₀ (by positivity)
        (by nlinarith [curvCRS_sq_le (Fin.last 2) m]) (by positivity) (by linarith) :
        _ ≤ 2 * (9 / 16 : ℝ) / (1 / 2 * (1 / 2) * 1)) (by norm_num)
    linarith
  · rw [tauLowerBound_two, hAlpha, hStep, hBeta]
    have hB := borrowMinS0_curv_gt_one m
    have h1 : 2 * curvCRS m 0 ^ 2 / (1 / 2 * (1 / 2) *
          borrowMinS0 table1Order2L (gridPsiMin curvCRR curvCSS curvCRS) m m) ≤
        2 * (9 / 16 : ℝ) / (1 / 2 * (1 / 2) * 1) :=
      div_le_div₀ (by positivity)
        (by nlinarith [curvCRS_sq_le m 0]) (by positivity) (by linarith)
    have h2 : 2 * curvCSS m 0 ^ 2 / (1 / 2 * (4 / 11) *
          borrowMinS0 table1Order2L (gridPsiMin curvCRR curvCSS curvCRS) m m) ≤
        2 * (4 : ℝ) ^ 2 / (1 / 2 * (4 / 11) * 1) :=
      div_le_div₀ (by positivity)
        (by nlinarith [curvCSS_nonneg m 0, curvCSS_le m 0]) (by positivity) (by linarith)
    norm_num at h1 h2 ⊢; linarith
  · rw [tauLowerBound_three, hAlpha, hStep, hBeta]
    have hB := borrowMinSN_curv_gt_one m
    have h1 : 2 * curvCRS m (Fin.last 2) ^ 2 / (1 / 2 * (1 / 2) *
          borrowMinSN table1Order2L (gridPsiMin curvCRR curvCSS curvCRS) m m) ≤
        9 / 2 :=
      le_trans (div_le_div₀ (by positivity)
        (by nlinarith [curvCRS_sq_le m (Fin.last 2)]) (by positivity) (by linarith) :
        _ ≤ 2 * (9 / 16 : ℝ) / (1 / 2 * (1 / 2) * 1)) (by norm_num)
    have h2 : 2 * curvCSS m (Fin.last 2) ^ 2 / (1 / 2 * (4 / 11) *
          borrowMinSN table1Order2L (gridPsiMin curvCRR curvCSS curvCRS) m m) ≤
        176 :=
      le_trans (div_le_div₀ (by positivity)
        (by nlinarith [curvCSS_nonneg m (Fin.last 2), curvCSS_le m (Fin.last 2)])
        (by positivity) (by linarith) :
        _ ≤ 2 * (4 : ℝ) ^ 2 / (1 / 2 * (4 / 11) * 1)) (by norm_num)
    linarith

/-! ## 2. Joint Non-Vacuity Witness on a Two-Block Curvilinear Mesh -/

/-- Two-block mesh joining face `1` (`r = 1`) of block `0` to face `0` (`r = 0`) of block `1`,
with Dirichlet boundary condition on face `0` (`r = 0`) of block `0` and Neumann boundary
conditions on the remaining five exterior faces. -/
def twoBlockMesh : HybridMeshTopology (Fin 2) (Fin 1) where
  plusOf _ := (0, 1)
  minusOf _ := (1, 0)
  isNeumann b k := !(b == 0 && k == 0)
  injective_sides := fun x y h ↦ by
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
      | inr _ => simp at h
    | inr a =>
      cases y with
      | inl _ => simp at h
      | inr b => exact congrArg Sum.inr (Subsingleton.elim a b)

theorem twoBlockMesh_def :
    twoBlockMesh =
      { plusOf := fun _ ↦ (0, 1)
        minusOf := fun _ ↦ (1, 0)
        isNeumann := fun b k ↦ !(b == 0 && k == 0)
        injective_sides := fun x y h ↦ by
          cases x with
          | inl a =>
            cases y with
            | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
            | inr _ => simp at h
          | inr a =>
            cases y with
            | inl _ => simp at h
            | inr b => exact congrArg Sum.inr (Subsingleton.elim a b) } := by rfl

@[simp, grind =] theorem twoBlockMesh_plusOf (f : Fin 1) :
    twoBlockMesh.plusOf f = (0, 1) := by rfl

@[simp, grind =] theorem twoBlockMesh_minusOf (f : Fin 1) :
    twoBlockMesh.minusOf f = (1, 0) := by rfl

@[simp, grind =] theorem twoBlockMesh_isNeumann (b : Fin 2) (k : Fin 4) :
    twoBlockMesh.isNeumann b k = !(b == 0 && k == 0) := by rfl

/-- `twoBlockMesh` satisfies `HasDirichletReachable` via face `0` of block `0`. -/
theorem twoBlockMesh_hasDirichletReachable : twoBlockMesh.HasDirichletReachable := by
  have hDir00 : twoBlockMesh.isDirichletBoundary 0 0 = true := by
    simp only [HybridMeshTopology.isDirichletBoundary_iff, Bool.eq_false_iff]
    simp
  rw [HybridMeshTopology.hasDirichletReachable_def]
  intro b
  fin_cases b <;> dsimp
  · exact ⟨0, 0, Relation.ReflTransGen.refl, hDir00⟩
  · exact ⟨0, 0, Relation.ReflTransGen.single
      ((twoBlockMesh.blockAdjacent_iff 1 0).mpr ⟨0, Or.inr ⟨rfl, rfl⟩⟩), hDir00⟩

/-- Joint non-vacuity witness for **Theorem 1** (`localMatrix_posDef`) on the curvilinear shear
grid with penalty parameter `250`. -/
theorem witness_thm1_localMatrix_posDef :
    (localMatrix strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
      mattssonStiff2 curvCRR curvCSS curvCRS curvCRS (fun _ _ ↦ 250)).PosDef :=
  localMatrix_posDef (by norm_num) strandStep2_pos table1Order2Beta_pos strandNorm2_def
    strandWeights2_pos rfl strandDiff2_mulVec_eq_zero_iff mattsson2_isRemainderCompatibleFamily
    mattsson2_hasBorrowingEqualitiesFamily mattsson2_isCoeffLinear2D isEllipticGridCoeff_curv
    tauLowerBound_curv_lt_250

/-- Joint non-vacuity witness for **Theorem 2** (`localMatrixNeumann_posDef`) on both blocks of
`twoBlockMesh`. -/
theorem witness_thm2_localMatrixNeumann_posDef :
    ∀ b : Fin 2, (localMatrixNeumann strandNorm2 (strandNorm2 * strandDiff2) strandBndD0
      strandBndDN mattssonStiff2 curvCRR curvCSS curvCRS curvCRS (fun _ _ ↦ 250)
      (twoBlockMesh.isNeumannBoundary b)).PosDef :=
  fun b ↦ localMatrixNeumann_posDef (twoBlockMesh.isNeumannBoundary b) (by norm_num)
    strandStep2_pos table1Order2Beta_pos strandNorm2_def strandWeights2_pos rfl
    strandDiff2_mulVec_eq_zero_iff mattsson2_isRemainderCompatibleFamily
    mattsson2_hasBorrowingEqualitiesFamily mattsson2_isCoeffLinear2D isEllipticGridCoeff_curv
    tauLowerBound_curv_lt_250
    (twoBlockMesh.exists_nonNeumann_of_hasDirichletReachable twoBlockMesh_hasDirichletReachable b)

/-- Joint non-vacuity witness for repaired **Theorem 3** (`globalSchurD_posDef`) on the
two-block curvilinear shear mesh. -/
theorem witness_thm3_globalSchurD_posDef :
    (globalSchurD twoBlockMesh strandNorm2 (strandNorm2 * strandDiff2) strandBndD0
      strandBndDN mattssonStiff2 (fun _ ↦ curvCRR) (fun _ ↦ curvCSS) (fun _ ↦ curvCRS)
      (fun _ _ _ ↦ 250)).PosDef :=
  globalSchurD_posDef (by norm_num) strandStep2_pos table1Order2Beta_pos strandNorm2_def
    strandWeights2_pos rfl strandDiff2_mulVec_eq_zero_iff mattsson2_isRemainderCompatibleFamily
    mattsson2_hasBorrowingEqualitiesFamily mattsson2_isCoeffLinear2D
    (fun _ ↦ isEllipticGridCoeff_curv) (fun _ ↦ tauLowerBound_curv_lt_250)
    twoBlockMesh_hasDirichletReachable

/-- Joint non-vacuity witness for repaired **Corollary 2** (`globalMonolithicMatrix_posDef` and
`globalSchurM_posDef`) on the genuinely non-constant curvilinear anisotropic problem. -/
theorem witness_cor2_globalMonolithic_posDef :
    (globalMonolithicMatrix twoBlockMesh strandNorm2 (strandNorm2 * strandDiff2) strandBndD0
      strandBndDN mattssonStiff2 (fun _ ↦ curvCRR) (fun _ ↦ curvCSS) (fun _ ↦ curvCRS)
      (fun _ _ _ ↦ 250)).PosDef ∧
    (globalSchurM twoBlockMesh strandNorm2 (strandNorm2 * strandDiff2) strandBndD0
      strandBndDN mattssonStiff2 (fun _ ↦ curvCRR) (fun _ ↦ curvCSS) (fun _ ↦ curvCRS)
      (fun _ _ _ ↦ 250)).PosDef ∧
    curvCRS 0 0 ≠ 0 ∧ curvCRR 0 0 ≠ curvCRR 2 0 :=
  ⟨globalMonolithicMatrix_posDef (by norm_num) strandStep2_pos table1Order2Beta_pos
    strandNorm2_def strandWeights2_pos rfl strandDiff2_mulVec_eq_zero_iff
    mattsson2_isRemainderCompatibleFamily mattsson2_hasBorrowingEqualitiesFamily
    mattsson2_isCoeffLinear2D (fun _ ↦ isEllipticGridCoeff_curv)
    (fun _ ↦ tauLowerBound_curv_lt_250) twoBlockMesh_hasDirichletReachable,
   globalSchurM_posDef (by norm_num) strandStep2_pos table1Order2Beta_pos
    strandNorm2_def strandWeights2_pos rfl strandDiff2_mulVec_eq_zero_iff
    mattsson2_isRemainderCompatibleFamily mattsson2_hasBorrowingEqualitiesFamily
    mattsson2_isCoeffLinear2D (fun _ ↦ isEllipticGridCoeff_curv)
    (fun _ ↦ tauLowerBound_curv_lt_250) twoBlockMesh_hasDirichletReachable,
   curvCRS_nonconst_nonzero⟩

/-! ## 3. Errata Counterexamples -/

/-- **Counterexample 1 (Lemma 2, `app:lemma:split`)**: for isotropic unit diffusivity
$c_{rr} = c_{ss} = 1$, $c_{rs} = 0$ on `Fin 3 × Fin 3`, `gridPsiMin` equals $1$, so the literal
$\theta = 1$ shifted volume matrix `shiftedVolumeMatrix ... (gridPsiMin ...)` vanishes identically
and annihilates the non-constant mode `u (j, i) = i`. -/
theorem lemma2_literal_nullspace_counterexample :
    let cRR : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let cSS : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let cRS : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0
    let u : Fin 3 × Fin 3 → ℝ := fun p ↦ (p.2 : ℝ)
    IsEllipticGridCoeff cRR cSS cRS ∧
      shiftedVolumeMatrix strandNorm2 (strandNorm2 * strandDiff2) mattssonStiff2
        cRR cSS cRS (gridPsiMin cRR cSS cRS) = 0 ∧
      shiftedVolumeMatrix strandNorm2 (strandNorm2 * strandDiff2) mattssonStiff2
        cRR cSS cRS (gridPsiMin cRR cSS cRS) *ᵥ u = 0 ∧
      ¬ ∃ α : ℝ, u = α • ones2D 2 := by
  dsimp only
  have hEll : IsEllipticGridCoeff (fun _ _ : Fin 3 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) := by
    rw [isEllipticGridCoeff_iff]
    intro _ _; rw [isEllipticPointCoeff_iff]; exact ⟨one_pos, one_pos, by norm_num⟩
  have hPsi : gridPsiMin (fun _ _ : Fin 3 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) =
      fun _ _ ↦ 1 := by
    ext i j; simp [gridPsiMin_apply, psiMin_eq]
  have hShiftZero : shiftedVolumeMatrix strandNorm2 (strandNorm2 * strandDiff2) mattssonStiff2
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
      (gridPsiMin (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0)) = 0 := by
    rw [hPsi]
    ext p q
    simp [shiftedVolumeMatrix_apply, stiffRR_apply, stiffSS_apply, stiffRS_apply, stiffSR_apply,
      mattssonStiff2_apply]
  refine ⟨hEll, hShiftZero, by rw [hShiftZero, Matrix.zero_mulVec], ?_⟩
  rintro ⟨α, hα⟩
  have h0 := congrFun hα (0, 0)
  have h1 := congrFun hα (0, 1)
  simp only [Pi.smul_apply, ones2D_apply, smul_eq_mul, mul_one, Fin.val_zero,
    Nat.cast_zero, Fin.val_one, Nat.cast_one] at h0 h1
  linarith

/-- Two-block mesh joining `(0, 1)` to `(1, 0)` with all six exterior faces set to Dirichlet. -/
def twoBlockDirichletMesh : HybridMeshTopology (Fin 2) (Fin 1) where
  plusOf _ := (0, 1)
  minusOf _ := (1, 0)
  isNeumann _ _ := false
  injective_sides := fun x y h ↦ by
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
      | inr _ => simp at h
    | inr a =>
      cases y with
      | inl _ => simp at h
      | inr b => exact congrArg Sum.inr (Subsingleton.elim a b)

theorem twoBlockDirichletMesh_def :
    twoBlockDirichletMesh =
      { plusOf := fun _ ↦ (0, 1)
        minusOf := fun _ ↦ (1, 0)
        isNeumann := fun _ _ ↦ false
        injective_sides := fun x y h ↦ by
          cases x with
          | inl a =>
            cases y with
            | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
            | inr _ => simp at h
          | inr a =>
            cases y with
            | inl _ => simp at h
            | inr b => exact congrArg Sum.inr (Subsingleton.elim a b) } := by rfl

@[simp, grind =] theorem twoBlockDirichletMesh_plusOf (f : Fin 1) :
    twoBlockDirichletMesh.plusOf f = (0, 1) := by rfl

@[simp, grind =] theorem twoBlockDirichletMesh_minusOf (f : Fin 1) :
    twoBlockDirichletMesh.minusOf f = (1, 0) := by rfl

@[simp, grind =] theorem twoBlockDirichletMesh_isNeumann (b : Fin 2) (k : Fin 4) :
    twoBlockDirichletMesh.isNeumann b k = false := by rfl

/-- `twoBlockDirichletMesh` satisfies `HasDirichletReachable` at every block. -/
theorem twoBlockDirichletMesh_hasDirichletReachable :
    twoBlockDirichletMesh.HasDirichletReachable := by
  rw [HybridMeshTopology.hasDirichletReachable_def]
  intro b
  fin_cases b <;> dsimp
  · refine ⟨0, 0, Relation.ReflTransGen.refl, ?_⟩
    simp only [HybridMeshTopology.isDirichletBoundary_iff, Bool.eq_false_iff]
    simp
  · refine ⟨1, 1, Relation.ReflTransGen.refl, ?_⟩
    simp only [HybridMeshTopology.isDirichletBoundary_iff, Bool.eq_false_iff]
    simp

private theorem mattsson1_plus_r_pen (a0 a1 : ℝ) :
    mattssonStiff2 (fun _ ↦ 1) +
      (Matrix.vecMulVec (eZero 2) strandBndD0 + Matrix.vecMulVec strandBndD0 (eZero 2) +
        a0 • Matrix.vecMulVec (eZero 2) (eZero 2)) +
      (-Matrix.vecMulVec (eLast 2) strandBndDN - Matrix.vecMulVec strandBndDN (eLast 2) +
        a1 • Matrix.vecMulVec (eLast 2) (eLast 2)) =
      Matrix.diagonal ![-2 + a0, 4, -2 + a1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mattssonStiff2_apply, Matrix.vecMulVec_apply, Fin.last] <;> ring

private theorem localMatrix_unit_constTau (a : Fin 4 → ℝ) :
    localMatrix strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
      mattssonStiff2 (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun k _ ↦ a k) =
    Matrix.diagonal fun p : Fin 3 × Fin 3 ↦
      strandWeights2 p.1 * (![-2 + a 0, 4, -2 + a 1] p.2) +
        (![-2 + a 2, 4, -2 + a 3] p.1) * strandWeights2 p.2 := by
  have hSlice1S (k : Fin 3) : sliceS (fun _ _ : Fin 3 ↦ (1 : ℝ)) k = 1 := by
    ext i j; simp [sliceS_apply, Matrix.one_apply]
  have hSlice0S (k : Fin 3) : sliceS (fun _ _ : Fin 3 ↦ (0 : ℝ)) k = 0 := by
    ext i j; simp [sliceS_apply]
  have hSlice1R (k : Fin 3) : sliceR (fun _ _ : Fin 3 ↦ (1 : ℝ)) k = 1 := by
    ext i j; simp [sliceR_apply, Matrix.one_apply]
  have hSlice0R (k : Fin 3) : sliceR (fun _ _ : Fin 3 ↦ (0 : ℝ)) k = 0 := by
    ext i j; simp [sliceR_apply]
  have hKR0 (w : Fin 3 → ℝ) : kronRightRow (0 : Matrix (Fin 3) (Fin 3) ℝ) w = 0 := by
    ext i ⟨j, l⟩; simp
  have hKL0 (w : Fin 3 → ℝ) : kronLeftRow w (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    ext i ⟨j, l⟩; simp
  have hDiag (c : ℝ) :
      Matrix.diagonal (fun _ : Fin 3 ↦ c) = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hVol : volumeMatrix strandNorm2 (strandNorm2 * strandDiff2) mattssonStiff2
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) =
      strandNorm2 ⊗ₖ mattssonStiff2 (fun _ ↦ 1) +
        mattssonStiff2 (fun _ ↦ 1) ⊗ₖ strandNorm2 := by
    ext p q
    simp [volumeMatrix_apply, stiffRR_apply, stiffSS_apply, stiffRS_apply, stiffSR_apply]
  have hP0 : facePenaltyMatrix strandNorm2 (faceExtract 2 0)
      (bndDerivOp strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0) (fun _ ↦ a 0) =
      strandNorm2 ⊗ₖ (Matrix.vecMulVec (eZero 2) strandBndD0 +
        Matrix.vecMulVec strandBndD0 (eZero 2) +
        a 0 • Matrix.vecMulVec (eZero 2) (eZero 2)) := by
    rw [facePenaltyMatrix_def, faceExtract_zero, bndDerivOp_zero, hSlice1S, hSlice0S,
      Matrix.mul_one, Matrix.zero_mul, hKR0, sub_zero, hDiag, Matrix.mul_smul, Matrix.mul_one]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_neg]
    rw [kronRightRow_transpose_mul, kronRightRow_transpose_mul,
      kronRightRow_one_transpose_mul_mul, strandNorm2_transpose]
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    by_cases hj : j₁ = j₂ <;> simp [hj]; ring
  have hP1 : facePenaltyMatrix strandNorm2 (faceExtract 2 1)
      (bndDerivOp strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1) (fun _ ↦ a 1) =
      strandNorm2 ⊗ₖ (-Matrix.vecMulVec (eLast 2) strandBndDN -
        Matrix.vecMulVec strandBndDN (eLast 2) +
        a 1 • Matrix.vecMulVec (eLast 2) (eLast 2)) := by
    rw [facePenaltyMatrix_def, faceExtract_one, bndDerivOp_one, hSlice1S, hSlice0S,
      Matrix.mul_one, Matrix.zero_mul, hKR0, add_zero, hDiag, Matrix.mul_smul, Matrix.mul_one,
      Matrix.neg_mul, kronRightRow_transpose_mul, kronRightRow_transpose_mul,
      kronRightRow_one_transpose_mul_mul, strandNorm2_transpose]
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    by_cases hj : j₁ = j₂ <;> simp [hj]; ring
  have hP2 : facePenaltyMatrix strandNorm2 (faceExtract 2 2)
      (bndDerivOp strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 2) (fun _ ↦ a 2) =
      (Matrix.vecMulVec (eZero 2) strandBndD0 +
        Matrix.vecMulVec strandBndD0 (eZero 2) +
        a 2 • Matrix.vecMulVec (eZero 2) (eZero 2)) ⊗ₖ strandNorm2 := by
    rw [facePenaltyMatrix_def, faceExtract_two, bndDerivOp_two, hSlice1R, hSlice0R,
      Matrix.mul_one, Matrix.zero_mul, hKL0, sub_zero, hDiag, Matrix.mul_smul, Matrix.mul_one]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_neg]
    rw [kronLeftRow_transpose_mul, kronLeftRow_transpose_mul,
      kronLeftRow_one_transpose_mul_mul, strandNorm2_transpose]
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    by_cases hi : i₁ = i₂ <;> simp [hi]; ring
  have hP3 : facePenaltyMatrix strandNorm2 (faceExtract 2 3)
      (bndDerivOp strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 3) (fun _ ↦ a 3) =
      (-Matrix.vecMulVec (eLast 2) strandBndDN -
        Matrix.vecMulVec strandBndDN (eLast 2) +
        a 3 • Matrix.vecMulVec (eLast 2) (eLast 2)) ⊗ₖ strandNorm2 := by
    rw [facePenaltyMatrix_def, faceExtract_three, bndDerivOp_three, hSlice1R, hSlice0R,
      Matrix.mul_one, Matrix.zero_mul, hKL0, add_zero, hDiag, Matrix.mul_smul, Matrix.mul_one,
      Matrix.neg_mul, kronLeftRow_transpose_mul, kronLeftRow_transpose_mul,
      kronLeftRow_one_transpose_mul_mul, strandNorm2_transpose]
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    by_cases hi : i₁ = i₂ <;> simp [hi]; ring
  rw [localMatrix_def, Fin.sum_univ_four, hVol, hP0, hP1, hP2, hP3]
  have hSum :
      strandNorm2 ⊗ₖ mattssonStiff2 (fun _ ↦ 1) +
        mattssonStiff2 (fun _ ↦ 1) ⊗ₖ strandNorm2 +
        (strandNorm2 ⊗ₖ (Matrix.vecMulVec (eZero 2) strandBndD0 +
          Matrix.vecMulVec strandBndD0 (eZero 2) +
          a 0 • Matrix.vecMulVec (eZero 2) (eZero 2)) +
        strandNorm2 ⊗ₖ (-Matrix.vecMulVec (eLast 2) strandBndDN -
          Matrix.vecMulVec strandBndDN (eLast 2) +
          a 1 • Matrix.vecMulVec (eLast 2) (eLast 2)) +
        (Matrix.vecMulVec (eZero 2) strandBndD0 +
          Matrix.vecMulVec strandBndD0 (eZero 2) +
          a 2 • Matrix.vecMulVec (eZero 2) (eZero 2)) ⊗ₖ strandNorm2 +
        (-Matrix.vecMulVec (eLast 2) strandBndDN -
          Matrix.vecMulVec strandBndDN (eLast 2) +
          a 3 • Matrix.vecMulVec (eLast 2) (eLast 2)) ⊗ₖ strandNorm2) =
      strandNorm2 ⊗ₖ Matrix.diagonal ![-2 + a 0, 4, -2 + a 1] +
        Matrix.diagonal ![-2 + a 2, 4, -2 + a 3] ⊗ₖ strandNorm2 := by
    rw [← mattsson1_plus_r_pen (a 0) (a 1), ← mattsson1_plus_r_pen (a 2) (a 3)]
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [Matrix.add_apply, Matrix.kronecker_apply]
    ring
  rw [hSum, strandNorm2_def, Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_kronecker_diagonal]
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs <;> simp

private noncomputable def diagBlock0 (p : Fin 3 × Fin 3) : ℝ :=
  match p with
  | (0, 0) => 49 | (0, 1) => 50 | (0, 2) => 961 / 40
  | (1, 0) => 50 | (1, 1) => 4  | (1, 2) => 1 / 20
  | (2, 0) => 49 | (2, 1) => 50 | (2, 2) => 961 / 40

private noncomputable def diagBlock1 (p : Fin 3 × Fin 3) : ℝ :=
  match p with
  | (0, 0) => 961 / 40 | (0, 1) => 50 | (0, 2) => 49
  | (1, 0) => 1 / 20   | (1, 1) => 4  | (1, 2) => 50
  | (2, 0) => 961 / 40 | (2, 1) => 50 | (2, 2) => 49

private theorem not_posDef_monolithic_and_schurM_of_not_schurD {N : ℕ} {B I : Type*}
    [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (mesh : HybridMeshTopology B I)
    (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS : B → Fin (N + 1) → Fin (N + 1) → ℝ) (τ : B → Fin 4 → Fin (N + 1) → ℝ)
    (hM : (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef)
    (hNotSchurD : ¬ (globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef) :
    ¬ (globalMonolithicMatrix mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef ∧
      ¬ (globalSchurM mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef := by
  have hNotMono : ¬ (globalMonolithicMatrix mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef := by
    intro hMono
    rw [globalMonolithicMatrix_def,
      ← Matrix.conjTranspose_eq_transpose_of_trivial
        (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)] at hMono
    have hSchurD := (Matrix.posDef_fromBlocks_iff₂₂.mp hMono).2
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← globalSchurD_def] at hSchurD
    exact hNotSchurD hSchurD
  refine ⟨hNotMono, fun hSchurM ↦ hNotMono ?_⟩
  rw [globalMonolithicMatrix_def,
    ← Matrix.conjTranspose_eq_transpose_of_trivial
      (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)]
  refine Matrix.posDef_fromBlocks_iff.mpr ⟨hM, ?_⟩
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, ← globalSchurM_def]

/-- **Counterexample 2 (Theorem 3a, `thm:coupled:PD`)**: on `twoBlockDirichletMesh` with unit
isotropic diffusivity and penalties `τ 0 1 = 1 / 10`, `τ 1 0 = 1 / 10`, `τ = 100` elsewhere, every
local block matrix and the global block-diagonal matrices are positive definite, yet the Schur
complement `globalSchurD` attains quadratic form value `-32` at `v` and neither `globalSchurD`,
`globalMonolithicMatrix`, nor `globalSchurM` is positive definite. -/
theorem thm3_literal_localPosDef_counterexample :
    let cRR : Fin 2 → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 1
    let cSS : Fin 2 → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 1
    let cRS : Fin 2 → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 0
    let τ : Fin 2 → Fin 4 → Fin 3 → ℝ := fun b k _ ↦
      if b = 0 then (if k = 1 then 1 / 10 else 100)
      else (if k = 0 then 1 / 10 else 100)
    let v : (Fin 3 × Fin 3) × Fin 2 → ℝ := fun (p, _) ↦ if p = (1, 1) then 1 else 0
    twoBlockDirichletMesh.HasDirichletReachable ∧
      (∀ b : Fin 2,
        (localMatrixNeumann strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
          mattssonStiff2 (cRR b) (cSS b) (cRS b) (cRS b) (τ b)
          (twoBlockDirichletMesh.isNeumannBoundary b)).PosDef) ∧
      (globalDiagMatrix twoBlockDirichletMesh strandNorm2 τ).PosDef ∧
      (globalLocalMatrix twoBlockDirichletMesh strandNorm2 (strandNorm2 * strandDiff2)
        strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ).PosDef ∧
      v ⬝ᵥ (globalSchurD twoBlockDirichletMesh strandNorm2 (strandNorm2 * strandDiff2)
        strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ *ᵥ v) = -32 ∧
      ¬ (globalSchurD twoBlockDirichletMesh strandNorm2 (strandNorm2 * strandDiff2)
        strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ).PosDef ∧
      ¬ (globalMonolithicMatrix twoBlockDirichletMesh strandNorm2 (strandNorm2 * strandDiff2)
        strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ).PosDef ∧
      ¬ (globalSchurM twoBlockDirichletMesh strandNorm2 (strandNorm2 * strandDiff2)
        strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ).PosDef := by
  dsimp only
  let cRR : Fin 2 → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 1
  let cSS : Fin 2 → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 1
  let cRS : Fin 2 → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 0
  let τ : Fin 2 → Fin 4 → Fin 3 → ℝ := fun b k _ ↦
    if b = 0 then (if k = 1 then 1 / 10 else 100) else (if k = 0 then 1 / 10 else 100)
  let v : (Fin 3 × Fin 3) × Fin 2 → ℝ := fun (p, _) ↦ if p = (1, 1) then 1 else 0
  have hLoc0 : localMatrix strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
      mattssonStiff2 (cRR 0) (cSS 0) (cRS 0) (cRS 0) (τ 0) = Matrix.diagonal diagBlock0 := by
    have hτ0 : τ 0 = fun k _ ↦ ![100, 1 / 10, 100, 100] k := by
      ext k m; fin_cases k <;> simp [τ]
    rw [hτ0, localMatrix_unit_constTau]
    congr 1; ext ⟨j, i⟩; fin_cases j <;> fin_cases i <;> norm_num [diagBlock0]
  have hLoc1 : localMatrix strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
      mattssonStiff2 (cRR 1) (cSS 1) (cRS 1) (cRS 1) (τ 1) = Matrix.diagonal diagBlock1 := by
    have hτ1 : τ 1 = fun k _ ↦ ![1 / 10, 100, 100, 100] k := by
      ext k m; fin_cases k <;> simp [τ]
    rw [hτ1, localMatrix_unit_constTau]
    congr 1; ext ⟨j, i⟩; fin_cases j <;> fin_cases i <;> norm_num [diagBlock1]
  have hNeumFalse (b : Fin 2) : twoBlockDirichletMesh.isNeumannBoundary b = fun _ ↦ false := by
    ext k; simp [HybridMeshTopology.isNeumannBoundary_def]
  have hLocPD (b : Fin 2) :
      (localMatrixNeumann strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
        mattssonStiff2 (cRR b) (cSS b) (cRS b) (cRS b) (τ b)
        (twoBlockDirichletMesh.isNeumannBoundary b)).PosDef := by
    rw [hNeumFalse b, localMatrixNeumann_false]
    fin_cases b <;> dsimp
    · rw [hLoc0]
      exact Matrix.PosDef.diagonal fun p ↦ by
        rcases p with ⟨j, i⟩; fin_cases j <;> fin_cases i <;> norm_num [diagBlock0]
    · rw [hLoc1]
      exact Matrix.PosDef.diagonal fun p ↦ by
        rcases p with ⟨j, i⟩; fin_cases j <;> fin_cases i <;> norm_num [diagBlock1]
  have hτPos : ∀ b k m, 0 < τ b k m := fun b k _ ↦ by
    fin_cases b <;> fin_cases k <;> norm_num [τ]
  have hDiagPD : (globalDiagMatrix twoBlockDirichletMesh strandNorm2 τ).PosDef :=
    globalDiagMatrix_posDef strandNorm2_def strandWeights2_pos hτPos
  have hGlobalLocPD : (globalLocalMatrix twoBlockDirichletMesh strandNorm2
      (strandNorm2 * strandDiff2) strandBndD0 strandBndDN mattssonStiff2
      cRR cSS cRS τ).PosDef := by
    rw [globalLocalMatrix_def]; exact Matrix.PosDef.blockDiagonal hLocPD
  have hQuadLoc : v ⬝ᵥ (globalLocalMatrix twoBlockDirichletMesh strandNorm2
      (strandNorm2 * strandDiff2) strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ *ᵥ v) =
      8 := by
    have hEq : globalLocalMatrix twoBlockDirichletMesh strandNorm2 (strandNorm2 * strandDiff2)
          strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ =
        Matrix.diagonal fun pb : (Fin 3 × Fin 3) × Fin 2 ↦
          if pb.2 = 0 then diagBlock0 pb.1 else diagBlock1 pb.1 := by
      rw [globalLocalMatrix_def]
      ext ⟨p, b⟩ ⟨q, b'⟩
      rw [Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
      by_cases hb : b = b'
      · subst hb
        fin_cases b <;> dsimp
        · rw [hNeumFalse 0, localMatrixNeumann_false, hLoc0, Matrix.diagonal_apply]
          simp
        · rw [hNeumFalse 1, localMatrixNeumann_false, hLoc1, Matrix.diagonal_apply]
          simp
      · simp [hb]
    rw [hEq, dotProduct]
    simp_rw [Matrix.mulVec_diagonal]
    have hBlk (b : Fin 2) :
        ∑ p : Fin 3 × Fin 3, v (p, b) *
            ((if b = 0 then diagBlock0 p else diagBlock1 p) * v (p, b)) = 4 := by
      rw [Finset.sum_eq_single (1, 1)]
      · fin_cases b <;> norm_num [v, diagBlock0, diagBlock1]
      · intro p _ hp; simp [v, hp]
      · intro hAbs; exact absurd (Finset.mem_univ _) hAbs
    rw [Fintype.sum_prod_type_right, Fin.sum_univ_two, hBlk 0, hBlk 1]
    norm_num
  have hFTv : (globalCouplingMatrix twoBlockDirichletMesh strandNorm2 (strandNorm2 * strandDiff2)
      strandBndD0 strandBndDN cRR cSS cRS τ)ᵀ *ᵥ v =
      fun mf : Fin 3 × Fin 1 ↦ if mf.1 = 1 then -2 else 0 := by
    ext ⟨m, f⟩
    fin_cases f
    rw [globalCouplingMatrix_transpose_mulVec]
    have hS1 (k : Fin 3) : sliceS (fun _ _ : Fin 3 ↦ (1 : ℝ)) k = 1 := by
      ext i j; simp [Matrix.one_apply]
    have hS0 (k : Fin 3) : sliceS (fun _ _ : Fin 3 ↦ (0 : ℝ)) k = 0 := by
      ext i j; simp
    have hP : (blockFaceCoupling strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
          cRR cSS cRS τ 0 1)ᵀ *ᵥ (fun p ↦ v (p, 0)) =
        fun m' ↦ if m' = 1 then -1 else 0 := by
      have hG : bndDerivOp strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
          (cRR 0) (cSS 0) (cRS 0) (cRS 0) 1 = kronRightRow strandNorm2 strandBndDN := by
        rw [bndDerivOp_one]
        dsimp only [cRR, cRS]
        rw [hS1, hS0, Matrix.mul_one, Matrix.zero_mul]
        ext i ⟨j, l⟩; simp
      have hL : faceExtract 2 1 *ᵥ (fun p ↦ v (p, 0)) = 0 := by
        ext j; rw [faceExtract_one_mulVec]; simp [v, Fin.last]
      rw [blockFaceCoupling_def, faceCouplingMatrix_def, Matrix.transpose_sub,
        Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hL, Matrix.mulVec_zero, sub_zero, hG,
        kronRightRow_mulVec]
      have hDot : (fun j ↦ strandBndDN ⬝ᵥ fun i ↦ v ((j, i), 0)) =
          fun j ↦ if j = 1 then -2 else 0 := by
        ext j; fin_cases j <;> simp [v, dotProduct]
      rw [hDot]
      ext m'; fin_cases m' <;> simp [Matrix.mulVec, dotProduct]
    have hM : (blockFaceCoupling strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
          cRR cSS cRS τ 1 0)ᵀ *ᵥ (fun p ↦ v (p, 1)) =
        fun m' ↦ if m' = 1 then -1 else 0 := by
      have hG : bndDerivOp strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
          (cRR 1) (cSS 1) (cRS 1) (cRS 1) 0 = -kronRightRow strandNorm2 strandBndD0 := by
        rw [bndDerivOp_zero]
        dsimp only [cRR, cRS]
        rw [hS1, hS0, Matrix.mul_one, Matrix.zero_mul]
        ext i ⟨j, l⟩; simp
      have hL : faceExtract 2 0 *ᵥ (fun p ↦ v (p, 1)) = 0 := by
        ext j; rw [faceExtract_zero_mulVec]; simp [v]
      rw [blockFaceCoupling_def, faceCouplingMatrix_def, Matrix.transpose_sub,
        Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hL, Matrix.mulVec_zero, sub_zero, hG,
        Matrix.neg_mulVec, kronRightRow_mulVec]
      have hDot : (fun j ↦ strandBndD0 ⬝ᵥ fun i ↦ v ((j, i), 1)) =
          fun j ↦ if j = 1 then 2 else 0 := by
        ext j; fin_cases j <;> simp [v, dotProduct]
      rw [hDot]
      ext m'; fin_cases m' <;> simp [Matrix.mulVec, dotProduct]
    simp only [twoBlockDirichletMesh_plusOf, twoBlockDirichletMesh_minusOf]
    rw [hP, hM]
    fin_cases m <;> norm_num
  have hDinv : (globalDiagMatrix twoBlockDirichletMesh strandNorm2 τ)⁻¹ *ᵥ
      ((globalCouplingMatrix twoBlockDirichletMesh strandNorm2 (strandNorm2 * strandDiff2)
        strandBndD0 strandBndDN cRR cSS cRS τ)ᵀ *ᵥ v) =
      fun mf : Fin 3 × Fin 1 ↦ if mf.1 = 1 then -20 else 0 := by
    have hDz : globalDiagMatrix twoBlockDirichletMesh strandNorm2 τ *ᵥ
        (fun mf : Fin 3 × Fin 1 ↦ if mf.1 = 1 then -20 else 0) =
        fun mf : Fin 3 × Fin 1 ↦ if mf.1 = 1 then -2 else 0 := by
      ext ⟨m, f⟩; fin_cases f
      fin_cases m <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, τ]; norm_num
    rw [hFTv, ← hDz, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hDiagPD.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hQuadSchur : v ⬝ᵥ (globalSchurD twoBlockDirichletMesh strandNorm2
      (strandNorm2 * strandDiff2) strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ *ᵥ v) =
      -32 := by
    rw [globalSchurD_def, Matrix.sub_mulVec, dotProduct_sub, hQuadLoc, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hDinv, hFTv]
    have h40 : (fun mf : Fin 3 × Fin 1 ↦ if mf.1 = 1 then (-2 : ℝ) else 0) ⬝ᵥ
        (fun mf : Fin 3 × Fin 1 ↦ if mf.1 = 1 then (-20 : ℝ) else 0) = 40 := by
      simp only [dotProduct, Fintype.sum_prod_type_right, Fin.sum_univ_three]
      norm_num
    rw [h40]; norm_num
  have hNotSchurD : ¬ (globalSchurD twoBlockDirichletMesh strandNorm2
      (strandNorm2 * strandDiff2) strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ).PosDef :=
    fun hPD ↦ by
      have hvNe : v ≠ 0 := fun hv0 ↦ by
        have h11 := congrFun hv0 ((1, 1), 0)
        simp [v] at h11
      have hPos := hPD.dotProduct_mulVec_pos hvNe
      rw [star_trivial, hQuadSchur] at hPos
      linarith
  obtain ⟨hNotMono, hNotSchurM⟩ := not_posDef_monolithic_and_schurM_of_not_schurD
    twoBlockDirichletMesh strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
    mattssonStiff2 cRR cSS cRS τ hGlobalLocPD hNotSchurD
  exact ⟨twoBlockDirichletMesh_hasDirichletReachable, hLocPD, hDiagPD, hGlobalLocPD,
    hQuadSchur, hNotSchurD, hNotMono, hNotSchurM⟩

/-- Two-block mesh joining `(0, 1)` to `(1, 0)` with all six exterior faces set to Neumann. -/
def twoBlockPureNeumannMesh : HybridMeshTopology (Fin 2) (Fin 1) where
  plusOf _ := (0, 1)
  minusOf _ := (1, 0)
  isNeumann _ _ := true
  injective_sides := fun x y h ↦ by
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
      | inr _ => simp at h
    | inr a =>
      cases y with
      | inl _ => simp at h
      | inr b => exact congrArg Sum.inr (Subsingleton.elim a b)

theorem twoBlockPureNeumannMesh_def :
    twoBlockPureNeumannMesh =
      { plusOf := fun _ ↦ (0, 1)
        minusOf := fun _ ↦ (1, 0)
        isNeumann := fun _ _ ↦ true
        injective_sides := fun x y h ↦ by
          cases x with
          | inl a =>
            cases y with
            | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
            | inr _ => simp at h
          | inr a =>
            cases y with
            | inl _ => simp at h
            | inr b => exact congrArg Sum.inr (Subsingleton.elim a b) } := by rfl

@[simp, grind =] theorem twoBlockPureNeumannMesh_plusOf (f : Fin 1) :
    twoBlockPureNeumannMesh.plusOf f = (0, 1) := by rfl

@[simp, grind =] theorem twoBlockPureNeumannMesh_minusOf (f : Fin 1) :
    twoBlockPureNeumannMesh.minusOf f = (1, 0) := by rfl

@[simp, grind =] theorem twoBlockPureNeumannMesh_isNeumann (b : Fin 2) (k : Fin 4) :
    twoBlockPureNeumannMesh.isNeumann b k = true := by rfl

/-- **Counterexample 3 (Theorem 3b & Corollary 2, pure-Neumann boundary failure)**: on
`twoBlockPureNeumannMesh` with the curvilinear shear coefficients and `τ = 250`, the penalty
bounds and blockwise Theorem 2 positivity hold (`globalLocalMatrix.PosDef`), yet
`HasDirichletReachable` fails, the constant vector lies in `ker (globalSchurD)`, and neither
`globalSchurD`, `globalMonolithicMatrix`, nor `globalSchurM` is positive definite. -/
theorem thm3_pureNeumann_counterexample :
    let cRR : Fin 2 → Fin 3 → Fin 3 → ℝ := fun _ ↦ curvCRR
    let cSS : Fin 2 → Fin 3 → Fin 3 → ℝ := fun _ ↦ curvCSS
    let cRS : Fin 2 → Fin 3 → Fin 3 → ℝ := fun _ ↦ curvCRS
    let τ : Fin 2 → Fin 4 → Fin 3 → ℝ := fun _ _ _ ↦ 250
    (∀ b k m, tauLowerBound table1Order2L strandStep2 table1Order2Beta
        (cornerAlpha strandStep2 strandNorm2) (cRR b) (cSS b) (cRS b) k m < τ b k m) ∧
      (∀ b : Fin 2, (localMatrixNeumann strandNorm2 (strandNorm2 * strandDiff2) strandBndD0
        strandBndDN mattssonStiff2 (cRR b) (cSS b) (cRS b) (cRS b) (τ b)
        (twoBlockPureNeumannMesh.isNeumannBoundary b)).PosDef) ∧
      (globalLocalMatrix twoBlockPureNeumannMesh strandNorm2 (strandNorm2 * strandDiff2)
        strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ).PosDef ∧
      ¬ twoBlockPureNeumannMesh.HasDirichletReachable ∧
      globalSchurD twoBlockPureNeumannMesh strandNorm2 (strandNorm2 * strandDiff2)
        strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ *ᵥ (fun _ ↦ 1) = 0 ∧
      ¬ (globalSchurD twoBlockPureNeumannMesh strandNorm2 (strandNorm2 * strandDiff2)
        strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ).PosDef ∧
      ¬ (globalMonolithicMatrix twoBlockPureNeumannMesh strandNorm2 (strandNorm2 * strandDiff2)
        strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ).PosDef ∧
      ¬ (globalSchurM twoBlockPureNeumannMesh strandNorm2 (strandNorm2 * strandDiff2)
        strandBndD0 strandBndDN mattssonStiff2 cRR cSS cRS τ).PosDef := by
  dsimp only
  have hNonNeum (b : Fin 2) :
      ∃ k : Fin 4, twoBlockPureNeumannMesh.isNeumannBoundary b k = false := by
    fin_cases b
    · refine ⟨1, HybridMeshTopology.isNeumannBoundary_eq_false_of_isInterfaceSide ?_⟩
      exact twoBlockPureNeumannMesh.isInterfaceSide_of_plusOf 0
    · refine ⟨0, HybridMeshTopology.isNeumannBoundary_eq_false_of_isInterfaceSide ?_⟩
      exact twoBlockPureNeumannMesh.isInterfaceSide_of_minusOf 0
  have hLocPD (b : Fin 2) :
      (localMatrixNeumann strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
        mattssonStiff2 curvCRR curvCSS curvCRS curvCRS (fun _ _ ↦ 250)
        (twoBlockPureNeumannMesh.isNeumannBoundary b)).PosDef :=
    localMatrixNeumann_posDef (twoBlockPureNeumannMesh.isNeumannBoundary b) (by norm_num)
      strandStep2_pos table1Order2Beta_pos strandNorm2_def strandWeights2_pos rfl
      strandDiff2_mulVec_eq_zero_iff mattsson2_isRemainderCompatibleFamily
      mattsson2_hasBorrowingEqualitiesFamily mattsson2_isCoeffLinear2D isEllipticGridCoeff_curv
      tauLowerBound_curv_lt_250 (hNonNeum b)
  have hGlobalLocPD : (globalLocalMatrix twoBlockPureNeumannMesh strandNorm2
      (strandNorm2 * strandDiff2) strandBndD0 strandBndDN mattssonStiff2 (fun _ ↦ curvCRR)
      (fun _ ↦ curvCSS) (fun _ ↦ curvCRS) (fun _ _ _ ↦ 250)).PosDef := by
    rw [globalLocalMatrix_def]; exact Matrix.PosDef.blockDiagonal hLocPD
  have hNotReach : ¬ twoBlockPureNeumannMesh.HasDirichletReachable :=
    HybridMeshTopology.allNeumann_not_hasDirichletReachable fun _ _ _ ↦ rfl
  have hNull : globalSchurD twoBlockPureNeumannMesh strandNorm2 (strandNorm2 * strandDiff2)
      strandBndD0 strandBndDN mattssonStiff2 (fun _ ↦ curvCRR) (fun _ ↦ curvCSS)
      (fun _ ↦ curvCRS) (fun _ _ _ ↦ 250) *ᵥ (fun _ ↦ 1) = 0 :=
    globalSchurD_allNeumann_mulVec_ones strandStep2_pos table1Order2Beta_pos strandNorm2_def
      strandWeights2_pos rfl strandDiff2_mulVec_ones1D mattsson2_isRemainderCompatibleFamily
      mattsson2_hasBorrowingEqualitiesFamily (fun _ ↦ curvCRR_nonneg) (fun _ ↦ curvCSS_nonneg)
      (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ rfl)
  have hNotSchurD : ¬ (globalSchurD twoBlockPureNeumannMesh strandNorm2
      (strandNorm2 * strandDiff2) strandBndD0 strandBndDN mattssonStiff2 (fun _ ↦ curvCRR)
      (fun _ ↦ curvCSS) (fun _ ↦ curvCRS) (fun _ _ _ ↦ 250)).PosDef :=
    not_posDef_globalSchurD_allNeumann strandStep2_pos table1Order2Beta_pos strandNorm2_def
      strandWeights2_pos rfl strandDiff2_mulVec_ones1D mattsson2_isRemainderCompatibleFamily
      mattsson2_hasBorrowingEqualitiesFamily (fun _ ↦ curvCRR_nonneg) (fun _ ↦ curvCSS_nonneg)
      (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ rfl)
  obtain ⟨hNotMono, hNotSchurM⟩ := not_posDef_monolithic_and_schurM_of_not_schurD
    twoBlockPureNeumannMesh strandNorm2 (strandNorm2 * strandDiff2) strandBndD0 strandBndDN
    mattssonStiff2 (fun _ ↦ curvCRR) (fun _ ↦ curvCSS) (fun _ ↦ curvCRS) (fun _ _ _ ↦ 250)
    hGlobalLocPD hNotSchurD
  exact ⟨fun _ ↦ tauLowerBound_curv_lt_250, hLocPD, hGlobalLocPD, hNotReach, hNull,
    hNotSchurD, hNotMono, hNotSchurM⟩

/-- **Counterexample 4 (Appendix A.3 eigenvalue typo)**: for $\tau_+ = \tau_- = 1$, the paper's
printed formula $(\tau_+^2 + \tau_-^2) / (\tau_+ \tau_-) = 2$ is not an eigenvalue of
`interfaceCoupling2x2 1 1`, whereas the corrected formula
$(\tau_+^2 + \tau_-^2) / (\tau_+ \tau_- (\tau_+ + \tau_-)) = 1$ is an eigenvalue. -/
theorem appendix_A3_eigval_formula_counterexample :
    let τP : ℝ := 1
    let τM : ℝ := 1
    0 < τP ∧ 0 < τM ∧
      (interfaceCoupling2x2 τP τM -
        ((τP ^ 2 + τM ^ 2) / (τP * τM)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 ∧
      (interfaceCoupling2x2 τP τM -
        ((τP ^ 2 + τM ^ 2) / (τP * τM * (τP + τM))) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  dsimp only
  refine ⟨one_pos, one_pos, ?_, det_interfaceCoupling2x2_sub_second_eig one_ne_zero one_ne_zero⟩
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, Matrix.sub_apply, interfaceCoupling2x2_zero_zero,
    interfaceCoupling2x2_zero_one, interfaceCoupling2x2_one_zero, interfaceCoupling2x2_one_one,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one),
    Matrix.one_apply_ne (one_ne_zero), smul_eq_mul]
  norm_num

end Papers.arxiv_2002_00116
