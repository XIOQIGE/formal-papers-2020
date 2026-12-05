module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, Sabbir Ahmad, Md
   Noor-E-Alam, "Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling &
   Momentum", arXiv:2012.13087 (v1), https://arxiv.org/abs/2012.13087. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2012_13087.ConvergenceDecay
public import Papers.arxiv_2012_13087.Defs
public import Papers.arxiv_2012_13087.GreedySketching
public import Papers.arxiv_2012_13087.Momentum
public import Papers.arxiv_2012_13087.MomentumCesaro
public import Papers.arxiv_2012_13087.ObjectiveDecay
public import Papers.arxiv_2012_13087.RuleObjective
public import Papers.arxiv_2012_13087.SpectralBounds
public import Papers.arxiv_2012_13087.Trajectory

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.CovariancePseudoInverse
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Randomized Special Cases, Greedy Sketching Wiring, and Joint Witness

Formalizes the randomized sketching specializations from Section 6 and Table 1 of
`arXiv:2012.13087v1`, end-to-end `GS`/`GCS` wiring, and a `3 × 2` joint non-vacuity witness:
`mskmProblem`, `vecSketchProblem`, `matrixHalf_mulVec_eigenvector`,
`matrixInvHalf_mulVec_eigenvector`, `spectralProblem`, `cdPdProblem`, `cdLsProblem`,
`SketchProblem.isVariationalMaxRule_gsRule`, `gs_*`, `gcsUniformRule_not_isVariationalMaxRule`,
`gcs_*`, and `joint_nonvacuity_3x2_rectangular`.

## Source correspondence & errata (`sample.tex`)

- Table 1 (L212–234), Section 6 (`MSKM` L782–794, `SSD` L796–810, `MSCD` L813–830).
- L807 lists `GCS` for `SSD` with `λ_2 = τ / m`, which holds for `GS` while `GCS` has `μ_2 = 1`
  and fails `IsVariationalMaxRule` (`gcsUniformRule_not_isVariationalMaxRule`). L828 describes `D`
  in `CD-LS` as `n × m`, whereas `G^{-1/2} Aᵀ A D Aᵀ A G^{-1/2}` requires `D` to be `n × n`.
-/

public section

namespace Papers.arxiv_2012_13087

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal MatrixOrder InnerProductSpace

section RankOneHelpers

private theorem dotProduct_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem eigbasis_dot_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (k : Fin n) : (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis k).ofLp = 1 := by
  have h1 : ‖hM.eigenvectorBasis k‖ ^ 2 = 1 := by
    rw [hM.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at h1; simpa [dotProduct, sq] using h1

private theorem pi_single_one_ne_zero {n : ℕ} (i : Fin n) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h i)

private def colVec {m : ℕ} (v : Fin m → ℝ) : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun r _ ↦ v r

private theorem colVec_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    M * colVec v = colVec (M *ᵥ v) := by
  ext r c; fin_cases c; simp [colVec, Matrix.mul_apply, mulVec, dotProduct]

private theorem colVec_mul_transpose_mulVec {m : ℕ} (v w : Fin m → ℝ) :
    (colVec v * (colVec v)ᵀ) *ᵥ w = (v ⬝ᵥ w) • v := by
  ext r; simp only [colVec, mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem matNormSq_colVec_mul_transpose {m : ℕ} (v w : Fin m → ℝ) :
    matNormSq (colVec v * (colVec v)ᵀ) w = (v ⬝ᵥ w) ^ 2 := by
  rw [matNormSq_def, colVec_mul_transpose_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm, sq]

private theorem transpose_mul_colVec_mul_colVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    (colVec v)ᵀ * M * colVec v = (v ⬝ᵥ (M *ᵥ v)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext a b; fin_cases a; fin_cases b
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.mul_apply,
    Matrix.transpose_apply, colVec, mulVec, dotProduct, Finset.sum_mul, Matrix.of_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem posSemidef_sq_eq_smul_eigs {n : ℕ} {r : ℝ} (hr : 0 < r)
    {M : Matrix (Fin n) (Fin n) ℝ} (hpsd : M.PosSemidef) (hsq : M * M = r • M) (hne : M ≠ 0) :
    minPosEigenvalue M = r ∧ maxEigenvalueReal M = r := by
  have hH := hpsd.isHermitian
  have hne_fin : Nonempty (Fin n) := by_contra fun hE ↦
    hne (Matrix.ext fun i _ ↦ ((not_nonempty_iff.mp hE).false i).elim)
  have heig : ∀ k : Fin n, hH.eigenvalues k = 0 ∨ hH.eigenvalues k = r := fun k ↦ by
    have hMv := hH.mulVec_eigenvectorBasis k
    have hMMv : (M * M) *ᵥ (hH.eigenvectorBasis k).ofLp =
        (hH.eigenvalues k ^ 2) • (hH.eigenvectorBasis k).ofLp := by
      rw [← mulVec_mulVec, hMv, Matrix.mulVec_smul, hMv, smul_smul, sq]
    rw [hsq, Matrix.smul_mulVec, hMv, smul_smul] at hMMv
    have hdot := congrArg (· ⬝ᵥ (hH.eigenvectorBasis k).ofLp) hMMv
    simp only [smul_dotProduct, smul_eq_mul, eigbasis_dot_self hH k, mul_one] at hdot
    exact (mul_eq_zero.mp
      (show hH.eigenvalues k * (hH.eigenvalues k - r) = 0 by linarith)).imp_right sub_eq_zero.mp
  have hmin : minPosEigenvalue M = r := by
    rcases (isLeast_minPosEigenvalue hpsd hne).1 with ⟨⟨k, _⟩, _⟩
    rcases heig k with _ | _ <;> linarith
  refine ⟨hmin, le_antisymm ?_ (hmin ▸ minPosEigenvalue_le_maxEigenvalueReal hpsd)⟩
  let _ : Nonempty (Fin n) := hne_fin
  rw [maxEigenvalueReal_def, dite_eq_left hH, dite_eq_left hne_fin]; dsimp only
  rcases hH.isGreatest_range_eigenvalues_maxEigenvalue.1 with ⟨k, hk⟩
  exact le_trans (by convert hk.symm.le) ((heig k).elim (fun h0 ↦ h0 ▸ hr.le) le_of_eq)

private theorem vecSketch_innerGram {m n q : ℕ} (P : SketchProblem m n 1 q) (i : Fin q)
    {v : Fin m → ℝ} (hS : P.S i = colVec v) :
    (P.S i)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S i =
      (matNormSq P.B⁻¹ (P.Aᵀ *ᵥ v)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [hS, show (colVec v)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * colVec v =
      (colVec v)ᵀ * (P.A * P.B⁻¹ * P.Aᵀ) * colVec v by simp only [Matrix.mul_assoc],
    transpose_mul_colVec_mul_colVec]
  congr 1; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm v,
    ← dotProduct_transpose_mulVec, dotProduct_comm, matNormSq_def]

private theorem vecSketch_sketchProjH {m n q : ℕ} (P : SketchProblem m n 1 q) (i : Fin q)
    {v : Fin m → ℝ} (hS : P.S i = colVec v) :
    P.sketchProjH i = (matNormSq P.B⁻¹ (P.Aᵀ *ᵥ v))⁻¹ • (colVec v * (colVec v)ᵀ) := by
  have hnn := matNormSq_nonneg_of_posSemidef P.B_posDef.inv.posSemidef (P.Aᵀ *ᵥ v)
  rw [SketchProblem.sketchProjH_def, vecSketch_innerGram P i hS, symmPinv_def,
    Matrix.covariancePseudoInverse_smul _ hnn,
    covariancePseudoInverse_of_posDef Matrix.PosDef.one, inv_one, hS,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

private theorem vecSketch_sketchZ {m n q : ℕ} (P : SketchProblem m n 1 q) (i : Fin q)
    {v : Fin m → ℝ} (hS : P.S i = colVec v) :
    P.sketchZ i = (matNormSq P.B⁻¹ (P.Aᵀ *ᵥ v))⁻¹ •
      (colVec (P.Aᵀ *ᵥ v) * (colVec (P.Aᵀ *ᵥ v))ᵀ) := by
  have hT : (colVec v)ᵀ * P.A = (colVec (P.Aᵀ *ᵥ v))ᵀ := by
    ext a b; fin_cases a
    simp only [colVec, Matrix.mul_apply, mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Fin.zero_eta, Fin.isValue]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [SketchProblem.sketchZ_def, vecSketch_sketchProjH P i hS, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc, colVec_mulVec, Matrix.mul_assoc, hT]

private theorem vecSketch_sketchT {m n q : ℕ} (P : SketchProblem m n 1 q) (i : Fin q)
    {v : Fin m → ℝ} (hS : P.S i = colVec v) :
    P.sketchT i = (matNormSq P.B⁻¹ (P.Aᵀ *ᵥ v))⁻¹ •
      (colVec (matrixInvHalf P.G *ᵥ (P.Aᵀ *ᵥ v)) *
        (colVec (matrixInvHalf P.G *ᵥ (P.Aᵀ *ᵥ v)))ᵀ) := by
  have hT : (colVec (P.Aᵀ *ᵥ v))ᵀ * matrixInvHalf P.G =
      (colVec (matrixInvHalf P.G *ᵥ (P.Aᵀ *ᵥ v)))ᵀ := by
    nth_rw 1 [← (isSymm_matrixInvHalf P.G_posDef).eq]; rw [← Matrix.transpose_mul, colVec_mulVec]
  rw [SketchProblem.sketchT_def, vecSketch_sketchZ P i hS, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc, colVec_mulVec, Matrix.mul_assoc, hT]

private theorem vecSketch_sketchObj {m n q : ℕ} (P : SketchProblem m n 1 q) (i : Fin q)
    {v : Fin m → ℝ} (hS : P.S i = colVec v) (x : Fin n → ℝ) :
    P.sketchObj i x =
      (1 / 2 : ℝ) * (v ⬝ᵥ (P.A *ᵥ x - P.b)) ^ 2 / matNormSq P.B⁻¹ (P.Aᵀ *ᵥ v) := by
  rw [SketchProblem.sketchObj_def, vecSketch_sketchProjH P i hS, matNormSq_def,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← matNormSq_def,
    matNormSq_colVec_mul_transpose]; ring

private theorem vecSketch_ssdmStep {m n q : ℕ} (P : SketchProblem m n 1 q) (i : Fin q)
    {v : Fin m → ℝ} (hS : P.S i = colVec v) (hu : P.Aᵀ *ᵥ v ≠ 0)
    (ω γ : ℝ) (x xPrev : Fin n → ℝ) :
    P.ssdmStep ω γ i x xPrev =
      x - (ω * (v ⬝ᵥ (P.A *ᵥ x - P.b)) / matNormSq P.G⁻¹ (P.Aᵀ *ᵥ v)) •
        (P.G⁻¹ *ᵥ (P.Aᵀ *ᵥ v)) + γ • (x - xPrev) := by
  set u := P.Aᵀ *ᵥ v; set d := matNormSq P.B⁻¹ u; set r := matNormSq P.G⁻¹ u
  have hd_pos := matNormSq_pos_of_posDef P.B_posDef.inv hu
  have hr_pos := matNormSq_pos_of_posDef P.G_posDef.inv hu
  have hg : P.sketchGradG i x = ((v ⬝ᵥ (P.A *ᵥ x - P.b)) / d) • (P.G⁻¹ *ᵥ u) := by
    rw [SketchProblem.sketchGradG_def, SketchProblem.sketchGrad_def, vecSketch_sketchProjH P i hS,
      Matrix.smul_mulVec, colVec_mul_transpose_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, div_eq_mul_inv, mul_comm _ d⁻¹]
  have hGdet : IsUnit P.G.det := (Matrix.isUnit_iff_isUnit_det _).mp P.G_posDef.isUnit
  have hGinvG : P.G *ᵥ (P.G⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv P.G hGdet, one_mulVec]
  have hnormG : matNormSq P.G (P.G⁻¹ *ᵥ u) = r := by
    rw [matNormSq_def, hGinvG, dotProduct_comm, ← matNormSq_def]
  have hnormZ : matNormSq (P.sketchZ i) (P.G⁻¹ *ᵥ u) = d⁻¹ * r ^ 2 := by
    rw [vecSketch_sketchZ P i hS, matNormSq_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← matNormSq_def, matNormSq_colVec_mul_transpose,
      show (P.Aᵀ *ᵥ v) ⬝ᵥ (P.G⁻¹ *ᵥ u) = r from rfl]
  rw [SketchProblem.ssdmStep_def, SketchProblem.ssdStepsize_def, hg, matNormSq_smul, matNormSq_smul,
    hnormG, hnormZ]
  set c := v ⬝ᵥ (P.A *ᵥ x - P.b) / d
  by_cases hc : c = 0
  · have hc0 : v ⬝ᵥ (P.A *ᵥ x - P.b) = 0 :=
      (div_eq_zero_iff.mp (hc : v ⬝ᵥ (P.A *ᵥ x - P.b) / d = 0)).resolve_right hd_pos.ne'
    simp [hc, hc0]
  · rw [ite_eq_right (by positivity : c ^ 2 * (d⁻¹ * r ^ 2) ≠ 0), smul_smul,
      show ω * (c ^ 2 * r / (c ^ 2 * (d⁻¹ * r ^ 2))) * c = ω * (v ⬝ᵥ (P.A *ᵥ x - P.b)) / r by
        dsimp only [c]; field_simp [hc, hd_pos.ne', hr_pos.ne']
        rw [mul_comm d r, mul_div_mul_right _ _ hd_pos.ne']]

private theorem vecSketch_mu1PosOf_mu2Of {m n q : ℕ} (P : SketchProblem m n 1 q) (i : Fin q)
    {v : Fin m → ℝ} (hS : P.S i = colVec v) (hu : P.Aᵀ *ᵥ v ≠ 0) :
    P.mu1PosOf i = matNormSq P.G⁻¹ (P.Aᵀ *ᵥ v) / matNormSq P.B⁻¹ (P.Aᵀ *ᵥ v) ∧
      P.mu2Of i = matNormSq P.G⁻¹ (P.Aᵀ *ᵥ v) / matNormSq P.B⁻¹ (P.Aᵀ *ᵥ v) := by
  set u := P.Aᵀ *ᵥ v; set d := matNormSq P.B⁻¹ u; set r := matNormSq P.G⁻¹ u
  set w := matrixInvHalf P.G *ᵥ u
  have hd_pos := matNormSq_pos_of_posDef P.B_posDef.inv hu
  have hr_pos := matNormSq_pos_of_posDef P.G_posDef.inv hu
  have hw_dot : w ⬝ᵥ w = r := by
    rw [← dotProduct_transpose_mulVec, (isSymm_matrixInvHalf P.G_posDef).eq, mulVec_mulVec,
      matrixInvHalf_mul_self P.G_posDef, ← matNormSq_def]
  have hT_ne : P.sketchT i ≠ 0 := fun h0 ↦ by
    have hq : w ⬝ᵥ (P.sketchT i *ᵥ w) = 0 := by simp [h0]
    rw [vecSketch_sketchT P i hS, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      colVec_mul_transpose_mulVec, dotProduct_smul, smul_eq_mul, hw_dot] at hq
    linarith [show 0 < d⁻¹ * (r * r) by positivity]
  have hT_sq : P.sketchT i * P.sketchT i = (r / d) • P.sketchT i := by
    rw [vecSketch_sketchT P i hS, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    calc (d⁻¹ * d⁻¹) • ((colVec w * (colVec w)ᵀ) * (colVec w * (colVec w)ᵀ))
        = (d⁻¹ * d⁻¹) • (colVec w * ((colVec w)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * colVec w) *
            (colVec w)ᵀ) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (d⁻¹ * d⁻¹) • (colVec w * (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (colVec w)ᵀ) := by
          rw [transpose_mul_colVec_mul_colVec, Matrix.one_mulVec, hw_dot]
      _ = (r / d) • (d⁻¹ • (colVec w * (colVec w)ᵀ)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
          congr 1; field_simp [hd_pos.ne']
  simpa only [SketchProblem.mu1PosOf_def, SketchProblem.mu2Of_def] using
    posSemidef_sq_eq_smul_eigs (div_pos hr_pos hd_pos) (P.posSemidef_sketchT i) hT_sq hT_ne

private theorem rankOne_sumH_diag {m n : ℕ} (P : SketchProblem m n 1 m) (w : Fin m → ℝ)
    (hH : ∀ i : Fin m, P.sketchProjH i =
      w i • (colVec (Pi.single i (1 : ℝ)) * (colVec (Pi.single i (1 : ℝ)))ᵀ)) :
    P.sumH = diagonal w := by
  rw [SketchProblem.sumH_def]; ext r c
  simp only [Matrix.sum_apply, hH, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    colVec, Matrix.of_apply, Fin.sum_univ_one, smul_eq_mul, diagonal_apply]
  refine (Finset.sum_eq_single r (fun i _ hi ↦ by simp [Pi.single_eq_of_ne (Ne.symm hi)])
    (fun hr ↦ (hr (Finset.mem_univ r)).elim)).trans ?_
  by_cases hrc : r = c <;> simp [hrc]

private theorem expectedObj_gsRule_eq {m n p q : ℕ} (P : SketchProblem m n p q)
    (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x : Fin n → ℝ) :
    P.expectedObj (fun i ↦ (P.gsRule τ hτ_pos hτ_le x i).toReal) x =
      P.gsObj τ hτ_pos hτ_le x := by rw [SketchProblem.gsObj_apply, SketchProblem.expectedObj_def]

private theorem ruleObj_gsRule_eq {m n p q : ℕ} (P : SketchProblem m n p q)
    (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) :
    P.ruleObj (P.gsRule τ hτ_pos hτ_le) = P.gsObj τ hτ_pos hτ_le :=
  funext fun x ↦ by rw [SketchProblem.ruleObj_apply, expectedObj_gsRule_eq]

private theorem gsRule_isVariationalMaxRule {m n p q : ℕ} (P : SketchProblem m n p q)
    (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) :
    P.IsVariationalMaxRule (P.gsRule τ hτ_pos hτ_le) := by
  let α := {φ : Finset (Fin q) // φ ∈ (Finset.univ : Finset (Fin q)).powersetCard τ}
  refine P.isVariationalMaxRule_of_subset_argmax (P.gsRule τ hτ_pos hτ_le)
    (fun _ : α ↦ (Nat.choose q τ : ℝ)⁻¹) (fun _ ↦ by positivity)
    (fun x φ ↦ P.gsWinner φ.1 (Finset.card_pos.mp
      (hτ_pos.trans_eq (Finset.mem_powersetCard.mp φ.2).2.symm)) x)
    (fun x y φ ↦ P.sketchObj_le_sketchObj_gsWinner φ.1 _ y (P.gsWinner_mem φ.1 _ x))
    (fun x i ↦ by rw [P.gsRule_apply_toReal τ hτ_pos hτ_le x i, div_eq_mul_inv,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1)

private theorem diag2_inv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = diagonal ![a⁻¹, b⁻¹] :=
  Matrix.inv_eq_right_inv (by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [ha, hb])

end RankOneHelpers

section MSKM

/-- Momentum Sampling Kaczmarz–Motzkin (`MSKM`) specialization (`q = m`, `B = I_n`, `S_i = e_i`). -/
def mskmProblem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (t : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (hcons : ∃ x, A *ᵥ x = b)
    (hrows : ∀ r, A.row r ≠ 0) : SketchProblem m n 1 m where
  A := A; b := b; t := t; G := G; B := 1; S := fun i ↦ Matrix.of fun r _ ↦ if r = i then 1 else 0
  G_posDef := hG; B_posDef := Matrix.PosDef.one; consistent := hcons; no_zero_rows := hrows

section
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (t : Fin n → ℝ)
  (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (hcons : ∃ x, A *ᵥ x = b)
  (hrows : ∀ r, A.row r ≠ 0)

/-- Definitional field characterization of `mskmProblem`. -/
theorem mskmProblem_def :
    (mskmProblem A b t G hG hcons hrows).A = A ∧ (mskmProblem A b t G hG hcons hrows).b = b ∧
      (mskmProblem A b t G hG hcons hrows).t = t ∧ (mskmProblem A b t G hG hcons hrows).G = G ∧
      (mskmProblem A b t G hG hcons hrows).B = 1 ∧
      (mskmProblem A b t G hG hcons hrows).S = fun i ↦ Matrix.of fun r _ ↦ if r = i then 1 else 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mskm_A : (mskmProblem A b t G hG hcons hrows).A = A := rfl
private theorem mskm_b : (mskmProblem A b t G hG hcons hrows).b = b := rfl
private theorem mskm_G : (mskmProblem A b t G hG hcons hrows).G = G := rfl
private theorem mskm_B : (mskmProblem A b t G hG hcons hrows).B = 1 := rfl
private theorem mskm_S (i : Fin m) :
    (mskmProblem A b t G hG hcons hrows).S i = colVec (Pi.single i (1 : ℝ)) := by
  ext r c; simp [mskmProblem, colVec, Pi.single_apply, eq_comm]
private theorem mskm_AT_single (i : Fin m) : Aᵀ *ᵥ Pi.single i (1 : ℝ) = A.row i := by
  ext j; simp [mulVec, dotProduct, Pi.single_apply, Matrix.row_apply]

/-- Inner Gram matrix `(S i)ᵀ A B⁻¹ Aᵀ (S i)` of `mskmProblem`. -/
theorem mskmProblem_innerGram (i : Fin m) :
    let P := mskmProblem A b t G hG hcons hrows
    (P.S i)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S i = diagonal ![A.row i ⬝ᵥ A.row i] := by
  intro P; rw [vecSketch_innerGram P i (mskm_S A b t G hG hcons hrows i), mskm_B, mskm_A,
    mskm_AT_single, inv_one, matNormSq_one]
  ext a b; fin_cases a; fin_cases b; simp

/-- Sketch projection matrix `sketchProjH i` for `MSKM`. -/
theorem mskmProblem_sketchProjH (i : Fin m) :
    let P := mskmProblem A b t G hG hcons hrows
    P.sketchProjH i = (A.row i ⬝ᵥ A.row i)⁻¹ • (P.S i * (P.S i)ᵀ) := by
  intro P; rw [vecSketch_sketchProjH P i (mskm_S A b t G hG hcons hrows i), mskm_B, mskm_A,
    mskm_AT_single, inv_one, matNormSq_one, ← mskm_S A b t G hG hcons hrows i]

/-- Under unit row norms, `MSKM` satisfies `sketchProjH i = S i * (S i)ᵀ`. -/
theorem mskmProblem_sketchProjH_of_unit_rows (hunit : ∀ i, A.row i ⬝ᵥ A.row i = 1) (i : Fin m) :
    let P := mskmProblem A b t G hG hcons hrows
    P.sketchProjH i = P.S i * (P.S i)ᵀ := by
  intro P; rw [mskmProblem_sketchProjH, hunit i, inv_one, one_smul]

/-- Sketch objective `sketchObj i x` for `MSKM`. -/
theorem mskmProblem_sketchObj (i : Fin m) (x : Fin n → ℝ) :
    (mskmProblem A b t G hG hcons hrows).sketchObj i x =
      (1 / 2 : ℝ) * (A.row i ⬝ᵥ x - b i) ^ 2 / (A.row i ⬝ᵥ A.row i) := by
  rw [vecSketch_sketchObj _ i (mskm_S A b t G hG hcons hrows i), mskm_B, mskm_A, mskm_b,
    mskm_AT_single, inv_one, matNormSq_one, dotProduct_comm, dotProduct_single_one]
  simp [mulVec, dotProduct, Matrix.row_apply]

/-- Closed-form `SSDM` step for `MSKM` (eq. `(skm)`). -/
theorem mskmProblem_ssdmStep (ω γ : ℝ) (i : Fin m) (x xPrev : Fin n → ℝ) :
    (mskmProblem A b t G hG hcons hrows).ssdmStep ω γ i x xPrev =
      x - (ω * (A.row i ⬝ᵥ x - b i) / matNormSq G⁻¹ (A.row i)) • (G⁻¹ *ᵥ A.row i) +
        γ • (x - xPrev) := by
  have hu : (mskmProblem A b t G hG hcons hrows).Aᵀ *ᵥ Pi.single i (1 : ℝ) ≠ 0 := by
    rw [mskm_A, mskm_AT_single]; exact hrows i
  rw [vecSketch_ssdmStep _ i (mskm_S A b t G hG hcons hrows i) hu, mskm_A, mskm_b, mskm_G,
    mskm_AT_single, dotProduct_comm (Pi.single i 1), dotProduct_single_one]
  simp [mulVec, dotProduct, Matrix.row_apply]

/-- Sum projection matrix `sumH` for `MSKM`. -/
theorem mskmProblem_sumH :
    (mskmProblem A b t G hG hcons hrows).sumH = diagonal fun i ↦ (A.row i ⬝ᵥ A.row i)⁻¹ :=
  rankOne_sumH_diag _ _ fun i ↦ by rw [mskmProblem_sketchProjH, mskm_S]

/-- `MSKM` satisfies `Exactness`. -/
theorem mskmProblem_exactness : (mskmProblem A b t G hG hcons hrows).Exactness := by
  refine Or.inl ?_; rw [mskmProblem_sumH]
  exact Matrix.PosDef.diagonal fun i ↦
    inv_pos.mpr (Matrix.PosDef.one.dotProduct_mulVec_pos (hrows i) |>.trans_eq (by simp))

/-- Under unit row norms, `MSKM` has `totalT = matrixInvHalf G * Aᵀ * A * matrixInvHalf G`. -/
theorem mskmProblem_totalT_of_unit_rows (hunit : ∀ i, A.row i ⬝ᵥ A.row i = 1) :
    (mskmProblem A b t G hG hcons hrows).totalT = matrixInvHalf G * Aᵀ * A * matrixInvHalf G := by
  have h1 : (mskmProblem A b t G hG hcons hrows).sumH = 1 := by
    rw [mskmProblem_sumH]; ext r c; simp [hunit, Matrix.diagonal_one]
  rw [SketchProblem.totalT_eq_sandwich, h1, mskm_G, mskm_A, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- Under unit row norms and `[NeZero m]`, `MSKM` has
`globalMu2 = sup_i matNormSq G⁻¹ (A.row i)`. -/
theorem mskmProblem_globalMu2_of_unit_rows [NeZero m] (hunit : ∀ i, A.row i ⬝ᵥ A.row i = 1) :
    (mskmProblem A b t G hG hcons hrows).globalMu2 =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin m ↦ matNormSq G⁻¹ (A.row i)) := by
  let P := mskmProblem A b t G hG hcons hrows
  have hmu : ∀ i : Fin m, P.mu2Of i = matNormSq G⁻¹ (A.row i) := fun i ↦ by
    have hu : P.Aᵀ *ᵥ Pi.single i (1 : ℝ) ≠ 0 := by rw [mskm_A, mskm_AT_single]; exact hrows i
    have hm := (vecSketch_mu1PosOf_mu2Of P i (mskm_S A b t G hG hcons hrows i) hu).2
    rwa [mskm_G, mskm_B, mskm_A, mskm_AT_single, inv_one, matNormSq_one, hunit i, div_one] at hm
  rw [SketchProblem.globalMu2_def, dite_eq_left (NeZero.pos m)]
  exact congrArg (Finset.sup' Finset.univ Finset.univ_nonempty) (funext hmu)

/-- Explicit `GS` and `GCS` spectral bounds for unit-row-norm `MSKM`. -/
theorem mskmProblem_gs_gcs_spectral_bounds_of_unit_rows [NeZero m]
    (hunit : ∀ i, A.row i ⬝ᵥ A.row i = 1) {τ : ℕ} (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ m)
    {xStar : Fin n → ℝ} (hxStar : A *ᵥ xStar = b) {x : Fin n → ℝ}
    (hx_range : x - t ∈ LinearMap.range (G⁻¹ * Aᵀ).mulVecLin)
    (hxStar_range : xStar - t ∈ LinearMap.range (G⁻¹ * Aᵀ).mulVecLin)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {τ₁ τ₂ : ℕ} (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ m) (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ m)
    {μ : PMF (Fin m)} (hsupp : ∀ i : Fin m, i ∉ (mskmProblem A b t G hG hcons hrows).gcsSet θ τ₁ τ₂
      hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x → μ i = 0) :
    let P := mskmProblem A b t G hG hcons hrows
    let T := matrixInvHalf G * Aᵀ * A * matrixInvHalf G
    let μ2 := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ matNormSq G⁻¹ (A.row i))
    let r := P.errTransform x xStar
    ((minPosEigenvalue T / (P.qBar τ x : ℝ)) * (r ⬝ᵥ r) ≤ 2 * P.gsObj τ hτ_pos hτ_le x ∧
      (minPosEigenvalue T / (m : ℝ)) * (r ⬝ᵥ r) ≤ 2 * P.gsObj τ hτ_pos hτ_le x ∧
      2 * P.gsObj τ hτ_pos hτ_le x ≤
        min μ2 ((τ : ℝ) * maxEigenvalueReal T / (m : ℝ)) * (r ⬝ᵥ r)) ∧
    ((minPosEigenvalue T / (m : ℝ)) * (r ⬝ᵥ r) ≤ 2 * P.expectedObj (fun i ↦ (μ i).toReal) x ∧
      2 * P.expectedObj (fun i ↦ (μ i).toReal) x ≤ μ2 * (r ⬝ᵥ r)) := by
  intro P T μ2 r; have hEx := mskmProblem_exactness A b t G hG hcons hrows
  have hgs := P.gsObj_spectral_bounds hEx τ hτ_pos hτ_le hxStar hx_range hxStar_range
  have hgsu := P.gsObj_uniform_spectral_bounds hEx τ hτ_pos hτ_le hxStar hx_range hxStar_range
  have hgcs := P.gcs_spectral_bounds hEx hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le
    hxStar hx_range hxStar_range hsupp
  rw [mskmProblem_totalT_of_unit_rows A b t G hG hcons hrows hunit,
    mskmProblem_globalMu2_of_unit_rows A b t G hG hcons hrows hunit] at hgs hgsu hgcs
  have hr_nn : 0 ≤ r ⬝ᵥ r := by simpa only [star_trivial] using dotProduct_self_star_nonneg r
  exact ⟨⟨hgs.1, hgsu.1, hgs.2⟩,
    ⟨(mul_le_mul_of_nonneg_right hgcs.2.2 hr_nn).trans hgcs.1, hgcs.2.1⟩⟩

end
end MSKM

section SpectralDescent

/-- General rank-1 vector sketching specialization `vecSketchProblem` with `S i = colVec (s i)`. -/
def vecSketchProblem {m n q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (t : Fin n → ℝ) (G B : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (hB : B.PosDef)
    (s : Fin q → Fin m → ℝ) (hcons : ∃ x, A *ᵥ x = b) (hrows : ∀ r, A.row r ≠ 0) :
    SketchProblem m n 1 q where
  A := A; b := b; t := t; G := G; B := B; S := fun i ↦ Matrix.of fun r _ ↦ s i r
  G_posDef := hG; B_posDef := hB; consistent := hcons; no_zero_rows := hrows

section
variable {m n q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (t : Fin n → ℝ)
  (G B : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (hB : B.PosDef) (s : Fin q → Fin m → ℝ)
  (hcons : ∃ x, A *ᵥ x = b) (hrows : ∀ r, A.row r ≠ 0)

/-- Definitional field characterization of `vecSketchProblem`. -/
theorem vecSketchProblem_def :
    (vecSketchProblem A b t G B hG hB s hcons hrows).A = A ∧
      (vecSketchProblem A b t G B hG hB s hcons hrows).b = b ∧
      (vecSketchProblem A b t G B hG hB s hcons hrows).t = t ∧
      (vecSketchProblem A b t G B hG hB s hcons hrows).G = G ∧
      (vecSketchProblem A b t G B hG hB s hcons hrows).B = B ∧
      (vecSketchProblem A b t G B hG hB s hcons hrows).S = fun i ↦ Matrix.of fun r _ ↦ s i r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Sketch projection matrix `sketchProjH i` for `vecSketchProblem`. -/
theorem vecSketchProblem_sketchProjH (i : Fin q) :
    let P := vecSketchProblem A b t G B hG hB s hcons hrows
    P.sketchProjH i = (matNormSq B⁻¹ (Aᵀ *ᵥ s i))⁻¹ • (P.S i * (P.S i)ᵀ) :=
  vecSketch_sketchProjH _ i rfl

/-- Sketch objective `sketchObj i x` for `vecSketchProblem`. -/
theorem vecSketchProblem_sketchObj (i : Fin q) (x : Fin n → ℝ) :
    (vecSketchProblem A b t G B hG hB s hcons hrows).sketchObj i x =
      (1 / 2 : ℝ) * (s i ⬝ᵥ (A *ᵥ x - b)) ^ 2 / matNormSq B⁻¹ (Aᵀ *ᵥ s i) :=
  vecSketch_sketchObj _ i rfl x

/-- Closed-form `SSDM` step for general vector sketching (eq. `(mscd)`). -/
theorem vecSketchProblem_ssdmStep (i : Fin q) (hu : Aᵀ *ᵥ s i ≠ 0) (ω γ : ℝ)
    (x xPrev : Fin n → ℝ) :
    (vecSketchProblem A b t G B hG hB s hcons hrows).ssdmStep ω γ i x xPrev =
      x - (ω * (s i ⬝ᵥ (A *ᵥ x - b)) / matNormSq G⁻¹ (Aᵀ *ᵥ s i)) • (G⁻¹ *ᵥ (Aᵀ *ᵥ s i)) +
        γ • (x - xPrev) :=
  vecSketch_ssdmStep _ i rfl hu ω γ x xPrev

/-- Exact eigenvalues `mu1PosOf` and `mu2Of` for `vecSketchProblem` when `Aᵀ *ᵥ s i ≠ 0`. -/
theorem vecSketchProblem_mu1PosOf_mu2Of (i : Fin q) (hu : Aᵀ *ᵥ s i ≠ 0) :
    let P := vecSketchProblem A b t G B hG hB s hcons hrows
    P.mu1PosOf i = matNormSq G⁻¹ (Aᵀ *ᵥ s i) / matNormSq B⁻¹ (Aᵀ *ᵥ s i) ∧
      P.mu2Of i = matNormSq G⁻¹ (Aᵀ *ᵥ s i) / matNormSq B⁻¹ (Aᵀ *ᵥ s i) :=
  vecSketch_mu1PosOf_mu2Of _ i rfl hu

end

/-- Eigenvector identity for `matrixHalf A`: `matrixHalf A *ᵥ u_i = Real.sqrt (λ_i) • u_i`. -/
theorem matrixHalf_mulVec_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (i : Fin n) :
    let ev := hA.isHermitian.eigenvalues i
    let ui := (hA.isHermitian.eigenvectorBasis i).ofLp
    matrixHalf A *ᵥ ui = Real.sqrt ev • ui := by
  intro ev ui; have hev_pos := hA.eigenvalues_pos i
  have hM_pd := (posDef_matrixHalf hA).add (Matrix.PosDef.one.smul (Real.sqrt_pos.mpr hev_pos))
  have h1 : (matrixHalf A + Real.sqrt ev • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (matrixHalf A - Real.sqrt ev • (1 : Matrix (Fin n) (Fin n) ℝ)) = A - ev • 1 := by
    calc (matrixHalf A + Real.sqrt ev • 1) * (matrixHalf A - Real.sqrt ev • 1)
        = matrixHalf A * matrixHalf A - matrixHalf A * (Real.sqrt ev • 1) +
            ((Real.sqrt ev • 1) * matrixHalf A - (Real.sqrt ev • 1) * (Real.sqrt ev • 1)) := by
          rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul]; abel
      _ = (A - Real.sqrt ev • matrixHalf A) + (Real.sqrt ev • matrixHalf A - ev • 1) := by
          rw [matrixHalf_mul_self hA.posSemidef, Matrix.mul_smul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
            smul_smul, Real.mul_self_sqrt hev_pos.le]
      _ = A - ev • 1 := by abel
  have hMw : (matrixHalf A + Real.sqrt ev • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
      (matrixHalf A *ᵥ ui - Real.sqrt ev • ui) = 0 := by
    rw [show matrixHalf A *ᵥ ui - Real.sqrt ev • ui =
        (matrixHalf A - Real.sqrt ev • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ui by
          simp [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec],
      mulVec_mulVec, h1, Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec,
      hA.isHermitian.mulVec_eigenvectorBasis i, sub_self]
  by_contra hne
  have hpos := hM_pd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [hMw, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

/-- Eigenvector identity for `matrixInvHalf A`:
`matrixInvHalf A *ᵥ u_i = (Real.sqrt (λ_i))⁻¹ • u_i`. -/
theorem matrixInvHalf_mulVec_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (i : Fin n) :
    let ev := hA.isHermitian.eigenvalues i
    let ui := (hA.isHermitian.eigenvectorBasis i).ofLp
    matrixInvHalf A *ᵥ ui = (Real.sqrt ev)⁻¹ • ui := by
  intro ev ui; have hsqrt_ne : Real.sqrt ev ≠ 0 := (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
  have hmul := congrArg (matrixInvHalf A *ᵥ ·) (matrixHalf_mulVec_eigenvector hA i)
  dsimp only at hmul
  rw [mulVec_mulVec, matrixInvHalf_mul_matrixHalf hA, one_mulVec, Matrix.mulVec_smul] at hmul
  simpa [ev, ui, smul_smul, hsqrt_ne] using (congrArg ((Real.sqrt ev)⁻¹ • ·) hmul).symm

/-- Stochastic Spectral Descent specialization `spectralProblem` (`G = B = A ≻ 0`, `S_i = u_i`). -/
noncomputable def spectralProblem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b t : Fin n → ℝ) : SketchProblem n n 1 n where
  A := A; b := b; t := t; G := A; B := A
  S := fun i ↦ Matrix.of fun r _ ↦ (hA.isHermitian.eigenvectorBasis i).ofLp r
  G_posDef := hA; B_posDef := hA
  consistent := ⟨A⁻¹ *ᵥ b, by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),
      one_mulVec]⟩
  no_zero_rows := fun r hr ↦ by
    have hpos := hA.dotProduct_mulVec_pos (pi_single_one_ne_zero r)
    have h0 : A r r = 0 := by simpa [Matrix.row_apply] using congrFun hr r
    have hdot : Pi.single r (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single r 1) = A r r := by
      simp [dotProduct, mulVec, Pi.single_apply]
    simp only [star_trivial] at hpos; linarith

private theorem spectral_AT_mulVec_u {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (i : Fin n) : Aᵀ *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp =
      hA.isHermitian.eigenvalues i • (hA.isHermitian.eigenvectorBasis i).ofLp := by
  rw [hA.isHermitian.isSymm.eq, hA.isHermitian.mulVec_eigenvectorBasis i]

private theorem spectral_Ainv_mulVec_u {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (i : Fin n) : A⁻¹ *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp =
      (hA.isHermitian.eigenvalues i)⁻¹ • (hA.isHermitian.eigenvectorBasis i).ofLp := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hev : hA.isHermitian.eigenvalues i ≠ 0 := (hA.eigenvalues_pos i).ne'
  have h1 := congrArg (A⁻¹ *ᵥ ·) (hA.isHermitian.mulVec_eigenvectorBasis i)
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, one_mulVec, Matrix.mulVec_smul] at h1
  simpa [smul_smul, hev] using (congrArg ((hA.isHermitian.eigenvalues i)⁻¹ • ·) h1).symm

private theorem spectral_matNormSq_Ainv_u {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (i : Fin n) :
    matNormSq A⁻¹ (hA.isHermitian.eigenvectorBasis i).ofLp = (hA.isHermitian.eigenvalues i)⁻¹ := by
  rw [matNormSq_def, spectral_Ainv_mulVec_u hA i, dotProduct_smul, smul_eq_mul,
    eigbasis_dot_self hA.isHermitian i, mul_one]

section
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b t : Fin n → ℝ)

/-- Definitional field characterization of `spectralProblem`. -/
theorem spectralProblem_def :
    (spectralProblem hA b t).A = A ∧ (spectralProblem hA b t).b = b ∧
      (spectralProblem hA b t).t = t ∧ (spectralProblem hA b t).G = A ∧
      (spectralProblem hA b t).B = A ∧
      (spectralProblem hA b t).S =
        fun i ↦ Matrix.of fun r _ ↦ (hA.isHermitian.eigenvectorBasis i).ofLp r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem spectral_A : (spectralProblem hA b t).A = A := rfl
private theorem spectral_b : (spectralProblem hA b t).b = b := rfl
private theorem spectral_G : (spectralProblem hA b t).G = A := rfl
private theorem spectral_B : (spectralProblem hA b t).B = A := rfl
private theorem spectral_S (i : Fin n) :
    (spectralProblem hA b t).S i = colVec (hA.isHermitian.eigenvectorBasis i).ofLp := rfl

/-- Sketch projection matrix for `spectralProblem`: `sketchProjH i = λ_i⁻¹ • (S_i * (S_i)ᵀ)`. -/
theorem spectralProblem_sketchProjH (i : Fin n) :
    let P := spectralProblem hA b t
    P.sketchProjH i = (hA.isHermitian.eigenvalues i)⁻¹ • (P.S i * (P.S i)ᵀ) := by
  intro P; have hev : hA.isHermitian.eigenvalues i ≠ 0 := (hA.eigenvalues_pos i).ne'
  rw [vecSketch_sketchProjH P i rfl, spectral_B, spectral_A, spectral_AT_mulVec_u hA i,
    matNormSq_smul, spectral_matNormSq_Ainv_u hA i,
    show ((hA.isHermitian.eigenvalues i) ^ 2 * (hA.isHermitian.eigenvalues i)⁻¹)⁻¹ =
      (hA.isHermitian.eigenvalues i)⁻¹ by field_simp [hev], ← spectral_S]

/-- Sketch Gram matrix for `spectralProblem`: `sketchZ i = λ_i • (S_i * (S_i)ᵀ)`. -/
theorem spectralProblem_sketchZ (i : Fin n) :
    let P := spectralProblem hA b t
    P.sketchZ i = hA.isHermitian.eigenvalues i • (P.S i * (P.S i)ᵀ) := by
  intro P; have hev : hA.isHermitian.eigenvalues i ≠ 0 := (hA.eigenvalues_pos i).ne'
  rw [vecSketch_sketchZ P i rfl, spectral_B, spectral_A, spectral_AT_mulVec_u hA i,
    matNormSq_smul, spectral_matNormSq_Ainv_u hA i,
    show colVec (hA.isHermitian.eigenvalues i • (hA.isHermitian.eigenvectorBasis i).ofLp) =
      hA.isHermitian.eigenvalues i • P.S i from rfl,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    show ((hA.isHermitian.eigenvalues i) ^ 2 * (hA.isHermitian.eigenvalues i)⁻¹)⁻¹ *
      hA.isHermitian.eigenvalues i * hA.isHermitian.eigenvalues i =
      hA.isHermitian.eigenvalues i by field_simp [hev]]

/-- Symmetrized operator for `spectralProblem`: `sketchT i = S_i * (S_i)ᵀ`. -/
theorem spectralProblem_sketchT (i : Fin n) :
    let P := spectralProblem hA b t
    P.sketchT i = P.S i * (P.S i)ᵀ := by
  intro P; have hev_pos := hA.eigenvalues_pos i
  have hsq : Real.sqrt (hA.isHermitian.eigenvalues i) *
      Real.sqrt (hA.isHermitian.eigenvalues i) = hA.isHermitian.eigenvalues i :=
    Real.mul_self_sqrt hev_pos.le
  rw [vecSketch_sketchT P i rfl, spectral_G, spectral_B, spectral_A, spectral_AT_mulVec_u hA i,
    matNormSq_smul, spectral_matNormSq_Ainv_u hA i, Matrix.mulVec_smul,
    matrixInvHalf_mulVec_eigenvector hA i, smul_smul,
    show colVec ((hA.isHermitian.eigenvalues i *
        (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹) •
        (hA.isHermitian.eigenvectorBasis i).ofLp) =
      (hA.isHermitian.eigenvalues i * (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹) • P.S i
      from rfl,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    show ((hA.isHermitian.eigenvalues i) ^ 2 * (hA.isHermitian.eigenvalues i)⁻¹)⁻¹ *
        (hA.isHermitian.eigenvalues i * (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹) *
        (hA.isHermitian.eigenvalues i * (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹) = 1 by
      calc _ = (hA.isHermitian.eigenvalues i)⁻¹ *
            (hA.isHermitian.eigenvalues i * hA.isHermitian.eigenvalues i) *
            (Real.sqrt (hA.isHermitian.eigenvalues i) *
              Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ := by
              rw [mul_inv]; field_simp [hev_pos.ne']
        _ = 1 := by rw [hsq]; field_simp [hev_pos.ne'], one_smul]

/-- Parseval resolution of the identity: `totalT = 1` for `spectralProblem`. -/
theorem spectralProblem_totalT : (spectralProblem hA b t).totalT = 1 := by
  let P := spectralProblem hA b t; rw [SketchProblem.totalT_def]
  apply Matrix.ext_of_mulVec_single; intro j; rw [Matrix.sum_mulVec, one_mulVec]
  have hsum := congrArg WithLp.ofLp
    (hA.isHermitian.eigenvectorBasis.sum_repr' (WithLp.toLp 2 (Pi.single j (1 : ℝ))))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hsum
  calc ∑ i : Fin n, P.sketchT i *ᵥ Pi.single j 1
      = ∑ i : Fin n, ((hA.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ Pi.single j (1 : ℝ)) •
          (hA.isHermitian.eigenvectorBasis i).ofLp := Finset.sum_congr rfl fun i _ ↦ by
        rw [spectralProblem_sketchT, spectral_S, colVec_mul_transpose_mulVec]
    _ = Pi.single j 1 := by
        ext r
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using congrFun hsum r

/-- `spectralProblem` satisfies `Exactness`. -/
theorem spectralProblem_exactness : (spectralProblem hA b t).Exactness := by
  let P := spectralProblem hA b t
  have hsum : A * P.sumH = 1 := by
    rw [SketchProblem.sumH_def, Matrix.mul_sum]
    calc ∑ i : Fin n, A * P.sketchProjH i
        = ∑ i : Fin n, P.sketchT i := Finset.sum_congr rfl fun i _ ↦ by
          have hS : P.S i = colVec (hA.isHermitian.eigenvectorBasis i).ofLp := rfl
          rw [spectralProblem_sketchProjH, spectralProblem_sketchT, hS, Matrix.mul_smul,
            ← Matrix.mul_assoc, colVec_mulVec, hA.isHermitian.mulVec_eigenvectorBasis i,
            show colVec (hA.isHermitian.eigenvalues i •
              (hA.isHermitian.eigenvectorBasis i).ofLp) =
              hA.isHermitian.eigenvalues i • colVec (hA.isHermitian.eigenvectorBasis i).ofLp
              from rfl,
            Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (hA.eigenvalues_pos i).ne', one_smul]
      _ = 1 := by rw [← SketchProblem.totalT_def, spectralProblem_totalT]
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hPinv : P.sumH = A⁻¹ := by
    calc P.sumH = (A⁻¹ * A) * P.sumH := by rw [Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul]
      _ = A⁻¹ := by rw [Matrix.mul_assoc, hsum, Matrix.mul_one]
  exact Or.inl (hPinv ▸ hA.inv)

/-- Spectral extremes of `totalT = 1` for `spectralProblem`: both equal `1`. -/
theorem spectralProblem_totalT_eigs [NeZero n] :
    let P := spectralProblem hA b t
    minPosEigenvalue P.totalT = 1 ∧ maxEigenvalueReal P.totalT = 1 := by
  intro P; have h1 := spectralProblem_totalT hA b t
  have hne : (1 : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 (0 : Fin n)) (0 : Fin n); simp at this
  exact idempotent_posSemidef_eigs P.posSemidef_totalT (by rw [h1, Matrix.one_mul]) (h1 ▸ hne)

/-- Projection constants `globalMu1Pos = 1` and `globalMu2 = 1` for `spectralProblem`. -/
theorem spectralProblem_globalMu [NeZero n] :
    let P := spectralProblem hA b t
    P.globalMu1Pos = 1 ∧ P.globalMu2 = 1 := by
  intro P; refine globalMu_eq_one_of_G_eq_B P rfl fun i h0 ↦ ?_
  have hu : (hA.isHermitian.eigenvectorBasis i).ofLp ≠ 0 := fun hz ↦ by
    have h1 := eigbasis_dot_self hA.isHermitian i; simp [hz] at h1
  have hpos := Matrix.PosDef.one.dotProduct_mulVec_pos hu
  have hdot : (hA.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
      ((P.sketchT i) *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp) = 0 := by simp [h0]
  rw [spectralProblem_sketchT, spectral_S, colVec_mul_transpose_mulVec,
    eigbasis_dot_self hA.isHermitian i, one_smul] at hdot
  simp only [one_mulVec, star_trivial] at hpos; linarith

/-- Sketch objective for `spectralProblem`. -/
theorem spectralProblem_sketchObj (i : Fin n) (x : Fin n → ℝ) :
    let ev := hA.isHermitian.eigenvalues i
    let ui := (hA.isHermitian.eigenvectorBasis i).ofLp
    (spectralProblem hA b t).sketchObj i x = (1 / 2 : ℝ) * (ev * (ui ⬝ᵥ x) - ui ⬝ᵥ b) ^ 2 / ev := by
  dsimp only; have hev : hA.isHermitian.eigenvalues i ≠ 0 := (hA.eigenvalues_pos i).ne'
  rw [vecSketch_sketchObj _ i rfl, spectral_B, spectral_A, spectral_b, spectral_AT_mulVec_u hA i,
    matNormSq_smul, spectral_matNormSq_Ainv_u hA i, dotProduct_sub, dotProduct_comm _ (A *ᵥ x),
    ← dotProduct_transpose_mulVec, spectral_AT_mulVec_u hA i, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x]
  field_simp [hev]

/-- `SSDM` step formula for `spectralProblem` matching `G⁻¹ u_i / (λ_i ‖u_i‖_{G⁻¹}^2)`. -/
theorem spectralProblem_ssdmStep (ω γ : ℝ) (i : Fin n) (x xPrev : Fin n → ℝ) :
    let P := spectralProblem hA b t
    let ev := hA.isHermitian.eigenvalues i
    let ui := (hA.isHermitian.eigenvectorBasis i).ofLp
    P.ssdmStep ω γ i x xPrev =
      x - (ω * (ev * (ui ⬝ᵥ x) - ui ⬝ᵥ b) / (ev * matNormSq P.G⁻¹ ui)) • (P.G⁻¹ *ᵥ ui) +
        γ • (x - xPrev) := by
  dsimp only; have hev : hA.isHermitian.eigenvalues i ≠ 0 := (hA.eigenvalues_pos i).ne'
  have hu : (spectralProblem hA b t).Aᵀ *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp ≠ 0 :=
    fun hz ↦ by
      rw [spectral_A, spectral_AT_mulVec_u hA i] at hz
      have h2 := congrArg (· ⬝ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp) hz
      simp only [smul_dotProduct, smul_eq_mul, eigbasis_dot_self hA.isHermitian i, mul_one,
        zero_dotProduct] at h2
      exact hev h2
  have hnorm_ne : matNormSq A⁻¹ (hA.isHermitian.eigenvectorBasis i).ofLp ≠ 0 := by
    rw [spectral_matNormSq_Ainv_u hA i]; exact inv_ne_zero hev
  rw [vecSketch_ssdmStep _ i rfl hu, spectral_A, spectral_b, spectral_G, spectral_AT_mulVec_u hA i,
    matNormSq_smul, Matrix.mulVec_smul, smul_smul, dotProduct_sub, dotProduct_comm _ (A *ᵥ x),
    ← dotProduct_transpose_mulVec, spectral_AT_mulVec_u hA i, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x,
    show ω * (hA.isHermitian.eigenvalues i * ((hA.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ x) -
          (hA.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ b) /
        (hA.isHermitian.eigenvalues i ^ 2 *
          matNormSq A⁻¹ (hA.isHermitian.eigenvectorBasis i).ofLp) *
        hA.isHermitian.eigenvalues i =
      ω * (hA.isHermitian.eigenvalues i * ((hA.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ x) -
          (hA.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ b) /
        (hA.isHermitian.eigenvalues i *
          matNormSq A⁻¹ (hA.isHermitian.eigenvectorBasis i).ofLp) by field_simp [hev, hnorm_ne]]

/-- Simplified `SSDM` step formula for `spectralProblem` (eq. `(803)`). -/
theorem spectralProblem_ssdmStep_unit (ω γ : ℝ) (i : Fin n) (x xPrev : Fin n → ℝ) :
    let ev := hA.isHermitian.eigenvalues i
    let ui := (hA.isHermitian.eigenvectorBasis i).ofLp
    (spectralProblem hA b t).ssdmStep ω γ i x xPrev =
      x - (ω * (ui ⬝ᵥ x - (ui ⬝ᵥ b) / ev)) • ui + γ • (x - xPrev) := by
  dsimp only; have hev : hA.isHermitian.eigenvalues i ≠ 0 := (hA.eigenvalues_pos i).ne'
  rw [spectralProblem_ssdmStep, spectral_G, spectral_matNormSq_Ainv_u hA i,
    spectral_Ainv_mulVec_u hA i, mul_inv_cancel₀ hev, div_one, smul_smul]
  congr 2; congr 1; field_simp [hev]

private theorem spectral_aux :
    let P := spectralProblem hA b t
    P.A *ᵥ (A⁻¹ *ᵥ b) = P.b ∧ (∀ i : Fin n, P.sketchT i ≠ 0) ∧
      (∀ v : Fin n → ℝ, v ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  refine ⟨by rw [spectral_A, spectral_b, mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, one_mulVec],
    fun i h0 ↦ ?_, fun v ↦ ⟨v, by rw [mulVecLin_apply, spectral_G, spectral_A,
      hA.isHermitian.isSymm.eq, Matrix.nonsing_inv_mul A hAdet, one_mulVec]⟩⟩
  have hdot := congrArg ((hA.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ ·)
    (congrArg (· *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp) h0)
  rw [spectralProblem_sketchT, spectral_S, colVec_mul_transpose_mulVec,
    eigbasis_dot_self hA.isHermitian i, one_smul, eigbasis_dot_self hA.isHermitian i,
    zero_mulVec, dotProduct_zero] at hdot
  norm_num at hdot

/-- Exact `GS` spectral constants `λ_1^+ = 1 / qBar` (uniform `1 / n`) and `λ_2 = τ / n`
(eq. `(807)`). -/
theorem spectralProblem_gs_spectral_bounds [NeZero n] {τ : ℕ} (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ n)
    (x : Fin n → ℝ) :
    let P := spectralProblem hA b t; let xStar := A⁻¹ *ᵥ b; let r := P.errTransform x xStar
    (1 / (P.qBar τ x : ℝ)) * (r ⬝ᵥ r) ≤ 2 * P.gsObj τ hτ_pos hτ_le x ∧
    (1 / (n : ℝ)) * (r ⬝ᵥ r) ≤ 2 * P.gsObj τ hτ_pos hτ_le x ∧
    2 * P.gsObj τ hτ_pos hτ_le x ≤ ((τ : ℝ) / (n : ℝ)) * (r ⬝ᵥ r) := by
  intro P xStar r; obtain ⟨hxStar, _, htop⟩ := spectral_aux hA b t
  have hgs := P.gsObj_spectral_bounds (spectralProblem_exactness hA b t) τ hτ_pos hτ_le
    hxStar (x := x) (htop _) (htop _)
  have hgsu := P.gsObj_uniform_spectral_bounds (spectralProblem_exactness hA b t) τ hτ_pos hτ_le
    hxStar (x := x) (htop _) (htop _)
  have heig := spectralProblem_totalT_eigs hA b t; have hμ := spectralProblem_globalMu hA b t
  rw [heig.1, heig.2, hμ.2, mul_one] at hgs hgsu
  rw [min_eq_right ((div_le_one (Nat.cast_pos.mpr (NeZero.pos n))).mpr
    (Nat.cast_le.mpr hτ_le))] at hgs
  exact ⟨hgs.1, hgsu.1, hgs.2⟩

/-- End-to-end `L^2` contraction for `spectralProblem` under `GS`. -/
theorem spectralProblem_gs_ssd_l2_contraction [NeZero n] {τ : ℕ} (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ n)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (x₀ : Fin n → ℝ) (k : ℕ) :
    let P := spectralProblem hA b t; let xStar := A⁻¹ *ᵥ b
    ∫ x, matNormSq A (x k - xStar)
        ∂(P.ssdTrajLaw ω x₀ (P.gsRule τ hτ_pos hτ_le) (P.measurable_gsRule τ hτ_pos hτ_le)) ≤
      (1 - (2 * ω - ω ^ 2) / (n : ℝ)) ^ k * matNormSq A (x₀ - xStar) := by
  intro P xStar; obtain ⟨hxStar, hTne, htop⟩ := spectral_aux hA b t
  have hG : P.G = A := rfl
  have hspec : ∀ x : Fin n → ℝ, x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin →
      (1 / (n : ℝ)) * matNormSq P.G (x - xStar) ≤
        2 * P.expectedObj (fun i ↦ (P.gsRule τ hτ_pos hτ_le x i).toReal) x := fun x _ ↦ by
    have hbd := (spectralProblem_gs_spectral_bounds hA b t hτ_pos hτ_le x).2.1
    rw [SketchProblem.errTransform_def, spectral_G, matNormSq_matrixHalf_eq hA.posSemidef] at hbd
    rw [hG, expectedObj_gsRule_eq]; exact hbd
  simpa only [mul_one_div, hG] using P.ssd_l2_contraction_of_G_eq_B rfl ⟨0, hTne 0⟩ hω0 hω2
    (by positivity : 0 ≤ (1 : ℝ) / (n : ℝ)) x₀ (P.gsRule τ hτ_pos hτ_le)
    (P.measurable_gsRule τ hτ_pos hτ_le) hxStar
    (Inv := fun x ↦ x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) (htop _)
    (fun _ i hx ↦ ssdStep_mem_range P ω i hx) hspec k

/-- End-to-end Cesàro `O(1/k)` convergence for `spectralProblem` under `GS`. -/
theorem spectralProblem_gs_ssdm_cesaro_convergence [NeZero n] {τ : ℕ} (hτ_pos : 1 ≤ τ)
    (hτ_le : τ ≤ n) (x₀ : Fin n → ℝ) {ω γ : ℝ} (hω0 : 0 < ω) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstab : ω + 2 * γ < 2) {k : ℕ} (hk : 1 ≤ k) :
    let P := spectralProblem hA b t; let xStar := A⁻¹ *ᵥ b
    let rule := P.gsRule τ hτ_pos hτ_le
    ∫ z, P.gsObj τ hτ_pos hτ_le (ssdmCesaroAvg z k)
        ∂(P.ssdmTrajLaw ω γ x₀ rule (P.measurable_gsRule τ hτ_pos hτ_le)) ≤
      ((1 - γ) ^ 2 * matNormSq A (x₀ - xStar) + 2 * γ * ω * P.gsObj τ hτ_pos hτ_le x₀) /
        (2 * ω * (k : ℝ) * (2 - 2 * γ - ω)) := by
  intro P xStar rule; obtain ⟨hxStar, hTne, _⟩ := spectral_aux hA b t
  have hG : P.G = A := rfl
  have hrule_eq : P.ruleObj rule = P.gsObj τ hτ_pos hτ_le := ruleObj_gsRule_eq P τ hτ_pos hτ_le
  have hconv : ConvexOn ℝ Set.univ (P.ruleObj rule) := by
    rw [hrule_eq]; exact P.convexOn_gsObj τ hτ_pos hτ_le
  simpa only [hrule_eq, hG] using
    ssdm_cesaro_convergence_of_G_eq_B P rfl hTne hxStar rule (P.measurable_gsRule τ hτ_pos hτ_le)
      (gsRule_isVariationalMaxRule P τ hτ_pos hτ_le) hconv x₀ hω0 hγ0 hγ1 hstab hk

end
end SpectralDescent

section MSCD

/-- Positive-definite coordinate descent specialization (`CD-PD`) with `B = A ≻ 0`, `S_i = e_i`. -/
def cdPdProblem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    SketchProblem n n 1 n where
  A := A; b := b; t := t; G := G; B := A; S := fun i ↦ Matrix.of fun r _ ↦ if r = i then 1 else 0
  G_posDef := hG; B_posDef := hA
  consistent := ⟨A⁻¹ *ᵥ b, by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),
      one_mulVec]⟩
  no_zero_rows := fun r hr ↦ by
    have hpos := hA.dotProduct_mulVec_pos (pi_single_one_ne_zero r)
    have hdot : Pi.single r (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single r 1) = A r r := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have h0 : A r r = 0 := by simpa [Matrix.row_apply] using congrFun hr r
    simp only [star_trivial] at hpos; linarith

private theorem cdPd_AT_single {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    Aᵀ *ᵥ Pi.single i (1 : ℝ) = A *ᵥ Pi.single i (1 : ℝ) := by rw [hA.isHermitian.isSymm.eq]

private theorem cdPd_matNormSq_Ainv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (i : Fin n) : matNormSq A⁻¹ (A *ᵥ Pi.single i (1 : ℝ)) = A i i := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  rw [matNormSq_def, mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, one_mulVec,
    dotProduct_single_one, mulVec_single_one, Matrix.col_apply]

section
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b t : Fin n → ℝ)
  (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)

/-- Definitional field characterization of `cdPdProblem`. -/
theorem cdPdProblem_def :
    (cdPdProblem hA b t G hG).A = A ∧ (cdPdProblem hA b t G hG).b = b ∧
      (cdPdProblem hA b t G hG).t = t ∧ (cdPdProblem hA b t G hG).G = G ∧
      (cdPdProblem hA b t G hG).B = A ∧
      (cdPdProblem hA b t G hG).S = fun i ↦ Matrix.of fun r _ ↦ if r = i then 1 else 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem cdPd_A : (cdPdProblem hA b t G hG).A = A := rfl
private theorem cdPd_b : (cdPdProblem hA b t G hG).b = b := rfl
private theorem cdPd_G : (cdPdProblem hA b t G hG).G = G := rfl
private theorem cdPd_B : (cdPdProblem hA b t G hG).B = A := rfl
private theorem cdPd_S (i : Fin n) :
    (cdPdProblem hA b t G hG).S i = colVec (Pi.single i (1 : ℝ)) := by
  ext r c; simp [cdPdProblem, colVec, Pi.single_apply, eq_comm]

/-- Sketch projection matrix for `CD-PD`: `sketchProjH i = (A i i)⁻¹ • (S i * (S i)ᵀ)`. -/
theorem cdPdProblem_sketchProjH (i : Fin n) :
    let P := cdPdProblem hA b t G hG
    P.sketchProjH i = (A i i)⁻¹ • (P.S i * (P.S i)ᵀ) := by
  intro P; rw [vecSketch_sketchProjH P i (cdPd_S hA b t G hG i), cdPd_B, cdPd_A,
    cdPd_AT_single hA i, cdPd_matNormSq_Ainv hA i, ← cdPd_S hA b t G hG i]

/-- Sketch objective for `CD-PD`: `sketchObj i x = (1 / 2) * (A.row i ⬝ᵥ x - b i)^2 / A i i`. -/
theorem cdPdProblem_sketchObj (i : Fin n) (x : Fin n → ℝ) :
    (cdPdProblem hA b t G hG).sketchObj i x = (1 / 2 : ℝ) * (A.row i ⬝ᵥ x - b i) ^ 2 / A i i := by
  rw [vecSketch_sketchObj _ i (cdPd_S hA b t G hG i), cdPd_B, cdPd_A, cdPd_b, cdPd_AT_single hA i,
    cdPd_matNormSq_Ainv hA i, dotProduct_comm (Pi.single i 1), dotProduct_single_one]
  simp [mulVec, dotProduct, Matrix.row_apply]

/-- Closed-form `SSDM` step for `CD-PD` (eq. `(mrcd1)`). -/
theorem cdPdProblem_ssdmStep (ω γ : ℝ) (i : Fin n) (x xPrev : Fin n → ℝ) :
    (cdPdProblem hA b t G hG).ssdmStep ω γ i x xPrev =
      x - (ω * (A.row i ⬝ᵥ x - b i) / matNormSq G⁻¹ (A *ᵥ Pi.single i 1)) •
          (G⁻¹ *ᵥ (A *ᵥ Pi.single i 1)) + γ • (x - xPrev) := by
  have hu : Aᵀ *ᵥ Pi.single i (1 : ℝ) ≠ 0 := fun h0 ↦ by
    have hpos := hA.dotProduct_mulVec_pos (pi_single_one_ne_zero i)
    rw [cdPd_AT_single hA i] at h0; simp [h0] at hpos
  rw [vecSketch_ssdmStep _ i (cdPd_S hA b t G hG i) hu, cdPd_A, cdPd_b, cdPd_G,
    cdPd_AT_single hA i, dotProduct_comm (Pi.single i 1), dotProduct_single_one]
  simp [mulVec, dotProduct, Matrix.row_apply]

/-- `CD-PD` satisfies `Exactness` via positive definiteness of `sumH`. -/
theorem cdPdProblem_exactness : (cdPdProblem hA b t G hG).Exactness := by
  refine Or.inl ?_
  rw [rankOne_sumH_diag _ (fun i ↦ (A i i)⁻¹) fun i ↦ by rw [cdPdProblem_sketchProjH, cdPd_S]]
  exact Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (by
    simpa [dotProduct, mulVec, Pi.single_apply] using
      hA.dotProduct_mulVec_pos (pi_single_one_ne_zero i))

/-- Under `∀ i, A i i = 1`, `CD-PD` satisfies `totalT = G^{-1/2} A^2 G^{-1/2}`. -/
theorem cdPdProblem_totalT_of_diag_one (hdiag : ∀ i, A i i = 1) :
    (cdPdProblem hA b t G hG).totalT = matrixInvHalf G * (A * A) * matrixInvHalf G := by
  have hsum : (cdPdProblem hA b t G hG).sumH = 1 := by
    rw [rankOne_sumH_diag _ (fun i ↦ (A i i)⁻¹) fun i ↦ by rw [cdPdProblem_sketchProjH, cdPd_S]]
    ext r c; simp [hdiag, Matrix.diagonal_one]
  rw [SketchProblem.totalT_eq_sandwich, hsum, cdPd_G, cdPd_A, Matrix.mul_one,
    hA.isHermitian.isSymm.eq]

/-- Under `∀ i, A i i = 1`, `CD-PD` has `globalMu2 = sup_i matNormSq G⁻¹ (A *ᵥ e_i)`. -/
theorem cdPdProblem_globalMu2_of_diag_one [NeZero n] (hdiag : ∀ i, A i i = 1) :
    (cdPdProblem hA b t G hG).globalMu2 =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ matNormSq G⁻¹ (A *ᵥ Pi.single i 1)) := by
  let P := cdPdProblem hA b t G hG
  have hmu : ∀ i : Fin n, P.mu2Of i = matNormSq G⁻¹ (A *ᵥ Pi.single i 1) := fun i ↦ by
    have hu : P.Aᵀ *ᵥ Pi.single i (1 : ℝ) ≠ 0 := fun h0 ↦ by
      have hpos := hA.dotProduct_mulVec_pos (pi_single_one_ne_zero i)
      rw [cdPd_A, cdPd_AT_single hA i] at h0; simp [h0] at hpos
    have hm := (vecSketch_mu1PosOf_mu2Of P i (cdPd_S hA b t G hG i) hu).2
    rwa [cdPd_G, cdPd_B, cdPd_A, cdPd_AT_single hA i, cdPd_matNormSq_Ainv hA i, hdiag i,
      div_one] at hm
  rw [SketchProblem.globalMu2_def, dite_eq_left (NeZero.pos n)]
  exact congrArg (Finset.sup' Finset.univ Finset.univ_nonempty) (funext hmu)

end

/-- Least-squares coordinate descent specialization (`CD-LS`) with `B = Aᵀ * A ≻ 0`,
`S_i = A * e_i`. -/
def cdLsProblem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (t : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (hATA : (Aᵀ * A).PosDef)
    (hcons : ∃ x, A *ᵥ x = b) (hrows : ∀ r, A.row r ≠ 0) : SketchProblem m n 1 n where
  A := A; b := b; t := t; G := G; B := Aᵀ * A; S := fun i ↦ Matrix.of fun r _ ↦ A r i
  G_posDef := hG; B_posDef := hATA; consistent := hcons; no_zero_rows := hrows

/-- Under `(Aᵀ * A).PosDef`, every `A.col i` and `Aᵀ *ᵥ A.col i` is nonzero and
`0 < A.col i ⬝ᵥ A.col i`. -/
theorem cdLsProblem_col_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hATA : (Aᵀ * A).PosDef)
    (i : Fin n) : A.col i ≠ 0 ∧ 0 < A.col i ⬝ᵥ A.col i ∧ Aᵀ *ᵥ A.col i ≠ 0 := by
  have hpos := hATA.dotProduct_mulVec_pos (pi_single_one_ne_zero i)
  have hdot : Pi.single i (1 : ℝ) ⬝ᵥ ((Aᵀ * A) *ᵥ Pi.single i 1) = A.col i ⬝ᵥ A.col i := by
    rw [← mulVec_mulVec, mulVec_single_one, dotProduct_transpose_mulVec, mulVec_single_one]
  have hpos' : 0 < A.col i ⬝ᵥ A.col i := by rw [← hdot]; simpa only [star_trivial] using hpos
  refine ⟨fun h0 ↦ hpos'.ne' (by simp [h0]), hpos', fun h0 ↦ ?_⟩
  have hzero : A.col i ⬝ᵥ A.col i = 0 := by
    nth_rw 1 [← mulVec_single_one A i]; rw [← dotProduct_transpose_mulVec, h0, dotProduct_zero]
  linarith

private theorem cdLs_matNormSq_ATAinv {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hATA : (Aᵀ * A).PosDef) (i : Fin n) :
    matNormSq (Aᵀ * A)⁻¹ (Aᵀ *ᵥ A.col i) = A.col i ⬝ᵥ A.col i := by
  have hdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hATA.isUnit
  have hmul : Aᵀ *ᵥ A.col i = (Aᵀ * A) *ᵥ Pi.single i (1 : ℝ) := by
    rw [← mulVec_single_one A i, mulVec_mulVec]
  rw [matNormSq_def, hmul, mulVec_mulVec, Matrix.nonsing_inv_mul (Aᵀ * A) hdet, one_mulVec, ← hmul,
    dotProduct_comm, dotProduct_mulVec, vecMul_transpose, mulVec_single_one]

section
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (t : Fin n → ℝ)
  (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (hATA : (Aᵀ * A).PosDef)
  (hcons : ∃ x, A *ᵥ x = b) (hrows : ∀ r, A.row r ≠ 0)

/-- Definitional field characterization of `cdLsProblem`. -/
theorem cdLsProblem_def :
    (cdLsProblem A b t G hG hATA hcons hrows).A = A ∧
      (cdLsProblem A b t G hG hATA hcons hrows).b = b ∧
      (cdLsProblem A b t G hG hATA hcons hrows).t = t ∧
      (cdLsProblem A b t G hG hATA hcons hrows).G = G ∧
      (cdLsProblem A b t G hG hATA hcons hrows).B = Aᵀ * A ∧
      (cdLsProblem A b t G hG hATA hcons hrows).S = fun i ↦ Matrix.of fun r _ ↦ A r i :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem cdLs_A : (cdLsProblem A b t G hG hATA hcons hrows).A = A := rfl
private theorem cdLs_b : (cdLsProblem A b t G hG hATA hcons hrows).b = b := rfl
private theorem cdLs_G : (cdLsProblem A b t G hG hATA hcons hrows).G = G := rfl
private theorem cdLs_B : (cdLsProblem A b t G hG hATA hcons hrows).B = Aᵀ * A := rfl
private theorem cdLs_S (i : Fin n) :
    (cdLsProblem A b t G hG hATA hcons hrows).S i = colVec (A.col i) := rfl

/-- Sketch projection matrix for `CD-LS`. -/
theorem cdLsProblem_sketchProjH (i : Fin n) :
    let P := cdLsProblem A b t G hG hATA hcons hrows
    P.sketchProjH i = (A.col i ⬝ᵥ A.col i)⁻¹ • (P.S i * (P.S i)ᵀ) := by
  intro P; rw [vecSketch_sketchProjH P i (cdLs_S A b t G hG hATA hcons hrows i), cdLs_B, cdLs_A,
    cdLs_matNormSq_ATAinv hATA i, ← cdLs_S]

/-- Sketch Gram matrix for `CD-LS`. -/
theorem cdLsProblem_sketchZ (i : Fin n) :
    let P := cdLsProblem A b t G hG hATA hcons hrows
    P.sketchZ i = (A.col i ⬝ᵥ A.col i)⁻¹ • ((Aᵀ * P.S i) * (Aᵀ * P.S i)ᵀ) := by
  intro P; rw [vecSketch_sketchZ P i (cdLs_S A b t G hG hATA hcons hrows i), cdLs_B, cdLs_A,
    cdLs_matNormSq_ATAinv hATA i,
    show colVec (Aᵀ *ᵥ A.col i) = Aᵀ * P.S i from (colVec_mulVec Aᵀ (A.col i)).symm]

/-- Sketch objective for `CD-LS`. -/
theorem cdLsProblem_sketchObj (i : Fin n) (x : Fin n → ℝ) :
    (cdLsProblem A b t G hG hATA hcons hrows).sketchObj i x =
      (1 / 2 : ℝ) * (A.col i ⬝ᵥ (A *ᵥ x - b)) ^ 2 / (A.col i ⬝ᵥ A.col i) := by
  rw [vecSketch_sketchObj _ i (cdLs_S A b t G hG hATA hcons hrows i), cdLs_B, cdLs_A, cdLs_b,
    cdLs_matNormSq_ATAinv hATA i]

/-- Closed-form `SSDM` step for `CD-LS` (eq. `(mrcd2)`). -/
theorem cdLsProblem_ssdmStep (ω γ : ℝ) (i : Fin n) (x xPrev : Fin n → ℝ) :
    (cdLsProblem A b t G hG hATA hcons hrows).ssdmStep ω γ i x xPrev =
      x - (ω * (A.col i ⬝ᵥ (A *ᵥ x - b)) / matNormSq G⁻¹ (Aᵀ *ᵥ A.col i)) •
          (G⁻¹ *ᵥ (Aᵀ *ᵥ A.col i)) + γ • (x - xPrev) :=
  vecSketch_ssdmStep _ i (cdLs_S A b t G hG hATA hcons hrows i)
    (cdLsProblem_col_ne_zero hATA i).2.2 ω γ x xPrev

private theorem cdLs_sumH_eq :
    (cdLsProblem A b t G hG hATA hcons hrows).sumH =
      A * diagonal (fun i : Fin n ↦ (A.col i ⬝ᵥ A.col i)⁻¹) * Aᵀ := by
  rw [SketchProblem.sumH_def]; ext r c
  simp only [Matrix.sum_apply, cdLsProblem_sketchProjH, cdLs_S, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, colVec, Matrix.of_apply, Fin.sum_univ_one,
    smul_eq_mul, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.col_apply]; ring

/-- `CD-LS` satisfies `Exactness` via `ker sumH ≤ ker Aᵀ`. -/
theorem cdLsProblem_exactness : (cdLsProblem A b t G hG hATA hcons hrows).Exactness := by
  refine Or.inr fun v hv ↦ ?_
  rw [LinearMap.mem_ker, mulVecLin_apply, cdLs_sumH_eq] at hv
  have hD : (diagonal (fun i : Fin n ↦ (A.col i ⬝ᵥ A.col i)⁻¹)).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (cdLsProblem_col_ne_zero hATA i).2.1
  have hquad : (Aᵀ *ᵥ v) ⬝ᵥ (diagonal (fun i : Fin n ↦ (A.col i ⬝ᵥ A.col i)⁻¹) *ᵥ (Aᵀ *ᵥ v)) =
      0 := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, hv,
      zero_dotProduct]
  by_contra hne
  have hv_ne : Aᵀ *ᵥ v ≠ 0 := by simpa only [cdLs_A, LinearMap.mem_ker, mulVecLin_apply] using hne
  have hpos := hD.dotProduct_mulVec_pos hv_ne; simp only [star_trivial] at hpos; linarith

/-- Total symmetrized operator `totalT` for `CD-LS`. -/
theorem cdLsProblem_totalT :
    (cdLsProblem A b t G hG hATA hcons hrows).totalT =
      matrixInvHalf G * (Aᵀ * A) * diagonal (fun i : Fin n ↦ (A.col i ⬝ᵥ A.col i)⁻¹) *
        (Aᵀ * A) * matrixInvHalf G := by
  rw [SketchProblem.totalT_eq_sandwich, cdLs_sumH_eq, cdLs_G, cdLs_A]; simp only [Matrix.mul_assoc]

/-- Global maximum eigenvalue `globalMu2` for `CD-LS`. -/
theorem cdLsProblem_globalMu2 [NeZero n] :
    (cdLsProblem A b t G hG hATA hcons hrows).globalMu2 =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ matNormSq G⁻¹ (Aᵀ *ᵥ A.col i) / (A.col i ⬝ᵥ A.col i)) := by
  let P := cdLsProblem A b t G hG hATA hcons hrows
  have hmu : ∀ i : Fin n, P.mu2Of i = matNormSq G⁻¹ (Aᵀ *ᵥ A.col i) / (A.col i ⬝ᵥ A.col i) :=
    fun i ↦ by
      have hm := (vecSketch_mu1PosOf_mu2Of P i (cdLs_S A b t G hG hATA hcons hrows i)
        (cdLsProblem_col_ne_zero hATA i).2.2).2
      rwa [cdLs_G, cdLs_B, cdLs_A, cdLs_matNormSq_ATAinv hATA i] at hm
  rw [SketchProblem.globalMu2_def, dite_eq_left (NeZero.pos n)]
  exact congrArg (Finset.sup' Finset.univ Finset.univ_nonempty) (funext hmu)

end
end MSCD

section GSGCSAndJointWitness

/-- Greedy Sketching (`gsRule`) satisfies cross-iterate variational maximum dominance. -/
theorem SketchProblem.isVariationalMaxRule_gsRule {m n p q : ℕ} (P : SketchProblem m n p q)
    (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) :
    P.IsVariationalMaxRule (P.gsRule τ hτ_pos hτ_le) :=
  gsRule_isVariationalMaxRule P τ hτ_pos hτ_le

private theorem gs_spectral_sandwich {m n p q : ℕ} (P : SketchProblem m n p q)
    (hEx : P.Exactness) (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) {x : Fin n → ℝ}
    (hx : x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) :
    (minPosEigenvalue P.totalT / (q : ℝ)) * matNormSq P.G (x - P.optSol) ≤
        2 * P.gsObj τ hτ_pos hτ_le x ∧
      2 * P.gsObj τ hτ_pos hτ_le x ≤
        min P.globalMu2 ((τ : ℝ) * maxEigenvalueReal P.totalT / (q : ℝ)) *
          matNormSq P.G (x - P.optSol) := by
  have hbd := P.gsObj_uniform_spectral_bounds hEx τ hτ_pos hτ_le
    P.A_mulVec_optSol hx P.optSol_sub_t_mem_range
  dsimp only at hbd
  rwa [SketchProblem.errTransform_def, matNormSq_matrixHalf_eq P.G_posDef.posSemidef] at hbd

private theorem gs_lam1_le_lam2 {m n p q : ℕ} [NeZero m] (P : SketchProblem m n p q)
    (hEx : P.Exactness) (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) :
    minPosEigenvalue P.totalT / (q : ℝ) ≤
      min P.globalMu2 ((τ : ℝ) * maxEigenvalueReal P.totalT / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (hτ_pos.trans hτ_le)
  refine le_min ?_ ?_
  · rcases (isLeast_minPosEigenvalue P.posSemidef_totalT
      (P.totalT_ne_zero_of_exactness hEx)).1 with ⟨⟨k, hk⟩, _⟩
    let v := (P.posSemidef_totalT.isHermitian.eigenvectorBasis k).ofLp
    have hvv := eigbasis_dot_self P.posSemidef_totalT.isHermitian k
    have hmin_eq : v ⬝ᵥ (P.totalT *ᵥ v) = minPosEigenvalue P.totalT := by
      rw [P.posSemidef_totalT.isHermitian.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul,
        hvv, mul_one, ← hk]
    have hsum_le : v ⬝ᵥ (P.totalT *ᵥ v) ≤ (q : ℝ) * P.globalMu2 := by
      calc v ⬝ᵥ (P.totalT *ᵥ v)
          = ∑ i : Fin q, v ⬝ᵥ (P.sketchT i *ᵥ v) := by
            rw [SketchProblem.totalT_def, Matrix.sum_mulVec, dotProduct_sum]
        _ ≤ ∑ _i : Fin q, P.globalMu2 := Finset.sum_le_sum fun i _ ↦ by
            have h1 := dotProduct_le_maxEigenvalueReal_mul (P.posSemidef_sketchT i).isHermitian v
            rw [hvv, mul_one, ← SketchProblem.mu2Of_def] at h1
            exact h1.trans (P.mu2Of_le_globalMu2 i)
        _ = (q : ℝ) * P.globalMu2 := by simp
    exact (div_le_iff₀ hq_pos).mpr (by linarith)
  · refine div_le_div_of_nonneg_right ?_ hq_pos.le
    exact (minPosEigenvalue_le_maxEigenvalueReal P.posSemidef_totalT).trans
      (le_mul_of_one_le_left (maxEigenvalueReal_nonneg_of_posSemidef P.posSemidef_totalT)
        (by exact_mod_cast hτ_pos))

/-- End-to-end `L^2` contraction for Greedy Sketching (`GS`). -/
theorem gs_ssd_l2_contraction {m n p q : ℕ} [NeZero m] (P : SketchProblem m n p q)
    (hEx : P.Exactness) (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) (k : ℕ) :
    ∫ x, matNormSq P.G (x k - P.optSol)
        ∂(P.ssdTrajLaw ω x₀ (P.gsRule τ hτ_pos hτ_le) (P.measurable_gsRule τ hτ_pos hτ_le)) ≤
      (1 - (2 * ω - ω ^ 2) * (minPosEigenvalue P.totalT / (q : ℝ)) / P.globalMu2) ^ k *
        matNormSq P.G (x₀ - P.optSol) :=
  P.ssd_l2_contraction_psd hω0 hω2 (div_nonneg minPosEigenvalue_nonneg (Nat.cast_nonneg q))
    (P.globalMu2_pos_of_exactness hEx) x₀ (P.gsRule τ hτ_pos hτ_le)
    (P.measurable_gsRule τ hτ_pos hτ_le) P.A_mulVec_optSol
    (Inv := fun x ↦ x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) hx₀
    (fun _ i hx ↦ ssdStep_mem_range P ω i hx)
    (fun _ hx ↦ by
      rw [expectedObj_gsRule_eq]; exact (gs_spectral_sandwich P hEx τ hτ_pos hτ_le hx).1) k

/-- End-to-end expected objective contraction for Greedy Sketching (`GS`). -/
theorem gs_ssd_expectedObj_contraction {m n p q : ℕ} [NeZero m] (P : SketchProblem m n p q)
    (hEx : P.Exactness) (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) (k : ℕ) :
    ∫ x, P.gsObj τ hτ_pos hτ_le (x (k + 1))
        ∂(P.ssdTrajLaw ω x₀ (P.gsRule τ hτ_pos hτ_le) (P.measurable_gsRule τ hτ_pos hτ_le)) ≤
      (min P.globalMu2 ((τ : ℝ) * maxEigenvalueReal P.totalT / (q : ℝ)) / 2) *
        (1 - (2 * ω - ω ^ 2) * (minPosEigenvalue P.totalT / (q : ℝ)) / P.globalMu2) ^ k *
        matNormSq P.G (x₀ - P.optSol) := by
  simpa only [expectedObj_gsRule_eq] using P.ssd_expectedObj_contraction_psd hω0 hω2
    (div_nonneg minPosEigenvalue_nonneg (Nat.cast_nonneg q))
    (P.globalMu2_pos_of_exactness hEx) x₀ (P.gsRule τ hτ_pos hτ_le)
    (P.measurable_gsRule τ hτ_pos hτ_le) P.A_mulVec_optSol
    (Inv := fun x ↦ x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) hx₀
    (fun _ i hx ↦ ssdStep_mem_range P ω i hx)
    (fun _ hx ↦ by
      rw [expectedObj_gsRule_eq]; exact (gs_spectral_sandwich P hEx τ hτ_pos hτ_le hx).1)
    (fun _ hx ↦ by
      rw [expectedObj_gsRule_eq]; exact (gs_spectral_sandwich P hEx τ hτ_pos hτ_le hx).2) k

/-- End-to-end Lyapunov linear convergence for Greedy Sketching with Momentum (`GS` + `SSDM`). -/
theorem gs_ssdm_lyapunov_contraction {m n p q : ℕ} [NeZero m] (P : SketchProblem m n p q)
    (hEx : P.Exactness) (hμ1 : 0 < P.globalMu1Pos) (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin)
    {ω γ ζ ξ : ℝ} (hω0 : 0 < ω) (hξ0 : 0 ≤ ξ)
    (hξ_lt : ξ < ζ * P.globalMu1Pos / P.globalMu2) (hγ_ge : max ξ (ζ - 2 + ω) ≤ γ)
    (hphi : P.ssdmPhi1 ω γ ζ (minPosEigenvalue P.totalT / (q : ℝ)) +
      P.ssdmPhi2 ω γ ξ (min P.globalMu2 ((τ : ℝ) * maxEigenvalueReal P.totalT / (q : ℝ))) < 1) :
    let lam1 := minPosEigenvalue P.totalT / (q : ℝ)
    let lam2 := min P.globalMu2 ((τ : ℝ) * maxEigenvalueReal P.totalT / (q : ℝ))
    let rule := P.gsRule τ hτ_pos hτ_le
    let δ := P.ssdmDelta ω γ ζ ξ lam1 lam2; let ρ := P.ssdmRho ω γ ζ ξ lam1 lam2
    let μ := P.ssdmTrajLaw ω γ x₀ rule (P.measurable_gsRule τ hτ_pos hτ_le)
    let V := P.ssdmLyapunov rule P.optSol ω ζ δ
    0 ≤ δ ∧ δ = ρ - P.ssdmPhi1 ω γ ζ lam1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 ≤ ρ ∧
      (∀ k : ℕ, ∫ z, V (z (k + 1)) ∂μ ≤ ρ * ∫ z, V (z k) ∂μ) ∧
      (∀ k : ℕ, ∫ z, V (z k) ∂μ ≤
        ρ ^ k * ((1 + δ) * matNormSq P.G (x₀ - P.optSol) +
          (2 * ζ * ω / P.globalMu2) * P.gsObj τ hτ_pos hτ_le x₀)) ∧
      Tendsto (fun k ↦ ∫ z, matNormSq P.G ((z k).1 - P.optSol) ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ z, P.gsObj τ hτ_pos hτ_le (z k).2 ∂μ) atTop (𝓝 0) := by
  simpa only [ruleObj_gsRule_eq] using ssdm_lyapunov_contraction P P.A_mulVec_optSol hμ1
    (P.gsRule τ hτ_pos hτ_le) (P.measurable_gsRule τ hτ_pos hτ_le)
    (P.isVariationalMaxRule_gsRule τ hτ_pos hτ_le)
    (Inv := fun x ↦ x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) hx₀
    (div_pos (P.minPosEigenvalue_totalT_pos hEx) (Nat.cast_pos.mpr (hτ_pos.trans hτ_le)))
    (gs_lam1_le_lam2 P hEx τ hτ_pos hτ_le) hω0 hξ0 hξ_lt hγ_ge hphi
    (fun _ _ i h1 h2 ↦ ssdmStep_mem_range P ω γ i h1 h2)
    (fun _ hx ↦ by rw [ruleObj_gsRule_eq]; exact gs_spectral_sandwich P hEx τ hτ_pos hτ_le hx)

/-- End-to-end Cesàro `O(1/k)` convergence for Greedy Sketching with Momentum (`GS` + `SSDM`). -/
theorem gs_ssdm_cesaro_convergence {m n p q : ℕ} (P : SketchProblem m n p q)
    (hμ1 : 0 < P.globalMu1Pos) (τ : ℕ) (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ q) (x₀ : Fin n → ℝ)
    {ω γ : ℝ} (hω0 : 0 < ω) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstab : ω + γ * (1 + P.globalMu2 / P.globalMu1Pos) < 2) {k : ℕ} (hk : 1 ≤ k) :
    let rule := P.gsRule τ hτ_pos hτ_le
    let μ := P.ssdmTrajLaw ω γ x₀ rule (P.measurable_gsRule τ hτ_pos hτ_le)
    ∫ z, P.gsObj τ hτ_pos hτ_le (ssdmCesaroAvg z k) ∂μ ≤
      (P.globalMu1Pos * P.globalMu2 * (1 - γ) ^ 2 * matNormSq P.G (x₀ - P.optSol) +
          2 * γ * ω * P.globalMu2 * P.gsObj τ hτ_pos hτ_le x₀) /
        (2 * ω * (k : ℝ) *
          (2 * P.globalMu1Pos - γ * P.globalMu1Pos - γ * P.globalMu2 - ω * P.globalMu1Pos)) := by
  have hconv : ConvexOn ℝ Set.univ (P.ruleObj (P.gsRule τ hτ_pos hτ_le)) := by
    rw [ruleObj_gsRule_eq]; exact P.convexOn_gsObj τ hτ_pos hτ_le
  simpa only [ruleObj_gsRule_eq] using ssdm_cesaro_convergence P P.A_mulVec_optSol hμ1
    (P.gsRule τ hτ_pos hτ_le) (P.measurable_gsRule τ hτ_pos hτ_le)
    (P.isVariationalMaxRule_gsRule τ hτ_pos hτ_le) hconv x₀ hω0 hγ0 hγ1 hstab hk

/-- Explicit `3 × 3` witness proving that `gcsUniformRule` fails `IsVariationalMaxRule`. -/
theorem gcsUniformRule_not_isVariationalMaxRule :
    ∃ (P : SketchProblem 3 3 1 3) (x y : Fin 3 → ℝ),
      P.Exactness ∧
      let rule := P.gcsUniformRule (1 / 2) (by norm_num) (by norm_num)
        1 3 le_rfl (by decide) (by decide) le_rfl
      P.expectedObj (fun i ↦ (rule y i).toReal) x = 50 ∧
      P.ruleObj rule x = 181 / 4 ∧ ¬ P.IsVariationalMaxRule rule := by
  have hcons : ∃ z : Fin 3 → ℝ, (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ z = 0 := ⟨0, by simp⟩
  have hrows : ∀ r : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ).row r ≠ 0 := fun r h ↦ by
    have := congrFun h r; simp [Matrix.row_apply] at this
  let P := mskmProblem (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 1 Matrix.PosDef.one hcons hrows
  have hf : ∀ (i : Fin 3) (v : Fin 3 → ℝ), P.sketchObj i v = (1 / 2 : ℝ) * (v i) ^ 2 := by
    intro i v; rw [mskmProblem_sketchObj]
    fin_cases i <;> simp [dotProduct, Matrix.row_apply, Fin.sum_univ_three]
  let x : Fin 3 → ℝ := ![0, 9, 10]; let y : Fin 3 → ℝ := ![0, 7, 10]
  have hsup : ∀ v : Fin 3 → ℝ, v 0 ≤ v 1 → v 1 ≤ v 2 → 0 ≤ v 0 →
      P.gsObj 3 (by decide) le_rfl v = (1 / 2 : ℝ) * (v 2) ^ 2 := fun v h01 h12 h0 ↦ by
    rw [P.gsObj_self (by decide) v]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [hf i v]; fin_cases i <;> dsimp at * <;> nlinarith
    · have hle := Finset.le_sup' (f := fun i ↦ P.sketchObj i v) (Finset.mem_univ (2 : Fin 3))
      rwa [hf 2 v] at hle
  have hgs1 : ∀ v : Fin 3 → ℝ, P.gsObj 1 le_rfl (by decide) v =
      ((1 / 2 : ℝ) * (v 0) ^ 2 + (1 / 2 : ℝ) * (v 1) ^ 2 + (1 / 2 : ℝ) * (v 2) ^ 2) / 3 :=
    fun v ↦ by rw [P.gsObj_one (by decide) v, Fin.sum_univ_three, hf 0 v, hf 1 v, hf 2 v]; ring
  have hset_x : P.gcsSet (1 / 2) 1 3 le_rfl (by decide) (by decide) le_rfl x = {1, 2} := by
    ext i; rw [P.mem_gcsSet_iff, P.gcsThreshold_apply, hgs1 x,
      hsup x (by norm_num [x]) (by norm_num [x]) (by norm_num [x]), hf i x]
    fin_cases i <;> norm_num [x]
  have hset_y : P.gcsSet (1 / 2) 1 3 le_rfl (by decide) (by decide) le_rfl y = {2} := by
    ext i; rw [P.mem_gcsSet_iff, P.gcsThreshold_apply, hgs1 y,
      hsup y (by norm_num [y]) (by norm_num [y]) (by norm_num [y]), hf i y]
    fin_cases i <;> norm_num [y]
  let rule := P.gcsUniformRule (1 / 2) (by norm_num) (by norm_num) 1 3 le_rfl (by decide)
    (by decide) le_rfl
  have hexp : P.expectedObj (fun i ↦ (rule y i).toReal) x = 50 := by
    rw [SketchProblem.expectedObj_def, Fin.sum_univ_three]
    simp only [rule, P.gcsUniformRule_apply, hset_y, hf]; norm_num [x]
  have hrule_x : P.ruleObj rule x = 181 / 4 := by
    rw [SketchProblem.ruleObj_apply, SketchProblem.expectedObj_def, Fin.sum_univ_three]
    simp only [rule, P.gcsUniformRule_apply, hset_x, hf]; norm_num [x]
  exact ⟨P, x, y, mskmProblem_exactness .., hexp, hrule_x, fun hvar ↦ by
    have hle := (P.isVariationalMaxRule_iff rule).mp hvar y x; rw [hexp, hrule_x] at hle
    norm_num at hle⟩

private theorem gcs_spectral_sandwich {m n p q : ℕ} (P : SketchProblem m n p q)
    (hEx : P.Exactness) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (τ₁ τ₂ : ℕ) (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q) (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q)
    {x : Fin n → ℝ} (hx : x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) :
    let rule := P.gcsUniformRule θ hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le
    (minPosEigenvalue P.totalT / (q : ℝ)) * matNormSq P.G (x - P.optSol) ≤
        2 * P.expectedObj (fun i ↦ (rule x i).toReal) x ∧
      2 * P.expectedObj (fun i ↦ (rule x i).toReal) x ≤
        P.globalMu2 * matNormSq P.G (x - P.optSol) := by
  have hbd := P.gcs_spectral_bounds hEx hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le
    P.A_mulVec_optSol hx P.optSol_sub_t_mem_range
    (fun i hi ↦ P.gcsUniformRule_apply_of_notMem θ hθ₀ hθ₁ τ₁ τ₂
      hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x hi)
  have hr_nn : 0 ≤ P.errTransform x P.optSol ⬝ᵥ P.errTransform x P.optSol := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg (P.errTransform x P.optSol)
  dsimp only at hbd
  rw [SketchProblem.errTransform_def, matNormSq_matrixHalf_eq P.G_posDef.posSemidef] at hbd hr_nn
  exact ⟨(mul_le_mul_of_nonneg_right hbd.2.2 hr_nn).trans hbd.1, hbd.2.1⟩

/-- End-to-end `L^2` contraction for Greedy Capped Sketching (`GCS`). -/
theorem gcs_ssd_l2_contraction {m n p q : ℕ} [NeZero m] (P : SketchProblem m n p q)
    (hEx : P.Exactness) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (τ₁ τ₂ : ℕ) (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q) (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) (k : ℕ) :
    let rule := P.gcsUniformRule θ hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le
    let hmeas := P.measurable_gcsUniformRule θ hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le
    ∫ x, matNormSq P.G (x k - P.optSol) ∂(P.ssdTrajLaw ω x₀ rule hmeas) ≤
      (1 - (2 * ω - ω ^ 2) * (minPosEigenvalue P.totalT / (q : ℝ)) / P.globalMu2) ^ k *
        matNormSq P.G (x₀ - P.optSol) :=
  P.ssd_l2_contraction_psd hω0 hω2 (div_nonneg minPosEigenvalue_nonneg (Nat.cast_nonneg q))
    (P.globalMu2_pos_of_exactness hEx) x₀ _ _ P.A_mulVec_optSol
    (Inv := fun x ↦ x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) hx₀
    (fun _ i hx ↦ ssdStep_mem_range P ω i hx)
    (fun _ hx ↦ (gcs_spectral_sandwich P hEx hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le hx).1) k

/-- End-to-end expected objective contraction for Greedy Capped Sketching (`GCS`). -/
theorem gcs_ssd_expectedObj_contraction {m n p q : ℕ} [NeZero m] (P : SketchProblem m n p q)
    (hEx : P.Exactness) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (τ₁ τ₂ : ℕ) (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ q) (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ q)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) (k : ℕ) :
    let rule := P.gcsUniformRule θ hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le
    let hmeas := P.measurable_gcsUniformRule θ hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le
    ∫ x, P.expectedObj (fun i ↦ (rule (x (k + 1)) i).toReal) (x (k + 1))
        ∂(P.ssdTrajLaw ω x₀ rule hmeas) ≤
      (P.globalMu2 / 2) *
        (1 - (2 * ω - ω ^ 2) * (minPosEigenvalue P.totalT / (q : ℝ)) / P.globalMu2) ^ k *
        matNormSq P.G (x₀ - P.optSol) :=
  P.ssd_expectedObj_contraction_psd hω0 hω2 (div_nonneg minPosEigenvalue_nonneg (Nat.cast_nonneg q))
    (P.globalMu2_pos_of_exactness hEx) x₀ _ _ P.A_mulVec_optSol
    (Inv := fun x ↦ x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) hx₀
    (fun _ i hx ↦ ssdStep_mem_range P ω i hx)
    (fun _ hx ↦ (gcs_spectral_sandwich P hEx hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le hx).1)
    (fun _ hx ↦ (gcs_spectral_sandwich P hEx hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le hx).2) k

/-- Joint non-vacuity witness on a consistent rectangular `3 × 2` system with `G ≠ B`, nonzero
`b` and `t`, and `x₀ ≠ optSol`, simultaneously verifying `Exactness`, `0 < globalMu1Pos`,
`ssd_l2_contraction_psd`, `ssd_expectedObj_contraction_psd`, `ssdm_lyapunov_contraction`, and
`ssdm_cesaro_convergence`. -/
theorem joint_nonvacuity_3x2_rectangular :
    ∃ (P : SketchProblem 3 2 1 3) (x₀ : Fin 2 → ℝ) (ω γ ζ ξ lam1 lam2 : ℝ),
      P.G ≠ P.B ∧ P.b ≠ 0 ∧ P.t ≠ 0 ∧ x₀ ≠ P.optSol ∧
      P.Exactness ∧ 0 < P.globalMu1Pos ∧ P.globalMu1Pos = 1 / 4 ∧ P.globalMu2 = 4 ∧
      0 < ω ∧ ω < 2 ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 ≤ ξ ∧ ξ < ζ * P.globalMu1Pos / P.globalMu2 ∧
      max ξ (ζ - 2 + ω) ≤ γ ∧ 0 < lam1 ∧ lam1 ≤ lam2 ∧
      P.ssdmPhi1 ω γ ζ lam1 + P.ssdmPhi2 ω γ ξ lam2 < 1 ∧
      ω + γ * (1 + P.globalMu2 / P.globalMu1Pos) < 2 ∧
      let rule := P.gsRule 2 (by decide) (by decide)
      let hmeas := P.measurable_gsRule 2 (by decide) (by decide)
      (∀ k : ℕ, ∫ x, matNormSq P.G (x k - P.optSol) ∂(P.ssdTrajLaw ω x₀ rule hmeas) ≤
        (1 - (2 * ω - ω ^ 2) * lam1 / P.globalMu2) ^ k * matNormSq P.G (x₀ - P.optSol)) ∧
      (∀ k : ℕ, ∫ x, P.gsObj 2 (by decide) (by decide) (x (k + 1))
          ∂(P.ssdTrajLaw ω x₀ rule hmeas) ≤
        (lam2 / 2) * (1 - (2 * ω - ω ^ 2) * lam1 / P.globalMu2) ^ k *
          matNormSq P.G (x₀ - P.optSol)) ∧
      (let δ := P.ssdmDelta ω γ ζ ξ lam1 lam2; let ρ := P.ssdmRho ω γ ζ ξ lam1 lam2
       let μ := P.ssdmTrajLaw ω γ x₀ rule hmeas
       0 ≤ δ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
         (∀ k : ℕ, ∫ z, P.ssdmLyapunov rule P.optSol ω ζ δ (z (k + 1)) ∂μ ≤
           ρ * ∫ z, P.ssdmLyapunov rule P.optSol ω ζ δ (z k) ∂μ) ∧
         Tendsto (fun k ↦ ∫ z, matNormSq P.G ((z k).1 - P.optSol) ∂μ) atTop (𝓝 0)) ∧
      (∀ k : ℕ, 1 ≤ k →
        ∫ z, P.gsObj 2 (by decide) (by decide) (ssdmCesaroAvg z k)
            ∂(P.ssdmTrajLaw ω γ x₀ rule hmeas) ≤
          (P.globalMu1Pos * P.globalMu2 * (1 - γ) ^ 2 * matNormSq P.G (x₀ - P.optSol) +
              2 * γ * ω * P.globalMu2 * P.gsObj 2 (by decide) (by decide) x₀) /
            (2 * ω * (k : ℝ) * (2 * P.globalMu1Pos - γ * P.globalMu1Pos -
              γ * P.globalMu2 - ω * P.globalMu1Pos))) := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
  let b : Fin 3 → ℝ := ![1, 2, 3]; let t : Fin 2 → ℝ := ![3, -1]
  let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  have hG : G.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hcons : ∃ x : Fin 2 → ℝ, A *ᵥ x = b := ⟨![1, 2], by
    ext r; fin_cases r <;> norm_num [A, b, mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hrows : ∀ r : Fin 3, A.row r ≠ 0 := fun r h ↦ by
    fin_cases r <;> [have := congrFun h 0; have := congrFun h 1; have := congrFun h 0] <;>
      norm_num [A, Matrix.row_apply] at this
  let P := vecSketchProblem A b t G B hG hB (fun i r ↦ if r = i then 1 else 0) hcons hrows
  obtain ⟨hA, hb, ht, hGp, hBp⟩ :
      P.A = A ∧ P.b = b ∧ P.t = t ∧ P.G = G ∧ P.B = B := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hS : ∀ i : Fin 3, P.S i = colVec (Pi.single i (1 : ℝ)) := fun i ↦ by
    ext r c; simp [P, vecSketchProblem, colVec, Pi.single_apply, eq_comm]
  have hGinv : G⁻¹ = diagonal ![1, 1 / 4] := by
    simpa [G] using diag2_inv 1 4 one_ne_zero (by norm_num)
  have hBinv : B⁻¹ = diagonal ![1 / 4, 1] := by
    simpa [B] using diag2_inv 4 1 (by norm_num) one_ne_zero
  have hGinvHalf : matrixInvHalf G = diagonal ![1, 1 / 2] := by
    have hH_pd : (diagonal (![1, 2] : Fin 2 → ℝ)).PosDef :=
      Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hsq : diagonal (![1, 2] : Fin 2 → ℝ) * diagonal (![1, 2] : Fin 2 → ℝ) = G := by
      rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [G]
    rw [matrixInvHalf_def, ← hsq, CFC.sqrt_mul_self _ hH_pd.posSemidef.nonneg]
    simpa using diag2_inv 1 2 one_ne_zero (by norm_num)
  have ha : ∀ i : Fin 3, Aᵀ *ᵥ Pi.single i (1 : ℝ) = ![ ![1, 0], ![0, 1], ![1, 1] ] i := fun i ↦ by
    ext j; fin_cases i <;> fin_cases j <;>
      norm_num [A, mulVec, dotProduct, Pi.single_apply, Fin.sum_univ_three]
  have hmu_vec : ∀ i : Fin 3,
      P.mu1PosOf i = (![4, 1 / 4, 1] : Fin 3 → ℝ) i ∧
      P.mu2Of i = (![4, 1 / 4, 1] : Fin 3 → ℝ) i := fun i ↦ by
    have hu : P.Aᵀ *ᵥ Pi.single i (1 : ℝ) ≠ 0 := by
      rw [hA, ha i]; fin_cases i <;> intro h <;>
        [have := congrFun h 0; have := congrFun h 1; have := congrFun h 0] <;> norm_num at this
    have hm := vecSketch_mu1PosOf_mu2Of P i (hS i) hu; rw [hGp, hBp, hA, ha i] at hm
    fin_cases i <;> (dsimp at hm ⊢; simp only [matNormSq_def, hGinv, hBinv, dotProduct, mulVec,
      Fin.sum_univ_two] at hm ⊢; norm_num at hm ⊢; exact hm)
  have hμ1 : P.globalMu1Pos = 1 / 4 := by
    rw [SketchProblem.globalMu1Pos_def, dite_eq_left (by decide)]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))).trans_eq (hmu_vec 1).1)
      (Finset.le_inf' _ _ fun i _ ↦ by rw [(hmu_vec i).1]; fin_cases i <;> norm_num)
  have hμ2 : P.globalMu2 = 4 := by
    rw [SketchProblem.globalMu2_def, dite_eq_left (by decide)]
    exact le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ by rw [(hmu_vec i).2]; fin_cases i <;> norm_num)
      ((hmu_vec 0).2.ge.trans (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 3))))
  have hEx : P.Exactness := by
    refine Or.inl ?_
    have hsumH : P.sumH = diagonal ![4, 1, 4 / 5] := by
      rw [SketchProblem.sumH_def, Fin.sum_univ_three]
      have hproj : ∀ i : Fin 3, P.sketchProjH i = ((![4, 1, 4 / 5] : Fin 3 → ℝ) i) •
          (colVec (Pi.single i 1) * (colVec (Pi.single i 1))ᵀ) := fun i ↦ by
        rw [vecSketch_sketchProjH P i (hS i), hBp, hA, ha i]
        fin_cases i <;> (dsimp; norm_num [matNormSq_def, hBinv, dotProduct, mulVec,
          Fin.sum_univ_two])
      rw [hproj 0, hproj 1, hproj 2]
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [colVec, Matrix.mul_apply, Pi.single_apply]
    exact hsumH ▸ Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hT_quad : ∀ v : Fin 2 → ℝ, (1 / 4 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (P.totalT *ᵥ v) := fun v ↦ by
    have hq0 : v ⬝ᵥ (P.sketchT 0 *ᵥ v) = 4 * v 0 ^ 2 := by
      rw [vecSketch_sketchT P 0 (hS 0), hGp, hBp, hA, ha 0, hGinvHalf]
      simp [matNormSq_def, hBinv, mulVec, dotProduct, Fin.sum_univ_two, colVec,
        Matrix.mul_apply, Function.swap]; ring
    have hq1 : v ⬝ᵥ (P.sketchT 1 *ᵥ v) = (1 / 4 : ℝ) * v 1 ^ 2 := by
      rw [vecSketch_sketchT P 1 (hS 1), hGp, hBp, hA, ha 1, hGinvHalf]
      simp [matNormSq_def, hBinv, mulVec, dotProduct, Fin.sum_univ_two, colVec,
        Matrix.mul_apply, Function.swap]; ring
    have hq2 := matNormSq_nonneg_of_posSemidef (P.posSemidef_sketchT 2) v
    rw [matNormSq_def] at hq2
    have hvv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
    rw [SketchProblem.totalT_def, Matrix.sum_mulVec, dotProduct_sum, Fin.sum_univ_three]
    linarith [hq0, hq1, hq2, hvv, sq_nonneg (v 0), sq_nonneg (v 1)]
  have hT_pd : P.totalT.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    P.posSemidef_totalT.isHermitian fun v hv ↦ lt_of_lt_of_le (mul_pos (by norm_num)
      (Matrix.PosDef.one.dotProduct_mulVec_pos hv |>.trans_eq (by simp))) (hT_quad v)
  have hminT : 1 / 4 ≤ minPosEigenvalue P.totalT := by
    classical
    rw [minPosEigenvalue_eq_minEigenvalue_of_posDef hT_pd, minEigenvalueReal_def,
      dite_eq_left P.posSemidef_totalT.isHermitian, dite_eq_left ⟨(0 : Fin 2)⟩]; dsimp only
    let _ : Nonempty (Fin 2) := ⟨(0 : Fin 2)⟩
    rcases P.posSemidef_totalT.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1 with ⟨k, hk⟩
    have hv := hT_quad (P.posSemidef_totalT.isHermitian.eigenvectorBasis k).ofLp
    rw [P.posSemidef_totalT.isHermitian.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul,
      eigbasis_dot_self P.posSemidef_totalT.isHermitian k, mul_one, hk] at hv
    rw [mul_one] at hv; convert hv
  have hrange_top : ∀ v : Fin 2 → ℝ, v ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin := fun v ↦
    ⟨![(G *ᵥ v) 0, (G *ᵥ v) 1, 0], by
      have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
      have hAv : Aᵀ *ᵥ ![(G *ᵥ v) 0, (G *ᵥ v) 1, 0] = G *ᵥ v := by
        ext j; fin_cases j <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]
      rw [mulVecLin_apply, hGp, hA, ← mulVec_mulVec, hAv, mulVec_mulVec,
        Matrix.nonsing_inv_mul G hGdet, one_mulVec]⟩
  have hopt : P.optSol = ![1, 2] := (P.eq_optSol_iff.mpr ⟨by
    rw [hA, hb]; ext r; fin_cases r <;> norm_num [A, b, mulVec, dotProduct, Fin.sum_univ_two],
    hrange_top _⟩).symm
  have hspec : ∀ x : Fin 2 → ℝ, x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin →
      (1 / 12 : ℝ) * matNormSq P.G (x - P.optSol) ≤ 2 * P.gsObj 2 (by decide) (by decide) x ∧
      2 * P.gsObj 2 (by decide) (by decide) x ≤ (4 : ℝ) * matNormSq P.G (x - P.optSol) :=
    fun x hx ↦ by
      have hs := gs_spectral_sandwich P hEx 2 (by decide) (by decide) hx
      have hnn := matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef (x - P.optSol)
      exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hnn).trans hs.1,
        hs.2.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hμ2.le) hnn)⟩
  let x₀ : Fin 2 → ℝ := ![0, 0]
  have hx₀_ne : x₀ ≠ P.optSol := fun h0 ↦ by rw [hopt] at h0; exact one_ne_zero (congrFun h0 0).symm
  have hGB_ne : P.G ≠ P.B := fun h0 ↦ by
    rw [hGp, hBp] at h0; have := congrFun (congrFun h0 0) 0; norm_num [G, B] at this
  have hb_ne : P.b ≠ 0 := fun h0 ↦ by rw [hb] at h0; exact one_ne_zero (congrFun h0 0)
  have ht_ne : P.t ≠ 0 := fun h0 ↦ by
    rw [ht] at h0; have := congrFun h0 0; norm_num [t] at this
  have hphi : P.ssdmPhi1 1 (1 / 10000) (1 / 10) (1 / 12) +
      P.ssdmPhi2 1 (1 / 10000) 0 4 < 1 := by
    rw [SketchProblem.ssdmPhi1_def, SketchProblem.ssdmPhi2_def, hμ1, hμ2]; norm_num
  have hlyap := ssdm_lyapunov_contraction P P.A_mulVec_optSol
    (by rw [hμ1]; norm_num : 0 < P.globalMu1Pos) (P.gsRule 2 (by decide) (by decide))
    (P.measurable_gsRule 2 (by decide) (by decide))
    (P.isVariationalMaxRule_gsRule 2 (by decide) (by decide))
    (Inv := fun x ↦ x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) (hrange_top (x₀ - P.t))
    (by norm_num : (0 : ℝ) < 1 / 12) (by norm_num : (1 / 12 : ℝ) ≤ 4) zero_lt_one le_rfl
    (by rw [hμ1, hμ2]; norm_num) (by norm_num) hphi
    (fun _ _ i h1 h2 ↦ ssdmStep_mem_range P 1 (1 / 10000) i h1 h2)
    (fun x hx ↦ by rw [ruleObj_gsRule_eq]; exact hspec x hx)
  refine ⟨P, x₀, 1, 1 / 10000, 1 / 10, 0, 1 / 12, 4, hGB_ne, hb_ne, ht_ne, hx₀_ne, hEx,
    by rw [hμ1]; norm_num, hμ1, hμ2, zero_lt_one, one_lt_two, by norm_num, by norm_num, le_rfl,
    by rw [hμ1, hμ2]; norm_num, by norm_num, by norm_num, by norm_num, hphi,
    by rw [hμ1, hμ2]; norm_num, ?_, ?_, ⟨hlyap.1, hlyap.2.2.1, hlyap.2.2.2.1,
      hlyap.2.2.2.2.2.1, hlyap.2.2.2.2.2.2.2.1⟩, fun k hk ↦ ?_⟩
  · exact fun k ↦ P.ssd_l2_contraction_psd zero_lt_one one_lt_two (by norm_num)
      (by rw [hμ2]; norm_num) x₀ (P.gsRule 2 (by decide) (by decide))
      (P.measurable_gsRule 2 (by decide) (by decide)) P.A_mulVec_optSol
      (Inv := fun x ↦ x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) (hrange_top _)
      (fun _ i hx ↦ ssdStep_mem_range P 1 i hx)
      (fun x hx ↦ by rw [expectedObj_gsRule_eq]; exact (hspec x hx).1) k
  · intro k
    have hexp := P.ssd_expectedObj_contraction_psd zero_lt_one one_lt_two
      (by norm_num : (0 : ℝ) ≤ 1 / 12) (by rw [hμ2]; norm_num) x₀
      (P.gsRule 2 (by decide) (by decide)) (P.measurable_gsRule 2 (by decide) (by decide))
      P.A_mulVec_optSol (Inv := fun x ↦ x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin)
      (hrange_top _) (fun _ i hx ↦ ssdStep_mem_range P 1 i hx)
      (fun x hx ↦ by rw [expectedObj_gsRule_eq]; exact (hspec x hx).1)
      (fun x hx ↦ by rw [expectedObj_gsRule_eq]; exact (hspec x hx).2) k
    simp only [expectedObj_gsRule_eq] at hexp; convert hexp
  · exact gs_ssdm_cesaro_convergence P (by rw [hμ1]; norm_num) 2 (by decide) (by decide) x₀
      zero_lt_one (by norm_num) (by norm_num) (by rw [hμ1, hμ2]; norm_num) hk

end GSGCSAndJointWitness

end Papers.arxiv_2012_13087
