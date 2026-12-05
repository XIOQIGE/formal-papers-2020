module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.ENat.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2012_00807.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.ENat.Lattice
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2012_00807.GaussianMoments
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Spectral Setup and Local Rademacher Bounds for Euclidean Norm Regression

Defines the Euclidean seminorm, sorted covariance eigenvalues, tail eigenvalue sums, and
effective-rank threshold for Section 3.4 of Chinot, Löffler, and van de Geer (`arXiv:2012.00807`),
and establishes the spectral local Rademacher fixed-point upper bound under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_00807.euclideanSeminorm`,
  `Papers.arxiv_2012_00807.euclideanSeminorm_apply`,
  `Papers.arxiv_2012_00807.continuous_euclideanSeminorm`,
  `Papers.arxiv_2012_00807.euclideanSeminorm_coercive`,
  `Papers.arxiv_2012_00807.dualNorm_euclideanSeminorm`.
- `Papers.arxiv_2012_00807.sortedEigenvalue`,
  `Papers.arxiv_2012_00807.tailEigenSum`,
  `Papers.arxiv_2012_00807.effectiveRankIndex`,
  `Papers.arxiv_2012_00807.exists_effectiveRank_le`.
- `Papers.arxiv_2012_00807.exists_orthogonal_spectral_sqrt`,
  `Papers.arxiv_2012_00807.norm_toEuclideanLin_orthogonal`.
- `Papers.arxiv_2012_00807.localRadComplexity_euclidean_le`,
  `Papers.arxiv_2012_00807.localRadFixedPoint_euclidean_le`.

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`),
Section 3.4 (`lines 595–611`): setup for Theorem 3.7.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise
open scoped RealInnerProductSpace

namespace Papers.arxiv_2012_00807

/-! ### 1. Euclidean Seminorm, Sorted Eigenvalues, Tail Sums, and Effective Rank -/

section EuclideanSetup

/-- The Euclidean `ℓ₂`-norm on `EuclideanSpace ℝ (Fin p)` packaged as a `Seminorm ℝ`. -/
def euclideanSeminorm (p : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin p)) :=
  normSeminorm ℝ (EuclideanSpace ℝ (Fin p))

@[simp]
lemma euclideanSeminorm_apply (p : ℕ) (h : EuclideanSpace ℝ (Fin p)) :
    euclideanSeminorm p h = ‖h‖ := by rfl

lemma continuous_euclideanSeminorm (p : ℕ) : Continuous (euclideanSeminorm p) :=
  continuous_norm

/-- Coercivity of `euclideanSeminorm` with respect to the Hilbert norm (`c = 1`). -/
theorem euclideanSeminorm_coercive (p : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : EuclideanSpace ℝ (Fin p), c * ‖h‖ ≤ euclideanSeminorm p h :=
  ⟨1, one_pos, fun h ↦ by simp⟩

/-- The Euclidean norm is self-dual: `dualNorm (euclideanSeminorm p) g = ‖g‖`. -/
theorem dualNorm_euclideanSeminorm (p : ℕ) (g : EuclideanSpace ℝ (Fin p)) :
    dualNorm (euclideanSeminorm p) g = ‖g‖ := by
  have hle : dualNorm (euclideanSeminorm p) g ≤ ‖g‖ := by
    refine dualNorm_le_of_forall_le fun x hx ↦ ?_
    rw [euclideanSeminorm_apply] at hx
    calc ⟪g, x⟫_ℝ ≤ ‖g‖ * ‖x‖ := real_inner_le_norm g x
      _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg g)
      _ = ‖g‖ := mul_one _
  have hge : ‖g‖ ≤ dualNorm (euclideanSeminorm p) g := by
    by_cases hg : g = 0
    · simp [hg]
    · have hbdd := dualNorm_bddAbove_of_coercive (euclideanSeminorm_coercive p) g
      let x : EuclideanSpace ℝ (Fin p) := ‖g‖⁻¹ • g
      have hx : euclideanSeminorm p x ≤ 1 := by
        rw [euclideanSeminorm_apply, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
      have hinner : ⟪g, x⟫_ℝ = ‖g‖ := by
        rw [show x = ‖g‖⁻¹ • g from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hg]
      rw [← hinner]
      exact le_dualNorm_of_le_one hbdd hx
  exact le_antisymm hle hge

/-- The `i`-th eigenvalue of a positive semidefinite matrix `S` in non-increasing order
(`sortedEigenvalue hS 0 ≥ sortedEigenvalue hS 1 ≥ ... ≥ sortedEigenvalue hS (p - 1) ≥ 0`). -/
def sortedEigenvalue {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (i : Fin p) : ℝ :=
  hS.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm i)

lemma sortedEigenvalue_def {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (i : Fin p) :
    sortedEigenvalue hS i = hS.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm i) := by
  rfl

lemma sortedEigenvalue_antitone {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    Antitone (sortedEigenvalue hS) := by
  intro i j hij
  exact hS.isHermitian.eigenvalues₀_antitone hij

lemma sortedEigenvalue_nonneg {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (i : Fin p) : 0 ≤ sortedEigenvalue hS i :=
  hS.eigenvalues₀_nonneg _

/-- The 1-indexed tail eigenvalue sum `r_k(S) = ∑_{i=k}^p λ_i(S)` (with `r_0(S) = tr(S)` and
`r_k(S) = 0` for `k > p`). -/
def tailEigenSum {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (k : ℕ) : ℝ :=
  ∑ i : Fin p, if k ≤ (i : ℕ) + 1 then sortedEigenvalue hS i else 0

lemma tailEigenSum_def {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (k : ℕ) :
    tailEigenSum hS k = ∑ i : Fin p, if k ≤ (i : ℕ) + 1 then sortedEigenvalue hS i else 0 := by
  rfl

lemma tailEigenSum_nonneg {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (k : ℕ) :
    0 ≤ tailEigenSum hS k := by
  rw [tailEigenSum_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact sortedEigenvalue_nonneg hS i
  · exact le_rfl

lemma tailEigenSum_antitone {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    Antitone (tailEigenSum hS) := by
  intro k₁ k₂ hle
  rw [tailEigenSum_def, tailEigenSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h2 h1
  · exact le_rfl
  · exact False.elim (h1 (hle.trans h2))
  · exact sortedEigenvalue_nonneg hS i
  · exact le_rfl

/-- Effective-rank threshold `k^* = inf {k ∈ [p] : r_k(S) / λ_k(S) > c₁ n}` in `ℕ∞`, with the
convention `inf ∅ = ⊤`. -/
def effectiveRankIndex {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (c₁ : ℝ) (n : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | ∃ hk : 1 ≤ k ∧ k ≤ p,
    c₁ * (n : ℝ) < tailEigenSum hS k / sortedEigenvalue hS ⟨k - 1, by omega⟩})

lemma effectiveRankIndex_def {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (c₁ : ℝ) (n : ℕ) :
    effectiveRankIndex hS c₁ n =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | ∃ hk : 1 ≤ k ∧ k ≤ p,
        c₁ * (n : ℝ) < tailEigenSum hS k / sortedEigenvalue hS ⟨k - 1, by omega⟩}) := by
  rfl

/-- If `effectiveRankIndex hS c₁ n ≤ (m : ℕ∞)`, then the defining set is nonempty and its least
element `k` satisfies `1 ≤ k ≤ m`, `k ≤ p`, and `c₁ * n < r_k(S) / λ_k(S)`. -/
lemma exists_effectiveRank_le {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {c₁ : ℝ} {n m : ℕ} (h : effectiveRankIndex hS c₁ n ≤ (m : ℕ∞)) :
    ∃ k : ℕ, ∃ hk : 1 ≤ k ∧ k ≤ p, k ≤ m ∧
      c₁ * (n : ℝ) < tailEigenSum hS k / sortedEigenvalue hS ⟨k - 1, by omega⟩ := by
  let A : Set ℕ := {k : ℕ | ∃ hk : 1 ≤ k ∧ k ≤ p,
    c₁ * (n : ℝ) < tailEigenSum hS k / sortedEigenvalue hS ⟨k - 1, by omega⟩}
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [effectiveRankIndex_def] at h
    change sInf ((Nat.cast : ℕ → ℕ∞) '' A) ≤ (m : ℕ∞) at h
    rw [hemp, Set.image_empty] at h
    simp at h
  classical
  let k : ℕ := Nat.find hA_ne
  have hk_mem : k ∈ A := Nat.find_spec hA_ne
  have hk_min : ∀ j ∈ A, k ≤ j := fun j hj ↦ Nat.find_min' hA_ne hj
  have hsInf_eq : sInf ((Nat.cast : ℕ → ℕ∞) '' A) = (k : ℕ∞) := by
    refine le_antisymm (sInf_le ⟨k, hk_mem, rfl⟩) ?_
    refine le_sInf ?_
    rintro _ ⟨j, hj, rfl⟩
    exact Nat.cast_le.mpr (hk_min j hj)
  rw [effectiveRankIndex_def] at h
  change sInf ((Nat.cast : ℕ → ℕ∞) '' A) ≤ (m : ℕ∞) at h
  rw [hsInf_eq, Nat.cast_le] at h
  obtain ⟨hk, hgt⟩ := hk_mem
  exact ⟨k, hk, h, hgt⟩

end EuclideanSetup

/-! ### 2. Spectral Diagonalization and Orthogonal Matrix Square Root -/

section SpectralDecomp

/-- An orthogonal matrix `Q` whose columns are orthonormal eigenvectors of `S` ordered so that
`Qᵀ * Q = 1`, `Q * Qᵀ = 1`, `S = Q * diagonal (sortedEigenvalue hS) * Qᵀ`, and
`CFC.sqrt S = Q * diagonal (fun i ↦ √(sortedEigenvalue hS i)) * Qᵀ`. -/
lemma exists_orthogonal_spectral_sqrt {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) :
    ∃ Q : Matrix (Fin p) (Fin p) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      S = Q * Matrix.diagonal (sortedEigenvalue hS) * Qᵀ ∧
      CFC.sqrt S = Q * Matrix.diagonal (fun i ↦ Real.sqrt (sortedEigenvalue hS i)) * Qᵀ := by
  let hH := hS.isHermitian
  let e : Fin p ≃ Fin p :=
    (Fin.castOrderIso (Fintype.card_fin p).symm).toEquiv.trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p))))
  let b : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
    hH.eigenvectorBasis.reindex e.symm
  let Q : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun r c ↦ (b c).ofLp r
  have hb_eig (c : Fin p) :
      S *ᵥ (b c).ofLp = sortedEigenvalue hS c • (b c).ofLp := by
    have h1 := hH.mulVec_eigenvectorBasis (e c)
    have h2 : hH.eigenvalues (e c) = sortedEigenvalue hS c := by
      dsimp [e, sortedEigenvalue]
      exact hH.eigenvalues_apply_equivOfCardEq (Fin.cast (Fintype.card_fin p).symm c)
    simpa [b, h2] using h1
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪b i, b j⟫_ℝ = ∑ r : Fin p, (b i).ofLp r * (b j).ofLp r := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    have horth := orthonormal_iff_ite.mp b.orthonormal i j
    simpa [Q, hinner] using horth
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hS_eq : S = Q * Matrix.diagonal (sortedEigenvalue hS) * Qᵀ := by
    have hmul : S * Q = Q * Matrix.diagonal (sortedEigenvalue hS) := by
      ext r c
      have hcol : (S * Q) r c = (S *ᵥ (b c).ofLp) r := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
      rw [hcol, hb_eig c, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
      simp [Q, mul_comm]
    calc S = S * (Q * Qᵀ) := by rw [hQQt, Matrix.mul_one]
      _ = (S * Q) * Qᵀ := by rw [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (sortedEigenvalue hS) * Qᵀ := by rw [hmul]
  let D : Matrix (Fin p) (Fin p) ℝ :=
    Q * Matrix.diagonal (fun i ↦ Real.sqrt (sortedEigenvalue hS i)) * Qᵀ
  have hD_psd : D.PosSemidef := by
    have hdiag : (Matrix.diagonal (fun i ↦ Real.sqrt (sortedEigenvalue hS i))).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg _
    simpa [D, Matrix.conjTranspose_eq_transpose_of_trivial] using hdiag.mul_mul_conjTranspose_same Q
  have hD_sq : D * D = S := by
    calc D * D = Q * Matrix.diagonal (fun i ↦ Real.sqrt (sortedEigenvalue hS i)) *
          (Qᵀ * Q) * Matrix.diagonal (fun i ↦ Real.sqrt (sortedEigenvalue hS i)) * Qᵀ := by
            simp only [D, Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i ↦ Real.sqrt (sortedEigenvalue hS i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (sortedEigenvalue hS i))) * Qᵀ := by
            rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (sortedEigenvalue hS) * Qᵀ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext i; exact Real.mul_self_sqrt (sortedEigenvalue_nonneg hS i)
      _ = S := hS_eq.symm
  have hsqrt : CFC.sqrt S = D :=
    (CFC.sqrt_eq_iff S D hS.nonneg hD_psd.nonneg).mpr hD_sq
  exact ⟨Q, hQtQ, hQQt, hS_eq, hsqrt⟩

/-- Orthogonal matrices preserve the Euclidean norm. -/
lemma norm_toEuclideanLin_orthogonal {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQtQ : Qᵀ * Q = 1) (x : EuclideanSpace ℝ (Fin p)) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have hcomp : Qᵀ.toEuclideanLin (Q.toEuclideanLin x) = x := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hQtQ,
      Matrix.one_mulVec]
  rw [hcomp]

private lemma map_toEuclideanCLM_stdGaussian_of_orthogonal {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQQt : Q * Qᵀ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin p))).map (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) =
      stdGaussian (EuclideanSpace ℝ (Fin p)) := by
  have : IsProbabilityMeasure
      ((stdGaussian (EuclideanSpace ℝ (Fin p))).map (Matrix.toEuclideanCLM (𝕜 := ℝ) Q)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin p),
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Q x, t⟫_ℝ = ⟪x, Qᵀ.toEuclideanLin t⟫_ℝ := by
    intro x
    rw [Matrix.toEuclideanCLM_apply, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  simp_rw [hinner]
  rw [← charFun_apply, ProbabilityTheory.charFun_stdGaussian,
    ProbabilityTheory.charFun_stdGaussian]
  have hnorm : ‖Qᵀ.toEuclideanLin t‖ = ‖t‖ :=
    norm_toEuclideanLin_orthogonal (by simpa [Matrix.transpose_transpose] using hQQt) t
  rw [hnorm]

private lemma predNorm_multivariateGaussian_zero_eq {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin p)) :
    predNorm (multivariateGaussian 0 S) h = ‖(CFC.sqrt S).toEuclideanLin h‖ := by
  rw [predNorm_def, predNormSq_def, integral_inner_sq_multivariateGaussian_zero S h,
    Real.sqrt_sq (norm_nonneg _)]

end SpectralDecomp

/-! ### 3. Step 3: Local Rademacher Fixed-Point Bound -/

section LocalRademacherEuclidean

/-- For any `k : ℕ`, the Gaussian width of the localized Euclidean ball
`{h | ‖h‖ ≤ 1 ∧ ‖S^{1/2} h‖ ≤ r}` is bounded by `r * √(k - 1) + √(tailEigenSum hS k)`. -/
private lemma integral_sSup_inner_sqrt_l2Ball_le {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    let B : Set (EuclideanSpace ℝ (Fin p)) :=
      {h | ‖h‖ ≤ 1 ∧ ‖(CFC.sqrt S).toEuclideanLin h‖ ≤ r}
    ∫ g, sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) ≤
      r * Real.sqrt ((k - 1 : ℕ) : ℝ) + Real.sqrt (tailEigenSum hS k) := by
  intro B
  obtain ⟨Q, hQtQ, hQQt, _, hsqrt⟩ := exists_orthogonal_spectral_sqrt hS
  let lam := sortedEigenvalue hS
  let D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (lam i)
  have hB_ne : B.Nonempty := ⟨0, by simp [B, hr.le]⟩
  have hB_bdd : Bornology.IsBounded B :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin p))) (r := 1)).subset
      fun h hh ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hh.1
  let F : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun g ↦ sSup ((fun h ↦ ⟪g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ) '' B)
  let G : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun g ↦ r * Real.sqrt (∑ i : Fin p, if (i : ℕ) + 1 < k then (g i) ^ 2 else 0) +
      Real.sqrt (∑ i : Fin p, if k ≤ (i : ℕ) + 1 then lam i * (g i) ^ 2 else 0)
  have hF_rot : ∀ g : EuclideanSpace ℝ (Fin p), F (Q.toEuclideanLin g) ≤ G g := by
    intro g
    refine csSup_le (hB_ne.image _) ?_
    rintro _ ⟨h, ⟨hh1, hhr⟩, rfl⟩
    let u : EuclideanSpace ℝ (Fin p) := Qᵀ.toEuclideanLin h
    have hu_norm : ‖u‖ ≤ 1 := by
      have : ‖u‖ = ‖h‖ :=
        norm_toEuclideanLin_orthogonal (by simpa [Matrix.transpose_transpose] using hQQt) h
      linarith
    have hsqrt_apply : (CFC.sqrt S).toEuclideanLin h = Q.toEuclideanLin (D.toEuclideanLin u) := by
      ext j
      simp only [u, hsqrt, D, lam, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hDu_norm : ‖D.toEuclideanLin u‖ ≤ r := by
      rw [hsqrt_apply, norm_toEuclideanLin_orthogonal hQtQ] at hhr
      exact hhr
    have hinner : ⟪Q.toEuclideanLin g, (CFC.sqrt S).toEuclideanLin h⟫_ℝ =
        ∑ i : Fin p, g i * (Real.sqrt (lam i) * u i) := by
      rw [hsqrt_apply, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      have hQtQ_id : Qᵀ.toEuclideanLin (Q.toEuclideanLin (D.toEuclideanLin u)) =
          D.toEuclideanLin u := by
        ext j
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
      rw [hQtQ_id, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        RCLike.inner_apply, mul_comm]
    have hsplit : ∑ i : Fin p, g i * (Real.sqrt (lam i) * u i) =
        (∑ i : Fin p, if (i : ℕ) + 1 < k then g i * (Real.sqrt (lam i) * u i) else 0) +
        (∑ i : Fin p, if k ≤ (i : ℕ) + 1 then (Real.sqrt (lam i) * g i) * u i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : (i : ℕ) + 1 < k
      · simp [hi, not_le.mpr hi]
      · simp [hi, not_lt.mp hi]; ring
    have hhead : (∑ i : Fin p, if (i : ℕ) + 1 < k then g i * (Real.sqrt (lam i) * u i) else 0) ≤
        r * Real.sqrt (∑ i : Fin p, if (i : ℕ) + 1 < k then (g i) ^ 2 else 0) := by
      let a : Fin p → ℝ := fun i ↦ if (i : ℕ) + 1 < k then g i else 0
      let b : Fin p → ℝ := fun i ↦ if (i : ℕ) + 1 < k then Real.sqrt (lam i) * u i else 0
      have hab : (∑ i : Fin p, if (i : ℕ) + 1 < k then g i * (Real.sqrt (lam i) * u i) else 0) =
          ∑ i : Fin p, a i * b i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [a, b]; split_ifs <;> ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
      have ha_sq : ∑ i : Fin p, a i ^ 2 =
          ∑ i : Fin p, if (i : ℕ) + 1 < k then (g i) ^ 2 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [a]; split_ifs <;> simp
      have hb_sq : ∑ i : Fin p, b i ^ 2 ≤ r ^ 2 := by
        have h1 : ∑ i : Fin p, b i ^ 2 ≤ ∑ i : Fin p, (Real.sqrt (lam i) * u i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          dsimp [b]; split_ifs
          · exact le_rfl
          · simp [sq_nonneg]
        have h2 : ∑ i : Fin p, (Real.sqrt (lam i) * u i) ^ 2 = ‖D.toEuclideanLin u‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
            Real.norm_eq_abs, mul_pow, sq_abs]
        exact h1.trans (h2.trans_le (pow_le_pow_left₀ (norm_nonneg _) hDu_norm 2))
      have hprod : (∑ i : Fin p, a i * b i) ^ 2 ≤
          (r * Real.sqrt (∑ i : Fin p, a i ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc (∑ i : Fin p, a i * b i) ^ 2 ≤ (∑ i : Fin p, a i ^ 2) * (∑ i : Fin p, b i ^ 2) := hcs
          _ ≤ (∑ i : Fin p, a i ^ 2) * r ^ 2 :=
              mul_le_mul_of_nonneg_left hb_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = r ^ 2 * ∑ i : Fin p, a i ^ 2 := mul_comm _ _
      rw [hab, ← ha_sq]
      have hrhs_nn : 0 ≤ r * Real.sqrt (∑ i : Fin p, a i ^ 2) :=
        mul_nonneg hr.le (Real.sqrt_nonneg _)
      exact le_of_sq_le_sq hprod hrhs_nn
    have htail : (∑ i : Fin p, if k ≤ (i : ℕ) + 1 then (Real.sqrt (lam i) * g i) * u i else 0) ≤
        Real.sqrt (∑ i : Fin p, if k ≤ (i : ℕ) + 1 then lam i * (g i) ^ 2 else 0) := by
      let a : Fin p → ℝ := fun i ↦ if k ≤ (i : ℕ) + 1 then Real.sqrt (lam i) * g i else 0
      let b : Fin p → ℝ := fun i ↦ if k ≤ (i : ℕ) + 1 then u i else 0
      have hab : (∑ i : Fin p, if k ≤ (i : ℕ) + 1 then (Real.sqrt (lam i) * g i) * u i else 0) =
          ∑ i : Fin p, a i * b i :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [a, b]; split_ifs <;> ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
      have ha_sq : ∑ i : Fin p, a i ^ 2 =
          ∑ i : Fin p, if k ≤ (i : ℕ) + 1 then lam i * (g i) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [a]; split_ifs
        · rw [mul_pow, Real.sq_sqrt (sortedEigenvalue_nonneg hS i)]
        · simp
      have hb_sq : ∑ i : Fin p, b i ^ 2 ≤ 1 := by
        have h1 : ∑ i : Fin p, b i ^ 2 ≤ ∑ i : Fin p, (u i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          dsimp [b]; split_ifs
          · exact le_rfl
          · simp [sq_nonneg]
        have h2 : ∑ i : Fin p, (u i) ^ 2 = ‖u‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
        exact h1.trans (h2.trans_le (by nlinarith [norm_nonneg u]))
      have hprod : (∑ i : Fin p, a i * b i) ^ 2 ≤
          (Real.sqrt (∑ i : Fin p, a i ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc (∑ i : Fin p, a i * b i) ^ 2 ≤ (∑ i : Fin p, a i ^ 2) * (∑ i : Fin p, b i ^ 2) := hcs
          _ ≤ (∑ i : Fin p, a i ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hb_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = ∑ i : Fin p, a i ^ 2 := mul_one _
      rw [hab, ← ha_sq]
      exact le_of_sq_le_sq hprod (Real.sqrt_nonneg _)
    dsimp only
    rw [hinner, hsplit]
    exact add_le_add hhead htail
  have hF_int : Integrable F (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    have himg_ne : ((CFC.sqrt S).toEuclideanLin '' B).Nonempty := hB_ne.image _
    have himg_bdd : Bornology.IsBounded ((CFC.sqrt S).toEuclideanLin '' B) :=
      (CFC.sqrt S).toEuclideanLin.toContinuousLinearMap.lipschitzWith.isBounded_image hB_bdd
    have hF_eq : F = fun g ↦ sSup ((fun v ↦ ⟪g, v⟫_ℝ) '' ((CFC.sqrt S).toEuclideanLin '' B)) := by
      funext g; simp only [F, Set.image_image]
    rw [hF_eq]
    exact integrable_sSup_inner_stdGaussian himg_ne himg_bdd
  have hcoord_sq_int : ∀ i : Fin p,
      Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ (g i) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    intro i
    have hmem := memLp_inner_four_stdGaussian (EuclideanSpace.single i (1 : ℝ))
    have hsq : MemLp (fun g : EuclideanSpace ℝ (Fin p) ↦
        ⟪EuclideanSpace.single i (1 : ℝ), g⟫_ℝ ^ 2) 2
        (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
      have : ENNReal.HolderTriple 4 4 2 := ⟨by
        have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
        rw [h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
      exact (hmem.mul hmem).ae_eq (.of_forall fun _ ↦ by simp [sq])
    have heq : (fun g : EuclideanSpace ℝ (Fin p) ↦ (g i) ^ 2) =
        fun g ↦ ⟪EuclideanSpace.single i (1 : ℝ), g⟫_ℝ ^ 2 := by
      funext g; simp [PiLp.inner_apply, EuclideanSpace.single]
    rw [heq]
    exact hsq.integrable one_le_two
  have hsqrt_le_int : ∀ (w : Fin p → ℝ), (∀ i, 0 ≤ w i) →
      Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦
        Real.sqrt (∑ i : Fin p, w i * (g i) ^ 2)) (stdGaussian (EuclideanSpace ℝ (Fin p))) ∧
      ∫ g, Real.sqrt (∑ i : Fin p, w i * (g i) ^ 2)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) ≤
        Real.sqrt (∑ i : Fin p, w i) := by
    intro w hw
    let f : EuclideanSpace ℝ (Fin p) → ℝ := fun g ↦ ∑ i : Fin p, w i * (g i) ^ 2
    have hf_nn : ∀ g, 0 ≤ f g := fun g ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
    have hf_int : Integrable f (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
      integrable_finsetSum _ fun i _ ↦ (hcoord_sq_int i).const_mul (w i)
    have hsqrt_int : Integrable (fun g ↦ Real.sqrt (f g))
        (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
      refine Integrable.mono' (hf_int.add (integrable_const (1 : ℝ))) ?_ (.of_forall fun g ↦ ?_)
      · exact (Continuous.sqrt (continuous_finsetSum _ fun i _ ↦
          continuous_const.mul ((PiLp.continuous_apply 2 _ i).pow 2))).aestronglyMeasurable
      · simp only [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [Real.sq_sqrt (hf_nn g), sq_nonneg (Real.sqrt (f g) - 1)]
    have hsq_mem : MemLp (fun g ↦ Real.sqrt (f g)) 2 (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
      (memLp_two_iff_integrable_sq hsqrt_int.aestronglyMeasurable).mpr <| by
        have hsq_eq : (fun g ↦ Real.sqrt (f g) ^ 2) = f := funext fun g ↦ Real.sq_sqrt (hf_nn g)
        rw [hsq_eq]
        exact hf_int
    have hjensen : (∫ g, Real.sqrt (f g) ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))) ^ 2 ≤
        ∫ g, f g ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) := by
      have hvar : 0 ≤ Var[fun g ↦ Real.sqrt (f g); stdGaussian (EuclideanSpace ℝ (Fin p))] :=
        variance_nonneg _ _
      rw [variance_eq_sub hsq_mem] at hvar
      have hsq_eq : (fun g ↦ Real.sqrt (f g) ^ 2) = f := funext fun g ↦ Real.sq_sqrt (hf_nn g)
      simp only [Pi.pow_apply] at hvar
      rw [hsq_eq] at hvar
      linarith
    have hint_f : ∫ g, f g ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) = ∑ i : Fin p, w i := by
      rw [integral_finsetSum _ fun i _ ↦ (hcoord_sq_int i).const_mul (w i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]
      have hcoord : ∫ g : EuclideanSpace ℝ (Fin p), (g i) ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) = 1 := by
        have heq : (fun g : EuclideanSpace ℝ (Fin p) ↦ (g i) ^ 2) =
            fun g ↦ ⟪EuclideanSpace.single i (1 : ℝ), g⟫_ℝ ^ 2 := by
          funext g; simp [PiLp.inner_apply, EuclideanSpace.single]
        rw [heq, integral_inner_sq_stdGaussian]
        simp
      rw [hcoord, mul_one]
    refine ⟨hsqrt_int, ?_⟩
    rw [← Real.sqrt_sq (integral_nonneg fun g ↦ Real.sqrt_nonneg (f g))]
    exact Real.sqrt_le_sqrt (hjensen.trans_eq hint_f)
  let w₁ : Fin p → ℝ := fun i ↦ if (i : ℕ) + 1 < k then 1 else 0
  let w₂ : Fin p → ℝ := fun i ↦ if k ≤ (i : ℕ) + 1 then lam i else 0
  have hw₁ : ∀ i, 0 ≤ w₁ i := fun i ↦ by dsimp [w₁]; split_ifs <;> norm_num
  have hw₂ : ∀ i, 0 ≤ w₂ i := fun i ↦ by
    dsimp [w₂]; split_ifs
    · exact sortedEigenvalue_nonneg hS i
    · exact le_rfl
  obtain ⟨hint1, hle1⟩ := hsqrt_le_int w₁ hw₁
  obtain ⟨hint2, hle2⟩ := hsqrt_le_int w₂ hw₂
  have hG_eq : G = fun g ↦ r * Real.sqrt (∑ i : Fin p, w₁ i * (g i) ^ 2) +
      Real.sqrt (∑ i : Fin p, w₂ i * (g i) ^ 2) := by
    funext g; dsimp [G, w₁, w₂]
    refine congr_arg₂ (· + ·) ?_ ?_
    · exact congr_arg (r * Real.sqrt ·) (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring)
    · exact congr_arg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring)
  have hG_int : Integrable G (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    rw [hG_eq]; exact (hint1.const_mul r).add hint2
  have hrot_eq : ∫ g, F g ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) =
      ∫ g, F (Q.toEuclideanLin g) ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    have hmap := map_toEuclideanCLM_stdGaussian_of_orthogonal hQQt
    conv_lhs => rw [← hmap]
    exact integral_map (by fun_prop) (by rw [hmap]; exact hF_int.aestronglyMeasurable)
  have hFq_int : Integrable (fun g ↦ F (Q.toEuclideanLin g))
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    have hmap := map_toEuclideanCLM_stdGaussian_of_orthogonal hQQt
    rw [← hmap] at hF_int
    exact (integrable_map_measure hF_int.aestronglyMeasurable (by fun_prop)).mp hF_int
  have hsum_w1 : ∑ i : Fin p, w₁ i ≤ ((k - 1 : ℕ) : ℝ) := by
    have hcard : (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) + 1 < k).card ≤ k - 1 := by
      have hinj : (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) + 1 < k).image Fin.val ⊆
          Finset.range (k - 1) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_range]; omega
      calc (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) + 1 < k).card
          = ((Finset.univ.filter fun i : Fin p ↦ (i : ℕ) + 1 < k).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range (k - 1)).card := Finset.card_le_card hinj
        _ = k - 1 := Finset.card_range (k - 1)
    have hsum : ∑ i : Fin p, w₁ i =
        ((Finset.univ.filter fun i : Fin p ↦ (i : ℕ) + 1 < k).card : ℝ) := by
      simp [w₁]
    rw [hsum]
    exact_mod_cast hcard
  have hsum_w2 : ∑ i : Fin p, w₂ i = tailEigenSum hS k := rfl
  calc ∫ g, F g ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
      = ∫ g, F (Q.toEuclideanLin g) ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) := hrot_eq
    _ ≤ ∫ g, G g ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) :=
        integral_mono hFq_int hG_int hF_rot
    _ = r * ∫ g, Real.sqrt (∑ i : Fin p, w₁ i * (g i) ^ 2)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) +
        ∫ g, Real.sqrt (∑ i : Fin p, w₂ i * (g i) ^ 2)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) := by
        rw [hG_eq, integral_add (hint1.const_mul r) hint2, integral_const_mul]
    _ ≤ r * Real.sqrt (∑ i : Fin p, w₁ i) + Real.sqrt (∑ i : Fin p, w₂ i) :=
        add_le_add (mul_le_mul_of_nonneg_left hle1 hr.le) hle2
    _ ≤ r * Real.sqrt ((k - 1 : ℕ) : ℝ) + Real.sqrt (tailEigenSum hS k) := by
        rw [hsum_w2]
        exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_w1) hr.le) le_rfl

/-- Local Rademacher complexity upper bound for `euclideanSeminorm` under `N(0, S)`. -/
theorem localRadComplexity_euclidean_le {n p : ℕ} (hn : 0 < n)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    localRadComplexity (euclideanSeminorm p) (multivariateGaussian 0 S) n r ≤
      Real.sqrt n * (r * Real.sqrt ((k - 1 : ℕ) : ℝ) + Real.sqrt (tailEigenSum hS k)) := by
  let B : Set (EuclideanSpace ℝ (Fin p)) :=
    localRadSet (euclideanSeminorm p) (multivariateGaussian 0 S) r
  have hB_eq : B = {h | ‖h‖ ≤ 1 ∧ ‖(CFC.sqrt S).toEuclideanLin h‖ ≤ r} := by
    ext h; simp [B, mem_localRadSet_iff, predNorm_multivariateGaussian_zero_eq]
  have hB_ne : B.Nonempty := ⟨0, by simp [hB_eq, hr.le]⟩
  have hB_bdd : Bornology.IsBounded B :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin p))) (r := 1)).subset
      fun h hh ↦ by
        rw [hB_eq] at hh
        simpa [Metric.mem_closedBall, dist_zero_right] using hh.1
  rw [localRadComplexity_def]
  have hsym := integral_expect_rademacher_sup_multivariateGaussian hn hS hB_ne hB_bdd
  rw [hsym, hB_eq]
  exact mul_le_mul_of_nonneg_left (integral_sSup_inner_sqrt_l2Ball_le hS k hr) (Real.sqrt_nonneg _)

/-- **Step 3**: whenever `k - 1 ≤ (γ² / 4) * n`, the local Rademacher fixed-point set is nonempty
and `localRadFixedPoint (euclideanSeminorm p) (multivariateGaussian 0 S) n γ ≤
(2 / γ) * √(r_k(S) / n)`. -/
theorem localRadFixedPoint_euclidean_le {n p : ℕ} (hn : 0 < n)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {γ : ℝ} (hγ : 0 < γ)
    {k : ℕ} (hk : ((k - 1 : ℕ) : ℝ) ≤ (γ ^ 2 / 4) * (n : ℝ)) :
    ({r : ℝ | 0 < r ∧ localRadComplexity (euclideanSeminorm p) (multivariateGaussian 0 S) n r ≤
        γ * (n : ℝ) * r}).Nonempty ∧
      localRadFixedPoint (euclideanSeminorm p) (multivariateGaussian 0 S) n γ ≤
        (2 / γ) * Real.sqrt (tailEigenSum hS k / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_k : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ (γ / 2) * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ γ / 2), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have : (γ / 2) ^ 2 * (n : ℝ) = (γ ^ 2 / 4) * (n : ℝ) := by ring
    linarith
  have hvalid : ∀ {r : ℝ}, 0 < r → (2 / γ) * Real.sqrt (tailEigenSum hS k / (n : ℝ)) ≤ r →
      localRadComplexity (euclideanSeminorm p) (multivariateGaussian 0 S) n r ≤
        γ * (n : ℝ) * r := by
    intro r hr hge
    have hcomp := localRadComplexity_euclidean_le hn hS k hr
    have h1 : Real.sqrt n * (r * Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤ (γ / 2) * (n : ℝ) * r := by
      calc Real.sqrt n * (r * Real.sqrt ((k - 1 : ℕ) : ℝ))
          ≤ Real.sqrt n * (r * ((γ / 2) * Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqrt_k hr.le) (Real.sqrt_nonneg _)
        _ = (γ / 2) * (Real.sqrt n * Real.sqrt n) * r := by ring
        _ = (γ / 2) * (n : ℝ) * r := by rw [Real.mul_self_sqrt hn_pos.le]
    have h2 : Real.sqrt n * Real.sqrt (tailEigenSum hS k) ≤ (γ / 2) * (n : ℝ) * r := by
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ (γ / 2) * (n : ℝ))
      have hlhs : (γ / 2) * (n : ℝ) * ((2 / γ) * Real.sqrt (tailEigenSum hS k / (n : ℝ))) =
          Real.sqrt n * Real.sqrt (tailEigenSum hS k) := by
        rw [Real.sqrt_div (tailEigenSum_nonneg hS k)]
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          (Real.mul_self_sqrt hn_pos.le).symm
        calc (γ / 2) * (n : ℝ) * ((2 / γ) * (Real.sqrt (tailEigenSum hS k) / Real.sqrt (n : ℝ)))
            = (γ / 2) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
                ((2 / γ) * (Real.sqrt (tailEigenSum hS k) / Real.sqrt (n : ℝ))) := by rw [← hsq]
          _ = Real.sqrt (n : ℝ) * Real.sqrt (tailEigenSum hS k) := by
              field_simp [hγ.ne', hsn]
      linarith
    linarith
  have hne : ({r : ℝ | 0 < r ∧ localRadComplexity (euclideanSeminorm p)
      (multivariateGaussian 0 S) n r ≤ γ * (n : ℝ) * r}).Nonempty := by
    let r₁ : ℝ := (2 / γ) * Real.sqrt (tailEigenSum hS k / (n : ℝ)) + 1
    exact ⟨r₁, by positivity, hvalid (by positivity) (by linarith)⟩
  refine ⟨hne, ?_⟩
  rcases eq_or_lt_of_le (tailEigenSum_nonneg hS k) with h0 | hpos
  · rw [← h0, zero_div, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hmem : ε ∈ {r : ℝ | 0 < r ∧ localRadComplexity (euclideanSeminorm p)
        (multivariateGaussian 0 S) n r ≤ γ * (n : ℝ) * r} := by
      refine ⟨hε, hvalid hε ?_⟩
      rw [← h0, zero_div, Real.sqrt_zero, mul_zero]
      exact hε.le
    rw [localRadFixedPoint_def]
    exact csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ hmem
  · let r₀ : ℝ := (2 / γ) * Real.sqrt (tailEigenSum hS k / (n : ℝ))
    have hr₀ : 0 < r₀ := by positivity
    rw [localRadFixedPoint_def]
    exact csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ ⟨hr₀, hvalid hr₀ le_rfl⟩

end LocalRademacherEuclidean

end Papers.arxiv_2012_00807
