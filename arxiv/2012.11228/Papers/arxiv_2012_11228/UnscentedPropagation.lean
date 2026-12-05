module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Menzen, Manon Kok, Kim Batselier,
   "Alternating Linear Scheme in a Bayesian Framework for Low-Rank Tensor Approximation",
   arXiv:2012.11228, https://arxiv.org/abs/2012.11228, DOI: https://doi.org/10.1137/20m1386414.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Filtering.UnscentedTransform
public import Papers.arxiv_2012_11228.Defs
public import Papers.arxiv_2012_11228.TensorTrainMatrix

/-!
# Unscented Sigma-Point Propagation in Tensor-Train Format

Formalization of the stacked TT-core parameter space, the nonlinear contraction map `f_T`,
block-diagonal TT-core Gaussian laws, single-core sigma-point localization, literature UT
parameter choices (`α = 0.001`, `κ = 3 - M`, `β = 2`), and TTm sigma-point group propagation
`A_+`, `A_-` of Section 5 (`5_UT.tex`, lines 1–86, including `TikZ/fig_UT_nonlinfun.tex`,
`TikZ/fig_UT_propagation.tex`, `TikZ/fig_UT_mean.tex` left, and Algorithm 5.1 `alg:UTalg`
Steps 1–3) of Clara Menzen, Manon Kok, and Kim Batselier, *Alternating Linear Scheme in a
Bayesian Framework for Low-Rank Tensor Approximation* (`arXiv:2012.11228`).

## Main declarations

* **Stacked TT-core parameter space, equivalences, and nonlinear TT map `f_T` (`eq:g`,
  `eq:UT_fT`, `fig:UT_nonlinfun`)**:
  `TTCoreIdx`, `TTParamIdx`, `card_ttCoreIdx`, `card_ttParamIdx`, `ttCoreFinEquiv`,
  `ttParamFinEquiv`, `ttStackEquiv`, `ttCoresLinearEquiv`, `ttNonlinearMap`,
  `ttNonlinearMapFin`, `exists_ttNonlinearMap_add_ne`, `not_exists_linearMap_eq_ttNonlinearMap`.
* **Block-diagonal TT-core Gaussian law, literature UT parameters, and single-core sigma-point
  localization (`eq:sigmapoints1`–`eq:sigmapoints3`, `eq:weights`, `eq:g`)**:
  `add_utLambda_literature`, `add_utLambda_literature_pos`, `utSideWeight_literature_pos`,
  `utCovWeight0_literature`, `utCovWeight0_unit_alpha_pos`, `ttStackedGaussian`,
  `integral_ttStackedGaussian`, `covMatrix_ttStackedGaussian`,
  `blockDiagonal'_cfcSqrt_mul_transpose`, `ttCoreCholeskyFactor`,
  `ttCoreCholeskyFactor_mul_transpose`, `blockDiagonal'_ttCoreCholeskyFactor_mul_transpose`,
  `utSigmaPointTT`, `utSigmaPointTT_blockDiagonal'_inl_cores_ne`,
  `utSigmaPointTT_blockDiagonal'_inr_cores_ne`, `coreVec_utSigmaPointTT_blockDiagonal'_inl_same`,
  `coreVec_utSigmaPointTT_blockDiagonal'_inr_same`.
* **Iterated TTm direct sums and propagated sigma-point matrices `A_+`, `A_-`
  (`eq:sigmamatrix1`, `eq:sigmamatrix2`, `fig:UT_propagation`, `fig:UT_mean` left)**:
  `iterSumRank`, `TTMatrix.sumFamily`, `TTMatrix.evalMatrix_sumFamily`, `ttFinMean`,
  `ttFinFactor`, `utPosMatrix_ttFinMean_eq_sum`, `utNegMatrix_ttFinMean_eq_sum`,
  `utPosSummandTTMatrix`, `utNegSummandTTMatrix`, `utPosTTMatrix`, `utNegTTMatrix`,
  `utMean_ttFinMean_eq`, `utCov_ttFinMean_eq`, `evalMatrix_utPosTTMatrix_singleColIdx`,
  `evalMatrix_utPosTTMatrix_singleColIdx_eq_fin`, `evalMatrix_utNegTTMatrix_singleColIdx`,
  `evalMatrix_utNegTTMatrix_singleColIdx_eq_fin`.

## Source correspondence

* `5_UT.tex` (`arXiv:2012.11228`):
  , , ,
  ,  (including line 24 literature parameters),
  , , , ,
  , ,  (left),
  and  (Steps 1–3).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Matrix TensorTrain
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2012_11228

/-! ### 1. Stacked TT-Core Parameter Space, Equivalences, and Nonlinear TT Map `f_T` -/

section ParameterSpace

/-- Column-major coordinate index type `Fin (r_{p+1}) × Fin (I_p) × Fin (r_p)` of core `p`. -/
abbrev TTCoreIdx {d : ℕ} (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (p : Fin d) : Type :=
  Fin (r p.succ) × Fin (I p) × Fin (r p.castSucc)

/-- Stacked TT parameter index type `(p : Fin d) × TTCoreIdx I r p` indexing `m = [m_1; …; m_d]`. -/
abbrev TTParamIdx (d : ℕ) (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) : Type :=
  (p : Fin d) × TTCoreIdx I r p

/-- Cardinality of `TTCoreIdx I r p` is `r_p * I_p * r_{p+1}`. -/
theorem card_ttCoreIdx {d : ℕ} (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (p : Fin d) :
    Fintype.card (TTCoreIdx I r p) = r p.castSucc * I p * r p.succ := by
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- Total scalar parameter count `Fintype.card (TTParamIdx d I r) = storageCount d I r`. -/
theorem card_ttParamIdx (d : ℕ) (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) :
    Fintype.card (TTParamIdx d I r) = storageCount d I r := by
  rw [Fintype.card_sigma, storageCount_def]
  exact Finset.sum_congr rfl fun p _ ↦ card_ttCoreIdx I r p

/-- Explicit column-major bijection `TTCoreIdx I r p ≃ Fin (r_p * I_p * r_{p+1})`. -/
def ttCoreFinEquiv {d : ℕ} (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (p : Fin d) :
    TTCoreIdx I r p ≃ Fin (r p.castSucc * I p * r p.succ) :=
  ((Equiv.prodCongrRight fun _ ↦ finProdFinEquiv).trans finProdFinEquiv).trans (finCongr (by ring))

theorem ttCoreFinEquiv_def {d : ℕ} (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (p : Fin d) :
    ttCoreFinEquiv I r p =
      ((Equiv.prodCongrRight fun _ ↦ finProdFinEquiv).trans finProdFinEquiv).trans
        (finCongr (by ring)) := by rfl

@[simp, grind =] theorem val_ttCoreFinEquiv {d : ℕ} (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ)
    (p : Fin d) (β : Fin (r p.succ)) (s : Fin (I p)) (α_idx : Fin (r p.castSucc)) :
    (ttCoreFinEquiv I r p (β, s, α_idx) : ℕ) =
      (α_idx.1 + r p.castSucc * s.1) + I p * r p.castSucc * β.1 := by rfl

/-- Explicit block-ordered bijection `TTParamIdx d I r ≃ Fin (storageCount d I r)`. -/
def ttParamFinEquiv (d : ℕ) (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) :
    TTParamIdx d I r ≃ Fin (storageCount d I r) :=
  ((Equiv.sigmaCongrRight (ttCoreFinEquiv I r)).trans finSigmaFinEquiv).trans
    (finCongr (storageCount_def d I r).symm)

theorem ttParamFinEquiv_def (d : ℕ) (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) :
    ttParamFinEquiv d I r =
      ((Equiv.sigmaCongrRight (ttCoreFinEquiv I r)).trans finSigmaFinEquiv).trans
        (finCongr (storageCount_def d I r).symm) := by rfl

@[simp, grind =] theorem val_ttParamFinEquiv (d : ℕ) (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ)
    (p : Fin d) (c : TTCoreIdx I r p) :
    (ttParamFinEquiv d I r ⟨p, c⟩ : ℕ) =
      (∑ i : Fin p.1, r (Fin.castLE p.2.le i).castSucc * I (Fin.castLE p.2.le i) *
        r (Fin.castLE p.2.le i).succ) + (ttCoreFinEquiv I r p c : ℕ) := by
  simp [ttParamFinEquiv_def]

section StackEquivs
variable {d : ℕ}

/-- Equivalence packing a `TTDecomposition d I r R` into its stacked vectorized core vector. -/
def ttStackEquiv (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (R : Type*) :
    TTDecomposition d I r R ≃ (TTParamIdx d I r → R) where
  toFun T x := coreVec (T.cores x.1) x.2
  invFun x := ⟨fun p α_idx s β ↦ x ⟨p, (β, s, α_idx)⟩⟩
  left_inv _ := by ext; rfl
  right_inv _ := by funext ⟨_, ⟨_, _, _⟩⟩; rfl

theorem ttStackEquiv_def (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (R : Type*)
    (T : TTDecomposition d I r R) (x : TTParamIdx d I r) :
    ttStackEquiv I r R T x = coreVec (T.cores x.1) x.2 := by rfl

/-- Bundled `R`-linear equivalence between tuples of TT cores and `TTParamIdx d I r → R`. -/
def ttCoresLinearEquiv (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (R : Type*) [Semiring R] :
    ((p : Fin d) → Fin (r p.castSucc) → Fin (I p) → Fin (r p.succ) → R) ≃ₗ[R]
      (TTParamIdx d I r → R) where
  toFun cores x := coreVec (cores x.1) x.2
  invFun x p α_idx s β := x ⟨p, (β, s, α_idx)⟩
  map_add' _ _ := by funext ⟨_, ⟨_, _, _⟩⟩; rfl
  map_smul' _ _ := by funext ⟨_, ⟨_, _, _⟩⟩; rfl
  left_inv _ := by funext _ _ _ _; rfl
  right_inv _ := by funext ⟨_, ⟨_, _, _⟩⟩; rfl

theorem ttCoresLinearEquiv_def (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (R : Type*) [Semiring R]
    (cores : (p : Fin d) → Fin (r p.castSucc) → Fin (I p) → Fin (r p.succ) → R)
    (x : TTParamIdx d I r) : ttCoresLinearEquiv I r R cores x = coreVec (cores x.1) x.2 := by rfl

section SimpLemmas
variable {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}

@[simp, grind =] theorem ttStackEquiv_apply (T : TTDecomposition d I r R) (p : Fin d)
    (c : TTCoreIdx I r p) : ttStackEquiv I r R T ⟨p, c⟩ = coreVec (T.cores p) c := by rfl

@[simp, grind =] theorem ttStackEquiv_symm_cores (x : TTParamIdx d I r → R) (p : Fin d)
    (α_idx : Fin (r p.castSucc)) (s : Fin (I p)) (β : Fin (r p.succ)) :
    ((ttStackEquiv I r R).symm x).cores p α_idx s β = x ⟨p, (β, s, α_idx)⟩ := by rfl

@[simp, grind =] theorem coreVec_ttStackEquiv_symm_cores (x : TTParamIdx d I r → R) (p : Fin d) :
    coreVec (((ttStackEquiv I r R).symm x).cores p) = fun c ↦ x ⟨p, c⟩ := by rfl

@[simp, grind =] theorem ttCoresLinearEquiv_apply [Semiring R]
    (cores : (p : Fin d) → Fin (r p.castSucc) → Fin (I p) → Fin (r p.succ) → R)
    (p : Fin d) (c : TTCoreIdx I r p) :
    ttCoresLinearEquiv I r R cores ⟨p, c⟩ = coreVec (cores p) c := by rfl

@[simp, grind =] theorem ttCoresLinearEquiv_symm_apply [Semiring R] (x : TTParamIdx d I r → R)
    (p : Fin d) (α_idx : Fin (r p.castSucc)) (s : Fin (I p)) (β : Fin (r p.succ)) :
    (ttCoresLinearEquiv I r R).symm x p α_idx s β = x ⟨p, (β, s, α_idx)⟩ := by rfl

end SimpLemmas
end StackEquivs

section NonlinearMap
variable {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]

/-- Nonlinear vector-to-tensor contraction map `f_T : (TTParamIdx d I r → ℝ) → (((p : Fin d) →
Fin (I p)) → ℝ)` unpacking a stacked parameter vector into TT cores and contracting them. -/
def ttNonlinearMap (x : TTParamIdx d I r → ℝ) : ((p : Fin d) → Fin (I p)) → ℝ :=
  ((ttStackEquiv I r ℝ).symm x).eval

theorem ttNonlinearMap_def (x : TTParamIdx d I r → ℝ) :
    ttNonlinearMap x = ((ttStackEquiv I r ℝ).symm x).eval := by rfl

theorem ttNonlinearMap_apply (x : TTParamIdx d I r → ℝ) (idx : (p : Fin d) → Fin (I p)) :
    ttNonlinearMap x idx = ((ttStackEquiv I r ℝ).symm x).eval idx := by rfl

@[simp, grind =] theorem ttNonlinearMap_ttStackEquiv (T : TTDecomposition d I r ℝ) :
    ttNonlinearMap (ttStackEquiv I r ℝ T) = T.eval := by
  rw [ttNonlinearMap_def, Equiv.symm_apply_apply]

/-- Flat `Fin (storageCount d I r)`-indexed nonlinear TT contraction map `f_T`. -/
def ttNonlinearMapFin (v : Fin (storageCount d I r) → ℝ) : ((p : Fin d) → Fin (I p)) → ℝ :=
  ttNonlinearMap (I := I) (r := r) (v ∘ ttParamFinEquiv d I r)

theorem ttNonlinearMapFin_def (v : Fin (storageCount d I r) → ℝ) :
    ttNonlinearMapFin (I := I) (r := r) v =
      ttNonlinearMap (I := I) (r := r) (v ∘ ttParamFinEquiv d I r) := by rfl

@[simp, grind =] theorem ttNonlinearMapFin_comp_symm (x : TTParamIdx d I r → ℝ) :
    ttNonlinearMapFin (I := I) (r := r) (x ∘ (ttParamFinEquiv d I r).symm) = ttNonlinearMap x := by
  rw [ttNonlinearMapFin_def]; congr 1; ext p; simp

end NonlinearMap

/-- **Genuine nonlinearity of `ttNonlinearMap`**: on `d = 2`, `I = ![2, 2]`, `r = fun _ ↦ 1`,
there exist parameter vectors `x, y` with `ttNonlinearMap x + ttNonlinearMap y ≠ ttNonlinearMap
(x + y)`. -/
theorem exists_ttNonlinearMap_add_ne :
    ∃ x y : TTParamIdx 2 ![2, 2] (fun _ ↦ 1) → ℝ,
      ttNonlinearMap x + ttNonlinearMap y ≠ ttNonlinearMap (x + y) := by
  let x : TTParamIdx 2 ![2, 2] (fun _ ↦ 1) → ℝ := fun _ ↦ 1
  let idx₀ : (p : Fin 2) → Fin (![2, 2] p) := fun p ↦ ⟨0, by fin_cases p <;> decide⟩
  refine ⟨x, x, fun h ↦ ?_⟩
  have h00 := congr_fun h idx₀
  have hc (c : ℝ) : ttNonlinearMap (fun _ : TTParamIdx 2 ![2, 2] (fun _ ↦ 1) ↦ c) =
      Matrix.outerProd (fun (_ : Fin 2) (_ : Fin _) ↦ c) := by
    have heq : (ttStackEquiv ![2, 2] (fun _ ↦ 1) ℝ).symm (fun _ ↦ c) =
        TTDecomposition.ofOuterProd (fun (_ : Fin 2) (_ : Fin _) ↦ c) := by ext; simp
    rw [ttNonlinearMap_def, heq, TTDecomposition.eval_ofOuterProd]
  have hxx : x + x = fun _ ↦ (2 : ℝ) := by ext; simp [x]; norm_num
  rw [Pi.add_apply, hxx, hc 1, hc 2, Matrix.outerProd_apply, Matrix.outerProd_apply] at h00
  simp at h00; norm_num at h00

/-- Consequently, `ttNonlinearMap` on `d = 2`, `I = ![2, 2]`, `r = fun _ ↦ 1` is not linear. -/
theorem not_exists_linearMap_eq_ttNonlinearMap :
    ¬ ∃ L : (TTParamIdx 2 ![2, 2] (fun _ ↦ 1) → ℝ) →ₗ[ℝ]
        (((p : Fin 2) → Fin (![2, 2] p)) → ℝ), ⇑L = ttNonlinearMap := by
  rintro ⟨L, hL⟩; obtain ⟨x, y, hne⟩ := exists_ttNonlinearMap_add_ne
  exact hne (by rw [← hL, L.map_add])

end ParameterSpace

/-! ### 2. Literature UT Parameters, Block-Diagonal TT Gaussian Law, and Localization -/

section LiteratureParameters

/-- At the literature scaled-UT choice `α = 1 / 1000`, `κ = 3 - M` (`5_UT.tex` line 24),
`M + utLambda M (1 / 1000) (3 - M) = 3 / 1000000` for every parameter count `M : ℕ`. -/
theorem add_utLambda_literature (M : ℕ) :
    (M : ℝ) + utLambda M (1 / 1000) (3 - (M : ℝ)) = 3 / 1000000 :=
  utSpread_default_eq M

/-- Positivity of `M + utLambda M (1 / 1000) (3 - M)` for every `M : ℕ` (`5_UT.tex` line 24). -/
theorem add_utLambda_literature_pos (M : ℕ) :
    0 < (M : ℝ) + utLambda M (1 / 1000) (3 - (M : ℝ)) :=
  utSpread_default_pos M

/-- Off-center sigma-point weight positivity under `α = 1 / 1000`, `κ = 3 - M`. -/
theorem utSideWeight_literature_pos (M : ℕ) :
    0 < utSideWeight M (utLambda M (1 / 1000) (3 - (M : ℝ))) :=
  utSideWeight_pos (add_utLambda_literature_pos M)

/-- Exact closed form of the central covariance weight `utCovWeight0` under the literature
parameters `α = 1 / 1000`, `κ = 3 - M`, `β = 2` (`5_UT.tex` line 24). -/
theorem utCovWeight0_literature (M : ℕ) :
    utCovWeight0 M (utLambda M (1 / 1000) (3 - (M : ℝ))) (1 / 1000) 2 =
      4 - 1 / 1000000 - (1000000 / 3) * (M : ℝ) := by
  rw [utCovWeight0_def, utMeanWeight0_def, add_utLambda_literature, utLambda_def]; ring

/-- At `α = 1`, `κ = 0`, `β = 2` (unscaled spread `λ = 0`), `0 < utCovWeight0` for every `M`. -/
theorem utCovWeight0_unit_alpha_pos (M : ℕ) :
    0 < utCovWeight0 M (utLambda M 1 0) 1 2 := by
  have hlam : utLambda M 1 0 = 0 := by rw [utLambda_def]; ring
  rw [hlam, utCovWeight0_def, utMeanWeight0_zero]; norm_num

end LiteratureParameters

section StackedGaussian
variable {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}

/-- Joint stacked multivariate Gaussian distribution `𝓝([m_1; …; m_d], diag(P_1, …, P_d))` on
`EuclideanSpace ℝ (TTParamIdx d I r)` formed from statistically independent TT-core Gaussians. -/
noncomputable def ttStackedGaussian (m : TTDecomposition d I r ℝ)
    (P : (p : Fin d) → Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ) :
    Measure (EuclideanSpace ℝ (TTParamIdx d I r)) :=
  multivariateGaussian (WithLp.toLp 2 (ttStackEquiv I r ℝ m)) (Matrix.blockDiagonal' P)

theorem ttStackedGaussian_def (m : TTDecomposition d I r ℝ)
    (P : (p : Fin d) → Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ) :
    ttStackedGaussian m P =
      multivariateGaussian (WithLp.toLp 2 (ttStackEquiv I r ℝ m))
        (Matrix.blockDiagonal' P) := by rfl

/-- Bochner expectation of `ttStackedGaussian m P` recovers the stacked core mean vector. -/
@[simp] theorem integral_ttStackedGaussian (m : TTDecomposition d I r ℝ)
    (P : (p : Fin d) → Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ) :
    ∫ x, x ∂ttStackedGaussian m P = WithLp.toLp 2 (ttStackEquiv I r ℝ m) := by
  rw [ttStackedGaussian_def, integral_id_multivariateGaussian]

/-- When every core covariance `P p` is positive semidefinite, `TauCeti.covMatrix` of
`ttStackedGaussian m P` equals `Matrix.blockDiagonal' P`. -/
theorem covMatrix_ttStackedGaussian (m : TTDecomposition d I r ℝ)
    {P : (p : Fin d) → Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ}
    (hP : ∀ p, (P p).PosSemidef) :
    TauCeti.covMatrix (ttStackedGaussian m P) = Matrix.blockDiagonal' P := by
  rw [ttStackedGaussian_def]
  exact TauCeti.Probability.covMatrix_multivariateGaussian _
    (ProbabilityTheory.posSemidef_utBlockDiagonal_iff.mpr hP)

/-- Block-diagonal `CFC.sqrt` factorization when all core covariances `P p` are PSD. -/
theorem blockDiagonal'_cfcSqrt_mul_transpose
    {P : (p : Fin d) → Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ}
    (hP : ∀ p, (P p).PosSemidef) :
    Matrix.blockDiagonal' (fun p ↦ CFC.sqrt (P p)) *
      (Matrix.blockDiagonal' (fun p ↦ CFC.sqrt (P p)))ᵀ = Matrix.blockDiagonal' P := by
  rw [ProbabilityTheory.utBlockDiagonal_mul_transpose]
  congr 1; funext p; exact (hP p).sqrt_mul_transpose_sqrt

/-- Per-core Cholesky square-root factor on `TTCoreIdx I r p` pulled back from `TauCeti.cholesky`
along `ttCoreFinEquiv I r p` for a positive-definite core covariance `P`. -/
noncomputable def ttCoreCholeskyFactor (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (p : Fin d)
    {P : Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ} (hP : P.PosDef) :
    Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ :=
  let e := ttCoreFinEquiv I r p
  let hPfin : (P.submatrix e.symm e.symm).PosDef := hP.submatrix e.symm.injective
  (TauCeti.cholesky ⟨⟨P.submatrix e.symm e.symm,
    Matrix.isHermitian_iff_isSelfAdjoint.1 hPfin.1⟩, hPfin⟩).1.submatrix e e

theorem ttCoreCholeskyFactor_def (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (p : Fin d)
    {P : Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ} (hP : P.PosDef) :
    ttCoreCholeskyFactor I r p hP =
      let e := ttCoreFinEquiv I r p
      let hPfin : (P.submatrix e.symm e.symm).PosDef := hP.submatrix e.symm.injective
      (TauCeti.cholesky ⟨⟨P.submatrix e.symm e.symm,
        Matrix.isHermitian_iff_isSelfAdjoint.1 hPfin.1⟩, hPfin⟩).1.submatrix e e := by rfl

/-- Reconstruction identity `L_p * L_pᵀ = P` for `ttCoreCholeskyFactor`. -/
theorem ttCoreCholeskyFactor_mul_transpose (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (p : Fin d)
    {P : Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ} (hP : P.PosDef) :
    ttCoreCholeskyFactor I r p hP * (ttCoreCholeskyFactor I r p hP)ᵀ = P := by
  rw [ttCoreCholeskyFactor_def]; dsimp only
  let e := ttCoreFinEquiv I r p
  let Pfin := P.submatrix e.symm e.symm
  let hPfin : Pfin.PosDef := hP.submatrix e.symm.injective
  let A : TauCeti.PosDefMatrix (r p.castSucc * I p * r p.succ) :=
    ⟨⟨Pfin, Matrix.isHermitian_iff_isSelfAdjoint.1 hPfin.1⟩, hPfin⟩
  change (TauCeti.cholesky A).1.submatrix e e * ((TauCeti.cholesky A).1.submatrix e e)ᵀ = P
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, TauCeti.cholesky_mul_transpose A]
  ext c₁ c₂; change Pfin (e c₁) (e c₂) = P c₁ c₂; simp [Pfin]

/-- Block-diagonal Cholesky square-root factorization for positive-definite core covariances. -/
theorem blockDiagonal'_ttCoreCholeskyFactor_mul_transpose
    {P : (p : Fin d) → Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ} (hP : ∀ p, (P p).PosDef) :
    Matrix.blockDiagonal' (fun p ↦ ttCoreCholeskyFactor I r p (hP p)) *
      (Matrix.blockDiagonal' (fun p ↦ ttCoreCholeskyFactor I r p (hP p)))ᵀ =
      Matrix.blockDiagonal' P := by
  rw [ProbabilityTheory.utBlockDiagonal_mul_transpose]
  congr 1; funext p; exact ttCoreCholeskyFactor_mul_transpose I r p (hP p)

/-- Unpacked TT decomposition corresponding to sigma point `s : UTIdx (TTParamIdx d I r)`. -/
noncomputable def utSigmaPointTT (m : TTDecomposition d I r ℝ)
    (L : Matrix (TTParamIdx d I r) (TTParamIdx d I r) ℝ) (lam : ℝ)
    (s : UTIdx (TTParamIdx d I r)) : TTDecomposition d I r ℝ :=
  (ttStackEquiv I r ℝ).symm (utSigmaPoint (ttStackEquiv I r ℝ m) L lam s)

theorem utSigmaPointTT_def (m : TTDecomposition d I r ℝ)
    (L : Matrix (TTParamIdx d I r) (TTParamIdx d I r) ℝ) (lam : ℝ)
    (s : UTIdx (TTParamIdx d I r)) :
    utSigmaPointTT m L lam s =
      (ttStackEquiv I r ℝ).symm (utSigmaPoint (ttStackEquiv I r ℝ m) L lam s) := by rfl

@[simp, grind =] theorem utSigmaPointTT_none (m : TTDecomposition d I r ℝ)
    (L : Matrix (TTParamIdx d I r) (TTParamIdx d I r) ℝ) (lam : ℝ) :
    utSigmaPointTT m L lam none = m := by
  rw [utSigmaPointTT_def, utSigmaPoint_none, Equiv.symm_apply_apply]

section Localization
variable (m : TTDecomposition d I r ℝ)
  (L : (p : Fin d) → Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ) (lam : ℝ)

/-- **Single-core sigma-point localization (`+` branch)**: for `Matrix.blockDiagonal' L`, the
positive sigma point indexed by `⟨p, c⟩` leaves every TT core `q ≠ p` equal to `m.cores q`. -/
theorem utSigmaPointTT_blockDiagonal'_inl_cores_ne {p q : Fin d} (hq : q ≠ p)
    (c : TTCoreIdx I r p) :
    (utSigmaPointTT m (Matrix.blockDiagonal' L) lam (some (Sum.inl ⟨p, c⟩))).cores q =
      m.cores q := by
  ext α_idx s β; rw [utSigmaPointTT_def, ttStackEquiv_symm_cores,
    utSigmaPoint_blockDiagonal'_inl_ne (ttStackEquiv I r ℝ m) L lam hq c (β, s, α_idx),
    ttStackEquiv_apply, coreVec_apply]

/-- **Single-core sigma-point localization (`-` branch)**: for `Matrix.blockDiagonal' L`, the
negative sigma point indexed by `⟨p, c⟩` leaves every TT core `q ≠ p` equal to `m.cores q`. -/
theorem utSigmaPointTT_blockDiagonal'_inr_cores_ne {p q : Fin d} (hq : q ≠ p)
    (c : TTCoreIdx I r p) :
    (utSigmaPointTT m (Matrix.blockDiagonal' L) lam (some (Sum.inr ⟨p, c⟩))).cores q =
      m.cores q := by
  ext α_idx s β; rw [utSigmaPointTT_def, ttStackEquiv_symm_cores,
    utSigmaPoint_blockDiagonal'_inr_ne (ttStackEquiv I r ℝ m) L lam hq c (β, s, α_idx),
    ttStackEquiv_apply, coreVec_apply]

/-- Active-core perturbation formula (`+` branch) at `q = p` under `Matrix.blockDiagonal' L`. -/
theorem coreVec_utSigmaPointTT_blockDiagonal'_inl_same (p : Fin d) (c : TTCoreIdx I r p) :
    coreVec ((utSigmaPointTT m (Matrix.blockDiagonal' L) lam (some (Sum.inl ⟨p, c⟩))).cores p) =
      coreVec (m.cores p) +
        Real.sqrt ((storageCount d I r : ℝ) + lam) • fun c' ↦ L p c' c := by
  ext c'; rw [utSigmaPointTT_def, coreVec_ttStackEquiv_symm_cores]; dsimp only
  rw [utSigmaPoint_blockDiagonal'_inl_eq (ttStackEquiv I r ℝ m) L lam p c c', card_ttParamIdx,
    ttStackEquiv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Active-core perturbation formula (`-` branch) at `q = p` under `Matrix.blockDiagonal' L`. -/
theorem coreVec_utSigmaPointTT_blockDiagonal'_inr_same (p : Fin d) (c : TTCoreIdx I r p) :
    coreVec ((utSigmaPointTT m (Matrix.blockDiagonal' L) lam (some (Sum.inr ⟨p, c⟩))).cores p) =
      coreVec (m.cores p) -
        Real.sqrt ((storageCount d I r : ℝ) + lam) • fun c' ↦ L p c' c := by
  ext c'; rw [utSigmaPointTT_def, coreVec_ttStackEquiv_symm_cores]; dsimp only
  rw [utSigmaPoint_blockDiagonal'_inr_eq (ttStackEquiv I r ℝ m) L lam p c c', card_ttParamIdx,
    ttStackEquiv_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

end Localization
end StackedGaussian

/-! ### 3. Iterated TTm Sums, Sigma-Point Matrices `A_+`, `A_-`, and TTm Propagation -/

section IteratedSumRank

/-- Bond-rank profile of a `K`-term finite TT/TTm direct sum of rank-`r` summands: `1` at `K = 0`,
`r` at `K = 1`, and `sumRank (iterSumRank r (K + 1)) r` inductively (`K * r k` internally). -/
def iterSumRank {d : ℕ} (r : Fin (d + 1) → ℕ) : ℕ → Fin (d + 1) → ℕ
  | 0 => fun _ ↦ 1 | 1 => r | K + 2 => sumRank (iterSumRank r (K + 1)) r

@[simp, grind =] theorem iterSumRank_zero {d : ℕ} (r : Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    iterSumRank r 0 k = 1 := by rfl

@[simp, grind =] theorem iterSumRank_one {d : ℕ} (r : Fin (d + 1) → ℕ) :
    iterSumRank r 1 = r := by rfl

/-- Left boundary value `iterSumRank r K 0 = 1` whenever `r 0 = 1`. -/
theorem iterSumRank_zero_of_eq_one {d : ℕ} {r : Fin (d + 1) → ℕ} (hr0 : r 0 = 1) :
    ∀ K : ℕ, iterSumRank r K 0 = 1
  | 0 => rfl | 1 => hr0 | _ + 2 => sumRank_zero _ _

/-- Right boundary value `iterSumRank r K (Fin.last d) = 1` whenever `r (Fin.last d) = 1`. -/
theorem iterSumRank_last_of_eq_one {d : ℕ} {r : Fin (d + 1) → ℕ} (hrd : r (Fin.last d) = 1) :
    ∀ K : ℕ, iterSumRank r K (Fin.last d) = 1
  | 0 => rfl | 1 => hrd | _ + 2 => sumRank_last _ _

/-- Interior bond rank of `iterSumRank r K` for `0 < K` and `0 < k < d` equals `K * r k`. -/
theorem iterSumRank_interior {d : ℕ} (r : Fin (d + 1) → ℕ) {K : ℕ} (hK : 0 < K)
    {k : Fin (d + 1)} (hk0 : k.1 ≠ 0) (hkd : k.1 ≠ d) : iterSumRank r K k = K * r k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  induction m with
  | zero => change r k = 1 * r k; simp
  | succ m ih =>
    change sumRank (iterSumRank r (m + 1)) r k = (m + 2) * r k
    rw [sumRank_interior _ _ hk0 hkd, ih (Nat.succ_pos m)]; simp only [Nat.succ_eq_add_one]; ring

/-- Left boundary rank of `iterSumRank r K` is nonzero whenever `[NeZero (r 0)]`. -/
instance instNeZeroIterSumRankZero {d : ℕ} (r : Fin (d + 1) → ℕ) [NeZero (r 0)] :
    ∀ K : ℕ, NeZero (iterSumRank r K 0)
  | 0 => ⟨one_ne_zero⟩ | 1 => inferInstanceAs (NeZero (r 0))
  | K + 2 => instNeZeroSumRankZero (iterSumRank r (K + 1)) r

/-- Right boundary rank of `iterSumRank r K` is nonzero whenever `[NeZero (r (Fin.last d))]`. -/
instance instNeZeroIterSumRankLast {d : ℕ} (r : Fin (d + 1) → ℕ) [NeZero (r (Fin.last d))] :
    ∀ K : ℕ, NeZero (iterSumRank r K (Fin.last d))
  | 0 => ⟨one_ne_zero⟩ | 1 => inferInstanceAs (NeZero (r (Fin.last d)))
  | K + 2 => instNeZeroSumRankLast (iterSumRank r (K + 1)) r

end IteratedSumRank

namespace TTMatrix

/-- Finite TTm direct sum of `F : Fin K → TTMatrix d I J r R`, returning the rank-`1` zero TTm
when `K = 0`. -/
def sumFamily {d : ℕ} {I J : Fin d → ℕ} {R : Type*} [AddZeroClass R] {r : Fin (d + 1) → ℕ}
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    {K : ℕ} → (Fin K → TTMatrix d I J r R) → TTMatrix d I J (iterSumRank r K) R
  | 0, _ => ⟨fun _ _ _ _ _ ↦ 0⟩ | 1, F => F 0
  | K + 2, F =>
      (sumFamily hr0 hrd (K := K + 1) (fun i ↦ F i.castSucc)).add (F (Fin.last (K + 1)))
        (iterSumRank_zero_of_eq_one hr0 (K + 1)) (iterSumRank_last_of_eq_one hrd (K + 1)) hr0 hrd

private lemma evalMatrix_zero_cores {d : ℕ} {I J : Fin d → ℕ} {R : Type*} [Semiring R]
    (hd : 0 < d) : (⟨fun _ _ _ _ _ ↦ 0⟩ : TTMatrix d I J (fun _ ↦ 1) R).evalMatrix = 0 := by
  let Z : TTMatrix d I J (fun _ ↦ 1) R := ⟨fun _ _ _ _ _ ↦ 0⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  ext i j; rw [TTMatrix.evalMatrix_apply, TTMatrix.prefixMat_succ]
  have hs : Z.slice ⟨k, Nat.lt_succ_self k⟩ (i ⟨k, Nat.lt_succ_self k⟩)
      (j ⟨k, Nat.lt_succ_self k⟩) = 0 := by ext α β; simp [Z]
  change (Z.prefixMat k (Nat.le_succ k) i j * Z.slice ⟨k, Nat.lt_succ_self k⟩
    (i ⟨k, Nat.lt_succ_self k⟩) (j ⟨k, Nat.lt_succ_self k⟩)) _ _ = 0
  rw [hs, Matrix.mul_zero, Matrix.zero_apply]

/-- Evaluating `TTMatrix.sumFamily` yields `∑ k : Fin K, (F k).evalMatrix` whenever `0 < d`. -/
theorem evalMatrix_sumFamily {d : ℕ} {I J : Fin d → ℕ} {R : Type*} [Semiring R]
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hd : 0 < d) :
    ∀ {K : ℕ} (F : Fin K → TTMatrix d I J r R),
      (sumFamily hr0 hrd F).evalMatrix = ∑ k : Fin K, (F k).evalMatrix
  | 0, _ => by rw [Finset.univ_eq_empty, Finset.sum_empty]; exact evalMatrix_zero_cores hd
  | 1, F => by rw [Fin.sum_univ_one]; rfl
  | K + 2, F => by
      change ((sumFamily hr0 hrd (fun i : Fin (K + 1) ↦ F i.castSucc)).add
        (F (Fin.last (K + 1))) _ _ _ _).evalMatrix = _
      rw [TTMatrix.evalMatrix_add _ _ _ _ _ _ hd,
        evalMatrix_sumFamily hr0 hrd hd (fun i : Fin (K + 1) ↦ F i.castSucc),
        Fin.sum_univ_castSucc (f := fun k : Fin (K + 2) ↦ (F k).evalMatrix)]

end TTMatrix

section SigmaPointPropagation
variable {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}

/-- Flat `Fin (storageCount d I r)`-reindexed mean vector via `(ttParamFinEquiv d I r).symm`. -/
def ttFinMean (m : TTParamIdx d I r → ℝ) : Fin (storageCount d I r) → ℝ :=
  m ∘ (ttParamFinEquiv d I r).symm

theorem ttFinMean_def (m : TTParamIdx d I r → ℝ) :
    ttFinMean m = m ∘ (ttParamFinEquiv d I r).symm := by rfl

@[simp, grind =] theorem ttFinMean_apply (m : TTParamIdx d I r → ℝ)
    (k : Fin (storageCount d I r)) : ttFinMean m k = m ((ttParamFinEquiv d I r).symm k) := by rfl

/-- Flat `Fin (storageCount d I r)`-reindexed covariance square-root factor. -/
def ttFinFactor (L : Matrix (TTParamIdx d I r) (TTParamIdx d I r) ℝ) :
    Matrix (Fin (storageCount d I r)) (Fin (storageCount d I r)) ℝ :=
  L.submatrix (ttParamFinEquiv d I r).symm (ttParamFinEquiv d I r).symm

theorem ttFinFactor_def (L : Matrix (TTParamIdx d I r) (TTParamIdx d I r) ℝ) :
    ttFinFactor L = L.submatrix (ttParamFinEquiv d I r).symm (ttParamFinEquiv d I r).symm := by rfl

@[simp, grind =] theorem ttFinFactor_apply (L : Matrix (TTParamIdx d I r) (TTParamIdx d I r) ℝ)
    (j k : Fin (storageCount d I r)) :
    ttFinFactor L j k =
      L ((ttParamFinEquiv d I r).symm j) ((ttParamFinEquiv d I r).symm k) := by rfl

section WithMeanAndFactor
variable (m : TTParamIdx d I r → ℝ) (L : Matrix (TTParamIdx d I r) (TTParamIdx d I r) ℝ) (lam : ℝ)

/-- Compatibility of flat sigma point `x^{(k+1)}` (`utSigmaPointFin`) with `utSigmaPoint`. -/
theorem utSigmaPointFin_ttFinMean_inl (k : Fin (storageCount d I r)) :
    utSigmaPointFin (ttFinMean m) (ttFinFactor L) lam ⟨k.1 + 1, by omega⟩ ∘
        ttParamFinEquiv d I r =
      utSigmaPoint m L lam (some (Sum.inl ((ttParamFinEquiv d I r).symm k))) := by
  ext x; rw [Function.comp_apply, utSigmaPointFin_inl, utSigmaPoint_inl, card_ttParamIdx]; simp

/-- Compatibility of flat sigma point `x^{(M+k+1)}` (`utSigmaPointFin`) with `utSigmaPoint`. -/
theorem utSigmaPointFin_ttFinMean_inr (k : Fin (storageCount d I r)) :
    utSigmaPointFin (ttFinMean m) (ttFinFactor L) lam
        ⟨storageCount d I r + k.1 + 1, by omega⟩ ∘ ttParamFinEquiv d I r =
      utSigmaPoint m L lam (some (Sum.inr ((ttParamFinEquiv d I r).symm k))) := by
  ext x; rw [Function.comp_apply, utSigmaPointFin_inr, utSigmaPoint_inr, card_ttParamIdx]; simp

/-- Outer-product decomposition `A_+ = ∑_{k=1}^M x^{(k)} e_kᵀ` of `utPosMatrix` on `Fin M`. -/
theorem utPosMatrix_ttFinMean_eq_sum :
    utPosMatrix (ttFinMean m) (ttFinFactor L) lam =
      ∑ k : Fin (storageCount d I r), Matrix.vecMulVec
        (utSigmaPointFin (ttFinMean m) (ttFinFactor L) lam ⟨k.1 + 1, by omega⟩)
        (Pi.single k 1) := by
  rw [utPosMatrix_eq_sum_vecMulVec]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [utSigmaPointFin_def, utIdxFinEquiv_symm_inl]

/-- Outer-product decomposition `A_- = ∑_{k=1}^M x^{(M+k)} e_kᵀ` of `utNegMatrix` on `Fin M`. -/
theorem utNegMatrix_ttFinMean_eq_sum :
    utNegMatrix (ttFinMean m) (ttFinFactor L) lam =
      ∑ k : Fin (storageCount d I r), Matrix.vecMulVec
        (utSigmaPointFin (ttFinMean m) (ttFinFactor L) lam
          ⟨storageCount d I r + k.1 + 1, by omega⟩) (Pi.single k 1) := by
  rw [utNegMatrix_eq_sum_vecMulVec]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [utSigmaPointFin_def, utIdxFinEquiv_symm_inr]

/-- Single propagated positive sigma-point TTm summand `S^{(k+1)} e_kᵀ`. -/
noncomputable def utPosSummandTTMatrix (k : Fin (storageCount d I r)) :
    TTMatrix d I (TTMatrix.singleColDim d (storageCount d I r)) r ℝ :=
  TTMatrix.ofTTVecOuterVec ((ttStackEquiv I r ℝ).symm
    (utSigmaPoint m L lam (some (Sum.inl ((ttParamFinEquiv d I r).symm k))))) (Pi.single k 1)

theorem utPosSummandTTMatrix_def (k : Fin (storageCount d I r)) :
    utPosSummandTTMatrix m L lam k = TTMatrix.ofTTVecOuterVec ((ttStackEquiv I r ℝ).symm
      (utSigmaPoint m L lam (some (Sum.inl ((ttParamFinEquiv d I r).symm k)))))
      (Pi.single k 1) := by rfl

/-- Single propagated negative sigma-point TTm summand `S^{(M+k+1)} e_kᵀ`. -/
noncomputable def utNegSummandTTMatrix (k : Fin (storageCount d I r)) :
    TTMatrix d I (TTMatrix.singleColDim d (storageCount d I r)) r ℝ :=
  TTMatrix.ofTTVecOuterVec ((ttStackEquiv I r ℝ).symm
    (utSigmaPoint m L lam (some (Sum.inr ((ttParamFinEquiv d I r).symm k))))) (Pi.single k 1)

theorem utNegSummandTTMatrix_def (k : Fin (storageCount d I r)) :
    utNegSummandTTMatrix m L lam k = TTMatrix.ofTTVecOuterVec ((ttStackEquiv I r ℝ).symm
      (utSigmaPoint m L lam (some (Sum.inr ((ttParamFinEquiv d I r).symm k)))))
      (Pi.single k 1) := by rfl

/-- Propagated positive sigma-point TTm `∑_{k=1}^M S^{(k)} e_kᵀ` (`fig:UT_mean` left). -/
noncomputable def utPosTTMatrix (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    TTMatrix d I (TTMatrix.singleColDim d (storageCount d I r))
      (iterSumRank r (storageCount d I r)) ℝ :=
  TTMatrix.sumFamily hr0 hrd (utPosSummandTTMatrix m L lam)

theorem utPosTTMatrix_def (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    utPosTTMatrix m L lam hr0 hrd =
      TTMatrix.sumFamily hr0 hrd (utPosSummandTTMatrix m L lam) := by rfl

/-- Propagated negative sigma-point TTm `∑_{k=1}^M S^{(M+k)} e_kᵀ` (`fig:UT_mean` left). -/
noncomputable def utNegTTMatrix (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    TTMatrix d I (TTMatrix.singleColDim d (storageCount d I r))
      (iterSumRank r (storageCount d I r)) ℝ :=
  TTMatrix.sumFamily hr0 hrd (utNegSummandTTMatrix m L lam)

theorem utNegTTMatrix_def (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    utNegTTMatrix m L lam hr0 hrd =
      TTMatrix.sumFamily hr0 hrd (utNegSummandTTMatrix m L lam) := by rfl

end WithMeanAndFactor

private lemma evalMatrix_sumFamily_outer_single [NeZero (r 0)] [NeZero (r (Fin.last d))]
    {M : ℕ} (T : Fin M → TTDecomposition d I r ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) (idx : (p : Fin d) → Fin (I p)) (k : Fin M) :
    (TTMatrix.sumFamily hr0 hrd (fun j ↦ TTMatrix.ofTTVecOuterVec (T j) (Pi.single j 1))).evalMatrix
        idx (TTMatrix.singleColIdx k) = (T k).eval idx := by
  rw [TTMatrix.evalMatrix_sumFamily hr0 hrd hd, Matrix.sum_apply, Finset.sum_eq_single k]
  · rw [TTMatrix.evalMatrix_ofTTVecOuterVec _ _ hd, TTMatrix.singleColIdx_zero,
      Pi.single_eq_same, one_mul]
  · intro j _ hjk; rw [TTMatrix.evalMatrix_ofTTVecOuterVec _ _ hd, TTMatrix.singleColIdx_zero,
      Pi.single_eq_of_ne' hjk, zero_mul]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

section PropagationEval
variable [NeZero (r 0)] [NeZero (r (Fin.last d))]
  (m : TTParamIdx d I r → ℝ) (L : Matrix (TTParamIdx d I r) (TTParamIdx d I r) ℝ) (lam : ℝ)

/-- Reindexing invariance of `ProbabilityTheory.utMean` between `TTParamIdx` and `Fin M`. -/
theorem utMean_ttFinMean_eq :
    utMean (ttFinMean m) (ttFinFactor L) lam (ttNonlinearMapFin (I := I) (r := r)) =
      utMean m L lam ttNonlinearMap := by
  rw [utMean_eq_three_parts, utMean_eq_three_parts, Fintype.card_fin, card_ttParamIdx,
    ttFinMean_def, ttNonlinearMapFin_comp_symm]; congr 1
  · congr 1; rw [← (ttParamFinEquiv d I r).symm.sum_comp]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← utSigmaPointFin_utIdxFinEquiv, utIdxFinEquiv_inl, ttNonlinearMapFin_def,
        ← ttFinMean_def, utSigmaPointFin_ttFinMean_inl]
  · rw [← (ttParamFinEquiv d I r).symm.sum_comp]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← utSigmaPointFin_utIdxFinEquiv, utIdxFinEquiv_inr, ttNonlinearMapFin_def,
        ← ttFinMean_def, utSigmaPointFin_ttFinMean_inr]

/-- Reindexing invariance of `ProbabilityTheory.utCov` between `TTParamIdx` and `Fin M`. -/
theorem utCov_ttFinMean_eq (α β : ℝ) :
    utCov (ttFinMean m) (ttFinFactor L) lam α β (ttNonlinearMapFin (I := I) (r := r)) =
      utCov m L lam α β ttNonlinearMap := by
  rw [utCov_eq_three_parts, utCov_eq_three_parts, utMean_ttFinMean_eq, Fintype.card_fin,
    card_ttParamIdx, show ttNonlinearMapFin (I := I) (r := r) (ttFinMean m) = ttNonlinearMap m
      by rw [ttFinMean_def, ttNonlinearMapFin_comp_symm]]; congr 1
  · congr 1; rw [← (ttParamFinEquiv d I r).symm.sum_comp]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← utSigmaPointFin_utIdxFinEquiv, utIdxFinEquiv_inl, ttNonlinearMapFin_def,
        utSigmaPointFin_ttFinMean_inl]
  · rw [← (ttParamFinEquiv d I r).symm.sum_comp]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← utSigmaPointFin_utIdxFinEquiv, utIdxFinEquiv_inr, ttNonlinearMapFin_def,
        utSigmaPointFin_ttFinMean_inr]

/-- **Exact columnwise evaluation (`+` group)**: column `TTMatrix.singleColIdx k` of
`utPosTTMatrix` equals the `k`-th positive propagated sigma point `S^{(k+1)}`. -/
theorem evalMatrix_utPosTTMatrix_singleColIdx (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) (idx : (p : Fin d) → Fin (I p)) (k : Fin (storageCount d I r)) :
    (utPosTTMatrix m L lam hr0 hrd).evalMatrix idx (TTMatrix.singleColIdx k) =
      ttNonlinearMap (utSigmaPoint m L lam (some (Sum.inl ((ttParamFinEquiv d I r).symm k))))
        idx := by
  rw [utPosTTMatrix_def, ttNonlinearMap_apply]
  exact evalMatrix_sumFamily_outer_single _ hr0 hrd hd idx k

/-- Flat `Fin (storageCount d I r)` form of `evalMatrix_utPosTTMatrix_singleColIdx`. -/
theorem evalMatrix_utPosTTMatrix_singleColIdx_eq_fin (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) (idx : (p : Fin d) → Fin (I p)) (k : Fin (storageCount d I r)) :
    (utPosTTMatrix m L lam hr0 hrd).evalMatrix idx (TTMatrix.singleColIdx k) =
      ttNonlinearMapFin (I := I) (r := r)
        (utSigmaPointFin (ttFinMean m) (ttFinFactor L) lam ⟨k.1 + 1, by omega⟩) idx := by
  rw [evalMatrix_utPosTTMatrix_singleColIdx m L lam hr0 hrd hd idx k, ttNonlinearMapFin_def,
    utSigmaPointFin_ttFinMean_inl]

/-- **Exact columnwise evaluation (`-` group)**: column `TTMatrix.singleColIdx k` of
`utNegTTMatrix` equals the `k`-th negative propagated sigma point `S^{(M+k+1)}`. -/
theorem evalMatrix_utNegTTMatrix_singleColIdx (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) (idx : (p : Fin d) → Fin (I p)) (k : Fin (storageCount d I r)) :
    (utNegTTMatrix m L lam hr0 hrd).evalMatrix idx (TTMatrix.singleColIdx k) =
      ttNonlinearMap (utSigmaPoint m L lam (some (Sum.inr ((ttParamFinEquiv d I r).symm k))))
        idx := by
  rw [utNegTTMatrix_def, ttNonlinearMap_apply]
  exact evalMatrix_sumFamily_outer_single _ hr0 hrd hd idx k

/-- Flat `Fin (storageCount d I r)` form of `evalMatrix_utNegTTMatrix_singleColIdx`. -/
theorem evalMatrix_utNegTTMatrix_singleColIdx_eq_fin (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) (idx : (p : Fin d) → Fin (I p)) (k : Fin (storageCount d I r)) :
    (utNegTTMatrix m L lam hr0 hrd).evalMatrix idx (TTMatrix.singleColIdx k) =
      ttNonlinearMapFin (I := I) (r := r)
        (utSigmaPointFin (ttFinMean m) (ttFinFactor L) lam
          ⟨storageCount d I r + k.1 + 1, by omega⟩) idx := by
  rw [evalMatrix_utNegTTMatrix_singleColIdx m L lam hr0 hrd hd idx k, ttNonlinearMapFin_def,
    utSigmaPointFin_ttFinMean_inr]

end PropagationEval
end SigmaPointPropagation

end Papers.arxiv_2012_11228
