module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Cosentino, Randall Balestriero,
   Yanis Bahroun, Anirvan Sengupta, Richard Baraniuk, Behnaam Aazhang, "Interpretable Image
   Clustering via Diffeomorphism-Aware K-Means", arXiv:2012.09743 (v1),
   https://arxiv.org/abs/2012.09743. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Thin-Plate Spline Interpolation and Bilinear Image Resampling
Formalizes the Thin-Plate Spline (TPS) coordinate map and bilinear image resampling operator from
`arXiv:2012.09743v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **TPS profile**: `tpsProfile` ($U(r) = r^2 \log(r^2) = 2\phi_2(|r|)$) & `planarL1Dist`.
2. **Bending energy**: `tpsBendingEnergy`, `tpsRegularizedObjective`, and affine optimality.
3. **Saddle system**: `tpsSaddleMatrix`, `tpsCoordMap`, `RadialBasis` bridge, and witnesses.
4. **Resampling**: `bilinearInterp`, `paperLiteralBilinearInterp_const_ne_one`, & `tpsTransform`.
## Main declarations
 * `Papers.«arxiv-2012.09743».tpsProfile`, `Papers.«arxiv-2012.09743».planarL1Dist`,
   `Papers.«arxiv-2012.09743».tpsBendingEnergy`, `Papers.«arxiv-2012.09743».tpsSaddleMatrix`,
   `Papers.«arxiv-2012.09743».tpsCoordMap`, `Papers.«arxiv-2012.09743».tpsCoordMap_landmark`,
   `Papers.«arxiv-2012.09743».tpsCoordMap_affine_eq`,
   `Papers.«arxiv-2012.09743».squareGridLandmarks`,
   `Papers.«arxiv-2012.09743».isUnit_tpsSaddleMatrix_dist_and_planarL1Dist_squareGridLandmarks`,
   `Papers.«arxiv-2012.09743».nonAffine_tpsCoordMap_squareGridLandmarks`,
   `Papers.«arxiv-2012.09743».bilinearInterp`,
   `Papers.«arxiv-2012.09743».paperLiteralBilinearInterp_const_ne_one`,
   `Papers.«arxiv-2012.09743».tpsTransform`, `Papers.«arxiv-2012.09743».tpsTransform_self`.
## Source correspondence
`arXiv:2012.09743v1`: `cvpr.tex` Sec. 2 (Eq. (1)) and `appendix.tex` Sec. 10 (Eqs. (9)–(12) and
`appendix.tex:225-236`).
## Formalization Notes
1. **Bilinear Kronecker-delta exponents (`appendix.tex:230-233`, Sec. 10)**: $\Delta u^{\delta(t)}
   \Delta v^{\delta(h)}(1 - \Delta v)^{\delta(t-1)}(1 - \Delta u)^{\delta(h-1)}$ swaps both
   $t \leftrightarrow h$ and $\delta(t) \leftrightarrow \delta(t-1)$; `paperLiteralBilinearInterp`
   gives $91/100 \ne 1$ on constant-$1$ at $(3/2, 6/5)$ and $0 \ne 1$ on $e_{(0,0)}$ at $(1, 1)$.
2. **Non-collinearity & RHS transpose (`appendix.tex:181-213`, Sec. 10)**: $\mathcal{L}^{-1}$
requires
   non-collinear landmarks (`not_isUnit_tpsSaddleMatrix_of_collinear`); Eq. (12)
   writes $\mathcal{V}$ as $2 \times (\ell + 3)$ and repeats $W^{(x)}$ in
   row $2$ (`tpsRhsMatrix`).
-/
@[expose] public section

namespace Papers.arxiv_2012_09743

open MeasureTheory Set Function Matrix
open scoped Matrix Topology

/-- Reducible alias for the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
abbrev PlanarPt : Type := EuclideanSpace ℝ (Fin 2)
/-! ### 1. TPS Radial Basis Profile, Planar Distances, and Landmark Flattening -/

/-- The thin-plate spline radial profile $U(r) = r^2 \log(r^2)$, totalized to $0$ at $r = 0$. -/
noncomputable def tpsProfile (r : ℝ) : ℝ := r ^ 2 * Real.log (r ^ 2)
/-- Definitional formula for `tpsProfile`. -/
theorem tpsProfile_def (r : ℝ) : tpsProfile r = r ^ 2 * Real.log (r ^ 2) := rfl
/-- `tpsProfile` vanishes at $r = 0$. -/
@[simp, grind =] theorem tpsProfile_zero : tpsProfile 0 = 0 := by simp [tpsProfile_def]
/-- Evenness of `tpsProfile`. -/
@[simp, grind =] theorem tpsProfile_neg (r : ℝ) : tpsProfile (-r) = tpsProfile r := by
  simp [tpsProfile_def]
/-- Nonnegativity of `tpsProfile r` when $1 \le |r|$. -/
theorem tpsProfile_nonneg_of_one_le {r : ℝ} (hr : 1 ≤ |r|) : 0 ≤ tpsProfile r :=
  mul_nonneg (sq_nonneg r) (Real.log_nonneg (by nlinarith [sq_abs r]))
/-- Exact identity relating `tpsProfile` to `RadialBasis.polyharmonicProfile 2`. -/
theorem tpsProfile_eq_two_mul_polyharmonicProfile (r : ℝ) :
    tpsProfile r = 2 * RadialBasis.polyharmonicProfile 2 |r| := by
  rw [tpsProfile_def, RadialBasis.polyharmonicProfile_of_even even_two, ← sq_abs r, Real.log_pow]
  push_cast; ring
/-- Global continuity of `tpsProfile` on $\mathbb{R}$. -/
theorem continuous_tpsProfile : Continuous tpsProfile := by
  rw [funext tpsProfile_eq_two_mul_polyharmonicProfile]; exact continuous_const.mul
    ((RadialBasis.continuous_polyharmonicProfile (by norm_num)).comp continuous_abs)
/-- Smoothness of `tpsProfile` of arbitrary order at every nonzero radius $r \ne 0$. -/
theorem contDiffAt_tpsProfile (n : WithTop ℕ∞) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ n tpsProfile r := by
  rw [funext tpsProfile_def]
  exact (contDiffAt_id.pow 2).mul ((contDiffAt_id.pow 2).log (pow_ne_zero 2 hr))
/-- The planar $L^1$ distance $|p_0 - q_0| + |p_1 - q_1|$ on `PlanarPt`. -/
def planarL1Dist (p q : PlanarPt) : ℝ := |p 0 - q 0| + |p 1 - q 1|
/-- Definitional formula for `planarL1Dist`. -/
theorem planarL1Dist_def (p q : PlanarPt) : planarL1Dist p q = |p 0 - q 0| + |p 1 - q 1| := rfl
/-- Diagonal vanishing of `planarL1Dist`. -/
@[simp, grind =] theorem planarL1Dist_self (p : PlanarPt) : planarL1Dist p p = 0 := by
  simp [planarL1Dist_def]
/-- Symmetry of `planarL1Dist`. -/
theorem planarL1Dist_comm (p q : PlanarPt) : planarL1Dist p q = planarL1Dist q p := by
  rw [planarL1Dist_def, planarL1Dist_def, abs_sub_comm (p 0), abs_sub_comm (p 1)]
/-- Nonnegativity of `planarL1Dist`. -/
theorem planarL1Dist_nonneg (p q : PlanarPt) : 0 ≤ planarL1Dist p q := by
  rw [planarL1Dist_def]; positivity
/-- Joint continuity of `planarL1Dist`. -/
theorem continuous_planarL1Dist : Continuous (Function.uncurry planarL1Dist) :=
  ((((EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).continuous.comp continuous_fst).sub
    ((EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).continuous.comp continuous_snd)).abs).add
  ((((EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).continuous.comp continuous_fst).sub
    ((EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).continuous.comp continuous_snd)).abs)
/-- Linear equivalence flattening `Fin ℓ → PlanarPt` into `EuclideanSpace ℝ (Fin (2 * ℓ))`. -/
noncomputable def landmarkFlattenEquiv (ℓ : ℕ) :
    (Fin ℓ → PlanarPt) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * ℓ)) where
  toFun ν := WithLp.toLp 2 fun k ↦ ν (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  map_add' _ _ := by ext k; simp
  map_smul' _ _ := by ext k; simp
  invFun v i := WithLp.toLp 2 fun c ↦ v (finProdFinEquiv (c, i))
  left_inv ν := by ext i c; simp
  right_inv v := by ext k; exact congrArg (fun idx ↦ v idx) (finProdFinEquiv.apply_symm_apply k)

/-! ### 2. Planar Bending Energy and Regularized Variational TPS Objective -/

/-- Planar biharmonic bending integrand at `p`. -/
noncomputable def tpsBendingIntegrand (F : PlanarPt → PlanarPt) (p : PlanarPt) : ℝ :=
  let e₀ : PlanarPt := EuclideanSpace.single 0 1; let e₁ : PlanarPt := EuclideanSpace.single 1 1
  ‖iteratedFDeriv ℝ 2 F p ![e₀, e₀]‖ ^ 2 + 2 * ‖iteratedFDeriv ℝ 2 F p ![e₀, e₁]‖ ^ 2 +
    ‖iteratedFDeriv ℝ 2 F p ![e₁, e₁]‖ ^ 2
/-- Integral TPS bending energy over a planar domain `Ω`. -/
noncomputable def tpsBendingEnergy (Ω : Set PlanarPt) (F : PlanarPt → PlanarPt) : ℝ :=
  ∫ p in Ω, tpsBendingIntegrand F p
/-- Definitional formula for `tpsBendingEnergy`. -/
theorem tpsBendingEnergy_def (Ω : Set PlanarPt) (F : PlanarPt → PlanarPt) :
    tpsBendingEnergy Ω F = ∫ p in Ω, tpsBendingIntegrand F p := rfl
/-- Nonnegativity of `tpsBendingEnergy` over any domain `Ω`. -/
theorem tpsBendingEnergy_nonneg (Ω : Set PlanarPt) (F : PlanarPt → PlanarPt) :
    0 ≤ tpsBendingEnergy Ω F := integral_nonneg fun _ ↦ by unfold tpsBendingIntegrand; positivity
/-- Regularized variational TPS objective combining landmark mismatch and bending energy. -/
noncomputable def tpsRegularizedObjective {ℓ : ℕ} (Ω : Set PlanarPt) (lam : ℝ)
    (ν_s ν_t : Fin ℓ → PlanarPt) (F : PlanarPt → PlanarPt) : ℝ :=
  (∑ i : Fin ℓ, ‖ν_t i - F (ν_s i)‖ ^ 2) + lam * tpsBendingEnergy Ω F
/-- Definitional formula for `tpsRegularizedObjective`. -/
theorem tpsRegularizedObjective_def {ℓ : ℕ} (Ω : Set PlanarPt) (lam : ℝ)
    (ν_s ν_t : Fin ℓ → PlanarPt) (F : PlanarPt → PlanarPt) :
    tpsRegularizedObjective Ω lam ν_s ν_t F =
      (∑ i : Fin ℓ, ‖ν_t i - F (ν_s i)‖ ^ 2) + lam * tpsBendingEnergy Ω F := rfl
/-- Nonnegativity of `tpsRegularizedObjective` when $\lambda \ge 0$. -/
theorem tpsRegularizedObjective_nonneg {ℓ : ℕ} (Ω : Set PlanarPt) {lam : ℝ} (hlam : 0 ≤ lam)
    (ν_s ν_t : Fin ℓ → PlanarPt) (F : PlanarPt → PlanarPt) :
    0 ≤ tpsRegularizedObjective Ω lam ν_s ν_t F := add_nonneg
  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hlam (tpsBendingEnergy_nonneg Ω F))
/-- Every planar affine map has identically zero bending integrand. -/
@[simp] theorem tpsBendingIntegrand_affine (A : PlanarPt →ᵃ[ℝ] PlanarPt) (p : PlanarPt) :
    tpsBendingIntegrand A p = 0 := by
  let L : PlanarPt →L[ℝ] PlanarPt := A.linear.toContinuousLinearMap
  have hA : (A : PlanarPt → PlanarPt) = fun q ↦ L q + A 0 := by
    ext q c; simpa [L, vadd_eq_add, add_zero] using congrArg (fun v ↦ v c) (A.map_vadd 0 q)
  have hfderiv : fderiv ℝ (A : PlanarPt → PlanarPt) = fun _ ↦ L := by
    ext q v c; rw [hA, ((L.hasFDerivAt (x := q)).add_const (A 0)).fderiv]
  have h2 : ∀ m, iteratedFDeriv ℝ 2 (A : PlanarPt → PlanarPt) p m = 0 := fun m ↦ by
    rw [iteratedFDeriv_two_apply, hfderiv, fderiv_const_apply]; simp
  simp [tpsBendingIntegrand, h2]
/-- Every planar affine map has zero integral bending energy over any region `Ω`. -/
@[simp] theorem tpsBendingEnergy_affine (Ω : Set PlanarPt) (A : PlanarPt →ᵃ[ℝ] PlanarPt) :
    tpsBendingEnergy Ω A = 0 := by simp [tpsBendingEnergy_def]
/-- An affine map matching target landmarks achieves zero regularized TPS objective. -/
theorem tpsRegularizedObjective_affine_eq_zero {ℓ : ℕ} (Ω : Set PlanarPt) (lam : ℝ)
    {ν_s ν_t : Fin ℓ → PlanarPt} (A : PlanarPt →ᵃ[ℝ] PlanarPt) (hν : ∀ i, ν_t i = A (ν_s i)) :
    tpsRegularizedObjective Ω lam ν_s ν_t A = 0 := by simp [tpsRegularizedObjective_def, hν]
/-- Variational optimality of planar affine maps for affinely related landmark pairs. -/
theorem isMinOn_tpsRegularizedObjective_affine {ℓ : ℕ} (Ω : Set PlanarPt) {lam : ℝ}
    (hlam : 0 ≤ lam) {ν_s ν_t : Fin ℓ → PlanarPt} (A : PlanarPt →ᵃ[ℝ] PlanarPt)
    (hν : ∀ i, ν_t i = A (ν_s i)) :
    IsMinOn (tpsRegularizedObjective Ω lam ν_s ν_t) Set.univ A := fun F _ ↦ by
  rw [tpsRegularizedObjective_affine_eq_zero Ω lam A hν]
  exact tpsRegularizedObjective_nonneg Ω hlam ν_s ν_t F

/-! ### 3. TPS Block Saddle-Point System, Analytical Map, and `RadialBasis` Bridge -/

/-- The $\ell \times \ell$ TPS kernel matrix $\mathcal{K}$ from `tpsProfile ∘ distFn`. -/
noncomputable def tpsKernelMatrix {ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of fun i j ↦ tpsProfile (distFn (ν_s i) (ν_s j))
/-- Entry formula for `tpsKernelMatrix`. -/
@[simp, grind =] theorem tpsKernelMatrix_apply {ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (i j : Fin ℓ) :
    tpsKernelMatrix distFn ν_s i j = tpsProfile (distFn (ν_s i) (ν_s j)) := rfl
/-- Diagonal entries of `tpsKernelMatrix` vanish whenever `distFn` vanishes on the diagonal. -/
theorem tpsKernelMatrix_diag {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    (hDiag : ∀ p, distFn p p = 0) (ν_s : Fin ℓ → PlanarPt) (i : Fin ℓ) :
    tpsKernelMatrix distFn ν_s i i = 0 := by simp [hDiag]
/-- The $\ell \times 3$ planar affine design matrix $\mathcal{P}$ with row $i = [1, u_i, v_i]$. -/
def tpsDesignMatrix {ℓ : ℕ} (ν_s : Fin ℓ → PlanarPt) : Matrix (Fin ℓ) (Fin 3) ℝ :=
  Matrix.of fun i k ↦ ![1, ν_s i 0, ν_s i 1] k
/-- Entry formula for `tpsDesignMatrix`. -/
@[simp, grind =] theorem tpsDesignMatrix_apply {ℓ : ℕ} (ν_s : Fin ℓ → PlanarPt) (i : Fin ℓ)
    (k : Fin 3) : tpsDesignMatrix ν_s i k = ![1, ν_s i 0, ν_s i 1] k := rfl
/-- The $(\ell + 3) \times (\ell + 3)$ TPS saddle-point block matrix $\mathcal{L}$. -/
noncomputable def tpsSaddleMatrix {ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) : Matrix (Fin ℓ ⊕ Fin 3) (Fin ℓ ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (tpsKernelMatrix distFn ν_s) (tpsDesignMatrix ν_s) (tpsDesignMatrix ν_s)ᵀ 0
/-- Symmetry of `tpsSaddleMatrix` for any symmetric distance function. -/
theorem isSymm_tpsSaddleMatrix {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    (hSymm : ∀ p q, distFn p q = distFn q p) (ν_s : Fin ℓ → PlanarPt) :
    (tpsSaddleMatrix distFn ν_s).IsSymm :=
  Matrix.IsSymm.fromBlocks (by ext i j; simp [hSymm (ν_s j) (ν_s i)]) rfl Matrix.isSymm_zero
/-- The $2 \times (\ell + 3)$ target landmark row matrix $\mathcal{V}$. -/
def tpsTargetRowMatrix {ℓ : ℕ} (ν_t : Fin ℓ → PlanarPt) : Matrix (Fin 2) (Fin ℓ ⊕ Fin 3) ℝ :=
  Matrix.of fun c k ↦ Sum.elim (fun i ↦ ν_t i c) 0 k
/-- The $(\ell + 3) \times 2$ right-hand side matrix $\mathcal{V}^\top$ for the TPS solve. -/
def tpsRhsMatrix {ℓ : ℕ} (ν_t : Fin ℓ → PlanarPt) : Matrix (Fin ℓ ⊕ Fin 3) (Fin 2) ℝ :=
  (tpsTargetRowMatrix ν_t)ᵀ
/-- Entry formula for `tpsRhsMatrix`. -/
@[simp, grind =] theorem tpsRhsMatrix_apply {ℓ : ℕ} (ν_t : Fin ℓ → PlanarPt) (k : Fin ℓ ⊕ Fin 3)
    (c : Fin 2) : tpsRhsMatrix ν_t k c = Sum.elim (fun i ↦ ν_t i c) 0 k := rfl
/-- Solved TPS parameter matrix $\Theta = \mathcal{L}^{-1}\mathcal{V}^\top$. -/
noncomputable def tpsParamMatrix {ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s ν_t : Fin ℓ → PlanarPt) : Matrix (Fin ℓ ⊕ Fin 3) (Fin 2) ℝ :=
  (tpsSaddleMatrix distFn ν_s)⁻¹ * tpsRhsMatrix ν_t
/-- Two-row transpose representation $\Theta^\top = \mathcal{V} (\mathcal{L}^{-1})^\top$. -/
theorem transpose_tpsParamMatrix {ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s ν_t : Fin ℓ → PlanarPt) : (tpsParamMatrix distFn ν_s ν_t)ᵀ =
      tpsTargetRowMatrix ν_t * ((tpsSaddleMatrix distFn ν_s)⁻¹)ᵀ := by
  rw [tpsParamMatrix, Matrix.transpose_mul, tpsRhsMatrix, Matrix.transpose_transpose]
/-- Analytical planar TPS coordinate map $F = (F_1, F_2)$ associated to parameters $\Theta$. -/
noncomputable def tpsAnalyticalMap {ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (Θ : Matrix (Fin ℓ ⊕ Fin 3) (Fin 2) ℝ) (p : PlanarPt) : PlanarPt :=
  WithLp.toLp 2 fun c ↦ Θ (Sum.inr 0) c + Θ (Sum.inr 1) c * p 0 + Θ (Sum.inr 2) c * p 1 +
    ∑ i : Fin ℓ, Θ (Sum.inl i) c * tpsProfile (distFn (ν_s i) p)
/-- Coordinate evaluation of `tpsAnalyticalMap`. -/
@[simp, grind =] theorem tpsAnalyticalMap_apply {ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (Θ : Matrix (Fin ℓ ⊕ Fin 3) (Fin 2) ℝ) (p : PlanarPt) (c : Fin 2) :
    tpsAnalyticalMap distFn ν_s Θ p c = Θ (Sum.inr 0) c + Θ (Sum.inr 1) c * p 0 +
      Θ (Sum.inr 2) c * p 1 + ∑ i : Fin ℓ, Θ (Sum.inl i) c * tpsProfile (distFn (ν_s i) p) := rfl
/-- Analytical TPS coordinate map $F : \mathbb{R}^2 \to \mathbb{R}^2$ solved from `(ν_s, ν_t)`. -/
noncomputable def tpsCoordMap {ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s ν_t : Fin ℓ → PlanarPt) : PlanarPt → PlanarPt :=
  tpsAnalyticalMap distFn ν_s (tpsParamMatrix distFn ν_s ν_t)
/-- Definitional formula for `tpsCoordMap`. -/
theorem tpsCoordMap_def {ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ) (ν_s ν_t : Fin ℓ → PlanarPt) :
    tpsCoordMap distFn ν_s ν_t =
      tpsAnalyticalMap distFn ν_s (tpsParamMatrix distFn ν_s ν_t) := rfl
private lemma tpsSaddleMatrix_mulVec_iff {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} {v r : Fin ℓ ⊕ Fin 3 → ℝ} :
    tpsSaddleMatrix distFn ν_s *ᵥ v = r ↔
      (∀ i, (∑ j, tpsProfile (distFn (ν_s i) (ν_s j)) * v (Sum.inl j)) +
        (v (Sum.inr 0) + v (Sum.inr 1) * ν_s i 0 + v (Sum.inr 2) * ν_s i 1) = r (Sum.inl i)) ∧
      (∀ k, ∑ j, ![1, ν_s j 0, ν_s j 1] k * v (Sum.inl j) = r (Sum.inr k)) := by
  rw [funext_iff, Sum.forall]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun k ↦ ?_)
  · simp only [tpsSaddleMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, tpsKernelMatrix_apply,
      tpsDesignMatrix_apply, Fin.sum_univ_three]
    change (∑ j, tpsProfile (distFn (ν_s i) (ν_s j)) * v (Sum.inl j)) +
      (1 * v (Sum.inr 0) + ν_s i 0 * v (Sum.inr 1) + ν_s i 1 * v (Sum.inr 2)) = r (Sum.inl i) ↔ _
    exact eq_iff_eq_cancel_right.mpr (by ring)
  · simp [tpsSaddleMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
private lemma tpsParamMatrix_col_spec {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s))
    (ν_t : Fin ℓ → PlanarPt) (c : Fin 2) :
    (∀ i, (∑ j, tpsProfile (distFn (ν_s i) (ν_s j)) *
        tpsParamMatrix distFn ν_s ν_t (Sum.inl j) c) +
      (tpsParamMatrix distFn ν_s ν_t (Sum.inr 0) c +
        tpsParamMatrix distFn ν_s ν_t (Sum.inr 1) c * ν_s i 0 +
        tpsParamMatrix distFn ν_s ν_t (Sum.inr 2) c * ν_s i 1) = ν_t i c) ∧
    (∀ k, ∑ j, ![1, ν_s j 0, ν_s j 1] k * tpsParamMatrix distFn ν_s ν_t (Sum.inl j) c = 0) := by
  have hmul : tpsSaddleMatrix distFn ν_s * tpsParamMatrix distFn ν_s ν_t = tpsRhsMatrix ν_t := by
    rw [tpsParamMatrix, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.one_mul]
  exact tpsSaddleMatrix_mulVec_iff.mp (funext fun m ↦ congrArg (fun M ↦ M m c) hmul)

/-- Exact landmark interpolation for symmetric `distFn` and invertible `tpsSaddleMatrix`. -/
theorem tpsCoordMap_landmark {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    (hSymm : ∀ p q, distFn p q = distFn q p) {ν_s : Fin ℓ → PlanarPt}
    (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s)) (ν_t : Fin ℓ → PlanarPt) (i : Fin ℓ) :
    tpsCoordMap distFn ν_s ν_t (ν_s i) = ν_t i := by
  ext c; have h1 := (tpsParamMatrix_col_spec hUnit ν_t c).1 i
  have hsum : ∑ j, tpsParamMatrix distFn ν_s ν_t (Sum.inl j) c *
      tpsProfile (distFn (ν_s j) (ν_s i)) =
      ∑ j, tpsProfile (distFn (ν_s i) (ν_s j)) * tpsParamMatrix distFn ν_s ν_t (Sum.inl j) c :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hSymm (ν_s j) (ν_s i), mul_comm]
  rw [tpsCoordMap_def, tpsAnalyticalMap_apply, hsum]; linarith
/-- Vanishing zero-order moment of the solved non-rigid TPS weights. -/
theorem sum_tpsParamMatrix_eq_zero {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s))
    (ν_t : Fin ℓ → PlanarPt) (c : Fin 2) :
    ∑ i : Fin ℓ, tpsParamMatrix distFn ν_s ν_t (Sum.inl i) c = 0 := by
  simpa using (tpsParamMatrix_col_spec hUnit ν_t c).2 0
/-- Vanishing first-order moments of the solved non-rigid TPS weights. -/
theorem sum_tpsParamMatrix_mul_coord_eq_zero {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s))
    (ν_t : Fin ℓ → PlanarPt) (c d : Fin 2) :
    ∑ i : Fin ℓ, tpsParamMatrix distFn ν_s ν_t (Sum.inl i) c * ν_s i d = 0 := by
  fin_cases d
  · simpa [mul_comm] using (tpsParamMatrix_col_spec hUnit ν_t c).2 1
  · have h2 := (tpsParamMatrix_col_spec hUnit ν_t c).2 2
    change ∑ j : Fin ℓ, ν_s j 1 * tpsParamMatrix distFn ν_s ν_t (Sum.inl j) c = 0 at h2
    simpa [mul_comm] using h2

private lemma planar_affine_coord_expand (A : PlanarPt →ᵃ[ℝ] PlanarPt) (p : PlanarPt)
    (c : Fin 2) : A p c = A 0 c + A.linear (EuclideanSpace.single 0 1) c * p 0 +
      A.linear (EuclideanSpace.single 1 1) c * p 1 := by
  have hp : p = p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 := by
    ext k; fin_cases k <;> simp
  have hc : A p c = (A.linear (p 0 • EuclideanSpace.single 0 1 +
      p 1 • EuclideanSpace.single 1 1) + A 0) c := by
    rw [← hp]; simpa [vadd_eq_add] using congrArg (fun v ↦ v c) (A.map_vadd 0 p)
  rw [map_add, map_smul, map_smul] at hc
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc; linarith
private noncomputable def affineParamMatrix (ℓ : ℕ) (A : PlanarPt →ᵃ[ℝ] PlanarPt) :
    Matrix (Fin ℓ ⊕ Fin 3) (Fin 2) ℝ := Matrix.of fun k c ↦ Sum.elim (0 : Fin ℓ → ℝ)
  ![A 0 c, A.linear (EuclideanSpace.single 0 1) c, A.linear (EuclideanSpace.single 1 1) c] k
private lemma tpsParamMatrix_eq_affineParamMatrix {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s ν_t : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s))
    (A : PlanarPt →ᵃ[ℝ] PlanarPt) (hν : ∀ i, ν_t i = A (ν_s i)) :
    tpsParamMatrix distFn ν_s ν_t = affineParamMatrix ℓ A := by
  have hsol : tpsSaddleMatrix distFn ν_s * affineParamMatrix ℓ A = tpsRhsMatrix ν_t := by
    ext m c; revert m; rw [← funext_iff]
    exact tpsSaddleMatrix_mulVec_iff.mpr ⟨fun i ↦ by
      simpa [affineParamMatrix, hν i] using (planar_affine_coord_expand A (ν_s i) c).symm,
      fun _ ↦ by simp [affineParamMatrix]⟩
  rw [tpsParamMatrix, ← hsol, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.one_mul]
/-- Non-rigid TPS weights vanish identically when target landmarks equal `A ∘ ν_s`. -/
theorem tpsParamMatrix_affine_inl_eq_zero {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s ν_t : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s))
    (A : PlanarPt →ᵃ[ℝ] PlanarPt) (hν : ∀ i, ν_t i = A (ν_s i)) (i : Fin ℓ) (c : Fin 2) :
    tpsParamMatrix distFn ν_s ν_t (Sum.inl i) c = 0 := by
  rw [tpsParamMatrix_eq_affineParamMatrix hUnit A hν]; rfl
/-- Exact affine reproduction of `tpsCoordMap` when $\nu_{t, i} = A(\nu_{s, i})$. -/
theorem tpsCoordMap_affine_eq {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s ν_t : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s))
    (A : PlanarPt →ᵃ[ℝ] PlanarPt) (hν : ∀ i, ν_t i = A (ν_s i)) (p : PlanarPt) :
    tpsCoordMap distFn ν_s ν_t p = A p := by
  ext c; rw [tpsCoordMap_def, tpsParamMatrix_eq_affineParamMatrix hUnit A hν]
  simpa [tpsAnalyticalMap_apply, affineParamMatrix] using (planar_affine_coord_expand A p c).symm
/-- Identity coordinate reproduction when `ν_t = ν_s` and `tpsSaddleMatrix` is invertible. -/
@[simp] theorem tpsCoordMap_self {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s)) (p : PlanarPt) :
    tpsCoordMap distFn ν_s ν_s p = p :=
  tpsCoordMap_affine_eq hUnit (AffineMap.id ℝ PlanarPt) (fun _ ↦ rfl) p
/-- Off-landmark $C^n$ smoothness of `tpsCoordMap dist` outside `range ν_s`. -/
theorem contDiffAt_tpsCoordMap_dist {ℓ : ℕ} (n : WithTop ℕ∞) (ν_s ν_t : Fin ℓ → PlanarPt)
    {p : PlanarPt} (hp : p ∉ Set.range ν_s) : ContDiffAt ℝ n (tpsCoordMap dist ν_s ν_t) p := by
  rw [tpsCoordMap_def]
  have pr0 : ContDiffAt ℝ n (fun q : PlanarPt ↦ q 0) p :=
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).contDiff.contDiffAt
  have pr1 : ContDiffAt ℝ n (fun q : PlanarPt ↦ q 1) p :=
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).contDiff.contDiffAt
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp p
    (contDiffAt_pi.mpr fun c ↦ (((contDiffAt_const.add (contDiffAt_const.mul pr0)).add
      (contDiffAt_const.mul pr1)).add (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ?_)))
  have hfun : (fun q ↦ tpsProfile (dist (ν_s i) q)) =
      fun q ↦ 2 * RadialBasis.polyharmonicKernel 2 q (ν_s i) := by
    ext q; rw [dist_comm, dist_eq_norm, tpsProfile_eq_two_mul_polyharmonicProfile,
      abs_of_nonneg (norm_nonneg _), RadialBasis.polyharmonicKernel_def]
  rw [hfun]; exact contDiffAt_const.mul
    (RadialBasis.contDiffAt_polyharmonicKernel 2 n (fun h ↦ hp ⟨i, h.symm⟩))
private def planarLinearBasisFn : Fin 3 → MvPolynomial.PrincipalLattice 2 1 :=
  ![⟨0, by decide⟩, ⟨Pi.single 0 1, by decide⟩, ⟨Pi.single 1 1, by decide⟩]
private noncomputable def planarLinearBasisEquiv : Fin 3 ≃ MvPolynomial.PrincipalLattice 2 1 :=
  Equiv.ofBijective planarLinearBasisFn ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [planarLinearBasisFn, Subtype.ext_iff, funext_iff] at hij ⊢,
     by rw [MvPolynomial.card_principalLattice]; decide⟩)
private lemma tpsDesignMatrix_eq_submatrix_polyEvalMatrix {ℓ : ℕ} (ν_s : Fin ℓ → PlanarPt) :
    tpsDesignMatrix ν_s =
      (RadialBasis.polyEvalMatrix 2 1 ν_s).submatrix id planarLinearBasisEquiv := by
  ext i k; fin_cases k <;> simp [tpsDesignMatrix_apply, RadialBasis.polyEvalMatrix_apply,
    planarLinearBasisEquiv, planarLinearBasisFn]
private lemma isUnit_tpsSaddleMatrix_dist_iff_phs {ℓ : ℕ} (ν_s : Fin ℓ → PlanarPt) :
    IsUnit (tpsSaddleMatrix dist ν_s) ↔ IsUnit (RadialBasis.phsSaddleMatrix 2 2 1 ν_s) := by
  let es := Equiv.sumCongr (Equiv.refl (Fin ℓ)) planarLinearBasisEquiv
  let M' := Matrix.reindex es.symm es.symm (RadialBasis.phsSaddleMatrix 2 2 1 ν_s)
  have hM' : IsUnit M' ↔ IsUnit (RadialBasis.phsSaddleMatrix 2 2 1 ν_s) := by
    simp [M', Matrix.isUnit_iff_isUnit_det]
  let dL : Fin ℓ ⊕ Fin 3 → ℝ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)
  let dR : Fin ℓ ⊕ Fin 3 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ (2⁻¹ : ℝ))
  have hdL : IsUnit (Matrix.diagonal dL) := Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr fun | .inl _ => by norm_num [dL] | .inr _ => by norm_num [dL])
  have hdR : IsUnit (Matrix.diagonal dR) := Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr fun | .inl _ => by norm_num [dR] | .inr _ => by norm_num [dR])
  have hK2 : tpsKernelMatrix dist ν_s = (2 : ℝ) • RadialBasis.phsKernelMatrix 2 ν_s := by
    ext i j; rw [tpsKernelMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      RadialBasis.phsKernelMatrix_apply, dist_eq_norm, tpsProfile_eq_two_mul_polyharmonicProfile,
      abs_of_nonneg (norm_nonneg _), RadialBasis.polyharmonicKernel_def]
  have hrel : tpsSaddleMatrix dist ν_s = Matrix.diagonal dL * M' * Matrix.diagonal dR := by
    ext (_ | _) (_ | _) <;>
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul, tpsSaddleMatrix, M', es,
        RadialBasis.phsSaddleMatrix_def, hK2, tpsDesignMatrix_eq_submatrix_polyEvalMatrix,
        dL, dR, mul_comm]
  rw [hrel, ← hM']
  exact ⟨fun h ↦ hdL.mul_left_iff.mp (hdR.mul_right_iff.mp h), fun h ↦ (hdL.mul h).mul hdR⟩
/-- Sharp Euclidean TPS invertibility criterion via `RadialBasis.IsPolyUnisolventOn 2 1`. -/
theorem isUnit_tpsSaddleMatrix_dist_iff_isPolyUnisolventOn {ℓ : ℕ} {ν_s : Fin ℓ → PlanarPt}
    (hInj : Function.Injective ν_s) :
    IsUnit (tpsSaddleMatrix dist ν_s) ↔ RadialBasis.IsPolyUnisolventOn 2 1 ν_s :=
  (isUnit_tpsSaddleMatrix_dist_iff_phs ν_s).trans
    (RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn (by norm_num) (by norm_num) hInj)
/-- Coordinatewise agreement of `tpsCoordMap dist` with `RadialBasis.polyharmonicInterpolant`. -/
theorem tpsCoordMap_dist_eq_polyharmonicInterpolant {ℓ : ℕ} {ν_s : Fin ℓ → PlanarPt}
    (hUnit : IsUnit (tpsSaddleMatrix dist ν_s)) (F : PlanarPt → PlanarPt) (p : PlanarPt)
    (c : Fin 2) : tpsCoordMap dist ν_s (fun i ↦ F (ν_s i)) p c =
      RadialBasis.polyharmonicInterpolant 2 2 1 ν_s (fun q ↦ F q c) p := by
  have hUnit_phs := (isUnit_tpsSaddleMatrix_dist_iff_phs ν_s).mp hUnit
  let θ := fun m ↦ tpsParamMatrix dist ν_s (fun i ↦ F (ν_s i)) m c
  obtain ⟨h1, h2⟩ := tpsParamMatrix_col_spec hUnit (fun i ↦ F (ν_s i)) c
  let c' : Fin ℓ → ℝ := fun i ↦ 2 * θ (Sum.inl i)
  let a' : MvPolynomial.PrincipalLattice 2 1 → ℝ :=
    fun α ↦ θ (Sum.inr (planarLinearBasisEquiv.symm α))
  have hP_pt : ∀ q : PlanarPt, ∑ α, a' α * RadialBasis.euclideanMonomial 2 α.1 q =
      θ (Sum.inr 0) + θ (Sum.inr 1) * q 0 + θ (Sum.inr 2) * q 1 := fun q ↦ by
    rw [← planarLinearBasisEquiv.sum_comp, Fin.sum_univ_three]
    simp only [a', Equiv.symm_apply_apply]; simp [planarLinearBasisEquiv, planarLinearBasisFn]
  have hK_pt : ∀ q : PlanarPt, ∑ j, c' j * RadialBasis.polyharmonicKernel 2 q (ν_s j) =
      ∑ j, tpsProfile (dist q (ν_s j)) * θ (Sum.inl j) := fun q ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [dist_eq_norm, tpsProfile_eq_two_mul_polyharmonicProfile, abs_of_nonneg (norm_nonneg _),
        RadialBasis.polyharmonicKernel_def]; dsimp [c']; ring
  have hsol : RadialBasis.phsSaddleMatrix 2 2 1 ν_s *ᵥ Sum.elim c' a' =
      Sum.elim (fun i ↦ F (ν_s i) c) 0 := RadialBasis.phsSaddleMatrix_mulVec_iff.mpr
    ⟨fun i ↦ by rw [hK_pt (ν_s i), hP_pt (ν_s i)]; exact h1 i, fun α ↦ by
      let k := planarLinearBasisEquiv.symm α
      have hk : ∀ j, RadialBasis.euclideanMonomial 2 α.1 (ν_s j) = ![1, ν_s j 0, ν_s j 1] k :=
        fun j ↦ by simpa [tpsDesignMatrix_apply, RadialBasis.polyEvalMatrix_apply, k] using
          (congrArg (fun M ↦ M j k) (tpsDesignMatrix_eq_submatrix_polyEvalMatrix ν_s)).symm
      calc ∑ j, c' j * RadialBasis.euclideanMonomial 2 α.1 (ν_s j)
          = 2 * ∑ j, ![1, ν_s j 0, ν_s j 1] k * θ (Sum.inl j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [hk j]; dsimp [c']; ring
        _ = 0 := by rw [h2 k, mul_zero]⟩
  have hcoeffs := RadialBasis.phsCoeffs_eq_of_mulVec_eq (f := fun q ↦ F q c) hUnit_phs hsol
  rw [tpsCoordMap_def, tpsAnalyticalMap_apply, RadialBasis.polyharmonicInterpolant_def, ← hcoeffs]
  simp only [Sum.elim_inl, Sum.elim_inr, hK_pt p, hP_pt p]
  linarith [show ∑ i, θ (Sum.inl i) * tpsProfile (dist (ν_s i) p) =
    ∑ i, tpsProfile (dist p (ν_s i)) * θ (Sum.inl i) from
      Finset.sum_congr rfl fun i _ ↦ by rw [dist_comm, mul_comm]]
/-- Standard non-collinear reference triangle landmarks $(0, 0), (1, 0), (0, 1)$. -/
noncomputable def stdTriangleLandmarks : Fin 3 → PlanarPt :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
/-- Invertibility of `tpsSaddleMatrix distFn stdTriangleLandmarks` for every `distFn`. -/
theorem isUnit_tpsSaddleMatrix_stdTriangleLandmarks (distFn : PlanarPt → PlanarPt → ℝ) :
    IsUnit (tpsSaddleMatrix distFn stdTriangleLandmarks) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin
    (tpsSaddleMatrix distFn stdTriangleLandmarks))).mp ((Submodule.eq_bot_iff _).mpr ?_)
  intro z hz; obtain ⟨h1, h2⟩ := tpsSaddleMatrix_mulVec_iff.mp (LinearMap.mem_ker.mp hz)
  have hw1 : z (Sum.inl 1) = 0 := by simpa [Fin.sum_univ_three, stdTriangleLandmarks] using h2 1
  have hw2 : z (Sum.inl 2) = 0 := by simpa [Fin.sum_univ_three, stdTriangleLandmarks] using h2 2
  have hw0 : z (Sum.inl 0) = 0 := by simpa [Fin.sum_univ_three, hw1, hw2] using h2 0
  have ha0 : z (Sum.inr 0) = 0 := by
    simpa [Fin.sum_univ_three, stdTriangleLandmarks, hw0, hw1, hw2] using h1 0
  have ha1 : z (Sum.inr 1) = 0 := by
    simpa [Fin.sum_univ_three, stdTriangleLandmarks, hw0, hw1, hw2, ha0] using h1 1
  have ha2 : z (Sum.inr 2) = 0 := by
    simpa [Fin.sum_univ_three, stdTriangleLandmarks, hw0, hw1, hw2, ha0] using h1 2
  ext (i | j)
  · fin_cases i <;> assumption
  · fin_cases j <;> assumption
/-- Invertibility witness for both `dist` and `planarL1Dist` TPS on `stdTriangleLandmarks`. -/
theorem isUnit_tpsSaddleMatrix_dist_and_planarL1Dist_stdTriangleLandmarks :
    IsUnit (tpsSaddleMatrix dist stdTriangleLandmarks) ∧
      IsUnit (tpsSaddleMatrix planarL1Dist stdTriangleLandmarks) :=
  ⟨isUnit_tpsSaddleMatrix_stdTriangleLandmarks _, isUnit_tpsSaddleMatrix_stdTriangleLandmarks _⟩
/-- Collinearity obstruction: if all landmarks satisfy $c_0 + c_1 u + c_2 v = 0$,
`tpsSaddleMatrix` is singular. -/
theorem not_isUnit_tpsSaddleMatrix_of_collinear {ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    {ν_s : Fin ℓ → PlanarPt} {c : Fin 3 → ℝ} (hc : c ≠ 0)
    (hline : ∀ i : Fin ℓ, c 0 + c 1 * ν_s i 0 + c 2 * ν_s i 1 = 0) :
    ¬ IsUnit (tpsSaddleMatrix distFn ν_s) := fun hUnit ↦ by
  have hv0 : tpsSaddleMatrix distFn ν_s *ᵥ Sum.elim (0 : Fin ℓ → ℝ) c = 0 :=
    tpsSaddleMatrix_mulVec_iff.mpr ⟨fun i ↦ by simpa using hline i, fun _ ↦ by simp⟩
  have h0 := (Matrix.mulVec_injective_iff_isUnit.mpr hUnit)
    (hv0.trans (Matrix.mulVec_zero _).symm)
  exact hc (funext fun j ↦ congrFun h0 (Sum.inr j))
/-- Three collinear landmarks $(0, 0), (1, 0), (2, 0)$ along the horizontal axis. -/
noncomputable def collinearLandmarks : Fin 3 → PlanarPt := fun i ↦ EuclideanSpace.single 0 i.val
/-- Concrete three-point collinear singularity witness for `tpsSaddleMatrix`. -/
theorem not_isUnit_tpsSaddleMatrix_collinearLandmarks (distFn : PlanarPt → PlanarPt → ℝ) :
    ¬ IsUnit (tpsSaddleMatrix distFn collinearLandmarks) :=
  not_isUnit_tpsSaddleMatrix_of_collinear distFn (c := ![0, 0, 1])
    (fun h ↦ by have h2 := congrFun h 2; norm_num at h2) (fun i ↦ by simp [collinearLandmarks])
/-- Uniform $2 \times 2$ landmark grid $(1, 1), (2, 1), (1, 2), (2, 2)$ ($\ell = 4$). -/
noncomputable def squareGridLandmarks : Fin 4 → PlanarPt :=
  ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![2, 2]]
/-- Coordinate evaluation of `squareGridLandmarks`. -/
lemma squareGridLandmarks_apply (i : Fin 4) (c : Fin 2) :
    squareGridLandmarks i c =
      (![![1, 1], ![2, 1], ![1, 2], ![2, 2]] : Fin 4 → Fin 2 → ℝ) i c := by
  fin_cases i <;> fin_cases c <;> rfl
/-- Non-affine bottom-row swap target landmarks $(2, 1), (1, 1), (1, 2), (2, 2)$ ($\ell = 4$). -/
noncomputable def squareShearLandmarks : Fin 4 → PlanarPt :=
  ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![2, 2]]
/-- Coordinate evaluation of `squareShearLandmarks`. -/
lemma squareShearLandmarks_apply (i : Fin 4) (c : Fin 2) :
    squareShearLandmarks i c =
      (![![2, 1], ![1, 1], ![1, 2], ![2, 2]] : Fin 4 → Fin 2 → ℝ) i c := by
  fin_cases i <;> fin_cases c <;> rfl
private lemma isUnit_tpsSaddleMatrix_squareGrid_of_diag {distFn : PlanarPt → PlanarPt → ℝ} {κ : ℝ}
    (hκ : κ ≠ 0) (hK : ∀ i j : Fin 4,
      tpsProfile (distFn (squareGridLandmarks i) (squareGridLandmarks j)) =
        if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then κ else 0) :
    IsUnit (tpsSaddleMatrix distFn squareGridLandmarks) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin
    (tpsSaddleMatrix distFn squareGridLandmarks))).mp ((Submodule.eq_bot_iff _).mpr ?_)
  intro z hz; obtain ⟨h1, h2⟩ := tpsSaddleMatrix_mulVec_iff.mp (LinearMap.mem_ker.mp hz)
  have m0 : z (Sum.inl 0) + z (Sum.inl 1) + z (Sum.inl 2) + z (Sum.inl 3) = 0 := by
    simpa [Fin.sum_univ_four, squareGridLandmarks, add_assoc] using h2 0
  have m1 : z (Sum.inl 0) + 2 * z (Sum.inl 1) + z (Sum.inl 2) + 2 * z (Sum.inl 3) = 0 := by
    simpa [Fin.sum_univ_four, squareGridLandmarks, add_assoc] using h2 1
  have m2 : z (Sum.inl 0) + z (Sum.inl 1) + 2 * z (Sum.inl 2) + 2 * z (Sum.inl 3) = 0 := by
    simpa [Fin.sum_univ_four, squareGridLandmarks, add_assoc] using h2 2
  have e0 : κ * z (Sum.inl 3) + (z (Sum.inr 0) + z (Sum.inr 1) + z (Sum.inr 2)) = 0 := by
    have h := h1 0; simp only [Fin.sum_univ_four, hK] at h; simpa [squareGridLandmarks] using h
  have e1 : κ * z (Sum.inl 2) + (z (Sum.inr 0) + z (Sum.inr 1) * 2 + z (Sum.inr 2)) = 0 := by
    have h := h1 1; simp only [Fin.sum_univ_four, hK] at h; simpa [squareGridLandmarks] using h
  have e2 : κ * z (Sum.inl 1) + (z (Sum.inr 0) + z (Sum.inr 1) + z (Sum.inr 2) * 2) = 0 := by
    have h := h1 2; simp only [Fin.sum_univ_four, hK] at h; simpa [squareGridLandmarks] using h
  have e3 : κ * z (Sum.inl 0) + (z (Sum.inr 0) + z (Sum.inr 1) * 2 + z (Sum.inr 2) * 2) = 0 := by
    have h := h1 3; simp only [Fin.sum_univ_four, hK] at h; simpa [squareGridLandmarks] using h
  have rel0 : z (Sum.inl 0) = z (Sum.inl 3) := by linarith
  have rel1 : z (Sum.inl 1) = -z (Sum.inl 3) := by linarith
  have rel2 : z (Sum.inl 2) = -z (Sum.inl 3) := by linarith
  rw [rel2, mul_neg] at e1; rw [rel1, mul_neg] at e2; rw [rel0] at e3
  have hw3 : z (Sum.inl 3) = 0 :=
    (mul_eq_zero.mp (show κ * z (Sum.inl 3) = 0 by linarith)).resolve_left hκ
  have hw0 : z (Sum.inl 0) = 0 := by linarith
  have hw1 : z (Sum.inl 1) = 0 := by linarith
  have hw2 : z (Sum.inl 2) = 0 := by linarith
  rw [hw3, mul_zero] at e0 e1 e2
  have ha1 : z (Sum.inr 1) = 0 := by linarith
  have ha2 : z (Sum.inr 2) = 0 := by linarith
  have ha0 : z (Sum.inr 0) = 0 := by linarith
  ext (i | j)
  · fin_cases i <;> assumption
  · fin_cases j <;> assumption
/-- Invertibility of `tpsSaddleMatrix` on the $4$-landmark `squareGridLandmarks` for both Euclidean
`dist` and `planarL1Dist`. -/
theorem isUnit_tpsSaddleMatrix_dist_and_planarL1Dist_squareGridLandmarks :
    IsUnit (tpsSaddleMatrix dist squareGridLandmarks) ∧
      IsUnit (tpsSaddleMatrix planarL1Dist squareGridLandmarks) := by
  have hsq : ∀ p q : PlanarPt, dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := fun p q ↦ by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  refine ⟨isUnit_tpsSaddleMatrix_squareGrid_of_diag (κ := 2 * Real.log 2)
    (mul_ne_zero two_ne_zero (ne_of_gt (Real.log_pos one_lt_two))) fun i j ↦ ?_,
    isUnit_tpsSaddleMatrix_squareGrid_of_diag (κ := 8 * Real.log 2)
      (mul_ne_zero (by norm_num) (ne_of_gt (Real.log_pos one_lt_two))) fun i j ↦ ?_⟩
  · rw [tpsProfile_def, hsq]
    fin_cases i <;> fin_cases j <;> simp [squareGridLandmarks] <;> norm_num
  · rw [tpsProfile_def, planarL1Dist_def]
    fin_cases i <;> fin_cases j <;> simp [squareGridLandmarks] <;> norm_num <;> ring
/-- Non-affine TPS witness at $\ell = 4$: on `squareGridLandmarks` and `squareShearLandmarks`,
every non-rigid `tpsProfile` weight is nonzero and `tpsCoordMap` equals no planar affine map. -/
theorem nonAffine_tpsCoordMap_squareGridLandmarks {distFn : PlanarPt → PlanarPt → ℝ}
    (hSymm : ∀ p q, distFn p q = distFn q p)
    (hUnit : IsUnit (tpsSaddleMatrix distFn squareGridLandmarks)) :
    (∀ i : Fin 4,
        tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl i) 0 ≠ 0) ∧
      ∀ A : PlanarPt →ᵃ[ℝ] PlanarPt,
        tpsCoordMap distFn squareGridLandmarks squareShearLandmarks ≠ A := by
  have m0 : tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 0) 0 +
      tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 1) 0 +
      tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 2) 0 +
      tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 3) 0 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using
      sum_tpsParamMatrix_eq_zero hUnit squareShearLandmarks 0
  have m1 : tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 0) 0 +
      2 * tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 1) 0 +
      tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 2) 0 +
      2 * tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 3) 0 = 0 := by
    simpa [Fin.sum_univ_four, squareGridLandmarks, mul_comm, add_assoc] using
      sum_tpsParamMatrix_mul_coord_eq_zero hUnit squareShearLandmarks 0 0
  have m2 : tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 0) 0 +
      tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 1) 0 +
      2 * tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 2) 0 +
      2 * tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 3) 0 = 0 := by
    simpa [Fin.sum_univ_four, squareGridLandmarks, mul_comm, add_assoc] using
      sum_tpsParamMatrix_mul_coord_eq_zero hUnit squareShearLandmarks 0 1
  have hF := fun i ↦ congrArg (fun p : PlanarPt ↦ p 0)
    (tpsCoordMap_landmark hSymm hUnit squareShearLandmarks i)
  have hF0 : tpsCoordMap distFn squareGridLandmarks squareShearLandmarks
      (squareGridLandmarks 0) 0 = 2 := by simpa [squareShearLandmarks] using hF 0
  have hF1 : tpsCoordMap distFn squareGridLandmarks squareShearLandmarks
      (squareGridLandmarks 1) 0 = 1 := by simpa [squareShearLandmarks] using hF 1
  have hF2 : tpsCoordMap distFn squareGridLandmarks squareShearLandmarks
      (squareGridLandmarks 2) 0 = 1 := by simpa [squareShearLandmarks] using hF 2
  have hF3 : tpsCoordMap distFn squareGridLandmarks squareShearLandmarks
      (squareGridLandmarks 3) 0 = 2 := by simpa [squareShearLandmarks] using hF 3
  refine ⟨?_, fun A hA ↦ ?_⟩
  · have hw3 : tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 3) 0 ≠ 0 :=
      fun hz3 ↦ by
        have hz0 : tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 0) 0 =
          0 := by linarith
        have hz1 : tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 1) 0 =
          0 := by linarith
        have hz2 : tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl 2) 0 =
          0 := by linarith
        simp only [tpsCoordMap_def, tpsAnalyticalMap_apply, Fin.sum_univ_four,
          hz0, hz1, hz2, hz3, zero_mul, add_zero] at hF0 hF1 hF2 hF3
        simp [squareGridLandmarks] at hF0 hF1 hF2 hF3
        linarith
    intro i; fin_cases i <;> intro hz <;> dsimp at hz <;> exact hw3 (by linarith)
  · rw [hA, planar_affine_coord_expand A (squareGridLandmarks 0) 0] at hF0
    rw [hA, planar_affine_coord_expand A (squareGridLandmarks 1) 0] at hF1
    rw [hA, planar_affine_coord_expand A (squareGridLandmarks 2) 0] at hF2
    rw [hA, planar_affine_coord_expand A (squareGridLandmarks 3) 0] at hF3
    simp [squareGridLandmarks] at hF0 hF1 hF2 hF3; linarith

/-! ### 4. Bilinear Image Resampling, Errata Counterexample, and `tpsTransform` -/

/-- The $1$-based planar pixel coordinate $(i + 1, j + 1)$ of `idx : Fin W × Fin H`. -/
noncomputable def pixelCoord {W H : ℕ} (idx : Fin W × Fin H) : PlanarPt :=
  WithLp.toLp 2 ![(idx.1.val : ℝ) + 1, (idx.2.val : ℝ) + 1]
/-- Coordinate evaluation of `pixelCoord`. -/
@[simp, grind =] theorem pixelCoord_apply {W H : ℕ} (idx : Fin W × Fin H) (c : Fin 2) :
    pixelCoord idx c = ![(idx.1.val : ℝ) + 1, (idx.2.val : ℝ) + 1] c := rfl
/-- Bilinear corner weight $\Delta u^t \Delta v^h (1 - \Delta u)^{1-t}(1 - \Delta v)^{1-h}$. -/
noncomputable def bilinearCornerWeight (p : PlanarPt) (t h : Fin 2) : ℝ :=
  let du : ℝ := p 0 - (⌊p 0⌋ : ℝ); let dv : ℝ := p 1 - (⌊p 1⌋ : ℝ)
  du ^ t.val * dv ^ h.val * (1 - du) ^ (1 - t.val) * (1 - dv) ^ (1 - h.val)
/-- Nonnegativity of every bilinear corner weight. -/
theorem bilinearCornerWeight_nonneg (p : PlanarPt) (t h : Fin 2) :
    0 ≤ bilinearCornerWeight p t h := mul_nonneg (mul_nonneg
  (mul_nonneg (pow_nonneg (sub_nonneg.mpr (Int.floor_le (p 0))) _)
    (pow_nonneg (sub_nonneg.mpr (Int.floor_le (p 1))) _))
  (pow_nonneg (by linarith [Int.lt_floor_add_one (p 0)]) _))
  (pow_nonneg (by linarith [Int.lt_floor_add_one (p 1)]) _)
/-- Partition-of-unity property of the four bilinear corner weights at any planar point `p`. -/
theorem sum_bilinearCornerWeight (p : PlanarPt) :
    ∑ t : Fin 2, ∑ h : Fin 2, bilinearCornerWeight p t h = 1 := by
  simp only [Fin.sum_univ_two, bilinearCornerWeight, Fin.val_zero, Fin.val_one]; ring
/-- Standard bilinear image interpolation $\Gamma[p, x]$ on `EuclideanSpace ℝ (Fin W × Fin H)`. -/
noncomputable def bilinearInterp {W H : ℕ} (x : EuclideanSpace ℝ (Fin W × Fin H))
    (p : PlanarPt) : ℝ := ∑ t : Fin 2, ∑ h : Fin 2, ∑ idx : Fin W × Fin H,
  if ⌊p 0⌋ + (t.val : ℤ) = (idx.1.val : ℤ) + 1 ∧ ⌊p 1⌋ + (h.val : ℤ) = (idx.2.val : ℤ) + 1 then
    x idx * bilinearCornerWeight p t h else 0
/-- Definitional formula for `bilinearInterp`. -/
theorem bilinearInterp_def {W H : ℕ} (x : EuclideanSpace ℝ (Fin W × Fin H)) (p : PlanarPt) :
    bilinearInterp x p = ∑ t : Fin 2, ∑ h : Fin 2, ∑ idx : Fin W × Fin H,
      if ⌊p 0⌋ + (t.val : ℤ) = (idx.1.val : ℤ) + 1 ∧
          ⌊p 1⌋ + (h.val : ℤ) = (idx.2.val : ℤ) + 1 then
        x idx * bilinearCornerWeight p t h else 0 := rfl
private lemma floor_linear_weight_eq_tent (u : ℝ) (m : ℤ) :
    (∑ t : Fin 2, if ⌊u⌋ + (t.val : ℤ) = m then
        (u - (⌊u⌋ : ℝ)) ^ t.val * (1 - (u - (⌊u⌋ : ℝ))) ^ (1 - t.val) else 0) =
      max 0 (1 - |u - (m : ℝ)|) := by
  have hle := Int.floor_le u; have hlt := Int.lt_floor_add_one u
  rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    add_zero, pow_zero, one_mul, Nat.sub_zero, pow_one, Nat.sub_self, mul_one]
  by_cases hm0 : ⌊u⌋ = m
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hm0).elim,
      ite_eq_right_iff.mpr fun h ↦ ((by omega : ⌊u⌋ + 1 ≠ m) h).elim, add_zero, ← hm0,
      abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  · by_cases hm1 : ⌊u⌋ + 1 = m
    · rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim, ite_eq_left_iff.mpr fun h ↦ (h hm1).elim,
        zero_add, ← hm1, Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith),
        max_eq_right (by linarith)]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim, ite_eq_right_iff.mpr fun h ↦ (hm1 h).elim,
        add_zero, eq_comm, max_eq_left_iff]
      rcases lt_or_gt_of_ne hm0 with _ | _
      · have : (⌊u⌋ : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : ⌊u⌋ + 2 ≤ m)
        rw [abs_of_nonpos (by linarith)]; linarith
      · have : (m : ℝ) ≤ (⌊u⌋ : ℝ) - 1 := by exact_mod_cast (by omega : m ≤ ⌊u⌋ - 1)
        rw [abs_of_nonneg (by linarith)]; linarith
/-- Global tensor-product hat representation of `bilinearInterp` on $\mathbb{R}^2$. -/
theorem bilinearInterp_eq_sum_tent {W H : ℕ} (x : EuclideanSpace ℝ (Fin W × Fin H))
    (p : PlanarPt) : bilinearInterp x p = ∑ idx : Fin W × Fin H, x idx *
      max 0 (1 - |p 0 - ((idx.1.val : ℝ) + 1)|) * max 0 (1 - |p 1 - ((idx.2.val : ℝ) + 1)|) := by
  rw [bilinearInterp_def]; conv_lhs => enter [2, t]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have h0 := floor_linear_weight_eq_tent (p 0) ((idx.1.val : ℤ) + 1)
  have h1 := floor_linear_weight_eq_tent (p 1) ((idx.2.val : ℤ) + 1)
  rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at h0 h1
  rw [mul_assoc, ← h0, ← h1, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases ht : ⌊p 0⌋ + (t.val : ℤ) = (idx.1.val : ℤ) + 1 <;>
    by_cases hh : ⌊p 1⌋ + (h.val : ℤ) = (idx.2.val : ℤ) + 1 <;>
    simp only [ht, hh, and_self, and_false, false_and, ↓reduceIte, bilinearCornerWeight,
      mul_zero] <;> ring
/-- Global continuity of `bilinearInterp x` on `PlanarPt`. -/
theorem continuous_bilinearInterp {W H : ℕ} (x : EuclideanSpace ℝ (Fin W × Fin H)) :
    Continuous (bilinearInterp x) := by
  rw [funext (bilinearInterp_eq_sum_tent x)]
  exact continuous_finsetSum _ fun _ _ ↦ (continuous_const.mul (continuous_const.max
    (continuous_const.sub (((EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).continuous.sub
      continuous_const).abs)))).mul (continuous_const.max (continuous_const.sub
        (((EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).continuous.sub continuous_const).abs)))
/-- Exact nodal reproduction of `bilinearInterp x` at every `pixelCoord idx`. -/
@[simp] theorem bilinearInterp_pixelCoord {W H : ℕ} (x : EuclideanSpace ℝ (Fin W × Fin H))
    (idx : Fin W × Fin H) : bilinearInterp x (pixelCoord idx) = x idx := by
  have ht0 : ∀ {a b : ℕ}, a ≠ b → max (0 : ℝ) (1 - |((a : ℝ) + 1) - ((b : ℝ) + 1)|) = 0 :=
    fun {a b} h ↦ by
      have hab : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun hz : (a : ℤ) = b ↦
          h (Int.ofNat.inj hz))
      rw [add_sub_add_right_eq_sub, max_eq_left (by linarith)]
  rw [bilinearInterp_eq_sum_tent, Finset.sum_eq_single idx]
  · simp
  · intro idx' _ hne
    simp only [pixelCoord_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rcases (by by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2) :
        idx'.1 ≠ idx.1 ∨ idx'.2 ≠ idx.2) with h1 | h2
    · rw [ht0 (Fin.val_ne_of_ne h1.symm), mul_zero, zero_mul]
    · rw [ht0 (Fin.val_ne_of_ne h2.symm), mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ idx)).elim
private lemma sum_fin_ite_z (N : ℕ) (m : ℤ) (v : ℝ) :
    (∑ i : Fin N, if m = (i.val : ℤ) + 1 then v else 0) = if 1 ≤ m ∧ m ≤ N then v else 0 := by
  by_cases hm : 1 ≤ m ∧ m ≤ (N : ℤ)
  · let i0 : Fin N := ⟨(m - 1).toNat, by omega⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim, Finset.sum_eq_single i0]
    · exact ite_eq_left_iff.mpr fun h ↦ (h (by dsimp [i0]; omega)).elim
    · exact fun i _ hne ↦ ite_eq_right_iff.mpr fun _ ↦ (hne (Fin.ext (by dsimp [i0]; omega))).elim
    · exact fun h ↦ (h (Finset.mem_univ i0)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun _ ↦ (hm ⟨by omega, by omega⟩).elim
/-- Constant-image preservation of `bilinearInterp` on $[1, W] \times [1, H]$. -/
theorem bilinearInterp_const {W H : ℕ} (c : ℝ) {p : PlanarPt}
    (hu1 : 1 ≤ p 0) (huW : p 0 ≤ (W : ℝ)) (hv1 : 1 ≤ p 1) (hvH : p 1 ≤ (H : ℝ)) :
    bilinearInterp (WithLp.toLp 2 fun _ : Fin W × Fin H ↦ c) p = c := by
  have h1d : ∀ {N : ℕ} {u : ℝ}, 1 ≤ u → u ≤ (N : ℝ) →
      ∑ i : Fin N, max (0 : ℝ) (1 - |u - ((i.val : ℝ) + 1)|) = 1 := fun {N u} h1 hN ↦ by
    have hs : ∀ i : Fin N, max (0 : ℝ) (1 - |u - ((i.val : ℝ) + 1)|) = ∑ t : Fin 2,
        if ⌊u⌋ + (t.val : ℤ) = (i.val : ℤ) + 1 then
          (u - (⌊u⌋ : ℝ)) ^ t.val * (1 - (u - (⌊u⌋ : ℝ))) ^ (1 - t.val) else 0 := fun i ↦ by
      simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using
        (floor_linear_weight_eq_tent u ((i.val : ℤ) + 1)).symm
    simp_rw [hs]; rw [Finset.sum_comm, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero, pow_zero,
      one_mul, Nat.sub_zero, pow_one, Nat.sub_self, mul_one, sum_fin_ite_z]
    have hf1 : (1 : ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by simpa using h1)
    have hfN : ⌊u⌋ ≤ N := Int.floor_le_iff.mpr (by push_cast; linarith [Int.lt_floor_add_one u])
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hf1, hfN⟩).elim]
    by_cases htop : ⌊u⌋ = (N : ℤ)
    · rw [ite_eq_right_iff.mpr fun _ ↦ by omega]
      simp [le_antisymm hN (by simpa [htop] using Int.floor_le u)]
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim]; ring
  rw [bilinearInterp_eq_sum_tent, Fintype.sum_prod_type]
  have hfac : (∑ i : Fin W, ∑ j : Fin H, c * max 0 (1 - |p 0 - ((i.val : ℝ) + 1)|) *
      max 0 (1 - |p 1 - ((j.val : ℝ) + 1)|)) =
      c * ((∑ i : Fin W, max 0 (1 - |p 0 - ((i.val : ℝ) + 1)|)) *
        ∑ j : Fin H, max 0 (1 - |p 1 - ((j.val : ℝ) + 1)|)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact hfac.trans (by rw [h1d hu1 huW, h1d hv1 hvH, mul_one, mul_one])
/-- Single-argument Kronecker delta $\delta(z) = [z = 0] \in \{0, 1\}$ on integers. -/
def kroneckerZero (z : ℤ) : ℕ := if z = 0 then 1 else 0
/-- Evaluation of `kroneckerZero`. -/
@[simp] theorem kroneckerZero_apply (z : ℤ) : kroneckerZero z = if z = 0 then 1 else 0 := rfl
/-- Literal displayed bilinear formula with single-argument Kronecker-delta exponents
$\delta(\lfloor u' + t\rfloor - i)\delta(\lfloor v' + h\rfloor - j)\Delta u^{\delta(t)}
\Delta v^{\delta(h)}(1 - \Delta v)^{\delta(t-1)}(1 - \Delta u)^{\delta(h-1)}$. -/
noncomputable def paperLiteralBilinearInterp {W H : ℕ} (x : EuclideanSpace ℝ (Fin W × Fin H))
    (p : PlanarPt) : ℝ :=
  let du : ℝ := p 0 - (⌊p 0⌋ : ℝ); let dv : ℝ := p 1 - (⌊p 1⌋ : ℝ)
  ∑ t : Fin 2, ∑ h : Fin 2, ∑ idx : Fin W × Fin H,
    x idx * (kroneckerZero (⌊p 0 + (t.val : ℝ)⌋ - ((idx.1.val : ℤ) + 1)) : ℝ) *
      (kroneckerZero (⌊p 1 + (h.val : ℝ)⌋ - ((idx.2.val : ℤ) + 1)) : ℝ) *
      du ^ kroneckerZero (t.val : ℤ) * dv ^ kroneckerZero (h.val : ℤ) *
      (1 - dv) ^ kroneckerZero ((t.val : ℤ) - 1) * (1 - du) ^ kroneckerZero ((h.val : ℤ) - 1)
/-- Constant-image and nodal counterexample: on $2 \times 2$ images, `paperLiteralBilinearInterp`
evaluates to $91/100 \ne 1$ on the constant-$1$ image at $(3/2, 6/5)$ and to $0 \ne 1$ on
$e_{(0,0)}$ at `pixelCoord (0, 0)`, whereas `bilinearInterp` gives $1$ on both. -/
theorem paperLiteralBilinearInterp_const_ne_one :
    let x1 : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let e00 : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single (0, 0) 1
    let p : PlanarPt := WithLp.toLp 2 ![3 / 2, 6 / 5]
    let p₀ : PlanarPt := pixelCoord ((0 : Fin 2), (0 : Fin 2))
    paperLiteralBilinearInterp x1 p = 91 / 100 ∧
      paperLiteralBilinearInterp x1 p ≠ 1 ∧ bilinearInterp x1 p = 1 ∧
      paperLiteralBilinearInterp e00 p₀ = 0 ∧ bilinearInterp e00 p₀ = 1 := by
  have hf0 : ⌊(3 / 2 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hf1 : ⌊(6 / 5 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hval : paperLiteralBilinearInterp (WithLp.toLp 2 fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ))
      (WithLp.toLp 2 ![3 / 2, 6 / 5]) = 91 / 100 := by
    simp [paperLiteralBilinearInterp, Fintype.sum_prod_type, Fin.sum_univ_two, hf0, hf1]; norm_num
  have hnodal : paperLiteralBilinearInterp
      (EuclideanSpace.single (0, 0) 1 : EuclideanSpace ℝ (Fin 2 × Fin 2))
      (pixelCoord ((0 : Fin 2), (0 : Fin 2))) = 0 := by
    simp [paperLiteralBilinearInterp, Fintype.sum_prod_type, Fin.sum_univ_two, pixelCoord_apply]
  exact ⟨hval, by rw [hval]; norm_num,
    bilinearInterp_const 1 (by change (1 : ℝ) ≤ 3 / 2; norm_num)
      (by change (3 / 2 : ℝ) ≤ 2; norm_num) (by change (1 : ℝ) ≤ 6 / 5; norm_num)
      (by change (6 / 5 : ℝ) ≤ 2; norm_num),
    hnodal, by simp⟩
/-- Full TPS image transformation operator $\mathrm{TPS}_\ell(x; \nu_t)$ for source grid `ν_s`. -/
noncomputable def tpsTransform {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x : EuclideanSpace ℝ (Fin W × Fin H))
    (ν_t : Fin ℓ → PlanarPt) : EuclideanSpace ℝ (Fin W × Fin H) :=
  WithLp.toLp 2 fun idx ↦ bilinearInterp x (tpsCoordMap distFn ν_s ν_t (pixelCoord idx))
/-- Pixelwise evaluation of `tpsTransform`. -/
@[simp, grind =] theorem tpsTransform_apply {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x : EuclideanSpace ℝ (Fin W × Fin H)) (ν_t : Fin ℓ → PlanarPt)
    (idx : Fin W × Fin H) : tpsTransform distFn ν_s x ν_t idx =
      bilinearInterp x (tpsCoordMap distFn ν_s ν_t (pixelCoord idx)) := rfl
/-- Identity image deformation when `tpsSaddleMatrix distFn ν_s` is invertible and `ν_t = ν_s`. -/
@[simp] theorem tpsTransform_self {W H ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s))
    (x : EuclideanSpace ℝ (Fin W × Fin H)) : tpsTransform distFn ν_s x ν_s = x := by
  ext idx; rw [tpsTransform_apply, tpsCoordMap_self hUnit, bilinearInterp_pixelCoord]
/-- Continuity of `tpsTransform distFn ν_s x` in the target landmarks `ν_t`. -/
theorem continuous_tpsTransform {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x : EuclideanSpace ℝ (Fin W × Fin H)) :
    Continuous (tpsTransform distFn ν_s x) := by
  refine (EuclideanSpace.equiv (Fin W × Fin H) ℝ).symm.continuous.comp
    (continuous_pi fun idx ↦ (continuous_bilinearInterp x).comp
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun c ↦ ?_)))
  have hparam : ∀ k : Fin ℓ ⊕ Fin 3, Continuous fun ν_t : Fin ℓ → PlanarPt ↦
      tpsParamMatrix distFn ν_s ν_t k c := fun k ↦ by
    simp only [tpsParamMatrix, Matrix.mul_apply, tpsRhsMatrix_apply]
    refine continuous_finsetSum _ fun m _ ↦ continuous_const.mul ?_
    rcases m with j | _
    · exact (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) c).continuous.comp (continuous_apply j)
    · exact continuous_const
  refine (((hparam (Sum.inr 0)).add ((hparam (Sum.inr 1)).mul continuous_const)).add
    ((hparam (Sum.inr 2)).mul continuous_const)).add
    (continuous_finsetSum _ fun i _ ↦ (hparam (Sum.inl i)).mul continuous_const)

end Papers.arxiv_2012_09743
