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

public import Papers.arxiv_2005_01136.HessianMatrixSOS

/-!
# Shape-Constrained Convex Polynomial Regression and QR Reduction

This module formalizes under standard Lean axioms multivariate convex polynomial regression over
$\mathcal{D} = [-1, 1]^m$ via interpolant-basis matrix weighted sum-of-squares cones and isometric
QR second-order cone dimension reduction from Coey, Kapelevich, and Vielma,
*Solving natural conic formulations with Hypatia.jl* (`arXiv:2005.01136`, Subsection 5.7):

1. **Natural conic formulation and soundness (`shapeConRegrNF`, `shapeConRegrNF_sound`)**:
   minimizes $\psi$ subject to $(\psi, g - B\rho) \in \mathcal{K}_{\ell_2}$ and
   $F\rho \in \mathcal{K}_{\mathrm{matSOS}(P)}$, proving degree $\le 2k$, convexity on
   `hypercubeSet m`, and squared-residual bound $\sum_i (g_i - f_\rho(z_i))^2 \le \psi^2$ for
   feasible solutions with `putinarMatrices`.
2. **Isometric QR dimension reduction, extended formulations, and benchmark statistics**:
   the second-order cone reduction `qrSocReduction_iff` and upper-triangular split
   `qrSocReduction_iff_of_upperTriangular`, the reduced natural formulation `shapeConRegrQRNF`
   (`mem_primalFeasible_shapeConRegrNF_iff_qr`, `primalOptVal_shapeConRegrQRNF_eq`,
   `shapeConRegrQRNF_sound`), the PSD extended formulations `shapeConRegrEF` and `shapeConRegrQREF`,
   dimension identities `shapeConRegrQREF_dims`, and Table 8 benchmark checks
   `shapeConRegr_table8_stats`.
3. **Intended-domain `m = 2, k = 2` witness and raw-matrix counterexample**: a genuine bivariate
   degree-`4` witness `shapeConRegr_witness_m2` and a bivariate `m = 2, k = 2` counterexample
   `shapeConRegr_raw_counterexample_m2_k2` showing that `putinarMatricesRaw` admits a
   primal-feasible non-convex polynomial on `[-1, 1]^2`.

## Main declarations

- `Papers.arxiv_2005_01136.shapeConRegrNF`, `Papers.arxiv_2005_01136.shapeConRegrNF_sound`.
- `Papers.arxiv_2005_01136.qrSocNegBg`, `Papers.arxiv_2005_01136.qrSocRhoOne`,
  `Papers.arxiv_2005_01136.qrSocReduction_iff`,
  `Papers.arxiv_2005_01136.qrSocReduction_iff_of_upperTriangular`,
  `Papers.arxiv_2005_01136.shapeConRegrQRNF`,
  `Papers.arxiv_2005_01136.mem_primalFeasible_shapeConRegrNF_iff_qr`,
  `Papers.arxiv_2005_01136.primalOptVal_shapeConRegrQRNF_eq`,
  `Papers.arxiv_2005_01136.shapeConRegrQRNF_sound`,
  `Papers.arxiv_2005_01136.shapeConRegrEF`, `Papers.arxiv_2005_01136.shapeConRegrQREF`,
  `Papers.arxiv_2005_01136.primalOptVal_shapeConRegrQREF`,
  `Papers.arxiv_2005_01136.shapeConRegrQREF_dims`,
  `Papers.arxiv_2005_01136.shapeConRegr_table8_stats`.
- `Papers.arxiv_2005_01136.shapeConRegr_witness_m2`,
  `Papers.arxiv_2005_01136.shapeConRegr_raw_counterexample_m2_k2`.

## Source correspondence

- `sections/testing/shapeconregr.tex` (,
  , , ,
  lines 18–46, including the QR reduction footnote on lines 36–39) and
  `tables/shapeconregr.tex`:
  `shapeConRegrNF`, `shapeConRegrNF_sound`, `qrSocNegBg`, `qrSocRhoOne`, `qrSocReduction_norm_eq`,
  `qrSocReduction_iff`, `qrSocReduction_iff_of_upperTriangular`, `shapeConRegrQRNF`,
  `mem_primalFeasible_shapeConRegrNF_iff_qr`, `primalOptVal_shapeConRegrQRNF_eq`,
  `shapeConRegrQRNF_sound`, `shapeConRegrEF`, `shapeConRegrQREF`, `primalOptVal_shapeConRegrQREF`,
  `shapeConRegrQREF_dims`, `shapeConRegr_table8_stats`, `shapeConRegr_witness_m2`,
  `shapeConRegr_raw_counterexample_m2_k2`.

## Formalization Notes

- Because `sections/testing/shapeconregr.tex` (line 21, `arXiv:2005.01136`) constructs the Putinar
  weight matrices $P$ on $[-1, 1]^m$ following  (line 13), omitting
  the square root on $1 - \bar{o}_{u, i}^2$ propagates to : as
  proved in `shapeConRegr_raw_counterexample_m2_k2`, for $m = 2$, $k = 2$ ($2k = 4$, $U = 15$,
  $\bar{U} = 6$), $f(x_0, x_1) = \frac{1}{2} x_0^2 - \frac{7}{48} x_0^4$ is primal feasible for
  `shapeConRegrNF` with `putinarMatricesRaw` on unisolvent bivariate interpolation nodes in
  $[-1, 1]^2$, yet $(\nabla^2 f(1, 0))_{0, 0} = -3/4 < 0$ so $f$ is not convex on $[-1, 1]^2$.
  Using `putinarMatrices` guarantees convexity on $[-1, 1]^m$ (`shapeConRegrNF_sound`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2005_01136

/-! ### 1. Shape-constrained regression natural formulation and soundness -/

/-- Natural conic formulation of shape-constrained convex polynomial regression over
$(\psi, \rho) \in \mathbb{R}^{1 + U}$, minimizing $\psi$ subject to
$(\psi, g_{\mathrm{obs}} - B\rho) \in \mathcal{K}_{\ell_2}$ and
$F\rho \in \mathcal{K}_{\mathrm{matSOS}(P)}$. -/
noncomputable def shapeConRegrNF {m N U Ubar r : ℕ} {s : Fin r → ℕ}
    (B : Matrix (Fin N) (Fin U) ℝ) (gObs : EuclideanSpace ℝ (Fin N))
    (F : Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ)
    (P : ∀ l : Fin r, Matrix (Fin Ubar) (Fin (s l)) ℝ) :
    ConicProgram (1 + U) 0 ((1 + N) + (sdim m * Ubar)) where
  c := pairVec 1 0
  A := 0
  b := 0
  G := appendCLM
    (pairVecCLM (-headCoordCLM U) ((matMulVecCLM B).comp (tailVecCLM U)))
    (-(matMulVecCLM F).comp (tailVecCLM U))
  h := appendVec (pairVec 0 gObs) 0
  K := prodProperCone (socCone N) (matWsosCone m P)

/-- Objective value of `shapeConRegrNF` at `pairVec ψ ρ` equals `ψ`. -/
theorem shapeConRegrNF_primalObj {m N U Ubar r : ℕ} {s : Fin r → ℕ}
    (B : Matrix (Fin N) (Fin U) ℝ) (gObs : EuclideanSpace ℝ (Fin N))
    (F : Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ)
    (P : ∀ l : Fin r, Matrix (Fin Ubar) (Fin (s l)) ℝ)
    (ψ : ℝ) (ρ : EuclideanSpace ℝ (Fin U)) :
    (shapeConRegrNF B gObs F P).primalObj (pairVec ψ ρ) = ψ := by
  change inner ℝ (pairVec 1 0) (pairVec ψ ρ) = ψ
  rw [inner_pairVec, one_mul, inner_zero_left, add_zero]

/-- Primal feasibility characterization for `shapeConRegrNF` on `pairVec ψ ρ`. -/
theorem shapeConRegrNF_pairVec_mem_primalFeasible_iff {m N U Ubar r : ℕ} {s : Fin r → ℕ}
    (B : Matrix (Fin N) (Fin U) ℝ) (gObs : EuclideanSpace ℝ (Fin N))
    (F : Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ)
    (P : ∀ l : Fin r, Matrix (Fin Ubar) (Fin (s l)) ℝ)
    (ψ : ℝ) (ρ : EuclideanSpace ℝ (Fin U)) :
    pairVec ψ ρ ∈ (shapeConRegrNF B gObs F P).primalFeasible ↔
      pairVec ψ (gObs - WithLp.toLp 2 (B *ᵥ ρ.ofLp)) ∈ socCone N ∧
        WithLp.toLp 2 (F *ᵥ ρ.ofLp) ∈ matWsosCone m P := by
  rw [ConicProgram.mem_primalFeasible_iff]
  dsimp only [shapeConRegrNF]
  simp only [zero_apply, sub_self, true_and, appendCLM_apply, pairVecCLM_apply, neg_apply,
    ContinuousLinearMap.comp_apply, headCoordCLM_apply, tailVecCLM_apply, matMulVecCLM_apply,
    headCoord_pairVec, tailVec_pairVec, ← appendVec_sub, ← pairVec_sub, sub_neg_eq_add, zero_add,
    mem_prodProperCone_iff]

/-- **Soundness of Shape-Constrained Convex Regression (`shapeConRegrNF_sound`)**: for $k \ge 2$,
any primal feasible point `pairVec ψ ρ` of `shapeConRegrNF` constructed from polynomial basis `lagr`
of degree $\le 2k$, Putinar basis polynomials `g` (degree $\le k - 1$) and `gtilde` (degree
$\le k - 2$), and a unisolvent Lagrange basis `lagrBar` of degree $2k - 2$ at nodes `oBar` in
`hypercubeSet m` yields a polynomial $f_\rho$ of total degree at most $2k$ that is convex on
$[-1, 1]^m$ and satisfies $0 \le \psi$ and $\sum_{i=1}^N (g_i - f_\rho(z_i))^2 \le \psi^2$. -/
theorem shapeConRegrNF_sound {m k N U Ubar L Ltilde : ℕ} (hk : 2 ≤ k)
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (hlagr_deg : ∀ v : Fin U, (lagr v).totalDegree ≤ 2 * k)
    (z : Fin N → (Fin m → ℝ)) (gObs : EuclideanSpace ℝ (Fin N))
    (g : Fin L → MvPolynomial (Fin m) ℝ) (hg : ∀ j : Fin L, (g j).totalDegree ≤ k - 1)
    (gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ)
    (hgtilde : ∀ j : Fin Ltilde, (gtilde j).totalDegree ≤ k - 2)
    (oBar : Fin Ubar → (Fin m → ℝ)) (hoBar : ∀ u : Fin Ubar, oBar u ∈ hypercubeSet m)
    (lagrBar : Fin Ubar → MvPolynomial (Fin m) ℝ)
    (hlagrBar : IsUnisolventLagrangeBasis (2 * k - 2) oBar lagrBar)
    {ψ : ℝ} {ρ : EuclideanSpace ℝ (Fin U)}
    (hfeas : pairVec ψ ρ ∈
      (shapeConRegrNF (shapeConRegrEvalMatrix lagr z) gObs (hessianCoefMatrix lagr oBar)
        (putinarMatrices g gtilde oBar)).primalFeasible) :
    (shapeConRegrPoly lagr ρ).totalDegree ≤ 2 * k ∧
      ConvexOn ℝ (hypercubeSet m) (fun x ↦ MvPolynomial.eval x (shapeConRegrPoly lagr ρ)) ∧
      0 ≤ ψ ∧
      ∑ i : Fin N, (gObs i - MvPolynomial.eval (z i) (shapeConRegrPoly lagr ρ)) ^ 2 ≤ ψ ^ 2 := by
  obtain ⟨hsoc, hmat⟩ := (shapeConRegrNF_pairVec_mem_primalFeasible_iff _ _ _ _ ψ ρ).mp hfeas
  have hf_deg : (shapeConRegrPoly lagr ρ).totalDegree ≤ 2 * k :=
    shapeConRegrPoly_totalDegree_le hlagr_deg ρ
  have hd_eq : 2 * k - 2 = 2 * (k - 1) := by omega
  have hd_ge : 1 ≤ k - 1 := by omega
  have hgt_bound : ∀ j : Fin Ltilde, (gtilde j).totalDegree ≤ (k - 1) - 1 := fun j ↦ by
    have := hgtilde j; omega
  have hlagrBar' : IsUnisolventLagrangeBasis (2 * (k - 1)) oBar lagrBar := hd_eq ▸ hlagrBar
  have hH_deg : ∀ a b : Fin m,
      (Optimization.SumOfSquares.hessianMatrix (shapeConRegrPoly lagr ρ) a b).totalDegree ≤
        2 * (k - 1) := fun a b ↦ by
    have h1 := hessianMatrix_totalDegree_le (shapeConRegrPoly lagr ρ) a b
    omega
  have hinterp_eq : matPutinarInterpMat lagrBar
      (WithLp.toLp 2 (hessianCoefMatrix lagr oBar *ᵥ ρ.ofLp)) =
      Optimization.SumOfSquares.hessianMatrix (shapeConRegrPoly lagr ρ) := by
    refine Matrix.ext fun a b ↦ ?_
    rw [matPutinarInterpMat_apply]
    simp_rw [hessianCoefMatrix_matWsosSlice]
    exact (hlagrBar'.2.2 _ (hH_deg a b)).symm
  have hconv : ConvexOn ℝ (hypercubeSet m)
      (fun x ↦ MvPolynomial.eval x (shapeConRegrPoly lagr ρ)) := by
    rw [convexOn_hypercubeSet_iff_posSemidef_hessianEval]
    intro x hx
    rw [hessianEval_def, ← hinterp_eq]
    exact matPutinar_matWsosCone_posSemidef hd_ge g hg gtilde hgt_bound oBar hoBar lagrBar
      hlagrBar' hmat hx
  rw [pairVec_mem_socCone_iff] at hsoc
  have hψ_nonneg : 0 ≤ ψ := (norm_nonneg _).trans hsoc
  have hsq : ‖gObs - WithLp.toLp 2 (shapeConRegrEvalMatrix lagr z *ᵥ ρ.ofLp)‖ ^ 2 ≤ ψ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hψ_nonneg).mpr hsoc
  rw [EuclideanSpace.norm_sq_eq] at hsq
  have hres : (∑ i : Fin N,
      ‖(gObs - WithLp.toLp 2 (shapeConRegrEvalMatrix lagr z *ᵥ ρ.ofLp)) i‖ ^ 2) =
      ∑ i : Fin N, (gObs i - MvPolynomial.eval (z i) (shapeConRegrPoly lagr ρ)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    exact congrArg (fun r : ℝ ↦ (gObs i - r) ^ 2) (shapeConRegrEvalMatrix_mulVec_apply lagr z ρ i)
  rw [hres] at hsq
  exact ⟨hf_deg, hconv, hψ_nonneg, hsq⟩

/-! ### 2. QR dimension reduction, extended formulations, and benchmark statistics -/

/-- Concatenated matrix $[-B \;\; g_{\mathrm{obs}}] \in \mathbb{R}^{N \times (U + 1)}$ with first
$U$ columns equal to $-B$ and last column equal to $g_{\mathrm{obs}}$. -/
def qrSocNegBg {N U : ℕ} (B : Matrix (Fin N) (Fin U) ℝ) (gObs : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin (U + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun v : Fin U ↦ -B i v) (gObs i) j

lemma qrSocNegBg_def {N U : ℕ} (B : Matrix (Fin N) (Fin U) ℝ) (gObs : EuclideanSpace ℝ (Fin N)) :
    qrSocNegBg B gObs =
      Matrix.of fun i j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun v : Fin U ↦ -B i v) (gObs i) j := rfl

@[simp, grind =] lemma qrSocNegBg_apply_castSucc {N U : ℕ} (B : Matrix (Fin N) (Fin U) ℝ)
    (gObs : EuclideanSpace ℝ (Fin N)) (i : Fin N) (v : Fin U) :
    qrSocNegBg B gObs i v.castSucc = -B i v := by simp [qrSocNegBg_def]

@[simp, grind =] lemma qrSocNegBg_apply_last {N U : ℕ} (B : Matrix (Fin N) (Fin U) ℝ)
    (gObs : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    qrSocNegBg B gObs i (Fin.last U) = gObs i := by simp [qrSocNegBg_def]

/-- Appends scalar `1` to `ρ : EuclideanSpace ℝ (Fin U)` to form $(\rho, 1) \in \mathbb{R}^{U + 1}$.
-/
def qrSocRhoOne {U : ℕ} (ρ : EuclideanSpace ℝ (Fin U)) : EuclideanSpace ℝ (Fin (U + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) ρ.ofLp 1)

lemma qrSocRhoOne_def {U : ℕ} (ρ : EuclideanSpace ℝ (Fin U)) :
    qrSocRhoOne ρ = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) ρ.ofLp 1) := rfl

@[simp, grind =] lemma qrSocRhoOne_apply_castSucc {U : ℕ} (ρ : EuclideanSpace ℝ (Fin U))
    (v : Fin U) :
    qrSocRhoOne ρ v.castSucc = ρ v := by
  change Fin.snoc (α := fun _ ↦ ℝ) ρ.ofLp 1 v.castSucc = ρ v; simp

@[simp, grind =] lemma qrSocRhoOne_apply_last {U : ℕ} (ρ : EuclideanSpace ℝ (Fin U)) :
    qrSocRhoOne ρ (Fin.last U) = 1 := by
  change Fin.snoc (α := fun _ ↦ ℝ) ρ.ofLp 1 (Fin.last U) = 1; simp

/-- Identity $[-B \;\; g_{\mathrm{obs}}](\rho, 1) = g_{\mathrm{obs}} - B\rho$. -/
theorem qrSocNegBg_mulVec_rhoOne {N U : ℕ} (B : Matrix (Fin N) (Fin U) ℝ)
    (gObs : EuclideanSpace ℝ (Fin N)) (ρ : EuclideanSpace ℝ (Fin U)) :
    WithLp.toLp 2 (qrSocNegBg B gObs *ᵥ (qrSocRhoOne ρ).ofLp) =
      gObs - WithLp.toLp 2 (B *ᵥ ρ.ofLp) := by
  ext i
  change (qrSocNegBg B gObs *ᵥ (qrSocRhoOne ρ).ofLp) i = gObs i - (B *ᵥ ρ.ofLp) i
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_castSucc]
  simp only [qrSocNegBg_apply_castSucc, qrSocNegBg_apply_last]
  have hc : ∀ v : Fin U, (qrSocRhoOne ρ).ofLp v.castSucc = ρ v := qrSocRhoOne_apply_castSucc ρ
  have hl : (qrSocRhoOne ρ).ofLp (Fin.last U) = 1 := qrSocRhoOne_apply_last ρ
  simp_rw [hc, hl]
  simp only [neg_mul, Finset.sum_neg_distrib, mul_one]
  ring

/-- Isometric residual norm preservation: if $[-B \;\; g_{\mathrm{obs}}] = Q R$ with
$Q^\top Q = I_{U + 1}$, then $\|g_{\mathrm{obs}} - B\rho\|_2 = \|R(\rho, 1)\|_2$ for all $\rho$. -/
theorem qrSocReduction_norm_eq {N U : ℕ} {B : Matrix (Fin N) (Fin U) ℝ}
    {gObs : EuclideanSpace ℝ (Fin N)} {Q : Matrix (Fin N) (Fin (U + 1)) ℝ}
    {R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ}
    (hQR : qrSocNegBg B gObs = Q * R) (hQ : Qᵀ * Q = 1)
    (ρ : EuclideanSpace ℝ (Fin U)) :
    ‖gObs - WithLp.toLp 2 (B *ᵥ ρ.ofLp)‖ =
      ‖(WithLp.toLp 2 (R *ᵥ (qrSocRhoOne ρ).ofLp) : EuclideanSpace ℝ (Fin (U + 1)))‖ := by
  rw [← qrSocNegBg_mulVec_rhoOne, hQR, ← Matrix.mulVec_mulVec]
  let w : Fin (U + 1) → ℝ := R *ᵥ (qrSocRhoOne ρ).ofLp
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h1 : (∑ i : Fin N, ‖(WithLp.toLp 2 (Q *ᵥ w) : EuclideanSpace ℝ (Fin N)) i‖ ^ 2) =
      (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq, abs_mul_abs_self]
  have h2 : (∑ j : Fin (U + 1), ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin (U + 1))) j‖ ^ 2) =
      w ⬝ᵥ w :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq, abs_mul_abs_self]
  have hortho : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ ((Qᵀ * Q) *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2, hortho, hQ, Matrix.one_mulVec]

/-- **QR Second-Order Cone Dimension Reduction (`qrSocReduction_iff`)**: if
$[-B \;\; g_{\mathrm{obs}}] = Q R$ where $Q \in \mathbb{R}^{N \times (U + 1)}$ has orthonormal
columns ($Q^\top Q = I_{U + 1}$), then $(\psi, g_{\mathrm{obs}} - B\rho) \in \mathcal{K}_{\ell_2}$
in $\mathbb{R}^{1 + N}$ if and only if $(\psi, R(\rho, 1)) \in \mathcal{K}_{\ell_2}$ in
$\mathbb{R}^{1 + (U + 1)}$. -/
theorem qrSocReduction_iff {N U : ℕ} {B : Matrix (Fin N) (Fin U) ℝ}
    {gObs : EuclideanSpace ℝ (Fin N)} {Q : Matrix (Fin N) (Fin (U + 1)) ℝ}
    {R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ}
    (hQR : qrSocNegBg B gObs = Q * R) (hQ : Qᵀ * Q = 1)
    (ψ : ℝ) (ρ : EuclideanSpace ℝ (Fin U)) :
    pairVec ψ (gObs - WithLp.toLp 2 (B *ᵥ ρ.ofLp)) ∈ socCone N ↔
      pairVec ψ (WithLp.toLp 2 (R *ᵥ (qrSocRhoOne ρ).ofLp)) ∈ socCone (U + 1) := by
  rw [pairVec_mem_socCone_iff, pairVec_mem_socCone_iff, qrSocReduction_norm_eq hQR hQ ρ]

/-- **Upper-Triangular QR Second-Order Cone Reduction and Orthogonal Residual Split**: when in
addition $R$ is upper triangular (`R.IsUpperTriangular`), the $(U + 1)$-th coordinate of
$R(\rho, 1)$ is the constant $R_{U, U}$ independent of $\rho$, yielding the exact triangular
second-order cone inequality. -/
theorem qrSocReduction_iff_of_upperTriangular {N U : ℕ} {B : Matrix (Fin N) (Fin U) ℝ}
    {gObs : EuclideanSpace ℝ (Fin N)} {Q : Matrix (Fin N) (Fin (U + 1)) ℝ}
    {R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ}
    (hQR : qrSocNegBg B gObs = Q * R) (hQ : Qᵀ * Q = 1) (hR : R.IsUpperTriangular)
    (ψ : ℝ) (ρ : EuclideanSpace ℝ (Fin U)) :
    pairVec ψ (gObs - WithLp.toLp 2 (B *ᵥ ρ.ofLp)) ∈ socCone N ↔
      0 ≤ ψ ∧
        (∑ v : Fin U, (∑ w : Fin U, R v.castSucc w.castSucc * ρ w +
          R v.castSucc (Fin.last U)) ^ 2) + R (Fin.last U) (Fin.last U) ^ 2 ≤ ψ ^ 2 := by
  rw [qrSocReduction_iff hQR hQ ψ ρ, pairVec_mem_socCone_iff]
  let wVec : EuclideanSpace ℝ (Fin (U + 1)) := WithLp.toLp 2 (R *ᵥ (qrSocRhoOne ρ).ofLp)
  have hc : ∀ w : Fin U, (qrSocRhoOne ρ).ofLp w.castSucc = ρ w := qrSocRhoOne_apply_castSucc ρ
  have hl : (qrSocRhoOne ρ).ofLp (Fin.last U) = 1 := qrSocRhoOne_apply_last ρ
  have hnorm_sq : ‖wVec‖ ^ 2 =
      (∑ v : Fin U, (∑ w : Fin U, R v.castSucc w.castSucc * ρ w +
        R v.castSucc (Fin.last U)) ^ 2) + R (Fin.last U) (Fin.last U) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      change (R *ᵥ (qrSocRhoOne ρ).ofLp) v.castSucc = _
      simp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_castSucc, hl, mul_one]
      congr 1
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hc]
    · rw [Real.norm_eq_abs, sq_abs]
      congr 1
      change (R *ᵥ (qrSocRhoOne ρ).ofLp) (Fin.last U) = R (Fin.last U) (Fin.last U)
      simp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_castSucc, hl, mul_one]
      have hzero : ∑ w : Fin U, R (Fin.last U) w.castSucc * (qrSocRhoOne ρ).ofLp w.castSucc = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by
          have h0 : R (Fin.last U) w.castSucc = 0 := hR (Fin.castSucc_lt_last w)
          rw [h0, zero_mul]
      rw [hzero, zero_add]
  rw [← hnorm_sq]
  refine ⟨fun hle ↦ ⟨(norm_nonneg wVec).trans hle,
      (sq_le_sq₀ (norm_nonneg wVec) ((norm_nonneg wVec).trans hle)).mpr hle⟩,
    fun ⟨hψ, hsq⟩ ↦ (sq_le_sq₀ (norm_nonneg wVec) hψ).mp hsq⟩

/-- First $U$ columns of $R \in \mathbb{R}^{(U + 1) \times (U + 1)}$ representing the linear part in
$\rho$ of $R(\rho, 1)$. -/
def qrSocLeftCols {U : ℕ} (R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ) :
    Matrix (Fin (U + 1)) (Fin U) ℝ :=
  Matrix.of fun j v ↦ R j v.castSucc

/-- Last column of $R \in \mathbb{R}^{(U + 1) \times (U + 1)}$ representing the constant offset of
$R(\rho, 1)$. -/
def qrSocLastCol {U : ℕ} (R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ) :
    EuclideanSpace ℝ (Fin (U + 1)) :=
  WithLp.toLp 2 fun j ↦ R j (Fin.last U)

private lemma qrSocLastCol_add_leftCols {U : ℕ} (R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ)
    (ρ : EuclideanSpace ℝ (Fin U)) :
    qrSocLastCol R + WithLp.toLp 2 (qrSocLeftCols R *ᵥ ρ.ofLp) =
      WithLp.toLp 2 (R *ᵥ (qrSocRhoOne ρ).ofLp) := by
  ext j
  change R j (Fin.last U) + (qrSocLeftCols R *ᵥ ρ.ofLp) j = (R *ᵥ (qrSocRhoOne ρ).ofLp) j
  simp only [Matrix.mulVec, dotProduct, qrSocLeftCols, Matrix.of_apply]
  rw [Fin.sum_univ_castSucc]
  have hc : ∀ v : Fin U, (qrSocRhoOne ρ).ofLp v.castSucc = ρ v := qrSocRhoOne_apply_castSucc ρ
  have hl : (qrSocRhoOne ρ).ofLp (Fin.last U) = 1 := qrSocRhoOne_apply_last ρ
  simp_rw [hc, hl]
  ring

/-- QR-reduced natural conic formulation of shape-constrained regression over
$(\psi, \rho) \in \mathbb{R}^{1 + U}$ with conic dimension
$(1 + (U + 1)) + \mathrm{sd}(m)\bar{U} = 2 + U + \mathrm{sd}(m)\bar{U}$. -/
noncomputable def shapeConRegrQRNF {m U Ubar r : ℕ} {s : Fin r → ℕ}
    (R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ)
    (F : Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ)
    (P : ∀ l : Fin r, Matrix (Fin Ubar) (Fin (s l)) ℝ) :
    ConicProgram (1 + U) 0 ((1 + (U + 1)) + (sdim m * Ubar)) where
  c := pairVec 1 0
  A := 0
  b := 0
  G := appendCLM
    (pairVecCLM (-headCoordCLM U) (-(matMulVecCLM (qrSocLeftCols R)).comp (tailVecCLM U)))
    (-(matMulVecCLM F).comp (tailVecCLM U))
  h := appendVec (pairVec 0 (qrSocLastCol R)) 0
  K := prodProperCone (socCone (U + 1)) (matWsosCone m P)

/-- Objective value of `shapeConRegrQRNF` at `pairVec ψ ρ` equals `ψ`. -/
theorem shapeConRegrQRNF_primalObj {m U Ubar r : ℕ} {s : Fin r → ℕ}
    (R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ)
    (F : Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ)
    (P : ∀ l : Fin r, Matrix (Fin Ubar) (Fin (s l)) ℝ)
    (ψ : ℝ) (ρ : EuclideanSpace ℝ (Fin U)) :
    (shapeConRegrQRNF R F P).primalObj (pairVec ψ ρ) = ψ := by
  change inner ℝ (pairVec 1 0) (pairVec ψ ρ) = ψ
  rw [inner_pairVec, one_mul, inner_zero_left, add_zero]

/-- Primal feasibility characterization for `shapeConRegrQRNF` on `pairVec ψ ρ`. -/
theorem shapeConRegrQRNF_pairVec_mem_primalFeasible_iff {m U Ubar r : ℕ} {s : Fin r → ℕ}
    (R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ)
    (F : Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ)
    (P : ∀ l : Fin r, Matrix (Fin Ubar) (Fin (s l)) ℝ)
    (ψ : ℝ) (ρ : EuclideanSpace ℝ (Fin U)) :
    pairVec ψ ρ ∈ (shapeConRegrQRNF R F P).primalFeasible ↔
      pairVec ψ (WithLp.toLp 2 (R *ᵥ (qrSocRhoOne ρ).ofLp)) ∈ socCone (U + 1) ∧
        WithLp.toLp 2 (F *ᵥ ρ.ofLp) ∈ matWsosCone m P := by
  rw [ConicProgram.mem_primalFeasible_iff]
  dsimp only [shapeConRegrQRNF]
  simp only [zero_apply, sub_self, true_and, appendCLM_apply, pairVecCLM_apply, neg_apply,
    ContinuousLinearMap.comp_apply, headCoordCLM_apply, tailVecCLM_apply, matMulVecCLM_apply,
    headCoord_pairVec, tailVec_pairVec, ← appendVec_sub, ← pairVec_sub, sub_neg_eq_add, zero_add,
    qrSocLastCol_add_leftCols, mem_prodProperCone_iff]

/-- Exact primal feasibility equivalence between `shapeConRegrNF` and `shapeConRegrQRNF` whenever
$[-B \;\; g_{\mathrm{obs}}] = Q R$ with $Q^\top Q = I_{U + 1}$. -/
theorem mem_primalFeasible_shapeConRegrNF_iff_qr {m N U Ubar r : ℕ} {s : Fin r → ℕ}
    {B : Matrix (Fin N) (Fin U) ℝ} {gObs : EuclideanSpace ℝ (Fin N)}
    {Q : Matrix (Fin N) (Fin (U + 1)) ℝ} {R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ}
    (hQR : qrSocNegBg B gObs = Q * R) (hQ : Qᵀ * Q = 1)
    (F : Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ)
    (P : ∀ l : Fin r, Matrix (Fin Ubar) (Fin (s l)) ℝ)
    (x : EuclideanSpace ℝ (Fin (1 + U))) :
    x ∈ (shapeConRegrNF B gObs F P).primalFeasible ↔
      x ∈ (shapeConRegrQRNF R F P).primalFeasible := by
  conv_lhs => rw [← pairVec_headCoord_tailVec x]
  conv_rhs => rw [← pairVec_headCoord_tailVec x]
  rw [shapeConRegrNF_pairVec_mem_primalFeasible_iff,
    shapeConRegrQRNF_pairVec_mem_primalFeasible_iff,
    qrSocReduction_iff hQR hQ (headCoord x) (tailVec x)]

/-- Exact primal optimal value equality between `shapeConRegrQRNF` and `shapeConRegrNF` under
$[-B \;\; g_{\mathrm{obs}}] = Q R$ with $Q^\top Q = I_{U + 1}$. -/
theorem primalOptVal_shapeConRegrQRNF_eq {m N U Ubar r : ℕ} {s : Fin r → ℕ}
    {B : Matrix (Fin N) (Fin U) ℝ} {gObs : EuclideanSpace ℝ (Fin N)}
    {Q : Matrix (Fin N) (Fin (U + 1)) ℝ} {R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ}
    (hQR : qrSocNegBg B gObs = Q * R) (hQ : Qᵀ * Q = 1)
    (F : Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ)
    (P : ∀ l : Fin r, Matrix (Fin Ubar) (Fin (s l)) ℝ) :
    (shapeConRegrQRNF R F P).primalOptVal = (shapeConRegrNF B gObs F P).primalOptVal := by
  have hfeas : (shapeConRegrQRNF R F P).primalFeasible =
      (shapeConRegrNF B gObs F P).primalFeasible :=
    Set.ext fun x ↦ (mem_primalFeasible_shapeConRegrNF_iff_qr hQR hQ F P x).symm
  have hobj : (shapeConRegrQRNF R F P).primalObj = (shapeConRegrNF B gObs F P).primalObj := rfl
  simp only [ConicProgram.primalOptVal_def, hfeas, hobj]

/-- Soundness transferred directly to the QR-reduced conic formulation `shapeConRegrQRNF`. -/
theorem shapeConRegrQRNF_sound {m k N U Ubar L Ltilde : ℕ} (hk : 2 ≤ k)
    (lagr : Fin U → MvPolynomial (Fin m) ℝ) (hlagr_deg : ∀ v : Fin U, (lagr v).totalDegree ≤ 2 * k)
    (z : Fin N → (Fin m → ℝ)) (gObs : EuclideanSpace ℝ (Fin N))
    {Q : Matrix (Fin N) (Fin (U + 1)) ℝ} {R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ}
    (hQR : qrSocNegBg (shapeConRegrEvalMatrix lagr z) gObs = Q * R) (hQ : Qᵀ * Q = 1)
    (g : Fin L → MvPolynomial (Fin m) ℝ) (hg : ∀ j : Fin L, (g j).totalDegree ≤ k - 1)
    (gtilde : Fin Ltilde → MvPolynomial (Fin m) ℝ)
    (hgtilde : ∀ j : Fin Ltilde, (gtilde j).totalDegree ≤ k - 2)
    (oBar : Fin Ubar → (Fin m → ℝ)) (hoBar : ∀ u : Fin Ubar, oBar u ∈ hypercubeSet m)
    (lagrBar : Fin Ubar → MvPolynomial (Fin m) ℝ)
    (hlagrBar : IsUnisolventLagrangeBasis (2 * k - 2) oBar lagrBar)
    {ψ : ℝ} {ρ : EuclideanSpace ℝ (Fin U)}
    (hfeas : pairVec ψ ρ ∈
      (shapeConRegrQRNF R (hessianCoefMatrix lagr oBar)
        (putinarMatrices g gtilde oBar)).primalFeasible) :
    (shapeConRegrPoly lagr ρ).totalDegree ≤ 2 * k ∧
      ConvexOn ℝ (hypercubeSet m) (fun x ↦ MvPolynomial.eval x (shapeConRegrPoly lagr ρ)) ∧
      0 ≤ ψ ∧
      ∑ i : Fin N, (gObs i - MvPolynomial.eval (z i) (shapeConRegrPoly lagr ρ)) ^ 2 ≤ ψ ^ 2 :=
  shapeConRegrNF_sound hk lagr hlagr_deg z gObs g hg gtilde hgtilde oBar hoBar lagrBar hlagrBar
    ((mem_primalFeasible_shapeConRegrNF_iff_qr hQR hQ _ _ (pairVec ψ ρ)).mpr hfeas)

/-- Standard-cone PSD extended formulation of `shapeConRegrNF` using `ExtendedFormulation.refl` on
`socCone N` and `matWsosConeEF m P`. -/
noncomputable def shapeConRegrEF {m N U Ubar r : ℕ} {s : Fin r → ℕ}
    (B : Matrix (Fin N) (Fin U) ℝ) (gObs : EuclideanSpace ℝ (Fin N))
    (F : Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ)
    (P : ∀ l : Fin r, Matrix (Fin Ubar) (Fin (s l)) ℝ) :
    ConicProgram ((1 + U) + ∑ l : Fin r, sdim (m * s l)) (0 + sdim m * Ubar)
      ((1 + N) + ∑ l : Fin r, sdim (m * s l)) :=
  (shapeConRegrNF B gObs F P).toExtended
    (((ExtendedFormulation.refl (socCone N)).prod (matWsosConeEF m P)).castDims
      (Nat.zero_add _) (Nat.zero_add _) rfl)

/-- Optimal value preservation for `shapeConRegrEF`. -/
@[simp] theorem primalOptVal_shapeConRegrEF {m N U Ubar r : ℕ} {s : Fin r → ℕ}
    (B : Matrix (Fin N) (Fin U) ℝ) (gObs : EuclideanSpace ℝ (Fin N))
    (F : Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ)
    (P : ∀ l : Fin r, Matrix (Fin Ubar) (Fin (s l)) ℝ) :
    (shapeConRegrEF B gObs F P).primalOptVal = (shapeConRegrNF B gObs F P).primalOptVal :=
  ConicProgram.primalOptVal_toExtended _ _

/-- Standard-cone PSD extended formulation of the QR-reduced program `shapeConRegrQRNF` using
`ExtendedFormulation.refl (socCone (U + 1))` and `matWsosConeEF m P`. -/
noncomputable def shapeConRegrQREF {m U Ubar r : ℕ} {s : Fin r → ℕ}
    (R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ)
    (F : Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ)
    (P : ∀ l : Fin r, Matrix (Fin Ubar) (Fin (s l)) ℝ) :
    ConicProgram ((1 + U) + ∑ l : Fin r, sdim (m * s l)) (0 + sdim m * Ubar)
      ((1 + (U + 1)) + ∑ l : Fin r, sdim (m * s l)) :=
  (shapeConRegrQRNF R F P).toExtended
    (((ExtendedFormulation.refl (socCone (U + 1))).prod (matWsosConeEF m P)).castDims
      (Nat.zero_add _) (Nat.zero_add _) rfl)

/-- Optimal value preservation for `shapeConRegrQREF` (and equality with `shapeConRegrNF` under
isometric QR). -/
@[simp] theorem primalOptVal_shapeConRegrQREF {m U Ubar r : ℕ} {s : Fin r → ℕ}
    (R : Matrix (Fin (U + 1)) (Fin (U + 1)) ℝ)
    (F : Matrix (Fin (sdim m * Ubar)) (Fin U) ℝ)
    (P : ∀ l : Fin r, Matrix (Fin Ubar) (Fin (s l)) ℝ) :
    (shapeConRegrQREF R F P).primalOptVal = (shapeConRegrQRNF R F P).primalOptVal :=
  ConicProgram.primalOptVal_toExtended _ _

/-- Exact natural-versus-extended dimension and barrier-parameter relations for `shapeConRegrQRNF`
and `shapeConRegrQREF`: $1 + (U + 1) = 2 + U$, $\nu = \bar{\nu}$, $p = 0$,
$\bar{p} = q - n - 1$, and $\bar{q} = \bar{n} + 1$. -/
theorem shapeConRegrQREF_dims (m U Ubar r : ℕ) (s : Fin r → ℕ) :
    let stats := matWsosConeStats m Ubar r s
    let n := 1 + U
    let p := 0
    let q := (1 + (U + 1)) + stats.q
    let ν := 2 + stats.ν
    let nBar := n + stats.nAux
    let pBar := p + stats.pAux
    let qBar := (1 + (U + 1)) + stats.qBar
    let νBar := 2 + stats.νBar
    1 + (U + 1) = 2 + U ∧ ν = νBar ∧ p = 0 ∧ pBar = q - n - 1 ∧ qBar = nBar + 1 := by
  dsimp only
  rw [matWsosConeStats_def]
  dsimp only
  omega

/-- Exact verification of the benchmark formulation dimensions $(U, \bar{U}, \nu, n, \bar{n}, q,
\bar{p}, \bar{q})$ for `(m, 2k) = (2, 10)` (`k = 5`), `(3, 8)` (`k = 4`), and `(4, 6)` (`k = 3`). -/
theorem shapeConRegr_table8_stats :
    let U₁ := (2 + 10).choose 2
    let Ubar₁ := (2 + 8).choose 2
    let s₁ := putinarColSizes 2 ((2 + 4).choose 2) ((2 + 3).choose 2)
    let st₁ := matWsosConeStats 2 Ubar₁ 3 s₁
    let U₂ := (3 + 8).choose 3
    let Ubar₂ := (3 + 6).choose 3
    let s₂ := putinarColSizes 3 ((3 + 3).choose 3) ((3 + 2).choose 3)
    let st₂ := matWsosConeStats 3 Ubar₂ 4 s₂
    let U₃ := (4 + 6).choose 4
    let Ubar₃ := (4 + 4).choose 4
    let s₃ := putinarColSizes 4 ((4 + 2).choose 4) ((4 + 1).choose 4)
    let st₃ := matWsosConeStats 4 Ubar₃ 5 s₃
    (U₁ = 66 ∧ Ubar₁ = 45 ∧ 1 + U₁ = 67 ∧ (1 + (U₁ + 1)) + st₁.q = 203 ∧
        2 + st₁.ν = 72 ∧ (1 + U₁) + st₁.nAux = 952 ∧ st₁.pAux = 135 ∧
        (1 + (U₁ + 1)) + st₁.qBar = 953) ∧
      (U₂ = 165 ∧ Ubar₂ = 84 ∧ 1 + U₂ = 166 ∧ (1 + (U₂ + 1)) + st₂.q = 671 ∧
        2 + st₂.ν = 152 ∧ (1 + U₂) + st₂.nAux = 3391) ∧
      (U₃ = 210 ∧ Ubar₃ = 70 ∧ 1 + U₃ = 211 ∧ (1 + (U₃ + 1)) + st₃.q = 912 ∧
        2 + st₃.ν = 142 ∧ (1 + U₃) + st₃.nAux = 2881) := by
  have hc1 : (2 + 10).choose 2 = 66 := by decide
  have hc2 : (2 + 8).choose 2 = 45 := by decide
  have hc3 : (2 + 4).choose 2 = 15 := by decide
  have hc4 : (2 + 3).choose 2 = 10 := by decide
  have hc5 : (3 + 8).choose 3 = 165 := by decide
  have hc6 : (3 + 6).choose 3 = 84 := by decide
  have hc7 : (3 + 3).choose 3 = 20 := by decide
  have hc8 : (3 + 2).choose 3 = 10 := by decide
  have hc9 : (4 + 6).choose 4 = 210 := by decide
  have hc10 : (4 + 4).choose 4 = 70 := by decide
  have hc11 : (4 + 2).choose 4 = 15 := by decide
  have hc12 : (4 + 1).choose 4 = 5 := by decide
  dsimp only
  rw [matWsosConeStats_def, matWsosConeStats_def, matWsosConeStats_def]
  simp only [putinarColSizes_def, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cases_zero, Fin.cases_succ, sdim_def]
  norm_num

/-! ### 3. Intended-domain `m = 2, k = 2` witness and raw-matrix counterexample -/

private lemma sandwich_diag_eq {U n : ℕ} (A : Matrix (Fin U) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin U) :
    (A * M * Aᵀ) u u = ∑ j₁ : Fin n, ∑ j₂ : Fin n, M j₁ j₂ * A u j₁ * A u j₂ := by
  rw [Matrix.mul_apply]
  trans ∑ j₂ : Fin n, ∑ j₁ : Fin n, M j₁ j₂ * A u j₁ * A u j₂
  · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j₁ _ ↦ by ring
  · exact Finset.sum_comm

private lemma hessianEval_X0_sq_add_X1_sq (x : Fin 2 → ℝ) :
    hessianEval ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + MvPolynomial.X 1 ^ 2) x =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  rw [hessianEval_apply, sq, sq, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
    map_add, map_add, map_add]
  fin_cases a <;> fin_cases b <;> simp <;> norm_num

/-- Concrete non-degenerate `m = 2, k = 2` (`2k = 4, U = 15, Ubar = 6, L = 3, Ltilde = 1, N = 3`)
intended-domain witness on `hypercubeSet 2 = [-1, 1]^2`: constructs genuine unisolvent bivariate
Lagrange bases of degrees $4$ and $2$, fits the strictly convex quadratic polynomial
$f(x_0, x_1) = x_0^2 + x_1^2$ to noisy feature observations via `shapeConRegrNF`, and verifies
primal feasibility, polynomial degree $\le 4$, convexity on $[-1, 1]^2$, and the residual bound. -/
theorem shapeConRegr_witness_m2 :
    ∃ (lagr : Fin 15 → MvPolynomial (Fin 2) ℝ)
      (z : Fin 3 → (Fin 2 → ℝ))
      (gObs : EuclideanSpace ℝ (Fin 3))
      (g : Fin 3 → MvPolynomial (Fin 2) ℝ)
      (gtilde : Fin 1 → MvPolynomial (Fin 2) ℝ)
      (oBar : Fin 6 → (Fin 2 → ℝ))
      (lagrBar : Fin 6 → MvPolynomial (Fin 2) ℝ)
      (ρ : EuclideanSpace ℝ (Fin 15)),
      (∀ i : Fin 3, z i ∈ hypercubeSet 2) ∧
      (∀ u : Fin 6, oBar u ∈ hypercubeSet 2) ∧
      IsUnisolventLagrangeBasis 2 oBar lagrBar ∧
      shapeConRegrPoly lagr ρ =
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + MvPolynomial.X 1 ^ 2 ∧
      pairVec 1 ρ ∈
        (shapeConRegrNF (shapeConRegrEvalMatrix lagr z) gObs (hessianCoefMatrix lagr oBar)
          (putinarMatrices g gtilde oBar)).primalFeasible ∧
      ConvexOn ℝ (hypercubeSet 2) (fun x ↦ MvPolynomial.eval x (shapeConRegrPoly lagr ρ)) ∧
      ∑ i : Fin 3, (gObs i - MvPolynomial.eval (z i) (shapeConRegrPoly lagr ρ)) ^ 2 = 1 := by
  have h15 : (2 + 4).choose 2 = 15 := by decide
  have h6 : (2 + 2).choose 2 = 6 := by decide
  obtain ⟨o, lagr, _, hlagr⟩ := h15 ▸ exists_unisolventLagrangeBasis 2 4
  obtain ⟨oBar, lagrBar, hoBar, hlagrBar⟩ := h6 ▸ exists_unisolventLagrangeBasis 2 2
  let fTarget : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  have hf_deg : fTarget.totalDegree ≤ 4 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X])
  let ρ : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2 fun v ↦ MvPolynomial.eval (o v) fTarget
  have hf_eq : shapeConRegrPoly lagr ρ = fTarget := (hlagr.2.2 fTarget hf_deg).symm
  let z : Fin 3 → (Fin 2 → ℝ) := ![![0, 0], ![1, 0], ![0, -1]]
  have hz_box : ∀ i : Fin 3, z i ∈ hypercubeSet 2 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [z]
  let gObs : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 2]
  let g : Fin 3 → MvPolynomial (Fin 2) ℝ := ![1, MvPolynomial.X 0, MvPolynomial.X 1]
  have hg_deg : ∀ j : Fin 3, (g j).totalDegree ≤ 2 - 1 := fun j ↦ by
    change (g j).totalDegree ≤ 1; fin_cases j <;> simp [g, MvPolynomial.totalDegree_X]
  let gtilde : Fin 1 → MvPolynomial (Fin 2) ℝ := ![1]
  have hgt_deg : ∀ j : Fin 1, (gtilde j).totalDegree ≤ 2 - 2 := fun j ↦ by
    change (gtilde j).totalDegree ≤ 0; fin_cases j; simp [gtilde]
  have hres_sum :
      ∑ i : Fin 3, (gObs i - MvPolynomial.eval (z i) (shapeConRegrPoly lagr ρ)) ^ 2 = 1 := by
    rw [hf_eq, Fin.sum_univ_three]; simp [gObs, z, fTarget]; norm_num
  have hsoc : pairVec 1 (gObs - WithLp.toLp 2 (shapeConRegrEvalMatrix lagr z *ᵥ ρ.ofLp)) ∈
      socCone 3 := by
    rw [pairVec_mem_socCone_iff]
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hnorm : (∑ i : Fin 3,
        ‖(gObs - WithLp.toLp 2 (shapeConRegrEvalMatrix lagr z *ᵥ ρ.ofLp)) i‖ ^ 2) =
        ∑ i : Fin 3, (gObs i - MvPolynomial.eval (z i) (shapeConRegrPoly lagr ρ)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      exact congrArg (fun r : ℝ ↦ (gObs i - r) ^ 2) (shapeConRegrEvalMatrix_mulVec_apply lagr z ρ i)
    rw [hnorm, hres_sum]; norm_num
  have hmat : WithLp.toLp 2 (hessianCoefMatrix lagr oBar *ᵥ ρ.ofLp) ∈
      matWsosCone 2 (putinarMatrices g gtilde oBar) := by
    rw [mem_matWsosCone_iff_forall]
    let d0 : Fin (2 * 3) → ℝ := fun p ↦ if (finProdFinEquiv.symm p).2 = 0 then 2 else 0
    have hd0_nn : 0 ≤ d0 := fun p ↦ by dsimp only [d0]; split_ifs <;> norm_num
    let Θ : ∀ l : Fin 3, Matrix (Fin (2 * putinarColSizes 2 3 1 l))
        (Fin (2 * putinarColSizes 2 3 1 l)) ℝ :=
      Fin.cases (Matrix.diagonal d0) (fun _ ↦ 0)
    refine ⟨Θ, Fin.forall_fin_succ.mpr ⟨Matrix.PosSemidef.diagonal hd0_nn,
      fun _ ↦ Matrix.PosSemidef.zero⟩, fun a b u ↦ ?_⟩
    rw [hessianCoefMatrix_mulVec_eq, hessianCoefOp_apply, hf_eq]
    have hpt : (fun u' : Fin 6 ↦ hessianEval fTarget (oBar u')) =
        (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
      funext fun u' ↦ hessianEval_X0_sq_add_X1_sq (oBar u')
    rw [hpt, matWsosSlice_ofPointSymmMat (fun _ ↦ by
      ext i j; simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm])]
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin 2,
        (putinarMatrices g gtilde oBar i.succ * matBlock (Θ i.succ) a b *
          (putinarMatrices g gtilde oBar i.succ)ᵀ) u u) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        let Pᵢ : Matrix (Fin 6) (Fin 1) ℝ := putinarMatrices g gtilde oBar i.succ
        change (Pᵢ * matBlock (0 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) a b * Pᵢᵀ) u u = 0
        rw [matBlock_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
    rw [htail, add_zero]
    let P₀ : Matrix (Fin 6) (Fin 3) ℝ := putinarMatrices g gtilde oBar 0
    change ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b =
      (P₀ * matBlock (Matrix.diagonal d0) a b * P₀ᵀ) u u
    rw [sandwich_diag_eq P₀ (matBlock (Matrix.diagonal d0) a b) u]
    simp only [P₀, putinarMatrices_zero_apply, matBlock_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three]
    have hg0 : MvPolynomial.eval (oBar u) (g 0) = 1 := by simp [g]
    fin_cases a <;> fin_cases b <;>
      simp [d0, Equiv.symm_apply_apply, finProdFinEquiv.injective.eq_iff, hg0]
  have hfeas : pairVec 1 ρ ∈
      (shapeConRegrNF (shapeConRegrEvalMatrix lagr z) gObs (hessianCoefMatrix lagr oBar)
        (putinarMatrices g gtilde oBar)).primalFeasible :=
    (shapeConRegrNF_pairVec_mem_primalFeasible_iff _ _ _ _ 1 ρ).mpr ⟨hsoc, hmat⟩
  have hsound := shapeConRegrNF_sound (le_refl 2) lagr hlagr.1 z gObs g hg_deg gtilde hgt_deg
    oBar hoBar lagrBar hlagrBar hfeas
  exact ⟨lagr, z, gObs, g, gtilde, oBar, lagrBar, ρ, hz_box, hoBar, hlagrBar, hf_eq, hfeas,
    hsound.2.1, hres_sum⟩

private noncomputable def rawCounterNodes : Fin 6 → (Fin 2 → ℝ) :=
  ![![0, 0], ![1 / 2, 0], ![-1 / 2, 0], ![0, 1 / 2], ![0, -1 / 2], ![1 / 2, 1 / 2]]

private noncomputable def rawCounterLagrBar : Fin 6 → MvPolynomial (Fin 2) ℝ :=
  ![1 - MvPolynomial.C 4 * MvPolynomial.X 0 ^ 2 - MvPolynomial.C 4 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C 4 * MvPolynomial.X 0 * MvPolynomial.X 1,
    MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 -
      MvPolynomial.C 4 * MvPolynomial.X 0 * MvPolynomial.X 1,
    MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0,
    MvPolynomial.C 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 -
      MvPolynomial.C 4 * MvPolynomial.X 0 * MvPolynomial.X 1,
    MvPolynomial.C 2 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1,
    MvPolynomial.C 4 * MvPolynomial.X 0 * MvPolynomial.X 1]

private lemma totalDegree_C_mul_X_mul_X (c : ℝ) (i j : Fin 2) :
    (MvPolynomial.C c * (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) *
      MvPolynomial.X j).totalDegree ≤ 2 := by
  calc (MvPolynomial.C c * (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) *
          MvPolynomial.X j).totalDegree
      ≤ (MvPolynomial.C c * (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ)).totalDegree +
          (MvPolynomial.X j : MvPolynomial (Fin 2) ℝ).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ ((MvPolynomial.C c : MvPolynomial (Fin 2) ℝ).totalDegree +
          (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ).totalDegree) +
          (MvPolynomial.X j : MvPolynomial (Fin 2) ℝ).totalDegree :=
        Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
    _ ≤ 2 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

private lemma totalDegree_C_mul_X_pow (c : ℝ) (i : Fin 2) (n : ℕ) :
    (MvPolynomial.C c * (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ n).totalDegree ≤ n := by
  calc (MvPolynomial.C c * (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ n).totalDegree
      ≤ (MvPolynomial.C c : MvPolynomial (Fin 2) ℝ).totalDegree +
          ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ n).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + n := Nat.add_le_add (by simp [MvPolynomial.totalDegree_C])
        ((MvPolynomial.totalDegree_pow _ n).trans (by simp [MvPolynomial.totalDegree_X]))
    _ = n := Nat.zero_add n

private lemma totalDegree_sub_le2 {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (-1 : ℝ)) q
    rw [MvPolynomial.totalDegree_C, zero_add] at hmul
    simpa using hmul
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max_left p.totalDegree hneg)

private lemma hessianEval_rawBadPoly (x : Fin 2 → ℝ) :
    hessianEval (MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 -
      MvPolynomial.C (7 / 48 : ℝ) * MvPolynomial.X 0 ^ 4) x =
      Matrix.diagonal ![1 - (7 / 4 : ℝ) * (x 0) ^ 2, 0] := by
  have hpow4 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 4 =
      (MvPolynomial.X 0 * MvPolynomial.X 0) * (MvPolynomial.X 0 * MvPolynomial.X 0) := by ring
  ext a b
  rw [hessianEval_apply, sq, hpow4]
  fin_cases a <;> fin_cases b <;> simp; ring

/-- **Inherited Un-Square-Rooted Putinar Matrix Counterexample for Shape-Constrained Regression**
(`m = 2, k = 2, 2k = 4, U = 15, Ubar = 6`): for the dyadic bivariate nodes `rawCounterNodes` in
`hypercubeSet 2` and $f(x_0, x_1) = \frac{1}{2} x_0^2 - \frac{7}{48} x_0^4$, every standing
assumption holds and `pairVec 0 ρ` is primal feasible for `shapeConRegrNF` with
`putinarMatricesRaw`, yet $(\nabla^2 f(1, 0))_{0, 0} = -3/4 < 0$ so $f$ is not convex on
`hypercubeSet 2`. -/
theorem shapeConRegr_raw_counterexample_m2_k2 :
    ∃ (o : Fin 15 → (Fin 2 → ℝ))
      (lagr : Fin 15 → MvPolynomial (Fin 2) ℝ)
      (z : Fin 1 → (Fin 2 → ℝ))
      (gObs : EuclideanSpace ℝ (Fin 1))
      (g : Fin 3 → MvPolynomial (Fin 2) ℝ)
      (gtilde : Fin 1 → MvPolynomial (Fin 2) ℝ)
      (oBar : Fin 6 → (Fin 2 → ℝ))
      (lagrBar : Fin 6 → MvPolynomial (Fin 2) ℝ)
      (ρ : EuclideanSpace ℝ (Fin 15)),
      (∀ u : Fin 15, o u ∈ hypercubeSet 2) ∧
      IsUnisolventLagrangeBasis 4 o lagr ∧
      (∀ u : Fin 6, oBar u ∈ hypercubeSet 2) ∧
      IsUnisolventLagrangeBasis 2 oBar lagrBar ∧
      (∀ i : Fin 1, z i ∈ hypercubeSet 2) ∧
      pairVec 0 ρ ∈
        (shapeConRegrNF (shapeConRegrEvalMatrix lagr z) gObs (hessianCoefMatrix lagr oBar)
          (putinarMatricesRaw g gtilde oBar)).primalFeasible ∧
      hessianEval (shapeConRegrPoly lagr ρ) ![1, 0] 0 0 = -3 / 4 ∧
      ¬ ConvexOn ℝ (hypercubeSet 2) (fun x ↦ MvPolynomial.eval x (shapeConRegrPoly lagr ρ)) := by
  have h15 : (2 + 4).choose 2 = 15 := by decide
  obtain ⟨o, lagr, ho, hlagr⟩ := h15 ▸ exists_unisolventLagrangeBasis 2 4
  let oBar := rawCounterNodes
  let lagrBar := rawCounterLagrBar
  have hoBar : ∀ u : Fin 6, oBar u ∈ hypercubeSet 2 := fun u i ↦ by
    fin_cases u <;> fin_cases i <;> simp [oBar, rawCounterNodes] <;> norm_num
  have hlagrBar_deg : ∀ v : Fin 6, (lagrBar v).totalDegree ≤ 2 := fun v ↦ by
    have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      simp [MvPolynomial.totalDegree_X]
    have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      simp [MvPolynomial.totalDegree_X]
    fin_cases v
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_mul_X 4 0 1))
      refine (totalDegree_sub_le2 _ _).trans (max_le ?_ (totalDegree_C_mul_X_pow 4 1 2))
      exact (totalDegree_sub_le2 _ _).trans (max_le (by simp) (totalDegree_C_mul_X_pow 4 0 2))
    · refine (totalDegree_sub_le2 _ _).trans (max_le ?_ (totalDegree_C_mul_X_mul_X 4 0 1))
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (totalDegree_C_mul_X_pow 2 0 2) hX0)
    · exact (totalDegree_sub_le2 _ _).trans (max_le (totalDegree_C_mul_X_pow 2 0 2) hX0)
    · refine (totalDegree_sub_le2 _ _).trans (max_le ?_ (totalDegree_C_mul_X_mul_X 4 0 1))
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (totalDegree_C_mul_X_pow 2 1 2) hX1)
    · exact (totalDegree_sub_le2 _ _).trans (max_le (totalDegree_C_mul_X_pow 2 1 2) hX1)
    · exact totalDegree_C_mul_X_mul_X 4 0 1
  have hlagrBar_eval : ∀ u v : Fin 6,
      MvPolynomial.eval (oBar u) (lagrBar v) = if u = v then 1 else 0 := fun u v ↦ by
    fin_cases u <;> fin_cases v <;>
      simp [oBar, rawCounterNodes, lagrBar, rawCounterLagrBar] <;> norm_num
  have hlagrBar : IsUnisolventLagrangeBasis 2 oBar lagrBar :=
    isUnisolventLagrangeBasis_of_card_eq (by decide) hlagrBar_deg hlagrBar_eval
  let fBad : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 ^ 2 -
      MvPolynomial.C (7 / 48 : ℝ) * MvPolynomial.X 0 ^ 4
  have hfBad_deg : fBad.totalDegree ≤ 4 :=
    (totalDegree_sub_le2 _ _).trans (max_le
      ((totalDegree_C_mul_X_pow (1 / 2) 0 2).trans (by decide))
      (totalDegree_C_mul_X_pow (7 / 48) 0 4))
  let ρ : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2 fun v ↦ MvPolynomial.eval (o v) fBad
  have hf_eq : shapeConRegrPoly lagr ρ = fBad := (hlagr.2.2 fBad hfBad_deg).symm
  let z : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![0, 0]
  have hz : ∀ i : Fin 1, z i ∈ hypercubeSet 2 := fun _ j ↦ by fin_cases j <;> simp [z]
  let gObs : EuclideanSpace ℝ (Fin 1) := 0
  have hsoc : pairVec 0 (gObs - WithLp.toLp 2 (shapeConRegrEvalMatrix lagr z *ᵥ ρ.ofLp)) ∈
      socCone 1 := by
    have hzero : gObs - WithLp.toLp 2 (shapeConRegrEvalMatrix lagr z *ᵥ ρ.ofLp) = 0 := by
      ext i; fin_cases i
      change (0 : ℝ) - (shapeConRegrEvalMatrix lagr z *ᵥ ρ.ofLp) 0 = 0
      rw [shapeConRegrEvalMatrix_mulVec_apply, hf_eq]
      simp [z, fBad]
    rw [hzero, pairVec_mem_socCone_iff, norm_zero]
  let g : Fin 3 → MvPolynomial (Fin 2) ℝ := ![1, MvPolynomial.X 0, MvPolynomial.X 1]
  let gtilde : Fin 1 → MvPolynomial (Fin 2) ℝ := ![1]
  have hmat : WithLp.toLp 2 (hessianCoefMatrix lagr oBar *ᵥ ρ.ofLp) ∈
      matWsosCone 2 (putinarMatricesRaw g gtilde oBar) := by
    rw [mem_matWsosCone_iff_forall]
    let d1 : Fin (2 * 1) → ℝ := fun p ↦ if (finProdFinEquiv.symm p).1 = 0 then 1 else 0
    have hd1_nn : 0 ≤ d1 := fun p ↦ by dsimp only [d1]; split_ifs <;> norm_num
    let Θ : ∀ l : Fin 3, Matrix (Fin (2 * putinarColSizes 2 3 1 l))
        (Fin (2 * putinarColSizes 2 3 1 l)) ℝ :=
      Fin.cases 0 (Fin.cases (Matrix.diagonal d1) (fun _ ↦ 0))
    refine ⟨Θ, Fin.forall_fin_succ.mpr ⟨Matrix.PosSemidef.zero,
      Fin.forall_fin_succ.mpr ⟨Matrix.PosSemidef.diagonal hd1_nn,
        fun _ ↦ Matrix.PosSemidef.zero⟩⟩, fun a b u ↦ ?_⟩
    rw [hessianCoefMatrix_mulVec_eq, hessianCoefOp_apply, hf_eq]
    have hpt : (fun u' : Fin 6 ↦ hessianEval fBad (oBar u')) =
        (fun u' ↦ Matrix.diagonal ![1 - (7 / 4 : ℝ) * (oBar u' 0) ^ 2, 0]) :=
      funext fun u' ↦ hessianEval_rawBadPoly (oBar u')
    rw [hpt, matWsosSlice_ofPointSymmMat (fun _ ↦ Matrix.diagonal_transpose _)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    have h0_zero : (putinarMatricesRaw g gtilde oBar 0 * matBlock (Θ 0) a b *
        (putinarMatricesRaw g gtilde oBar 0)ᵀ) u u = 0 := by
      let P₀ : Matrix (Fin 6) (Fin 3) ℝ := putinarMatricesRaw g gtilde oBar 0
      change (P₀ * matBlock (0 : Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℝ) a b * P₀ᵀ) u u = 0
      rw [matBlock_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
    let i0 : Fin 2 := 0
    let i1 : Fin 2 := 1
    have h2_zero : (putinarMatricesRaw g gtilde oBar i1.succ * matBlock (Θ i1.succ) a b *
        (putinarMatricesRaw g gtilde oBar i1.succ)ᵀ) u u = 0 := by
      let P₂ : Matrix (Fin 6) (Fin 1) ℝ := putinarMatricesRaw g gtilde oBar i1.succ
      change (P₂ * matBlock (0 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) a b * P₂ᵀ) u u = 0
      rw [matBlock_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
    change Matrix.diagonal ![1 - (7 / 4 : ℝ) * (oBar u 0) ^ 2, 0] a b =
      (putinarMatricesRaw g gtilde oBar 0 * matBlock (Θ 0) a b *
          (putinarMatricesRaw g gtilde oBar 0)ᵀ) u u +
        ((putinarMatricesRaw g gtilde oBar i0.succ * matBlock (Θ i0.succ) a b *
            (putinarMatricesRaw g gtilde oBar i0.succ)ᵀ) u u +
          (putinarMatricesRaw g gtilde oBar i1.succ * matBlock (Θ i1.succ) a b *
            (putinarMatricesRaw g gtilde oBar i1.succ)ᵀ) u u)
    rw [h0_zero, h2_zero, zero_add, add_zero]
    let P₁ : Matrix (Fin 6) (Fin 1) ℝ := putinarMatricesRaw g gtilde oBar i0.succ
    change Matrix.diagonal ![1 - (7 / 4 : ℝ) * (oBar u 0) ^ 2, 0] a b =
      (P₁ * matBlock (Matrix.diagonal d1) a b * P₁ᵀ) u u
    rw [sandwich_diag_eq P₁ (matBlock (Matrix.diagonal d1) a b) u]
    simp only [P₁, putinarMatricesRaw_succ_apply, i0, matBlock_apply, Matrix.diagonal_apply,
      Fin.sum_univ_one, gtilde, Matrix.cons_val_zero, map_one, one_mul]
    fin_cases a <;> fin_cases b <;> fin_cases u <;>
      simp [d1, Equiv.symm_apply_apply, finProdFinEquiv.injective.eq_iff, oBar, rawCounterNodes] <;>
      norm_num
  have hfeas : pairVec 0 ρ ∈
      (shapeConRegrNF (shapeConRegrEvalMatrix lagr z) gObs (hessianCoefMatrix lagr oBar)
        (putinarMatricesRaw g gtilde oBar)).primalFeasible :=
    (shapeConRegrNF_pairVec_mem_primalFeasible_iff _ _ _ _ 0 ρ).mpr ⟨hsoc, hmat⟩
  have hneg : hessianEval (shapeConRegrPoly lagr ρ) ![1, 0] 0 0 = -3 / 4 := by
    rw [hf_eq, hessianEval_rawBadPoly]
    simp; norm_num
  have hnot_conv : ¬ ConvexOn ℝ (hypercubeSet 2)
      (fun x ↦ MvPolynomial.eval x (shapeConRegrPoly lagr ρ)) := by
    rw [convexOn_hypercubeSet_iff_posSemidef_hessianEval]
    intro hall
    have hx : (![1, 0] : Fin 2 → ℝ) ∈ hypercubeSet 2 := fun j ↦ by fin_cases j <;> simp
    have hnn := (hall ![1, 0] hx).dotProduct_mulVec_nonneg ![1, 0]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, one_mul, hneg] at hnn
    linarith
  exact ⟨o, lagr, z, gObs, g, gtilde, oBar, lagrBar, ρ, ho, hlagr, hoBar, hlagrBar, hz, hfeas,
    hneg, hnot_conv⟩

end Papers.arxiv_2005_01136
