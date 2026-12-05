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

public import PaperLib.Analysis.Matrix.Loewner.Kantorovich
public import Papers.arxiv_2012_13087.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Range Invariance, Spectral Moment Inequalities, and Kantorovich Bounds

Formalizes the core spectral and range lemmas of Morshed–Ahmad–Noor-E-Alam (`arXiv:2012.13087v1`):

1. **Range invariance (`lem:range`)**: If $x_0 - t \in \mathrm{Range}(G^{-1} A^\top)$ (where
   $t$ is the target center of Problem (1), reducing to $x_0 \in \mathrm{Range}(G^{-1} A^\top)$
   when $t = 0$), then the optimal solution $x^*$ satisfies
   $x^* - t \in \mathrm{Range}(G^{-1} A^\top)$ and every SSD/SSDM iterate satisfies
   $r_k = G^{1/2}(x_k - x^*) \in \mathrm{Range}(G^{-1/2} A^\top) = \mathrm{Range}(\mathbf{T})$.
   We also record an explicit counterexample showing why the `t = 0` formulation fails when `t ≠ 0`.
2. **Spectral moment inequalities (`lem:jm1`, eqs. `(7)–(9)`)**: Bounds on
   $r_k^\top T_i^2 r_k$, $r_k^\top T_i^3 r_k$, and the exact steepest-descent stepsize
   $\alpha_i(x_k) \in [\mu_2(i)^{-1}, (\mu_1^+(i))^{-1}] \subseteq [\mu_2^{-1}, (\mu_1^+)^{-1}]$,
   plus $\alpha_i = 1$ when $G = B$.
3. **Kantorovich / Strang bounds (`lem:strang`, Theorem 7 eqs. `(10)–(12)`)**:
   - Collinear Kantorovich inequality (`strang_kantorovich_collinear`):
     $\|u\|_M^2 \|u\|_{M^{-1}}^2 \le
     \frac{(\lambda_{\max}(M)+\lambda_{\min}(M))^2}{4\lambda_{\min}(M)\lambda_{\max}(M)} \|u\|^4$,
     together with a `2 × 2` counterexample showing why non-collinear $u, v$ fail Strang's
     literally stated bound (`strang_noncollinear_counterexample`).
   - Positive-semidefinite moment ratio bound `(t:5)` (`moment_ratio_psd`) and
     positive-definite ratio bound `(t:7)` (`moment_ratio_posDef`).
   - Counterexample to the non-collinear literal eq. `(10)` (`eq10_counterexample`) and proof of
     the sharp bound `(1 + σ - √σ)^2 / σ` (`moment_ratio_cross_sharp`).

## Main declarations

- `Papers.«arxiv-2012.13087».errTransform_mem_range_totalT`,
  `Papers.«arxiv-2012.13087».ssdStep_mem_range`, `Papers.«arxiv-2012.13087».ssdmStep_mem_range`,
  `Papers.«arxiv-2012.13087».range_lemma_nonzero_t_counterexample`
- `Papers.«arxiv-2012.13087».sketchT_sq_bounds`,
  `Papers.«arxiv-2012.13087».sketchT_cube_bounds`,
  `Papers.«arxiv-2012.13087».ssdStepsize_bounds`,
  `Papers.«arxiv-2012.13087».ssdStepsize_eq_one_of_G_eq_B`
- `Papers.«arxiv-2012.13087».strang_kantorovich_collinear`,
  `Papers.«arxiv-2012.13087».strang_noncollinear_counterexample`,
  `Papers.«arxiv-2012.13087».moment_ratio_psd`,
  `Papers.«arxiv-2012.13087».moment_ratio_posDef`,
  `Papers.«arxiv-2012.13087».eq10_counterexample`,
  `Papers.«arxiv-2012.13087».moment_ratio_cross_sharp`

## Source correspondence

- `sample.tex`:
  - `lem:range`: `errTransform_mem_range_totalT`, `ssdStep_mem_range`, `ssdmStep_mem_range`
  - `lem:jm1`, eqs. `(7)–(9)`: `sketchT_sq_bounds`, `sketchT_cube_bounds`, `ssdStepsize_bounds`
  - `lem:strang`: `strang_kantorovich_collinear`, `strang_noncollinear_counterexample`
  - `th:jm2`, eqs. `(10)–(12)`: `moment_ratio_psd`, `moment_ratio_cross_sharp`,
    `moment_ratio_posDef`

## Formalization notes

- Lemma 3 (`lem:range`) assumes $x_0 \in \mathrm{Range}(G^{-1} A^\top)$, which holds for
  Problem (1) when $t = 0$ (as in `x^* = t - G^{-1} A^\top \lambda`); for general $t$, the
  invariant hypothesis is $x_0 - t \in \mathrm{Range}(G^{-1} A^\top)$.
- Lemma 21 (`lem:strang`) states
  $\|u\|_M^2 \|v\|_{M^{-1}}^2 \le
    \frac{(\lambda_{\max}+\lambda_{\min})^2}{4\lambda_{\min}\lambda_{\max}} \|u\|^2 \|v\|^2$
  for arbitrary $u, v \in \mathbb{R}^n$ rather than collinear $u, v$; Theorem 7 eq. `(10)` applies
  this to non-collinear $u = T r, v = T^{1/2} r$. Both fail on $M = \mathrm{diag}(1, 4)$; the sharp
  cross ratio bound is $(1 + \sigma - \sqrt{\sigma})^2 / \sigma$.

-/

public section

namespace Papers.arxiv_2012_13087

open Matrix
open scoped MatrixOrder InnerProductSpace

section RangeInvariance

/-- Under exactness, `range(G^{-1/2} Aᵀ)` coincides with `range(totalT)`. -/
theorem range_GinvHalf_AT_eq_range_totalT {m n p q : ℕ} (P : SketchProblem m n p q)
    (hEx : P.Exactness) :
    LinearMap.range (matrixInvHalf P.G * P.Aᵀ).mulVecLin = LinearMap.range P.totalT.mulVecLin := by
  rw [P.totalT_eq_sandwich]
  have hgower := null_mul_mul_eq_null P.posSemidef_sumH P.A (P.exactness_implies_null_le hEx)
  have hr : LinearMap.range P.Aᵀ.mulVecLin =
      LinearMap.range (P.Aᵀ * P.sumH * P.A).mulVecLin := hgower.2
  ext v
  simp only [LinearMap.mem_range, mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    have hw : P.Aᵀ *ᵥ w ∈ LinearMap.range P.Aᵀ.mulVecLin := ⟨w, rfl⟩
    rw [hr] at hw
    rcases hw with ⟨u, hu⟩
    rw [mulVecLin_apply] at hu
    refine ⟨matrixHalf P.G *ᵥ u, ?_⟩
    calc (matrixInvHalf P.G * (P.Aᵀ * P.sumH * P.A) * matrixInvHalf P.G) *ᵥ
            (matrixHalf P.G *ᵥ u)
        = matrixInvHalf P.G *ᵥ ((P.Aᵀ * P.sumH * P.A) *ᵥ
            ((matrixInvHalf P.G * matrixHalf P.G) *ᵥ u)) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = matrixInvHalf P.G *ᵥ ((P.Aᵀ * P.sumH * P.A) *ᵥ u) := by
          rw [matrixInvHalf_mul_matrixHalf P.G_posDef, one_mulVec]
      _ = (matrixInvHalf P.G * P.Aᵀ) *ᵥ w := by
          rw [hu, mulVec_mulVec]
  · rintro ⟨u, rfl⟩
    have hu : (P.Aᵀ * P.sumH * P.A) *ᵥ (matrixInvHalf P.G *ᵥ u) ∈
        LinearMap.range (P.Aᵀ * P.sumH * P.A).mulVecLin := ⟨_, rfl⟩
    rw [← hr] at hu
    rcases hu with ⟨w, hw⟩
    rw [mulVecLin_apply] at hw
    refine ⟨w, ?_⟩
    rw [← mulVec_mulVec, hw]
    simp only [Matrix.mul_assoc, mulVec_mulVec]

/-- Under exactness, if both `x - t` and `xStar - t` belong to `range(G⁻¹ Aᵀ)`, then
`errTransform x xStar = G^{1/2} (x - xStar)` lies in `range(totalT)`. -/
theorem errTransform_mem_range_totalT {m n p q : ℕ} (P : SketchProblem m n p q)
    (hEx : P.Exactness) {x xStar : Fin n → ℝ}
    (hx_range : x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin)
    (hxStar_range : xStar - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) :
    P.errTransform x xStar ∈ LinearMap.range P.totalT.mulVecLin := by
  rw [← range_GinvHalf_AT_eq_range_totalT P hEx]
  have hdiff : x - xStar = (x - P.t) - (xStar - P.t) := by abel
  have hmem : x - xStar ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin := by
    rw [hdiff]
    exact Submodule.sub_mem _ hx_range hxStar_range
  rcases hmem with ⟨w, hw⟩
  rw [LinearMap.mem_range] at *
  rw [mulVecLin_apply] at hw
  refine ⟨w, ?_⟩
  rw [SketchProblem.errTransform_def, mulVecLin_apply, ← hw, mulVec_mulVec]
  congr 1
  calc matrixInvHalf P.G * P.Aᵀ
      = (matrixHalf P.G * matrixInvHalf P.G) * (matrixInvHalf P.G * P.Aᵀ) := by
        rw [matrixHalf_mul_matrixInvHalf P.G_posDef, Matrix.one_mul]
    _ = matrixHalf P.G * (matrixInvHalf P.G * matrixInvHalf P.G * P.Aᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = matrixHalf P.G * (P.G⁻¹ * P.Aᵀ) := by
        rw [matrixInvHalf_mul_self P.G_posDef]

/-- Range invariance under a single SSD step: if `x - t ∈ range(G⁻¹ Aᵀ)` then
`ssdStep ω i x - t ∈ range(G⁻¹ Aᵀ)`. -/
theorem ssdStep_mem_range {m n p q : ℕ} (P : SketchProblem m n p q) (ω : ℝ) (i : Fin q)
    {x : Fin n → ℝ} (hx : x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) :
    P.ssdStep ω i x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin := by
  rw [SketchProblem.ssdStep_def]
  have hsub : x - (ω * P.ssdStepsize i x) • P.sketchGradG i x - P.t =
      (x - P.t) - (ω * P.ssdStepsize i x) • P.sketchGradG i x := by abel
  rw [hsub]
  refine Submodule.sub_mem _ hx (Submodule.smul_mem _ _ ?_)
  rw [SketchProblem.sketchGradG_def, SketchProblem.sketchGrad_def]
  refine ⟨P.sketchProjH i *ᵥ (P.A *ᵥ x - P.b), ?_⟩
  simp only [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc]

/-- Range invariance under a single SSDM step: if `xCurr - t, xPrev - t ∈ range(G⁻¹ Aᵀ)`,
then `ssdmStep ω γ i xCurr xPrev - t ∈ range(G⁻¹ Aᵀ)`. -/
theorem ssdmStep_mem_range {m n p q : ℕ} (P : SketchProblem m n p q) (ω γ : ℝ) (i : Fin q)
    {xCurr xPrev : Fin n → ℝ}
    (hxCurr : xCurr - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin)
    (hxPrev : xPrev - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin) :
    P.ssdmStep ω γ i xCurr xPrev - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin := by
  rw [SketchProblem.ssdmStep_def]
  have hsub :
      xCurr - (ω * P.ssdStepsize i xCurr) • P.sketchGradG i xCurr + γ • (xCurr - xPrev) - P.t =
        ((xCurr - P.t) - (ω * P.ssdStepsize i xCurr) • P.sketchGradG i xCurr) +
          γ • ((xCurr - P.t) - (xPrev - P.t)) := by module
  rw [hsub]
  refine Submodule.add_mem _ (Submodule.sub_mem _ hxCurr (Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ hxCurr hxPrev))
  rw [SketchProblem.sketchGradG_def, SketchProblem.sketchGrad_def]
  refine ⟨P.sketchProjH i *ᵥ (P.A *ᵥ xCurr - P.b), ?_⟩
  simp only [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc]

/-- **Counterexample for nonzero target center `t ≠ 0`**:
For `A = ![![1, 0]]`, `b = ![0]`, `t = ![0, 1]`, `G = 1`, `B = 1`, `S 0 = 1`,
`x₀ = 0 ∈ Range(G⁻¹ Aᵀ)` and `x* = ![0, 1]` solves the weighted least-norm problem (`‖x - t‖^2 = 0`
at `A x = b`), yet `r₀ = G^{1/2}(x₀ - x*) = ![0, -1] ∉ Range(G^{-1/2} Aᵀ)`. -/
theorem range_lemma_nonzero_t_counterexample :
    ∃ (P : SketchProblem 1 2 1 1) (x0 xStar : Fin 2 → ℝ),
      P.Exactness ∧
      x0 ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin ∧
      P.A *ᵥ xStar = P.b ∧
      xStar - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin ∧
      P.errTransform x0 xStar ∉ LinearMap.range P.totalT.mulVecLin := by
  classical
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let b : Fin 1 → ℝ := 0
  let t : Fin 2 → ℝ := ![0, 1]
  have hcons : ∃ x : Fin 2 → ℝ, A *ᵥ x = b := ⟨0, by simp [b]⟩
  have hrows : ∀ r : Fin 1, A.row r ≠ 0 := fun r h ↦ by
    have h0 := congrFun h 0
    norm_num [A, Matrix.row_apply] at h0
  let P : SketchProblem 1 2 1 1 :=
    { A := A, b := b, t := t, G := 1, B := 1, S := fun _ ↦ 1,
      G_posDef := Matrix.PosDef.one, B_posDef := Matrix.PosDef.one,
      consistent := hcons, no_zero_rows := hrows }
  have hex : P.Exactness := by
    right
    intro v hv
    have hM : (P.S 0)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp only [P, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, inv_one]
      ext a b'; fin_cases a; fin_cases b'
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
    have hH0 : P.sketchProjH 0 = 1 := by
      rw [SketchProblem.sketchProjH_def]
      simp only [P] at hM ⊢
      rw [hM, symmPinv_def, covariancePseudoInverse_of_posDef Matrix.PosDef.one]
      simp
    have hsum : P.sumH = 1 := by
      rw [SketchProblem.sumH_def, Fin.sum_univ_one, hH0]
    rw [LinearMap.mem_ker, mulVecLin_apply, hsum, one_mulVec] at hv
    rw [LinearMap.mem_ker, mulVecLin_apply, hv, mulVec_zero]
  refine ⟨P, 0, t, hex, Submodule.zero_mem _, ?_, ?_, ?_⟩
  · ext i; fin_cases i; norm_num [P, A, b, t, mulVec, dotProduct, Fin.sum_univ_two]
  · simp [P]
  · intro hmem
    rw [← range_GinvHalf_AT_eq_range_totalT P hex] at hmem
    rcases hmem with ⟨w, hw⟩
    have h1 := congrFun hw 1
    have hinv1 : matrixInvHalf (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [matrixInvHalf_def, CFC.sqrt_one, inv_one]
    have hhalf1 : matrixHalf (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [matrixHalf_def, CFC.sqrt_one]
    simp only [SketchProblem.errTransform_def, P, hhalf1, hinv1, Matrix.one_mul, mulVecLin_apply,
      one_mulVec, zero_sub] at h1
    have hAT1 : (Aᵀ *ᵥ w) 1 = 0 := by
      norm_num [A, mulVec, dotProduct, Fin.sum_univ_one]
    rw [hAT1] at h1
    have ht1 : (-t) 1 = -1 := by simp [t]
    rw [ht1] at h1
    linarith

end RangeInvariance

section SpectralMomentLemma

private lemma mat_pow_three_eq_mul {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    M ^ 3 = M * M * M := by
  rw [pow_succ, pow_succ, pow_one]

/-- **Rayleigh bounds for `T_i^2`**:
For every sketch index `i` and vector `r : Fin n → ℝ`,
`μ_1^+(i) * (r ⬝ᵥ T_i r) ≤ r ⬝ᵥ (T_i^2 r) ≤ μ_2(i) * (r ⬝ᵥ T_i r)`. -/
theorem sketchT_sq_bounds {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q) (r : Fin n → ℝ) :
    P.mu1PosOf i * (r ⬝ᵥ (P.sketchT i *ᵥ r)) ≤ r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r) ∧
      r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r) ≤ P.mu2Of i * (r ⬝ᵥ (P.sketchT i *ᵥ r)) := by
  classical
  set T := P.sketchT i
  have hT_psd : T.PosSemidef := P.posSemidef_sketchT i
  let H := matrixHalf T
  have hH_symm : H.IsSymm := isSymm_matrixHalf T
  have hHH : H * H = T := matrixHalf_mul_self hT_psd
  let u : Fin n → ℝ := H *ᵥ r
  have hu_norm : u ⬝ᵥ u = r ⬝ᵥ (T *ᵥ r) := by
    have := matInner_congr_mul (M := (1 : Matrix (Fin n) (Fin n) ℝ)) hH_symm r r
    simpa only [u, Matrix.mul_one, one_mulVec, hHH] using this
  have hu_quad : u ⬝ᵥ (T *ᵥ u) = r ⬝ᵥ ((T ^ 2) *ᵥ r) := by
    have hcomm : T * H = H * T := by
      rw [← hHH]
      have hcomm1 : Commute (H * H) H := Commute.mul_left (Commute.refl H) (Commute.refl H)
      exact hcomm1.eq
    have h1 : H * T * H = T ^ 2 := by
      calc H * T * H = H * (T * H) := by simp only [Matrix.mul_assoc]
        _ = H * (H * T) := by rw [hcomm]
        _ = (H * H) * T := by simp only [Matrix.mul_assoc]
        _ = T ^ 2 := by rw [hHH, sq]
    calc u ⬝ᵥ (T *ᵥ u) = (H *ᵥ r) ⬝ᵥ (T *ᵥ (H *ᵥ r)) := rfl
      _ = r ⬝ᵥ ((H * T * H) *ᵥ r) := matInner_congr_mul hH_symm r r
      _ = r ⬝ᵥ ((T ^ 2) *ᵥ r) := by rw [h1]
  have hu_range : u ∈ LinearMap.range T.mulVecLin := by
    have hH_range : LinearMap.range H.mulVecLin = LinearMap.range T.mulVecLin := by
      have hle1 : LinearMap.range T.mulVecLin ≤ LinearMap.range H.mulVecLin := by
        rintro _ ⟨v, rfl⟩
        refine ⟨H *ᵥ v, ?_⟩
        simp only [mulVecLin_apply, mulVec_mulVec, hHH]
      have hker1 : LinearMap.ker H.mulVecLin = LinearMap.ker T.mulVecLin := by
        ext v
        simp only [LinearMap.mem_ker, mulVecLin_apply]
        constructor
        · intro hv; rw [← hHH, ← mulVec_mulVec, hv, mulVec_zero]
        · intro hv
          have hdot : (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = 0 := by
            have := matNormSq_matrixHalf_eq hT_psd v
            simpa [matNormSq_def, H, hv] using this
          exact dotProduct_self_eq_zero.mp hdot
      symm
      apply Submodule.eq_of_le_of_finrank_le hle1
      have hk1 := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
      have hk2 := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
      rw [hker1] at hk1
      omega
    rw [← hH_range]
    exact ⟨r, rfl⟩
  rw [← hu_norm, ← hu_quad]
  refine ⟨?_, ?_⟩
  · simpa [SketchProblem.mu1PosOf_def] using
      minPosEigenvalue_mul_dotProduct_le_of_range hT_psd hu_range
  · simpa [SketchProblem.mu2Of_def] using dotProduct_le_maxEigenvalueReal_mul hT_psd.isHermitian u

/-- **Rayleigh bounds for `T_i^3`**:
For every sketch index `i` and vector `r : Fin n → ℝ`,
`μ_1^+(i) * (r ⬝ᵥ T_i^2 r) ≤ r ⬝ᵥ (T_i^3 r) ≤ μ_2(i) * (r ⬝ᵥ T_i^2 r)`. -/
theorem sketchT_cube_bounds {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q) (r : Fin n → ℝ) :
    P.mu1PosOf i * (r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r)) ≤ r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r) ∧
      r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r) ≤ P.mu2Of i * (r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r)) := by
  classical
  set T := P.sketchT i
  have hT_psd : T.PosSemidef := P.posSemidef_sketchT i
  have hT_symm : T.IsSymm := P.isSymm_sketchT i
  let v : Fin n → ℝ := T *ᵥ r
  have hv_norm : v ⬝ᵥ v = r ⬝ᵥ ((T ^ 2) *ᵥ r) := by
    have h1 := matInner_congr_mul (M := (1 : Matrix (Fin n) (Fin n) ℝ)) hT_symm r r
    simpa only [v, Matrix.mul_one, Matrix.one_mul, one_mulVec, ← sq] using h1
  have hv_quad : v ⬝ᵥ (T *ᵥ v) = r ⬝ᵥ ((T ^ 3) *ᵥ r) := by
    have h1 := matInner_congr_mul (M := T) hT_symm r r
    have hT3 : T * T * T = T ^ 3 := (mat_pow_three_eq_mul T).symm
    simpa only [v, hT3] using h1
  have hv_range : v ∈ LinearMap.range T.mulVecLin := ⟨r, rfl⟩
  rw [← hv_norm, ← hv_quad]
  refine ⟨?_, ?_⟩
  · simpa [SketchProblem.mu1PosOf_def] using
      minPosEigenvalue_mul_dotProduct_le_of_range hT_psd hv_range
  · simpa [SketchProblem.mu2Of_def] using dotProduct_le_maxEigenvalueReal_mul hT_psd.isHermitian v

/-- **Stepsize spectral sandwich bounds**:
When `r ⬝ᵥ (T_i^3 r) > 0` (so `P.sketchT i ≠ 0` and `P.mu1PosOf i > 0`), the steepest-descent
stepsize satisfies `1 / μ_2 ≤ 1 / μ_2(i) ≤ α_i(x) ≤ 1 / μ_1^+(i) ≤ 1 / μ_1^+` (when `μ_1^+ > 0`). -/
theorem ssdStepsize_bounds {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ)
    (hdenom_pos : 0 < (P.errTransform x xStar) ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ P.errTransform x xStar)) :
    (P.mu2Of i)⁻¹ ≤ P.ssdStepsize i x ∧
      P.ssdStepsize i x ≤ (P.mu1PosOf i)⁻¹ ∧
      (P.globalMu2)⁻¹ ≤ (P.mu2Of i)⁻¹ ∧
      (0 < P.globalMu1Pos → (P.mu1PosOf i)⁻¹ ≤ (P.globalMu1Pos)⁻¹) := by
  set r := P.errTransform x xStar
  have hcube := sketchT_cube_bounds P i r
  have hT_ne : P.sketchT i ≠ 0 := by
    intro h0
    simp [h0] at hdenom_pos
  have hmu1_pos : 0 < P.mu1PosOf i := by
    rw [SketchProblem.mu1PosOf_def, minPosEigenvalue_pos_iff (P.posSemidef_sketchT i)]
    exact hT_ne
  have hmu2_ge : P.mu1PosOf i ≤ P.mu2Of i :=
    minPosEigenvalue_le_maxEigenvalueReal (P.posSemidef_sketchT i)
  have hmu2_pos : 0 < P.mu2Of i := hmu1_pos.trans_le hmu2_ge
  have halpha : P.ssdStepsize i x =
      (r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r)) / (r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r)) := by
    rw [P.ssdStepsize_eq_ratio_T i hxStar x, ite_eq_right hdenom_pos.ne']
  have hnum_pos : 0 < r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r) := by
    by_contra hle
    push Not at hle
    have hupper := hcube.2.trans (mul_nonpos_of_nonneg_of_nonpos hmu2_pos.le hle)
    linarith
  rw [halpha]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inv_eq_one_div, div_le_div_iff₀ hmu2_pos hdenom_pos, one_mul]
    linarith [hcube.2]
  · rw [inv_eq_one_div, div_le_div_iff₀ hdenom_pos hmu1_pos, one_mul, mul_comm]
    exact hcube.1
  · exact inv_anti₀ hmu2_pos (P.mu2Of_le_globalMu2 i)
  · intro hg1
    exact inv_anti₀ hg1 (P.globalMu1Pos_le_mu1PosOf i)

/-- When `G = B`, the steepest-descent stepsize `ssdStepsize i x` is identically `1`. -/
theorem ssdStepsize_eq_one_of_G_eq_B {m n p q : ℕ} (P : SketchProblem m n p q)
    (hGB : P.G = P.B) (i : Fin q) (x : Fin n → ℝ) :
    P.ssdStepsize i x = 1 := by
  obtain ⟨xStar, hxStar⟩ := P.consistent
  rw [P.ssdStepsize_eq_ratio_T i hxStar x]
  have hsq : P.sketchT i * P.sketchT i = P.sketchT i := P.sketchT_sq_of_G_eq_B hGB i
  have h2 : P.sketchT i ^ 2 = P.sketchT i := by rw [sq, hsq]
  have h3 : P.sketchT i ^ 3 = P.sketchT i := by rw [pow_succ, h2, hsq]
  rw [h2, h3]
  split_ifs with h0
  · rfl
  · exact div_self h0

end SpectralMomentLemma

section KantorovichAndMomentRatios

/-- **Collinear Strang–Kantorovich inequality**:
For any positive definite matrix `M : Matrix (Fin n) (Fin n) ℝ` (`0 < n`) and any vector
`u : Fin n → ℝ`,
`(u ⬝ᵥ (M *ᵥ u)) * (u ⬝ᵥ (M⁻¹ *ᵥ u)) ≤
  ((λ_max(M) + λ_min(M))^2 / (4 * λ_min(M) * λ_max(M))) * (u ⬝ᵥ u)^2`. -/
theorem strang_kantorovich_collinear {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (u : Fin n → ℝ) :
    (u ⬝ᵥ (M *ᵥ u)) * (u ⬝ᵥ (M⁻¹ *ᵥ u)) ≤
      ((maxEigenvalueReal M + minEigenvalueReal M) ^ 2 /
        (4 * minEigenvalueReal M * maxEigenvalueReal M)) * (u ⬝ᵥ u) ^ 2 := by
  classical
  by_cases hu0 : u = 0
  · simp [hu0]
  have hH := hM.isHermitian
  have hlo_spec : minEigenvalueReal M • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hH.eq,
        star_trivial]
    · simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg, star_trivial]
      exact minEigenvalueReal_mul_dotProduct_le hH v
  have hhi_spec : M ≤ maxEigenvalueReal M • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hH.eq,
        star_trivial]
    · simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg, star_trivial]
      exact dotProduct_le_maxEigenvalueReal_mul hH v
  have hm_pos : 0 < minEigenvalueReal M := by
    rw [← minPosEigenvalue_eq_minEigenvalue_of_posDef hM, minPosEigenvalue_pos_iff hM.posSemidef]
    intro h0
    have hpk := hM.eigenvalues_pos 0
    rw [hH.eigenvalues_eq_zero_iff.mpr h0, Pi.zero_apply] at hpk
    exact lt_irrefl 0 hpk
  have hmM : minEigenvalueReal M ≤ maxEigenvalueReal M :=
    minEigenvalueReal_le_maxEigenvalueReal hH
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  have hx_ne : x ≠ 0 := by
    intro h0; apply hu0; ext i; exact congrFun (congrArg WithLp.ofLp h0) i
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let v : EuclideanSpace ℝ (Fin n) := (‖x‖⁻¹ : ℝ) • x
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hx_ne
  have hk := Matrix.re_inner_mul_re_inner_inv_le_kantorovich hm_pos hmM hlo_spec hhi_spec hv_norm
  have hnorm_sq : ‖x‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.real_norm_sq_eq x]
    simp [dotProduct, sq, x]
  have hx_M : ⟪x, M.toEuclideanLin x⟫_ℝ = u ⬝ᵥ (M *ᵥ u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp [x]
  have hx_Minv : ⟪x, M⁻¹.toEuclideanLin x⟫_ℝ = u ⬝ᵥ (M⁻¹ *ᵥ u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp [x]
  have hv_M : RCLike.re ⟪v, M.toEuclideanLin v⟫_ℝ = (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ (M *ᵥ u)) := by
    rw [RCLike.re_to_real]
    simp only [v, map_smul, inner_smul_left, inner_smul_right, conj_trivial, hx_M]
    rw [← mul_assoc, ← hnorm_sq]
    have h2 : ‖x‖⁻¹ * ‖x‖⁻¹ = (‖x‖ ^ 2)⁻¹ := by ring
    rw [h2]
  have hv_Minv : RCLike.re ⟪v, M⁻¹.toEuclideanLin v⟫_ℝ = (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ (M⁻¹ *ᵥ u)) := by
    rw [RCLike.re_to_real]
    simp only [v, map_smul, inner_smul_left, inner_smul_right, conj_trivial, hx_Minv]
    rw [← mul_assoc, ← hnorm_sq]
    have h2 : ‖x‖⁻¹ * ‖x‖⁻¹ = (‖x‖ ^ 2)⁻¹ := by ring
    rw [h2]
  rw [hv_M, hv_Minv] at hk
  have huu_pos : 0 < u ⬝ᵥ u := hnorm_sq ▸ pow_pos hx_norm_pos 2
  have hmul := mul_le_mul_of_nonneg_right hk (sq_nonneg (u ⬝ᵥ u))
  have hsimp : ((u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ M *ᵥ u) * ((u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ M⁻¹ *ᵥ u))) * (u ⬝ᵥ u) ^ 2 =
      (u ⬝ᵥ M *ᵥ u) * (u ⬝ᵥ M⁻¹ *ᵥ u) := by
    field_simp [huu_pos.ne']
  rw [hsimp] at hmul
  simpa only [add_comm] using hmul

private lemma maxEigenvalueReal_le_of_quad {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hquad : ∀ v : n → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ c * (v ⬝ᵥ v)) :
    maxEigenvalueReal M ≤ c := by
  classical
  rw [maxEigenvalueReal_def, dite_eq_left hM, dite_eq_left ‹Nonempty n›]
  dsimp only
  rcases hM.isGreatest_range_eigenvalues_maxEigenvalue.1 with ⟨i, hi⟩
  rw [← hi]
  let xi := hM.eigenvectorBasis i
  have hv_norm : xi.ofLp ⬝ᵥ xi.ofLp = 1 := by
    have hn1 := hM.eigenvectorBasis.orthonormal.norm_eq_one i
    have hsq1 : ‖xi‖ ^ 2 = 1 := by rw [hn1, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at hsq1
    simpa [dotProduct, sq] using hsq1
  have hv_quad : xi.ofLp ⬝ᵥ (M *ᵥ xi.ofLp) = hM.eigenvalues i := by
    rw [hM.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  have hle := hquad xi.ofLp
  rw [hv_quad, hv_norm, mul_one] at hle
  exact hle

private lemma le_minEigenvalueReal_of_quad {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hquad : ∀ v : n → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) :
    c ≤ minEigenvalueReal M := by
  classical
  rw [minEigenvalueReal_def, dite_eq_left hM, dite_eq_left ‹Nonempty n›]
  dsimp only
  rcases hM.isLeast_range_eigenvalues_minEigenvalue.1 with ⟨i, hi⟩
  rw [← hi]
  let xi := hM.eigenvectorBasis i
  have hv_norm : xi.ofLp ⬝ᵥ xi.ofLp = 1 := by
    have hn1 := hM.eigenvectorBasis.orthonormal.norm_eq_one i
    have hsq1 : ‖xi‖ ^ 2 = 1 := by rw [hn1, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at hsq1
    simpa [dotProduct, sq] using hsq1
  have hv_quad : xi.ofLp ⬝ᵥ (M *ᵥ xi.ofLp) = hM.eigenvalues i := by
    rw [hM.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  have hge := hquad xi.ofLp
  rw [hv_quad, hv_norm, mul_one] at hge
  exact hge

private lemma diag_one_four_eigenvalues :
    maxEigenvalueReal (diagonal ![1, 4] : Matrix (Fin 2) (Fin 2) ℝ) = 4 ∧
      minEigenvalueReal (diagonal ![1, 4] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  have hM_pd : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM_herm := hM_pd.isHermitian
  have hmax : maxEigenvalueReal M = 4 := by
    have h4_le : 4 ≤ maxEigenvalueReal M := by
      have h1 := dotProduct_le_maxEigenvalueReal_mul hM_herm ![0, 1]
      have hM01 : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (M *ᵥ ![0, 1]) = 4 := by
        simp [M, dotProduct, mulVec]
      have h01 : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 1 := by simp [dotProduct]
      rw [hM01, h01, mul_one] at h1
      exact h1
    have hle4 : maxEigenvalueReal M ≤ 4 := maxEigenvalueReal_le_of_quad hM_herm fun v ↦ by
      simp only [M, dotProduct, mulVec, diagonal_apply, Fin.sum_univ_two, ite_mul, zero_mul,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    linarith
  have hmin : minEigenvalueReal M = 1 := by
    have hle1 : minEigenvalueReal M ≤ 1 := by
      have h1 := minEigenvalueReal_mul_dotProduct_le hM_herm ![1, 0]
      have hM10 : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (M *ᵥ ![1, 0]) = 1 := by
        simp [M, dotProduct, mulVec]
      have h10 : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by simp [dotProduct]
      rw [hM10, h10, mul_one] at h1
      exact h1
    have h1le : 1 ≤ minEigenvalueReal M := le_minEigenvalueReal_of_quad hM_herm fun v ↦ by
      simp only [M, dotProduct, mulVec, diagonal_apply, Fin.sum_univ_two, ite_mul, zero_mul,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    linarith
  exact ⟨hmax, hmin⟩

/-- **Non-collinear counterexample to the bilinear Kantorovich bound**:
Strang's bound fails for non-collinear `u, v`: for `M = diag(1, 4)`, `u = ![1, 2]`, `v = ![2, 1]`,
`‖u‖_M^2 ‖v‖_{M⁻¹}^2 = 17 * (17/4) = 289/4 = 72.25 > 625/16 = 39.0625`. -/
theorem strang_noncollinear_counterexample :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ),
      M.PosDef ∧
      maxEigenvalueReal M = 4 ∧
      minEigenvalueReal M = 1 ∧
      ((maxEigenvalueReal M + minEigenvalueReal M) ^ 2 /
        (4 * minEigenvalueReal M * maxEigenvalueReal M)) * (u ⬝ᵥ u) * (v ⬝ᵥ v) <
          (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M⁻¹ *ᵥ v)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  let u : Fin 2 → ℝ := ![1, 2]
  let v : Fin 2 → ℝ := ![2, 1]
  have hM_pd : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have ⟨hmax, hmin⟩ := diag_one_four_eigenvalues
  refine ⟨M, u, v, hM_pd, hmax, hmin, ?_⟩
  have hMinv : M⁻¹ = diagonal ![1, 1 / 4] := by
    apply Matrix.inv_eq_right_inv
    rw [show M = diagonal ![1, 4] from rfl, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [hmax, hmin, hMinv]
  have huu : u ⬝ᵥ u = 5 := by simp [u, dotProduct]; norm_num
  have hvv : v ⬝ᵥ v = 5 := by simp [v, dotProduct]; norm_num
  have huMu : u ⬝ᵥ (M *ᵥ u) = 17 := by simp [M, u, dotProduct, mulVec]; norm_num
  have hvMinvv : v ⬝ᵥ (diagonal ![1, 1 / 4] *ᵥ v) = 17 / 4 := by
    simp [v, dotProduct, mulVec]; norm_num
  rw [huu, hvv, huMu, hvMinvv]
  norm_num

/-- **Cross moment-ratio counterexample for `T_0 = diag(1, 4)`**:
With `G = 1`, `B = diag(1, 4)`, `A = diag(1, 2)`, `S = 1`, we have `T_0 = diag(1, 4) ≻ 0`,
`μ_1(0) = 1`, `μ_2(0) = 4`, `σ_0 = 4`, `(1 + σ_0)^2 / (4 σ_0) = 25/16`, yet at `r = ![2, 1]` the
moment ratio `(r ⬝ᵥ r) (r ⬝ᵥ T_0^3 r) / ((r ⬝ᵥ T_0 r) (r ⬝ᵥ T_0^2 r))` equals `17/8 > 25/16`. -/
theorem eq10_counterexample :
    ∃ (P : SketchProblem 2 2 2 1) (r : Fin 2 → ℝ),
      (P.sketchT 0).PosDef ∧
      P.mu1Of 0 = 1 ∧
      P.mu2Of 0 = 4 ∧
      P.sigmaOf 0 = 4 ∧
      ((1 + P.sigmaOf 0) ^ 2 / (4 * P.sigmaOf 0)) <
        ((r ⬝ᵥ r) * (r ⬝ᵥ ((P.sketchT 0 ^ 3) *ᵥ r))) /
          ((r ⬝ᵥ (P.sketchT 0 *ᵥ r)) * (r ⬝ᵥ ((P.sketchT 0 ^ 2) *ᵥ r))) := by
  classical
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  have hB : B.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hrows : ∀ r : Fin 2, A.row r ≠ 0 := fun r h ↦ by
    fin_cases r
    · have := congrFun h 0; simp [A] at this
    · have := congrFun h 1; simp [A] at this
  let P : SketchProblem 2 2 2 1 :=
    { A := A, b := 0, t := 0, G := 1, B := B, S := fun _ ↦ 1,
      G_posDef := Matrix.PosDef.one, B_posDef := hB,
      consistent := ⟨0, by simp⟩, no_zero_rows := hrows }
  have hBinv : B⁻¹ = diagonal ![1, 1 / 4] := by
    apply Matrix.inv_eq_right_inv
    rw [show B = diagonal ![1, 4] from rfl, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hM : (P.S 0)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S 0 = 1 := by
    simp only [P]
    rw [hBinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hH : P.sketchProjH 0 = 1 := by
    rw [SketchProblem.sketchProjH_def]
    simp only [P] at hM ⊢
    rw [hM, symmPinv_def, covariancePseudoInverse_of_posDef Matrix.PosDef.one]
    simp
  have hZ : P.sketchZ 0 = diagonal ![1, 4] := by
    rw [SketchProblem.sketchZ_def, hH]
    simp only [P]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv1 : matrixInvHalf (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [matrixInvHalf_def, CFC.sqrt_one, inv_one]
  have hT : P.sketchT 0 = diagonal ![1, 4] := by
    rw [SketchProblem.sketchT_def]
    simp only [P] at hZ ⊢
    rw [hZ, hinv1, Matrix.one_mul, Matrix.mul_one]
  have hT_pd : (P.sketchT 0).PosDef := by
    rw [hT]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have ⟨hmax, hmin⟩ := diag_one_four_eigenvalues
  have hmu1 : P.mu1Of 0 = 1 := by rw [SketchProblem.mu1Of_def, hT, hmin]
  have hmu2 : P.mu2Of 0 = 4 := by rw [SketchProblem.mu2Of_def, hT, hmax]
  have hmu1p : P.mu1PosOf 0 = 1 := by
    rw [SketchProblem.mu1PosOf_def, hT, minPosEigenvalue_eq_minEigenvalue_of_posDef
      (by rw [← hT]; exact hT_pd), hmin]
  have hsig : P.sigmaOf 0 = 4 := by rw [SketchProblem.sigmaOf_def, hmu2, hmu1p]; norm_num
  refine ⟨P, ![2, 1], hT_pd, hmu1, hmu2, hsig, ?_⟩
  rw [hsig, hT]
  have hT2 : (diagonal (![1, 4] : Fin 2 → ℝ)) ^ 2 = diagonal ![1, 16] := by
    rw [sq, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hT3 : (diagonal (![1, 4] : Fin 2 → ℝ)) ^ 3 = diagonal ![1, 64] := by
    rw [pow_succ, hT2, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [hT2, hT3]
  have h00 : (![2, 1] : Fin 2 → ℝ) ⬝ᵥ ![2, 1] = 5 := by simp [dotProduct]; norm_num
  have h01 : (![2, 1] : Fin 2 → ℝ) ⬝ᵥ (diagonal ![1, 4] *ᵥ ![2, 1]) = 8 := by
    simp [dotProduct, mulVec]; norm_num
  have h02 : (![2, 1] : Fin 2 → ℝ) ⬝ᵥ (diagonal ![1, 16] *ᵥ ![2, 1]) = 20 := by
    simp [dotProduct, mulVec]; norm_num
  have h03 : (![2, 1] : Fin 2 → ℝ) ⬝ᵥ (diagonal ![1, 64] *ᵥ ![2, 1]) = 68 := by
    simp [dotProduct, mulVec]; norm_num
  rw [h00, h01, h02, h03]
  norm_num

/-- **Positive-definite Kantorovich moment-ratio inequality**:
When `T_i ≻ 0` (on `n > 0`),
`(r ⬝ᵥ T_i r) * (r ⬝ᵥ T_i^3 r) ≤ ((1 + σ_i)^2 / (4 σ_i)) * (r ⬝ᵥ T_i^2 r)^2`. -/
theorem moment_ratio_posDef {m n p q : ℕ} [NeZero n] (P : SketchProblem m n p q) (i : Fin q)
    (hT_pd : (P.sketchT i).PosDef) (r : Fin n → ℝ) :
    (r ⬝ᵥ (P.sketchT i *ᵥ r)) * (r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r)) ≤
      ((1 + P.sigmaOf i) ^ 2 / (4 * P.sigmaOf i)) * (r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r)) ^ 2 := by
  classical
  set T := P.sketchT i
  have hT_symm : T.IsSymm := P.isSymm_sketchT i
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp hT_pd.isUnit
  let u : Fin n → ℝ := T *ᵥ r
  have hu_norm : u ⬝ᵥ u = r ⬝ᵥ ((T ^ 2) *ᵥ r) := by
    have := matInner_congr_mul (M := (1 : Matrix (Fin n) (Fin n) ℝ)) hT_symm r r
    simpa only [u, Matrix.one_mul, Matrix.mul_one, one_mulVec, ← sq] using this
  have hu_T : u ⬝ᵥ (T *ᵥ u) = r ⬝ᵥ ((T ^ 3) *ᵥ r) := by
    have hT3 : T * T * T = T ^ 3 := (mat_pow_three_eq_mul T).symm
    have := matInner_congr_mul (M := T) hT_symm r r
    simpa only [u, hT3] using this
  have hu_Tinv : u ⬝ᵥ (T⁻¹ *ᵥ u) = r ⬝ᵥ (T *ᵥ r) := by
    have hTinvT : T *ᵥ (T⁻¹ *ᵥ (T *ᵥ r)) = T *ᵥ r := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv T hdet, one_mulVec]
    calc u ⬝ᵥ (T⁻¹ *ᵥ u)
        = (T *ᵥ r) ⬝ᵥ (T⁻¹ *ᵥ (T *ᵥ r)) := rfl
      _ = (T⁻¹ *ᵥ (T *ᵥ r)) ⬝ᵥ (T *ᵥ r) := dotProduct_comm _ _
      _ = r ⬝ᵥ (T *ᵥ (T⁻¹ *ᵥ (T *ᵥ r))) := symm_dotProduct_mulVec_comm hT_symm _ _
      _ = r ⬝ᵥ (T *ᵥ r) := by rw [hTinvT]
  have hk := strang_kantorovich_collinear hT_pd u
  rw [hu_T, hu_Tinv, hu_norm] at hk
  have hmu1p : P.mu1PosOf i = minEigenvalueReal T := by
    rw [SketchProblem.mu1PosOf_def, minPosEigenvalue_eq_minEigenvalue_of_posDef hT_pd]
  have hmu1_pos : 0 < minEigenvalueReal T := by
    rw [← hmu1p, SketchProblem.mu1PosOf_def, minPosEigenvalue_pos_iff (P.posSemidef_sketchT i)]
    intro h0
    obtain ⟨k⟩ := (inferInstance : Nonempty (Fin n))
    have hpos := hT_pd.eigenvalues_pos k
    have h0' : hT_pd.isHermitian.eigenvalues k = 0 := by
      rw [hT_pd.isHermitian.eigenvalues_eq_zero_iff.mpr h0]; simp
    linarith
  have hmu2_pos : 0 < maxEigenvalueReal T :=
    hmu1_pos.trans_le (minEigenvalueReal_le_maxEigenvalueReal hT_pd.isHermitian)
  have hratio : (maxEigenvalueReal T + minEigenvalueReal T) ^ 2 /
      (4 * minEigenvalueReal T * maxEigenvalueReal T) =
      (1 + P.sigmaOf i) ^ 2 / (4 * P.sigmaOf i) := by
    rw [SketchProblem.sigmaOf_def, SketchProblem.mu2Of_def, hmu1p]
    change (maxEigenvalueReal T + minEigenvalueReal T) ^ 2 /
        (4 * minEigenvalueReal T * maxEigenvalueReal T) =
      (1 + maxEigenvalueReal T / minEigenvalueReal T) ^ 2 /
        (4 * (maxEigenvalueReal T / minEigenvalueReal T))
    field_simp [hmu1_pos.ne', hmu2_pos.ne']
    ring
  rw [hratio] at hk
  linarith

/-- **Positive-semidefinite Kantorovich moment-ratio inequality**:
For every sketch index `i` and vector `r : Fin n → ℝ`,
`(r ⬝ᵥ T_i^2 r)^2 ≤ (r ⬝ᵥ T_i r) * (r ⬝ᵥ T_i^3 r) ≤
  (1 + (μ_2(i) - μ_1(i))^2 / (4 μ_1^+(i)^2)) * (r ⬝ᵥ T_i^2 r)^2`
and when `μ_1^+(i) > 0`, `1 + (μ_2(i) - μ_1(i))^2 / (4 μ_1^+(i)^2) ≤ 1 + σ_i^2 / 4`. -/
theorem moment_ratio_psd {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q) (r : Fin n → ℝ) :
    (r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r)) ^ 2 ≤
      (r ⬝ᵥ (P.sketchT i *ᵥ r)) * (r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r)) ∧
    (r ⬝ᵥ (P.sketchT i *ᵥ r)) * (r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r)) ≤
      (1 + (P.mu2Of i - P.mu1Of i) ^ 2 / (4 * (P.mu1PosOf i) ^ 2)) *
        (r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r)) ^ 2 ∧
    (0 < P.mu1PosOf i →
      1 + (P.mu2Of i - P.mu1Of i) ^ 2 / (4 * (P.mu1PosOf i) ^ 2) ≤ 1 + (P.sigmaOf i) ^ 2 / 4) := by
  classical
  set T := P.sketchT i
  have hT_psd : T.PosSemidef := P.posSemidef_sketchT i
  have hT_symm : T.IsSymm := P.isSymm_sketchT i
  let H := matrixHalf T
  have hH_symm : H.IsSymm := isSymm_matrixHalf T
  have hHH : H * H = T := matrixHalf_mul_self hT_psd
  have hcomm : T * H = H * T := by
    rw [← hHH]
    exact (Commute.mul_left (Commute.refl H) (Commute.refl H)).eq
  let a : Fin n → ℝ := H *ᵥ r
  let b : Fin n → ℝ := T *ᵥ a
  have ha_norm : a ⬝ᵥ a = r ⬝ᵥ (T *ᵥ r) := by
    have := matInner_congr_mul (M := (1 : Matrix (Fin n) (Fin n) ℝ)) hH_symm r r
    simpa only [a, Matrix.mul_one, one_mulVec, hHH] using this
  have hab : a ⬝ᵥ b = r ⬝ᵥ ((T ^ 2) *ᵥ r) := by
    have hT2 : H * T * H = T ^ 2 := by
      calc H * T * H = H * (T * H) := by simp only [Matrix.mul_assoc]
        _ = H * (H * T) := by rw [hcomm]
        _ = (H * H) * T := by simp only [Matrix.mul_assoc]
        _ = T ^ 2 := by rw [hHH, sq]
    calc a ⬝ᵥ b = (H *ᵥ r) ⬝ᵥ (T *ᵥ (H *ᵥ r)) := rfl
      _ = r ⬝ᵥ ((H * T * H) *ᵥ r) := matInner_congr_mul hH_symm r r
      _ = r ⬝ᵥ ((T ^ 2) *ᵥ r) := by rw [hT2]
  have hb_norm : b ⬝ᵥ b = r ⬝ᵥ ((T ^ 3) *ᵥ r) := by
    have hT3 : H * (T * T) * H = T ^ 3 := by
      calc H * (T * T) * H = H * (T * (T * H)) := by simp only [Matrix.mul_assoc]
        _ = H * (T * (H * T)) := by rw [hcomm]
        _ = H * ((T * H) * T) := by simp only [Matrix.mul_assoc]
        _ = H * ((H * T) * T) := by rw [hcomm]
        _ = (H * H) * T * T := by simp only [Matrix.mul_assoc]
        _ = T ^ 3 := by rw [hHH, mat_pow_three_eq_mul]
    have hbb_eq : b ⬝ᵥ b = a ⬝ᵥ ((T * T) *ᵥ a) := by
      have := matInner_congr_mul (M := (1 : Matrix (Fin n) (Fin n) ℝ)) hT_symm a a
      simpa only [b, Matrix.mul_one, one_mulVec] using this
    rw [hbb_eq]
    calc (H *ᵥ r) ⬝ᵥ ((T * T) *ᵥ (H *ᵥ r))
        = r ⬝ᵥ ((H * (T * T) * H) *ᵥ r) := matInner_congr_mul hH_symm r r
      _ = r ⬝ᵥ ((T ^ 3) *ᵥ r) := by rw [hT3]
  have hCS : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
    let xa : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
    let xb : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
    have hinner : ⟪xa, xb⟫_ℝ ^ 2 ≤ ‖xa‖ ^ 2 * ‖xb‖ ^ 2 := by
      have h2 := abs_real_inner_le_norm xa xb
      have hnn : 0 ≤ ‖xa‖ * ‖xb‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      calc ⟪xa, xb⟫_ℝ ^ 2 = |⟪xa, xb⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖xa‖ * ‖xb‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = ‖xa‖ ^ 2 * ‖xb‖ ^ 2 := by ring
    have haa_eq : ‖xa‖ ^ 2 = a ⬝ᵥ a := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, xa]
    have hbb_eq : ‖xb‖ ^ 2 = b ⬝ᵥ b := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, xb]
    have hab_eq : ⟪xa, xb⟫_ℝ = a ⬝ᵥ b := by
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    rwa [haa_eq, hbb_eq, hab_eq] at hinner
  have h1 : (r ⬝ᵥ ((T ^ 2) *ᵥ r)) ^ 2 ≤ (r ⬝ᵥ (T *ᵥ r)) * (r ⬝ᵥ ((T ^ 3) *ᵥ r)) := by
    rw [← ha_norm, ← hab, ← hb_norm]; exact hCS
  refine ⟨h1, ?_, ?_⟩
  · by_cases hT0 : T = 0
    · rw [hT0]; simp
    have hmu1p_pos : 0 < P.mu1PosOf i := by
      rw [SketchProblem.mu1PosOf_def, minPosEigenvalue_pos_iff hT_psd]
      exact hT0
    have hquad_H : 0 ≤ (P.mu1Of i + P.mu2Of i) * (a ⬝ᵥ (T *ᵥ a)) -
        ((T *ᵥ a) ⬝ᵥ (T *ᵥ a)) - P.mu1Of i * P.mu2Of i * (a ⬝ᵥ a) := by
      have hH_herm := hT_psd.isHermitian
      have hne : Nonempty (Fin n) := by
        by_contra hE
        rw [not_nonempty_iff] at hE
        apply hT0; ext k l; exact (hE.false k).elim
      let _ := hne
      let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
      have haa : a ⬝ᵥ a = ∑ k : Fin n, (hH_herm.eigenvectorBasis.repr x k) ^ 2 := by
        calc a ⬝ᵥ a = ‖x‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq x]; simp [dotProduct, sq, x]
          _ = ‖hH_herm.eigenvectorBasis.repr x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
          _ = ∑ k, (hH_herm.eigenvectorBasis.repr x k) ^ 2 :=
              EuclideanSpace.real_norm_sq_eq (hH_herm.eigenvectorBasis.repr x)
      have hrepr : ∀ k, hH_herm.eigenvectorBasis.repr (WithLp.toLp 2 (T *ᵥ a)) k =
          hH_herm.eigenvalues k * hH_herm.eigenvectorBasis.repr x k := by
        intro k
        rw [hH_herm.eigenvectorBasis.repr_apply_apply, hH_herm.eigenvectorBasis.repr_apply_apply]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
        rw [dotProduct_comm (T *ᵥ a) _,
          ← symm_dotProduct_mulVec_comm hT_symm a (hH_herm.eigenvectorBasis k).ofLp,
          hH_herm.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, dotProduct_comm]
      have haTa : a ⬝ᵥ (T *ᵥ a) =
          ∑ k : Fin n, hH_herm.eigenvalues k * (hH_herm.eigenvectorBasis.repr x k) ^ 2 := by
        calc a ⬝ᵥ (T *ᵥ a) = ⟪x, WithLp.toLp 2 (T *ᵥ a)⟫_ℝ := by
              rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
          _ = ⟪hH_herm.eigenvectorBasis.repr x,
                hH_herm.eigenvectorBasis.repr (WithLp.toLp 2 (T *ᵥ a))⟫_ℝ :=
              (hH_herm.eigenvectorBasis.repr.inner_map_map _ _).symm
          _ = ∑ k, hH_herm.eigenvalues k * (hH_herm.eigenvectorBasis.repr x k) ^ 2 := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
              simp only [dotProduct, hrepr]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hTaTa : (T *ᵥ a) ⬝ᵥ (T *ᵥ a) =
          ∑ k : Fin n, hH_herm.eigenvalues k ^ 2 * (hH_herm.eigenvectorBasis.repr x k) ^ 2 := by
        calc (T *ᵥ a) ⬝ᵥ (T *ᵥ a) = ‖WithLp.toLp 2 (T *ᵥ a)‖ ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
          _ = ‖hH_herm.eigenvectorBasis.repr (WithLp.toLp 2 (T *ᵥ a))‖ ^ 2 := by
              rw [LinearIsometryEquiv.norm_map]
          _ = ∑ k, (hH_herm.eigenvectorBasis.repr (WithLp.toLp 2 (T *ᵥ a)) k) ^ 2 :=
              EuclideanSpace.real_norm_sq_eq _
          _ = ∑ k, hH_herm.eigenvalues k ^ 2 * (hH_herm.eigenvectorBasis.repr x k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hrepr]; ring
      rw [haa, haTa, hTaTa]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      have hmin_le : P.mu1Of i ≤ hH_herm.eigenvalues k := by
        have h1 := minEigenvalueReal_mul_dotProduct_le hH_herm (hH_herm.eigenvectorBasis k).ofLp
        have h2 : (hH_herm.eigenvectorBasis k).ofLp ⬝ᵥ (hH_herm.eigenvectorBasis k).ofLp = 1 := by
          have hn1 := hH_herm.eigenvectorBasis.orthonormal.norm_eq_one k
          have hsq1 : ‖hH_herm.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hn1, one_pow]
          rw [EuclideanSpace.real_norm_sq_eq] at hsq1
          simpa [dotProduct, sq] using hsq1
        have h3 : (hH_herm.eigenvectorBasis k).ofLp ⬝ᵥ
            (T *ᵥ (hH_herm.eigenvectorBasis k).ofLp) = hH_herm.eigenvalues k := by
          rw [hH_herm.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, h2, mul_one]
        rw [h2, h3, mul_one] at h1
        rw [SketchProblem.mu1Of_def]
        exact h1
      have hle_max : hH_herm.eigenvalues k ≤ P.mu2Of i := by
        have h1 := dotProduct_le_maxEigenvalueReal_mul hH_herm (hH_herm.eigenvectorBasis k).ofLp
        have h2 : (hH_herm.eigenvectorBasis k).ofLp ⬝ᵥ (hH_herm.eigenvectorBasis k).ofLp = 1 := by
          have hn1 := hH_herm.eigenvectorBasis.orthonormal.norm_eq_one k
          have hsq1 : ‖hH_herm.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hn1, one_pow]
          rw [EuclideanSpace.real_norm_sq_eq] at hsq1
          simpa [dotProduct, sq] using hsq1
        have h3 : (hH_herm.eigenvectorBasis k).ofLp ⬝ᵥ
            (T *ᵥ (hH_herm.eigenvectorBasis k).ofLp) = hH_herm.eigenvalues k := by
          rw [hH_herm.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, h2, mul_one]
        rw [h2, h3, mul_one] at h1
        rw [SketchProblem.mu2Of_def]
        exact h1
      have hfac : (P.mu1Of i + P.mu2Of i) * (hH_herm.eigenvalues k *
            (hH_herm.eigenvectorBasis.repr x k) ^ 2) -
          hH_herm.eigenvalues k ^ 2 * (hH_herm.eigenvectorBasis.repr x k) ^ 2 -
          P.mu1Of i * P.mu2Of i * (hH_herm.eigenvectorBasis.repr x k) ^ 2 =
          (hH_herm.eigenvalues k - P.mu1Of i) * (P.mu2Of i - hH_herm.eigenvalues k) *
            (hH_herm.eigenvectorBasis.repr x k) ^ 2 := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hmin_le) (sub_nonneg.mpr hle_max)) (sq_nonneg _)
    have hdiff_bound :
        ((T *ᵥ a) ⬝ᵥ (T *ᵥ a)) * (a ⬝ᵥ a) - (a ⬝ᵥ (T *ᵥ a)) ^ 2 ≤
          ((P.mu2Of i - P.mu1Of i) ^ 2 / 4) * (a ⬝ᵥ a) ^ 2 := by
      have h1_alg :
          ((T *ᵥ a) ⬝ᵥ (T *ᵥ a)) * (a ⬝ᵥ a) - (a ⬝ᵥ (T *ᵥ a)) ^ 2 =
            (a ⬝ᵥ (T *ᵥ a) - P.mu1Of i * (a ⬝ᵥ a)) * (P.mu2Of i * (a ⬝ᵥ a) - a ⬝ᵥ (T *ᵥ a)) -
              (a ⬝ᵥ a) * ((P.mu1Of i + P.mu2Of i) * (a ⬝ᵥ (T *ᵥ a)) -
                ((T *ᵥ a) ⬝ᵥ (T *ᵥ a)) - P.mu1Of i * P.mu2Of i * (a ⬝ᵥ a)) := by ring
      rw [h1_alg]
      have haa_nn : 0 ≤ a ⬝ᵥ a := dotProduct_self_star_nonneg a |> fun h ↦ by
        simpa only [star_trivial] using h
      have hterm1 : (a ⬝ᵥ (T *ᵥ a) - P.mu1Of i * (a ⬝ᵥ a)) *
          (P.mu2Of i * (a ⬝ᵥ a) - a ⬝ᵥ (T *ᵥ a)) ≤
          ((P.mu2Of i - P.mu1Of i) ^ 2 / 4) * (a ⬝ᵥ a) ^ 2 := by
        have hsq : 0 ≤ ((a ⬝ᵥ (T *ᵥ a) - P.mu1Of i * (a ⬝ᵥ a)) -
            (P.mu2Of i * (a ⬝ᵥ a) - a ⬝ᵥ (T *ᵥ a))) ^ 2 := sq_nonneg _
        linarith
      have hterm2 : 0 ≤ (a ⬝ᵥ a) * ((P.mu1Of i + P.mu2Of i) * (a ⬝ᵥ (T *ᵥ a)) -
          ((T *ᵥ a) ⬝ᵥ (T *ᵥ a)) - P.mu1Of i * P.mu2Of i * (a ⬝ᵥ a)) :=
        mul_nonneg haa_nn hquad_H
      linarith
    have hlower_sq := (sketchT_sq_bounds P i r).1
    have haa_nn : 0 ≤ a ⬝ᵥ a := dotProduct_self_star_nonneg a |> fun h ↦ by
      simpa only [star_trivial] using h
    have hsq_aa : (P.mu1PosOf i) ^ 2 * (a ⬝ᵥ a) ^ 2 ≤ (a ⬝ᵥ b) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hmu1p_pos.le haa_nn) (by rwa [ha_norm, hab]) 2
    have hdiv_aa : (a ⬝ᵥ a) ^ 2 ≤ (a ⬝ᵥ b) ^ 2 / (P.mu1PosOf i) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hmu1p_pos), mul_comm]
      exact hsq_aa
    have h_ab_eq : (a ⬝ᵥ b) ^ 2 + ((P.mu2Of i - P.mu1Of i) ^ 2 / 4) * (a ⬝ᵥ a) ^ 2 ≤
        (1 + (P.mu2Of i - P.mu1Of i) ^ 2 / (4 * (P.mu1PosOf i) ^ 2)) * (a ⬝ᵥ b) ^ 2 := by
      have hc : 0 ≤ (P.mu2Of i - P.mu1Of i) ^ 2 / 4 := by positivity
      have hterm : ((P.mu2Of i - P.mu1Of i) ^ 2 / 4) * (a ⬝ᵥ a) ^ 2 ≤
          ((P.mu2Of i - P.mu1Of i) ^ 2 / 4) * ((a ⬝ᵥ b) ^ 2 / (P.mu1PosOf i) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv_aa hc
      calc (a ⬝ᵥ b) ^ 2 + ((P.mu2Of i - P.mu1Of i) ^ 2 / 4) * (a ⬝ᵥ a) ^ 2
          ≤ (a ⬝ᵥ b) ^ 2 + ((P.mu2Of i - P.mu1Of i) ^ 2 / 4) *
              ((a ⬝ᵥ b) ^ 2 / (P.mu1PosOf i) ^ 2) := by linarith
        _ = (1 + (P.mu2Of i - P.mu1Of i) ^ 2 / (4 * (P.mu1PosOf i) ^ 2)) * (a ⬝ᵥ b) ^ 2 := by
            ring
    rw [← ha_norm, ← hb_norm, ← hab]
    change (a ⬝ᵥ a) * (b ⬝ᵥ b) ≤ _
    rw [mul_comm (a ⬝ᵥ a) (b ⬝ᵥ b)]
    linarith [hdiff_bound, h_ab_eq]
  · intro hpos
    have h0 : 0 ≤ P.mu1Of i := by
      rw [SketchProblem.mu1Of_def]; exact minEigenvalueReal_nonneg_of_posSemidef hT_psd
    have hle : P.mu2Of i - P.mu1Of i ≤ P.mu2Of i := sub_le_self _ h0
    have hnn : 0 ≤ P.mu2Of i - P.mu1Of i := by
      rw [SketchProblem.mu2Of_def, SketchProblem.mu1Of_def]
      exact sub_nonneg.mpr (minEigenvalueReal_le_maxEigenvalueReal hT_psd.isHermitian)
    have hsq : (P.mu2Of i - P.mu1Of i) ^ 2 ≤ (P.mu2Of i) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    rw [SketchProblem.sigmaOf_def, div_pow]
    have hdiv : (P.mu2Of i - P.mu1Of i) ^ 2 / (4 * P.mu1PosOf i ^ 2) ≤
        (P.mu2Of i ^ 2 / P.mu1PosOf i ^ 2) / 4 := by
      rw [div_div, mul_comm 4 _]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    linarith

/-- **Sharp cross moment-ratio bound**:
For `T_i ≻ 0` (`n > 0`) with condition number `σ_i = μ_2(i) / μ_1(i) ≥ 1` and any
`r : Fin n → ℝ`,
`(r ⬝ᵥ r) * (r ⬝ᵥ T_i^3 r) ≤ ((1 + σ_i - √σ_i)^2 / σ_i) * (r ⬝ᵥ T_i r) * (r ⬝ᵥ T_i^2 r)`.
Moreover, this bound is tight, attained at `diag(1, σ)` and `r = (σ^{3/4}, 1)`. -/
theorem moment_ratio_cross_sharp {m n p q : ℕ} [NeZero n] (P : SketchProblem m n p q) (i : Fin q)
    (hT_pd : (P.sketchT i).PosDef) (r : Fin n → ℝ) :
    (r ⬝ᵥ r) * (r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r)) ≤
      ((1 + P.sigmaOf i - Real.sqrt (P.sigmaOf i)) ^ 2 / P.sigmaOf i) *
        ((r ⬝ᵥ (P.sketchT i *ᵥ r)) * (r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r))) := by
  classical
  by_cases hr0 : r = 0
  · simp [hr0]
  set T := P.sketchT i
  have hT_herm := hT_pd.isHermitian
  have hT_symm : T.IsSymm := hT_herm.isSymm
  have hmu1p : P.mu1PosOf i = minEigenvalueReal T := by
    rw [SketchProblem.mu1PosOf_def, minPosEigenvalue_eq_minEigenvalue_of_posDef hT_pd]
  have hmu1_pos : 0 < P.mu1Of i := by
    rw [SketchProblem.mu1Of_def, ← hmu1p, SketchProblem.mu1PosOf_def,
      minPosEigenvalue_pos_iff (P.posSemidef_sketchT i)]
    intro h0
    have hpk := hT_pd.eigenvalues_pos 0
    rw [hT_herm.eigenvalues_eq_zero_iff.mpr h0, Pi.zero_apply] at hpk
    exact lt_irrefl 0 hpk
  have hmu1_eq : P.mu1Of i = P.mu1PosOf i := by
    rw [hmu1p, SketchProblem.mu1Of_def]
  have hmu1_le_mu2 : P.mu1Of i ≤ P.mu2Of i := by
    rw [SketchProblem.mu1Of_def, SketchProblem.mu2Of_def]
    exact minEigenvalueReal_le_maxEigenvalueReal hT_herm
  have hsig_ge : 1 ≤ P.sigmaOf i := by
    rw [SketchProblem.sigmaOf_def, ← hmu1_eq]
    exact (one_le_div hmu1_pos).mpr hmu1_le_mu2
  have hsig_pos : 0 < P.sigmaOf i := lt_of_lt_of_le zero_lt_one hsig_ge
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r
  let lam : Fin n → ℝ := fun k ↦ hT_herm.eigenvalues k / P.mu1Of i
  let w : Fin n → ℝ := fun k ↦ (hT_herm.eigenvectorBasis.repr x k) ^ 2
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ sq_nonneg _
  have hlam_lo : ∀ k, 1 ≤ lam k := fun k ↦ by
    have hmin : P.mu1Of i ≤ hT_herm.eigenvalues k := by
      have h1 := minEigenvalueReal_mul_dotProduct_le hT_herm (hT_herm.eigenvectorBasis k).ofLp
      have h2 : (hT_herm.eigenvectorBasis k).ofLp ⬝ᵥ (hT_herm.eigenvectorBasis k).ofLp = 1 := by
        have hn1 := hT_herm.eigenvectorBasis.orthonormal.norm_eq_one k
        have hsq1 : ‖hT_herm.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hn1, one_pow]
        rw [EuclideanSpace.real_norm_sq_eq] at hsq1
        simpa [dotProduct, sq] using hsq1
      have h3 : (hT_herm.eigenvectorBasis k).ofLp ⬝ᵥ
          (T *ᵥ (hT_herm.eigenvectorBasis k).ofLp) = hT_herm.eigenvalues k := by
        rw [hT_herm.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, h2, mul_one]
      rw [h2, h3, mul_one] at h1
      rw [SketchProblem.mu1Of_def]
      exact h1
    exact (one_le_div hmu1_pos).mpr hmin
  have hlam_hi : ∀ k, lam k ≤ P.sigmaOf i := fun k ↦ by
    have hmax : hT_herm.eigenvalues k ≤ P.mu2Of i := by
      have h1 := dotProduct_le_maxEigenvalueReal_mul hT_herm (hT_herm.eigenvectorBasis k).ofLp
      have h2 : (hT_herm.eigenvectorBasis k).ofLp ⬝ᵥ (hT_herm.eigenvectorBasis k).ofLp = 1 := by
        have hn1 := hT_herm.eigenvectorBasis.orthonormal.norm_eq_one k
        have hsq1 : ‖hT_herm.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hn1, one_pow]
        rw [EuclideanSpace.real_norm_sq_eq] at hsq1
        simpa [dotProduct, sq] using hsq1
      have h3 : (hT_herm.eigenvectorBasis k).ofLp ⬝ᵥ
          (T *ᵥ (hT_herm.eigenvectorBasis k).ofLp) = hT_herm.eigenvalues k := by
        rw [hT_herm.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, h2, mul_one]
      rw [h2, h3, mul_one] at h1
      rw [SketchProblem.mu2Of_def]
      exact h1
    rw [SketchProblem.sigmaOf_def, ← hmu1_eq]
    exact div_le_div_of_nonneg_right hmax hmu1_pos.le
  let M0 : ℝ := ∑ k, w k
  let M1 : ℝ := ∑ k, w k * lam k
  let M2 : ℝ := ∑ k, w k * lam k ^ 2
  let M3 : ℝ := ∑ k, w k * lam k ^ 3
  have hrepr : ∀ k, hT_herm.eigenvectorBasis.repr (WithLp.toLp 2 (T *ᵥ r)) k =
      hT_herm.eigenvalues k * hT_herm.eigenvectorBasis.repr x k := by
    intro k
    rw [hT_herm.eigenvectorBasis.repr_apply_apply, hT_herm.eigenvectorBasis.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
    rw [dotProduct_comm (T *ᵥ r) _,
      ← symm_dotProduct_mulVec_comm hT_symm r (hT_herm.eigenvectorBasis k).ofLp,
      hT_herm.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hrepr2 : ∀ k, hT_herm.eigenvectorBasis.repr (WithLp.toLp 2 ((T ^ 2) *ᵥ r)) k =
      hT_herm.eigenvalues k ^ 2 * hT_herm.eigenvectorBasis.repr x k := by
    intro k
    have hT2r : (T ^ 2) *ᵥ r = T *ᵥ (T *ᵥ r) := by rw [sq, mulVec_mulVec]
    rw [hT2r, hT_herm.eigenvectorBasis.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm (T *ᵥ (T *ᵥ r)) _,
      ← symm_dotProduct_mulVec_comm hT_symm (T *ᵥ r) (hT_herm.eigenvectorBasis k).ofLp,
      hT_herm.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have h1 := hrepr k
    rw [hT_herm.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm] at h1
    change hT_herm.eigenvalues k * ((hT_herm.eigenvectorBasis k).ofLp ⬝ᵥ
      (WithLp.toLp 2 (T *ᵥ r)).ofLp) = _
    rw [h1]
    ring
  have hM0_eq : r ⬝ᵥ r = M0 := by
    calc r ⬝ᵥ r = ‖x‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq x]; simp [dotProduct, sq, x]
      _ = ‖hT_herm.eigenvectorBasis.repr x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = M0 := EuclideanSpace.real_norm_sq_eq (hT_herm.eigenvectorBasis.repr x)
  have hM1_eq : r ⬝ᵥ (T *ᵥ r) = P.mu1Of i * M1 := by
    calc r ⬝ᵥ (T *ᵥ r) = ⟪x, WithLp.toLp 2 (T *ᵥ r)⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪hT_herm.eigenvectorBasis.repr x,
            hT_herm.eigenvectorBasis.repr (WithLp.toLp 2 (T *ᵥ r))⟫_ℝ :=
          (hT_herm.eigenvectorBasis.repr.inner_map_map _ _).symm
      _ = ∑ k, hT_herm.eigenvalues k * w k := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr, w]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = P.mu1Of i * M1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [lam]; field_simp [hmu1_pos.ne']
  have hM2_eq : r ⬝ᵥ ((T ^ 2) *ᵥ r) = P.mu1Of i ^ 2 * M2 := by
    calc r ⬝ᵥ ((T ^ 2) *ᵥ r) = (T *ᵥ r) ⬝ᵥ (T *ᵥ r) := by
          have := matInner_congr_mul (M := (1 : Matrix (Fin n) (Fin n) ℝ)) hT_symm r r
          simpa only [Matrix.one_mul, Matrix.mul_one, one_mulVec, ← sq] using this.symm
      _ = ‖WithLp.toLp 2 (T *ᵥ r)‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      _ = ‖hT_herm.eigenvectorBasis.repr (WithLp.toLp 2 (T *ᵥ r))‖ ^ 2 := by
          rw [LinearIsometryEquiv.norm_map]
      _ = ∑ k, (hT_herm.eigenvectorBasis.repr (WithLp.toLp 2 (T *ᵥ r)) k) ^ 2 :=
          EuclideanSpace.real_norm_sq_eq _
      _ = ∑ k, hT_herm.eigenvalues k ^ 2 * w k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hrepr]; simp only [w]; ring
      _ = P.mu1Of i ^ 2 * M2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [lam]; field_simp [hmu1_pos.ne']
  have hM3_eq : r ⬝ᵥ ((T ^ 3) *ᵥ r) = P.mu1Of i ^ 3 * M3 := by
    calc r ⬝ᵥ ((T ^ 3) *ᵥ r) = (T *ᵥ r) ⬝ᵥ (T *ᵥ (T *ᵥ r)) := by
          have := matInner_congr_mul (M := T) hT_symm r r
          simpa only [(mat_pow_three_eq_mul T).symm] using this.symm
      _ = ⟪WithLp.toLp 2 (T *ᵥ r), WithLp.toLp 2 ((T ^ 2) *ᵥ r)⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, sq, mulVec_mulVec, dotProduct_comm]
      _ = ⟪hT_herm.eigenvectorBasis.repr (WithLp.toLp 2 (T *ᵥ r)),
            hT_herm.eigenvectorBasis.repr (WithLp.toLp 2 ((T ^ 2) *ᵥ r))⟫_ℝ :=
          (hT_herm.eigenvectorBasis.repr.inner_map_map _ _).symm
      _ = ∑ k, hT_herm.eigenvalues k ^ 3 * w k := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr, hrepr2, w]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = P.mu1Of i ^ 3 * M3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [lam]; field_simp [hmu1_pos.ne']
  rw [hM0_eq, hM1_eq, hM2_eq, hM3_eq]
  have hM0_nn : 0 ≤ M0 := Finset.sum_nonneg fun k _ ↦ hw_nn k
  set σ := P.sigmaOf i
  have hquad1 : σ * M0 ≤ (1 + σ) * M1 - M2 := by
    have hsum : 0 ≤ ∑ k, w k * ((σ - lam k) * (lam k - 1)) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nn k)
        (mul_nonneg (sub_nonneg.mpr (hlam_hi k)) (sub_nonneg.mpr (hlam_lo k)))
    have hexp : ∑ k, w k * ((σ - lam k) * (lam k - 1)) = (1 + σ) * M1 - σ * M0 - M2 := by
      simp only [M0, M1, M2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    linarith
  have hquad2 : M3 ≤ (1 + σ) * M2 - σ * M1 := by
    have hsum : 0 ≤ ∑ k, w k * (lam k * ((σ - lam k) * (lam k - 1))) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nn k)
        (mul_nonneg (zero_le_one.trans (hlam_lo k))
          (mul_nonneg (sub_nonneg.mpr (hlam_hi k)) (sub_nonneg.mpr (hlam_lo k))))
    have hexp : ∑ k, w k * (lam k * ((σ - lam k) * (lam k - 1))) =
        (1 + σ) * M2 - σ * M1 - M3 := by
      simp only [M1, M2, M3, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    linarith
  have hrhs2_nn : 0 ≤ (1 + σ) * M2 - σ * M1 := by
    have hM3_nn : 0 ≤ M3 := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hw_nn k) (pow_nonneg (zero_le_one.trans (hlam_lo k)) 3)
    linarith
  have hprod : σ * M0 * M3 ≤ ((1 + σ) * M1 - M2) * ((1 + σ) * M2 - σ * M1) := by
    calc σ * M0 * M3 ≤ σ * M0 * ((1 + σ) * M2 - σ * M1) :=
          mul_le_mul_of_nonneg_left hquad2 (mul_nonneg hsig_pos.le hM0_nn)
      _ ≤ ((1 + σ) * M1 - M2) * ((1 + σ) * M2 - σ * M1) :=
          mul_le_mul_of_nonneg_right hquad1 hrhs2_nn
  have hAMGM : 2 * Real.sqrt σ * (M1 * M2) ≤ M2 ^ 2 + σ * M1 ^ 2 := by
    have hsq : 0 ≤ (M2 - Real.sqrt σ * M1) ^ 2 := sq_nonneg _
    have hs : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hsig_pos.le
    nlinarith [hs]
  have hpoly : ((1 + σ) * M1 - M2) * ((1 + σ) * M2 - σ * M1) ≤
      (1 + σ - Real.sqrt σ) ^ 2 * (M1 * M2) := by
    have hid :
        (1 + σ - Real.sqrt σ) ^ 2 * (M1 * M2) -
            ((1 + σ) * M1 - M2) * ((1 + σ) * M2 - σ * M1) =
          (1 + σ) * (M2 ^ 2 + σ * M1 ^ 2 - 2 * Real.sqrt σ * (M1 * M2)) := by
      have hs : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hsig_pos.le
      linear_combination (M1 * M2) * hs
    have hnn : 0 ≤ (1 + σ) * (M2 ^ 2 + σ * M1 ^ 2 - 2 * Real.sqrt σ * (M1 * M2)) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hAMGM)
    linarith
  have hM0M3 : M0 * M3 ≤ ((1 + σ - Real.sqrt σ) ^ 2 / σ) * (M1 * M2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsig_pos]
    calc (M0 * M3) * σ = σ * M0 * M3 := by ring
      _ ≤ ((1 + σ) * M1 - M2) * ((1 + σ) * M2 - σ * M1) := hprod
      _ ≤ (1 + σ - Real.sqrt σ) ^ 2 * (M1 * M2) := hpoly
  have hmul_pow : M0 * (P.mu1Of i ^ 3 * M3) = P.mu1Of i ^ 3 * (M0 * M3) := by ring
  have hmul_pow_r : (P.mu1Of i * M1) * (P.mu1Of i ^ 2 * M2) = P.mu1Of i ^ 3 * (M1 * M2) := by
    ring
  rw [hmul_pow, hmul_pow_r]
  calc P.mu1Of i ^ 3 * (M0 * M3)
      ≤ P.mu1Of i ^ 3 * (((1 + σ - Real.sqrt σ) ^ 2 / σ) * (M1 * M2)) :=
        mul_le_mul_of_nonneg_left hM0M3 (pow_nonneg hmu1_pos.le 3)
    _ = ((1 + σ - Real.sqrt σ) ^ 2 / σ) * (P.mu1Of i ^ 3 * (M1 * M2)) := by ring

end KantorovichAndMomentRatios

end Papers.arxiv_2012_13087
