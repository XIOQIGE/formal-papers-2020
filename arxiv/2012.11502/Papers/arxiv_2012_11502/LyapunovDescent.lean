module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Jiani Wang, Liwei Zhang,
   "Majorized Semi-proximal Alternating Coordinate Method for Nonsmooth Convex-Concave Minimax
   Optimization", arXiv:2012.11502 (v1), https://arxiv.org/abs/2012.11502. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11502.Algorithm
public import Papers.arxiv_2012_11502.ProblemFormulation
public import Papers.arxiv_2012_11502.ProximalQuadratic
public import Papers.arxiv_2012_11502.SaddleResidual

/-!
# Lyapunov Operators and Fejér-Type Descent

Lyapunov metric operators `G(σ)`, `N(σ)`, and `H(σ)`, Remark 3.1 spectral parameter feasibility
(`\label{rem:3.1}`), saddle-point majorized gap lower bounds, and Fejér-type one-step and
telescoping Lyapunov descent inequalities for `mspACM` under tight majorization at saddle points
in `arXiv:2012.11502v1` (`Majorized-spADM-minmax-Dec22.tex`,
Section 3) under standard Lean axioms.

## Main declarations

* `lyapunovG`, `lyapunovN`, `lyapunovH`, `IsGlobalConvergenceParam`,
  `IsGlobalConvergenceParam.isPosDefOp_lyapunovG`, `IsGlobalConvergenceParam.isPosDefOp_lyapunovN`,
  `IsGlobalConvergenceParam.isPosDefOp_lyapunovH`,
  `IsGlobalConvergenceParam.isPosDefOp_prodMetricOp`,
  `IsGlobalConvergenceParam.isSemiProximalPair`, `isGlobalConvergenceParam_of_rayleighMin_gt`,
  `exists_sigma_isGlobalConvergenceParam`.
* `neg_majorizedDiffL_saddlePoint_ge`, `neg_majorizedDiffL_saddlePoint_nonneg_of_zero`,
  `neg_majorizedDiffL_saddlePoint_nonneg_of_quadBilinearCoupling`.
* `opQuadForm_lyapunovG_step_le`, `opQuadForm_lyapunovG_sum_le`,
  `antitone_metricNorm_lyapunovG_sub`.

## Source correspondence

Anchored to `Majorized-spADM-minmax-Dec22.tex`
(`arXiv:2012.11502v1`):

* `\label{rem:3.1}`: `isGlobalConvergenceParam_of_rayleighMin_gt`,
  `exists_sigma_isGlobalConvergenceParam`.
* `\label{eq:b1}`–`\label{eq:b3}`: `neg_majorizedDiffL_saddlePoint_ge`,
  `neg_majorizedDiffL_saddlePoint_nonneg_of_zero`,
  `neg_majorizedDiffL_saddlePoint_nonneg_of_quadBilinearCoupling`.
* `\label{ab8}`, `\label{ab9}` (auxiliary tight-majorization counterparts using `G(σ) = Θ`,
  `N(σ) = Θ + σ Σ̂ - σ η̂₀ I`, `H(σ) = Θ - σ η̂₀ I`): `lyapunovG`, `lyapunovN`, `lyapunovH`,
  `IsGlobalConvergenceParam`, `opQuadForm_lyapunovG_step_le`, `opQuadForm_lyapunovG_sum_le`,
  `antitone_metricNorm_lyapunovG_sub`.

## Formalization notes

* Using the curvature-matched Lyapunov operators `G(\sigma) = \Theta`,
  `N(\sigma) = \Theta + \sigma \widehat{\Sigma} - \sigma \widehat{\eta}_0 I`, and
  `H(\sigma) = \Theta - \sigma \widehat{\eta}_0 I`, one-step Fejér-type descent holds whenever
  `H(\sigma) \succ 0` (`IsGlobalConvergenceParam`) and `K` satisfies tight majorization at the
  saddle point (`0 \le -\widehat{\Phi}_L(z^*, z; z)`, automatic whenever `\widehat{\Sigma} = 0` or
  `K` is a quadratic-bilinear coupling with exact Hessian majorizers).
-/

public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2012_11502

/-! ### Lyapunov Operators and Parameter Admissibility -/

section LyapunovOperators
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma isSymmetric_prodMetricOp {M₁ : X →L[ℝ] X} {M₂ : Y →L[ℝ] Y}
    (h₁ : M₁.toLinearMap.IsSymmetric) (h₂ : M₂.toLinearMap.IsSymmetric) :
    (MonotoneOperator.prodMetricOp M₁ M₂).toLinearMap.IsSymmetric := by
  intro z w
  change ⟪MonotoneOperator.prodMetricOp M₁ M₂ z, w⟫_ℝ =
    ⟪z, MonotoneOperator.prodMetricOp M₁ M₂ w⟫_ℝ
  simp only [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (h₁ _ _) (h₂ _ _)

private lemma isPositive_prodMetricOp {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    (hSf : Sf.IsPositive) (hSg : Sg.IsPositive) :
    (MonotoneOperator.prodMetricOp Sf Sg).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨isSymmetric_prodMetricOp hSf.isSymmetric hSg.isSymmetric, fun z ↦ ?_⟩
  simp only [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply]
  exact add_nonneg (hSf.inner_nonneg_left _) (hSg.inner_nonneg_left _)

/-- Primary Lyapunov metric operator `G(σ) = Θ` on `WithLp 2 (X × Y)` governing Fejér
monotonicity of `z^k - z^*`. -/
@[expose]
def lyapunovG (_Sf : X →L[ℝ] X) (_Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (_σ : ℝ) :
    WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y) :=
  MonotoneOperator.prodMetricOp S T

theorem lyapunovG_def (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (σ : ℝ) :
    lyapunovG Sf Sg S T σ = MonotoneOperator.prodMetricOp S T := rfl

/-- Corrector-step Lyapunov operator `N(σ) = Θ + σ • Σ̂ - (σ * η̂₀) • I` on `WithLp 2 (X × Y)`. -/
@[expose]
def lyapunovN (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y)
    (η₀ σ : ℝ) : WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y) :=
  MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg -
    (σ * majorizedLipConst Sf Sg η₀) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))

theorem lyapunovN_def (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y)
    (η₀ σ : ℝ) :
    lyapunovN Sf Sg S T η₀ σ =
      MonotoneOperator.prodMetricOp S T + σ • MonotoneOperator.prodMetricOp Sf Sg -
        (σ * majorizedLipConst Sf Sg η₀) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y)) := rfl

/-- Predictor-step Lyapunov operator `H(σ) = Θ - (σ * η̂₀) • I` on `WithLp 2 (X × Y)`. -/
@[expose]
def lyapunovH (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y)
    (η₀ σ : ℝ) : WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y) :=
  MonotoneOperator.prodMetricOp S T -
    (σ * majorizedLipConst Sf Sg η₀) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))

theorem lyapunovH_def (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y)
    (η₀ σ : ℝ) :
    lyapunovH Sf Sg S T η₀ σ =
      MonotoneOperator.prodMetricOp S T -
        (σ * majorizedLipConst Sf Sg η₀) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y)) := rfl

/-- Sharp spectral admissibility condition for global convergence of `mspACM`:
`H(σ) = Θ - (σ * η̂₀) • I ≻ 0`. -/
@[expose]
def IsGlobalConvergenceParam (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y)
    (η₀ σ : ℝ) : Prop :=
  IsPosDefOp (lyapunovH Sf Sg S T η₀ σ)

theorem isGlobalConvergenceParam_def (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (S : X →L[ℝ] X)
    (T : Y →L[ℝ] Y) (η₀ σ : ℝ) :
    IsGlobalConvergenceParam Sf Sg S T η₀ σ = IsPosDefOp (lyapunovH Sf Sg S T η₀ σ) := rfl

@[simp, grind =] theorem isGlobalConvergenceParam_iff {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ} :
    IsGlobalConvergenceParam Sf Sg S T η₀ σ ↔ IsPosDefOp (lyapunovH Sf Sg S T η₀ σ) := Iff.rfl

/-- Under `IsGlobalConvergenceParam` with `0 < η₀` and `0 < σ`, `lyapunovG Sf Sg S T σ` is
positive definite. -/
theorem IsGlobalConvergenceParam.isPosDefOp_lyapunovG {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ) (hη₀ : 0 < η₀) (hσ : 0 < σ) :
    IsPosDefOp (lyapunovG Sf Sg S T σ) := by
  have hlip : 0 < majorizedLipConst Sf Sg η₀ :=
    add_pos_of_nonneg_of_pos (ContinuousLinearMap.opNorm_nonneg _) hη₀
  have hid : IsPosDefOp
      ((σ * majorizedLipConst Sf Sg η₀) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) :=
    isPosDefOp_id.smul_of_pos (mul_pos hσ hlip)
  have heq : lyapunovG Sf Sg S T σ =
      lyapunovH Sf Sg S T η₀ σ +
        (σ * majorizedLipConst Sf Sg η₀) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y)) := by
    rw [lyapunovG_def, lyapunovH_def, sub_add_cancel]
  exact heq ▸ hparam.add_of_isPositive_right hid.isPositive

/-- Under `IsGlobalConvergenceParam` with `Sf ⪰ 0`, `Sg ⪰ 0`, and `0 < σ`,
`lyapunovN Sf Sg S T η₀ σ` is positive definite. -/
theorem IsGlobalConvergenceParam.isPosDefOp_lyapunovN {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ) (hSf : Sf.IsPositive) (hSg : Sg.IsPositive)
    (hσ : 0 < σ) : IsPosDefOp (lyapunovN Sf Sg S T η₀ σ) := by
  have hSigma : (σ • MonotoneOperator.prodMetricOp Sf Sg).IsPositive :=
    (isPositive_prodMetricOp hSf hSg).smul_of_nonneg hσ.le
  have heq : lyapunovN Sf Sg S T η₀ σ =
      lyapunovH Sf Sg S T η₀ σ + σ • MonotoneOperator.prodMetricOp Sf Sg := by
    rw [lyapunovN_def, lyapunovH_def]; abel
  exact heq ▸ hparam.add_of_isPositive_right hSigma

/-- Under `IsGlobalConvergenceParam` with `0 < η₀` and `0 < σ`, `lyapunovH Sf Sg S T η₀ σ` is
positive definite. -/
theorem IsGlobalConvergenceParam.isPosDefOp_lyapunovH {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ) :
    IsPosDefOp (lyapunovH Sf Sg S T η₀ σ) := hparam

/-- Under `IsGlobalConvergenceParam` with `0 < η₀` and `0 < σ`, the product proximal operator
`Θ = prodMetricOp S T` is positive definite. -/
theorem IsGlobalConvergenceParam.isPosDefOp_prodMetricOp {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ) (hη₀ : 0 < η₀) (hσ : 0 < σ) :
    IsPosDefOp (MonotoneOperator.prodMetricOp S T) :=
  hparam.isPosDefOp_lyapunovG hη₀ hσ

/-- Every `IsGlobalConvergenceParam` tuple automatically satisfies
`IsSemiProximalPair Sf Sg S T`. -/
theorem IsGlobalConvergenceParam.isSemiProximalPair {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ) (hSf : Sf.IsPositive) (hSg : Sg.IsPositive)
    (hη₀ : 0 < η₀) (hσ : 0 < σ) : IsSemiProximalPair Sf Sg S T := by
  have hΘ := hparam.isPosDefOp_prodMetricOp hη₀ hσ
  have hS_posdef : IsPosDefOp S := by
    refine ⟨fun x₁ x₂ ↦ ?_, fun x hx ↦ ?_⟩
    · simpa [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply] using
        hΘ.isSymmetric (WithLp.toLp 2 (x₁, (0 : Y))) (WithLp.toLp 2 (x₂, (0 : Y)))
    · have hne : WithLp.toLp 2 (x, (0 : Y)) ≠ 0 := fun h0 ↦
        hx (congrArg (fun z : WithLp 2 (X × Y) ↦ z.ofLp.1) h0)
      simpa [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply] using hΘ.2 _ hne
  have hT_posdef : IsPosDefOp T := by
    refine ⟨fun y₁ y₂ ↦ ?_, fun y hy ↦ ?_⟩
    · simpa [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply] using
        hΘ.isSymmetric (WithLp.toLp 2 ((0 : X), y₁)) (WithLp.toLp 2 ((0 : X), y₂))
    · have hne : WithLp.toLp 2 ((0 : X), y) ≠ 0 := fun h0 ↦
        hy (congrArg (fun z : WithLp 2 (X × Y) ↦ z.ofLp.2) h0)
      simpa [MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply] using hΘ.2 _ hne
  exact ⟨hS_posdef.isPositive, hT_posdef.isPositive,
    hS_posdef.add_of_isPositive_left hSf, hT_posdef.add_of_isPositive_left hSg⟩

/-- Remark 3.1 (`\label{rem:3.1}`) spectral sufficiency: if `S, T` are symmetric and
`σ * η̂₀ < rayleighMin Θ`, then `IsGlobalConvergenceParam Sf Sg S T η₀ σ` holds. -/
theorem isGlobalConvergenceParam_of_rayleighMin_gt
    {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y} {S : X →L[ℝ] X} {T : Y →L[ℝ] Y}
    (hS_sym : S.toLinearMap.IsSymmetric) (hT_sym : T.toLinearMap.IsSymmetric)
    {η₀ σ : ℝ}
    (hlt : σ * majorizedLipConst Sf Sg η₀ < rayleighMin (MonotoneOperator.prodMetricOp S T)) :
    IsGlobalConvergenceParam Sf Sg S T η₀ σ := by
  have hid_sym : (ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))).toLinearMap.IsSymmetric :=
    fun _ _ ↦ rfl
  refine ⟨(isSymmetric_prodMetricOp hS_sym hT_sym).sub
      (hid_sym.smul (star_trivial (σ * majorizedLipConst Sf Sg η₀))), fun z hz ↦ ?_⟩
  have h1 := rayleighMin_mul_norm_sq_le (MonotoneOperator.prodMetricOp S T) z
  have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hquad : opQuadForm (lyapunovH Sf Sg S T η₀ σ) z =
      opQuadForm (MonotoneOperator.prodMetricOp S T) z -
        σ * majorizedLipConst Sf Sg η₀ * ‖z‖ ^ 2 := by
    rw [lyapunovH_def, opQuadForm_sub_left, opQuadForm_smul_left, opQuadForm_id]
  change 0 < opQuadForm (lyapunovH Sf Sg S T η₀ σ) z
  rw [hquad]
  nlinarith

/-- Remark 3.1(b) (`\label{rem:3.1}`): for any positive definite proximal operators `S ≻ 0, T ≻ 0`
on nontrivial finite-dimensional spaces, there exists `σ₀ > 0` such that
`IsGlobalConvergenceParam Sf Sg S T η₀ σ` holds for every `0 < σ < σ₀`. -/
theorem exists_sigma_isGlobalConvergenceParam [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [Nontrivial (WithLp 2 (X × Y))] {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y}
    (hS : IsPosDefOp S) (hT : IsPosDefOp T) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ σ₀ > 0, ∀ {σ : ℝ}, 0 < σ → σ < σ₀ → IsGlobalConvergenceParam Sf Sg S T η₀ σ := by
  have hΘ : IsPosDefOp (MonotoneOperator.prodMetricOp S T) := hS.prodMetricOp hT
  have hlam : 0 < rayleighMin (MonotoneOperator.prodMetricOp S T) := hΘ.rayleighMin_pos
  set C : ℝ := majorizedLipConst Sf Sg η₀
  have hC : 0 < C := add_pos_of_nonneg_of_pos (ContinuousLinearMap.opNorm_nonneg _) hη₀
  refine ⟨rayleighMin (MonotoneOperator.prodMetricOp S T) / C, div_pos hlam hC,
    fun _ hσ_lt ↦ isGlobalConvergenceParam_of_rayleighMin_gt
      hS.isSymmetric hT.isSymmetric ((lt_div_iff₀ hC).mp hσ_lt)⟩
end LyapunovOperators

/-! ### Fejér-Type Lyapunov Descent and Step-Difference Summability -/

section FejerDescent
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma isProper_of_inGamma0 {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {φ : E → EReal} (hφ : VariationalAnalysis.InGamma0 φ) : TauCeti.IsProper φ :=
  TauCeti.isProper_iff.mpr ⟨hφ.ne_bot, hφ.exists_ne_top⟩

/-- Saddle-point majorized gap lower bound (`\label{eq:b1}`–`\label{eq:b3}` via saddle-gradient
monotonicity): for `zStar ∈ saddlePointSet f g K` and `zh ∈ effDomProd f g`,
`-(1 / 2) ‖zh - zStar‖²_{Σ̂} ≤ -Φ̂_L(zStar, zh; zh)`. -/
theorem neg_majorizedDiffL_saddlePoint_ge {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) {zStar zh : WithLp 2 (X × Y)}
    (hzStar : zStar ∈ saddlePointSet f g K) (hzh : zh ∈ effDomProd f g) :
    -(1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp Sf Sg) (zh - zStar) ≤
      -majorizedDiffL f g K Sf Sg zStar zh zh := by
  obtain ⟨hx_sub, hy_sub⟩ := (mem_saddlePointSet_iff_isSaddleKKT hf hg hK zStar).mp hzStar
  have hzStar_dom := mem_effDomProd_of_mem_saddlePointSet
    (isProper_of_inGamma0 hf) (isProper_of_inGamma0 hg) hzStar
  have hfx := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hx_sub hzh.1
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hfx
  have hgy := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hy_sub hzh.2
  rw [innerₗ_apply_apply, real_inner_comm] at hgy
  have hmon := inner_saddleGrad_sub_nonneg_of_isMajorizedConvexConcaveOn
    hK hf.convex_epigraph hg.convex_epigraph hzh hzStar_dom
  rw [inner_sub_left, inner_saddleGrad, inner_saddleGrad, twistedFDeriv_apply,
    twistedFDeriv_apply] at hmon
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at hmon
  rw [← inner_pgradX, ← inner_pgradX, ← inner_pgradY, ← inner_pgradY] at hmon
  have hexp : -majorizedDiffL f g K Sf Sg zStar zh zh =
      ((f zh.ofLp.1).toReal - (f zStar.ofLp.1).toReal) +
        ((g zh.ofLp.2).toReal - (g zStar.ofLp.2).toReal) +
        ⟪pgradX K zh, zh.ofLp.1 - zStar.ofLp.1⟫_ℝ -
        ⟪pgradY K zh, zh.ofLp.2 - zStar.ofLp.2⟫_ℝ -
        (1 / 2 : ℝ) * opQuadForm (MonotoneOperator.prodMetricOp Sf Sg) (zh - zStar) := by
    rw [majorizedDiffL_def, majorizedK_def, majorizedK_def, opQuadForm_prodMetricOp,
      opQuadForm_apply, opQuadForm_apply, inner_pgradX, inner_pgradY]
    dsimp only [WithLp.ofLp_toLp, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    rw [sub_self, sub_self, map_zero, map_zero, inner_zero_right, inner_zero_right]
    have hdx : zStar.ofLp.1 - zh.ofLp.1 = -(zh.ofLp.1 - zStar.ofLp.1) := by abel
    have hdy : zStar.ofLp.2 - zh.ofLp.2 = -(zh.ofLp.2 - zStar.ofLp.2) := by abel
    rw [hdx, hdy]
    simp only [map_neg, map_zero, inner_neg_left, inner_neg_right]
    ring
  rw [hexp]
  linarith

/-- For unmajorized convex-concave problems (`Sf = 0`, `Sg = 0`),
`-majorizedDiffL f g K 0 0 zStar zh zh` is nonneg for every `zStar ∈ saddlePointSet f g K` and
`zh ∈ effDomProd f g`. -/
theorem neg_majorizedDiffL_saddlePoint_nonneg_of_zero {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K 0 0) {zStar zh : WithLp 2 (X × Y)}
    (hzStar : zStar ∈ saddlePointSet f g K) (hzh : zh ∈ effDomProd f g) :
    0 ≤ -majorizedDiffL f g K 0 0 zStar zh zh := by
  have h := neg_majorizedDiffL_saddlePoint_ge hf hg hK hzStar hzh
  simpa [MonotoneOperator.prodMetricOp_apply, opQuadForm_apply] using h

omit [CompleteSpace X] [CompleteSpace Y] in
/-- For any quadratic-bilinear coupling `K = quadBilinearCoupling Sf Sg A bx by_` with symmetric
`Sf, Sg`, `-majorizedDiffL f g K Sf Sg zStar zh zh = couplingDiffL f g K zh zStar ≥ 0` for every
`zStar ∈ saddlePointSet f g K` and `zh ∈ effDomProd f g`. -/
theorem neg_majorizedDiffL_saddlePoint_nonneg_of_quadBilinearCoupling {f : X → EReal}
    {g : Y → EReal} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    (hSf : Sf.toLinearMap.IsSymmetric) (hSg : Sg.toLinearMap.IsSymmetric)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y)
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {zStar zh : WithLp 2 (X × Y)}
    (hzStar : zStar ∈ saddlePointSet f g (quadBilinearCoupling Sf Sg A bx by_))
    (hzh : zh ∈ effDomProd f g) :
    0 ≤ -majorizedDiffL f g (quadBilinearCoupling Sf Sg A bx by_) Sf Sg zStar zh zh := by
  have hmem := ((mem_saddlePointSet_iff_couplingDiffL_nonneg
    (isProper_of_inGamma0 hf) (isProper_of_inGamma0 hg)).mp hzStar).2 zh hzh
  have hxl := quadBilinearCoupling_slice_left hSf hSg A bx by_ zStar.ofLp.1 zh.ofLp.1 zh.ofLp.2
  have hyr := neg_quadBilinearCoupling_slice_right hSf hSg A bx by_ zh.ofLp.1 zStar.ofLp.2 zh.ofLp.2
  have hzh_mk : (WithLp.toLp 2 (zh.ofLp.1, zh.ofLp.2) : WithLp 2 (X × Y)) = zh := rfl
  rw [hzh_mk] at hxl hyr
  have heq : -majorizedDiffL f g (quadBilinearCoupling Sf Sg A bx by_) Sf Sg zStar zh zh =
      couplingDiffL f g (quadBilinearCoupling Sf Sg A bx by_) zh zStar := by
    rw [majorizedDiffL_def, couplingDiffL_def, majorizedK_def, majorizedK_def]
    simp only [sub_self, map_zero, inner_zero_right]
    linarith
  rwa [heq]
end FejerDescent

section FiniteDimDescent
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- One-step Lyapunov Fejér descent inequality (`\label{ab8}`) under tight majorization: for every
`zStar ∈ saddlePointSet f g K`, `z0 ∈ effDomProd f g`, and `k : ℕ`,
`‖z^{k+1} - zStar‖²_{G(σ)} + ‖z^{k+1} - z^{k+1/2}‖²_{N(σ)} + ‖z^{k+1/2} - z^k‖²_{H(σ)} ≤
‖z^k - zStar‖²_{G(σ)}`. -/
theorem opQuadForm_lyapunovG_step_le {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hσ : 0 < σ) (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ)
    {zStar z0 : WithLp 2 (X × Y)} (hzStar : zStar ∈ saddlePointSet f g K)
    (htight : ∀ z ∈ effDomProd f g, 0 ≤ -majorizedDiffL f g K Sf Sg zStar z z)
    (hz0 : z0 ∈ effDomProd f g) (k : ℕ) :
    let zk := mspACMIter f g K Sf Sg σ S T z0 k
    let zh := mspACMHalfIter f g K Sf Sg σ S T z0 k
    let zn := mspACMIter f g K Sf Sg σ S T z0 (k + 1)
    opQuadForm (lyapunovG Sf Sg S T σ) (zn - zStar) +
        opQuadForm (lyapunovN Sf Sg S T η₀ σ) (zn - zh) +
        opQuadForm (lyapunovH Sf Sg S T η₀ σ) (zh - zk) ≤
      opQuadForm (lyapunovG Sf Sg S T σ) (zk - zStar) := by
  intro zk zh zn
  have hST := hparam.isSemiProximalPair hK.isPositive_left hK.isPositive_right hLip.pos hσ
  have hzStar_dom := mem_effDomProd_of_mem_saddlePointSet
    (isProper_of_inGamma0 hf) (isProper_of_inGamma0 hg) hzStar
  have hzk_dom := mspACMIter_mem_effDomProd hf hg hK.isPositive_left hK.isPositive_right
    (K := K) hST hσ hz0 k
  have hzh_dom := mspACMHalfIter_mem_effDomProd hf hg hK.isPositive_left hK.isPositive_right
    (K := K) hST hσ z0 k
  have hzn_dom := mspACMIter_mem_effDomProd hf hg hK.isPositive_left hK.isPositive_right
    (K := K) hST hσ hz0 (k + 1)
  have h1 := mspACM_fullStep_descent hf hg hK.isPositive_left hK.isPositive_right
    (K := K) hST hσ z0 k hzStar_dom
  have h2 := mspACM_halfStep_descent hf hg hK.isPositive_left hK.isPositive_right
    (K := K) hST hσ z0 k hzn_dom
  have h3 := norm_majorizedDiffL_three_point_le hK.isPositive_left.isSymmetric
    hK.isPositive_right.isSymmetric hLip hzk_dom hzh_dom zn
  rw [Real.norm_eq_abs] at h3
  have h3' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h3) hσ.le
  have h4 := htight zh hzh_dom
  have h4' := mul_le_mul_of_nonneg_left h4 hσ.le
  set M := MonotoneOperator.prodMetricOp Sf Sg
  set Θ := MonotoneOperator.prodMetricOp S T
  have hM_pos : M.IsPositive := isPositive_prodMetricOp hK.isPositive_left hK.isPositive_right
  have hsq_cross : 2 * (‖zh - zk‖ * ‖zn - zh‖) ≤ ‖zh - zk‖ ^ 2 + ‖zn - zh‖ ^ 2 := by
    linarith [two_mul_le_add_sq ‖zh - zk‖ ‖zn - zh‖]
  have hG_zk : opQuadForm (lyapunovG Sf Sg S T σ) (zk - zStar) = opQuadForm Θ (zk - zStar) := rfl
  have hG_zn : opQuadForm (lyapunovG Sf Sg S T σ) (zn - zStar) = opQuadForm Θ (zn - zStar) := rfl
  have hM_nn : 0 ≤ σ * opQuadForm M (zn - zStar) :=
    mul_nonneg hσ.le (hM_pos.inner_nonneg_left (zn - zStar))
  have hN_zn : opQuadForm (lyapunovN Sf Sg S T η₀ σ) (zn - zh) =
      opQuadForm Θ (zn - zh) + σ * opQuadForm M (zn - zh) -
        σ * majorizedLipConst Sf Sg η₀ * ‖zn - zh‖ ^ 2 := by
    rw [lyapunovN_def, opQuadForm_sub_left, opQuadForm_add_left, opQuadForm_smul_left,
      opQuadForm_smul_left, opQuadForm_id]
  have hH_zh : opQuadForm (lyapunovH Sf Sg S T η₀ σ) (zh - zk) =
      opQuadForm Θ (zh - zk) - σ * majorizedLipConst Sf Sg η₀ * ‖zh - zk‖ ^ 2 := by
    rw [lyapunovH_def, opQuadForm_sub_left, opQuadForm_smul_left, opQuadForm_id]
  have hΘ_zn : opQuadForm (Θ + σ • M) (zn - zStar) =
      opQuadForm Θ (zn - zStar) + σ * opQuadForm M (zn - zStar) := by
    rw [opQuadForm_add_left, opQuadForm_smul_left]
  have hΘ_diff : opQuadForm (Θ + σ • M) (zn - zh) =
      opQuadForm Θ (zn - zh) + σ * opQuadForm M (zn - zh) := by
    rw [opQuadForm_add_left, opQuadForm_smul_left]
  have hsym_zn : zStar - mspACMIter f g K Sf Sg σ S T z0 (k + 1) =
      -(mspACMIter f g K Sf Sg σ S T z0 (k + 1) - zStar) := by abel
  have hsym_zk : zStar - mspACMIter f g K Sf Sg σ S T z0 k =
      -(mspACMIter f g K Sf Sg σ S T z0 k - zStar) := by abel
  dsimp only at h1 h2
  rw [hsym_zn, hsym_zk, opQuadForm_neg_right, opQuadForm_neg_right, hΘ_zn] at h1
  rw [hΘ_diff] at h2
  have h1' : 1 / 2 * opQuadForm Θ (zn - zk) + σ * majorizedDiffL f g K Sf Sg zn zh zh ≤
      1 / 2 * opQuadForm Θ (zk - zStar) + σ * majorizedDiffL f g K Sf Sg zStar zh zh -
        1 / 2 * (opQuadForm Θ (zn - zStar) + σ * opQuadForm M (zn - zStar)) := h1
  have h2' : 1 / 2 * opQuadForm Θ (zh - zk) + σ * majorizedDiffL f g K Sf Sg zh zk zk ≤
      1 / 2 * opQuadForm Θ (zn - zk) + σ * majorizedDiffL f g K Sf Sg zn zk zk -
        1 / 2 * (opQuadForm Θ (zn - zh) + σ * opQuadForm M (zn - zh)) := h2
  have h3'' : σ * (majorizedDiffL f g K Sf Sg zn zk zk - majorizedDiffL f g K Sf Sg zh zk zk -
      majorizedDiffL f g K Sf Sg zn zh zh) ≤
      σ * (majorizedLipConst Sf Sg η₀ * ‖zh - zk‖ * ‖zn - zh‖) := by
    simpa only [majorizedDiffL_self, sub_zero] using h3'
  have hη : 0 ≤ σ * majorizedLipConst Sf Sg η₀ :=
    mul_nonneg hσ.le (add_nonneg (ContinuousLinearMap.opNorm_nonneg _) hLip.pos.le)
  have hcross_scaled :
      2 * (σ * majorizedLipConst Sf Sg η₀ * ‖zh - zk‖ * ‖zn - zh‖) ≤
        σ * majorizedLipConst Sf Sg η₀ * ‖zh - zk‖ ^ 2 +
          σ * majorizedLipConst Sf Sg η₀ * ‖zn - zh‖ ^ 2 := by
    nlinarith only [hη, hsq_cross]
  rw [hG_zk, hG_zn, hN_zn, hH_zh]
  linarith only [h1', h2', h3'', h4', hM_nn, hcross_scaled]

/-- Telescoping Lyapunov sum bound (`\label{ab9}`) over `N` iterations of `mspACM`. -/
theorem opQuadForm_lyapunovG_sum_le {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hσ : 0 < σ) (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ)
    {zStar z0 : WithLp 2 (X × Y)} (hzStar : zStar ∈ saddlePointSet f g K)
    (htight : ∀ z ∈ effDomProd f g, 0 ≤ -majorizedDiffL f g K Sf Sg zStar z z)
    (hz0 : z0 ∈ effDomProd f g) (N : ℕ) :
    opQuadForm (lyapunovG Sf Sg S T σ) (mspACMIter f g K Sf Sg σ S T z0 N - zStar) +
        ∑ k ∈ Finset.range N,
          (opQuadForm (lyapunovN Sf Sg S T η₀ σ)
              (mspACMIter f g K Sf Sg σ S T z0 (k + 1) -
                mspACMHalfIter f g K Sf Sg σ S T z0 k) +
            opQuadForm (lyapunovH Sf Sg S T η₀ σ)
              (mspACMHalfIter f g K Sf Sg σ S T z0 k -
                mspACMIter f g K Sf Sg σ S T z0 k)) ≤
      opQuadForm (lyapunovG Sf Sg S T σ) (z0 - zStar) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := opQuadForm_lyapunovG_step_le hf hg hK hLip hσ hparam hzStar htight hz0 N
    dsimp only at hstep
    linarith

/-- Monotonicity (`Antitone`) of the `G(σ)`-weighted distance
`metricNorm (lyapunovG ...) (z^k - zStar)` along `mspACMIter`. -/
theorem antitone_metricNorm_lyapunovG_sub {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hσ : 0 < σ) (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ)
    {zStar z0 : WithLp 2 (X × Y)} (hzStar : zStar ∈ saddlePointSet f g K)
    (htight : ∀ z ∈ effDomProd f g, 0 ≤ -majorizedDiffL f g K Sf Sg zStar z z)
    (hz0 : z0 ∈ effDomProd f g) :
    Antitone (fun k ↦ MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
      (mspACMIter f g K Sf Sg σ S T z0 k - zStar)) := by
  have hG := hparam.isPosDefOp_lyapunovG hLip.pos hσ
  have hN := hparam.isPosDefOp_lyapunovN hK.isPositive_left hK.isPositive_right hσ
  have hH := hparam.isPosDefOp_lyapunovH
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := opQuadForm_lyapunovG_step_le hf hg hK hLip hσ hparam hzStar htight hz0 k
  dsimp only at hstep
  have hsq : MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
      (mspACMIter f g K Sf Sg σ S T z0 (k + 1) - zStar) ^ 2 ≤
      MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
        (mspACMIter f g K Sf Sg σ S T z0 k - zStar) ^ 2 := by
    rw [metricNorm_sq_eq_opQuadForm hG.isPositive, metricNorm_sq_eq_opQuadForm hG.isPositive]
    linarith [hN.opQuadForm_nonneg (mspACMIter f g K Sf Sg σ S T z0 (k + 1) -
      mspACMHalfIter f g K Sf Sg σ S T z0 k), hH.opQuadForm_nonneg
      (mspACMHalfIter f g K Sf Sg σ S T z0 k - mspACMIter f g K Sf Sg σ S T z0 k)]
  nlinarith [MonotoneOperator.metricNorm_nonneg (lyapunovG Sf Sg S T σ)
      (mspACMIter f g K Sf Sg σ S T z0 (k + 1) - zStar),
    MonotoneOperator.metricNorm_nonneg (lyapunovG Sf Sg S T σ)
      (mspACMIter f g K Sf Sg σ S T z0 k - zStar)]
end FiniteDimDescent

end Papers.arxiv_2012_11502

end
