module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Sato, Akiko Takeda,
   "Controllability maximization of large-scale systems using projected gradient method",
   arXiv:2002.04262v1, https://arxiv.org/abs/2002.04262. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See the accompanying README.md.
-/

public import «Papers».arxiv_2002_04262.ProjectedGradientConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Algorithm 1 (Projected Gradient Iteration) and Main Convergence Theorem

This module formalizes Algorithm 1 (projected gradient iteration onto $Z_s \cap W$ and
$Z_s \cap W_{[0,1]}$), its composite closed-form update characterizations via Theorems 3 and 4,
global convergence of finite-length iterates to limiting-subdifferential critical points, locally
R-linear convergence rate (`Theorem 2` of Kazuhiro Sato and Akiko Takeda, *"Controllability
maximization of large-scale systems using projected gradient method"*, `arXiv:2002.04262v1`), and
an explicit non-degenerate Metzler witness.

## Main declarations (`namespace Papers.arxiv_2002_04262`)

- **Algorithm 1 sequences & closed-form updates**: `IsAlg1Problem1Seq`, `isAlg1Problem1Seq_def`,
  `IsAlg1Problem2Seq`, `isAlg1Problem2Seq_def`, `isAlg1Problem1Seq_iff_mem_image_projSymBox`,
  `isAlg1Problem2Seq_iff_mem_image_projLeOne`, `zero_mem_projSparseSymBox_step_zero`,
  `exists_isAlg1Problem1Seq`, `exists_isAlg1Problem2Seq`.
- **Main convergence theorem (`Theorem 2`) & witness**:
  `alg1_problem1_global_and_rLinear_convergence`,
  `alg1_problem2_global_and_rLinear_convergence`,
  `exists_nondegenerate_problem1_and_problem2_alg1_witness`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2002.04262v1`), `\label{Sec3}` (Algorithm 1 and Theorem 2,
  lines 802–853): `IsAlg1Problem1Seq`, `IsAlg1Problem2Seq`,
  `alg1_problem1_global_and_rLinear_convergence`, `alg1_problem2_global_and_rLinear_convergence`.
-/

@[expose] public section
namespace Papers.arxiv_2002_04262
open Matrix Filter Set
open scoped Topology NNReal Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

section MatrixEuclidHelpers

private noncomputable def matrixEuclidEquiv (n m : Type*) [Fintype n] [Fintype m] :
    Matrix n m ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (n × m) where
  toFun B := WithLp.toLp 2 fun p : n × m ↦ B p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv B := by ext i j; rfl
  right_inv v := by ext p; rfl
  map_add' A B := by ext p; rfl
  map_smul' c B := by ext p; rfl
  norm_map' B := by
    rw [EuclideanSpace.norm_eq, frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
    rw [Fintype.sum_prod_type]
    rfl

private lemma matrixEuclidEquiv_inner {n m : Type*} [Fintype n] [Fintype m]
    (A B : Matrix n m ℝ) :
    inner ℝ (matrixEuclidEquiv n m A) (matrixEuclidEquiv n m B) = inner ℝ A B := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [matrixEuclidEquiv, mul_comm]

private lemma hasSubdiffLojasiewiczAt_comp_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {ψ : F → EReal} {x : E} {θ : ℝ}
    (h : VariationalAnalysis.HasSubdiffLojasiewiczAt ψ (e x) θ) :
    VariationalAnalysis.HasSubdiffLojasiewiczAt (fun y : E ↦ ψ (e y)) x θ := by
  rcases VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.mp h with
    ⟨hθ, hbot, htop, V, hV, η, hη, c, hc, hkl⟩
  rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨hθ, hbot, htop, e ⁻¹' V, e.continuous.continuousAt.preimage_mem_nhds hV,
    η, hη, c, hc, fun y hyV hybot hytop hyval ξ hξ ↦ ?_⟩
  let eInvCLM : F →L[ℝ] E := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let ξ' : F →L[ℝ] ℝ := ξ.comp eInvCLM
  have hnorm_le : ‖ξ'‖ ≤ ‖ξ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun w ↦ ?_
    have hξ'_apply : ξ' w = ξ (e.symm w) := rfl
    calc ‖ξ' w‖ = ‖ξ (e.symm w)‖ := by rw [hξ'_apply]
      _ ≤ ‖ξ‖ * ‖e.symm w‖ := ξ.le_opNorm _
      _ = ‖ξ‖ * ‖w‖ := by rw [e.symm.norm_map]
  have hξ'_mem : ξ' ∈ VariationalAnalysis.limitingSubdiff ψ (e y) := by
    rcases VariationalAnalysis.mem_limitingSubdiff_iff.mp hξ with
      ⟨hbot_y, htop_y, u, ηseq, hfrechet, hu_lim, hval_lim, hη_lim⟩
    refine VariationalAnalysis.mem_limitingSubdiff_iff.mpr
      ⟨hbot_y, htop_y, fun k ↦ e (u k), fun k ↦ (ηseq k).comp eInvCLM,
        fun k ↦ ?_, (e.continuous.tendsto y).comp hu_lim, hval_lim, ?_⟩
    · rcases VariationalAnalysis.mem_frechetSubdiff_iff.mp (hfrechet k) with ⟨hb_k, ht_k, hsub_k⟩
      refine VariationalAnalysis.mem_frechetSubdiff_iff.mpr ⟨hb_k, ht_k, fun ε hε ↦ ?_⟩
      have htend : Tendsto e.symm (𝓝 (e (u k))) (𝓝 (u k)) := by
        simpa only [e.symm_apply_apply] using e.symm.continuous.tendsto (e (u k))
      filter_upwards [htend (hsub_k ε hε)] with w hw
      have hw' := hw
      rw [Set.mem_preimage, Set.mem_ofPred_eq] at hw'
      have hdiff : e.symm w - u k = e.symm (w - e (u k)) := by
        rw [map_sub, e.symm_apply_apply]
      have hnorm_eq : ‖e.symm w - u k‖ = ‖w - e (u k)‖ := by
        rw [hdiff, e.symm.norm_map]
      rw [e.apply_symm_apply, hnorm_eq] at hw'
      simpa only [ContinuousLinearMap.comp_apply, eInvCLM, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, hdiff] using hw'
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hη_lim)
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
      have hdiff_apply : ((ηseq k).comp eInvCLM - ξ') w = (ηseq k - ξ) (e.symm w) := rfl
      calc ‖((ηseq k).comp eInvCLM - ξ') w‖ = ‖(ηseq k - ξ) (e.symm w)‖ := by rw [hdiff_apply]
        _ ≤ ‖ηseq k - ξ‖ * ‖e.symm w‖ := (ηseq k - ξ).le_opNorm _
        _ = ‖ηseq k - ξ‖ * ‖w‖ := by rw [e.symm.norm_map]
  exact (hkl (e y) hyV hybot hytop hyval ξ' hξ'_mem).trans hnorm_le

private lemma zero_mem_limitingSubdiff_comp_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {ψ : F → EReal} {x : E}
    (h : (0 : F →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff ψ (e x)) :
    (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff (fun y : E ↦ ψ (e y)) x := by
  let eCLM : E →L[ℝ] F := e.toContinuousLinearEquiv.toContinuousLinearMap
  rcases VariationalAnalysis.mem_limitingSubdiff_iff.mp h with
    ⟨hbot, htop, u, ηseq, hfrechet, hu_lim, hval_lim, hη_lim⟩
  refine VariationalAnalysis.mem_limitingSubdiff_iff.mpr
    ⟨hbot, htop, fun k ↦ e.symm (u k), fun k ↦ (ηseq k).comp eCLM, fun k ↦ ?_,
      by simpa only [Function.comp_def, e.symm_apply_apply] using
        (e.symm.continuous.tendsto (e x)).comp hu_lim,
      hval_lim.congr fun k ↦ by dsimp only; rw [e.apply_symm_apply], ?_⟩
  · rcases VariationalAnalysis.mem_frechetSubdiff_iff.mp (hfrechet k) with ⟨hb_k, ht_k, hsub_k⟩
    refine VariationalAnalysis.mem_frechetSubdiff_iff.mpr ?_
    simp only [e.apply_symm_apply]
    refine ⟨hb_k, ht_k, fun ε hε ↦ ?_⟩
    have hsub' : ∀ᶠ y in 𝓝 (e (e.symm (u k))),
        ((ψ (u k)).toReal + (ηseq k) (y - u k) - ε * ‖y - u k‖ : EReal) ≤ ψ y := by
      rw [e.apply_symm_apply]; exact hsub_k ε hε
    filter_upwards [e.continuous.continuousAt.preimage_mem_nhds hsub'] with y hy
    have hy' := hy
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hy'
    have hdiff : e y - u k = e (y - e.symm (u k)) := by rw [map_sub, e.apply_symm_apply]
    have happly : (ηseq k ∘SL eCLM) (y - e.symm (u k)) = (ηseq k) (e (y - e.symm (u k))) := rfl
    rw [hdiff, e.norm_map] at hy'
    simpa only [EReal.coe_sub, EReal.coe_add, EReal.coe_mul, happly] using hy'
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hη_lim)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have happly : ((ηseq k).comp eCLM - 0) y = (ηseq k - 0) (e y) := rfl
    calc ‖((ηseq k).comp eCLM - 0) y‖ = ‖(ηseq k - 0) (e y)‖ := by rw [happly]
      _ ≤ ‖ηseq k - 0‖ * ‖e y‖ := (ηseq k - 0).le_opNorm _
      _ = ‖ηseq k - 0‖ * ‖y‖ := by rw [e.norm_map]

private noncomputable def euclidGramianCLM {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (T : ℝ) :
    EuclideanSpace ℝ (n × m) →L[ℝ] EuclideanSpace ℝ (n × m) :=
  let e := matrixEuclidEquiv n m
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ e (gramianKernel A T * e.symm v)
      map_add' := fun v₁ v₂ ↦ by rw [map_add, Matrix.mul_add, map_add]
      map_smul' := fun c v ↦ by simp [map_smul, Matrix.mul_smul] }

private lemma euclidGramianCLM_selfAdjoint {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (T : ℝ) (u v : EuclideanSpace ℝ (n × m)) :
    ⟪euclidGramianCLM (m := m) A T u, v⟫_ℝ = ⟪u, euclidGramianCLM (m := m) A T v⟫_ℝ := by
  let e := matrixEuclidEquiv n m
  have hu : u = e (e.symm u) := (e.apply_symm_apply u).symm
  have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
  have happly : ∀ w : EuclideanSpace ℝ (n × m),
      euclidGramianCLM (m := m) A T w = e (gramianKernel A T * e.symm w) := fun _ ↦ rfl
  calc ⟪euclidGramianCLM (m := m) A T u, v⟫_ℝ
      = ⟪e (gramianKernel A T * e.symm u), e (e.symm v)⟫_ℝ := by
          rw [happly u]; conv_lhs => rw [hv]
    _ = ⟪gramianKernel A T * e.symm u, e.symm v⟫_ℝ := matrixEuclidEquiv_inner _ _
    _ = ⟪e.symm u, gramianKernel A T * e.symm v⟫_ℝ := gramianKernel_mul_selfAdjoint A T _ _
    _ = ⟪e (e.symm u), e (gramianKernel A T * e.symm v)⟫_ℝ := (matrixEuclidEquiv_inner _ _).symm
    _ = ⟪u, euclidGramianCLM (m := m) A T v⟫_ℝ := by rw [happly v]; conv_rhs => rw [hu]

private lemma hasGradientAt_euclidControllabilityObj {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (T : ℝ) (v : EuclideanSpace ℝ (n × m)) :
    HasGradientAt (fun u ↦ controllabilityObj A T ((matrixEuclidEquiv n m).symm u))
      ((matrixEuclidEquiv n m) (controllabilityGrad A T ((matrixEuclidEquiv n m).symm v))) v := by
  let e := matrixEuclidEquiv n m
  let Φ := euclidGramianCLM (m := m) A T
  have heq : (fun u ↦ controllabilityObj A T (e.symm u)) = fun u ↦ ⟪u, Φ u⟫_ℝ := by
    ext u
    rw [controllabilityObj_eq_frobenius_inner, ← matrixEuclidEquiv_inner, e.apply_symm_apply]
    rfl
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_id v).inner ℝ Φ.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply]
  have hgrad : e (controllabilityGrad A T (e.symm v)) = (2 : ℝ) • Φ v := by
    rw [controllabilityGrad_def, map_smul]; rfl
  rw [hgrad, ← euclidGramianCLM_selfAdjoint A T v w, two_smul, inner_add_left,
    real_inner_comm w (Φ v)]

end MatrixEuclidHelpers

/-! ### Algorithm 1 and Main Convergence Theorem (`Theorem 2`, lines 806–853) -/

section Algorithm1AndTheorem2
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Sequence generated by Algorithm 1 for Problem 1 (`\label{Sec3}`, lines 806–814):
`B (k + 1) ∈ P_{Z_s ∩ W}(B k - (1 / t) • ∇h(B k))` for all `k : ℕ`. -/
def IsAlg1Problem1Seq (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (t : ℝ)
    (B : ℕ → Matrix n m ℝ) : Prop :=
  ∀ k : ℕ, B (k + 1) ∈ projSparseSymBox s (B k - (1 / t) • controllabilityGrad A T (B k))

theorem isAlg1Problem1Seq_def (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (t : ℝ)
    (B : ℕ → Matrix n m ℝ) :
    IsAlg1Problem1Seq A T s t B ↔
      ∀ k : ℕ, B (k + 1) ∈ projSparseSymBox s (B k - (1 / t) • controllabilityGrad A T (B k)) :=
  Iff.rfl

/-- Sequence generated by Algorithm 1 for Problem 2 (`\label{Sec3}`, lines 806–814):
`B (k + 1) ∈ P_{Z_s ∩ W_{[0,1]}}(B k - (1 / t) • ∇h(B k))` for all `k : ℕ`. -/
def IsAlg1Problem2Seq (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (t : ℝ)
    (B : ℕ → Matrix n m ℝ) : Prop :=
  ∀ k : ℕ, B (k + 1) ∈ projSparseNonnegBox s (B k - (1 / t) • controllabilityGrad A T (B k))

theorem isAlg1Problem2Seq_def (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (t : ℝ)
    (B : ℕ → Matrix n m ℝ) :
    IsAlg1Problem2Seq A T s t B ↔
      ∀ k : ℕ, B (k + 1) ∈ projSparseNonnegBox s (B k - (1 / t) • controllabilityGrad A T (B k)) :=
  Iff.rfl

/-- Closed-form composite update characterization for Algorithm 1 on Problem 1 via Theorem 3
(`P_{Z_s ∩ W} = P_W ∘ P_{Z_s}`). -/
theorem isAlg1Problem1Seq_iff_mem_image_projSymBox (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (t : ℝ)
    (B : ℕ → Matrix n m ℝ) :
    IsAlg1Problem1Seq A T s t B ↔
      ∀ k : ℕ, B (k + 1) ∈
        projSymBox '' projSparse s (B k - (1 / t) • controllabilityGrad A T (B k)) := by
  simp only [isAlg1Problem1Seq_def, projSparseSymBox_eq_image_projSymBox]

/-- Closed-form composite update characterization for Algorithm 1 on Problem 2 via Theorem 4
(`P_{Z_s ∩ W_{[0,1]}} = P_{≤ 1} ∘ P_{Z_s} ∘ P_{≥ 0}`). -/
theorem isAlg1Problem2Seq_iff_mem_image_projLeOne (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (t : ℝ)
    (B : ℕ → Matrix n m ℝ) :
    IsAlg1Problem2Seq A T s t B ↔
      ∀ k : ℕ, B (k + 1) ∈
        projLeOne '' projSparse s (projNonneg (B k - (1 / t) • controllabilityGrad A T (B k))) := by
  simp only [isAlg1Problem2Seq_def, projSparseNonnegBox_eq_image_projLeOne]

/-- Zero-initialization fixed-point observation (lines 802–803): `B₀ = 0` gives `∇h(B₀) = 0` and
remains stationary at `0`. -/
theorem zero_mem_projSparseSymBox_step_zero (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (t : ℝ) :
    (0 : Matrix n m ℝ) ∈
      projSparseSymBox s ((0 : Matrix n m ℝ) - (1 / t) • controllabilityGrad A T 0) := by
  rw [controllabilityGrad_zero, smul_zero, sub_zero, mem_projSparseSymBox_iff]
  exact ⟨zero_mem_sparseBall_inter_symUnitBox n m s, fun Y _ ↦ by simp [norm_zero]⟩

/-- Existence of an Algorithm 1 sequence starting from any initial matrix `B₀` for Problem 1. -/
theorem exists_isAlg1Problem1Seq (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (t : ℝ)
    (B₀ : Matrix n m ℝ) : ∃ B : ℕ → Matrix n m ℝ, B 0 = B₀ ∧ IsAlg1Problem1Seq A T s t B := by
  let step : Matrix n m ℝ → Matrix n m ℝ := fun X ↦
    (nonempty_projSparseSymBox s (X - (1 / t) • controllabilityGrad A T X)).choose
  exact ⟨fun k ↦ Nat.recOn k B₀ fun _ prev ↦ step prev, rfl,
    fun _ ↦ (nonempty_projSparseSymBox s _).choose_spec⟩

/-- Existence of an Algorithm 1 sequence starting from any initial matrix `B₀` for Problem 2. -/
theorem exists_isAlg1Problem2Seq (A : Matrix n n ℝ) (T : ℝ) (s : ℕ) (t : ℝ)
    (B₀ : Matrix n m ℝ) : ∃ B : ℕ → Matrix n m ℝ, B 0 = B₀ ∧ IsAlg1Problem2Seq A T s t B := by
  let step : Matrix n m ℝ → Matrix n m ℝ := fun X ↦
    (nonempty_projSparseNonnegBox s (X - (1 / t) • controllabilityGrad A T X)).choose
  exact ⟨fun k ↦ Nat.recOn k B₀ fun _ prev ↦ step prev, rfl,
    fun _ ↦ (nonempty_projSparseNonnegBox s _).choose_spec⟩

private lemma alg1_matrix_projected_gradient_convergence
    (A : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) {t : ℝ}
    (ht : controllabilityLipschitzConst A T < t)
    {C : Set (Matrix n m ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    (hloj : ∀ Z ∈ C, VariationalAnalysis.HasSubdiffLojasiewiczAt
      (fun Y ↦ VariationalAnalysis.charIndicator C Y + (controllabilityObj A T Y : EReal))
      Z (1 / 2))
    {B : ℕ → Matrix n m ℝ}
    (hB_step : ∀ k : ℕ, B (k + 1) ∈ C ∧
      ∀ Y ∈ C, ‖B (k + 1) - (B k - (1 / t) • controllabilityGrad A T (B k))‖ ^ 2 ≤
        ‖Y - (B k - (1 / t) • controllabilityGrad A T (B k))‖ ^ 2) :
    ∃ BStar ∈ C,
      (0 : Matrix n m ℝ →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff
          (fun Y ↦ VariationalAnalysis.charIndicator C Y + (controllabilityObj A T Y : EReal))
          BStar ∧
      Summable (fun k ↦ ‖B (k + 1) - B k‖) ∧
      Tendsto B atTop (𝓝 BStar) ∧
      Optimization.ConvergesRLinearlyTo B BStar := by
  let e := matrixEuclidEquiv n m
  let Ce : Set (EuclideanSpace ℝ (n × m)) := e '' C
  let fe : EuclideanSpace ℝ (n × m) → ℝ := fun v ↦ controllabilityObj A T (e.symm v)
  let fe' : EuclideanSpace ℝ (n × m) → EuclideanSpace ℝ (n × m) :=
    fun v ↦ e (controllabilityGrad A T (e.symm v))
  have hL_nn : 0 ≤ controllabilityLipschitzConst A T := controllabilityLipschitzConst_nonneg A hT
  have hfe_lip : ∀ u v, ‖fe' u - fe' v‖ ≤ controllabilityLipschitzConst A T * ‖u - v‖ := by
    intro u v
    dsimp only [fe']
    have hsub1 : e (controllabilityGrad A T (e.symm u)) - e (controllabilityGrad A T (e.symm v)) =
        e (controllabilityGrad A T (e.symm u) - controllabilityGrad A T (e.symm v)) :=
      (map_sub e _ _).symm
    have hsub2 : e.symm u - e.symm v = e.symm (u - v) := (map_sub e.symm u v).symm
    rw [hsub1, e.norm_map]
    calc ‖controllabilityGrad A T (e.symm u) - controllabilityGrad A T (e.symm v)‖
        ≤ controllabilityLipschitzConst A T * ‖e.symm u - e.symm v‖ :=
          norm_controllabilityGrad_sub_le A hT _ _
      _ = controllabilityLipschitzConst A T * ‖u - v‖ := by rw [hsub2, e.symm.norm_map]
  have hψ_eq : (fun v ↦ VariationalAnalysis.charIndicator Ce v + (fe v : EReal)) =
      fun v ↦ VariationalAnalysis.charIndicator C (e.symm v) +
        (controllabilityObj A T (e.symm v) : EReal) := by
    ext v
    have hmem_iff : v ∈ Ce ↔ e.symm v ∈ C :=
      ⟨by rintro ⟨Z, hZ, rfl⟩; rwa [e.symm_apply_apply],
        fun hv ↦ ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
    by_cases hv : v ∈ Ce
    · rw [VariationalAnalysis.charIndicator_of_mem hv,
        VariationalAnalysis.charIndicator_of_mem (hmem_iff.mp hv)]
    · rw [VariationalAnalysis.charIndicator_of_notMem hv,
        VariationalAnalysis.charIndicator_of_notMem (mt hmem_iff.mpr hv)]
  have hloj_euclid : ∀ w ∈ Ce, VariationalAnalysis.HasSubdiffLojasiewiczAt
      (fun v ↦ VariationalAnalysis.charIndicator Ce v + (fe v : EReal)) w (1 / 2) := by
    rintro _ ⟨Z, hZ, rfl⟩
    rw [hψ_eq]
    have hZ' : VariationalAnalysis.HasSubdiffLojasiewiczAt
        (fun Y ↦ VariationalAnalysis.charIndicator C Y + (controllabilityObj A T Y : EReal))
        (e.symm (e Z)) (1 / 2) := by
      rw [e.symm_apply_apply]; exact hloj Z hZ
    exact hasSubdiffLojasiewiczAt_comp_linearIsometryEquiv e.symm hZ'
  have hkl_euclid : VariationalAnalysis.IsSubdiffKLFun
      (fun v ↦ VariationalAnalysis.charIndicator Ce v + (fe v : EReal)) := by
    intro w ⟨_, hξ⟩
    have hwCe : w ∈ Ce := by_contra fun hnot ↦
      VariationalAnalysis.ne_top_of_mem_limitingSubdiff hξ
        (by simp [VariationalAnalysis.charIndicator_of_notMem hnot])
    exact (hloj_euclid w hwCe).hasLocalSubdiffKLAt
  have hx_step : ∀ k : ℕ, e (B (k + 1)) ∈ Ce ∧
      ∀ w ∈ Ce, ‖e (B (k + 1)) - (e (B k) - (1 / t) • fe' (e (B k)))‖ ^ 2 ≤
        ‖w - (e (B k) - (1 / t) • fe' (e (B k)))‖ ^ 2 := by
    intro k
    refine ⟨⟨B (k + 1), (hB_step k).1, rfl⟩, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    have hlhs : e (B (k + 1)) - (e (B k) - (1 / t) • fe' (e (B k))) =
        e (B (k + 1) - (B k - (1 / t) • controllabilityGrad A T (B k))) := by
      dsimp only [fe']
      rw [e.symm_apply_apply, map_sub, map_sub, map_smul]
    have hrhs : e Y - (e (B k) - (1 / t) • fe' (e (B k))) =
        e (Y - (B k - (1 / t) • controllabilityGrad A T (B k))) := by
      dsimp only [fe']
      rw [e.symm_apply_apply, map_sub, map_sub, map_smul]
    rw [hlhs, hrhs, e.norm_map, e.norm_map]
    exact (hB_step k).2 Y hY
  obtain ⟨xStar, hxStarCe, hxStar_crit, hx_sum, hx_lim, hx_rlin⟩ :=
    projGrad_kl_rLinear_convergence (x := fun k ↦ e (B k)) (hC_ne.image _)
      (hC_comp.image e.continuous) hL_nn ht
      (hasGradientAt_euclidControllabilityObj A T) hfe_lip hkl_euclid hloj_euclid hx_step
  rcases hxStarCe with ⟨BStar, hBStarC, rfl⟩
  have hxStar_crit' : (0 : EuclideanSpace ℝ (n × m) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff
        (fun v ↦ VariationalAnalysis.charIndicator C (e.symm v) +
          (controllabilityObj A T (e.symm v) : EReal))
        (e BStar) := by
    rwa [← hψ_eq]
  have hBStar_crit : (0 : Matrix n m ℝ →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun Y ↦ VariationalAnalysis.charIndicator C Y + (controllabilityObj A T Y : EReal))
      BStar := by
    have hpull := zero_mem_limitingSubdiff_comp_linearIsometryEquiv e hxStar_crit'
    have heq_fn : (fun Y ↦ VariationalAnalysis.charIndicator C (e.symm (e Y)) +
        (controllabilityObj A T (e.symm (e Y)) : EReal)) =
        fun Y ↦ VariationalAnalysis.charIndicator C Y + (controllabilityObj A T Y : EReal) :=
      funext fun Y ↦ by simp only [e.symm_apply_apply]
    rwa [heq_fn] at hpull
  refine ⟨BStar, hBStarC, hBStar_crit, ?_, ?_, ?_⟩
  · simpa only [← map_sub e, e.norm_map] using hx_sum
  · have hlim : Tendsto (fun k ↦ e.symm (e (B k))) atTop (𝓝 (e.symm (e BStar))) :=
      (e.symm.continuous.tendsto (e BStar)).comp hx_lim
    simpa only [e.symm_apply_apply] using hlim
  · rcases Optimization.convergesRLinearlyTo_iff.mp hx_rlin with ⟨μ, hμ, C₀, hC₀, N, hrate⟩
    rw [Optimization.convergesRLinearlyTo_iff]
    refine ⟨μ, hμ, C₀, hC₀, N, fun k hk ↦ ?_⟩
    simpa only [dist_eq_norm, ← map_sub e, e.norm_map] using hrate k hk

/-- **Main Convergence Theorem (Theorem 2, lines 824–826) for Problem 1**:
any sequence `{B_k}` generated by Algorithm 1 with step parameter `t > L(A, T)` has finite length,
globally converges to a stationary point `BStar ∈ Z_s ∩ W` of `I_{Z_s ∩ W} + h`, and converges at
a locally R-linear rate. -/
theorem alg1_problem1_global_and_rLinear_convergence
    (A : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) (s : ℕ) {t : ℝ}
    (ht : controllabilityLipschitzConst A T < t)
    {B : ℕ → Matrix n m ℝ} (hB : IsAlg1Problem1Seq A T s t B) :
    ∃ BStar ∈ sparseBall n m s ∩ symUnitBox n m,
      (0 : Matrix n m ℝ →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (problem1ERealObj A T s) BStar ∧
      Summable (fun k ↦ ‖B (k + 1) - B k‖) ∧
      Tendsto B atTop (𝓝 BStar) ∧
      Optimization.ConvergesRLinearlyTo B BStar :=
  alg1_matrix_projected_gradient_convergence A hT ht
    ⟨0, zero_mem_sparseBall_inter_symUnitBox n m s⟩
    (isCompact_sparseBall_inter_symUnitBox s)
    (fun _ hz ↦ hasSubdiffLojasiewiczAt_problem1ERealObj A T s hz)
    (fun k ↦ mem_projSparseSymBox_iff.mp (hB k))

/-- **Main Convergence Theorem (Theorem 2, lines 824–826) for Problem 2**:
any sequence `{B_k}` generated by Algorithm 1 with step parameter `t > L(A, T)` has finite length,
globally converges to a stationary point `BStar ∈ Z_s ∩ W_{[0,1]}` of `I_{Z_s ∩ W_{[0,1]}} + h`,
and converges at a locally R-linear rate. -/
theorem alg1_problem2_global_and_rLinear_convergence
    (A : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) (s : ℕ) {t : ℝ}
    (ht : controllabilityLipschitzConst A T < t)
    {B : ℕ → Matrix n m ℝ} (hB : IsAlg1Problem2Seq A T s t B) :
    ∃ BStar ∈ sparseBall n m s ∩ nonnegUnitBox n m,
      (0 : Matrix n m ℝ →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (problem2ERealObj A T s) BStar ∧
      Summable (fun k ↦ ‖B (k + 1) - B k‖) ∧
      Tendsto B atTop (𝓝 BStar) ∧
      Optimization.ConvergesRLinearlyTo B BStar :=
  alg1_matrix_projected_gradient_convergence A hT ht
    ⟨0, zero_mem_sparseBall_inter_nonnegUnitBox n m s⟩
    (isCompact_sparseBall_inter_nonnegUnitBox s)
    (fun _ hz ↦ hasSubdiffLojasiewiczAt_problem2ERealObj A T s hz)
    (fun k ↦ mem_projSparseNonnegBox_iff.mp (hB k))

/-- **Intended-domain non-vacuity witness**: on the `2 × 1` Metzler Laplacian system
`A = [[-1, 1], [1, -1]]`, `T = 1 > 0`, `s = 1`, `B₀ = (1, 0)^T ≠ 0`, and `t = L(A, 1) + 1`,
`A` is Metzler with negative diagonal entries, Problems 1 and 2 admit global minimizers, and
Algorithm 1 generates non-zero-initialized sequences converging globally and R-linearly to
stationary points of both Problem 1 and Problem 2. -/
theorem exists_nondegenerate_problem1_and_problem2_alg1_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (T t : ℝ) (B₀ : Matrix (Fin 2) (Fin 1) ℝ)
      (B₁ B₂ : ℕ → Matrix (Fin 2) (Fin 1) ℝ),
      A.IsMetzler ∧ ¬ A.IsEntrywiseNonneg ∧ 0 < T ∧ controllabilityLipschitzConst A T < t ∧
      B₀ ≠ 0 ∧ B₁ 0 = B₀ ∧ IsAlg1Problem1Seq A T 1 t B₁ ∧
      B₂ 0 = B₀ ∧ IsAlg1Problem2Seq A T 1 t B₂ ∧
      (∃ BStar₁ ∈ sparseBall (Fin 2) (Fin 1) 1 ∩ symUnitBox (Fin 2) (Fin 1),
        (0 : Matrix (Fin 2) (Fin 1) ℝ →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (problem1ERealObj A T 1) BStar₁ ∧
        Tendsto B₁ atTop (𝓝 BStar₁) ∧ Optimization.ConvergesRLinearlyTo B₁ BStar₁) ∧
      (∃ BStar₂ ∈ sparseBall (Fin 2) (Fin 1) 1 ∩ nonnegUnitBox (Fin 2) (Fin 1),
        (0 : Matrix (Fin 2) (Fin 1) ℝ →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (problem2ERealObj A T 1) BStar₂ ∧
        Tendsto B₂ atTop (𝓝 BStar₂) ∧ Optimization.ConvergesRLinearlyTo B₂ BStar₂) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 1
  let B₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let t : ℝ := controllabilityLipschitzConst A 1 + 1
  have hA_metz : A.IsMetzler := fun i j hij ↦ by simp [A, hij]
  have hA_not_nn : ¬ A.IsEntrywiseNonneg := fun hnn ↦ by
    have h00 := hnn 0 0; simp [A] at h00; linarith
  have hB₀_ne : B₀ ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; simp [B₀] at h00
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_isAlg1Problem1Seq A 1 1 t B₀
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_isAlg1Problem2Seq A 1 1 t B₀
  obtain ⟨BStar₁, hStar₁_mem, hStar₁_crit, _, hStar₁_lim, hStar₁_rlin⟩ :=
    alg1_problem1_global_and_rLinear_convergence A zero_le_one 1 (lt_add_one _) hB₁
  obtain ⟨BStar₂, hStar₂_mem, hStar₂_crit, _, hStar₂_lim, hStar₂_rlin⟩ :=
    alg1_problem2_global_and_rLinear_convergence A zero_le_one 1 (lt_add_one _) hB₂
  exact ⟨A, 1, t, B₀, B₁, B₂, hA_metz, hA_not_nn, zero_lt_one, lt_add_one _,
    hB₀_ne, hB₁0, hB₁, hB₂0, hB₂,
    ⟨BStar₁, hStar₁_mem, hStar₁_crit, hStar₁_lim, hStar₁_rlin⟩,
    ⟨BStar₂, hStar₂_mem, hStar₂_crit, hStar₂_lim, hStar₂_rlin⟩⟩

end Algorithm1AndTheorem2
end Papers.arxiv_2002_04262
