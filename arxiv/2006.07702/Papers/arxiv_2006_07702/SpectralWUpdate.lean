module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: April Sagan, John E. Mitchell, "Low-Rank
   Factorization for Rank Minimization with Nonconvex Regularizers", arXiv:2006.07702,
   https://arxiv.org/abs/2006.07702. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BlockCoordinateDescentExt
public import Papers.arxiv_2006_07702.AlternatingDescent
public import Papers.arxiv_2006_07702.BiconvexEquivalence
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spectral $W$-Updates, Coercivity, and Composite Subdifferential Cancellation

Exact spectral $W$-updates (`wUpdateMatrix`), box-constrained extended-real composite objective
(`rectNoiseBoxSet`, `rectNoiseCompositeObj`), coercivity and automatic boundedness for unbounded
regularizers, and composite limiting-subdifferential cancellation for `arXiv:2006.07702`, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_07702.wUpdateMatrix`,
  `Papers.arxiv_2006_07702.wUpdateMatrix_of_isHermitian`,
  `Papers.arxiv_2006_07702.wUpdateMatrix_of_not_isHermitian`,
  `Papers.arxiv_2006_07702.wUpdateMatrix_isHermitian`,
  `Papers.arxiv_2006_07702.wUpdateMatrix_mem_spectralSuperdiff`,
  `Papers.arxiv_2006_07702.wUpdateMatrix_isMinOn_obj`,
  `Papers.arxiv_2006_07702.derivWithin_pos_and_gt_regBeta_of_strict`,
  `Papers.arxiv_2006_07702.wUpdateMatrix_isMinOn`: exact spectral $W$-update
  $V \mathrm{diag}(\rho'(\lambda(X))) V^\top$, optimality over $\bar{J}$, and $(\mu_g/2)$
  sufficient decrease.
* `Papers.arxiv_2006_07702.rectNoiseBoxSet`,
  `Papers.arxiv_2006_07702.rectNoiseCompositeObj`,
  `Papers.arxiv_2006_07702.hasEigenvaluesIn_Icc_iff_posSemidef`,
  `Papers.arxiv_2006_07702.rectNoiseObj_ge_norm_sq`,
  `Papers.arxiv_2006_07702.rectNoiseObj_wUpdate_ge_spectralSum_reg`,
  `Papers.arxiv_2006_07702.exists_norm_sq_bound_of_tendsto_atTop`: extended-real composite
  objective, spectral box bounds, and automatic iterate boundedness for coercive regularizers.
* `Papers.arxiv_2006_07702.exists_mem_limitingSubdiff_rectNoiseObj_wUpdate`,
  `Papers.arxiv_2006_07702.eq_zero_gradPm_gradPn_of_zero_mem_limitingSubdiff`:
  composite limiting-subdifferential cancellation in the $W$-coordinate and block stationarity.
* `Papers.arxiv_2006_07702.isClosed_isSelfAdjoint_mat`,
  `Papers.arxiv_2006_07702.isClosed_posSemidef_mat`,
  `Papers.arxiv_2006_07702.completeSpace_selfAdjoint_mat`,
  `Papers.arxiv_2006_07702.norm_le_of_hasEigenvaluesIn_Icc`,
  `Papers.arxiv_2006_07702.isCompact_rectNoiseBoxProd`: Frobenius-topology closedness and
  compactness lemmas on matrix and self-adjoint product spaces.

## Source correspondence

* Sections 3.1--3.3 (`manuscript.tex:983-1033, 1104-1169`, `\label{Agorthim:NoiseAltMin}`,
  `\label{alg:GenASD}`).
-/

public section

namespace Papers.arxiv_2006_07702

open Filter Matrix Optimization Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Frobenius and Convexity Helpers -/

private lemma mat_inner_smul_left {a b : Type*} [Fintype a] [Fintype b] (c : ℝ)
    (X Y : Matrix a b ℝ) : ⟪c • X, Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]

private lemma mat_inner_smul_right {a b : Type*} [Fintype a] [Fintype b] (c : ℝ)
    (X Y : Matrix a b ℝ) : ⟪X, c • Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, mat_inner_smul_left, real_inner_comm]

private lemma mat_inner_add_left {a b : Type*} [Fintype a] [Fintype b]
    (X₁ X₂ Y : Matrix a b ℝ) : ⟪X₁ + X₂, Y⟫_ℝ = ⟪X₁, Y⟫_ℝ + ⟪X₂, Y⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma mat_inner_sub_right {a b : Type*} [Fintype a] [Fintype b]
    (X Y₁ Y₂ : Matrix a b ℝ) : ⟪X, Y₁ - Y₂⟫_ℝ = ⟪X, Y₁⟫_ℝ - ⟪X, Y₂⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Closedness of the real self-adjoint subspace of `r × r` matrices in the Frobenius topology. -/
theorem isClosed_isSelfAdjoint_mat (r : ℕ) :
    IsClosed {W : Matrix (Fin r) (Fin r) ℝ | IsSelfAdjoint W} := by
  let L : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    { toFun := fun W ↦ W - Wᵀ
      map_add' := fun A B ↦ by rw [Matrix.transpose_add]; abel
      map_smul' := fun c A ↦ by rw [Matrix.transpose_smul, RingHom.id_apply, smul_sub] }
  have heq : {W : Matrix (Fin r) (Fin r) ℝ | IsSelfAdjoint W} =
      L ⁻¹' {(0 : Matrix (Fin r) (Fin r) ℝ)} := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, L, LinearMap.coe_mk,
      AddHom.coe_mk, sub_eq_zero, ← isHermitian_iff_isSelfAdjoint, isHermitian_iff_isSymm, IsSymm]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  rw [heq]
  exact isClosed_singleton.preimage L.continuous_of_finiteDimensional

/-- Closedness of the positive semidefinite cone of `r × r` real matrices in the Frobenius
topology. -/
theorem isClosed_posSemidef_mat (r : ℕ) :
    IsClosed {W : Matrix (Fin r) (Fin r) ℝ | W.PosSemidef} := by
  let L (x : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun W ↦ x ⬝ᵥ (W *ᵥ x)
      map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]; rfl }
  have heq : {W : Matrix (Fin r) (Fin r) ℝ | W.PosSemidef} =
      {W : Matrix (Fin r) (Fin r) ℝ | IsSelfAdjoint W} ∩
        ⋂ x : Fin r → ℝ, (L x) ⁻¹' Set.Ici (0 : ℝ) := by
    ext W; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ici, L,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSelfAdjoint]
    simp [star_trivial]
  rw [heq]
  exact (isClosed_isSelfAdjoint_mat r).inter
    (isClosed_iInter fun x ↦ isClosed_Ici.preimage (L x).continuous_of_finiteDimensional)

/-- Completeness of `selfAdjoint (Matrix (Fin r) (Fin r) ℝ)` in the Frobenius topology. -/
theorem completeSpace_selfAdjoint_mat (r : ℕ) :
    CompleteSpace (selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) :=
  (isClosed_isSelfAdjoint_mat r).completeSpace_coe

private lemma frobenius_norm_sq_eq_trace_transpose_mul_self {a b : Type*} [Fintype a] [Fintype b]
    (H : Matrix a b ℝ) : ‖H‖ ^ 2 = (Hᵀ * H).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

private lemma posSemidef_trace_nonneg {a : Type*} [Fintype a] {M : Matrix a a ℝ}
    (hM : M.PosSemidef) : 0 ≤ M.trace := by
  classical
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa [dotProduct, mulVec, Pi.single_apply] using
    (posSemidef_iff_dotProduct_mulVec.mp hM).2 (Pi.single i (1 : ℝ))

private lemma inner_transpose_mul_self_ge {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    {W : Matrix b b ℝ} {c : ℝ} (hc : (W - c • (1 : Matrix b b ℝ)).PosSemidef)
    (H : Matrix a b ℝ) : c * ‖H‖ ^ 2 ≤ ⟪Hᵀ * H, W⟫_ℝ := by
  have htr : ⟪Hᵀ * H, W - c • (1 : Matrix b b ℝ)⟫_ℝ =
      (H * (W - c • (1 : Matrix b b ℝ)) * Hᵀ).trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm Hᵀ, Matrix.mul_assoc]
  have hpsd : (H * (W - c • (1 : Matrix b b ℝ)) * Hᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hc.mul_mul_conjTranspose_same H
  have h0 : 0 ≤ ⟪Hᵀ * H, W - c • (1 : Matrix b b ℝ)⟫_ℝ := htr ▸ posSemidef_trace_nonneg hpsd
  have h1 : ⟪Hᵀ * H, c • (1 : Matrix b b ℝ)⟫_ℝ = c * ‖H‖ ^ 2 := by
    rw [mat_inner_smul_right, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, Matrix.mul_one,
      frobenius_norm_sq_eq_trace_transpose_mul_self]
  rw [mat_inner_sub_right] at h0; linarith

private lemma strongConvexOn_const_add_linear {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {S : Set H} {μ : ℝ} {f : H → ℝ} (hf : StrongConvexOn S μ f)
    (c : ℝ) (ℓ : H →ₗ[ℝ] ℝ) : StrongConvexOn S μ (fun x ↦ c + ℓ x + f x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hlin : c + ℓ (a • x + b • y) = a * (c + ℓ x) + b * (c + ℓ y) := by
    rw [ℓ.map_add, ℓ.map_smul, ℓ.map_smul, smul_eq_mul, smul_eq_mul]; linear_combination -c * hab
  have hsc := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hsc ⊢; linarith

private lemma strongConvexOn_congr {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : Set H} {μ : ℝ} {f g : H → ℝ} (hf : StrongConvexOn S μ f)
    (hfg : ∀ x ∈ S, f x = g x) : StrongConvexOn S μ g := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [← hfg x hx, ← hfg y hy, ← hfg (a • x + b • y) (hf.1 hx hy ha hb hab)]
  exact hf.2 hx hy ha hb hab

private lemma frobenius_inner_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Matrix ι ι ℝ) (d b : ι → ℝ) :
    ⟪V * diagonal d * Vᵀ, U * diagonal b * Uᵀ⟫_ℝ =
      ∑ i : ι, ∑ j : ι, d i * b j * ((Vᵀ * U) i j) ^ 2 := by
  let M := Vᵀ * U
  have htr : ((V * diagonal d * Vᵀ)ᵀ * (U * diagonal b * Uᵀ)).trace =
      (diagonal d * (M * diagonal b * Mᵀ)).trace := by
    rw [show (V * diagonal d * Vᵀ)ᵀ * (U * diagonal b * Uᵀ) =
        V * (diagonal d * M * diagonal b * Uᵀ) by
      simp [M, transpose_mul, diagonal_transpose, Matrix.mul_assoc], trace_mul_comm]
    simp [M, transpose_mul, Matrix.mul_assoc]
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial, htr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_diagonal, transpose_apply]; ring

/-! ### Section 1: Exact Spectral $W$-Update (`manuscript.tex:1010, 1027-1028, 1134-1135`) -/

/-- Exact spectral $W$-update $V \mathrm{diag}(\rho'(\lambda(X))) V^\top$ for a real symmetric
matrix $X = V \mathrm{diag}(\lambda(X)) V^\top$. -/
noncomputable def wUpdateMatrix {r : ℕ} (ρ : ℝ → ℝ) (X : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  @dite _ X.IsHermitian (Classical.propDecidable _)
    (fun hX ↦ orderedEigvecs hX *
      diagonal (fun i ↦ derivWithin ρ (Ici 0) (orderedEigval hX i)) * (orderedEigvecs hX)ᵀ)
    (fun _ ↦ 0)

/-- Evaluation of `wUpdateMatrix` on a real symmetric matrix. -/
theorem wUpdateMatrix_of_isHermitian {r : ℕ} (ρ : ℝ → ℝ) {X : Matrix (Fin r) (Fin r) ℝ}
    (hX : X.IsHermitian) :
    wUpdateMatrix ρ X =
      orderedEigvecs hX * diagonal (fun i ↦ derivWithin ρ (Ici 0) (orderedEigval hX i)) *
        (orderedEigvecs hX)ᵀ :=
  dite_eq_left hX

/-- `wUpdateMatrix ρ X` vanishes when `X` is not symmetric. -/
theorem wUpdateMatrix_of_not_isHermitian {r : ℕ} (ρ : ℝ → ℝ) {X : Matrix (Fin r) (Fin r) ℝ}
    (hX : ¬ X.IsHermitian) : wUpdateMatrix ρ X = 0 :=
  dite_eq_right hX

/-- `wUpdateMatrix ρ X` is always real symmetric (`IsHermitian`). -/
theorem wUpdateMatrix_isHermitian {r : ℕ} (ρ : ℝ → ℝ) (X : Matrix (Fin r) (Fin r) ℝ) :
    (wUpdateMatrix ρ X).IsHermitian := by
  by_cases hX : X.IsHermitian
  · rw [wUpdateMatrix_of_isHermitian ρ hX]
    exact isHermitian_mul_mul_transpose (isHermitian_diagonal _)
  · rw [wUpdateMatrix_of_not_isHermitian ρ hX]; exact isHermitian_zero

private lemma derivWithin_antitone_of_diff {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hdiff : IsDiffConcaveRegularizer ρ) {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₂) :
    derivWithin ρ (Ici 0) x₂ ≤ derivWithin ρ (Ici 0) x₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 : derivWithin ρ (Ici 0) x₁ ∈ concaveSubdiffIci ρ x₁ :=
      (mem_regSubdiff_iff.mp (by rw [regSubdiff_eq_singleton_derivWithin hρ hdiff hx₁]; rfl)).1
    have h2 : derivWithin ρ (Ici 0) x₂ ∈ concaveSubdiffIci ρ x₂ :=
      (mem_regSubdiff_iff.mp
        (by rw [regSubdiff_eq_singleton_derivWithin hρ hdiff (hx₁.trans hlt.le)]; rfl)).1
    have hs := subgradient_le_slope_and_slope_le hx₁ hlt h1 h2
    exact hs.1.trans hs.2

/-- Spectral superdifferential membership, box feasibility, and eigenvalue bounds for
`wUpdateMatrix ρ X` under Assumptions 1 and 3 (`IsConcaveRegularizer` and
`IsDiffConcaveRegularizer`). -/
theorem wUpdateMatrix_mem_spectralSuperdiff {r : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    {X : Matrix (Fin r) (Fin r) ℝ} (hX : X.PosSemidef) {M : ℝ} (hM : X.trace ≤ M) :
    let W' := wUpdateMatrix ρ X
    W' ∈ spectralSuperdiff ρ X ∧ IsBoxPSD (regKappa ρ) W' ∧
      HasEigenvaluesIn (Icc (derivWithin ρ (Ici 0) M) (regKappa ρ)) W' := by
  dsimp only
  let hXh := hX.isHermitian; let V := orderedEigvecs hXh; let lam := orderedEigval hXh
  let y : Fin r → ℝ := fun i ↦ derivWithin ρ (Ici 0) (lam i)
  have hV : Vᵀ * V = 1 := orderedEigvecs_transpose_mul_self hXh
  have hW' : wUpdateMatrix ρ X = V * diagonal y * Vᵀ := wUpdateMatrix_of_isHermitian ρ hXh
  have hlam : ∀ i : Fin r, 0 ≤ lam i := fun i ↦ by
    dsimp [lam]; rw [orderedEigval_def]; exact hX.eigenvalues₀_nonneg _
  have hy : ∀ i : Fin r, y i ∈ regSubdiff ρ (lam i) := fun i ↦ by
    rw [regSubdiff_eq_singleton_derivWithin hρ hdiff (hlam i)]; rfl
  have hsup : wUpdateMatrix ρ X ∈ spectralSuperdiff ρ X :=
    mem_spectralSuperdiff_iff.mpr ⟨V, lam, y, hV, hlam, spectral_decomp_orderedEigvecs hXh, hy, hW'⟩
  have hmono := (isConcaveRegularizer_iff.mp hρ).2.2.1
  have hbox : IsBoxPSD (regKappa ρ) (wUpdateMatrix ρ X) := by
    rw [hW', isBoxPSD_conj_iff hV, isBoxPSD_diagonal_iff]
    exact fun i ↦ ⟨nonneg_of_mem_concaveSubdiffIci hmono (mem_regSubdiff_iff.mp (hy i)).1,
      (mem_regSubdiff_iff.mp (hy i)).2⟩
  have heig :
      HasEigenvaluesIn (Icc (derivWithin ρ (Ici 0) M) (regKappa ρ)) (wUpdateMatrix ρ X) := by
    rw [hW', hasEigenvaluesIn_conj_iff hV, hasEigenvaluesIn_diagonal_iff]
    intro i
    have hsum_lam : ∑ j : Fin r, lam j = X.trace := by
      rw [trace_eq_sum_eigenvalues₀ hXh]; dsimp [lam]; simp_rw [orderedEigval_def]
      exact (finCongr (Fintype.card_fin r)).symm.sum_comp fun k ↦ hXh.eigenvalues₀ k
    have hlam_le : lam i ≤ M :=
      (Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i)).trans (hsum_lam ▸ hM)
    exact ⟨derivWithin_antitone_of_diff hρ hdiff (hlam i) hlam_le,
      (mem_regSubdiff_iff.mp (hy i)).2⟩
  exact ⟨hsup, hbox, heig⟩

/-- Global minimization of $W \mapsto \langle X, W \rangle + G(W)$ over
$\{W : 0 \preceq W \preceq \kappa I \text{ and } \lambda(W) \subseteq J\}$ by
`wUpdateMatrix ρ X` under Assumptions 1 and 3. -/
theorem wUpdateMatrix_isMinOn_obj {r : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    {X : Matrix (Fin r) (Fin r) ℝ} (hX : X.PosSemidef) :
    IsMinOn (fun W ↦ ⟪X, W⟫_ℝ + spectralSum (dualPenaltyScalar ρ) W)
      {W | IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W}
      (wUpdateMatrix ρ X) := by
  intro W ⟨_, hW_dom⟩
  let hXh := hX.isHermitian; let V := orderedEigvecs hXh; let lam := orderedEigval hXh
  let y : Fin r → ℝ := fun i ↦ derivWithin ρ (Ici 0) (lam i)
  have hV : Vᵀ * V = 1 := orderedEigvecs_transpose_mul_self hXh
  have hW' : wUpdateMatrix ρ X = V * diagonal y * Vᵀ := wUpdateMatrix_of_isHermitian ρ hXh
  have hlam : ∀ i : Fin r, 0 ≤ lam i := fun i ↦ by
    dsimp [lam]; rw [orderedEigval_def]; exact hX.eigenvalues₀_nonneg _
  have hy : ∀ i : Fin r, y i ∈ regSubdiff ρ (lam i) := fun i ↦ by
    rw [regSubdiff_eq_singleton_derivWithin hρ hdiff (hlam i)]; rfl
  have hsub : (-X) ∈ spectralConvexSubdiff (regInvSlopeDom ρ) (dualPenaltyScalar ρ)
      (wUpdateMatrix ρ X) := by
    have hneg_diag : diagonal (-lam) = -diagonal lam := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    refine mem_spectralConvexSubdiff_iff.mpr ⟨V, y, -lam, hV, fun i ↦
        (mem_regInvSlopeBarDom_iff.mp (mem_regInvSlopeBarDom_of_mem_regSubdiff (hy i))).1,
      hW', fun i ↦ ?_, by rw [hneg_diag, Matrix.mul_neg, Matrix.neg_mul,
        ← spectral_decomp_orderedEigvecs hXh]⟩
    have hy_dom := (mem_regInvSlopeBarDom_iff.mp (mem_regInvSlopeBarDom_of_mem_regSubdiff (hy i))).1
    rw [convexSubdiffOn_dualPenaltyScalar_eq hρ hy_dom]
    exact ⟨lam i, hlam i, (mem_regSubdiff_iff.mp (hy i)).1, rfl⟩
  have hineq := mem_spectralConvexSubdiff_imp_subgrad hsub hW_dom
  rw [inner_neg_left, mat_inner_sub_right] at hineq
  change ⟪X, wUpdateMatrix ρ X⟫_ℝ + spectralSum (dualPenaltyScalar ρ) (wUpdateMatrix ρ X) ≤
    ⟪X, W⟫_ℝ + spectralSum (dualPenaltyScalar ρ) W
  linarith

/-- Under Assumptions 1--3 (`IsConcaveRegularizer`, `IsStrictConcaveRegularizer`,
`IsDiffConcaveRegularizer`), $\rho'(M) > 0$ and $\rho'(M) > \beta$ for all $M \ge 0$. -/
theorem derivWithin_pos_and_gt_regBeta_of_strict {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    {M : ℝ} (hM : 0 ≤ M) :
    0 < derivWithin ρ (Ici 0) M ∧ regBeta ρ < derivWithin ρ (Ici 0) M := by
  have hmem : derivWithin ρ (Ici 0) M ∈ regSubdiff ρ M := by
    rw [regSubdiff_eq_singleton_derivWithin hρ hdiff hM]; rfl
  have hconc := (mem_regSubdiff_iff.mp hmem).1
  have hnn : 0 ≤ derivWithin ρ (Ici 0) M :=
    nonneg_of_mem_concaveSubdiffIci (isConcaveRegularizer_iff.mp hρ).2.2.1 hconc
  have hne : derivWithin ρ (Ici 0) M ≠ 0 := fun h0 ↦
    (strictMonoOn_of_isStrictConcaveRegularizer hρ hstrict).2 M hM (h0 ▸ hconc)
  have hdom : derivWithin ρ (Ici 0) M ∈ regInvSlopeDom ρ :=
    (mem_regInvSlopeBarDom_iff.mp (mem_regInvSlopeBarDom_of_mem_regSubdiff hmem)).1
  rw [(isOpen_regInvSlopeDom_of_strict hρ hstrict).1, mem_Ioi] at hdom
  exact ⟨lt_of_le_of_ne hnn hne.symm, hdom⟩

/-- Complete characterization of the exact spectral $W$-update (`manuscript.tex:1010, 1027-1028,
1134-1135`): superdifferential membership, box feasibility, eigenvalue interval bounds, global
minimization over $\bar{J}$, strict positivity $\rho'(M) > \max(0, \beta)$, and $(\mu_g / 2)$
sufficient decrease under strong convexity of $g$. -/
theorem wUpdateMatrix_isMinOn {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β : ℝ}
    {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) (hstrict : IsStrictConcaveRegularizer ρ)
    (hdiff : IsDiffConcaveRegularizer ρ) {P_m : Matrix (Fin m) (Fin r) ℝ}
    {P_n : Matrix (Fin n) (Fin r) ℝ} {M w_min μ_g : ℝ}
    (hM : ‖P_m‖ ^ 2 + ‖P_n‖ ^ 2 ≤ M)
    (hw_lo : regBeta ρ < w_min) (hw_M : w_min ≤ derivWithin ρ (Ici 0) M)
    (_hμ_g : 0 < μ_g) (hsc_g : StrongConvexOn (Icc w_min (regKappa ρ)) μ_g (dualPenaltyScalar ρ))
    (W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ))
    (hW : HasEigenvaluesIn (Icc w_min (regKappa ρ)) W.1) :
    let X := P_mᵀ * P_m + P_nᵀ * P_n
    let W' := wUpdateMatrix ρ X
    W' ∈ spectralSuperdiff ρ X ∧
      IsBoxPSD (regKappa ρ) W' ∧
      HasEigenvaluesIn (Icc (derivWithin ρ (Ici 0) M) (regKappa ρ)) W' ∧
      IsMinOn (fun U ↦ ⟪X, U⟫_ℝ + spectralSum (dualPenaltyScalar ρ) U)
        {U | IsBoxPSD (regKappa ρ) U ∧ HasEigenvaluesIn (regInvSlopeDom ρ) U} W' ∧
      (0 < derivWithin ρ (Ici 0) M ∧ regBeta ρ < derivWithin ρ (Ici 0) M) ∧
      (μ_g / 2) * ‖W' - W.1‖ ^ 2 ≤
        rectNoiseObj (dualPenaltyScalar ρ) A b β P_m P_n W.1 -
          rectNoiseObj (dualPenaltyScalar ρ) A b β P_m P_n W' := by
  dsimp only
  set X := P_mᵀ * P_m + P_nᵀ * P_n
  set W' := wUpdateMatrix ρ X
  have hX_psd : X.PosSemidef := by
    have h1 : (P_mᵀ * P_m).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self P_m
    have h2 : (P_nᵀ * P_n).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self P_n
    exact h1.add h2
  have hX_tr : X.trace ≤ M := by
    rw [show X = P_mᵀ * P_m + P_nᵀ * P_n from rfl, trace_add,
      ← frobenius_norm_sq_eq_trace_transpose_mul_self P_m,
      ← frobenius_norm_sq_eq_trace_transpose_mul_self P_n]
    exact hM
  have hM0 : 0 ≤ M := (add_nonneg (sq_nonneg ‖P_m‖) (sq_nonneg ‖P_n‖)).trans hM
  obtain ⟨hsup, hbox, heig⟩ := wUpdateMatrix_mem_spectralSuperdiff hρ hdiff hX_psd hX_tr
  have hmin := wUpdateMatrix_isMinOn_obj hρ hdiff hX_psd
  have hpos := derivWithin_pos_and_gt_regBeta_of_strict hρ hstrict hdiff hM0
  let W'_sa : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) :=
    ⟨W', (wUpdateMatrix_isHermitian ρ X).isSelfAdjoint⟩
  have hW'_eig : HasEigenvaluesIn (Icc w_min (regKappa ρ)) W'_sa.1 := by
    rcases hasEigenvaluesIn_iff.mp heig with ⟨hWh, hm⟩
    exact hasEigenvaluesIn_iff.mpr ⟨hWh, fun i ↦ ⟨hw_M.trans (hm i).1, (hm i).2⟩⟩
  have hsc_full : StrongConvexOn
      {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | HasEigenvaluesIn (Icc w_min (regKappa ρ)) U.1}
      μ_g (fun U ↦ rectNoiseObj (dualPenaltyScalar ρ) A b β P_m P_n U.1) := by
    let ℓ : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun U ↦ ⟪X, U.1⟫_ℝ
        map_add' := fun U V ↦ by
          simpa [AddSubgroup.coe_add] using (by rw [real_inner_comm, mat_inner_add_left,
            real_inner_comm, real_inner_comm V.1] : ⟪X, U.1 + V.1⟫_ℝ = ⟪X, U.1⟫_ℝ + ⟪X, V.1⟫_ℝ)
        map_smul' := fun c U ↦ by
          change ⟪X, c • U.1⟫_ℝ = c * ⟪X, U.1⟫_ℝ; exact mat_inner_smul_right c X U.1 }
    have hadd := strongConvexOn_const_add_linear (strongConvexOn_spectralSum hsc_g)
      ((β / 2) * ‖A (P_m * P_nᵀ) - b‖ ^ 2) ℓ
    exact strongConvexOn_congr hadd fun U _ ↦ by dsimp [ℓ]; rw [rectNoiseObj_def]; ring
  have hmin_sa : ∀ U ∈ {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) |
      HasEigenvaluesIn (Icc w_min (regKappa ρ)) U.1},
      rectNoiseObj (dualPenaltyScalar ρ) A b β P_m P_n W'_sa.1 ≤
        rectNoiseObj (dualPenaltyScalar ρ) A b β P_m P_n U.1 := by
    intro U hU
    have hw0 : 0 ≤ w_min := (regBeta_nonneg hρ).trans hw_lo.le
    have hU_box : IsBoxPSD (regKappa ρ) U.1 := by
      rw [isBoxPSD_iff_hasEigenvaluesIn_Icc]
      rcases hasEigenvaluesIn_iff.mp hU with ⟨hUh, hm⟩
      exact hasEigenvaluesIn_iff.mpr ⟨hUh, fun i ↦ ⟨hw0.trans (hm i).1, (hm i).2⟩⟩
    have hU_dom : HasEigenvaluesIn (regInvSlopeDom ρ) U.1 := by
      rcases hasEigenvaluesIn_iff.mp hU with ⟨hUh, hm⟩
      exact hasEigenvaluesIn_iff.mpr ⟨hUh, fun i ↦
        Ioi_regBeta_subset_regInvSlopeDom hρ (hw_lo.trans_le (hm i).1)⟩
    have hle := hmin ⟨hU_box, hU_dom⟩
    change ⟪X, W'_sa.1⟫_ℝ + spectralSum (dualPenaltyScalar ρ) W'_sa.1 ≤
      ⟪X, U.1⟫_ℝ + spectralSum (dualPenaltyScalar ρ) U.1 at hle
    rw [rectNoiseObj_def, rectNoiseObj_def]; linarith
  have hdec := Optimization.strongConvexOn_sub_ge_half_norm_sq hsc_full hW hW'_eig hmin_sa
  exact ⟨hsup, hbox, heig, hmin, hpos, hdec⟩

/-! ### Section 2: Box Domain, Coercivity, and Composite Limiting-Subdiff Cancellation -/

/-- Feasible product domain $\mathbb{R}^{m \times r} \times \mathbb{R}^{n \times r} \times
\{W \in \mathcal{S}^r : 0 \preceq W \preceq \kappa I\}$ for the noisy rectangular low-rank
problem `\label{eqn:rectnoise}`. -/
def rectNoiseBoxSet (m n r : ℕ) (κ : ℝ) :
    Set (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) :=
  Set.univ ×ˢ Set.univ ×ˢ {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | IsBoxPSD κ W.1}

/-- Definitional unfolding of `rectNoiseBoxSet`. -/
theorem rectNoiseBoxSet_def (m n r : ℕ) (κ : ℝ) :
    rectNoiseBoxSet m n r κ =
      Set.univ ×ˢ Set.univ ×ˢ {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | IsBoxPSD κ W.1} := by
  rfl

/-- Membership characterization for `rectNoiseBoxSet`. -/
@[simp]
theorem mem_rectNoiseBoxSet_iff {m n r : ℕ} {κ : ℝ}
    {q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ)} :
    q ∈ rectNoiseBoxSet m n r κ ↔ IsBoxPSD κ q.2.2.1 := by
  simp [rectNoiseBoxSet]

/-- Closedness of `rectNoiseBoxSet m n r κ`. -/
theorem isClosed_rectNoiseBoxSet (m n r : ℕ) (κ : ℝ) : IsClosed (rectNoiseBoxSet m n r κ) := by
  have hW : IsClosed {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | IsBoxPSD κ W.1} := by
    have heq : {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | IsBoxPSD κ W.1} =
        Subtype.val ⁻¹' ({M : Matrix (Fin r) (Fin r) ℝ | M.PosSemidef} ∩
          (fun M : Matrix (Fin r) (Fin r) ℝ ↦ κ • 1 - M) ⁻¹'
            {M : Matrix (Fin r) (Fin r) ℝ | M.PosSemidef}) := by
      ext W; simp [isBoxPSD_iff]
    rw [heq]
    exact ((isClosed_posSemidef_mat r).inter
      ((isClosed_posSemidef_mat r).preimage (continuous_const.sub continuous_id))).preimage
      continuous_subtype_val
  exact isClosed_univ.prod (isClosed_univ.prod hW)

/-- Extended-real composite objective `Φ(P_m, P_n, W) = F(P_m, P_n, W) + ι_{K_box}(W)` for
noisy rectangular rank minimization (`manuscript.tex:945-951`). -/
noncomputable def rectNoiseCompositeObj {m n r : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (ρ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ → E) (b : E) (β : ℝ) :
    Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) → EReal :=
  fun q ↦ (rectNoiseObj (dualPenaltyScalar ρ) A b β q.1 q.2.1 q.2.2.1 : EReal) +
    VariationalAnalysis.charIndicator (rectNoiseBoxSet m n r (regKappa ρ)) q

/-- Definitional unfolding of `rectNoiseCompositeObj`. -/
theorem rectNoiseCompositeObj_def {m n r : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (ρ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ → E) (b : E) (β : ℝ)
    (q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) :
    rectNoiseCompositeObj ρ A b β q =
      (rectNoiseObj (dualPenaltyScalar ρ) A b β q.1 q.2.1 q.2.2.1 : EReal) +
        VariationalAnalysis.charIndicator (rectNoiseBoxSet m n r (regKappa ρ)) q := by
  rfl

/-- Loewner interval characterization of `HasEigenvaluesIn (Icc a b) W`. -/
theorem hasEigenvaluesIn_Icc_iff_posSemidef {r : ℕ} {a b : ℝ} {W : Matrix (Fin r) (Fin r) ℝ} :
    HasEigenvaluesIn (Icc a b) W ↔
      (W - a • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef ∧
        (b • (1 : Matrix (Fin r) (Fin r) ℝ) - W).PosSemidef := by
  have hdiag_sub (f₁ f₂ : Fin r → ℝ) :
      diagonal (fun j ↦ f₁ j - f₂ j) = diagonal f₁ - diagonal f₂ := by
    ext p q; by_cases hpq : p = q <;> simp [hpq]
  have hdiag_const (c : ℝ) :
      diagonal (fun _ : Fin r ↦ c) = c • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext p q; by_cases hpq : p = q <;> simp [hpq]
  refine ⟨fun hW ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · rcases hasEigenvaluesIn_iff.mp hW with ⟨hWh, hm⟩
    let V := orderedEigvecs hWh; let lam := orderedEigval hWh
    have hV : Vᵀ * V = 1 := orderedEigvecs_transpose_mul_self hWh
    have hVV : V * Vᵀ = 1 := orderedEigvecs_mul_transpose_self hWh
    have hlam_mem : ∀ i : Fin r, lam i ∈ Icc a b := fun i ↦ by
      dsimp [lam]; rw [orderedEigval_def]; exact hm _
    have hconj (f : ℝ → ℝ) (hf : ∀ i : Fin r, 0 ≤ f (lam i)) :
        (V * diagonal (fun i ↦ f (lam i)) * Vᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_diagonal_iff.mpr hf).mul_mul_conjTranspose_same V
    have h1 : W - a • (1 : Matrix (Fin r) (Fin r) ℝ) =
        V * diagonal (fun i ↦ lam i - a) * Vᵀ := by
      rw [hdiag_sub, Matrix.mul_sub, Matrix.sub_mul, ← spectral_decomp_orderedEigvecs hWh]
      congr 1; rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
    have h2 : b • (1 : Matrix (Fin r) (Fin r) ℝ) - W =
        V * diagonal (fun i ↦ b - lam i) * Vᵀ := by
      rw [hdiag_sub, Matrix.mul_sub, Matrix.sub_mul, ← spectral_decomp_orderedEigvecs hWh]
      congr 1; rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
    rw [h1, h2]
    exact ⟨hconj (· - a) fun i ↦ sub_nonneg.mpr (hlam_mem i).1,
      hconj (b - ·) fun i ↦ sub_nonneg.mpr (hlam_mem i).2⟩
  · have hWh : W.IsHermitian := by
      have h := ha.isHermitian
      rw [isHermitian_iff_isSymm] at h ⊢
      simpa [IsSymm, sub_eq_add_neg, Matrix.transpose_add, Matrix.transpose_smul] using
        congrArg (· + a • (1 : Matrix (Fin r) (Fin r) ℝ)) h.eq
    refine hasEigenvaluesIn_iff.mpr ⟨hWh, fun k ↦ ?_⟩
    let i := Fin.cast (Fintype.card_fin r) k
    let V := orderedEigvecs hWh; let lam := orderedEigval hWh
    have hV : Vᵀ * V = 1 := orderedEigvecs_transpose_mul_self hWh
    have hlam_i : lam i = hWh.eigenvalues₀ k := by
      dsimp [lam, i]; rw [orderedEigval_def]; simp
    have hdiag_lam : diagonal lam = Vᵀ * W * V := by
      calc diagonal lam = (Vᵀ * V) * diagonal lam * (Vᵀ * V) := by
            rw [hV, Matrix.one_mul, Matrix.mul_one]
        _ = Vᵀ * (V * diagonal lam * Vᵀ) * V := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * W * V := by rw [← spectral_decomp_orderedEigvecs hWh]
    have hdiag_a : diagonal (fun j ↦ lam j - a) = Vᵀ * (W - a • 1) * V := by
      rw [hdiag_sub, hdiag_lam, hdiag_const, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc Vᵀ, hV]
    have hdiag_b : diagonal (fun j ↦ b - lam j) = Vᵀ * (b • 1 - W) * V := by
      rw [hdiag_sub, hdiag_lam, hdiag_const, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc Vᵀ, hV]
    have hpa : (diagonal (fun j ↦ lam j - a)).PosSemidef := by
      rw [hdiag_a]
      simpa [conjTranspose_eq_transpose_of_trivial] using ha.conjTranspose_mul_mul_same V
    have hpb : (diagonal (fun j ↦ b - lam j)).PosSemidef := by
      rw [hdiag_b]
      simpa [conjTranspose_eq_transpose_of_trivial] using hb.conjTranspose_mul_mul_same V
    rw [← hlam_i]
    exact ⟨sub_nonneg.mp ((posSemidef_diagonal_iff.mp hpa) i),
      sub_nonneg.mp ((posSemidef_diagonal_iff.mp hpb) i)⟩

/-- Frobenius norm bound `‖W‖ ≤ √r * max |a| |b|` for Hermitian matrices whose eigenvalues lie
in `[a, b]`. -/
theorem norm_le_of_hasEigenvaluesIn_Icc {r : ℕ} {a b : ℝ} {W : Matrix (Fin r) (Fin r) ℝ}
    (hW : HasEigenvaluesIn (Icc a b) W) : ‖W‖ ≤ Real.sqrt r * max |a| |b| := by
  rcases hasEigenvaluesIn_iff.mp hW with ⟨hWh, hm⟩
  have hsq : ‖W‖ ^ 2 ≤ (Real.sqrt r * max |a| |b|) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_eigenvalues₀_sq hWh, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    calc ∑ i : Fin (Fintype.card (Fin r)), (hWh.eigenvalues₀ i) ^ 2
        ≤ ∑ _i : Fin (Fintype.card (Fin r)), (max |a| |b|) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs (hWh.eigenvalues₀ i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
            ⟨by linarith [(hm i).1, neg_le_abs a, le_max_left |a| |b|],
             (hm i).2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩) 2
      _ = r * (max |a| |b|) ^ 2 := by simp [Fintype.card_fin]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg r) (le_max_of_le_left (abs_nonneg a)))

/-- Closedness of `{W : selfAdjoint | HasEigenvaluesIn (Icc a b) W.1}` in the Frobenius
topology. -/
theorem isClosed_hasEigenvaluesIn_Icc_selfAdjoint (r : ℕ) (a b : ℝ) :
    IsClosed {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | HasEigenvaluesIn (Icc a b) W.1} := by
  have heq : {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | HasEigenvaluesIn (Icc a b) W.1} =
      Subtype.val ⁻¹' ((fun W : Matrix (Fin r) (Fin r) ℝ ↦ W - a • 1) ⁻¹'
        {W | W.PosSemidef} ∩ (fun W : Matrix (Fin r) (Fin r) ℝ ↦ b • 1 - W) ⁻¹'
          {W | W.PosSemidef}) := by
    ext W; exact hasEigenvaluesIn_Icc_iff_posSemidef
  rw [heq]
  exact (((isClosed_posSemidef_mat r).preimage (continuous_id.sub continuous_const)).inter
    ((isClosed_posSemidef_mat r).preimage (continuous_const.sub continuous_id))).preimage
    continuous_subtype_val

/-- Compactness of `closedBall 0 M_mat ×ˢ closedBall 0 M_mat ×ˢ {W | λ(W) ⊆ [a, b]}` in the
Frobenius product topology. -/
theorem isCompact_rectNoiseBoxProd (m n r : ℕ) (M_mat a b : ℝ) :
    IsCompact (Metric.closedBall (0 : Matrix (Fin m) (Fin r) ℝ) M_mat ×ˢ
      Metric.closedBall (0 : Matrix (Fin n) (Fin r) ℝ) M_mat ×ˢ
      {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | HasEigenvaluesIn (Icc a b) W.1}) := by
  have hm : ProperSpace (Matrix (Fin m) (Fin r) ℝ) := FiniteDimensional.proper ℝ _
  have hn : ProperSpace (Matrix (Fin n) (Fin r) ℝ) := FiniteDimensional.proper ℝ _
  have hw : ProperSpace (Matrix (Fin r) (Fin r) ℝ) := FiniteDimensional.proper ℝ _
  let SW := {W : Matrix (Fin r) (Fin r) ℝ | IsSelfAdjoint W ∧ HasEigenvaluesIn (Icc a b) W}
  have hSW_closed : IsClosed SW := by
    have heq : SW = {W : Matrix (Fin r) (Fin r) ℝ | IsSelfAdjoint W} ∩
        ((fun W ↦ W - a • 1) ⁻¹' {W | W.PosSemidef} ∩
          (fun W ↦ b • 1 - W) ⁻¹' {W | W.PosSemidef}) := by
      ext W; exact and_congr_right fun _ ↦ hasEigenvaluesIn_Icc_iff_posSemidef
    rw [heq]
    exact (isClosed_isSelfAdjoint_mat r).inter
      (((isClosed_posSemidef_mat r).preimage (continuous_id.sub continuous_const)).inter
        ((isClosed_posSemidef_mat r).preimage (continuous_const.sub continuous_id)))
  have hSW_sub :
      SW ⊆ Metric.closedBall (0 : Matrix (Fin r) (Fin r) ℝ) (Real.sqrt r * max |a| |b|) :=
    fun W hW ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_hasEigenvaluesIn_Icc hW.2
  have hSW_comp : IsCompact SW :=
    (isCompact_closedBall (0 : Matrix (Fin r) (Fin r) ℝ) _).of_isClosed_subset hSW_closed hSW_sub
  have hKW_comp : IsCompact {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) |
      HasEigenvaluesIn (Icc a b) W.1} := by
    have hpre : {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | HasEigenvaluesIn (Icc a b) W.1} =
        Subtype.val ⁻¹' SW := by
      ext W; exact ⟨fun h ↦ ⟨W.2, h⟩, fun h ↦ h.2⟩
    rw [hpre]
    exact (Topology.IsClosedEmbedding.subtypeVal (isClosed_isSelfAdjoint_mat r)).isCompact_preimage
      hSW_comp
  exact (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod hKW_comp)

/-- Lower bound `w_min * (‖P_m‖^2 + ‖P_n‖^2) ≤ rectNoiseObj` when `0 ≤ β` and eigenvalues of
`W` lie in `[w_min, κ]`. -/
theorem rectNoiseObj_ge_norm_sq {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β w_min : ℝ} (hβ : 0 ≤ β)
    (hw_lo : regBeta ρ < w_min) (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : HasEigenvaluesIn (Icc w_min (regKappa ρ)) W) :
    w_min * (‖P_m‖ ^ 2 + ‖P_n‖ ^ 2) ≤
      rectNoiseObj (dualPenaltyScalar ρ) A b β P_m P_n W := by
  rcases hasEigenvaluesIn_Icc_iff_posSemidef.mp hW with ⟨hw_psd, _⟩
  have hm := inner_transpose_mul_self_ge hw_psd P_m
  have hn := inner_transpose_mul_self_ge hw_psd P_n
  rcases hasEigenvaluesIn_iff.mp hW with ⟨hWh, hmem⟩
  have hg_nn : 0 ≤ spectralSum (dualPenaltyScalar ρ) W := by
    rw [spectralSum_of_isHermitian _ hWh]
    exact Finset.sum_nonneg fun i _ ↦
      dualPenaltyScalar_nonneg hρ (Ioi_regBeta_subset_regInvSlopeDom hρ (hw_lo.trans_le (hmem i).1))
  have hloss : 0 ≤ (β / 2) * ‖A (P_m * P_nᵀ) - b‖ ^ 2 := by positivity
  rw [rectNoiseObj_def, mat_inner_add_left]
  linarith

/-- Spectral coercivity at `W = wUpdateMatrix ρ (P_mᵀ * P_m + P_nᵀ * P_n)` under Assumption 1
and Assumption 3: `rectNoiseObj` dominates `∑ i, ρ (lam_i(X))` and hence `ρ((‖P_m‖^2 +
‖P_n‖^2) / r)` when `0 < r`. -/
theorem rectNoiseObj_wUpdate_ge_spectralSum_reg {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hdiff : IsDiffConcaveRegularizer ρ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    {β : ℝ} (hβ : 0 ≤ β) (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ) :
    let X := P_mᵀ * P_m + P_nᵀ * P_n
    spectralSum ρ X ≤ rectNoiseObj (dualPenaltyScalar ρ) A b β P_m P_n (wUpdateMatrix ρ X) ∧
      (0 < r → ρ ((‖P_m‖ ^ 2 + ‖P_n‖ ^ 2) / r) ≤
        rectNoiseObj (dualPenaltyScalar ρ) A b β P_m P_n (wUpdateMatrix ρ X)) := by
  dsimp only
  set X := P_mᵀ * P_m + P_nᵀ * P_n
  have hX_psd : X.PosSemidef := by
    have h1 : (P_mᵀ * P_m).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self P_m
    have h2 : (P_nᵀ * P_n).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self P_n
    exact h1.add h2
  let hXh := hX_psd.isHermitian; let V := orderedEigvecs hXh; let lam := orderedEigval hXh
  let y : Fin r → ℝ := fun i ↦ derivWithin ρ (Ici 0) (lam i)
  have hV : Vᵀ * V = 1 := orderedEigvecs_transpose_mul_self hXh
  have hW' : wUpdateMatrix ρ X = V * diagonal y * Vᵀ := wUpdateMatrix_of_isHermitian ρ hXh
  have hlam : ∀ i : Fin r, 0 ≤ lam i := fun i ↦ by
    dsimp [lam]; rw [orderedEigval_def]; exact hX_psd.eigenvalues₀_nonneg _
  have hy_sub : ∀ i : Fin r, y i ∈ concaveSubdiffIci ρ (lam i) := fun i ↦
    (mem_regSubdiff_iff.mp (by rw [regSubdiff_eq_singleton_derivWithin hρ hdiff (hlam i)]; rfl)).1
  have hspec_eq :
      ⟪X, wUpdateMatrix ρ X⟫_ℝ + spectralSum (dualPenaltyScalar ρ) (wUpdateMatrix ρ X) =
        spectralSum ρ X := by
    nth_rw 1 [spectral_decomp_orderedEigvecs hXh]
    rw [hW', frobenius_inner_conj_diagonal]
    have hV1 : ∑ i : Fin r, ∑ j : Fin r, lam i * y j * ((Vᵀ * V) i j) ^ 2 =
        ∑ i : Fin r, lam i * y i := by
      rw [hV]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    rw [hV1, spectralSum_conj_of_transpose_mul_self _ hV, spectralSum_diagonal,
      spectralSum_eq_sum_orderedEigval _ hXh, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci hρ (hy_sub i)).symm
  have hloss : 0 ≤ (β / 2) * ‖A (P_m * P_nᵀ) - b‖ ^ 2 := by positivity
  have hmain : spectralSum ρ X ≤
      rectNoiseObj (dualPenaltyScalar ρ) A b β P_m P_n (wUpdateMatrix ρ X) := by
    rw [rectNoiseObj_def]; linarith [hspec_eq]
  refine ⟨hmain, fun hr ↦ ?_⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have : NeZero r := ⟨hr.ne'⟩
  let i0 : Fin r := ⟨0, hr⟩
  have hlam_max : ∀ i : Fin r, lam i ≤ lam i0 := fun i ↦
    antitone_orderedEigval hXh (Fin.zero_le i)
  have htr : ‖P_m‖ ^ 2 + ‖P_n‖ ^ 2 = ∑ i : Fin r, lam i := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self P_m,
      frobenius_norm_sq_eq_trace_transpose_mul_self P_n, ← trace_add,
      show P_mᵀ * P_m + P_nᵀ * P_n = X from rfl, trace_eq_sum_eigenvalues₀ hXh]
    dsimp [lam]; simp_rw [orderedEigval_def]
    exact ((finCongr (Fintype.card_fin r)).symm.sum_comp fun k ↦ hXh.eigenvalues₀ k).symm
  have hle_lam0 : (‖P_m‖ ^ 2 + ‖P_n‖ ^ 2) / r ≤ lam i0 := by
    rw [htr, div_le_iff₀ hr_pos]
    calc ∑ i : Fin r, lam i ≤ ∑ _i : Fin r, lam i0 := Finset.sum_le_sum fun i _ ↦ hlam_max i
      _ = lam i0 * r := by simp [mul_comm]
  have hρ_mono := (isConcaveRegularizer_iff.mp hρ).2.2.1
  have hρ_nn := (isConcaveRegularizer_iff.mp hρ).1
  have havg_nn : 0 ≤ (‖P_m‖ ^ 2 + ‖P_n‖ ^ 2) / r := by positivity
  have hstep1 : ρ ((‖P_m‖ ^ 2 + ‖P_n‖ ^ 2) / r) ≤ ρ (lam i0) :=
    hρ_mono havg_nn (hlam i0) hle_lam0
  have hstep2 : ρ (lam i0) ≤ spectralSum ρ X := by
    rw [spectralSum_eq_sum_orderedEigval ρ hXh]
    exact Finset.single_le_sum (fun i _ ↦ hρ_nn _ (hlam i)) (Finset.mem_univ i0)
  exact (hstep1.trans hstep2).trans hmain

/-- Automatic norm-square bound for any monotone sequence whose $W$-updates use `wUpdateMatrix`
under a coercive regularizer (`Tendsto ρ atTop atTop`, e.g., LogDet or Schatten-$p$). -/
theorem exists_norm_sq_bound_of_tendsto_atTop {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hdiff : IsDiffConcaveRegularizer ρ) (htend : Tendsto ρ atTop atTop)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β : ℝ} (hβ : 0 ≤ β)
    (P_m : ℕ → Matrix (Fin m) (Fin r) ℝ) (P_n : ℕ → Matrix (Fin n) (Fin r) ℝ)
    (W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ))
    (hanti : ∀ k : ℕ, rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m k) (P_n k) (W k).1 ≤
      rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m 0) (P_n 0) (W 0).1)
    (hW : ∀ k : ℕ, (W (k + 1)).1 =
      wUpdateMatrix ρ ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M := by
  by_cases hr : r = 0
  · subst hr; refine ⟨0, le_rfl, fun k ↦ ?_⟩
    have h0m : P_m k = 0 := by ext i j; exact j.elim0
    have h0n : P_n k = 0 := by ext i j; exact j.elim0
    simp [h0m, h0n]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    set C0 := rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m 0) (P_n 0) (W 0).1
    obtain ⟨B, hB⟩ := eventually_atTop.mp (htend.eventually_gt_atTop C0)
    refine ⟨max (‖P_m 0‖ ^ 2 + ‖P_n 0‖ ^ 2) (max B 0 * r), by positivity, fun k ↦ ?_⟩
    cases k with
    | zero => exact le_max_left _ _
    | succ k =>
      have hle := (rectNoiseObj_wUpdate_ge_spectralSum_reg hρ hdiff A b hβ
        (P_m (k + 1)) (P_n (k + 1))).2 hr_pos
      rw [← hW k] at hle
      have hC0 : ρ ((‖P_m (k + 1)‖ ^ 2 + ‖P_n (k + 1)‖ ^ 2) / r) ≤ C0 :=
        hle.trans (hanti (k + 1))
      have hdiv_lt : (‖P_m (k + 1)‖ ^ 2 + ‖P_n (k + 1)‖ ^ 2) / r ≤ max B 0 := by
        by_contra hgt; push Not at hgt
        exact absurd (hB _ ((le_max_left B 0).trans hgt.le)) (not_lt.mpr hC0)
      have hr_cast : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
      exact ((div_le_iff₀ hr_cast).mp hdiv_lt).trans (le_max_right _ _)

private lemma exists_mem_limitingSubdiff_box_smooth_of_wMin {M1 M2 SA : Type*}
    [NormedAddCommGroup M1] [NormedSpace ℝ M1] [NormedAddCommGroup M2] [NormedSpace ℝ M2]
    [NormedAddCommGroup SA] [NormedSpace ℝ SA] {K_W : Set SA} {F : M1 × M2 × SA → ℝ}
    {p1 : M1} {p2 : M2} {w : SA} {L1 : M1 →L[ℝ] ℝ} {L2 : M2 →L[ℝ] ℝ}
    (hF_cd : ContDiffAt ℝ 1 F (p1, p2, w)) (hw_mem : w ∈ K_W)
    (hmin_W : IsLocalMin (fun U : SA ↦ (F (p1, p2, U) : EReal) +
      VariationalAnalysis.charIndicator K_W U) w)
    (h1 : HasFDerivAt (fun P : M1 ↦ F (P, p2, w)) L1 p1)
    (h2 : HasFDerivAt (fun P : M2 ↦ F (p1, P, w)) L2 p2) :
    ∃ ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun q : M1 × M2 × SA ↦ (F q : EReal) +
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) q) (p1, p2, w),
      ‖ξ‖ ≤ ‖L1‖ + ‖L2‖ := by
  have hbot_W : (F (p1, p2, w) : EReal) + VariationalAnalysis.charIndicator K_W w ≠ ⊥ := by
    simp [VariationalAnalysis.charIndicator_of_mem hw_mem]
  have htop_W : (F (p1, p2, w) : EReal) + VariationalAnalysis.charIndicator K_W w ≠ ⊤ := by
    simp [VariationalAnalysis.charIndicator_of_mem hw_mem]
  have h0_W : 0 ∈ VariationalAnalysis.limitingSubdiff
      (fun U : SA ↦ (F (p1, p2, U) : EReal) + VariationalAnalysis.charIndicator K_W U) w :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot_W htop_W hmin_W
  have hFW_cd : ContDiffAt ℝ 1 (fun U : SA ↦ F (p1, p2, U)) w :=
    hF_cd.comp (f := fun U : SA ↦ (p1, p2, U)) w
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hW_ind : -fderiv ℝ (fun U : SA ↦ F (p1, p2, U)) w ∈
      VariationalAnalysis.limitingSubdiff (VariationalAnalysis.charIndicator K_W) w := by
    have hφ_eq : (fun U : SA ↦ (F (p1, p2, U) : EReal) + VariationalAnalysis.charIndicator K_W U) =
        fun U ↦ VariationalAnalysis.charIndicator K_W U + (F (p1, p2, U) : EReal) :=
      funext fun U ↦ add_comm _ _
    rw [hφ_eq] at h0_W
    have h := (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hFW_cd).1 h0_W
    rwa [zero_sub] at h
  have h0_M1 : 0 ∈ VariationalAnalysis.limitingSubdiff
      (VariationalAnalysis.charIndicator (Set.univ : Set M1)) p1 :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (by simp) (by simp) (IsMinOn.isLocalMin (fun _ _ ↦ by simp) Filter.univ_mem)
  have h0_M2 : 0 ∈ VariationalAnalysis.limitingSubdiff
      (VariationalAnalysis.charIndicator (Set.univ : Set M2)) p2 :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (by simp) (by simp) (IsMinOn.isLocalMin (fun _ _ ↦ by simp) Filter.univ_mem)
  have h23 := VariationalAnalysis.mem_limitingSubdiff_add_prod h0_M2 hW_ind
  have h123 := VariationalAnalysis.mem_limitingSubdiff_add_prod h0_M1 h23
  let πW : M1 × M2 × SA →L[ℝ] SA :=
    (ContinuousLinearMap.snd ℝ M2 SA).comp (ContinuousLinearMap.snd ℝ M1 (M2 × SA))
  let ξ_ind : M1 × M2 × SA →L[ℝ] ℝ := (-fderiv ℝ (fun U : SA ↦ F (p1, p2, U)) w).comp πW
  have hξ_ind_eq : (0 : M1 →L[ℝ] ℝ).comp (.fst ℝ M1 (M2 × SA)) +
      ((0 : M2 →L[ℝ] ℝ).comp (.fst ℝ M2 SA) +
        (-fderiv ℝ (fun U : SA ↦ F (p1, p2, U)) w).comp (.snd ℝ M2 SA)).comp
        (.snd ℝ M1 (M2 × SA)) = ξ_ind := by
    apply ContinuousLinearMap.ext; rintro ⟨a, c, d⟩; simp [ξ_ind, πW]
  have hchar_eq : (fun q : M1 × M2 × SA ↦
      VariationalAnalysis.charIndicator (Set.univ : Set M1) q.1 +
      (VariationalAnalysis.charIndicator (Set.univ : Set M2) q.2.1 +
        VariationalAnalysis.charIndicator K_W q.2.2)) =
      VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) := by
    funext ⟨a, c, d⟩
    by_cases hd : d ∈ K_W
    · have hd' : (a, c, d) ∈ (Set.univ ×ˢ Set.univ ×ˢ K_W : Set (M1 × M2 × SA)) := ⟨⟨⟩, ⟨⟩, hd⟩
      simp [VariationalAnalysis.charIndicator_of_mem hd,
        VariationalAnalysis.charIndicator_of_mem hd']
    · have hd' : (a, c, d) ∉ (Set.univ ×ˢ Set.univ ×ˢ K_W : Set (M1 × M2 × SA)) :=
        fun h ↦ hd h.2.2
      simp [VariationalAnalysis.charIndicator_of_notMem hd,
        VariationalAnalysis.charIndicator_of_notMem hd']
  have h123' : ξ_ind ∈ VariationalAnalysis.limitingSubdiff
      (VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W)) (p1, p2, w) := by
    rw [hξ_ind_eq, hchar_eq] at h123
    exact h123
  let ξ := fderiv ℝ F (p1, p2, w) + ξ_ind
  have hξ_sum : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun q : M1 × M2 × SA ↦
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) q + (F q : EReal))
      (p1, p2, w) := by
    rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hF_cd]
    change fderiv ℝ F (p1, p2, w) + ξ_ind - fderiv ℝ F (p1, p2, w) ∈ _
    rw [add_sub_cancel_left]
    exact h123'
  have hξ_mem : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun q : M1 × M2 × SA ↦ (F q : EReal) +
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) q) (p1, p2, w) := by
    have hfun : (fun q : M1 × M2 × SA ↦
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) q + (F q : EReal)) =
        fun q ↦ (F q : EReal) +
          VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) q :=
      funext fun q ↦ add_comm _ _
    rwa [← hfun]
  have hF_fd := (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
  let inc1 : M1 →L[ℝ] M1 × M2 × SA := ContinuousLinearMap.inl ℝ M1 (M2 × SA)
  let inc2 : M2 →L[ℝ] M1 × M2 × SA :=
    (ContinuousLinearMap.inr ℝ M1 (M2 × SA)).comp (ContinuousLinearMap.inl ℝ M2 SA)
  let incW : SA →L[ℝ] M1 × M2 × SA :=
    (ContinuousLinearMap.inr ℝ M1 (M2 × SA)).comp (ContinuousLinearMap.inr ℝ M2 SA)
  have hd1 : HasFDerivAt (fun P : M1 ↦ F (P, p2, w)) ((fderiv ℝ F (p1, p2, w)).comp inc1) p1 := by
    have hi : HasFDerivAt (fun P : M1 ↦ (P, p2, w)) inc1 p1 := by
      have hi0 := (hasFDerivAt_id (𝕜 := ℝ) p1).prodMk (hasFDerivAt_const (𝕜 := ℝ) (p2, w) p1)
      exact hi0.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hF_fd.comp p1 hi
  have hd2 : HasFDerivAt (fun P : M2 ↦ F (p1, P, w)) ((fderiv ℝ F (p1, p2, w)).comp inc2) p2 := by
    have hi : HasFDerivAt (fun P : M2 ↦ (p1, P, w)) inc2 p2 := by
      have hi2 := (hasFDerivAt_id (𝕜 := ℝ) p2).prodMk (hasFDerivAt_const (𝕜 := ℝ) w p2)
      exact ((hasFDerivAt_const (𝕜 := ℝ) p1 p2).prodMk hi2).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hF_fd.comp p2 hi
  have hd3 : HasFDerivAt (fun U : SA ↦ F (p1, p2, U)) ((fderiv ℝ F (p1, p2, w)).comp incW) w := by
    have hi : HasFDerivAt (fun U : SA ↦ (p1, p2, U)) incW w := by
      have hi2 := (hasFDerivAt_const (𝕜 := ℝ) p2 w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w)
      exact ((hasFDerivAt_const (𝕜 := ℝ) p1 w).prodMk hi2).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hF_fd.comp w hi
  have heval : ∀ (Hm : M1) (Hn : M2) (Hw : SA), ξ (Hm, Hn, Hw) = L1 Hm + L2 Hn := by
    intro Hm Hn Hw
    have hsplit : (Hm, Hn, Hw) = (Hm, (0 : M2), (0 : SA)) + ((0 : M1), Hn, (0 : SA)) +
        ((0 : M1), (0 : M2), Hw) := by ext <;> simp
    have hm1 : fderiv ℝ F (p1, p2, w) (Hm, (0 : M2), (0 : SA)) = L1 Hm := by
      have h := congrArg (fun L : M1 →L[ℝ] ℝ ↦ L Hm) (hd1.unique h1)
      dsimp only [inc1] at h
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h
      exact h
    have hm2 : fderiv ℝ F (p1, p2, w) ((0 : M1), Hn, (0 : SA)) = L2 Hn := by
      have h := congrArg (fun L : M2 →L[ℝ] ℝ ↦ L Hn) (hd2.unique h2)
      dsimp only [inc2] at h
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply] at h
      exact h
    have hm3 : fderiv ℝ F (p1, p2, w) ((0 : M1), (0 : M2), Hw) =
        fderiv ℝ (fun U : SA ↦ F (p1, p2, U)) w Hw := by
      have h := congrArg (fun L : SA →L[ℝ] ℝ ↦ L Hw) hd3.fderiv
      dsimp only [incW] at h
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.inr_apply] at h
      exact h.symm
    calc ξ (Hm, Hn, Hw)
        = fderiv ℝ F (p1, p2, w) (Hm, Hn, Hw) -
            fderiv ℝ (fun U : SA ↦ F (p1, p2, U)) w Hw := by
              rw [sub_eq_add_neg]; rfl
      _ = (fderiv ℝ F (p1, p2, w) (Hm, 0, 0) + fderiv ℝ F (p1, p2, w) (0, Hn, 0) +
            fderiv ℝ F (p1, p2, w) (0, 0, Hw)) -
            fderiv ℝ (fun U : SA ↦ F (p1, p2, U)) w Hw := by
              conv_lhs => lhs; rw [hsplit, map_add, map_add]
      _ = L1 Hm + L2 Hn := by rw [hm1, hm2, hm3]; ring
  refine ⟨ξ, hξ_mem, ContinuousLinearMap.opNorm_le_bound ξ (by positivity) fun ⟨Hm, Hn, Hw⟩ ↦ ?_⟩
  rw [heval Hm Hn Hw, Real.norm_eq_abs]
  have hm_le : ‖Hm‖ ≤ ‖(Hm, Hn, Hw)‖ := norm_fst_le (Hm, (Hn, Hw))
  have hn_le : ‖Hn‖ ≤ ‖(Hm, Hn, Hw)‖ :=
    (norm_fst_le (Hn, Hw)).trans (norm_snd_le (Hm, (Hn, Hw)))
  calc |L1 Hm + L2 Hn| ≤ ‖L1 Hm‖ + ‖L2 Hn‖ := abs_add_le _ _
    _ ≤ ‖L1‖ * ‖Hm‖ + ‖L2‖ * ‖Hn‖ := add_le_add (L1.le_opNorm Hm) (L2.le_opNorm Hn)
    _ ≤ (‖L1‖ + ‖L2‖) * ‖(Hm, Hn, Hw)‖ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hm_le (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hn_le (norm_nonneg _))

private lemma neg_fderiv_le_of_zero_mem_limitingSubdiff_box {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) {F : E → ℝ} {q : E}
    (hF_cd : ContDiffAt ℝ 1 F q)
    (hzero : 0 ∈ VariationalAnalysis.limitingSubdiff
      (fun p : E ↦ (F p : EReal) + VariationalAnalysis.charIndicator K p) q) :
    q ∈ K ∧ ∀ y ∈ K, -(fderiv ℝ F q (y - q)) ≤ 0 := by
  have h0' : 0 ∈ VariationalAnalysis.limitingSubdiff
      (fun p : E ↦ VariationalAnalysis.charIndicator K p + (F p : EReal)) q := by
    have hfun : (fun p : E ↦ (F p : EReal) + VariationalAnalysis.charIndicator K p) =
        fun p ↦ VariationalAnalysis.charIndicator K p + (F p : EReal) :=
      funext fun p ↦ add_comm _ _
    rwa [← hfun]
  have hmem_ind : -fderiv ℝ F q ∈
      VariationalAnalysis.limitingSubdiff (VariationalAnalysis.charIndicator K) q := by
    have h := (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hF_cd).1 h0'
    rwa [zero_sub] at h
  have hq : q ∈ K := by
    by_contra hn
    exact VariationalAnalysis.ne_top_of_mem_limitingSubdiff hmem_ind
      (VariationalAnalysis.charIndicator_of_notMem hn)
  have hnorm : -fderiv ℝ F q ∈ VariationalAnalysis.limitingNormalCone K q :=
    (VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
      (E := E) hq).1 hmem_ind
  have hfnorm : -fderiv ℝ F q ∈ VariationalAnalysis.frechetNormalCone K q :=
    (VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex (E := E) hK hq) ▸ hnorm
  refine ⟨hq, fun y hy ↦ ?_⟩
  have hle :=
    (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (E := E) hK hq).1 hfnorm y hy
  exact hle

private lemma eq_zero_blocks_of_zero_mem_limitingSubdiff_box_smooth {M1 M2 SA : Type*}
    [NormedAddCommGroup M1] [NormedSpace ℝ M1] [NormedAddCommGroup M2] [NormedSpace ℝ M2]
    [NormedAddCommGroup SA] [NormedSpace ℝ SA] {K_W : Set SA} (hK : Convex ℝ K_W)
    {F : M1 × M2 × SA → ℝ} {q : M1 × M2 × SA} {L1 : M1 →L[ℝ] ℝ} {L2 : M2 →L[ℝ] ℝ}
    (hF_cd : ContDiffAt ℝ 1 F q)
    (h1 : HasFDerivAt (fun P : M1 ↦ F (P, q.2.1, q.2.2)) L1 q.1)
    (h2 : HasFDerivAt (fun P : M2 ↦ F (q.1, P, q.2.2)) L2 q.2.1)
    (hzero : 0 ∈ VariationalAnalysis.limitingSubdiff
      (fun p : M1 × M2 × SA ↦ (F p : EReal) +
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) p) q) :
    (∀ u : M1, L1 u = 0) ∧ (∀ v : M2, L2 v = 0) := by
  have hconv : Convex ℝ (Set.univ ×ˢ Set.univ ×ˢ K_W : Set (M1 × M2 × SA)) :=
    convex_univ.prod (convex_univ.prod hK)
  obtain ⟨hq_mem, hle⟩ := neg_fderiv_le_of_zero_mem_limitingSubdiff_box hconv hF_cd hzero
  have hqW : q.2.2 ∈ K_W := hq_mem.2.2
  have hF_fd := (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
  let inc1 : M1 →L[ℝ] M1 × M2 × SA := ContinuousLinearMap.inl ℝ M1 (M2 × SA)
  let inc2 : M2 →L[ℝ] M1 × M2 × SA :=
    (ContinuousLinearMap.inr ℝ M1 (M2 × SA)).comp (ContinuousLinearMap.inl ℝ M2 SA)
  have hd1 : HasFDerivAt (fun P : M1 ↦ F (P, q.2.1, q.2.2)) ((fderiv ℝ F q).comp inc1) q.1 := by
    have hi : HasFDerivAt (fun P : M1 ↦ (P, q.2.1, q.2.2)) inc1 q.1 := by
      have hi0 := (hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (q.2.1, q.2.2) q.1)
      exact hi0.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hF_fd.comp q.1 hi
  have hd2 : HasFDerivAt (fun P : M2 ↦ F (q.1, P, q.2.2)) ((fderiv ℝ F q).comp inc2) q.2.1 := by
    have hi : HasFDerivAt (fun P : M2 ↦ (q.1, P, q.2.2)) inc2 q.2.1 := by
      have hi2 := (hasFDerivAt_id (𝕜 := ℝ) q.2.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) q.2.2 q.2.1)
      exact ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.1).prodMk hi2).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hF_fd.comp q.2.1 hi
  have hfd1 := hd1.unique h1
  have hfd2 := hd2.unique h2
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · have hsub1 : (q.1 + u, q.2.1, q.2.2) - q = (u, (0 : M2), (0 : SA)) := by ext <;> simp
    have hsub2 : (q.1 - u, q.2.1, q.2.2) - q = (-u, (0 : M2), (0 : SA)) := by
      ext <;> simp [sub_eq_add_neg]
    have ha : -(fderiv ℝ F q (u, (0 : M2), (0 : SA))) ≤ 0 := by
      have h := hle (q.1 + u, q.2.1, q.2.2) ⟨⟨⟩, ⟨⟩, hqW⟩
      rwa [hsub1] at h
    have hb : -(fderiv ℝ F q (-u, (0 : M2), (0 : SA))) ≤ 0 := by
      have h := hle (q.1 - u, q.2.1, q.2.2) ⟨⟨⟩, ⟨⟩, hqW⟩
      rwa [hsub2] at h
    have hL1 : L1 u = fderiv ℝ F q (u, (0 : M2), (0 : SA)) := by
      have h := congrArg (fun L : M1 →L[ℝ] ℝ ↦ L u) hfd1
      dsimp only [inc1] at h
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h
      exact h.symm
    have hneg : fderiv ℝ F q (-u, (0 : M2), (0 : SA)) = -fderiv ℝ F q (u, (0 : M2), (0 : SA)) := by
      rw [show (-u, (0 : M2), (0 : SA)) = -(u, (0 : M2), (0 : SA)) by ext <;> simp, map_neg]
    rw [hL1]; linarith
  · have hsub1 : (q.1, q.2.1 + v, q.2.2) - q = ((0 : M1), v, (0 : SA)) := by ext <;> simp
    have hsub2 : (q.1, q.2.1 - v, q.2.2) - q = ((0 : M1), -v, (0 : SA)) := by
      ext <;> simp [sub_eq_add_neg]
    have ha : -(fderiv ℝ F q ((0 : M1), v, (0 : SA))) ≤ 0 := by
      have h := hle (q.1, q.2.1 + v, q.2.2) ⟨⟨⟩, ⟨⟩, hqW⟩
      rwa [hsub1] at h
    have hb : -(fderiv ℝ F q ((0 : M1), -v, (0 : SA))) ≤ 0 := by
      have h := hle (q.1, q.2.1 - v, q.2.2) ⟨⟨⟩, ⟨⟩, hqW⟩
      rwa [hsub2] at h
    have hL2 : L2 v = fderiv ℝ F q ((0 : M1), v, (0 : SA)) := by
      have h := congrArg (fun L : M2 →L[ℝ] ℝ ↦ L v) hfd2
      dsimp only [inc2] at h
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply] at h
      exact h.symm
    have hneg : fderiv ℝ F q ((0 : M1), -v, (0 : SA)) = -fderiv ℝ F q ((0 : M1), v, (0 : SA)) := by
      rw [show ((0 : M1), -v, (0 : SA)) = -((0 : M1), v, (0 : SA)) by ext <;> simp, map_neg]
    rw [hL2]; linarith

/-- Composite limiting-subdifferential cancellation lemma: if $W' = \mathrm{wUpdateMatrix}(\rho,
{P_m'}^\top P_m' + {P_n'}^\top P_n')$ under Assumptions 1--3, then there exists a limiting
subgradient $\xi \in \partial \Phi(P_m', P_n', W')$ whose $W$-component cancels identically and
whose operator norm is bounded by $\|\nabla_{P_m} F\| + \|\nabla_{P_n} F\|$. -/
theorem exists_mem_limitingSubdiff_rectNoiseObj_wUpdate {m n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ) {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) (hstrict : IsStrictConcaveRegularizer ρ)
    (hdiff : IsDiffConcaveRegularizer ρ)
    (P_m' : Matrix (Fin m) (Fin r) ℝ) (P_n' : Matrix (Fin n) (Fin r) ℝ) :
    let X' := P_m'ᵀ * P_m' + P_n'ᵀ * P_n'
    let W' : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) :=
      ⟨wUpdateMatrix ρ X', (wUpdateMatrix_isHermitian ρ X').isSelfAdjoint⟩
    ∃ ξ ∈ VariationalAnalysis.limitingSubdiff (rectNoiseCompositeObj ρ A b β) (P_m', P_n', W'),
      ‖ξ‖ ≤ ‖gradPm A b β P_m' P_n' W'.1‖ + ‖gradPn A b β P_m' P_n' W'.1‖ := by
  dsimp only
  set X' := P_m'ᵀ * P_m' + P_n'ᵀ * P_n'
  set W' : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) :=
    ⟨wUpdateMatrix ρ X', (wUpdateMatrix_isHermitian ρ X').isSelfAdjoint⟩
  set M_tr := ‖P_m'‖ ^ 2 + ‖P_n'‖ ^ 2
  have hX_psd : X'.PosSemidef := by
    have h1 : (P_m'ᵀ * P_m').PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self P_m'
    have h2 : (P_n'ᵀ * P_n').PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self P_n'
    exact h1.add h2
  have hX_tr : X'.trace ≤ M_tr := by
    rw [show X' = P_m'ᵀ * P_m' + P_n'ᵀ * P_n' from rfl, trace_add,
      ← frobenius_norm_sq_eq_trace_transpose_mul_self P_m',
      ← frobenius_norm_sq_eq_trace_transpose_mul_self P_n']
  have hM0 : 0 ≤ M_tr := by dsimp [M_tr]; positivity
  obtain ⟨_, hbox, heig⟩ := wUpdateMatrix_mem_spectralSuperdiff hρ hdiff hX_psd hX_tr
  obtain ⟨_, hgt_β⟩ := derivWithin_pos_and_gt_regBeta_of_strict hρ hstrict hdiff hM0
  have hW'_dom : HasEigenvaluesIn (regInvSlopeDom ρ) W'.1 := by
    rcases hasEigenvaluesIn_iff.mp heig with ⟨hWh, hm⟩
    exact hasEigenvaluesIn_iff.mpr ⟨hWh, fun i ↦
      Ioi_regBeta_subset_regInvSlopeDom hρ (hgt_β.trans_le (hm i).1)⟩
  obtain ⟨hdom_eq, hdom_open, _⟩ := isOpen_regInvSlopeDom_of_strict hρ hstrict
  have hdom_conv : Convex ℝ (regInvSlopeDom ρ) := hdom_eq ▸ convex_Ioi (regBeta ρ)
  have hg_cd : ContDiffOn ℝ 1 (dualPenaltyScalar ρ) (regInvSlopeDom ρ) :=
    contDiffOn_dualPenaltyScalar_of_strict hρ hstrict
  have hF_cd := contDiffAt_rectNoiseObj (p := (P_m', P_n', W')) A b β hdom_open hdom_conv
    hg_cd hW'_dom
  have hU_nbhd : {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) |
      HasEigenvaluesIn (regInvSlopeDom ρ) U.1} ∈ 𝓝 W' :=
    (isOpen_hasEigenvaluesIn_selfAdjoint hdom_open).mem_nhds hW'_dom
  have hmin_W : IsLocalMin (fun U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
      (rectNoiseObj (dualPenaltyScalar ρ) A b β P_m' P_n' U.1 : EReal) +
        VariationalAnalysis.charIndicator {U | IsBoxPSD (regKappa ρ) U.1} U) W' := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hU_nbhd] with U hU_dom
    have hW'_mem : W' ∈ {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) |
        IsBoxPSD (regKappa ρ) U.1} := hbox
    by_cases hU_box : IsBoxPSD (regKappa ρ) U.1
    · have hU_mem : U ∈ {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) |
          IsBoxPSD (regKappa ρ) U.1} := hU_box
      rw [VariationalAnalysis.charIndicator_of_mem hW'_mem,
        VariationalAnalysis.charIndicator_of_mem hU_mem, add_zero, add_zero, EReal.coe_le_coe_iff]
      have hopt := wUpdateMatrix_isMinOn_obj hρ hdiff hX_psd ⟨hU_box, hU_dom⟩
      change ⟪X', W'.1⟫_ℝ + spectralSum (dualPenaltyScalar ρ) W'.1 ≤
        ⟪X', U.1⟫_ℝ + spectralSum (dualPenaltyScalar ρ) U.1 at hopt
      rw [rectNoiseObj_def, rectNoiseObj_def]; linarith
    · have hU_nmem : U ∉ {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) |
          IsBoxPSD (regKappa ρ) U.1} := hU_box
      rw [VariationalAnalysis.charIndicator_of_mem hW'_mem,
        VariationalAnalysis.charIndicator_of_notMem hU_nmem, add_zero,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  obtain ⟨ξ, hξ_mem, hξ_norm⟩ := exists_mem_limitingSubdiff_box_smooth_of_wMin hF_cd hbox hmin_W
    (hasFDerivAt_rectNoiseObj_left (dualPenaltyScalar ρ) A b β P_m' P_n' W'.2.star_eq)
    (hasFDerivAt_rectNoiseObj_right (dualPenaltyScalar ρ) A b β P_m' P_n' W'.2.star_eq)
  rw [norm_innerMatCLM, norm_innerMatCLM] at hξ_norm
  exact ⟨ξ, hξ_mem, hξ_norm⟩

/-- At any point `qStar` where `0 ∈ limitingSubdiff ((F q : EReal) + ι_{K_box} q) qStar` and
`F` is `ContDiffAt ℝ 1` at `qStar` with the standard `rectNoiseObj` partial derivatives, both
block gradients vanish: `gradPm ... = 0` and `gradPn ... = 0`. -/
theorem eq_zero_gradPm_gradPn_of_zero_mem_limitingSubdiff_box_smooth
    {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β κ : ℝ)
    {qStar : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hF_cd : ContDiffAt ℝ 1 (fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦ rectNoiseObj g A b β q.1 q.2.1 q.2.2.1) qStar)
    (hzero : 0 ∈ VariationalAnalysis.limitingSubdiff
      (fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
          selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
        (rectNoiseObj g A b β q.1 q.2.1 q.2.2.1 : EReal) +
          VariationalAnalysis.charIndicator (rectNoiseBoxSet m n r κ) q) qStar) :
    gradPm A b β qStar.1 qStar.2.1 qStar.2.2.1 = 0 ∧
      gradPn A b β qStar.1 qStar.2.1 qStar.2.2.1 = 0 := by
  have hconv_W : Convex ℝ {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | IsBoxPSD κ W.1} := by
    intro W₁ hW₁ W₂ hW₂ a b' ha hb' hab
    rw [Set.mem_ofPred_eq, isBoxPSD_iff] at hW₁ hW₂ ⊢
    refine ⟨(hW₁.1.smul ha).add (hW₂.1.smul hb'), ?_⟩
    have hsub : κ • (1 : Matrix (Fin r) (Fin r) ℝ) - (a • W₁.1 + b' • W₂.1) =
        a • (κ • (1 : Matrix (Fin r) (Fin r) ℝ) - W₁.1) +
          b' • (κ • (1 : Matrix (Fin r) (Fin r) ℝ) - W₂.1) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul]
        linear_combination -(κ * hab)
      · simp [hij]; ring
    exact hsub ▸ (hW₁.2.smul ha).add (hW₂.2.smul hb')
  obtain ⟨hm_clm, hn_clm⟩ := eq_zero_blocks_of_zero_mem_limitingSubdiff_box_smooth hconv_W hF_cd
    (hasFDerivAt_rectNoiseObj_left g A b β qStar.1 qStar.2.1 qStar.2.2.2.star_eq)
    (hasFDerivAt_rectNoiseObj_right g A b β qStar.1 qStar.2.1 qStar.2.2.2.star_eq) hzero
  refine ⟨?_, ?_⟩
  · have h := hm_clm (gradPm A b β qStar.1 qStar.2.1 qStar.2.2.1)
    rw [innerMatCLM_def, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h
    exact h
  · have h := hn_clm (gradPn A b β qStar.1 qStar.2.1 qStar.2.2.1)
    rw [innerMatCLM_def, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h
    exact h

/-- At any cluster point `qStar` with `0 ∈ limitingSubdiff (rectNoiseCompositeObj ρ A b β) qStar`
and eigenvalues of `qStar.2.2` in `regInvSlopeDom ρ`, both block gradients vanish:
`gradPm ... = 0` and `gradPn ... = 0`. -/
theorem eq_zero_gradPm_gradPn_of_zero_mem_limitingSubdiff
    {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ) {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) (hstrict : IsStrictConcaveRegularizer ρ)
    {qStar : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hq_dom : HasEigenvaluesIn (regInvSlopeDom ρ) qStar.2.2.1)
    (hzero : 0 ∈
      VariationalAnalysis.limitingSubdiff (rectNoiseCompositeObj ρ A b β) qStar) :
    gradPm A b β qStar.1 qStar.2.1 qStar.2.2.1 = 0 ∧
      gradPn A b β qStar.1 qStar.2.1 qStar.2.2.1 = 0 := by
  obtain ⟨hdom_eq, hdom_open, _⟩ := isOpen_regInvSlopeDom_of_strict hρ hstrict
  have hdom_conv : Convex ℝ (regInvSlopeDom ρ) := hdom_eq ▸ convex_Ioi (regBeta ρ)
  have hg_cd : ContDiffOn ℝ 1 (dualPenaltyScalar ρ) (regInvSlopeDom ρ) :=
    contDiffOn_dualPenaltyScalar_of_strict hρ hstrict
  have hF_cd := contDiffAt_rectNoiseObj A b β hdom_open hdom_conv hg_cd hq_dom
  exact eq_zero_gradPm_gradPn_of_zero_mem_limitingSubdiff_box_smooth
    (dualPenaltyScalar ρ) A b β (regKappa ρ) hF_cd hzero

end Papers.arxiv_2006_07702
