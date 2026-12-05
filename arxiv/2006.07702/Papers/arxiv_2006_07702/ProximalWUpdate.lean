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

public import Papers.arxiv_2006_07702.SpectralWUpdate
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spectral Box Projection and Capped $\ell_1$ Proximal-Linear $W$-Update

Spectral box projection `projBoxPSD` onto $0 \preceq W \preceq \kappa I$, linear representation
of the capped $\ell_1$ dual penalty objective `cappedL1SmoothObj` and its $C^1$ derivatives,
exact proximal-linear $W$-update `cappedL1_proxLinearWStep_isMinOn`, and refutations of the
literal `manuscript.tex:1155, 1173` discrepancies for `arXiv:2006.07702`, proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2006_07702.projBoxPSD`, `Papers.arxiv_2006_07702.projBoxPSD_def`,
  `Papers.arxiv_2006_07702.projBoxPSD_of_isHermitian`,
  `Papers.arxiv_2006_07702.projBoxPSD_of_not_isHermitian`,
  `Papers.arxiv_2006_07702.projBoxPSD_isHermitian`,
  `Papers.arxiv_2006_07702.projBoxPSD_isBoxPSD`,
  `Papers.arxiv_2006_07702.projBoxPSD_variational_ineq`,
  `Papers.arxiv_2006_07702.projBoxPSD_isMinOn_sq_dist`,
  `Papers.arxiv_2006_07702.projBoxPSD_isMinOn_proxLinear`: spectral projection onto the Loewner
  box $0 \preceq W \preceq \kappa I$ and variational / proximal-linear optimality.
* `Papers.arxiv_2006_07702.saInnerMatCLM`, `Papers.arxiv_2006_07702.saInnerMatCLM_def`,
  `Papers.arxiv_2006_07702.saInnerMatCLM_apply`,
  `Papers.arxiv_2006_07702.convex_isBoxPSD_sa`,
  `Papers.arxiv_2006_07702.cappedL1SmoothObj`,
  `Papers.arxiv_2006_07702.cappedL1SmoothObj_def`,
  `Papers.arxiv_2006_07702.cappedL1_dualPenalty_spectralSum`,
  `Papers.arxiv_2006_07702.cappedL1_rectNoiseObj_eq`,
  `Papers.arxiv_2006_07702.cappedL1_rectNoiseCompositeObj_eq`,
  `Papers.arxiv_2006_07702.cappedL1SmoothObj_contDiff`,
  `Papers.arxiv_2006_07702.cappedL1SmoothObj_hasFDerivAt_left`,
  `Papers.arxiv_2006_07702.cappedL1SmoothObj_hasFDerivAt_right`,
  `Papers.arxiv_2006_07702.cappedL1SmoothObj_hasFDerivAt_W`,
  `Papers.arxiv_2006_07702.cappedL1_proxLinearWStep_isMinOn`: affine dual representation for
  `cappedL1Reg`, $C^1$ regularity, block derivatives, and exact projected gradient step.
* `Papers.arxiv_2006_07702.unrepaired_cappedL1_proxLinear_counterexample`,
  `Papers.arxiv_2006_07702.unrepaired_prox_update_indep_of_var`: formal refutations of the
  printed formulas on `manuscript.tex:1155, 1173`.

## Source correspondence

* Section 3.3 (`manuscript.tex:1144-1175`, `\label{eqn:prox_update}`,
  `\label{eqn:prox_lin_update}`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for `manuscript.tex:1155` (`‖x_i^{k-1} - x_i^{k-2}‖^2`
vs. `‖x_i - x_i^{k-1}‖^2`) and `manuscript.tex:1173` (box upper bound `I` vs. `γ I` and affine
gradient sign/scale `+(X^{k+1} + γ I)` vs. `+(1/γ I - X^{k+1})`).
-/

public section

namespace Papers.arxiv_2006_07702

open Filter Matrix Optimization Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Matrix and Frobenius Helpers -/

private lemma mat_inner_smul_left' {a b : Type*} [Fintype a] [Fintype b] (c : ℝ)
    (X Y : Matrix a b ℝ) : ⟪c • X, Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]

private lemma mat_inner_smul_right' {a b : Type*} [Fintype a] [Fintype b] (c : ℝ)
    (X Y : Matrix a b ℝ) : ⟪X, c • Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, mat_inner_smul_left', real_inner_comm]

private lemma mat_inner_add_left' {a b : Type*} [Fintype a] [Fintype b]
    (X₁ X₂ Y : Matrix a b ℝ) : ⟪X₁ + X₂, Y⟫_ℝ = ⟪X₁, Y⟫_ℝ + ⟪X₂, Y⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma mat_inner_sub_left' {a b : Type*} [Fintype a] [Fintype b]
    (X₁ X₂ Y : Matrix a b ℝ) : ⟪X₁ - X₂, Y⟫_ℝ = ⟪X₁, Y⟫_ℝ - ⟪X₂, Y⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma isHermitian_smul_real {ι : Type*} {c : ℝ} {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [isHermitian_iff_isSymm] at hA ⊢
  exact hA.smul c

private lemma frobenius_inner_conj_orth {r : ℕ} {V : Matrix (Fin r) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (A B : Matrix (Fin r) (Fin r) ℝ) :
    ⟪V * A * Vᵀ, V * B * Vᵀ⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]
  have h1 : (V * A * Vᵀ)ᵀ * (V * B * Vᵀ) = V * (Aᵀ * (Vᵀ * V) * B) * Vᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [h1, hV, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

private lemma frobenius_inner_diagonal_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (B : Matrix ι ι ℝ) : ⟪Matrix.diagonal a, B⟫_ℝ = ∑ i : ι, a i * B i i := by
  rw [frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Matrix.diagonal_apply_ne _ hj.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp

private lemma diag_entry_bounds_of_isBoxPSD {r : ℕ} {κ : ℝ} {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : IsBoxPSD κ U) (i : Fin r) : 0 ≤ U i i ∧ U i i ≤ κ := by
  classical
  rcases isBoxPSD_iff.mp hU with ⟨hU1, hU2⟩
  have h1 : 0 ≤ U i i := by
    simpa [dotProduct, mulVec, Pi.single_apply] using
      (posSemidef_iff_dotProduct_mulVec.mp hU1).2 (Pi.single i (1 : ℝ))
  have h2 : 0 ≤ κ - U i i := by
    simpa [dotProduct, mulVec, Pi.single_apply] using
      (posSemidef_iff_dotProduct_mulVec.mp hU2).2 (Pi.single i (1 : ℝ))
  exact ⟨h1, by linarith⟩

private lemma inner_one_eq_trace {r : ℕ} (W : Matrix (Fin r) (Fin r) ℝ) :
    ⟪(1 : Matrix (Fin r) (Fin r) ℝ), W⟫_ℝ = W.trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    transpose_one, Matrix.one_mul]

private lemma contDiff_matrixMul' {a b c : ℕ} :
    ContDiff ℝ 1 (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦ p.1 * p.2) :=
  IsBoundedBilinearMap.contDiff
    { add_left := fun x₁ x₂ y ↦ Matrix.add_mul x₁ x₂ y
      smul_left := fun k x y ↦ Matrix.smul_mul k x y
      add_right := fun x y₁ y₂ ↦ Matrix.mul_add x y₁ y₂
      smul_right := fun k x y ↦ Matrix.mul_smul x k y
      bound := ⟨1, one_pos, fun x y ↦ (Matrix.frobenius_norm_mul x y).trans_eq (by ring)⟩ }

private lemma contDiff_frobInner {a b : ℕ} :
    ContDiff ℝ 1
      (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin a) (Fin b) ℝ ↦ ⟪p.1, p.2⟫_ℝ) :=
  IsBoundedBilinearMap.contDiff
    { add_left := mat_inner_add_left'
      smul_left := fun k x y ↦ mat_inner_smul_left' k x y
      add_right := fun x y₁ y₂ ↦ by
        rw [real_inner_comm, mat_inner_add_left', real_inner_comm, real_inner_comm y₂]
      smul_right := fun k x y ↦ mat_inner_smul_right' k x y
      bound := ⟨1, one_pos, fun x y ↦ (abs_real_inner_le_norm x y).trans_eq (by ring)⟩ }

/-! ### Section 1: Spectral Box Projection onto `0 ⪯ W ⪯ κ I` -/

private noncomputable def saFrobCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (toFun : E →ₗ[ℝ] F) (C : ℝ)
    (hC : ∀ x, ‖toFun x‖ ≤ C * ‖x‖) : E →L[ℝ] F :=
  LinearMap.mkContinuous toFun C hC

/-- Continuous linear functional `U ↦ ⟪G, U.1⟫_ℝ` on `selfAdjoint (Matrix (Fin r) (Fin r) ℝ)`.
-/
noncomputable def saInnerMatCLM {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) :=
  saFrobCLM (E := selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) (F := ℝ)
    { toFun := fun U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦ ⟪G, U.1⟫_ℝ
      map_add' := fun U₁ U₂ ↦ by change ⟪G, U₁.1 + U₂.1⟫_ℝ = _; rw [inner_add_right]
      map_smul' := fun c U ↦ by
        change ⟪G, c • U.1⟫_ℝ = _
        rw [mat_inner_smul_right', RingHom.id_apply, smul_eq_mul] }
    ‖G‖
    fun U ↦ by change |⟪G, U.1⟫_ℝ| ≤ ‖G‖ * ‖U.1‖; exact abs_real_inner_le_norm G U.1

/-- Definitional unfolding of `saInnerMatCLM`. -/
theorem saInnerMatCLM_def {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ)
    (U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) :
    saInnerMatCLM G U = ⟪G, U.1⟫_ℝ := by delta saInnerMatCLM; rfl

/-- Evaluation formula for `saInnerMatCLM`. -/
@[simp, grind =]
theorem saInnerMatCLM_apply {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ)
    (U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) :
    saInnerMatCLM G U = ⟪G, U.1⟫_ℝ := by delta saInnerMatCLM; rfl

/-- Convexity of the Loewner box $\{W \in \mathcal{S}^r : 0 \preceq W \preceq \kappa I\}$. -/
theorem convex_isBoxPSD_sa (r : ℕ) (κ : ℝ) :
    Convex ℝ {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | IsBoxPSD κ W.1} := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isBoxPSD_iff] at hW₁ hW₂ ⊢
  refine ⟨(hW₁.1.smul ha).add (hW₂.1.smul hb), ?_⟩
  have hsub : κ • (1 : Matrix (Fin r) (Fin r) ℝ) - (a • W₁.1 + b • W₂.1) =
      a • (κ • (1 : Matrix (Fin r) (Fin r) ℝ) - W₁.1) +
        b • (κ • (1 : Matrix (Fin r) (Fin r) ℝ) - W₂.1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul]
      linear_combination -(κ * hab)
    · simp [hij]; ring
  exact hsub ▸ (hW₁.2.smul ha).add (hW₂.2.smul hb)

/-- Spectral projection $\mathrm{proj}_{0 \preceq W \preceq \kappa I}(Z) =
V \mathrm{diag}(\min(\max(\lambda_i(Z), 0), \kappa)) V^\top$ for real symmetric matrices $Z$
(returning `0` when `Z` is not symmetric). -/
noncomputable def projBoxPSD {r : ℕ} (κ : ℝ) (Z : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  @dite _ Z.IsHermitian (Classical.propDecidable _)
    (fun hZ ↦ orderedEigvecs hZ *
      Matrix.diagonal (fun i ↦ min (max (orderedEigval hZ i) 0) κ) * (orderedEigvecs hZ)ᵀ)
    (fun _ ↦ 0)

/-- Definitional unfolding of `projBoxPSD`. -/
theorem projBoxPSD_def {r : ℕ} (κ : ℝ) (Z : Matrix (Fin r) (Fin r) ℝ) :
    projBoxPSD κ Z =
      @dite _ Z.IsHermitian (Classical.propDecidable _)
        (fun hZ ↦ orderedEigvecs hZ *
          Matrix.diagonal (fun i ↦ min (max (orderedEigval hZ i) 0) κ) * (orderedEigvecs hZ)ᵀ)
        (fun _ ↦ 0) := by delta projBoxPSD; rfl

/-- Evaluation of `projBoxPSD` on a real symmetric matrix. -/
theorem projBoxPSD_of_isHermitian {r : ℕ} (κ : ℝ) {Z : Matrix (Fin r) (Fin r) ℝ}
    (hZ : Z.IsHermitian) :
    projBoxPSD κ Z =
      orderedEigvecs hZ * Matrix.diagonal (fun i ↦ min (max (orderedEigval hZ i) 0) κ) *
        (orderedEigvecs hZ)ᵀ := by
  rw [projBoxPSD_def]; exact dite_eq_left hZ

/-- `projBoxPSD κ Z` vanishes when `Z` is not symmetric. -/
theorem projBoxPSD_of_not_isHermitian {r : ℕ} (κ : ℝ) {Z : Matrix (Fin r) (Fin r) ℝ}
    (hZ : ¬ Z.IsHermitian) : projBoxPSD κ Z = 0 := by
  rw [projBoxPSD_def]; exact dite_eq_right hZ

/-- `projBoxPSD κ Z` is always real symmetric (`IsHermitian`). -/
theorem projBoxPSD_isHermitian {r : ℕ} (κ : ℝ) (Z : Matrix (Fin r) (Fin r) ℝ) :
    (projBoxPSD κ Z).IsHermitian := by
  by_cases hZ : Z.IsHermitian
  · rw [projBoxPSD_of_isHermitian κ hZ]
    exact isHermitian_mul_mul_transpose (isHermitian_diagonal _)
  · rw [projBoxPSD_of_not_isHermitian κ hZ]; exact isHermitian_zero

/-- Feasibility of `projBoxPSD κ Z` in the Loewner box $0 \preceq W \preceq \kappa I$ whenever
$0 \le \kappa$ and $Z$ is symmetric. -/
theorem projBoxPSD_isBoxPSD {r : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {Z : Matrix (Fin r) (Fin r) ℝ}
    (hZ : Z.IsHermitian) : IsBoxPSD κ (projBoxPSD κ Z) := by
  rw [projBoxPSD_of_isHermitian κ hZ, isBoxPSD_conj_iff (orderedEigvecs_transpose_mul_self hZ),
    isBoxPSD_diagonal_iff]
  intro i
  exact ⟨le_min (le_max_right _ _) hκ, min_le_right _ _⟩

/-- Variational inequality characterizing `projBoxPSD`: for $0 \le \kappa$, symmetric $Z$, and
any $U$ with $0 \preceq U \preceq \kappa I$,
$0 \le \langle \mathrm{projBoxPSD}_\kappa(Z) - Z,\, U - \mathrm{projBoxPSD}_\kappa(Z) \rangle$.
-/
theorem projBoxPSD_variational_ineq {r : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {Z U : Matrix (Fin r) (Fin r) ℝ}
    (hZ : Z.IsHermitian) (hU : IsBoxPSD κ U) :
    0 ≤ ⟪projBoxPSD κ Z - Z, U - projBoxPSD κ Z⟫_ℝ := by
  let V := orderedEigvecs hZ
  let lam := orderedEigval hZ
  let d : Fin r → ℝ := fun i ↦ min (max (lam i) 0) κ
  have hV : Vᵀ * V = 1 := orderedEigvecs_transpose_mul_self hZ
  have hVV : V * Vᵀ = 1 := orderedEigvecs_mul_transpose_self hZ
  have hP : projBoxPSD κ Z = V * Matrix.diagonal d * Vᵀ := projBoxPSD_of_isHermitian κ hZ
  have hZ_spec : Z = V * Matrix.diagonal lam * Vᵀ := spectral_decomp_orderedEigvecs hZ
  have hdiff1 : projBoxPSD κ Z - Z = V * Matrix.diagonal (fun i ↦ d i - lam i) * Vᵀ := by
    rw [hP, hZ_spec]
    have hdiag : Matrix.diagonal (fun i ↦ d i - lam i) =
        Matrix.diagonal d - Matrix.diagonal lam := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
  have hU_conj : U = V * (Vᵀ * U * V) * Vᵀ := by
    calc U = (V * Vᵀ) * U * (V * Vᵀ) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᵀ * U * V) * Vᵀ := by simp only [Matrix.mul_assoc]
  have hdiff2 : U - projBoxPSD κ Z = V * (Vᵀ * U * V - Matrix.diagonal d) * Vᵀ := by
    conv_lhs => rw [hU_conj, hP]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff1, hdiff2, frobenius_inner_conj_orth hV, frobenius_inner_diagonal_left]
  have hbox_conj : IsBoxPSD κ (Vᵀ * U * V) := by
    have hVT : (Vᵀ)ᵀ * Vᵀ = 1 := by rw [transpose_transpose]; exact hVV
    exact (isBoxPSD_conj_iff hVT).mpr hU
  refine Finset.sum_nonneg fun i _ ↦ ?_
  obtain ⟨h0, hleκ⟩ := diag_entry_bounds_of_isBoxPSD hbox_conj i
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
  rcases lt_or_ge (lam i) 0 with hlt0 | hge0
  · have hdi : d i = 0 := by dsimp [d]; rw [max_eq_right hlt0.le, min_eq_left hκ]
    rw [hdi]; nlinarith
  · rcases le_or_gt (lam i) κ with hle | hgtκ
    · have hdi : d i = lam i := by simp [d, max_eq_left hge0, min_eq_left hle]
      rw [hdi]; ring_nf; exact le_rfl
    · have hdi : d i = κ := by simp [d, max_eq_left hge0, min_eq_right hgtκ.le]
      rw [hdi]; nlinarith

/-- Metric projection optimality of `projBoxPSD` onto $0 \preceq U \preceq \kappa I$:
both the firm nonexpansive Pythagoras bound
$\|P - U\|_F^2 + \|P - Z\|_F^2 \le \|U - Z\|_F^2$ and $\|P - Z\|_F^2 \le \|U - Z\|_F^2$. -/
theorem projBoxPSD_isMinOn_sq_dist {r : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {Z U : Matrix (Fin r) (Fin r) ℝ}
    (hZ : Z.IsHermitian) (hU : IsBoxPSD κ U) :
    ‖projBoxPSD κ Z - U‖ ^ 2 + ‖projBoxPSD κ Z - Z‖ ^ 2 ≤ ‖U - Z‖ ^ 2 ∧
      ‖projBoxPSD κ Z - Z‖ ^ 2 ≤ ‖U - Z‖ ^ 2 := by
  let P := projBoxPSD κ Z
  have hvar := projBoxPSD_variational_ineq hκ hZ hU
  have hid : U - Z = (U - P) + (P - Z) := by abel
  have hexp : ‖U - Z‖ ^ 2 = ‖U - P‖ ^ 2 + 2 * ⟪P - Z, U - P⟫_ℝ + ‖P - Z‖ ^ 2 := by
    rw [hid, norm_add_sq_real, real_inner_comm (U - P) (P - Z)]
  rw [norm_sub_rev P U]
  refine ⟨by dsimp [P] at *; linarith, by dsimp [P] at *; linarith [sq_nonneg ‖U - P‖]⟩

/-- Proximal-linear characterization of `projBoxPSD`: for $0 \le \kappa$, $0 < L_W$, and
symmetric $W_{\mathrm{hat}}, G$, the point
$P = \mathrm{projBoxPSD}_\kappa(W_{\mathrm{hat}} - \frac{1}{L_W} G)$ satisfies
$0 \preceq P \preceq \kappa I$, the normal-cone variational inequality
$0 \le \langle L_W (P - W_{\mathrm{hat}}) + G,\, U - P \rangle$, and strong proximal-linear
minimality over $\{0 \preceq U \preceq \kappa I\}$. -/
theorem projBoxPSD_isMinOn_proxLinear {r : ℕ} {κ L_W : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L_W)
    {W_hat G U : Matrix (Fin r) (Fin r) ℝ} (hW_hat : W_hat.IsHermitian) (hG : G.IsHermitian)
    (hU : IsBoxPSD κ U) :
    let P := projBoxPSD κ (W_hat - (1 / L_W) • G)
    IsBoxPSD κ P ∧
      0 ≤ ⟪L_W • (P - W_hat) + G, U - P⟫_ℝ ∧
      ⟪G, P - W_hat⟫_ℝ + (L_W / 2) * ‖P - W_hat‖ ^ 2 + (L_W / 2) * ‖P - U‖ ^ 2 ≤
        ⟪G, U - W_hat⟫_ℝ + (L_W / 2) * ‖U - W_hat‖ ^ 2 ∧
      ⟪G, P - W_hat⟫_ℝ + (L_W / 2) * ‖P - W_hat‖ ^ 2 ≤
        ⟪G, U - W_hat⟫_ℝ + (L_W / 2) * ‖U - W_hat‖ ^ 2 := by
  dsimp only
  let Z := W_hat - (1 / L_W) • G
  have hZ : Z.IsHermitian := hW_hat.sub (isHermitian_smul_real hG)
  let P := projBoxPSD κ Z
  have hbox : IsBoxPSD κ P := projBoxPSD_isBoxPSD hκ hZ
  have hvar0 : 0 ≤ ⟪P - Z, U - P⟫_ℝ := projBoxPSD_variational_ineq hκ hZ hU
  have hscale : L_W • (P - Z) = L_W • (P - W_hat) + G := by
    dsimp only [Z]
    rw [show P - (W_hat - (1 / L_W) • G) = (P - W_hat) + (1 / L_W) • G by abel,
      smul_add, smul_smul, mul_one_div_cancel hL.ne', one_smul]
  have hvar : 0 ≤ ⟪L_W • (P - W_hat) + G, U - P⟫_ℝ := by
    rw [← hscale, mat_inner_smul_left']
    exact mul_nonneg hL.le hvar0
  have hid_quad : ‖U - W_hat‖ ^ 2 =
      ‖P - U‖ ^ 2 + 2 * ⟪P - W_hat, U - P⟫_ℝ + ‖P - W_hat‖ ^ 2 := by
    have hsplit : U - W_hat = (U - P) + (P - W_hat) := by abel
    rw [hsplit, norm_add_sq_real, norm_sub_rev P U, real_inner_comm (U - P) (P - W_hat)]
  have hid_lin : ⟪G, U - W_hat⟫_ℝ - ⟪G, P - W_hat⟫_ℝ = ⟪G, U - P⟫_ℝ := by
    rw [← inner_sub_right, show U - W_hat - (P - W_hat) = U - P by abel]
  have hid_tot :
      (⟪G, U - W_hat⟫_ℝ + (L_W / 2) * ‖U - W_hat‖ ^ 2) -
        (⟪G, P - W_hat⟫_ℝ + (L_W / 2) * ‖P - W_hat‖ ^ 2 + (L_W / 2) * ‖P - U‖ ^ 2) =
      ⟪L_W • (P - W_hat) + G, U - P⟫_ℝ := by
    rw [mat_inner_add_left', mat_inner_smul_left', hid_quad]
    linarith [hid_lin]
  refine ⟨hbox, hvar, by linarith, by linarith [mul_nonneg (half_pos hL).le (sq_nonneg ‖P - U‖)]⟩

/-! ### Section 2: Capped $\ell_1$ Affine Representation, Smoothness, and Exact $W$-Step -/

/-- Smooth extension of `rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ))` to all matrices
$(P_m, P_n, W)$: $\langle P_m^\top P_m + P_n^\top P_n - \frac{1}{\gamma} I, W \rangle + r +
\frac{\beta}{2}\|\mathcal{A}(P_m P_n^\top) - b\|^2$, which is $C^1$ everywhere on the product
space and agrees identically with `rectNoiseObj` whenever $0 \preceq W \preceq \gamma I$. -/
noncomputable def cappedL1SmoothObj {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (γ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ⟪P_mᵀ * P_m + P_nᵀ * P_n - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ), W⟫_ℝ +
    (r : ℝ) + (β / 2) * ‖A (P_m * P_nᵀ) - b‖ ^ 2

/-- Definitional unfolding of `cappedL1SmoothObj`. -/
theorem cappedL1SmoothObj_def {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) :
    cappedL1SmoothObj γ A b β P_m P_n W =
      ⟪P_mᵀ * P_m + P_nᵀ * P_n - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ), W⟫_ℝ +
        (r : ℝ) + (β / 2) * ‖A (P_m * P_nᵀ) - b‖ ^ 2 := by delta cappedL1SmoothObj; rfl

/-- Evaluation of the capped $\ell_1$ dual spectral penalty $G(W) = \sum_{i=1}^r (1 - w_i / \gamma)
= r - \langle \frac{1}{\gamma} I, W \rangle$ on $0 \preceq W \preceq \gamma I$. -/
theorem cappedL1_dualPenalty_spectralSum {r : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : IsBoxPSD γ W) :
    spectralSum (dualPenaltyScalar (cappedL1Reg γ)) W =
      (r : ℝ) - ⟪(1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ), W⟫_ℝ := by
  have heig := isBoxPSD_iff_hasEigenvaluesIn_Icc.mp hW
  rcases hasEigenvaluesIn_iff.mp heig with ⟨hWh, hmem⟩
  have hform := (isConcaveRegularizer_cappedL1Reg hγ).2.2.2.2
  rw [spectralSum_of_isHermitian _ hWh]
  have hsum : ∑ i : Fin (Fintype.card (Fin r)),
      dualPenaltyScalar (cappedL1Reg γ) (hWh.eigenvalues₀ i) =
      ∑ i : Fin (Fintype.card (Fin r)), (1 - hWh.eigenvalues₀ i / γ) :=
    Finset.sum_congr rfl fun i _ ↦ (hform _ (hmem i)).2
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul, mul_one, show ∑ i : Fin (Fintype.card (Fin r)), hWh.eigenvalues₀ i / γ =
      (1 / γ) * ∑ i : Fin (Fintype.card (Fin r)), hWh.eigenvalues₀ i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
    ← trace_eq_sum_eigenvalues₀ hWh, mat_inner_smul_left', inner_one_eq_trace]

/-- Exact agreement between `rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ))` and
`cappedL1SmoothObj γ` on the box $0 \preceq W \preceq \gamma I$. -/
theorem cappedL1_rectNoiseObj_eq {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ} (hγ : 0 < γ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E)
    (b : E) (β : ℝ) (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : IsBoxPSD γ W) :
    rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β P_m P_n W =
      cappedL1SmoothObj γ A b β P_m P_n W := by
  rw [rectNoiseObj_def, cappedL1SmoothObj_def, cappedL1_dualPenalty_spectralSum hγ hW,
    mat_inner_sub_left']
  ring

/-- Extended-real composite equality: `rectNoiseCompositeObj (cappedL1Reg γ) A b β` equals
`(cappedL1SmoothObj γ A b β : EReal) + charIndicator (rectNoiseBoxSet m n r γ)`. -/
theorem cappedL1_rectNoiseCompositeObj_eq {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ} (hγ : 0 < γ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E)
    (b : E) (β : ℝ) :
    rectNoiseCompositeObj (cappedL1Reg γ) A b β =
      fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
          selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
        (cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1 : EReal) +
          VariationalAnalysis.charIndicator (rectNoiseBoxSet m n r γ) q := by
  funext q
  have hκ : regKappa (cappedL1Reg γ) = γ := (isConcaveRegularizer_cappedL1Reg hγ).2.1
  rw [rectNoiseCompositeObj_def, hκ]
  by_cases hq : q ∈ rectNoiseBoxSet m n r γ
  · rw [VariationalAnalysis.charIndicator_of_mem hq, add_zero, add_zero,
      cappedL1_rectNoiseObj_eq hγ A b β q.1 q.2.1 (mem_rectNoiseBoxSet_iff.mp hq)]
  · rw [VariationalAnalysis.charIndicator_of_notMem hq,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- Global $C^1$ regularity of `cappedL1SmoothObj` on the product space. -/
theorem cappedL1SmoothObj_contDiff {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ) :
    ContDiff ℝ 1 (fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
      cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1) := by
  let Q := Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
    selfAdjoint (Matrix (Fin r) (Fin r) ℝ)
  let saCLM : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    LinearMap.mkContinuous
      { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1
      fun U ↦ by rw [one_mul]; rfl
  let trCLMm : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin r) (Fin m) ℝ :=
    LinearMap.mkContinuous
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
      1
      fun X ↦ by change ‖Xᵀ‖ ≤ 1 * ‖X‖; rw [one_mul, Matrix.frobenius_norm_transpose]
  let trCLMn : Matrix (Fin n) (Fin r) ℝ →L[ℝ] Matrix (Fin r) (Fin n) ℝ :=
    LinearMap.mkContinuous
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
      1
      fun X ↦ by change ‖Xᵀ‖ ≤ 1 * ‖X‖; rw [one_mul, Matrix.frobenius_norm_transpose]
  have h1 : ContDiff ℝ 1 (fun q : Q ↦ q.1) := contDiff_fst
  have h2 : ContDiff ℝ 1 (fun q : Q ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ 1 (fun q : Q ↦ (q.2.2 : Matrix (Fin r) (Fin r) ℝ)) :=
    saCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hm_gram : ContDiff ℝ 1 (fun q : Q ↦ q.1ᵀ * q.1) :=
    contDiff_matrixMul'.comp ((trCLMm.contDiff.comp h1).prodMk h1)
  have hn_gram : ContDiff ℝ 1 (fun q : Q ↦ q.2.1ᵀ * q.2.1) :=
    contDiff_matrixMul'.comp ((trCLMn.contDiff.comp h2).prodMk h2)
  have hinner : ContDiff ℝ 1 (fun q : Q ↦
      ⟪q.1ᵀ * q.1 + q.2.1ᵀ * q.2.1 - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ), q.2.2.1⟫_ℝ) :=
    contDiff_frobInner.comp (((hm_gram.add hn_gram).sub contDiff_const).prodMk h3)
  have hres : ContDiff ℝ 1 (fun q : Q ↦ A (q.1 * q.2.1ᵀ) - b) :=
    (A.contDiff.comp (contDiff_matrixMul'.comp (h1.prodMk (trCLMn.contDiff.comp h2)))).sub
      contDiff_const
  have hloss :
      ContDiff ℝ 1 (fun q : Q ↦ (β / 2) * ⟪A (q.1 * q.2.1ᵀ) - b, A (q.1 * q.2.1ᵀ) - b⟫_ℝ) :=
    contDiff_const.mul (ContDiff.inner ℝ hres hres)
  have hfun : (fun q : Q ↦ cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1) =
      fun q : Q ↦
        ⟪q.1ᵀ * q.1 + q.2.1ᵀ * q.2.1 - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ), q.2.2.1⟫_ℝ +
          (r : ℝ) +
          (β / 2) * ⟪A (q.1 * q.2.1ᵀ) - b, A (q.1 * q.2.1ᵀ) - b⟫_ℝ :=
    funext fun q ↦ by rw [cappedL1SmoothObj_def, real_inner_self_eq_norm_sq]
  rw [hfun]
  exact (hinner.add contDiff_const).add hloss

/-- Fréchet derivative of `P ↦ cappedL1SmoothObj γ A b β P P_n W` for any Hermitian `W`. -/
theorem cappedL1SmoothObj_hasFDerivAt_left {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ} (hγ : 0 < γ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : IsBoxPSD γ W) :
    HasFDerivAt (fun P ↦ cappedL1SmoothObj γ A b β P P_n W)
      (innerMatCLM (gradPm A b β P_m P_n W)) P_m :=
  (hasFDerivAt_rectNoiseObj_left (dualPenaltyScalar (cappedL1Reg γ)) A b β P_m P_n
    (isBoxPSD_iff.mp hW).1.isHermitian).congr_of_eventuallyEq
    (Eventually.of_forall fun P ↦ (cappedL1_rectNoiseObj_eq hγ A b β P P_n hW).symm)

/-- Fréchet derivative of `P ↦ cappedL1SmoothObj γ A b β P_m P W` for any Hermitian `W`. -/
theorem cappedL1SmoothObj_hasFDerivAt_right {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ} (hγ : 0 < γ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : IsBoxPSD γ W) :
    HasFDerivAt (fun P ↦ cappedL1SmoothObj γ A b β P_m P W)
      (innerMatCLM (gradPn A b β P_m P_n W)) P_n :=
  (hasFDerivAt_rectNoiseObj_right (dualPenaltyScalar (cappedL1Reg γ)) A b β P_m P_n
    (isBoxPSD_iff.mp hW).1.isHermitian).congr_of_eventuallyEq
    (Eventually.of_forall fun P ↦ (cappedL1_rectNoiseObj_eq hγ A b β P_m P hW).symm)

/-- Exact Fréchet derivative of `U ↦ cappedL1SmoothObj γ A b β P_m P_n U.1` on
`selfAdjoint (Matrix (Fin r) (Fin r) ℝ)`. -/
theorem cappedL1SmoothObj_hasFDerivAt_W {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) :
    HasFDerivAt (fun U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
        cappedL1SmoothObj γ A b β P_m P_n U.1)
      (saInnerMatCLM (P_mᵀ * P_m + P_nᵀ * P_n - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ))) W := by
  let G := P_mᵀ * P_m + P_nᵀ * P_n - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ)
  have hsub : ∀ U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ),
      cappedL1SmoothObj γ A b β P_m P_n U.1 - cappedL1SmoothObj γ A b β P_m P_n W.1 -
        saInnerMatCLM G (U - W) = 0 := fun U ↦ by
    rw [saInnerMatCLM_apply, cappedL1SmoothObj_def, cappedL1SmoothObj_def]
    change ⟪G, U.1⟫_ℝ + (r : ℝ) + (β / 2) * ‖A (P_m * P_nᵀ) - b‖ ^ 2 -
        (⟪G, W.1⟫_ℝ + (r : ℝ) + (β / 2) * ‖A (P_m * P_nᵀ) - b‖ ^ 2) -
        ⟪G, U.1 - W.1⟫_ℝ = 0
    rw [inner_sub_right]; ring
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ Filter.Eventually.of_forall fun H ↦ ?_
  have h0 := hsub (W + H)
  rw [add_sub_cancel_left] at h0
  change ‖cappedL1SmoothObj γ A b β P_m P_n (W + H).1 -
      cappedL1SmoothObj γ A b β P_m P_n W.1 - saInnerMatCLM G H‖ ≤ ε * ‖H‖
  rw [h0, norm_zero]
  exact mul_nonneg hε.le (norm_nonneg H)

/-- Exact optimality of the repaired capped-$\ell_1$ proximal-linear $W$-step
$W^+ = \mathrm{projBoxPSD}_\gamma\bigl(\hat{W} + \frac{1}{L_k}(\frac{1}{\gamma} I - X)\bigr)$
for both the quadratic surrogate and the capped-$\ell_1$ objective `rectNoiseObj` plus
$\frac{L_k}{2}\|W - \hat{W}\|_F^2$. -/
theorem cappedL1_proxLinearWStep_isMinOn {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ L_k : ℝ} (hγ : 0 < γ) (hL : 0 < L_k)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    {W_hat U : Matrix (Fin r) (Fin r) ℝ} (hW_hat : W_hat.IsHermitian) (hU : IsBoxPSD γ U) :
    let X := P_mᵀ * P_m + P_nᵀ * P_n
    let W_next := projBoxPSD γ
      (W_hat + (1 / L_k) • ((1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ) - X))
    IsBoxPSD γ W_next ∧
      ⟪X - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ), W_next - W_hat⟫_ℝ +
        (L_k / 2) * ‖W_next - W_hat‖ ^ 2 + (L_k / 2) * ‖W_next - U‖ ^ 2 ≤
        ⟪X - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ), U - W_hat⟫_ℝ +
          (L_k / 2) * ‖U - W_hat‖ ^ 2 ∧
      rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β P_m P_n W_next +
        (L_k / 2) * ‖W_next - W_hat‖ ^ 2 + (L_k / 2) * ‖W_next - U‖ ^ 2 ≤
        rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β P_m P_n U +
          (L_k / 2) * ‖U - W_hat‖ ^ 2 := by
  dsimp only
  let X := P_mᵀ * P_m + P_nᵀ * P_n
  let G := X - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ)
  have hX : X.IsHermitian := by
    have h1 : (P_mᵀ * P_m).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self P_m
    have h2 : (P_nᵀ * P_n).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self P_n
    exact (h1.add h2).isHermitian
  have hG : G.IsHermitian := hX.sub (isHermitian_smul_real isHermitian_one)
  have harg : W_hat + (1 / L_k) • ((1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ) - X) =
      W_hat - (1 / L_k) • G := by
    ext i j; simp [G]; ring
  rw [harg]
  obtain ⟨hbox, _, hmin_strong, _⟩ :=
    projBoxPSD_isMinOn_proxLinear hγ.le hL hW_hat hG hU
  refine ⟨hbox, hmin_strong, ?_⟩
  rw [cappedL1_rectNoiseObj_eq hγ A b β P_m P_n hbox,
    cappedL1_rectNoiseObj_eq hγ A b β P_m P_n hU, cappedL1SmoothObj_def, cappedL1SmoothObj_def]
  have hlin : ⟪G, projBoxPSD γ (W_hat - (1 / L_k) • G)⟫_ℝ - ⟪G, U⟫_ℝ =
      ⟪G, projBoxPSD γ (W_hat - (1 / L_k) • G) - W_hat⟫_ℝ - ⟪G, U - W_hat⟫_ℝ := by
    rw [← inner_sub_right, ← inner_sub_right]
    simp only [sub_sub_sub_cancel_right]
  dsimp only [G] at hlin hmin_strong ⊢
  linarith

/-! ### Section 3: Refutations of `manuscript.tex:1155` and `manuscript.tex:1173` -/

/-- **Refutation of the printed capped-$\ell_1$ update (`manuscript.tex:1173`)**:
the literal display $W^{k+1} = \mathrm{proj}_{0 \preceq W \preceq I}\bigl(W^k + \frac{1}{L^k}
(X^{k+1} + \gamma I) + w^k(W^k - W^{k-1})\bigr)$ commits both a gradient sign/scale error and a
box upper-bound error (`I` vs. `\gamma I`):
1. At $m = n = r = 1, \gamma = 2, L^k = 1, w^k = 0, W^k = 0, P_m = 2 I_1, P_n = 0, A = 0$, the
   repaired update returns `0` with optimal objective `1`, whereas the printed update returns `1`,
   strictly increasing the objective to `9 / 2 > 1`.
2. At $X = 0, \gamma = 2, L^k = 1, w^k = 0, W^k = 2 I_1$, the repaired box contains `2 I_1`
   whereas the printed box `0 ⪯ W ⪯ I` excludes `2 I_1`. -/
theorem unrepaired_cappedL1_proxLinear_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ := 0
    let γ : ℝ := 2
    let L_k : ℝ := 1
    let P_m : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let P_n : Matrix (Fin 1) (Fin 1) ℝ := 0
    let X : Matrix (Fin 1) (Fin 1) ℝ := P_mᵀ * P_m + P_nᵀ * P_n
    let W_hat : Matrix (Fin 1) (Fin 1) ℝ := 0
    let W_repaired := projBoxPSD γ
      (W_hat + (1 / L_k) • ((1 / γ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - X))
    let W_printed := projBoxPSD 1
      (W_hat + (1 / L_k) • (X + γ • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    W_repaired = 0 ∧ W_printed = 1 ∧
      rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A 0 0 P_m P_n W_repaired = 1 ∧
      rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A 0 0 P_m P_n W_printed = 9 / 2 ∧
      rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A 0 0 P_m P_n W_repaired <
        rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A 0 0 P_m P_n W_printed ∧
      let W_box := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
      IsBoxPSD γ W_box ∧ ¬ IsBoxPSD 1 W_box := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ := 0
  let γ : ℝ := 2
  let P_m : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let P_n : Matrix (Fin 1) (Fin 1) ℝ := 0
  let X : Matrix (Fin 1) (Fin 1) ℝ := P_mᵀ * P_m + P_nᵀ * P_n
  let W_hat : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hdiag (c : ℝ) : c • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  have hproj_scalar (κ c : ℝ) : projBoxPSD κ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      min (max c 0) κ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    let Z := c • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hZh : Z.IsHermitian := isHermitian_smul_real isHermitian_one
    rw [projBoxPSD_of_isHermitian κ hZh]
    let V := orderedEigvecs hZh
    have hV : Vᵀ * V = 1 := orderedEigvecs_transpose_mul_self hZh
    have hVV : V * Vᵀ = 1 := orderedEigvecs_mul_transpose_self hZh
    have hlam : ∀ i : Fin 1, orderedEigval hZh i = c := fun i ↦ by
      have hspec := spectral_decomp_orderedEigvecs hZh
      have hZ_eq : Vᵀ * Z * V = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        dsimp only [Z]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
      have hdiag_eq :
          Matrix.diagonal (orderedEigval hZh) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        calc Matrix.diagonal (orderedEigval hZh)
            = (Vᵀ * V) * Matrix.diagonal (orderedEigval hZh) * (Vᵀ * V) := by
                rw [hV, Matrix.one_mul, Matrix.mul_one]
          _ = Vᵀ * (V * Matrix.diagonal (orderedEigval hZh) * Vᵀ) * V := by
                simp only [Matrix.mul_assoc]
          _ = Vᵀ * Z * V := by rw [← hspec]
          _ = c • 1 := hZ_eq
      have hii := congrFun (congrFun hdiag_eq i) i
      simpa using hii
    have hd_eq : Matrix.diagonal (fun i ↦ min (max (orderedEigval hZh i) 0) κ) =
        min (max c 0) κ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [hlam]
    change V * Matrix.diagonal _ * Vᵀ = _
    rw [hd_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
  have hX_eq : X = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [X, P_m, P_n]; norm_num
  have hrep : projBoxPSD γ (W_hat + (1 / (1 : ℝ)) • ((1 / γ) • 1 - X)) = 0 := by
    rw [hX_eq, show W_hat + (1 / (1 : ℝ)) • ((1 / γ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (4 : ℝ) • 1) = (-7 / 2 : ℝ) • 1 by
      dsimp only [W_hat, γ]; ext i j; simp; ring, hproj_scalar]
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp; norm_num
  have hpri : projBoxPSD 1 (W_hat + (1 / (1 : ℝ)) • (X + γ • 1)) = 1 := by
    rw [hX_eq, show W_hat + (1 / (1 : ℝ)) • ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        γ • 1) = (6 : ℝ) • 1 by
      dsimp only [W_hat, γ]; ext i j; simp; ring, hproj_scalar]
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  have h0_box : IsBoxPSD γ (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show (0 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ 0) by ext; simp,
      isBoxPSD_diagonal_iff]
    intro _; exact ⟨le_rfl, by norm_num [γ]⟩
  have h1_box : IsBoxPSD γ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ 1) by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp, isBoxPSD_diagonal_iff]
    intro _; exact ⟨zero_le_one, by norm_num [γ]⟩
  have hobj_rep : rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A 0 0 P_m P_n 0 = 1 := by
    rw [cappedL1_rectNoiseObj_eq (by norm_num [γ] : (0 : ℝ) < γ) A 0 0 P_m P_n h0_box,
      cappedL1SmoothObj_def]
    simp [A]
  have hobj_pri : rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A 0 0 P_m P_n 1 = 9 / 2 := by
    rw [cappedL1_rectNoiseObj_eq (by norm_num [γ] : (0 : ℝ) < γ) A 0 0 P_m P_n h1_box,
      cappedL1SmoothObj_def, show P_mᵀ * P_m + P_nᵀ * P_n = X from rfl, hX_eq,
      mat_inner_sub_left', mat_inner_smul_left', mat_inner_smul_left', inner_one_eq_trace]
    simp [A, γ]; norm_num
  have hbox2 : IsBoxPSD γ ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hdiag, isBoxPSD_diagonal_iff]; intro _; norm_num [γ]
  have hnot1 : ¬ IsBoxPSD 1 ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hdiag, isBoxPSD_diagonal_iff]; intro h; linarith [(h 0).2]
  refine ⟨hrep, hpri, ?_, ?_, ?_, hbox2, hnot1⟩
  · change rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A 0 0 P_m P_n _ = 1
    rw [hrep]; exact hobj_rep
  · change rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A 0 0 P_m P_n _ = 9 / 2
    rw [hpri]; exact hobj_pri
  · change rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A 0 0 P_m P_n _ <
        rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A 0 0 P_m P_n _
    rw [hrep, hpri, hobj_rep, hobj_pri]; norm_num

/-- **Refutation of the printed proximal typo (`manuscript.tex:1155`, `\label{eqn:prox_update}`)**:
adding $\frac{L}{2}\|x_{\mathrm{prev}} - x_{\mathrm{prev2}}\|^2$ is independent of the decision
variable $x$, so when $f \equiv 0$, $x_{\mathrm{prev}} = 1$, $x_{\mathrm{prev2}} = 0$, $L = 2$, any
$x$ (including $x = 2 \ne 1$) minimizes the printed expression whereas the true proximal objective
$(L / 2)\|x - x_{\mathrm{prev}}\|^2$ has unique minimizer $x = 1$. -/
theorem unrepaired_prox_update_indep_of_var :
    let f : ℝ → ℝ := fun _ ↦ 0
    let L : ℝ := 2
    let x_prev : ℝ := 1
    let x_prev2 : ℝ := 0
    (∀ x y : ℝ, f x + (L / 2) * ‖x_prev - x_prev2‖ ^ 2 =
      f y + (L / 2) * ‖x_prev - x_prev2‖ ^ 2) ∧
      (∀ x : ℝ, (x = x_prev ↔
        ∀ y : ℝ, f x + (L / 2) * ‖x - x_prev‖ ^ 2 ≤ f y + (L / 2) * ‖y - x_prev‖ ^ 2)) := by
  dsimp only
  refine ⟨fun _ _ ↦ rfl, fun x ↦ ⟨fun hx y ↦ ?_, fun hmin ↦ ?_⟩⟩
  · subst hx
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    positivity
  · have h1 := hmin 1
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, zero_add] at h1
    have hsq : ‖x - 1‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
    exact hsq

end Papers.arxiv_2006_07702
