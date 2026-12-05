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

public import Papers.arxiv_2006_07702.ConcaveRegularizers
public import Papers.arxiv_2006_07702.RegularizerFamilies
public import Papers.arxiv_2006_07702.SpectralCalculus
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Biconvex SDP Equivalence, KKT Correspondence, and SDPCC Reformulation

Matrix Fenchel--Young duality, global minimization equivalence between the nonconvex spectral
relaxation (`\label{eqn:generalizedRelaxation}`) and the biconvex semidefinite program
(`\label{eqn:linearizedinX}`), full KKT point correspondence (`\label{prop:linearizeInX}`),
and SDP with complementarity constraints (`\label{eqn:SDPCC}`, `\label{eqn:SDPCC_penalty}`) for
`arXiv:2006.07702v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_07702.mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn`,
  `Papers.arxiv_2006_07702.exists_mem_spectralSuperdiff`,
  `Papers.arxiv_2006_07702.isBoxPSD_and_hasEigenvaluesIn_dom_iff`: spectral superdifferential
  existence and dual box-domain characterization.
* `Papers.arxiv_2006_07702.spectralSum_le_inner_add_spectralSum`,
  `Papers.arxiv_2006_07702.eq_inner_add_spectralSum_of_mem_spectralSuperdiff`,
  `Papers.arxiv_2006_07702.mem_spectralSuperdiff_of_eq_inner_add_spectralSum`,
  `Papers.arxiv_2006_07702.isMinOn_biconvexSDPObj_iff`: matrix Fenchel--Young duality and
  global minimization equivalence.
* `Papers.arxiv_2006_07702.IsGenRelaxKKT.to_isBiconvexSDPKKT`,
  `Papers.arxiv_2006_07702.IsBiconvexSDPKKT.to_isGenRelaxKKT`,
  `Papers.arxiv_2006_07702.isGenRelaxKKT_iff_exists_isBiconvexSDPKKT`,
  `Papers.arxiv_2006_07702.exists_cappedL1_kkt_nonzero_eig_upper_bound`: Proposition 1 KKT
  equivalence without extra differentiability or $\partial g(\kappa) = \{0\}$ assumptions.
* `Papers.arxiv_2006_07702.sdpccPenaltyObj_eq_biconvexSDPObj_cappedL1`,
  `Papers.arxiv_2006_07702.sdpccPenaltyObj_scale_counterexample`,
  `Papers.arxiv_2006_07702.tableTwo_traceInverse_and_schattenP_counterexamples`: Remark 1 and
  Table 2 corrections and counterexamples.

## Source correspondence

* Section 2, Proposition 1 (`manuscript.tex:293-313, 679-727`, `\label{prop:linearizeInX}`).
* Section 2, Remark 1 (`manuscript.tex:316-345`, `\label{eqn:SDPCC}`,
  `\label{eqn:SDPCC_penalty}`).
* Table 2 (`manuscript.tex:735-749`, `\label{table:functionsG}`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for details on `manuscript.tex:344` (`W = \gamma U` vs.
`W = (1/\gamma) U`), `manuscript.tex:713` (`\partial g(\kappa) = \{0\}` refuted by
`exists_cappedL1_kkt_nonzero_eig_upper_bound`), and Table 2 entries (`manuscript.tex:740, 743`).
-/

public section

namespace Papers.arxiv_2006_07702

open Matrix Optimization Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Algebraic and Concave-Subdifferential Helpers -/

private lemma diagonal_neg_eq {n : ℕ} (d : Fin n → ℝ) : diagonal (-d) = -diagonal d := by
  ext i j; by_cases h : i = j <;> simp [h]

private lemma conj_diagonal_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (d : Fin n → ℝ) : Qᵀ * (Q * diagonal d * Qᵀ) * Q = diagonal d := by
  calc Qᵀ * (Q * diagonal d * Qᵀ) * Q = (Qᵀ * Q) * diagonal d * (Qᵀ * Q) := by
        simp only [Matrix.mul_assoc]
    _ = diagonal d := by rw [hQ, Matrix.one_mul, Matrix.mul_one]

private lemma frobenius_inner_smul_right {m n : Type*} [Fintype m] [Fintype n] (r : ℝ)
    (A B : Matrix m n ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_left_comm]

private lemma frobenius_inner_conj_diagonal_same {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) (d b : Fin n → ℝ) :
    ⟪V * diagonal d * Vᵀ, V * diagonal b * Vᵀ⟫_ℝ = ∑ i : Fin n, d i * b i := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
  have htr : ((V * diagonal d * Vᵀ)ᵀ * (V * diagonal b * Vᵀ)).trace =
      (diagonal d * diagonal b).trace := by
    rw [show (V * diagonal d * Vᵀ)ᵀ * (V * diagonal b * Vᵀ) =
          V * (diagonal d * (Vᵀ * V) * diagonal b) * Vᵀ by
        simp [transpose_mul, diagonal_transpose, Matrix.mul_assoc],
      hV, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [htr, diagonal_mul_diagonal]; simp [Matrix.trace, Matrix.diag_apply]

private lemma nonneg_of_posSemidef_conj_diagonal {n : ℕ} {X Q : Matrix (Fin n) (Fin n) ℝ}
    {a : Fin n → ℝ} (hX : X.PosSemidef) (hQ : Qᵀ * Q = 1)
    (hX_eq : X = Q * diagonal a * Qᵀ) : ∀ i, 0 ≤ a i := by
  have hdiag : (diagonal a).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same Q
    rw [conjTranspose_eq_transpose_of_trivial, hX_eq, conj_diagonal_eq hQ] at h
    exact h
  exact posSemidef_diagonal_iff.mp hdiag

private lemma neg_mem_spectralConvexSubdiff_of_mem_spectralSuperdiff {n : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) {X W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ spectralSuperdiff ρ X) :
    (-X) ∈ spectralConvexSubdiff (regInvSlopeDom ρ) (dualPenaltyScalar ρ) W := by
  rcases mem_spectralSuperdiff_iff.mp hW with ⟨V, lam, y, hV, hlam, rfl, hy, rfl⟩
  refine mem_spectralConvexSubdiff_iff.mpr ⟨V, y, -lam, hV,
    fun i ↦ (mem_regInvSlopeBarDom_iff.mp (mem_regInvSlopeBarDom_of_mem_regSubdiff (hy i))).1,
    rfl, fun i ↦ ?_, by rw [diagonal_neg_eq, Matrix.mul_neg, Matrix.neg_mul]⟩
  have hy_dom := (mem_regInvSlopeBarDom_iff.mp (mem_regInvSlopeBarDom_of_mem_regSubdiff (hy i))).1
  rw [convexSubdiffOn_dualPenaltyScalar_eq hρ hy_dom]
  exact ⟨lam i, hlam i, (mem_regSubdiff_iff.mp (hy i)).1, rfl⟩

private lemma convex_convexSubdiffOn (S : Set ℝ) (g : ℝ → ℝ) (w : ℝ) :
    Convex ℝ (convexSubdiffOn S g w) := by
  intro ξ₁ h₁ ξ₂ h₂ a b ha hb hab
  rw [mem_convexSubdiffOn_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1, fun u hu ↦ ?_⟩
  simp only [smul_eq_mul]
  have hgw : a * g w + b * g w = g w := by linear_combination g w * hab
  have hgu : a * g u + b * g u = g u := by linear_combination g u * hab
  linarith [mul_le_mul_of_nonneg_left (h₁.2 u hu) ha, mul_le_mul_of_nonneg_left (h₂.2 u hu) hb]

private lemma zero_mem_concaveSubdiffIci_of_le {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    {x₀ a : ℝ} (hx₀ : 0 ≤ x₀) (hmem : (0 : ℝ) ∈ concaveSubdiffIci ρ x₀) (hle : x₀ ≤ a) :
    (0 : ℝ) ∈ concaveSubdiffIci ρ a := by
  rw [mem_concaveSubdiffIci_iff] at hmem ⊢
  refine ⟨hx₀.trans hle, fun y hy ↦ ?_⟩
  linarith [hmem.2 y hy,
    (isConcaveRegularizer_iff.mp hρ).2.2.1 (mem_Ici.mpr hx₀) (mem_Ici.mpr (hx₀.trans hle)) hle]

private lemma regKappa_mem_concaveSubdiffIci_of_le {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    {a x₀ : ℝ} (ha : 0 ≤ a) (hax : a ≤ x₀)
    (hmem : regKappa ρ ∈ concaveSubdiffIci ρ x₀) :
    regKappa ρ ∈ concaveSubdiffIci ρ a := by
  have hκ0 : regKappa ρ ∈ concaveSubdiffIci ρ 0 := by rw [concaveSubdiffIci_zero hρ]; exact le_rfl
  rcases eq_or_lt_of_le ha with rfl | hapos
  · exact hκ0
  · have hxpos : 0 < x₀ := hapos.trans_le hax
    have h0 : ρ 0 = 0 := (isConcaveRegularizer_iff.mp hρ).2.2.2.1
    have hupper : ρ a ≤ regKappa ρ * a := by
      linarith [(mem_concaveSubdiffIci_iff.mp hκ0).2 a ha]
    have hlower_x : regKappa ρ * x₀ ≤ ρ x₀ := by
      linarith [(mem_concaveSubdiffIci_iff.mp hmem).2 0 le_rfl]
    set t : ℝ := a / x₀
    have ht0 : 0 ≤ t := div_nonneg ha hxpos.le
    have hmid := (isConcaveRegularizer_iff.mp hρ).2.1.2 (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (ha.trans hax)) (sub_nonneg.mpr ((div_le_one hxpos).mpr hax)) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, h0] at hmid
    rw [show t * x₀ = a from div_mul_cancel₀ a hxpos.ne'] at hmid
    have hlower : regKappa ρ * a ≤ ρ a := by
      calc regKappa ρ * a = t * (regKappa ρ * x₀) := by dsimp [t]; field_simp [hxpos.ne']
        _ ≤ t * ρ x₀ := mul_le_mul_of_nonneg_left hlower_x ht0
        _ ≤ ρ a := hmid
    have hρa : ρ a = regKappa ρ * a := le_antisymm hupper hlower
    refine mem_concaveSubdiffIci_iff.mpr ⟨ha, fun y hy ↦ ?_⟩
    linarith [(mem_concaveSubdiffIci_iff.mp hκ0).2 y hy]

private lemma conj_convexSubdiffOn_diag {n : ℕ} {S : Set ℝ} {g : ℝ → ℝ}
    {V Q : Matrix (Fin n) (Fin n) ℝ} {w z b_eig : Fin n → ℝ} (hV : Vᵀ * V = 1) (hQ : Qᵀ * Q = 1)
    (hW_eq : V * diagonal w * Vᵀ = Q * diagonal b_eig * Qᵀ)
    (hz : ∀ i : Fin n, z i ∈ convexSubdiffOn S g (w i)) (i : Fin n) :
    (Qᵀ * (V * diagonal z * Vᵀ) * Q) i i ∈ convexSubdiffOn S g (b_eig i) := by
  let P : Matrix (Fin n) (Fin n) ℝ := Vᵀ * Q
  have hPtP : Pᵀ * P = 1 := by
    calc Pᵀ * P = Qᵀ * (V * Vᵀ) * Q := by simp [P, transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [mul_transpose_self_of_transpose_mul_self hV, Matrix.mul_one, hQ]
  have hdiag_P : diagonal w * P = P * diagonal b_eig := by
    calc diagonal w * P = Vᵀ * ((V * diagonal w * Vᵀ) * Q) := by
          simp only [P, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
      _ = Vᵀ * (Q * diagonal b_eig * (Qᵀ * Q)) := by rw [hW_eq]; simp only [Matrix.mul_assoc]
      _ = P * diagonal b_eig := by rw [hQ, Matrix.mul_one]; simp only [P, Matrix.mul_assoc]
  have hMZ_entry : (Qᵀ * (V * diagonal z * Vᵀ) * Q) i i = ∑ k : Fin n, (P k i) ^ 2 * z k := by
    rw [show Qᵀ * (V * diagonal z * Vᵀ) * Q = Pᵀ * diagonal z * P by
        simp only [P, transpose_mul, transpose_transpose, Matrix.mul_assoc],
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply]; simp only [transpose_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hcol_sum : ∑ k : Fin n, (P k i) ^ 2 = 1 := by
    have hii := congrFun (congrFun hPtP i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
    simpa only [transpose_apply, sq] using hii
  let t : Finset (Fin n) := Finset.univ.filter fun k ↦ P k i ≠ 0
  have ht_sum : ∑ k ∈ t, (P k i) ^ 2 = 1 := by
    rw [← hcol_sum]; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; simp [hk]
  have ht_entry : (Qᵀ * (V * diagonal z * Vᵀ) * Q) i i = ∑ k ∈ t, (P k i) ^ 2 • z k := by
    rw [hMZ_entry]; symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; simp [hk]
  rw [ht_entry]
  refine (convex_convexSubdiffOn _ _ _).sum_mem (fun _ _ ↦ sq_nonneg _) ht_sum fun k hk ↦ ?_
  have hki := congrFun (congrFun hdiag_P k) i
  rw [diagonal_mul, mul_diagonal] at hki
  have hwk : w k = b_eig i := mul_right_cancel₀ (Finset.mem_filter.mp hk).2 (by linarith)
  rw [← hwk]; exact hz k

/-! ### 1. Spectral Superdifferential Existence & Feasibility -/

/-- Any element $W \in \partial \rho(X)$ satisfies the Loewner box constraint
$0 \preceq W \preceq \kappa I$ and has all eigenvalues in both $\bar{J}$ and $J$. -/
theorem mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn {n : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) {X W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ spectralSuperdiff ρ X) :
    IsBoxPSD (regKappa ρ) W ∧
      HasEigenvaluesIn (regInvSlopeBarDom ρ) W ∧
      HasEigenvaluesIn (regInvSlopeDom ρ) W := by
  rcases mem_spectralSuperdiff_iff.mp hW with ⟨V, _, y, hV, _, _, hy, rfl⟩
  have hmono := (isConcaveRegularizer_iff.mp hρ).2.2.1
  have hbox : IsBoxPSD (regKappa ρ) (V * diagonal y * Vᵀ) := by
    rw [isBoxPSD_conj_iff hV, isBoxPSD_diagonal_iff]
    exact fun i ↦ ⟨nonneg_of_mem_concaveSubdiffIci hmono (mem_regSubdiff_iff.mp (hy i)).1,
      (mem_regSubdiff_iff.mp (hy i)).2⟩
  exact ⟨hbox,
    (hasEigenvaluesIn_conj_iff hV).mpr <|
      hasEigenvaluesIn_diagonal_iff.mpr fun i ↦ mem_regInvSlopeBarDom_of_mem_regSubdiff (hy i),
    (hasEigenvaluesIn_conj_iff hV).mpr <| hasEigenvaluesIn_diagonal_iff.mpr fun i ↦
      (mem_regInvSlopeBarDom_iff.mp (mem_regInvSlopeBarDom_of_mem_regSubdiff (hy i))).1⟩

/-- For any positive semidefinite matrix $X$, there exists $W \in \partial \rho(X)$ such that
$-X \in \partial G(W)$. -/
theorem exists_mem_spectralSuperdiff {n : ℕ} {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    ∃ W ∈ spectralSuperdiff ρ X,
      (-X) ∈ spectralConvexSubdiff (regInvSlopeDom ρ) (dualPenaltyScalar ρ) W := by
  let V := orderedEigvecs hX.isHermitian
  let lam := orderedEigval hX.isHermitian
  have hV : Vᵀ * V = 1 := orderedEigvecs_transpose_mul_self hX.isHermitian
  have hX_eq : X = V * diagonal lam * Vᵀ := spectral_decomp_orderedEigvecs hX.isHermitian
  have hlam : ∀ i : Fin n, 0 ≤ lam i := fun i ↦ by
    dsimp only [lam]; rw [orderedEigval_def]; exact hX.eigenvalues₀_nonneg _
  choose w hw_reg hw_sub using fun i : Fin n ↦
    exists_mem_regSubdiff_neg_mem_convexSubdiffOn hρ (hlam i)
  refine ⟨V * diagonal w * Vᵀ,
    mem_spectralSuperdiff_iff.mpr ⟨V, lam, w, hV, hlam, hX_eq, hw_reg, rfl⟩,
    mem_spectralConvexSubdiff_iff.mpr ⟨V, w, -lam, hV, fun i ↦
      (mem_regInvSlopeBarDom_iff.mp (mem_regInvSlopeBarDom_of_mem_regSubdiff (hw_reg i))).1,
      rfl, hw_sub, by rw [diagonal_neg_eq, Matrix.mul_neg, Matrix.neg_mul, ← hX_eq]⟩⟩

/-- Under Assumption 1, the Loewner box constraint $0 \preceq W \preceq \kappa I$ together with
eigenvalue membership in $J$ is equivalent to eigenvalue membership in $\bar{J}$. -/
theorem isBoxPSD_and_hasEigenvaluesIn_dom_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) {W : Matrix ι ι ℝ} :
    IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W ↔
      HasEigenvaluesIn (regInvSlopeBarDom ρ) W := by
  rw [isBoxPSD_iff_hasEigenvaluesIn_Icc, hasEigenvaluesIn_iff, hasEigenvaluesIn_iff,
    hasEigenvaluesIn_iff]
  refine ⟨fun ⟨⟨hW₁, hm₁⟩, ⟨hW₂, hm₂⟩⟩ ↦ ⟨hW₁, fun i ↦ ?_⟩, fun ⟨hW, hm⟩ ↦ ?_⟩
  · obtain rfl : hW₁ = hW₂ := Subsingleton.elim _ _
    exact mem_regInvSlopeBarDom_iff.mpr ⟨hm₂ i, (hm₁ i).2⟩
  · refine ⟨⟨hW, fun i ↦ ?_⟩, ⟨hW, fun i ↦ (mem_regInvSlopeBarDom_iff.mp (hm i)).1⟩⟩
    have hmi := mem_regInvSlopeBarDom_iff.mp (hm i)
    exact ⟨(regBeta_nonneg hρ).trans (regInvSlopeDom_subset_Ici_regBeta hρ hmi.1), hmi.2⟩

/-! ### 2. Matrix Fenchel--Young Duality and Global Minimization Equivalence -/

/-- Exact matrix Fenchel--Young equality $\sum_i \rho(\lambda_i(X)) = \langle X, W \rangle +
G(W)$ whenever $W \in \partial \rho(X)$. -/
theorem eq_inner_add_spectralSum_of_mem_spectralSuperdiff {n : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) {X W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ spectralSuperdiff ρ X) :
    spectralSum ρ X = ⟪X, W⟫_ℝ + spectralSum (dualPenaltyScalar ρ) W := by
  rcases mem_spectralSuperdiff_iff.mp hW with ⟨V, lam, y, hV, _, rfl, hy, rfl⟩
  rw [spectralSum_conj_of_transpose_mul_self ρ hV, spectralSum_diagonal,
    spectralSum_conj_of_transpose_mul_self (dualPenaltyScalar ρ) hV, spectralSum_diagonal,
    frobenius_inner_conj_diagonal_same hV lam y, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci hρ (mem_regSubdiff_iff.mp (hy i)).1

/-- Matrix Fenchel--Young inequality $\sum_i \rho(\lambda_i(X)) \le \langle X, W \rangle + G(W)$
for all $X \succeq 0$ and $W$ with eigenvalues in $J$. -/
theorem spectralSum_le_inner_add_spectralSum {n : ℕ} {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    {X W : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef)
    (hW : HasEigenvaluesIn (regInvSlopeDom ρ) W) :
    spectralSum ρ X ≤ ⟪X, W⟫_ℝ + spectralSum (dualPenaltyScalar ρ) W := by
  obtain ⟨W₀, hW₀_sup, hW₀_sub⟩ := exists_mem_spectralSuperdiff hρ hX
  have heq := eq_inner_add_spectralSum_of_mem_spectralSuperdiff hρ hW₀_sup
  have hsub := mem_spectralConvexSubdiff_imp_subgrad hW₀_sub hW
  rw [inner_neg_left, inner_sub_right] at hsub
  linarith

/-- Converse matrix Fenchel--Young characterization: equality $\sum_i \rho(\lambda_i(X)) =
\langle X, W \rangle + G(W)$ for feasible $X \succeq 0$ and $W$ with $0 \preceq W \preceq \kappa
I$, eigenvalues in $J$, forces $W \in \partial \rho(X)$. -/
theorem mem_spectralSuperdiff_of_eq_inner_add_spectralSum {n : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) {X W : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef)
    (hW_box : IsBoxPSD (regKappa ρ) W) (hW_dom : HasEigenvaluesIn (regInvSlopeDom ρ) W)
    (heq : spectralSum ρ X = ⟪X, W⟫_ℝ + spectralSum (dualPenaltyScalar ρ) W) :
    W ∈ spectralSuperdiff ρ X := by
  have hW_herm : W.IsHermitian := (hasEigenvaluesIn_iff.mp hW_dom).1
  have hcomm : X * W = W * X := commute_of_orbital_inner_min hX.isHermitian hW_herm fun Q hQ ↦ by
    have hle := spectralSum_le_inner_add_spectralSum hρ hX
      ((hasEigenvaluesIn_conj_iff hQ).mpr hW_dom)
    rw [spectralSum_conj_of_transpose_mul_self (dualPenaltyScalar ρ) hQ] at hle
    linarith
  obtain ⟨Q, a, b, hQ, hX_eq, hW_eq⟩ :=
    exists_simultaneous_diag_of_commute hX.isHermitian hW_herm hcomm
  have ha_nn : ∀ i : Fin n, 0 ≤ a i := nonneg_of_posSemidef_conj_diagonal hX hQ hX_eq
  have hb_bar : ∀ i : Fin n, b i ∈ regInvSlopeBarDom ρ := by
    have hW_bar := (isBoxPSD_and_hasEigenvaluesIn_dom_iff hρ).mp ⟨hW_box, hW_dom⟩
    rw [hW_eq, hasEigenvaluesIn_conj_iff hQ, hasEigenvaluesIn_diagonal_iff] at hW_bar
    exact hW_bar
  have hsum_eq :
      ∑ i : Fin n, (a i * b i + dualPenaltyScalar ρ (b i) - ρ (a i)) = 0 := by
    have heq' := heq
    rw [hX_eq, hW_eq, spectralSum_conj_of_transpose_mul_self ρ hQ, spectralSum_diagonal,
      spectralSum_conj_of_transpose_mul_self (dualPenaltyScalar ρ) hQ, spectralSum_diagonal,
      frobenius_inner_conj_diagonal_same hQ a b] at heq'
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr
    (le_mul_add_dualPenaltyScalar hρ (ha_nn i) (mem_regInvSlopeBarDom_iff.mp (hb_bar i)).1)).mp
      hsum_eq
  refine mem_spectralSuperdiff_iff.mpr ⟨Q, a, b, hQ, ha_nn, hX_eq, fun i ↦ ?_, hW_eq⟩
  exact (eq_mul_add_dualPenaltyScalar_iff hρ (ha_nn i) (hb_bar i)).mp
    (by linarith [hterm_zero i (Finset.mem_univ i)])

private lemma isMinOn_biconvexSDPObj_of_genRelax {n : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) {S_X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hSX : S_X ⊆ {X : Matrix (Fin n) (Fin n) ℝ | X.PosSemidef})
    (φ : Matrix (Fin n) (Fin n) ℝ → ℝ) {Xstar Wstar : Matrix (Fin n) (Fin n) ℝ}
    (hXstar : Xstar ∈ S_X) (hmin : IsMinOn (genRelaxObj ρ φ) S_X Xstar)
    (hWstar : Wstar ∈ spectralSuperdiff ρ Xstar) :
    let S_W : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {W | IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W}
    (Xstar, Wstar) ∈ S_X ×ˢ S_W ∧
      IsMinOn (fun p ↦ biconvexSDPObj (dualPenaltyScalar ρ) φ p.1 p.2)
        (S_X ×ˢ S_W) (Xstar, Wstar) ∧
      biconvexSDPObj (dualPenaltyScalar ρ) φ Xstar Wstar = genRelaxObj ρ φ Xstar := by
  have hWstar_feas := mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn hρ hWstar
  have hobj_eq : biconvexSDPObj (dualPenaltyScalar ρ) φ Xstar Wstar = genRelaxObj ρ φ Xstar := by
    rw [biconvexSDPObj_def, genRelaxObj_def,
      eq_inner_add_spectralSum_of_mem_spectralSuperdiff hρ hWstar]
  refine ⟨⟨hXstar, hWstar_feas.1, hWstar_feas.2.2⟩, fun ⟨X, W⟩ ⟨hX, hW⟩ ↦ ?_, hobj_eq⟩
  change biconvexSDPObj (dualPenaltyScalar ρ) φ Xstar Wstar ≤
    biconvexSDPObj (dualPenaltyScalar ρ) φ X W
  rw [hobj_eq, genRelaxObj_def, biconvexSDPObj_def]
  have h1 : genRelaxObj ρ φ Xstar ≤ genRelaxObj ρ φ X := hmin hX
  rw [genRelaxObj_def, genRelaxObj_def] at h1
  linarith [spectralSum_le_inner_add_spectralSum hρ (hSX hX) hW.2]

private lemma isMinOn_genRelax_of_biconvexSDPObj {n : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) {S_X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hSX : S_X ⊆ {X : Matrix (Fin n) (Fin n) ℝ | X.PosSemidef})
    (φ : Matrix (Fin n) (Fin n) ℝ → ℝ) {Xstar Wstar : Matrix (Fin n) (Fin n) ℝ}
    (hXstar : Xstar ∈ S_X)
    (hWstar : Wstar ∈ {W | IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W})
    (hmin : IsMinOn (fun p ↦ biconvexSDPObj (dualPenaltyScalar ρ) φ p.1 p.2)
      (S_X ×ˢ {W | IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W})
      (Xstar, Wstar)) :
    IsMinOn (genRelaxObj ρ φ) S_X Xstar ∧
      Wstar ∈ spectralSuperdiff ρ Xstar ∧
      biconvexSDPObj (dualPenaltyScalar ρ) φ Xstar Wstar = genRelaxObj ρ φ Xstar := by
  obtain ⟨W₀, hW₀_sup, _⟩ := exists_mem_spectralSuperdiff hρ (hSX hXstar)
  have hW₀_feas := mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn hρ hW₀_sup
  have hle_W₀ := hmin (Set.mk_mem_prod hXstar ⟨hW₀_feas.1, hW₀_feas.2.2⟩)
  change biconvexSDPObj (dualPenaltyScalar ρ) φ Xstar Wstar ≤
    biconvexSDPObj (dualPenaltyScalar ρ) φ Xstar W₀ at hle_W₀
  have hW₀_eq : biconvexSDPObj (dualPenaltyScalar ρ) φ Xstar W₀ = genRelaxObj ρ φ Xstar := by
    rw [biconvexSDPObj_def, genRelaxObj_def,
      eq_inner_add_spectralSum_of_mem_spectralSuperdiff hρ hW₀_sup]
  have hge := spectralSum_le_inner_add_spectralSum hρ (hSX hXstar) hWstar.2
  have hobj_eq : biconvexSDPObj (dualPenaltyScalar ρ) φ Xstar Wstar = genRelaxObj ρ φ Xstar := by
    simp only [biconvexSDPObj_def, genRelaxObj_def] at hle_W₀ hW₀_eq ⊢; linarith
  have hspec_eq :
      spectralSum ρ Xstar = ⟪Xstar, Wstar⟫_ℝ + spectralSum (dualPenaltyScalar ρ) Wstar := by
    rw [biconvexSDPObj_def, genRelaxObj_def] at hobj_eq; linarith
  refine ⟨fun X hX ↦ ?_, mem_spectralSuperdiff_of_eq_inner_add_spectralSum
    hρ (hSX hXstar) hWstar.1 hWstar.2 hspec_eq, hobj_eq⟩
  obtain ⟨W, hW_sup, _⟩ := exists_mem_spectralSuperdiff hρ (hSX hX)
  have hW_feas := mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn hρ hW_sup
  have hXW_min := hmin (Set.mk_mem_prod hX ⟨hW_feas.1, hW_feas.2.2⟩)
  change biconvexSDPObj (dualPenaltyScalar ρ) φ Xstar Wstar ≤
    biconvexSDPObj (dualPenaltyScalar ρ) φ X W at hXW_min
  have hW_eq : biconvexSDPObj (dualPenaltyScalar ρ) φ X W = genRelaxObj ρ φ X := by
    rw [biconvexSDPObj_def, genRelaxObj_def,
      eq_inner_add_spectralSum_of_mem_spectralSuperdiff hρ hW_sup]
  change genRelaxObj ρ φ Xstar ≤ genRelaxObj ρ φ X; linarith

/-- Complete global minimization equivalence between the nonconvex spectral relaxation
`\eqref{eqn:generalizedRelaxation}` and the biconvex SDP `\eqref{eqn:linearizedinX}`. -/
theorem isMinOn_biconvexSDPObj_iff {n : ℕ} {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    {S_X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hSX : S_X ⊆ {X : Matrix (Fin n) (Fin n) ℝ | X.PosSemidef})
    (φ : Matrix (Fin n) (Fin n) ℝ → ℝ) {Xstar : Matrix (Fin n) (Fin n) ℝ}
    (hXstar : Xstar ∈ S_X) :
    let S_W : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {W | IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W}
    (IsMinOn (genRelaxObj ρ φ) S_X Xstar ↔
      ∃ Wstar ∈ S_W,
        IsMinOn (fun p ↦ biconvexSDPObj (dualPenaltyScalar ρ) φ p.1 p.2)
          (S_X ×ˢ S_W) (Xstar, Wstar)) ∧
    (IsMinOn (genRelaxObj ρ φ) S_X Xstar →
      ∀ Wstar ∈ spectralSuperdiff ρ Xstar,
        (Xstar, Wstar) ∈ S_X ×ˢ S_W ∧
        IsMinOn (fun p ↦ biconvexSDPObj (dualPenaltyScalar ρ) φ p.1 p.2)
          (S_X ×ˢ S_W) (Xstar, Wstar) ∧
        biconvexSDPObj (dualPenaltyScalar ρ) φ Xstar Wstar = genRelaxObj ρ φ Xstar) ∧
    (∀ Wstar, (Xstar, Wstar) ∈ S_X ×ˢ S_W →
      IsMinOn (fun p ↦ biconvexSDPObj (dualPenaltyScalar ρ) φ p.1 p.2)
        (S_X ×ˢ S_W) (Xstar, Wstar) →
        IsMinOn (genRelaxObj ρ φ) S_X Xstar ∧
        Wstar ∈ spectralSuperdiff ρ Xstar ∧
        biconvexSDPObj (dualPenaltyScalar ρ) φ Xstar Wstar = genRelaxObj ρ φ Xstar) := by
  dsimp only
  refine ⟨⟨fun hmin ↦ ?_, fun ⟨Wstar, hWstar, hmin⟩ ↦
      (isMinOn_genRelax_of_biconvexSDPObj hρ hSX φ hXstar hWstar hmin).1⟩,
    fun hmin Wstar hWstar ↦ isMinOn_biconvexSDPObj_of_genRelax hρ hSX φ hXstar hmin hWstar,
    fun Wstar hmem hmin ↦ isMinOn_genRelax_of_biconvexSDPObj hρ hSX φ hXstar hmem.2 hmin⟩
  obtain ⟨Wstar, hWstar, _⟩ := exists_mem_spectralSuperdiff hρ (hSX hXstar)
  obtain ⟨hmem, hmin', _⟩ := isMinOn_biconvexSDPObj_of_genRelax hρ hSX φ hXstar hmin hWstar
  exact ⟨Wstar, hmem.2, hmin'⟩

/-! ### 3. Proposition 1: KKT Point Correspondence (`\label{prop:linearizeInX}`) -/

/-- Forward Proposition 1 (`\label{prop:linearizeInX}`): every KKT point $X$ of the nonconvex
relaxation `\eqref{eqn:generalizedRelaxation}` lifts to a KKT point $(X, W)$ of the biconvex
SDP `\eqref{eqn:linearizedinX}` with $W \in \partial \rho(X)$. -/
theorem IsGenRelaxKKT.to_isBiconvexSDPKKT {n : ℕ} {κEq : Type*} [Fintype κEq]
    {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    {A : κEq → Matrix (Fin n) (Fin n) ℝ} {b : κEq → ℝ}
    {gradPhi : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hKKT : IsGenRelaxKKT ρ A b gradPhi X) :
    ∃ W ∈ spectralSuperdiff ρ X,
      IsBiconvexSDPKKT (regInvSlopeDom ρ) (dualPenaltyScalar ρ) (regKappa ρ)
        A b gradPhi X W := by
  rcases isGenRelaxKKT_iff.mp hKKT with ⟨hX_feas, μ, U, hU_sup, hCompX⟩
  obtain ⟨hU_box, _, hU_dom⟩ := mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn hρ hU_sup
  refine ⟨U, hU_sup, isBiconvexSDPKKT_iff.mpr
    ⟨hX_feas, hU_box, hU_dom, μ, 0, -X,
      neg_mem_spectralConvexSubdiff_of_mem_spectralSuperdiff hρ hU_sup, ?_, hCompX, ?_⟩⟩
  · rw [add_neg_cancel, add_zero]
    exact isPSDComplement_iff.mpr
      ⟨(isBoxPSD_iff.mp hU_box).1, PosSemidef.zero, inner_zero_right _⟩
  · exact isPSDComplement_iff.mpr ⟨PosSemidef.zero, (isBoxPSD_iff.mp hU_box).2, inner_zero_left _⟩

/-- Converse Proposition 1 (`\label{prop:linearizeInX}`): for any concave regularizer $\rho$
satisfying Assumption 1 (without differentiability, strict concavity, or $\partial g(\kappa) =
\{0\}$), any KKT point $(X, W)$ of `\eqref{eqn:linearizedinX}` satisfies $W \in \partial \rho(X)$
and projects to a KKT point $X$ of `\eqref{eqn:generalizedRelaxation}`. -/
theorem IsBiconvexSDPKKT.to_isGenRelaxKKT {n : ℕ} {κEq : Type*} [Fintype κEq]
    {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    {A : κEq → Matrix (Fin n) (Fin n) ℝ} {b : κEq → ℝ}
    {gradPhi : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {X W : Matrix (Fin n) (Fin n) ℝ}
    (hKKT : IsBiconvexSDPKKT (regInvSlopeDom ρ) (dualPenaltyScalar ρ) (regKappa ρ)
      A b gradPhi X W) :
    W ∈ spectralSuperdiff ρ X ∧ IsGenRelaxKKT ρ A b gradPhi X := by
  rcases isBiconvexSDPKKT_iff.mp hKKT with
    ⟨hX_feas, hW_box, hW_dom, μ, Y, Z, hZ, hCompW, hCompX, hCompY⟩
  have hX_psd : X.PosSemidef := (mem_sdpFeasible_iff.mp hX_feas).1
  have hW_herm : W.IsHermitian := (hasEigenvaluesIn_iff.mp hW_dom).1
  rcases mem_spectralConvexSubdiff_iff.mp hZ with ⟨V, w, z, hV, _, hW_V, hz_sub, hZ_V⟩
  have hWZ : W * Z = Z * W := by
    have hdiag_comm : diagonal w * diagonal z = diagonal z * diagonal w := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j; by_cases h : i = j <;> simp [h, mul_comm]
    calc W * Z = V * (diagonal w * (Vᵀ * V) * diagonal z) * Vᵀ := by
          rw [hW_V, hZ_V]; simp only [Matrix.mul_assoc]
      _ = V * (diagonal z * (Vᵀ * V) * diagonal w) * Vᵀ := by
          rw [hV, Matrix.mul_one, hdiag_comm, Matrix.mul_one]
      _ = Z * W := by rw [hW_V, hZ_V]; simp only [Matrix.mul_assoc]
  have hWY : W * Y = Y * W := by
    have h := hCompY.mul_comm
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] at h
    simpa only [sub_sub_cancel] using (congrArg (regKappa ρ • Y - ·) h).symm
  have hXW : X * W = W * X := by
    have h := hCompW.mul_comm
    rw [mul_add, mul_add, add_mul, add_mul, hWZ, hWY] at h
    exact (add_right_cancel (add_right_cancel h)).symm
  obtain ⟨Q, a, b_eig, hQ, hX_Q, hW_Q⟩ :=
    exists_simultaneous_diag_of_commute hX_psd.isHermitian hW_herm hXW
  have hQQt : Q * Qᵀ = 1 := mul_transpose_self_of_transpose_mul_self hQ
  have ha_nn : ∀ i : Fin n, 0 ≤ a i := nonneg_of_posSemidef_conj_diagonal hX_psd hQ hX_Q
  have hb_box : ∀ i : Fin n, 0 ≤ b_eig i ∧ b_eig i ≤ regKappa ρ := by
    have h := hW_box; rw [hW_Q, isBoxPSD_conj_iff hQ, isBoxPSD_diagonal_iff] at h; exact h
  have hb_dom : ∀ i : Fin n, b_eig i ∈ regInvSlopeDom ρ := by
    have h := hW_dom; rw [hW_Q, hasEigenvaluesIn_conj_iff hQ, hasEigenvaluesIn_diagonal_iff] at h
    exact h
  let M_Z : Matrix (Fin n) (Fin n) ℝ := Qᵀ * Z * Q
  let M_Y : Matrix (Fin n) (Fin n) ℝ := Qᵀ * Y * Q
  have hMZ_diag : ∀ i : Fin n,
      M_Z i i ∈ convexSubdiffOn (regInvSlopeDom ρ) (dualPenaltyScalar ρ) (b_eig i) := fun i ↦
    by simpa only [M_Z, hZ_V] using
      conj_convexSubdiffOn_diag hV hQ (hW_V.symm.trans hW_Q) hz_sub i
  have hSW_eq : Qᵀ * (X + Z + Y) * Q = diagonal a + M_Z + M_Y := by
    have ha_conj : Qᵀ * X * Q = diagonal a := hX_Q ▸ conj_diagonal_eq hQ a
    simp only [M_Z, M_Y, Matrix.mul_add, Matrix.add_mul, ha_conj]
  have hMY_nn : ∀ i : Fin n, 0 ≤ M_Y i i := fun i ↦
    (by simpa only [M_Y, conjTranspose_eq_transpose_of_trivial] using
      (isPSDComplement_iff.mp hCompY).1.conjTranspose_mul_mul_same Q : M_Y.PosSemidef).diag_nonneg
  have hSW_nn : ∀ i : Fin n, 0 ≤ a i + M_Z i i + M_Y i i := fun i ↦ by
    have hXZY_psd : (Qᵀ * (X + Z + Y) * Q).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (isPSDComplement_iff.mp hCompW).2.1.conjTranspose_mul_mul_same Q
    have hi : 0 ≤ (diagonal a + M_Z + M_Y) i i := (hSW_eq ▸ hXZY_psd).diag_nonneg
    simpa [Matrix.add_apply, diagonal_apply_eq] using hi
  have hW_comp_entry : ∀ i : Fin n, b_eig i * (a i + M_Z i i + M_Y i i) = 0 := fun i ↦ by
    have hprod : diagonal b_eig * (diagonal a + M_Z + M_Y) = 0 := by
      calc diagonal b_eig * (diagonal a + M_Z + M_Y)
          = (Qᵀ * W * Q) * (Qᵀ * (X + Z + Y) * Q) := by
            rw [hW_Q, conj_diagonal_eq hQ b_eig, hSW_eq]
        _ = Qᵀ * (W * (Q * Qᵀ) * (X + Z + Y)) * Q := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQQt, Matrix.mul_one, hCompW.mul_eq_zero]; simp
    simpa [diagonal_mul, Matrix.add_apply] using congrFun (congrFun hprod i) i
  have hY_comp_entry : ∀ i : Fin n, M_Y i i * (regKappa ρ - b_eig i) = 0 := fun i ↦ by
    have hKW_conj : Qᵀ * (regKappa ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - W) * Q =
        diagonal (fun j ↦ regKappa ρ - b_eig j) := by
      rw [hW_Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hQ, conj_diagonal_eq hQ b_eig]
      ext p q; by_cases h : p = q <;> simp [h]
    have hprod : M_Y * diagonal (fun j ↦ regKappa ρ - b_eig j) = 0 := by
      calc M_Y * diagonal (fun j ↦ regKappa ρ - b_eig j)
          = (Qᵀ * Y * Q) * (Qᵀ * (regKappa ρ • 1 - W) * Q) := by rw [hKW_conj]
        _ = Qᵀ * (Y * (Q * Qᵀ) * (regKappa ρ • 1 - W)) * Q := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQQt, Matrix.mul_one, hCompY.mul_eq_zero]; simp
    simpa [mul_diagonal] using congrFun (congrFun hprod i) i
  have hW_sup : W ∈ spectralSuperdiff ρ X := by
    refine mem_spectralSuperdiff_iff.mpr ⟨Q, a, b_eig, hQ, ha_nn, hX_Q, fun i ↦ ?_, hW_Q⟩
    have hMZ_eq := hMZ_diag i
    rw [convexSubdiffOn_dualPenaltyScalar_eq hρ (hb_dom i)] at hMZ_eq
    rcases hMZ_eq with ⟨x₀, hx₀, hbx₀, hMZ_neg⟩
    have hSWi : 0 ≤ a i - x₀ + M_Y i i := by linarith [hSW_nn i]
    have hWi : b_eig i * (a i - x₀ + M_Y i i) = 0 := by
      have h := hW_comp_entry i; rw [hMZ_neg] at h; linarith
    refine mem_regSubdiff_iff.mpr ⟨?_, (hb_box i).2⟩
    rcases eq_or_lt_of_le (hb_box i).1 with hb0 | hbpos
    · rw [← hb0] at hbx₀ ⊢
      rcases eq_or_lt_of_le (regKappa_nonneg hρ) with hκ0 | hκpos
      · have hκ_mem : (0 : ℝ) ∈ concaveSubdiffIci ρ 0 := by
          rw [concaveSubdiffIci_zero hρ, ← hκ0]; exact le_rfl
        exact zero_mem_concaveSubdiffIci_of_le hρ le_rfl hκ_mem (ha_nn i)
      · have hY0 := hY_comp_entry i; rw [← hb0, sub_zero] at hY0
        have hMY0 : M_Y i i = 0 := (mul_eq_zero.mp hY0).resolve_right hκpos.ne'
        exact zero_mem_concaveSubdiffIci_of_le hρ hx₀ hbx₀ (by linarith)
    · rcases eq_or_lt_of_le (hb_box i).2 with hbκ | hblt
      · have hsum0 : a i - x₀ + M_Y i i = 0 := (mul_eq_zero.mp hWi).resolve_left hbpos.ne'
        rw [hbκ] at hbx₀ ⊢
        exact regKappa_mem_concaveSubdiffIci_of_le hρ (ha_nn i) (by linarith [hMY_nn i]) hbx₀
      · have hMY0 : M_Y i i = 0 :=
          (mul_eq_zero.mp (hY_comp_entry i)).resolve_right (sub_pos.mpr hblt).ne'
        have hsum0 : a i - x₀ + M_Y i i = 0 := (mul_eq_zero.mp hWi).resolve_left hbpos.ne'
        exact (by linarith : a i = x₀) ▸ hbx₀
  exact ⟨hW_sup, isGenRelaxKKT_iff.mpr ⟨hX_feas, μ, W, hW_sup, hCompX⟩⟩

/-- Combined KKT correspondence of Proposition 1 (`\label{prop:linearizeInX}`): $X$ is a KKT
point of `\eqref{eqn:generalizedRelaxation}` if and only if there exists $W$ such that $(X, W)$
is a KKT point of `\eqref{eqn:linearizedinX}`. -/
theorem isGenRelaxKKT_iff_exists_isBiconvexSDPKKT {n : ℕ} {κEq : Type*} [Fintype κEq]
    {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    {A : κEq → Matrix (Fin n) (Fin n) ℝ} {b : κEq → ℝ}
    {gradPhi : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    IsGenRelaxKKT ρ A b gradPhi X ↔
      ∃ W : Matrix (Fin n) (Fin n) ℝ,
        IsBiconvexSDPKKT (regInvSlopeDom ρ) (dualPenaltyScalar ρ) (regKappa ρ)
          A b gradPhi X W :=
  ⟨fun h ↦ let ⟨W, _, hW⟩ := h.to_isBiconvexSDPKKT hρ; ⟨W, hW⟩,
    fun ⟨_, hW⟩ ↦ (hW.to_isGenRelaxKKT hρ).2⟩

/-- Counterexample refuting `manuscript.tex:713`'s claim that $\lambda_i(W) = \kappa$ forces
$\partial g(\kappa) = \{0\}$ and $\lambda_i(X) = 0$: for the capped $\ell_1$ regularizer at
$n = 1, \gamma = 1$, $(X = 1, W = 1)$ is a biconvex KKT point with $\lambda_0(W) = \kappa = 1$,
$-1 \in \partial g(1)$, and $\lambda_0(X) = 1 \ne 0$. -/
theorem exists_cappedL1_kkt_nonzero_eig_upper_bound :
    let ρ := cappedL1Reg 1
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsConcaveRegularizer ρ ∧
      regKappa ρ = 1 ∧
      IsBiconvexSDPKKT (regInvSlopeDom ρ) (dualPenaltyScalar ρ) (regKappa ρ)
        A b (fun _ ↦ 0) X W ∧
      orderedEigval (Matrix.isHermitian_one : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian) 0 =
        regKappa ρ ∧
      (-1 : ℝ) ∈ convexSubdiffOn (regInvSlopeDom ρ) (dualPenaltyScalar ρ) (regKappa ρ) ∧
      (-1 : ℝ) ≠ 0 ∧
      orderedEigval (Matrix.isHermitian_one : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian) 0 = 1 ∧
      orderedEigval (Matrix.isHermitian_one : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian) 0 ≠
        0 := by
  intro ρ A b X W
  obtain ⟨hρ, hκ, _, _, _⟩ := isConcaveRegularizer_cappedL1Reg zero_lt_one
  have h1_sub : (1 : ℝ) ∈ concaveSubdiffIci ρ 1 := by
    refine mem_concaveSubdiffIci_iff.mpr ⟨zero_le_one, fun y _ ↦ ?_⟩
    simp only [ρ, cappedL1Reg_def, one_mul, min_self]; linarith [min_le_left y 1]
  have h1_dom : (1 : ℝ) ∈ regInvSlopeDom ρ := mem_regInvSlopeDom_iff.mpr ⟨1, zero_le_one, h1_sub⟩
  have hneg1_conv : (-1 : ℝ) ∈ convexSubdiffOn (regInvSlopeDom ρ) (dualPenaltyScalar ρ) 1 := by
    rw [convexSubdiffOn_dualPenaltyScalar_eq hρ h1_dom]; exact ⟨1, zero_le_one, h1_sub, rfl⟩
  have heig1 :
      orderedEigval (Matrix.isHermitian_one : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian) 0 =
        1 := by
    have hs₁ := spectralSum_eq_sum_orderedEigval id
      (Matrix.isHermitian_one : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian)
    have hs₂ : spectralSum id (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
      rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ) = diagonal (fun _ ↦ 1) from diagonal_one.symm,
        spectralSum_diagonal]
      simp
    rw [Fin.sum_univ_one] at hs₁; exact hs₁.symm.trans hs₂
  have hfeas : X ∈ sdpFeasible A b := mem_sdpFeasible_iff.mpr
    ⟨PosSemidef.one, funext fun k ↦ by simp [sdpLinearMap_apply, A, b, X]⟩
  have hbox : IsBoxPSD (regKappa ρ) W := by
    rw [hκ, isBoxPSD_iff]; exact ⟨PosSemidef.one, by simp [W, PosSemidef.zero]⟩
  have hdom : HasEigenvaluesIn (regInvSlopeDom ρ) W := by
    rw [show W = diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) from diagonal_one.symm,
      hasEigenvaluesIn_diagonal_iff]
    exact fun _ ↦ h1_dom
  have hZ : (-X) ∈ spectralConvexSubdiff (regInvSlopeDom ρ) (dualPenaltyScalar ρ) W := by
    refine mem_spectralConvexSubdiff_iff.mpr
      ⟨1, fun _ ↦ 1, fun _ ↦ -1, by simp, fun _ ↦ h1_dom, by simp [W, diagonal_one],
        fun _ ↦ hneg1_conv, ?_⟩
    ext i j; fin_cases i; fin_cases j; simp [X]
  have hkkt : IsBiconvexSDPKKT (regInvSlopeDom ρ) (dualPenaltyScalar ρ) (regKappa ρ)
      A b (fun _ ↦ 0) X W := by
    refine isBiconvexSDPKKT_iff.mpr ⟨hfeas, hbox, hdom, fun _ ↦ -1, 0, -X, hZ, ?_, ?_, ?_⟩
    · simp only [add_neg_cancel, add_zero]
      exact isPSDComplement_iff.mpr ⟨PosSemidef.one, PosSemidef.zero, inner_zero_right _⟩
    · have hadj : sdpAdjoint A (fun _ ↦ -1) + W + 0 = 0 := by rw [sdpAdjoint_def]; simp [A, W]
      rw [hadj]
      exact isPSDComplement_iff.mpr ⟨PosSemidef.one, PosSemidef.zero, inner_zero_right _⟩
    · rw [hκ]; simp only [one_smul, W, sub_self]
      exact isPSDComplement_iff.mpr ⟨PosSemidef.zero, PosSemidef.zero, inner_zero_left _⟩
  refine ⟨hρ, hκ, hkkt, by rw [heig1, hκ], hκ ▸ hneg1_conv, by norm_num, heig1,
    by rw [heig1]; norm_num⟩

/-! ### 4. Remark 1 (SDPCC Equivalence) and Table 2 Discrepancies -/

/-- Remark 1 (`\label{eqn:SDPCC}`, `\label{eqn:SDPCC_penalty}`): under the scaling $W = \gamma U$,
the box constraint $0 \preceq U \preceq I$ is equivalent to $0 \preceq W \preceq \kappa I$ for
`cappedL1Reg γ`, the biconvex objective coincides with `sdpccPenaltyObj`, and PSD complementarity
recovers `sdpccObj`. -/
theorem sdpccPenaltyObj_eq_biconvexSDPObj_cappedL1 {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (φ : Matrix (Fin n) (Fin n) ℝ → ℝ) (X U : Matrix (Fin n) (Fin n) ℝ) :
    (IsBoxPSD 1 U ↔ IsBoxPSD (regKappa (cappedL1Reg γ)) (γ • U)) ∧
      (IsBoxPSD 1 U →
        HasEigenvaluesIn (regInvSlopeDom (cappedL1Reg γ)) (γ • U) ∧
        biconvexSDPObj (dualPenaltyScalar (cappedL1Reg γ)) φ X (γ • U) =
          sdpccPenaltyObj γ φ X U) ∧
      (IsPSDComplement X U → sdpccPenaltyObj γ φ X U = sdpccObj φ X U) := by
  obtain ⟨_, hκ, _, hbar, hform⟩ := isConcaveRegularizer_cappedL1Reg hγ
  have hbox_iff : IsBoxPSD 1 U ↔ IsBoxPSD (regKappa (cappedL1Reg γ)) (γ • U) := by
    rw [hκ, isBoxPSD_iff, isBoxPSD_iff, one_smul, ← smul_sub]
    have hsmul_iff (M : Matrix (Fin n) (Fin n) ℝ) : (γ • M).PosSemidef ↔ M.PosSemidef :=
      ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hγ.ne'] using h.smul (inv_nonneg.mpr hγ.le),
        fun h ↦ h.smul hγ.le⟩
    rw [hsmul_iff, hsmul_iff]
  refine ⟨hbox_iff, fun hU ↦ ?_, fun hcomp ↦ ?_⟩
  · have hγU_box' := hbox_iff.mp hU
    rw [hκ] at hγU_box'
    have hγU_bar : HasEigenvaluesIn (regInvSlopeBarDom (cappedL1Reg γ)) (γ • U) := by
      rw [hbar]; exact isBoxPSD_iff_hasEigenvaluesIn_Icc.mp hγU_box'
    rcases hasEigenvaluesIn_iff.mp hγU_bar with ⟨hH, hm⟩
    have hγU_dom : HasEigenvaluesIn (regInvSlopeDom (cappedL1Reg γ)) (γ • U) :=
      hasEigenvaluesIn_iff.mpr ⟨hH, fun i ↦ (mem_regInvSlopeBarDom_iff.mp (hm i)).1⟩
    have hspec : spectralSum (dualPenaltyScalar (cappedL1Reg γ)) (γ • U) = (n : ℝ) - U.trace := by
      rw [spectralSum_of_isHermitian _ hH]
      have hcongr : (∑ i : Fin (Fintype.card (Fin n)),
            dualPenaltyScalar (cappedL1Reg γ) (hH.eigenvalues₀ i)) =
          ∑ i : Fin (Fintype.card (Fin n)), (1 - hH.eigenvalues₀ i / γ) :=
        Finset.sum_congr rfl fun i _ ↦ (hform _ (hbar ▸ hm i)).2
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.sum_div, ← trace_eq_sum_eigenvalues₀ hH, trace_smul,
        smul_eq_mul, mul_div_cancel_left₀ _ hγ.ne']
      simp [Fintype.card_fin]
    have hobj : biconvexSDPObj (dualPenaltyScalar (cappedL1Reg γ)) φ X (γ • U) =
        sdpccPenaltyObj γ φ X U := by
      rw [biconvexSDPObj_def, sdpccPenaltyObj_def, hspec, frobenius_inner_smul_right]; ring
    exact ⟨hγU_dom, hobj⟩
  · rw [sdpccPenaltyObj_def, sdpccObj_def, (isPSDComplement_iff.mp hcomp).2.2, mul_zero, add_zero]

/-- Counterexample at $n = 1, \gamma = 2, X = 1, U = 1$ showing `manuscript.tex:344`'s literal
scaling $W = \frac{1}{\gamma} U$ with $G(W) = -\frac{1}{\gamma}\mathrm{tr}(W)$ differs from
`sdpccPenaltyObj 2 φ X U = 2`, whereas $W = \gamma U$ with `cappedL1Reg 2` agrees. -/
theorem sdpccPenaltyObj_scale_counterexample :
    let φ : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun _ ↦ 0
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let U : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W_lit : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • U
    IsBoxPSD 1 U ∧
      sdpccPenaltyObj 2 φ X U = 2 ∧
      ⟪X, W_lit⟫_ℝ + (-(1 / 2 : ℝ) * W_lit.trace) + φ X = 1 / 4 ∧
      ⟪X, W_lit⟫_ℝ + (-(1 / 2 : ℝ) * W_lit.trace) + φ X ≠ sdpccPenaltyObj 2 φ X U ∧
      biconvexSDPObj (dualPenaltyScalar (cappedL1Reg 2)) φ X W_lit = 5 / 4 ∧
      biconvexSDPObj (dualPenaltyScalar (cappedL1Reg 2)) φ X W_lit ≠
        sdpccPenaltyObj 2 φ X U ∧
      biconvexSDPObj (dualPenaltyScalar (cappedL1Reg (1 / 2))) φ X W_lit = 1 / 2 ∧
      biconvexSDPObj (dualPenaltyScalar (cappedL1Reg (1 / 2))) φ X W_lit ≠
        sdpccPenaltyObj 2 φ X U ∧
      biconvexSDPObj (dualPenaltyScalar (cappedL1Reg 2)) φ X ((2 : ℝ) • U) =
        sdpccPenaltyObj 2 φ X U := by
  intro φ X U W_lit
  have h11 : ⟪(1 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ)⟫_ℝ = 1 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]; simp
  have hU_box : IsBoxPSD 1 U := isBoxPSD_iff.mpr ⟨PosSemidef.one, by simp [U, PosSemidef.zero]⟩
  have hsdpcc : sdpccPenaltyObj 2 φ X U = 2 := by
    rw [sdpccPenaltyObj_def]; dsimp [φ, X, U]; rw [trace_one, Fintype.card_fin, h11]; norm_num
  have hlit : ⟪X, W_lit⟫_ℝ + (-(1 / 2 : ℝ) * W_lit.trace) + φ X = 1 / 4 := by
    dsimp [W_lit, X, U, φ]
    rw [frobenius_inner_smul_right, h11, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hdiag : W_lit = diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [W_lit, U]
  have heval (γ' gval : ℝ) (hg : dualPenaltyScalar (cappedL1Reg γ') (1 / 2) = gval) :
      biconvexSDPObj (dualPenaltyScalar (cappedL1Reg γ')) φ X W_lit = 1 / 2 + gval := by
    rw [biconvexSDPObj_def]
    conv_lhs => lhs; rhs; rw [hdiag, spectralSum_diagonal, Fin.sum_univ_one]
    dsimp [W_lit, X, U, φ]; rw [frobenius_inner_smul_right, h11, hg]; ring
  have hg2 : dualPenaltyScalar (cappedL1Reg 2) (1 / 2) = 3 / 4 := by
    have h := ((isConcaveRegularizer_cappedL1Reg (by norm_num : (0 : ℝ) < 2)).2.2.2.2
      (1 / 2) (by norm_num)).2
    linarith
  have hgh : dualPenaltyScalar (cappedL1Reg (1 / 2)) (1 / 2) = 0 := by
    have h := ((isConcaveRegularizer_cappedL1Reg (by norm_num : (0 : ℝ) < 1 / 2)).2.2.2.2
      (1 / 2) (by norm_num)).2
    linarith
  have hb2 : biconvexSDPObj (dualPenaltyScalar (cappedL1Reg 2)) φ X W_lit = 5 / 4 := by
    rw [heval 2 (3 / 4) hg2]; norm_num
  have hb_half : biconvexSDPObj (dualPenaltyScalar (cappedL1Reg (1 / 2))) φ X W_lit = 1 / 2 := by
    rw [heval (1 / 2) 0 hgh]; norm_num
  have hgood : biconvexSDPObj (dualPenaltyScalar (cappedL1Reg 2)) φ X ((2 : ℝ) • U) =
      sdpccPenaltyObj 2 φ X U :=
    ((sdpccPenaltyObj_eq_biconvexSDPObj_cappedL1 (by norm_num : (0 : ℝ) < 2) φ X U).2.1 hU_box).2
  refine ⟨hU_box, hsdpcc, hlit, by linarith, hb2, by linarith, hb_half, by linarith, hgood⟩

/-- Table 2 discrepancies (`manuscript.tex:740, 743`):
1. For `traceInverseReg 4`, $g'(1) = 0 \ne 4 + 1^{-1/2} = 5$, and at $w = 1/16 \in \bar{J} =
   (0, 1/4]$, $g'(1/16) = -4 \ne 4 + (1/16)^{-1/2} = 8$.
2. For `schattenPReg 1 4`, $\kappa = 1/4 \ne \frac{1}{2 \cdot 4} 4^{1/2 - 1} = 1/16$. -/
theorem tableTwo_traceInverse_and_schattenP_counterexamples :
    deriv (dualPenaltyScalar (traceInverseReg 4)) 1 = 0 ∧
      deriv (dualPenaltyScalar (traceInverseReg 4)) 1 ≠ (4 : ℝ) + (1 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      ((1 / 16 : ℝ) ∈ regInvSlopeBarDom (traceInverseReg 4) ∧
        deriv (dualPenaltyScalar (traceInverseReg 4)) (1 / 16) = -4 ∧
        deriv (dualPenaltyScalar (traceInverseReg 4)) (1 / 16) ≠
          (4 : ℝ) + (1 / 16 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      regKappa (schattenPReg 1 4) = 1 / 4 ∧
      (1 / (2 * 4 : ℝ)) * (4 : ℝ) ^ ((1 : ℝ) / 2 - 1) = 1 / 16 ∧
      regKappa (schattenPReg 1 4) ≠ (1 / (2 * 4 : ℝ)) * (4 : ℝ) ^ ((1 : ℝ) / 2 - 1) := by
  obtain ⟨hρ_ti, hstrict_ti, _, hκ_ti, _, hbar_ti, hform_ti⟩ :=
    isConcaveRegularizer_traceInverseReg (by norm_num : (0 : ℝ) < 4)
  have hd1 : deriv (dualPenaltyScalar (traceInverseReg 4)) 1 = 0 := by
    have h1_dom : (1 : ℝ) ∈ regInvSlopeDom (traceInverseReg 4) :=
      Ici_regKappa_subset_regInvSlopeDom hρ_ti (by rw [hκ_ti]; norm_num)
    rw [(hasDerivAt_dualPenaltyScalar_of_strict hρ_ti hstrict_ti h1_dom).deriv,
      regInvSlope_eq_zero_of_ge hρ_ti (by rw [hκ_ti]; norm_num), neg_zero]
  have h116_bar : (1 / 16 : ℝ) ∈ regInvSlopeBarDom (traceInverseReg 4) := by
    rw [hbar_ti]; exact ⟨by norm_num, by norm_num⟩
  have hq116 : regInvSlope (traceInverseReg 4) (1 / 16) = 4 := by
    rw [(hform_ti (1 / 16) (hbar_ti ▸ h116_bar)).1,
      show (4 : ℝ) / (1 / 16) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hd116 : deriv (dualPenaltyScalar (traceInverseReg 4)) (1 / 16) = -4 := by
    rw [(hasDerivAt_dualPenaltyScalar_of_strict hρ_ti hstrict_ti
      (mem_regInvSlopeBarDom_iff.mp h116_bar).1).deriv, hq116]
  have hrpow116 : (1 / 16 : ℝ) ^ (-(1 / 2 : ℝ)) = 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  obtain ⟨_, _, _, hκ_sp, _, _, _, _⟩ :=
    isConcaveRegularizer_schattenPReg (by norm_num : (0 : ℝ) < 4) zero_lt_one one_lt_two
  have hrpow4 : (4 : ℝ) ^ ((1 : ℝ) / 2 - 1) = 1 / 2 := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hκ_sp_val : regKappa (schattenPReg 1 4) = 1 / 4 := by rw [hκ_sp, hrpow4]; norm_num
  have htab_sp_val : (1 / (2 * 4 : ℝ)) * (4 : ℝ) ^ ((1 : ℝ) / 2 - 1) = 1 / 16 := by
    rw [hrpow4]; norm_num
  refine ⟨hd1, by rw [hd1, Real.one_rpow]; norm_num,
    ⟨h116_bar, hd116, by rw [hd116, hrpow116]; norm_num⟩,
    hκ_sp_val, htab_sp_val, by rw [hκ_sp_val, htab_sp_val]; norm_num⟩

end Papers.arxiv_2006_07702
