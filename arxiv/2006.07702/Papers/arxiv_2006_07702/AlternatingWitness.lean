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

public import Papers.arxiv_2006_07702.AlternatingConvergence
import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Non-Stationary Kurdyka--Łojasiewicz Convergence Witness for `GenAltMin` and `GenASD`

Concrete non-vacuity witness demonstrating that a non-stationary trajectory for
`traceInverseReg 1` satisfies both `IsGenAltMinSeq` and `IsGenASDSeq`, converges in full
sequence to `(0, 0, I_1)` with `0 ∈ limitingSubdiff (rectNoiseCompositeObj ...) (0, 0, I_1)`,
and satisfies `VariationalAnalysis.HasLocalSubdiffKLAt` via `TauCeti.lojasiewiczProfile 4 (1 / 2)`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_07702.exists_genAltMin_and_genASD_kl_convergence_witness`: concrete
  non-stationary trajectory satisfying both `IsGenAltMinSeq` and `IsGenASDSeq` together with
  explicit `VariationalAnalysis.HasLocalSubdiffKLAt` verification (`θ = 1 / 2`).

## Source correspondence

* Sections 3.1--3.3 (`manuscript.tex:983-1033, 1104-1169`, `\label{Agorthim:NoiseAltMin}`,
  `\label{alg:GenASD}`).
-/

public section

namespace Papers.arxiv_2006_07702

open Filter Matrix Optimization Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

private lemma box_limitingSubdiff_eval_of_contDiffAt {M1 M2 SA : Type*}
    [NormedAddCommGroup M1] [NormedSpace ℝ M1] [NormedAddCommGroup M2] [NormedSpace ℝ M2]
    [NormedAddCommGroup SA] [NormedSpace ℝ SA] {K_W : Set SA} (hK : Convex ℝ K_W)
    {F : M1 × M2 × SA → ℝ} {q : M1 × M2 × SA} {L1 : M1 →L[ℝ] ℝ} {L2 : M2 →L[ℝ] ℝ}
    {L3 : SA →L[ℝ] ℝ} (hF_cd : ContDiffAt ℝ 1 F q)
    (h1 : HasFDerivAt (fun P : M1 ↦ F (P, q.2.1, q.2.2)) L1 q.1)
    (h2 : HasFDerivAt (fun P : M2 ↦ F (q.1, P, q.2.2)) L2 q.2.1)
    (h3 : HasFDerivAt (fun U : SA ↦ F (q.1, q.2.1, U)) L3 q.2.2)
    {ξ : M1 × M2 × SA →L[ℝ] ℝ}
    (hξ : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun p : M1 × M2 × SA ↦ (F p : EReal) +
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) p) q) :
    q.2.2 ∈ K_W ∧ (∀ u : M1, ξ (u, 0, 0) = L1 u) ∧ (∀ v : M2, ξ (0, v, 0) = L2 v) ∧
      (∀ w : SA, (∃ δ : ℝ, 0 < δ ∧ q.2.2 + δ • w ∈ K_W ∧ q.2.2 - δ • w ∈ K_W) →
        ξ (0, 0, w) = L3 w) := by
  let K := (Set.univ ×ˢ Set.univ ×ˢ K_W : Set (M1 × M2 × SA))
  have hconv : Convex ℝ K := convex_univ.prod (convex_univ.prod hK)
  have h0' : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun p : M1 × M2 × SA ↦ VariationalAnalysis.charIndicator K p + (F p : EReal)) q := by
    have hfun : (fun p : M1 × M2 × SA ↦ (F p : EReal) + VariationalAnalysis.charIndicator K p) =
        fun p ↦ VariationalAnalysis.charIndicator K p + (F p : EReal) :=
      funext fun p ↦ add_comm _ _
    rwa [← hfun]
  have hmem_ind : ξ - fderiv ℝ F q ∈
      VariationalAnalysis.limitingSubdiff (VariationalAnalysis.charIndicator K) q :=
    (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hF_cd).1 h0'
  have hq : q ∈ K := by
    by_contra hn
    exact VariationalAnalysis.ne_top_of_mem_limitingSubdiff hmem_ind
      (VariationalAnalysis.charIndicator_of_notMem hn)
  have hqW : q.2.2 ∈ K_W := hq.2.2
  have hfnorm : ξ - fderiv ℝ F q ∈ VariationalAnalysis.frechetNormalCone K q :=
    (VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hconv hq) ▸
      ((VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hq).1
        hmem_ind)
  have hle : ∀ z ∈ K, (ξ - fderiv ℝ F q) (z - q) ≤ 0 :=
    (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hconv hq).1 hfnorm
  have hF_fd := (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
  let inc1 : M1 →L[ℝ] M1 × M2 × SA := ContinuousLinearMap.inl ℝ M1 (M2 × SA)
  let inc2 : M2 →L[ℝ] M1 × M2 × SA :=
    (ContinuousLinearMap.inr ℝ M1 (M2 × SA)).comp (ContinuousLinearMap.inl ℝ M2 SA)
  let inc3 : SA →L[ℝ] M1 × M2 × SA :=
    (ContinuousLinearMap.inr ℝ M1 (M2 × SA)).comp (ContinuousLinearMap.inr ℝ M2 SA)
  have hd1 : HasFDerivAt (fun P : M1 ↦ F (P, q.2.1, q.2.2)) ((fderiv ℝ F q).comp inc1) q.1 := by
    have hi : HasFDerivAt (fun P : M1 ↦ (P, q.2.1, q.2.2)) inc1 q.1 :=
      ((hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (q.2.1, q.2.2) q.1)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hF_fd.comp q.1 hi
  have hd2 : HasFDerivAt (fun P : M2 ↦ F (q.1, P, q.2.2)) ((fderiv ℝ F q).comp inc2) q.2.1 := by
    have hi : HasFDerivAt (fun P : M2 ↦ (q.1, P, q.2.2)) inc2 q.2.1 :=
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.1).prodMk ((hasFDerivAt_id (𝕜 := ℝ) q.2.1).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) q.2.2 q.2.1))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hF_fd.comp q.2.1 hi
  have hd3 : HasFDerivAt (fun U : SA ↦ F (q.1, q.2.1, U)) ((fderiv ℝ F q).comp inc3) q.2.2 := by
    have hi : HasFDerivAt (fun U : SA ↦ (q.1, q.2.1, U)) inc3 q.2.2 :=
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.2).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) q.2.1 q.2.2).prodMk
          (hasFDerivAt_id (𝕜 := ℝ) q.2.2))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hF_fd.comp q.2.2 hi
  have hfd1 := hd1.unique h1; have hfd2 := hd2.unique h2; have hfd3 := hd3.unique h3
  refine ⟨hqW, fun u ↦ ?_, fun v ↦ ?_, fun w ⟨δ, hδ, hzp, hzm⟩ ↦ ?_⟩
  · have ha := hle (q.1 + u, q.2.1, q.2.2) ⟨⟨⟩, ⟨⟩, hqW⟩
    have hb := hle (q.1 - u, q.2.1, q.2.2) ⟨⟨⟩, ⟨⟩, hqW⟩
    rw [show (q.1 + u, q.2.1, q.2.2) - q = (u, (0 : M2), (0 : SA)) by ext <;> simp] at ha
    rw [show (q.1 - u, q.2.1, q.2.2) - q = -(u, (0 : M2), (0 : SA)) by
      ext <;> simp [sub_eq_add_neg], map_neg] at hb
    have hL1 : L1 u = fderiv ℝ F q (u, (0 : M2), (0 : SA)) := by
      have h := congrArg (fun L : M1 →L[ℝ] ℝ ↦ L u) hfd1
      dsimp only [inc1] at h
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h
      exact h.symm
    rw [sub_apply] at ha hb; linarith
  · have ha := hle (q.1, q.2.1 + v, q.2.2) ⟨⟨⟩, ⟨⟩, hqW⟩
    have hb := hle (q.1, q.2.1 - v, q.2.2) ⟨⟨⟩, ⟨⟩, hqW⟩
    rw [show (q.1, q.2.1 + v, q.2.2) - q = ((0 : M1), v, (0 : SA)) by ext <;> simp] at ha
    rw [show (q.1, q.2.1 - v, q.2.2) - q = -((0 : M1), v, (0 : SA)) by
      ext <;> simp [sub_eq_add_neg], map_neg] at hb
    have hL2 : L2 v = fderiv ℝ F q ((0 : M1), v, (0 : SA)) := by
      have h := congrArg (fun L : M2 →L[ℝ] ℝ ↦ L v) hfd2
      dsimp only [inc2] at h
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply] at h
      exact h.symm
    rw [sub_apply] at ha hb; linarith
  · have ha := hle (q.1, q.2.1, q.2.2 + δ • w) ⟨⟨⟩, ⟨⟩, hzp⟩
    have hb := hle (q.1, q.2.1, q.2.2 - δ • w) ⟨⟨⟩, ⟨⟩, hzm⟩
    rw [show (q.1, q.2.1, q.2.2 + δ • w) - q = δ • ((0 : M1), (0 : M2), w) by ext <;> simp,
      map_smul, smul_eq_mul] at ha
    rw [show (q.1, q.2.1, q.2.2 - δ • w) - q = (-δ) • ((0 : M1), (0 : M2), w) by
      ext <;> simp [sub_eq_add_neg], map_smul, smul_eq_mul] at hb
    have h1' : (ξ - fderiv ℝ F q) (0, 0, w) ≤ 0 := by nlinarith
    have h2' : 0 ≤ (ξ - fderiv ℝ F q) (0, 0, w) := by nlinarith
    have hL3 : L3 w = fderiv ℝ F q ((0 : M1), (0 : M2), w) := by
      have h := congrArg (fun L : SA →L[ℝ] ℝ ↦ L w) hfd3
      dsimp only [inc3] at h
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.inr_apply] at h
      exact h.symm
    rw [sub_apply] at h1' h2'; linarith

private lemma frobenius_norm_fin1 (X : Matrix (Fin 1) (Fin 1) ℝ) : ‖X‖ = |X 0 0| := by
  have hsq : ‖X‖ ^ 2 = |X 0 0| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, sq_abs]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sq]
  exact le_antisymm (le_of_sq_le_sq hsq.le (abs_nonneg _)) (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma dualPenalty_traceInverse_one_at_one :
    dualPenaltyScalar (traceInverseReg 1) 1 = 0 := by
  have h := (isConcaveRegularizer_traceInverseReg zero_lt_one).2.2.2.2.2.2 1
    ⟨zero_lt_one, by norm_num⟩
  norm_num at h; exact h.2

private lemma hasLocalSubdiffKLAt_witness
    (A : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ) (hA : ∀ X, A X = X 0 0) :
    VariationalAnalysis.HasLocalSubdiffKLAt
      (rectNoiseCompositeObj (traceInverseReg 1) A 0 1)
      ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
        (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))) := by
  let ρ := traceInverseReg 1
  let g := dualPenaltyScalar ρ
  let qStar : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ×
      selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) := (0, 0, 1)
  let F : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ×
      selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) → ℝ :=
    fun q ↦ rectNoiseObj g A 0 1 q.1 q.2.1 q.2.2.1
  let K_W : Set (selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)) :=
    {W : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) | IsBoxPSD (regKappa ρ) W.1}
  let K := rectNoiseBoxSet 1 1 1 (regKappa ρ)
  obtain ⟨hρ, hstrict, _, hκ, _, hbar, hform⟩ := isConcaveRegularizer_traceInverseReg zero_lt_one
  have hdom_open : IsOpen (regInvSlopeDom ρ) := (isOpen_regInvSlopeDom_of_strict hρ hstrict).2.1
  have hdom_eq : regInvSlopeDom ρ = Ioi (regBeta ρ) :=
    (isOpen_regInvSlopeDom_of_strict hρ hstrict).1
  have hdom_conv : Convex ℝ (regInvSlopeDom ρ) := hdom_eq ▸ convex_Ioi (regBeta ρ)
  have hg_cd : ContDiffOn ℝ 1 g (regInvSlopeDom ρ) :=
    contDiffOn_dualPenaltyScalar_of_strict hρ hstrict
  have h1_diag : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ 1) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have h1_box : IsBoxPSD (regKappa ρ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hκ, h1_diag, isBoxPSD_diagonal_iff]
    intro _; exact ⟨zero_le_one, by norm_num⟩
  have hF_star : F qStar = 0 := by
    dsimp [F, qStar]; rw [rectNoiseObj_def]
    have hs1 : spectralSum g (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      rw [h1_diag, spectralSum_diagonal]
      simp [g, ρ, dualPenalty_traceInverse_one_at_one]
    rw [hs1]; simp [hA]
  have hphi_star : rectNoiseCompositeObj ρ A 0 1 qStar = 0 := by
    rw [rectNoiseCompositeObj_def, VariationalAnalysis.charIndicator_of_mem
      (mem_rectNoiseBoxSet_iff.mpr h1_box)]
    change (F qStar : EReal) + 0 = 0
    rw [hF_star]; simp
  have hconv_W : Convex ℝ K_W := by
    intro W₁ hW₁ W₂ hW₂ a b' ha hb' hab
    rw [Set.mem_ofPred_eq, isBoxPSD_iff] at hW₁ hW₂ ⊢
    refine ⟨(hW₁.1.smul ha).add (hW₂.1.smul hb'), ?_⟩
    have hsub : regKappa ρ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (a • W₁.1 + b' • W₂.1) =
        a • (regKappa ρ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - W₁.1) +
          b' • (regKappa ρ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - W₂.1) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul]
        linear_combination -(regKappa ρ * hab)
      · simp [hij]; ring
    exact hsub ▸ (hW₁.2.smul ha).add (hW₂.2.smul hb')
  refine ⟨by rw [hphi_star]; exact EReal.coe_ne_bot _, by rw [hphi_star]; exact EReal.coe_ne_top _,
    Metric.ball qStar (1 / 4), Metric.ball_mem_nhds qStar (by norm_num), 1,
    TauCeti.lojasiewiczProfile 4 (1 / 2),
    TauCeti.isDesingularizingOn_lojasiewiczProfile zero_lt_one (by norm_num)
      ⟨by norm_num, by norm_num⟩,
    fun q hqU _ htop hval ξ hξ ↦ ?_⟩
  rw [hphi_star, EReal.toReal_zero, zero_add] at hval
  rw [hphi_star, EReal.toReal_zero, sub_zero]
  have hqK : q ∈ K := by
    by_contra hnk
    exact htop (by rw [rectNoiseCompositeObj_def, VariationalAnalysis.charIndicator_of_notMem hnk,
      EReal.coe_add_top])
  have hq_box : IsBoxPSD (regKappa ρ) q.2.2.1 := mem_rectNoiseBoxSet_iff.mp hqK
  set x := q.1 0 0; set y := q.2.1 0 0; set w := q.2.2.1 0 0
  have hqw_eq : q.2.2.1 = Matrix.diagonal (fun _ ↦ w) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Fin.eq_zero i, Fin.eq_zero j, w]
  have hw_box : 0 ≤ w ∧ w ≤ 1 := by
    have h := hq_box; rw [hqw_eq, isBoxPSD_diagonal_iff, hκ, div_one] at h; exact h 0
  have hdist : ‖q - qStar‖ < 1 / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hqU
  have hx_abs : |x| < 1 / 4 := by
    have h1 : ‖q.1 - 0‖ ≤ ‖q - qStar‖ := norm_fst_le (q - qStar)
    rw [sub_zero, frobenius_norm_fin1] at h1; linarith
  have hy_abs : |y| < 1 / 4 := by
    have h1 : ‖q.2.1 - 0‖ ≤ ‖q - qStar‖ := (norm_fst_le _).trans (norm_snd_le (q - qStar))
    rw [sub_zero, frobenius_norm_fin1] at h1; linarith
  have hw_abs : |w - 1| < 1 / 4 := by
    have h1 : ‖(q.2.2 - 1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))‖ ≤ ‖q - qStar‖ :=
      (norm_snd_le _).trans (norm_snd_le (q - qStar))
    have hnorm : ‖q.2.2.1 - (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |w - 1| := by
      simpa [w] using frobenius_norm_fin1 (q.2.2.1 - 1)
    change ‖q.2.2.1 - 1‖ ≤ _ at h1
    rw [hnorm] at h1; linarith
  have hw_gt : 3 / 4 < w := by linarith [(abs_lt.mp hw_abs).1]
  have hw_ioc : w ∈ Ioc 0 (1 / 1 : ℝ) := ⟨by linarith, hw_box.2.trans_eq (by norm_num)⟩
  have hq_dom : HasEigenvaluesIn (regInvSlopeDom ρ) q.2.2.1 := by
    rw [hqw_eq, hasEigenvaluesIn_diagonal_iff]
    intro _
    exact (mem_regInvSlopeBarDom_iff.mp (hbar ▸ hw_ioc)).1
  have hF_cd : ContDiffAt ℝ 1 F q := contDiffAt_rectNoiseObj A 0 1 hdom_open hdom_conv hg_cd hq_dom
  let coord00 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun U ↦ U.1 0 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun U ↦ by
        change |U.1 0 0| ≤ 1 * ‖U.1‖
        rw [one_mul, frobenius_norm_fin1]
  have hcoord : ∀ U : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ), coord00 U = U.1 0 0 := fun _ ↦ rfl
  have hF_U : ∀ U : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ),
      F (q.1, q.2.1, U) = (x ^ 2 + y ^ 2) * coord00 U + g (coord00 U) + (1 / 2) * (x * y) ^ 2 :=
    fun U ↦ by
      have hU_eq : U.1 = Matrix.diagonal (fun _ ↦ coord00 U) := by
        rw [hcoord U]; ext i j; by_cases hij : i = j <;> simp [hij, Fin.eq_zero i, Fin.eq_zero j]
      have htrU : ⟪q.1ᵀ * q.1 + q.2.1ᵀ * q.2.1, U.1⟫_ℝ = (x ^ 2 + y ^ 2) * coord00 U := by
        rw [frobenius_real_inner_eq_sum_mul, hcoord U]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
        dsimp only [x, y]; ring
      have hspU : spectralSum g U.1 = g (coord00 U) := by
        rw [hU_eq, spectralSum_diagonal]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hlossU : (1 / 2 : ℝ) * ‖A (q.1 * q.2.1ᵀ) - 0‖ ^ 2 = (1 / 2) * (x * y) ^ 2 := by
        rw [sub_zero, hA, Real.norm_eq_abs, sq_abs]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        rfl
      dsimp only [F]; rw [rectNoiseObj_def, htrU, hspU, hlossU]
  have hFq_eq : F q = (x ^ 2 + y ^ 2) * w + (1 + w - 2 * √w) + (1 / 2) * (x * y) ^ 2 := by
    have h := hF_U q.2.2
    rw [hcoord q.2.2] at h
    have hgw := (hform w hw_ioc).2
    dsimp only [g, ρ] at h hgw
    rw [hgw] at h
    simpa only [x, y, w, one_mul] using h
  have hphi_q : rectNoiseCompositeObj ρ A 0 1 q = (F q : EReal) := by
    rw [rectNoiseCompositeObj_def, VariationalAnalysis.charIndicator_of_mem hqK, add_zero]
  have htoReal_q : (rectNoiseCompositeObj (traceInverseReg 1) A 0 1 q).toReal = F q := by
    change (rectNoiseCompositeObj ρ A 0 1 q).toReal = F q
    rw [hphi_q, EReal.toReal_coe]
  have hval' : F q ∈ Ioo 0 1 := htoReal_q ▸ hval
  have hw_dom : w ∈ regInvSlopeDom ρ := (mem_regInvSlopeBarDom_iff.mp (hbar ▸ hw_ioc)).1
  have hdg := hasDerivAt_dualPenaltyScalar_of_strict hρ hstrict hw_dom
  rw [(hform w hw_ioc).1] at hdg
  let c3 : ℝ := x ^ 2 + y ^ 2 - (√(1 / w) - 1)
  let L3 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun U ↦ c3 * coord00 U
        map_add' := fun U₁ U₂ ↦ by rw [map_add, mul_add]
        map_smul' := fun r U ↦ by
          rw [map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul]; ring }
      |c3|
      fun U ↦ by
        change |c3 * coord00 U| ≤ |c3| * ‖U.1‖
        rw [abs_mul, hcoord U, frobenius_norm_fin1]
  have hL3_apply : ∀ U : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ), L3 U = c3 * coord00 U :=
    fun _ ↦ rfl
  have h3 : HasFDerivAt (fun U : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) ↦ F (q.1, q.2.1, U))
      L3 q.2.2 := by
    let φ : ℝ → ℝ := fun t ↦ (x ^ 2 + y ^ 2) * t + g t + (1 / 2) * (x * y) ^ 2
    have hφ : HasDerivAt φ c3 (coord00 q.2.2) := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (x ^ 2 + y ^ 2) * t) (x ^ 2 + y ^ 2) w :=
        ((hasDerivAt_id w).const_mul (x ^ 2 + y ^ 2)).congr_deriv (mul_one _)
      exact ((hlin.add hdg).add_const ((1 / 2 : ℝ) * (x * y) ^ 2)).congr_deriv (by
        dsimp only [c3]; ring)
    have hcomp := (hφ.hasFDerivAt.comp q.2.2 coord00.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun U ↦ hF_U U)
    exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun U ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      change coord00 U * c3 = c3 * coord00 U
      exact mul_comm _ _)
  have hcomp_eq : rectNoiseCompositeObj ρ A 0 1 = fun p ↦ (F p : EReal) +
      VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) p :=
    funext fun p ↦ by rw [rectNoiseCompositeObj_def, rectNoiseBoxSet_def]
  have hξ' : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun p ↦ (F p : EReal) +
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) p) q :=
    hcomp_eq ▸ hξ
  obtain ⟨_, hξ_m_all, hξ_n_all, hξ_w_all⟩ := box_limitingSubdiff_eval_of_contDiffAt hconv_W hF_cd
    (hasFDerivAt_rectNoiseObj_left g A 0 1 q.1 q.2.1 q.2.2.2.star_eq)
    (hasFDerivAt_rectNoiseObj_right g A 0 1 q.1 q.2.1 q.2.2.2.star_eq) h3 hξ'
  have hξ_m : ξ ((1 : Matrix (Fin 1) (Fin 1) ℝ), 0, 0) = x * (2 * w + y ^ 2) := by
    rw [hξ_m_all 1, innerMatCLM_apply, gradPm_apply, frobenius_real_inner_eq_sum_mul]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply_eq, matrixAdjoint_apply, hA,
      Matrix.transpose_apply, Matrix.single_apply, true_and, ↓reduceIte, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, smul_eq_mul]
    dsimp only [x, y, w]; ring
  have hξ_n : ξ (0, (1 : Matrix (Fin 1) (Fin 1) ℝ), 0) = y * (2 * w + x ^ 2) := by
    rw [hξ_n_all 1, innerMatCLM_apply, gradPn_apply, frobenius_real_inner_eq_sum_mul]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply_eq, matrixAdjoint_apply, hA,
      Matrix.transpose_apply, Matrix.single_apply, true_and, ↓reduceIte, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, smul_eq_mul]
    dsimp only [x, y, w]; ring
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [frobenius_norm_fin1, Matrix.one_apply_eq, abs_one]
  have hnorm1_sa : ‖(1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))‖ = 1 := hnorm1
  have hn1 : ‖((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
      (0 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)))‖ ≤ 1 := by
    rw [Prod.norm_def, Prod.norm_def, hnorm1, norm_zero]; norm_num
  have hn2 : ‖((0 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ),
      (0 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)))‖ ≤ 1 := by
    rw [Prod.norm_def, Prod.norm_def, hnorm1, norm_zero]; norm_num
  have hn3 : ‖((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
      (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)))‖ ≤ 1 := by
    rw [Prod.norm_def, Prod.norm_def, hnorm1_sa, norm_zero]; norm_num
  have hx_le : x ^ 2 ≤ (4 / 9 : ℝ) * ‖ξ‖ ^ 2 := by
    have h1 : |x * (2 * w + y ^ 2)| ≤ ‖ξ‖ := by
      rw [← hξ_m, ← Real.norm_eq_abs]
      exact (ξ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg ξ) hn1)
    have h2 : (3 / 2 : ℝ) * |x| ≤ |x * (2 * w + y ^ 2)| := by
      rw [abs_mul, abs_of_pos (show 0 < 2 * w + y ^ 2 by nlinarith only [hw_gt, sq_nonneg y])]
      nlinarith only [abs_nonneg x, sq_nonneg y, hw_gt]
    have h3' : (3 / 2 : ℝ) * |x| ≤ ‖ξ‖ := h2.trans h1
    have h4 : ((3 / 2 : ℝ) * |x|) ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (by positivity) h3' 2
    rw [mul_pow, sq_abs] at h4; linarith
  have hy_le : y ^ 2 ≤ (4 / 9 : ℝ) * ‖ξ‖ ^ 2 := by
    have h1 : |y * (2 * w + x ^ 2)| ≤ ‖ξ‖ := by
      rw [← hξ_n, ← Real.norm_eq_abs]
      exact (ξ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg ξ) hn2)
    have h2 : (3 / 2 : ℝ) * |y| ≤ |y * (2 * w + x ^ 2)| := by
      rw [abs_mul, abs_of_pos (show 0 < 2 * w + x ^ 2 by nlinarith only [hw_gt, sq_nonneg x])]
      nlinarith only [abs_nonneg y, sq_nonneg x, hw_gt]
    have h3' : (3 / 2 : ℝ) * |y| ≤ ‖ξ‖ := h2.trans h1
    have h4 : ((3 / 2 : ℝ) * |y|) ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (by positivity) h3' 2
    rw [mul_pow, sq_abs] at h4; linarith
  have hw_sq_le : (1 - √w) ^ 2 ≤ 4 * ‖ξ‖ ^ 2 := by
    rcases eq_or_lt_of_le hw_box.2 with hw1 | hw_lt
    · rw [hw1]; norm_num
    · have hsw_pos : 0 < √w := Real.sqrt_pos.mpr hw_ioc.1
      have hsw_lt : √w < 1 := (Real.sqrt_lt_sqrt hw_ioc.1.le hw_lt).trans_eq Real.sqrt_one
      have hwait : (1 - √w) ≤ 1 / √w - 1 := by
        have h1 : 1 - √w = √w * (1 / √w - 1) := by field_simp [hsw_pos.ne']
        have h2 : √w * (1 / √w - 1) ≤ 1 * (1 / √w - 1) :=
          mul_le_mul_of_nonneg_right hsw_lt.le
            (sub_nonneg.mpr ((one_le_div hsw_pos).mpr hsw_lt.le))
        linarith
      have hsqrt_eq : √(1 / w) - 1 = 1 / √w - 1 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      let δ := min (1 - w) w
      have hδ : 0 < δ := lt_min (sub_pos.mpr hw_lt) hw_ioc.1
      have hzp : q.2.2 + δ • (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)) ∈ K_W := by
        rw [Set.mem_ofPred_eq,
          show (q.2.2 + δ • (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))).1 =
              Matrix.diagonal (fun _ ↦ w + δ) by
            ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [w],
          isBoxPSD_diagonal_iff, hκ, div_one]
        intro _; exact ⟨by linarith [min_le_right (1 - w) w], by linarith [min_le_left (1 - w) w]⟩
      have hzm : q.2.2 - δ • (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)) ∈ K_W := by
        rw [Set.mem_ofPred_eq,
          show (q.2.2 - δ • (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))).1 =
              Matrix.diagonal (fun _ ↦ w - δ) by
            ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [w],
          isBoxPSD_diagonal_iff, hκ, div_one]
        intro _; exact ⟨by linarith [min_le_right (1 - w) w], by linarith [min_le_left (1 - w) w]⟩
      have hξ_w : ξ (0, 0, (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))) =
          x ^ 2 + y ^ 2 - (1 / √w - 1) := by
        have hw0 := hξ_w_all (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)) ⟨δ, hδ, hzp, hzm⟩
        change ξ (0, 0, (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))) = c3 * coord00 1 at hw0
        rw [hw0, hcoord 1]
        have h100 : ((1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)).1 0 0) = 1 := by simp
        rw [h100, mul_one]; dsimp only [c3]; rw [hsqrt_eq]
      by_cases hcase : 1 - √w ≤ 2 * (x ^ 2 + y ^ 2)
      · have hxy_lt : x ^ 2 + y ^ 2 ≤ 1 / 4 := by
          have hxsq : x ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
            rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs.le 2
          have hysq : y ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
            rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy_abs.le 2
          nlinarith only [hxsq, hysq]
        have hsq1 : (1 - √w) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr hsw_lt.le) hcase 2
        have hsq2 : (2 * (x ^ 2 + y ^ 2)) ^ 2 ≤ x ^ 2 + y ^ 2 := by
          nlinarith only [hxy_lt, sq_nonneg x, sq_nonneg y]
        nlinarith only [hsq1, hsq2, hx_le, hy_le]
      · push Not at hcase
        have hneg_w : ξ (0, 0, (1 : selfAdjoint _)) ≤ -(1 / 2) * (1 - √w) := by
          rw [hξ_w]; linarith
        have hnorm_w : (1 / 2 : ℝ) * (1 - √w) ≤ ‖ξ‖ := by
          have h1 : |ξ (0, 0, (1 : selfAdjoint _))| ≤ ‖ξ‖ := by
            rw [← Real.norm_eq_abs]
            exact (ξ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg ξ) hn3)
          have h2 : (1 / 2 : ℝ) * (1 - √w) ≤ |ξ (0, 0, (1 : selfAdjoint _))| :=
            (by linarith : (1 / 2 : ℝ) * (1 - √w) ≤ -ξ (0, 0, 1)).trans (neg_le_abs _)
          exact h2.trans h1
        have h4 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr hsw_lt.le)) hnorm_w 2
        nlinarith only [h4]
  have hxy_bound : (x * y) ^ 2 ≤ x ^ 2 := by
    have hy1 : y ^ 2 ≤ 1 := by
      have hysq : y ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy_abs.le 2
      nlinarith only [hysq]
    nlinarith only [hy1, sq_nonneg x]
  have hF_le : F q ≤ 6 * ‖ξ‖ ^ 2 := by
    have h1w : 1 + w - 2 * √w = (1 - √w) ^ 2 := by
      have : √w ^ 2 = w := Real.sq_sqrt hw_box.1
      linarith
    rw [hFq_eq, h1w]
    nlinarith only [sq_nonneg x, sq_nonneg y, hw_box.2, hxy_bound, hw_sq_le, hx_le, hy_le]
  rw [htoReal_q, TauCeti.deriv_lojasiewiczProfile (by norm_num) hval'.1, Real.rpow_neg hval'.1.le,
    ← Real.sqrt_eq_rpow]
  have hsq_goal : Real.sqrt (F q) ≤ 4 * ‖ξ‖ := by
    have h4 : F q ≤ (4 * ‖ξ‖) ^ 2 := by nlinarith only [hF_le, sq_nonneg ‖ξ‖]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h4⟩
  rw [← div_eq_mul_inv, mul_comm, ← mul_div_assoc, one_le_div (Real.sqrt_pos.mpr hval'.1)]
  exact hsq_goal.trans_eq (mul_comm _ _)

/-- **Concrete joint non-vacuity witness** for both `GenAltMin` and `GenASD`:
for $m = n = r = 1$, $E = \mathbb{R}$, $A X = X_{0,0}$, $b = 0$, $\beta = 1$, and
$\rho = \mathrm{traceInverseReg}\, 1$, the non-stationary trajectory $x_0 = (I_1, 0, I_1)$,
$x_{k+1} = (0, 0, I_1)$ is simultaneously a `GenAltMin` and `GenASD` trajectory, satisfies
`IsKLDescentSeq`, converges to $(0, 0, I_1)$ with $0 \in \partial \Phi(0, 0, I_1)$, and satisfies
`VariationalAnalysis.HasLocalSubdiffKLAt` at $(0, 0, I_1)$ via
`TauCeti.lojasiewiczProfile 4 (1 / 2)`. -/
theorem exists_genAltMin_and_genASD_kl_convergence_witness :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ)
      (P_m : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (P_n : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (W : ℕ → selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)),
      let ρ := traceInverseReg 1
      let x : ℕ → Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ×
          selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ (P_m k, P_n k, W k)
      x 1 ≠ x 0 ∧
        IsGenAltMinSeq ρ A 0 1 P_m P_n W ∧
        IsGenASDSeq ρ A 0 1 P_m P_n W ∧
        VariationalAnalysis.HasLocalSubdiffKLAt (rectNoiseCompositeObj ρ A 0 1)
          ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
            (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))) ∧
        Tendsto x atTop (𝓝 ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
          (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)))) ∧
        Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
        (0 : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ×
            selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (rectNoiseCompositeObj ρ A 0 1)
            ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
              (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun X ↦ X 0 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun X ↦ by
        change |X 0 0| ≤ 1 * ‖X‖
        rw [one_mul, frobenius_norm_fin1]
  have hA : ∀ X : Matrix (Fin 1) (Fin 1) ℝ, A X = X 0 0 := fun _ ↦ rfl
  let P_m : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ if k = 0 then 1 else 0
  let P_n : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let W : ℕ → selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) := fun _ ↦ 1
  obtain ⟨hρ, hstrict, hdiff, hκ, hdw, hbar, _⟩ := isConcaveRegularizer_traceInverseReg zero_lt_one
  have h1_diag : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ 1) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have h1_box : IsBoxPSD (regKappa (traceInverseReg 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hκ, h1_diag, isBoxPSD_diagonal_iff]
    intro _; exact ⟨zero_le_one, by norm_num⟩
  have hW_upd : (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      wUpdateMatrix (traceInverseReg 1) (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
    let h0h : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := isHermitian_zero
    rw [wUpdateMatrix_of_isHermitian _ h0h]
    let V := orderedEigvecs h0h
    let lam := orderedEigval h0h
    have hV : Vᵀ * V = 1 := orderedEigvecs_transpose_mul_self h0h
    have hVV : V * Vᵀ = 1 := orderedEigvecs_mul_transpose_self h0h
    have hlam : ∀ i : Fin 1, lam i = 0 := fun i ↦ by
      have hspec := spectral_decomp_orderedEigvecs h0h
      have hdiag : Matrix.diagonal lam = 0 := by
        calc Matrix.diagonal lam = (Vᵀ * V) * Matrix.diagonal lam * (Vᵀ * V) := by
              rw [hV, Matrix.one_mul, Matrix.mul_one]
          _ = Vᵀ * (V * Matrix.diagonal lam * Vᵀ) * V := by simp only [Matrix.mul_assoc]
          _ = Vᵀ * 0 * V := by rw [← hspec]
          _ = 0 := by simp
      have h0 := congrFun (congrFun hdiag i) i
      simpa using h0
    have hd1 : Matrix.diagonal (fun i : Fin 1 ↦ derivWithin (traceInverseReg 1) (Ici 0) (lam i)) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [hlam i, hdw 0 le_rfl]
      · simp [hij]
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) = V * Matrix.diagonal _ * Vᵀ
    rw [hd1, Matrix.mul_one, hVV]
  have h_gram_nn : ∀ P : Matrix (Fin 1) (Fin 1) ℝ, 0 ≤ ⟪Pᵀ * P, (1 : Matrix (Fin 1) (Fin 1) ℝ)⟫_ℝ :=
    fun P ↦ by
      rw [frobenius_real_inner_eq_sum_mul]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, mul_one, ← sq]
      exact sq_nonneg (P 0 0)
  have hPm0 : P_m 0 = 1 := by simp [P_m]
  have hPm_succ : ∀ j : ℕ, P_m (j + 1) = 0 := fun j ↦ by simp [P_m]
  have hPn_all : ∀ j : ℕ, P_n j = 0 := fun _ ↦ rfl
  have hW_all : ∀ j : ℕ, (W j).1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun _ ↦ rfl
  have hAlt : IsGenAltMinSeq (traceInverseReg 1) A 0 1 P_m P_n W := by
    rw [isGenAltMinSeq_iff]
    refine ⟨h1_box, fun k ↦ ⟨fun P ↦ ?_, fun P ↦ ?_, ?_⟩⟩
    · rw [hPm_succ k]
      simp only [hPn_all, hW_all, rectNoiseObj_def, Matrix.transpose_zero, add_zero, map_zero,
        sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_left]
      have hnn := h_gram_nn P
      have hloss : 0 ≤ (1 / 2 : ℝ) * ‖A (P * 0) - 0‖ ^ 2 := by positivity
      linarith
    · rw [hPm_succ k]
      simp only [hPn_all, hW_all, rectNoiseObj_def, Matrix.transpose_zero, zero_add, add_zero,
        map_zero, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_left]
      have hnn := h_gram_nn P
      have hloss : 0 ≤ (1 / 2 : ℝ) * ‖A (0 * Pᵀ)‖ ^ 2 := by positivity
      linarith
    · rw [hPm_succ k]
      simp only [hPn_all, hW_all, Matrix.transpose_zero, Matrix.zero_mul, add_zero, hW_upd]
  have hASD : IsGenASDSeq (traceInverseReg 1) A 0 1 P_m P_n W := by
    rw [isGenASDSeq_iff]
    refine ⟨h1_box, fun k ↦ ?_⟩
    cases k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · rw [hPm_succ 0, hPm0]
        simp only [hPn_all, hW_all]
        have hg : gradPm A 0 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 = (2 : ℝ) • 1 := by
          ext i j; simp [gradPm_apply]
        have ht : genASDStepLeft A 0 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ((2 : ℝ) • 1) =
            1 / 2 := by
          rw [genASDStepLeft_apply]
          have h1 : ⟪(1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * ((2 : ℝ) • 1), 1⟫_ℝ = 2 := by
            rw [frobenius_real_inner_eq_sum_mul]; simp
          have h2 : ⟪((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * ((2 : ℝ) • 1), 1⟫_ℝ = 4 := by
            rw [frobenius_real_inner_eq_sum_mul]; simp; norm_num
          rw [Matrix.transpose_zero, Matrix.mul_zero, map_zero, sub_zero, inner_zero_left,
            norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, zero_add, h1, h2]
          norm_num
        rw [hg, ht]; ext i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
        simp
      · rw [hPm_succ 0]
        simp only [hPn_all, hW_all, gradPn_apply, Matrix.transpose_zero, Matrix.zero_mul,
          Matrix.mul_zero, map_zero, smul_zero, add_zero, sub_self]
      · rw [hPm_succ 0]
        simp only [hPn_all, hW_all, Matrix.transpose_zero, Matrix.zero_mul, add_zero, hW_upd]
    | succ k =>
      refine ⟨?_, ?_, ?_⟩
      · rw [hPm_succ (k + 1), hPm_succ k]
        simp only [hPn_all, hW_all, gradPm_apply, Matrix.zero_mul, Matrix.mul_zero, map_zero,
          smul_zero, add_zero, sub_self]
      · rw [hPm_succ (k + 1)]
        simp only [hPn_all, hW_all, gradPn_apply, Matrix.zero_mul, Matrix.transpose_zero,
          Matrix.mul_zero, map_zero, smul_zero, add_zero, sub_self]
      · rw [hPm_succ (k + 1)]
        simp only [hPn_all, hW_all, Matrix.transpose_zero, Matrix.zero_mul, add_zero, hW_upd]
  have hneq : (P_m 1, P_n 1, W 1) ≠ (P_m 0, P_n 0, W 0) := by
    intro heq
    have h00 := congrFun (congrFun (congrArg Prod.fst heq) 0) 0
    simp [P_m] at h00
  have hkl := hasLocalSubdiffKLAt_witness A hA
  have hW0 : HasEigenvaluesIn (Icc (1 / 4 : ℝ) (regKappa (traceInverseReg 1))) (W 0).1 := by
    rw [hκ, div_one, show (W 0).1 = Matrix.diagonal (fun _ ↦ 1) from h1_diag,
      hasEigenvaluesIn_diagonal_iff]
    intro _; norm_num
  have hbound : ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ (1 : ℝ) := fun k ↦ by
    cases k with
    | zero => dsimp [P_m, P_n]; simp [frobenius_norm_fin1]
    | succ k => dsimp [P_m, P_n]; simp
  have hdw1 : (1 / 4 : ℝ) ≤ derivWithin (traceInverseReg 1) (Ici 0) 1 := by
    rw [hdw 1 zero_le_one]; norm_num
  have hβ0 : regBeta (traceInverseReg 1) = 0 := by
    refine le_antisymm ?_ (regBeta_nonneg hρ)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add, regBeta_def]
    have hmem : min ε 1 ∈ regInvSlopeDom (traceInverseReg 1) :=
      (mem_regInvSlopeBarDom_iff.mp
        (hbar ▸ ⟨lt_min hε zero_lt_one, (min_le_right _ _).trans_eq (by norm_num)⟩)).1
    exact (csInf_le ⟨0, fun _ ht ↦ (regBeta_nonneg hρ).trans
      (regInvSlopeDom_subset_Ici_regBeta hρ ht)⟩ hmem).trans (min_le_left _ _)
  have hβ_lt : regBeta (traceInverseReg 1) < 1 / 4 := by rw [hβ0]; norm_num
  have hsc : StrongConvexOn (Icc (1 / 4) (regKappa (traceInverseReg 1))) (1 / 2)
      (dualPenaltyScalar (traceInverseReg 1)) := by
    have h := (strongConvexOn_dualPenaltyScalar_traceInverseReg zero_lt_one).2 (1 / 8)
      (by norm_num)
    rw [← hκ] at h
    rw [show (1 ^ 2 / 2 : ℝ) = 1 / 2 by norm_num] at h
    exact strongConvexOn_iff_convex.mpr (ConvexOn.subset (strongConvexOn_iff_convex.mp h)
      (fun w hw ↦ ⟨by linarith [hw.1], hw.2⟩) (convex_Icc _ _))
  obtain ⟨_, _, _, _, _, _, _, hclus⟩ :=
    genAltMin_convergence hρ hstrict hdiff A 0 zero_le_one zero_le_one hβ_lt
      hdw1 (by norm_num) hsc hAlt hW0 hbound
  let qStar : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ×
      selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) := (0, 0, 1)
  have hx_lim : Tendsto (fun k ↦ (P_m k, P_n k, W k)) atTop (𝓝 qStar) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    simp [qStar, P_m, P_n, W, Nat.ne_of_gt hk]
  have hmem_clus : qStar ∈ Optimization.clusterSet (fun k ↦ (P_m k, P_n k, W k)) :=
    Optimization.clusterSet_eq_singleton_of_tendsto hx_lim ▸ Set.mem_singleton qStar
  obtain ⟨_, _, _, hzero, _, _, hkl_out⟩ := hclus qStar hmem_clus
  obtain ⟨hsumm, hx_lim'⟩ := hkl_out hkl
  exact ⟨A, P_m, P_n, W, hneq, hAlt, hASD, hkl, hx_lim', hsumm, hzero⟩

end Papers.arxiv_2006_07702
