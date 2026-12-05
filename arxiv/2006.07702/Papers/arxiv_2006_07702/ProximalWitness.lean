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

public import Papers.arxiv_2006_07702.ProximalConvergence
import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Non-Stationary Kurdyka--Łojasiewicz Witness for Capped-$\ell_1$ Proximal BCD

Concrete non-vacuity witness demonstrating that a genuinely non-stationary extrapolated trajectory
with $w_k = 1/2 > 0$ satisfies `IsCappedL1ProxSeq`, satisfies
`VariationalAnalysis.HasLocalSubdiffKLAt` at `(0, 0, I_1, I_1)` for `cappedL1AugCompositeObj`
via `TauCeti.lojasiewiczProfile 4 (1 / 2)`, converges in full sequence with summable path
length, and yields stationarity of `rectNoiseCompositeObj (cappedL1Reg 1)`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_07702.exists_cappedL1Prox_kl_convergence_witness`: concrete non-stationary
  extrapolated trajectory $P_m(k) = (1/3)^k I_1, P_n(k) = 0, W(k) = W_{\mathrm{prev}}(k) = I_1$
  with explicit `VariationalAnalysis.HasLocalSubdiffKLAt` verification (`θ = 1 / 2`).

## Source correspondence

* Section 3.3 (`manuscript.tex:1155-1158, 1171-1174`).
-/

public section

namespace Papers.arxiv_2006_07702

open Filter Matrix Optimization Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

private lemma frobenius_norm_fin1' (X : Matrix (Fin 1) (Fin 1) ℝ) : ‖X‖ = |X 0 0| := by
  have hsq : ‖X‖ ^ 2 = |X 0 0| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, sq_abs]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sq]
  exact le_antisymm (le_of_sq_le_sq hsq.le (abs_nonneg _)) (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma mat_inner_smul_left_pw {a b : Type*} [Fintype a] [Fintype b] (c : ℝ)
    (X Y : Matrix a b ℝ) : ⟪c • X, Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]

private lemma isHermitian_smul_real' {ι : Type*} {c : ℝ} {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [isHermitian_iff_isSymm] at hA ⊢
  exact hA.smul c

private lemma box4_limitingSubdiff_eval_of_contDiffAt {M1 M2 SA : Type*}
    [NormedAddCommGroup M1] [NormedSpace ℝ M1] [NormedAddCommGroup M2] [NormedSpace ℝ M2]
    [NormedAddCommGroup SA] [NormedSpace ℝ SA] {K_W : Set SA} (hK : Convex ℝ K_W)
    {F : M1 × M2 × SA × SA → ℝ} {q : M1 × M2 × SA × SA} {L1 : M1 →L[ℝ] ℝ} {L2 : M2 →L[ℝ] ℝ}
    {L3 L4 : SA →L[ℝ] ℝ} (hF_cd : ContDiffAt ℝ 1 F q)
    (h1 : HasFDerivAt (fun P : M1 ↦ F (P, q.2.1, q.2.2.1, q.2.2.2)) L1 q.1)
    (h2 : HasFDerivAt (fun P : M2 ↦ F (q.1, P, q.2.2.1, q.2.2.2)) L2 q.2.1)
    (h3 : HasFDerivAt (fun U : SA ↦ F (q.1, q.2.1, U, q.2.2.2)) L3 q.2.2.1)
    (h4 : HasFDerivAt (fun V : SA ↦ F (q.1, q.2.1, q.2.2.1, V)) L4 q.2.2.2)
    {ξ : M1 × M2 × SA × SA →L[ℝ] ℝ}
    (hξ : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun p : M1 × M2 × SA × SA ↦ (F p : EReal) +
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ) p) q) :
    q.2.2.1 ∈ K_W ∧ (∀ u : M1, ξ (u, 0, 0, 0) = L1 u) ∧
      (∀ v : M2, ξ (0, v, 0, 0) = L2 v) ∧
      (∀ w : SA, (∃ δ : ℝ, 0 < δ ∧ q.2.2.1 + δ • w ∈ K_W ∧ q.2.2.1 - δ • w ∈ K_W) →
        ξ (0, 0, w, 0) = L3 w) ∧
      (∀ z : SA, ξ (0, 0, 0, z) = L4 z) := by
  let K := (Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ : Set (M1 × M2 × SA × SA))
  have hconv : Convex ℝ K := convex_univ.prod (convex_univ.prod (hK.prod convex_univ))
  have h0' : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun p : M1 × M2 × SA × SA ↦ VariationalAnalysis.charIndicator K p + (F p : EReal)) q := by
    have hfun : (fun p : M1 × M2 × SA × SA ↦
        (F p : EReal) + VariationalAnalysis.charIndicator K p) =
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
  have hqW : q.2.2.1 ∈ K_W := hq.2.2.1
  have hfnorm : ξ - fderiv ℝ F q ∈ VariationalAnalysis.frechetNormalCone K q :=
    (VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hconv hq) ▸
      ((VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hq).1
        hmem_ind)
  have hle : ∀ z ∈ K, (ξ - fderiv ℝ F q) (z - q) ≤ 0 :=
    (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hconv hq).1 hfnorm
  have hF_fd := (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
  let inc1 : M1 →L[ℝ] M1 × M2 × SA × SA := ContinuousLinearMap.inl ℝ M1 _
  let inc2 : M2 →L[ℝ] M1 × M2 × SA × SA :=
    (ContinuousLinearMap.inr ℝ M1 _).comp (ContinuousLinearMap.inl ℝ M2 _)
  let inc3 : SA →L[ℝ] M1 × M2 × SA × SA :=
    (ContinuousLinearMap.inr ℝ M1 _).comp
      ((ContinuousLinearMap.inr ℝ M2 _).comp (ContinuousLinearMap.inl ℝ SA SA))
  let inc4 : SA →L[ℝ] M1 × M2 × SA × SA :=
    (ContinuousLinearMap.inr ℝ M1 _).comp
      ((ContinuousLinearMap.inr ℝ M2 _).comp (ContinuousLinearMap.inr ℝ SA SA))
  have hd1 := (hF_fd.comp q.1 (((hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (q.2.1, q.2.2.1, q.2.2.2) q.1)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))).unique h1
  have hd2 := (hF_fd.comp q.2.1 (((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.1).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) q.2.1).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (q.2.2.1, q.2.2.2) q.2.1))).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))).unique h2
  have hd3 := (hF_fd.comp q.2.2.1 (((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.2.1).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) q.2.1 q.2.2.1).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) q.2.2.1).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) q.2.2.2 q.2.2.1)))).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))).unique h3
  have hd4 := (hF_fd.comp q.2.2.2 (((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.2.2).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) q.2.1 q.2.2.2).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) q.2.2.1 q.2.2.2).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) q.2.2.2)))).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))).unique h4
  refine ⟨hqW, fun u ↦ ?_, fun v ↦ ?_, fun w ⟨δ, hδ, hzp, hzm⟩ ↦ ?_, fun z ↦ ?_⟩
  · have ha := hle (q.1 + u, q.2.1, q.2.2.1, q.2.2.2) ⟨⟨⟩, ⟨⟩, hqW, ⟨⟩⟩
    have hb := hle (q.1 - u, q.2.1, q.2.2.1, q.2.2.2) ⟨⟨⟩, ⟨⟩, hqW, ⟨⟩⟩
    rw [show (q.1 + u, q.2.1, q.2.2.1, q.2.2.2) - q = inc1 u by ext <;> simp [inc1]] at ha
    rw [show (q.1 - u, q.2.1, q.2.2.1, q.2.2.2) - q = -inc1 u by
      ext <;> simp [inc1, sub_eq_add_neg], map_neg] at hb
    have hL1 : L1 u = fderiv ℝ F q (inc1 u) :=
      (congrArg (fun L : M1 →L[ℝ] ℝ ↦ L u) hd1).symm
    have hinc1 : inc1 u = (u, 0, 0, 0) := rfl
    change (ξ - fderiv ℝ F q) (inc1 u) ≤ 0 at ha
    rw [sub_apply] at ha hb
    rw [hinc1] at ha hb hL1
    linarith
  · have ha := hle (q.1, q.2.1 + v, q.2.2.1, q.2.2.2) ⟨⟨⟩, ⟨⟩, hqW, ⟨⟩⟩
    have hb := hle (q.1, q.2.1 - v, q.2.2.1, q.2.2.2) ⟨⟨⟩, ⟨⟩, hqW, ⟨⟩⟩
    rw [show (q.1, q.2.1 + v, q.2.2.1, q.2.2.2) - q = inc2 v by ext <;> simp [inc2]] at ha
    rw [show (q.1, q.2.1 - v, q.2.2.1, q.2.2.2) - q = -inc2 v by
      ext <;> simp [inc2, sub_eq_add_neg], map_neg] at hb
    have hL2 : L2 v = fderiv ℝ F q (inc2 v) :=
      (congrArg (fun L : M2 →L[ℝ] ℝ ↦ L v) hd2).symm
    have hinc2 : inc2 v = (0, v, 0, 0) := rfl
    rw [sub_apply] at ha hb
    rw [hinc2] at ha hb hL2
    linarith
  · have ha := hle (q.1, q.2.1, q.2.2.1 + δ • w, q.2.2.2) ⟨⟨⟩, ⟨⟩, hzp, ⟨⟩⟩
    have hb := hle (q.1, q.2.1, q.2.2.1 - δ • w, q.2.2.2) ⟨⟨⟩, ⟨⟩, hzm, ⟨⟩⟩
    rw [show (q.1, q.2.1, q.2.2.1 + δ • w, q.2.2.2) - q = δ • inc3 w by
      ext <;> simp [inc3], map_smul, smul_eq_mul] at ha
    rw [show (q.1, q.2.1, q.2.2.1 - δ • w, q.2.2.2) - q = (-δ) • inc3 w by
      ext <;> simp [inc3, sub_eq_add_neg], map_smul, smul_eq_mul] at hb
    have h1' : (ξ - fderiv ℝ F q) (inc3 w) ≤ 0 := by nlinarith
    have h2' : 0 ≤ (ξ - fderiv ℝ F q) (inc3 w) := by nlinarith
    have hL3 : L3 w = fderiv ℝ F q (inc3 w) :=
      (congrArg (fun L : SA →L[ℝ] ℝ ↦ L w) hd3).symm
    have hinc3 : inc3 w = (0, 0, w, 0) := rfl
    rw [sub_apply] at h1' h2'
    rw [hinc3] at h1' h2' hL3
    linarith
  · have ha := hle (q.1, q.2.1, q.2.2.1, q.2.2.2 + z) ⟨⟨⟩, ⟨⟩, hqW, ⟨⟩⟩
    have hb := hle (q.1, q.2.1, q.2.2.1, q.2.2.2 - z) ⟨⟨⟩, ⟨⟩, hqW, ⟨⟩⟩
    rw [show (q.1, q.2.1, q.2.2.1, q.2.2.2 + z) - q = inc4 z by ext <;> simp [inc4]] at ha
    rw [show (q.1, q.2.1, q.2.2.1, q.2.2.2 - z) - q = -inc4 z by
      ext <;> simp [inc4, sub_eq_add_neg], map_neg] at hb
    have hL4 : L4 z = fderiv ℝ F q (inc4 z) :=
      (congrArg (fun L : SA →L[ℝ] ℝ ↦ L z) hd4).symm
    have hinc4 : inc4 z = (0, 0, 0, z) := rfl
    rw [sub_apply] at ha hb
    rw [hinc4] at ha hb hL4
    linarith

private lemma hasLocalSubdiffKLAt_cappedL1_witness
    (A : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ) (hA : ∀ X, A X = X 0 0) :
    VariationalAnalysis.HasLocalSubdiffKLAt
      (cappedL1AugCompositeObj 1 ((2 + 2 * 2 * (1 / 2) ^ 2) / 4) A 0 1)
      ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
        (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)),
        (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))) := by
  let c_Lyap : ℝ := (2 + 2 * 2 * (1 / 2) ^ 2) / 4
  have hc_val : c_Lyap = 3 / 4 := by dsimp [c_Lyap]; norm_num
  let Q := Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ×
    selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) × selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)
  let qStar : Q := (0, 0, 1, 1)
  let F_aug : Q → ℝ := fun q ↦
    cappedL1SmoothObj 1 A 0 1 q.1 q.2.1 q.2.2.1.1 + c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2
  let K_W : Set (selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)) := {W | IsBoxPSD 1 W.1}
  let K : Set Q := Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ
  have hconv_W : Convex ℝ K_W := convex_isBoxPSD_sa 1 1
  have h1_diag : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ 1) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have h1_box : IsBoxPSD 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [h1_diag, isBoxPSD_diagonal_iff]; intro _; exact ⟨zero_le_one, le_rfl⟩
  have hF_star : F_aug qStar = 0 := by
    dsimp only [F_aug, qStar]
    have h1coe : ((1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)) : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
      rfl
    rw [cappedL1SmoothObj_def, Matrix.transpose_zero, Matrix.mul_zero, add_zero, zero_sub,
      div_one, one_smul, h1coe, inner_neg_left, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one,
      map_zero, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, sub_self,
      norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    ring
  have hphi_star : cappedL1AugCompositeObj 1 c_Lyap A 0 1 qStar = 0 := by
    rw [cappedL1AugCompositeObj_def,
      VariationalAnalysis.charIndicator_of_mem (⟨⟨⟩, ⟨⟩, h1_box, ⟨⟩⟩ : qStar ∈ K)]
    change (F_aug qStar : EReal) + 0 = 0
    rw [hF_star, EReal.coe_zero, add_zero]
  refine ⟨by rw [hphi_star]; exact EReal.coe_ne_bot _, by rw [hphi_star]; exact EReal.coe_ne_top _,
    Metric.ball qStar (1 / 8), Metric.ball_mem_nhds qStar (by norm_num), 1,
    TauCeti.lojasiewiczProfile 4 (1 / 2),
    TauCeti.isDesingularizingOn_lojasiewiczProfile zero_lt_one (by norm_num)
      ⟨by norm_num, by norm_num⟩,
    fun q hqU _ htop hval ξ hξ ↦ ?_⟩
  rw [hphi_star, EReal.toReal_zero, zero_add] at hval
  rw [hphi_star, EReal.toReal_zero, sub_zero]
  have hqK : q ∈ K := by
    by_contra hnk
    exact htop (by rw [cappedL1AugCompositeObj_def, VariationalAnalysis.charIndicator_of_notMem hnk,
      EReal.coe_add_top])
  have hq_box : IsBoxPSD 1 q.2.2.1.1 := hqK.2.2.1
  set x := q.1 0 0; set y := q.2.1 0 0; set w := q.2.2.1.1 0 0; set wp := q.2.2.2.1 0 0
  have hqw_eq : q.2.2.1.1 = Matrix.diagonal (fun _ ↦ w) := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [w]
  have hw_box : 0 ≤ w ∧ w ≤ 1 := by
    have h := hq_box; rw [hqw_eq, isBoxPSD_diagonal_iff] at h; exact h 0
  have hdist : ‖q - qStar‖ < 1 / 8 := by rwa [Metric.mem_ball, dist_eq_norm] at hqU
  have hx_abs : |x| < 1 / 8 := by
    have h1 : ‖q.1 - 0‖ ≤ ‖q - qStar‖ := norm_fst_le (q - qStar)
    rw [sub_zero, frobenius_norm_fin1'] at h1; linarith
  have hy_abs : |y| < 1 / 8 := by
    have h1 : ‖q.2.1 - 0‖ ≤ ‖q - qStar‖ := (norm_fst_le _).trans (norm_snd_le (q - qStar))
    rw [sub_zero, frobenius_norm_fin1'] at h1; linarith
  have hw_abs : |w - 1| < 1 / 8 := by
    have h1 : ‖(q.2.2.1 - 1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))‖ ≤ ‖q - qStar‖ :=
      (norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le (q - qStar)))
    have hnorm : ‖q.2.2.1.1 - (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |w - 1| := by
      simpa [w] using frobenius_norm_fin1' (q.2.2.1.1 - 1)
    change ‖q.2.2.1.1 - 1‖ ≤ _ at h1
    rw [hnorm] at h1; linarith
  have hwp_abs : |wp - 1| < 1 / 8 := by
    have h1 : ‖(q.2.2.2 - 1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))‖ ≤ ‖q - qStar‖ :=
      (norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le (q - qStar)))
    have hnorm : ‖q.2.2.2.1 - (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |wp - 1| := by
      simpa [wp] using frobenius_norm_fin1' (q.2.2.2.1 - 1)
    change ‖q.2.2.2.1 - 1‖ ≤ _ at h1
    rw [hnorm] at h1; linarith
  have hw_gt : 7 / 8 < w := by linarith [(abs_lt.mp hw_abs).1]
  have hwwp_abs : |w - wp| < 1 / 4 := by
    calc |w - wp| = |(w - 1) - (wp - 1)| := by ring_nf
      _ ≤ |w - 1| + |wp - 1| := abs_sub _ _
      _ < 1 / 8 + 1 / 8 := add_lt_add hw_abs hwp_abs
      _ = 1 / 4 := by norm_num
  have hFq_eq : F_aug q =
      (x ^ 2 + y ^ 2) * w + (1 - w) + (1 / 2) * (x * y) ^ 2 + (3 / 4) * (w - wp) ^ 2 := by
    have h1 : ⟪q.1ᵀ * q.1 + q.2.1ᵀ * q.2.1 - (1 / (1 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ),
        q.2.2.1.1⟫_ℝ = (x ^ 2 + y ^ 2 - 1) * w := by
      rw [frobenius_real_inner_eq_sum_mul]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.sub_apply,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, div_one, mul_one]
      dsimp only [x, y, w]; ring
    have h2 : (1 / 2 : ℝ) * ‖A (q.1 * q.2.1ᵀ) - 0‖ ^ 2 = (1 / 2) * (x * y) ^ 2 := by
      rw [sub_zero, hA, Real.norm_eq_abs, sq_abs]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      rfl
    have h3 : ‖q.2.2.1 - q.2.2.2‖ ^ 2 = (w - wp) ^ 2 := by
      change ‖q.2.2.1.1 - q.2.2.2.1‖ ^ 2 = _
      rw [frobenius_norm_fin1', sq_abs]; rfl
    dsimp only [F_aug]; rw [cappedL1SmoothObj_def, h1, h2, h3, hc_val]; ring
  have hphi_q : cappedL1AugCompositeObj 1 c_Lyap A 0 1 q = (F_aug q : EReal) := by
    rw [cappedL1AugCompositeObj_def, VariationalAnalysis.charIndicator_of_mem hqK, add_zero]
  have htoReal_q : (cappedL1AugCompositeObj 1 c_Lyap A 0 1 q).toReal = F_aug q := by
    rw [hphi_q, EReal.toReal_coe]
  have hval' : F_aug q ∈ Ioo 0 1 := htoReal_q ▸ hval
  have hF_cd : ContDiffAt ℝ 1 F_aug q := by
    let saCLM : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
      LinearMap.mkContinuous
        { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1
        fun U ↦ by rw [one_mul]; rfl
    have h1 : ContDiff ℝ 1 (fun p : Q ↦ cappedL1SmoothObj 1 A 0 1 p.1 p.2.1 p.2.2.1.1) :=
      (cappedL1SmoothObj_contDiff 1 A 0 1).comp
        (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
          (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))
    have hdiff_mat : ContDiff ℝ 1 (fun p : Q ↦ (p.2.2.1 - p.2.2.2 : selfAdjoint _).1) :=
      saCLM.contDiff.comp ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).sub
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
    have h2 : ContDiff ℝ 1
        (fun p : Q ↦ c_Lyap * ⟪(p.2.2.1 - p.2.2.2).1, (p.2.2.1 - p.2.2.2).1⟫_ℝ) :=
      contDiff_const.mul (ContDiff.inner ℝ hdiff_mat hdiff_mat)
    have hfun : F_aug = fun p : Q ↦ cappedL1SmoothObj 1 A 0 1 p.1 p.2.1 p.2.2.1.1 +
        c_Lyap * ⟪(p.2.2.1 - p.2.2.2).1, (p.2.2.1 - p.2.2.2).1⟫_ℝ :=
      funext fun p ↦ by
        have hns : ‖p.2.2.1 - p.2.2.2‖ ^ 2 =
            ⟪(p.2.2.1 - p.2.2.2).1, (p.2.2.1 - p.2.2.2).1⟫_ℝ :=
          (real_inner_self_eq_norm_sq (p.2.2.1 - p.2.2.2).1).symm
        rw [← hns]
    exact (hfun ▸ (h1.add h2)).contDiffAt
  let G_w := q.1ᵀ * q.1 + q.2.1ᵀ * q.2.1 - (1 / (1 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
    (2 * c_Lyap) • (q.2.2.1.1 - q.2.2.2.1)
  let G_wp := (-2 * c_Lyap) • (q.2.2.1.1 - q.2.2.2.1)
  have h1 : HasFDerivAt (fun P : Matrix (Fin 1) (Fin 1) ℝ ↦ F_aug (P, q.2.1, q.2.2.1, q.2.2.2))
      (innerMatCLM (gradPm A 0 1 q.1 q.2.1 q.2.2.1.1)) q.1 :=
    (cappedL1SmoothObj_hasFDerivAt_left zero_lt_one A 0 1 q.1 q.2.1 hq_box).add_const
      (c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2)
  have h2 : HasFDerivAt (fun P : Matrix (Fin 1) (Fin 1) ℝ ↦ F_aug (q.1, P, q.2.2.1, q.2.2.2))
      (innerMatCLM (gradPn A 0 1 q.1 q.2.1 q.2.2.1.1)) q.2.1 :=
    (cappedL1SmoothObj_hasFDerivAt_right zero_lt_one A 0 1 q.1 q.2.1 hq_box).add_const
      (c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2)
  have h3 : HasFDerivAt (fun U : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) ↦
      F_aug (q.1, q.2.1, U, q.2.2.2)) (saInnerMatCLM G_w) q.2.2.1 := by
    have hsm := cappedL1SmoothObj_hasFDerivAt_W 1 A 0 1 q.1 q.2.1 q.2.2.1
    have hq_fd : HasFDerivAt (fun U : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) ↦
        c_Lyap * ‖U - q.2.2.2‖ ^ 2)
        (saInnerMatCLM ((2 * c_Lyap) • (q.2.2.1.1 - q.2.2.2.1))) q.2.2.1 := by
      refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
      refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))
        (div_pos hε (by positivity : 0 < |c_Lyap| + 1))] with D hD
      rw [Metric.mem_closedBall, dist_zero_right] at hD
      have hs : ‖(q.2.2.1 + D) - q.2.2.2‖ ^ 2 = ‖(q.2.2.1.1 - q.2.2.2.1) + D.1‖ ^ 2 := by
        change ‖(q.2.2.1.1 + D.1) - q.2.2.2.1‖ ^ 2 = _
        rw [show q.2.2.1.1 + D.1 - q.2.2.2.1 = (q.2.2.1.1 - q.2.2.2.1) + D.1 by abel]
      have hid : c_Lyap * ‖(q.2.2.1 + D) - q.2.2.2‖ ^ 2 - c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2 -
          saInnerMatCLM ((2 * c_Lyap) • (q.2.2.1.1 - q.2.2.2.1)) D = c_Lyap * ‖D.1‖ ^ 2 := by
        rw [saInnerMatCLM_apply, hs, norm_add_sq_real, mat_inner_smul_left_pw]
        change c_Lyap * _ - c_Lyap * ‖q.2.2.1.1 - q.2.2.2.1‖ ^ 2 - _ = _
        ring
      change ‖c_Lyap * ‖(q.2.2.1 + D) - q.2.2.2‖ ^ 2 - c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2 -
          saInnerMatCLM ((2 * c_Lyap) • (q.2.2.1.1 - q.2.2.2.1)) D‖ ≤ ε * ‖D.1‖
      rw [hid, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖D.1‖), sq]
      have hD' : ‖D.1‖ ≤ ε / (|c_Lyap| + 1) := hD
      calc |c_Lyap| * (‖D.1‖ * ‖D.1‖) ≤ (|c_Lyap| + 1) * ‖D.1‖ * ‖D.1‖ := by
            nlinarith only [norm_nonneg D.1, sq_nonneg ‖D.1‖]
        _ ≤ (|c_Lyap| + 1) * (ε / (|c_Lyap| + 1)) * ‖D.1‖ := by gcongr
        _ = ε * ‖D.1‖ := by field_simp [(by positivity : |c_Lyap| + 1 ≠ 0)]
    refine (hsm.add hq_fd).congr_fderiv (ContinuousLinearMap.ext fun D ↦ ?_)
    change saInnerMatCLM _ D + saInnerMatCLM _ D = saInnerMatCLM G_w D
    simp only [saInnerMatCLM_apply, G_w]
    rw [← inner_add_left]
  have h4 : HasFDerivAt (fun V : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) ↦
      F_aug (q.1, q.2.1, q.2.2.1, V)) (saInnerMatCLM G_wp) q.2.2.2 := by
    have hq_fd : HasFDerivAt (fun V : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) ↦
        c_Lyap * ‖q.2.2.1 - V‖ ^ 2) (saInnerMatCLM G_wp) q.2.2.2 := by
      refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
      refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))
        (div_pos hε (by positivity : 0 < |c_Lyap| + 1))] with D hD
      rw [Metric.mem_closedBall, dist_zero_right] at hD
      have hs : ‖q.2.2.1 - (q.2.2.2 + D)‖ ^ 2 = ‖(q.2.2.1.1 - q.2.2.2.1) - D.1‖ ^ 2 := by
        change ‖q.2.2.1.1 - (q.2.2.2.1 + D.1)‖ ^ 2 = _
        rw [show q.2.2.1.1 - (q.2.2.2.1 + D.1) = (q.2.2.1.1 - q.2.2.2.1) - D.1 by abel]
      have hid : c_Lyap * ‖q.2.2.1 - (q.2.2.2 + D)‖ ^ 2 - c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2 -
          saInnerMatCLM G_wp D = c_Lyap * ‖D.1‖ ^ 2 := by
        rw [saInnerMatCLM_apply, hs, norm_sub_sq_real]
        change c_Lyap * _ - c_Lyap * ‖q.2.2.1.1 - q.2.2.2.1‖ ^ 2 -
            ⟪(-2 * c_Lyap) • (q.2.2.1.1 - q.2.2.2.1), D.1⟫_ℝ = _
        rw [mat_inner_smul_left_pw]; ring
      change ‖c_Lyap * ‖q.2.2.1 - (q.2.2.2 + D)‖ ^ 2 - c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2 -
          saInnerMatCLM G_wp D‖ ≤ ε * ‖D.1‖
      rw [hid, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖D.1‖), sq]
      have hD' : ‖D.1‖ ≤ ε / (|c_Lyap| + 1) := hD
      calc |c_Lyap| * (‖D.1‖ * ‖D.1‖) ≤ (|c_Lyap| + 1) * ‖D.1‖ * ‖D.1‖ := by
            nlinarith only [norm_nonneg D.1, sq_nonneg ‖D.1‖]
        _ ≤ (|c_Lyap| + 1) * (ε / (|c_Lyap| + 1)) * ‖D.1‖ := by gcongr
        _ = ε * ‖D.1‖ := by field_simp [(by positivity : |c_Lyap| + 1 ≠ 0)]
    exact hq_fd.const_add (cappedL1SmoothObj 1 A 0 1 q.1 q.2.1 q.2.2.1.1)
  have hξ_eq : cappedL1AugCompositeObj 1 c_Lyap A 0 1 = fun p : Q ↦
      (F_aug p : EReal) + VariationalAnalysis.charIndicator K p :=
    funext fun p ↦ by rw [cappedL1AugCompositeObj_def]
  obtain ⟨_, hξ_m_all, hξ_n_all, hξ_w_all, hξ_wp_all⟩ :=
    box4_limitingSubdiff_eval_of_contDiffAt hconv_W hF_cd h1 h2 h3 h4 (hξ_eq ▸ hξ)
  have hξ_m : ξ ((1 : Matrix (Fin 1) (Fin 1) ℝ), 0, 0, 0) = x * (2 * w + y ^ 2) := by
    rw [hξ_m_all 1, innerMatCLM_apply, gradPm_apply, frobenius_real_inner_eq_sum_mul]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply_eq, matrixAdjoint_apply, hA,
      Matrix.transpose_apply, Matrix.single_apply, true_and, ↓reduceIte, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, smul_eq_mul]
    dsimp only [x, y, w]; ring
  have hξ_n : ξ (0, (1 : Matrix (Fin 1) (Fin 1) ℝ), 0, 0) = y * (2 * w + x ^ 2) := by
    rw [hξ_n_all 1, innerMatCLM_apply, gradPn_apply, frobenius_real_inner_eq_sum_mul]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply_eq, matrixAdjoint_apply, hA,
      Matrix.transpose_apply, Matrix.single_apply, true_and, ↓reduceIte, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, smul_eq_mul]
    dsimp only [x, y, w]; ring
  have hξ_wp : ξ (0, 0, 0, (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))) =
      -(3 / 2 : ℝ) * (w - wp) := by
    rw [hξ_wp_all 1, saInnerMatCLM_apply, frobenius_real_inner_eq_sum_mul]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, G_wp,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hc_val]
    have h100 : ((1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)).1 0 0) = 1 := rfl
    rw [h100]; dsimp only [w, wp]; ring
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [frobenius_norm_fin1', Matrix.one_apply_eq, abs_one]
  have hnorm1_sa : ‖(1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))‖ = 1 := hnorm1
  have hn1 : ‖((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
      (0 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)),
      (0 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)))‖ ≤ 1 := by
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, hnorm1, norm_zero]; norm_num
  have hn2 : ‖((0 : Matrix (Fin 1) (Fin 1) ℝ), (1 : Matrix (Fin 1) (Fin 1) ℝ),
      (0 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)),
      (0 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)))‖ ≤ 1 := by
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, hnorm1, norm_zero]; norm_num
  have hn3 : ‖((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
      (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)),
      (0 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)))‖ ≤ 1 := by
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, hnorm1_sa, norm_zero]; norm_num
  have hn4 : ‖((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
      (0 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)),
      (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)))‖ ≤ 1 := by
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, hnorm1_sa, norm_zero]; norm_num
  have hx_le : x ^ 2 ≤ (4 / 9 : ℝ) * ‖ξ‖ ^ 2 := by
    have h1' : |x * (2 * w + y ^ 2)| ≤ ‖ξ‖ := by
      rw [← hξ_m, ← Real.norm_eq_abs]
      exact (ξ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg ξ) hn1)
    have h2' : (3 / 2 : ℝ) * |x| ≤ |x * (2 * w + y ^ 2)| := by
      rw [abs_mul, abs_of_pos (show 0 < 2 * w + y ^ 2 by nlinarith only [hw_gt, sq_nonneg y])]
      nlinarith only [abs_nonneg x, sq_nonneg y, hw_gt]
    have h3' : ((3 / 2 : ℝ) * |x|) ^ 2 ≤ ‖ξ‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h2'.trans h1') 2
    rw [mul_pow, sq_abs] at h3'; linarith
  have hy_le : y ^ 2 ≤ (4 / 9 : ℝ) * ‖ξ‖ ^ 2 := by
    have h1' : |y * (2 * w + x ^ 2)| ≤ ‖ξ‖ := by
      rw [← hξ_n, ← Real.norm_eq_abs]
      exact (ξ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg ξ) hn2)
    have h2' : (3 / 2 : ℝ) * |y| ≤ |y * (2 * w + x ^ 2)| := by
      rw [abs_mul, abs_of_pos (show 0 < 2 * w + x ^ 2 by nlinarith only [hw_gt, sq_nonneg x])]
      nlinarith only [abs_nonneg y, sq_nonneg x, hw_gt]
    have h3' : ((3 / 2 : ℝ) * |y|) ^ 2 ≤ ‖ξ‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h2'.trans h1') 2
    rw [mul_pow, sq_abs] at h3'; linarith
  have hwp_le : (w - wp) ^ 2 ≤ (4 / 9 : ℝ) * ‖ξ‖ ^ 2 := by
    have h1' : |(3 / 2 : ℝ) * (w - wp)| ≤ ‖ξ‖ := by
      rw [show (3 / 2 : ℝ) * (w - wp) = -ξ (0, 0, 0, (1 : selfAdjoint _)) by
          rw [hξ_wp]; ring, abs_neg, ← Real.norm_eq_abs]
      exact (ξ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg ξ) hn4)
    have h2' : (3 / 2 : ℝ) * |w - wp| ≤ ‖ξ‖ := by
      rwa [← abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), ← abs_mul]
    have h3' : ((3 / 2 : ℝ) * |w - wp|) ^ 2 ≤ ‖ξ‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2' 2
    rw [mul_pow, sq_abs] at h3'; linarith
  have hF_le : F_aug q ≤ 4 * ‖ξ‖ ^ 2 := by
    have hxsq : x ^ 2 ≤ 1 / 64 := by
      have h := pow_le_pow_left₀ (abs_nonneg x) hx_abs.le 2
      rw [sq_abs] at h; linarith
    have hysq : y ^ 2 ≤ 1 / 64 := by
      have h := pow_le_pow_left₀ (abs_nonneg y) hy_abs.le 2
      rw [sq_abs] at h; linarith
    have hwpsq : (w - wp) ^ 2 ≤ 1 / 16 := by
      have h := pow_le_pow_left₀ (abs_nonneg (w - wp)) hwwp_abs.le 2
      rw [sq_abs] at h; linarith
    rcases eq_or_lt_of_le hw_box.2 with hw1 | hw_lt
    · have hxy_bound : (x * y) ^ 2 ≤ x ^ 2 := by nlinarith only [hysq, sq_nonneg x]
      rw [hw1] at hwp_le
      rw [hFq_eq, hw1, sub_self, add_zero]
      nlinarith only [hx_le, hy_le, hwp_le, hxy_bound]
    · have hw_pos : 0 < w := by linarith
      let δ := min (1 - w) w
      have hδ : 0 < δ := lt_min (sub_pos.mpr hw_lt) hw_pos
      have hzp : q.2.2.1 + δ • (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)) ∈ K_W := by
        rw [Set.mem_ofPred_eq,
          show (q.2.2.1 + δ • (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))).1 =
              Matrix.diagonal (fun _ ↦ w + δ) by
            ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [w],
          isBoxPSD_diagonal_iff]
        intro _; exact ⟨by linarith [min_le_right (1 - w) w], by linarith [min_le_left (1 - w) w]⟩
      have hzm : q.2.2.1 - δ • (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)) ∈ K_W := by
        rw [Set.mem_ofPred_eq,
          show (q.2.2.1 - δ • (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))).1 =
              Matrix.diagonal (fun _ ↦ w - δ) by
            ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [w],
          isBoxPSD_diagonal_iff]
        intro _; exact ⟨by linarith [min_le_right (1 - w) w], by linarith [min_le_left (1 - w) w]⟩
      have hξ_w : ξ (0, 0, (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)), 0) =
          x ^ 2 + y ^ 2 - 1 + (3 / 2) * (w - wp) := by
        rw [hξ_w_all 1 ⟨δ, hδ, hzp, hzm⟩, saInnerMatCLM_apply, frobenius_real_inner_eq_sum_mul]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, G_w,
          Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, div_one, hc_val]
        have h100 : ((1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)).1 0 0) = 1 := rfl
        rw [h100]; dsimp only [x, y, w, wp]; ring
      have hneg_w : ξ (0, 0, (1 : selfAdjoint _), 0) ≤ -(1 / 2 : ℝ) := by
        have h1' : w - wp < 1 / 4 := (abs_lt.mp hwwp_abs).2
        rw [hξ_w]; linarith only [hxsq, hysq, h1']
      have hnorm_ge : (1 / 2 : ℝ) ≤ ‖ξ‖ := by
        have h1' : |ξ (0, 0, (1 : selfAdjoint _), 0)| ≤ ‖ξ‖ := by
          rw [← Real.norm_eq_abs]
          exact (ξ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg ξ) hn3)
        exact (by linarith : (1 / 2 : ℝ) ≤ -ξ (0, 0, 1, 0)).trans ((neg_le_abs _).trans h1')
      have hξ_sq : (1 / 4 : ℝ) ≤ ‖ξ‖ ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hnorm_ge 2
        linarith
      have hF_q4 : F_aug q ≤ 1 / 4 := by
        have h1w : 1 - w < 1 / 8 := by linarith
        have hxy2 : (x * y) ^ 2 ≤ 1 / 4096 := by
          nlinarith only [hxsq, hysq, sq_nonneg x, sq_nonneg y]
        rw [hFq_eq]
        nlinarith only [hxsq, hysq, hwpsq, h1w, hxy2, hw_box.1, hw_box.2]
      linarith only [hF_q4, hξ_sq]
  rw [htoReal_q, TauCeti.deriv_lojasiewiczProfile (by norm_num) hval'.1, Real.rpow_neg hval'.1.le,
    ← Real.sqrt_eq_rpow]
  have hsq_goal : Real.sqrt (F_aug q) ≤ 4 * ‖ξ‖ := by
    have h4' : F_aug q ≤ (4 * ‖ξ‖) ^ 2 := by nlinarith only [hF_le, sq_nonneg ‖ξ‖]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h4'⟩
  rw [← div_eq_mul_inv, mul_comm, ← mul_div_assoc, one_le_div (Real.sqrt_pos.mpr hval'.1)]
  exact hsq_goal.trans_eq (mul_comm _ _)

/-- **Concrete extrapolated non-vacuity witness for `IsCappedL1ProxSeq`**
(`manuscript.tex:1155-1158, 1171-1174`): for $m = n = r = 1$, $E = \mathbb{R}$, $A X = X_{0,0}$,
$b = 0$, $\beta = 1$, $\gamma = 1$, $\tau_P = 1$, $L_{\min} = L_{\max} = 2$, $w_{\max} = 1 / 2$,
and constant nonzero extrapolation $w_W(k) = 1 / 2$, the non-stationary geometric trajectory
$P_m(k) = (1/3)^k I_1, P_n(k) = 0, W(k) = W_{\mathrm{prev}}(k) = I_1$ satisfies
`IsCappedL1ProxSeq`, satisfies `VariationalAnalysis.HasLocalSubdiffKLAt` at `(0, 0, I_1, I_1)`
via `TauCeti.lojasiewiczProfile 4 (1 / 2)`, converges with summable path length, and exhibits
composite stationarity for both `cappedL1AugCompositeObj` and
`rectNoiseCompositeObj (cappedL1Reg 1)`. -/
theorem exists_cappedL1Prox_kl_convergence_witness :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ)
      (P_m : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (P_n : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (W W_prev : ℕ → selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))
      (L_W w_W : ℕ → ℝ),
      let c_Lyap := (2 + 2 * 2 * (1 / 2 : ℝ) ^ 2) / 4
      let y : ℕ → Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ×
          selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) ×
          selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ (P_m k, P_n k, W k, W_prev k)
      let x : ℕ → Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ×
          selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ (P_m k, P_n k, W k)
      y 1 ≠ y 0 ∧ x 1 ≠ x 0 ∧
        IsCappedL1ProxSeq 1 1 A 0 1 P_m P_n W W_prev L_W w_W 2 2 (1 / 2) ∧
        (∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ 1) ∧
        VariationalAnalysis.HasLocalSubdiffKLAt
          (cappedL1AugCompositeObj 1 c_Lyap A 0 1)
          ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
            (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)),
            (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))) ∧
        Tendsto y atTop (𝓝 ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
          (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)),
          (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)))) ∧
        Tendsto x atTop (𝓝 ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
          (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)))) ∧
        Summable (fun k ↦ ‖y (k + 1) - y k‖) ∧
        Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
        (0 : _ →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (cappedL1AugCompositeObj 1 c_Lyap A 0 1)
            ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
              (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)),
              (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))) ∧
        (0 : _ →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (rectNoiseCompositeObj (cappedL1Reg 1) A 0 1)
            ((0 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 1) ℝ),
              (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun X ↦ X 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1
      fun X ↦ by change |X 0 0| ≤ 1 * ‖X‖; rw [one_mul, frobenius_norm_fin1']
  have hA : ∀ X : Matrix (Fin 1) (Fin 1) ℝ, A X = X 0 0 := fun _ ↦ rfl
  let P_m : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun k ↦ ((1 / 3 : ℝ) ^ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let P_n : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let W : ℕ → selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) := fun _ ↦ 1
  let W_prev : ℕ → selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) := fun _ ↦ 1
  let L_W : ℕ → ℝ := fun _ ↦ 2
  let w_W : ℕ → ℝ := fun _ ↦ 1 / 2
  have h1_diag : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ 1) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have h1_box : IsBoxPSD 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [h1_diag, isBoxPSD_diagonal_iff]; intro _; exact ⟨zero_le_one, le_rfl⟩
  have hproj_scalar (c : ℝ) (hc : 1 ≤ c) :
      projBoxPSD 1 (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    let Z := c • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hZh : Z.IsHermitian := isHermitian_smul_real' isHermitian_one
    rw [projBoxPSD_of_isHermitian 1 hZh]
    let V := orderedEigvecs hZh
    have hV : Vᵀ * V = 1 := orderedEigvecs_transpose_mul_self hZh
    have hVV : V * Vᵀ = 1 := orderedEigvecs_mul_transpose_self hZh
    have hlam : ∀ i : Fin 1, orderedEigval hZh i = c := fun i ↦ by
      have hspec := spectral_decomp_orderedEigvecs hZh
      have hZ_eq : Vᵀ * Z * V = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        dsimp only [Z]; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
      have hdiag_eq :
          Matrix.diagonal (orderedEigval hZh) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        calc Matrix.diagonal (orderedEigval hZh)
            = (Vᵀ * V) * Matrix.diagonal (orderedEigval hZh) * (Vᵀ * V) := by
                rw [hV, Matrix.one_mul, Matrix.mul_one]
          _ = Vᵀ * (V * Matrix.diagonal (orderedEigval hZh) * Vᵀ) * V := by
                simp only [Matrix.mul_assoc]
          _ = Vᵀ * Z * V := by rw [← hspec]
          _ = c • 1 := hZ_eq
      exact by simpa using congrFun (congrFun hdiag_eq i) i
    have hd_eq : Matrix.diagonal (fun i ↦ min (max (orderedEigval hZh i) 0) 1) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [hlam, max_eq_left (zero_le_one.trans hc), min_eq_right hc]
    change V * Matrix.diagonal _ * Vᵀ = 1
    rw [hd_eq, Matrix.mul_one, hVV]
  have hobj_val (P Q : Matrix (Fin 1) (Fin 1) ℝ) :
      rectNoiseObj (dualPenaltyScalar (cappedL1Reg 1)) A 0 1 P Q 1 =
        (P 0 0) ^ 2 + (Q 0 0) ^ 2 + (1 / 2) * ((P 0 0) * (Q 0 0)) ^ 2 := by
    rw [cappedL1_rectNoiseObj_eq zero_lt_one A 0 1 P Q h1_box, cappedL1SmoothObj_def]
    have h1 : ⟪Pᵀ * P + Qᵀ * Q - (1 / (1 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ), 1⟫_ℝ =
        (P 0 0) ^ 2 + (Q 0 0) ^ 2 - 1 := by
      rw [frobenius_real_inner_eq_sum_mul]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.sub_apply,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, div_one, mul_one]
      ring
    have h2 : (1 / 2 : ℝ) * ‖A (P * Qᵀ) - 0‖ ^ 2 = (1 / 2) * ((P 0 0) * (Q 0 0)) ^ 2 := by
      rw [sub_zero, hA, Real.norm_eq_abs, sq_abs]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
    rw [h1, h2]; norm_num
  have hnorm_fin1_sq (X Y : Matrix (Fin 1) (Fin 1) ℝ) : ‖X - Y‖ ^ 2 = (X 0 0 - Y 0 0) ^ 2 := by
    rw [frobenius_norm_fin1', sq_abs]; rfl
  have h1_coe : ((1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)) : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
    rfl
  have hseq : IsCappedL1ProxSeq 1 1 A 0 1 P_m P_n W W_prev L_W w_W 2 2 (1 / 2) := by
    rw [isCappedL1ProxSeq_iff]
    refine ⟨h1_box, rfl, one_pos, by norm_num, le_rfl, by norm_num, by norm_num, fun k ↦ ?_⟩
    refine ⟨fun P ↦ ?_, fun P ↦ ?_, ⟨le_rfl, le_rfl⟩, ⟨by norm_num, le_rfl⟩, rfl, ?_⟩
    · dsimp only [P_n, W]
      rw [h1_coe, hobj_val, hobj_val, hnorm_fin1_sq, hnorm_fin1_sq]
      simp only [Matrix.zero_apply, add_zero, mul_zero, P_m, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, pow_succ]
      nlinarith [sq_nonneg (P 0 0 - (1 / 3 : ℝ) ^ k * (1 / 3))]
    · dsimp only [W]
      rw [h1_coe, hobj_val, hobj_val, hnorm_fin1_sq, hnorm_fin1_sq]
      simp only [P_n, Matrix.zero_apply, sub_zero]
      have ha : 0 ≤ (P 0 0) ^ 2 := sq_nonneg _
      have hb : 0 ≤ (1 / 2 : ℝ) * (P_m (k + 1) 0 0 * P 0 0) ^ 2 := by positivity
      linarith
    · dsimp only [W, W_prev, w_W, L_W, P_n, P_m]
      have harg : (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 / 2 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) + (1 / 2 : ℝ) •
          ((1 / 1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
            ((((1 / 3 : ℝ) ^ (k + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *
              ((1 / 3 : ℝ) ^ (k + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) + 0ᵀ * 0)) =
          (1 + (1 - (1 / 3 : ℝ) ^ (2 * (k + 1))) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp [pow_mul']; ring
      have hc : 1 ≤ 1 + (1 - (1 / 3 : ℝ) ^ (2 * (k + 1))) / 2 := by
        have hle : (1 / 3 : ℝ) ^ (2 * (k + 1)) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      change (1 : Matrix (Fin 1) (Fin 1) ℝ) = projBoxPSD 1 _
      rw [h1_coe, harg, hproj_scalar _ hc]
  have hbound : ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ 1 := fun k ↦ by
    dsimp only [P_m, P_n]
    rw [norm_zero, zero_pow two_ne_zero, add_zero, frobenius_norm_fin1']
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sq_abs]
    have hle : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hnn : 0 ≤ (1 / 3 : ℝ) ^ k := by positivity
    nlinarith
  have hkl := hasLocalSubdiffKLAt_cappedL1_witness A hA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hclus⟩ :=
    cappedL1Prox_convergence zero_lt_one A 0 zero_le_one zero_le_one hseq hbound
  let yStar : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ×
      selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) × selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) :=
    (0, 0, 1, 1)
  have hPm_lim : Tendsto P_m atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ (1 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_smul] using ht.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hy_lim : Tendsto (fun k ↦ (P_m k, P_n k, W k, W_prev k)) atTop (𝓝 yStar) := by
    dsimp only [yStar]
    simp only [nhds_prod_eq]
    exact hPm_lim.prodMk (tendsto_const_nhds.prodMk (tendsto_const_nhds.prodMk tendsto_const_nhds))
  have hmem_clus :
      yStar ∈ Optimization.clusterSet (fun k ↦ (P_m k, P_n k, W k, W_prev k)) :=
    Optimization.clusterSet_eq_singleton_of_tendsto hy_lim ▸ Set.mem_singleton yStar
  obtain ⟨_, _, _, _, _, hzero_aug, hzero_unaug, _, _, hkl_out⟩ := hclus yStar hmem_clus
  obtain ⟨hsumm_y, hsumm_x, hy_lim', hx_lim'⟩ := hkl_out hkl
  have hneq_y : (P_m 1, P_n 1, W 1, W_prev 1) ≠ (P_m 0, P_n 0, W 0, W_prev 0) := by
    intro heq
    have h00 := congrFun (congrFun (congrArg Prod.fst heq) 0) 0
    simp [P_m] at h00
  have hneq_x : (P_m 1, P_n 1, W 1) ≠ (P_m 0, P_n 0, W 0) := by
    intro heq
    have h00 := congrFun (congrFun (congrArg Prod.fst heq) 0) 0
    simp [P_m] at h00
  exact ⟨A, P_m, P_n, W, W_prev, L_W, w_W, hneq_y, hneq_x, hseq, hbound, hkl,
    hy_lim', hx_lim', hsumm_y, hsumm_x, hzero_aug, hzero_unaug⟩

end Papers.arxiv_2006_07702
