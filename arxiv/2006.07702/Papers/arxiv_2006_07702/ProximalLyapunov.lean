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
public import Papers.arxiv_2006_07702.ProximalWUpdate
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Extrapolated Capped-$\ell_1$ Proximal Sequence and Augmented Lyapunov Functional

Definitions, regularity, subdifferential bounds, and critical-point transfer for the Xu--Yin
extrapolated proximal / proximal-linear alternating scheme `IsCappedL1ProxSeq`
(`manuscript.tex:1155-1158, 1171-1174`, `arXiv:2006.07702`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_07702.IsCappedL1ProxSeq`,
  `Papers.arxiv_2006_07702.isCappedL1ProxSeq_def`,
  `Papers.arxiv_2006_07702.isCappedL1ProxSeq_iff`: extrapolated proximal / proximal-linear
  alternating iterates for `cappedL1Reg γ`.
* `Papers.arxiv_2006_07702.cappedL1AugCompositeObj`,
  `Papers.arxiv_2006_07702.cappedL1AugCompositeObj_def`,
  `Papers.arxiv_2006_07702.cappedL1SmoothObj_nonneg`,
  `Papers.arxiv_2006_07702.cappedL1AugSmooth_contDiff`: augmented Lyapunov composite objective
  on $(P_m, P_n, W, W_{\mathrm{prev}})$, nonnegativity, and $C^1$ regularity.
* `Papers.arxiv_2006_07702.cappedL1Prox_leftStep_descent_and_gradNorm`,
  `Papers.arxiv_2006_07702.cappedL1Prox_rightStep_descent_and_gradNorm`,
  `Papers.arxiv_2006_07702.exists_limitingSubdiff_cappedL1AugCompositeObj_bound`,
  `Papers.arxiv_2006_07702.eq_zero_blocks_and_limitingSubdiff_of_aug`: block proximal descent
  and gradient-norm identities, limiting-subdifferential bound, and stationarity transfer to
  `rectNoiseCompositeObj (cappedL1Reg γ)`.

## Source correspondence

* Section 3.3 (`manuscript.tex:1144-1175`, `\label{eqn:prox_update}`,
  `\label{eqn:prox_lin_update}`).
-/

public section

namespace Papers.arxiv_2006_07702

open Filter Matrix Optimization Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Norm, Positivity, and Variational Helpers -/

private lemma mat_inner_smul_left'' {a b : Type*} [Fintype a] [Fintype b] (c : ℝ)
    (X Y : Matrix a b ℝ) : ⟪c • X, Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]

private lemma mat_inner_add_left'' {a b : Type*} [Fintype a] [Fintype b]
    (X₁ X₂ Y : Matrix a b ℝ) : ⟪X₁ + X₂, Y⟫_ℝ = ⟪X₁, Y⟫_ℝ + ⟪X₂, Y⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma inner_transpose_mul_self_nonneg' {a b : Type*} [Fintype a] [Fintype b]
    {W : Matrix b b ℝ} (hW : W.PosSemidef) (H : Matrix a b ℝ) : 0 ≤ ⟪Hᵀ * H, W⟫_ℝ := by
  classical
  have htr : ⟪Hᵀ * H, W⟫_ℝ = (H * W * Hᵀ).trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm Hᵀ, Matrix.mul_assoc]
  have hpsd : (H * W * Hᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hW.mul_mul_conjTranspose_same H
  rw [htr]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa [dotProduct, mulVec, Pi.single_apply] using
    (posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Pi.single i (1 : ℝ))

private lemma innerMatCLM_add {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) ℝ) :
    innerMatCLM X + innerMatCLM Y = innerMatCLM (X + Y) :=
  ContinuousLinearMap.ext fun H ↦ by
    simp only [add_apply, innerMatCLM_apply, mat_inner_add_left'']

private lemma hasFDerivAt_half_sq_norm_sub {a b : ℕ} (τ : ℝ)
    (P_k P' : Matrix (Fin a) (Fin b) ℝ) :
    HasFDerivAt (fun P : Matrix (Fin a) (Fin b) ℝ ↦ (τ / 2) * ‖P - P_k‖ ^ 2)
      (innerMatCLM (τ • (P' - P_k))) P' := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : Matrix (Fin a) (Fin b) ℝ)
    (div_pos hε (by positivity : 0 < |τ / 2| + 1))] with H hH
  rw [Metric.mem_closedBall, dist_zero_right] at hH
  have hid : (τ / 2) * ‖(P' + H) - P_k‖ ^ 2 - (τ / 2) * ‖P' - P_k‖ ^ 2 -
      innerMatCLM (τ • (P' - P_k)) H = (τ / 2) * ‖H‖ ^ 2 := by
    rw [show (P' + H) - P_k = (P' - P_k) + H by abel, norm_add_sq_real, innerMatCLM_apply,
      mat_inner_smul_left'']
    ring
  rw [hid, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖H‖), sq]
  calc |τ / 2| * (‖H‖ * ‖H‖) ≤ (|τ / 2| + 1) * ‖H‖ * ‖H‖ := by
        nlinarith only [norm_nonneg H, sq_nonneg ‖H‖]
    _ ≤ (|τ / 2| + 1) * (ε / (|τ / 2| + 1)) * ‖H‖ := by gcongr
    _ = ε * ‖H‖ := by field_simp [(by positivity : |τ / 2| + 1 ≠ 0)]

private lemma box4_limitingSubdiff_bound {M1 M2 SA : Type*}
    [NormedAddCommGroup M1] [NormedSpace ℝ M1] [NormedAddCommGroup M2] [NormedSpace ℝ M2]
    [NormedAddCommGroup SA] [NormedSpace ℝ SA] {K_W : Set SA} (hK_W : Convex ℝ K_W)
    {F : M1 × M2 × SA × SA → ℝ} {p1 : M1} {p2 : M2} {w wp : SA}
    {L1 : M1 →L[ℝ] ℝ} {L2 : M2 →L[ℝ] ℝ} {L3 L4 L_ind : SA →L[ℝ] ℝ}
    (hF_cd : ContDiffAt ℝ 1 F (p1, p2, w, wp)) (hw : w ∈ K_W)
    (h_norm : ∀ u ∈ K_W, L_ind (u - w) ≤ 0)
    (h1 : HasFDerivAt (fun P : M1 ↦ F (P, p2, w, wp)) L1 p1)
    (h2 : HasFDerivAt (fun P : M2 ↦ F (p1, P, w, wp)) L2 p2)
    (h3 : HasFDerivAt (fun U : SA ↦ F (p1, p2, U, wp)) L3 w)
    (h4 : HasFDerivAt (fun V : SA ↦ F (p1, p2, w, V)) L4 wp) :
    ∃ ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun q : M1 × M2 × SA × SA ↦ (F q : EReal) +
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ) q)
      (p1, p2, w, wp),
      ‖ξ‖ ≤ ‖L1‖ + ‖L2‖ + ‖L3 + L_ind‖ + ‖L4‖ := by
  have hind_W : L_ind ∈ VariationalAnalysis.limitingSubdiff
      (VariationalAnalysis.charIndicator K_W) w := by
    have hfn : L_ind ∈ VariationalAnalysis.frechetNormalCone K_W w :=
      (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (E := SA) hK_W hw).mpr h_norm
    exact (VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
      (E := SA) hw).mpr
      ((VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex (E := SA) hK_W hw) ▸
        hfn)
  have h0_M1 : (0 : M1 →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (VariationalAnalysis.charIndicator (Set.univ : Set M1)) p1 :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (by simp) (by simp) (IsMinOn.isLocalMin (fun _ _ ↦ by simp) Filter.univ_mem)
  have h0_M2 : (0 : M2 →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (VariationalAnalysis.charIndicator (Set.univ : Set M2)) p2 :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (by simp) (by simp) (IsMinOn.isLocalMin (fun _ _ ↦ by simp) Filter.univ_mem)
  have h0_SA : (0 : SA →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (VariationalAnalysis.charIndicator (Set.univ : Set SA)) wp :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (by simp) (by simp) (IsMinOn.isLocalMin (fun _ _ ↦ by simp) Filter.univ_mem)
  have h34 := VariationalAnalysis.mem_limitingSubdiff_add_prod hind_W h0_SA
  have h234 := VariationalAnalysis.mem_limitingSubdiff_add_prod h0_M2 h34
  have h1234 := VariationalAnalysis.mem_limitingSubdiff_add_prod h0_M1 h234
  let πW : M1 × M2 × SA × SA →L[ℝ] SA :=
    (ContinuousLinearMap.fst ℝ SA SA).comp
      ((ContinuousLinearMap.snd ℝ M2 (SA × SA)).comp
        (ContinuousLinearMap.snd ℝ M1 (M2 × SA × SA)))
  let ξ_ind : M1 × M2 × SA × SA →L[ℝ] ℝ := L_ind.comp πW
  have hξ_ind_eq : (0 : M1 →L[ℝ] ℝ).comp (.fst ℝ M1 (M2 × SA × SA)) +
      ((0 : M2 →L[ℝ] ℝ).comp (.fst ℝ M2 (SA × SA)) +
        (L_ind.comp (.fst ℝ SA SA) + (0 : SA →L[ℝ] ℝ).comp (.snd ℝ SA SA)).comp
          (.snd ℝ M2 (SA × SA))).comp
        (.snd ℝ M1 (M2 × SA × SA)) = ξ_ind := by
    apply ContinuousLinearMap.ext; rintro ⟨a, c, d, e⟩; simp [ξ_ind, πW]
  have hchar_eq : (fun q : M1 × M2 × SA × SA ↦
      VariationalAnalysis.charIndicator (Set.univ : Set M1) q.1 +
      (VariationalAnalysis.charIndicator (Set.univ : Set M2) q.2.1 +
        (VariationalAnalysis.charIndicator K_W q.2.2.1 +
          VariationalAnalysis.charIndicator (Set.univ : Set SA) q.2.2.2))) =
      VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ) := by
    funext ⟨a, c, d, e⟩
    by_cases hd : d ∈ K_W
    · have hd' : (a, c, d, e) ∈
          (Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ : Set (M1 × M2 × SA × SA)) :=
        ⟨⟨⟩, ⟨⟩, hd, ⟨⟩⟩
      simp [VariationalAnalysis.charIndicator_of_mem hd,
        VariationalAnalysis.charIndicator_of_mem hd']
    · have hd' : (a, c, d, e) ∉
          (Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ : Set (M1 × M2 × SA × SA)) :=
        fun h ↦ hd h.2.2.1
      simp [VariationalAnalysis.charIndicator_of_notMem hd,
        VariationalAnalysis.charIndicator_of_notMem hd']
  have h1234' : ξ_ind ∈ VariationalAnalysis.limitingSubdiff
      (VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ))
      (p1, p2, w, wp) := by
    rw [hξ_ind_eq, hchar_eq] at h1234; exact h1234
  let ξ := fderiv ℝ F (p1, p2, w, wp) + ξ_ind
  have hξ_sum : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun q : M1 × M2 × SA × SA ↦
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ) q +
          (F q : EReal)) (p1, p2, w, wp) := by
    rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hF_cd]
    change fderiv ℝ F (p1, p2, w, wp) + ξ_ind - fderiv ℝ F (p1, p2, w, wp) ∈ _
    rw [add_sub_cancel_left]; exact h1234'
  have hξ_mem : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun q : M1 × M2 × SA × SA ↦ (F q : EReal) +
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ) q)
      (p1, p2, w, wp) := by
    have hfun : (fun q : M1 × M2 × SA × SA ↦
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ) q +
          (F q : EReal)) =
        fun q ↦ (F q : EReal) +
          VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ) q :=
      funext fun q ↦ add_comm _ _
    rwa [← hfun]
  have hF_fd := (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
  let inc1 : M1 →L[ℝ] M1 × M2 × SA × SA := ContinuousLinearMap.inl ℝ M1 (M2 × SA × SA)
  let inc2 : M2 →L[ℝ] M1 × M2 × SA × SA :=
    (ContinuousLinearMap.inr ℝ M1 (M2 × SA × SA)).comp (ContinuousLinearMap.inl ℝ M2 (SA × SA))
  let inc3 : SA →L[ℝ] M1 × M2 × SA × SA :=
    (ContinuousLinearMap.inr ℝ M1 (M2 × SA × SA)).comp
      ((ContinuousLinearMap.inr ℝ M2 (SA × SA)).comp (ContinuousLinearMap.inl ℝ SA SA))
  let inc4 : SA →L[ℝ] M1 × M2 × SA × SA :=
    (ContinuousLinearMap.inr ℝ M1 (M2 × SA × SA)).comp
      ((ContinuousLinearMap.inr ℝ M2 (SA × SA)).comp (ContinuousLinearMap.inr ℝ SA SA))
  have hd1 : HasFDerivAt (fun P : M1 ↦ F (P, p2, w, wp)) ((fderiv ℝ F (p1, p2, w, wp)).comp inc1)
      p1 := by
    have hi : HasFDerivAt (fun P : M1 ↦ (P, p2, w, wp)) inc1 p1 :=
      ((hasFDerivAt_id (𝕜 := ℝ) p1).prodMk (hasFDerivAt_const (𝕜 := ℝ) (p2, w, wp) p1)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hF_fd.comp p1 hi
  have hd2 : HasFDerivAt (fun P : M2 ↦ F (p1, P, w, wp)) ((fderiv ℝ F (p1, p2, w, wp)).comp inc2)
      p2 := by
    have hi : HasFDerivAt (fun P : M2 ↦ (p1, P, w, wp)) inc2 p2 :=
      ((hasFDerivAt_const (𝕜 := ℝ) p1 p2).prodMk ((hasFDerivAt_id (𝕜 := ℝ) p2).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (w, wp) p2))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hF_fd.comp p2 hi
  have hd3 : HasFDerivAt (fun U : SA ↦ F (p1, p2, U, wp)) ((fderiv ℝ F (p1, p2, w, wp)).comp inc3)
      w := by
    have hi : HasFDerivAt (fun U : SA ↦ (p1, p2, U, wp)) inc3 w :=
      ((hasFDerivAt_const (𝕜 := ℝ) p1 w).prodMk ((hasFDerivAt_const (𝕜 := ℝ) p2 w).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) w).prodMk (hasFDerivAt_const (𝕜 := ℝ) wp w)))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hF_fd.comp w hi
  have hd4 : HasFDerivAt (fun V : SA ↦ F (p1, p2, w, V)) ((fderiv ℝ F (p1, p2, w, wp)).comp inc4)
      wp := by
    have hi : HasFDerivAt (fun V : SA ↦ (p1, p2, w, V)) inc4 wp :=
      ((hasFDerivAt_const (𝕜 := ℝ) p1 wp).prodMk ((hasFDerivAt_const (𝕜 := ℝ) p2 wp).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) w wp).prodMk (hasFDerivAt_id (𝕜 := ℝ) wp)))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hF_fd.comp wp hi
  have hfd1 := hd1.unique h1
  have hfd2 := hd2.unique h2
  have hfd3 := hd3.unique h3
  have hfd4 := hd4.unique h4
  have heval : ∀ (Hm : M1) (Hn : M2) (Hw Hp : SA),
      ξ (Hm, Hn, Hw, Hp) = L1 Hm + L2 Hn + (L3 + L_ind) Hw + L4 Hp := by
    intro Hm Hn Hw Hp
    have hsplit : (Hm, Hn, Hw, Hp) = inc1 Hm + inc2 Hn + inc3 Hw + inc4 Hp := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [inc1, inc2, inc3, inc4]
    have hm1 : fderiv ℝ F (p1, p2, w, wp) (inc1 Hm) = L1 Hm :=
      congrArg (fun L : M1 →L[ℝ] ℝ ↦ L Hm) hfd1
    have hm2 : fderiv ℝ F (p1, p2, w, wp) (inc2 Hn) = L2 Hn :=
      congrArg (fun L : M2 →L[ℝ] ℝ ↦ L Hn) hfd2
    have hm3 : fderiv ℝ F (p1, p2, w, wp) (inc3 Hw) = L3 Hw :=
      congrArg (fun L : SA →L[ℝ] ℝ ↦ L Hw) hfd3
    have hm4 : fderiv ℝ F (p1, p2, w, wp) (inc4 Hp) = L4 Hp :=
      congrArg (fun L : SA →L[ℝ] ℝ ↦ L Hp) hfd4
    have hind_eval : ξ_ind (Hm, Hn, Hw, Hp) = L_ind Hw := rfl
    change fderiv ℝ F (p1, p2, w, wp) (Hm, Hn, Hw, Hp) + ξ_ind (Hm, Hn, Hw, Hp) = _
    rw [hind_eval]
    conv_lhs => lhs; rw [hsplit, map_add, map_add, map_add, hm1, hm2, hm3, hm4]
    rw [add_apply]; ring
  refine ⟨ξ, hξ_mem,
    ContinuousLinearMap.opNorm_le_bound ξ (by positivity) fun ⟨Hm, Hn, Hw, Hp⟩ ↦ ?_⟩
  rw [heval Hm Hn Hw Hp, Real.norm_eq_abs]
  have hm_le : ‖Hm‖ ≤ ‖(Hm, Hn, Hw, Hp)‖ := norm_fst_le (Hm, (Hn, Hw, Hp))
  have hn_le : ‖Hn‖ ≤ ‖(Hm, Hn, Hw, Hp)‖ :=
    (norm_fst_le (Hn, (Hw, Hp))).trans (norm_snd_le (Hm, (Hn, Hw, Hp)))
  have hw_le : ‖Hw‖ ≤ ‖(Hm, Hn, Hw, Hp)‖ :=
    (norm_fst_le (Hw, Hp)).trans
      ((norm_snd_le (Hn, (Hw, Hp))).trans (norm_snd_le (Hm, (Hn, Hw, Hp))))
  have hp_le : ‖Hp‖ ≤ ‖(Hm, Hn, Hw, Hp)‖ :=
    (norm_snd_le (Hw, Hp)).trans
      ((norm_snd_le (Hn, (Hw, Hp))).trans (norm_snd_le (Hm, (Hn, Hw, Hp))))
  calc |L1 Hm + L2 Hn + (L3 + L_ind) Hw + L4 Hp|
      ≤ |L1 Hm + L2 Hn| + |(L3 + L_ind) Hw + L4 Hp| := by
        simpa only [add_assoc] using abs_add_le (L1 Hm + L2 Hn) ((L3 + L_ind) Hw + L4 Hp)
    _ ≤ (|L1 Hm| + |L2 Hn|) + (|(L3 + L_ind) Hw| + |L4 Hp|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ ≤ (‖L1‖ * ‖Hm‖ + ‖L2‖ * ‖Hn‖) + (‖L3 + L_ind‖ * ‖Hw‖ + ‖L4‖ * ‖Hp‖) :=
        add_le_add (add_le_add (L1.le_opNorm Hm) (L2.le_opNorm Hn))
          (add_le_add ((L3 + L_ind).le_opNorm Hw) (L4.le_opNorm Hp))
    _ ≤ (‖L1‖ + ‖L2‖ + ‖L3 + L_ind‖ + ‖L4‖) * ‖(Hm, Hn, Hw, Hp)‖ := by
        have h1' : ‖L1‖ * ‖Hm‖ ≤ ‖L1‖ * ‖(Hm, Hn, Hw, Hp)‖ :=
          mul_le_mul_of_nonneg_left hm_le (norm_nonneg _)
        have h2' : ‖L2‖ * ‖Hn‖ ≤ ‖L2‖ * ‖(Hm, Hn, Hw, Hp)‖ :=
          mul_le_mul_of_nonneg_left hn_le (norm_nonneg _)
        have h3' : ‖L3 + L_ind‖ * ‖Hw‖ ≤ ‖L3 + L_ind‖ * ‖(Hm, Hn, Hw, Hp)‖ :=
          mul_le_mul_of_nonneg_left hw_le (norm_nonneg _)
        have h4' : ‖L4‖ * ‖Hp‖ ≤ ‖L4‖ * ‖(Hm, Hn, Hw, Hp)‖ :=
          mul_le_mul_of_nonneg_left hp_le (norm_nonneg _)
        linarith

private lemma hasFDerivAt_quad_sub_zero {M1 M2 SA : Type*}
    [NormedAddCommGroup M1] [NormedSpace ℝ M1] [NormedAddCommGroup M2] [NormedSpace ℝ M2]
    [NormedAddCommGroup SA] [NormedSpace ℝ SA] (c : ℝ) (p1 : M1) (p2 : M2) (w : SA) :
    HasFDerivAt (fun q : M1 × M2 × SA ↦ c * ‖q.2.2 - w‖ ^ 2)
      (0 : M1 × M2 × SA →L[ℝ] ℝ) (p1, p2, w) := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : M1 × M2 × SA)
    (div_pos hε (by positivity : 0 < |c| + 1))] with H hH
  rw [Metric.mem_closedBall, dist_zero_right] at hH
  have hHw_le : ‖H.2.2‖ ≤ ‖H‖ := (norm_snd_le H.2).trans (norm_snd_le H)
  have hHw_bound : ‖H.2.2‖ ≤ ε / (|c| + 1) := hHw_le.trans hH
  change ‖c * ‖(w + H.2.2) - w‖ ^ 2 - c * ‖w - w‖ ^ 2 -
      (0 : M1 × M2 × SA →L[ℝ] ℝ) H‖ ≤ ε * ‖H‖
  rw [add_sub_cancel_left, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
    zero_apply, sub_zero]
  calc ‖c * ‖H.2.2‖ ^ 2‖
      = |c| * (‖H.2.2‖ * ‖H.2.2‖) := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖H.2.2‖), sq]
    _ ≤ (|c| + 1) * (‖H.2.2‖ * ‖H‖) := by gcongr; linarith
    _ ≤ (|c| + 1) * (ε / (|c| + 1) * ‖H‖) := by gcongr
    _ = ε * ‖H‖ := by field_simp [(by positivity : |c| + 1 ≠ 0)]

private lemma box4_stationarity_transfer {M1 M2 SA : Type*}
    [NormedAddCommGroup M1] [NormedSpace ℝ M1] [NormedAddCommGroup M2] [NormedSpace ℝ M2]
    [NormedAddCommGroup SA] [NormedSpace ℝ SA] {K_W : Set SA} (hK_W : Convex ℝ K_W)
    {F_aug : M1 × M2 × SA × SA → ℝ} {F_s : M1 × M2 × SA → ℝ} {p1 : M1} {p2 : M2} {w : SA}
    {L1 : M1 →L[ℝ] ℝ} {L2 : M2 →L[ℝ] ℝ}
    (hF_cd : ContDiffAt ℝ 1 F_aug (p1, p2, w, w))
    (hFs_cd : ContDiffAt ℝ 1 F_s (p1, p2, w))
    (hsub0 : HasFDerivAt (fun q : M1 × M2 × SA ↦ F_aug (q.1, q.2.1, q.2.2, w) - F_s q)
      (0 : M1 × M2 × SA →L[ℝ] ℝ) (p1, p2, w))
    (h1 : w ∈ K_W → HasFDerivAt (fun P : M1 ↦ F_s (P, p2, w)) L1 p1)
    (h2 : w ∈ K_W → HasFDerivAt (fun P : M2 ↦ F_s (p1, P, w)) L2 p2)
    (hzero : 0 ∈ VariationalAnalysis.limitingSubdiff
      (fun q : M1 × M2 × SA × SA ↦ (F_aug q : EReal) +
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ) q)
      (p1, p2, w, w)) :
    w ∈ K_W ∧
      0 ∈ VariationalAnalysis.limitingSubdiff
        (fun q : M1 × M2 × SA ↦ (F_s q : EReal) +
          VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) q) (p1, p2, w) ∧
      (∀ u : M1, L1 u = 0) ∧ (∀ v : M2, L2 v = 0) := by
  let K : Set (M1 × M2 × SA × SA) := Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ
  let K₃ : Set (M1 × M2 × SA) := Set.univ ×ˢ Set.univ ×ˢ K_W
  have hconv_K : Convex ℝ K := convex_univ.prod (convex_univ.prod (hK_W.prod convex_univ))
  have hconv3 : Convex ℝ K₃ := convex_univ.prod (convex_univ.prod hK_W)
  have h0' : 0 ∈ VariationalAnalysis.limitingSubdiff
      (fun q : M1 × M2 × SA × SA ↦ VariationalAnalysis.charIndicator K q + (F_aug q : EReal))
      (p1, p2, w, w) := by
    have hfun : (fun q : M1 × M2 × SA × SA ↦
        (F_aug q : EReal) + VariationalAnalysis.charIndicator K q) =
        fun q ↦ VariationalAnalysis.charIndicator K q + (F_aug q : EReal) :=
      funext fun q ↦ add_comm _ _
    rwa [← hfun]
  have hmem_ind : -fderiv ℝ F_aug (p1, p2, w, w) ∈
      VariationalAnalysis.limitingSubdiff (VariationalAnalysis.charIndicator K) (p1, p2, w, w) := by
    have h := (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hF_cd).1 h0'
    rwa [zero_sub] at h
  have hqK : (p1, p2, w, w) ∈ K := by
    by_contra hn
    exact VariationalAnalysis.ne_top_of_mem_limitingSubdiff hmem_ind
      (VariationalAnalysis.charIndicator_of_notMem hn)
  have hw : w ∈ K_W := hqK.2.2.1
  have hfnorm : -fderiv ℝ F_aug (p1, p2, w, w) ∈
      VariationalAnalysis.frechetNormalCone K (p1, p2, w, w) :=
    (VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex (E := M1 × M2 × SA × SA)
      hconv_K hqK) ▸
      ((VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
        (E := M1 × M2 × SA × SA) hqK).1 hmem_ind)
  have hle : ∀ y ∈ K, -(fderiv ℝ F_aug (p1, p2, w, w) (y - (p1, p2, w, w))) ≤ 0 :=
    (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (E := M1 × M2 × SA × SA) hconv_K hqK).1
      hfnorm
  let j : M1 × M2 × SA →L[ℝ] M1 × M2 × SA × SA :=
    { toLinearMap :=
        { toFun := fun q ↦ (q.1, q.2.1, q.2.2, 0)
          map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (add_zero 0).symm))
          map_smul' := fun r' _ ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (smul_zero r').symm)) }
      cont := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const)) }
  have hj_fd : HasFDerivAt (fun q : M1 × M2 × SA ↦ (q.1, q.2.1, q.2.2, w)) j (p1, p2, w) := by
    have hconst := hasFDerivAt_const (𝕜 := ℝ) ((0 : M1), (0 : M2), (0 : SA), w) (p1, p2, w)
    refine ((j.hasFDerivAt.add hconst).congr_fderiv (add_zero j)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ?_)
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [j]
  have hF_fd := (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hFs_fd := (hFs_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hfd_match : fderiv ℝ F_s (p1, p2, w) = (fderiv ℝ F_aug (p1, p2, w, w)).comp j := by
    have haug_fd := hF_fd.comp (p1, p2, w) hj_fd
    have hcomp := ((haug_fd.sub hsub0).congr_fderiv (sub_zero _)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ (sub_sub_cancel (F_aug (q.1, q.2.1, q.2.2, w)) (F_s q)).symm)
    exact hFs_fd.unique hcomp
  have hq3 : (p1, p2, w) ∈ K₃ := ⟨⟨⟩, ⟨⟩, hw⟩
  have hfnorm3 : -fderiv ℝ F_s (p1, p2, w) ∈
      VariationalAnalysis.frechetNormalCone K₃ (p1, p2, w) := by
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (E := M1 × M2 × SA) hconv3 hq3]
    intro y hy
    rw [hfd_match]
    have hyK : (y.1, y.2.1, y.2.2, w) ∈ K := ⟨⟨⟩, ⟨⟩, hy.2.2, ⟨⟩⟩
    have hsub : j (y - (p1, p2, w)) = (y.1, y.2.1, y.2.2, w) - (p1, p2, w, w) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [j]
    change -(fderiv ℝ F_aug (p1, p2, w, w) (j (y - (p1, p2, w)))) ≤ 0
    rw [hsub]
    exact hle _ hyK
  have hcomp3 : 0 ∈ VariationalAnalysis.limitingSubdiff
      (fun q : M1 × M2 × SA ↦ (F_s q : EReal) + VariationalAnalysis.charIndicator K₃ q)
      (p1, p2, w) := by
    have hind3 : -fderiv ℝ F_s (p1, p2, w) ∈
        VariationalAnalysis.limitingSubdiff (VariationalAnalysis.charIndicator K₃) (p1, p2, w) := by
      rw [VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hq3,
        VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hconv3 hq3]
      exact hfnorm3
    have hobj3 : (fun q : M1 × M2 × SA ↦ VariationalAnalysis.charIndicator K₃ q + (F_s q : EReal)) =
        fun q ↦ (F_s q : EReal) + VariationalAnalysis.charIndicator K₃ q :=
      funext fun q ↦ add_comm _ _
    rw [← hobj3, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hFs_cd]
    rwa [zero_sub]
  have hle3 : ∀ y ∈ K₃, -(fderiv ℝ F_s (p1, p2, w) (y - (p1, p2, w))) ≤ 0 :=
    (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (E := M1 × M2 × SA) hconv3 hq3).1
      hfnorm3
  let inc1 : M1 →L[ℝ] M1 × M2 × SA := ContinuousLinearMap.inl ℝ M1 (M2 × SA)
  let inc2 : M2 →L[ℝ] M1 × M2 × SA :=
    (ContinuousLinearMap.inr ℝ M1 (M2 × SA)).comp (ContinuousLinearMap.inl ℝ M2 SA)
  have hd1 : HasFDerivAt (fun P : M1 ↦ F_s (P, p2, w)) ((fderiv ℝ F_s (p1, p2, w)).comp inc1) p1 :=
    hFs_fd.comp p1 (((hasFDerivAt_id (𝕜 := ℝ) p1).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (p2, w) p1)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl))
  have hd2 : HasFDerivAt (fun P : M2 ↦ F_s (p1, P, w)) ((fderiv ℝ F_s (p1, p2, w)).comp inc2)
      p2 :=
    hFs_fd.comp p2 (((hasFDerivAt_const (𝕜 := ℝ) p1 p2).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) p2).prodMk (hasFDerivAt_const (𝕜 := ℝ) w p2))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl))
  have hfd1 := hd1.unique (h1 hw)
  have hfd2 := hd2.unique (h2 hw)
  refine ⟨hw, hcomp3, fun u ↦ ?_, fun v ↦ ?_⟩
  · have ha : -(fderiv ℝ F_s (p1, p2, w) (inc1 u)) ≤ 0 := by
      have h := hle3 (p1 + u, p2, w) ⟨⟨⟩, ⟨⟩, hw⟩
      have hs : (p1 + u, p2, w) - (p1, p2, w) = inc1 u := by ext <;> simp [inc1]
      rwa [hs] at h
    have hb : -(fderiv ℝ F_s (p1, p2, w) (inc1 (-u))) ≤ 0 := by
      have h := hle3 (p1 - u, p2, w) ⟨⟨⟩, ⟨⟩, hw⟩
      have hs : (p1 - u, p2, w) - (p1, p2, w) = inc1 (-u) := by
        ext <;> simp [inc1, sub_eq_add_neg]
      rwa [hs] at h
    have hu_eq : L1 u = fderiv ℝ F_s (p1, p2, w) (inc1 u) := by
      have h := congrArg (fun L : M1 →L[ℝ] ℝ ↦ L u) hfd1
      simpa using h.symm
    have hneg_eq : fderiv ℝ F_s (p1, p2, w) (inc1 (-u)) = -fderiv ℝ F_s (p1, p2, w) (inc1 u) := by
      rw [map_neg, map_neg]
    rw [hu_eq]; linarith
  · have ha : -(fderiv ℝ F_s (p1, p2, w) (inc2 v)) ≤ 0 := by
      have h := hle3 (p1, p2 + v, w) ⟨⟨⟩, ⟨⟩, hw⟩
      have hs : (p1, p2 + v, w) - (p1, p2, w) = inc2 v := by ext <;> simp [inc2]
      rwa [hs] at h
    have hb : -(fderiv ℝ F_s (p1, p2, w) (inc2 (-v))) ≤ 0 := by
      have h := hle3 (p1, p2 - v, w) ⟨⟨⟩, ⟨⟩, hw⟩
      have hs : (p1, p2 - v, w) - (p1, p2, w) = inc2 (-v) := by
        ext <;> simp [inc2, sub_eq_add_neg]
      rwa [hs] at h
    have hv_eq : L2 v = fderiv ℝ F_s (p1, p2, w) (inc2 v) := by
      have h := congrArg (fun L : M2 →L[ℝ] ℝ ↦ L v) hfd2
      simpa using h.symm
    have hneg_eq : fderiv ℝ F_s (p1, p2, w) (inc2 (-v)) = -fderiv ℝ F_s (p1, p2, w) (inc2 v) := by
      rw [map_neg, map_neg]
    rw [hv_eq]; linarith

/-! ### Section 1: Extrapolated Capped-$\ell_1$ Proximal Sequence and Augmented Lyapunov -/

/-- Extrapolated Xu--Yin proximal alternating scheme for the non-differentiable capped-$\ell_1$
regularized objective (`manuscript.tex:1155-1158, 1171-1174`):
1. $P_m$ and $P_n$ use $\tau_P$-proximal updates ($\tau_P > 0$);
2. $W$ uses the extrapolated proximal-linear update with
   $\hat{W}_k = W_k + w_k (W_k - W_{k-1})$, $L_k \in [L_{\min}, L_{\max}]$,
   $0 \le w_k \le w_{\max}$, and $L_{\max} w_{\max}^2 < L_{\min} / 2$. -/
def IsCappedL1ProxSeq {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ τ_P : ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : ℕ → Matrix (Fin m) (Fin r) ℝ) (P_n : ℕ → Matrix (Fin n) (Fin r) ℝ)
    (W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ))
    (W_prev : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ))
    (L_W w_W : ℕ → ℝ) (L_min L_max w_max : ℝ) : Prop :=
  IsBoxPSD γ (W 0).1 ∧ W_prev 0 = W 0 ∧ 0 < τ_P ∧ 0 < L_min ∧ L_min ≤ L_max ∧ 0 ≤ w_max ∧
    L_max * w_max ^ 2 < L_min / 2 ∧
    ∀ k : ℕ,
      (∀ P : Matrix (Fin m) (Fin r) ℝ,
        rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β (P_m (k + 1)) (P_n k) (W k).1 +
          (τ_P / 2) * ‖P_m (k + 1) - P_m k‖ ^ 2 ≤
        rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β P (P_n k) (W k).1 +
          (τ_P / 2) * ‖P - P_m k‖ ^ 2) ∧
      (∀ P : Matrix (Fin n) (Fin r) ℝ,
        rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β
          (P_m (k + 1)) (P_n (k + 1)) (W k).1 + (τ_P / 2) * ‖P_n (k + 1) - P_n k‖ ^ 2 ≤
        rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β (P_m (k + 1)) P (W k).1 +
          (τ_P / 2) * ‖P - P_n k‖ ^ 2) ∧
      L_W k ∈ Icc L_min L_max ∧ w_W k ∈ Icc 0 w_max ∧ W_prev (k + 1) = W k ∧
      let W_hat := (W k).1 + w_W k • ((W k).1 - (W_prev k).1)
      let X' := (P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)
      (W (k + 1)).1 = projBoxPSD γ
        (W_hat + (1 / L_W k) • ((1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ) - X'))

/-- Definitional unfolding of `IsCappedL1ProxSeq`. -/
theorem isCappedL1ProxSeq_def {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ τ_P : ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : ℕ → Matrix (Fin m) (Fin r) ℝ) (P_n : ℕ → Matrix (Fin n) (Fin r) ℝ)
    (W W_prev : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) (L_W w_W : ℕ → ℝ)
    (L_min L_max w_max : ℝ) :
    IsCappedL1ProxSeq γ τ_P A b β P_m P_n W W_prev L_W w_W L_min L_max w_max =
      (IsBoxPSD γ (W 0).1 ∧ W_prev 0 = W 0 ∧ 0 < τ_P ∧ 0 < L_min ∧ L_min ≤ L_max ∧
        0 ≤ w_max ∧ L_max * w_max ^ 2 < L_min / 2 ∧
        ∀ k : ℕ,
          (∀ P : Matrix (Fin m) (Fin r) ℝ,
            rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β
              (P_m (k + 1)) (P_n k) (W k).1 + (τ_P / 2) * ‖P_m (k + 1) - P_m k‖ ^ 2 ≤
            rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β P (P_n k) (W k).1 +
              (τ_P / 2) * ‖P - P_m k‖ ^ 2) ∧
          (∀ P : Matrix (Fin n) (Fin r) ℝ,
            rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β
              (P_m (k + 1)) (P_n (k + 1)) (W k).1 + (τ_P / 2) * ‖P_n (k + 1) - P_n k‖ ^ 2 ≤
            rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β (P_m (k + 1)) P (W k).1 +
              (τ_P / 2) * ‖P - P_n k‖ ^ 2) ∧
          L_W k ∈ Icc L_min L_max ∧ w_W k ∈ Icc 0 w_max ∧ W_prev (k + 1) = W k ∧
          let W_hat := (W k).1 + w_W k • ((W k).1 - (W_prev k).1)
          let X' := (P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)
          (W (k + 1)).1 = projBoxPSD γ
            (W_hat + (1 / L_W k) • ((1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ) - X'))) := by
  delta IsCappedL1ProxSeq; rfl

/-- Logical equivalence for `IsCappedL1ProxSeq`. -/
@[simp]
theorem isCappedL1ProxSeq_iff {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ τ_P : ℝ} {A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E} {b : E} {β : ℝ}
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W W_prev : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)} {L_W w_W : ℕ → ℝ}
    {L_min L_max w_max : ℝ} :
    IsCappedL1ProxSeq γ τ_P A b β P_m P_n W W_prev L_W w_W L_min L_max w_max ↔
      IsBoxPSD γ (W 0).1 ∧ W_prev 0 = W 0 ∧ 0 < τ_P ∧ 0 < L_min ∧ L_min ≤ L_max ∧
        0 ≤ w_max ∧ L_max * w_max ^ 2 < L_min / 2 ∧
        ∀ k : ℕ,
          (∀ P : Matrix (Fin m) (Fin r) ℝ,
            rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β
              (P_m (k + 1)) (P_n k) (W k).1 + (τ_P / 2) * ‖P_m (k + 1) - P_m k‖ ^ 2 ≤
            rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β P (P_n k) (W k).1 +
              (τ_P / 2) * ‖P - P_m k‖ ^ 2) ∧
          (∀ P : Matrix (Fin n) (Fin r) ℝ,
            rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β
              (P_m (k + 1)) (P_n (k + 1)) (W k).1 + (τ_P / 2) * ‖P_n (k + 1) - P_n k‖ ^ 2 ≤
            rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β (P_m (k + 1)) P (W k).1 +
              (τ_P / 2) * ‖P - P_n k‖ ^ 2) ∧
          L_W k ∈ Icc L_min L_max ∧ w_W k ∈ Icc 0 w_max ∧ W_prev (k + 1) = W k ∧
          let W_hat := (W k).1 + w_W k • ((W k).1 - (W_prev k).1)
          let X' := (P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)
          (W (k + 1)).1 = projBoxPSD γ
            (W_hat + (1 / L_W k) • ((1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ) - X')) := by
  delta IsCappedL1ProxSeq; exact Iff.rfl

/-- Augmented Xu--Yin Lyapunov composite objective on `(P_m, P_n, W, W_prev)`:
$\Phi_{\mathrm{aug}}(P_m, P_n, W, W_{\mathrm{prev}}) =
F_{\mathrm{cap}}(P_m, P_n, W) + c_{\mathrm{Lyap}}\|W - W_{\mathrm{prev}}\|_F^2 +
\iota_{0 \preceq W \preceq \gamma I}(W)$. -/
noncomputable def cappedL1AugCompositeObj {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (γ c_Lyap : ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    (β : ℝ)
    (q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) :
    EReal :=
  ((cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1.1 +
      c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2 : ℝ) : EReal) +
    VariationalAnalysis.charIndicator
      (Set.univ ×ˢ Set.univ ×ˢ
        {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | IsBoxPSD γ U.1} ×ˢ Set.univ) q

/-- Definitional unfolding of `cappedL1AugCompositeObj`. -/
theorem cappedL1AugCompositeObj_def {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (γ c_Lyap : ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    (β : ℝ)
    (q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) :
    cappedL1AugCompositeObj γ c_Lyap A b β q =
      ((cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1.1 +
          c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator
          (Set.univ ×ˢ Set.univ ×ˢ
            {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | IsBoxPSD γ U.1} ×ˢ Set.univ) q := by
  delta cappedL1AugCompositeObj; rfl

/-- Nonnegativity of `cappedL1SmoothObj` on the spectral box `IsBoxPSD γ W` when `β ≥ 0`. -/
theorem cappedL1SmoothObj_nonneg {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ} (hγ : 0 < γ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E)
    (b : E) {β : ℝ} (hβ : 0 ≤ β) (P_m : Matrix (Fin m) (Fin r) ℝ)
    (P_n : Matrix (Fin n) (Fin r) ℝ) {W : Matrix (Fin r) (Fin r) ℝ} (hW : IsBoxPSD γ W) :
    0 ≤ cappedL1SmoothObj γ A b β P_m P_n W := by
  rw [← cappedL1_rectNoiseObj_eq hγ A b β P_m P_n hW, rectNoiseObj_def, mat_inner_add_left'']
  have hW_psd : W.PosSemidef := (isBoxPSD_iff.mp hW).1
  have hm := inner_transpose_mul_self_nonneg' hW_psd P_m
  have hn := inner_transpose_mul_self_nonneg' hW_psd P_n
  have hsp : 0 ≤ spectralSum (dualPenaltyScalar (cappedL1Reg γ)) W := by
    rcases hasEigenvaluesIn_iff.mp (isBoxPSD_iff_hasEigenvaluesIn_Icc.mp hW) with ⟨hWh, hmem⟩
    have hform := (isConcaveRegularizer_cappedL1Reg hγ).2.2.2.2
    rw [spectralSum_of_isHermitian _ hWh]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [(hform _ (hmem i)).2, sub_nonneg]
    exact (div_le_one hγ).mpr (hmem i).2
  have hloss : 0 ≤ (β / 2) * ‖A (P_m * P_nᵀ) - b‖ ^ 2 := by positivity
  linarith

/-- Sufficient decrease and first-order gradient norm bound for a `τ_P`-proximal `P_m` step. -/
theorem cappedL1Prox_leftStep_descent_and_gradNorm {m n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ τ_P : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ_P)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m P_m' : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : IsBoxPSD γ W)
    (hmin : ∀ P : Matrix (Fin m) (Fin r) ℝ,
      rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β P_m' P_n W +
        (τ_P / 2) * ‖P_m' - P_m‖ ^ 2 ≤
      rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β P P_n W +
        (τ_P / 2) * ‖P - P_m‖ ^ 2) :
    (τ_P / 2) * ‖P_m' - P_m‖ ^ 2 ≤
      cappedL1SmoothObj γ A b β P_m P_n W - cappedL1SmoothObj γ A b β P_m' P_n W ∧
      ‖gradPm A b β P_m' P_n W‖ = τ_P * ‖P_m' - P_m‖ := by
  have hdec : (τ_P / 2) * ‖P_m' - P_m‖ ^ 2 ≤
      cappedL1SmoothObj γ A b β P_m P_n W - cappedL1SmoothObj γ A b β P_m' P_n W := by
    have h0 := hmin P_m
    rw [cappedL1_rectNoiseObj_eq hγ A b β P_m' P_n hW,
      cappedL1_rectNoiseObj_eq hγ A b β P_m P_n hW] at h0
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h0
    linarith
  have hfd := (cappedL1SmoothObj_hasFDerivAt_left hγ A b β P_m' P_n hW).add
    (hasFDerivAt_half_sq_norm_sub τ_P P_m P_m')
  have hloc : IsLocalMin (fun P ↦ cappedL1SmoothObj γ A b β P P_n W +
      (τ_P / 2) * ‖P - P_m‖ ^ 2) P_m' := Filter.Eventually.of_forall fun P ↦ by
    simpa only [cappedL1_rectNoiseObj_eq hγ A b β _ P_n hW] using hmin P
  have h0 := IsLocalMin.hasFDerivAt_eq_zero hloc hfd
  rw [innerMatCLM_add] at h0
  have hnorm0 := congrArg norm h0
  rw [norm_innerMatCLM, norm_zero, norm_eq_zero] at hnorm0
  have hgrad_eq : gradPm A b β P_m' P_n W = -(τ_P • (P_m' - P_m)) :=
    eq_neg_of_add_eq_zero_left hnorm0
  refine ⟨hdec, ?_⟩
  rw [hgrad_eq, norm_neg, norm_smul, Real.norm_of_nonneg hτ]

/-- Sufficient decrease and first-order gradient norm bound for a `τ_P`-proximal `P_n` step. -/
theorem cappedL1Prox_rightStep_descent_and_gradNorm {m n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ τ_P : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ_P)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n P_n' : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : IsBoxPSD γ W)
    (hmin : ∀ P : Matrix (Fin n) (Fin r) ℝ,
      rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β P_m P_n' W +
        (τ_P / 2) * ‖P_n' - P_n‖ ^ 2 ≤
      rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β P_m P W +
        (τ_P / 2) * ‖P - P_n‖ ^ 2) :
    (τ_P / 2) * ‖P_n' - P_n‖ ^ 2 ≤
      cappedL1SmoothObj γ A b β P_m P_n W - cappedL1SmoothObj γ A b β P_m P_n' W ∧
      ‖gradPn A b β P_m P_n' W‖ = τ_P * ‖P_n' - P_n‖ := by
  have hdec : (τ_P / 2) * ‖P_n' - P_n‖ ^ 2 ≤
      cappedL1SmoothObj γ A b β P_m P_n W - cappedL1SmoothObj γ A b β P_m P_n' W := by
    have h0 := hmin P_n
    rw [cappedL1_rectNoiseObj_eq hγ A b β P_m P_n' hW,
      cappedL1_rectNoiseObj_eq hγ A b β P_m P_n hW] at h0
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h0
    linarith
  have hfd := (cappedL1SmoothObj_hasFDerivAt_right hγ A b β P_m P_n' hW).add
    (hasFDerivAt_half_sq_norm_sub τ_P P_n P_n')
  have hloc : IsLocalMin (fun P ↦ cappedL1SmoothObj γ A b β P_m P W +
      (τ_P / 2) * ‖P - P_n‖ ^ 2) P_n' := Filter.Eventually.of_forall fun P ↦ by
    simpa only [cappedL1_rectNoiseObj_eq hγ A b β P_m _ hW] using hmin P
  have h0 := IsLocalMin.hasFDerivAt_eq_zero hloc hfd
  rw [innerMatCLM_add] at h0
  have hnorm0 := congrArg norm h0
  rw [norm_innerMatCLM, norm_zero, norm_eq_zero] at hnorm0
  have hgrad_eq : gradPn A b β P_m P_n' W = -(τ_P • (P_n' - P_n)) :=
    eq_neg_of_add_eq_zero_left hnorm0
  refine ⟨hdec, ?_⟩
  rw [hgrad_eq, norm_neg, norm_smul, Real.norm_of_nonneg hτ]

/-- $C^1$ regularity of the smooth part of `cappedL1AugCompositeObj`. -/
theorem cappedL1AugSmooth_contDiff {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ c_Lyap : ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E)
    (b : E) (β : ℝ) :
    ContDiff ℝ 1 (fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
      cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1.1 + c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2) := by
  let Q := Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
    selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ)
  have h1 : ContDiff ℝ 1 (fun q : Q ↦ cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1.1) :=
    (cappedL1SmoothObj_contDiff γ A b β).comp
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))
  have hdiff_sa : ContDiff ℝ 1 (fun q : Q ↦ q.2.2.1 - q.2.2.2) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).sub
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  let saCLM : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    LinearMap.mkContinuous
      { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1
      fun U ↦ by rw [one_mul]; rfl
  have hdiff_mat : ContDiff ℝ 1 (fun q : Q ↦ (q.2.2.1 - q.2.2.2 : selfAdjoint _).1) :=
    saCLM.contDiff.comp hdiff_sa
  have h2_raw : ContDiff ℝ 1
      (fun q : Q ↦ c_Lyap * ⟪(q.2.2.1 - q.2.2.2).1, (q.2.2.1 - q.2.2.2).1⟫_ℝ) :=
    contDiff_const.mul (ContDiff.inner ℝ hdiff_mat hdiff_mat)
  have hfun : (fun q : Q ↦ cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1.1 +
        c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2) =
      fun q : Q ↦ cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1.1 +
        c_Lyap * ⟪(q.2.2.1 - q.2.2.2).1, (q.2.2.1 - q.2.2.2).1⟫_ℝ :=
    funext fun q ↦ by
      have hns : ‖q.2.2.1 - q.2.2.2‖ ^ 2 =
          ⟪(q.2.2.1 - q.2.2.2).1, (q.2.2.1 - q.2.2.2).1⟫_ℝ :=
        (real_inner_self_eq_norm_sq (q.2.2.1 - q.2.2.2).1).symm
      rw [hns]
  rw [hfun]
  exact h1.add h2_raw

/-- Explicit subgradient norm bound in `VariationalAnalysis.limitingSubdiff` of
`cappedL1AugCompositeObj` from any normal-cone vector `vW` at `W`. -/
theorem exists_limitingSubdiff_cappedL1AugCompositeObj_bound {m n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ c_Lyap : ℝ} (hγ : 0 < γ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W W_prev : selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) (hW : IsBoxPSD γ W.1)
    {vW : Matrix (Fin r) (Fin r) ℝ}
    (hvW_norm : ∀ U : Matrix (Fin r) (Fin r) ℝ, IsBoxPSD γ U → ⟪vW, U - W.1⟫_ℝ ≤ 0) :
    let X' := P_mᵀ * P_m + P_nᵀ * P_n
    let G := X' - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ)
    ∃ ξ ∈ VariationalAnalysis.limitingSubdiff (cappedL1AugCompositeObj γ c_Lyap A b β)
        (P_m, P_n, W, W_prev),
      ‖ξ‖ ≤ ‖gradPm A b β P_m P_n W.1‖ + ‖gradPn A b β P_m P_n W.1‖ +
        ‖G + (2 * c_Lyap) • (W.1 - W_prev.1) + vW‖ +
        ‖(2 * c_Lyap) • (W.1 - W_prev.1)‖ := by
  dsimp only
  let F_aug : (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) → ℝ :=
    fun q ↦ cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1.1 + c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2
  have hF_cd : ContDiff ℝ 1 F_aug := cappedL1AugSmooth_contDiff γ c_Lyap A b β
  let gm := gradPm A b β P_m P_n W.1
  let gn := gradPn A b β P_m P_n W.1
  let X' := P_mᵀ * P_m + P_nᵀ * P_n
  let G := X' - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ)
  let gw := G + (2 * c_Lyap) • (W.1 - W_prev.1)
  let gw_prev := (-2 * c_Lyap) • (W.1 - W_prev.1)
  let L_m := innerMatCLM gm
  let L_n := innerMatCLM gn
  let L_w := saInnerMatCLM gw
  let L_p := saInnerMatCLM gw_prev
  let L_ind := saInnerMatCLM vW
  have h1 : HasFDerivAt (fun P ↦ F_aug (P, P_n, W, W_prev)) L_m P_m :=
    (cappedL1SmoothObj_hasFDerivAt_left hγ A b β P_m P_n hW).add_const
      (c_Lyap * ‖W - W_prev‖ ^ 2)
  have h2 : HasFDerivAt (fun P ↦ F_aug (P_m, P, W, W_prev)) L_n P_n :=
    (cappedL1SmoothObj_hasFDerivAt_right hγ A b β P_m P_n hW).add_const
      (c_Lyap * ‖W - W_prev‖ ^ 2)
  have h_quad_W : ∀ D : selfAdjoint (Matrix (Fin r) (Fin r) ℝ),
      c_Lyap * ‖(W + D) - W_prev‖ ^ 2 - c_Lyap * ‖W - W_prev‖ ^ 2 -
        ⟪(2 * c_Lyap) • (W.1 - W_prev.1), D.1⟫_ℝ = c_Lyap * ‖D.1‖ ^ 2 := fun D ↦ by
    have hs : ‖(W + D) - W_prev‖ ^ 2 = ‖(W.1 - W_prev.1) + D.1‖ ^ 2 := by
      change ‖(W.1 + D.1) - W_prev.1‖ ^ 2 = _
      rw [show W.1 + D.1 - W_prev.1 = (W.1 - W_prev.1) + D.1 by abel]
    rw [hs, norm_add_sq_real, mat_inner_smul_left'']
    change c_Lyap * _ - c_Lyap * ‖W.1 - W_prev.1‖ ^ 2 - _ = _
    ring
  have h3 : HasFDerivAt (fun U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
      F_aug (P_m, P_n, U, W_prev)) L_w W := by
    have hsm := cappedL1SmoothObj_hasFDerivAt_W γ A b β P_m P_n W
    have hq_fd : HasFDerivAt (fun U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
        c_Lyap * ‖U - W_prev‖ ^ 2)
        (saInnerMatCLM ((2 * c_Lyap) • (W.1 - W_prev.1))) W := by
      refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
      refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : selfAdjoint (Matrix (Fin r) (Fin r) ℝ))
        (div_pos hε (by positivity : 0 < |c_Lyap| + 1))] with D hD
      rw [Metric.mem_closedBall, dist_zero_right] at hD
      have hD' : ‖D.1‖ ≤ ε / (|c_Lyap| + 1) := hD
      have hid' := h_quad_W D
      rw [← saInnerMatCLM_apply] at hid'
      change ‖c_Lyap * ‖(W + D) - W_prev‖ ^ 2 - c_Lyap * ‖W - W_prev‖ ^ 2 -
          saInnerMatCLM ((2 * c_Lyap) • (W.1 - W_prev.1)) D‖ ≤ ε * ‖D.1‖
      rw [hid', Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖D.1‖), sq]
      calc |c_Lyap| * (‖D.1‖ * ‖D.1‖) ≤ (|c_Lyap| + 1) * ‖D.1‖ * ‖D.1‖ := by
            nlinarith only [norm_nonneg D.1, sq_nonneg ‖D.1‖]
        _ ≤ (|c_Lyap| + 1) * (ε / (|c_Lyap| + 1)) * ‖D.1‖ := by gcongr
        _ = ε * ‖D.1‖ := by field_simp [(by positivity : |c_Lyap| + 1 ≠ 0)]
    refine (hsm.add hq_fd).congr_fderiv (ContinuousLinearMap.ext fun D ↦ ?_)
    change saInnerMatCLM G D + saInnerMatCLM ((2 * c_Lyap) • (W.1 - W_prev.1)) D = L_w D
    dsimp only [L_w, gw]
    rw [saInnerMatCLM_apply, saInnerMatCLM_apply, saInnerMatCLM_apply, ← mat_inner_add_left'']
  have h4 : HasFDerivAt (fun U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
      F_aug (P_m, P_n, W, U)) L_p W_prev := by
    have hq_fd : HasFDerivAt (fun U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
        c_Lyap * ‖W - U‖ ^ 2) L_p W_prev := by
      refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
      refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : selfAdjoint (Matrix (Fin r) (Fin r) ℝ))
        (div_pos hε (by positivity : 0 < |c_Lyap| + 1))] with D hD
      rw [Metric.mem_closedBall, dist_zero_right] at hD
      have hD' : ‖D.1‖ ≤ ε / (|c_Lyap| + 1) := hD
      have hid : c_Lyap * ‖W - (W_prev + D)‖ ^ 2 - c_Lyap * ‖W - W_prev‖ ^ 2 -
          ⟪gw_prev, D.1⟫_ℝ = c_Lyap * ‖D.1‖ ^ 2 := by
        have hs : ‖W - (W_prev + D)‖ ^ 2 = ‖(W.1 - W_prev.1) - D.1‖ ^ 2 := by
          change ‖W.1 - (W_prev.1 + D.1)‖ ^ 2 = _
          rw [show W.1 - (W_prev.1 + D.1) = (W.1 - W_prev.1) - D.1 by abel]
        rw [hs, norm_sub_sq_real]
        change c_Lyap * _ - c_Lyap * ‖W.1 - W_prev.1‖ ^ 2 -
            ⟪(-2 * c_Lyap) • (W.1 - W_prev.1), D.1⟫_ℝ = _
        rw [mat_inner_smul_left'']
        ring
      change ‖c_Lyap * ‖W - (W_prev + D)‖ ^ 2 - c_Lyap * ‖W - W_prev‖ ^ 2 - L_p D‖ ≤ ε * ‖D.1‖
      have hLpD : L_p D = ⟪gw_prev, D.1⟫_ℝ := saInnerMatCLM_apply gw_prev D
      rw [hLpD, hid, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖D.1‖), sq]
      calc |c_Lyap| * (‖D.1‖ * ‖D.1‖) ≤ (|c_Lyap| + 1) * ‖D.1‖ * ‖D.1‖ := by
            nlinarith only [norm_nonneg D.1, sq_nonneg ‖D.1‖]
        _ ≤ (|c_Lyap| + 1) * (ε / (|c_Lyap| + 1)) * ‖D.1‖ := by gcongr
        _ = ε * ‖D.1‖ := by field_simp [(by positivity : |c_Lyap| + 1 ≠ 0)]
    exact hq_fd.const_add (cappedL1SmoothObj γ A b β P_m P_n W.1)
  obtain ⟨ξ, hξ_mem, hξ_norm⟩ := box4_limitingSubdiff_bound (convex_isBoxPSD_sa r γ)
    (L_ind := L_ind) hF_cd.contDiffAt hW
    (fun U hU ↦ by dsimp only [L_ind]; rw [saInnerMatCLM_apply]; exact hvW_norm U.1 hU)
    h1 h2 h3 h4
  have hn1 : ‖L_m‖ = ‖gm‖ := norm_innerMatCLM gm
  have hn2 : ‖L_n‖ = ‖gn‖ := norm_innerMatCLM gn
  have hn3 : ‖L_w + L_ind‖ ≤ ‖gw + vW‖ := by
    refine ContinuousLinearMap.opNorm_le_bound (L_w + L_ind) (norm_nonneg _) fun D ↦ ?_
    rw [add_apply, saInnerMatCLM_apply, saInnerMatCLM_apply,
      ← mat_inner_add_left'', Real.norm_eq_abs]
    exact abs_real_inner_le_norm (gw + vW) D.1
  have hn4 : ‖L_p‖ ≤ ‖(2 * c_Lyap) • (W.1 - W_prev.1)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound L_p (norm_nonneg _) fun D ↦ ?_
    rw [saInnerMatCLM_apply, Real.norm_eq_abs]
    have hnorm_eq : ‖(-2 * c_Lyap) • (W.1 - W_prev.1)‖ = ‖(2 * c_Lyap) • (W.1 - W_prev.1)‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        show (-2 : ℝ) * c_Lyap = -(2 * c_Lyap) by ring, abs_neg]
    exact (abs_real_inner_le_norm _ _).trans (hnorm_eq ▸ le_rfl)
  exact ⟨ξ, hξ_mem, hξ_norm.trans (by linarith)⟩

/-- Stationarity transfer from `cappedL1AugCompositeObj` at `(P_m, P_n, W, W)` to the original
composite objective `rectNoiseCompositeObj (cappedL1Reg γ)` and zero block gradients. -/
theorem eq_zero_blocks_and_limitingSubdiff_of_aug {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ c_Lyap : ℝ} (hγ : 0 < γ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ)
    (W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ))
    (hzero : (0 : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (cappedL1AugCompositeObj γ c_Lyap A b β)
        (P_m, P_n, W, W)) :
    IsBoxPSD γ W.1 ∧
      (0 : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
          selfAdjoint (Matrix (Fin r) (Fin r) ℝ) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (rectNoiseCompositeObj (cappedL1Reg γ) A b β)
          (P_m, P_n, W) ∧
      gradPm A b β P_m P_n W.1 = 0 ∧ gradPn A b β P_m P_n W.1 = 0 := by
  let F_aug : (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) → ℝ :=
    fun q ↦ cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1.1 + c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2
  let F_s : (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) → ℝ :=
    fun q ↦ cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1
  have hsub0 : HasFDerivAt
      (fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
          selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
        F_aug (q.1, q.2.1, q.2.2, W) - F_s q)
      _ (P_m, P_n, W) :=
    (hasFDerivAt_quad_sub_zero c_Lyap P_m P_n W).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by dsimp only [F_aug, F_s]; ring)
  have h1 : W ∈ {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | IsBoxPSD γ U.1} →
      HasFDerivAt (fun P ↦ F_s (P, P_n, W)) (innerMatCLM (gradPm A b β P_m P_n W.1)) P_m :=
    fun hW ↦ cappedL1SmoothObj_hasFDerivAt_left hγ A b β P_m P_n hW
  have h2 : W ∈ {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | IsBoxPSD γ U.1} →
      HasFDerivAt (fun P ↦ F_s (P_m, P, W)) (innerMatCLM (gradPn A b β P_m P_n W.1)) P_n :=
    fun hW ↦ cappedL1SmoothObj_hasFDerivAt_right hγ A b β P_m P_n hW
  obtain ⟨hW, hcomp3, hgm_all, hgn_all⟩ := box4_stationarity_transfer (convex_isBoxPSD_sa r γ)
    (cappedL1AugSmooth_contDiff γ c_Lyap A b β).contDiffAt
    (cappedL1SmoothObj_contDiff γ A b β).contDiffAt hsub0 h1 h2 hzero
  have hobj3 : (fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦ (F_s q : EReal) +
          VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ
            {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | IsBoxPSD γ U.1}) q) =
      rectNoiseCompositeObj (cappedL1Reg γ) A b β := by
    rw [cappedL1_rectNoiseCompositeObj_eq hγ A b β, rectNoiseBoxSet_def]
  have hgm : gradPm A b β P_m P_n W.1 = 0 := by
    have h := hgm_all (gradPm A b β P_m P_n W.1)
    rwa [innerMatCLM_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h
  have hgn : gradPn A b β P_m P_n W.1 = 0 := by
    have h := hgn_all (gradPn A b β P_m P_n W.1)
    rwa [innerMatCLM_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h
  exact ⟨hW, hobj3 ▸ hcomp3, hgm, hgn⟩

end Papers.arxiv_2006_07702
