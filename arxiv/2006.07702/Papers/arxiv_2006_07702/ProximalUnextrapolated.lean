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

public import Papers.arxiv_2006_07702.ProximalLyapunov
import Mathlib.Algebra.Order.Star.Real

/-!
# Direct Unaugmented KL Descent for Unextrapolated Capped-$\ell_1$ Proximal BCD

Direct `Optimization.IsKLDescentSeq` certificate on the unaugmented triple $(P_m, P_n, W)$ for
`rectNoiseCompositeObj (cappedL1Reg γ)` when the extrapolation bound vanishes ($w_{\max} = 0$),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_07702.cappedL1Prox_unextrapolated_isKLDescentSeq`: direct unaugmented
  `IsKLDescentSeq` property for `rectNoiseCompositeObj (cappedL1Reg γ)` when `w_max = 0`.

## Source correspondence

* Section 3.3 (`manuscript.tex:1144-1175`, `\label{eqn:prox_update}`,
  `\label{eqn:prox_lin_update}`).
-/

public section

namespace Papers.arxiv_2006_07702

open Filter Matrix Optimization Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Helpers -/

private lemma mat_inner_add_left''' {a b : Type*} [Fintype a] [Fintype b]
    (X₁ X₂ Y : Matrix a b ℝ) : ⟪X₁ + X₂, Y⟫_ℝ = ⟪X₁, Y⟫_ℝ + ⟪X₂, Y⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma mat_inner_smul_left''' {a b : Type*} [Fintype a] [Fintype b] (c : ℝ)
    (X Y : Matrix a b ℝ) : ⟪c • X, Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]

private lemma isHermitian_smul_real_pu {ι : Type*} {c : ℝ} {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [isHermitian_iff_isSymm] at hA ⊢
  exact hA.smul c

private lemma prod3_norm_sq_le {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [NormedAddCommGroup E₃] (x₁ : E₁) (x₂ : E₂) (x₃ : E₃) :
    ‖(x₁, x₂, x₃)‖ ^ 2 ≤ ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 := by
  have h1 : ‖(x₁, x₂, x₃)‖ = max ‖x₁‖ (max ‖x₂‖ ‖x₃‖) := rfl
  rw [h1]
  rcases max_choice ‖x₁‖ (max ‖x₂‖ ‖x₃‖) with h | h <;> rw [h]
  · linarith [sq_nonneg ‖x₂‖, sq_nonneg ‖x₃‖]
  · rcases max_choice ‖x₂‖ ‖x₃‖ with h' | h' <;> rw [h']
    · linarith [sq_nonneg ‖x₁‖, sq_nonneg ‖x₃‖]
    · linarith [sq_nonneg ‖x₁‖, sq_nonneg ‖x₂‖]

private lemma box3_limitingSubdiff_bound {M1 M2 SA : Type*}
    [NormedAddCommGroup M1] [NormedSpace ℝ M1] [NormedAddCommGroup M2] [NormedSpace ℝ M2]
    [NormedAddCommGroup SA] [NormedSpace ℝ SA] {K_W : Set SA} (hK_W : Convex ℝ K_W)
    {F : M1 × M2 × SA → ℝ} {p1 : M1} {p2 : M2} {w : SA}
    {L1 : M1 →L[ℝ] ℝ} {L2 : M2 →L[ℝ] ℝ} {L3 L_ind : SA →L[ℝ] ℝ}
    (hF_cd : ContDiffAt ℝ 1 F (p1, p2, w)) (hw : w ∈ K_W)
    (h_norm : ∀ u ∈ K_W, L_ind (u - w) ≤ 0)
    (h1 : HasFDerivAt (fun P : M1 ↦ F (P, p2, w)) L1 p1)
    (h2 : HasFDerivAt (fun P : M2 ↦ F (p1, P, w)) L2 p2)
    (h3 : HasFDerivAt (fun U : SA ↦ F (p1, p2, U)) L3 w) :
    ∃ ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun q : M1 × M2 × SA ↦ (F q : EReal) +
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) q) (p1, p2, w),
      ‖ξ‖ ≤ ‖L1‖ + ‖L2‖ + ‖L3 + L_ind‖ := by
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
  have h23 := VariationalAnalysis.mem_limitingSubdiff_add_prod h0_M2 hind_W
  have h123 := VariationalAnalysis.mem_limitingSubdiff_add_prod h0_M1 h23
  let πW : M1 × M2 × SA →L[ℝ] SA :=
    (ContinuousLinearMap.snd ℝ M2 SA).comp (ContinuousLinearMap.snd ℝ M1 (M2 × SA))
  let ξ_ind : M1 × M2 × SA →L[ℝ] ℝ := L_ind.comp πW
  have hξ_ind_eq : (0 : M1 →L[ℝ] ℝ).comp (.fst ℝ M1 (M2 × SA)) +
      ((0 : M2 →L[ℝ] ℝ).comp (.fst ℝ M2 SA) + L_ind.comp (.snd ℝ M2 SA)).comp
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
    rw [hξ_ind_eq, hchar_eq] at h123; exact h123
  let ξ := fderiv ℝ F (p1, p2, w) + ξ_ind
  have hξ_sum : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun q : M1 × M2 × SA ↦
        VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ K_W) q + (F q : EReal))
      (p1, p2, w) := by
    rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hF_cd]
    change fderiv ℝ F (p1, p2, w) + ξ_ind - fderiv ℝ F (p1, p2, w) ∈ _
    rw [add_sub_cancel_left]; exact h123'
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
  let inc3 : SA →L[ℝ] M1 × M2 × SA :=
    (ContinuousLinearMap.inr ℝ M1 (M2 × SA)).comp (ContinuousLinearMap.inr ℝ M2 SA)
  have hd1 : HasFDerivAt (fun P : M1 ↦ F (P, p2, w)) ((fderiv ℝ F (p1, p2, w)).comp inc1) p1 :=
    hF_fd.comp p1 (((hasFDerivAt_id (𝕜 := ℝ) p1).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (p2, w) p1)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl))
  have hd2 : HasFDerivAt (fun P : M2 ↦ F (p1, P, w)) ((fderiv ℝ F (p1, p2, w)).comp inc2) p2 :=
    hF_fd.comp p2 (((hasFDerivAt_const (𝕜 := ℝ) p1 p2).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) p2).prodMk (hasFDerivAt_const (𝕜 := ℝ) w p2))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl))
  have hd3 : HasFDerivAt (fun U : SA ↦ F (p1, p2, U)) ((fderiv ℝ F (p1, p2, w)).comp inc3) w :=
    hF_fd.comp w (((hasFDerivAt_const (𝕜 := ℝ) p1 w).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) p2 w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl))
  have hfd1 := hd1.unique h1
  have hfd2 := hd2.unique h2
  have hfd3 := hd3.unique h3
  have heval : ∀ (Hm : M1) (Hn : M2) (Hw : SA),
      ξ (Hm, Hn, Hw) = L1 Hm + L2 Hn + (L3 + L_ind) Hw := by
    intro Hm Hn Hw
    have hsplit : (Hm, Hn, Hw) = inc1 Hm + inc2 Hn + inc3 Hw := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [inc1, inc2, inc3]
    have hm1 : fderiv ℝ F (p1, p2, w) (inc1 Hm) = L1 Hm :=
      congrArg (fun L : M1 →L[ℝ] ℝ ↦ L Hm) hfd1
    have hm2 : fderiv ℝ F (p1, p2, w) (inc2 Hn) = L2 Hn :=
      congrArg (fun L : M2 →L[ℝ] ℝ ↦ L Hn) hfd2
    have hm3 : fderiv ℝ F (p1, p2, w) (inc3 Hw) = L3 Hw :=
      congrArg (fun L : SA →L[ℝ] ℝ ↦ L Hw) hfd3
    have hind_eval : ξ_ind (Hm, Hn, Hw) = L_ind Hw := rfl
    change fderiv ℝ F (p1, p2, w) (Hm, Hn, Hw) + ξ_ind (Hm, Hn, Hw) = _
    rw [hind_eval]
    conv_lhs => lhs; rw [hsplit, map_add, map_add, hm1, hm2, hm3]
    rw [add_apply]; ring
  refine ⟨ξ, hξ_mem, ContinuousLinearMap.opNorm_le_bound ξ (by positivity) fun ⟨Hm, Hn, Hw⟩ ↦ ?_⟩
  rw [heval Hm Hn Hw, Real.norm_eq_abs]
  have hm_le : ‖Hm‖ ≤ ‖(Hm, Hn, Hw)‖ := norm_fst_le (Hm, (Hn, Hw))
  have hn_le : ‖Hn‖ ≤ ‖(Hm, Hn, Hw)‖ :=
    (norm_fst_le (Hn, Hw)).trans (norm_snd_le (Hm, (Hn, Hw)))
  have hw_le : ‖Hw‖ ≤ ‖(Hm, Hn, Hw)‖ :=
    (norm_snd_le (Hn, Hw)).trans (norm_snd_le (Hm, (Hn, Hw)))
  calc |L1 Hm + L2 Hn + (L3 + L_ind) Hw|
      ≤ |L1 Hm + L2 Hn| + |(L3 + L_ind) Hw| := abs_add_le _ _
    _ ≤ (|L1 Hm| + |L2 Hn|) + |(L3 + L_ind) Hw| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (‖L1‖ * ‖Hm‖ + ‖L2‖ * ‖Hn‖) + ‖L3 + L_ind‖ * ‖Hw‖ :=
        add_le_add (add_le_add (L1.le_opNorm Hm) (L2.le_opNorm Hn)) ((L3 + L_ind).le_opNorm Hw)
    _ ≤ (‖L1‖ + ‖L2‖ + ‖L3 + L_ind‖) * ‖(Hm, Hn, Hw)‖ := by
        have h1' : ‖L1‖ * ‖Hm‖ ≤ ‖L1‖ * ‖(Hm, Hn, Hw)‖ :=
          mul_le_mul_of_nonneg_left hm_le (norm_nonneg _)
        have h2' : ‖L2‖ * ‖Hn‖ ≤ ‖L2‖ * ‖(Hm, Hn, Hw)‖ :=
          mul_le_mul_of_nonneg_left hn_le (norm_nonneg _)
        have h3' : ‖L3 + L_ind‖ * ‖Hw‖ ≤ ‖L3 + L_ind‖ * ‖(Hm, Hn, Hw)‖ :=
          mul_le_mul_of_nonneg_left hw_le (norm_nonneg _)
        linarith

/-! ### Unextrapolated Direct Unaugmented KL Descent -/

/-- Direct unaugmented Kurdyka--Łojasiewicz descent for the unextrapolated capped-$\ell_1$ scheme
($w_{\max} = 0$): `IsKLDescentSeq (rectNoiseCompositeObj (cappedL1Reg γ) A b β) x a c` holds
directly on the unaugmented triple `x k = (P_m k, P_n k, W k)` without an auxiliary `W_prev`
block. -/
theorem cappedL1Prox_unextrapolated_isKLDescentSeq {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ τ_P : ℝ} (hγ : 0 < γ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β M L_min L_max : ℝ}
    (hβ : 0 ≤ β) (_hM0 : 0 ≤ M)
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W W_prev : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)} {L_W w_W : ℕ → ℝ}
    (hseq : IsCappedL1ProxSeq γ τ_P A b β P_m P_n W W_prev L_W w_W L_min L_max 0)
    (hbound : ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M) :
    let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun k ↦ (P_m k, P_n k, W k)
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
      Optimization.IsKLDescentSeq (rectNoiseCompositeObj (cappedL1Reg γ) A b β) x a c := by
  dsimp only
  rcases isCappedL1ProxSeq_iff.mp hseq with ⟨hW0, _, hτ, hL_min, hL_le, _, _, hstep⟩
  have hL_max : 0 < L_max := hL_min.trans_le hL_le
  let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun k ↦ (P_m k, P_n k, W k)
  let K₃ := rectNoiseBoxSet m n r γ
  have hw0_eq : ∀ k : ℕ, w_W k = 0 := fun k ↦
    le_antisymm (hstep k).2.2.2.1.2 (hstep k).2.2.2.1.1
  have hbox_W : ∀ k : ℕ, IsBoxPSD γ (W k).1 := fun k ↦ by
    cases k with
    | zero => exact hW0
    | succ k =>
      have hk := hstep k
      have hLW_pos : 0 < L_W k := hL_min.trans_le hk.2.2.1.1
      have hW_next := (cappedL1_proxLinearWStep_isMinOn hγ hLW_pos A b β
        (P_m (k + 1)) (P_n (k + 1)) (W k).2.isHermitian hW0).1
      rw [hw0_eq k, zero_smul, add_zero] at hk
      rw [← hk.2.2.2.2.2] at hW_next
      exact hW_next
  have hx_mem : ∀ k : ℕ, x k ∈ K₃ := fun k ↦ mem_rectNoiseBoxSet_iff.mpr (hbox_W k)
  have hfinite : ∀ k : ℕ, rectNoiseCompositeObj (cappedL1Reg γ) A b β (x k) ≠ ⊥ ∧
      rectNoiseCompositeObj (cappedL1Reg γ) A b β (x k) ≠ ⊤ := fun k ↦ by
    have hκ : regKappa (cappedL1Reg γ) = γ := (isConcaveRegularizer_cappedL1Reg hγ).2.1
    rw [rectNoiseCompositeObj_def, hκ, VariationalAnalysis.charIndicator_of_mem (hx_mem k),
      add_zero]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hbddBelow : BddBelow (Set.range fun k ↦
      (rectNoiseCompositeObj (cappedL1Reg γ) A b β (x k)).toReal) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    have hκ : regKappa (cappedL1Reg γ) = γ := (isConcaveRegularizer_cappedL1Reg hγ).2.1
    rw [rectNoiseCompositeObj_def, hκ, VariationalAnalysis.charIndicator_of_mem (hx_mem k),
      add_zero, EReal.toReal_coe, cappedL1_rectNoiseObj_eq hγ A b β (P_m k) (P_n k) (hbox_W k)]
    exact cappedL1SmoothObj_nonneg hγ A b hβ (P_m k) (P_n k) (hbox_W k)
  let a := min (τ_P / 2) L_min
  have ha_pos : 0 < a := lt_min (half_pos hτ) hL_min
  have hdec : ∀ k : ℕ, a * ‖x (k + 1) - x k‖ ^ 2 ≤
      (rectNoiseCompositeObj (cappedL1Reg γ) A b β (x k)).toReal -
        (rectNoiseCompositeObj (cappedL1Reg γ) A b β (x (k + 1))).toReal := fun k ↦ by
    have hκ : regKappa (cappedL1Reg γ) = γ := (isConcaveRegularizer_cappedL1Reg hγ).2.1
    rw [rectNoiseCompositeObj_def, hκ, VariationalAnalysis.charIndicator_of_mem (hx_mem k),
      add_zero, EReal.toReal_coe, rectNoiseCompositeObj_def, hκ,
      VariationalAnalysis.charIndicator_of_mem (hx_mem (k + 1)), add_zero, EReal.toReal_coe,
      cappedL1_rectNoiseObj_eq hγ A b β (P_m k) (P_n k) (hbox_W k),
      cappedL1_rectNoiseObj_eq hγ A b β (P_m (k + 1)) (P_n (k + 1)) (hbox_W (k + 1))]
    have hk := hstep k
    have hm_d := (cappedL1Prox_leftStep_descent_and_gradNorm hγ hτ.le A b β (P_m k) (P_m (k + 1))
      (P_n k) (hbox_W k) hk.1).1
    have hn_d := (cappedL1Prox_rightStep_descent_and_gradNorm hγ hτ.le A b β (P_m (k + 1)) (P_n k)
      (P_n (k + 1)) (hbox_W k) hk.2.1).1
    have hLW_pos : 0 < L_W k := hL_min.trans_le hk.2.2.1.1
    have hw_min := (cappedL1_proxLinearWStep_isMinOn hγ hLW_pos A b β
      (P_m (k + 1)) (P_n (k + 1)) (W k).2.isHermitian (hbox_W k)).2.2
    rw [hw0_eq k, zero_smul, add_zero] at hk
    rw [← hk.2.2.2.2.2,
      cappedL1_rectNoiseObj_eq hγ A b β (P_m (k + 1)) (P_n (k + 1)) (hbox_W (k + 1)),
      cappedL1_rectNoiseObj_eq hγ A b β (P_m (k + 1)) (P_n (k + 1)) (hbox_W k)] at hw_min
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hw_min
    have hW_ge : L_min * ‖(W (k + 1)).1 - (W k).1‖ ^ 2 ≤
        (L_W k / 2) * ‖(W (k + 1)).1 - (W k).1‖ ^ 2 +
          (L_W k / 2) * ‖(W (k + 1)).1 - (W k).1‖ ^ 2 := by
      nlinarith only [hk.2.2.1.1, sq_nonneg ‖(W (k + 1)).1 - (W k).1‖]
    have hnorm3 := prod3_norm_sq_le (P_m (k + 1) - P_m k) (P_n (k + 1) - P_n k) (W (k + 1) - W k)
    have hW_sa_n : ‖W (k + 1) - W k‖ = ‖(W (k + 1)).1 - (W k).1‖ := rfl
    rw [hW_sa_n] at hnorm3
    have ha_sum : a * ‖x (k + 1) - x k‖ ^ 2 ≤
        (τ_P / 2) * ‖P_m (k + 1) - P_m k‖ ^ 2 + (τ_P / 2) * ‖P_n (k + 1) - P_n k‖ ^ 2 +
          L_min * ‖(W (k + 1)).1 - (W k).1‖ ^ 2 := by
      calc a * ‖x (k + 1) - x k‖ ^ 2
          ≤ a * (‖P_m (k + 1) - P_m k‖ ^ 2 + ‖P_n (k + 1) - P_n k‖ ^ 2 +
              ‖(W (k + 1)).1 - (W k).1‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm3 ha_pos.le
        _ ≤ _ := by
            nlinarith only [min_le_left (τ_P / 2) L_min, min_le_right (τ_P / 2) L_min,
              sq_nonneg ‖P_m (k + 1) - P_m k‖, sq_nonneg ‖P_n (k + 1) - P_n k‖,
              sq_nonneg ‖(W (k + 1)).1 - (W k).1‖]
    dsimp only [x]; linarith only [hm_d, hn_d, hw_min, hW_ge, ha_sum]
  let M_mat := Real.sqrt M
  let C_cross := β * matOpNorm A * (matOpNorm A * (M_mat * M_mat) + ‖b‖) +
    β * matOpNorm A ^ 2 * (M_mat * M_mat)
  let c := τ_P + (C_cross + τ_P) + (4 * M_mat + L_max) + 1
  have hc_pos : 0 < c := by
    have hA0 : 0 ≤ matOpNorm A := matOpNorm_nonneg A
    dsimp only [c, C_cross, M_mat]; positivity
  have hsubg : ∀ k : ℕ, 1 ≤ k → ∃ ξ ∈ VariationalAnalysis.limitingSubdiff
      (rectNoiseCompositeObj (cappedL1Reg γ) A b β) (x (k + 1)),
      ‖ξ‖ ≤ c * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖) := fun k _ ↦ by
    have hk := hstep k
    have hLW_pos : 0 < L_W k := hL_min.trans_le hk.2.2.1.1
    let X' := (P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)
    let G' := X' - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ)
    have hX'_her : X'.IsHermitian := by
      have h1 : ((P_m (k + 1))ᵀ * P_m (k + 1)).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using
          posSemidef_conjTranspose_mul_self (P_m (k + 1))
      have h2 : ((P_n (k + 1))ᵀ * P_n (k + 1)).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using
          posSemidef_conjTranspose_mul_self (P_n (k + 1))
      exact (h1.add h2).isHermitian
    have hG'_her : G'.IsHermitian := hX'_her.sub (isHermitian_smul_real_pu isHermitian_one)
    have harg : (W k).1 + (1 / L_W k) • ((1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ) - X') =
        (W k).1 - (1 / L_W k) • G' := by
      ext i j; simp [G']; ring
    let vW := -(L_W k • ((W (k + 1)).1 - (W k).1) + G')
    have hvW_norm : ∀ U : Matrix (Fin r) (Fin r) ℝ, IsBoxPSD γ U →
        ⟪vW, U - (W (k + 1)).1⟫_ℝ ≤ 0 := fun U hU ↦ by
      have hvar := (projBoxPSD_isMinOn_proxLinear hγ.le hLW_pos (W k).2.isHermitian
        hG'_her hU).2.1
      rw [hw0_eq k, zero_smul, add_zero] at hk
      rw [← harg, ← hk.2.2.2.2.2] at hvar
      dsimp only [vW]; rw [inner_neg_left]; linarith
    let gm := gradPm A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1
    let gn := gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1
    let L_w := saInnerMatCLM G'
    let L_ind := saInnerMatCLM vW
    obtain ⟨ξ, hξ_mem_raw, hξ_norm_raw⟩ := box3_limitingSubdiff_bound (convex_isBoxPSD_sa r γ)
      (L_ind := L_ind) (cappedL1SmoothObj_contDiff γ A b β).contDiffAt (hbox_W (k + 1))
      (fun U hU ↦ by dsimp only [L_ind]; rw [saInnerMatCLM_apply]; exact hvW_norm U.1 hU)
      (cappedL1SmoothObj_hasFDerivAt_left hγ A b β (P_m (k + 1)) (P_n (k + 1)) (hbox_W (k + 1)))
      (cappedL1SmoothObj_hasFDerivAt_right hγ A b β (P_m (k + 1)) (P_n (k + 1)) (hbox_W (k + 1)))
      (cappedL1SmoothObj_hasFDerivAt_W γ A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)))
    have hobj3 : (fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
          selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
          (cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1 : EReal) +
            VariationalAnalysis.charIndicator (Set.univ ×ˢ Set.univ ×ˢ
              {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | IsBoxPSD γ U.1}) q) =
        rectNoiseCompositeObj (cappedL1Reg γ) A b β := by
      rw [cappedL1_rectNoiseCompositeObj_eq hγ A b β, rectNoiseBoxSet_def]
    have hξ_mem : ξ ∈ VariationalAnalysis.limitingSubdiff
        (rectNoiseCompositeObj (cappedL1Reg γ) A b β) (x (k + 1)) :=
      hobj3 ▸ hξ_mem_raw
    have hn3 : ‖L_w + L_ind‖ ≤ L_max * ‖(W (k + 1)).1 - (W k).1‖ := by
      refine ContinuousLinearMap.opNorm_le_bound (L_w + L_ind) (by positivity) fun Hw ↦ ?_
      rw [add_apply, saInnerMatCLM_apply, saInnerMatCLM_apply, ← mat_inner_add_left''',
        Real.norm_eq_abs,
        show G' + vW = (-L_W k) • ((W (k + 1)).1 - (W k).1) by ext i j; simp [vW],
        mat_inner_smul_left''', abs_mul, abs_neg, abs_of_pos hLW_pos]
      exact (mul_le_mul hk.2.2.1.2 (abs_real_inner_le_norm _ _) (abs_nonneg _)
        hL_max.le).trans_eq (by rw [mul_assoc]; rfl)
    have hξ_norm : ‖ξ‖ ≤ ‖gm‖ + ‖gn‖ + L_max * ‖(W (k + 1)).1 - (W k).1‖ := by
      rw [norm_innerMatCLM, norm_innerMatCLM] at hξ_norm_raw
      linarith
    have hm_le : ∀ j, ‖P_m j‖ ≤ M_mat := fun j ↦
      Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans (hbound j))
    have hn_le : ∀ j, ‖P_n j‖ ≤ M_mat := fun j ↦
      Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans (hbound j))
    have hw_le : ‖(W (k + 1)).1‖ ≤ Real.sqrt r * γ := by
      have h := norm_le_of_hasEigenvaluesIn_Icc (isBoxPSD_iff_hasEigenvaluesIn_Icc.mp
        (hbox_W (k + 1)))
      simpa only [abs_zero, abs_of_pos hγ, max_eq_right hγ.le] using h
    have hgm0 := (cappedL1Prox_leftStep_descent_and_gradNorm hγ hτ.le A b β (P_m k) (P_m (k + 1))
      (P_n k) (hbox_W k) hk.1).2
    have hgn0 := (cappedL1Prox_rightStep_descent_and_gradNorm hγ hτ.le A b β (P_m (k + 1)) (P_n k)
      (P_n (k + 1)) (hbox_W k) hk.2.1).2
    have hlip_m := gradPm_lip_bound A b hβ (W' := (W k).1) (hm_le (k + 1)) (hm_le (k + 1))
      (hn_le (k + 1)) (hn_le k) hw_le
    rw [sub_self, norm_zero, mul_zero, zero_add] at hlip_m
    have hlip_n := gradPn_lip_bound A b hβ (W' := (W k).1) (hm_le (k + 1)) (hm_le (k + 1))
      (hn_le (k + 1)) (hn_le (k + 1)) hw_le
    simp only [sub_self, norm_zero, mul_zero, zero_add, add_zero] at hlip_n
    have hgm_tri : ‖gm‖ ≤ τ_P * ‖P_m (k + 1) - P_m k‖ + C_cross * ‖P_n (k + 1) - P_n k‖ +
        (2 * M_mat) * ‖(W (k + 1)).1 - (W k).1‖ := by
      have htri := norm_add_le
        (gm - gradPm A b β (P_m (k + 1)) (P_n k) (W k).1)
        (gradPm A b β (P_m (k + 1)) (P_n k) (W k).1)
      rw [sub_add_cancel] at htri
      linarith only [htri, hlip_m, hgm0]
    have hgn_tri : ‖gn‖ ≤ τ_P * ‖P_n (k + 1) - P_n k‖ +
        (2 * M_mat) * ‖(W (k + 1)).1 - (W k).1‖ := by
      have htri := norm_add_le
        (gn - gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W k).1)
        (gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W k).1)
      rw [sub_add_cancel] at htri
      linarith only [htri, hlip_n, hgn0]
    have hstep_m : ‖P_m (k + 1) - P_m k‖ ≤ ‖x (k + 1) - x k‖ := norm_fst_le (x (k + 1) - x k)
    have hstep_n : ‖P_n (k + 1) - P_n k‖ ≤ ‖x (k + 1) - x k‖ :=
      (norm_fst_le _).trans (norm_snd_le (x (k + 1) - x k))
    have hstep_w : ‖(W (k + 1)).1 - (W k).1‖ ≤ ‖x (k + 1) - x k‖ :=
      (norm_snd_le _).trans (norm_snd_le (x (k + 1) - x k))
    have hA0 : 0 ≤ matOpNorm A := matOpNorm_nonneg A
    have hC0 : 0 ≤ C_cross := by dsimp only [C_cross, M_mat]; positivity
    have hM0' : 0 ≤ M_mat := Real.sqrt_nonneg M
    have hbound_ξ : ‖ξ‖ ≤ c * ‖x (k + 1) - x k‖ := by
      calc ‖ξ‖ ≤ ‖gm‖ + ‖gn‖ + L_max * ‖(W (k + 1)).1 - (W k).1‖ := hξ_norm
        _ ≤ τ_P * ‖P_m (k + 1) - P_m k‖ + (C_cross + τ_P) * ‖P_n (k + 1) - P_n k‖ +
              (4 * M_mat + L_max) * ‖(W (k + 1)).1 - (W k).1‖ := by
            linarith only [hgm_tri, hgn_tri]
        _ ≤ τ_P * ‖x (k + 1) - x k‖ + (C_cross + τ_P) * ‖x (k + 1) - x k‖ +
              (4 * M_mat + L_max) * ‖x (k + 1) - x k‖ := by gcongr
        _ ≤ c * ‖x (k + 1) - x k‖ := by
            dsimp only [c]; linarith only [norm_nonneg (x (k + 1) - x k)]
    refine ⟨ξ, hξ_mem, hbound_ξ.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hc_pos.le
  exact ⟨a, c, ha_pos, hc_pos,
    Optimization.isKLDescentSeq_iff.mpr ⟨ha_pos, hc_pos, hfinite, hbddBelow, hdec, hsubg⟩⟩

end Papers.arxiv_2006_07702
