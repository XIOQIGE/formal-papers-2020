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
# Kurdyka--Łojasiewicz Convergence for Extrapolated Capped-$\ell_1$ Proximal BCD

Xu--Yin Kurdyka--Łojasiewicz (`KL`) descent and full-sequence convergence analysis for the
non-differentiable capped-$\ell_1$ alternating proximal / proximal-linear scheme `IsCappedL1ProxSeq`
(`manuscript.tex:1155-1158, 1171-1174`, `arXiv:2006.07702`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_07702.isKLDescentSeq_cappedL1Prox`: two-step abstract KL descent sequence
  property (`Optimization.IsKLDescentSeq`) for `cappedL1AugCompositeObj` on bounded
  `IsCappedL1ProxSeq` trajectories.
* `Papers.arxiv_2006_07702.cappedL1Prox_convergence`: monotone Lyapunov convergence,
  square-summable vanishing steps, cluster-set stationarity for both `cappedL1AugCompositeObj` and
  `rectNoiseCompositeObj (cappedL1Reg γ)` with zero block gradients, and full-sequence KL
  convergence under `VariationalAnalysis.HasLocalSubdiffKLAt`.

## Source correspondence

* Section 3.3 (`manuscript.tex:1144-1175`, `\label{eqn:prox_update}`,
  `\label{eqn:prox_lin_update}`).
-/

public section

namespace Papers.arxiv_2006_07702

open Filter Matrix Optimization Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Norm and Self-Adjoint Helpers -/

private lemma isHermitian_smul_real_pc {ι : Type*} {c : ℝ} {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [isHermitian_iff_isSymm] at hA ⊢
  exact hA.smul c

private lemma prod4_norm_sq_le {E₁ E₂ E₃ E₄ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [NormedAddCommGroup E₃] [NormedAddCommGroup E₄]
    (x₁ : E₁) (x₂ : E₂) (x₃ : E₃) (x₄ : E₄) :
    ‖(x₁, x₂, x₃, x₄)‖ ^ 2 ≤ ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 + ‖x₄‖ ^ 2 := by
  have h1 : ‖(x₁, x₂, x₃, x₄)‖ = max ‖x₁‖ (max ‖x₂‖ (max ‖x₃‖ ‖x₄‖)) := rfl
  rw [h1]
  rcases max_choice ‖x₁‖ (max ‖x₂‖ (max ‖x₃‖ ‖x₄‖)) with h | h <;> rw [h]
  · linarith [sq_nonneg ‖x₂‖, sq_nonneg ‖x₃‖, sq_nonneg ‖x₄‖]
  · rcases max_choice ‖x₂‖ (max ‖x₃‖ ‖x₄‖) with h' | h' <;> rw [h']
    · linarith [sq_nonneg ‖x₁‖, sq_nonneg ‖x₃‖, sq_nonneg ‖x₄‖]
    · rcases max_choice ‖x₃‖ ‖x₄‖ with h'' | h'' <;> rw [h'']
      · linarith [sq_nonneg ‖x₁‖, sq_nonneg ‖x₂‖, sq_nonneg ‖x₄‖]
      · linarith [sq_nonneg ‖x₁‖, sq_nonneg ‖x₂‖, sq_nonneg ‖x₃‖]

private lemma prod_completeSpace' {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    [CompleteSpace X] [CompleteSpace Y] : CompleteSpace (X × Y) :=
  inferInstance

/-! ### Section 2: Two-Step KL Descent and Full-Sequence Convergence -/

/-- Every bounded `IsCappedL1ProxSeq` trajectory is a two-step abstract KL descent sequence
(`Optimization.IsKLDescentSeq`) for the Lyapunov composite objective `cappedL1AugCompositeObj`
on `(P_m, P_n, W, W_prev)` with $c_{\mathrm{Lyap}} = (L_{\min} + 2 L_{\max} w_{\max}^2) / 4 > 0$,
without requiring differentiability of $\rho$. -/
theorem isKLDescentSeq_cappedL1Prox {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ τ_P : ℝ} (hγ : 0 < γ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β M L_min L_max w_max : ℝ}
    (hβ : 0 ≤ β) (_hM0 : 0 ≤ M)
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W W_prev : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)} {L_W w_W : ℕ → ℝ}
    (hseq : IsCappedL1ProxSeq γ τ_P A b β P_m P_n W W_prev L_W w_W L_min L_max w_max)
    (hbound : ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M) :
    let c_Lyap := (L_min + 2 * L_max * w_max ^ 2) / 4
    let y : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ) :=
      fun k ↦ (P_m k, P_n k, W k, W_prev k)
    ∃ a_Lyap c_sub : ℝ, 0 < c_Lyap ∧ 0 < a_Lyap ∧ 0 < c_sub ∧
      Optimization.IsKLDescentSeq (cappedL1AugCompositeObj γ c_Lyap A b β) y a_Lyap c_sub ∧
      (∀ k : ℕ, IsBoxPSD γ (W k).1 ∧ IsBoxPSD γ (W_prev k).1) ∧
      (∀ k : ℕ, ‖y k‖ ^ 2 ≤ max M (r * γ ^ 2)) := by
  dsimp only
  rcases isCappedL1ProxSeq_iff.mp hseq with ⟨hW0, hWp0, hτ, hL_min, hL_le, hw_max, hcond, hstep⟩
  have hL_max : 0 < L_max := hL_min.trans_le hL_le
  let c_Lyap := (L_min + 2 * L_max * w_max ^ 2) / 4
  have hc_Lyap_pos : 0 < c_Lyap := by
    dsimp only [c_Lyap]; positivity
  let δ_L := (L_min - 2 * L_max * w_max ^ 2) / 4
  have hδ_pos : 0 < δ_L := by
    dsimp only [δ_L]; linarith
  let a_Lyap := min (τ_P / 2) δ_L
  have ha_pos : 0 < a_Lyap := lt_min (half_pos hτ) hδ_pos
  have hbox_W : ∀ k : ℕ, IsBoxPSD γ (W k).1 := fun k ↦ by
    cases k with
    | zero => exact hW0
    | succ k =>
      have hk := hstep k
      have hWh : ((W k).1 + w_W k • ((W k).1 - (W_prev k).1)).IsHermitian :=
        (W k).2.isHermitian.add (isHermitian_smul_real_pc ((W k).2.isHermitian.sub
          (W_prev k).2.isHermitian))
      have hX_psd : ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)).PosSemidef := by
        have h1 : ((P_m (k + 1))ᵀ * P_m (k + 1)).PosSemidef := by
          simpa [conjTranspose_eq_transpose_of_trivial] using
            posSemidef_conjTranspose_mul_self (P_m (k + 1))
        have h2 : ((P_n (k + 1))ᵀ * P_n (k + 1)).PosSemidef := by
          simpa [conjTranspose_eq_transpose_of_trivial] using
            posSemidef_conjTranspose_mul_self (P_n (k + 1))
        exact h1.add h2
      have hG_her : ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1) -
          (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ)).IsHermitian :=
        hX_psd.isHermitian.sub (isHermitian_smul_real_pc isHermitian_one)
      have hLW_pos : 0 < L_W k := hL_min.trans_le hk.2.2.1.1
      have hW_next := (cappedL1_proxLinearWStep_isMinOn hγ hLW_pos A b β
        (P_m (k + 1)) (P_n (k + 1)) hWh hW0).1
      rw [← hk.2.2.2.2.2] at hW_next
      exact hW_next
  have hbox_both : ∀ k : ℕ, IsBoxPSD γ (W k).1 ∧ IsBoxPSD γ (W_prev k).1 := fun k ↦ by
    refine ⟨hbox_W k, ?_⟩
    cases k with
    | zero => rw [hWp0]; exact hW0
    | succ k => rw [(hstep k).2.2.2.2.1]; exact hbox_W k
  let y : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ) :=
    fun k ↦ (P_m k, P_n k, W k, W_prev k)
  let Q := Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
    selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ)
  let K_W : Set (selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) := {U | IsBoxPSD γ U.1}
  let K : Set Q := Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ
  have hy_mem : ∀ k : ℕ, y k ∈ K := fun k ↦ ⟨⟨⟩, ⟨⟩, hbox_W k, ⟨⟩⟩
  have hfinite : ∀ k : ℕ, cappedL1AugCompositeObj γ c_Lyap A b β (y k) ≠ ⊥ ∧
      cappedL1AugCompositeObj γ c_Lyap A b β (y k) ≠ ⊤ := fun k ↦ by
    rw [cappedL1AugCompositeObj_def, VariationalAnalysis.charIndicator_of_mem (hy_mem k), add_zero]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hbddBelow :
      BddBelow (Set.range fun k ↦ (cappedL1AugCompositeObj γ c_Lyap A b β (y k)).toReal) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [cappedL1AugCompositeObj_def, VariationalAnalysis.charIndicator_of_mem (hy_mem k), add_zero,
      EReal.toReal_coe]
    have h1 := cappedL1SmoothObj_nonneg hγ A b hβ (P_m k) (P_n k) (hbox_W k)
    have h2 : 0 ≤ c_Lyap * ‖W k - W_prev k‖ ^ 2 := by positivity
    linarith
  have hdec : ∀ k : ℕ, a_Lyap * ‖y (k + 1) - y k‖ ^ 2 ≤
      (cappedL1AugCompositeObj γ c_Lyap A b β (y k)).toReal -
        (cappedL1AugCompositeObj γ c_Lyap A b β (y (k + 1))).toReal := fun k ↦ by
    rw [cappedL1AugCompositeObj_def, VariationalAnalysis.charIndicator_of_mem (hy_mem k), add_zero,
      EReal.toReal_coe, cappedL1AugCompositeObj_def,
      VariationalAnalysis.charIndicator_of_mem (hy_mem (k + 1)), add_zero, EReal.toReal_coe]
    have hk := hstep k
    have hm_d := (cappedL1Prox_leftStep_descent_and_gradNorm hγ hτ.le A b β (P_m k) (P_m (k + 1))
      (P_n k) (hbox_W k) hk.1).1
    have hn_d := (cappedL1Prox_rightStep_descent_and_gradNorm hγ hτ.le A b β (P_m (k + 1)) (P_n k)
      (P_n (k + 1)) (hbox_W k) hk.2.1).1
    have hLW_pos : 0 < L_W k := hL_min.trans_le hk.2.2.1.1
    have hWh : ((W k).1 + w_W k • ((W k).1 - (W_prev k).1)).IsHermitian :=
      (W k).2.isHermitian.add (isHermitian_smul_real_pc ((W k).2.isHermitian.sub
        (W_prev k).2.isHermitian))
    have hw_min := (cappedL1_proxLinearWStep_isMinOn hγ hLW_pos A b β
      (P_m (k + 1)) (P_n (k + 1)) hWh (hbox_W k)).2.2
    rw [← hk.2.2.2.2.2,
      cappedL1_rectNoiseObj_eq hγ A b β (P_m (k + 1)) (P_n (k + 1)) (hbox_W (k + 1)),
      cappedL1_rectNoiseObj_eq hγ A b β (P_m (k + 1)) (P_n (k + 1)) (hbox_W k)] at hw_min
    let W_hat := (W k).1 + w_W k • ((W k).1 - (W_prev k).1)
    have hW_hat_diff : ‖(W k).1 - W_hat‖ ^ 2 = w_W k ^ 2 * ‖(W k).1 - (W_prev k).1‖ ^ 2 := by
      dsimp only [W_hat]
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hW_hat_le : (L_W k / 2) * ‖(W k).1 - W_hat‖ ^ 2 ≤
        (L_max * w_max ^ 2 / 2) * ‖(W k).1 - (W_prev k).1‖ ^ 2 := by
      rw [hW_hat_diff]
      have hw_sq : w_W k ^ 2 ≤ w_max ^ 2 :=
        pow_le_pow_left₀ hk.2.2.2.1.1 hk.2.2.2.1.2 2
      have hmul : L_W k * w_W k ^ 2 ≤ L_max * w_max ^ 2 :=
        mul_le_mul hk.2.2.1.2 hw_sq (sq_nonneg _) hL_max.le
      nlinarith only [hmul, sq_nonneg ‖(W k).1 - (W_prev k).1‖]
    have hW_next_ge : (L_min / 2) * ‖(W (k + 1)).1 - (W k).1‖ ^ 2 ≤
        (L_W k / 2) * ‖(W (k + 1)).1 - (W k).1‖ ^ 2 := by
      nlinarith only [hk.2.2.1.1, sq_nonneg ‖(W (k + 1)).1 - (W k).1‖]
    have hW_drop_nn : 0 ≤ (L_W k / 2) * ‖(W (k + 1)).1 - W_hat‖ ^ 2 := by
      exact mul_nonneg (half_pos hLW_pos).le (sq_nonneg _)
    have hW_prev_eq : ‖W (k + 1) - W_prev (k + 1)‖ ^ 2 = ‖(W (k + 1)).1 - (W k).1‖ ^ 2 := by
      rw [hk.2.2.2.2.1]; rfl
    have hW_cur_eq : ‖W k - W_prev k‖ ^ 2 = ‖(W_prev (k + 1)).1 - (W_prev k).1‖ ^ 2 := by
      rw [hk.2.2.2.2.1]; rfl
    have hw_sq_diff : ‖(W k).1 - (W_prev k).1‖ ^ 2 =
        ‖(W_prev (k + 1)).1 - (W_prev k).1‖ ^ 2 := by
      rw [hk.2.2.2.2.1]
    have hnorm4 := prod4_norm_sq_le (P_m (k + 1) - P_m k) (P_n (k + 1) - P_n k)
      (W (k + 1) - W k) (W_prev (k + 1) - W_prev k)
    have hW_sa_n : ‖W (k + 1) - W k‖ = ‖(W (k + 1)).1 - (W k).1‖ := rfl
    have hWp_sa_n : ‖W_prev (k + 1) - W_prev k‖ = ‖(W_prev (k + 1)).1 - (W_prev k).1‖ := rfl
    rw [hW_sa_n, hWp_sa_n] at hnorm4
    have ha1 : a_Lyap ≤ τ_P / 2 := min_le_left _ _
    have ha2 : a_Lyap ≤ L_min / 2 - c_Lyap := by
      dsimp only [a_Lyap, δ_L, c_Lyap]
      exact (min_le_right _ _).trans_eq (by ring)
    have ha3 : a_Lyap ≤ c_Lyap - L_max * w_max ^ 2 / 2 := by
      have h1 : δ_L ≤ L_min / 4 := by
        dsimp only [δ_L]
        nlinarith only [hL_max, sq_nonneg w_max]
      have h2 : c_Lyap - L_max * w_max ^ 2 / 2 = L_min / 4 := by
        dsimp only [c_Lyap]; ring
      exact (min_le_right _ _).trans (h2 ▸ h1)
    have ha_sum : a_Lyap * ‖y (k + 1) - y k‖ ^ 2 ≤
        (τ_P / 2) * ‖P_m (k + 1) - P_m k‖ ^ 2 + (τ_P / 2) * ‖P_n (k + 1) - P_n k‖ ^ 2 +
          (L_min / 2 - c_Lyap) * ‖(W (k + 1)).1 - (W k).1‖ ^ 2 +
          (c_Lyap - L_max * w_max ^ 2 / 2) * ‖(W_prev (k + 1)).1 - (W_prev k).1‖ ^ 2 := by
      calc a_Lyap * ‖y (k + 1) - y k‖ ^ 2
          ≤ a_Lyap * (‖P_m (k + 1) - P_m k‖ ^ 2 + ‖P_n (k + 1) - P_n k‖ ^ 2 +
              ‖(W (k + 1)).1 - (W k).1‖ ^ 2 + ‖(W_prev (k + 1)).1 - (W_prev k).1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm4 ha_pos.le
        _ ≤ _ := by
            nlinarith only [ha1, ha2, ha3, sq_nonneg ‖P_m (k + 1) - P_m k‖,
              sq_nonneg ‖P_n (k + 1) - P_n k‖, sq_nonneg ‖(W (k + 1)).1 - (W k).1‖,
              sq_nonneg ‖(W_prev (k + 1)).1 - (W_prev k).1‖]
    dsimp only [y]
    rw [hW_prev_eq, hW_cur_eq]
    rw [hw_sq_diff] at hW_hat_le
    linarith only [hm_d, hn_d, hw_min, hW_hat_le, hW_next_ge, hW_drop_nn, ha_sum]
  let M_mat := Real.sqrt M
  let C_cross := β * matOpNorm A * (matOpNorm A * (M_mat * M_mat) + ‖b‖) +
    β * matOpNorm A ^ 2 * (M_mat * M_mat)
  let c_sub := τ_P + (C_cross + τ_P) + (4 * M_mat + 4 * c_Lyap + L_max) + L_max * w_max + 1
  have hc_sub_pos : 0 < c_sub := by
    have hA0 : 0 ≤ matOpNorm A := matOpNorm_nonneg A
    dsimp only [c_sub, C_cross, M_mat]; positivity
  have hsubg : ∀ k : ℕ, 1 ≤ k → ∃ ξ ∈ VariationalAnalysis.limitingSubdiff
      (cappedL1AugCompositeObj γ c_Lyap A b β) (y (k + 1)),
      ‖ξ‖ ≤ c_sub * (‖y (k + 1) - y k‖ + ‖y k - y (k - 1)‖) := fun k _ ↦ by
    have hk := hstep k
    have hLW_pos : 0 < L_W k := hL_min.trans_le hk.2.2.1.1
    let X' := (P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)
    let G' := X' - (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ)
    let W_hat := (W k).1 + w_W k • ((W k).1 - (W_prev k).1)
    have hX'_her : X'.IsHermitian := by
      have h1 : ((P_m (k + 1))ᵀ * P_m (k + 1)).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using
          posSemidef_conjTranspose_mul_self (P_m (k + 1))
      have h2 : ((P_n (k + 1))ᵀ * P_n (k + 1)).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using
          posSemidef_conjTranspose_mul_self (P_n (k + 1))
      exact (h1.add h2).isHermitian
    have hG'_her : G'.IsHermitian := hX'_her.sub (isHermitian_smul_real_pc isHermitian_one)
    have hWh : W_hat.IsHermitian :=
      (W k).2.isHermitian.add (isHermitian_smul_real_pc ((W k).2.isHermitian.sub
        (W_prev k).2.isHermitian))
    have harg : W_hat + (1 / L_W k) • ((1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ) - X') =
        W_hat - (1 / L_W k) • G' := by
      ext i j; simp [G']; ring
    let vW := -(L_W k • ((W (k + 1)).1 - W_hat) + G')
    have hvW_norm : ∀ U : Matrix (Fin r) (Fin r) ℝ, IsBoxPSD γ U →
        ⟪vW, U - (W (k + 1)).1⟫_ℝ ≤ 0 := fun U hU ↦ by
      have hvar := (projBoxPSD_isMinOn_proxLinear hγ.le hLW_pos hWh hG'_her hU).2.1
      rw [← harg, ← hk.2.2.2.2.2] at hvar
      dsimp only [vW]
      rw [inner_neg_left]
      linarith
    obtain ⟨ξ, hξ_mem, hξ_norm⟩ := exists_limitingSubdiff_cappedL1AugCompositeObj_bound hγ A b β
      (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)) (W_prev (k + 1)) (hbox_W (k + 1)) hvW_norm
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
    have hgm_tri : ‖gradPm A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1‖ ≤
        τ_P * ‖P_m (k + 1) - P_m k‖ + C_cross * ‖P_n (k + 1) - P_n k‖ +
          (2 * M_mat) * ‖(W (k + 1)).1 - (W k).1‖ := by
      have htri := norm_add_le
        (gradPm A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1 -
          gradPm A b β (P_m (k + 1)) (P_n k) (W k).1)
        (gradPm A b β (P_m (k + 1)) (P_n k) (W k).1)
      rw [sub_add_cancel] at htri
      linarith only [htri, hlip_m, hgm0]
    have hgn_tri : ‖gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1‖ ≤
        τ_P * ‖P_n (k + 1) - P_n k‖ + (2 * M_mat) * ‖(W (k + 1)).1 - (W k).1‖ := by
      have htri := norm_add_le
        (gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1 -
          gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W k).1)
        (gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W k).1)
      rw [sub_add_cancel] at htri
      linarith only [htri, hlip_n, hgn0]
    have hgw_eq : G' + (2 * c_Lyap) • ((W (k + 1)).1 - (W_prev (k + 1)).1) + vW =
        (2 * c_Lyap - L_W k) • ((W (k + 1)).1 - (W k).1) +
          (L_W k * w_W k) • ((W_prev (k + 1)).1 - (W_prev k).1) := by
      ext i j; simp [vW, W_hat, hk.2.2.2.2.1]; ring
    have hgw_bound : ‖G' + (2 * c_Lyap) • ((W (k + 1)).1 - (W_prev (k + 1)).1) + vW‖ ≤
        (2 * c_Lyap + L_max) * ‖(W (k + 1)).1 - (W k).1‖ +
          (L_max * w_max) * ‖(W_prev (k + 1)).1 - (W_prev k).1‖ := by
      rw [hgw_eq]
      have h1 : ‖(2 * c_Lyap - L_W k) • ((W (k + 1)).1 - (W k).1)‖ ≤
          (2 * c_Lyap + L_max) * ‖(W (k + 1)).1 - (W k).1‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |2 * c_Lyap - L_W k| ≤ 2 * c_Lyap + L_max :=
          (abs_sub _ _).trans (by
            rw [abs_of_pos (by positivity), abs_of_pos hLW_pos]
            linarith only [hk.2.2.1.2])
        exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      have h2 : ‖(L_W k * w_W k) • ((W_prev (k + 1)).1 - (W_prev k).1)‖ ≤
          (L_max * w_max) * ‖(W_prev (k + 1)).1 - (W_prev k).1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hLW_pos.le hk.2.2.2.1.1)]
        have hmul : L_W k * w_W k ≤ L_max * w_max :=
          mul_le_mul hk.2.2.1.2 hk.2.2.2.1.2 hk.2.2.2.1.1 hL_max.le
        exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hgp_bound : ‖(2 * c_Lyap) • ((W (k + 1)).1 - (W_prev (k + 1)).1)‖ =
        (2 * c_Lyap) * ‖(W (k + 1)).1 - (W k).1‖ := by
      rw [hk.2.2.2.2.1, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hstep_m : ‖P_m (k + 1) - P_m k‖ ≤ ‖y (k + 1) - y k‖ := norm_fst_le (y (k + 1) - y k)
    have hstep_n : ‖P_n (k + 1) - P_n k‖ ≤ ‖y (k + 1) - y k‖ :=
      (norm_fst_le _).trans (norm_snd_le (y (k + 1) - y k))
    have hstep_w : ‖(W (k + 1)).1 - (W k).1‖ ≤ ‖y (k + 1) - y k‖ :=
      (norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le (y (k + 1) - y k)))
    have hstep_wp : ‖(W_prev (k + 1)).1 - (W_prev k).1‖ ≤ ‖y (k + 1) - y k‖ :=
      (norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le (y (k + 1) - y k)))
    have hA0 : 0 ≤ matOpNorm A := matOpNorm_nonneg A
    have hC0 : 0 ≤ C_cross := by dsimp only [C_cross, M_mat]; positivity
    have hM0' : 0 ≤ M_mat := Real.sqrt_nonneg M
    have hbound_ξ : ‖ξ‖ ≤ c_sub * ‖y (k + 1) - y k‖ := by
      dsimp only [X', G'] at hξ_norm hgw_bound
      calc ‖ξ‖ ≤ ‖gradPm A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1‖ +
            ‖gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1‖ +
            ‖G' + (2 * c_Lyap) • ((W (k + 1)).1 - (W_prev (k + 1)).1) + vW‖ +
            ‖(2 * c_Lyap) • ((W (k + 1)).1 - (W_prev (k + 1)).1)‖ := hξ_norm
        _ ≤ τ_P * ‖P_m (k + 1) - P_m k‖ + (C_cross + τ_P) * ‖P_n (k + 1) - P_n k‖ +
              (4 * M_mat + 4 * c_Lyap + L_max) * ‖(W (k + 1)).1 - (W k).1‖ +
              (L_max * w_max) * ‖(W_prev (k + 1)).1 - (W_prev k).1‖ := by
            linarith only [hgm_tri, hgn_tri, hgw_bound, hgp_bound]
        _ ≤ τ_P * ‖y (k + 1) - y k‖ + (C_cross + τ_P) * ‖y (k + 1) - y k‖ +
              (4 * M_mat + 4 * c_Lyap + L_max) * ‖y (k + 1) - y k‖ +
              (L_max * w_max) * ‖y (k + 1) - y k‖ := by
            gcongr
        _ ≤ c_sub * ‖y (k + 1) - y k‖ := by
            dsimp only [c_sub]; linarith only [norm_nonneg (y (k + 1) - y k)]
    refine ⟨ξ, hξ_mem, hbound_ξ.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hc_sub_pos.le
  have hy_bound : ∀ k : ℕ, ‖y k‖ ^ 2 ≤ max M (r * γ ^ 2) := fun k ↦ by
    have h1 : ‖y k‖ = max ‖P_m k‖ (max ‖P_n k‖ (max ‖(W k).1‖ ‖(W_prev k).1‖)) := rfl
    rw [h1]
    have hpm : ‖P_m k‖ ^ 2 ≤ M := (le_add_of_nonneg_right (sq_nonneg _)).trans (hbound k)
    have hpn : ‖P_n k‖ ^ 2 ≤ M := (le_add_of_nonneg_left (sq_nonneg _)).trans (hbound k)
    have hw_norm (U : Matrix (Fin r) (Fin r) ℝ) (hU : IsBoxPSD γ U) : ‖U‖ ^ 2 ≤ r * γ ^ 2 := by
      have h := norm_le_of_hasEigenvaluesIn_Icc (isBoxPSD_iff_hasEigenvaluesIn_Icc.mp hU)
      rw [abs_zero, abs_of_pos hγ, max_eq_right hγ.le] at h
      calc ‖U‖ ^ 2 ≤ (Real.sqrt r * γ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = r * γ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    have hpw := hw_norm (W k).1 (hbox_both k).1
    have hpp := hw_norm (W_prev k).1 (hbox_both k).2
    rcases max_choice ‖P_m k‖ (max ‖P_n k‖ (max ‖(W k).1‖ ‖(W_prev k).1‖)) with ha | ha <;>
        rw [ha]
    · exact hpm.trans (le_max_left _ _)
    · rcases max_choice ‖P_n k‖ (max ‖(W k).1‖ ‖(W_prev k).1‖) with hb | hb <;> rw [hb]
      · exact hpn.trans (le_max_left _ _)
      · rcases max_choice ‖(W k).1‖ ‖(W_prev k).1‖ with hc | hc <;> rw [hc]
        · exact hpw.trans (le_max_right _ _)
        · exact hpp.trans (le_max_right _ _)
  exact ⟨a_Lyap, c_sub, hc_Lyap_pos, ha_pos, hc_sub_pos,
    Optimization.isKLDescentSeq_iff.mpr ⟨ha_pos, hc_sub_pos, hfinite, hbddBelow, hdec, hsubg⟩,
    hbox_both, hy_bound⟩

/-- **Full convergence theorem for the extrapolated capped-$\ell_1$ proximal scheme**
(`IsCappedL1ProxSeq`, `manuscript.tex:1155-1158, 1171-1174`):
without assuming differentiability of $\rho$, the Lyapunov objective is monotone and convergent,
step sizes vanish and are square-summable, the unaugmented objective `rectNoiseObj` converges to
the same limit $c^*$, cluster points form a nonempty compact connected set of critical points of
both `cappedL1AugCompositeObj` and `rectNoiseCompositeObj (cappedL1Reg γ)` with zero block
gradients, and any cluster point satisfying `HasLocalSubdiffKLAt` induces finite path length and
full-sequence convergence. -/
theorem cappedL1Prox_convergence {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ τ_P : ℝ} (hγ : 0 < γ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β M L_min L_max w_max : ℝ}
    (hβ : 0 ≤ β) (hM0 : 0 ≤ M)
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W W_prev : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)} {L_W w_W : ℕ → ℝ}
    (hseq : IsCappedL1ProxSeq γ τ_P A b β P_m P_n W W_prev L_W w_W L_min L_max w_max)
    (hbound : ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M) :
    let c_Lyap := (L_min + 2 * L_max * w_max ^ 2) / 4
    let y : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ) :=
      fun k ↦ (P_m k, P_n k, W k, W_prev k)
    let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun k ↦ (P_m k, P_n k, W k)
    let F_aug : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ) → ℝ :=
      fun q ↦ cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1.1 + c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2
    let F : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) → ℝ :=
      fun q ↦ rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β q.1 q.2.1 q.2.2.1
    0 < c_Lyap ∧
      Antitone (fun k ↦ F_aug (y k)) ∧
      (∃ cStar : ℝ, Tendsto (fun k ↦ F_aug (y k)) atTop (𝓝 cStar) ∧
        Tendsto (fun k ↦ F (x k)) atTop (𝓝 cStar) ∧ ∀ k, cStar ≤ F_aug (y k)) ∧
      Summable (fun k ↦ ‖y (k + 1) - y k‖ ^ 2) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      (Optimization.clusterSet y).Nonempty ∧
      IsCompact (Optimization.clusterSet y) ∧
      IsConnected (Optimization.clusterSet y) ∧
      (Optimization.clusterSet x).Nonempty ∧
      IsCompact (Optimization.clusterSet x) ∧
      IsConnected (Optimization.clusterSet x) ∧
      (∀ yStar ∈ Optimization.clusterSet y,
        yStar.2.2.2 = yStar.2.2.1 ∧
        IsBoxPSD γ yStar.2.2.1.1 ∧
        (yStar.1, yStar.2.1, yStar.2.2.1) ∈ rectNoiseBoxSet m n r γ ∧
        Tendsto (fun k ↦ F_aug (y k)) atTop (𝓝 (F (yStar.1, yStar.2.1, yStar.2.2.1))) ∧
        Tendsto (fun k ↦ F (x k)) atTop (𝓝 (F (yStar.1, yStar.2.1, yStar.2.2.1))) ∧
        (0 : _ →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (cappedL1AugCompositeObj γ c_Lyap A b β) yStar ∧
        (0 : _ →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (rectNoiseCompositeObj (cappedL1Reg γ) A b β)
            (yStar.1, yStar.2.1, yStar.2.2.1) ∧
        gradPm A b β yStar.1 yStar.2.1 yStar.2.2.1.1 = 0 ∧
        gradPn A b β yStar.1 yStar.2.1 yStar.2.2.1.1 = 0 ∧
        (VariationalAnalysis.HasLocalSubdiffKLAt
            (cappedL1AugCompositeObj γ c_Lyap A b β) yStar →
          Summable (fun k ↦ ‖y (k + 1) - y k‖) ∧
          Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
          Tendsto y atTop (𝓝 yStar) ∧
          Tendsto x atTop (𝓝 (yStar.1, yStar.2.1, yStar.2.2.1)))) := by
  dsimp only
  let c_Lyap := (L_min + 2 * L_max * w_max ^ 2) / 4
  let y : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ) :=
    fun k ↦ (P_m k, P_n k, W k, W_prev k)
  let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun k ↦ (P_m k, P_n k, W k)
  let F_aug : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ) → ℝ :=
    fun q ↦ cappedL1SmoothObj γ A b β q.1 q.2.1 q.2.2.1.1 + c_Lyap * ‖q.2.2.1 - q.2.2.2‖ ^ 2
  let F : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) → ℝ :=
    fun q ↦ rectNoiseObj (dualPenaltyScalar (cappedL1Reg γ)) A b β q.1 q.2.1 q.2.2.1
  obtain ⟨a_Lyap, c_sub, hc_Lyap_pos, _, _, hkl, hbox_both, _⟩ :=
    isKLDescentSeq_cappedL1Prox hγ A b hβ hM0 hseq hbound
  let Q := Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
    selfAdjoint (Matrix (Fin r) (Fin r) ℝ) × selfAdjoint (Matrix (Fin r) (Fin r) ℝ)
  let K_W : Set (selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) := {U | IsBoxPSD γ U.1}
  let K : Set Q := Set.univ ×ˢ Set.univ ×ˢ K_W ×ˢ Set.univ
  have hcomp_eq : ∀ k : ℕ, (cappedL1AugCompositeObj γ c_Lyap A b β (y k)).toReal = F_aug (y k) :=
    fun k ↦ by
      have hk : y k ∈ K := ⟨⟨⟩, ⟨⟩, (hbox_both k).1, ⟨⟩⟩
      rw [cappedL1AugCompositeObj_def, VariationalAnalysis.charIndicator_of_mem hk, add_zero,
        EReal.toReal_coe]
  have hanti : Antitone (fun k ↦ F_aug (y k)) := fun i j hij ↦ by
    dsimp only; rw [← hcomp_eq i, ← hcomp_eq j]
    exact hkl.antitone_obj hij
  obtain ⟨cStar, hcStar, hleStar⟩ := hkl.tendsto_obj
  have hcStar_aug : Tendsto (fun k ↦ F_aug (y k)) atTop (𝓝 cStar) :=
    hcStar.congr fun k ↦ hcomp_eq k
  have hle_aug : ∀ k : ℕ, cStar ≤ F_aug (y k) := fun k ↦ (hcomp_eq k) ▸ hleStar k
  have hW_diff_zero : Tendsto (fun k ↦ ‖W k - W_prev k‖) atTop (𝓝 0) := by
    have hstep_wp : ∀ k : ℕ, ‖W k - W_prev k‖ ≤ ‖y (k + 1) - y k‖ := fun k ↦ by
      have heq : W k - W_prev k = W_prev (k + 1) - W_prev k := by
        rw [((isCappedL1ProxSeq_iff.mp hseq).2.2.2.2.2.2.2 k).2.2.2.2.1]
      rw [heq]
      exact (norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le (y (k + 1) - y k)))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hstep_wp hkl.tendsto_norm_sub_zero
  have hF_x_lim : Tendsto (fun k ↦ F (x k)) atTop (𝓝 cStar) := by
    have hsub : Tendsto (fun k ↦ F_aug (y k) - c_Lyap * ‖W k - W_prev k‖ ^ 2) atTop
        (𝓝 (cStar - c_Lyap * (0 : ℝ) ^ 2)) :=
      hcStar_aug.sub (tendsto_const_nhds.mul (hW_diff_zero.pow 2))
    rw [zero_pow two_ne_zero, mul_zero, sub_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    dsimp only [F_aug, F, y, x]
    rw [← cappedL1_rectNoiseObj_eq hγ A b β (P_m k) (P_n k) (hbox_both k).1]
    ring
  have hx_le_y : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ ‖y (k + 1) - y k‖ := fun k ↦ by
    change max ‖P_m (k + 1) - P_m k‖ (max ‖P_n (k + 1) - P_n k‖ ‖W (k + 1) - W k‖) ≤
      max ‖P_m (k + 1) - P_m k‖ (max ‖P_n (k + 1) - P_n k‖
        (max ‖W (k + 1) - W k‖ ‖W_prev (k + 1) - W_prev k‖))
    exact max_le_max_left _ (max_le_max_left _ (le_max_left _ _))
  have hsumm_x_sq : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) :=
    hkl.summable_norm_sub_sq.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦
      pow_le_pow_left₀ (norm_nonneg _) (hx_le_y k) 2
  have hzero_x : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hx_le_y hkl.tendsto_norm_sub_zero
  have hK_W_eq : K_W = {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) |
      HasEigenvaluesIn (Icc 0 γ) U.1} := by
    ext U; exact isBoxPSD_iff_hasEigenvaluesIn_Icc
  have hK3_comp := isCompact_rectNoiseBoxProd m n r (Real.sqrt M) 0 γ
  have hK_W_comp : IsCompact K_W := by
    let SW := Metric.closedBall (0 : Matrix (Fin m) (Fin r) ℝ) (Real.sqrt M) ×ˢ
      Metric.closedBall (0 : Matrix (Fin n) (Fin r) ℝ) (Real.sqrt M) ×ˢ
      {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | HasEigenvaluesIn (Icc 0 γ) U.1}
    have h0m : (0 : Matrix (Fin m) (Fin r) ℝ) ∈
        Metric.closedBall (0 : Matrix (Fin m) (Fin r) ℝ) (Real.sqrt M) := by
      rw [Metric.mem_closedBall, dist_self]; exact Real.sqrt_nonneg M
    have h0n : (0 : Matrix (Fin n) (Fin r) ℝ) ∈
        Metric.closedBall (0 : Matrix (Fin n) (Fin r) ℝ) (Real.sqrt M) := by
      rw [Metric.mem_closedBall, dist_self]; exact Real.sqrt_nonneg M
    have him : (fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
          selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦ q.2.2) '' SW = K_W := by
      ext U; rw [hK_W_eq]
      exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq.2.2, fun hU ↦ ⟨(0, 0, U), ⟨h0m, h0n, hU⟩, rfl⟩⟩
    rw [← him]
    exact hK3_comp.image (continuous_snd.comp continuous_snd)
  have hK4_comp : IsCompact (Metric.closedBall (0 : Matrix (Fin m) (Fin r) ℝ) (Real.sqrt M) ×ˢ
      Metric.closedBall (0 : Matrix (Fin n) (Fin r) ℝ) (Real.sqrt M) ×ˢ K_W ×ˢ K_W) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (hK_W_comp.prod hK_W_comp))
  have hx_mem : ∀ k : ℕ, x k ∈ Metric.closedBall (0 : Matrix (Fin m) (Fin r) ℝ) (Real.sqrt M) ×ˢ
      Metric.closedBall (0 : Matrix (Fin n) (Fin r) ℝ) (Real.sqrt M) ×ˢ
      {U : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | HasEigenvaluesIn (Icc 0 γ) U.1} := fun k ↦
    ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans (hbound k)),
     by
       rw [Metric.mem_closedBall, dist_zero_right]
       exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans (hbound k)),
     isBoxPSD_iff_hasEigenvaluesIn_Icc.mp (hbox_both k).1⟩
  have hy_mem_comp : ∀ k : ℕ, y k ∈
      Metric.closedBall (0 : Matrix (Fin m) (Fin r) ℝ) (Real.sqrt M) ×ˢ
        Metric.closedBall (0 : Matrix (Fin n) (Fin r) ℝ) (Real.sqrt M) ×ˢ K_W ×ˢ K_W :=
    fun k ↦ ⟨(hx_mem k).1, (hx_mem k).2.1, (hbox_both k).1, (hbox_both k).2⟩
  have hK_W_closed : IsClosed K_W := by
    rw [hK_W_eq]
    exact isClosed_hasEigenvaluesIn_Icc_selfAdjoint r 0 γ
  have hK_closed : IsClosed K :=
    isClosed_univ.prod (isClosed_univ.prod (hK_W_closed.prod isClosed_univ))
  have hF_aug_cont : Continuous F_aug := (cappedL1AugSmooth_contDiff γ c_Lyap A b β).continuous
  refine ⟨hc_Lyap_pos, hanti, ⟨cStar, hcStar_aug, hF_x_lim, hle_aug⟩,
    hkl.summable_norm_sub_sq, hsumm_x_sq, hkl.tendsto_norm_sub_zero, hzero_x,
    Optimization.clusterSet_nonempty_of_isCompact hK4_comp (Eventually.of_forall hy_mem_comp),
    Optimization.isCompact_clusterSet_of_isCompact hK4_comp (Eventually.of_forall hy_mem_comp),
    Optimization.isConnected_clusterSet_of_isCompact_of_tendsto_norm_sub_succ hK4_comp
      (Eventually.of_forall hy_mem_comp) hkl.tendsto_norm_sub_zero,
    Optimization.clusterSet_nonempty_of_isCompact hK3_comp (Eventually.of_forall hx_mem),
    Optimization.isCompact_clusterSet_of_isCompact hK3_comp (Eventually.of_forall hx_mem),
    Optimization.isConnected_clusterSet_of_isCompact_of_tendsto_norm_sub_succ hK3_comp
      (Eventually.of_forall hx_mem) hzero_x,
    fun yStar hyStar ↦ ?_⟩
  have hW_eq_star : yStar.2.2.2 = yStar.2.2.1 := by
    let d : Q → ℝ := fun q ↦ ‖q.2.2.1 - q.2.2.2‖
    have hcont_diff : Continuous d :=
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).norm
    have hmap : MapClusterPt (d yStar) atTop (d ∘ y) :=
      (Optimization.mem_clusterSet_iff.mp hyStar).tendsto_comp hcont_diff.continuousAt
    obtain ⟨ns, hns, hdiff_lim⟩ := Filter.subseq_tendsto_of_neBot hmap.neBot
    have hnorm0 : d yStar = 0 :=
      tendsto_nhds_unique hdiff_lim (hW_diff_zero.comp hns.tendsto_atTop)
    dsimp only [d] at hnorm0
    rw [norm_eq_zero, sub_eq_zero] at hnorm0
    exact hnorm0.symm
  have hobj_eq : cappedL1AugCompositeObj γ c_Lyap A b β =
      fun u : Q ↦ (F_aug u : EReal) + VariationalAnalysis.charIndicator K u := by
    funext u; rw [cappedL1AugCompositeObj_def]
  have hkl' : Optimization.IsKLDescentSeq
      (fun u : Q ↦ (F_aug u : EReal) + VariationalAnalysis.charIndicator K u) y a_Lyap c_sub :=
    hobj_eq ▸ hkl
  have hobj_star := hkl'.zero_mem_limitingSubdiff_of_mem_clusterSet_charIndicator
    hK_closed hF_aug_cont.continuousOn hyStar
  have hzero_aug : (0 : Q →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (cappedL1AugCompositeObj γ c_Lyap A b β) yStar :=
    hobj_eq.symm ▸ hobj_star.2.2
  have hzero_aug' : (0 : Q →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (cappedL1AugCompositeObj γ c_Lyap A b β)
        (yStar.1, yStar.2.1, yStar.2.2.1, yStar.2.2.1) := by
    have heq : yStar = (yStar.1, yStar.2.1, yStar.2.2.1, yStar.2.2.1) :=
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hW_eq_star))
    rwa [← heq]
  obtain ⟨hW_star, hcomp3, hgm, hgn⟩ := eq_zero_blocks_and_limitingSubdiff_of_aug hγ A b β
    yStar.1 yStar.2.1 yStar.2.2.1 hzero_aug'
  have hF_star_eq : F (yStar.1, yStar.2.1, yStar.2.2.1) = F_aug yStar := by
    dsimp only [F, F_aug]
    rw [cappedL1_rectNoiseObj_eq hγ A b β yStar.1 yStar.2.1 hW_star, hW_eq_star, sub_self,
      norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  have hlim_aug : Tendsto (fun k ↦ F_aug (y k)) atTop
      (𝓝 (F (yStar.1, yStar.2.1, yStar.2.2.1))) := by
    rw [hF_star_eq]
    exact hobj_star.2.1.congr fun k ↦ by
      rw [VariationalAnalysis.charIndicator_of_mem (⟨⟨⟩, ⟨⟩, (hbox_both k).1, ⟨⟩⟩ : y k ∈ K),
        add_zero, EReal.toReal_coe]
  have hcEq : cStar = F (yStar.1, yStar.2.1, yStar.2.2.1) :=
    tendsto_nhds_unique hcStar_aug hlim_aug
  have hlim_x_F : Tendsto (fun k ↦ F (x k)) atTop (𝓝 (F (yStar.1, yStar.2.1, yStar.2.2.1))) :=
    hcEq ▸ hF_x_lim
  refine ⟨hW_eq_star, hW_star, mem_rectNoiseBoxSet_iff.mpr hW_star, hlim_aug, hlim_x_F,
    hzero_aug, hcomp3, hgm, hgn, fun hkl_at ↦ ?_⟩
  have hlim_val : Tendsto (fun k ↦ (cappedL1AugCompositeObj γ c_Lyap A b β (y k)).toReal) atTop
      (𝓝 (cappedL1AugCompositeObj γ c_Lyap A b β yStar).toReal) := by
    have hys : yStar ∈ K := hobj_star.1
    rw [cappedL1AugCompositeObj_def, VariationalAnalysis.charIndicator_of_mem hys, add_zero,
      EReal.toReal_coe]
    exact (hF_star_eq ▸ hlim_aug).congr fun k ↦ (hcomp_eq k).symm
  have hcQ : CompleteSpace Q :=
    @prod_completeSpace' _ _ _ _ (FiniteDimensional.completeSpace ℝ (Matrix (Fin m) (Fin r) ℝ))
      (@prod_completeSpace' _ _ _ _ (FiniteDimensional.completeSpace ℝ (Matrix (Fin n) (Fin r) ℝ))
        (@prod_completeSpace' _ _ _ _ (completeSpace_selfAdjoint_mat r)
          (completeSpace_selfAdjoint_mat r)))
  obtain ⟨hsumm_y, hlim_y, _⟩ :=
    @Optimization.IsKLDescentSeq.summable_and_tendsto_of_hasLocalSubdiffKLAt _ _ _ hcQ _ _ _ _
      yStar hkl hyStar hlim_val hkl_at
  have hsumm_x : Summable (fun k ↦ ‖x (k + 1) - x k‖) :=
    hsumm_y.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hx_le_y
  have hlim_x : Tendsto x atTop (𝓝 (yStar.1, yStar.2.1, yStar.2.2.1)) :=
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).tendsto yStar |>.comp hlim_y
  exact ⟨hsumm_y, hsumm_x, hlim_y, hlim_x⟩

end Papers.arxiv_2006_07702
