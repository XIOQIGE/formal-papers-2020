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
public import Papers.arxiv_2006_07702.SpectralWUpdate
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Kurdyka--Łojasiewicz Convergence of `GenAltMin` and `GenASD`

Full-sequence Kurdyka--Łojasiewicz (`KL`) convergence of `GenAltMin`
(`\label{Agorthim:NoiseAltMin}`) and `GenASD` (`\label{alg:GenASD}`), and automatic coercive
iterate boundedness for `arXiv:2006.07702`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_07702.IsGenAltMinSeq`, `Papers.arxiv_2006_07702.isGenAltMinSeq_def`,
  `Papers.arxiv_2006_07702.isGenAltMinSeq_iff`,
  `Papers.arxiv_2006_07702.isKLDescentSeq_genAltMin`,
  `Papers.arxiv_2006_07702.genAltMin_convergence`,
  `Papers.arxiv_2006_07702.genAltMin_coercive_bounds`: KL descent, cluster-set stationarity,
  full-sequence convergence, and coercive-regularizer bounds for `GenAltMin`.
* `Papers.arxiv_2006_07702.IsGenASDSeq`, `Papers.arxiv_2006_07702.isGenASDSeq_def`,
  `Papers.arxiv_2006_07702.isGenASDSeq_iff`,
  `Papers.arxiv_2006_07702.isKLDescentSeq_genASD`,
  `Papers.arxiv_2006_07702.genASD_convergence`,
  `Papers.arxiv_2006_07702.genASD_coercive_bounds`: KL descent, cluster-set stationarity,
  full-sequence convergence, and coercive-regularizer bounds for `GenASD`.

## Source correspondence

* Sections 3.1--3.3 (`manuscript.tex:983-1033, 1104-1169`, `\label{Agorthim:NoiseAltMin}`,
  `\label{alg:GenASD}`).
-/

public section

namespace Papers.arxiv_2006_07702

open Filter Matrix Optimization Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Norm, Subdifferential, and Shared Cluster-Set Helpers -/

private lemma frob_norm_sq_trace {a b : Type*} [Fintype a] [Fintype b]
    (H : Matrix a b ℝ) : ‖H‖ ^ 2 = (Hᵀ * H).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

private lemma prod_norm_sq_le {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [NormedAddCommGroup E₃] (x₁ : E₁) (x₂ : E₂) (x₃ : E₃) :
    ‖(x₁, x₂, x₃)‖ ^ 2 ≤ ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 := by
  have h1 : ‖(x₁, x₂, x₃)‖ = max ‖x₁‖ (max ‖x₂‖ ‖x₃‖) := rfl
  rw [h1]
  rcases max_choice ‖x₁‖ (max ‖x₂‖ ‖x₃‖) with h | h <;> rw [h]
  · linarith [sq_nonneg ‖x₂‖, sq_nonneg ‖x₃‖]
  · rcases max_choice ‖x₂‖ ‖x₃‖ with h' | h' <;> rw [h']
    · linarith [sq_nonneg ‖x₁‖, sq_nonneg ‖x₃‖]
    · linarith [sq_nonneg ‖x₁‖, sq_nonneg ‖x₂‖]

private lemma gradPm_eq_zero_of_isMin {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    (β : ℝ) {P_m : Matrix (Fin m) (Fin r) ℝ} (P_n : Matrix (Fin n) (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : W.IsHermitian)
    (hmin : ∀ P : Matrix (Fin m) (Fin r) ℝ,
      rectNoiseObj g A b β P_m P_n W ≤ rectNoiseObj g A b β P P_n W) :
    gradPm A b β P_m P_n W = 0 := by
  have hloc : IsLocalMin (fun P ↦ rectNoiseObj g A b β P P_n W) P_m :=
    Filter.Eventually.of_forall hmin
  have h0 := IsLocalMin.hasFDerivAt_eq_zero hloc (hasFDerivAt_rectNoiseObj_left g A b β P_m P_n hW)
  have h := congrArg norm h0
  rw [norm_innerMatCLM, norm_zero, norm_eq_zero] at h
  exact h

private lemma gradPn_eq_zero_of_isMin {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    (β : ℝ) (P_m : Matrix (Fin m) (Fin r) ℝ) {P_n : Matrix (Fin n) (Fin r) ℝ}
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : W.IsHermitian)
    (hmin : ∀ P : Matrix (Fin n) (Fin r) ℝ,
      rectNoiseObj g A b β P_m P_n W ≤ rectNoiseObj g A b β P_m P W) :
    gradPn A b β P_m P_n W = 0 := by
  have hloc : IsLocalMin (fun P ↦ rectNoiseObj g A b β P_m P W) P_n :=
    Filter.Eventually.of_forall hmin
  have h0 := IsLocalMin.hasFDerivAt_eq_zero hloc (hasFDerivAt_rectNoiseObj_right g A b β P_m P_n hW)
  have h := congrArg norm h0
  rw [norm_innerMatCLM, norm_zero, norm_eq_zero] at h
  exact h

private lemma norm_sq_bound_of_wUpdate_eig {m n r : ℕ} {M w_min : ℝ} {ρ : ℝ → ℝ}
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hW_eig : ∀ k : ℕ, HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W k).1)
    (hbound : ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M) :
    ∀ k : ℕ, ‖(P_m k, P_n k, W k)‖ ^ 2 ≤ max M (r * (max |w_min| |regKappa ρ|) ^ 2) := by
  intro k
  have h1 : ‖(P_m k, P_n k, W k)‖ = max ‖P_m k‖ (max ‖P_n k‖ ‖(W k).1‖) := rfl
  rw [h1]
  have hpm : ‖P_m k‖ ^ 2 ≤ M := (le_add_of_nonneg_right (sq_nonneg _)).trans (hbound k)
  have hpn : ‖P_n k‖ ^ 2 ≤ M := (le_add_of_nonneg_left (sq_nonneg _)).trans (hbound k)
  have hpw : ‖(W k).1‖ ^ 2 ≤ r * (max |w_min| |regKappa ρ|) ^ 2 := by
    calc ‖(W k).1‖ ^ 2 ≤ (Real.sqrt r * max |w_min| |regKappa ρ|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_hasEigenvaluesIn_Icc (hW_eig k)) 2
      _ = r * (max |w_min| |regKappa ρ|) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  rcases max_choice ‖P_m k‖ (max ‖P_n k‖ ‖(W k).1‖) with h | h <;> rw [h]
  · exact hpm.trans (le_max_left _ _)
  · rcases max_choice ‖P_n k‖ ‖(W k).1‖ with h' | h' <;> rw [h']
    · exact hpn.trans (le_max_left _ _)
    · exact hpw.trans (le_max_right _ _)

private lemma min_eig_gt_regBeta_of_hasEigenvaluesIn {r : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) (hstrict : IsStrictConcaveRegularizer ρ)
    {W0 : Matrix (Fin r) (Fin r) ℝ} (hW0 : HasEigenvaluesIn (regInvSlopeDom ρ) W0) :
    ∃ d0 : ℝ, regBeta ρ < d0 ∧ HasEigenvaluesIn (Ici d0) W0 := by
  obtain ⟨hdom_eq, _, _⟩ := isOpen_regInvSlopeDom_of_strict hρ hstrict
  rcases hasEigenvaluesIn_iff.mp hW0 with ⟨hW0h, hW0_dom⟩
  by_cases hr0 : r = 0
  · refine ⟨regBeta ρ + 1, lt_add_one _, hasEigenvaluesIn_iff.mpr ⟨hW0h, fun i ↦ ?_⟩⟩
    rw [Fintype.card_fin] at i
    exact absurd i.isLt (by omega)
  · have : Nonempty (Fin (Fintype.card (Fin r))) := ⟨⟨0, by simp [Nat.pos_of_ne_zero hr0]⟩⟩
    let m0 := Finset.univ.inf' Finset.univ_nonempty hW0h.eigenvalues₀
    refine ⟨m0, ?_, hasEigenvaluesIn_iff.mpr ⟨hW0h, fun i ↦
      Finset.univ.inf'_le hW0h.eigenvalues₀ (Finset.mem_univ i)⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hW0h.eigenvalues₀
    dsimp only [m0]
    rw [hi₀]
    have hm := hW0_dom i₀
    rwa [hdom_eq, mem_Ioi] at hm

private lemma wUpdate_eig_and_box_of_seq {m n r : ℕ} {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    (P_m : ℕ → Matrix (Fin m) (Fin r) ℝ) (P_n : ℕ → Matrix (Fin n) (Fin r) ℝ)
    (W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ))
    (hW_box0 : IsBoxPSD (regKappa ρ) (W 0).1)
    (hW_dom0 : HasEigenvaluesIn (regInvSlopeDom ρ) (W 0).1)
    (hW_step : ∀ k : ℕ, (W (k + 1)).1 =
      wUpdateMatrix ρ ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1))) :
    ∀ k : ℕ, IsBoxPSD (regKappa ρ) (W k).1 ∧ HasEigenvaluesIn (regInvSlopeDom ρ) (W k).1 := by
  intro k
  cases k with
  | zero => exact ⟨hW_box0, hW_dom0⟩
  | succ j =>
    have hXj : ((P_m (j + 1))ᵀ * P_m (j + 1) + (P_n (j + 1))ᵀ * P_n (j + 1)).PosSemidef := by
      have ha := posSemidef_conjTranspose_mul_self (P_m (j + 1))
      have hb := posSemidef_conjTranspose_mul_self (P_n (j + 1))
      simpa [conjTranspose_eq_transpose_of_trivial] using ha.add hb
    have hMj : 0 ≤ ‖P_m (j + 1)‖ ^ 2 + ‖P_n (j + 1)‖ ^ 2 := by positivity
    have htrj : ((P_m (j + 1))ᵀ * P_m (j + 1) + (P_n (j + 1))ᵀ * P_n (j + 1)).trace ≤
        ‖P_m (j + 1)‖ ^ 2 + ‖P_n (j + 1)‖ ^ 2 := by
      rw [trace_add, ← frob_norm_sq_trace, ← frob_norm_sq_trace]
    obtain ⟨_, hbox, heig⟩ := wUpdateMatrix_mem_spectralSuperdiff hρ hdiff hXj htrj
    have hgt := (derivWithin_pos_and_gt_regBeta_of_strict hρ hstrict hdiff hMj).2
    rw [← hW_step j] at hbox heig
    refine ⟨hbox, ?_⟩
    rcases hasEigenvaluesIn_iff.mp heig with ⟨hWh, hm⟩
    exact hasEigenvaluesIn_iff.mpr ⟨hWh, fun i ↦
      Ioi_regBeta_subset_regInvSlopeDom hρ (hgt.trans_le (hm i).1)⟩

private lemma mk_rectNoise_isKLDescentSeq {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β M w_min μ_g c : ℝ}
    (hβ : 0 ≤ β) (hw_lo : regBeta ρ < w_min)
    (hw_M : w_min ≤ derivWithin ρ (Ici 0) M) (hμ_g : 0 < μ_g) (hc_pos : 0 < c)
    (hsc_g : StrongConvexOn (Icc w_min (regKappa ρ)) μ_g (dualPenaltyScalar ρ))
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hW_step : ∀ k : ℕ, (W (k + 1)).1 =
      wUpdateMatrix ρ ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)))
    (hW0 : HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W 0).1)
    (hbound : ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M)
    (hm_dec : ∀ k : ℕ, (W k).1.PosSemidef →
      ((W k).1 - w_min • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef →
      w_min * ‖P_m (k + 1) - P_m k‖ ^ 2 ≤
        rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m k) (P_n k) (W k).1 -
          rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n k) (W k).1)
    (hn_dec : ∀ k : ℕ, (W k).1.PosSemidef →
      ((W k).1 - w_min • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef →
      w_min * ‖P_n (k + 1) - P_n k‖ ^ 2 ≤
        rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n k) (W k).1 -
          rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n (k + 1)) (W k).1)
    (hsubg_pf : (∀ k : ℕ, HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W k).1) →
      ∀ k : ℕ, 1 ≤ k → ∃ ξ ∈ VariationalAnalysis.limitingSubdiff
        (rectNoiseCompositeObj ρ A b β) (P_m (k + 1), P_n (k + 1), W (k + 1)),
        ‖ξ‖ ≤ c * (‖(P_m (k + 1), P_n (k + 1), W (k + 1)) - (P_m k, P_n k, W k)‖ +
          ‖(P_m k, P_n k, W k) - (P_m (k - 1), P_n (k - 1), W (k - 1))‖)) :
    let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun k ↦ (P_m k, P_n k, W k)
    ∃ a c' : ℝ, 0 < a ∧ 0 < c' ∧
      Optimization.IsKLDescentSeq (rectNoiseCompositeObj ρ A b β) x a c' ∧
      (∀ k : ℕ, HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W k).1) ∧
      (∀ k : ℕ, ‖x k‖ ^ 2 ≤ max M (r * (max |w_min| |regKappa ρ|) ^ 2)) := by
  dsimp only
  let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun k ↦ (P_m k, P_n k, W k)
  have hW_eig : ∀ k : ℕ, HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W k).1 := fun k ↦ by
    cases k with
    | zero => exact hW0
    | succ k =>
      have hX_psd : ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)).PosSemidef := by
        have h1 := posSemidef_conjTranspose_mul_self (P_m (k + 1))
        have h2 := posSemidef_conjTranspose_mul_self (P_n (k + 1))
        simpa [conjTranspose_eq_transpose_of_trivial] using h1.add h2
      have hX_tr : ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)).trace ≤ M := by
        rw [trace_add, ← frob_norm_sq_trace, ← frob_norm_sq_trace]; exact hbound (k + 1)
      have heig := (wUpdateMatrix_mem_spectralSuperdiff hρ hdiff hX_psd hX_tr).2.2
      rw [← hW_step k] at heig
      rcases hasEigenvaluesIn_iff.mp heig with ⟨hWh, hm⟩
      exact hasEigenvaluesIn_iff.mpr ⟨hWh, fun i ↦ ⟨hw_M.trans (hm i).1, (hm i).2⟩⟩
  have hw_pos : 0 < w_min := (regBeta_nonneg hρ).trans_lt hw_lo
  have hbox_k : ∀ k : ℕ, x k ∈ rectNoiseBoxSet m n r (regKappa ρ) := fun k ↦ by
    rw [mem_rectNoiseBoxSet_iff, isBoxPSD_iff_hasEigenvaluesIn_Icc]
    rcases hasEigenvaluesIn_iff.mp (hW_eig k) with ⟨hWh, hm⟩
    exact hasEigenvaluesIn_iff.mpr ⟨hWh, fun i ↦ ⟨hw_pos.le.trans (hm i).1, (hm i).2⟩⟩
  have hfinite : ∀ k : ℕ, rectNoiseCompositeObj ρ A b β (x k) ≠ ⊥ ∧
      rectNoiseCompositeObj ρ A b β (x k) ≠ ⊤ := fun k ↦ by
    rw [rectNoiseCompositeObj_def, VariationalAnalysis.charIndicator_of_mem (hbox_k k), add_zero]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hbddBelow : BddBelow (Set.range fun k ↦ (rectNoiseCompositeObj ρ A b β (x k)).toReal) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [rectNoiseCompositeObj_def, VariationalAnalysis.charIndicator_of_mem (hbox_k k), add_zero,
      EReal.toReal_coe]
    exact (mul_nonneg hw_pos.le (by positivity)).trans
      (rectNoiseObj_ge_norm_sq hρ A b hβ hw_lo (P_m k) (P_n k) (hW_eig k))
  let a := min w_min (μ_g / 2)
  have ha_pos : 0 < a := lt_min hw_pos (half_pos hμ_g)
  have hdec : ∀ k : ℕ, a * ‖x (k + 1) - x k‖ ^ 2 ≤
      (rectNoiseCompositeObj ρ A b β (x k)).toReal -
        (rectNoiseCompositeObj ρ A b β (x (k + 1))).toReal := fun k ↦ by
    rw [rectNoiseCompositeObj_def, VariationalAnalysis.charIndicator_of_mem (hbox_k k), add_zero,
      EReal.toReal_coe, rectNoiseCompositeObj_def,
      VariationalAnalysis.charIndicator_of_mem (hbox_k (k + 1)), add_zero, EReal.toReal_coe]
    rcases hasEigenvaluesIn_Icc_iff_posSemidef.mp (hW_eig k) with ⟨hw_psd, _⟩
    have hw_k_psd : (W k).1.PosSemidef :=
      (isBoxPSD_iff.mp (mem_rectNoiseBoxSet_iff.mp (hbox_k k))).1
    have hm_d := hm_dec k hw_k_psd hw_psd
    have hn_d := hn_dec k hw_k_psd hw_psd
    have hw_dec := (wUpdateMatrix_isMinOn (β := β) A b hρ hstrict hdiff (hbound (k + 1)) hw_lo
      hw_M hμ_g hsc_g (W k) (hW_eig k)).2.2.2.2.2
    rw [← hW_step k] at hw_dec
    have ha_sum : a * ‖x (k + 1) - x k‖ ^ 2 ≤
        w_min * ‖P_m (k + 1) - P_m k‖ ^ 2 + w_min * ‖P_n (k + 1) - P_n k‖ ^ 2 +
          (μ_g / 2) * ‖(W (k + 1)).1 - (W k).1‖ ^ 2 := by
      have hnorm := prod_norm_sq_le (P_m (k + 1) - P_m k) (P_n (k + 1) - P_n k) (W (k + 1) - W k)
      have hW_norm : ‖W (k + 1) - W k‖ = ‖(W (k + 1)).1 - (W k).1‖ := rfl
      rw [hW_norm] at hnorm
      calc a * ‖x (k + 1) - x k‖ ^ 2
          ≤ a * (‖P_m (k + 1) - P_m k‖ ^ 2 + ‖P_n (k + 1) - P_n k‖ ^ 2 +
              ‖(W (k + 1)).1 - (W k).1‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm ha_pos.le
        _ ≤ w_min * ‖P_m (k + 1) - P_m k‖ ^ 2 + w_min * ‖P_n (k + 1) - P_n k‖ ^ 2 +
              (μ_g / 2) * ‖(W (k + 1)).1 - (W k).1‖ ^ 2 := by
            nlinarith [min_le_left w_min (μ_g / 2), min_le_right w_min (μ_g / 2),
              sq_nonneg ‖P_m (k + 1) - P_m k‖, sq_nonneg ‖P_n (k + 1) - P_n k‖,
              sq_nonneg ‖(W (k + 1)).1 - (W k).1‖]
    dsimp only [x]
    linarith
  exact ⟨a, c, ha_pos, hc_pos,
    Optimization.isKLDescentSeq_iff.mpr ⟨ha_pos, hc_pos, hfinite, hbddBelow, hdec,
      hsubg_pf hW_eig⟩,
    hW_eig, norm_sq_bound_of_wUpdate_eig hW_eig hbound⟩

private lemma subseq_tendsto_of_mem_clusterSet {X : Type*} [NormedAddCommGroup X] {x : ℕ → X}
    {q : X} (hq : q ∈ Optimization.clusterSet x) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (x ∘ ns) atTop (𝓝 q) :=
  subseq_tendsto_of_neBot (mem_clusterSet_iff.mp hq)

private lemma prod_completeSpace {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    [CompleteSpace X] [CompleteSpace Y] : CompleteSpace (X × Y) :=
  inferInstance

private lemma rectNoiseCompositeObj_toReal_eq {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    {β w_min : ℝ} (hw_pos : 0 < w_min) {P_m : Matrix (Fin m) (Fin r) ℝ}
    {P_n : Matrix (Fin n) (Fin r) ℝ} {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hW_eig : HasEigenvaluesIn (Icc w_min (regKappa ρ)) W.1) :
    (rectNoiseCompositeObj ρ A b β (P_m, P_n, W)).toReal =
      rectNoiseObj (dualPenaltyScalar ρ) A b β P_m P_n W.1 := by
  have hk : (P_m, P_n, W) ∈ rectNoiseBoxSet m n r (regKappa ρ) := by
    rw [mem_rectNoiseBoxSet_iff, isBoxPSD_iff_hasEigenvaluesIn_Icc]
    rcases hasEigenvaluesIn_iff.mp hW_eig with ⟨hWh, hm⟩
    exact hasEigenvaluesIn_iff.mpr ⟨hWh, fun i ↦ ⟨hw_pos.le.trans (hm i).1, (hm i).2⟩⟩
  rw [rectNoiseCompositeObj_def, VariationalAnalysis.charIndicator_of_mem hk, add_zero,
    EReal.toReal_coe]

private lemma kl_traj_convergence_of_isKLDescentSeq {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    {β w_min a c : ℝ} (hw_pos : 0 < w_min) {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ}
    {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ} {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hkl : Optimization.IsKLDescentSeq (rectNoiseCompositeObj ρ A b β)
      (fun k ↦ (P_m k, P_n k, W k)) a c)
    (hW_eig : ∀ k : ℕ, HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W k).1) :
    let x := fun k ↦ (P_m k, P_n k, W k)
    let F := fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
      rectNoiseObj (dualPenaltyScalar ρ) A b β q.1 q.2.1 q.2.2.1
    Antitone (fun k ↦ F (x k)) ∧
      (∃ cStar : ℝ, Tendsto (fun k ↦ F (x k)) atTop (𝓝 cStar) ∧ ∀ k, cStar ≤ F (x k)) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  dsimp only
  have hcomp_eq : ∀ k : ℕ, (rectNoiseCompositeObj ρ A b β (P_m k, P_n k, W k)).toReal =
      rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m k) (P_n k) (W k).1 :=
    fun k ↦ rectNoiseCompositeObj_toReal_eq A b hw_pos (hW_eig k)
  obtain ⟨cStar, hc, hle⟩ := hkl.tendsto_obj
  exact ⟨fun i j hij ↦ by dsimp only; rw [← hcomp_eq i, ← hcomp_eq j]; exact hkl.antitone_obj hij,
    ⟨cStar, hc.congr fun k ↦ hcomp_eq k, fun k ↦ (hcomp_eq k) ▸ hle k⟩,
    hkl.summable_norm_sub_sq, hkl.tendsto_norm_sub_zero⟩

private lemma kl_cluster_topo_of_isKLDescentSeq {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    {β M w_min a c : ℝ} {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ}
    {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ} {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hkl : Optimization.IsKLDescentSeq (rectNoiseCompositeObj ρ A b β)
      (fun k ↦ (P_m k, P_n k, W k)) a c)
    (hW_eig : ∀ k : ℕ, HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W k).1)
    (hbound : ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M) :
    let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun k ↦ (P_m k, P_n k, W k)
    (Optimization.clusterSet x).Nonempty ∧ IsCompact (Optimization.clusterSet x) ∧
      IsConnected (Optimization.clusterSet x) := by
  have hK_comp := isCompact_rectNoiseBoxProd m n r (Real.sqrt M) w_min (regKappa ρ)
  have hx_mem : ∀ k : ℕ, (P_m k, P_n k, W k) ∈
      Metric.closedBall (0 : Matrix (Fin m) (Fin r) ℝ) (Real.sqrt M) ×ˢ
        Metric.closedBall (0 : Matrix (Fin n) (Fin r) ℝ) (Real.sqrt M) ×ˢ
        {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) |
          HasEigenvaluesIn (Icc w_min (regKappa ρ)) W.1} := fun k ↦
    ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans (hbound k)),
     by
       rw [Metric.mem_closedBall, dist_zero_right]
       exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans (hbound k)),
     hW_eig k⟩
  exact ⟨Optimization.clusterSet_nonempty_of_isCompact hK_comp (Eventually.of_forall hx_mem),
    Optimization.isCompact_clusterSet_of_isCompact hK_comp (Eventually.of_forall hx_mem),
    Optimization.isConnected_clusterSet_of_isCompact_of_tendsto_norm_sub_succ hK_comp
      (Eventually.of_forall hx_mem) hkl.tendsto_norm_sub_zero⟩

private lemma kl_cluster_point_mem_and_tendsto {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    {β w_min a c : ℝ} (hw_lo : regBeta ρ < w_min)
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hkl : Optimization.IsKLDescentSeq (rectNoiseCompositeObj ρ A b β)
      (fun k ↦ (P_m k, P_n k, W k)) a c)
    (hW_eig : ∀ k : ℕ, HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W k).1)
    {qStar : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hqStar : qStar ∈ Optimization.clusterSet (fun k ↦ (P_m k, P_n k, W k))) :
    qStar ∈ rectNoiseBoxSet m n r (regKappa ρ) ∧
      HasEigenvaluesIn (Icc w_min (regKappa ρ)) qStar.2.2.1 ∧
      HasEigenvaluesIn (regInvSlopeDom ρ) qStar.2.2.1 ∧
      Tendsto (fun k ↦ rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m k) (P_n k) (W k).1)
        atTop (𝓝 (rectNoiseObj (dualPenaltyScalar ρ) A b β qStar.1 qStar.2.1 qStar.2.2.1)) := by
  let x := fun k ↦ (P_m k, P_n k, W k)
  let F := fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
    rectNoiseObj (dualPenaltyScalar ρ) A b β q.1 q.2.1 q.2.2.1
  have hw_pos : 0 < w_min := (regBeta_nonneg hρ).trans_lt hw_lo
  let S_wmin : Set (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) :=
    Set.univ ×ˢ Set.univ ×ˢ
      {W : selfAdjoint (Matrix (Fin r) (Fin r) ℝ) | HasEigenvaluesIn (Icc w_min (regKappa ρ)) W.1}
  have hS_closed : IsClosed S_wmin :=
    isClosed_univ.prod (isClosed_univ.prod (isClosed_hasEigenvaluesIn_Icc_selfAdjoint r w_min _))
  have hq_wmin_mem : qStar ∈ S_wmin :=
    Optimization.clusterSet_subset_of_eventually_mem hS_closed
      (Eventually.of_forall fun k ↦ ⟨⟨⟩, ⟨⟩, hW_eig k⟩) hqStar
  have hq_eig : HasEigenvaluesIn (Icc w_min (regKappa ρ)) qStar.2.2.1 := hq_wmin_mem.2.2
  have hq_box : qStar ∈ rectNoiseBoxSet m n r (regKappa ρ) := by
    rw [mem_rectNoiseBoxSet_iff, isBoxPSD_iff_hasEigenvaluesIn_Icc]
    rcases hasEigenvaluesIn_iff.mp hq_eig with ⟨hWh, hm⟩
    exact hasEigenvaluesIn_iff.mpr ⟨hWh, fun i ↦ ⟨hw_pos.le.trans (hm i).1, (hm i).2⟩⟩
  have hq_dom : HasEigenvaluesIn (regInvSlopeDom ρ) qStar.2.2.1 := by
    rcases hasEigenvaluesIn_iff.mp hq_eig with ⟨hWh, hm⟩
    exact hasEigenvaluesIn_iff.mpr ⟨hWh, fun i ↦
      Ioi_regBeta_subset_regInvSlopeDom hρ (hw_lo.trans_le (hm i).1)⟩
  obtain ⟨hdom_eq, hdom_open, _⟩ := isOpen_regInvSlopeDom_of_strict hρ hstrict
  have hdom_conv : Convex ℝ (regInvSlopeDom ρ) := hdom_eq ▸ convex_Ioi (regBeta ρ)
  have hF_cont : ContinuousAt F qStar :=
    (contDiffAt_rectNoiseObj A b β hdom_open hdom_conv
      (contDiffOn_dualPenaltyScalar_of_strict hρ hstrict) hq_dom).continuousAt
  obtain ⟨ns, hns, hx_ns⟩ := subseq_tendsto_of_mem_clusterSet hqStar
  have hF_sub : Tendsto (fun j ↦ F (x (ns j))) atTop (𝓝 (F qStar)) := hF_cont.tendsto.comp hx_ns
  obtain ⟨_, ⟨cStar, hcStar, _⟩, _, _⟩ :=
    kl_traj_convergence_of_isKLDescentSeq A b hw_pos hkl hW_eig
  have hcEq : cStar = F qStar := tendsto_nhds_unique (hcStar.comp hns.tendsto_atTop) hF_sub
  exact ⟨hq_box, hq_eig, hq_dom, by dsimp only [F] at hcEq; rwa [← hcEq]⟩

private lemma kl_cluster_point_subdiff_zero {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    {β w_min a c : ℝ} (hw_pos : 0 < w_min)
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hkl : Optimization.IsKLDescentSeq (rectNoiseCompositeObj ρ A b β)
      (fun k ↦ (P_m k, P_n k, W k)) a c)
    (hW_eig : ∀ k : ℕ, HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W k).1)
    {qStar : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hqStar : qStar ∈ Optimization.clusterSet (fun k ↦ (P_m k, P_n k, W k)))
    (hq_box : qStar ∈ rectNoiseBoxSet m n r (regKappa ρ))
    (hq_dom : HasEigenvaluesIn (regInvSlopeDom ρ) qStar.2.2.1)
    (hF_full : Tendsto (fun k ↦ rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m k) (P_n k) (W k).1)
      atTop (𝓝 (rectNoiseObj (dualPenaltyScalar ρ) A b β qStar.1 qStar.2.1 qStar.2.2.1))) :
    (0 : _ →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (rectNoiseCompositeObj ρ A b β) qStar ∧
      gradPm A b β qStar.1 qStar.2.1 qStar.2.2.1 = 0 ∧
      gradPn A b β qStar.1 qStar.2.1 qStar.2.2.1 = 0 := by
  let x := fun k ↦ (P_m k, P_n k, W k)
  let F := fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
    rectNoiseObj (dualPenaltyScalar ρ) A b β q.1 q.2.1 q.2.2.1
  obtain ⟨ns, hns, hx_ns⟩ := subseq_tendsto_of_mem_clusterSet hqStar
  have hphi_star : rectNoiseCompositeObj ρ A b β qStar = (F qStar : EReal) := by
    rw [rectNoiseCompositeObj_def, VariationalAnalysis.charIndicator_of_mem hq_box, add_zero]
  have hbot : rectNoiseCompositeObj ρ A b β qStar ≠ ⊥ := by
    rw [hphi_star]; exact EReal.coe_ne_bot _
  have htop : rectNoiseCompositeObj ρ A b β qStar ≠ ⊤ := by
    rw [hphi_star]; exact EReal.coe_ne_top _
  have hlim_val : Tendsto (fun k ↦ (rectNoiseCompositeObj ρ A b β (x k)).toReal) atTop
      (𝓝 (rectNoiseCompositeObj ρ A b β qStar).toReal) := by
    rw [hphi_star, EReal.toReal_coe]
    exact hF_full.congr fun k ↦ (rectNoiseCompositeObj_toReal_eq A b hw_pos (hW_eig k)).symm
  have hzero : (0 : _ →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (rectNoiseCompositeObj ρ A b β) qStar :=
    hkl.zero_mem_limitingSubdiff_of_tendsto_subseq hns hx_ns hbot htop
      (hlim_val.comp hns.tendsto_atTop)
  obtain ⟨hgm, hgn⟩ := eq_zero_gradPm_gradPn_of_zero_mem_limitingSubdiff A b β hρ hstrict hq_dom
    hzero
  exact ⟨hzero, hgm, hgn⟩

private lemma kl_cluster_point_kl {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    {β w_min a c : ℝ} (hw_pos : 0 < w_min) {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ}
    {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ} {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hkl : Optimization.IsKLDescentSeq (rectNoiseCompositeObj ρ A b β)
      (fun k ↦ (P_m k, P_n k, W k)) a c)
    (hW_eig : ∀ k : ℕ, HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W k).1)
    {qStar : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hqStar : qStar ∈ Optimization.clusterSet (fun k ↦ (P_m k, P_n k, W k)))
    (hq_box : qStar ∈ rectNoiseBoxSet m n r (regKappa ρ))
    (hF_full : Tendsto (fun k ↦ rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m k) (P_n k) (W k).1)
      atTop (𝓝 (rectNoiseObj (dualPenaltyScalar ρ) A b β qStar.1 qStar.2.1 qStar.2.2.1)))
    (hkl_at : VariationalAnalysis.HasLocalSubdiffKLAt (rectNoiseCompositeObj ρ A b β) qStar) :
    let x := fun k ↦ (P_m k, P_n k, W k)
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 qStar) := by
  let x := fun k ↦ (P_m k, P_n k, W k)
  let F := fun q : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ) ↦
    rectNoiseObj (dualPenaltyScalar ρ) A b β q.1 q.2.1 q.2.2.1
  have hphi_star : rectNoiseCompositeObj ρ A b β qStar = (F qStar : EReal) := by
    rw [rectNoiseCompositeObj_def, VariationalAnalysis.charIndicator_of_mem hq_box, add_zero]
  have hlim_val : Tendsto (fun k ↦ (rectNoiseCompositeObj ρ A b β (x k)).toReal) atTop
      (𝓝 (rectNoiseCompositeObj ρ A b β qStar).toReal) := by
    rw [hphi_star, EReal.toReal_coe]
    exact hF_full.congr fun k ↦ (rectNoiseCompositeObj_toReal_eq A b hw_pos (hW_eig k)).symm
  have hc : CompleteSpace (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
      selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) :=
    @prod_completeSpace _ _ _ _ (FiniteDimensional.completeSpace ℝ (Matrix (Fin m) (Fin r) ℝ))
      (@prod_completeSpace _ _ _ _ (FiniteDimensional.completeSpace ℝ (Matrix (Fin n) (Fin r) ℝ))
        (completeSpace_selfAdjoint_mat r))
  obtain ⟨hsumm, hlim_x, _⟩ :=
    @Optimization.IsKLDescentSeq.summable_and_tendsto_of_hasLocalSubdiffKLAt _ _ _ hc _ _ _ _ _
      hkl hqStar hlim_val hkl_at
  exact ⟨hsumm, hlim_x⟩

private lemma tendsto_atTop_params {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    (htend : Tendsto ρ atTop atTop) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    {β : ℝ} (hβ : 0 ≤ β)
    (hsc_loc : ∀ w_min : ℝ, regBeta ρ < w_min →
      ∃ μ_g : ℝ, 0 < μ_g ∧ StrongConvexOn (Icc w_min (regKappa ρ)) μ_g (dualPenaltyScalar ρ))
    (P_m : ℕ → Matrix (Fin m) (Fin r) ℝ) (P_n : ℕ → Matrix (Fin n) (Fin r) ℝ)
    (W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ))
    (hW_box0 : IsBoxPSD (regKappa ρ) (W 0).1) (hW0 : HasEigenvaluesIn (regInvSlopeDom ρ) (W 0).1)
    (hW_step : ∀ k : ℕ, (W (k + 1)).1 =
      wUpdateMatrix ρ ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)))
    (hanti_step : ∀ k : ℕ, rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n (k + 1))
        (W (k + 1)).1 ≤
      rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m k) (P_n k) (W k).1) :
    ∃ M w_min μ_g : ℝ, 0 ≤ M ∧ (∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M) ∧
      regBeta ρ < w_min ∧ w_min ≤ derivWithin ρ (Ici 0) M ∧ 0 < μ_g ∧
      StrongConvexOn (Icc w_min (regKappa ρ)) μ_g (dualPenaltyScalar ρ) ∧
      HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W 0).1 := by
  have hanti0 : ∀ k : ℕ, rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m k) (P_n k) (W k).1 ≤
      rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m 0) (P_n 0) (W 0).1 := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hanti_step k).trans ih
  obtain ⟨M, hM_nn, hbound⟩ :=
    exists_norm_sq_bound_of_tendsto_atTop hρ hdiff htend A b hβ P_m P_n W hanti0 hW_step
  obtain ⟨d0, hd0_gt, hd0_eig⟩ := min_eig_gt_regBeta_of_hasEigenvaluesIn hρ hstrict hW0
  let w_min := min d0 (derivWithin ρ (Ici 0) M)
  have hw_lo : regBeta ρ < w_min :=
    lt_min hd0_gt (derivWithin_pos_and_gt_regBeta_of_strict hρ hstrict hdiff hM_nn).2
  have hw_M : w_min ≤ derivWithin ρ (Ici 0) M := min_le_right _ _
  obtain ⟨μ_g, hμ_g, hsc_g⟩ := hsc_loc w_min hw_lo
  have hW0_icc : HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W 0).1 := by
    rcases hasEigenvaluesIn_iff.mp hd0_eig with ⟨hW0h, hlo⟩
    exact hasEigenvaluesIn_iff.mpr ⟨hW0h, fun i ↦
      ⟨(min_le_left _ _).trans (hlo i), ((isBoxPSD_iff_eigenvalues₀.mp hW_box0).2 i).2⟩⟩
  exact ⟨M, w_min, μ_g, hM_nn, hbound, hw_lo, hw_M, hμ_g, hsc_g, hW0_icc⟩

/-! ### Section 1: `GenAltMin` Convergence (`\label{Agorthim:NoiseAltMin}`) -/

/-- `GenAltMin` iterate trajectory (`\label{Agorthim:NoiseAltMin}`, `manuscript.tex:987-1033`):
exact global minimization over $P_m$ and $P_n$ followed by exact spectral $W$-update
`wUpdateMatrix`. -/
def IsGenAltMinSeq {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : ℕ → Matrix (Fin m) (Fin r) ℝ) (P_n : ℕ → Matrix (Fin n) (Fin r) ℝ)
    (W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) : Prop :=
  IsBoxPSD (regKappa ρ) (W 0).1 ∧
    ∀ k : ℕ,
      (∀ P : Matrix (Fin m) (Fin r) ℝ,
        rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n k) (W k).1 ≤
          rectNoiseObj (dualPenaltyScalar ρ) A b β P (P_n k) (W k).1) ∧
      (∀ P : Matrix (Fin n) (Fin r) ℝ,
        rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n (k + 1)) (W k).1 ≤
          rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) P (W k).1) ∧
      (W (k + 1)).1 =
        wUpdateMatrix ρ ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1))

/-- Definitional unfolding of `IsGenAltMinSeq`. -/
theorem isGenAltMinSeq_def {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : ℕ → Matrix (Fin m) (Fin r) ℝ) (P_n : ℕ → Matrix (Fin n) (Fin r) ℝ)
    (W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) :
    IsGenAltMinSeq ρ A b β P_m P_n W =
      (IsBoxPSD (regKappa ρ) (W 0).1 ∧
        ∀ k : ℕ,
          (∀ P : Matrix (Fin m) (Fin r) ℝ,
            rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n k) (W k).1 ≤
              rectNoiseObj (dualPenaltyScalar ρ) A b β P (P_n k) (W k).1) ∧
          (∀ P : Matrix (Fin n) (Fin r) ℝ,
            rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n (k + 1)) (W k).1 ≤
              rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) P (W k).1) ∧
          (W (k + 1)).1 =
            wUpdateMatrix ρ ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1))) := by
  rfl

/-- Logical equivalence for `IsGenAltMinSeq`. -/
@[simp]
theorem isGenAltMinSeq_iff {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E} {b : E} {β : ℝ}
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)} :
    IsGenAltMinSeq ρ A b β P_m P_n W ↔
      IsBoxPSD (regKappa ρ) (W 0).1 ∧
        ∀ k : ℕ,
          (∀ P : Matrix (Fin m) (Fin r) ℝ,
            rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n k) (W k).1 ≤
              rectNoiseObj (dualPenaltyScalar ρ) A b β P (P_n k) (W k).1) ∧
          (∀ P : Matrix (Fin n) (Fin r) ℝ,
            rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n (k + 1)) (W k).1 ≤
              rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) P (W k).1) ∧
          (W (k + 1)).1 =
            wUpdateMatrix ρ ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)) := by
  rfl

/-- Every bounded `GenAltMin` sequence under Assumptions 1--3 and strong convexity of $g$ is a
two-step abstract KL descent sequence (`Optimization.IsKLDescentSeq`) for `rectNoiseCompositeObj`.
-/
theorem isKLDescentSeq_genAltMin {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β M w_min μ_g : ℝ}
    (hβ : 0 ≤ β) (_hM0 : 0 ≤ M) (hw_lo : regBeta ρ < w_min)
    (hw_M : w_min ≤ derivWithin ρ (Ici 0) M) (hμ_g : 0 < μ_g)
    (hsc_g : StrongConvexOn (Icc w_min (regKappa ρ)) μ_g (dualPenaltyScalar ρ))
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hseq : IsGenAltMinSeq ρ A b β P_m P_n W)
    (hW0 : HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W 0).1)
    (hbound : ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M) :
    let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun k ↦ (P_m k, P_n k, W k)
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
      Optimization.IsKLDescentSeq (rectNoiseCompositeObj ρ A b β) x a c ∧
      (∀ k : ℕ, HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W k).1) ∧
      (∀ k : ℕ, ‖x k‖ ^ 2 ≤ max M (r * (max |w_min| |regKappa ρ|) ^ 2)) := by
  let M_mat := Real.sqrt M
  let C_m := β * matOpNorm A * (matOpNorm A * (M_mat * M_mat) + ‖b‖) +
    β * matOpNorm A ^ 2 * (M_mat * M_mat)
  let c := C_m + (2 * M_mat + 2 * M_mat) + 1
  have hc_pos : 0 < c := by
    have hA0 : 0 ≤ matOpNorm A := matOpNorm_nonneg A
    dsimp only [c, C_m, M_mat]; positivity
  refine mk_rectNoise_isKLDescentSeq hρ hstrict hdiff A b hβ hw_lo hw_M hμ_g hc_pos hsc_g
    (fun k ↦ (hseq.2 k).2.2) hW0 hbound
    (fun k _ hw_psd ↦ by
      have h := Optimization.strongConvexOn_sub_ge_half_norm_sq
        (strongConvexOn_rectNoiseObj_left (dualPenaltyScalar ρ) A b hβ (P_n k)
          (W k).2.star_eq hw_psd) (mem_univ (P_m k)) (mem_univ (P_m (k + 1)))
        fun P _ ↦ (hseq.2 k).1 P
      linarith [show (2 * w_min / 2) = w_min by ring])
    (fun k _ hw_psd ↦ by
      have h := Optimization.strongConvexOn_sub_ge_half_norm_sq
        (strongConvexOn_rectNoiseObj_right (dualPenaltyScalar ρ) A b hβ (P_m (k + 1))
          (W k).2.star_eq hw_psd) (mem_univ (P_n k)) (mem_univ (P_n (k + 1)))
        fun P _ ↦ (hseq.2 k).2.1 P
      linarith [show (2 * w_min / 2) = w_min by ring])
    fun hW_eig k _ ↦ by
      let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
          selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun j ↦ (P_m j, P_n j, W j)
      obtain ⟨ξ, hξ_mem, hξ_norm⟩ :=
        exists_mem_limitingSubdiff_rectNoiseObj_wUpdate A b β hρ hstrict hdiff
          (P_m (k + 1)) (P_n (k + 1))
      have hW_eq : (⟨wUpdateMatrix ρ ((P_m (k + 1))ᵀ * P_m (k + 1) +
          (P_n (k + 1))ᵀ * P_n (k + 1)),
          (wUpdateMatrix_isHermitian _ _).isSelfAdjoint⟩ :
            selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) = W (k + 1) :=
        Subtype.ext (hseq.2 k).2.2.symm
      rw [hW_eq] at hξ_mem
      dsimp only at hξ_norm
      rw [← (hseq.2 k).2.2] at hξ_norm
      have hm_le : ∀ j, ‖P_m j‖ ≤ M_mat := fun j ↦
        Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans (hbound j))
      have hn_le : ∀ j, ‖P_n j‖ ≤ M_mat := fun j ↦
        Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans (hbound j))
      have hw_le := norm_le_of_hasEigenvaluesIn_Icc (hW_eig (k + 1))
      have hgm0 : gradPm A b β (P_m (k + 1)) (P_n k) (W k).1 = 0 :=
        gradPm_eq_zero_of_isMin _ A b β (P_n k) (W k).2.star_eq (hseq.2 k).1
      have hgn0 : gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W k).1 = 0 :=
        gradPn_eq_zero_of_isMin _ A b β (P_m (k + 1)) (W k).2.star_eq (hseq.2 k).2.1
      have hlip_m := gradPm_lip_bound A b hβ (W' := (W k).1) (hm_le (k + 1)) (hm_le (k + 1))
        (hn_le (k + 1)) (hn_le k) hw_le
      rw [hgm0, sub_zero, sub_self, norm_zero, mul_zero, zero_add] at hlip_m
      have hlip_n := gradPn_lip_bound A b hβ (W' := (W k).1) (hm_le (k + 1)) (hm_le (k + 1))
        (hn_le (k + 1)) (hn_le (k + 1)) hw_le
      simp only [hgn0, sub_zero, sub_self, norm_zero, mul_zero, zero_add, add_zero] at hlip_n
      have hstep_n : ‖P_n (k + 1) - P_n k‖ ≤ ‖x (k + 1) - x k‖ :=
        (norm_fst_le _).trans (norm_snd_le (x (k + 1) - x k))
      have hstep_w : ‖(W (k + 1)).1 - (W k).1‖ ≤ ‖x (k + 1) - x k‖ :=
        (norm_snd_le _).trans (norm_snd_le (x (k + 1) - x k))
      have hCm0 : 0 ≤ C_m := by
        have hA0 : 0 ≤ matOpNorm A := matOpNorm_nonneg A
        dsimp only [C_m, M_mat]; positivity
      have hbound_ξ : ‖ξ‖ ≤ c * ‖x (k + 1) - x k‖ := by
        calc ‖ξ‖ ≤ ‖gradPm A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1‖ +
              ‖gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1‖ := hξ_norm
          _ ≤ C_m * ‖P_n (k + 1) - P_n k‖ + (2 * M_mat) * ‖(W (k + 1)).1 - (W k).1‖ +
                (2 * M_mat) * ‖(W (k + 1)).1 - (W k).1‖ := by linarith
          _ ≤ C_m * ‖x (k + 1) - x k‖ + (2 * M_mat) * ‖x (k + 1) - x k‖ +
                (2 * M_mat) * ‖x (k + 1) - x k‖ := by gcongr
          _ ≤ c * ‖x (k + 1) - x k‖ := by dsimp [c]; linarith [norm_nonneg (x (k + 1) - x k)]
      dsimp only [x] at hbound_ξ
      refine ⟨ξ, hξ_mem, hbound_ξ.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hc_pos.le

/-- **Full convergence theorem for `GenAltMin`** (`\label{Agorthim:NoiseAltMin}`,
`manuscript.tex:987-1033, 1144-1168`): monotone objective convergence, vanishing step norms,
nonempty compact connected cluster set of critical points with zero block gradients, and
full-sequence convergence under the Kurdyka--Łojasiewicz property (`HasLocalSubdiffKLAt`). -/
theorem genAltMin_convergence {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β M w_min μ_g : ℝ}
    (hβ : 0 ≤ β) (hM0 : 0 ≤ M) (hw_lo : regBeta ρ < w_min)
    (hw_M : w_min ≤ derivWithin ρ (Ici 0) M) (hμ_g : 0 < μ_g)
    (hsc_g : StrongConvexOn (Icc w_min (regKappa ρ)) μ_g (dualPenaltyScalar ρ))
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hseq : IsGenAltMinSeq ρ A b β P_m P_n W)
    (hW0 : HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W 0).1)
    (hbound : ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M) :
    let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun k ↦ (P_m k, P_n k, W k)
    let F : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) → ℝ :=
      fun q ↦ rectNoiseObj (dualPenaltyScalar ρ) A b β q.1 q.2.1 q.2.2.1
    Antitone (fun k ↦ F (x k)) ∧
      (∃ cStar : ℝ, Tendsto (fun k ↦ F (x k)) atTop (𝓝 cStar) ∧ ∀ k, cStar ≤ F (x k)) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      (Optimization.clusterSet x).Nonempty ∧
      IsCompact (Optimization.clusterSet x) ∧
      IsConnected (Optimization.clusterSet x) ∧
      (∀ qStar ∈ Optimization.clusterSet x,
        qStar ∈ rectNoiseBoxSet m n r (regKappa ρ) ∧
        HasEigenvaluesIn (Icc w_min (regKappa ρ)) qStar.2.2.1 ∧
        Tendsto (fun k ↦ F (x k)) atTop (𝓝 (F qStar)) ∧
        (0 : _ →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (rectNoiseCompositeObj ρ A b β) qStar ∧
        gradPm A b β qStar.1 qStar.2.1 qStar.2.2.1 = 0 ∧
        gradPn A b β qStar.1 qStar.2.1 qStar.2.2.1 = 0 ∧
        (VariationalAnalysis.HasLocalSubdiffKLAt (rectNoiseCompositeObj ρ A b β) qStar →
          Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 qStar))) := by
  obtain ⟨_, _, _, _, hkl, hW_eig, _⟩ :=
    isKLDescentSeq_genAltMin hρ hstrict hdiff A b hβ hM0 hw_lo hw_M hμ_g hsc_g hseq hW0 hbound
  have hw_pos : 0 < w_min := (regBeta_nonneg hρ).trans_lt hw_lo
  obtain ⟨hanti, htend, hsq, hzero⟩ :=
    kl_traj_convergence_of_isKLDescentSeq A b hw_pos hkl hW_eig
  obtain ⟨hne, hcomp, hconn⟩ := kl_cluster_topo_of_isKLDescentSeq A b hkl hW_eig hbound
  refine ⟨hanti, htend, hsq, hzero, hne, hcomp, hconn, fun qStar hqStar ↦ ?_⟩
  obtain ⟨hq_box, hq_eig, hq_dom, hF_full⟩ :=
    kl_cluster_point_mem_and_tendsto hρ hstrict A b hw_lo hkl hW_eig hqStar
  obtain ⟨hz, hgm, hgn⟩ :=
    kl_cluster_point_subdiff_zero hρ hstrict A b hw_pos hkl hW_eig hqStar hq_box hq_dom hF_full
  exact ⟨hq_box, hq_eig, hF_full, hz, hgm, hgn,
    fun hkl_at ↦ kl_cluster_point_kl A b hw_pos hkl hW_eig hqStar hq_box hF_full hkl_at⟩

/-- Automatic boundedness, spectral lower bound, and dual strong-convexity parameters for
`GenAltMin` under coercive regularizers (`Tendsto ρ atTop atTop`, e.g., LogDet or Schatten-$p$),
discharging the boundedness and spectral-gap hypotheses of `genAltMin_convergence`. -/
theorem genAltMin_coercive_bounds {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    (htend : Tendsto ρ atTop atTop) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    {β : ℝ} (hβ : 0 ≤ β)
    (hsc_loc : ∀ w_min : ℝ, regBeta ρ < w_min →
      ∃ μ_g : ℝ, 0 < μ_g ∧ StrongConvexOn (Icc w_min (regKappa ρ)) μ_g (dualPenaltyScalar ρ))
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hseq : IsGenAltMinSeq ρ A b β P_m P_n W)
    (hW0 : HasEigenvaluesIn (regInvSlopeDom ρ) (W 0).1) :
    ∃ M w_min μ_g : ℝ, 0 ≤ M ∧ (∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M) ∧
      regBeta ρ < w_min ∧ w_min ≤ derivWithin ρ (Ici 0) M ∧ 0 < μ_g ∧
      StrongConvexOn (Icc w_min (regKappa ρ)) μ_g (dualPenaltyScalar ρ) ∧
      HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W 0).1 := by
  have hanti_step : ∀ k : ℕ, rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n (k + 1))
        (W (k + 1)).1 ≤
      rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m k) (P_n k) (W k).1 := fun k ↦ by
    have hW_state := wUpdate_eig_and_box_of_seq hρ hstrict hdiff P_m P_n W hseq.1 hW0
      fun j ↦ (hseq.2 j).2.2
    have h1 := (hseq.2 k).1 (P_m k)
    have h2 := (hseq.2 k).2.1 (P_n k)
    have hX_psd : ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)).PosSemidef := by
      have ha := posSemidef_conjTranspose_mul_self (P_m (k + 1))
      have hb := posSemidef_conjTranspose_mul_self (P_n (k + 1))
      simpa [conjTranspose_eq_transpose_of_trivial] using ha.add hb
    have h3 := wUpdateMatrix_isMinOn_obj hρ hdiff hX_psd (hW_state k)
    rw [← (hseq.2 k).2.2] at h3
    change ⟪(P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1), (W (k + 1)).1⟫_ℝ +
        spectralSum (dualPenaltyScalar ρ) (W (k + 1)).1 ≤
      ⟪(P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1), (W k).1⟫_ℝ +
        spectralSum (dualPenaltyScalar ρ) (W k).1 at h3
    have h3' : rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1 ≤
        rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n (k + 1)) (W k).1 := by
      rw [rectNoiseObj_def, rectNoiseObj_def]; linarith
    linarith
  exact tendsto_atTop_params hρ hstrict hdiff htend A b hβ hsc_loc P_m P_n W hseq.1 hW0
    (fun k ↦ (hseq.2 k).2.2) hanti_step

/-! ### Section 2: `GenASD` Convergence (`\label{alg:GenASD}`) -/

/-- `GenASD` iterate trajectory (`\label{alg:GenASD}`, `manuscript.tex:1104-1141`): exact
steepest-descent updates on $P_m$ and $P_n$ followed by exact spectral $W$-update
`wUpdateMatrix`. -/
def IsGenASDSeq {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : ℕ → Matrix (Fin m) (Fin r) ℝ) (P_n : ℕ → Matrix (Fin n) (Fin r) ℝ)
    (W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) : Prop :=
  IsBoxPSD (regKappa ρ) (W 0).1 ∧
    ∀ k : ℕ,
      let d_m := gradPm A b β (P_m k) (P_n k) (W k).1
      let t_m := genASDStepLeft A b β (P_m k) (P_n k) (W k).1 d_m
      P_m (k + 1) = P_m k - t_m • d_m ∧
      let d_n := gradPn A b β (P_m (k + 1)) (P_n k) (W k).1
      let t_n := genASDStepRight A b β (P_m (k + 1)) (P_n k) (W k).1 d_n
      P_n (k + 1) = P_n k - t_n • d_n ∧
      (W (k + 1)).1 =
        wUpdateMatrix ρ ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1))

/-- Definitional unfolding of `IsGenASDSeq`. -/
theorem isGenASDSeq_def {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) (β : ℝ)
    (P_m : ℕ → Matrix (Fin m) (Fin r) ℝ) (P_n : ℕ → Matrix (Fin n) (Fin r) ℝ)
    (W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) :
    IsGenASDSeq ρ A b β P_m P_n W =
      (IsBoxPSD (regKappa ρ) (W 0).1 ∧
        ∀ k : ℕ,
          let d_m := gradPm A b β (P_m k) (P_n k) (W k).1
          let t_m := genASDStepLeft A b β (P_m k) (P_n k) (W k).1 d_m
          P_m (k + 1) = P_m k - t_m • d_m ∧
          let d_n := gradPn A b β (P_m (k + 1)) (P_n k) (W k).1
          let t_n := genASDStepRight A b β (P_m (k + 1)) (P_n k) (W k).1 d_n
          P_n (k + 1) = P_n k - t_n • d_n ∧
          (W (k + 1)).1 =
            wUpdateMatrix ρ ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1))) := by
  rfl

/-- Logical equivalence for `IsGenASDSeq`. -/
@[simp]
theorem isGenASDSeq_iff {m n r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E} {b : E} {β : ℝ}
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)} :
    IsGenASDSeq ρ A b β P_m P_n W ↔
      IsBoxPSD (regKappa ρ) (W 0).1 ∧
        ∀ k : ℕ,
          let d_m := gradPm A b β (P_m k) (P_n k) (W k).1
          let t_m := genASDStepLeft A b β (P_m k) (P_n k) (W k).1 d_m
          P_m (k + 1) = P_m k - t_m • d_m ∧
          let d_n := gradPn A b β (P_m (k + 1)) (P_n k) (W k).1
          let t_n := genASDStepRight A b β (P_m (k + 1)) (P_n k) (W k).1 d_n
          P_n (k + 1) = P_n k - t_n • d_n ∧
          (W (k + 1)).1 =
            wUpdateMatrix ρ ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)) := by
  rfl

/-- Every bounded `GenASD` sequence under Assumptions 1--3 and strong convexity of $g$ is a
two-step abstract KL descent sequence (`Optimization.IsKLDescentSeq`) for `rectNoiseCompositeObj`.
-/
theorem isKLDescentSeq_genASD {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β M w_min μ_g : ℝ}
    (hβ : 0 ≤ β) (_hM0 : 0 ≤ M) (hw_lo : regBeta ρ < w_min)
    (hw_M : w_min ≤ derivWithin ρ (Ici 0) M) (hμ_g : 0 < μ_g)
    (hsc_g : StrongConvexOn (Icc w_min (regKappa ρ)) μ_g (dualPenaltyScalar ρ))
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hseq : IsGenASDSeq ρ A b β P_m P_n W)
    (hW0 : HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W 0).1)
    (hbound : ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M) :
    let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun k ↦ (P_m k, P_n k, W k)
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
      Optimization.IsKLDescentSeq (rectNoiseCompositeObj ρ A b β) x a c ∧
      (∀ k : ℕ, HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W k).1) ∧
      (∀ k : ℕ, ‖x k‖ ^ 2 ≤ max M (r * (max |w_min| |regKappa ρ|) ^ 2)) := by
  let M_mat := Real.sqrt M
  let M_W := Real.sqrt r * max |w_min| |regKappa ρ|
  let L_max := 2 * M_W + β * matOpNorm A ^ 2 * M_mat ^ 2
  let C_cross := β * matOpNorm A * (matOpNorm A * (M_mat * M_mat) + ‖b‖) +
    β * matOpNorm A ^ 2 * (M_mat * M_mat)
  let c := 4 * L_max + C_cross + 4 * M_mat + 1
  have hc_pos : 0 < c := by
    have hA0 : 0 ≤ matOpNorm A := matOpNorm_nonneg A
    dsimp only [c, L_max, C_cross, M_W, M_mat]; positivity
  have hw_pos : 0 < w_min := (regBeta_nonneg hρ).trans_lt hw_lo
  refine mk_rectNoise_isKLDescentSeq hρ hstrict hdiff A b hβ hw_lo hw_M hμ_g hc_pos hsc_g
    (fun k ↦ (hseq.2 k).2.2) hW0 hbound
    (fun k _ hw_psd ↦ by
      have hm_dec := (genASDStepLeft_decrease (dualPenaltyScalar ρ) A b hβ hw_pos
        (P_m k) (P_n k) (W k).2.star_eq hw_psd).1
      rwa [← (hseq.2 k).1] at hm_dec)
    (fun k _ hw_psd ↦ by
      have hn_dec := (genASDStepRight_decrease (dualPenaltyScalar ρ) A b hβ hw_pos
        (P_m (k + 1)) (P_n k) (W k).2.star_eq hw_psd).1
      rwa [← (hseq.2 k).2.1] at hn_dec)
    fun hW_eig k _ ↦ by
      let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
          selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun j ↦ (P_m j, P_n j, W j)
      obtain ⟨ξ, hξ_mem, hξ_norm⟩ :=
        exists_mem_limitingSubdiff_rectNoiseObj_wUpdate A b β hρ hstrict hdiff
          (P_m (k + 1)) (P_n (k + 1))
      have hW_eq : (⟨wUpdateMatrix ρ ((P_m (k + 1))ᵀ * P_m (k + 1) +
          (P_n (k + 1))ᵀ * P_n (k + 1)),
          (wUpdateMatrix_isHermitian _ _).isSelfAdjoint⟩ :
            selfAdjoint (Matrix (Fin r) (Fin r) ℝ)) = W (k + 1) :=
        Subtype.ext (hseq.2 k).2.2.symm
      rw [hW_eq] at hξ_mem
      dsimp only at hξ_norm
      rw [← (hseq.2 k).2.2] at hξ_norm
      have hm_le : ∀ j, ‖P_m j‖ ≤ M_mat := fun j ↦
        Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans (hbound j))
      have hn_le : ∀ j, ‖P_n j‖ ≤ M_mat := fun j ↦
        Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans (hbound j))
      have hw_le : ∀ j, ‖(W j).1‖ ≤ M_W := fun j ↦ norm_le_of_hasEigenvaluesIn_Icc (hW_eig j)
      rcases hasEigenvaluesIn_Icc_iff_posSemidef.mp (hW_eig k) with ⟨hw_psd, _⟩
      have hdm_le := (genASDStepLeft_decrease (dualPenaltyScalar ρ) A b hβ hw_pos
        (P_m k) (P_n k) (W k).2.star_eq hw_psd).2
      rw [← (hseq.2 k).1] at hdm_le
      have hdm_L : 2 * ‖(W k).1‖ + β * matOpNorm A ^ 2 * ‖P_n k‖ ^ 2 ≤ L_max := by
        have h1 : ‖P_n k‖ ^ 2 ≤ M_mat ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hn_le k) 2
        have h2 := hw_le k
        dsimp only [L_max]
        gcongr
      have hdm_bound : ‖gradPm A b β (P_m k) (P_n k) (W k).1‖ ≤ L_max * ‖P_m (k + 1) - P_m k‖ :=
        hdm_le.trans (mul_le_mul_of_nonneg_right hdm_L (norm_nonneg _))
      have hdn_le := (genASDStepRight_decrease (dualPenaltyScalar ρ) A b hβ hw_pos
        (P_m (k + 1)) (P_n k) (W k).2.star_eq hw_psd).2
      rw [← (hseq.2 k).2.1] at hdn_le
      have hdn_L : 2 * ‖(W k).1‖ + β * matOpNorm A ^ 2 * ‖P_m (k + 1)‖ ^ 2 ≤ L_max := by
        have h1 : ‖P_m (k + 1)‖ ^ 2 ≤ M_mat ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hm_le (k + 1)) 2
        have h2 := hw_le k
        dsimp only [L_max]
        gcongr
      have hdn_bound :
          ‖gradPn A b β (P_m (k + 1)) (P_n k) (W k).1‖ ≤ L_max * ‖P_n (k + 1) - P_n k‖ :=
        hdn_le.trans (mul_le_mul_of_nonneg_right hdn_L (norm_nonneg _))
      have hlip_m1 := gradPm_lip_bound A b hβ (W' := (W k).1) (hm_le (k + 1)) (hm_le (k + 1))
        (hn_le (k + 1)) (hn_le k) (hw_le (k + 1))
      rw [sub_self, norm_zero, mul_zero, zero_add] at hlip_m1
      have hlip_m2 := gradPm_lip_bound A b hβ (W' := (W k).1) (hm_le (k + 1)) (hm_le k)
        (hn_le k) (hn_le k) (hw_le k)
      rw [sub_self, sub_self, norm_zero, norm_zero, mul_zero, mul_zero, add_zero, add_zero]
        at hlip_m2
      have hlip_n := gradPn_lip_bound A b hβ (W' := (W k).1) (hm_le (k + 1)) (hm_le (k + 1))
        (hn_le (k + 1)) (hn_le k) (hw_le (k + 1))
      rw [sub_self, norm_zero, mul_zero, add_zero] at hlip_n
      have hgm_tri : ‖gradPm A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1‖ ≤
          C_cross * ‖P_n (k + 1) - P_n k‖ + (2 * M_mat) * ‖(W (k + 1)).1 - (W k).1‖ +
            L_max * ‖P_m (k + 1) - P_m k‖ + L_max * ‖P_m (k + 1) - P_m k‖ := by
        have htri1 :
            ‖gradPm A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1‖ ≤
              ‖gradPm A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1 -
                  gradPm A b β (P_m (k + 1)) (P_n k) (W k).1‖ +
                ‖gradPm A b β (P_m (k + 1)) (P_n k) (W k).1‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (gradPm A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1 -
              gradPm A b β (P_m (k + 1)) (P_n k) (W k).1)
              (gradPm A b β (P_m (k + 1)) (P_n k) (W k).1)
        have htri2 :
            ‖gradPm A b β (P_m (k + 1)) (P_n k) (W k).1‖ ≤
              ‖gradPm A b β (P_m (k + 1)) (P_n k) (W k).1 -
                  gradPm A b β (P_m k) (P_n k) (W k).1‖ +
                ‖gradPm A b β (P_m k) (P_n k) (W k).1‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (gradPm A b β (P_m (k + 1)) (P_n k) (W k).1 -
              gradPm A b β (P_m k) (P_n k) (W k).1)
              (gradPm A b β (P_m k) (P_n k) (W k).1)
        linarith
      have hgn_tri : ‖gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1‖ ≤
          L_max * ‖P_n (k + 1) - P_n k‖ + (2 * M_mat) * ‖(W (k + 1)).1 - (W k).1‖ +
            L_max * ‖P_n (k + 1) - P_n k‖ := by
        have htri :
            ‖gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1‖ ≤
              ‖gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1 -
                  gradPn A b β (P_m (k + 1)) (P_n k) (W k).1‖ +
                ‖gradPn A b β (P_m (k + 1)) (P_n k) (W k).1‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1 -
              gradPn A b β (P_m (k + 1)) (P_n k) (W k).1)
              (gradPn A b β (P_m (k + 1)) (P_n k) (W k).1)
        linarith
      have hstep_m : ‖P_m (k + 1) - P_m k‖ ≤ ‖x (k + 1) - x k‖ := norm_fst_le (x (k + 1) - x k)
      have hstep_n : ‖P_n (k + 1) - P_n k‖ ≤ ‖x (k + 1) - x k‖ :=
        (norm_fst_le _).trans (norm_snd_le (x (k + 1) - x k))
      have hstep_w : ‖(W (k + 1)).1 - (W k).1‖ ≤ ‖x (k + 1) - x k‖ :=
        (norm_snd_le _).trans (norm_snd_le (x (k + 1) - x k))
      have hL0 : 0 ≤ L_max := by
        have hA0 : 0 ≤ matOpNorm A := matOpNorm_nonneg A
        dsimp only [L_max, M_W, M_mat]; positivity
      have hCm0 : 0 ≤ C_cross := by
        have hA0 : 0 ≤ matOpNorm A := matOpNorm_nonneg A
        dsimp only [C_cross, M_mat]; positivity
      have hMm0 : 0 ≤ 2 * M_mat := by dsimp only [M_mat]; positivity
      have hbound_ξ : ‖ξ‖ ≤ c * ‖x (k + 1) - x k‖ := by
        calc ‖ξ‖ ≤ ‖gradPm A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1‖ +
              ‖gradPn A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1‖ := hξ_norm
          _ ≤ (2 * L_max) * ‖P_m (k + 1) - P_m k‖ +
                (2 * L_max + C_cross) * ‖P_n (k + 1) - P_n k‖ +
                (4 * M_mat) * ‖(W (k + 1)).1 - (W k).1‖ := by linarith
          _ ≤ (2 * L_max) * ‖x (k + 1) - x k‖ +
                (2 * L_max + C_cross) * ‖x (k + 1) - x k‖ +
                (4 * M_mat) * ‖x (k + 1) - x k‖ := by gcongr
          _ ≤ c * ‖x (k + 1) - x k‖ := by dsimp [c]; linarith [norm_nonneg (x (k + 1) - x k)]
      dsimp only [x] at hbound_ξ
      refine ⟨ξ, hξ_mem, hbound_ξ.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hc_pos.le

/-- **Full convergence theorem for `GenASD`** (`\label{alg:GenASD}`,
`manuscript.tex:1104-1169`): monotone objective convergence, vanishing step norms,
nonempty compact connected cluster set of critical points with zero block gradients, and
full-sequence convergence under the Kurdyka--Łojasiewicz property (`HasLocalSubdiffKLAt`). -/
theorem genASD_convergence {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E) {β M w_min μ_g : ℝ}
    (hβ : 0 ≤ β) (hM0 : 0 ≤ M) (hw_lo : regBeta ρ < w_min)
    (hw_M : w_min ≤ derivWithin ρ (Ici 0) M) (hμ_g : 0 < μ_g)
    (hsc_g : StrongConvexOn (Icc w_min (regKappa ρ)) μ_g (dualPenaltyScalar ρ))
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hseq : IsGenASDSeq ρ A b β P_m P_n W)
    (hW0 : HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W 0).1)
    (hbound : ∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M) :
    let x : ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) := fun k ↦ (P_m k, P_n k, W k)
    let F : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ ×
        selfAdjoint (Matrix (Fin r) (Fin r) ℝ) → ℝ :=
      fun q ↦ rectNoiseObj (dualPenaltyScalar ρ) A b β q.1 q.2.1 q.2.2.1
    Antitone (fun k ↦ F (x k)) ∧
      (∃ cStar : ℝ, Tendsto (fun k ↦ F (x k)) atTop (𝓝 cStar) ∧ ∀ k, cStar ≤ F (x k)) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      (Optimization.clusterSet x).Nonempty ∧
      IsCompact (Optimization.clusterSet x) ∧
      IsConnected (Optimization.clusterSet x) ∧
      (∀ qStar ∈ Optimization.clusterSet x,
        qStar ∈ rectNoiseBoxSet m n r (regKappa ρ) ∧
        HasEigenvaluesIn (Icc w_min (regKappa ρ)) qStar.2.2.1 ∧
        Tendsto (fun k ↦ F (x k)) atTop (𝓝 (F qStar)) ∧
        (0 : _ →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (rectNoiseCompositeObj ρ A b β) qStar ∧
        gradPm A b β qStar.1 qStar.2.1 qStar.2.2.1 = 0 ∧
        gradPn A b β qStar.1 qStar.2.1 qStar.2.2.1 = 0 ∧
        (VariationalAnalysis.HasLocalSubdiffKLAt (rectNoiseCompositeObj ρ A b β) qStar →
          Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 qStar))) := by
  obtain ⟨_, _, _, _, hkl, hW_eig, _⟩ :=
    isKLDescentSeq_genASD hρ hstrict hdiff A b hβ hM0 hw_lo hw_M hμ_g hsc_g hseq hW0 hbound
  have hw_pos : 0 < w_min := (regBeta_nonneg hρ).trans_lt hw_lo
  obtain ⟨hanti, htend, hsq, hzero⟩ :=
    kl_traj_convergence_of_isKLDescentSeq A b hw_pos hkl hW_eig
  obtain ⟨hne, hcomp, hconn⟩ := kl_cluster_topo_of_isKLDescentSeq A b hkl hW_eig hbound
  refine ⟨hanti, htend, hsq, hzero, hne, hcomp, hconn, fun qStar hqStar ↦ ?_⟩
  obtain ⟨hq_box, hq_eig, hq_dom, hF_full⟩ :=
    kl_cluster_point_mem_and_tendsto hρ hstrict A b hw_lo hkl hW_eig hqStar
  obtain ⟨hz, hgm, hgn⟩ :=
    kl_cluster_point_subdiff_zero hρ hstrict A b hw_pos hkl hW_eig hqStar hq_box hq_dom hF_full
  exact ⟨hq_box, hq_eig, hF_full, hz, hgm, hgn,
    fun hkl_at ↦ kl_cluster_point_kl A b hw_pos hkl hW_eig hqStar hq_box hF_full hkl_at⟩

/-- Automatic boundedness, spectral lower bound, and dual strong-convexity parameters for
`GenASD` under coercive regularizers (`Tendsto ρ atTop atTop`, e.g., LogDet or Schatten-$p$),
discharging the boundedness and spectral-gap hypotheses of `genASD_convergence`. -/
theorem genASD_coercive_bounds {m n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (hstrict : IsStrictConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    (htend : Tendsto ρ atTop atTop) (A : Matrix (Fin m) (Fin n) ℝ →L[ℝ] E) (b : E)
    {β : ℝ} (hβ : 0 ≤ β)
    (hsc_loc : ∀ w_min : ℝ, regBeta ρ < w_min →
      ∃ μ_g : ℝ, 0 < μ_g ∧ StrongConvexOn (Icc w_min (regKappa ρ)) μ_g (dualPenaltyScalar ρ))
    {P_m : ℕ → Matrix (Fin m) (Fin r) ℝ} {P_n : ℕ → Matrix (Fin n) (Fin r) ℝ}
    {W : ℕ → selfAdjoint (Matrix (Fin r) (Fin r) ℝ)}
    (hseq : IsGenASDSeq ρ A b β P_m P_n W)
    (hW0 : HasEigenvaluesIn (regInvSlopeDom ρ) (W 0).1) :
    ∃ M w_min μ_g : ℝ, 0 ≤ M ∧ (∀ k : ℕ, ‖P_m k‖ ^ 2 + ‖P_n k‖ ^ 2 ≤ M) ∧
      regBeta ρ < w_min ∧ w_min ≤ derivWithin ρ (Ici 0) M ∧ 0 < μ_g ∧
      StrongConvexOn (Icc w_min (regKappa ρ)) μ_g (dualPenaltyScalar ρ) ∧
      HasEigenvaluesIn (Icc w_min (regKappa ρ)) (W 0).1 := by
  have hanti_step : ∀ k : ℕ, rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n (k + 1))
        (W (k + 1)).1 ≤
      rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m k) (P_n k) (W k).1 := fun k ↦ by
    have hW_state := wUpdate_eig_and_box_of_seq hρ hstrict hdiff P_m P_n W hseq.1 hW0
      fun j ↦ (hseq.2 j).2.2
    obtain ⟨d0_k, hw_lo_k, hw_eig_k⟩ :=
      min_eig_gt_regBeta_of_hasEigenvaluesIn hρ hstrict (hW_state k).2
    have hw_box_k : HasEigenvaluesIn (Icc d0_k (regKappa ρ)) (W k).1 := by
      rcases hasEigenvaluesIn_iff.mp (hW_state k).2 with ⟨hWh, _⟩
      have hlo := (hasEigenvaluesIn_iff.mp hw_eig_k).2
      have hhi := (isBoxPSD_iff_eigenvalues₀.mp (hW_state k).1).2
      exact hasEigenvaluesIn_iff.mpr ⟨hWh, fun i ↦ ⟨hlo i, (hhi i).2⟩⟩
    have hpsd_k : ((W k).1 - d0_k • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef :=
      (hasEigenvaluesIn_Icc_iff_posSemidef.mp hw_box_k).1
    have hd_pos_k : 0 < d0_k := (regBeta_nonneg hρ).trans_lt hw_lo_k
    have h1 := (genASDStepLeft_decrease (dualPenaltyScalar ρ) A b hβ hd_pos_k
      (P_m k) (P_n k) (W k).2.star_eq hpsd_k).1
    rw [← (hseq.2 k).1] at h1
    have h2 := (genASDStepRight_decrease (dualPenaltyScalar ρ) A b hβ hd_pos_k
      (P_m (k + 1)) (P_n k) (W k).2.star_eq hpsd_k).1
    rw [← (hseq.2 k).2.1] at h2
    have hX_psd : ((P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1)).PosSemidef := by
      have ha := posSemidef_conjTranspose_mul_self (P_m (k + 1))
      have hb := posSemidef_conjTranspose_mul_self (P_n (k + 1))
      simpa [conjTranspose_eq_transpose_of_trivial] using ha.add hb
    have h3 := wUpdateMatrix_isMinOn_obj hρ hdiff hX_psd (hW_state k)
    rw [← (hseq.2 k).2.2] at h3
    change ⟪(P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1), (W (k + 1)).1⟫_ℝ +
        spectralSum (dualPenaltyScalar ρ) (W (k + 1)).1 ≤
      ⟪(P_m (k + 1))ᵀ * P_m (k + 1) + (P_n (k + 1))ᵀ * P_n (k + 1), (W k).1⟫_ℝ +
        spectralSum (dualPenaltyScalar ρ) (W k).1 at h3
    have h3' : rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n (k + 1)) (W (k + 1)).1 ≤
        rectNoiseObj (dualPenaltyScalar ρ) A b β (P_m (k + 1)) (P_n (k + 1)) (W k).1 := by
      rw [rectNoiseObj_def, rectNoiseObj_def]; linarith
    have hm_nn : 0 ≤ d0_k * ‖P_m (k + 1) - P_m k‖ ^ 2 := by positivity
    have hn_nn : 0 ≤ d0_k * ‖P_n (k + 1) - P_n k‖ ^ 2 := by positivity
    linarith
  exact tendsto_atTop_params hρ hstrict hdiff htend A b hβ hsc_loc P_m P_n W hseq.1 hW0
    (fun k ↦ (hseq.2 k).2.2) hanti_step

end Papers.arxiv_2006_07702
