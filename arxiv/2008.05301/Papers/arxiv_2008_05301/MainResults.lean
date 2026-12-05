module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaid Laadjal, Nacer Adjeroud, "Sharp
   estimates for the unique solution of the Hadamard-type two-point fractional boundary value
   problems", arXiv:2008.05301 (v1), https://arxiv.org/abs/2008.05301. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_05301.GreenAndBVP

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Main Existence, Uniqueness, Eigenvalue Bounds, and Examples

Formalizes Section 2 (Main results) and both worked examples of Laadjal and Adjeroud
(`arXiv:2008.05301v1`), using standard Lean axioms:

- **Contraction threshold equivalence**: equivalence between the contraction condition
  $K \cdot \mathrm{greenMaxIntegral}(\sigma, a, b) < 1$ and the repaired sharp exponential bound
  $b / a < \mathrm{sharpHadamardBound}(\sigma, K)$.
- **Repaired Theorem 9** (Eq. (17)): existence and uniqueness of a solution to the nonlinear
  Hadamard two-point BVP Eq. (4) on $[a, b]$ via the Banach contraction principle on
  $C([a, b], \mathbb{R})$.
- **Theorem 10** (Eq. (18)) and **Corollary 11** (Eq. (19)): sharp lower bound on $|\lambda|$ for
  nontrivial solutions of the Hadamard eigenvalue problem Eq. (5), and consequent nonexistence of
  nontrivial solutions below the threshold.
- **Example 12** (BVP Eq. (20)) and **Example 13** (eigenvalue problem Eq. (21)): verification of
  the derivative bound, Lipschitz condition $(H_1)$, sharp exponential threshold, unique
  solvability, and explicit eigenvalue lower bound $9\sqrt{3\pi}/8$ (Eq. (22)) on $[1, e]$ at
  $\sigma = 3/2$.
- **Non-vacuity witness**: explicit nontrivial eigenfunction $u(x) = \sin(\pi \log x)$ at
  $\sigma = 2$, $[a, b] = [1, e]$, $\lambda = -\pi^2$.

## Main declarations

- `Papers.arxiv_2008_05301.mul_greenMaxIntegral_lt_one_iff`
- `Papers.arxiv_2008_05301.theorem_9_unique_solution`
- `Papers.arxiv_2008_05301.theorem_10_eigenvalue_lower_bound`
- `Papers.arxiv_2008_05301.corollary_11_no_nontrivial_eigenfunction`
- `Papers.arxiv_2008_05301.example12RHS`,
  `Papers.arxiv_2008_05301.example12_deriv_eq`,
  `Papers.arxiv_2008_05301.example12_deriv_bound`,
  `Papers.arxiv_2008_05301.example12_satisfiesH1`,
  `Papers.arxiv_2008_05301.example12_bound_eval`,
  `Papers.arxiv_2008_05301.exp_one_lt_sharpHadamardBound_three_halves_one`,
  `Papers.arxiv_2008_05301.example_12_unique_solution`
- `Papers.arxiv_2008_05301.eigenvalueLowerBound_example13`,
  `Papers.arxiv_2008_05301.example_13_eigenvalue_lower_bound`
- `Papers.arxiv_2008_05301.eigenvalue_problem_nonvacuity_witness`
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff NNReal Real Topology

namespace Papers.arxiv_2008_05301

/-! ### Continuity Helper and Contraction Threshold Equivalence -/

private lemma continuousOn_hadamardGreen_right {σ a b x : ℝ}
    (hσ : 1 < σ) (ha : 0 < a) (hab : a < b) (hx : x ∈ Icc a b) :
    ContinuousOn (hadamardGreen σ a b x) (Icc a b) := by
  have hx_pos : 0 < x := ha.trans_le hx.1
  have hb_pos : 0 < b := ha.trans hab
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  let g : ℝ → ℝ := fun τ ↦
    (1 / Real.Gamma σ) *
      (((Real.log (x / a) / Real.log (b / a)) ^ (σ - 1) * (Real.log (b / τ)) ^ (σ - 1) -
        (max 0 (Real.log (x / τ))) ^ (σ - 1)) * (1 / τ))
  have hg_cont : ContinuousOn g (Icc a b) := by
    have hdiv_b : ContinuousOn (fun τ : ℝ ↦ b / τ) (Icc a b) :=
      continuousOn_const.div continuousOn_id fun τ hτ ↦ (ha.trans_le hτ.1).ne'
    have hlog_b : ContinuousOn (fun τ : ℝ ↦ Real.log (b / τ)) (Icc a b) :=
      hdiv_b.log fun τ hτ ↦ (div_pos hb_pos (ha.trans_le hτ.1)).ne'
    have hdiv_x : ContinuousOn (fun τ : ℝ ↦ x / τ) (Icc a b) :=
      continuousOn_const.div continuousOn_id fun τ hτ ↦ (ha.trans_le hτ.1).ne'
    have hlog_x : ContinuousOn (fun τ : ℝ ↦ Real.log (x / τ)) (Icc a b) :=
      hdiv_x.log fun τ hτ ↦ (div_pos hx_pos (ha.trans_le hτ.1)).ne'
    have hinv : ContinuousOn (fun τ : ℝ ↦ (1 : ℝ) / τ) (Icc a b) :=
      continuousOn_const.div continuousOn_id fun τ hτ ↦ (ha.trans_le hτ.1).ne'
    exact continuousOn_const.mul
      (((continuousOn_const.mul (hlog_b.rpow_const fun _ _ ↦ Or.inr hσ1.le)).sub
        (((continuous_const.max continuous_id).comp_continuousOn hlog_x).rpow_const
          fun _ _ ↦ Or.inr hσ1.le)).mul hinv)
  refine hg_cont.congr fun τ hτ ↦ ?_
  have hτ_pos : 0 < τ := ha.trans_le hτ.1
  by_cases hle : τ ≤ x
  · rw [hadamardGreen_of_le hle]
    have hlog_nn : 0 ≤ Real.log (x / τ) := Real.log_nonneg ((one_le_div hτ_pos).mpr hle)
    simp only [g, max_eq_right hlog_nn]
  · have hlt : x < τ := not_le.mp hle
    rw [hadamardGreen_of_lt hlt]
    have hlog_neg : Real.log (x / τ) < 0 := Real.log_neg (div_pos hx_pos hτ_pos)
      ((div_lt_one hτ_pos).mpr hlt)
    simp only [g, max_eq_left hlog_neg.le, Real.zero_rpow hσ1.ne', sub_zero]

private lemma greenMaxIntegral_pos {σ a b : ℝ} (hσ : 1 < σ) (ha : 0 < a) (hab : a < b) :
    0 < greenMaxIntegral σ a b := by
  rw [greenMaxIntegral_def]
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  positivity

/-- Equivalence between the contraction condition $K \cdot \mathrm{greenMaxIntegral}(\sigma, a, b)
< 1$ and the sharp exponential ratio bound $b / a < \mathrm{sharpHadamardBound}(\sigma, K)$. -/
theorem mul_greenMaxIntegral_lt_one_iff {σ a b K : ℝ}
    (hσ : 1 < σ) (ha : 0 < a) (hab : a < b) (hK : 0 < K) :
    K * greenMaxIntegral σ a b < 1 ↔ b / a < sharpHadamardBound σ K := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hba_pos : 0 < b / a := div_pos (ha.trans hab) ha
  have hL_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hG_pos : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  set R : ℝ := σ ^ ((σ + 1) / σ) * (Real.Gamma σ) ^ (1 / σ) /
    ((σ - 1) ^ ((σ - 1) / σ) * K ^ (1 / σ))
  have hR_pos : 0 < R := by positivity
  have hR_pow : R ^ σ =
      σ ^ (σ + 1) * Real.Gamma σ / ((σ - 1) ^ (σ - 1) * K) := by
    dsimp only [R]
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hσ0.le, ← Real.rpow_mul hG_pos.le,
      ← Real.rpow_mul hσ1.le, ← Real.rpow_mul hK.le,
      div_mul_cancel₀ _ hσ0.ne', div_mul_cancel₀ _ hσ0.ne',
      div_mul_cancel₀ _ hσ0.ne', Real.rpow_one, Real.rpow_one]
  rw [sharpHadamardBound_def, greenMaxIntegral_def]
  change K * ((σ - 1) ^ (σ - 1) * (Real.log (b / a)) ^ σ / (σ ^ (σ + 1) * Real.Gamma σ)) < 1 ↔
    b / a < Real.exp R
  rw [← Real.log_lt_iff_lt_exp hba_pos, ← Real.rpow_lt_rpow_iff hL_pos.le hR_pos.le hσ0, hR_pow]
  have hden1 : 0 < σ ^ (σ + 1) * Real.Gamma σ := by positivity
  have hden2 : 0 < (σ - 1) ^ (σ - 1) * K := by positivity
  rw [← mul_div_assoc, div_lt_one hden1, lt_div_iff₀ hden2]
  constructor <;> intro h <;> linarith

/-! ### Repaired Existence and Uniqueness Theorem (Theorem 9) -/

/-- Existence and uniqueness of a solution to the nonlinear Hadamard fractional two-point boundary
value problem on $[a, b]$ under assumption $(H_1)$ and the sharp exponential ratio bound
$b / a < \mathrm{sharpHadamardBound}(\sigma, K)$. -/
theorem theorem_9_unique_solution {σ a b B K : ℝ} {F : ℝ → ℝ → ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (ha : 0 < a) (hab : a < b)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hH1 : SatisfiesH1 a b K F) (hbound : b / a < sharpHadamardBound σ K) :
    (∃ u : ℝ → ℝ, IsHadamardBVP σ a b B F u) ∧
      ∀ u₁ u₂ : ℝ → ℝ, IsHadamardBVP σ a b B F u₁ → IsHadamardBVP σ a b B F u₂ →
        EqOn u₁ u₂ (Icc a b) := by
  rw [satisfiesH1_iff] at hH1
  rcases hH1 with ⟨hK, hLip⟩
  have hM_pos : 0 < greenMaxIntegral σ a b := greenMaxIntegral_pos hσ1 ha hab
  have hq_lt : K * greenMaxIntegral σ a b < 1 :=
    (mul_greenMaxIntegral_lt_one_iff hσ1 ha hab hK).mpr hbound
  let q : ℝ≥0 := ⟨K * greenMaxIntegral σ a b, mul_nonneg hK.le hM_pos.le⟩
  have hq : q < 1 := by exact_mod_cast hq_lt
  let clamp : ℝ → Icc a b := fun x ↦
    ⟨max a (min x b), le_max_left a _, max_le hab.le (min_le_right x b)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  have hclamp_eq : ∀ {x : ℝ} (hx : x ∈ Icc a b), clamp x = ⟨x, hx⟩ := fun hx ↦ by
    ext
    simp only [clamp, min_eq_left hx.2, max_eq_right hx.1]
  let extFun : C(Icc a b, ℝ) → ℝ → ℝ := fun u x ↦ u (clamp x)
  have hext_cont : ∀ u : C(Icc a b, ℝ), Continuous (extFun u) := fun u ↦
    u.continuous.comp hclamp_cont
  have hy_cont : ∀ u : C(Icc a b, ℝ), ContinuousOn (fun τ ↦ F τ (extFun u τ)) (Icc a b) :=
    fun u ↦
      hF.comp (continuousOn_id.prodMk (hext_cont u).continuousOn) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  let R : C(Icc a b, ℝ) → C(Icc a b, ℝ) := fun u ↦
    ⟨fun x ↦ (∫ τ in a..b, hadamardGreen σ a b x.1 τ * F τ (extFun u τ)) +
        B * (Real.log (x.1 / a) / Real.log (b / a)) ^ (σ - 1),
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_green_integral hσ1 ha hab (hy_cont u))⟩
  have hcontract : ContractingWith q R := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (mul_nonneg q.coe_nonneg (norm_nonneg _))).mpr fun x ↦ ?_
    rw [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    have hdiff : R u x - R v x =
        ∫ τ in a..b, hadamardGreen σ a b x.1 τ * (F τ (extFun u τ) - F τ (extFun v τ)) := by
      have hG_cont := continuousOn_hadamardGreen_right hσ1 ha hab x.2
      have hi1 : IntervalIntegrable (fun τ ↦ hadamardGreen σ a b x.1 τ * F τ (extFun u τ))
          volume a b := (hG_cont.mul (hy_cont u)).intervalIntegrable_of_Icc hab.le
      have hi2 : IntervalIntegrable (fun τ ↦ hadamardGreen σ a b x.1 τ * F τ (extFun v τ))
          volume a b := (hG_cont.mul (hy_cont v)).intervalIntegrable_of_Icc hab.le
      change ((∫ τ in a..b, hadamardGreen σ a b x.1 τ * F τ (extFun u τ)) +
          B * (Real.log (x.1 / a) / Real.log (b / a)) ^ (σ - 1)) -
        ((∫ τ in a..b, hadamardGreen σ a b x.1 τ * F τ (extFun v τ)) +
          B * (Real.log (x.1 / a) / Real.log (b / a)) ^ (σ - 1)) = _
      rw [add_sub_add_right_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      ring
    rw [hdiff]
    have hG_cont := continuousOn_hadamardGreen_right hσ1 ha hab x.2
    have hInt_lhs : IntervalIntegrable
        (fun τ ↦ |hadamardGreen σ a b x.1 τ * (F τ (extFun u τ) - F τ (extFun v τ))|)
        volume a b :=
      (hG_cont.mul ((hy_cont u).sub (hy_cont v))).abs.intervalIntegrable_of_Icc hab.le
    have hInt_rhs : IntervalIntegrable
        (fun τ ↦ |hadamardGreen σ a b x.1 τ| * (K * ‖u - v‖)) volume a b :=
      (hG_cont.abs.mul continuousOn_const).intervalIntegrable_of_Icc hab.le
    calc |∫ τ in a..b, hadamardGreen σ a b x.1 τ * (F τ (extFun u τ) - F τ (extFun v τ))|
        ≤ ∫ τ in a..b, |hadamardGreen σ a b x.1 τ * (F τ (extFun u τ) - F τ (extFun v τ))| :=
          intervalIntegral.abs_integral_le_integral_abs hab.le
      _ ≤ ∫ τ in a..b, |hadamardGreen σ a b x.1 τ| * (K * ‖u - v‖) := by
          refine intervalIntegral.integral_mono_on hab.le hInt_lhs hInt_rhs fun τ hτ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |F τ (extFun u τ) - F τ (extFun v τ)|
              ≤ K * |extFun u τ - extFun v τ| := hLip τ hτ _ _
            _ = K * ‖(u - v) (clamp τ)‖ := by
                simp only [extFun, ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
            _ ≤ K * ‖u - v‖ :=
                mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (u - v) _) hK.le
      _ = (∫ τ in a..b, |hadamardGreen σ a b x.1 τ|) * (K * ‖u - v‖) :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ greenMaxIntegral σ a b * (K * ‖u - v‖) :=
          mul_le_mul_of_nonneg_right (integral_abs_hadamardGreen_le hσ1 ha hab x.2)
            (mul_nonneg hK.le (norm_nonneg _))
      _ = (q : ℝ) * ‖u - v‖ := by
          change greenMaxIntegral σ a b * (K * ‖u - v‖) = (K * greenMaxIntegral σ a b) * ‖u - v‖
          ring
  obtain ⟨u₀, hfix, _, _⟩ := hcontract.exists_fixedPoint (0 : C(Icc a b, ℝ))
    (by rw [edist_dist]; exact ENNReal.ofReal_ne_top)
  constructor
  · refine ⟨extFun u₀, ?_⟩
    have hlin : IsLinearHadamardBVP σ a b B (fun τ ↦ F τ (extFun u₀ τ)) (extFun u₀) := by
      rw [isLinearHadamardBVP_iff_green_integral hσ1 hσ2 ha hab (hy_cont u₀)]
      refine ⟨(hext_cont u₀).continuousOn, fun x hx ↦ ?_⟩
      have hx_eq : R u₀ ⟨x, hx⟩ = u₀ ⟨x, hx⟩ := DFunLike.congr_fun hfix ⟨x, hx⟩
      have hlhs : extFun u₀ x = u₀ ⟨x, hx⟩ := by simp only [extFun, hclamp_eq hx]
      rw [hlhs, ← hx_eq]
      rfl
    simpa only [isHadamardBVP_iff, isLinearHadamardBVP_iff] using hlin
  · intro u₁ u₂ h₁ h₂
    have hfixed_of_bvp : ∀ u : ℝ → ℝ, IsHadamardBVP σ a b B F u →
        ∃ v : C(Icc a b, ℝ), Function.IsFixedPt R v ∧ ∀ x (hx : x ∈ Icc a b), v ⟨x, hx⟩ = u x := by
      intro u hu
      have hu_cont : ContinuousOn u (Icc a b) := (isHadamardBVP_iff ..).mp hu |>.1
      let v : C(Icc a b, ℝ) := ⟨fun x ↦ u x.1, continuousOn_iff_continuous_domRestrict.mp hu_cont⟩
      have hv_ext : ∀ τ ∈ Icc a b, extFun v τ = u τ := fun τ hτ ↦ by
        simp only [extFun, hclamp_eq hτ]
        rfl
      have hy_u : ContinuousOn (fun τ ↦ F τ (u τ)) (Icc a b) :=
        hF.comp (continuousOn_id.prodMk hu_cont) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
      have hlin : IsLinearHadamardBVP σ a b B (fun τ ↦ F τ (u τ)) u := by
        simpa only [isHadamardBVP_iff, isLinearHadamardBVP_iff] using hu
      have hint := ((isLinearHadamardBVP_iff_green_integral hσ1 hσ2 ha hab hy_u).mp hlin).2
      refine ⟨v, ?_, fun _ _ ↦ rfl⟩
      ext ⟨x, hx⟩
      change (∫ τ in a..b, hadamardGreen σ a b x τ * F τ (extFun v τ)) +
          B * (Real.log (x / a) / Real.log (b / a)) ^ (σ - 1) = u x
      rw [hint x hx]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hab.le] at hτ
      rw [hv_ext τ hτ]
    obtain ⟨v₁, hv₁_fix, hv₁_eq⟩ := hfixed_of_bvp u₁ h₁
    obtain ⟨v₂, hv₂_fix, hv₂_eq⟩ := hfixed_of_bvp u₂ h₂
    have hveq : v₁ = v₂ :=
      (hcontract.fixedPoint_unique hv₁_fix).trans (hcontract.fixedPoint_unique hv₂_fix).symm
    intro x hx
    rw [← hv₁_eq x hx, ← hv₂_eq x hx, hveq]

/-! ### Eigenvalue Lower Bound (Theorem 10) and Nonexistence (Corollary 11) -/

/-- Sharp lower bound on the modulus of every eigenvalue of the Hadamard fractional eigenvalue
problem on $[a, b]$. -/
theorem theorem_10_eigenvalue_lower_bound {σ a b lam : ℝ} {u : ℝ → ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (ha : 0 < a) (hab : a < b)
    (hsol : IsHadamardEigenvalueProb σ a b lam u)
    (hne : ∃ x ∈ Icc a b, u x ≠ 0) :
    eigenvalueLowerBound σ a b ≤ |lam| := by
  rw [isHadamardEigenvalueProb_iff] at hsol
  rcases hsol with ⟨hu_cont, hg_cd, hua, hub, heq⟩
  have hlin : IsLinearHadamardBVP σ a b 0 (fun τ ↦ -(lam * u τ)) u := by
    rw [isLinearHadamardBVP_iff]
    refine ⟨hu_cont, hg_cd, hua, hub, fun x hx ↦ ?_⟩
    rw [heq x hx, neg_neg]
  have hy_cont : ContinuousOn (fun τ ↦ -(lam * u τ)) (Icc a b) :=
    (continuousOn_const.mul hu_cont).neg
  have hint := ((isLinearHadamardBVP_iff_green_integral hσ1 hσ2 ha hab hy_cont).mp hlin).2
  obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a, left_mem_Icc.mpr hab.le⟩ hu_cont.abs
  have hmax_pos : 0 < |u x₀| := by
    obtain ⟨x₁, hx₁, hx₁_ne⟩ := hne
    exact lt_of_lt_of_le (abs_pos.mpr hx₁_ne) (hx₀_max hx₁)
  have hG_cont := continuousOn_hadamardGreen_right hσ1 ha hab hx₀
  have hInt_lhs : IntervalIntegrable
      (fun τ ↦ |hadamardGreen σ a b x₀ τ * -(lam * u τ)|) volume a b :=
    (hG_cont.mul hy_cont).abs.intervalIntegrable_of_Icc hab.le
  have hInt_rhs : IntervalIntegrable
      (fun τ ↦ |hadamardGreen σ a b x₀ τ| * (|lam| * |u x₀|)) volume a b :=
    (hG_cont.abs.mul continuousOn_const).intervalIntegrable_of_Icc hab.le
  have hbound_u : |u x₀| ≤ greenMaxIntegral σ a b * (|lam| * |u x₀|) := by
    have hx₀_eq : u x₀ = ∫ τ in a..b, hadamardGreen σ a b x₀ τ * -(lam * u τ) := by
      simpa [zero_mul, add_zero] using hint x₀ hx₀
    calc |u x₀|
        = |∫ τ in a..b, hadamardGreen σ a b x₀ τ * -(lam * u τ)| := by rw [hx₀_eq]
      _ ≤ ∫ τ in a..b, |hadamardGreen σ a b x₀ τ * -(lam * u τ)| :=
          intervalIntegral.abs_integral_le_integral_abs hab.le
      _ ≤ ∫ τ in a..b, |hadamardGreen σ a b x₀ τ| * (|lam| * |u x₀|) := by
          refine intervalIntegral.integral_mono_on hab.le hInt_lhs hInt_rhs fun τ hτ ↦ ?_
          rw [abs_mul, abs_neg, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hx₀_max hτ) (abs_nonneg _)) (abs_nonneg _)
      _ = (∫ τ in a..b, |hadamardGreen σ a b x₀ τ|) * (|lam| * |u x₀|) :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ greenMaxIntegral σ a b * (|lam| * |u x₀|) :=
          mul_le_mul_of_nonneg_right (integral_abs_hadamardGreen_le hσ1 ha hab hx₀)
            (mul_nonneg (abs_nonneg _) hmax_pos.le)
  have hone_le : 1 ≤ greenMaxIntegral σ a b * |lam| := by
    have hmul : 1 * |u x₀| ≤ (greenMaxIntegral σ a b * |lam|) * |u x₀| := by linarith
    exact le_of_mul_le_mul_right hmul hmax_pos
  have hM_pos : 0 < greenMaxIntegral σ a b := greenMaxIntegral_pos hσ1 ha hab
  have hinv : eigenvalueLowerBound σ a b = (greenMaxIntegral σ a b)⁻¹ := by
    rw [eigenvalueLowerBound_def, greenMaxIntegral_def, inv_div]
  rw [hinv, inv_le_iff_one_le_mul₀' hM_pos]
  exact hone_le

/-- Nonexistence of nontrivial solutions to the Hadamard fractional eigenvalue problem whenever
$|\lambda| < \mathrm{eigenvalueLowerBound}(\sigma, a, b)$. -/
theorem corollary_11_no_nontrivial_eigenfunction {σ a b lam : ℝ} {u : ℝ → ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (ha : 0 < a) (hab : a < b)
    (hlam : |lam| < eigenvalueLowerBound σ a b)
    (hsol : IsHadamardEigenvalueProb σ a b lam u) :
    ∀ x ∈ Icc a b, u x = 0 := by
  by_contra h
  push Not at h
  exact absurd (theorem_10_eigenvalue_lower_bound hσ1 hσ2 ha hab hsol h) (not_le_of_gt hlam)

/-! ### Worked Example 12 -/

/-- Right-hand side $(x - 1)^2 + \sqrt{x - 1 + v^2}$ for the nonlinear Hadamard fractional
boundary value problem on $[1, e]$ at order $\sigma = 3/2$. -/
noncomputable def example12RHS (x v : ℝ) : ℝ :=
  (x - 1) ^ 2 + Real.sqrt (x - 1 + v ^ 2)

/-- Definitional unfolding of `example12RHS`. -/
lemma example12RHS_def (x v : ℝ) :
    example12RHS x v = (x - 1) ^ 2 + Real.sqrt (x - 1 + v ^ 2) := by rfl

/-- Exact partial derivative with respect to the second argument of `example12RHS` for $x > 1$. -/
theorem example12_deriv_eq {x v : ℝ} (hx : 1 < x) :
    deriv (example12RHS x) v = v / Real.sqrt (x - 1 + v ^ 2) := by
  have hpos : 0 < x - 1 + v ^ 2 := by nlinarith [sq_nonneg v]
  have hinner : HasDerivAt (fun t : ℝ ↦ x - 1 + t ^ 2) (2 * v) v := by
    have h := ((hasDerivAt_id' v).pow 2).const_add (x - 1)
    simpa [mul_one] using h
  have hrpow : HasDerivAt (fun t : ℝ ↦ (x - 1 + t ^ 2) ^ ((1 : ℝ) / 2))
      (2 * v * ((1 : ℝ) / 2) * (x - 1 + v ^ 2) ^ ((1 : ℝ) / 2 - 1)) v :=
    hinner.rpow_const (Or.inl hpos.ne')
  have hfun : example12RHS x = fun t : ℝ ↦ (x - 1) ^ 2 + (x - 1 + t ^ 2) ^ ((1 : ℝ) / 2) := by
    ext t
    rw [example12RHS_def, Real.sqrt_eq_rpow]
  have hfull : HasDerivAt (example12RHS x)
      (2 * v * ((1 : ℝ) / 2) * (x - 1 + v ^ 2) ^ ((1 : ℝ) / 2 - 1)) v := by
    rw [hfun]
    exact hrpow.const_add ((x - 1) ^ 2)
  rw [hfull.deriv, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hpos.le,
    ← Real.sqrt_eq_rpow]
  ring

/-- Derivative bound $|\partial_v \mathrm{example12RHS}(x, v)| \le 1$ for $x > 1$. -/
theorem example12_deriv_bound {x v : ℝ} (hx : 1 < x) :
    |deriv (example12RHS x) v| ≤ 1 := by
  rw [example12_deriv_eq hx, abs_div]
  have hpos : 0 < x - 1 + v ^ 2 := by nlinarith [sq_nonneg v]
  have hsq_pos : 0 < Real.sqrt (x - 1 + v ^ 2) := Real.sqrt_pos.mpr hpos
  rw [abs_of_pos hsq_pos, div_le_one hsq_pos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Verification of Lipschitz condition $(H_1)$ with $K = 1$ on $[1, e] \times \mathbb{R}$ for
the negated nonlinearity $-\mathrm{example12RHS}$. -/
theorem example12_satisfiesH1 :
    SatisfiesH1 1 (Real.exp 1) 1 (fun x v ↦ -example12RHS x v) := by
  rw [satisfiesH1_iff]
  refine ⟨zero_lt_one, fun x hx y₁ y₂ ↦ ?_⟩
  simp only [example12RHS_def, one_mul]
  have hc : 0 ≤ x - 1 := sub_nonneg.mpr hx.1
  have hsub : -((x - 1) ^ 2 + Real.sqrt (x - 1 + y₁ ^ 2)) -
      -((x - 1) ^ 2 + Real.sqrt (x - 1 + y₂ ^ 2)) =
      Real.sqrt (x - 1 + y₂ ^ 2) - Real.sqrt (x - 1 + y₁ ^ 2) := by ring
  rw [hsub]
  have h1 : 0 ≤ x - 1 + y₁ ^ 2 := by nlinarith [sq_nonneg y₁]
  have h2 : 0 ≤ x - 1 + y₂ ^ 2 := by nlinarith [sq_nonneg y₂]
  have hprod : x - 1 + y₁ * y₂ ≤ Real.sqrt ((x - 1 + y₂ ^ 2) * (x - 1 + y₁ ^ 2)) := by
    by_cases hsign : x - 1 + y₁ * y₂ ≤ 0
    · exact hsign.trans (Real.sqrt_nonneg _)
    · push Not at hsign
      rw [← Real.sqrt_sq hsign.le]
      refine Real.sqrt_le_sqrt ?_
      have hdiff : (x - 1 + y₂ ^ 2) * (x - 1 + y₁ ^ 2) - (x - 1 + y₁ * y₂) ^ 2 =
          (x - 1) * (y₁ - y₂) ^ 2 := by ring
      nlinarith [sq_nonneg (y₁ - y₂)]
  have hsq : (Real.sqrt (x - 1 + y₂ ^ 2) - Real.sqrt (x - 1 + y₁ ^ 2)) ^ 2 ≤ (y₁ - y₂) ^ 2 := by
    have hmul : Real.sqrt (x - 1 + y₂ ^ 2) * Real.sqrt (x - 1 + y₁ ^ 2) =
        Real.sqrt ((x - 1 + y₂ ^ 2) * (x - 1 + y₁ ^ 2)) := (Real.sqrt_mul h2 _).symm
    nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]
  exact sq_le_sq.mp hsq

private lemma gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  have h := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  linarith

/-- Closed-form evaluation of `sharpHadamardBound (3 / 2) 1` as
$\exp\bigl(\frac{3}{4}(9\pi)^{1/3}\bigr)$. -/
theorem example12_bound_eval :
    sharpHadamardBound (3 / 2) 1 = Real.exp (3 / 4 * (9 * Real.pi) ^ ((1 : ℝ) / 3)) := by
  rw [sharpHadamardBound_def]
  congr 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlhs_nn : 0 ≤ (3 / 2 : ℝ) ^ (((3 / 2 : ℝ) + 1) / (3 / 2)) *
      (Real.Gamma (3 / 2)) ^ (1 / (3 / 2 : ℝ)) /
      (((3 / 2 : ℝ) - 1) ^ (((3 / 2 : ℝ) - 1) / (3 / 2)) * (1 : ℝ) ^ (1 / (3 / 2 : ℝ))) := by
    rw [gamma_three_halves]
    positivity
  have hrhs_nn : 0 ≤ (3 / 4 : ℝ) * (9 * Real.pi) ^ ((1 : ℝ) / 3) := by positivity
  refine (pow_left_inj₀ hlhs_nn hrhs_nn (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
  rw [gamma_three_halves, Real.one_rpow, mul_one,
    show ((3 / 2 : ℝ) + 1) / (3 / 2) = 5 / 3 by norm_num,
    show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num,
    show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) / (3 / 2) = 1 / 3 by norm_num,
    div_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast ((3 / 2 : ℝ) ^ (5 / 3 : ℝ)) 3,
    ← Real.rpow_natCast ((Real.sqrt Real.pi / 2) ^ (2 / 3 : ℝ)) 3,
    ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_natCast ((9 * Real.pi) ^ ((1 : ℝ) / 3)) 3,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Real.sqrt Real.pi / 2),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 9 * Real.pi)]
  norm_num [Real.rpow_two, Real.rpow_one]
  rw [div_pow, Real.sq_sqrt hpi.le]
  ring

/-- Verification of the sharp contraction threshold $e / 1 < \mathrm{sharpHadamardBound}(3/2, 1)$.
-/
theorem exp_one_lt_sharpHadamardBound_three_halves_one :
    Real.exp 1 / 1 < sharpHadamardBound (3 / 2) 1 := by
  rw [div_one, example12_bound_eval, Real.exp_lt_exp]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hrhs_nn : 0 ≤ (3 / 4 : ℝ) * (9 * Real.pi) ^ ((1 : ℝ) / 3) := by positivity
  have hcube : (1 : ℝ) ^ 3 < ((3 / 4 : ℝ) * (9 * Real.pi) ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((9 * Real.pi) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 9 * Real.pi)]
    norm_num [Real.rpow_one]
    linarith
  exact lt_of_pow_lt_pow_left₀ 3 hrhs_nn hcube

/-- Existence and uniqueness of a solution to the nonlinear Hadamard fractional boundary value
problem on $[1, e]$ at order $\sigma = 3/2$ with right-hand side `example12RHS` and $B = 1$. -/
theorem example_12_unique_solution :
    (∃ u : ℝ → ℝ, IsHadamardBVP (3 / 2) 1 (Real.exp 1) 1 (fun x v ↦ -example12RHS x v) u) ∧
      ∀ u₁ u₂ : ℝ → ℝ,
        IsHadamardBVP (3 / 2) 1 (Real.exp 1) 1 (fun x v ↦ -example12RHS x v) u₁ →
        IsHadamardBVP (3 / 2) 1 (Real.exp 1) 1 (fun x v ↦ -example12RHS x v) u₂ →
        EqOn u₁ u₂ (Icc 1 (Real.exp 1)) := by
  have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hF_cont : ContinuousOn (Function.uncurry fun x v ↦ -example12RHS x v)
      (Icc 1 (Real.exp 1) ×ˢ univ) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ -((p.1 - 1) ^ 2 + Real.sqrt (p.1 - 1 + p.2 ^ 2))) :=
      (((continuous_fst.sub continuous_const).pow 2).add
        (((continuous_fst.sub continuous_const).add (continuous_snd.pow 2)).sqrt)).neg
    exact hcont.continuousOn
  exact theorem_9_unique_solution (by norm_num) (by norm_num) zero_lt_one he hF_cont
    example12_satisfiesH1 exp_one_lt_sharpHadamardBound_three_halves_one

/-! ### Worked Example 13 -/

/-- Closed-form evaluation of `eigenvalueLowerBound (3 / 2) 1 (Real.exp 1)` as
$9\sqrt{3\pi} / 8$. -/
theorem eigenvalueLowerBound_example13 :
    eigenvalueLowerBound (3 / 2) 1 (Real.exp 1) = 9 * Real.sqrt (3 * Real.pi) / 8 := by
  rw [eigenvalueLowerBound_def, div_one, Real.log_exp, Real.one_rpow, mul_one, gamma_three_halves]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlhs_nn : 0 ≤ (3 / 2 : ℝ) ^ ((3 / 2 : ℝ) + 1) * (Real.sqrt Real.pi / 2) /
      ((3 / 2 : ℝ) - 1) ^ ((3 / 2 : ℝ) - 1) := by positivity
  have hrhs_nn : 0 ≤ 9 * Real.sqrt (3 * Real.pi) / 8 := by positivity
  refine (pow_left_inj₀ hlhs_nn hrhs_nn (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num,
    show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  simp only [div_pow, mul_pow]
  rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ (5 / 2 : ℝ)) 2,
    ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num [Real.rpow_one]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hpi.le]
  ring

/-- Lower bound $9\sqrt{3\pi} / 8 \le |\lambda|$ for every eigenvalue of the Hadamard fractional
eigenvalue problem on $[1, e]$ at order $\sigma = 3/2$. -/
theorem example_13_eigenvalue_lower_bound {lam : ℝ} {u : ℝ → ℝ}
    (hsol : IsHadamardEigenvalueProb (3 / 2) 1 (Real.exp 1) lam u)
    (hne : ∃ x ∈ Icc 1 (Real.exp 1), u x ≠ 0) :
    9 * Real.sqrt (3 * Real.pi) / 8 ≤ |lam| := by
  have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  rw [← eigenvalueLowerBound_example13]
  exact theorem_10_eigenvalue_lower_bound (by norm_num) (by norm_num) zero_lt_one he hsol hne

/-! ### Non-Vacuity Witness for Theorem 10 -/

/-- Explicit nontrivial eigenfunction witness $u(x) = \sin(\pi \log x)$ for the Hadamard
eigenvalue problem at $\sigma = 2$, $[a, b] = [1, e]$, and $\lambda = -\pi^2$. -/
theorem eigenvalue_problem_nonvacuity_witness :
    IsHadamardEigenvalueProb 2 1 (Real.exp 1) (-(Real.pi ^ 2))
      (fun x ↦ Real.sin (Real.pi * Real.log x)) ∧
    ∃ x ∈ Icc (1 : ℝ) (Real.exp 1), Real.sin (Real.pi * Real.log x) ≠ 0 := by
  let u : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * Real.log x)
  constructor
  · rw [isHadamardEigenvalueProb_iff]
    have hu_cont : ContinuousOn u (Icc 1 (Real.exp 1)) :=
      Real.continuous_sin.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.log fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'))
    have hlog_cd : ContDiffOn ℝ 2 Real.log (Ioo 1 (Real.exp 1)) := fun x hx ↦
      (Real.contDiffAt_log.mpr (zero_lt_one.trans hx.1).ne').contDiffWithinAt
    have hu_cd : ContDiffOn ℝ 2 u (Ioo 1 (Real.exp 1)) :=
      Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul hlog_cd)
    have hunit : hadamardIntegralUnital (2 - 2) 1 u = u := by
      ext x
      rw [sub_self, hadamardIntegralUnital_zero]
    refine ⟨hu_cont, ?_, ?_, ?_, fun x hx ↦ ?_⟩
    · rw [hunit]
      exact hu_cd
    · simp only [Real.log_one, mul_zero, Real.sin_zero]
    · simp only [Real.log_exp, mul_one, Real.sin_pi]
    · have hx_pos : 0 < x := zero_lt_one.trans hx.1
      have h2 : hadamardDeriv (2 : ℝ) 1 u x = iteratedDeltaDeriv 2 u x := by
        simpa using hadamardDeriv_natCast 2 1 u x
      rw [h2, iteratedDeltaDeriv_eq_iteratedDeriv_comp_exp 2 u hx_pos]
      have hcomp : u ∘ Real.exp = fun t ↦ Real.sin (Real.pi * t) := by
        ext t
        simp only [u, Function.comp_apply, Real.log_exp]
      rw [hcomp, iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun t ↦ Real.sin (Real.pi * t)) =
          fun t ↦ Real.cos (Real.pi * t) * Real.pi := by
        ext t
        have h := ((hasDerivAt_id' t).const_mul Real.pi).sin
        simpa [mul_one] using h.deriv
      rw [hd1]
      have hd2 : HasDerivAt (fun t ↦ Real.cos (Real.pi * t) * Real.pi)
          (-Real.sin (Real.pi * Real.log x) * Real.pi * Real.pi) (Real.log x) := by
        have h := (((hasDerivAt_id' (Real.log x)).const_mul Real.pi).cos).mul_const Real.pi
        simpa [mul_one] using h
      rw [hd2.deriv]
      ring
  · refine ⟨Real.exp (1 / 2), ?_, ?_⟩
    · refine ⟨?_, Real.exp_le_exp.mpr (by norm_num)⟩
      simp
    · rw [Real.log_exp, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      exact one_ne_zero

end Papers.arxiv_2008_05301
