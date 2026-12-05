module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Christopher Hofmann,
   Peter Mathé, and Robert Plato, "Nonlinear Tikhonov regularization in Hilbert scales with
   oversmoothing penalty: inspecting balancing principles", arXiv:2012.11216 (v1),
   https://arxiv.org/abs/2012.11216v1 (DOI: 10.1201/9781003050575-4). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2012_11216.BalancingPrinciples
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small-Noise Error Constants, Optimal Tuning, and Balancing-Point Equivalence

This module formalizes small-noise exclusion of degenerate oracle-set cases, sharp small-noise
error constants $c_2 = q^{\varkappa} (\sigma + c_8) / \sigma$, optimal parameter tuning formulas,
and existence and equivalence of exact balancing points
$\varphi(\alpha_+) = \delta / \lambda(\alpha_+)$ from Section 3.2 (Remark 2) and Section 3.3
(Proposition 2 and Remark 4) of `arXiv:2012.11216v1`.

## Main declarations

* `Papers.arxiv_2012_11216.exists_deltaBar_oracleSet_proper`,
  `Papers.arxiv_2012_11216.exists_small_noise_balancingFirst_bounds`,
  `Papers.arxiv_2012_11216.exists_small_noise_balancingStd_bounds`,
  `Papers.arxiv_2012_11216.exists_small_noise_balancingThird_bounds`: small-noise threshold and
  sharp error constants.
* `Papers.arxiv_2012_11216.first_balancing_error_const_ge_sixteen`,
  `Papers.arxiv_2012_11216.first_balancing_optimal_choice`,
  `Papers.arxiv_2012_11216.std_balancing_error_const_ge`,
  `Papers.arxiv_2012_11216.std_balancing_error_const_at_one`,
  `Papers.arxiv_2012_11216.tendsto_std_balancing_opt_const_six`,
  `Papers.arxiv_2012_11216.std_balancing_lepskii_four`: optimal balancing constants.
* `Papers.arxiv_2012_11216.exists_balance_point`,
  `Papers.arxiv_2012_11216.balance_point_le_oracleInf_and_le_two_mul`,
  `Papers.arxiv_2012_11216.isQuasiOptimal_noiseLambda_iff_forall_balance_point`: exact balancing
  point existence and quasi-optimality equivalence.

## Source correspondence

* `hhmp.tex`, Section 3.2, Remark 2 (lines 1213–1221) and
  Section 3.3, Proposition 2 (, ,
  , lines 1380–1432):
  `exists_deltaBar_oracleSet_proper`, `balancingParamFirst_two_branch_le`,
  `balancingParamStd_two_branch_le`, `balancingParamThird_two_branch_le`,
  `exists_small_noise_balancingFirst_bounds`, `exists_small_noise_balancingStd_bounds`,
  `exists_small_noise_balancingThird_bounds`, `isQuasiOptimal_balancingParamFirst_of_le_deltaBar`,
  `isQuasiOptimal_balancingParamStd_of_le_deltaBar`,
  `isQuasiOptimal_balancingParamThird_of_le_deltaBar`.
* `hhmp.tex`, Section 3.3 (,
  lines 1452–1500, and Remark 4, , lines 1505–1532):
  `first_balancing_error_const_eq`, `first_balancing_error_const_ge_sixteen`,
  `first_balancing_optimal_choice`, `std_balancing_error_const_eq`, `std_balancing_error_const_ge`,
  `std_balancing_error_const_at_one`, `std_balancing_tauL_opt_lt_four`,
  `tendsto_std_balancing_opt_const_six`, `std_balancing_lepskii_four`, `exists_balance_point`,
  `balance_point_le_oracleInf_and_le_two_mul`,
  `isQuasiOptimal_noiseLambda_iff_forall_balance_point`, `balancingParamFirst_le_balance_point`,
  `balancingParamStd_le_balance_point`, `balancingParamThird_le_balance_point`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2012_11216

section BalancingSmallNoise

variable {X : Type*} [SeminormedAddCommGroup X]

private lemma q_rpow_neg_lt_one' {q κ : ℝ} (hq : 1 < q) (hκ : 0 < κ) :
    q ^ (-κ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hκ)

/-- Small-noise threshold guaranteeing that the oracle set `M_δ` is both nonempty and strictly
smaller than `Δ_δ` under the geometric grid coverage bounds: there exists `δBar > 0` depending only
on `(φ, K₂, κ, c₅, c₆, σ)` such that whenever `0 < δ ≤ δBar`, `0 < α₀ ≤ c₅ * δ ^ (1 / κ)`, and
`c₆ ≤ geomGridPoint α₀ q N`, the set `oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ` is nonempty and
not equal to `geomGrid α₀ q N`. -/
theorem exists_deltaBar_oracleSet_proper {φ : ℝ → ℝ} {K₂ κ q c₅ c₆ σ : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
    (hσ : 0 < σ) :
    ∃ δBar > 0, ∀ {δ α₀ : ℝ} {N : ℕ}, δ ∈ Ioc 0 δBar →
      0 < α₀ → α₀ ≤ c₅ * δ ^ (1 / κ) → c₆ ≤ geomGridPoint α₀ q N →
      (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).Nonempty ∧
        oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ≠ geomGrid α₀ q N := by
  have hc₅κ : 0 < c₅ ^ κ := Real.rpow_pos_of_pos hc₅ κ
  have hε : 0 < σ * K₂ / c₅ ^ κ := div_pos (mul_pos hσ hK₂) hc₅κ
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ.tendsto_zero _ hε
  set δ₁ := (η / (2 * c₅)) ^ κ
  have hδ₁_pos : 0 < δ₁ := Real.rpow_pos_of_pos (div_pos hη_pos (by positivity)) κ
  set δ₂ := φ c₆ * (c₆ ^ κ / K₂) / (2 * σ)
  have hδ₂_pos : 0 < δ₂ :=
    div_pos (mul_pos (hφ.pos hc₆) (div_pos (Real.rpow_pos_of_pos hc₆ κ) hK₂)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun {δ α₀ N} hδ hα₀ hα₀_ub hαN_lb ↦ ⟨?_, ?_⟩⟩
  · refine ⟨α₀, mem_oracleSet_iff.mpr ⟨α₀_mem_geomGrid α₀ q N, ?_⟩⟩
    have hδ_le_δ₁ : δ ≤ δ₁ := hδ.2.trans (min_le_left _ _)
    have hα₀_lt_η : α₀ < η := by
      have hpow : δ ^ (1 / κ) ≤ η / (2 * c₅) := by
        have h := Real.rpow_le_rpow hδ.1.le hδ_le_δ₁ (one_div_nonneg.mpr hκ.le)
        rwa [← Real.rpow_mul (div_pos hη_pos (by positivity)).le, mul_one_div_cancel hκ.ne',
          Real.rpow_one] at h
      have hle : α₀ ≤ η / 2 := by
        have hm := mul_le_mul_of_nonneg_left hpow hc₅.le
        have hsimp : c₅ * (η / (2 * c₅)) = η / 2 := by field_simp [hc₅.ne']
        exact hα₀_ub.trans (hm.trans_eq hsimp)
      exact hle.trans_lt (half_lt_self hη_pos)
    have hφ_α₀ : φ α₀ < σ * K₂ / c₅ ^ κ := by
      have hdist : dist α₀ 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hα₀]; exact hα₀_lt_η
      have hd := hη hα₀ hdist
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hφ.pos hα₀)] at hd
    have hlam_ub : noiseLambda K₂ κ α₀ ≤ (c₅ ^ κ / K₂) * δ := by
      have hlam := isIndexFunction_noiseLambda hK₂ hκ
      have hc₅δ_pos : 0 < c₅ * δ ^ (1 / κ) := mul_pos hc₅ (Real.rpow_pos_of_pos hδ.1 (1 / κ))
      calc
        noiseLambda K₂ κ α₀ ≤ noiseLambda K₂ κ (c₅ * δ ^ (1 / κ)) :=
          hlam.monotoneOn hα₀ hc₅δ_pos hα₀_ub
        _ = (c₅ ^ κ / K₂) * δ := by
          rw [noiseLambda_def, Real.mul_rpow hc₅.le (Real.rpow_nonneg hδ.1.le _),
            ← Real.rpow_mul hδ.1.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
          ring
    have hdiv_lb : K₂ / c₅ ^ κ ≤ δ / noiseLambda K₂ κ α₀ := by
      rw [le_div_iff₀ (noiseLambda_pos hK₂ κ hα₀)]
      have hm := mul_le_mul_of_nonneg_left hlam_ub (div_nonneg hK₂.le hc₅κ.le)
      have hcancel : (K₂ / c₅ ^ κ) * ((c₅ ^ κ / K₂) * δ) = δ := by
        field_simp [hK₂.ne', hc₅κ.ne']
      rwa [hcancel] at hm
    calc
      φ α₀ ≤ σ * K₂ / c₅ ^ κ := hφ_α₀.le
      _ = σ * (K₂ / c₅ ^ κ) := by ring
      _ ≤ σ * (δ / noiseLambda K₂ κ α₀) := mul_le_mul_of_nonneg_left hdiv_lb hσ.le
  · intro heq
    have hαN_mem : geomGridPoint α₀ q N ∈ oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ := by
      rw [heq]; exact geomGridPoint_mem_geomGrid le_rfl
    have hlow := (mem_oracleSet_iff.mp hαN_mem).2
    set αN := geomGridPoint α₀ q N
    have hαN_pos : 0 < αN := hc₆.trans_le hαN_lb
    have hlam := isIndexFunction_noiseLambda hK₂ hκ
    have hφ_lb : φ c₆ ≤ φ αN := hφ.monotoneOn hc₆ hαN_pos hαN_lb
    have hlam_lb : noiseLambda K₂ κ c₆ ≤ noiseLambda K₂ κ αN :=
      hlam.monotoneOn hc₆ hαN_pos hαN_lb
    have hprod_lb : φ c₆ * (c₆ ^ κ / K₂) ≤ σ * δ := by
      have hmul : φ αN * noiseLambda K₂ κ αN ≤ σ * δ := by
        have hlam_pos := noiseLambda_pos hK₂ κ hαN_pos
        have hm := mul_le_mul_of_nonneg_right hlow hlam_pos.le
        have hcancel : σ * (δ / noiseLambda K₂ κ αN) * noiseLambda K₂ κ αN = σ * δ := by
          field_simp [hlam_pos.ne']
        rwa [hcancel] at hm
      calc
        φ c₆ * (c₆ ^ κ / K₂) = φ c₆ * noiseLambda K₂ κ c₆ := by rw [noiseLambda_def]
        _ ≤ φ αN * noiseLambda K₂ κ αN :=
          mul_le_mul hφ_lb hlam_lb (noiseLambda_nonneg hK₂ κ hc₆.le) (hφ.nonneg hαN_pos)
        _ ≤ σ * δ := hmul
    have hδ_le_δ₂ : δ ≤ δ₂ := hδ.2.trans (min_le_right _ _)
    have hσδ_lt : σ * δ < φ c₆ * (c₆ ^ κ / K₂) := by
      have hm := mul_le_mul_of_nonneg_left hδ_le_δ₂ hσ.le
      have hsimp : σ * δ₂ = φ c₆ * (c₆ ^ κ / K₂) / 2 := by
        dsimp only [δ₂]; field_simp [hσ.ne']
      rw [hsimp] at hm
      have hprod_pos : 0 < φ c₆ * (c₆ ^ κ / K₂) :=
        mul_pos (hφ.pos hc₆) (div_pos (Real.rpow_pos_of_pos hc₆ κ) hK₂)
      exact hm.trans_lt (half_lt_self hprod_pos)
    exact not_lt_of_ge hprod_lb hσδ_lt

/-- Two-branch pointwise oracle inequality for `balancingParamFirst` when `M_δ` is nonempty and
proper (`M_δ ≠ Δ_δ`). -/
theorem balancingParamFirst_two_branch_le {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X}
    {φ : ℝ → ℝ} {K₂ κ σ τL δ α : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (herr : ∀ β > 0, ‖xReg β - xdag‖ ≤ φ β + δ / noiseLambda K₂ κ β)
    (hτL : (σ + 1) * (1 + q ^ (-κ)) ≤ τL)
    (hne : (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).Nonempty)
    (hproper : oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ≠ geomGrid α₀ q N)
    (hα : 0 < α) :
    let c₈ := 1 + τL / (1 - q ^ (-κ))
    ‖xReg (balancingParamFirst α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
      max ((1 + q ^ κ * c₈ / σ) * φ α) (q ^ κ * (σ + c₈) * (δ / noiseLambda K₂ κ α)) := by
  intro c₈
  have hτL0 : 0 ≤ τL := le_trans (by positivity) hτL
  have hc₈0 : 0 ≤ c₈ :=
    add_nonneg zero_le_one (div_nonneg hτL0 (sub_pos.mpr (q_rpow_neg_lt_one' hq hκ)).le)
  have hinc := oracleSet_subset_balancingSetFirst (N := N) hα₀ hq hφ hK₂ hκ hσ hδ herr hτL
  exact two_branch_bound_of_proper_oracleSet hα₀ hq hφ hK₂ hκ hσ hc₈0 hδ hne hproper
    (fun _ hβ ↦ le_balancingParamFirst (hinc hβ))
    (fun _ ↦ balancingParamFirst_error_le hα₀ hq hK₂ hκ hτL0 hδ herr) hα

/-- Two-branch pointwise oracle inequality for `balancingParamStd` when `M_δ` is nonempty and
proper (`M_δ ≠ Δ_δ`). -/
theorem balancingParamStd_two_branch_le {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X}
    {φ : ℝ → ℝ} {K₂ κ σ τL δ α : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (herr : ∀ β > 0, ‖xReg β - xdag‖ ≤ φ β + δ / noiseLambda K₂ κ β)
    (hτL : (σ + 1) * (1 + q ^ (-κ)) ≤ τL)
    (hne : (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).Nonempty)
    (hproper : oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ≠ geomGrid α₀ q N)
    (hα : 0 < α) :
    let c₈ := 1 + τL
    ‖xReg (balancingParamStd α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
      max ((1 + q ^ κ * c₈ / σ) * φ α) (q ^ κ * (σ + c₈) * (δ / noiseLambda K₂ κ α)) := by
  intro c₈
  have hτL0 : 0 ≤ τL := le_trans (by positivity) hτL
  have hinc := oracleSet_subset_balancingSetStd (N := N) hα₀ hq hφ hK₂ hκ hσ hδ herr hτL
  exact two_branch_bound_of_proper_oracleSet hα₀ hq hφ hK₂ hκ hσ (add_nonneg zero_le_one hτL0) hδ
    hne hproper (fun _ hβ ↦ le_balancingParamStd (hinc hβ))
    (fun _ ↦ balancingParamStd_error_le hα₀ hq hK₂ hτL0 hδ herr) hα

/-- Two-branch pointwise oracle inequality for `balancingParamThird` when `M_δ` is nonempty and
proper (`M_δ ≠ Δ_δ`). -/
theorem balancingParamThird_two_branch_le {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X}
    {φ : ℝ → ℝ} {K₂ κ σ τL δ α : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (herr : ∀ β > 0, ‖xReg β - xdag‖ ≤ φ β + δ / noiseLambda K₂ κ β)
    (hτL : (σ + 1) * (1 + q ^ (-κ)) ≤ τL)
    (hne : (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).Nonempty)
    (hproper : oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ≠ geomGrid α₀ q N)
    (hα : 0 < α) :
    let c₈ := 1 + τL
    ‖xReg (balancingParamThird α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
      max ((1 + q ^ κ * c₈ / σ) * φ α) (q ^ κ * (σ + c₈) * (δ / noiseLambda K₂ κ α)) := by
  intro c₈
  have hτL0 : 0 ≤ τL := le_trans (by positivity) hτL
  have hinc := oracleSet_subset_balancingSetThird (N := N) hα₀ hq hφ hK₂ hκ hσ hδ herr hτL
  exact two_branch_bound_of_proper_oracleSet hα₀ hq hφ hK₂ hκ hσ (add_nonneg zero_le_one hτL0) hδ
    hne hproper (fun _ hβ ↦ le_balancingParamThird (hinc hβ))
    (fun _ ↦ balancingParamThird_error_le hα₀ hq hK₂ hτL0 hδ herr) hα

private lemma oracleInf_le_of_two_branch {E : ℝ} {φ : ℝ → ℝ} {K₂ κ q σ c₈ δ : ℝ}
    (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hc₈ : 0 ≤ c₈) (hδ : 0 ≤ δ)
    (hbranch : ∀ α > 0,
      E ≤ max ((1 + q ^ κ * c₈ / σ) * φ α) (q ^ κ * (σ + c₈) * (δ / noiseLambda K₂ κ α))) :
    E ≤ (q ^ κ * ((σ + c₈) / σ)) * oracleInf φ (noiseLambda K₂ κ) δ := by
  have hC_pos : 0 < q ^ κ * ((σ + c₈) / σ) :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hq) κ) (div_pos (by linarith) hσ0)
  have hdiv : ∀ α > 0, E / (q ^ κ * ((σ + c₈) / σ)) ≤ φ α + δ / noiseLambda K₂ κ α := by
    intro α hα
    have hpt := (hbranch α hα).trans (max_two_branch_le_oracle_term hq hκ hσ0 hσ1 hc₈
      (hφ.nonneg hα) (div_nonneg hδ (noiseLambda_nonneg hK₂ κ hα.le)))
    exact (div_le_iff₀ hC_pos).mpr (by linarith)
  linarith [(div_le_iff₀ hC_pos).mp (le_oracleInf hdiv)]

private lemma sigma_mem_tuning_iff {q κ τL σ : ℝ} (hq : 1 < q)
    (hσ : σ ∈ Ioc 0 (min (τL / (1 + q ^ (-κ)) - 1) 1)) :
    0 < σ ∧ σ ≤ 1 ∧ (σ + 1) * (1 + q ^ (-κ)) ≤ τL := by
  have h1q_pos : 0 < 1 + q ^ (-κ) := by
    linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hq) (-κ)]
  have hle_div : σ + 1 ≤ τL / (1 + q ^ (-κ)) := by
    linarith [hσ.2.trans (min_le_left _ _)]
  exact ⟨hσ.1, hσ.2.trans (min_le_right _ _), (le_div_iff₀ h1q_pos).mp hle_div⟩

private lemma exists_small_noise_bounds_of_two_branch {φ : ℝ → ℝ} {K₂ κ q c₅ c₆ c₇ σ c₈ : ℝ}
    {param : ℝ → ℝ → ℕ → (ℝ → X) → (ℝ → ℝ) → ℝ → ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hc₈0 : 0 ≤ c₈)
    (htwo : ∀ {δ α₀ : ℝ} {N : ℕ} {xdag : X} {xReg : ℝ → X},
      0 < α₀ → 0 ≤ δ →
      (∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) →
      (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).Nonempty →
      oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ≠ geomGrid α₀ q N →
      ∀ {α : ℝ}, 0 < α →
        ‖xReg (param α₀ q N xReg (noiseLambda K₂ κ) δ) - xdag‖ ≤
          max ((1 + q ^ κ * c₈ / σ) * φ α) (q ^ κ * (σ + c₈) * (δ / noiseLambda K₂ κ α))) :
    ∃ δBar > 0, ∀ {δ α₀ : ℝ} {N : ℕ} {xdag : X} {xReg : ℝ → X},
      δ ∈ Ioc 0 δBar →
      (0 < α₀ ∧ α₀ ≤ c₅ * δ ^ (1 / κ) ∧
        c₆ ≤ geomGridPoint α₀ q N ∧ geomGridPoint α₀ q N ≤ c₇) →
      (∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) →
      (∀ α > 0, ‖xReg (param α₀ q N xReg (noiseLambda K₂ κ) δ) - xdag‖ ≤
        max ((1 + q ^ κ * c₈ / σ) * φ α) (q ^ κ * (σ + c₈) * (δ / noiseLambda K₂ κ α))) ∧
      ‖xReg (param α₀ q N xReg (noiseLambda K₂ κ) δ) - xdag‖ ≤
        (q ^ κ * ((σ + c₈) / σ)) * oracleInf φ (noiseLambda K₂ κ) δ := by
  obtain ⟨δBar, hδBar_pos, hproper_fn⟩ :=
    exists_deltaBar_oracleSet_proper (q := q) hφ hK₂ hκ hc₅ hc₆ hσ0
  refine ⟨δBar, hδBar_pos, fun {δ α₀ N xdag xReg} hδ hgrid herr ↦ ?_⟩
  obtain ⟨hne, hproper⟩ := hproper_fn hδ hgrid.1 hgrid.2.1 hgrid.2.2.1
  have hbr : ∀ α > 0,
      ‖xReg (param α₀ q N xReg (noiseLambda K₂ κ) δ) - xdag‖ ≤
        max ((1 + q ^ κ * c₈ / σ) * φ α) (q ^ κ * (σ + c₈) * (δ / noiseLambda K₂ κ α)) :=
    fun _ hα ↦ htwo hgrid.1 hδ.1.le herr hne hproper hα
  exact ⟨hbr, oracleInf_le_of_two_branch hq hφ hK₂ hκ hσ0 hσ1 hc₈0 hδ.1.le hbr⟩

/-- Sharp small-noise error constant for the first balancing principle: for any
`σ ∈ (0, min (τL / (1 + q ^ (-κ)) - 1) 1]`, there exists `δBar > 0` such that on `(0, δBar]` under
the geometric grid bounds, both the two-branch bound and the oracle inequality hold with
`c₂ = q ^ κ * ((σ + c₈) / σ)` and `c₈ = 1 + τL / (1 - q ^ (-κ))`. -/
theorem exists_small_noise_balancingFirst_bounds {φ : ℝ → ℝ} {K₂ κ q c₅ c₆ c₇ τL σ : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
    (hσ : σ ∈ Ioc 0 (min (τL / (1 + q ^ (-κ)) - 1) 1)) :
    ∃ δBar > 0, ∀ {δ α₀ : ℝ} {N : ℕ} {xdag : X} {xReg : ℝ → X},
      δ ∈ Ioc 0 δBar →
      (0 < α₀ ∧ α₀ ≤ c₅ * δ ^ (1 / κ) ∧
        c₆ ≤ geomGridPoint α₀ q N ∧ geomGridPoint α₀ q N ≤ c₇) →
      (∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) →
      (∀ α > 0, ‖xReg (balancingParamFirst α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
        max ((1 + q ^ κ * (1 + τL / (1 - q ^ (-κ))) / σ) * φ α)
          (q ^ κ * (σ + (1 + τL / (1 - q ^ (-κ)))) * (δ / noiseLambda K₂ κ α))) ∧
      ‖xReg (balancingParamFirst α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
        (q ^ κ * ((σ + (1 + τL / (1 - q ^ (-κ)))) / σ)) *
          oracleInf φ (noiseLambda K₂ κ) δ :=
  let ⟨hσ0, hσ1, hσ_τL⟩ := sigma_mem_tuning_iff hq hσ
  exists_small_noise_bounds_of_two_branch (c₇ := c₇)
    (param := fun α₀ q N xReg lam δ ↦ balancingParamFirst α₀ q N xReg lam τL δ)
    hφ hK₂ hκ hq hc₅ hc₆ hσ0 hσ1
    (add_nonneg zero_le_one
      (div_nonneg (le_trans (by positivity) hσ_τL) (sub_pos.mpr (q_rpow_neg_lt_one' hq hκ)).le))
    fun hα₀ hδ herr hne hproper _ hα ↦
      balancingParamFirst_two_branch_le hα₀ hq hφ hK₂ hκ hσ0 hδ herr hσ_τL hne hproper hα

/-- Sharp small-noise error constant for the standard balancing principle: for any
`σ ∈ (0, min (τL / (1 + q ^ (-κ)) - 1) 1]`, there exists `δBar > 0` such that on `(0, δBar]` under
the geometric grid bounds, both the two-branch bound and the oracle inequality hold with
`c₂ = q ^ κ * ((σ + (1 + τL)) / σ)`. -/
theorem exists_small_noise_balancingStd_bounds {φ : ℝ → ℝ} {K₂ κ q c₅ c₆ c₇ τL σ : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
    (hσ : σ ∈ Ioc 0 (min (τL / (1 + q ^ (-κ)) - 1) 1)) :
    ∃ δBar > 0, ∀ {δ α₀ : ℝ} {N : ℕ} {xdag : X} {xReg : ℝ → X},
      δ ∈ Ioc 0 δBar →
      (0 < α₀ ∧ α₀ ≤ c₅ * δ ^ (1 / κ) ∧
        c₆ ≤ geomGridPoint α₀ q N ∧ geomGridPoint α₀ q N ≤ c₇) →
      (∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) →
      (∀ α > 0, ‖xReg (balancingParamStd α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
        max ((1 + q ^ κ * (1 + τL) / σ) * φ α)
          (q ^ κ * (σ + (1 + τL)) * (δ / noiseLambda K₂ κ α))) ∧
      ‖xReg (balancingParamStd α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
        (q ^ κ * ((σ + (1 + τL)) / σ)) * oracleInf φ (noiseLambda K₂ κ) δ :=
  let ⟨hσ0, hσ1, hσ_τL⟩ := sigma_mem_tuning_iff hq hσ
  exists_small_noise_bounds_of_two_branch (c₇ := c₇)
    (param := fun α₀ q N xReg lam δ ↦ balancingParamStd α₀ q N xReg lam τL δ)
    hφ hK₂ hκ hq hc₅ hc₆ hσ0 hσ1 (add_nonneg zero_le_one (le_trans (by positivity) hσ_τL))
    fun hα₀ hδ herr hne hproper _ hα ↦
      balancingParamStd_two_branch_le hα₀ hq hφ hK₂ hκ hσ0 hδ herr hσ_τL hne hproper hα

/-- Sharp small-noise error constant for the third balancing principle: for any
`σ ∈ (0, min (τL / (1 + q ^ (-κ)) - 1) 1]`, there exists `δBar > 0` such that on `(0, δBar]` under
the geometric grid bounds, both the two-branch bound and the oracle inequality hold with
`c₂ = q ^ κ * ((σ + (1 + τL)) / σ)`. -/
theorem exists_small_noise_balancingThird_bounds {φ : ℝ → ℝ} {K₂ κ q c₅ c₆ c₇ τL σ : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
    (hσ : σ ∈ Ioc 0 (min (τL / (1 + q ^ (-κ)) - 1) 1)) :
    ∃ δBar > 0, ∀ {δ α₀ : ℝ} {N : ℕ} {xdag : X} {xReg : ℝ → X},
      δ ∈ Ioc 0 δBar →
      (0 < α₀ ∧ α₀ ≤ c₅ * δ ^ (1 / κ) ∧
        c₆ ≤ geomGridPoint α₀ q N ∧ geomGridPoint α₀ q N ≤ c₇) →
      (∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) →
      (∀ α > 0, ‖xReg (balancingParamThird α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
        max ((1 + q ^ κ * (1 + τL) / σ) * φ α)
          (q ^ κ * (σ + (1 + τL)) * (δ / noiseLambda K₂ κ α))) ∧
      ‖xReg (balancingParamThird α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
        (q ^ κ * ((σ + (1 + τL)) / σ)) * oracleInf φ (noiseLambda K₂ κ) δ :=
  let ⟨hσ0, hσ1, hσ_τL⟩ := sigma_mem_tuning_iff hq hσ
  exists_small_noise_bounds_of_two_branch (c₇ := c₇)
    (param := fun α₀ q N xReg lam δ ↦ balancingParamThird α₀ q N xReg lam τL δ)
    hφ hK₂ hκ hq hc₅ hc₆ hσ0 hσ1 (add_nonneg zero_le_one (le_trans (by positivity) hσ_τL))
    fun hα₀ hδ herr hne hproper _ hα ↦
      balancingParamThird_two_branch_le hα₀ hq hφ hK₂ hκ hσ0 hδ herr hσ_τL hne hproper hα

private lemma isQuasiOptimal_of_le_deltaBar_aux {φ : ℝ → ℝ} {K₂ κ q c₅ c₆ c₇ σ c₈ : ℝ}
    {param : ℝ → ℝ → ℕ → (ℝ → X) → (ℝ → ℝ) → ℝ → ℝ}
    (hq : 1 < q) (hσ0 : 0 < σ) (hc₈0 : 0 ≤ c₈)
    (hex : ∃ δBar > 0, ∀ {δ α₀ : ℝ} {N : ℕ} {xdag : X} {xReg : ℝ → X},
      δ ∈ Ioc 0 δBar →
      (0 < α₀ ∧ α₀ ≤ c₅ * δ ^ (1 / κ) ∧
        c₆ ≤ geomGridPoint α₀ q N ∧ geomGridPoint α₀ q N ≤ c₇) →
      (∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) →
      (∀ α > 0, ‖xReg (param α₀ q N xReg (noiseLambda K₂ κ) δ) - xdag‖ ≤
        max ((1 + q ^ κ * c₈ / σ) * φ α) (q ^ κ * (σ + c₈) * (δ / noiseLambda K₂ κ α))) ∧
      ‖xReg (param α₀ q N xReg (noiseLambda K₂ κ) δ) - xdag‖ ≤
        (q ^ κ * ((σ + c₈) / σ)) * oracleInf φ (noiseLambda K₂ κ) δ) :
    ∃ δBar > 0, 0 < q ^ κ * ((σ + c₈) / σ) ∧
      ∀ {δ₀ : ℝ} {xdag : X} {xReg : ℝ → ℝ → X} {α₀ : ℝ → ℝ} {N : ℝ → ℕ},
        δ₀ ≤ δBar →
        (∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧ α₀ δ ≤ c₅ * δ ^ (1 / κ) ∧
          c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧ geomGridPoint (α₀ δ) q (N δ) ≤ c₇) →
        (∀ δ ∈ Ioc 0 δ₀, ∀ α > 0, ‖xReg α δ - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) →
        (∀ δ ∈ Ioc 0 δ₀,
          ‖xReg (param (α₀ δ) q (N δ) (fun α ↦ xReg α δ) (noiseLambda K₂ κ) δ) δ - xdag‖ ≤
            (q ^ κ * ((σ + c₈) / σ)) * oracleInf φ (noiseLambda K₂ κ) δ) ∧
        IsQuasiOptimal xdag xReg φ (noiseLambda K₂ κ) δ₀
          (fun δ ↦ param (α₀ δ) q (N δ) (fun α ↦ xReg α δ) (noiseLambda K₂ κ) δ) := by
  have hc₂ : 0 < q ^ κ * ((σ + c₈) / σ) :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hq) κ) (div_pos (by linarith) hσ0)
  obtain ⟨δBar, hδBar, hbd⟩ := hex
  refine ⟨δBar, hδBar, hc₂, fun {δ₀ xdag xReg α₀ N} hle hgrid herr ↦ ?_⟩
  have hpt : ∀ δ ∈ Ioc 0 δ₀,
      ‖xReg (param (α₀ δ) q (N δ) (fun α ↦ xReg α δ) (noiseLambda K₂ κ) δ) δ - xdag‖ ≤
        (q ^ κ * ((σ + c₈) / σ)) * oracleInf φ (noiseLambda K₂ κ) δ :=
    fun δ hδ ↦ (hbd ⟨hδ.1, hδ.2.trans hle⟩ (hgrid δ hδ) (herr δ hδ)).2
  exact ⟨hpt, _, hc₂, hpt⟩

/-- Small-noise `IsQuasiOptimal` wrapper with explicit constant `c₂ = q ^ κ * ((σ + c₈) / σ)` and
`c₈ = 1 + τL / (1 - q ^ (-κ))` for the first balancing principle. -/
theorem isQuasiOptimal_balancingParamFirst_of_le_deltaBar {φ : ℝ → ℝ} {K₂ κ q c₅ c₆ c₇ τL σ : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
    (hσ : σ ∈ Ioc 0 (min (τL / (1 + q ^ (-κ)) - 1) 1)) :
    ∃ δBar > 0, 0 < q ^ κ * ((σ + (1 + τL / (1 - q ^ (-κ)))) / σ) ∧
      ∀ {δ₀ : ℝ} {xdag : X} {xReg : ℝ → ℝ → X} {α₀ : ℝ → ℝ} {N : ℝ → ℕ},
        δ₀ ≤ δBar →
        (∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧ α₀ δ ≤ c₅ * δ ^ (1 / κ) ∧
          c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧ geomGridPoint (α₀ δ) q (N δ) ≤ c₇) →
        (∀ δ ∈ Ioc 0 δ₀, ∀ α > 0, ‖xReg α δ - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) →
        (∀ δ ∈ Ioc 0 δ₀,
          ‖xReg (balancingParamFirst (α₀ δ) q (N δ) (fun α ↦ xReg α δ)
            (noiseLambda K₂ κ) τL δ) δ - xdag‖ ≤
            (q ^ κ * ((σ + (1 + τL / (1 - q ^ (-κ)))) / σ)) *
              oracleInf φ (noiseLambda K₂ κ) δ) ∧
        IsQuasiOptimal xdag xReg φ (noiseLambda K₂ κ) δ₀
          (fun δ ↦ balancingParamFirst (α₀ δ) q (N δ) (fun α ↦ xReg α δ)
            (noiseLambda K₂ κ) τL δ) := by
  obtain ⟨hσ0, _, hσ_τL⟩ := sigma_mem_tuning_iff hq hσ
  exact isQuasiOptimal_of_le_deltaBar_aux
    (param := fun α₀ q N xReg lam δ ↦ balancingParamFirst α₀ q N xReg lam τL δ) hq hσ0
    (add_nonneg zero_le_one
      (div_nonneg (le_trans (by positivity) hσ_τL) (sub_pos.mpr (q_rpow_neg_lt_one' hq hκ)).le))
    (exists_small_noise_balancingFirst_bounds (X := X) (c₇ := c₇) hφ hK₂ hκ hq hc₅ hc₆ hσ)

/-- Small-noise `IsQuasiOptimal` wrapper with explicit constant `c₂ = q ^ κ * ((σ + (1 + τL)) / σ)`
for the standard balancing principle. -/
theorem isQuasiOptimal_balancingParamStd_of_le_deltaBar {φ : ℝ → ℝ} {K₂ κ q c₅ c₆ c₇ τL σ : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
    (hσ : σ ∈ Ioc 0 (min (τL / (1 + q ^ (-κ)) - 1) 1)) :
    ∃ δBar > 0, 0 < q ^ κ * ((σ + (1 + τL)) / σ) ∧
      ∀ {δ₀ : ℝ} {xdag : X} {xReg : ℝ → ℝ → X} {α₀ : ℝ → ℝ} {N : ℝ → ℕ},
        δ₀ ≤ δBar →
        (∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧ α₀ δ ≤ c₅ * δ ^ (1 / κ) ∧
          c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧ geomGridPoint (α₀ δ) q (N δ) ≤ c₇) →
        (∀ δ ∈ Ioc 0 δ₀, ∀ α > 0, ‖xReg α δ - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) →
        (∀ δ ∈ Ioc 0 δ₀,
          ‖xReg (balancingParamStd (α₀ δ) q (N δ) (fun α ↦ xReg α δ)
            (noiseLambda K₂ κ) τL δ) δ - xdag‖ ≤
            (q ^ κ * ((σ + (1 + τL)) / σ)) * oracleInf φ (noiseLambda K₂ κ) δ) ∧
        IsQuasiOptimal xdag xReg φ (noiseLambda K₂ κ) δ₀
          (fun δ ↦ balancingParamStd (α₀ δ) q (N δ) (fun α ↦ xReg α δ)
            (noiseLambda K₂ κ) τL δ) := by
  obtain ⟨hσ0, _, hσ_τL⟩ := sigma_mem_tuning_iff hq hσ
  exact isQuasiOptimal_of_le_deltaBar_aux
    (param := fun α₀ q N xReg lam δ ↦ balancingParamStd α₀ q N xReg lam τL δ) hq hσ0
    (add_nonneg zero_le_one (le_trans (by positivity) hσ_τL))
    (exists_small_noise_balancingStd_bounds (X := X) (c₇ := c₇) hφ hK₂ hκ hq hc₅ hc₆ hσ)

/-- Small-noise `IsQuasiOptimal` wrapper with explicit constant `c₂ = q ^ κ * ((σ + (1 + τL)) / σ)`
for the third balancing principle. -/
theorem isQuasiOptimal_balancingParamThird_of_le_deltaBar {φ : ℝ → ℝ} {K₂ κ q c₅ c₆ c₇ τL σ : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
    (hσ : σ ∈ Ioc 0 (min (τL / (1 + q ^ (-κ)) - 1) 1)) :
    ∃ δBar > 0, 0 < q ^ κ * ((σ + (1 + τL)) / σ) ∧
      ∀ {δ₀ : ℝ} {xdag : X} {xReg : ℝ → ℝ → X} {α₀ : ℝ → ℝ} {N : ℝ → ℕ},
        δ₀ ≤ δBar →
        (∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧ α₀ δ ≤ c₅ * δ ^ (1 / κ) ∧
          c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧ geomGridPoint (α₀ δ) q (N δ) ≤ c₇) →
        (∀ δ ∈ Ioc 0 δ₀, ∀ α > 0, ‖xReg α δ - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) →
        (∀ δ ∈ Ioc 0 δ₀,
          ‖xReg (balancingParamThird (α₀ δ) q (N δ) (fun α ↦ xReg α δ)
            (noiseLambda K₂ κ) τL δ) δ - xdag‖ ≤
            (q ^ κ * ((σ + (1 + τL)) / σ)) * oracleInf φ (noiseLambda K₂ κ) δ) ∧
        IsQuasiOptimal xdag xReg φ (noiseLambda K₂ κ) δ₀
          (fun δ ↦ balancingParamThird (α₀ δ) q (N δ) (fun α ↦ xReg α δ)
            (noiseLambda K₂ κ) τL δ) := by
  obtain ⟨hσ0, _, hσ_τL⟩ := sigma_mem_tuning_iff hq hσ
  exact isQuasiOptimal_of_le_deltaBar_aux
    (param := fun α₀ q N xReg lam δ ↦ balancingParamThird α₀ q N xReg lam τL δ) hq hσ0
    (add_nonneg zero_le_one (le_trans (by positivity) hσ_τL))
    (exists_small_noise_balancingThird_bounds (X := X) (c₇ := c₇) hφ hK₂ hκ hq hc₅ hc₆ hσ)

end BalancingSmallNoise

/-! ### Optimal parameter choice formulas -/

/-- Algebraic simplification of the small-noise error constant for the first balancing principle at
the minimal admissible threshold `τL = (σ + 1) * (1 + q ^ (-κ))`. -/
theorem first_balancing_error_const_eq {q κ σ : ℝ} (hq : 1 < q) (hκ : 0 < κ) (hσ : σ ≠ 0) :
    let τL := (σ + 1) * (1 + q ^ (-κ))
    let c₈ := 1 + τL / (1 - q ^ (-κ))
    q ^ κ * ((σ + c₈) / σ) = ((σ + 1) / σ) * (2 * q ^ κ / (1 - q ^ (-κ))) := by
  intro τL c₈
  have h1mr_ne : 1 - q ^ (-κ) ≠ 0 := (sub_pos.mpr (q_rpow_neg_lt_one' hq hκ)).ne'
  dsimp only [c₈, τL]
  field_simp [hσ, h1mr_ne]
  ring

/-- For `σ ∈ (0, 1]`, the first balancing principle's error constant is minimized with respect to
`σ` at `σ = 1`, yielding the lower bound `4 * q ^ κ / (1 - q ^ (-κ))`. -/
theorem first_balancing_error_const_ge_four_div {q κ σ : ℝ} (hq : 1 < q) (hκ : 0 < κ)
    (hσ : σ ∈ Ioc 0 1) :
    4 * q ^ κ / (1 - q ^ (-κ)) ≤ ((σ + 1) / σ) * (2 * q ^ κ / (1 - q ^ (-κ))) := by
  have hqκ_pos : 0 < q ^ κ := Real.rpow_pos_of_pos (zero_lt_one.trans hq) κ
  have h1mr_pos : 0 < 1 - q ^ (-κ) := sub_pos.mpr (q_rpow_neg_lt_one' hq hκ)
  have hσ_ge_two : 2 ≤ (σ + 1) / σ := by
    rw [le_div_iff₀ hσ.1]
    linarith [hσ.2]
  calc
    4 * q ^ κ / (1 - q ^ (-κ)) = 2 * (2 * q ^ κ / (1 - q ^ (-κ))) := by ring
    _ ≤ ((σ + 1) / σ) * (2 * q ^ κ / (1 - q ^ (-κ))) :=
      mul_le_mul_of_nonneg_right hσ_ge_two (div_nonneg (by positivity) h1mr_pos.le)

/-- For every `q > 1` and `κ > 0`, `4 * q ^ κ / (1 - q ^ (-κ)) ≥ 16`. -/
theorem first_balancing_four_div_ge_sixteen {q κ : ℝ} (hq : 1 < q) (hκ : 0 < κ) :
    16 ≤ 4 * q ^ κ / (1 - q ^ (-κ)) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hx_gt_one : 1 < q ^ κ := Real.one_lt_rpow hq hκ
  have h1mr_pos : 0 < 1 - q ^ (-κ) := sub_pos.mpr (q_rpow_neg_lt_one' hq hκ)
  rw [le_div_iff₀ h1mr_pos]
  have hprod : q ^ κ * q ^ (-κ) = 1 := by
    rw [← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero]
  have hsq : 0 ≤ (q ^ κ - 2) ^ 2 := sq_nonneg _
  nlinarith

/-- Combined lower bound `16 ≤ q ^ κ * ((σ + c₈) / σ)` for the first balancing principle at
`τL = (σ + 1) * (1 + q ^ (-κ))` across all `q > 1`, `κ > 0`, and `σ ∈ (0, 1]`. -/
theorem first_balancing_error_const_ge_sixteen {q κ σ : ℝ} (hq : 1 < q) (hκ : 0 < κ)
    (hσ : σ ∈ Ioc 0 1) :
    let τL := (σ + 1) * (1 + q ^ (-κ))
    let c₈ := 1 + τL / (1 - q ^ (-κ))
    16 ≤ q ^ κ * ((σ + c₈) / σ) := by
  intro τL c₈
  rw [first_balancing_error_const_eq hq hκ hσ.1.ne']
  exact (first_balancing_four_div_ge_sixteen hq hκ).trans
    (first_balancing_error_const_ge_four_div hq hκ hσ)

/-- Optimal parameter choice for the first balancing principle: at `σ = 1` and `q ^ κ = 2`, the
threshold is `τL = 3` and the small-noise error constant achieves `c₂ = 16`. -/
theorem first_balancing_optimal_choice {q κ : ℝ} (hq : 0 < q) (hopt : q ^ κ = 2) :
    let σ : ℝ := 1
    let τL := (σ + 1) * (1 + q ^ (-κ))
    let c₈ := 1 + τL / (1 - q ^ (-κ))
    τL = 3 ∧ q ^ κ * ((σ + c₈) / σ) = 16 := by
  intro σ τL c₈
  have hneg : q ^ (-κ) = 1 / 2 := by
    rw [Real.rpow_neg hq.le, hopt, one_div]
  dsimp only [σ, τL, c₈]
  rw [hopt, hneg]
  norm_num

/-- Algebraic simplification of the small-noise error constant for the standard and third balancing
principles at `τL = (σ + 1) * (1 + q ^ (-κ))` (`c₈ = 1 + τL`). -/
theorem std_balancing_error_const_eq {q κ σ : ℝ} (hσ : σ ≠ 0) :
    let τL := (σ + 1) * (1 + q ^ (-κ))
    let c₈ := 1 + τL
    q ^ κ * ((σ + c₈) / σ) = q ^ κ * ((σ + 1) / σ) * (2 + q ^ (-κ)) := by
  intro τL c₈
  dsimp only [c₈, τL]
  field_simp [hσ]
  ring

/-- For `q > 1` and `σ ∈ (0, 1]`, the standard and third balancing error constant at
`τL = (σ + 1) * (1 + q ^ (-κ))` is at least `2 * (2 * q ^ κ + 1)`. -/
theorem std_balancing_error_const_ge {q κ σ : ℝ} (hq : 1 < q) (hσ : σ ∈ Ioc 0 1) :
    let τL := (σ + 1) * (1 + q ^ (-κ))
    let c₈ := 1 + τL
    2 * (2 * q ^ κ + 1) ≤ q ^ κ * ((σ + c₈) / σ) := by
  intro τL c₈
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hprod : q ^ κ * q ^ (-κ) = 1 := by
    rw [← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero]
  have hσ_ge_two : 2 ≤ (σ + 1) / σ := (le_div_iff₀ hσ.1).mpr (by linarith [hσ.2])
  have hpos : 0 ≤ q ^ κ * (2 + q ^ (-κ)) :=
    mul_nonneg (Real.rpow_nonneg hq_pos.le κ)
      (by linarith [Real.rpow_pos_of_pos hq_pos (-κ)])
  rw [std_balancing_error_const_eq hσ.1.ne']
  calc
    2 * (2 * q ^ κ + 1) = 2 * (q ^ κ * (2 + q ^ (-κ))) := by
      calc
        2 * (2 * q ^ κ + 1) = 2 * (2 * q ^ κ + q ^ κ * q ^ (-κ)) := by rw [hprod]
        _ = 2 * (q ^ κ * (2 + q ^ (-κ))) := by ring
    _ ≤ ((σ + 1) / σ) * (q ^ κ * (2 + q ^ (-κ))) := mul_le_mul_of_nonneg_right hσ_ge_two hpos
    _ = q ^ κ * ((σ + 1) / σ) * (2 + q ^ (-κ)) := by ring

/-- At `σ = 1`, the standard and third balancing principles achieve `c₂ = 2 * (2 * q ^ κ + 1)` with
optimal threshold `τL = 2 * (1 + q ^ (-κ))`. -/
theorem std_balancing_error_const_at_one {q κ : ℝ} (hq : 0 < q) :
    let σ : ℝ := 1
    let τL := (σ + 1) * (1 + q ^ (-κ))
    let c₈ := 1 + τL
    τL = 2 * (1 + q ^ (-κ)) ∧ q ^ κ * ((σ + c₈) / σ) = 2 * (2 * q ^ κ + 1) := by
  intro σ τL c₈
  have hprod : q ^ κ * q ^ (-κ) = 1 := by
    rw [← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero]
  dsimp only [σ, τL, c₈]
  refine ⟨by ring, ?_⟩
  calc
    q ^ κ * ((1 + (1 + (1 + 1) * (1 + q ^ (-κ)))) / 1)
        = 4 * q ^ κ + 2 * (q ^ κ * q ^ (-κ)) := by ring
    _ = 2 * (2 * q ^ κ + 1) := by rw [hprod]; ring

/-- For `q > 1` and `κ > 0`, the `σ = 1` threshold satisfies `2 * (1 + q ^ (-κ)) < 4`. -/
theorem std_balancing_tauL_opt_lt_four {q κ : ℝ} (hq : 1 < q) (hκ : 0 < κ) :
    2 * (1 + q ^ (-κ)) < 4 := by
  linarith [q_rpow_neg_lt_one' hq hκ]

/-- As the grid spacing approaches `1` (`q → 1⁺`), the optimal error constant
`2 * (2 * q ^ κ + 1)` for the standard and third balancing principles converges to `6`. -/
theorem tendsto_std_balancing_opt_const_six (κ : ℝ) :
    Tendsto (fun q : ℝ ↦ 2 * (2 * q ^ κ + 1)) (𝓝[>] 1) (𝓝 6) := by
  have hcont : ContinuousAt (fun q : ℝ ↦ 2 * (2 * q ^ κ + 1)) 1 := by
    fun_prop (disch := norm_num)
  have hval : (2 : ℝ) * (2 * (1 : ℝ) ^ κ + 1) = 6 := by simp; norm_num
  simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Classical grid-independent Lepskiĭ threshold `τL = 4` (`σ = 1`, `c₈ = 5`) yields error constant
`6 * q ^ κ` for the standard and third balancing principles. -/
theorem std_balancing_lepskii_four (q κ : ℝ) :
    let σ : ℝ := 1
    let τL : ℝ := 4
    let c₈ := 1 + τL
    q ^ κ * ((σ + c₈) / σ) = 6 * q ^ κ := by
  norm_num
  ring

/-! ### Balancing-point existence and equivalence with quasi-optimality -/

/-- Existence of an exact balancing point for `λ(α) = α ^ κ / K₂`: for every index function `φ` and
`K₂, κ, δ > 0`, there exists `αPlus > 0` such that `φ αPlus = δ / noiseLambda K₂ κ αPlus`. -/
theorem exists_balance_point {φ : ℝ → ℝ} {K₂ κ δ : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ αPlus > 0, φ αPlus = δ / noiseLambda K₂ κ αPlus := by
  have hlam := isIndexFunction_noiseLambda hK₂ hκ
  set g : ℝ → ℝ := fun α ↦ φ α * noiseLambda K₂ κ α
  have hg_idx : IsIndexFunction g := hφ.mul hlam
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg_idx.tendsto_zero δ hδ
  set a := min (1 / 2) (η / 2)
  have ha_pos : 0 < a := lt_min (by positivity) (half_pos hη_pos)
  have hga_lt : g a < δ := by
    have hdist : dist a 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hη_pos)
    have hd := hη ha_pos hdist
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hg_idx.pos ha_pos)] at hd
  set b := max 1 ((δ * K₂ / φ 1) ^ (1 / κ))
  have hb_ge_one : 1 ≤ b := le_max_left _ _
  have hb_pos : 0 < b := zero_lt_one.trans_le hb_ge_one
  have hab : a ≤ b := (min_le_left _ _).trans (by linarith)
  have hδ_le_gb : δ ≤ g b := by
    have hφ1_pos : 0 < φ 1 := hφ.pos zero_lt_one
    have hφ_lb : φ 1 ≤ φ b := hφ.monotoneOn zero_lt_one hb_pos hb_ge_one
    have hb_pow : δ * K₂ / φ 1 ≤ b ^ κ := by
      have hbase_pos : 0 < δ * K₂ / φ 1 := div_pos (mul_pos hδ hK₂) hφ1_pos
      have hle : (δ * K₂ / φ 1) ^ (1 / κ) ≤ b := le_max_right _ _
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hle hκ.le
      rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hκ.ne', Real.rpow_one] at hr
    have hlam_lb : δ / φ 1 ≤ noiseLambda K₂ κ b := by
      rw [noiseLambda_def]
      have hm := div_le_div_of_nonneg_right hb_pow hK₂.le
      have hsimp : (δ * K₂ / φ 1) / K₂ = δ / φ 1 := by field_simp [hK₂.ne']
      rwa [hsimp] at hm
    calc
      δ = φ 1 * (δ / φ 1) := by field_simp [hφ1_pos.ne']
      _ ≤ φ b * noiseLambda K₂ κ b :=
        mul_le_mul hφ_lb hlam_lb (div_nonneg hδ.le hφ1_pos.le) (hφ.nonneg hb_pos)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hg_idx.continuousOn.mono fun x hx ↦ ha_pos.trans_le hx.1
  obtain ⟨αPlus, hαPlus_mem, hαPlus_eq⟩ :=
    intermediate_value_Icc hab hg_cont ⟨hga_lt.le, hδ_le_gb⟩
  have hαPlus_pos : 0 < αPlus := ha_pos.trans_le hαPlus_mem.1
  refine ⟨αPlus, hαPlus_pos, ?_⟩
  exact (eq_div_iff (noiseLambda_pos hK₂ κ hαPlus_pos).ne').mpr hαPlus_eq

/-- Two-sided sandwich between `oracleInf φ lam δ` and `φ αPlus` at any balancing point
`φ αPlus = δ / lam αPlus` (`αPlus > 0`): `φ αPlus ≤ oracleInf φ lam δ ≤ 2 * φ αPlus`. -/
theorem balance_point_le_oracleInf_and_le_two_mul {φ lam : ℝ → ℝ} {δ αPlus : ℝ}
    (hφ : IsIndexFunction φ) (hlam : IsIndexFunction lam) (hδ : 0 ≤ δ) (hαPlus : 0 < αPlus)
    (hbal : φ αPlus = δ / lam αPlus) :
    φ αPlus ≤ oracleInf φ lam δ ∧ oracleInf φ lam δ ≤ 2 * φ αPlus := by
  refine ⟨le_oracleInf fun α hα ↦ ?_, ?_⟩
  · rcases le_total αPlus α with hle | hle
    · calc
        φ αPlus ≤ φ α := hφ.monotoneOn hαPlus hα hle
        _ ≤ φ α + δ / lam α := le_add_of_nonneg_right (div_nonneg hδ (hlam.nonneg hα))
    · calc
        φ αPlus = δ / lam αPlus := hbal
        _ ≤ δ / lam α :=
          div_le_div_of_nonneg_left hδ (hlam.pos hα) (hlam.monotoneOn hα hαPlus hle)
        _ ≤ φ α + δ / lam α := le_add_of_nonneg_left (hφ.nonneg hα)
  · calc
      oracleInf φ lam δ ≤ φ αPlus + δ / lam αPlus := oracleInf_le hαPlus hφ hlam hδ
      _ = 2 * φ αPlus := by linarith

/-- Equivalence between `IsQuasiOptimal` and the balancing-point error bound whenever a balancing
point exists for each `δ ∈ (0, δ₀]`. -/
theorem isQuasiOptimal_iff_forall_balance_point_of_exists {X : Type*} [SeminormedAddCommGroup X]
    {xdag : X} {xReg : ℝ → ℝ → X} {φ lam : ℝ → ℝ} {δ₀ : ℝ} {αStar : ℝ → ℝ}
    (hφ : IsIndexFunction φ) (hlam : IsIndexFunction lam)
    (hex : ∀ δ ∈ Ioc 0 δ₀, ∃ αPlus > 0, φ αPlus = δ / lam αPlus) :
    IsQuasiOptimal xdag xReg φ lam δ₀ αStar ↔
      ∃ c₂ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ αPlus > 0, φ αPlus = δ / lam αPlus →
        ‖xReg (αStar δ) δ - xdag‖ ≤ c₂ * φ αPlus := by
  refine ⟨fun ⟨c₂, hc₂_pos, hc₂⟩ ↦ ⟨2 * c₂, by positivity, fun δ hδ αPlus hαPlus hbal ↦ ?_⟩,
    fun ⟨c₂, hc₂_pos, hc₂⟩ ↦ ⟨c₂, hc₂_pos, fun δ hδ ↦ ?_⟩⟩
  · have h2 := (balance_point_le_oracleInf_and_le_two_mul hφ hlam hδ.1.le hαPlus hbal).2
    calc
      ‖xReg (αStar δ) δ - xdag‖ ≤ c₂ * oracleInf φ lam δ := hc₂ δ hδ
      _ ≤ c₂ * (2 * φ αPlus) := mul_le_mul_of_nonneg_left h2 hc₂_pos.le
      _ = (2 * c₂) * φ αPlus := by ring
  · obtain ⟨αPlus, hαPlus, hbal⟩ := hex δ hδ
    have h1 := (balance_point_le_oracleInf_and_le_two_mul hφ hlam hδ.1.le hαPlus hbal).1
    exact (hc₂ δ hδ αPlus hαPlus hbal).trans (mul_le_mul_of_nonneg_left h1 hc₂_pos.le)

/-- For `λ = noiseLambda K₂ κ` (`K₂, κ > 0`), quasi-optimality on `(0, δ₀]` is unconditionally
equivalent to the balancing-point bound `‖xReg (αStar δ) δ - xdag‖ ≤ c₂ * φ αPlus` at
`φ αPlus = δ / noiseLambda K₂ κ αPlus`. -/
theorem isQuasiOptimal_noiseLambda_iff_forall_balance_point {X : Type*} [SeminormedAddCommGroup X]
    {xdag : X} {xReg : ℝ → ℝ → X} {φ : ℝ → ℝ} {K₂ κ δ₀ : ℝ} {αStar : ℝ → ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) :
    IsQuasiOptimal xdag xReg φ (noiseLambda K₂ κ) δ₀ αStar ↔
      ∃ c₂ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ αPlus > 0, φ αPlus = δ / noiseLambda K₂ κ αPlus →
        ‖xReg (αStar δ) δ - xdag‖ ≤ c₂ * φ αPlus :=
  isQuasiOptimal_iff_forall_balance_point_of_exists hφ (isIndexFunction_noiseLambda hK₂ hκ)
    fun _ hδ ↦ exists_balance_point hφ hK₂ hκ hδ.1

private lemma max_two_branch_le_at_balance {q κ σ c₈ φa da : ℝ}
    (hq : 1 < q) (hκ : 0 < κ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hc₈ : 0 ≤ c₈)
    (hφa : 0 ≤ φa) (hbal : φa = da) :
    max ((1 + q ^ κ * c₈ / σ) * φa) (q ^ κ * (σ + c₈) * da) ≤
      (q ^ κ * ((σ + c₈) / σ)) * φa := by
  subst hbal
  have hqκ_ge_one : 1 ≤ q ^ κ := Real.one_le_rpow hq.le hκ.le
  have hqκ_pos : 0 < q ^ κ := zero_lt_one.trans_le hqκ_ge_one
  refine max_le (mul_le_mul_of_nonneg_right ?_ hφa) (mul_le_mul_of_nonneg_right ?_ hφa)
  · have hsplit : q ^ κ * ((σ + c₈) / σ) = q ^ κ + q ^ κ * c₈ / σ := by field_simp [hσ0.ne']
    linarith
  · have hdiv : σ + c₈ ≤ (σ + c₈) / σ := by
      simpa only [div_one] using div_le_div_of_nonneg_left (by linarith) hσ0 hσ1
    exact mul_le_mul_of_nonneg_left hdiv hqκ_pos.le

/-- Balancing-point form of the small-noise bound for the first balancing principle: when `M_δ` is
nonempty and proper, `‖xReg balancingParamFirst - xdag‖ ≤ (q ^ κ * ((σ + c₈) / σ)) * φ αPlus`
at any balancing point `φ αPlus = δ / noiseLambda K₂ κ αPlus`, without losing a factor of `2`. -/
theorem balancingParamFirst_le_balance_point {X : Type*} [SeminormedAddCommGroup X]
    {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {φ : ℝ → ℝ} {K₂ κ σ τL δ αPlus : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ : σ ∈ Ioc 0 1) (hδ : 0 ≤ δ)
    (herr : ∀ β > 0, ‖xReg β - xdag‖ ≤ φ β + δ / noiseLambda K₂ κ β)
    (hτL : (σ + 1) * (1 + q ^ (-κ)) ≤ τL)
    (hne : (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).Nonempty)
    (hproper : oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ≠ geomGrid α₀ q N)
    (hαPlus : 0 < αPlus) (hbal : φ αPlus = δ / noiseLambda K₂ κ αPlus) :
    let c₈ := 1 + τL / (1 - q ^ (-κ))
    ‖xReg (balancingParamFirst α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
      (q ^ κ * ((σ + c₈) / σ)) * φ αPlus := by
  intro c₈
  have hσ0 := hσ.1
  have hτL0 : 0 ≤ τL := le_trans (by positivity) hτL
  have hc₈0 : 0 ≤ c₈ :=
    add_nonneg zero_le_one (div_nonneg hτL0 (sub_pos.mpr (q_rpow_neg_lt_one' hq hκ)).le)
  exact (balancingParamFirst_two_branch_le hα₀ hq hφ hK₂ hκ hσ0 hδ herr hτL hne hproper
    hαPlus).trans (max_two_branch_le_at_balance hq hκ hσ0 hσ.2 hc₈0 (hφ.nonneg hαPlus) hbal)

/-- Balancing-point form of the small-noise bound for the standard balancing principle: when `M_δ`
is nonempty and proper, `‖xReg balancingParamStd - xdag‖ ≤ (q ^ κ * ((σ + (1 + τL)) / σ)) * φ αPlus`
at any balancing point `φ αPlus = δ / noiseLambda K₂ κ αPlus`. -/
theorem balancingParamStd_le_balance_point {X : Type*} [SeminormedAddCommGroup X]
    {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {φ : ℝ → ℝ} {K₂ κ σ τL δ αPlus : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ : σ ∈ Ioc 0 1) (hδ : 0 ≤ δ)
    (herr : ∀ β > 0, ‖xReg β - xdag‖ ≤ φ β + δ / noiseLambda K₂ κ β)
    (hτL : (σ + 1) * (1 + q ^ (-κ)) ≤ τL)
    (hne : (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).Nonempty)
    (hproper : oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ≠ geomGrid α₀ q N)
    (hαPlus : 0 < αPlus) (hbal : φ αPlus = δ / noiseLambda K₂ κ αPlus) :
    let c₈ := 1 + τL
    ‖xReg (balancingParamStd α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
      (q ^ κ * ((σ + c₈) / σ)) * φ αPlus := by
  intro c₈
  have hσ0 := hσ.1
  have hc₈0 : 0 ≤ c₈ := add_nonneg zero_le_one (le_trans (by positivity) hτL)
  exact (balancingParamStd_two_branch_le hα₀ hq hφ hK₂ hκ hσ0 hδ herr hτL hne hproper
    hαPlus).trans (max_two_branch_le_at_balance hq hκ hσ0 hσ.2 hc₈0 (hφ.nonneg hαPlus) hbal)

/-- Balancing-point form of the small-noise bound for the third balancing principle: when `M_δ` is
nonempty and proper, `‖xReg balancingParamThird - xdag‖ ≤ (q ^ κ * ((σ + (1 + τL)) / σ)) * φ αPlus`
at any balancing point `φ αPlus = δ / noiseLambda K₂ κ αPlus`. -/
theorem balancingParamThird_le_balance_point {X : Type*} [SeminormedAddCommGroup X]
    {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {φ : ℝ → ℝ} {K₂ κ σ τL δ αPlus : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ : σ ∈ Ioc 0 1) (hδ : 0 ≤ δ)
    (herr : ∀ β > 0, ‖xReg β - xdag‖ ≤ φ β + δ / noiseLambda K₂ κ β)
    (hτL : (σ + 1) * (1 + q ^ (-κ)) ≤ τL)
    (hne : (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).Nonempty)
    (hproper : oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ≠ geomGrid α₀ q N)
    (hαPlus : 0 < αPlus) (hbal : φ αPlus = δ / noiseLambda K₂ κ αPlus) :
    let c₈ := 1 + τL
    ‖xReg (balancingParamThird α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
      (q ^ κ * ((σ + c₈) / σ)) * φ αPlus := by
  intro c₈
  have hσ0 := hσ.1
  have hc₈0 : 0 ≤ c₈ := add_nonneg zero_le_one (le_trans (by positivity) hτL)
  exact (balancingParamThird_two_branch_le hα₀ hq hφ hK₂ hκ hσ0 hδ herr hτL hne hproper
    hαPlus).trans (max_two_branch_le_at_balance hq hκ hσ0 hσ.2 hc₈0 (hφ.nonneg hαPlus) hbal)

end Papers.arxiv_2012_11216
