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

public import Papers.arxiv_2012_11216.BalancingSets

/-!
# Interval Oracle Inequalities and Quasi-Optimality of Balancing Principles

This module formalizes the interval oracle inequalities on $[\alpha_0, \alpha_N]$ (without grid
endpoint assumptions) and uniform quasi-optimality on $(0, \delta_0]$ for all three Lepskiĭ
balancing principles ($H_\delta$, $\widetilde{H}_\delta$, $\widehat{H}_\delta$) from Section 3.2
and Section 3.3 of `arXiv:2012.11216v1`.

## Main declarations

* `Papers.arxiv_2012_11216.balancingParamFirst_le_oracleInfOn`,
  `Papers.arxiv_2012_11216.balancingParamStd_le_oracleInfOn`,
  `Papers.arxiv_2012_11216.balancingParamThird_le_oracleInfOn`: interval oracle bounds on
  $[\alpha_0, \alpha_N]$.
* `Papers.arxiv_2012_11216.fullQuasiOptConst`,
  `Papers.arxiv_2012_11216.balancingFirst_le_oracleInf`,
  `Papers.arxiv_2012_11216.balancingStd_le_oracleInf`,
  `Papers.arxiv_2012_11216.balancingThird_le_oracleInf`: uniform-constant oracle inequalities on
  $(0, \delta_0]$ covering all three oracle-set cases.
* `Papers.arxiv_2012_11216.isQuasiOptimal_balancingParamFirst`,
  `Papers.arxiv_2012_11216.isQuasiOptimal_balancingParamStd`,
  `Papers.arxiv_2012_11216.isQuasiOptimal_balancingParamThird`: quasi-optimality of the three
  balancing principles.

## Source correspondence

* `hhmp.tex`, Section 3.2, Theorem 2 (,
  lines 1028–1206) and Remark 3 (, lines 1224–1233):
  `fullQuasiOptConst`, `balancingFirst_le_oracleInf`, `balancingStd_le_oracleInf`,
  `balancingThird_le_oracleInf`, `isQuasiOptimal_balancingParamFirst`,
  `isQuasiOptimal_balancingParamStd`, `isQuasiOptimal_balancingParamThird`.
* `hhmp.tex`, Section 3.3, Corollary 1
  (, lines 1310–1365):
  `balancingParamFirst_le_oracleInfOn`, `balancingParamStd_le_oracleInfOn`,
  `balancingParamThird_le_oracleInfOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2012_11216

section BalancingQuasiOpt

variable {X : Type*} [SeminormedAddCommGroup X]

private lemma q_rpow_neg_lt_one {q κ : ℝ} (hq : 1 < q) (hκ : 0 < κ) :
    q ^ (-κ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hκ)

private lemma tuning_sigma_spec {q κ τL : ℝ} (hq : 1 < q)
    (hτL : 1 + q ^ (-κ) < τL) :
    let σ := min (τL / (1 + q ^ (-κ)) - 1) 1
    0 < σ ∧ σ ≤ 1 ∧ (σ + 1) * (1 + q ^ (-κ)) ≤ τL := by
  intro σ
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have h1q_pos : 0 < 1 + q ^ (-κ) := by linarith [Real.rpow_pos_of_pos hq_pos (-κ)]
  have hdiv_gt : 1 < τL / (1 + q ^ (-κ)) := (one_lt_div h1q_pos).mpr hτL
  have hσ_pos : 0 < σ := lt_min (sub_pos.mpr hdiv_gt) zero_lt_one
  have hσ_le_one : σ ≤ 1 := min_le_right _ _
  have hσ_le_div : σ + 1 ≤ τL / (1 + q ^ (-κ)) := by
    have hmin : σ ≤ τL / (1 + q ^ (-κ)) - 1 := min_le_left _ _
    linarith
  exact ⟨hσ_pos, hσ_le_one, (le_div_iff₀ h1q_pos).mp hσ_le_div⟩

/-- Abstract two-branch pointwise bound when the oracle set is nonempty and strictly contained in
the geometric grid. -/
theorem two_branch_bound_of_proper_oracleSet {E α₀ q : ℝ} {N : ℕ} {φ : ℝ → ℝ}
    {K₂ κ σ c₈ δ αStar : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ : 0 < σ) (hc₈ : 0 ≤ c₈) (hδ : 0 ≤ δ)
    (hne : (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).Nonempty)
    (hproper : oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ≠ geomGrid α₀ q N)
    (hsub : ∀ β ∈ oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ, β ≤ αStar)
    (hstep : ∀ β ∈ geomGrid α₀ q N, β ≤ αStar → E ≤ φ β + c₈ * (δ / noiseLambda K₂ κ β))
    {α : ℝ} (hα : 0 < α) :
    E ≤ max ((1 + q ^ κ * c₈ / σ) * φ α) (q ^ κ * (σ + c₈) * (δ / noiseLambda K₂ κ α)) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqκ_pos : 0 < q ^ κ := Real.rpow_pos_of_pos hq_pos κ
  have hlam := isIndexFunction_noiseLambda hK₂ hκ
  set αPlus := (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).max' hne
  have hmem : αPlus ∈ oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ := Finset.max'_mem _ hne
  have hgrid : αPlus ∈ geomGrid α₀ q N := (mem_oracleSet_iff.mp hmem).1
  obtain ⟨hαPlus_pos, hlow, hhigh⟩ :=
    oracleSet_max'_two_sided hα₀ hq hφ hlam hσ hδ hne hproper
  have hE_le : E ≤ φ αPlus + c₈ * (δ / noiseLambda K₂ κ αPlus) :=
    hstep αPlus hgrid (hsub αPlus hmem)
  rcases le_total α (q * αPlus) with hα_le | hα_ge
  · refine le_max_of_le_right ?_
    have hlam_le : noiseLambda K₂ κ α ≤ q ^ κ * noiseLambda K₂ κ αPlus := by
      calc
        noiseLambda K₂ κ α ≤ noiseLambda K₂ κ (q * αPlus) :=
          hlam.monotoneOn hα (mul_pos hq_pos hαPlus_pos) hα_le
        _ = q ^ κ * noiseLambda K₂ κ αPlus := noiseLambda_mul hq_pos.le hαPlus_pos.le
    have hdiv_le : δ / noiseLambda K₂ κ αPlus ≤ q ^ κ * (δ / noiseLambda K₂ κ α) := by
      calc
        δ / noiseLambda K₂ κ αPlus
            = q ^ κ * (δ / (q ^ κ * noiseLambda K₂ κ αPlus)) := by
              rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hqκ_pos.ne']
        _ ≤ q ^ κ * (δ / noiseLambda K₂ κ α) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hδ (noiseLambda_pos hK₂ κ hα) hlam_le) hqκ_pos.le
    calc
      E ≤ (σ + c₈) * (δ / noiseLambda K₂ κ αPlus) := by linarith
      _ ≤ (σ + c₈) * (q ^ κ * (δ / noiseLambda K₂ κ α)) :=
        mul_le_mul_of_nonneg_left hdiv_le (by linarith)
      _ = q ^ κ * (σ + c₈) * (δ / noiseLambda K₂ κ α) := by ring
  · refine le_max_of_le_left ?_
    have hqα_pos : 0 < q * αPlus := mul_pos hq_pos hαPlus_pos
    have hdiv_αPlus : δ / noiseLambda K₂ κ αPlus ≤ (q ^ κ / σ) * φ (q * αPlus) := by
      have hrel : δ / noiseLambda K₂ κ αPlus =
          q ^ κ * (δ / noiseLambda K₂ κ (q * αPlus)) := by
        rw [noiseLambda_mul hq_pos.le hαPlus_pos.le, div_mul_eq_div_div_swap,
          mul_div_cancel₀ _ hqκ_pos.ne']
      rw [hrel]
      calc
        q ^ κ * (δ / noiseLambda K₂ κ (q * αPlus))
            ≤ q ^ κ * ((1 / σ) * φ (q * αPlus)) :=
          mul_le_mul_of_nonneg_left hhigh hqκ_pos.le
        _ = (q ^ κ / σ) * φ (q * αPlus) := by ring
    have hφ_step : φ αPlus ≤ φ (q * αPlus) :=
      hφ.monotoneOn hαPlus_pos hqα_pos (le_mul_of_one_le_left hαPlus_pos.le hq.le)
    have hφ_α : φ (q * αPlus) ≤ φ α := hφ.monotoneOn hqα_pos hα hα_ge
    have hc₈_mul : c₈ * (δ / noiseLambda K₂ κ αPlus) ≤ (q ^ κ * c₈ / σ) * φ (q * αPlus) := by
      have hm := mul_le_mul_of_nonneg_left hdiv_αPlus hc₈
      calc
        c₈ * (δ / noiseLambda K₂ κ αPlus) ≤ c₈ * ((q ^ κ / σ) * φ (q * αPlus)) := hm
        _ = (q ^ κ * c₈ / σ) * φ (q * αPlus) := by ring
    have hcoeff_nonneg : 0 ≤ 1 + q ^ κ * c₈ / σ := by positivity
    calc
      E ≤ (1 + q ^ κ * c₈ / σ) * φ (q * αPlus) := by linarith
      _ ≤ (1 + q ^ κ * c₈ / σ) * φ α := mul_le_mul_of_nonneg_left hφ_α hcoeff_nonneg

/-- Upper bound of the two-branch maximum by `(q ^ κ * ((σ + c₈) / σ)) * (φa + da)`. -/
theorem max_two_branch_le_oracle_term {q κ σ c₈ φa da : ℝ}
    (hq : 1 < q) (hκ : 0 < κ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hc₈ : 0 ≤ c₈)
    (hφa : 0 ≤ φa) (hda : 0 ≤ da) :
    max ((1 + q ^ κ * c₈ / σ) * φa) (q ^ κ * (σ + c₈) * da) ≤
      (q ^ κ * ((σ + c₈) / σ)) * (φa + da) := by
  have hqκ_ge_one : 1 ≤ q ^ κ := Real.one_le_rpow hq.le hκ.le
  have hqκ_pos : 0 < q ^ κ := zero_lt_one.trans_le hqκ_ge_one
  have hC_nonneg : 0 ≤ q ^ κ * ((σ + c₈) / σ) := by positivity
  refine max_le ?_ ?_
  · have hcoeff : 1 + q ^ κ * c₈ / σ ≤ q ^ κ * ((σ + c₈) / σ) := by
      have hsplit : q ^ κ * ((σ + c₈) / σ) = q ^ κ + q ^ κ * c₈ / σ := by
        field_simp [hσ0.ne']
      linarith
    calc
      (1 + q ^ κ * c₈ / σ) * φa ≤ (q ^ κ * ((σ + c₈) / σ)) * φa :=
        mul_le_mul_of_nonneg_right hcoeff hφa
      _ ≤ (q ^ κ * ((σ + c₈) / σ)) * (φa + da) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hda) hC_nonneg
  · have hcoeff : q ^ κ * (σ + c₈) ≤ q ^ κ * ((σ + c₈) / σ) := by
      have hdiv : σ + c₈ ≤ (σ + c₈) / σ := by
        calc
          σ + c₈ = (σ + c₈) / 1 := (div_one _).symm
          _ ≤ (σ + c₈) / σ := div_le_div_of_nonneg_left (by linarith) hσ0 hσ1
      exact mul_le_mul_of_nonneg_left hdiv hqκ_pos.le
    calc
      q ^ κ * (σ + c₈) * da ≤ (q ^ κ * ((σ + c₈) / σ)) * da :=
        mul_le_mul_of_nonneg_right hcoeff hda
      _ ≤ (q ^ κ * ((σ + c₈) / σ)) * (φa + da) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hφa) hC_nonneg

private lemma interval_oracle_bound_of_abstract {E α₀ q : ℝ} {N : ℕ} {φ : ℝ → ℝ}
    {K₂ κ σ c₈ δ αStar : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hc₈ : 1 ≤ c₈) (hδ : 0 ≤ δ)
    (hStar_mem : αStar ∈ geomGrid α₀ q N)
    (hα₀_le_Star : α₀ ≤ αStar)
    (hsub : oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ⊆ geomGrid α₀ q N ∧
      ∀ β ∈ oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ, β ≤ αStar)
    (hstep : ∀ β ∈ geomGrid α₀ q N, β ≤ αStar → E ≤ φ β + c₈ * (δ / noiseLambda K₂ κ β)) :
    E ≤ (q ^ κ * ((σ + c₈) / σ)) *
      oracleInfOn (Icc α₀ (geomGridPoint α₀ q N)) φ (noiseLambda K₂ κ) δ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqκ_ge_one : 1 ≤ q ^ κ := Real.one_le_rpow hq.le hκ.le
  have hqκ_pos : 0 < q ^ κ := zero_lt_one.trans_le hqκ_ge_one
  have hlam := isIndexFunction_noiseLambda hK₂ hκ
  set C := q ^ κ * ((σ + c₈) / σ)
  have hC_pos : 0 < C := by positivity
  have hI_ne : (Icc α₀ (geomGridPoint α₀ q N)).Nonempty :=
    ⟨α₀, left_mem_Icc.mpr (by
      simpa only [geomGridPoint_zero] using
        (geomGridPoint_le_iff hα₀ hq).mpr (Nat.zero_le N))⟩
  suffices hpt : ∀ α ∈ Icc α₀ (geomGridPoint α₀ q N),
      E ≤ C * (φ α + δ / noiseLambda K₂ κ α) by
    have hdiv : ∀ α ∈ Icc α₀ (geomGridPoint α₀ q N),
        E / C ≤ φ α + δ / noiseLambda K₂ κ α :=
      fun α hα ↦ (div_le_iff₀ hC_pos).mpr (by linarith [hpt α hα])
    have hinf := le_oracleInfOn hI_ne hdiv
    have hmul := (div_le_iff₀ hC_pos).mp hinf
    linarith
  intro α hα
  have hα_pos : 0 < α := hα₀.trans_le hα.1
  by_cases hne : (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).Nonempty
  · by_cases hproper : oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ = geomGrid α₀ q N
    · -- Case (ii): `M_δ = Δ_δ`, so `α_N ∈ M_δ` and `α_* = α_N`.
      have hαN_oracle : geomGridPoint α₀ q N ∈ oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ := by
        rw [hproper]
        exact geomGridPoint_mem_geomGrid le_rfl
      have hαN_le_Star : geomGridPoint α₀ q N ≤ αStar := hsub.2 _ hαN_oracle
      have hStar_le_αN : αStar ≤ geomGridPoint α₀ q N :=
        (mem_Icc_of_mem_geomGrid hα₀ hq hStar_mem).2
      have hStar_eq : αStar = geomGridPoint α₀ q N := le_antisymm hStar_le_αN hαN_le_Star
      have hαN_low : φ (geomGridPoint α₀ q N) ≤
          σ * (δ / noiseLambda K₂ κ (geomGridPoint α₀ q N)) :=
        (mem_oracleSet_iff.mp hαN_oracle).2
      have hE_N : E ≤ φ (geomGridPoint α₀ q N) +
          c₈ * (δ / noiseLambda K₂ κ (geomGridPoint α₀ q N)) :=
        hstep (geomGridPoint α₀ q N) (geomGridPoint_mem_geomGrid le_rfl) hαN_le_Star
      have hαN_pos : 0 < geomGridPoint α₀ q N := geomGridPoint_pos hα₀ hq_pos N
      have hdiv_le : δ / noiseLambda K₂ κ (geomGridPoint α₀ q N) ≤ δ / noiseLambda K₂ κ α :=
        div_le_div_of_nonneg_left hδ (noiseLambda_pos hK₂ κ hα_pos)
          (hlam.monotoneOn hα_pos hαN_pos hα.2)
      have hcoeff : σ + c₈ ≤ C := by
        have h1 : σ + c₈ ≤ (σ + c₈) / σ := by
          calc
            σ + c₈ = (σ + c₈) / 1 := (div_one _).symm
            _ ≤ (σ + c₈) / σ := div_le_div_of_nonneg_left (by linarith) hσ0 hσ1
        calc
          σ + c₈ = 1 * (σ + c₈) := (one_mul _).symm
          _ ≤ q ^ κ * ((σ + c₈) / σ) :=
            mul_le_mul hqκ_ge_one h1 (by linarith) hqκ_pos.le
      calc
        E ≤ (σ + c₈) * (δ / noiseLambda K₂ κ (geomGridPoint α₀ q N)) := by linarith
        _ ≤ C * (δ / noiseLambda K₂ κ α) :=
          mul_le_mul hcoeff hdiv_le
            (div_nonneg hδ (noiseLambda_nonneg hK₂ κ hαN_pos.le)) hC_pos.le
        _ ≤ C * (φ α + δ / noiseLambda K₂ κ α) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hφ.nonneg hα_pos)) hC_pos.le
    · -- Case (i): `M_δ ≠ ∅` and `M_δ ≠ Δ_δ`.
      have hbranch := two_branch_bound_of_proper_oracleSet hα₀ hq hφ hK₂ hκ hσ0
        (zero_le_one.trans hc₈) hδ hne hproper hsub.2 hstep hα_pos
      exact hbranch.trans (max_two_branch_le_oracle_term hq hκ hσ0 hσ1 (zero_le_one.trans hc₈)
        (hφ.nonneg hα_pos) (div_nonneg hδ (noiseLambda_nonneg hK₂ κ hα_pos.le)))
  · -- Case (iii): `M_δ = ∅`, so `α₀ ∉ M_δ` and `φ(α₀) > σ * (δ / λ(α₀))`.
    have hα₀_not_mem : α₀ ∉ oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ :=
      fun hmem ↦ hne ⟨α₀, hmem⟩
    have hnot_low : ¬ φ α₀ ≤ σ * (δ / noiseLambda K₂ κ α₀) :=
      fun hlow ↦ hα₀_not_mem (mem_oracleSet_iff.mpr ⟨α₀_mem_geomGrid α₀ q N, hlow⟩)
    have hgt : σ * (δ / noiseLambda K₂ κ α₀) < φ α₀ := lt_of_not_ge hnot_low
    have hdiv_α₀ : δ / noiseLambda K₂ κ α₀ ≤ (1 / σ) * φ α₀ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hσ0, mul_comm]
      exact hgt.le
    have hE_0 : E ≤ φ α₀ + c₈ * (δ / noiseLambda K₂ κ α₀) :=
      hstep α₀ (α₀_mem_geomGrid α₀ q N) hα₀_le_Star
    have hφ_le : φ α₀ ≤ φ α := hφ.monotoneOn hα₀ hα_pos hα.1
    have hc₈_mul : c₈ * (δ / noiseLambda K₂ κ α₀) ≤ (c₈ / σ) * φ α₀ := by
      have hm := mul_le_mul_of_nonneg_left hdiv_α₀ (zero_le_one.trans hc₈)
      calc
        c₈ * (δ / noiseLambda K₂ κ α₀) ≤ c₈ * ((1 / σ) * φ α₀) := hm
        _ = (c₈ / σ) * φ α₀ := by ring
    have h1_eq : 1 + c₈ / σ = (σ + c₈) / σ := by field_simp [hσ0.ne']
    have hcoeff : (σ + c₈) / σ ≤ C := by
      calc
        (σ + c₈) / σ = 1 * ((σ + c₈) / σ) := (one_mul _).symm
        _ ≤ q ^ κ * ((σ + c₈) / σ) :=
          mul_le_mul_of_nonneg_right hqκ_ge_one (by positivity)
    calc
      E ≤ (1 + c₈ / σ) * φ α₀ := by linarith
      _ = ((σ + c₈) / σ) * φ α₀ := by rw [h1_eq]
      _ ≤ C * φ α := mul_le_mul hcoeff hφ_le (hφ.nonneg hα₀) hC_pos.le
      _ ≤ C * (φ α + δ / noiseLambda K₂ κ α) :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (div_nonneg hδ (noiseLambda_nonneg hK₂ κ hα_pos.le))) hC_pos.le

private lemma le_oracleInfOn_of_incl_and_step {E α₀ q : ℝ} {N : ℕ} {φ : ℝ → ℝ}
    {K₂ κ τL c₈ δ αStar : ℝ} {H : Finset ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hτL : 1 + q ^ (-κ) < τL) (hc₈ : 1 ≤ c₈) (hδ : 0 < δ)
    (hH_sub : H ⊆ geomGrid α₀ q N) (hStar_mem_H : αStar ∈ H) (hα₀_le : α₀ ≤ αStar)
    (hmax : ∀ β ∈ H, β ≤ αStar)
    (hinc : ∀ {σ : ℝ}, 0 < σ → (σ + 1) * (1 + q ^ (-κ)) ≤ τL →
      oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ⊆ H)
    (hstep : ∀ β ∈ geomGrid α₀ q N, β ≤ αStar → E ≤ φ β + c₈ * (δ / noiseLambda K₂ κ β)) :
    let σ := min (τL / (1 + q ^ (-κ)) - 1) 1
    E ≤ (q ^ κ * ((σ + c₈) / σ)) *
      oracleInfOn (Icc α₀ (geomGridPoint α₀ q N)) φ (noiseLambda K₂ κ) δ := by
  intro σ
  obtain ⟨hσ0, hσ1, hσ_τL⟩ := tuning_sigma_spec hq hτL
  exact interval_oracle_bound_of_abstract hα₀ hq hφ hK₂ hκ hσ0 hσ1 hc₈ hδ.le (hH_sub hStar_mem_H)
    hα₀_le ⟨oracleSet_subset_geomGrid _ _ _ _ _ _ _, fun _ hβ ↦ hmax _ (hinc hσ0 hσ_τL hβ)⟩ hstep

/-- Interval oracle inequality for the first balancing principle without grid endpoint conditions:
for any `α₀ > 0`, `q > 1`, `N : ℕ`, `K₂ > 0`, `κ > 0`, `τL > 1 + q ^ (-κ)`, and `δ > 0`, the
error at `balancingParamFirst` is bounded on `[α₀, α_N]` with explicit constant
`c₂ = q ^ κ * ((σ + c₈) / σ)` where `σ = min (τL / (1 + q ^ (-κ)) - 1) 1` and
`c₈ = 1 + τL / (1 - q ^ (-κ))`. -/
theorem balancingParamFirst_le_oracleInfOn {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X}
    {φ : ℝ → ℝ} {K₂ κ τL δ : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hτL : 1 + q ^ (-κ) < τL) (hδ : 0 < δ)
    (herr : ∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) :
    let σ := min (τL / (1 + q ^ (-κ)) - 1) 1
    let c₈ := 1 + τL / (1 - q ^ (-κ))
    ‖xReg (balancingParamFirst α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
      (q ^ κ * ((σ + c₈) / σ)) *
        oracleInfOn (Icc α₀ (geomGridPoint α₀ q N)) φ (noiseLambda K₂ κ) δ := by
  intro σ c₈
  have hτL0 : 0 ≤ τL := by linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hq) (-κ)]
  have hc₈ : 1 ≤ c₈ :=
    le_add_of_nonneg_right (div_nonneg hτL0 (sub_pos.mpr (q_rpow_neg_lt_one hq hκ)).le)
  exact le_oracleInfOn_of_incl_and_step hα₀ hq hφ hK₂ hκ hτL hc₈ hδ
    (balancingSetFirst_subset_geomGrid _ _ _ _ _ _ _) (balancingParamFirst_mem _ _ _ _ _ _ _)
    (α₀_le_balancingParamFirst _ _ _ _ _ _ _) (fun _ ↦ le_balancingParamFirst)
    (fun hσ0 hσ_τL ↦ oracleSet_subset_balancingSetFirst (N := N) hα₀ hq hφ hK₂ hκ hσ0 hδ.le herr
      hσ_τL)
    (fun _ ↦ balancingParamFirst_error_le hα₀ hq hK₂ hκ hτL0 hδ.le herr)

/-- Interval oracle inequality for the standard balancing principle without grid endpoint
conditions, with explicit constant `c₂ = q ^ κ * ((σ + (1 + τL)) / σ)` where
`σ = min (τL / (1 + q ^ (-κ)) - 1) 1`. -/
theorem balancingParamStd_le_oracleInfOn {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X}
    {φ : ℝ → ℝ} {K₂ κ τL δ : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hτL : 1 + q ^ (-κ) < τL) (hδ : 0 < δ)
    (herr : ∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) :
    let σ := min (τL / (1 + q ^ (-κ)) - 1) 1
    let c₈ := 1 + τL
    ‖xReg (balancingParamStd α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
      (q ^ κ * ((σ + c₈) / σ)) *
        oracleInfOn (Icc α₀ (geomGridPoint α₀ q N)) φ (noiseLambda K₂ κ) δ := by
  intro σ c₈
  have hτL0 : 0 ≤ τL := by linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hq) (-κ)]
  exact le_oracleInfOn_of_incl_and_step hα₀ hq hφ hK₂ hκ hτL (le_add_of_nonneg_right hτL0) hδ
    (balancingSetStd_subset_geomGrid _ _ _ _ _ _ _) (balancingParamStd_mem _ _ _ _ _ _ _)
    (α₀_le_balancingParamStd _ _ _ _ _ _ _) (fun _ ↦ le_balancingParamStd)
    (fun hσ0 hσ_τL ↦ oracleSet_subset_balancingSetStd (N := N) hα₀ hq hφ hK₂ hκ hσ0 hδ.le herr
      hσ_τL)
    (fun _ ↦ balancingParamStd_error_le hα₀ hq hK₂ hτL0 hδ.le herr)

/-- Interval oracle inequality for the third balancing principle without grid endpoint conditions,
with explicit constant `c₂ = q ^ κ * ((σ + (1 + τL)) / σ)` where
`σ = min (τL / (1 + q ^ (-κ)) - 1) 1`. -/
theorem balancingParamThird_le_oracleInfOn {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X}
    {φ : ℝ → ℝ} {K₂ κ τL δ : ℝ}
    (hα₀ : 0 < α₀) (hq : 1 < q) (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ)
    (hτL : 1 + q ^ (-κ) < τL) (hδ : 0 < δ)
    (herr : ∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) :
    let σ := min (τL / (1 + q ^ (-κ)) - 1) 1
    let c₈ := 1 + τL
    ‖xReg (balancingParamThird α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
      (q ^ κ * ((σ + c₈) / σ)) *
        oracleInfOn (Icc α₀ (geomGridPoint α₀ q N)) φ (noiseLambda K₂ κ) δ := by
  intro σ c₈
  have hτL0 : 0 ≤ τL := by linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hq) (-κ)]
  exact le_oracleInfOn_of_incl_and_step hα₀ hq hφ hK₂ hκ hτL (le_add_of_nonneg_right hτL0) hδ
    (balancingSetThird_subset_geomGrid _ _ _ _ _ _ _) (balancingParamThird_mem _ _ _ _ _ _ _)
    (α₀_le_balancingParamThird _ _ _ _ _ _ _) (fun _ ↦ le_balancingParamThird)
    (fun hσ0 hσ_τL ↦ oracleSet_subset_balancingSetThird (N := N) hα₀ hq hφ hK₂ hκ hσ0 hδ.le herr
      hσ_τL)
    (fun _ ↦ balancingParamThird_error_le hα₀ hq hK₂ hτL0 hδ.le herr)

/-- Explicit uniform quasi-optimality constant covering all three oracle-set cases `(i)`, `(ii)`,
and `(iii)` for a given step constant `c₈`. -/
noncomputable def fullQuasiOptConst (φ : ℝ → ℝ) (K₂ κ δ₀ q c₅ c₆ σ c₈ : ℝ) : ℝ :=
  max (q ^ κ * ((σ + c₈) / σ))
    (max (c₈ * (1 + max σ (δ₀ * K₂ / (φ c₆ * c₆ ^ κ))))
      (c₈ * (1 + max (c₅ ^ κ * φ (c₅ * δ₀ ^ (1 / κ)) / K₂) (1 / σ))))

private lemma fullQuasiOptConst_pos {φ : ℝ → ℝ} {K₂ κ δ₀ q c₅ c₆ σ c₈ : ℝ}
    (hq : 1 < q) (hσ : 0 < σ) (hc₈ : 0 ≤ c₈) :
    0 < fullQuasiOptConst φ K₂ κ δ₀ q c₅ c₆ σ c₈ :=
  lt_max_of_lt_left (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hq) κ)
    (div_pos (by linarith) hσ))

private lemma full_oracle_bound_of_abstract {E α₀ q : ℝ} {N : ℕ} {φ : ℝ → ℝ}
    {K₂ κ δ₀ c₅ c₆ σ c₈ δ αStar : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hc₈ : 1 ≤ c₈)
    (hδ : δ ∈ Ioc 0 δ₀) (hα₀ : 0 < α₀) (hα₀_ub : α₀ ≤ c₅ * δ ^ (1 / κ))
    (hαN_lb : c₆ ≤ geomGridPoint α₀ q N)
    (hStar_mem : αStar ∈ geomGrid α₀ q N) (hα₀_le_Star : α₀ ≤ αStar)
    (hsub : ∀ β ∈ oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ, β ≤ αStar)
    (hstep : ∀ β ∈ geomGrid α₀ q N, β ≤ αStar → E ≤ φ β + c₈ * (δ / noiseLambda K₂ κ β)) :
    E ≤ fullQuasiOptConst φ K₂ κ δ₀ q c₅ c₆ σ c₈ * oracleInf φ (noiseLambda K₂ κ) δ := by
  have hδ_pos : 0 < δ := hδ.1
  have hδ_le : δ ≤ δ₀ := hδ.2
  have hδ₀_pos : 0 < δ₀ := hδ_pos.trans_le hδ_le
  have hlam := isIndexFunction_noiseLambda hK₂ hκ
  have hinf_nonneg : 0 ≤ oracleInf φ (noiseLambda K₂ κ) δ :=
    oracleInf_nonneg hφ hlam hδ_pos.le
  by_cases hne : (oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ).Nonempty
  · by_cases hproper : oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ = geomGrid α₀ q N
    · -- Case (ii): `M_δ = Δ_δ`.
      have hαN_oracle : geomGridPoint α₀ q N ∈ oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ := by
        rw [hproper]; exact geomGridPoint_mem_geomGrid le_rfl
      have hαN_le_Star : geomGridPoint α₀ q N ≤ αStar := hsub _ hαN_oracle
      have hStar_eq : αStar = geomGridPoint α₀ q N :=
        le_antisymm (mem_Icc_of_mem_geomGrid hα₀ hq hStar_mem).2 hαN_le_Star
      have hc₆_le_Star : c₆ ≤ αStar := hαN_lb.trans_eq hStar_eq.symm
      have hStar_pos : 0 < αStar := hc₆.trans_le hc₆_le_Star
      have hlow : φ αStar ≤ σ * (δ / noiseLambda K₂ κ αStar) :=
        (mem_oracleSet_iff.mp (hStar_eq.symm ▸ hαN_oracle)).2
      have hφ_lb : φ c₆ ≤ φ αStar := hφ.monotoneOn hc₆ hStar_pos hc₆_le_Star
      have hlam_lb : c₆ ^ κ / K₂ ≤ noiseLambda K₂ κ αStar := by
        rw [← noiseLambda_def]; exact hlam.monotoneOn hc₆ hStar_pos hc₆_le_Star
      set c₄ := δ₀ * K₂ / (φ c₆ * c₆ ^ κ)
      have hc₄_pos : 0 < c₄ :=
        div_pos (mul_pos hδ₀_pos hK₂) (mul_pos (hφ.pos hc₆) (Real.rpow_pos_of_pos hc₆ κ))
      have hhigh : δ / noiseLambda K₂ κ (1 * αStar) ≤ c₄ * φ (1 * αStar) := by
        rw [one_mul]
        have hlam_c₆_pos : 0 < c₆ ^ κ / K₂ := div_pos (Real.rpow_pos_of_pos hc₆ κ) hK₂
        calc
          δ / noiseLambda K₂ κ αStar ≤ δ / (c₆ ^ κ / K₂) :=
            div_le_div_of_nonneg_left hδ_pos.le hlam_c₆_pos hlam_lb
          _ ≤ δ₀ / (c₆ ^ κ / K₂) := div_le_div_of_nonneg_right hδ_le hlam_c₆_pos.le
          _ = c₄ * φ c₆ := by
            dsimp only [c₄]
            field_simp [hK₂.ne', (hφ.pos hc₆).ne', (Real.rpow_pos_of_pos hc₆ κ).ne']
          _ ≤ c₄ * φ αStar := mul_le_mul_of_nonneg_left hφ_lb hc₄_pos.le
      have horacle := oracle_bound_of_two_sided hφ hK₂ hκ hδ_pos.le hStar_pos hσ0 hc₄_pos
        le_rfl hlow hhigh
      rw [Real.one_rpow, one_mul] at horacle
      have hE_sum : E ≤ c₈ * (φ αStar + δ / noiseLambda K₂ κ αStar) := by
        nlinarith [hstep αStar hStar_mem le_rfl, hφ.nonneg hStar_pos]
      calc
        E ≤ (c₈ * (1 + max σ c₄)) * oracleInf φ (noiseLambda K₂ κ) δ := by
          linarith [mul_le_mul_of_nonneg_left horacle (zero_le_one.trans hc₈)]
        _ ≤ fullQuasiOptConst φ K₂ κ δ₀ q c₅ c₆ σ c₈ * oracleInf φ (noiseLambda K₂ κ) δ :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hinf_nonneg
    · -- Case (i): `M_δ ≠ ∅` and `M_δ ≠ Δ_δ`.
      have hC₁_pos : 0 < q ^ κ * ((σ + c₈) / σ) :=
        mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hq) κ) (div_pos (by linarith) hσ0)
      have hdiv : ∀ α > 0, E / (q ^ κ * ((σ + c₈) / σ)) ≤ φ α + δ / noiseLambda K₂ κ α := by
        intro α hα
        have hbranch := two_branch_bound_of_proper_oracleSet hα₀ hq hφ hK₂ hκ hσ0
          (zero_le_one.trans hc₈) hδ_pos.le hne hproper hsub hstep hα
        have hpt := hbranch.trans (max_two_branch_le_oracle_term hq hκ hσ0 hσ1
          (zero_le_one.trans hc₈) (hφ.nonneg hα)
          (div_nonneg hδ_pos.le (noiseLambda_nonneg hK₂ κ hα.le)))
        exact (div_le_iff₀ hC₁_pos).mpr (by linarith)
      have hE_le : E ≤ (q ^ κ * ((σ + c₈) / σ)) * oracleInf φ (noiseLambda K₂ κ) δ := by
        linarith [(div_le_iff₀ hC₁_pos).mp (le_oracleInf hdiv)]
      exact hE_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hinf_nonneg)
  · -- Case (iii): `M_δ = ∅`.
    have hgt : σ * (δ / noiseLambda K₂ κ α₀) < φ α₀ := lt_of_not_ge fun hlow ↦
      hne ⟨α₀, mem_oracleSet_iff.mpr ⟨α₀_mem_geomGrid α₀ q N, hlow⟩⟩
    have hhigh : δ / noiseLambda K₂ κ (1 * α₀) ≤ (1 / σ) * φ (1 * α₀) := by
      rw [one_mul, one_div, inv_mul_eq_div, le_div_iff₀ hσ0, mul_comm]; exact hgt.le
    have hα₀_le_δ₀ : α₀ ≤ c₅ * δ₀ ^ (1 / κ) := hα₀_ub.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ_pos.le hδ_le (one_div_nonneg.mpr hκ.le))
        hc₅.le)
    have hc₅δ₀_pos : 0 < c₅ * δ₀ ^ (1 / κ) := mul_pos hc₅ (Real.rpow_pos_of_pos hδ₀_pos (1 / κ))
    have hφ_ub : φ α₀ ≤ φ (c₅ * δ₀ ^ (1 / κ)) := hφ.monotoneOn hα₀ hc₅δ₀_pos hα₀_le_δ₀
    have hlam_ub : noiseLambda K₂ κ α₀ ≤ (c₅ ^ κ / K₂) * δ := by
      have hc₅δ_pos : 0 < c₅ * δ ^ (1 / κ) := mul_pos hc₅ (Real.rpow_pos_of_pos hδ_pos (1 / κ))
      calc
        noiseLambda K₂ κ α₀ ≤ noiseLambda K₂ κ (c₅ * δ ^ (1 / κ)) :=
          hlam.monotoneOn hα₀ hc₅δ_pos hα₀_ub
        _ = (c₅ ^ κ / K₂) * δ := by
          rw [noiseLambda_def, Real.mul_rpow hc₅.le (Real.rpow_nonneg hδ_pos.le _),
            ← Real.rpow_mul hδ_pos.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
          ring
    set c₃ := c₅ ^ κ * φ (c₅ * δ₀ ^ (1 / κ)) / K₂
    have hc₃_pos : 0 < c₃ :=
      div_pos (mul_pos (Real.rpow_pos_of_pos hc₅ κ) (hφ.pos hc₅δ₀_pos)) hK₂
    have hlow : φ α₀ ≤ c₃ * (δ / noiseLambda K₂ κ α₀) := by
      have hdiv_lb : K₂ / c₅ ^ κ ≤ δ / noiseLambda K₂ κ α₀ := by
        rw [le_div_iff₀ (noiseLambda_pos hK₂ κ hα₀)]
        have hm := mul_le_mul_of_nonneg_left hlam_ub (div_nonneg hK₂.le (Real.rpow_nonneg hc₅.le κ))
        have hcancel : (K₂ / c₅ ^ κ) * ((c₅ ^ κ / K₂) * δ) = δ := by
          field_simp [hK₂.ne', (Real.rpow_pos_of_pos hc₅ κ).ne']
        rwa [hcancel] at hm
      calc
        φ α₀ ≤ φ (c₅ * δ₀ ^ (1 / κ)) := hφ_ub
        _ = c₃ * (K₂ / c₅ ^ κ) := by
          dsimp only [c₃]; field_simp [hK₂.ne', (Real.rpow_pos_of_pos hc₅ κ).ne']
        _ ≤ c₃ * (δ / noiseLambda K₂ κ α₀) := mul_le_mul_of_nonneg_left hdiv_lb hc₃_pos.le
    have horacle := oracle_bound_of_two_sided hφ hK₂ hκ hδ_pos.le hα₀ hc₃_pos
      (one_div_pos.mpr hσ0) le_rfl hlow hhigh
    rw [Real.one_rpow, one_mul] at horacle
    have hE_sum : E ≤ c₈ * (φ α₀ + δ / noiseLambda K₂ κ α₀) := by
      nlinarith [hstep α₀ (α₀_mem_geomGrid α₀ q N) hα₀_le_Star, hφ.nonneg hα₀]
    calc
      E ≤ (c₈ * (1 + max c₃ (1 / σ))) * oracleInf φ (noiseLambda K₂ κ) δ := by
        linarith [mul_le_mul_of_nonneg_left horacle (zero_le_one.trans hc₈)]
      _ ≤ fullQuasiOptConst φ K₂ κ δ₀ q c₅ c₆ σ c₈ * oracleInf φ (noiseLambda K₂ κ) δ :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hinf_nonneg

private lemma le_oracleInf_of_incl_and_step {E α₀ q : ℝ} {N : ℕ} {φ : ℝ → ℝ}
    {K₂ κ δ₀ c₅ c₆ c₇ τL c₈ δ αStar : ℝ} {H : Finset ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hτL : 1 + q ^ (-κ) < τL) (hc₈ : 1 ≤ c₈)
    (hδ : δ ∈ Ioc 0 δ₀)
    (hgrid : 0 < α₀ ∧ α₀ ≤ c₅ * δ ^ (1 / κ) ∧
      c₆ ≤ geomGridPoint α₀ q N ∧ geomGridPoint α₀ q N ≤ c₇)
    (hH_sub : H ⊆ geomGrid α₀ q N) (hStar_mem_H : αStar ∈ H) (hα₀_le : α₀ ≤ αStar)
    (hmax : ∀ β ∈ H, β ≤ αStar)
    (hinc : ∀ {σ : ℝ}, 0 < σ → (σ + 1) * (1 + q ^ (-κ)) ≤ τL →
      oracleSet α₀ q N φ (noiseLambda K₂ κ) σ δ ⊆ H)
    (hstep : ∀ β ∈ geomGrid α₀ q N, β ≤ αStar → E ≤ φ β + c₈ * (δ / noiseLambda K₂ κ β)) :
    let σ := min (τL / (1 + q ^ (-κ)) - 1) 1
    0 < fullQuasiOptConst φ K₂ κ δ₀ q c₅ c₆ σ c₈ ∧
      E ≤ fullQuasiOptConst φ K₂ κ δ₀ q c₅ c₆ σ c₈ * oracleInf φ (noiseLambda K₂ κ) δ := by
  intro σ
  obtain ⟨hσ0, hσ1, hσ_τL⟩ := tuning_sigma_spec hq hτL
  exact ⟨fullQuasiOptConst_pos hq hσ0 (zero_le_one.trans hc₈),
    full_oracle_bound_of_abstract hφ hK₂ hκ hq hc₅ hc₆ hσ0 hσ1 hc₈ hδ hgrid.1 hgrid.2.1
      hgrid.2.2.1 (hH_sub hStar_mem_H) hα₀_le (fun _ hβ ↦ hmax _ (hinc hσ0 hσ_τL hβ)) hstep⟩

/-- Pointwise-in-`δ` uniform-constant oracle bound for the first balancing principle: for any
`δ ∈ (0, δ₀]` and any reconstruction map `xReg : ℝ → X` (for example `α ↦ R α yd` at arbitrary
noisy data `yd`), the error at `balancingParamFirst` is bounded by `c₂ * oracleInf` with `c₂ > 0`
depending only on `(φ, K₂, κ, δ₀, q, c₅, c₆, τL)`. -/
theorem balancingFirst_le_oracleInf {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {φ : ℝ → ℝ}
    {K₂ κ δ₀ c₅ c₆ c₇ τL δ : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hτL : 1 + q ^ (-κ) < τL)
    (hδ : δ ∈ Ioc 0 δ₀)
    (hgrid : 0 < α₀ ∧ α₀ ≤ c₅ * δ ^ (1 / κ) ∧
      c₆ ≤ geomGridPoint α₀ q N ∧ geomGridPoint α₀ q N ≤ c₇)
    (herr : ∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) :
    let σ := min (τL / (1 + q ^ (-κ)) - 1) 1
    let c₈ := 1 + τL / (1 - q ^ (-κ))
    0 < fullQuasiOptConst φ K₂ κ δ₀ q c₅ c₆ σ c₈ ∧
      ‖xReg (balancingParamFirst α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
        fullQuasiOptConst φ K₂ κ δ₀ q c₅ c₆ σ c₈ *
          oracleInf φ (noiseLambda K₂ κ) δ := by
  intro σ c₈
  have hτL0 : 0 ≤ τL := by linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hq) (-κ)]
  have hc₈ : 1 ≤ c₈ :=
    le_add_of_nonneg_right (div_nonneg hτL0 (sub_pos.mpr (q_rpow_neg_lt_one hq hκ)).le)
  exact le_oracleInf_of_incl_and_step hφ hK₂ hκ hq hc₅ hc₆ hτL hc₈ hδ hgrid
    (balancingSetFirst_subset_geomGrid _ _ _ _ _ _ _) (balancingParamFirst_mem _ _ _ _ _ _ _)
    (α₀_le_balancingParamFirst _ _ _ _ _ _ _) (fun _ ↦ le_balancingParamFirst)
    (fun hσ0 hσ_τL ↦ oracleSet_subset_balancingSetFirst (N := N) hgrid.1 hq hφ hK₂ hκ hσ0 hδ.1.le
      herr hσ_τL)
    (fun _ ↦ balancingParamFirst_error_le hgrid.1 hq hK₂ hκ hτL0 hδ.1.le herr)

/-- Pointwise-in-`δ` uniform-constant oracle bound for the standard balancing principle, with
`c₂ > 0` depending only on `(φ, K₂, κ, δ₀, q, c₅, c₆, τL)`. -/
theorem balancingStd_le_oracleInf {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {φ : ℝ → ℝ}
    {K₂ κ δ₀ c₅ c₆ c₇ τL δ : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hτL : 1 + q ^ (-κ) < τL)
    (hδ : δ ∈ Ioc 0 δ₀)
    (hgrid : 0 < α₀ ∧ α₀ ≤ c₅ * δ ^ (1 / κ) ∧
      c₆ ≤ geomGridPoint α₀ q N ∧ geomGridPoint α₀ q N ≤ c₇)
    (herr : ∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) :
    let σ := min (τL / (1 + q ^ (-κ)) - 1) 1
    let c₈ := 1 + τL
    0 < fullQuasiOptConst φ K₂ κ δ₀ q c₅ c₆ σ c₈ ∧
      ‖xReg (balancingParamStd α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
        fullQuasiOptConst φ K₂ κ δ₀ q c₅ c₆ σ c₈ *
          oracleInf φ (noiseLambda K₂ κ) δ := by
  intro σ c₈
  have hτL0 : 0 ≤ τL := by linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hq) (-κ)]
  exact le_oracleInf_of_incl_and_step hφ hK₂ hκ hq hc₅ hc₆ hτL (le_add_of_nonneg_right hτL0) hδ
    hgrid (balancingSetStd_subset_geomGrid _ _ _ _ _ _ _) (balancingParamStd_mem _ _ _ _ _ _ _)
    (α₀_le_balancingParamStd _ _ _ _ _ _ _) (fun _ ↦ le_balancingParamStd)
    (fun hσ0 hσ_τL ↦ oracleSet_subset_balancingSetStd (N := N) hgrid.1 hq hφ hK₂ hκ hσ0 hδ.1.le
      herr hσ_τL)
    (fun _ ↦ balancingParamStd_error_le hgrid.1 hq hK₂ hτL0 hδ.1.le herr)

/-- Pointwise-in-`δ` uniform-constant oracle bound for the third balancing principle, with
`c₂ > 0` depending only on `(φ, K₂, κ, δ₀, q, c₅, c₆, τL)`. -/
theorem balancingThird_le_oracleInf {xdag : X} {α₀ q : ℝ} {N : ℕ} {xReg : ℝ → X} {φ : ℝ → ℝ}
    {K₂ κ δ₀ c₅ c₆ c₇ τL δ : ℝ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hτL : 1 + q ^ (-κ) < τL)
    (hδ : δ ∈ Ioc 0 δ₀)
    (hgrid : 0 < α₀ ∧ α₀ ≤ c₅ * δ ^ (1 / κ) ∧
      c₆ ≤ geomGridPoint α₀ q N ∧ geomGridPoint α₀ q N ≤ c₇)
    (herr : ∀ α > 0, ‖xReg α - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) :
    let σ := min (τL / (1 + q ^ (-κ)) - 1) 1
    let c₈ := 1 + τL
    0 < fullQuasiOptConst φ K₂ κ δ₀ q c₅ c₆ σ c₈ ∧
      ‖xReg (balancingParamThird α₀ q N xReg (noiseLambda K₂ κ) τL δ) - xdag‖ ≤
        fullQuasiOptConst φ K₂ κ δ₀ q c₅ c₆ σ c₈ *
          oracleInf φ (noiseLambda K₂ κ) δ := by
  intro σ c₈
  have hτL0 : 0 ≤ τL := by linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hq) (-κ)]
  exact le_oracleInf_of_incl_and_step hφ hK₂ hκ hq hc₅ hc₆ hτL (le_add_of_nonneg_right hτL0) hδ
    hgrid (balancingSetThird_subset_geomGrid _ _ _ _ _ _ _) (balancingParamThird_mem _ _ _ _ _ _ _)
    (α₀_le_balancingParamThird _ _ _ _ _ _ _) (fun _ ↦ le_balancingParamThird)
    (fun hσ0 hσ_τL ↦ oracleSet_subset_balancingSetThird (N := N) hgrid.1 hq hφ hK₂ hκ hσ0 hδ.1.le
      herr hσ_τL)
    (fun _ ↦ balancingParamThird_error_le hgrid.1 hq hK₂ hτL0 hδ.1.le herr)

/-- Quasi-optimality of the first balancing principle on `(0, δ₀]` under the geometric grid
coverage bounds. -/
theorem isQuasiOptimal_balancingParamFirst {xdag : X} {xReg : ℝ → ℝ → X} {φ : ℝ → ℝ}
    {K₂ κ δ₀ q c₅ c₆ c₇ τL : ℝ} {α₀ : ℝ → ℝ} {N : ℝ → ℕ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hτL : 1 + q ^ (-κ) < τL)
    (hgrid : ∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧ α₀ δ ≤ c₅ * δ ^ (1 / κ) ∧
      c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧ geomGridPoint (α₀ δ) q (N δ) ≤ c₇)
    (herr : ∀ δ ∈ Ioc 0 δ₀, ∀ α > 0, ‖xReg α δ - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) :
    IsQuasiOptimal xdag xReg φ (noiseLambda K₂ κ) δ₀
      (fun δ ↦ balancingParamFirst (α₀ δ) q (N δ) (fun α ↦ xReg α δ)
        (noiseLambda K₂ κ) τL δ) := by
  have hτL0 : 0 ≤ τL := by linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hq) (-κ)]
  have hc₈0 : 0 ≤ 1 + τL / (1 - q ^ (-κ)) :=
    add_nonneg zero_le_one (div_nonneg hτL0 (sub_pos.mpr (q_rpow_neg_lt_one hq hκ)).le)
  exact ⟨_, fullQuasiOptConst_pos hq (tuning_sigma_spec hq hτL).1 hc₈0,
    fun δ hδ ↦ (balancingFirst_le_oracleInf hφ hK₂ hκ hq hc₅ hc₆ hτL hδ (hgrid δ hδ)
      (herr δ hδ)).2⟩

/-- Quasi-optimality of the standard balancing principle on `(0, δ₀]` under the geometric grid
coverage bounds. -/
theorem isQuasiOptimal_balancingParamStd {xdag : X} {xReg : ℝ → ℝ → X} {φ : ℝ → ℝ}
    {K₂ κ δ₀ q c₅ c₆ c₇ τL : ℝ} {α₀ : ℝ → ℝ} {N : ℝ → ℕ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hτL : 1 + q ^ (-κ) < τL)
    (hgrid : ∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧ α₀ δ ≤ c₅ * δ ^ (1 / κ) ∧
      c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧ geomGridPoint (α₀ δ) q (N δ) ≤ c₇)
    (herr : ∀ δ ∈ Ioc 0 δ₀, ∀ α > 0, ‖xReg α δ - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) :
    IsQuasiOptimal xdag xReg φ (noiseLambda K₂ κ) δ₀
      (fun δ ↦ balancingParamStd (α₀ δ) q (N δ) (fun α ↦ xReg α δ)
        (noiseLambda K₂ κ) τL δ) := by
  have hτL0 : 0 ≤ τL := by linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hq) (-κ)]
  exact ⟨_, fullQuasiOptConst_pos hq (tuning_sigma_spec hq hτL).1 (add_nonneg zero_le_one hτL0),
    fun δ hδ ↦ (balancingStd_le_oracleInf hφ hK₂ hκ hq hc₅ hc₆ hτL hδ (hgrid δ hδ)
      (herr δ hδ)).2⟩

/-- Quasi-optimality of the third balancing principle on `(0, δ₀]` under the geometric grid
coverage bounds. -/
theorem isQuasiOptimal_balancingParamThird {xdag : X} {xReg : ℝ → ℝ → X} {φ : ℝ → ℝ}
    {K₂ κ δ₀ q c₅ c₆ c₇ τL : ℝ} {α₀ : ℝ → ℝ} {N : ℝ → ℕ}
    (hφ : IsIndexFunction φ) (hK₂ : 0 < K₂) (hκ : 0 < κ) (hq : 1 < q)
    (hc₅ : 0 < c₅) (hc₆ : 0 < c₆) (hτL : 1 + q ^ (-κ) < τL)
    (hgrid : ∀ δ ∈ Ioc 0 δ₀, 0 < α₀ δ ∧ α₀ δ ≤ c₅ * δ ^ (1 / κ) ∧
      c₆ ≤ geomGridPoint (α₀ δ) q (N δ) ∧ geomGridPoint (α₀ δ) q (N δ) ≤ c₇)
    (herr : ∀ δ ∈ Ioc 0 δ₀, ∀ α > 0, ‖xReg α δ - xdag‖ ≤ φ α + δ / noiseLambda K₂ κ α) :
    IsQuasiOptimal xdag xReg φ (noiseLambda K₂ κ) δ₀
      (fun δ ↦ balancingParamThird (α₀ δ) q (N δ) (fun α ↦ xReg α δ)
        (noiseLambda K₂ κ) τL δ) := by
  have hτL0 : 0 ≤ τL := by linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hq) (-κ)]
  exact ⟨_, fullQuasiOptConst_pos hq (tuning_sigma_spec hq hτL).1 (add_nonneg zero_le_one hτL0),
    fun δ hδ ↦ (balancingThird_le_oracleInf hφ hK₂ hκ hq hc₅ hc₆ hτL hδ (hgrid δ hδ)
      (herr δ hδ)).2⟩

end BalancingQuasiOpt

end Papers.arxiv_2012_11216
