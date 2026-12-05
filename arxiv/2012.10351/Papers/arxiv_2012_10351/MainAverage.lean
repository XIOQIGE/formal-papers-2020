module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oxana A. Manita, Mark A. Peletier, Jacobus
   W. Portegies, Jaron Sanders, Albert Senen-Cerda, "Universal Approximation in Dropout Neural
   Networks", arXiv:2012.10351 (v1), https://arxiv.org/abs/2012.10351. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10351.SteppingStone

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.UniformSpace.Compact

/-!
# Main Expectation-Replacement Theorem (`th:main-average`)

Formalization of `th:main-average` (`UADNNs.tex:1067-1113`, App. B.3 `1777-2261`): for a full
dropout-tree `Γ` satisfying `ApProp Γ R_seq δ ε` (`0 < ε < 1`), $\{0, 1\}$-valued leaf
precomposition distributions `(μ ℓ, ν ℓ)` with success probability `≥ β`, and a continuous
zeroth-layer activation `σ₀` satisfying `σ₀(0) = 0`, `σ_- + σ_+ ≠ 0`, and
`4 (|σ_-| + |σ_+|) / |σ_- + σ_+| < ctx.Q`, for all sufficiently small `α > 0` and sufficiently
large `N : ℕ`:

* the stochastic network `Ξ.netEval` approximates `ctx.net.eval` on `closedBall 0 ctx.R` within
  `ε` with probability `> 1 - ε` and in `L^q` (`q = ctx.q ≥ 1`), and
* simultaneously the expectation-replacement network `AlphaNPrecomp.netAvgFilt` approximates
  `ctx.net.eval` uniformly within `ε` on `closedBall 0 ctx.R`.

## Main declarations

* `matExpect_eq_measureReal_of_binary`: entrywise expectation identity for a.s. `{0, 1}`-valued
  filter distributions.
* `rpow_integral_lt_of_ae_two_mul_bound`: `L^q` bound (`1 ≤ q`) from an `ε / 2` tail estimate
  against `(ε / (4 * R)) ^ q` and an a.e. `2 * R` envelope.
* `norm_precompZ_sub_bias_le`, `norm_alphaNLeafEval_lt`: base-layer inductive `R_1 - 1` bound.
* `th_main_average`: Theorem `th:main-average` (`UADNNs.tex:1067-1113`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2012_10351

/-! ### Binary Filter Expectation and `L^q` Transfer Helpers -/

section MainAverageHelpers

/-- For a probability measure `μ` supported on `{0, 1}`-valued matrices, the entrywise
expectation `matExpect μ r c` equals `μ.real {A | A r c = 1}`. -/
theorem matExpect_eq_measureReal_of_binary {m n : ℕ} {μ : Measure (Matrix (Fin m) (Fin n) ℝ)}
    (hμ_bin : ∀ᵐ A ∂μ, ∀ r c, A r c = 0 ∨ A r c = 1)
    (r : Fin m) (c : Fin n) :
    matExpect μ r c = μ.real {A : Matrix (Fin m) (Fin n) ℝ | A r c = 1} := by
  let S : Set (Matrix (Fin m) (Fin n) ℝ) := {A | A r c = 1}
  have hS : MeasurableSet S :=
    (measurableSet_singleton (1 : ℝ)).preimage Matrix.measurable_apply
  have hae : (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A r c) =ᵐ[μ] S.indicator 1 := by
    filter_upwards [hμ_bin] with A hA
    rcases hA r c with h0 | h1
    · have hnot : A ∉ S := by
        rw [Set.mem_ofPred_eq, h0]
        norm_num
      simp [h0, hnot]
    · have hmem : A ∈ S := h1
      simp [h1, hmem]
  rw [matExpect_apply, integral_congr_ae hae, integral_indicator_one hS]

/-- Entrywise `[0, 1]` bounds a.e. for a `{0, 1}`-valued matrix distribution. -/
theorem ae_zero_le_le_one_of_binary {m n : ℕ} {μ : Measure (Matrix (Fin m) (Fin n) ℝ)}
    (hμ_bin : ∀ᵐ A ∂μ, ∀ r c, A r c = 0 ∨ A r c = 1) :
    ∀ᵐ A ∂μ, ∀ r c, 0 ≤ A r c ∧ A r c ≤ 1 := by
  filter_upwards [hμ_bin] with A hA r c
  rcases hA r c with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Sharp `L^q` bound (`1 ≤ q`): if `0 ≤ Y ω`, `Y ω ≤ 2 * R` a.e., and
`P {ω | ε / 2 < Y ω} < (ε / (4 * R)) ^ q` with `R > 0`, `ε > 0`, then
`(∫ ω, (Y ω) ^ q ∂P) ^ (1 / q) < ε` (`UADNNs.tex:2017-2093`). -/
theorem rpow_integral_lt_of_ae_two_mul_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_meas : Measurable Y)
    (hY_nonneg : ∀ ω, 0 ≤ Y ω) {R ε q : ℝ} (hR : 0 < R) (hε : 0 < ε) (hq : 1 ≤ q)
    (hY_bd : ∀ᵐ ω ∂P, Y ω ≤ 2 * R)
    (hprob : P.real {ω | ε / 2 < Y ω} < (ε / (4 * R)) ^ q) :
    (∫ ω, (Y ω) ^ q ∂P) ^ (1 / q) < ε := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let Y' : Ω → ℝ := fun ω ↦ if Y ω ≤ 2 * R then Y ω else 0
  have hY'_meas : Measurable Y' :=
    Measurable.ite (measurableSet_le hY_meas measurable_const) hY_meas measurable_const
  have hY'_nonneg : ∀ ω, 0 ≤ Y' ω := fun ω ↦ by
    dsimp only [Y']
    split_ifs
    · exact hY_nonneg ω
    · exact le_rfl
  have hY'_bd : ∀ ω, Y' ω ≤ 2 * R := fun ω ↦ by
    dsimp only [Y']
    split_ifs with h
    · exact h
    · positivity
  have hY'_ae : Y' =ᵐ[P] Y := by
    filter_upwards [hY_bd] with ω hω
    dsimp only [Y']
    simp only [hω, ↓reduceIte]
  have hint_eq : ∫ ω, (Y ω) ^ q ∂P = ∫ ω, (Y' ω) ^ q ∂P :=
    integral_congr_ae (hY'_ae.symm.mono fun ω (h : Y ω = Y' ω) ↦ by dsimp only; rw [h])
  let S : Set Ω := {ω | ε / 2 < Y' ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hY'_meas
  have hS_prob : P.real S < (ε / (4 * R)) ^ q := by
    have hsub : S ⊆ {ω | ε / 2 < Y ω} ∪ {ω | ¬ Y ω ≤ 2 * R} := fun ω hω ↦ by
      by_cases hbd : Y ω ≤ 2 * R
      · refine Or.inl ?_
        have hlt : ε / 2 < if Y ω ≤ 2 * R then Y ω else 0 := hω
        rwa [ite_eq_left hbd] at hlt
      · exact Or.inr hbd
    have hnull : P.real {ω | ¬ Y ω ≤ 2 * R} = 0 := by
      rw [measureReal_def, ae_iff.mp hY_bd, ENNReal.toReal_zero]
    have hle : P.real S ≤ P.real {ω | ε / 2 < Y ω} := by
      calc P.real S
          ≤ P.real ({ω | ε / 2 < Y ω} ∪ {ω | ¬ Y ω ≤ 2 * R}) := measureReal_mono hsub
        _ ≤ P.real {ω | ε / 2 < Y ω} + P.real {ω | ¬ Y ω ≤ 2 * R} := measureReal_union_le _ _
        _ = P.real {ω | ε / 2 < Y ω} := by rw [hnull, add_zero]
    exact hle.trans_lt hprob
  have hY'q_int : Integrable (fun ω ↦ (Y' ω) ^ q) P :=
    Integrable.of_bound (hY'_meas.pow_const q).aestronglyMeasurable ((2 * R) ^ q)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hY'_nonneg ω) q)]
        exact Real.rpow_le_rpow (hY'_nonneg ω) (hY'_bd ω) hq_pos.le)
  have hsplit : ∫ ω, (Y' ω) ^ q ∂P =
      (∫ ω in S, (Y' ω) ^ q ∂P) + ∫ ω in Sᶜ, (Y' ω) ^ q ∂P :=
    (integral_add_compl hS_meas hY'q_int).symm
  have hS_int : ∫ ω in S, (Y' ω) ^ q ∂P ≤ (2 * R) ^ q * P.real S := by
    calc ∫ ω in S, (Y' ω) ^ q ∂P
        ≤ ∫ _ in S, (2 * R) ^ q ∂P :=
          setIntegral_mono_on hY'q_int.integrableOn integrableOn_const hS_meas fun ω _ ↦
            Real.rpow_le_rpow (hY'_nonneg ω) (hY'_bd ω) hq_pos.le
      _ = P.real S * (2 * R) ^ q := by rw [setIntegral_const, smul_eq_mul]
      _ = (2 * R) ^ q * P.real S := mul_comm _ _
  have hSc_int : ∫ ω in Sᶜ, (Y' ω) ^ q ∂P ≤ (ε / 2) ^ q := by
    calc ∫ ω in Sᶜ, (Y' ω) ^ q ∂P
        ≤ ∫ _ in Sᶜ, (ε / 2) ^ q ∂P := by
          refine setIntegral_mono_on hY'q_int.integrableOn integrableOn_const hS_meas.compl
            fun ω hω ↦ ?_
          have hle : Y' ω ≤ ε / 2 := not_lt.mp hω
          exact Real.rpow_le_rpow (hY'_nonneg ω) hle hq_pos.le
      _ = P.real Sᶜ * (ε / 2) ^ q := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (ε / (2 : ℝ)) ^ q :=
          mul_le_mul_of_nonneg_right
            ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
            (Real.rpow_nonneg (half_pos hε).le q)
      _ = (ε / 2) ^ q := one_mul _
  have h1 : (2 * R) ^ q * P.real S < (ε / 2) ^ q := by
    calc (2 * R) ^ q * P.real S
        < (2 * R) ^ q * (ε / (4 * R)) ^ q :=
          mul_lt_mul_of_pos_left hS_prob (Real.rpow_pos_of_pos (by positivity) q)
      _ = (2 * R * (ε / (4 * R))) ^ q := by rw [← Real.mul_rpow (by positivity) (by positivity)]
      _ = (ε / 2) ^ q := by congr 1; field_simp [hR.ne']; norm_num
  have h2 : (ε / 2) ^ q + (ε / 2) ^ q ≤ ε ^ q := by
    have h2q : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq
    have hb : (ε / 2) ^ q ≤ ε ^ q / 2 := by
      rw [Real.div_rpow hε.le (by positivity)]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hε.le q) (by positivity) h2q
    linarith
  have hsum_lt : ∫ ω, (Y ω) ^ q ∂P < ε ^ q := by linarith
  have hint_nn : 0 ≤ ∫ ω, (Y ω) ^ q ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (hY_nonneg ω) q
  calc (∫ ω, (Y ω) ^ q ∂P) ^ (1 / q)
      < (ε ^ q) ^ (1 / q) := Real.rpow_lt_rpow hint_nn hsum_lt (one_div_pos.mpr hq_pos)
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- Deterministic inductive base-case bound on the pre-bias vector `precompZ ... - b₁`
(`UADNNs.tex:2127-2217`). -/
theorem norm_precompZ_sub_bias_le {d₁ d : ℕ} {σ₀ : ℝ → ℝ} {σ_minus σ_plus : ℝ}
    (hsum : σ_minus + σ_plus ≠ 0) (W₁ : Matrix (Fin d₁) (Fin d) ℝ)
    (b₁ : EuclideanSpace ℝ (Fin d₁)) {α R β Q δ₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hQ : 1 < Q)
    (hQ_dir : 4 * (|σ_minus| + |σ_plus|) / |σ_minus + σ_plus| < Q)
    (hσ₀_growth : ∀ t : ℝ, |t| ≤ δ₀ → |σ₀ t| ≤ 2 * (|σ_minus| + |σ_plus|) * |t|)
    (hαR : α * R ≤ δ₀) {N : ℕ} (hN : 0 < N)
    {EF : Matrix (Fin d₁) (Fin d) ℝ} {EG : Matrix (Fin d) (Fin d) ℝ}
    (hEF : ∀ r c, β ≤ EF r c) (hEG : ∀ c, β ≤ EG c c)
    (F_arr : Fin (2 * N) → Matrix (Fin d₁) (Fin d) ℝ)
    (G_arr : Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ)
    (hF : ∀ i r c, 0 ≤ F_arr i r c ∧ F_arr i r c ≤ 1)
    (hG : ∀ i c, 0 ≤ G_arr i c c ∧ G_arr i c c ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ‖precompZ σ₀ (precompV W₁ σ_minus σ_plus α EF EG) b₁ α N F_arr G_arr x - b₁‖ ≤
      β⁻¹ * ‖W₁‖ * (Q / β * R + 1) := by
  let z : Fin (2 * N) → EuclideanSpace ℝ (Fin d) := fun i ↦
    WithLp.toLp 2 fun c : Fin d ↦
      (2 * (-1 : ℝ) ^ (i : ℕ) / (α * (σ_minus + σ_plus) * EG c c)) *
        σ₀ ((-1 : ℝ) ^ (i : ℕ) * α * G_arr i c c * x.ofLp c)
  have hvec_eq :
      precompZ σ₀ (precompV W₁ σ_minus σ_plus α EF EG) b₁ α N F_arr G_arr x - b₁ =
        (2 * (N : ℝ))⁻¹ • ∑ i : Fin (2 * N), matVecMul (matDiv W₁ EF ⊙ F_arr i) (z i) := by
    ext r
    rw [precompZ_def, add_sub_cancel_right, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul]
    have hof : ∀ {k : ℕ} (g : Fin k → EuclideanSpace ℝ (Fin d₁)),
        (∑ i : Fin k, g i).ofLp r = ∑ i : Fin k, (g i).ofLp r := by
      intro k g
      classical
      induction (Finset.univ : Finset (Fin k)) using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hof, hof, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, matVecMul_apply, matVecMul_apply]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h1G : (matVecMul ((1 : Matrix (Fin d) (Fin d) ℝ) ⊙ G_arr i) x).ofLp c =
        G_arr i c c * x.ofLp c := by
      rw [matVecMul_apply]
      refine (Finset.sum_eq_single c (fun j _ hj ↦ ?_)
        (fun hc ↦ (hc (Finset.mem_univ c)).elim)).trans ?_
      · simp [Matrix.hadamard_apply, hj.symm]
      · simp [Matrix.hadamard_apply]
    have hsq : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [Matrix.hadamard_apply, Matrix.hadamard_apply, applyActivation_apply, PiLp.smul_apply,
      smul_eq_mul, h1G, precompV_apply, matDiv_apply]
    dsimp only [z, WithLp.ofLp_toLp]
    have harg : (-1 : ℝ) ^ (i : ℕ) * α * (G_arr i c c * x.ofLp c) =
        (-1 : ℝ) ^ (i : ℕ) * α * G_arr i c c * x.ofLp c := by ring
    have hEF_ne : EF r c ≠ 0 := (hβ.trans_le (hEF r c)).ne'
    have hEG_ne : EG c c ≠ 0 := (hβ.trans_le (hEG c)).ne'
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    rw [harg]
    field_simp [hα.ne', hsum, hEF_ne, hEG_ne, hN_ne]
  have hz_norm : ∀ i : Fin (2 * N), ‖z i‖ ≤ Q / β * R + 1 := fun i ↦ by
    have hcoord : ∀ c : Fin d, |(z i).ofLp c| ≤ Q / β * |x.ofLp c| := fun c ↦ by
      dsimp only [z, WithLp.ofLp_toLp]
      have hx_c : |x.ofLp c| ≤ R := (PiLp.norm_apply_le x c).trans hx
      have hG_abs : |G_arr i c c| ≤ 1 := by
        rw [abs_of_nonneg (hG i c).1]
        exact (hG i c).2
      have harg_le : |(-1 : ℝ) ^ (i : ℕ) * α * G_arr i c c * x.ofLp c| ≤ δ₀ := by
        calc |(-1 : ℝ) ^ (i : ℕ) * α * G_arr i c c * x.ofLp c|
            = |(-1 : ℝ) ^ (i : ℕ)| * |α| * |G_arr i c c| * |x.ofLp c| := by
                simp only [abs_mul]
          _ = α * |G_arr i c c| * |x.ofLp c| := by
                rw [abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hα]
          _ ≤ α * 1 * R := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hG_abs hα.le) hx_c
                  (abs_nonneg _) (by positivity)
          _ = α * R := by ring
          _ ≤ δ₀ := hαR
      have hσ_bd : |σ₀ ((-1 : ℝ) ^ (i : ℕ) * α * G_arr i c c * x.ofLp c)| ≤
          2 * (|σ_minus| + |σ_plus|) * (α * |x.ofLp c|) := by
        have h1 := hσ₀_growth _ harg_le
        have harg2 : |(-1 : ℝ) ^ (i : ℕ) * α * G_arr i c c * x.ofLp c| ≤ α * |x.ofLp c| := by
          calc |(-1 : ℝ) ^ (i : ℕ) * α * G_arr i c c * x.ofLp c|
              = α * |G_arr i c c| * |x.ofLp c| := by
                  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hα]
            _ ≤ α * 1 * |x.ofLp c| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_abs hα.le)
                    (abs_nonneg _)
            _ = α * |x.ofLp c| := by ring
        exact h1.trans (mul_le_mul_of_nonneg_left harg2 (by positivity))
      have hEG_pos : 0 < EG c c := hβ.trans_le (hEG c)
      have hpre_eq : |2 * (-1 : ℝ) ^ (i : ℕ) / (α * (σ_minus + σ_plus) * EG c c)| =
          2 / (α * |σ_minus + σ_plus| * EG c c) := by
        rw [abs_div, abs_mul, abs_two, abs_pow, abs_neg, abs_one, one_pow, mul_one,
          abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hEG_pos]
      have hpre_le : 2 / (α * |σ_minus + σ_plus| * EG c c) ≤
          2 / (α * |σ_minus + σ_plus| * β) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (hEG c) (mul_nonneg hα.le (abs_nonneg _))
      have hmul_eq : 2 / (α * |σ_minus + σ_plus| * β) *
          (2 * (|σ_minus| + |σ_plus|) * (α * |x.ofLp c|)) =
          (4 * (|σ_minus| + |σ_plus|) / |σ_minus + σ_plus|) * β⁻¹ * |x.ofLp c| := by
        have hsum_abs : |σ_minus + σ_plus| ≠ 0 := (abs_pos.mpr hsum).ne'
        field_simp [hα.ne', hβ.ne', hsum_abs]
        ring
      calc |2 * (-1 : ℝ) ^ (i : ℕ) / (α * (σ_minus + σ_plus) * EG c c) *
              σ₀ ((-1 : ℝ) ^ (i : ℕ) * α * G_arr i c c * x.ofLp c)|
          = |2 * (-1 : ℝ) ^ (i : ℕ) / (α * (σ_minus + σ_plus) * EG c c)| *
              |σ₀ ((-1 : ℝ) ^ (i : ℕ) * α * G_arr i c c * x.ofLp c)| := abs_mul _ _
        _ ≤ 2 / (α * |σ_minus + σ_plus| * β) *
              (2 * (|σ_minus| + |σ_plus|) * (α * |x.ofLp c|)) := by
              rw [hpre_eq]
              exact mul_le_mul hpre_le hσ_bd (abs_nonneg _) (by positivity)
        _ = (4 * (|σ_minus| + |σ_plus|) / |σ_minus + σ_plus|) * β⁻¹ * |x.ofLp c| := hmul_eq
        _ ≤ Q * β⁻¹ * |x.ofLp c| := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hQ_dir.le (inv_nonneg.mpr hβ.le)) (abs_nonneg _)
        _ = Q / β * |x.ofLp c| := by rw [div_eq_mul_inv]
    have hQβ_nn : 0 ≤ Q / β := div_nonneg (zero_le_one.trans hQ.le) hβ.le
    have hnorm_le : ‖z i‖ ≤ Q / β * ‖x‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hQβ_nn (norm_nonneg _)), mul_pow,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [← mul_pow, ← sq_abs ((z i).ofLp c), ← sq_abs (Q / β * x.ofLp c),
        abs_mul (Q / β) (x.ofLp c), abs_of_nonneg hQβ_nn]
      exact sq_le_sq' (by linarith [abs_nonneg ((z i).ofLp c), hcoord c]) (hcoord c)
    calc ‖z i‖ ≤ Q / β * ‖x‖ := hnorm_le
      _ ≤ Q / β * R := mul_le_mul_of_nonneg_left hx hQβ_nn
      _ ≤ Q / β * R + 1 := le_add_of_nonneg_right zero_le_one
  have hmat_le : ∀ i : Fin (2 * N), ‖matDiv W₁ EF ⊙ F_arr i‖ ≤ β⁻¹ * ‖W₁‖ := fun i ↦ by
    have heq : matDiv W₁ EF ⊙ F_arr i = W₁ ⊙ Matrix.of (fun r c ↦ F_arr i r c / EF r c) := by
      ext r c
      simp only [Matrix.hadamard_apply, matDiv_apply, Matrix.of_apply]
      ring
    rw [heq]
    refine frobenius_norm_hadamard_le _ _ (inv_nonneg.mpr hβ.le) fun r c ↦ ?_
    have hEF_pos : 0 < EF r c := hβ.trans_le (hEF r c)
    rw [Matrix.of_apply, abs_div, abs_of_pos hEF_pos, abs_of_nonneg (hF i r c).1, div_eq_mul_inv]
    calc F_arr i r c * (EF r c)⁻¹
        ≤ 1 * (EF r c)⁻¹ := mul_le_mul_of_nonneg_right (hF i r c).2 (inv_nonneg.mpr hEF_pos.le)
      _ = (EF r c)⁻¹ := one_mul _
      _ ≤ β⁻¹ := inv_anti₀ hβ (hEF r c)
  have hterm_le : ∀ i : Fin (2 * N),
      ‖matVecMul (matDiv W₁ EF ⊙ F_arr i) (z i)‖ ≤ β⁻¹ * ‖W₁‖ * (Q / β * R + 1) := fun i ↦ by
    calc ‖matVecMul (matDiv W₁ EF ⊙ F_arr i) (z i)‖
        ≤ ‖matDiv W₁ EF ⊙ F_arr i‖ * ‖z i‖ := norm_matVecMul_le_frobenius _ _
      _ ≤ (β⁻¹ * ‖W₁‖) * (Q / β * R + 1) :=
          mul_le_mul (hmat_le i) (hz_norm i) (norm_nonneg _) (by positivity)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  rw [hvec_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2N_pos.le)]
  calc (2 * (N : ℝ))⁻¹ * ‖∑ i : Fin (2 * N), matVecMul (matDiv W₁ EF ⊙ F_arr i) (z i)‖
      ≤ (2 * (N : ℝ))⁻¹ * ∑ i : Fin (2 * N), ‖matVecMul (matDiv W₁ EF ⊙ F_arr i) (z i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr h2N_pos.le)
    _ ≤ (2 * (N : ℝ))⁻¹ * ∑ _i : Fin (2 * N), (β⁻¹ * ‖W₁‖ * (Q / β * R + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i)
            (inv_nonneg.mpr h2N_pos.le)
    _ = β⁻¹ * ‖W₁‖ * (Q / β * R + 1) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
            ← mul_assoc, inv_mul_cancel₀ h2N_pos.ne', one_mul]

/-- Inductive layer-1 radius bound `‖alphaNLeafEval ... x‖ < R_seq (firstLayerIdx ctx).succ - 1`
on `closedBall 0 ctx.R` (`UADNNs.tex:2142-2145`). -/
theorem norm_alphaNLeafEval_lt {d : ℕ} {ctx : FilteredBaseNet d}
    {R_seq : Fin (ctx.net.L + 1) → ℝ} (hR : ValidRadii ctx R_seq)
    {σ₀ : ℝ → ℝ} {σ_minus σ_plus : ℝ} (hsum : σ_minus + σ_plus ≠ 0)
    (hQ_dir : 4 * (|σ_minus| + |σ_plus|) / |σ_minus + σ_plus| < ctx.Q)
    {δ₀ : ℝ} (hσ₀_growth : ∀ t : ℝ, |t| ≤ δ₀ → |σ₀ t| ≤ 2 * (|σ_minus| + |σ_plus|) * |t|)
    {α : ℝ} (hα : 0 < α) (hαR : α * ctx.R ≤ δ₀) {N : ℕ} (hN : 0 < N)
    {EF : Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ} {EG : Matrix (Fin d) (Fin d) ℝ}
    (hEF : ∀ r c, ctx.β ≤ EF r c) (hEG : ∀ c, ctx.β ≤ EG c c)
    (F_arr : Fin (2 * N) → Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ)
    (G_arr : Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ)
    (hF : ∀ i r c, 0 ≤ F_arr i r c ∧ F_arr i r c ≤ 1)
    (hG : ∀ i c, 0 ≤ G_arr i c c ∧ G_arr i c c ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ctx.R) :
    ‖alphaNLeafEval (firstLayerAct ctx) σ₀ (firstLayerW ctx) (firstLayerB ctx)
        σ_minus σ_plus α N EF EG F_arr G_arr x‖ <
      R_seq (firstLayerIdx ctx).succ - 1 := by
  have hx_norm : ‖x‖ ≤ ctx.R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hpre_le := norm_precompZ_sub_bias_le hsum (firstLayerW ctx) (firstLayerB ctx)
    hα ctx.hβ_pos ctx.hQ hQ_dir hσ₀_growth hαR hN hEF hEG F_arr G_arr hF hG hx_norm
  have hlt : ‖precompZ σ₀ (precompV (firstLayerW ctx) σ_minus σ_plus α EF EG)
        (firstLayerB ctx) α N F_arr G_arr x - firstLayerB ctx‖ <
      ctx.β⁻¹ * ‖ctx.net.W (firstLayerIdx ctx)‖ * R_seq (firstLayerIdx ctx).castSucc + 1 := by
    have hR0 : R_seq (firstLayerIdx ctx).castSucc = ctx.Q / ctx.β * ctx.R + 1 := hR.1
    rw [hR0, ← norm_firstLayerW ctx]
    linarith
  have hact := hR.2 (firstLayerIdx ctx) _ hlt
  rw [← firstLayerB_def] at hact
  rw [alphaNLeafEval_def, firstLayerAct_def]
  simpa only [sub_add_cancel] using hact

end MainAverageHelpers

/-! ### Main Theorem (`th:main-average`) -/

section MainAverageTheorem

/-- Theorem `th:main-average` (`UADNNs.tex:1067-1113`): for `0 < ε < 1`, a full dropout-tree
`Γ` satisfying `ApProp Γ R_seq δ ε`, `{0, 1}`-valued leaf precomposition filter distributions
`(μ ℓ, ν ℓ)` with success probabilities `≥ β`, and a continuous zeroth-layer activation `σ₀`
with `σ₀(0) = 0`, one-sided derivatives `σ_-, σ_+` at `0`, `σ_- + σ_+ ≠ 0`, and
`4 (|σ_-| + |σ_+|) / |σ_- + σ_+| < ctx.Q`, for all sufficiently small `α > 0` and large
`N : ℕ`:
1. `Ξ.P[sup_{x ∈ closedBall 0 ctx.R} |Ξ.netEval x - ctx.net.eval x| > ε] < ε`,
2. `(∫ |sup_{x ∈ closedBall 0 ctx.R} |Ξ.netEval x - ctx.net.eval x||^q dΞ.P)^(1/q) < ε`, and
3. `sup_{x ∈ closedBall 0 ctx.R} |AlphaNPrecomp.netAvgFilt ... x - ctx.net.eval x| < ε`. -/
theorem th_main_average {d : ℕ} (ctx : FilteredBaseNet d)
    {R_seq : Fin (ctx.net.L + 1) → ℝ} (hR : ValidRadii ctx R_seq)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    {δ : ℝ} (hδ : 0 < δ) (hap : ApProp Γ R_seq δ ε)
    (μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ))
    [∀ ℓ, IsProbabilityMeasure (μ ℓ)]
    (ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ))
    [∀ ℓ, IsProbabilityMeasure (ν ℓ)]
    (hμ_bin : ∀ ℓ, ∀ᵐ A ∂(μ ℓ), ∀ r c, A r c = 0 ∨ A r c = 1)
    (hν_bin : ∀ ℓ, ∀ᵐ A ∂(ν ℓ), ∀ r c, A r c = 0 ∨ A r c = 1)
    (hμ_prob : ∀ ℓ r c, ctx.β ≤ (μ ℓ).real {A | A r c = 1})
    (hν_prob : ∀ ℓ r c, ctx.β ≤ (ν ℓ).real {A | A r c = 1})
    {σ₀ : ℝ → ℝ} (hσ₀_cont : Continuous σ₀) (hσ₀_zero : σ₀ 0 = 0)
    {σ_minus σ_plus : ℝ}
    (h_minus : HasDerivWithinAt σ₀ σ_minus (Iic 0) 0)
    (h_plus : HasDerivWithinAt σ₀ σ_plus (Ici 0) 0)
    (hsum : σ_minus + σ_plus ≠ 0)
    (hQ_dir : 4 * (|σ_minus| + |σ_plus|) / |σ_minus + σ_plus| < ctx.Q) :
    ∃ α₀ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ N : ℕ, N₀ ≤ N →
      (∀ (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν),
        Ξ.P.real {ω | ε < sSup ((fun x ↦ |Ξ.netEval hfull ω x - ctx.net.eval x|) ''
          Metric.closedBall 0 ctx.R)} < ε ∧
        (∫ ω, (sSup ((fun x ↦ |Ξ.netEval hfull ω x - ctx.net.eval x|) ''
          Metric.closedBall 0 ctx.R)) ^ ctx.q ∂Ξ.P) ^ (1 / ctx.q) < ε) ∧
      sSup ((fun x ↦ |AlphaNPrecomp.netAvgFilt Γ hfull σ₀ σ_minus σ_plus α N μ ν x -
        ctx.net.eval x|) '' Metric.closedBall 0 ctx.R) < ε := by
  let R_L : ℝ := R_seq ⟨ctx.net.L, Nat.lt_succ_self ctx.net.L⟩
  have hRL_gt1 : 1 < R_L := hR.one_lt ⟨ctx.net.L, Nat.lt_succ_self ctx.net.L⟩
  have hRL_pos : 0 < R_L := zero_lt_one.trans hRL_gt1
  have hμ_bd : ∀ ℓ, ∀ᵐ A ∂(μ ℓ), ∀ r c, 0 ≤ A r c ∧ A r c ≤ 1 :=
    fun ℓ ↦ ae_zero_le_le_one_of_binary (hμ_bin ℓ)
  have hν_bd : ∀ ℓ, ∀ᵐ A ∂(ν ℓ), ∀ r c, 0 ≤ A r c ∧ A r c ≤ 1 :=
    fun ℓ ↦ ae_zero_le_le_one_of_binary (hν_bin ℓ)
  have hEF_ge : ∀ ℓ r c, ctx.β ≤ matExpect (μ ℓ) r c := fun ℓ r c ↦ by
    rw [matExpect_eq_measureReal_of_binary (hμ_bin ℓ) r c]
    exact hμ_prob ℓ r c
  have hEG_ge : ∀ ℓ c, ctx.β ≤ matExpect (ν ℓ) c c := fun ℓ c ↦ by
    rw [matExpect_eq_measureReal_of_binary (hν_bin ℓ) c c]
    exact hν_prob ℓ c c
  have hEF_pos : ∀ ℓ r c, 0 < matExpect (μ ℓ) r c :=
    fun ℓ r c ↦ ctx.hβ_pos.trans_le (hEF_ge ℓ r c)
  have hEG_pos : ∀ ℓ c, 0 < matExpect (ν ℓ) c c :=
    fun ℓ c ↦ ctx.hβ_pos.trans_le (hEG_ge ℓ c)
  have hleaves_pos : (0 : ℝ) < (Γ.leaves.card : ℝ) :=
    Nat.cast_pos.mpr Γ.leaves_nonempty.card_pos
  have hap' : Γ.P.real {ω | ε / 2 < apSup Γ δ ω} < (ε / (4 * R_L)) ^ ctx.q := hap
  let κ : ℝ := (Γ.leaves.card : ℝ)⁻¹ *
    ((ε / (4 * R_L)) ^ ctx.q - Γ.P.real {ω | ε / 2 < apSup Γ δ ω})
  have hκ_pos : 0 < κ := mul_pos (inv_pos.mpr hleaves_pos) (sub_pos.mpr hap')
  have hK_cpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ctx.R) :=
    isCompact_closedBall 0 ctx.R
  have hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ctx.R).Nonempty :=
    ⟨0, by simp [Metric.mem_closedBall, ctx.hR.le]⟩
  obtain ⟨C_psi, hC_psi⟩ := hK_cpt.exists_bound_of_continuousOn
    ((continuous_inGamma Γ).continuousOn)
  let C_bnd : ℝ := max C_psi 0
  have hC_bnd_nn : 0 ≤ C_bnd := le_max_right _ _
  have hU_uc : UniformContinuousOn (phiGammaDetRoot Γ)
      (Metric.closedBall (0 : Inp Γ) (C_bnd + 1)) :=
    (isCompact_closedBall 0 (C_bnd + 1)).uniformContinuousOn_of_continuous
      (continuous_phiGammaDetRoot Γ).continuousOn
  obtain ⟨η_uc, hη_uc_pos, hη_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp hU_uc (ε / 2) (half_pos hε_pos)
  let ζ : ℝ := min η_uc 1
  have hζ_pos : 0 < ζ := lt_min hη_uc_pos zero_lt_one
  let ρ : ℝ := min (δ / 2) (min κ (ζ / 2))
  have hρ_pos : 0 < ρ := lt_min (half_pos hδ) (lt_min hκ_pos (half_pos hζ_pos))
  obtain ⟨δ₀_act, hδ₀_act_pos, hσ₀_growth⟩ :=
    exists_abs_act_le_two_mul hσ₀_zero h_minus h_plus hsum
  have hstep : ∀ ℓ : Γ.leaves, ∃ p : {α₀ : ℝ // 0 < α₀} × {N₀ : ℕ // 1 ≤ N₀},
      ∀ α : ℝ, 0 < α → α ≤ p.1.1 → ∀ N : ℕ, p.2.1 ≤ N →
        (∀ (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν),
          Ξ.P.real {ω | ρ < sSup ((fun x ↦ ‖Ξ.leafEval ℓ ω x - psiOne ctx x‖) ''
            Metric.closedBall 0 ctx.R)} < ρ) ∧
        sSup ((fun x ↦ ‖AlphaNPrecomp.leafAvgFilt Γ σ₀ σ_minus σ_plus α N μ ν ℓ x -
          psiOne ctx x‖) '' Metric.closedBall 0 ctx.R) < ρ := fun ℓ ↦ by
    obtain ⟨α_ℓ, hα_ℓ, N_ℓ, hN_ℓ, h_ℓ⟩ := lem_Main_average_stepping_stone hσ₀_zero h_minus h_plus
      hsum μ ν hμ_bd hν_bd hEF_pos hEG_pos ℓ ctx.hR.le hρ_pos
    exact ⟨⟨⟨α_ℓ, hα_ℓ⟩, ⟨N_ℓ, hN_ℓ⟩⟩, h_ℓ⟩
  choose param hparam using hstep
  have hfuniv_ne : (Finset.univ : Finset Γ.leaves).Nonempty := by
    obtain ⟨ℓ₀, hℓ₀⟩ := Γ.leaves_nonempty
    exact ⟨⟨ℓ₀, hℓ₀⟩, Finset.mem_univ _⟩
  let α_leaf : ℝ := (Finset.univ : Finset Γ.leaves).inf' hfuniv_ne (fun ℓ ↦ (param ℓ).1.1)
  have hα_leaf_pos : 0 < α_leaf :=
    (Finset.lt_inf'_iff hfuniv_ne).mpr fun ℓ _ ↦ (param ℓ).1.2
  let α₀ : ℝ := min α_leaf (δ₀_act / ctx.R)
  have hα₀_pos : 0 < α₀ := lt_min hα_leaf_pos (div_pos hδ₀_act_pos ctx.hR)
  let N₀ : ℕ := max 1 ((Finset.univ : Finset Γ.leaves).sup fun ℓ ↦ (param ℓ).2.1)
  refine ⟨α₀, hα₀_pos, N₀, le_max_left _ _, fun α hα_pos hα_le N hN_le ↦ ?_⟩
  have hN_ge_one : 1 ≤ N := (le_max_left _ _).trans hN_le
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN_ge_one
  have hα_ℓ_le : ∀ ℓ : Γ.leaves, α ≤ (param ℓ).1.1 := fun ℓ ↦
    hα_le.trans ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ ℓ)))
  have hN_ℓ_le : ∀ ℓ : Γ.leaves, (param ℓ).2.1 ≤ N := fun ℓ ↦
    (Finset.le_sup (f := fun ℓ ↦ (param ℓ).2.1) (Finset.mem_univ ℓ)).trans
      ((le_max_right _ _).trans hN_le)
  have hαR_le : α * ctx.R ≤ δ₀_act := by
    calc α * ctx.R ≤ (δ₀_act / ctx.R) * ctx.R :=
          mul_le_mul_of_nonneg_right (hα_le.trans (min_le_right _ _)) ctx.hR.le
      _ = δ₀_act := div_mul_cancel₀ _ ctx.hR.ne'
  refine ⟨fun Ξ ↦ ?_, ?_⟩
  · let 𝒜_ℓ : Γ.leaves → Set Ξ.Ω := fun ℓ ↦
      {ω | ρ < sSup ((fun x ↦ ‖Ξ.leafEval ℓ ω x - psiOne ctx x‖) ''
        Metric.closedBall 0 ctx.R)}
    let 𝒜 : Set Ξ.Ω := ⋃ ℓ : Γ.leaves, 𝒜_ℓ ℓ
    let ℬ : Set Ξ.Ω := Ξ.π_Γ ⁻¹' {ω' | ε / 2 < apSup Γ δ ω'}
    let Y : Ξ.Ω → ℝ := fun ω ↦
      sSup ((fun x ↦ |Ξ.netEval hfull ω x - ctx.net.eval x|) '' Metric.closedBall 0 ctx.R)
    have hY_meas : Measurable Y :=
      measurable_sSup_compact_of_continuous hK_cpt
        (fun x _ ↦ continuous_abs.measurable.comp
          ((Ξ.measurable_netEval hfull hσ₀_cont x).sub measurable_const))
        (fun ω ↦ ((Ξ.continuous_netEval hfull hσ₀_cont ω).sub
          ctx.net.continuous_eval).abs.continuousOn)
    have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ by
      refine le_csSup ((hK_cpt.image_of_continuousOn
        (((Ξ.continuous_netEval hfull hσ₀_cont ω).sub
          ctx.net.continuous_eval).abs.continuousOn)).bddAbove)
        ⟨0, by simp [Metric.mem_closedBall, ctx.hR.le], rfl⟩ |>.trans' (abs_nonneg _)
    have hsub : {ω : Ξ.Ω | ε / 2 < Y ω} ⊆ 𝒜 ∪ ℬ := by
      intro ω hω
      by_cases hA : ω ∈ 𝒜
      · exact Or.inl hA
      · right
        have hleaf_le : ∀ (ℓ : Γ.leaves)
            (x : EuclideanSpace ℝ (Fin d)), x ∈ Metric.closedBall 0 ctx.R →
            dist (Ξ.leafEval ℓ ω x) (psiOne ctx x) ≤ δ := fun ℓ x hx ↦ by
          have hnot_mem : ω ∉ 𝒜_ℓ ℓ := fun hm ↦ hA (Set.mem_iUnion.mpr ⟨ℓ, hm⟩)
          have hsup_le : sSup ((fun x ↦ ‖Ξ.leafEval ℓ ω x - psiOne ctx x‖) ''
              Metric.closedBall 0 ctx.R) ≤ ρ := not_lt.mp hnot_mem
          have hbdd : BddAbove ((fun x ↦ ‖Ξ.leafEval ℓ ω x - psiOne ctx x‖) ''
              Metric.closedBall 0 ctx.R) :=
            (hK_cpt.image_of_continuousOn
              (((Ξ.continuous_leafEval hσ₀_cont ℓ ω).sub
                (continuous_psiOne ctx)).norm.continuousOn)).bddAbove
          have hpt : ‖Ξ.leafEval ℓ ω x - psiOne ctx x‖ ≤ ρ :=
            (le_csSup hbdd ⟨x, hx, rfl⟩).trans hsup_le
          rw [dist_eq_norm]
          exact hpt.trans ((min_le_left _ _).trans (half_le_self hδ.le))
        have hY_le : Y ω ≤ apSup Γ δ (Ξ.π_Γ ω) := by
          refine csSup_le (hK_ne.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          have hxtilde : xiToInp hfull (fun ℓ ↦ Ξ.leafEval ℓ ω x) ∈
              Metric.closedBall (inGamma Γ x) δ := by
            rw [Metric.mem_closedBall, ← xiToInp_psiOne_eq_inGamma hfull x,
              dist_xiToInp_le_iff hfull hδ.le]
            exact fun ℓ ↦ hleaf_le ℓ x hx
          have hnet_eq : Ξ.netEval hfull ω x =
              phiGammaRoot Γ (Ξ.π_Γ ω) (xiToInp hfull (fun ℓ ↦ Ξ.leafEval ℓ ω x)) := by
            rw [AlphaNPrecomp.netEval_def, nnGammaXi_def]
          have heval_eq : ctx.net.eval x = phiGammaDetRoot Γ (inGamma Γ x) :=
            (phiVertexDet_inGamma_eq_eval Γ x).symm
          dsimp only
          rw [hnet_eq, heval_eq]
          exact le_apSup (Ξ.π_Γ ω) hx hxtilde
        exact lt_of_lt_of_le hω hY_le
    have hA_lt : Ξ.P.real 𝒜 < (Γ.leaves.card : ℝ) * κ := by
      have hterm_lt : ∀ ℓ : Γ.leaves, Ξ.P.real (𝒜_ℓ ℓ) < κ := fun ℓ ↦
        ((hparam ℓ α hα_pos (hα_ℓ_le ℓ) N (hN_ℓ_le ℓ)).1 Ξ).trans_le
          ((min_le_right _ _).trans (min_le_left _ _))
      have h𝒜_eq : 𝒜 = ⋃ ℓ ∈ (Finset.univ : Finset Γ.leaves), 𝒜_ℓ ℓ := by
        ext ω; simp [𝒜]
      have hsum_lt : ∑ ℓ : Γ.leaves, Ξ.P.real (𝒜_ℓ ℓ) < ∑ _ℓ : Γ.leaves, κ :=
        Finset.sum_lt_sum_of_nonempty hfuniv_ne fun ℓ _ ↦ hterm_lt ℓ
      have hcard_eq : (∑ _ℓ : Γ.leaves, κ) = (Γ.leaves.card : ℝ) * κ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [h𝒜_eq]
      exact (measureReal_biUnion_finset_le _ _).trans_lt (hsum_lt.trans_eq hcard_eq)
    have hB_eq : Ξ.P.real ℬ = Γ.P.real {ω' | ε / 2 < apSup Γ δ ω'} := by
      have hS_meas : MeasurableSet {ω' : Γ.Ω | ε / 2 < apSup Γ δ ω'} :=
        measurableSet_lt measurable_const (measurable_apSup Γ δ)
      rw [measureReal_def, measureReal_def, Ξ.hπ_Γ.measure_preimage hS_meas.nullMeasurableSet]
    have hprob_half : Ξ.P.real {ω | ε / 2 < Y ω} < (ε / (4 * R_L)) ^ ctx.q := by
      have hle : Ξ.P.real {ω | ε / 2 < Y ω} ≤ Ξ.P.real 𝒜 + Ξ.P.real ℬ :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      have hκ_eq : (Γ.leaves.card : ℝ) * κ + Γ.P.real {ω' | ε / 2 < apSup Γ δ ω'} =
          (ε / (4 * R_L)) ^ ctx.q := by
        dsimp only [κ]
        rw [← mul_assoc, mul_inv_cancel₀ hleaves_pos.ne', one_mul]
        ring
      linarith
    have hprob_full : Ξ.P.real {ω | ε < Y ω} < ε := by
      have hsub_eps : {ω | ε < Y ω} ⊆ {ω | ε / 2 < Y ω} :=
        fun ω (hω : ε < Y ω) ↦ by dsimp only [Set.mem_ofPred_eq] at hω ⊢; linarith
      have hrpow_lt : (ε / (4 * R_L)) ^ ctx.q < ε := by
        have h4RL : 1 < 4 * R_L := by linarith
        have hbase_pos : 0 < ε / (4 * R_L) := div_pos hε_pos (by positivity)
        have hbase_lt_eps : ε / (4 * R_L) < ε := div_lt_self hε_pos h4RL
        have hbase_le_one : ε / (4 * R_L) ≤ 1 := (hbase_lt_eps.trans hε_lt).le
        have hle1 : (ε / (4 * R_L)) ^ ctx.q ≤ ε / (4 * R_L) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le_one ctx.hq
        exact hle1.trans_lt hbase_lt_eps
      exact ((measureReal_mono hsub_eps).trans_lt hprob_half).trans hrpow_lt
    have hae_bd : ∀ᵐ ω ∂Ξ.P, Y ω ≤ 2 * R_L := by
      have hleaf_ae : ∀ ℓ : Γ.leaves, ∀ᵐ ω ∂Ξ.P,
          (∀ i r c, 0 ≤ Ξ.F_seq ℓ i ω r c ∧ Ξ.F_seq ℓ i ω r c ≤ 1) ∧
          (∀ i r c, 0 ≤ Ξ.G_seq ℓ i ω r c ∧ Ξ.G_seq ℓ i ω r c ≤ 1) :=
        fun ℓ ↦ ae_bounds_of_sample (Ξ.sample ℓ) (hμ_bd ℓ) (hν_bd ℓ)
      filter_upwards [ae_all_iff.mpr hleaf_ae] with ω hω
      refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hleaf_lt : ∀ ℓ : Γ.leaves,
          ‖xiToInp hfull (fun ℓ' ↦ Ξ.leafEval ℓ' ω x) ℓ‖ < R_seq (Γ.levelFin ℓ.1) - 1 := by
        intro ℓ
        rw [norm_xiToInp_apply, ← leafLevelFin_eq hfull ℓ, AlphaNPrecomp.leafEval_def]
        exact norm_alphaNLeafEval_lt hR hsum hQ_dir hσ₀_growth hα_pos hαR_le hN_pos
          (hEF_ge ℓ) (hEG_ge ℓ) (fun i ↦ Ξ.F_seq ℓ i ω) (fun i ↦ Ξ.G_seq ℓ i ω)
          (hω ℓ).1 (fun i c ↦ (hω ℓ).2 i c c) hx
      have hroot_lt : ‖phiVertex Γ Γ.root (Ξ.π_Γ ω)
          (xiToInp hfull (fun ℓ' ↦ Ξ.leafEval ℓ' ω x))‖ < R_seq (Γ.levelFin Γ.root) - 1 :=
        norm_phiVertex_lt_of_leaves_lt Γ hR (Ξ.π_Γ ω) hleaf_lt Γ.root
      have hnet_lt : |Ξ.netEval hfull ω x| < R_L := by
        have h1 : |Ξ.netEval hfull ω x| ≤
            ‖phiVertex Γ Γ.root (Ξ.π_Γ ω)
              (xiToInp hfull (fun ℓ' ↦ Ξ.leafEval ℓ' ω x))‖ := by
          rw [Ξ.netEval_def, nnGammaXi_def, phiGammaRoot_def, ← Real.norm_eq_abs]
          exact PiLp.norm_apply_le _ _
        have hR_root : R_seq (Γ.levelFin Γ.root) = R_L := by
          dsimp only [R_L]; rw [Γ.levelFin_root]
        linarith
      have hbase_lt : |ctx.net.eval x| < R_L := by
        have h1 : |ctx.net.eval x| ≤ ‖baseEvalPrefix ctx ctx.net.L le_rfl x‖ := by
          rw [FeedforwardNet.eval_def, ← Real.norm_eq_abs]
          exact PiLp.norm_apply_le _ _
        have h2 := est_transfer_Rjs hR hx ctx.net.L le_rfl
        linarith
      calc |Ξ.netEval hfull ω x - ctx.net.eval x|
          ≤ |Ξ.netEval hfull ω x| + |ctx.net.eval x| := abs_sub _ _
        _ ≤ 2 * R_L := by linarith
    exact ⟨hprob_full,
      rpow_integral_lt_of_ae_two_mul_bound hY_meas hY_nn hRL_pos hε_pos ctx.hq hae_bd hprob_half⟩
  · have havg_le : sSup ((fun x ↦ |AlphaNPrecomp.netAvgFilt Γ hfull σ₀ σ_minus σ_plus α N μ ν x -
        ctx.net.eval x|) '' Metric.closedBall 0 ctx.R) ≤ ε / 2 := by
      refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hleaf_lt : ∀ ℓ : Γ.leaves,
          ‖AlphaNPrecomp.leafAvgFilt Γ σ₀ σ_minus σ_plus α N μ ν ℓ x - psiOne ctx x‖ ≤ ρ := by
        intro ℓ
        have hsup := (hparam ℓ α hα_pos (hα_ℓ_le ℓ) N (hN_ℓ_le ℓ)).2
        have hbdd : BddAbove ((fun y ↦ ‖AlphaNPrecomp.leafAvgFilt Γ σ₀ σ_minus σ_plus α N μ ν ℓ y -
            psiOne ctx y‖) '' Metric.closedBall 0 ctx.R) :=
          (hK_cpt.image_of_continuousOn
            (((AlphaNPrecomp.continuous_leafAvgFilt Γ σ₀ hσ₀_cont σ_minus σ_plus α N μ ν ℓ).sub
              (continuous_psiOne ctx)).norm.continuousOn)).bddAbove
        exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans hsup.le
      let u : Inp Γ := xiToInp hfull (fun ℓ ↦
        AlphaNPrecomp.leafAvgFilt Γ σ₀ σ_minus σ_plus α N μ ν ℓ x)
      let v : Inp Γ := inGamma Γ x
      have huv_dist : dist u v < ζ := by
        have hle : dist u v ≤ ρ := by
          dsimp only [u, v]
          rw [← xiToInp_psiOne_eq_inGamma hfull x, dist_xiToInp_le_iff hfull hρ_pos.le]
          exact fun ℓ ↦ by rw [dist_eq_norm]; exact hleaf_lt ℓ
        exact hle.trans_lt ((min_le_right _ _).trans_lt
          ((min_le_right _ _).trans_lt (half_lt_self hζ_pos)))
      have hv_mem : v ∈ Metric.closedBall (0 : Inp Γ) (C_bnd + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hC_psi x hx).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
      have hu_mem : u ∈ Metric.closedBall (0 : Inp Γ) (C_bnd + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hv_norm : ‖v‖ ≤ C_bnd := (hC_psi x hx).trans (le_max_left _ _)
        have huv1 : dist u v ≤ 1 := (huv_dist.trans_le (min_le_right _ _)).le
        calc ‖u‖ ≤ dist u v + ‖v‖ := by
                rw [dist_eq_norm]
                calc ‖u‖ = ‖(u - v) + v‖ := by abel_nf
                  _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
          _ ≤ C_bnd + 1 := by linarith
      have huv_eta : dist u v < η_uc := huv_dist.trans_le (min_le_left _ _)
      have hroot_lt := hη_uc u hu_mem v hv_mem huv_eta
      rw [Real.dist_eq] at hroot_lt
      have hnet_eq : AlphaNPrecomp.netAvgFilt Γ hfull σ₀ σ_minus σ_plus α N μ ν x =
          phiGammaDetRoot Γ u := by
        rw [AlphaNPrecomp.netAvgFilt_def, nnGammaXiAvgFilt_def]
      have heval_eq : ctx.net.eval x = phiGammaDetRoot Γ v :=
        (phiVertexDet_inGamma_eq_eval Γ x).symm
      dsimp only
      rw [hnet_eq, heval_eq]
      exact hroot_lt.le
    linarith

end MainAverageTheorem

end Papers.arxiv_2012_10351
