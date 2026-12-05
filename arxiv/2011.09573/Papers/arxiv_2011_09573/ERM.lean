module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Hanson, Maxim Raginsky, Eduardo
   Sontag, "Learning Recurrent Neural Net Models of Nonlinear Systems", arXiv:2011.09573 (v4),
   https://arxiv.org/abs/2011.09573. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09573.Bernstein
public import Papers.arxiv_2011_09573.InputClasses
public import Papers.arxiv_2011_09573.Jets
public import Papers.arxiv_2011_09573.ODEFlow
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sound Risk Bounds, ERM Formulation, Grid Discretization, and Non-Vacuity Witness

This module formalizes:
1. The sound Bernstein-polynomial risk decomposition and the repaired Theorem 3.1 (`thm:riskbound`)
   from Section 4.2 of Hanson, Raginsky, and Sontag (`arXiv:2011.09573v4`), restoring the factor
   $T$ in the Lipschitz bound of Lemma 4.3 (`lm:Hmap`) and retaining the $k$-jet remainder
   $J^k_0(\mathsf{F}_{\Sigma,\xi} B_{k-1} u) - \mathsf{F}_{\Sigma,\xi} B_{k-1} u$.
2. The exact empirical risk minimization (ERM) objective, expected ERM risk, minimum risk, and
   pointwise/expected grid discretization bounds (`eq:RNN_ERM`, `eq:minrisk`, Section 3 and
   Section 4.3 of `arXiv:2011.09573v4`).
3. A public non-vacuity witness showing that Assumptions 2.1–2.3, Borel probability support,
   and the sample-size condition are jointly inhabited on a non-degenerate system.
-/

public section

namespace Papers.arxiv_2011_09573

open Set MeasureTheory Filter Topology Finset

/-! ### Section 1: Sound Bernstein and Jet Risk Bounds (Section 3 & Section 4.2) -/

/-- Sound Bernstein-polynomial risk bound for any RNN model $\mathsf{F}_{\Sigma,\xi}$ under
Assumptions 2.1 and 2.2, restoring the factor $T$ in the Lipschitz bound of Lemma 4.3, and
retaining the actual degree-$k$ Bernstein polynomial
$(\mathsf{S}^*_{k+1} \circ \mathsf{S}_{k+1} \circ \mathsf{F}_{\Sigma,\xi}
\circ \mathsf{S}^*_k \circ \mathsf{S}_k) u = B_k(\mathsf{F}_{\Sigma,\xi} B_{k-1} u)$. -/
theorem sound_bernstein_riskbound {n : ℕ} {T : ℝ} (hT : 0 < T)
    [MeasurableSpace C(Icc (0 : ℝ) T, ℝ)]
    (U : Set C(Icc (0 : ℝ) T, ℝ)) (R : ℝ) (ωU : ℝ → ℝ)
    (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ)) (ωY : ℝ → ℝ)
    (μ : Measure C(Icc (0 : ℝ) T, ℝ)) [IsProbabilityMeasure μ] (hsupp : μ Uᶜ = 0)
    (h21 : Assumption21 U R ωU) (h22 : Assumption22 F U ωY)
    (p : RNNParams n) {k : ℕ} (hk : 2 ≤ k)
    (hF_int : Integrable (fun u ↦ ‖rnnIOMap hT p u - F u‖) μ)
    (hB_int : Integrable (fun u ↦
      ‖SStarMap T (k + 1) (SMap hT (k + 1)
          (rnnIOMap hT p (SStarMap T k (SMap hT k u)))) -
        SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖) μ) :
    supRisk F (rnnIOMap hT p) μ ≤
      2 * ωY (T / Real.sqrt k) +
        2 * ‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T) * ωU (2 * T / Real.sqrt k) +
        2 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * Real.sqrt ((n : ℝ) / k) +
        ∫ u, ‖SStarMap T (k + 1) (SMap hT (k + 1)
          (rnnIOMap hT p (SStarMap T k (SMap hT k u)))) -
          SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖ ∂μ := by
  rw [assumption21_def] at h21
  rw [assumption22_def] at h22
  have hk1 : 1 ≤ k := by omega
  have hlip := rnnIOMap_lip_exp hT p
  set C₀ : ℝ :=
    2 * ωY (T / Real.sqrt k) +
      2 * ‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T) * ωU (2 * T / Real.sqrt k) +
      2 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * Real.sqrt ((n : ℝ) / k)
  have hpt : ∀ u ∈ U, ‖rnnIOMap hT p u - F u‖ ≤ C₀ +
      ‖SStarMap T (k + 1) (SMap hT (k + 1)
        (rnnIOMap hT p (SStarMap T k (SMap hT k u)))) -
        SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖ := by
    intro u hu
    set G := rnnIOMap hT p
    set A₁ := SStarMap T (k + 1) (SMap hT (k + 1) (F u))
    set A₂ := SStarMap T (k + 1) (SMap hT (k + 1) (G (SStarMap T k (SMap hT k u))))
    have htri : ‖G u - F u‖ ≤ ‖F u - A₁‖ + ‖G u - A₂‖ + ‖A₂ - A₁‖ := by
      have h1 : ‖G u - F u‖ ≤ ‖G u - A₂‖ + ‖A₂ - F u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h2 : ‖A₂ - F u‖ ≤ ‖A₂ - A₁‖ + ‖A₁ - F u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev A₁ (F u)] at h2
      linarith
    have hT1 : ‖F u - A₁‖ ≤ 2 * ωY (T / Real.sqrt k) := by
      have hA1 : A₁ = bernsteinOp hT k (F u) := by
        simpa [A₁] using SStarMap_comp_SMap_eq_bernsteinOp hT (by omega : 1 ≤ k + 1) (F u)
      have hmodY : HasModulusOfContinuity (F u) ωY := by
        rw [hasModulusOfContinuity_def]; exact ⟨h22.1, h22.2 u hu⟩
      rw [hA1]
      exact norm_sub_bernsteinOp_le hT hk1 (F u) hmodY
    have hT2 : ‖G u - A₂‖ ≤
        2 * ‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T) * ωU (2 * T / Real.sqrt k) +
          2 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * Real.sqrt ((n : ℝ) / k) := by
      have hSS := lemma_SS_apx hT hlip.1 hk u
      have h1 : 2 * lipNorm G * Metric.modulusOfContinuity u (2 * T / Real.sqrt k) ≤
          2 * ‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T) *
            ωU (2 * T / Real.sqrt k) := by
        have hm1 : Metric.modulusOfContinuity u (2 * T / Real.sqrt k) ≤
            ωU (2 * T / Real.sqrt k) := h21.2.2.2.2 u hu _ (by positivity)
        have hlip_le : 2 * lipNorm G ≤ 2 * (‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T)) :=
          mul_le_mul_of_nonneg_left hlip.2 (by norm_num)
        calc
          2 * lipNorm G * Metric.modulusOfContinuity u (2 * T / Real.sqrt k)
              ≤ 2 * (‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T)) *
                ωU (2 * T / Real.sqrt k) :=
            mul_le_mul hlip_le hm1 (Metric.modulusOfContinuity_nonneg _ _) (by positivity)
          _ = 2 * ‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T) *
                ωU (2 * T / Real.sqrt k) := by ring
      have h2 : 2 * Metric.modulusOfContinuity (G (bernsteinOp hT (k - 1) u)) (T / Real.sqrt k) ≤
          2 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * Real.sqrt ((n : ℝ) / k) := by
        have hmod := rnnIOMap_modulus hT p (bernsteinOp hT (k - 1) u)
          (δ := T / Real.sqrt k) (by positivity)
        have hexp : (1 : ℝ) ≤ Real.exp (spectralNorm p.A * T) :=
          Real.one_le_exp (mul_nonneg (spectralNorm_nonneg p.A) hT.le)
        have hsqrt_div : Real.sqrt ((n : ℝ) / k) = Real.sqrt n / Real.sqrt k :=
          Real.sqrt_div (Nat.cast_nonneg n) k
        calc
          2 * Metric.modulusOfContinuity (G (bernsteinOp hT (k - 1) u)) (T / Real.sqrt k)
              ≤ 2 * (‖p.c‖ * Real.sqrt n * (T / Real.sqrt k)) :=
            mul_le_mul_of_nonneg_left hmod (by norm_num)
          _ = 2 * ‖p.c‖ * T * 1 * (Real.sqrt n / Real.sqrt k) := by ring
          _ ≤ 2 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * (Real.sqrt n / Real.sqrt k) := by
            gcongr
          _ = 2 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * Real.sqrt ((n : ℝ) / k) := by
            rw [hsqrt_div]
      linarith
    linarith
  have hae : ∀ᵐ u ∂μ, ‖rnnIOMap hT p u - F u‖ ≤ C₀ +
      ‖SStarMap T (k + 1) (SMap hT (k + 1)
        (rnnIOMap hT p (SStarMap T k (SMap hT k u)))) -
        SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖ := by
    have hmem : ∀ᵐ u ∂μ, u ∈ U := by rw [ae_iff]; exact hsupp
    filter_upwards [hmem] with u hu
    exact hpt u hu
  rw [supRisk_def]
  have hint := integral_mono_ae hF_int ((integrable_const C₀).add hB_int) hae
  simp only [Pi.add_apply] at hint
  rw [integral_add (integrable_const C₀) hB_int, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hint
  exact hint

private lemma two_mul_rnnIOMap_modulus_le {n : ℕ} {T : ℝ} (hT : 0 < T) (p : RNNParams n)
    (w : C(Icc (0 : ℝ) T, ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    2 * Metric.modulusOfContinuity (rnnIOMap hT p w) (T / Real.sqrt k) ≤
      2 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * Real.sqrt ((n : ℝ) / k) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmod := rnnIOMap_modulus hT p w (δ := T / Real.sqrt k) (by positivity)
  have hexp : (1 : ℝ) ≤ Real.exp (spectralNorm p.A * T) :=
    Real.one_le_exp (mul_nonneg (spectralNorm_nonneg p.A) hT.le)
  have hsqrt_div : Real.sqrt ((n : ℝ) / k) = Real.sqrt n / Real.sqrt k :=
    Real.sqrt_div (Nat.cast_nonneg n) k
  calc
    2 * Metric.modulusOfContinuity (rnnIOMap hT p w) (T / Real.sqrt k)
        ≤ 2 * (‖p.c‖ * Real.sqrt n * (T / Real.sqrt k)) :=
      mul_le_mul_of_nonneg_left hmod (by norm_num)
    _ = 2 * ‖p.c‖ * T * 1 * (Real.sqrt n / Real.sqrt k) := by ring
    _ ≤ 2 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * (Real.sqrt n / Real.sqrt k) := by
      gcongr
    _ = 2 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * Real.sqrt ((n : ℝ) / k) := by
      rw [hsqrt_div]

/-- Repaired Theorem 3.1 (`thm:riskbound`) for any RNN model $\mathsf{F}_{\Sigma,\xi}$ under
Assumptions 2.1 and 2.2: restores the factor $T$ in the Lipschitz bound of Lemma 4.3 (`lm:Hmap`)
and separates the degree-$k$ Bernstein approximation error from the $k$-jet remainder
$J^k_0(\mathsf{F}_{\Sigma,\xi} B_{k-1} u) - \mathsf{F}_{\Sigma,\xi} B_{k-1} u$. -/
theorem sound_thm_riskbound {n : ℕ} {T : ℝ} (hT : 0 < T)
    [MeasurableSpace C(Icc (0 : ℝ) T, ℝ)]
    (U : Set C(Icc (0 : ℝ) T, ℝ)) (R : ℝ) (ωU : ℝ → ℝ)
    (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ)) (ωY : ℝ → ℝ)
    (μ : Measure C(Icc (0 : ℝ) T, ℝ)) [IsProbabilityMeasure μ] (hsupp : μ Uᶜ = 0)
    (h21 : Assumption21 U R ωU) (h22 : Assumption22 F U ωY)
    (p : RNNParams n) {k : ℕ} (hk : 2 ≤ k)
    (hF_int : Integrable (fun u ↦ ‖rnnIOMap hT p u - F u‖) μ)
    (hJ_int : Integrable (fun u ↦
      ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
        rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖) μ)
    (hE_int : Integrable (fun u ↦
      ‖SStarMap T (k + 1) (jetMap k p (SMap hT k u)) -
        SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖) μ) :
    supRisk F (rnnIOMap hT p) μ ≤
      2 * ωY (T / Real.sqrt k) +
        2 * ‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T) *
          ωU (2 * T / Real.sqrt k) +
        4 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * Real.sqrt ((n : ℝ) / k) +
        ∫ u, ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
          rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖ ∂μ +
        ∫ u, ‖SStarMap T (k + 1) (jetMap k p (SMap hT k u)) -
          SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖ ∂μ := by
  rw [assumption21_def] at h21
  rw [assumption22_def] at h22
  have hk1 : 1 ≤ k := by omega
  have hlip := rnnIOMap_lip_exp hT p
  set C₁ : ℝ :=
    2 * ωY (T / Real.sqrt k) +
      2 * ‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T) * ωU (2 * T / Real.sqrt k) +
      4 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * Real.sqrt ((n : ℝ) / k)
  have hpt : ∀ u ∈ U, ‖rnnIOMap hT p u - F u‖ ≤ C₁ +
      ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
        rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖ +
      ‖SStarMap T (k + 1) (jetMap k p (SMap hT k u)) -
        SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖ := by
    intro u hu
    set G := rnnIOMap hT p
    set w := bernsteinOp hT (k - 1) u
    set A₁ := SStarMap T (k + 1) (SMap hT (k + 1) (F u))
    set A₂ := SStarMap T (k + 1) (SMap hT (k + 1) (G (SStarMap T k (SMap hT k u))))
    set A₃ := SStarMap T (k + 1) (jetMap k p (SMap hT k u))
    have htri : ‖G u - F u‖ ≤ ‖F u - A₁‖ + ‖G u - A₂‖ + ‖A₂ - A₃‖ + ‖A₃ - A₁‖ := by
      have h1 : ‖G u - F u‖ ≤ ‖G u - A₂‖ + ‖A₂ - F u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h2 : ‖A₂ - F u‖ ≤ ‖A₂ - A₃‖ + ‖A₃ - F u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h3 : ‖A₃ - F u‖ ≤ ‖A₃ - A₁‖ + ‖A₁ - F u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev A₁ (F u)] at h3
      linarith
    have hT1 : ‖F u - A₁‖ ≤ 2 * ωY (T / Real.sqrt k) := by
      have hA1 : A₁ = bernsteinOp hT k (F u) := by
        simpa [A₁] using SStarMap_comp_SMap_eq_bernsteinOp hT (by omega : 1 ≤ k + 1) (F u)
      have hmodY : HasModulusOfContinuity (F u) ωY := by
        rw [hasModulusOfContinuity_def]; exact ⟨h22.1, h22.2 u hu⟩
      rw [hA1]
      exact norm_sub_bernsteinOp_le hT hk1 (F u) hmodY
    have hT2 : ‖G u - A₂‖ ≤
        2 * ‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T) * ωU (2 * T / Real.sqrt k) +
          2 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * Real.sqrt ((n : ℝ) / k) := by
      have hSS := lemma_SS_apx hT hlip.1 hk u
      have h1 : 2 * lipNorm G * Metric.modulusOfContinuity u (2 * T / Real.sqrt k) ≤
          2 * ‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T) *
            ωU (2 * T / Real.sqrt k) := by
        have hm1 : Metric.modulusOfContinuity u (2 * T / Real.sqrt k) ≤
            ωU (2 * T / Real.sqrt k) := h21.2.2.2.2 u hu _ (by positivity)
        have hlip_le :
            2 * lipNorm G ≤ 2 * (‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T)) :=
          mul_le_mul_of_nonneg_left hlip.2 (by norm_num)
        calc
          2 * lipNorm G * Metric.modulusOfContinuity u (2 * T / Real.sqrt k)
              ≤ 2 * (‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T)) *
                ωU (2 * T / Real.sqrt k) :=
            mul_le_mul hlip_le hm1 (Metric.modulusOfContinuity_nonneg _ _) (by positivity)
          _ = 2 * ‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T) *
                ωU (2 * T / Real.sqrt k) := by ring
      have h2 := two_mul_rnnIOMap_modulus_le hT p w hk1
      linarith
    have hT3 : ‖A₂ - A₃‖ ≤
        2 * ‖p.c‖ * T * Real.exp (spectralNorm p.A * T) * Real.sqrt ((n : ℝ) / k) +
          ‖jetPolyIcc hT k (G w) - G w‖ := by
      have hA2 : A₂ = bernsteinOp hT k (G w) := by
        dsimp [A₂]
        rw [SStarMap_comp_SMap_eq_bernsteinOp hT hk1 u]
        simpa [w] using
          SStarMap_comp_SMap_eq_bernsteinOp hT (by omega : 1 ≤ k + 1) (G w)
      have hA3 : A₃ = jetPolyIcc hT k (G w) := SStarMap_jetMap_SMap_eq_jetPolyIcc hT p hk1 u
      have htri3 : ‖A₂ - A₃‖ ≤ ‖G w - bernsteinOp hT k (G w)‖ + ‖jetPolyIcc hT k (G w) - G w‖ := by
        rw [hA2, hA3]
        calc
          ‖bernsteinOp hT k (G w) - jetPolyIcc hT k (G w)‖
              ≤ ‖bernsteinOp hT k (G w) - G w‖ + ‖G w - jetPolyIcc hT k (G w)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖G w - bernsteinOp hT k (G w)‖ + ‖jetPolyIcc hT k (G w) - G w‖ := by
              rw [norm_sub_rev (bernsteinOp hT k (G w)) (G w),
                norm_sub_rev (G w) (jetPolyIcc hT k (G w))]
      have hB_err : ‖G w - bernsteinOp hT k (G w)‖ ≤
          2 * Metric.modulusOfContinuity (G w) (T / Real.sqrt k) :=
        norm_sub_bernsteinOp_le hT hk1 (G w) (hasModulusOfContinuity_self (G w))
      have h2 := two_mul_rnnIOMap_modulus_le hT p w hk1
      linarith
    linarith
  have hae : ∀ᵐ u ∂μ, ‖rnnIOMap hT p u - F u‖ ≤ C₁ +
      ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
        rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖ +
      ‖SStarMap T (k + 1) (jetMap k p (SMap hT k u)) -
        SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖ := by
    have hmem : ∀ᵐ u ∂μ, u ∈ U := by rw [ae_iff]; exact hsupp
    filter_upwards [hmem] with u hu
    exact hpt u hu
  rw [supRisk_def]
  have hCJ : Integrable (fun u ↦ C₁ +
      ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
        rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖) μ :=
    (integrable_const C₁).add hJ_int
  have hint := integral_mono_ae hF_int (hCJ.add hE_int) hae
  simp only [Pi.add_apply] at hint
  rw [integral_add hCJ hE_int, integral_add (integrable_const C₁) hJ_int,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  exact hint

/-! ### Section 2: ERM Definitions and Grid Discretization Bounds (Section 3 & Section 4.3) -/

/-- The equispaced grid point $t_j = j T / k \in [0, T]$ for $1 \le j \le k$ (indexed by
`j : Fin k` via $j + 1$). -/
noncomputable def ermGrid {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    Icc (0 : ℝ) T :=
  ⟨((j : ℕ) + 1 : ℝ) * T / (k : ℝ), by positivity, by
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [div_le_iff₀ hk']
    have hj : ((j : ℕ) + 1 : ℝ) ≤ k := by exact_mod_cast j.isLt
    nlinarith⟩

@[simp] theorem ermGrid_val {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    (ermGrid hT hk j : ℝ) = ((j : ℕ) + 1 : ℝ) * T / (k : ℝ) := by rfl

/-- Pointwise ERM loss
$g_{\Sigma,\xi}(v, z) := \max_{1 \le j \le k} |(\mathsf{S}^*_{k+1} \circ Y_{k,\Sigma,\xi}) v(t_j)
- (\mathsf{S}^*_{k+1} z)(t_j)|$ (Section 4.3). -/
noncomputable def ermLoss {n : ℕ} {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (p : RNNParams n) (v : Fin k → ℝ) (z : Fin (k + 1) → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) fun j : Fin k ↦
    |SStarMap T (k + 1) (jetMap k p v) (ermGrid hT hk j) -
      SStarMap T (k + 1) z (ermGrid hT hk j)|

lemma ermLoss_def {n : ℕ} {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (p : RNNParams n) (v : Fin k → ℝ) (z : Fin (k + 1) → ℝ) :
    ermLoss hT hk p v z =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
        fun j : Fin k ↦
          |SStarMap T (k + 1) (jetMap k p v) (ermGrid hT hk j) -
            SStarMap T (k + 1) z (ermGrid hT hk j)| := by rfl

/-- The ERM loss $g_{\Sigma,\xi}(v, z)$ is always nonnegative. -/
theorem ermLoss_nonneg {n : ℕ} {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (p : RNNParams n) (v : Fin k → ℝ) (z : Fin (k + 1) → ℝ) :
    0 ≤ ermLoss hT hk p v z := by
  rw [ermLoss_def]
  exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun j : Fin k ↦
    |SStarMap T (k + 1) (jetMap k p v) (ermGrid hT hk j) -
      SStarMap T (k + 1) z (ermGrid hT hk j)|) (Finset.mem_univ ⟨0, hk⟩))

private lemma abs_sub_le_modulusOfContinuity' {T : ℝ} (u : C(Icc (0 : ℝ) T, ℝ))
    (x y : Icc (0 : ℝ) T) {δ : ℝ} (hxy : |(x : ℝ) - (y : ℝ)| ≤ δ) :
    |u x - u y| ≤ Metric.modulusOfContinuity u δ := by
  have hbdd : Bornology.IsBounded ((fun z : Icc (0 : ℝ) T ↦ u z) '' Set.univ) := by
    rw [Set.image_univ]; exact (isCompact_range u.continuous).isBounded
  have hdist : dist x y ≤ δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hxy
  rw [Metric.modulusOfContinuity_apply]
  simpa [Real.norm_eq_abs] using
    Metric.norm_sub_le_modulusOfContinuityOn hbdd (Set.mem_univ x) (Set.mem_univ y) hdist

private lemma exists_ermGrid_dist_le {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (t : Icc (0 : ℝ) T) :
    ∃ j : Fin k, |(t : ℝ) - (ermGrid hT hk j : ℝ)| ≤ T / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases le_or_gt (t : ℝ) (T / (k : ℝ)) with hle | hgt
  · refine ⟨⟨0, hk⟩, ?_⟩
    rw [ermGrid_val]
    simp only [Nat.cast_zero, zero_add, one_mul]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [t.2.1]
  · rcases eq_or_lt_of_le t.2.2 with hT_eq | ht_lt
    · refine ⟨⟨k - 1, Nat.sub_lt hk one_pos⟩, ?_⟩
      rw [ermGrid_val, hT_eq]
      have hk1 : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hk
      rw [hk1, mul_div_cancel_left₀ _ hkpos.ne', sub_self, abs_zero]
      positivity
    · set m : ℕ := Nat.floor ((k : ℝ) * (t : ℝ) / T)
      have hratio_gt : (1 : ℝ) < (k : ℝ) * (t : ℝ) / T := by
        rw [one_lt_div hT]
        exact (div_lt_iff₀' hkpos).mp hgt
      have hratio_lt : (k : ℝ) * (t : ℝ) / T < (k : ℝ) := by
        rw [div_lt_iff₀ hT]
        exact mul_lt_mul_of_pos_left ht_lt hkpos
      have hm_ge : 1 ≤ m := Nat.le_floor (by simpa using hratio_gt.le)
      have hm_lt : m < k := (Nat.floor_lt (by positivity)).mpr hratio_lt
      refine ⟨⟨m - 1, by omega⟩, ?_⟩
      rw [ermGrid_val]
      have hm1 : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hm_ge
      rw [hm1]
      have hm_lo : (m : ℝ) ≤ (k : ℝ) * (t : ℝ) / T := Nat.floor_le (by positivity)
      have hm_hi : (k : ℝ) * (t : ℝ) / T < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlo : (m : ℝ) * T / (k : ℝ) ≤ (t : ℝ) := by
        rw [div_le_iff₀ hkpos]
        exact ((le_div_iff₀ hT).mp hm_lo).trans_eq (by ring)
      have hhi : (t : ℝ) < ((m : ℝ) + 1) * T / (k : ℝ) := by
        rw [lt_div_iff₀ hkpos]
        linarith [(div_lt_iff₀ hT).mp hm_hi]
      rw [add_mul, one_mul, add_div] at hhi
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith

/-- Pointwise grid-to-sup-norm discretization bound (Section 4.3 of `arXiv:2011.09573v4`):
bounds $\|(\mathsf{S}^*_{k+1} \circ Y_{k,\Sigma,\xi} \circ \mathsf{S}_k) u -
(\mathsf{S}^*_{k+1} \circ \mathsf{S}_{k+1} \circ \mathsf{F}) u\|_\infty$ by the grid ERM loss
plus the modulus discretization errors and twice the $k$-jet remainder
$\|J^k_0(\mathsf{F}_{\Sigma,\xi} B_{k-1} u) - \mathsf{F}_{\Sigma,\xi} B_{k-1} u\|_\infty$. -/
theorem sound_grid_discretization_bound {n : ℕ} {T : ℝ} (hT : 0 < T)
    (U : Set C(Icc (0 : ℝ) T, ℝ)) (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ))
    (ωY : ℝ → ℝ) (h22 : Assumption22 F U ωY) {M : ℝ} (hM : 0 ≤ M)
    {p : RNNParams n} (hp : p ∈ rnnModelClass n M) {k : ℕ} (hk : 2 ≤ k)
    {u : C(Icc (0 : ℝ) T, ℝ)} (hu : u ∈ U) :
    ‖SStarMap T (k + 1) (jetMap k p (SMap hT k u)) -
        SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖ ≤
      ermLoss hT (by omega : 1 ≤ k) p (SMap hT k u) (SMap hT (k + 1) (F u)) +
        (2 * Real.sqrt n / (k : ℝ)) * M * T * Real.exp (M * T) +
        2 * ωY (T / (k : ℝ)) +
        2 * ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
          rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖ := by
  have hk1 : 1 ≤ k := by omega
  set f : C(Icc (0 : ℝ) T, ℝ) := rnnIOMap hT p (bernsteinOp hT (k - 1) u)
  set J : C(Icc (0 : ℝ) T, ℝ) := SStarMap T (k + 1) (jetMap k p (SMap hT k u))
  set B : C(Icc (0 : ℝ) T, ℝ) := SStarMap T (k + 1) (SMap hT (k + 1) (F u))
  have hJ_eq : J = jetPolyIcc hT k f := SStarMap_jetMap_SMap_eq_jetPolyIcc hT p hk1 u
  have hB_eq : B = bernsteinOp hT k (F u) := by
    simpa [B] using SStarMap_comp_SMap_eq_bernsteinOp hT (by omega : 1 ≤ k + 1) (F u)
  rw [assumption22_def] at h22
  have hω_nn : 0 ≤ ωY (T / (k : ℝ)) := h22.1.nonneg (by positivity)
  have hloss_nn : 0 ≤ ermLoss hT hk1 p (SMap hT k u) (SMap hT (k + 1) (F u)) :=
    ermLoss_nonneg hT hk1 p _ _
  have hRHS_nn : 0 ≤ ermLoss hT hk1 p (SMap hT k u) (SMap hT (k + 1) (F u)) +
      (2 * Real.sqrt n / (k : ℝ)) * M * T * Real.exp (M * T) +
      2 * ωY (T / (k : ℝ)) + 2 * ‖jetPolyIcc hT k f - f‖ := by positivity
  refine (ContinuousMap.norm_le _ hRHS_nn).mpr fun t ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  obtain ⟨j, htj⟩ := exists_ermGrid_dist_le hT hk1 t
  set tj : Icc (0 : ℝ) T := ermGrid hT hk1 j
  have htri : |J t - B t| ≤ |J tj - B tj| + |J t - J tj| + |B tj - B t| := by
    have h1 : |J t - B t| ≤ |J t - J tj| + |J tj - B t| := abs_sub_le _ _ _
    have h2 : |J tj - B t| ≤ |J tj - B tj| + |B tj - B t| := abs_sub_le _ _ _
    linarith
  have hloss : |J tj - B tj| ≤ ermLoss hT hk1 p (SMap hT k u) (SMap hT (k + 1) (F u)) := by
    rw [ermLoss_def]
    exact Finset.le_sup' (f := fun j' : Fin k ↦
      |SStarMap T (k + 1) (jetMap k p (SMap hT k u)) (ermGrid hT hk1 j') -
        SStarMap T (k + 1) (SMap hT (k + 1) (F u)) (ermGrid hT hk1 j')|) (Finset.mem_univ j)
  have hJ_diff : |J t - J tj| ≤
      2 * ‖jetPolyIcc hT k f - f‖ + (2 * Real.sqrt n / (k : ℝ)) * M * T * Real.exp (M * T) := by
    rw [hJ_eq]
    have htriJ : |jetPolyIcc hT k f t - jetPolyIcc hT k f tj| ≤
        |jetPolyIcc hT k f t - f t| + |f t - f tj| + |f tj - jetPolyIcc hT k f tj| := by
      have h1 : |jetPolyIcc hT k f t - jetPolyIcc hT k f tj| ≤
          |jetPolyIcc hT k f t - f t| + |f t - jetPolyIcc hT k f tj| := abs_sub_le _ _ _
      have h2 : |f t - jetPolyIcc hT k f tj| ≤
          |f t - f tj| + |f tj - jetPolyIcc hT k f tj| := abs_sub_le _ _ _
      linarith
    have hpt1 : |jetPolyIcc hT k f t - f t| ≤ ‖jetPolyIcc hT k f - f‖ := by
      simpa [ContinuousMap.sub_apply, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (jetPolyIcc hT k f - f) t
    have hpt2 : |f tj - jetPolyIcc hT k f tj| ≤ ‖jetPolyIcc hT k f - f‖ := by
      rw [abs_sub_comm]
      simpa [ContinuousMap.sub_apply, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (jetPolyIcc hT k f - f) tj
    have hf_mod : |f t - f tj| ≤ Metric.modulusOfContinuity f (T / (k : ℝ)) :=
      abs_sub_le_modulusOfContinuity' f t tj htj
    have hf_lip := rnnIOMap_modulus hT p (bernsteinOp hT (k - 1) u) (δ := T / (k : ℝ))
      (by positivity)
    have hc_le : ‖p.c‖ ≤ M := (mem_rnnModelClass_iff.mp hp).2.2.1
    have hexp : (1 : ℝ) ≤ Real.exp (M * T) := Real.one_le_exp (mul_nonneg hM hT.le)
    have hf_diff : |f t - f tj| ≤ (2 * Real.sqrt n / (k : ℝ)) * M * T * Real.exp (M * T) := by
      calc
        |f t - f tj| ≤ Metric.modulusOfContinuity f (T / (k : ℝ)) := hf_mod
        _ ≤ ‖p.c‖ * Real.sqrt n * (T / (k : ℝ)) := hf_lip
        _ ≤ M * Real.sqrt n * (T / (k : ℝ)) := by gcongr
        _ = (1 * Real.sqrt n / (k : ℝ)) * M * T * 1 := by ring
        _ ≤ (2 * Real.sqrt n / (k : ℝ)) * M * T * Real.exp (M * T) := by gcongr; norm_num
    linarith
  have hB_diff : |B tj - B t| ≤ 2 * ωY (T / (k : ℝ)) := by
    rw [hB_eq]
    have hmodY : HasModulusOfContinuity (F u) ωY := by
      rw [hasModulusOfContinuity_def]; exact ⟨h22.1, h22.2 u hu⟩
    have hmodB := bernsteinOp_modulusOfContinuity_le hT hk1 (F u) hmodY
    rw [hasModulusOfContinuity_def] at hmodB
    have hdist : |(tj : ℝ) - (t : ℝ)| ≤ T / (k : ℝ) := by rw [abs_sub_comm]; exact htj
    exact (abs_sub_le_modulusOfContinuity' (bernsteinOp hT k (F u)) tj t hdist).trans
      (hmodB.2 (T / (k : ℝ)) (by positivity))
  linarith

/-- Empirical risk $\bar{\mathcal{L}}_N(\Sigma, \xi)$ on an $N$-sample of inputs (`eq:RNN_ERM`). -/
noncomputable def ermEmpiricalRisk {n N : ℕ} {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ))
    (sample : Fin N → C(Icc (0 : ℝ) T, ℝ)) (p : RNNParams n) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N,
    ermLoss hT hk p (SMap hT k (sample i)) (SMap hT (k + 1) (F (sample i)))

lemma ermEmpiricalRisk_def {n N : ℕ} {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ))
    (sample : Fin N → C(Icc (0 : ℝ) T, ℝ)) (p : RNNParams n) :
    ermEmpiricalRisk hT hk F sample p =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ermLoss hT hk p (SMap hT k (sample i)) (SMap hT (k + 1) (F (sample i))) := by rfl

/-- $(\hat{\Sigma}, \hat{\xi})$ is an ERM minimizer in $\mathcal{F}(M)$ (`eq:RNN_ERM`). -/
def IsERMMinimizer {n N : ℕ} {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ))
    (sample : Fin N → C(Icc (0 : ℝ) T, ℝ)) (M : ℝ) (phat : RNNParams n) : Prop :=
  phat ∈ rnnModelClass n M ∧
    ∀ p ∈ rnnModelClass n M,
      ermEmpiricalRisk hT hk F sample phat ≤ ermEmpiricalRisk hT hk F sample p

lemma isERMMinimizer_def {n N : ℕ} {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ))
    (sample : Fin N → C(Icc (0 : ℝ) T, ℝ)) (M : ℝ) (phat : RNNParams n) :
    IsERMMinimizer hT hk F sample M phat =
      (phat ∈ rnnModelClass n M ∧
        ∀ p ∈ rnnModelClass n M,
          ermEmpiricalRisk hT hk F sample phat ≤ ermEmpiricalRisk hT hk F sample p) := by rfl

/-- Expected ERM risk $\bar{\mathcal{L}}(\Sigma, \xi)$ (Section 4.3). -/
noncomputable def ermExpectedRisk {n : ℕ} {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    [MeasurableSpace C(Icc (0 : ℝ) T, ℝ)]
    (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ))
    (μ : Measure C(Icc (0 : ℝ) T, ℝ)) (p : RNNParams n) : ℝ :=
  ∫ u, ermLoss hT hk p (SMap hT k u) (SMap hT (k + 1) (F u)) ∂μ

lemma ermExpectedRisk_def {n : ℕ} {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    [MeasurableSpace C(Icc (0 : ℝ) T, ℝ)]
    (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ))
    (μ : Measure C(Icc (0 : ℝ) T, ℝ)) (p : RNNParams n) :
    ermExpectedRisk hT hk F μ p =
      ∫ u, ermLoss hT hk p (SMap hT k u) (SMap hT (k + 1) (F u)) ∂μ := by rfl

/-- Minimum expected ERM risk $\bar{\mathcal{L}}^* := \inf_{(\Sigma,\xi)\in\mathcal{F}(M)}
\bar{\mathcal{L}}(\Sigma, \xi)$ (`eq:minrisk`, Section 3). -/
noncomputable def ermMinRisk (n : ℕ) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    [MeasurableSpace C(Icc (0 : ℝ) T, ℝ)]
    (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ))
    (μ : Measure C(Icc (0 : ℝ) T, ℝ)) (M : ℝ) : ℝ :=
  sInf ((fun p ↦ ermExpectedRisk hT hk F μ p) '' rnnModelClass n M)

lemma ermMinRisk_def (n : ℕ) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    [MeasurableSpace C(Icc (0 : ℝ) T, ℝ)]
    (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ))
    (μ : Measure C(Icc (0 : ℝ) T, ℝ)) (M : ℝ) :
    ermMinRisk n hT hk F μ M =
      sInf ((fun p ↦ ermExpectedRisk hT hk F μ p) '' rnnModelClass n M) := by rfl

/-- Expected grid-to-sup-norm discretization bound (Section 4.3 of `arXiv:2011.09573v4`):
integrates `sound_grid_discretization_bound` over $\mu$ supported on $\mathcal{U}$. -/
theorem sound_expected_grid_discretization_bound {n : ℕ} {T : ℝ} (hT : 0 < T)
    [MeasurableSpace C(Icc (0 : ℝ) T, ℝ)]
    (U : Set C(Icc (0 : ℝ) T, ℝ)) (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ))
    (ωY : ℝ → ℝ) (μ : Measure C(Icc (0 : ℝ) T, ℝ)) [IsProbabilityMeasure μ]
    (hsupp : μ Uᶜ = 0) (h22 : Assumption22 F U ωY) {M : ℝ} (hM : 0 ≤ M)
    {p : RNNParams n} (hp : p ∈ rnnModelClass n M) {k : ℕ} (hk : 2 ≤ k)
    (hE_int : Integrable (fun u ↦
      ‖SStarMap T (k + 1) (jetMap k p (SMap hT k u)) -
        SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖) μ)
    (hL_int : Integrable (fun u ↦
      ermLoss hT (by omega : 1 ≤ k) p (SMap hT k u) (SMap hT (k + 1) (F u))) μ)
    (hJ_int : Integrable (fun u ↦
      ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
        rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖) μ) :
    ∫ u, ‖SStarMap T (k + 1) (jetMap k p (SMap hT k u)) -
        SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖ ∂μ ≤
      ermExpectedRisk hT (by omega : 1 ≤ k) F μ p +
        (2 * Real.sqrt n / (k : ℝ)) * M * T * Real.exp (M * T) +
        2 * ωY (T / (k : ℝ)) +
        2 * ∫ u, ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
          rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖ ∂μ := by
  set C₀ : ℝ := (2 * Real.sqrt n / (k : ℝ)) * M * T * Real.exp (M * T) + 2 * ωY (T / (k : ℝ))
  have hae : ∀ᵐ u ∂μ,
      ‖SStarMap T (k + 1) (jetMap k p (SMap hT k u)) -
        SStarMap T (k + 1) (SMap hT (k + 1) (F u))‖ ≤
      ermLoss hT (by omega : 1 ≤ k) p (SMap hT k u) (SMap hT (k + 1) (F u)) + C₀ +
        2 * ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
          rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖ := by
    have hmem : ∀ᵐ u ∂μ, u ∈ U := by rw [ae_iff]; exact hsupp
    filter_upwards [hmem] with u hu
    have hpt := sound_grid_discretization_bound hT U F ωY h22 hM hp hk hu
    linarith
  have hLC : Integrable (fun u ↦
      ermLoss hT (by omega : 1 ≤ k) p (SMap hT k u) (SMap hT (k + 1) (F u)) + C₀) μ :=
    hL_int.add (integrable_const C₀)
  have hJ2 : Integrable (fun u ↦
      2 * ‖jetPolyIcc hT k (rnnIOMap hT p (bernsteinOp hT (k - 1) u)) -
        rnnIOMap hT p (bernsteinOp hT (k - 1) u)‖) μ :=
    hJ_int.const_mul 2
  have hint := integral_mono_ae hE_int (hLC.add hJ2) hae
  simp only [Pi.add_apply] at hint
  rw [integral_add hLC hJ2, integral_add hL_int (integrable_const C₀),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, ← ermExpectedRisk_def hT (by omega : 1 ≤ k) F μ p] at hint
  linarith

/-! ### Section 3: Public Non-Vacuity Witness -/

private lemma continuous_tanh_real : Continuous Real.tanh := by
  have h : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) zero_le_two)
    (Real.cosh_pos x).le

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_pos (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) zero_lt_two)
    (Real.cosh_pos x)

/-- Joint non-vacuity of the standing hypotheses: for any horizon $T > 0$ and Borel structure on
$C([0, T])$, with the nontrivial Fourier input class $\mathcal{U} = \mathrm{fourierInputClass}(1,
1/T)$ ($R = 1$, $\omega_{\mathcal{U}}(\delta) = (1/T)\delta$), the nonzero RNN i/o map
$\mathsf{F} = \mathsf{F}_{\Sigma_0,\xi_0}$ ($\Sigma_0 = (0, 1, 1)$, $\xi_0 = 0$), and the
Borel probability measure $\mu = \delta_{t \mapsto \sin(t/T)}$ supported on $\mathcal{U}$,
Assumptions 2.1, 2.2, and 2.3 all hold jointly, $\mathsf{F}(u_{\sin}) \neq 0$, and the
sample-size condition $N \ge k(6 n^6 + 10 n^3 \log_2 k)$ holds for $n = 1, k = 2, N = 32$. -/
theorem exists_standing_assumptions_witness {T : ℝ} (hT : 0 < T)
    [MeasurableSpace C(Icc (0 : ℝ) T, ℝ)] [BorelSpace C(Icc (0 : ℝ) T, ℝ)] :
    ∃ (U : Set C(Icc (0 : ℝ) T, ℝ)) (R : ℝ) (ωU : ℝ → ℝ)
      (F : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ)) (ωY : ℝ → ℝ) (γ : ℝ)
      (μ : Measure C(Icc (0 : ℝ) T, ℝ)),
      IsProbabilityMeasure μ ∧ μ Uᶜ = 0 ∧
        Assumption21 U R ωU ∧ Assumption22 F U ωY ∧ Assumption23 F R γ ∧
        0 < R ∧ (∃ u ∈ U, F u ≠ 0) ∧
        (32 : ℝ) ≥ (2 : ℝ) * (6 * (1 : ℝ) ^ 6 + 10 * (1 : ℝ) ^ 3 * Real.logb 2 2) := by
  let p₀ : RNNParams 1 := ⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
    WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), 0⟩
  let u_sin : C(Icc (0 : ℝ) T, ℝ) := ⟨fun t ↦ Real.sin (t.1 / T), by fun_prop⟩
  have hu_mem : u_sin ∈ fourierInputClass (T := T) 1 (1 / T) := by
    rw [mem_fourierInputClass_iff]
    refine ⟨1, fun _ ↦ 1, fun _ ↦ 1 / T, fun _ ↦ 0, by simp, ?_, ?_⟩
    · simp [abs_of_pos hT]
    · intro t; simp [u_sin, div_eq_inv_mul]
  let U : Set C(Icc (0 : ℝ) T, ℝ) := fourierInputClass (T := T) 1 (1 / T)
  let F := rnnIOMap hT p₀
  let μ : Measure C(Icc (0 : ℝ) T, ℝ) := Measure.dirac u_sin
  have h21 := fourierInputClass_equicontinuous (T := T) (R := 1) (L := 1 / T)
    hT.le zero_le_one (by positivity)
  have hc1 : ‖p₀.c‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [p₀]
  have h22 : Assumption22 F U (fun δ ↦ δ) := by
    rw [assumption22_def]
    refine ⟨by simpa using isModulusOfContinuity_mul zero_le_one, fun u _ δ hδ ↦ ?_⟩
    have hmod := rnnIOMap_modulus hT p₀ u (δ := δ) hδ
    simpa [F, hc1] using hmod
  have hbddF : BddAbove ((fun u ↦ ‖F u‖) '' {u : C(Icc (0 : ℝ) T, ℝ) | ‖u‖ ≤ 1}) := by
    refine ⟨T, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    have hsup := rnnIOMap_sup hT p₀ u
    simpa [F, p₀, hc1] using hsup
  let γ : ℝ := sSup ((fun u ↦ ‖F u‖) '' {u : C(Icc (0 : ℝ) T, ℝ) | ‖u‖ ≤ 1})
  have hF_ne : F u_sin ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : C(Icc (0 : ℝ) T, ℝ) ↦ f ⟨T, hT.le, le_rfl⟩) h0
    rw [ContinuousMap.zero_apply, rnnIOMap_apply_of_A_zero hT rfl] at hval
    have hterm : ∀ τ ∈ Icc (0 : ℝ) T,
        inner ℝ p₀.c (tanhVec (u_sin (projIcc 0 T hT.le τ) • p₀.b)) =
          Real.tanh (Real.sin (τ / T)) := by
      intro τ hτ
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      simp [p₀, u_sin, projIcc_of_mem hT.le hτ]
    have hIntEq : ∫ τ in (0 : ℝ)..T,
        inner ℝ p₀.c (tanhVec (u_sin (projIcc 0 T hT.le τ) • p₀.b)) =
        ∫ τ in (0 : ℝ)..T, Real.tanh (Real.sin (τ / T)) :=
      intervalIntegral.integral_congr
        (fun τ hτ ↦ hterm τ (by rwa [Set.uIcc_of_le hT.le] at hτ))
    simp only [p₀, inner_zero_right, zero_add] at hval
    rw [hIntEq] at hval
    have hpos : 0 < ∫ τ in (0 : ℝ)..T, Real.tanh (Real.sin (τ / T)) := by
      have hcont : Continuous (fun τ : ℝ ↦ Real.tanh (Real.sin (τ / T))) :=
        continuous_tanh_real.comp (Real.continuous_sin.comp (continuous_id.div_const T))
      have hge : ∀ τ ∈ Ioc (0 : ℝ) T, 0 ≤ Real.tanh (Real.sin (τ / T)) := fun τ hτ ↦ by
        have hdiv_le : τ / T ≤ 1 := (div_le_one hT).mpr hτ.2
        exact tanh_nonneg_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hτ.1.le hT.le)
          (hdiv_le.trans (by linarith [Real.pi_gt_three])))
      have hgt : 0 < Real.tanh (Real.sin ((T / 2) / T)) := by
        have hhalf : (T / 2) / T = 1 / 2 := by field_simp [hT.ne']
        rw [hhalf]
        exact tanh_pos_of_pos
          (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three]))
      exact intervalIntegral.integral_pos hT hcont.continuousOn hge
        ⟨T / 2, ⟨by linarith, by linarith⟩, hgt⟩
    linarith
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have h23 : Assumption23 F 1 γ := by rw [assumption23_def]; exact ⟨hbddF, rfl⟩
  have hsupp : μ Uᶜ = 0 := by
    have hsub : Uᶜ ⊆ ({u_sin} : Set C(Icc (0 : ℝ) T, ℝ))ᶜ :=
      Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hu_mem)
    exact le_antisymm ((measure_mono hsub).trans (by
      simp [μ, Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl])) bot_le
  refine ⟨U, 1, (fun δ ↦ (1 / T) * δ), F, (fun δ ↦ δ), γ, μ, inferInstance, hsupp, h21, h22, h23,
    zero_lt_one, ⟨u_sin, hu_mem, hF_ne⟩, ?_⟩
  rw [hlog2]; norm_num

end Papers.arxiv_2011_09573

end
