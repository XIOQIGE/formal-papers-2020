module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi
   Wang, "Statistical CSI-based Design for Reconfigurable Intelligent Surface-aided Massive MIMO
   Systems with Direct Links", arXiv:2012.07030 (v1), https://arxiv.org/abs/2012.07030. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ProperComplexQuartic
public import Papers.arxiv_2012_07030.SystemModel

import PaperLib.Probability.Distributions.ProperComplexBilinear

/-!
# Closed-Form Moment Polynomials, Channel $L^p$ Integrability, and Direct-Link Moments

This module formalizes the closed-form moment polynomials and ergodic rate expressions of Section
III (Theorem 1, Eqs. (7)–(10)) and Appendix A (Eq. (16) and direct-link expectations
Eqs. (17)–(24)) of Kangda Zhi, Cunhua Pan, Hong Ren, and Kezhi Wang,
*"Statistical CSI-based Design for Reconfigurable Intelligent Surface-aided Massive MIMO Systems
with Direct Links"* (`arXiv:2012.07030v1`).

## Main declarations

- `signalTerm`, `interferenceTerm`, `noiseTerm`, `approxSinr`, `approxErgodicRate`,
  `momentRatioSinr`, `momentRatioErgodicRate`, `signalTerm_nonneg`, `interferenceTerm_nonneg`,
  `noiseTerm_pos`
- `hasAllLp_vecNormSq`, `hasAllLp_hermInner`, `hasAllLp_sampleDirectVec_coord`,
  `hasAllLp_risBsChannel_entry`, `hasAllLp_userRisChannel_coord`,
  `hasAllLp_sampleCascadedVec_coord`, `hasAllLp_sampleTotalVec_coord`, `embedSlice`
- `integral_total_norm_sq_eq_add`, `integral_re_inner_direct_cascaded_sq`,
  `integral_direct_norm_pow_four`, `integral_cascaded_norm_sq_mul_direct_norm_sq`,
  `integral_total_norm_pow_four_eq_add`, `integral_total_norm_pow_four_expand`,
  `integral_inner_direct_cascaded_norm_sq`, `integral_inner_cascaded_direct_norm_sq`,
  `integral_inner_direct_direct_norm_sq`, `integral_total_interference_eq_add`,
  `integral_total_interference_expand`

## Source correspondence

- Section III, Theorem 1, Eqs. (7)–(10): `signalTerm`, `interferenceTerm`,
  `noiseTerm`, `approxSinr`, `approxErgodicRate`.
- Appendix A, Eq. (16): `momentRatioSinr`, `momentRatioErgodicRate`.
- Appendix A, Eqs. (17)–(24):
  `integral_total_norm_sq_eq_add`, `integral_total_norm_pow_four_expand`,
  `integral_re_inner_direct_cascaded_sq`, `integral_direct_norm_pow_four`,
  `integral_cascaded_norm_sq_mul_direct_norm_sq`, `integral_total_norm_pow_four_eq_add`,
  `integral_inner_direct_cascaded_norm_sq`, `integral_inner_cascaded_direct_norm_sq`,
  `integral_inner_direct_direct_norm_sq`, `integral_total_interference_eq_add`,
  `integral_total_interference_expand`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2012_07030

/-! ### 1. Closed-Form Moment Polynomials and Ergodic Rate Expressions (Theorem 1) -/

section ClosedFormPolynomials

variable {M N K : ℕ}

/-- Closed-form desired signal moment polynomial $E_k^{(\mathrm{signal})}(\mathbf{\Phi})$ in
Theorem 1, Eq. (8) (Section III, lines 177–180). -/
def signalTerm (M N : ℕ) (ck δ εk γk : ℝ) (fk : ℂ) : ℝ :=
  (M : ℝ) ^ 2 * ck ^ 2 * δ ^ 2 * εk ^ 2 * ‖fk‖ ^ 4 +
    2 * ck * (M : ℝ) * δ * εk * ‖fk‖ ^ 2 *
      (ck * (2 * (M : ℝ) * (N : ℝ) * δ + (M : ℝ) * (N : ℝ) * εk + (M : ℝ) * (N : ℝ) +
        2 * (M : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2) + γk * ((M : ℝ) + 1)) +
    ck ^ 2 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 *
      (2 * δ ^ 2 + εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
    ck ^ 2 * (M : ℝ) * (N : ℝ) ^ 2 *
      (εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
    ck * (M : ℝ) * (N : ℝ) * ((M : ℝ) + 1) *
      (ck * (2 * δ + 2 * εk + 1) + 2 * γk * (δ + εk + 1)) +
    γk ^ 2 * ((M : ℝ) ^ 2 + (M : ℝ))

theorem signalTerm_def (M N : ℕ) (ck δ εk γk : ℝ) (fk : ℂ) :
    signalTerm M N ck δ εk γk fk =
      (M : ℝ) ^ 2 * ck ^ 2 * δ ^ 2 * εk ^ 2 * ‖fk‖ ^ 4 +
        2 * ck * (M : ℝ) * δ * εk * ‖fk‖ ^ 2 *
          (ck * (2 * (M : ℝ) * (N : ℝ) * δ + (M : ℝ) * (N : ℝ) * εk + (M : ℝ) * (N : ℝ) +
            2 * (M : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2) + γk * ((M : ℝ) + 1)) +
        ck ^ 2 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 *
          (2 * δ ^ 2 + εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
        ck ^ 2 * (M : ℝ) * (N : ℝ) ^ 2 *
          (εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
        ck * (M : ℝ) * (N : ℝ) * ((M : ℝ) + 1) *
          (ck * (2 * δ + 2 * εk + 1) + 2 * γk * (δ + εk + 1)) +
        γk ^ 2 * ((M : ℝ) ^ 2 + (M : ℝ)) := by rfl

/-- Nonnegativity of `signalTerm` under nonnegative channel parameters. -/
theorem signalTerm_nonneg {M N : ℕ} {ck δ εk γk : ℝ} (hck : 0 ≤ ck) (hδ : 0 ≤ δ) (hεk : 0 ≤ εk)
    (hγk : 0 ≤ γk) (fk : ℂ) : 0 ≤ signalTerm M N ck δ εk γk fk := by
  rw [signalTerm_def]; positivity

/-- Closed-form multi-user interference moment polynomial $I_{ki}(\mathbf{\Phi})$ in Theorem 1,
Eq. (9) (Section III, lines 182–185). -/
def interferenceTerm (M N : ℕ) (ck ci δ εk εi γk γi : ℝ) (fk fi hbarkInnerHbari : ℂ) : ℝ :=
  (M : ℝ) ^ 2 * ck * ci * δ ^ 2 * εk * εi * ‖fk‖ ^ 2 * ‖fi‖ ^ 2 +
    (M : ℝ) * ck * δ * εk * ‖fk‖ ^ 2 *
      (ci * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εi + (N : ℝ) + 2 * (M : ℝ)) + γi) +
    (M : ℝ) * ci * δ * εi * ‖fi‖ ^ 2 *
      (ck * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2 * (M : ℝ)) + γk) +
    (M : ℝ) * (N : ℝ) ^ 2 * ck * ci *
      ((M : ℝ) * δ ^ 2 + δ * (εi + εk + 2) + (εk + 1) * (εi + 1)) +
    (M : ℝ) ^ 2 * (N : ℝ) * ck * ci * (2 * δ + εi + εk + 1) +
    (M : ℝ) ^ 2 * ck * ci * εk * εi * ‖hbarkInnerHbari‖ ^ 2 +
    2 * (M : ℝ) ^ 2 * ck * ci * δ * εk * εi * (star fk * fi * star hbarkInnerHbari).re +
    (M : ℝ) * (ci * γk * (N : ℝ) * (δ + εi + 1) + ck * γi * (N : ℝ) * (δ + εk + 1) + γi * γk)

theorem interferenceTerm_def (M N : ℕ) (ck ci δ εk εi γk γi : ℝ) (fk fi hbarkInnerHbari : ℂ) :
    interferenceTerm M N ck ci δ εk εi γk γi fk fi hbarkInnerHbari =
      (M : ℝ) ^ 2 * ck * ci * δ ^ 2 * εk * εi * ‖fk‖ ^ 2 * ‖fi‖ ^ 2 +
        (M : ℝ) * ck * δ * εk * ‖fk‖ ^ 2 *
          (ci * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εi + (N : ℝ) + 2 * (M : ℝ)) + γi) +
        (M : ℝ) * ci * δ * εi * ‖fi‖ ^ 2 *
          (ck * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2 * (M : ℝ)) + γk) +
        (M : ℝ) * (N : ℝ) ^ 2 * ck * ci *
          ((M : ℝ) * δ ^ 2 + δ * (εi + εk + 2) + (εk + 1) * (εi + 1)) +
        (M : ℝ) ^ 2 * (N : ℝ) * ck * ci * (2 * δ + εi + εk + 1) +
        (M : ℝ) ^ 2 * ck * ci * εk * εi * ‖hbarkInnerHbari‖ ^ 2 +
        2 * (M : ℝ) ^ 2 * ck * ci * δ * εk * εi * (star fk * fi * star hbarkInnerHbari).re +
        (M : ℝ) * (ci * γk * (N : ℝ) * (δ + εi + 1) + ck * γi * (N : ℝ) * (δ + εk + 1) +
          γi * γk) := by rfl

/-- Nonnegativity of `interferenceTerm` via completing the square in
$\delta f_k^H f_i$ and $\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i$. -/
theorem interferenceTerm_nonneg {M N : ℕ} {ck ci δ εk εi γk γi : ℝ}
    (hck : 0 ≤ ck) (hci : 0 ≤ ci) (hδ : 0 ≤ δ) (hεk : 0 ≤ εk) (hεi : 0 ≤ εi)
    (hγk : 0 ≤ γk) (hγi : 0 ≤ γi) (fk fi hbarkInnerHbari : ℂ) :
    0 ≤ interferenceTerm M N ck ci δ εk εi γk γi fk fi hbarkInnerHbari := by
  have hre : -(‖fk‖ * ‖fi‖ * ‖hbarkInnerHbari‖) ≤
      (star fk * fi * star hbarkInnerHbari).re := by
    simpa [norm_mul, norm_star] using
      (abs_le.mp (Complex.abs_re_le_norm (star fk * fi * star hbarkInnerHbari))).1
  have hsq : 0 ≤ (M : ℝ) ^ 2 * ck * ci * δ ^ 2 * εk * εi * ‖fk‖ ^ 2 * ‖fi‖ ^ 2 +
      (M : ℝ) ^ 2 * ck * ci * εk * εi * ‖hbarkInnerHbari‖ ^ 2 +
      2 * (M : ℝ) ^ 2 * ck * ci * δ * εk * εi * (star fk * fi * star hbarkInnerHbari).re := by
    calc (0 : ℝ)
        ≤ ((M : ℝ) ^ 2 * ck * ci * εk * εi) *
            ((δ * ‖fk‖ * ‖fi‖ - ‖hbarkInnerHbari‖) ^ 2 + 2 * δ *
              ((star fk * fi * star hbarkInnerHbari).re + ‖fk‖ * ‖fi‖ * ‖hbarkInnerHbari‖)) :=
          mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
            (by linarith)))
      _ = _ := by ring
  have hrest : 0 ≤ (M : ℝ) * ck * δ * εk * ‖fk‖ ^ 2 *
        (ci * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εi + (N : ℝ) + 2 * (M : ℝ)) + γi) +
      (M : ℝ) * ci * δ * εi * ‖fi‖ ^ 2 *
        (ck * (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2 * (M : ℝ)) + γk) +
      (M : ℝ) * (N : ℝ) ^ 2 * ck * ci *
        ((M : ℝ) * δ ^ 2 + δ * (εi + εk + 2) + (εk + 1) * (εi + 1)) +
      (M : ℝ) ^ 2 * (N : ℝ) * ck * ci * (2 * δ + εi + εk + 1) +
      (M : ℝ) * (ci * γk * (N : ℝ) * (δ + εi + 1) +
        ck * γi * (N : ℝ) * (δ + εk + 1) + γi * γk) := by positivity
  rw [interferenceTerm_def]; linarith

/-- Closed-form effective noise moment polynomial $E_k^{(\mathrm{noise})}(\mathbf{\Phi})$ in
Theorem 1, Eq. (10) (Section III, line 187). -/
def noiseTerm (M N : ℕ) (ck δ εk γk : ℝ) (fk : ℂ) : ℝ :=
  (M : ℝ) * (ck * δ * εk * ‖fk‖ ^ 2 + ck * (δ + εk + 1) * (N : ℝ) + γk)

theorem noiseTerm_def (M N : ℕ) (ck δ εk γk : ℝ) (fk : ℂ) :
    noiseTerm M N ck δ εk γk fk =
      (M : ℝ) * (ck * δ * εk * ‖fk‖ ^ 2 + ck * (δ + εk + 1) * (N : ℝ) + γk) := by rfl

/-- Strict positivity of `noiseTerm` when $M > 0$ and $\gamma_k > 0$. -/
theorem noiseTerm_pos {M N : ℕ} (hM : 0 < M) {ck δ εk γk : ℝ} (hck : 0 ≤ ck) (hδ : 0 ≤ δ)
    (hεk : 0 ≤ εk) (hγk : 0 < γk) (fk : ℂ) : 0 < noiseTerm M N ck δ εk γk fk := by
  have h1 : 0 ≤ ck * δ * εk * ‖fk‖ ^ 2 + ck * (δ + εk + 1) * (N : ℝ) := by positivity
  rw [noiseTerm_def]
  exact mul_pos (Nat.cast_pos.mpr hM) (by linarith)

/-- Closed-form statistical-CSI SINR expression of user $k$ inside Eq. (7)
(Theorem 1, line 169). -/
def approxSinr (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) : ℝ :=
  (p k * signalTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ)) /
    ((∑ i ∈ Finset.univ.erase k,
        p i * interferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
          (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
          (hermInner (hbar k) (hbar i))) +
      σSq * noiseTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ))

theorem approxSinr_def (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) :
    approxSinr M N c δ σSq ε γ p aNt hbar Φ k =
      (p k * signalTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ)) /
        ((∑ i ∈ Finset.univ.erase k,
            p i * interferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
              (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
              (hermInner (hbar k) (hbar i))) +
          σSq * noiseTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ)) := by rfl

/-- Closed-form statistical-CSI uplink ergodic data rate expression of user $k$ in Theorem 1,
Eq. (7) (Section III, line 169). -/
def approxErgodicRate (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) : ℝ :=
  Real.logb 2 (1 + approxSinr M N c δ σSq ε γ p aNt hbar Φ k)

theorem approxErgodicRate_def (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) :
    approxErgodicRate M N c δ σSq ε γ p aNt hbar Φ k =
      Real.logb 2 (1 + approxSinr M N c δ σSq ε γ p aNt hbar Φ k) := by rfl

/-- Moment-ratio SINR expression in Appendix A, Eq. (16) (lines 380–384). -/
def momentRatioSinr (β δ σSq : ℝ) (α ε γ p : Fin K → ℝ)
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : ℝ :=
  (p k * ∫ ω : ChannelSample M N K,
      vecNormSq (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k) ^ 2 ∂(channelMeasure M N K)) /
    ((∑ i ∈ Finset.univ.erase k,
        p i * ∫ ω : ChannelSample M N K,
          ‖hermInner (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k)
            (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω i)‖ ^ 2 ∂(channelMeasure M N K)) +
      σSq * ∫ ω : ChannelSample M N K,
        vecNormSq (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k) ∂(channelMeasure M N K))

theorem momentRatioSinr_def (β δ σSq : ℝ) (α ε γ p : Fin K → ℝ)
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    momentRatioSinr β δ σSq α ε γ p Hbar2 hbar Φ k =
      (p k * ∫ ω : ChannelSample M N K,
          vecNormSq (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k) ^ 2 ∂(channelMeasure M N K)) /
        ((∑ i ∈ Finset.univ.erase k,
            p i * ∫ ω : ChannelSample M N K,
              ‖hermInner (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k)
                (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω i)‖ ^ 2 ∂(channelMeasure M N K)) +
          σSq * ∫ ω : ChannelSample M N K,
            vecNormSq (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k) ∂(channelMeasure M N K)) := by
  rfl

/-- Moment-ratio ergodic rate expression in Appendix A, Eq. (16)
(lines 380–384). -/
def momentRatioErgodicRate (β δ σSq : ℝ) (α ε γ p : Fin K → ℝ)
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + momentRatioSinr β δ σSq α ε γ p Hbar2 hbar Φ k)

theorem momentRatioErgodicRate_def (β δ σSq : ℝ) (α ε γ p : Fin K → ℝ)
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    momentRatioErgodicRate β δ σSq α ε γ p Hbar2 hbar Φ k =
      Real.logb 2 (1 + momentRatioSinr β δ σSq α ε γ p Hbar2 hbar Φ k) := by rfl

end ClosedFormPolynomials

/-! ### 2. Channel $L^p$ Integrability and Slice Embeddings -/

section ChannelIntegrability

variable {M N K : ℕ}

theorem hasAllLp_vecNormSq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ} {u : Ω → Fin d → ℂ} (hu : ∀ m : Fin d, HasAllLp (fun ω ↦ u ω m) μ) :
    HasAllLp (fun ω ↦ vecNormSq (u ω)) μ := by
  simp_rw [vecNormSq_apply]
  exact hasAllLp_finset_sum Finset.univ fun m _ ↦ ((hu m).norm).pow 2

theorem hasAllLp_hermInner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ} {u v : Ω → Fin d → ℂ} (hu : ∀ m : Fin d, HasAllLp (fun ω ↦ u ω m) μ)
    (hv : ∀ m : Fin d, HasAllLp (fun ω ↦ v ω m) μ) :
    HasAllLp (fun ω ↦ hermInner (u ω) (v ω)) μ := by
  simp_rw [hermInner_apply]
  exact hasAllLp_finset_sum Finset.univ fun m _ ↦ ((hu m).star).mul (hv m)

theorem hasAllLp_sampleDirectVec_coord (γ : Fin K → ℝ) (k : Fin K) (m : Fin M) :
    HasAllLp (fun ω₂ : Fin K × Fin M → ℂ ↦ sampleDirectVec γ ω₂ k m) (directNlosMeasure K M) := by
  simp only [sampleDirectVec_def, directChannelVec_apply, directNlosMeasure_def]
  exact (hasAllLp_const (Real.sqrt (γ k) : ℂ)).mul
    (hasAllLp_coord_properComplexGaussian (0 : Fin K × Fin M → ℂ) 1 (k, m))

theorem hasAllLp_risBsChannel_entry (β δ : ℝ) (Hbar2 : Matrix (Fin M) (Fin N) ℂ)
    (m : Fin M) (n : Fin N) :
    HasAllLp (fun ω₁ : (Fin M × Fin N → ℂ) × (Fin K × Fin N → ℂ) ↦
        risBsChannel β δ Hbar2 (Matrix.of fun m' n' ↦ ω₁.1 (m', n')) m n)
      (cascadedNlosMeasure M N K) := by
  simp only [risBsChannel_apply, Matrix.of_apply, cascadedNlosMeasure_def, risBsNlosMeasure_def]
  exact (hasAllLp_const _).mul ((hasAllLp_const _).add ((hasAllLp_const _).mul
    ((hasAllLp_coord_properComplexGaussian (0 : Fin M × Fin N → ℂ) 1 (m, n)).comp_fst
      (userRisNlosMeasure K N))))

theorem hasAllLp_userRisChannel_coord (α ε : Fin K → ℝ) (hbar : Fin K → Fin N → ℂ)
    (k : Fin K) (n : Fin N) :
    HasAllLp (fun ω₁ : (Fin M × Fin N → ℂ) × (Fin K × Fin N → ℂ) ↦
        userRisChannel (α k) (ε k) (hbar k) (fun n' ↦ ω₁.2 (k, n')) n)
      (cascadedNlosMeasure M N K) := by
  simp only [userRisChannel_apply, cascadedNlosMeasure_def, userRisNlosMeasure_def]
  exact (hasAllLp_const _).mul ((hasAllLp_const _).add ((hasAllLp_const _).mul
    ((hasAllLp_coord_properComplexGaussian (0 : Fin K × Fin N → ℂ) 1 (k, n)).comp_snd
      (risBsNlosMeasure M N))))

theorem hasAllLp_sampleCascadedVec_coord (β δ : ℝ) (α ε : Fin K → ℝ)
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) (m : Fin M) :
    HasAllLp (fun ω₁ : (Fin M × Fin N → ℂ) × (Fin K × Fin N → ℂ) ↦
        sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ k m) (cascadedNlosMeasure M N K) := by
  simp only [sampleCascadedVec_def, cascadedChannelVec_eq_mulVec_mulVec, Matrix.mulVec, dotProduct]
  refine hasAllLp_finset_sum Finset.univ fun n _ ↦
    (hasAllLp_risBsChannel_entry β δ Hbar2 m n).mul ?_
  exact hasAllLp_finset_sum Finset.univ fun n' _ ↦
    (hasAllLp_const (Φ n n')).mul (hasAllLp_userRisChannel_coord α ε hbar k n')

theorem hasAllLp_sampleTotalVec_coord (β δ : ℝ) (α ε γ : Fin K → ℝ)
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) (m : Fin M) :
    HasAllLp (fun ω : ChannelSample M N K ↦ sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k m)
      (channelMeasure M N K) := by
  simp only [sampleTotalVec_def, Pi.add_apply, channelMeasure_def]
  exact ((hasAllLp_sampleCascadedVec_coord β δ α ε Hbar2 hbar Φ k m).comp_fst
    (directNlosMeasure K M)).add
    ((hasAllLp_sampleDirectVec_coord γ k m).comp_snd (cascadedNlosMeasure M N K))

/-- Embedding of a vector `u : ι₂ → ℂ` into the `k`-th coordinate slice of `ι₁ × ι₂ → ℂ`. -/
def embedSlice {ι₁ ι₂ : Type*} [DecidableEq ι₁] (k : ι₁) (u : ι₂ → ℂ) (p : ι₁ × ι₂) : ℂ :=
  if p.1 = k then u p.2 else 0

@[simp, grind =]
theorem embedSlice_apply {ι₁ ι₂ : Type*} [DecidableEq ι₁] (k : ι₁) (u : ι₂ → ℂ) (p : ι₁ × ι₂) :
    embedSlice k u p = if p.1 = k then u p.2 else 0 := by rfl

theorem star_dotProduct_embedSlice_left {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] {d : ℕ}
    (k : ι₁) (u : Fin d → ℂ) (ω : ι₁ × Fin d → ℂ) :
    star (embedSlice k u) ⬝ᵥ ω = hermInner u (fun m ↦ ω (k, m)) := by
  simp [dotProduct, embedSlice_apply, hermInner_apply, Fintype.sum_prod_type, apply_ite star,
    ite_mul]

theorem star_dotProduct_embedSlice_embedSlice {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] {d : ℕ}
    (k i : ι₁) (u v : Fin d → ℂ) :
    star (embedSlice k u) ⬝ᵥ embedSlice i v = if i = k then hermInner u v else 0 := by
  simp only [dotProduct, Pi.star_apply, embedSlice_apply, Fintype.sum_prod_type]
  by_cases hik : i = k
  · subst hik; simp [hermInner_apply]
  · simp only [hik, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hak : a = k
    · subst hak; simp [Ne.symm hik]
    · simp [hak]

theorem sum_norm_sq_embedSlice {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] {d : ℕ}
    (k : ι₁) (u : Fin d → ℂ) :
    (∑ p : ι₁ × Fin d, ‖embedSlice k u p‖ ^ 2) = vecNormSq u := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [vecNormSq_apply]
  · intro i _ hik; simp [embedSlice_apply, hik]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

end ChannelIntegrability

/-! ### 3. Direct-Link and Conditioned-Channel Moments (Appendix A, Eqs. (17)–(24)) -/

section DirectLinkMoments

variable {M N K : ℕ}

private lemma star_ofReal_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma star_real_smul_dotProduct {ι : Type*} [Fintype ι] (c : ℝ) (u z : ι → ℂ) :
    star ((c : ℂ) • u) ⬝ᵥ z = (c : ℂ) * (star u ⬝ᵥ z) := by
  simp [dotProduct, star_ofReal_eq, Finset.mul_sum, mul_assoc]

private lemma star_dotProduct_real_smul {ι : Type*} [Fintype ι] (c : ℝ) (u z : ι → ℂ) :
    star u ⬝ᵥ ((c : ℂ) • z) = (c : ℂ) * (star u ⬝ᵥ z) := by
  simp [dotProduct, Finset.mul_sum, mul_left_comm]

private lemma sum_norm_sq_real_smul {ι : Type*} [Fintype ι] (c : ℝ) (u : ι → ℂ) :
    (∑ a : ι, ‖((c : ℂ) • u) a‖ ^ 2) = c ^ 2 * ∑ a : ι, ‖u a‖ ^ 2 := by
  simp [Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

/-- Conditional direct-link second moment: for fixed $\mathbf{g} \in \mathbb{C}^M$,
$\mathbb{E}_{\tilde{\mathbf{d}}}[\lVert \mathbf{g} + \mathbf{d}_k \rVert^2] =
\lVert \mathbf{g} \rVert^2 + \gamma_k M$. -/
theorem integral_direct_shifted_norm_sq {γ : Fin K → ℝ} {k : Fin K} (hγk : 0 ≤ γ k)
    (g : Fin M → ℂ) :
    ∫ ω₂ : Fin K × Fin M → ℂ, vecNormSq (g + sampleDirectVec γ ω₂ k) ∂(directNlosMeasure K M) =
      vecNormSq g + γ k * (M : ℝ) := by
  simp_rw [sampleDirectVec_def, directChannelVec_def]
  have hf : AEStronglyMeasurable (fun z : Fin M → ℂ ↦ vecNormSq (g + (Real.sqrt (γ k) : ℂ) • z))
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) :=
    (hasAllLp_vecNormSq fun m ↦ (hasAllLp_const (g m)).add
      ((hasAllLp_const (Real.sqrt (γ k) : ℂ)).mul
        (hasAllLp_coord_properComplexGaussian (0 : Fin M → ℂ) 1 m))).integrable.aestronglyMeasurable
  rw [directNlosMeasure_def, integral_slice_properComplexGaussian k
    (f := fun z : Fin M → ℂ ↦ vecNormSq (g + (Real.sqrt (γ k) : ℂ) • z)) hf]
  simp_rw [vecNormSq_apply]
  rw [integral_sum_norm_sq_add_real_smul_properComplexGaussian, Real.sq_sqrt hγk]; simp

/-- Direct-link second moment $\mathbb{E}_{\tilde{\mathbf{d}}}[\lVert \mathbf{d}_k \rVert^2] =
\gamma_k M$. -/
theorem integral_direct_norm_sq {γ : Fin K → ℝ} {k : Fin K} (hγk : 0 ≤ γ k) :
    ∫ ω₂ : Fin K × Fin M → ℂ, vecNormSq (sampleDirectVec γ ω₂ k) ∂(directNlosMeasure K M) =
      γ k * (M : ℝ) := by
  simpa [vecNormSq_zero] using integral_direct_shifted_norm_sq (M := M) hγk (0 : Fin M → ℂ)

/-- Conditional direct-link fourth moment: for fixed $\mathbf{g} \in \mathbb{C}^M$,
$\mathbb{E}_{\tilde{\mathbf{d}}}[\lVert \mathbf{g} + \mathbf{d}_k \rVert^4] =
\lVert \mathbf{g} \rVert^4 + 2(M + 1)\gamma_k \lVert \mathbf{g} \rVert^2 +
(M^2 + M)\gamma_k^2$. -/
theorem integral_direct_shifted_norm_pow_four {γ : Fin K → ℝ} {k : Fin K} (hγk : 0 ≤ γ k)
    (g : Fin M → ℂ) :
    ∫ ω₂ : Fin K × Fin M → ℂ, vecNormSq (g + sampleDirectVec γ ω₂ k) ^ 2
        ∂(directNlosMeasure K M) =
      vecNormSq g ^ 2 + 2 * ((M : ℝ) + 1) * γ k * vecNormSq g +
        ((M : ℝ) ^ 2 + (M : ℝ)) * (γ k) ^ 2 := by
  simp_rw [sampleDirectVec_def, directChannelVec_def]
  have hf : AEStronglyMeasurable
      (fun z : Fin M → ℂ ↦ vecNormSq (g + (Real.sqrt (γ k) : ℂ) • z) ^ 2)
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) :=
    ((hasAllLp_vecNormSq fun m ↦ (hasAllLp_const (g m)).add
      ((hasAllLp_const (Real.sqrt (γ k) : ℂ)).mul
        (hasAllLp_coord_properComplexGaussian (0 : Fin M → ℂ) 1 m))).pow
      2).integrable.aestronglyMeasurable
  rw [directNlosMeasure_def, integral_slice_properComplexGaussian k
    (f := fun z : Fin M → ℂ ↦ vecNormSq (g + (Real.sqrt (γ k) : ℂ) • z) ^ 2) hf]
  simp_rw [vecNormSq_apply]
  rw [integral_sum_norm_sq_add_real_smul_sq_properComplexGaussian, Real.sq_sqrt hγk,
    show Real.sqrt (γ k) ^ 4 = (γ k) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hγk], Fintype.card_fin]

/-- **Appendix A, Eq. (17)** (lines 387–394):
$\mathbb{E}\{\lVert \mathbf{g}_k + \mathbf{d}_k \rVert^2\} =
\mathbb{E}\{\lVert \mathbf{g}_k \rVert^2\} + \gamma_k M$. -/
theorem integral_total_norm_sq_eq_add (β δ : ℝ) (α ε : Fin K → ℝ) {γ : Fin K → ℝ}
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {k : Fin K} (hγk : 0 ≤ γ k) :
    ∫ ω : ChannelSample M N K,
        vecNormSq (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k) ∂(channelMeasure M N K) =
      (∫ ω₁, vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ k)
        ∂(cascadedNlosMeasure M N K)) + γ k * (M : ℝ) := by
  have hint :=
    (hasAllLp_vecNormSq (hasAllLp_sampleTotalVec_coord β δ α ε γ Hbar2 hbar Φ k)).integrable
  have hg :=
    (hasAllLp_vecNormSq (hasAllLp_sampleCascadedVec_coord β δ α ε Hbar2 hbar Φ k)).integrable
  rw [channelMeasure_def] at hint ⊢
  rw [integral_prod _ hint]
  simp_rw [sampleTotalVec_def, integral_direct_shifted_norm_sq hγk]
  rw [integral_add hg (integrable_const _), integral_const, probReal_univ, one_smul]

/-- **Appendix A, Eq. (19)** (lines 407–416):
$\mathbb{E}\{(\mathrm{Re}\{\mathbf{d}_k^H \mathbf{g}_k\})^2\} =
\frac{\gamma_k}{2} \mathbb{E}\{\lVert \mathbf{g}_k \rVert^2\}$. -/
theorem integral_re_inner_direct_cascaded_sq (β δ : ℝ) (α ε : Fin K → ℝ) {γ : Fin K → ℝ}
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {k : Fin K} (hγk : 0 ≤ γ k) :
    ∫ ω : ChannelSample M N K,
        (hermInner (sampleDirectVec γ ω.2 k)
          (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 k)).re ^ 2 ∂(channelMeasure M N K) =
      (γ k / 2) * ∫ ω₁, vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ k)
        ∂(cascadedNlosMeasure M N K) := by
  have hint : HasAllLp (fun ω : ChannelSample M N K ↦
      (hermInner (sampleDirectVec γ ω.2 k)
        (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 k)).re ^ 2)
      ((cascadedNlosMeasure M N K).prod (directNlosMeasure K M)) :=
    ((hasAllLp_hermInner
      (fun m ↦ (hasAllLp_sampleDirectVec_coord γ k m).comp_snd (cascadedNlosMeasure M N K))
      (fun m ↦ (hasAllLp_sampleCascadedVec_coord β δ α ε Hbar2 hbar Φ k m).comp_fst
        (directNlosMeasure K M))).re).pow 2
  rw [channelMeasure_def, integral_prod _ hint.integrable]
  have hinner (g : Fin M → ℂ) :
      ∫ ω₂ : Fin K × Fin M → ℂ, (hermInner (sampleDirectVec γ ω₂ k) g).re ^ 2
          ∂(directNlosMeasure K M) = (γ k / 2) * vecNormSq g := by
    have hrew (ω₂ : Fin K × Fin M → ℂ) :
        (hermInner (sampleDirectVec γ ω₂ k) g).re ^ 2 =
          γ k * (star g ⬝ᵥ (fun m ↦ ω₂ (k, m))).re ^ 2 := by
      rw [sampleDirectVec_def, directChannelVec_def, hermInner_smul_left, star_ofReal_eq,
        Complex.re_ofReal_mul, mul_pow, Real.sq_sqrt hγk, re_hermInner_comm _ g, hermInner_def]
    have hf : AEStronglyMeasurable (fun z : Fin M → ℂ ↦ (star g ⬝ᵥ z).re ^ 2)
        (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) :=
      ((hasAllLp_star_dotProduct_properComplexGaussian (0 : Fin M → ℂ) g 1).re.pow
        2).integrable.aestronglyMeasurable
    simp_rw [hrew]
    rw [integral_const_mul, directNlosMeasure_def, integral_slice_properComplexGaussian k
      (f := fun z : Fin M → ℂ ↦ (star g ⬝ᵥ z).re ^ 2) hf,
      show (fun z : Fin M → ℂ ↦ (star g ⬝ᵥ z).re ^ 2) =
        fun z ↦ (star g ⬝ᵥ z).re * (star g ⬝ᵥ z).re by ext z; ring,
      integral_re_star_dotProduct_mul_re_properComplexGaussian, ← hermInner_def, re_hermInner_self]
    ring
  simp_rw [hinner]
  exact integral_const_mul (γ k / 2) _

/-- **Appendix A, Eq. (20)** (lines 419–425):
$\mathbb{E}\{\lVert \mathbf{d}_k \rVert^4\} = (M^2 + M)\gamma_k^2$. -/
theorem integral_direct_norm_pow_four {γ : Fin K → ℝ} {k : Fin K} (hγk : 0 ≤ γ k) :
    ∫ ω : ChannelSample M N K, vecNormSq (sampleDirectVec γ ω.2 k) ^ 2
        ∂(channelMeasure M N K) = ((M : ℝ) ^ 2 + (M : ℝ)) * (γ k) ^ 2 := by
  have hint : HasAllLp (fun ω : ChannelSample M N K ↦ vecNormSq (sampleDirectVec γ ω.2 k) ^ 2)
      ((cascadedNlosMeasure M N K).prod (directNlosMeasure K M)) :=
    ((hasAllLp_vecNormSq (hasAllLp_sampleDirectVec_coord γ k)).pow 2).comp_snd
      (cascadedNlosMeasure M N K)
  rw [channelMeasure_def, integral_prod _ hint.integrable]
  simp_rw [show ∫ ω₂ : Fin K × Fin M → ℂ, vecNormSq (sampleDirectVec γ ω₂ k) ^ 2
      ∂(directNlosMeasure K M) = ((M : ℝ) ^ 2 + (M : ℝ)) * (γ k) ^ 2 by
    simpa [vecNormSq_zero] using
      integral_direct_shifted_norm_pow_four (M := M) (K := K) hγk (0 : Fin M → ℂ),
    integral_const, probReal_univ, one_smul]

/-- **Appendix A, Eq. (21)** (lines 427–429):
$\mathbb{E}\{\lVert \mathbf{g}_k \rVert^2 \lVert \mathbf{d}_k \rVert^2\} =
M \gamma_k \mathbb{E}\{\lVert \mathbf{g}_k \rVert^2\}$. -/
theorem integral_cascaded_norm_sq_mul_direct_norm_sq (β δ : ℝ) (α ε : Fin K → ℝ) {γ : Fin K → ℝ}
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {k : Fin K} (hγk : 0 ≤ γ k) :
    ∫ ω : ChannelSample M N K,
        vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 k) *
          vecNormSq (sampleDirectVec γ ω.2 k) ∂(channelMeasure M N K) =
      (M : ℝ) * γ k * ∫ ω₁, vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ k)
        ∂(cascadedNlosMeasure M N K) := by
  have hint : HasAllLp (fun ω : ChannelSample M N K ↦
      vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 k) *
        vecNormSq (sampleDirectVec γ ω.2 k))
      ((cascadedNlosMeasure M N K).prod (directNlosMeasure K M)) :=
    ((hasAllLp_vecNormSq (hasAllLp_sampleCascadedVec_coord β δ α ε Hbar2 hbar Φ k)).comp_fst
      (directNlosMeasure K M)).mul
      ((hasAllLp_vecNormSq (hasAllLp_sampleDirectVec_coord γ k)).comp_snd
        (cascadedNlosMeasure M N K))
  rw [channelMeasure_def, integral_prod _ hint.integrable]
  simp_rw [integral_const_mul, integral_direct_norm_sq hγk,
    mul_comm (vecNormSq _) (γ k * (M : ℝ))]
  rw [integral_const_mul]; ring

/-- **Appendix A, Eq. (22)** (lines 432–437):
$\mathbb{E}\{\lVert \mathbf{g}_k + \mathbf{d}_k \rVert^4\} =
\mathbb{E}\{\lVert \mathbf{g}_k \rVert^4\} +
2(M + 1)\gamma_k \mathbb{E}\{\lVert \mathbf{g}_k \rVert^2\} +
(M^2 + M)\gamma_k^2$. -/
theorem integral_total_norm_pow_four_eq_add (β δ : ℝ) (α ε : Fin K → ℝ) {γ : Fin K → ℝ}
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {k : Fin K} (hγk : 0 ≤ γ k) :
    ∫ ω : ChannelSample M N K,
        vecNormSq (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k) ^ 2 ∂(channelMeasure M N K) =
      (∫ ω₁, vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ k) ^ 2
        ∂(cascadedNlosMeasure M N K)) +
        2 * ((M : ℝ) + 1) * γ k *
          (∫ ω₁, vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ k)
            ∂(cascadedNlosMeasure M N K)) +
        ((M : ℝ) ^ 2 + (M : ℝ)) * (γ k) ^ 2 := by
  have hint := ((hasAllLp_vecNormSq
    (hasAllLp_sampleTotalVec_coord β δ α ε γ Hbar2 hbar Φ k)).pow 2).integrable
  have hg := hasAllLp_vecNormSq (hasAllLp_sampleCascadedVec_coord β δ α ε Hbar2 hbar Φ k)
  rw [channelMeasure_def] at hint ⊢
  rw [integral_prod _ hint]
  simp_rw [sampleTotalVec_def, integral_direct_shifted_norm_pow_four hγk]
  rw [integral_add ((hg.pow 2).add ((hasAllLp_const _).mul hg)).integrable (integrable_const _),
    integral_add (hg.pow 2).integrable ((hasAllLp_const _).mul hg).integrable,
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- **Appendix A, Eq. (18)** (lines 398–405):
$\mathbb{E}\{\lVert \mathbf{g}_k + \mathbf{d}_k \rVert^4\} =
\mathbb{E}\{\lVert \mathbf{g}_k \rVert^4\} +
4\mathbb{E}\{(\mathrm{Re}\{\mathbf{d}_k^H \mathbf{g}_k\})^2\} +
\mathbb{E}\{\lVert \mathbf{d}_k \rVert^4\} +
2\mathbb{E}\{\lVert \mathbf{g}_k \rVert^2 \lVert \mathbf{d}_k \rVert^2\}$. -/
theorem integral_total_norm_pow_four_expand (β δ : ℝ) (α ε : Fin K → ℝ) {γ : Fin K → ℝ}
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {k : Fin K} (hγk : 0 ≤ γ k) :
    ∫ ω : ChannelSample M N K,
        vecNormSq (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k) ^ 2 ∂(channelMeasure M N K) =
      (∫ ω₁, vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ k) ^ 2
        ∂(cascadedNlosMeasure M N K)) +
        4 * (∫ ω : ChannelSample M N K,
          (hermInner (sampleDirectVec γ ω.2 k)
            (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 k)).re ^ 2 ∂(channelMeasure M N K)) +
        (∫ ω : ChannelSample M N K,
          vecNormSq (sampleDirectVec γ ω.2 k) ^ 2 ∂(channelMeasure M N K)) +
        2 * (∫ ω : ChannelSample M N K,
          vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 k) *
            vecNormSq (sampleDirectVec γ ω.2 k) ∂(channelMeasure M N K)) := by
  rw [integral_total_norm_pow_four_eq_add β δ α ε Hbar2 hbar Φ hγk,
    integral_re_inner_direct_cascaded_sq β δ α ε Hbar2 hbar Φ hγk,
    integral_direct_norm_pow_four hγk,
    integral_cascaded_norm_sq_mul_direct_norm_sq β δ α ε Hbar2 hbar Φ hγk]
  ring

/-- **Appendix A, Eq. (24) (first identity)** (lines 458–460):
$\mathbb{E}\{|\mathbf{d}_k^H \mathbf{g}_i|^2\} =
\gamma_k \mathbb{E}\{\lVert \mathbf{g}_i \rVert^2\}$. -/
theorem integral_inner_direct_cascaded_norm_sq (β δ : ℝ) (α ε : Fin K → ℝ) {γ : Fin K → ℝ}
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {k : Fin K} (i : Fin K) (hγk : 0 ≤ γ k) :
    ∫ ω : ChannelSample M N K,
        ‖hermInner (sampleDirectVec γ ω.2 k)
          (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 i)‖ ^ 2 ∂(channelMeasure M N K) =
      γ k * ∫ ω₁, vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ i)
        ∂(cascadedNlosMeasure M N K) := by
  have hint : Integrable (fun ω : ChannelSample M N K ↦
      ‖hermInner (sampleDirectVec γ ω.2 k)
        (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 i)‖ ^ 2)
      ((cascadedNlosMeasure M N K).prod (directNlosMeasure K M)) :=
    (((hasAllLp_hermInner
      (fun m ↦ (hasAllLp_sampleDirectVec_coord γ k m).comp_snd (cascadedNlosMeasure M N K))
      (fun m ↦ (hasAllLp_sampleCascadedVec_coord β δ α ε Hbar2 hbar Φ i m).comp_fst
        (directNlosMeasure K M))).norm).pow 2).integrable
  rw [channelMeasure_def, integral_prod _ hint]
  have hinner (g : Fin M → ℂ) :
      ∫ ω₂ : Fin K × Fin M → ℂ, ‖hermInner (sampleDirectVec γ ω₂ k) g‖ ^ 2
          ∂(directNlosMeasure K M) = γ k * vecNormSq g := by
    have hrew (ω₂ : Fin K × Fin M → ℂ) :
        ‖hermInner (sampleDirectVec γ ω₂ k) g‖ ^ 2 =
          γ k * ‖star g ⬝ᵥ (fun m ↦ ω₂ (k, m))‖ ^ 2 := by
      rw [sampleDirectVec_def, directChannelVec_def, hermInner_smul_left, star_ofReal_eq,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hγk, norm_hermInner_comm, hermInner_def]
    have hf : AEStronglyMeasurable (fun z : Fin M → ℂ ↦ ‖star g ⬝ᵥ z‖ ^ 2)
        (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) :=
      ((hasAllLp_star_dotProduct_properComplexGaussian (0 : Fin M → ℂ) g 1).norm.pow
        2).integrable.aestronglyMeasurable
    simp_rw [hrew]
    rw [integral_const_mul, directNlosMeasure_def, integral_slice_properComplexGaussian k
      (f := fun z : Fin M → ℂ ↦ ‖star g ⬝ᵥ z‖ ^ 2) hf,
      integral_norm_sq_star_dotProduct_properComplexGaussian, vecNormSq_apply]
  simp_rw [hinner]
  exact integral_const_mul (γ k) _

/-- **Appendix A, Eq. (24) (second identity)** (lines 461–463):
$\mathbb{E}\{|\mathbf{g}_k^H \mathbf{d}_i|^2\} =
\gamma_i \mathbb{E}\{\lVert \mathbf{g}_k \rVert^2\}$. -/
theorem integral_inner_cascaded_direct_norm_sq (β δ : ℝ) (α ε : Fin K → ℝ) {γ : Fin K → ℝ}
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) {i : Fin K} (hγi : 0 ≤ γ i) :
    ∫ ω : ChannelSample M N K,
        ‖hermInner (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 k)
          (sampleDirectVec γ ω.2 i)‖ ^ 2 ∂(channelMeasure M N K) =
      γ i * ∫ ω₁, vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ k)
        ∂(cascadedNlosMeasure M N K) := by
  simp_rw [norm_hermInner_comm (sampleCascadedVec β δ α ε Hbar2 hbar Φ _ k)]
  exact integral_inner_direct_cascaded_norm_sq β δ α ε Hbar2 hbar Φ k hγi

/-- Conditional two-user direct-link interference expectation: for fixed
$\mathbf{g}_k, \mathbf{g}_i \in \mathbb{C}^M$ and $i \neq k$,
$\mathbb{E}_{\tilde{\mathbf{d}}}[|(\mathbf{g}_k + \mathbf{d}_k)^H (\mathbf{g}_i +
\mathbf{d}_i)|^2] = |\mathbf{g}_k^H \mathbf{g}_i|^2 + \gamma_k \lVert \mathbf{g}_i \rVert^2 +
\gamma_i \lVert \mathbf{g}_k \rVert^2 + \gamma_i \gamma_k M$. -/
theorem integral_direct_interference {γ : Fin K → ℝ} {k i : Fin K} (hik : i ≠ k)
    (hγk : 0 ≤ γ k) (hγi : 0 ≤ γ i) (gk gi : Fin M → ℂ) :
    ∫ ω₂ : Fin K × Fin M → ℂ,
        ‖hermInner (gk + sampleDirectVec γ ω₂ k) (gi + sampleDirectVec γ ω₂ i)‖ ^ 2
        ∂(directNlosMeasure K M) =
      ‖hermInner gk gi‖ ^ 2 + γ k * vecNormSq gi + γ i * vecNormSq gk +
        γ i * γ k * (M : ℝ) := by
  let u₁ : Fin K × Fin M → ℂ := (Real.sqrt (γ i) : ℂ) • embedSlice i gk
  let v₁ : Fin K × Fin M → ℂ := (Real.sqrt (γ k) : ℂ) • embedSlice k gi
  let u₂ (m : Fin M) : Fin K × Fin M → ℂ := (Real.sqrt (γ k) : ℂ) • embedSlice k (Pi.single m 1)
  let v₂ (m : Fin M) : Fin K × Fin M → ℂ := (Real.sqrt (γ i) : ℂ) • embedSlice i (Pi.single m 1)
  have hrew (ω₂ : Fin K × Fin M → ℂ) :
      hermInner (gk + sampleDirectVec γ ω₂ k) (gi + sampleDirectVec γ ω₂ i) =
        hermInner gk gi + star u₁ ⬝ᵥ ω₂ + star (star v₁ ⬝ᵥ ω₂) +
          ∑ m : Fin M, star (star (u₂ m) ⬝ᵥ ω₂) * (star (v₂ m) ⬝ᵥ ω₂) := by
    rw [hermInner_add_left, hermInner_add_right, hermInner_add_right]
    have h1 : hermInner gk (sampleDirectVec γ ω₂ i) = star u₁ ⬝ᵥ ω₂ := by
      dsimp only [u₁]
      rw [star_real_smul_dotProduct, star_dotProduct_embedSlice_left, sampleDirectVec_def,
        directChannelVec_def, hermInner_smul_right]
    have h2 : hermInner (sampleDirectVec γ ω₂ k) gi = star (star v₁ ⬝ᵥ ω₂) := by
      dsimp only [v₁]
      rw [star_real_smul_dotProduct, star_dotProduct_embedSlice_left, star_mul, star_ofReal_eq,
        star_hermInner, sampleDirectVec_def, directChannelVec_def, hermInner_smul_left,
        star_ofReal_eq, mul_comm]
    have h3 : hermInner (sampleDirectVec γ ω₂ k) (sampleDirectVec γ ω₂ i) =
        ∑ m : Fin M, star (star (u₂ m) ⬝ᵥ ω₂) * (star (v₂ m) ⬝ᵥ ω₂) := by
      rw [hermInner_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hu2 : star (u₂ m) ⬝ᵥ ω₂ = (Real.sqrt (γ k) : ℂ) * ω₂ (k, m) := by
        rw [star_real_smul_dotProduct, star_dotProduct_embedSlice_left, hermInner_single_one]
      have hv2 : star (v₂ m) ⬝ᵥ ω₂ = (Real.sqrt (γ i) : ℂ) * ω₂ (i, m) := by
        rw [star_real_smul_dotProduct, star_dotProduct_embedSlice_left, hermInner_single_one]
      rw [hu2, hv2, sampleDirectVec_def, sampleDirectVec_def, directChannelVec_apply,
        directChannelVec_apply]
    rw [h1, h2, h3]; ring
  simp_rw [hrew]
  rw [directNlosMeasure_def, integral_norm_sq_bilinear_properComplexGaussian]
  have hnorm1 : (∑ a : Fin K × Fin M, ‖u₁ a‖ ^ 2) = γ i * vecNormSq gk := by
    rw [sum_norm_sq_real_smul, Real.sq_sqrt hγi, sum_norm_sq_embedSlice]
  have hnorm2 : (∑ a : Fin K × Fin M, ‖v₁ a‖ ^ 2) = γ k * vecNormSq gi := by
    rw [sum_norm_sq_real_smul, Real.sq_sqrt hγk, sum_norm_sq_embedSlice]
  have hvu (m₁ m₂ : Fin M) : star (v₂ m₁) ⬝ᵥ u₂ m₂ = 0 := by
    rw [star_real_smul_dotProduct, star_dotProduct_real_smul, star_dotProduct_embedSlice_embedSlice]
    simp [Ne.symm hik]
  have huv (m₁ m₂ : Fin M) : star (u₂ m₁) ⬝ᵥ v₂ m₂ = 0 := by
    rw [star_real_smul_dotProduct, star_dotProduct_real_smul, star_dotProduct_embedSlice_embedSlice]
    simp [hik]
  have hprod (m₁ m₂ : Fin M) :
      (star (u₂ m₁) ⬝ᵥ u₂ m₂ * star (v₂ m₂) ⬝ᵥ v₂ m₁).re =
        if m₁ = m₂ then γ k * γ i else 0 := by
    rw [star_real_smul_dotProduct, star_dotProduct_real_smul, star_real_smul_dotProduct,
      star_dotProduct_real_smul, star_dotProduct_embedSlice_embedSlice,
      star_dotProduct_embedSlice_embedSlice]
    simp only [↓reduceIte, hermInner_single_one, Pi.single_apply]
    by_cases hm : m₁ = m₂
    · subst hm; simp only [↓reduceIte, mul_one, ← mul_assoc]
      norm_cast; rw [Real.mul_self_sqrt hγk, mul_assoc, Real.mul_self_sqrt hγi]
    · simp [hm]
  simp only [hnorm1, hnorm2, hvu, huv, zero_add, hprod, Finset.sum_const_zero, mul_zero,
    Complex.zero_re, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Appendix A, Eq. (24) (third identity)** (lines 464–466): for $i \neq k$,
$\mathbb{E}\{|\mathbf{d}_k^H \mathbf{d}_i|^2\} = \gamma_i \gamma_k M$. -/
theorem integral_inner_direct_direct_norm_sq {γ : Fin K → ℝ} {k i : Fin K} (hik : i ≠ k)
    (hγk : 0 ≤ γ k) (hγi : 0 ≤ γ i) :
    ∫ ω : ChannelSample M N K,
        ‖hermInner (sampleDirectVec γ ω.2 k) (sampleDirectVec γ ω.2 i)‖ ^ 2
        ∂(channelMeasure M N K) = γ i * γ k * (M : ℝ) := by
  have hint : Integrable (fun ω : ChannelSample M N K ↦
      ‖hermInner (sampleDirectVec γ ω.2 k) (sampleDirectVec γ ω.2 i)‖ ^ 2)
      ((cascadedNlosMeasure M N K).prod (directNlosMeasure K M)) :=
    (((hasAllLp_hermInner (hasAllLp_sampleDirectVec_coord γ k)
      (hasAllLp_sampleDirectVec_coord γ i)).norm).pow 2).comp_snd
      (cascadedNlosMeasure M N K) |>.integrable
  rw [channelMeasure_def, integral_prod _ hint]
  simp_rw [show ∫ ω₂ : Fin K × Fin M → ℂ,
      ‖hermInner (sampleDirectVec γ ω₂ k) (sampleDirectVec γ ω₂ i)‖ ^ 2
      ∂(directNlosMeasure K M) = γ i * γ k * (M : ℝ) by
    simpa [vecNormSq_zero, hermInner_zero_left] using
      integral_direct_interference (M := M) hik hγk hγi 0 0,
    integral_const, probReal_univ, one_smul]

/-- **Appendix A, Eqs. (23)–(24)** (lines 454–468): for $i \neq k$,
$\mathbb{E}\{|(\mathbf{g}_k^H + \mathbf{d}_k^H)(\mathbf{g}_i + \mathbf{d}_i)|^2\} =
\mathbb{E}\{|\mathbf{g}_k^H \mathbf{g}_i|^2\} + \gamma_k \mathbb{E}\{\lVert \mathbf{g}_i
\rVert^2\} + \gamma_i \mathbb{E}\{\lVert \mathbf{g}_k \rVert^2\} + \gamma_i \gamma_k M$. -/
theorem integral_total_interference_eq_add (β δ : ℝ) (α ε : Fin K → ℝ) {γ : Fin K → ℝ}
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {k i : Fin K} (hik : i ≠ k)
    (hγk : 0 ≤ γ k) (hγi : 0 ≤ γ i) :
    ∫ ω : ChannelSample M N K,
        ‖hermInner (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k)
          (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω i)‖ ^ 2 ∂(channelMeasure M N K) =
      (∫ ω₁, ‖hermInner (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ k)
        (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ i)‖ ^ 2 ∂(cascadedNlosMeasure M N K)) +
        γ k * (∫ ω₁, vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ i)
          ∂(cascadedNlosMeasure M N K)) +
        γ i * (∫ ω₁, vecNormSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ k)
          ∂(cascadedNlosMeasure M N K)) + γ i * γ k * (M : ℝ) := by
  have hint := (((hasAllLp_hermInner (hasAllLp_sampleTotalVec_coord β δ α ε γ Hbar2 hbar Φ k)
    (hasAllLp_sampleTotalVec_coord β δ α ε γ Hbar2 hbar Φ i)).norm).pow 2).integrable
  have hgki := ((hasAllLp_hermInner
    (hasAllLp_sampleCascadedVec_coord β δ α ε Hbar2 hbar Φ k)
    (hasAllLp_sampleCascadedVec_coord β δ α ε Hbar2 hbar Φ i)).norm).pow 2
  have hgi := hasAllLp_vecNormSq (hasAllLp_sampleCascadedVec_coord β δ α ε Hbar2 hbar Φ i)
  have hgk := hasAllLp_vecNormSq (hasAllLp_sampleCascadedVec_coord β δ α ε Hbar2 hbar Φ k)
  rw [channelMeasure_def] at hint ⊢
  rw [integral_prod _ hint]
  simp_rw [sampleTotalVec_def, integral_direct_interference hik hγk hγi]
  rw [integral_add ((hgki.add ((hasAllLp_const _).mul hgi)).add
      ((hasAllLp_const _).mul hgk)).integrable (integrable_const _),
    integral_add (hgki.add ((hasAllLp_const _).mul hgi)).integrable
      ((hasAllLp_const _).mul hgk).integrable,
    integral_add hgki.integrable ((hasAllLp_const _).mul hgi).integrable,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

/-- **Appendix A, Eq. (23)** (lines 447–453): for $i \neq k$,
$\mathbb{E}\{|(\mathbf{g}_k^H + \mathbf{d}_k^H)(\mathbf{g}_i + \mathbf{d}_i)|^2\} =
\mathbb{E}\{|\mathbf{g}_k^H \mathbf{g}_i|^2\} + \mathbb{E}\{|\mathbf{d}_k^H \mathbf{g}_i|^2\} +
\mathbb{E}\{|\mathbf{g}_k^H \mathbf{d}_i|^2\} + \mathbb{E}\{|\mathbf{d}_k^H \mathbf{d}_i|^2\}$. -/
theorem integral_total_interference_expand (β δ : ℝ) (α ε : Fin K → ℝ) {γ : Fin K → ℝ}
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {k i : Fin K} (hik : i ≠ k)
    (hγk : 0 ≤ γ k) (hγi : 0 ≤ γ i) :
    ∫ ω : ChannelSample M N K,
        ‖hermInner (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k)
          (sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω i)‖ ^ 2 ∂(channelMeasure M N K) =
      (∫ ω₁, ‖hermInner (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ k)
        (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ i)‖ ^ 2 ∂(cascadedNlosMeasure M N K)) +
        (∫ ω, ‖hermInner (sampleDirectVec γ ω.2 k)
          (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 i)‖ ^ 2 ∂(channelMeasure M N K)) +
        (∫ ω, ‖hermInner (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 k)
          (sampleDirectVec γ ω.2 i)‖ ^ 2 ∂(channelMeasure M N K)) +
        (∫ ω, ‖hermInner (sampleDirectVec γ ω.2 k)
          (sampleDirectVec γ ω.2 i)‖ ^ 2 ∂(channelMeasure M N K)) := by
  rw [integral_total_interference_eq_add β δ α ε Hbar2 hbar Φ hik hγk hγi,
    integral_inner_direct_cascaded_norm_sq β δ α ε Hbar2 hbar Φ i hγk,
    integral_inner_cascaded_direct_norm_sq β δ α ε Hbar2 hbar Φ k hγi,
    integral_inner_direct_direct_norm_sq hik hγk hγi]

end DirectLinkMoments

end Papers.arxiv_2012_07030
