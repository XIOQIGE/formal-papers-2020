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

public import Papers.arxiv_2012_07030.ErgodicRate

/-!
# Special Channel Regimes and Threshold Comparisons (Section III, Remark 1 & Corollaries 1–3)

This module formalizes Remark 1 and Corollaries 1–3 of Kangda Zhi, Cunhua Pan, Hong Ren, and Kezhi
Wang, *"Statistical CSI-based Design for Reconfigurable Intelligent Surface-aided Massive MIMO
Systems with Direct Links"* (`arXiv:2012.07030v1`), including:

- **Remark 1** (lines 209–211): reduction to RIS-aided mMIMO without direct links ($\gamma_k = 0$)
  and to the single-user system ($p_i = 0$ for all $i \neq k$).
- **Corollary 1** (lines 213–220): reduction to traditional non-RIS massive MIMO
  ($c_k = 0$), unbounded growth of `withoutRisSinr` and `withoutRisRate` as $M \to \infty$, and
  finite $M \to \infty$ saturation of `approxSinr` in the RIS-aided multi-user regime.
- **Corollary 2** (Eq. (12), lines 222–234): pure-NLoS cascaded channels
  ($\delta = \varepsilon_k = 0$) and unbounded growth of `pureNlosSinr` and `pureNlosRate` as
  $(M, N) \to (\infty, \infty)$.
- **Corollary 3** (Eq. (13), lines 235–240): exact two-user rich-scattering
  SNR and RIS element-count thresholds under which `pureNlosSinr` and `pureNlosRate` exceed
  `withoutRisSinr` and `withoutRisRate`.

## Main declarations

- `signalTerm_withoutDirectLinks`, `interferenceTerm_withoutDirectLinks`,
  `noiseTerm_withoutDirectLinks`, `approxSinr_withoutDirectLinks`,
  `approxErgodicRate_withoutDirectLinks`, `approxSinr_singleUser`, `approxErgodicRate_singleUser`
- `withoutRisSinr`, `withoutRisRate`, `approxSinr_withoutRis`, `approxErgodicRate_withoutRis`,
  `tendsto_withoutRisSinr_atTop`, `tendsto_withoutRisRate_atTop`, `tendsto_approxSinr_atTop`
- `pureNlosSinr`, `pureNlosRate`, `approxSinr_pureNlos`, `approxErgodicRate_pureNlos`,
  `tendsto_pureNlosSinr_atTop`, `tendsto_pureNlosRate_atTop`
- `pureNlosSinr_gt_withoutRisSinr_iff_snr_lt`, `pureNlosSinr_gt_withoutRisSinr_iff_risElements_gt`,
  `pureNlosRate_gt_withoutRisRate_iff_snr_lt`, `pureNlosRate_gt_withoutRisRate_iff_risElements_gt`

## Source correspondence

- Section III, Remark 1 (lines 209–211): `signalTerm_withoutDirectLinks`,
  `interferenceTerm_withoutDirectLinks`, `noiseTerm_withoutDirectLinks`,
  `approxSinr_withoutDirectLinks`, `approxErgodicRate_withoutDirectLinks`,
  `approxSinr_singleUser`, `approxErgodicRate_singleUser`.
- Section III, Corollary 1 (lines 213–220): `withoutRisSinr`, `withoutRisRate`,
  `approxSinr_withoutRis`, `approxErgodicRate_withoutRis`, `tendsto_withoutRisSinr_atTop`,
  `tendsto_withoutRisRate_atTop`, `tendsto_approxSinr_atTop`.
- Section III, Corollary 2, Eq. (12) (lines 222–234): `pureNlosSinr`,
  `pureNlosRate`, `approxSinr_pureNlos`, `approxErgodicRate_pureNlos`,
  `tendsto_pureNlosSinr_atTop`, `tendsto_pureNlosRate_atTop`.
- Section III, Corollary 3, Eq. (13) (lines 235–240):
  `pureNlosSinr_gt_withoutRisSinr_iff_snr_lt`, `pureNlosSinr_gt_withoutRisSinr_iff_risElements_gt`,
  `pureNlosRate_gt_withoutRisRate_iff_snr_lt`, `pureNlosRate_gt_withoutRisRate_iff_risElements_gt`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped BigOperators Matrix ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2012_07030

/-! ### 1. Remark 1: Without Direct Links and Single-User Specializations -/

section Remark1

variable {M N K : ℕ}

/-- **Section III, Remark 1 (Without Direct Links, $\gamma_k = 0$)**:
Setting $\gamma_k = 0$ in `signalTerm` eliminates all direct-link terms and recovers the pure
cascaded RIS desired-signal moment. -/
theorem signalTerm_withoutDirectLinks (M N : ℕ) (ck δ εk : ℝ) (fk : ℂ) :
    signalTerm M N ck δ εk 0 fk =
      (M : ℝ) ^ 2 * ck ^ 2 * δ ^ 2 * εk ^ 2 * ‖fk‖ ^ 4 +
        2 * ck ^ 2 * (M : ℝ) * δ * εk * ‖fk‖ ^ 2 *
          (2 * (M : ℝ) * (N : ℝ) * δ + (M : ℝ) * (N : ℝ) * εk + (M : ℝ) * (N : ℝ) +
            2 * (M : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2) +
        ck ^ 2 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 *
          (2 * δ ^ 2 + εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
        ck ^ 2 * (M : ℝ) * (N : ℝ) ^ 2 *
          (εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
        ck ^ 2 * (M : ℝ) * (N : ℝ) * ((M : ℝ) + 1) * (2 * δ + 2 * εk + 1) := by
  rw [signalTerm_def]; ring

/-- **Section III, Remark 1 (Without Direct Links, $\gamma_k = \gamma_i = 0$)**:
Setting $\gamma_k = \gamma_i = 0$ in `interferenceTerm` recovers the pure cascaded RIS
multi-user interference moment. -/
theorem interferenceTerm_withoutDirectLinks (M N : ℕ) (ck ci δ εk εi : ℝ)
    (fk fi hbarkInnerHbari : ℂ) :
    interferenceTerm M N ck ci δ εk εi 0 0 fk fi hbarkInnerHbari =
      (M : ℝ) ^ 2 * ck * ci * δ ^ 2 * εk * εi * ‖fk‖ ^ 2 * ‖fi‖ ^ 2 +
        (M : ℝ) * ck * ci * δ * εk * ‖fk‖ ^ 2 *
          (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εi + (N : ℝ) + 2 * (M : ℝ)) +
        (M : ℝ) * ck * ci * δ * εi * ‖fi‖ ^ 2 *
          (δ * (M : ℝ) * (N : ℝ) + (N : ℝ) * εk + (N : ℝ) + 2 * (M : ℝ)) +
        (M : ℝ) * (N : ℝ) ^ 2 * ck * ci *
          ((M : ℝ) * δ ^ 2 + δ * (εi + εk + 2) + (εk + 1) * (εi + 1)) +
        (M : ℝ) ^ 2 * (N : ℝ) * ck * ci * (2 * δ + εi + εk + 1) +
        (M : ℝ) ^ 2 * ck * ci * εk * εi * ‖hbarkInnerHbari‖ ^ 2 +
        2 * (M : ℝ) ^ 2 * ck * ci * δ * εk * εi * (star fk * fi * star hbarkInnerHbari).re := by
  rw [interferenceTerm_def]; ring

/-- **Section III, Remark 1 (Without Direct Links, $\gamma_k = 0$)**:
Setting $\gamma_k = 0$ in `noiseTerm` recovers the pure cascaded RIS noise moment. -/
theorem noiseTerm_withoutDirectLinks (M N : ℕ) (ck δ εk : ℝ) (fk : ℂ) :
    noiseTerm M N ck δ εk 0 fk =
      (M : ℝ) * ck * (δ * εk * ‖fk‖ ^ 2 + (δ + εk + 1) * (N : ℝ)) := by
  rw [noiseTerm_def]; ring

/-- **Section III, Remark 1 (Without Direct Links SINR, $\gamma_k = 0, \forall k$)**:
Setting $\gamma = 0$ in `approxSinr` reduces to the pure-cascaded RIS-aided massive MIMO SINR
expression. -/
theorem approxSinr_withoutDirectLinks (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    approxSinr M N c δ σSq ε (fun _ ↦ 0) p aNt hbar Φ k =
      (p k * signalTerm M N (c k) δ (ε k) 0 (losBeamGain aNt (hbar k) Φ)) /
        ((∑ i ∈ Finset.univ.erase k,
            p i * interferenceTerm M N (c k) (c i) δ (ε k) (ε i) 0 0
              (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
              (hermInner (hbar k) (hbar i))) +
          σSq * noiseTerm M N (c k) δ (ε k) 0 (losBeamGain aNt (hbar k) Φ)) := by
  rw [approxSinr_def]

/-- **Section III, Remark 1 (Without Direct Links Ergodic Rate, $\gamma_k = 0, \forall k$)**:
Setting $\gamma = 0$ in `approxErgodicRate` recovers the RIS-aided ergodic rate without direct
links. -/
theorem approxErgodicRate_withoutDirectLinks (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ)
    (ε p : Fin K → ℝ) (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    approxErgodicRate M N c δ σSq ε (fun _ ↦ 0) p aNt hbar Φ k =
      Real.logb 2 (1 + approxSinr M N c δ σSq ε (fun _ ↦ 0) p aNt hbar Φ k) := by
  rw [approxErgodicRate_def]

/-- **Section III, Remark 1 (Single-User Case, $p_i = 0$ for all $i \neq k$)**:
When all other users have zero transmit power ($p_i = 0$ for $i \neq k$), multi-user interference
vanishes and `approxSinr` reduces to the single-user SNR expression. -/
theorem approxSinr_singleUser (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) (hp : ∀ i, i ≠ k → p i = 0) :
    approxSinr M N c δ σSq ε γ p aNt hbar Φ k =
      (p k * signalTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ)) /
        (σSq * noiseTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ)) := by
  rw [approxSinr_def]
  have hsum : ∑ i ∈ Finset.univ.erase k,
      p i * interferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
        (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
        (hermInner (hbar k) (hbar i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hp i (Finset.ne_of_mem_erase hi), zero_mul]
  rw [hsum, zero_add]

/-- **Section III, Remark 1 (Single-User Ergodic Rate)**:
When $p_i = 0$ for all $i \neq k$, `approxErgodicRate` reduces to the single-user ergodic rate. -/
theorem approxErgodicRate_singleUser (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) (hp : ∀ i, i ≠ k → p i = 0) :
    approxErgodicRate M N c δ σSq ε γ p aNt hbar Φ k =
      Real.logb 2 (1 + (p k * signalTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ)) /
        (σSq * noiseTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ))) := by
  rw [approxErgodicRate_def, approxSinr_singleUser M N c δ σSq ε γ p aNt hbar Φ k hp]

end Remark1

/-! ### 2. Corollary 1: Non-RIS Massive MIMO and $M \to \infty$ Behavior -/

section Corollary1

variable {M N K : ℕ}

private lemma tendsto_natCast_inv_atTop :
    Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_logb_two_one_add_atTop {α : Type*} {F : Filter α} {f : α → ℝ}
    (hf : Tendsto f F atTop) :
    Tendsto (fun x ↦ Real.logb 2 (1 + f x)) F atTop := by
  have h1f : Tendsto (fun x ↦ 1 + f x) F atTop := by
    rw [tendsto_atTop] at hf ⊢
    intro B
    filter_upwards [hf (B - 1)] with x hx
    linarith
  have hlog : Tendsto (fun x ↦ Real.log (1 + f x)) F atTop := Real.tendsto_log_atTop.comp h1f
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv : Tendsto (fun x ↦ (Real.log 2)⁻¹ * Real.log (1 + f x)) F atTop :=
    hlog.const_mul_atTop (inv_pos.mpr hlog2)
  refine hinv.congr fun x ↦ ?_
  rw [Real.logb, div_eq_inv_mul]

/-- Traditional massive MIMO SINR without an RIS ($\mathrm{SINR}_k^{(\mathrm{w})}$ in Section III,
Corollary 1, line 214):
$$\mathrm{SINR}_k^{(\mathrm{w})} =
\frac{p_k (M + 1) \gamma_k}{\sum_{i=1, i \neq k}^K p_i \gamma_i + \sigma^2}.$$ -/
def withoutRisSinr (M : ℕ) (σSq : ℝ) (γ p : Fin K → ℝ) (k : Fin K) : ℝ :=
  (p k * ((M : ℝ) + 1) * γ k) / ((∑ i ∈ Finset.univ.erase k, p i * γ i) + σSq)

theorem withoutRisSinr_def (M : ℕ) (σSq : ℝ) (γ p : Fin K → ℝ) (k : Fin K) :
    withoutRisSinr M σSq γ p k =
      (p k * ((M : ℝ) + 1) * γ k) / ((∑ i ∈ Finset.univ.erase k, p i * γ i) + σSq) := by rfl

/-- Traditional massive MIMO ergodic data rate without an RIS ($R_k^{(\mathrm{w})}$ in Section III,
Corollary 1, line 214):
$$R_k^{(\mathrm{w})} = \log_2\left(1 + \mathrm{SINR}_k^{(\mathrm{w})}\right).$$ -/
def withoutRisRate (M : ℕ) (σSq : ℝ) (γ p : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + withoutRisSinr M σSq γ p k)

theorem withoutRisRate_def (M : ℕ) (σSq : ℝ) (γ p : Fin K → ℝ) (k : Fin K) :
    withoutRisRate M σSq γ p k = Real.logb 2 (1 + withoutRisSinr M σSq γ p k) := by rfl

/-- **Section III, Corollary 1 (SINR Without RIS, $c_k = 0, \forall k$)**:
Setting $c_k = 0$ for all $k$ in Theorem 1 reduces `approxSinr` to `withoutRisSinr`
($\mathrm{SINR}_k^{(\mathrm{w})}$). -/
theorem approxSinr_withoutRis {M N : ℕ} (hM : 0 < M) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    {k : Fin K} (hγk : γ k ≠ 0) :
    approxSinr M N (fun _ ↦ 0) δ σSq ε γ p aNt hbar Φ k =
      withoutRisSinr M σSq γ p k := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hfactor : (M : ℝ) * γ k ≠ 0 := mul_ne_zero hMne hγk
  rw [approxSinr_def, withoutRisSinr]
  have hsig : signalTerm M N 0 δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ) =
      ((M : ℝ) * γ k) * (((M : ℝ) + 1) * γ k) := by rw [signalTerm_def]; ring
  have hnoise : noiseTerm M N 0 δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ) =
      (M : ℝ) * γ k := by rw [noiseTerm_def]; ring
  have hint (i : Fin K) :
      p i * interferenceTerm M N 0 0 δ (ε k) (ε i) (γ k) (γ i)
        (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
        (hermInner (hbar k) (hbar i)) = ((M : ℝ) * γ k) * (p i * γ i) := by
    rw [interferenceTerm_def]; ring
  simp_rw [hsig, hnoise, hint, ← Finset.mul_sum]
  have hnum : p k * (((M : ℝ) * γ k) * (((M : ℝ) + 1) * γ k)) =
      ((M : ℝ) * γ k) * (p k * ((M : ℝ) + 1) * γ k) := by ring
  have hden : ((M : ℝ) * γ k) * (∑ x ∈ Finset.univ.erase k, p x * γ x) +
      σSq * ((M : ℝ) * γ k) =
      ((M : ℝ) * γ k) * ((∑ x ∈ Finset.univ.erase k, p x * γ x) + σSq) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hfactor]

/-- **Section III, Corollary 1 (Ergodic Rate Without RIS, $c_k = 0, \forall k$)**:
Setting $c_k = 0$ for all $k$ in Theorem 1 reduces `approxErgodicRate` to `withoutRisRate`
($R_k^{(\mathrm{w})}$). -/
theorem approxErgodicRate_withoutRis {M N : ℕ} (hM : 0 < M) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    {k : Fin K} (hγk : γ k ≠ 0) :
    approxErgodicRate M N (fun _ ↦ 0) δ σSq ε γ p aNt hbar Φ k =
      withoutRisRate M σSq γ p k := by
  rw [approxErgodicRate_def, withoutRisRate, approxSinr_withoutRis hM δ σSq ε γ p aNt hbar Φ hγk]

/-- **Section III, Corollary 1 Discussion (Non-RIS Large-$M$ Growth, line 220)**:
In traditional non-RIS massive MIMO with MRC, $\mathrm{SINR}_k^{(\mathrm{w})} \to +\infty$ as
the number of BS antennas $M \to \infty$ whenever $p_k \gamma_k > 0$ and the interference-plus-noise
denominator is positive. -/
theorem tendsto_withoutRisSinr_atTop {σSq : ℝ} {γ p : Fin K → ℝ} {k : Fin K}
    (hpk : 0 < p k) (hγk : 0 < γ k)
    (hden : 0 < (∑ i ∈ Finset.univ.erase k, p i * γ i) + σSq) :
    Tendsto (fun M : ℕ ↦ withoutRisSinr M σSq γ p k) atTop atTop := by
  have hslope : 0 < (p k * γ k) / ((∑ i ∈ Finset.univ.erase k, p i * γ i) + σSq) := by
    positivity
  have hrew (M : ℕ) :
      withoutRisSinr M σSq γ p k =
        ((p k * γ k) / ((∑ i ∈ Finset.univ.erase k, p i * γ i) + σSq)) * ((M : ℝ) + 1) := by
    rw [withoutRisSinr_def]; ring
  simp_rw [hrew]
  exact ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hslope)

/-- **Section III, Corollary 1 Discussion (Non-RIS Large-$M$ Rate Growth, line 220)**:
In traditional non-RIS massive MIMO with MRC, $R_k^{(\mathrm{w})} \to +\infty$ as $M \to \infty$. -/
theorem tendsto_withoutRisRate_atTop {σSq : ℝ} {γ p : Fin K → ℝ} {k : Fin K}
    (hpk : 0 < p k) (hγk : 0 < γ k)
    (hden : 0 < (∑ i ∈ Finset.univ.erase k, p i * γ i) + σSq) :
    Tendsto (fun M : ℕ ↦ withoutRisRate M σSq γ p k) atTop atTop := by
  simp_rw [withoutRisRate_def]
  exact tendsto_logb_two_one_add_atTop (tendsto_withoutRisSinr_atTop hpk hγk hden)

/-- Leading $\mathcal{O}(M^2)$ coefficient of `signalTerm` as $M \to \infty$ (Section III,
line 220). -/
def signalTermQuadCoeff (N : ℕ) (ck δ εk γk : ℝ) (fk : ℂ) : ℝ :=
  ck ^ 2 * δ ^ 2 * εk ^ 2 * ‖fk‖ ^ 4 +
    2 * ck * δ * εk * ‖fk‖ ^ 2 *
      (ck * (2 * (N : ℝ) * δ + (N : ℝ) * εk + (N : ℝ) + 2) + γk) +
    ck ^ 2 * (N : ℝ) ^ 2 * (2 * δ ^ 2 + εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
    ck * (N : ℝ) * (ck * (2 * δ + 2 * εk + 1) + 2 * γk * (δ + εk + 1)) +
    γk ^ 2

/-- Leading $\mathcal{O}(M^2)$ coefficient of `interferenceTerm` as $M \to \infty$ (Section III,
line 220). -/
def interferenceTermQuadCoeff (N : ℕ) (ck ci δ εk εi : ℝ)
    (fk fi hbarkInnerHbari : ℂ) : ℝ :=
  ck * ci * δ ^ 2 * εk * εi * ‖fk‖ ^ 2 * ‖fi‖ ^ 2 +
    ck * δ * εk * ‖fk‖ ^ 2 * (ci * (δ * (N : ℝ) + 2)) +
    ci * δ * εi * ‖fi‖ ^ 2 * (ck * (δ * (N : ℝ) + 2)) +
    (N : ℝ) ^ 2 * ck * ci * δ ^ 2 +
    (N : ℝ) * ck * ci * (2 * δ + εi + εk + 1) +
    ck * ci * εk * εi * ‖hbarkInnerHbari‖ ^ 2 +
    2 * ck * ci * δ * εk * εi * (star fk * fi * star hbarkInnerHbari).re

private lemma tendsto_signalTerm_div_sq_atTop (N : ℕ) (ck δ εk γk : ℝ) (fk : ℂ) :
    Tendsto (fun M : ℕ ↦ signalTerm M N ck δ εk γk fk / (M : ℝ) ^ 2) atTop
      (nhds (signalTermQuadCoeff N ck δ εk γk fk)) := by
  let S₂ := signalTermQuadCoeff N ck δ εk γk fk
  let S₁ : ℝ :=
    2 * ck * δ * εk * ‖fk‖ ^ 2 * (ck * ((N : ℝ) * εk + (N : ℝ) + 2) + γk) +
      ck ^ 2 * (N : ℝ) ^ 2 * (εk ^ 2 + 2 * δ * εk + 2 * δ + 2 * εk + 1) +
      ck * (N : ℝ) * (ck * (2 * δ + 2 * εk + 1) + 2 * γk * (δ + εk + 1)) +
      γk ^ 2
  have hrew : (fun M : ℕ ↦ signalTerm M N ck δ εk γk fk / (M : ℝ) ^ 2) =ᶠ[atTop]
      fun M : ℕ ↦ S₂ + S₁ * ((M : ℝ))⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    dsimp only [S₂, S₁, signalTermQuadCoeff]
    rw [signalTerm_def]
    field_simp
    ring
  rw [tendsto_congr' hrew]
  have hlim : Tendsto (fun M : ℕ ↦ S₂ + S₁ * ((M : ℝ))⁻¹) atTop (nhds (S₂ + S₁ * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_natCast_inv_atTop)
  simpa using hlim

private lemma tendsto_interferenceTerm_div_sq_atTop (N : ℕ) (ck ci δ εk εi γk γi : ℝ)
    (fk fi hbarkInnerHbari : ℂ) :
    Tendsto (fun M : ℕ ↦
        interferenceTerm M N ck ci δ εk εi γk γi fk fi hbarkInnerHbari / (M : ℝ) ^ 2) atTop
      (nhds (interferenceTermQuadCoeff N ck ci δ εk εi fk fi hbarkInnerHbari)) := by
  let I₂ := interferenceTermQuadCoeff N ck ci δ εk εi fk fi hbarkInnerHbari
  let I₁ : ℝ :=
    ck * δ * εk * ‖fk‖ ^ 2 * (ci * ((N : ℝ) * εi + (N : ℝ)) + γi) +
      ci * δ * εi * ‖fi‖ ^ 2 * (ck * ((N : ℝ) * εk + (N : ℝ)) + γk) +
      (N : ℝ) ^ 2 * ck * ci * (δ * (εi + εk + 2) + (εk + 1) * (εi + 1)) +
      (ci * γk * (N : ℝ) * (δ + εi + 1) + ck * γi * (N : ℝ) * (δ + εk + 1) + γi * γk)
  have hrew : (fun M : ℕ ↦
        interferenceTerm M N ck ci δ εk εi γk γi fk fi hbarkInnerHbari / (M : ℝ) ^ 2) =ᶠ[atTop]
      fun M : ℕ ↦ I₂ + I₁ * ((M : ℝ))⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    dsimp only [I₂, I₁, interferenceTermQuadCoeff]
    rw [interferenceTerm_def]
    field_simp
    ring
  rw [tendsto_congr' hrew]
  have hlim : Tendsto (fun M : ℕ ↦ I₂ + I₁ * ((M : ℝ))⁻¹) atTop (nhds (I₂ + I₁ * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_natCast_inv_atTop)
  simpa using hlim

private lemma tendsto_noiseTerm_div_sq_atTop (N : ℕ) (ck δ εk γk : ℝ) (fk : ℂ) :
    Tendsto (fun M : ℕ ↦ noiseTerm M N ck δ εk γk fk / (M : ℝ) ^ 2) atTop (nhds 0) := by
  let C := ck * δ * εk * ‖fk‖ ^ 2 + ck * (δ + εk + 1) * (N : ℝ) + γk
  have hrew : (fun M : ℕ ↦ noiseTerm M N ck δ εk γk fk / (M : ℝ) ^ 2) =ᶠ[atTop]
      fun M : ℕ ↦ C * ((M : ℝ))⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    dsimp only [C]
    rw [noiseTerm_def]
    field_simp
  rw [tendsto_congr' hrew]
  have hlim : Tendsto (fun M : ℕ ↦ C * ((M : ℝ))⁻¹) atTop (nhds (C * 0)) :=
    tendsto_const_nhds.mul tendsto_natCast_inv_atTop
  simpa using hlim

/-- **Section III, Corollary 1 Discussion (RIS-Aided Large-$M$ Saturation, line 220)**:
Unlike `withoutRisSinr`, in a multi-user RIS-aided system both `signalTerm` and
`interferenceTerm` grow as $\mathcal{O}(M^2)$, so as $M \to \infty$ with fixed $N$, `approxSinr`
converges to a finite constant whenever the $\mathcal{O}(M^2)$ interference coefficient sum is
nonzero. -/
theorem tendsto_approxSinr_atTop (N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K)
    (hden : ∑ i ∈ Finset.univ.erase k,
      p i * interferenceTermQuadCoeff N (c k) (c i) δ (ε k) (ε i)
        (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
        (hermInner (hbar k) (hbar i)) ≠ 0) :
    Tendsto (fun M : ℕ ↦ approxSinr M N c δ σSq ε γ p aNt hbar Φ k) atTop
      (nhds ((p k * signalTermQuadCoeff N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ)) /
        (∑ i ∈ Finset.univ.erase k,
          p i * interferenceTermQuadCoeff N (c k) (c i) δ (ε k) (ε i)
            (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
            (hermInner (hbar k) (hbar i))))) := by
  have hrew : (fun M : ℕ ↦ approxSinr M N c δ σSq ε γ p aNt hbar Φ k) =ᶠ[atTop]
      fun M : ℕ ↦
        (p k * (signalTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ) / (M : ℝ) ^ 2)) /
          ((∑ i ∈ Finset.univ.erase k,
              p i * (interferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
                (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
                (hermInner (hbar k) (hbar i)) / (M : ℝ) ^ 2)) +
            σSq * (noiseTerm M N (c k) δ (ε k) (γ k)
              (losBeamGain aNt (hbar k) Φ) / (M : ℝ) ^ 2)) := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM2 : (M : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hM.ne')
    rw [approxSinr_def, ← div_div_div_cancel_right₀ hM2, mul_div_assoc]
    congr 1
    rw [add_div, Finset.sum_div, mul_div_assoc]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_div_assoc _ _ _
  rw [tendsto_congr' hrew]
  have hnum := tendsto_const_nhds (x := p k).mul
    (tendsto_signalTerm_div_sq_atTop N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ))
  have hsum := tendsto_finsetSum _ fun i (_ : i ∈ Finset.univ.erase k) ↦
    tendsto_const_nhds (x := p i).mul (tendsto_interferenceTerm_div_sq_atTop N (c k) (c i) δ
      (ε k) (ε i) (γ k) (γ i) (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
      (hermInner (hbar k) (hbar i)))
  have hnoise := tendsto_const_nhds (x := σSq).mul
    (tendsto_noiseTerm_div_sq_atTop N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) Φ))
  have hden_lim : Tendsto (fun M : ℕ ↦ (∑ i ∈ Finset.univ.erase k,
        p i * (interferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
          (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
          (hermInner (hbar k) (hbar i)) / (M : ℝ) ^ 2)) +
      σSq * (noiseTerm M N (c k) δ (ε k) (γ k)
        (losBeamGain aNt (hbar k) Φ) / (M : ℝ) ^ 2)) atTop
      (nhds (∑ i ∈ Finset.univ.erase k,
        p i * interferenceTermQuadCoeff N (c k) (c i) δ (ε k) (ε i)
          (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
          (hermInner (hbar k) (hbar i)))) := by
    simpa only [mul_zero, add_zero] using hsum.add hnoise
  exact hnum.div hden_lim hden

end Corollary1

/-! ### 3. Corollary 2: Pure-NLoS Cascaded Channels and $(M, N) \to (\infty, \infty)$ -/

section Corollary2

variable {M N K : ℕ}

/-- Pure-NLoS cascaded-channel SINR ($\mathrm{SINR}_k^{(\mathrm{NL})}$ in Section III, Corollary 2,
Eq. (12), line 227):
$$\mathrm{SINR}_k^{(\mathrm{NL})} =
\frac{p_k\left(c_k^2(M N^2 + N^2 + M N + N) + 2 c_k \gamma_k N(M + 1) + \gamma_k^2(M + 1)\right)}
{\sum_{i=1, i \neq k}^K p_i\left(c_k c_i(N^2 + M N) + c_k \gamma_i N + c_i \gamma_k N +
\gamma_k \gamma_i\right) + \sigma^2(c_k N + \gamma_k)}.$$ -/
def pureNlosSinr (M N : ℕ) (c : Fin K → ℝ) (σSq : ℝ) (γ p : Fin K → ℝ) (k : Fin K) : ℝ :=
  (p k * (c k ^ 2 * ((M : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) ^ 2 + (M : ℝ) * (N : ℝ) + (N : ℝ)) +
      2 * c k * γ k * (N : ℝ) * ((M : ℝ) + 1) + γ k ^ 2 * ((M : ℝ) + 1))) /
    ((∑ i ∈ Finset.univ.erase k,
        p i * (c k * c i * ((N : ℝ) ^ 2 + (M : ℝ) * (N : ℝ)) +
          c k * γ i * (N : ℝ) + c i * γ k * (N : ℝ) + γ k * γ i)) +
      σSq * (c k * (N : ℝ) + γ k))

theorem pureNlosSinr_def (M N : ℕ) (c : Fin K → ℝ) (σSq : ℝ) (γ p : Fin K → ℝ) (k : Fin K) :
    pureNlosSinr M N c σSq γ p k =
      (p k * (c k ^ 2 * ((M : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) ^ 2 + (M : ℝ) * (N : ℝ) + (N : ℝ)) +
          2 * c k * γ k * (N : ℝ) * ((M : ℝ) + 1) + γ k ^ 2 * ((M : ℝ) + 1))) /
        ((∑ i ∈ Finset.univ.erase k,
            p i * (c k * c i * ((N : ℝ) ^ 2 + (M : ℝ) * (N : ℝ)) +
              c k * γ i * (N : ℝ) + c i * γ k * (N : ℝ) + γ k * γ i)) +
          σSq * (c k * (N : ℝ) + γ k)) := by rfl

/-- Pure-NLoS cascaded-channel ergodic data rate ($R_k^{(\mathrm{NL})}$ in Section III, Corollary 2,
line 223):
$$R_k^{(\mathrm{NL})} = \log_2\left(1 + \mathrm{SINR}_k^{(\mathrm{NL})}\right).$$ -/
def pureNlosRate (M N : ℕ) (c : Fin K → ℝ) (σSq : ℝ) (γ p : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + pureNlosSinr M N c σSq γ p k)

theorem pureNlosRate_def (M N : ℕ) (c : Fin K → ℝ) (σSq : ℝ) (γ p : Fin K → ℝ) (k : Fin K) :
    pureNlosRate M N c σSq γ p k = Real.logb 2 (1 + pureNlosSinr M N c σSq γ p k) := by rfl

/-- **Section III, Corollary 2, Eq. (12) (Pure NLoS Cascaded Channels,
$\delta = 0, \varepsilon_k = 0, \forall k$)**:
When the cascaded channels are pure NLoS ($\delta = 0$ and $\varepsilon = 0$), `approxSinr`
is independent of the RIS reflection matrix $\mathbf{\Phi}$ and simplifies to `pureNlosSinr`
($\mathrm{SINR}_k^{(\mathrm{NL})}$). -/
theorem approxSinr_pureNlos {M N : ℕ} (hM : 0 < M) (c : Fin K → ℝ) (σSq : ℝ) (γ p : Fin K → ℝ)
    (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) :
    approxSinr M N c 0 σSq (fun _ ↦ 0) γ p aNt hbar Φ k =
      pureNlosSinr M N c σSq γ p k := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [approxSinr_def, pureNlosSinr]
  have hsig : signalTerm M N (c k) 0 0 (γ k) (losBeamGain aNt (hbar k) Φ) =
      (M : ℝ) * (c k ^ 2 * ((M : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) ^ 2 + (M : ℝ) * (N : ℝ) + (N : ℝ)) +
        2 * c k * γ k * (N : ℝ) * ((M : ℝ) + 1) + γ k ^ 2 * ((M : ℝ) + 1)) := by
    rw [signalTerm_def]; ring
  have hnoise : noiseTerm M N (c k) 0 0 (γ k) (losBeamGain aNt (hbar k) Φ) =
      (M : ℝ) * (c k * (N : ℝ) + γ k) := by rw [noiseTerm_def]; ring
  have hint (i : Fin K) :
      p i * interferenceTerm M N (c k) (c i) 0 0 0 (γ k) (γ i)
        (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
        (hermInner (hbar k) (hbar i)) =
      (M : ℝ) * (p i * (c k * c i * ((N : ℝ) ^ 2 + (M : ℝ) * (N : ℝ)) +
        c k * γ i * (N : ℝ) + c i * γ k * (N : ℝ) + γ k * γ i)) := by
    rw [interferenceTerm_def]; ring
  simp_rw [hsig, hnoise, hint, ← Finset.mul_sum]
  have hnum : p k * ((M : ℝ) * (c k ^ 2 * ((M : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) ^ 2 +
      (M : ℝ) * (N : ℝ) + (N : ℝ)) + 2 * c k * γ k * (N : ℝ) * ((M : ℝ) + 1) +
      γ k ^ 2 * ((M : ℝ) + 1))) =
      (M : ℝ) * (p k * (c k ^ 2 * ((M : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) ^ 2 +
        (M : ℝ) * (N : ℝ) + (N : ℝ)) + 2 * c k * γ k * (N : ℝ) * ((M : ℝ) + 1) +
        γ k ^ 2 * ((M : ℝ) + 1))) := by ring
  have hden : (M : ℝ) * (∑ i ∈ Finset.univ.erase k,
      p i * (c k * c i * ((N : ℝ) ^ 2 + (M : ℝ) * (N : ℝ)) +
        c k * γ i * (N : ℝ) + c i * γ k * (N : ℝ) + γ k * γ i)) +
      σSq * ((M : ℝ) * (c k * (N : ℝ) + γ k)) =
      (M : ℝ) * ((∑ i ∈ Finset.univ.erase k,
        p i * (c k * c i * ((N : ℝ) ^ 2 + (M : ℝ) * (N : ℝ)) +
          c k * γ i * (N : ℝ) + c i * γ k * (N : ℝ) + γ k * γ i)) +
        σSq * (c k * (N : ℝ) + γ k)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hMne]

/-- **Section III, Corollary 2 (Pure NLoS Ergodic Data Rate)**:
When $\delta = 0$ and $\varepsilon = 0$, `approxErgodicRate` simplifies to `pureNlosRate`
($R_k^{(\mathrm{NL})}$). -/
theorem approxErgodicRate_pureNlos {M N : ℕ} (hM : 0 < M) (c : Fin K → ℝ) (σSq : ℝ)
    (γ p : Fin K → ℝ) (aNt : Fin N → ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    approxErgodicRate M N c 0 σSq (fun _ ↦ 0) γ p aNt hbar Φ k =
      pureNlosRate M N c σSq γ p k := by
  rw [approxErgodicRate_def, pureNlosRate, approxSinr_pureNlos hM c σSq γ p aNt hbar Φ k]

private lemma tendsto_inv_fst_atTop_prod :
    Tendsto (fun mn : ℕ × ℕ ↦ ((mn.1 : ℝ))⁻¹) (atTop ×ˢ atTop) (nhds 0) :=
  tendsto_natCast_inv_atTop.comp tendsto_fst

private lemma tendsto_inv_snd_atTop_prod :
    Tendsto (fun mn : ℕ × ℕ ↦ ((mn.2 : ℝ))⁻¹) (atTop ×ˢ atTop) (nhds 0) :=
  tendsto_natCast_inv_atTop.comp tendsto_snd

/-- **Section III, Corollary 2 Discussion (Pure-NLoS Unbounded SINR Growth, line 234)**:
When both $M \to \infty$ and $N \to \infty$ along `atTop ×ˢ atTop`,
$\mathrm{SINR}_k^{(\mathrm{NL})}$ grows without bound (`Tendsto ... (atTop ×ˢ atTop) atTop`). -/
theorem tendsto_pureNlosSinr_atTop {c : Fin K → ℝ} {σSq : ℝ} {γ p : Fin K → ℝ} {k : Fin K}
    (hc : ∀ j, 0 ≤ c j) (hck : 0 < c k) (hσ : 0 < σSq)
    (hγ : ∀ j, 0 ≤ γ j) (hp : ∀ j, 0 ≤ p j) (hpk : 0 < p k) :
    Tendsto (fun mn : ℕ × ℕ ↦ pureNlosSinr mn.1 mn.2 c σSq γ p k) (atTop ×ˢ atTop) atTop := by
  let denScaled (mn : ℕ × ℕ) : ℝ :=
    ((∑ i ∈ Finset.univ.erase k,
        p i * (c k * c i * (((mn.1 : ℝ))⁻¹ + ((mn.2 : ℝ))⁻¹) +
          c k * γ i * (((mn.1 : ℝ))⁻¹ * ((mn.2 : ℝ))⁻¹) +
          c i * γ k * (((mn.1 : ℝ))⁻¹ * ((mn.2 : ℝ))⁻¹) +
          γ k * γ i * (((mn.1 : ℝ))⁻¹ * (((mn.2 : ℝ))⁻¹) ^ 2))) +
      σSq * (c k * (((mn.1 : ℝ))⁻¹ * ((mn.2 : ℝ))⁻¹) +
        γ k * (((mn.1 : ℝ))⁻¹ * (((mn.2 : ℝ))⁻¹) ^ 2)))
  have hdenTendsto : Tendsto denScaled (atTop ×ˢ atTop) (nhds 0) := by
    have hsum : Tendsto (fun mn : ℕ × ℕ ↦ ∑ i ∈ Finset.univ.erase k,
        p i * (c k * c i * (((mn.1 : ℝ))⁻¹ + ((mn.2 : ℝ))⁻¹) +
          c k * γ i * (((mn.1 : ℝ))⁻¹ * ((mn.2 : ℝ))⁻¹) +
          c i * γ k * (((mn.1 : ℝ))⁻¹ * ((mn.2 : ℝ))⁻¹) +
          γ k * γ i * (((mn.1 : ℝ))⁻¹ * (((mn.2 : ℝ))⁻¹) ^ 2))) (atTop ×ˢ atTop) (nhds 0) := by
      have hz : (∑ _i ∈ (Finset.univ : Finset (Fin K)).erase k, (0 : ℝ)) = 0 := by simp
      rw [← hz]
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      have hterm : Tendsto (fun mn : ℕ × ℕ ↦
          p i * (c k * c i * (((mn.1 : ℝ))⁻¹ + ((mn.2 : ℝ))⁻¹) +
            c k * γ i * (((mn.1 : ℝ))⁻¹ * ((mn.2 : ℝ))⁻¹) +
            c i * γ k * (((mn.1 : ℝ))⁻¹ * ((mn.2 : ℝ))⁻¹) +
            γ k * γ i * (((mn.1 : ℝ))⁻¹ * (((mn.2 : ℝ))⁻¹) ^ 2))) (atTop ×ˢ atTop)
          (nhds (p i * (c k * c i * (0 + 0) + c k * γ i * (0 * 0) +
            c i * γ k * (0 * 0) + γ k * γ i * (0 * 0 ^ 2)))) := by
        refine tendsto_const_nhds.mul (((((tendsto_const_nhds.mul
          (tendsto_inv_fst_atTop_prod.add tendsto_inv_snd_atTop_prod)).add
          (tendsto_const_nhds.mul
            (tendsto_inv_fst_atTop_prod.mul tendsto_inv_snd_atTop_prod))).add
          (tendsto_const_nhds.mul
            (tendsto_inv_fst_atTop_prod.mul tendsto_inv_snd_atTop_prod))).add
          (tendsto_const_nhds.mul
            (tendsto_inv_fst_atTop_prod.mul (tendsto_inv_snd_atTop_prod.pow 2)))))
      simpa using hterm
    have hnoise : Tendsto (fun mn : ℕ × ℕ ↦
        σSq * (c k * (((mn.1 : ℝ))⁻¹ * ((mn.2 : ℝ))⁻¹) +
          γ k * (((mn.1 : ℝ))⁻¹ * (((mn.2 : ℝ))⁻¹) ^ 2))) (atTop ×ˢ atTop) (nhds 0) := by
      have hnt := tendsto_const_nhds (x := σSq).mul ((tendsto_const_nhds (x := c k).mul
        (tendsto_inv_fst_atTop_prod.mul tendsto_inv_snd_atTop_prod)).add
        (tendsto_const_nhds (x := γ k).mul
          (tendsto_inv_fst_atTop_prod.mul (tendsto_inv_snd_atTop_prod.pow 2))))
      simpa only [mul_zero, add_zero, zero_pow two_ne_zero] using hnt
    simpa only [add_zero] using hsum.add hnoise
  rw [tendsto_atTop]
  intro B
  let L : ℝ := p k * c k ^ 2
  have hL : 0 < L := by dsimp only [L]; positivity
  let ε : ℝ := L / max B 1
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hMn : ∀ᶠ mn : ℕ × ℕ in atTop ×ˢ atTop, 0 < mn.1 ∧ 0 < mn.2 :=
    (tendsto_fst.eventually_gt_atTop 0).and (tendsto_snd.eventually_gt_atTop 0)
  filter_upwards [hMn, hdenTendsto.eventually (Metric.ball_mem_nhds 0 hε)] with mn hpos hball
  rcases hpos with ⟨hM, hN⟩
  have hMpos : (0 : ℝ) < (mn.1 : ℝ) := Nat.cast_pos.mpr hM
  have hNpos : (0 : ℝ) < (mn.2 : ℝ) := Nat.cast_pos.mpr hN
  have hMN2 : 0 < (mn.1 : ℝ) * (mn.2 : ℝ) ^ 2 := by positivity
  have hden_pos : 0 < denScaled mn := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase k,
        p i * (c k * c i * (((mn.1 : ℝ))⁻¹ + ((mn.2 : ℝ))⁻¹) +
          c k * γ i * (((mn.1 : ℝ))⁻¹ * ((mn.2 : ℝ))⁻¹) +
          c i * γ k * (((mn.1 : ℝ))⁻¹ * ((mn.2 : ℝ))⁻¹) +
          γ k * γ i * (((mn.1 : ℝ))⁻¹ * (((mn.2 : ℝ))⁻¹) ^ 2)) := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hci := hc i
      have hpi := hp i
      have hγi := hγ i
      have hγk := hγ k
      positivity
    have hnoise_pos : 0 < σSq * (c k * (((mn.1 : ℝ))⁻¹ * ((mn.2 : ℝ))⁻¹) +
        γ k * (((mn.1 : ℝ))⁻¹ * (((mn.2 : ℝ))⁻¹) ^ 2)) := by
      have hγk := hγ k
      have hckterm : 0 < c k * (((mn.1 : ℝ))⁻¹ * ((mn.2 : ℝ))⁻¹) := by positivity
      have hγterm : 0 ≤ γ k * (((mn.1 : ℝ))⁻¹ * (((mn.2 : ℝ))⁻¹) ^ 2) := by positivity
      exact mul_pos hσ (by linarith)
    dsimp only [denScaled]; linarith
  have hden_lt : denScaled mn < ε := by
    have hdist : |denScaled mn| < ε := by simpa [Real.dist_eq] using hball
    exact lt_of_le_of_lt (le_abs_self _) hdist
  have hnum_ge : L ≤ (p k * (c k ^ 2 * ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2 +
      (mn.1 : ℝ) * (mn.2 : ℝ) + (mn.2 : ℝ)) + 2 * c k * γ k * (mn.2 : ℝ) * ((mn.1 : ℝ) + 1) +
      γ k ^ 2 * ((mn.1 : ℝ) + 1))) / ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2) := by
    have hγk := hγ k
    have hextra : 0 ≤ p k * (c k ^ 2 * ((mn.2 : ℝ) ^ 2 + (mn.1 : ℝ) * (mn.2 : ℝ) + (mn.2 : ℝ)) +
        2 * c k * γ k * (mn.2 : ℝ) * ((mn.1 : ℝ) + 1) + γ k ^ 2 * ((mn.1 : ℝ) + 1)) := by
      positivity
    have hsplit : p k * (c k ^ 2 * ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2)) ≤
        p k * (c k ^ 2 * ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2 +
          (mn.1 : ℝ) * (mn.2 : ℝ) + (mn.2 : ℝ)) +
          2 * c k * γ k * (mn.2 : ℝ) * ((mn.1 : ℝ) + 1) + γ k ^ 2 * ((mn.1 : ℝ) + 1)) := by
      linarith [show p k * (c k ^ 2 * ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2 +
          (mn.1 : ℝ) * (mn.2 : ℝ) + (mn.2 : ℝ)) +
          2 * c k * γ k * (mn.2 : ℝ) * ((mn.1 : ℝ) + 1) + γ k ^ 2 * ((mn.1 : ℝ) + 1)) =
        p k * (c k ^ 2 * ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2)) +
        p k * (c k ^ 2 * ((mn.2 : ℝ) ^ 2 + (mn.1 : ℝ) * (mn.2 : ℝ) + (mn.2 : ℝ)) +
          2 * c k * γ k * (mn.2 : ℝ) * ((mn.1 : ℝ) + 1) + γ k ^ 2 * ((mn.1 : ℝ) + 1)) by ring]
    calc L = (p k * (c k ^ 2 * ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2))) /
          ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2) := by
          dsimp only [L]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hsplit hMN2.le
  have hden_eq : denScaled mn = ((∑ i ∈ Finset.univ.erase k,
        p i * (c k * c i * ((mn.2 : ℝ) ^ 2 + (mn.1 : ℝ) * (mn.2 : ℝ)) +
          c k * γ i * (mn.2 : ℝ) + c i * γ k * (mn.2 : ℝ) + γ k * γ i)) +
      σSq * (c k * (mn.2 : ℝ) + γ k)) / ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2) := by
    dsimp only [denScaled]
    rw [add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp
    · field_simp
  have hsinr_eq : pureNlosSinr mn.1 mn.2 c σSq γ p k =
      ((p k * (c k ^ 2 * ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2 +
          (mn.1 : ℝ) * (mn.2 : ℝ) + (mn.2 : ℝ)) + 2 * c k * γ k * (mn.2 : ℝ) * ((mn.1 : ℝ) + 1) +
          γ k ^ 2 * ((mn.1 : ℝ) + 1))) / ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2)) / denScaled mn := by
    rw [pureNlosSinr_def, hden_eq, div_div_div_cancel_right₀ hMN2.ne']
  have hB : B ≤ max B 1 := le_max_left _ _
  have hB1 : max B 1 = L / ε := by
    dsimp only [ε]
    have hmax : (0 : ℝ) < max B 1 := by positivity
    field_simp
  rw [hsinr_eq]
  have h1 : L / ε < L / denScaled mn := div_lt_div_of_pos_left hL hden_pos hden_lt
  have h2 : L / denScaled mn ≤
      ((p k * (c k ^ 2 * ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2 +
          (mn.1 : ℝ) * (mn.2 : ℝ) + (mn.2 : ℝ)) + 2 * c k * γ k * (mn.2 : ℝ) * ((mn.1 : ℝ) + 1) +
          γ k ^ 2 * ((mn.1 : ℝ) + 1))) / ((mn.1 : ℝ) * (mn.2 : ℝ) ^ 2)) / denScaled mn :=
    div_le_div_of_nonneg_right hnum_ge hden_pos.le
  linarith

/-- **Section III, Corollary 2 Discussion (Pure-NLoS Unbounded Rate Growth, line 234)**:
When both $M \to \infty$ and $N \to \infty$ along `atTop ×ˢ atTop`, $R_k^{(\mathrm{NL})}$ grows
without bound (`Tendsto ... (atTop ×ˢ atTop) atTop`). -/
theorem tendsto_pureNlosRate_atTop {c : Fin K → ℝ} {σSq : ℝ} {γ p : Fin K → ℝ} {k : Fin K}
    (hc : ∀ j, 0 ≤ c j) (hck : 0 < c k) (hσ : 0 < σSq)
    (hγ : ∀ j, 0 ≤ γ j) (hp : ∀ j, 0 ≤ p j) (hpk : 0 < p k) :
    Tendsto (fun mn : ℕ × ℕ ↦ pureNlosRate mn.1 mn.2 c σSq γ p k) (atTop ×ˢ atTop) atTop := by
  simp_rw [pureNlosRate_def]
  exact tendsto_logb_two_one_add_atTop (tendsto_pureNlosSinr_atTop hc hck hσ hγ hp hpk)

end Corollary2

/-! ### 4. Corollary 3: Two-User Rich-Scattering Comparison vs. Non-RIS Massive MIMO -/

section Corollary3

private lemma sum_erase_fin_two {α : Type*} [AddCommMonoid α] (k : Fin 2) (v : α) :
    (∑ _i ∈ (Finset.univ : Finset (Fin 2)).erase k, v) = v := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin, one_nsmul]

/-- **Section III, Corollary 3, Eq. (13) (First Inequality: SNR Threshold)**:
In the two-user symmetric rich-scattering regime ($K = 2$, $c_1 = c_2 = c > 0$,
$\gamma_1 = \gamma_2 = \gamma > 0$, $p_1 = p_2 = p > 0$, $\sigma^2 > 0$, $M > 1$, $N > 0$),
$\mathrm{SINR}_k^{(\mathrm{NL})} > \mathrm{SINR}_k^{(\mathrm{w})}$ holds if and only if
$$\frac{p}{\sigma^2} < \frac{N + 1}{\gamma(M - 1)} + \frac{1}{c(M - 1)}.$$ -/
theorem pureNlosSinr_gt_withoutRisSinr_iff_snr_lt {M N : ℕ} (hM : 1 < M) (hN : 0 < N)
    {c γ p σSq : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hp : 0 < p) (hσ : 0 < σSq) (k : Fin 2) :
    withoutRisSinr M σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k <
        pureNlosSinr M N (fun _ : Fin 2 ↦ c) σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k ↔
      p / σSq < ((N : ℝ) + 1) / (γ * ((M : ℝ) - 1)) + 1 / (c * ((M : ℝ) - 1)) := by
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hM)
  have hMp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [withoutRisSinr, pureNlosSinr, sum_erase_fin_two, sum_erase_fin_two]
  have hdenW : 0 < p * γ + σSq := by positivity
  have hdenNL : 0 < p * (c * c * ((N : ℝ) ^ 2 + (M : ℝ) * (N : ℝ)) +
      c * γ * (N : ℝ) + c * γ * (N : ℝ) + γ * γ) + σSq * (c * (N : ℝ) + γ) := by positivity
  rw [div_lt_div_iff₀ hdenW hdenNL, ← sub_pos]
  have hkey : p * (c ^ 2 * ((M : ℝ) * (N : ℝ) ^ 2 + (N : ℝ) ^ 2 + (M : ℝ) * (N : ℝ) + (N : ℝ)) +
        2 * c * γ * (N : ℝ) * ((M : ℝ) + 1) + γ ^ 2 * ((M : ℝ) + 1)) * (p * γ + σSq) -
      p * ((M : ℝ) + 1) * γ * (p * (c * c * ((N : ℝ) ^ 2 + (M : ℝ) * (N : ℝ)) +
        c * γ * (N : ℝ) + c * γ * (N : ℝ) + γ * γ) + σSq * (c * (N : ℝ) + γ)) =
      p * ((M : ℝ) + 1) * c * (N : ℝ) *
        (σSq * (c * ((N : ℝ) + 1) + γ) - p * γ * c * ((M : ℝ) - 1)) := by ring
  rw [hkey, mul_pos_iff_of_pos_left (by positivity), sub_pos]
  have hdenR : 0 < c * γ * ((M : ℝ) - 1) := by positivity
  have hrhs : ((N : ℝ) + 1) / (γ * ((M : ℝ) - 1)) + 1 / (c * ((M : ℝ) - 1)) =
      (c * ((N : ℝ) + 1) + γ) / (c * γ * ((M : ℝ) - 1)) := by
    have hγne : γ ≠ 0 := hγ.ne'
    have hcne : c ≠ 0 := hc.ne'
    have hMne : (M : ℝ) - 1 ≠ 0 := hM1.ne'
    field_simp
  rw [hrhs, div_lt_div_iff₀ hσ hdenR]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Section III, Corollary 3, Eq. (13) (Second Inequality: RIS Size
Threshold)**:
Equivalently, $\mathrm{SINR}_k^{(\mathrm{NL})} > \mathrm{SINR}_k^{(\mathrm{w})}$ holds if and only
if
$$N > \gamma\left(\frac{p}{\sigma^2}(M - 1) - \frac{1}{c}\right) - 1.$$ -/
theorem pureNlosSinr_gt_withoutRisSinr_iff_risElements_gt {M N : ℕ} (hM : 1 < M) (hN : 0 < N)
    {c γ p σSq : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hp : 0 < p) (hσ : 0 < σSq) (k : Fin 2) :
    withoutRisSinr M σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k <
        pureNlosSinr M N (fun _ : Fin 2 ↦ c) σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k ↔
      γ * ((p / σSq) * ((M : ℝ) - 1) - 1 / c) - 1 < (N : ℝ) := by
  rw [pureNlosSinr_gt_withoutRisSinr_iff_snr_lt hM hN hc hγ hp hσ k]
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hM)
  have hγM : 0 < γ * ((M : ℝ) - 1) := mul_pos hγ hM1
  constructor <;> intro h
  · have h1 : (p / σSq) * (γ * ((M : ℝ) - 1)) <
        (((N : ℝ) + 1) / (γ * ((M : ℝ) - 1)) + 1 / (c * ((M : ℝ) - 1))) *
          (γ * ((M : ℝ) - 1)) := mul_lt_mul_of_pos_right h hγM
    have h2 : (((N : ℝ) + 1) / (γ * ((M : ℝ) - 1)) + 1 / (c * ((M : ℝ) - 1))) *
        (γ * ((M : ℝ) - 1)) = (N : ℝ) + 1 + γ / c := by
      have hγne : γ ≠ 0 := hγ.ne'
      have hcne : c ≠ 0 := hc.ne'
      have hMne : (M : ℝ) - 1 ≠ 0 := hM1.ne'
      field_simp
    linarith [div_eq_mul_one_div γ c]
  · have h1 : (p / σSq) * (γ * ((M : ℝ) - 1)) < (N : ℝ) + 1 + γ / c := by
      linarith [div_eq_mul_one_div γ c]
    have h2 : (N : ℝ) + 1 + γ / c =
        (((N : ℝ) + 1) / (γ * ((M : ℝ) - 1)) + 1 / (c * ((M : ℝ) - 1))) *
          (γ * ((M : ℝ) - 1)) := by
      have hγne : γ ≠ 0 := hγ.ne'
      have hcne : c ≠ 0 := hc.ne'
      have hMne : (M : ℝ) - 1 ≠ 0 := hM1.ne'
      field_simp
    rw [h2] at h1
    exact lt_of_mul_lt_mul_right h1 hγM.le

/-- **Section III, Corollary 3 (Ergodic Data Rate SNR Threshold)**:
Under the hypotheses of Corollary 3, the ergodic data rate of the RIS-aided massive MIMO system
exceeds that of the traditional non-RIS system ($R_k^{(\mathrm{NL})} > R_k^{(\mathrm{w})}$) if
and only if the SNR threshold of Eq. (13) holds. -/
theorem pureNlosRate_gt_withoutRisRate_iff_snr_lt {M N : ℕ} (hM : 1 < M) (hN : 0 < N)
    {c γ p σSq : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hp : 0 < p) (hσ : 0 < σSq) (k : Fin 2) :
    withoutRisRate M σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k <
        pureNlosRate M N (fun _ : Fin 2 ↦ c) σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k ↔
      p / σSq < ((N : ℝ) + 1) / (γ * ((M : ℝ) - 1)) + 1 / (c * ((M : ℝ) - 1)) := by
  rw [withoutRisRate, pureNlosRate]
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hWpos : 0 < 1 + withoutRisSinr M σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k := by
    rw [withoutRisSinr, sum_erase_fin_two]; positivity
  have hNLpos : 0 < 1 + pureNlosSinr M N (fun _ : Fin 2 ↦ c) σSq
      (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k := by
    rw [pureNlosSinr, sum_erase_fin_two]; positivity
  rw [Real.logb_lt_logb_iff (by norm_num) hWpos hNLpos, add_lt_add_iff_left,
    pureNlosSinr_gt_withoutRisSinr_iff_snr_lt hM hN hc hγ hp hσ k]

/-- **Section III, Corollary 3 (Ergodic Data Rate RIS-Size Threshold)**:
Under the hypotheses of Corollary 3, $R_k^{(\mathrm{NL})} > R_k^{(\mathrm{w})}$ holds if and only
if the RIS element-count threshold $N > \gamma((p / \sigma^2)(M - 1) - 1 / c) - 1$ of Eq. (13)
holds. -/
theorem pureNlosRate_gt_withoutRisRate_iff_risElements_gt {M N : ℕ} (hM : 1 < M) (hN : 0 < N)
    {c γ p σSq : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hp : 0 < p) (hσ : 0 < σSq) (k : Fin 2) :
    withoutRisRate M σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k <
        pureNlosRate M N (fun _ : Fin 2 ↦ c) σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k ↔
      γ * ((p / σSq) * ((M : ℝ) - 1) - 1 / c) - 1 < (N : ℝ) := by
  rw [withoutRisRate, pureNlosRate]
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hWpos : 0 < 1 + withoutRisSinr M σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k := by
    rw [withoutRisSinr, sum_erase_fin_two]; positivity
  have hNLpos : 0 < 1 + pureNlosSinr M N (fun _ : Fin 2 ↦ c) σSq
      (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k := by
    rw [pureNlosSinr, sum_erase_fin_two]; positivity
  rw [Real.logb_lt_logb_iff (by norm_num) hWpos hNLpos, add_lt_add_iff_left,
    pureNlosSinr_gt_withoutRisSinr_iff_risElements_gt hM hN hc hγ hp hσ k]

end Corollary3

end Papers.arxiv_2012_07030
