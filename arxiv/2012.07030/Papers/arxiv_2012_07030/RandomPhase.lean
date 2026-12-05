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

public import Papers.arxiv_2012_07030.RandomPhaseMoments

/-!
# Random Phase-Shift Asymptotics and Thresholds (Section III, Corollaries 4 and 5)

This module formalizes Corollaries 4 and 5 of Kangda Zhi, Cunhua Pan, Hong Ren, and Kezhi Wang,
*"Statistical CSI-based Design for Reconfigurable Intelligent Surface-aided Massive MIMO Systems
with Direct Links"* (`arXiv:2012.07030v1`):

- **Corollary 4** (lines 248–256): substituting the random-phase expectations of
  `RandomPhaseMoments` into Theorem 1 Eq. (7) (`avgRandomPhaseSinr`, `avgRandomPhaseRate`), the
  general $N \to \infty$ limit (`tendsto_avgRandomPhaseSinr_atTop`,
  `tendsto_avgRandomPhaseRate_atTop`), and the concrete $N = S^2 \to \infty$ USPA specialization
  (`tendsto_avgRandomPhaseSinr_uspa_atTop`, `tendsto_avgRandomPhaseRate_uspa_atTop`) yielding
  $\mathrm{SINR}_k^{(\mathrm{rm})}$ and $R_k^{(\mathrm{rm})}$.
- **Corollary 5, Eq. (15)** (lines 257–265): exact
  two-user SNR threshold under which the asymptotic random-phase RIS system outperforms traditional
  non-RIS massive MIMO (`randomPhaseSinr_gt_withoutRisSinr_iff`,
  `randomPhaseRate_gt_withoutRisRate_iff`).

## Main declarations

- `avgRandomPhaseSinr`, `avgRandomPhaseRate`, `avgRandomPhaseSinr_eq_expectation_terms`,
  `avgRandomPhaseRate_eq_expectation_terms`
- `randomPhaseSinr`, `randomPhaseRate`, `randomPhaseSinr_nonneg`
- `tendsto_avgRandomPhaseSinr_along`, `tendsto_avgRandomPhaseRate_along`,
  `tendsto_avgRandomPhaseSinr_atTop`, `tendsto_avgRandomPhaseRate_atTop`,
  `tendsto_avgRandomPhaseSinr_uspa_atTop`, `tendsto_avgRandomPhaseRate_uspa_atTop`
- `randomPhaseSinr_gt_withoutRisSinr_iff`, `randomPhaseRate_gt_withoutRisRate_iff`

## Source correspondence

- Section III, Corollary 4, Eq. (14) (lines 248–256): `avgRandomPhaseSinr`,
  `avgRandomPhaseRate`, `avgRandomPhaseSinr_eq_expectation_terms`,
  `avgRandomPhaseRate_eq_expectation_terms`, `randomPhaseSinr`, `randomPhaseRate`,
  `tendsto_avgRandomPhaseSinr_atTop`, `tendsto_avgRandomPhaseRate_atTop`,
  `tendsto_avgRandomPhaseSinr_uspa_atTop`, `tendsto_avgRandomPhaseRate_uspa_atTop`.
- Section III, Corollary 5, Eq. (15) (lines 257–265):
  `randomPhaseSinr_gt_withoutRisSinr_iff`, `randomPhaseRate_gt_withoutRisRate_iff`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped BigOperators Matrix ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2012_07030

/-! ### 1. Finite-$N$ Random-Phase Substitution and Asymptotic Definitions -/

section Corollary4Defs

variable {M N K : ℕ}

/-- Finite-$N$ random-phase SINR expression obtained by substituting the random-phase
expectations of all $\mathbf{\Phi}$-dependent terms into Eq. (7) (Section III, Corollary 4 proof,
line 255). -/
def avgRandomPhaseSinr (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (hbarkInner : Fin K → ℂ) (k : Fin K) : ℝ :=
  (p k * avgSignalTerm M N (c k) δ (ε k) (γ k)) /
    ((∑ i ∈ Finset.univ.erase k,
        p i * avgInterferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i) (hbarkInner i)) +
      σSq * avgNoiseTerm M N (c k) δ (ε k) (γ k))

theorem avgRandomPhaseSinr_def (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (hbarkInner : Fin K → ℂ) (k : Fin K) :
    avgRandomPhaseSinr M N c δ σSq ε γ p hbarkInner k =
      (p k * avgSignalTerm M N (c k) δ (ε k) (γ k)) /
        ((∑ i ∈ Finset.univ.erase k,
            p i * avgInterferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
              (hbarkInner i)) +
          σSq * avgNoiseTerm M N (c k) δ (ε k) (γ k)) := by rfl

/-- Finite-$N$ random-phase ergodic data rate $\log_2(1 + \mathrm{SINR}_k^{(\mathrm{avg})}(N))$. -/
def avgRandomPhaseRate (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (hbarkInner : Fin K → ℂ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + avgRandomPhaseSinr M N c δ σSq ε γ p hbarkInner k)

theorem avgRandomPhaseRate_def (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ) (ε γ p : Fin K → ℝ)
    (hbarkInner : Fin K → ℂ) (k : Fin K) :
    avgRandomPhaseRate M N c δ σSq ε γ p hbarkInner k =
      Real.logb 2 (1 + avgRandomPhaseSinr M N c δ σSq ε γ p hbarkInner k) := by rfl

/-- **Section III, Corollary 4 Proof Step (Expectation Substitution into Eq. (7), line 255)**:
When $|a_{N,t}(n)| = 1$ and $|\bar{h}_j(n)| = 1$ for all $j, n$, replacing `signalTerm`,
`interferenceTerm`, and `noiseTerm` in `approxSinr` by their expectations under
`randomPhaseMeasure N` yields `avgRandomPhaseSinr`. -/
theorem avgRandomPhaseSinr_eq_expectation_terms (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ)
    (ε γ p : Fin K → ℝ) {aNt : Fin N → ℂ} {hbar : Fin K → Fin N → ℂ}
    (haNt : ∀ n, ‖aNt n‖ = 1) (hhbar : ∀ j n, ‖hbar j n‖ = 1) (k : Fin K) :
    (p k * ∫ θ : Fin N → ℝ,
        signalTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) (risConfigMatrix θ))
        ∂(randomPhaseMeasure N)) /
      ((∑ i ∈ Finset.univ.erase k,
          p i * ∫ θ : Fin N → ℝ,
            interferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
              (losBeamGain aNt (hbar k) (risConfigMatrix θ))
              (losBeamGain aNt (hbar i) (risConfigMatrix θ))
              (hermInner (hbar k) (hbar i))
            ∂(randomPhaseMeasure N)) +
        σSq * ∫ θ : Fin N → ℝ,
          noiseTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) (risConfigMatrix θ))
          ∂(randomPhaseMeasure N)) =
      avgRandomPhaseSinr M N c δ σSq ε γ p (fun i ↦ hermInner (hbar k) (hbar i)) k := by
  rw [avgRandomPhaseSinr_def,
    integral_signalTerm_randomPhaseMeasure M (c k) δ (ε k) (γ k) haNt (hhbar k),
    integral_noiseTerm_randomPhaseMeasure M (c k) δ (ε k) (γ k) haNt (hhbar k)]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_interferenceTerm_randomPhaseMeasure M (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
    haNt (hhbar k) (hhbar i)]

/-- **Section III, Corollary 4 Proof Step (Expectation-Substituted Ergodic Rate, line 255)**:
Under unit-modulus steering vectors, substituting the random-phase expectations of all
$\mathbf{\Phi}$-dependent terms into `approxErgodicRate` (Eq. (7)) yields `avgRandomPhaseRate`. -/
theorem avgRandomPhaseRate_eq_expectation_terms (M N : ℕ) (c : Fin K → ℝ) (δ σSq : ℝ)
    (ε γ p : Fin K → ℝ) {aNt : Fin N → ℂ} {hbar : Fin K → Fin N → ℂ}
    (haNt : ∀ n, ‖aNt n‖ = 1) (hhbar : ∀ j n, ‖hbar j n‖ = 1) (k : Fin K) :
    Real.logb 2 (1 +
      (p k * ∫ θ : Fin N → ℝ,
          signalTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) (risConfigMatrix θ))
          ∂(randomPhaseMeasure N)) /
        ((∑ i ∈ Finset.univ.erase k,
            p i * ∫ θ : Fin N → ℝ,
              interferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
                (losBeamGain aNt (hbar k) (risConfigMatrix θ))
                (losBeamGain aNt (hbar i) (risConfigMatrix θ))
                (hermInner (hbar k) (hbar i))
              ∂(randomPhaseMeasure N)) +
          σSq * ∫ θ : Fin N → ℝ,
            noiseTerm M N (c k) δ (ε k) (γ k) (losBeamGain aNt (hbar k) (risConfigMatrix θ))
            ∂(randomPhaseMeasure N))) =
      avgRandomPhaseRate M N c δ σSq ε γ p (fun i ↦ hermInner (hbar k) (hbar i)) k := by
  rw [avgRandomPhaseRate_def, avgRandomPhaseSinr_eq_expectation_terms _ _ _ _ _ _ _ _ haNt hhbar k]

/-- Asymptotic random-phase SINR ($\mathrm{SINR}_k^{(\mathrm{rm})}$ in Section III, Corollary 4,
Eq. (14), line 252). -/
def randomPhaseSinr (M : ℕ) (δ : ℝ) (α p : Fin K → ℝ) (k : Fin K) : ℝ :=
  (p k * α k * ((M : ℝ) * (2 * δ ^ 2 + 2 * δ + 1) + 2 * δ + 1)) /
    (∑ i ∈ Finset.univ.erase k, p i * α i * ((M : ℝ) * δ ^ 2 + 2 * δ + 1))

theorem randomPhaseSinr_def (M : ℕ) (δ : ℝ) (α p : Fin K → ℝ) (k : Fin K) :
    randomPhaseSinr M δ α p k =
      (p k * α k * ((M : ℝ) * (2 * δ ^ 2 + 2 * δ + 1) + 2 * δ + 1)) /
        (∑ i ∈ Finset.univ.erase k, p i * α i * ((M : ℝ) * δ ^ 2 + 2 * δ + 1)) := by rfl

/-- Nonnegativity of `randomPhaseSinr` under nonnegative Rician factor, path losses, and powers. -/
theorem randomPhaseSinr_nonneg {M : ℕ} {δ : ℝ} {α p : Fin K → ℝ}
    (hδ : 0 ≤ δ) (hα : ∀ j, 0 ≤ α j) (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    0 ≤ randomPhaseSinr M δ α p k := by
  rw [randomPhaseSinr_def]
  have hnum : 0 ≤ p k * α k * ((M : ℝ) * (2 * δ ^ 2 + 2 * δ + 1) + 2 * δ + 1) := by
    have hpk := hp k
    have hαk := hα k
    positivity
  have hden : 0 ≤ ∑ i ∈ Finset.univ.erase k, p i * α i * ((M : ℝ) * δ ^ 2 + 2 * δ + 1) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hpi := hp i
    have hαi := hα i
    positivity
  exact div_nonneg hnum hden

/-- Asymptotic random-phase ergodic data rate ($R_k^{(\mathrm{rm})}$ in Section III, Corollary 4,
line 250). -/
def randomPhaseRate (M : ℕ) (δ : ℝ) (α p : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + randomPhaseSinr M δ α p k)

theorem randomPhaseRate_def (M : ℕ) (δ : ℝ) (α p : Fin K → ℝ) (k : Fin K) :
    randomPhaseRate M δ α p k = Real.logb 2 (1 + randomPhaseSinr M δ α p k) := by rfl

end Corollary4Defs

/-! ### 2. Corollary 4: $N \to \infty$ Limits (General and USPA Specialization) -/

section Corollary4Limits

variable {M N K : ℕ}

private lemma tendsto_inv_seq_atTop {nSeq : ℕ → ℕ} (hn : Tendsto nSeq atTop atTop) :
    Tendsto (fun s : ℕ ↦ ((nSeq s : ℝ))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)

/-- Normalized limit of `avgSignalTerm` along any divergent RIS size sequence $N_s \to \infty$. -/
lemma tendsto_avgSignalTerm_div_sq_along (M : ℕ) (ck δ εk γk : ℝ) {nSeq : ℕ → ℕ}
    (hn : Tendsto nSeq atTop atTop) :
    Tendsto (fun s : ℕ ↦ avgSignalTerm M (nSeq s) ck δ εk γk / (nSeq s : ℝ) ^ 2) atTop
      (nhds ((M : ℝ) * ck ^ 2 * (εk + 1) ^ 2 *
        ((M : ℝ) * (2 * δ ^ 2 + 2 * δ + 1) + 2 * δ + 1))) := by
  let A₂ : ℝ := (M : ℝ) * ck ^ 2 * (εk + 1) ^ 2 *
    ((M : ℝ) * (2 * δ ^ 2 + 2 * δ + 1) + 2 * δ + 1)
  let A₁ : ℝ := -((M : ℝ) ^ 2 * ck ^ 2 * δ ^ 2 * εk ^ 2) +
    2 * ck * (M : ℝ) * δ * εk * (ck * (2 * (M : ℝ) + 2) + γk * ((M : ℝ) + 1)) +
    ck * (M : ℝ) * ((M : ℝ) + 1) * (ck * (2 * δ + 2 * εk + 1) + 2 * γk * (δ + εk + 1))
  let A₀ : ℝ := γk ^ 2 * ((M : ℝ) ^ 2 + (M : ℝ))
  have hrew : (fun s : ℕ ↦ avgSignalTerm M (nSeq s) ck δ εk γk / (nSeq s : ℝ) ^ 2) =ᶠ[atTop]
      fun s : ℕ ↦ A₂ + A₁ * ((nSeq s : ℝ))⁻¹ + A₀ * (((nSeq s : ℝ))⁻¹) ^ 2 := by
    filter_upwards [hn.eventually_gt_atTop 0] with s hN
    have hNne : (nSeq s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [A₂, A₁, A₀]
    rw [avgSignalTerm_def]
    field_simp
    ring
  rw [tendsto_congr' hrew]
  have hinv := tendsto_inv_seq_atTop hn
  have h1 : Tendsto (fun s : ℕ ↦ A₂ + A₁ * ((nSeq s : ℝ))⁻¹ + A₀ * (((nSeq s : ℝ))⁻¹) ^ 2) atTop
      (nhds (A₂ + A₁ * 0 + A₀ * 0 ^ 2)) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
      (tendsto_const_nhds.mul (hinv.pow 2)))
  simpa only [mul_zero, add_zero, zero_pow two_ne_zero] using h1

/-- Normalized limit of `avgInterferenceTerm` along any divergent sequence $N_s \to \infty$ when
$|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i|^2 / N_s^2 \to 0$. -/
lemma tendsto_avgInterferenceTerm_div_sq_along (M : ℕ) (ck ci δ εk εi γk γi : ℝ)
    {nSeq : ℕ → ℕ} (hn : Tendsto nSeq atTop atTop) {hbarkInnerHbari : ℕ → ℂ}
    (hhbar : Tendsto (fun s : ℕ ↦ ‖hbarkInnerHbari s‖ ^ 2 / (nSeq s : ℝ) ^ 2) atTop (nhds 0)) :
    Tendsto (fun s : ℕ ↦ avgInterferenceTerm M (nSeq s) ck ci δ εk εi γk γi
        (hbarkInnerHbari s) / (nSeq s : ℝ) ^ 2) atTop
      (nhds ((M : ℝ) * ck * ci * (εk + 1) * (εi + 1) * ((M : ℝ) * δ ^ 2 + 2 * δ + 1))) := by
  let B₂ : ℝ := (M : ℝ) * ck * ci * (εk + 1) * (εi + 1) * ((M : ℝ) * δ ^ 2 + 2 * δ + 1)
  let B_h : ℝ := (M : ℝ) ^ 2 * ck * ci * εk * εi * (δ + 1) ^ 2
  let B₁ : ℝ := -((M : ℝ) ^ 2 * ck * ci * δ ^ 2 * εk * εi) +
    (M : ℝ) * ck * δ * εk * (ci * (2 * (M : ℝ)) + γi) +
    (M : ℝ) * ci * δ * εi * (ck * (2 * (M : ℝ)) + γk) +
    (M : ℝ) ^ 2 * ck * ci * (2 * δ + εi + εk + 1) +
    (M : ℝ) * (ci * γk * (δ + εi + 1) + ck * γi * (δ + εk + 1))
  let B₀ : ℝ := (M : ℝ) * (γi * γk)
  have hrew : (fun s : ℕ ↦ avgInterferenceTerm M (nSeq s) ck ci δ εk εi γk γi
      (hbarkInnerHbari s) / (nSeq s : ℝ) ^ 2) =ᶠ[atTop]
      fun s : ℕ ↦ B₂ + B_h * (‖hbarkInnerHbari s‖ ^ 2 / (nSeq s : ℝ) ^ 2) +
        B₁ * ((nSeq s : ℝ))⁻¹ + B₀ * (((nSeq s : ℝ))⁻¹) ^ 2 := by
    filter_upwards [hn.eventually_gt_atTop 0] with s hN
    have hNne : (nSeq s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [B₂, B_h, B₁, B₀]
    rw [avgInterferenceTerm_def]
    field_simp
    ring
  rw [tendsto_congr' hrew]
  have hinv := tendsto_inv_seq_atTop hn
  have h1 : Tendsto (fun s : ℕ ↦ B₂ + B_h * (‖hbarkInnerHbari s‖ ^ 2 / (nSeq s : ℝ) ^ 2) +
      B₁ * ((nSeq s : ℝ))⁻¹ + B₀ * (((nSeq s : ℝ))⁻¹) ^ 2) atTop
      (nhds (B₂ + B_h * 0 + B₁ * 0 + B₀ * 0 ^ 2)) :=
    (((tendsto_const_nhds.add (tendsto_const_nhds.mul hhbar)).add
      (tendsto_const_nhds.mul hinv)).add
      (tendsto_const_nhds.mul (hinv.pow 2)))
  simpa only [mul_zero, add_zero, zero_pow two_ne_zero] using h1

/-- Normalized limit of `avgNoiseTerm` along any divergent RIS size sequence $N_s \to \infty$. -/
lemma tendsto_avgNoiseTerm_div_sq_along (M : ℕ) (ck δ εk γk : ℝ) {nSeq : ℕ → ℕ}
    (hn : Tendsto nSeq atTop atTop) :
    Tendsto (fun s : ℕ ↦ avgNoiseTerm M (nSeq s) ck δ εk γk / (nSeq s : ℝ) ^ 2) atTop (nhds 0) := by
  let C₁ : ℝ := (M : ℝ) * ck * (δ * εk + δ + εk + 1)
  let C₀ : ℝ := (M : ℝ) * γk
  have hrew : (fun s : ℕ ↦ avgNoiseTerm M (nSeq s) ck δ εk γk / (nSeq s : ℝ) ^ 2) =ᶠ[atTop]
      fun s : ℕ ↦ C₁ * ((nSeq s : ℝ))⁻¹ + C₀ * (((nSeq s : ℝ))⁻¹) ^ 2 := by
    filter_upwards [hn.eventually_gt_atTop 0] with s hN
    have hNne : (nSeq s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [C₁, C₀]
    rw [avgNoiseTerm_def]
    field_simp
    ring
  rw [tendsto_congr' hrew]
  have hinv := tendsto_inv_seq_atTop hn
  have h1 : Tendsto (fun s : ℕ ↦ C₁ * ((nSeq s : ℝ))⁻¹ + C₀ * (((nSeq s : ℝ))⁻¹) ^ 2) atTop
      (nhds (C₁ * 0 + C₀ * 0 ^ 2)) :=
    (tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul (hinv.pow 2))
  simpa only [mul_zero, add_zero, zero_pow two_ne_zero] using h1

/-- **Section III, Corollary 4 (Random-Phase SINR Limit Along $N_s \to \infty$, lines 250–255)**:
Along any sequence $N_s \to \infty$ satisfying user spatial decorrelation
$|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i|^2 / N_s^2 \to 0$, `avgRandomPhaseSinr` converges to
$\mathrm{SINR}_k^{(\mathrm{rm})}$ (`randomPhaseSinr`). -/
theorem tendsto_avgRandomPhaseSinr_along {M : ℕ} (hM : 0 < M) {β δ : ℝ} (σSq : ℝ)
    {α ε : Fin K → ℝ} (γ : Fin K → ℝ) {p : Fin K → ℝ} {k : Fin K}
    (hβ : β ≠ 0) (hδ : 0 ≤ δ) (hαk : α k ≠ 0) (hε : ∀ j, 0 ≤ ε j)
    (hden : ∑ i ∈ Finset.univ.erase k, p i * α i * ((M : ℝ) * δ ^ 2 + 2 * δ + 1) ≠ 0)
    {nSeq : ℕ → ℕ} (hn : Tendsto nSeq atTop atTop) {hbarkInner : ℕ → Fin K → ℂ}
    (hhbar : ∀ i ∈ Finset.univ.erase k,
      Tendsto (fun s : ℕ ↦ ‖hbarkInner s i‖ ^ 2 / (nSeq s : ℝ) ^ 2) atTop (nhds 0)) :
    Tendsto (fun s : ℕ ↦ avgRandomPhaseSinr M (nSeq s)
        (fun j ↦ cascadedScale β (α j) δ (ε j)) δ σSq ε γ p (hbarkInner s) k)
      atTop (nhds (randomPhaseSinr M δ α p k)) := by
  let ck (j : Fin K) : ℝ := cascadedScale β (α j) δ (ε j)
  have hck_mul (j : Fin K) : ck j * (ε j + 1) = (β / (δ + 1)) * α j := by
    dsimp only [ck]
    rw [cascadedScale_def]
    have hεj : ε j + 1 ≠ 0 := by linarith [hε j]
    have hδ1 : δ + 1 ≠ 0 := by linarith
    field_simp
  have hrew : (fun s : ℕ ↦ avgRandomPhaseSinr M (nSeq s) ck δ σSq ε γ p (hbarkInner s) k) =ᶠ[atTop]
      fun s : ℕ ↦
        (p k * (avgSignalTerm M (nSeq s) (ck k) δ (ε k) (γ k) / (nSeq s : ℝ) ^ 2)) /
          ((∑ i ∈ Finset.univ.erase k,
              p i * (avgInterferenceTerm M (nSeq s) (ck k) (ck i) δ (ε k) (ε i) (γ k) (γ i)
                (hbarkInner s i) / (nSeq s : ℝ) ^ 2)) +
            σSq * (avgNoiseTerm M (nSeq s) (ck k) δ (ε k) (γ k) / (nSeq s : ℝ) ^ 2)) := by
    filter_upwards [hn.eventually_gt_atTop 0] with s hN
    have hN2 : (nSeq s : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')
    rw [avgRandomPhaseSinr_def, ← div_div_div_cancel_right₀ hN2, mul_div_assoc]
    congr 1
    rw [add_div, Finset.sum_div, mul_div_assoc]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_div_assoc _ _ _
  rw [tendsto_congr' hrew]
  have hnum := tendsto_const_nhds (x := p k).mul
    (tendsto_avgSignalTerm_div_sq_along M (ck k) δ (ε k) (γ k) hn)
  have hsum : Tendsto (fun s : ℕ ↦ ∑ i ∈ Finset.univ.erase k,
      p i * (avgInterferenceTerm M (nSeq s) (ck k) (ck i) δ (ε k) (ε i) (γ k) (γ i)
        (hbarkInner s i) / (nSeq s : ℝ) ^ 2)) atTop
      (nhds (∑ i ∈ Finset.univ.erase k,
        p i * ((M : ℝ) * ck k * ck i * (ε k + 1) * (ε i + 1) *
          ((M : ℝ) * δ ^ 2 + 2 * δ + 1)))) :=
    tendsto_finsetSum _ fun i hi ↦ tendsto_const_nhds.mul
      (tendsto_avgInterferenceTerm_div_sq_along M (ck k) (ck i) δ (ε k) (ε i) (γ k) (γ i)
        hn (hhbar i hi))
  have hnoise := tendsto_const_nhds (x := σSq).mul
    (tendsto_avgNoiseTerm_div_sq_along M (ck k) δ (ε k) (γ k) hn)
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hδ1 : δ + 1 ≠ 0 := by linarith
  have hscale : (M : ℝ) * (β / (δ + 1)) ^ 2 * α k ≠ 0 :=
    mul_ne_zero (mul_ne_zero hMne (pow_ne_zero 2 (div_ne_zero hβ hδ1))) hαk
  have hnum_eq : p k * ((M : ℝ) * ck k ^ 2 * (ε k + 1) ^ 2 *
      ((M : ℝ) * (2 * δ ^ 2 + 2 * δ + 1) + 2 * δ + 1)) =
      ((M : ℝ) * (β / (δ + 1)) ^ 2 * α k) *
        (p k * α k * ((M : ℝ) * (2 * δ ^ 2 + 2 * δ + 1) + 2 * δ + 1)) := by
    calc p k * ((M : ℝ) * ck k ^ 2 * (ε k + 1) ^ 2 *
          ((M : ℝ) * (2 * δ ^ 2 + 2 * δ + 1) + 2 * δ + 1))
        = p k * ((M : ℝ) * (ck k * (ε k + 1)) ^ 2 *
          ((M : ℝ) * (2 * δ ^ 2 + 2 * δ + 1) + 2 * δ + 1)) := by ring
      _ = ((M : ℝ) * (β / (δ + 1)) ^ 2 * α k) *
          (p k * α k * ((M : ℝ) * (2 * δ ^ 2 + 2 * δ + 1) + 2 * δ + 1)) := by
          rw [hck_mul k]; ring
  have hden_eq : (∑ i ∈ Finset.univ.erase k,
      p i * ((M : ℝ) * ck k * ck i * (ε k + 1) * (ε i + 1) *
        ((M : ℝ) * δ ^ 2 + 2 * δ + 1))) + σSq * 0 =
      ((M : ℝ) * (β / (δ + 1)) ^ 2 * α k) *
        (∑ i ∈ Finset.univ.erase k, p i * α i * ((M : ℝ) * δ ^ 2 + 2 * δ + 1)) := by
    rw [mul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc p i * ((M : ℝ) * ck k * ck i * (ε k + 1) * (ε i + 1) *
          ((M : ℝ) * δ ^ 2 + 2 * δ + 1))
        = p i * ((M : ℝ) * (ck k * (ε k + 1)) * (ck i * (ε i + 1)) *
          ((M : ℝ) * δ ^ 2 + 2 * δ + 1)) := by ring
      _ = ((M : ℝ) * (β / (δ + 1)) ^ 2 * α k) *
          (p i * α i * ((M : ℝ) * δ ^ 2 + 2 * δ + 1)) := by
          rw [hck_mul k, hck_mul i]; ring
  have hden_ne : (∑ i ∈ Finset.univ.erase k,
      p i * ((M : ℝ) * ck k * ck i * (ε k + 1) * (ε i + 1) *
        ((M : ℝ) * δ ^ 2 + 2 * δ + 1))) + σSq * 0 ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero hscale hden
  have hlim := hnum.div (hsum.add hnoise) hden_ne
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hscale, ← randomPhaseSinr_def] at hlim
  exact hlim

/-- **Section III, Corollary 4 (Random-Phase Ergodic Rate Limit Along $N_s \to \infty$)**:
Along any divergent sequence $N_s \to \infty$ satisfying user spatial decorrelation,
`avgRandomPhaseRate` converges to $R_k^{(\mathrm{rm})}$ (`randomPhaseRate`) under nonnegative
path losses and transmit powers. -/
theorem tendsto_avgRandomPhaseRate_along {M : ℕ} (hM : 0 < M) {β δ : ℝ} (σSq : ℝ)
    {α ε : Fin K → ℝ} (γ : Fin K → ℝ) {p : Fin K → ℝ} {k : Fin K}
    (hβ : β ≠ 0) (hδ : 0 ≤ δ) (hα : ∀ j, 0 ≤ α j) (hαk : α k ≠ 0) (hε : ∀ j, 0 ≤ ε j)
    (hp : ∀ j, 0 ≤ p j)
    (hden : ∑ i ∈ Finset.univ.erase k, p i * α i * ((M : ℝ) * δ ^ 2 + 2 * δ + 1) ≠ 0)
    {nSeq : ℕ → ℕ} (hn : Tendsto nSeq atTop atTop) {hbarkInner : ℕ → Fin K → ℂ}
    (hhbar : ∀ i ∈ Finset.univ.erase k,
      Tendsto (fun s : ℕ ↦ ‖hbarkInner s i‖ ^ 2 / (nSeq s : ℝ) ^ 2) atTop (nhds 0)) :
    Tendsto (fun s : ℕ ↦ avgRandomPhaseRate M (nSeq s)
        (fun j ↦ cascadedScale β (α j) δ (ε j)) δ σSq ε γ p (hbarkInner s) k)
      atTop (nhds (randomPhaseRate M δ α p k)) := by
  have hsinr := tendsto_avgRandomPhaseSinr_along hM σSq γ hβ hδ hαk hε hden hn hhbar
  have hpos : 1 + randomPhaseSinr M δ α p k ≠ 0 := by
    have hnn := randomPhaseSinr_nonneg hδ hα hp k (M := M)
    linarith
  have hlog : ContinuousAt (Real.logb 2) (1 + randomPhaseSinr M δ α p k) := by
    unfold Real.logb; exact (Real.continuousAt_log hpos).div_const _
  simp_rw [avgRandomPhaseRate_def, randomPhaseRate_def]
  exact hlog.tendsto.comp (tendsto_const_nhds.add hsinr)

/-- **Section III, Corollary 4 (Random Phase Shifts $N \to \infty$ SINR Limit, lines 250–255)**:
As $N \to \infty$, `avgRandomPhaseSinr` converges to $\mathrm{SINR}_k^{(\mathrm{rm})}$
(`randomPhaseSinr`). -/
theorem tendsto_avgRandomPhaseSinr_atTop {M : ℕ} (hM : 0 < M) {β δ : ℝ} (σSq : ℝ)
    {α ε : Fin K → ℝ} (γ : Fin K → ℝ) {p : Fin K → ℝ} {k : Fin K}
    (hβ : β ≠ 0) (hδ : 0 ≤ δ) (hαk : α k ≠ 0) (hε : ∀ j, 0 ≤ ε j)
    (hden : ∑ i ∈ Finset.univ.erase k, p i * α i * ((M : ℝ) * δ ^ 2 + 2 * δ + 1) ≠ 0)
    {hbarkInner : ℕ → Fin K → ℂ}
    (hhbar : ∀ i ∈ Finset.univ.erase k,
      Tendsto (fun N : ℕ ↦ ‖hbarkInner N i‖ ^ 2 / (N : ℝ) ^ 2) atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ avgRandomPhaseSinr M N
        (fun j ↦ cascadedScale β (α j) δ (ε j)) δ σSq ε γ p (hbarkInner N) k)
      atTop (nhds (randomPhaseSinr M δ α p k)) :=
  tendsto_avgRandomPhaseSinr_along hM σSq γ hβ hδ hαk hε hden tendsto_id hhbar

/-- **Section III, Corollary 4 (Random Phase Shifts $N \to \infty$ Ergodic Rate Limit,
lines 250–255)**:
As $N \to \infty$, `avgRandomPhaseRate` converges to $R_k^{(\mathrm{rm})}$ (`randomPhaseRate`). -/
theorem tendsto_avgRandomPhaseRate_atTop {M : ℕ} (hM : 0 < M) {β δ : ℝ} (σSq : ℝ)
    {α ε : Fin K → ℝ} (γ : Fin K → ℝ) {p : Fin K → ℝ} {k : Fin K}
    (hβ : β ≠ 0) (hδ : 0 ≤ δ) (hα : ∀ j, 0 ≤ α j) (hαk : α k ≠ 0) (hε : ∀ j, 0 ≤ ε j)
    (hp : ∀ j, 0 ≤ p j)
    (hden : ∑ i ∈ Finset.univ.erase k, p i * α i * ((M : ℝ) * δ ^ 2 + 2 * δ + 1) ≠ 0)
    {hbarkInner : ℕ → Fin K → ℂ}
    (hhbar : ∀ i ∈ Finset.univ.erase k,
      Tendsto (fun N : ℕ ↦ ‖hbarkInner N i‖ ^ 2 / (N : ℝ) ^ 2) atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ avgRandomPhaseRate M N
        (fun j ↦ cascadedScale β (α j) δ (ε j)) δ σSq ε γ p (hbarkInner N) k)
      atTop (nhds (randomPhaseRate M δ α p k)) :=
  tendsto_avgRandomPhaseRate_along hM σSq γ hβ hδ hα hαk hε hp hden tendsto_id hhbar

/-- **Section III, Corollary 4 (USPA Square-Array $N = S^2 \to \infty$ SINR Limit)**:
For USPA LoS steering vectors `losUserRisVec` with $N = S^2$ elements and distinct spatial
frequencies modulo $2\pi$ between user $k$ and each interfering user $i \neq k$, the random-phase
expectation-substituted SINR converges to `randomPhaseSinr` as $S \to \infty$. -/
theorem tendsto_avgRandomPhaseSinr_uspa_atTop {M : ℕ} (hM : 0 < M) {β δ : ℝ} (σSq : ℝ)
    {α ε : Fin K → ℝ} (γ : Fin K → ℝ) {p : Fin K → ℝ}
    (d lam : ℝ) (φkr_a φkr_e : Fin K → ℝ) {k : Fin K}
    (hβ : β ≠ 0) (hδ : 0 ≤ δ) (hαk : α k ≠ 0) (hε : ∀ j, 0 ≤ ε j)
    (hden : ∑ i ∈ Finset.univ.erase k, p i * α i * ((M : ℝ) * δ ^ 2 + 2 * δ + 1) ≠ 0)
    (hdiff : ∀ i ∈ Finset.univ.erase k,
      Complex.exp (Complex.I * ((2 * Real.pi * (d / lam) *
        (Real.sin (φkr_e i) * Real.sin (φkr_a i) -
          Real.sin (φkr_e k) * Real.sin (φkr_a k)) : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I * ((2 * Real.pi * (d / lam) *
        (Real.cos (φkr_e i) - Real.cos (φkr_e k)) : ℝ) : ℂ)) ≠ 1) :
    Tendsto (fun S : ℕ ↦ avgRandomPhaseSinr M (S ^ 2)
        (fun j ↦ cascadedScale β (α j) δ (ε j)) δ σSq ε γ p
        (fun i ↦ hermInner (losUserRisVec d lam (φkr_a k) (φkr_e k) (S ^ 2))
          (losUserRisVec d lam (φkr_a i) (φkr_e i) (S ^ 2))) k)
      atTop (nhds (randomPhaseSinr M δ α p k)) := by
  refine tendsto_avgRandomPhaseSinr_along hM σSq γ hβ hδ hαk hε hden
    (tendsto_pow_atTop (by norm_num)) fun i hi ↦ ?_
  simpa only [Nat.cast_pow] using tendsto_norm_sq_hermInner_losUserRisVec_div_atTop
    d lam (φkr_a k) (φkr_e k) (φkr_a i) (φkr_e i) (hdiff i hi)

/-- **Section III, Corollary 4 (USPA Square-Array $N = S^2 \to \infty$ Ergodic Rate Limit)**:
Under the USPA model with distinct spatial frequencies modulo $2\pi$ for $i \neq k$,
`avgRandomPhaseRate` converges to `randomPhaseRate` ($R_k^{(\mathrm{rm})}$) as $S \to \infty$. -/
theorem tendsto_avgRandomPhaseRate_uspa_atTop {M : ℕ} (hM : 0 < M) {β δ : ℝ} (σSq : ℝ)
    {α ε : Fin K → ℝ} (γ : Fin K → ℝ) {p : Fin K → ℝ}
    (d lam : ℝ) (φkr_a φkr_e : Fin K → ℝ) {k : Fin K}
    (hβ : β ≠ 0) (hδ : 0 ≤ δ) (hα : ∀ j, 0 ≤ α j) (hαk : α k ≠ 0) (hε : ∀ j, 0 ≤ ε j)
    (hp : ∀ j, 0 ≤ p j)
    (hden : ∑ i ∈ Finset.univ.erase k, p i * α i * ((M : ℝ) * δ ^ 2 + 2 * δ + 1) ≠ 0)
    (hdiff : ∀ i ∈ Finset.univ.erase k,
      Complex.exp (Complex.I * ((2 * Real.pi * (d / lam) *
        (Real.sin (φkr_e i) * Real.sin (φkr_a i) -
          Real.sin (φkr_e k) * Real.sin (φkr_a k)) : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I * ((2 * Real.pi * (d / lam) *
        (Real.cos (φkr_e i) - Real.cos (φkr_e k)) : ℝ) : ℂ)) ≠ 1) :
    Tendsto (fun S : ℕ ↦ avgRandomPhaseRate M (S ^ 2)
        (fun j ↦ cascadedScale β (α j) δ (ε j)) δ σSq ε γ p
        (fun i ↦ hermInner (losUserRisVec d lam (φkr_a k) (φkr_e k) (S ^ 2))
          (losUserRisVec d lam (φkr_a i) (φkr_e i) (S ^ 2))) k)
      atTop (nhds (randomPhaseRate M δ α p k)) := by
  refine tendsto_avgRandomPhaseRate_along hM σSq γ hβ hδ hα hαk hε hp hden
    (tendsto_pow_atTop (by norm_num)) fun i hi ↦ ?_
  simpa only [Nat.cast_pow] using tendsto_norm_sq_hermInner_losUserRisVec_div_atTop
    d lam (φkr_a k) (φkr_e k) (φkr_a i) (φkr_e i) (hdiff i hi)

end Corollary4Limits

/-! ### 3. Corollary 5: Two-User Random-Phase Threshold vs. Non-RIS Massive MIMO -/

section Corollary5

private lemma sum_erase_fin_two {α : Type*} [AddCommMonoid α] (k : Fin 2) (v : α) :
    (∑ _i ∈ (Finset.univ : Finset (Fin 2)).erase k, v) = v := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin, one_nsmul]

/-- **Section III, Corollary 5, Eq. (15)
(Random-Phase SINR Threshold vs. Non-RIS Massive MIMO)**:
In the two-user symmetric regime ($K = 2$, $\alpha_1 = \alpha_2 = \alpha > 0$,
$\gamma_1 = \gamma_2 = \gamma > 0$, $p_1 = p_2 = p > 0$, $\sigma^2 > 0$, $\delta > 0$, $M > 1$),
$\mathrm{SINR}_k^{(\mathrm{rm})} > \mathrm{SINR}_k^{(\mathrm{w})}$ holds if and only if
$\gamma (p / \sigma^2) < ((2\delta^2 + 2\delta + 1)M + (2\delta + 1)) / (\delta^2(M^2 - M))$. -/
theorem randomPhaseSinr_gt_withoutRisSinr_iff {M : ℕ} (hM : 1 < M)
    {α γ p σSq δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hp : 0 < p) (hσ : 0 < σSq) (hδ : 0 < δ)
    (k : Fin 2) :
    withoutRisSinr M σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k <
        randomPhaseSinr M δ (fun _ : Fin 2 ↦ α) (fun _ : Fin 2 ↦ p) k ↔
      γ * (p / σSq) <
        ((2 * δ ^ 2 + 2 * δ + 1) * (M : ℝ) + (2 * δ + 1)) /
          (δ ^ 2 * ((M : ℝ) ^ 2 - (M : ℝ))) := by
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hM)
  have hM0 : (0 : ℝ) < (M : ℝ) := by linarith
  have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 - (M : ℝ) := by
    have : (M : ℝ) ^ 2 - (M : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by ring
    rw [this]; positivity
  rw [withoutRisSinr_def, randomPhaseSinr_def, sum_erase_fin_two, sum_erase_fin_two]
  have hdenW : 0 < p * γ + σSq := by positivity
  have hdenRM : 0 < p * α * ((M : ℝ) * δ ^ 2 + 2 * δ + 1) := by positivity
  rw [div_lt_div_iff₀ hdenW hdenRM, ← sub_pos]
  have hkey : p * α * ((M : ℝ) * (2 * δ ^ 2 + 2 * δ + 1) + 2 * δ + 1) * (p * γ + σSq) -
      p * ((M : ℝ) + 1) * γ * (p * α * ((M : ℝ) * δ ^ 2 + 2 * δ + 1)) =
      p * α * (σSq * ((2 * δ ^ 2 + 2 * δ + 1) * (M : ℝ) + (2 * δ + 1)) -
        p * γ * (δ ^ 2 * ((M : ℝ) ^ 2 - (M : ℝ)))) := by ring
  rw [hkey, mul_pos_iff_of_pos_left (by positivity), sub_pos]
  have hdenR : 0 < δ ^ 2 * ((M : ℝ) ^ 2 - (M : ℝ)) := by positivity
  have hrew : γ * (p / σSq) = (p * γ) / σSq := by ring
  rw [hrew, div_lt_div_iff₀ hσ hdenR]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Section III, Corollary 5 (Random-Phase Ergodic Rate Threshold)**:
Under the hypotheses of Corollary 5, $R_k^{(\mathrm{rm})} > R_k^{(\mathrm{w})}$ holds if and only
if Eq. (15) holds. -/
theorem randomPhaseRate_gt_withoutRisRate_iff {M : ℕ} (hM : 1 < M)
    {α γ p σSq δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hp : 0 < p) (hσ : 0 < σSq) (hδ : 0 < δ)
    (k : Fin 2) :
    withoutRisRate M σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k <
        randomPhaseRate M δ (fun _ : Fin 2 ↦ α) (fun _ : Fin 2 ↦ p) k ↔
      γ * (p / σSq) <
        ((2 * δ ^ 2 + 2 * δ + 1) * (M : ℝ) + (2 * δ + 1)) /
          (δ ^ 2 * ((M : ℝ) ^ 2 - (M : ℝ))) := by
  rw [withoutRisRate_def, randomPhaseRate_def]
  have hM0 : (0 : ℝ) < (M : ℝ) := by
    have : (1 : ℝ) < (M : ℝ) := Nat.one_lt_cast.mpr hM
    linarith
  have hWpos : 0 < 1 + withoutRisSinr M σSq (fun _ : Fin 2 ↦ γ) (fun _ : Fin 2 ↦ p) k := by
    rw [withoutRisSinr_def, sum_erase_fin_two]; positivity
  have hRMpos : 0 < 1 + randomPhaseSinr M δ (fun _ : Fin 2 ↦ α) (fun _ : Fin 2 ↦ p) k := by
    rw [randomPhaseSinr_def, sum_erase_fin_two]; positivity
  rw [Real.logb_lt_logb_iff (by norm_num) hWpos hRMpos, add_lt_add_iff_left,
    randomPhaseSinr_gt_withoutRisSinr_iff hM hα hγ hp hσ hδ k]

end Corollary5

end Papers.arxiv_2012_07030
