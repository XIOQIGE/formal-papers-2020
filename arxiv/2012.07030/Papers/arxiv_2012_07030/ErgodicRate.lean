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

public import Papers.arxiv_2012_07030.CascadedMoments

/-!
# Closed-Form Ergodic Rate Theorem (Section III, Theorem 1 and Appendix A)

This module completes the proof of Theorem 1 (Eqs. (7)–(11)) and Appendix A
of Kangda Zhi, Cunhua Pan, Hong Ren, and Kezhi Wang, *"Statistical CSI-based Design for
Reconfigurable Intelligent Surface-aided Massive MIMO Systems with Direct Links"*
(`arXiv:2012.07030v1`), combining the direct-link and cascaded Rician channel moments from
`ChannelMoments` and `CascadedMoments`.

## Main declarations

- `integral_total_norm_sq_eq_noiseTerm` (Theorem 1, Eq. (10) & Appendix A, Eq. (17))
- `integral_total_norm_pow_four_eq_signalTerm` (Theorem 1, Eq. (8) & Appendix A, Eq. (22))
- `integral_total_interference_eq_interferenceTerm` (Theorem 1, Eq. (9) & Appendix A,
  Eqs. (23)–(24))
- `momentRatioSinr_eq_approxSinr`, `momentRatioErgodicRate_eq_approxErgodicRate`
- `theorem1_uspa`, `theorem1_uspa_trigSum` (Theorem 1, Eqs. (7)–(11))

## Source correspondence

- Section III, Theorem 1, Eqs. (7)–(11): `integral_total_norm_sq_eq_noiseTerm`,
  `integral_total_norm_pow_four_eq_signalTerm`, `integral_total_interference_eq_interferenceTerm`,
  `momentRatioSinr_eq_approxSinr`, `momentRatioErgodicRate_eq_approxErgodicRate`, `theorem1_uspa`,
  `theorem1_uspa_trigSum`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators Matrix ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2012_07030

/-! ### Closed-Form Moment Identities and Theorem 1 -/

section ClosedFormTheorem1

variable {M N K : ℕ}

/-- **Theorem 1, Eq. (10) & Appendix A, Eq. (17)**
(lines 187, 393–408):
$\mathbb{E}\{\lVert \mathbf{g}_k + \mathbf{d}_k \rVert^2\} = E_k^{(\mathrm{noise})}(\mathbf{\Phi})$.
-/
theorem integral_total_norm_sq_eq_noiseTerm {β δ : ℝ} {α ε γ : Fin K → ℝ}
    {aM : Fin M → ℂ} {aNt : Fin N → ℂ} {hbar : Fin K → Fin N → ℂ}
    {Φ : Matrix (Fin N) (Fin N) ℂ} {k : Fin K}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hαk : 0 ≤ α k) (hεk : 0 ≤ ε k) (hγk : 0 ≤ γ k)
    (haM : vecNormSq aM = (M : ℝ)) (haNt : vecNormSq aNt = (N : ℝ))
    (hhbark : vecNormSq (hbar k) = (N : ℝ)) (hΦ₁ : Φᴴ * Φ = 1) (hΦ₂ : Φ * Φᴴ = 1) :
    ∫ ω : ChannelSample M N K,
        vecNormSq (sampleTotalVec β δ α ε γ (rankOneLosMatrix aM aNt) hbar Φ ω k)
        ∂(channelMeasure M N K) =
      noiseTerm M N (cascadedScale β (α k) δ (ε k)) δ (ε k) (γ k)
        (losBeamGain aNt (hbar k) Φ) := by
  rw [integral_total_norm_sq_eq_add β δ α ε (rankOneLosMatrix aM aNt) hbar Φ hγk,
    integral_cascaded_norm_sq hβ hδ hαk hεk haM haNt hhbark hΦ₁ hΦ₂, noiseTerm_def]
  ring

/-- **Theorem 1, Eq. (8) & Appendix A, Eq. (22)**
(lines 177–180, 443–446):
$\mathbb{E}\{\lVert \mathbf{g}_k + \mathbf{d}_k \rVert^4\} =
E_k^{(\mathrm{signal})}(\mathbf{\Phi})$. -/
theorem integral_total_norm_pow_four_eq_signalTerm {β δ : ℝ} {α ε γ : Fin K → ℝ}
    {aM : Fin M → ℂ} {aNt : Fin N → ℂ} {hbar : Fin K → Fin N → ℂ}
    {Φ : Matrix (Fin N) (Fin N) ℂ} {k : Fin K}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hαk : 0 ≤ α k) (hεk : 0 ≤ ε k) (hγk : 0 ≤ γ k)
    (haM : vecNormSq aM = (M : ℝ)) (haNt : vecNormSq aNt = (N : ℝ))
    (hhbark : vecNormSq (hbar k) = (N : ℝ)) (hΦ₁ : Φᴴ * Φ = 1) (hΦ₂ : Φ * Φᴴ = 1) :
    ∫ ω : ChannelSample M N K,
        vecNormSq (sampleTotalVec β δ α ε γ (rankOneLosMatrix aM aNt) hbar Φ ω k) ^ 2
        ∂(channelMeasure M N K) =
      signalTerm M N (cascadedScale β (α k) δ (ε k)) δ (ε k) (γ k)
        (losBeamGain aNt (hbar k) Φ) := by
  rw [integral_total_norm_pow_four_eq_add β δ α ε (rankOneLosMatrix aM aNt) hbar Φ hγk,
    integral_cascaded_norm_pow_four hβ hδ hαk hεk haM haNt hhbark hΦ₁ hΦ₂,
    integral_cascaded_norm_sq hβ hδ hαk hεk haM haNt hhbark hΦ₁ hΦ₂, signalTerm_def]
  ring

/-- **Theorem 1, Eq. (9) & Appendix A, Eqs. (23)–(24)** (lines 182–185, 447–468): for $i \neq k$,
$\mathbb{E}\{|(\mathbf{g}_k^H + \mathbf{d}_k^H)(\mathbf{g}_i + \mathbf{d}_i)|^2\} =
I_{ki}(\mathbf{\Phi})$. -/
theorem integral_total_interference_eq_interferenceTerm {β δ : ℝ} {α ε γ : Fin K → ℝ}
    {aM : Fin M → ℂ} {aNt : Fin N → ℂ} {hbar : Fin K → Fin N → ℂ}
    {Φ : Matrix (Fin N) (Fin N) ℂ} {k i : Fin K} (hik : i ≠ k)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hαk : 0 ≤ α k) (hαi : 0 ≤ α i)
    (hεk : 0 ≤ ε k) (hεi : 0 ≤ ε i) (hγk : 0 ≤ γ k) (hγi : 0 ≤ γ i)
    (haM : vecNormSq aM = (M : ℝ)) (haNt : vecNormSq aNt = (N : ℝ))
    (hhbark : vecNormSq (hbar k) = (N : ℝ)) (hhbari : vecNormSq (hbar i) = (N : ℝ))
    (hΦ₁ : Φᴴ * Φ = 1) (hΦ₂ : Φ * Φᴴ = 1) :
    ∫ ω : ChannelSample M N K,
        ‖hermInner (sampleTotalVec β δ α ε γ (rankOneLosMatrix aM aNt) hbar Φ ω k)
          (sampleTotalVec β δ α ε γ (rankOneLosMatrix aM aNt) hbar Φ ω i)‖ ^ 2
        ∂(channelMeasure M N K) =
      interferenceTerm M N (cascadedScale β (α k) δ (ε k)) (cascadedScale β (α i) δ (ε i))
        δ (ε k) (ε i) (γ k) (γ i)
        (losBeamGain aNt (hbar k) Φ) (losBeamGain aNt (hbar i) Φ)
        (hermInner (hbar k) (hbar i)) := by
  rw [integral_total_interference_eq_add β δ α ε (rankOneLosMatrix aM aNt) hbar Φ hik hγk hγi,
    integral_cascaded_interference hik hβ hδ hαk hαi hεk hεi haM haNt hhbark hhbari hΦ₁ hΦ₂,
    integral_cascaded_norm_sq hβ hδ hαi hεi haM haNt hhbari hΦ₁ hΦ₂,
    integral_cascaded_norm_sq hβ hδ hαk hεk haM haNt hhbark hΦ₁ hΦ₂,
    interferenceTerm_def]
  ring

/-- **Section III, Theorem 1 (Moment-Ratio SINR Evaluation)**:
Under the Rician/Rayleigh system model of Section II with unitary RIS reflection matrix
$\mathbf{\Phi}$ ($\mathbf{\Phi}^H \mathbf{\Phi} = \mathbf{I}_N$,
$\mathbf{\Phi} \mathbf{\Phi}^H = \mathbf{I}_N$) and rank-one LoS matrix
$\bar{\mathbf{H}}_2 = \mathbf{a}_M \mathbf{a}_{N,t}^H$, the moment-ratio SINR of Appendix A,
Eq. (16) evaluates in closed form to `approxSinr` in Theorem 1, Eq. (7). -/
theorem momentRatioSinr_eq_approxSinr {β δ : ℝ} (σSq : ℝ) {α ε γ : Fin K → ℝ} (p : Fin K → ℝ)
    {aM : Fin M → ℂ} {aNt : Fin N → ℂ} {hbar : Fin K → Fin N → ℂ}
    {Φ : Matrix (Fin N) (Fin N) ℂ} (k : Fin K)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hα : ∀ j, 0 ≤ α j) (hε : ∀ j, 0 ≤ ε j) (hγ : ∀ j, 0 ≤ γ j)
    (haM : vecNormSq aM = (M : ℝ)) (haNt : vecNormSq aNt = (N : ℝ))
    (hhbar : ∀ j, vecNormSq (hbar j) = (N : ℝ))
    (hΦ₁ : Φᴴ * Φ = 1) (hΦ₂ : Φ * Φᴴ = 1) :
    momentRatioSinr β δ σSq α ε γ p (rankOneLosMatrix aM aNt) hbar Φ k =
      approxSinr M N (fun j ↦ cascadedScale β (α j) δ (ε j)) δ σSq ε γ p aNt hbar Φ k := by
  rw [momentRatioSinr_def, approxSinr_def,
    integral_total_norm_pow_four_eq_signalTerm hβ hδ (hα k) (hε k) (hγ k)
      haM haNt (hhbar k) hΦ₁ hΦ₂,
    integral_total_norm_sq_eq_noiseTerm hβ hδ (hα k) (hε k) (hγ k)
      haM haNt (hhbar k) hΦ₁ hΦ₂]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_total_interference_eq_interferenceTerm (Finset.ne_of_mem_erase hi)
    hβ hδ (hα k) (hα i) (hε k) (hε i) (hγ k) (hγ i) haM haNt (hhbar k) (hhbar i) hΦ₁ hΦ₂]

/-- **Section III, Theorem 1, Eqs. (7)–(10)**:
In an RIS-aided massive MIMO system with direct links and MRC at the BS, the moment-ratio
ergodic data rate $\hat{R}_k(\mathbf{\Phi})$ of Appendix A, Eq. (16)
evaluates in closed form to $R_k(\mathbf{\Phi})$ (`approxErgodicRate`), Eq. (7). -/
theorem momentRatioErgodicRate_eq_approxErgodicRate {β δ : ℝ} (σSq : ℝ) {α ε γ : Fin K → ℝ}
    (p : Fin K → ℝ) {aM : Fin M → ℂ} {aNt : Fin N → ℂ} {hbar : Fin K → Fin N → ℂ}
    {Φ : Matrix (Fin N) (Fin N) ℂ} (k : Fin K)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hα : ∀ j, 0 ≤ α j) (hε : ∀ j, 0 ≤ ε j) (hγ : ∀ j, 0 ≤ γ j)
    (haM : vecNormSq aM = (M : ℝ)) (haNt : vecNormSq aNt = (N : ℝ))
    (hhbar : ∀ j, vecNormSq (hbar j) = (N : ℝ))
    (hΦ₁ : Φᴴ * Φ = 1) (hΦ₂ : Φ * Φᴴ = 1) :
    momentRatioErgodicRate β δ σSq α ε γ p (rankOneLosMatrix aM aNt) hbar Φ k =
      approxErgodicRate M N (fun j ↦ cascadedScale β (α j) δ (ε j)) δ σSq ε γ p aNt hbar Φ k := by
  rw [momentRatioErgodicRate_def, approxErgodicRate_def,
    momentRatioSinr_eq_approxSinr σSq p k hβ hδ hα hε hγ haM haNt hhbar hΦ₁ hΦ₂]

/-- **Section III, Theorem 1 (Full USPA Specialization, Eqs. (7)–(11))**:
Under the USPA LoS steering model ($\bar{\mathbf{H}}_2 = \mathbf{a}_M \mathbf{a}_{N,t}^H$,
$\bar{\mathbf{h}}_j = \mathbf{a}_N(\varphi_{jr}^a, \varphi_{jr}^e)$) and diagonal RIS phase-shift
matrix $\mathbf{\Phi} = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})$, the moment-ratio
ergodic data rate equals `approxErgodicRate` with zero auxiliary norm or unitarity assumptions. -/
theorem theorem1_uspa {β δ : ℝ} (σSq : ℝ) {α ε γ : Fin K → ℝ} (p : Fin K → ℝ)
    (d lam φBr_a φBr_e φt_a φt_e : ℝ) (φkr_a φkr_e : Fin K → ℝ)
    (θ : Fin N → ℝ) (k : Fin K)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hα : ∀ j, 0 ≤ α j) (hε : ∀ j, 0 ≤ ε j) (hγ : ∀ j, 0 ≤ γ j) :
    momentRatioErgodicRate β δ σSq α ε γ p
        (losRisBsMatrix d lam φBr_a φBr_e φt_a φt_e M N)
        (fun j ↦ losUserRisVec d lam (φkr_a j) (φkr_e j) N)
        (risConfigMatrix θ) k =
      approxErgodicRate M N (fun j ↦ cascadedScale β (α j) δ (ε j)) δ σSq ε γ p
        (uspaSteeringVec d lam φt_a φt_e N)
        (fun j ↦ losUserRisVec d lam (φkr_a j) (φkr_e j) N)
        (risConfigMatrix θ) k := by
  rw [losRisBsMatrix_def]
  exact momentRatioErgodicRate_eq_approxErgodicRate σSq p k hβ hδ hα hε hγ
    (vecNormSq_uspaSteeringVec d lam φBr_a φBr_e M)
    (vecNormSq_uspaSteeringVec d lam φt_a φt_e N)
    (fun j ↦ vecNormSq_losUserRisVec d lam (φkr_a j) (φkr_e j) N)
    (risConfigMatrix_conjTranspose_mul_self θ)
    (risConfigMatrix_mul_conjTranspose_self θ)

/-- **Section III, Theorem 1 Explicit Trigonometric-Sum Form (Eqs. (7)–(11))**:
Substitutes the USPA phase-difference expansion $f_j(\mathbf{\Phi}) =
\sum_{n=1}^N e^{j(\zeta_n^j + \theta_n)}$ (Eq. (11)) into Eq. (7). -/
theorem theorem1_uspa_trigSum {β δ : ℝ} (σSq : ℝ) {α ε γ : Fin K → ℝ} (p : Fin K → ℝ)
    (d lam φBr_a φBr_e φt_a φt_e : ℝ) (φkr_a φkr_e : Fin K → ℝ)
    (θ : Fin N → ℝ) (k : Fin K)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hα : ∀ j, 0 ≤ α j) (hε : ∀ j, 0 ≤ ε j) (hγ : ∀ j, 0 ≤ γ j) :
    let c := fun j ↦ cascadedScale β (α j) δ (ε j)
    let hbar := fun j ↦ losUserRisVec d lam (φkr_a j) (φkr_e j) N
    let f := fun j ↦ ∑ n : Fin N, Complex.exp
      (Complex.I * ((uspaPhaseDiff d lam (φkr_a j) (φkr_e j) φt_a φt_e N n + θ n : ℝ) : ℂ))
    momentRatioErgodicRate β δ σSq α ε γ p
        (losRisBsMatrix d lam φBr_a φBr_e φt_a φt_e M N) hbar (risConfigMatrix θ) k =
      Real.logb 2 (1 + (p k * signalTerm M N (c k) δ (ε k) (γ k) (f k)) /
        ((∑ i ∈ Finset.univ.erase k,
            p i * interferenceTerm M N (c k) (c i) δ (ε k) (ε i) (γ k) (γ i)
              (f k) (f i) (hermInner (hbar k) (hbar i))) +
          σSq * noiseTerm M N (c k) δ (ε k) (γ k) (f k))) := by
  dsimp only
  rw [theorem1_uspa σSq p d lam φBr_a φBr_e φt_a φt_e φkr_a φkr_e θ k hβ hδ hα hε hγ,
    approxErgodicRate_def, approxSinr_def]
  simp_rw [losBeamGain_risConfigMatrix_eq_sum_exp]

end ClosedFormTheorem1

end Papers.arxiv_2012_07030
