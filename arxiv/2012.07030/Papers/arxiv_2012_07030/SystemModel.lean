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

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2012_07030.ArrayGeometry
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Distributions.ProperComplexQuartic

/-!
# System Model, MRC Signal Decomposition, SINR, and Channel Probability Space

This module formalizes the Rician/Rayleigh channel model, received signal, maximal-ratio combining
(MRC) decomposition, stochastic SINR derivation, and product proper complex Gaussian channel
measure of Section II (System Model) of Kangda Zhi, Cunhua Pan, Hong Ren, and Kezhi
Wang, *"Statistical CSI-based Design for Reconfigurable Intelligent Surface-aided Massive MIMO
Systems with Direct Links"* (`arXiv:2012.07030v1`):

1. **Rician and Rayleigh fading channels (Eqs. (1)–(2))**: `userRisChannel` ($\mathbf{h}_k$),
   `userRisMatrix` ($\mathbf{H}_1$), `risBsChannel` ($\mathbf{H}_2$), `cascadedChannelMatrix`
   ($\mathbf{G} = \mathbf{H}_2 \mathbf{\Phi} \mathbf{H}_1$), `cascadedChannelVec` ($\mathbf{g}_k$),
   `cascadedScale` ($c_k = \frac{\beta \alpha_k}{(\delta + 1)(\varepsilon_k + 1)}$),
   `directChannelVec` ($\mathbf{d}_k$), and `directChannelMatrix` ($\mathbf{D}$).
2. **Received signal, MRC decomposition, and Eq. (5) → Eq. (6) SINR bridge**:
   `transmitPowerMatrix` ($\mathbf{P}$), `receivedSignal` ($\mathbf{y}$, Eq. (4)), `mrcMatrix`,
   `mrcOutput` ($\mathbf{r}$), `mrcOutput_apply_eq_decomp` (Eq. (5)),
   `mrcDesiredTerm`, `mrcInterferenceTerm`, `mrcNoiseTerm`, `instSignalPower`,
   `instInterferencePower`, `instNoisePower`, `instSinr` (Eq. (6)),
   and the exact stochastic variance and orthogonality derivation `mrcSinr_eq_instSinr` under
   i.i.d. $\mathcal{CN}(0, \mathbf{I}_K) \times \mathcal{CN}(0, \mathbf{I}_M)$ symbols and noise.
3. **Canonical product proper complex Gaussian channel space**: `ChannelSample`, `risBsNlosMeasure`,
   `userRisNlosMeasure`, `directNlosMeasure`, `cascadedNlosMeasure`, `channelMeasure`, sample
   realizations `sampleCascadedVec`, `sampleDirectVec`, `sampleTotalVec`, and `exactErgodicRate`.

## Main declarations

- `userRisChannel`, `risBsChannel`, `cascadedChannelVec`, `cascadedScale`,
  `cascadedChannelVec_eq_sqrt_cascadedScale_smul`, `directChannelVec`
- `receivedSignal`, `mrcOutput`, `mrcOutput_apply_eq_decomp`, `mrcDesiredTerm`,
  `mrcInterferenceTerm`, `mrcNoiseTerm`, `instSinr`, `mrcSinr_eq_instSinr`
- `risBsNlosMeasure`, `userRisNlosMeasure`, `directNlosMeasure`, `channelMeasure`,
  `sampleCascadedVec`, `sampleDirectVec`, `sampleTotalVec`, `exactErgodicRate`

## Source correspondence

- Section II, Eqs. (1)–(2) (lines 112–123): `userRisChannel`, `userRisMatrix`, `risBsChannel`,
  `cascadedChannelMatrix`, `cascadedChannelVec`, `cascadedScale`, `directChannelVec`,
  `directChannelMatrix`.
- Section II, Eq. (4) (lines 141–148): `transmitPowerMatrix`, `receivedSignal`,
  `receivedSignal_eq_cascaded`, `mrcMatrix`, `mrcOutput`.
- Section II, Eq. (5) (lines 150–155): `mrcOutput_apply_eq_decomp`,
  `mrcDesiredTerm`, `mrcInterferenceTerm`, `mrcNoiseTerm`,
  `mrcOutput_eq_desired_add_interference_add_noise`.
- Section II, Eq. (6) (lines 155–158): `instSignalPower`,
  `instInterferencePower`, `instNoisePower`, `instSinr`, `integral_norm_sq_mrcDesiredTerm`,
  `integral_norm_sq_mrcInterferenceTerm`, `integral_norm_sq_mrcNoiseTerm`,
  `mrcSinr_eq_instSinr`, `exactErgodicRate`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2012_07030

/-! ### 1. Rician and Rayleigh Fading Channel Model -/

section ChannelModel

variable {M N K : ℕ}

/-- Rician fading user $k$-to-RIS channel vector (Section II, Eq. (1), line 121):
$$\mathbf{h}_k = \sqrt{\alpha_k}\left(\sqrt{\frac{\varepsilon_k}{\varepsilon_k + 1}}
\bar{\mathbf{h}}_k + \sqrt{\frac{1}{\varepsilon_k + 1}} \tilde{\mathbf{h}}_k\right) \in
\mathbb{C}^N.$$ -/
def userRisChannel (αk εk : ℝ) (hbark htildek : Fin N → ℂ) : Fin N → ℂ :=
  (Real.sqrt αk : ℂ) •
    ((Real.sqrt (εk / (εk + 1)) : ℂ) • hbark + (Real.sqrt (1 / (εk + 1)) : ℂ) • htildek)

theorem userRisChannel_def (αk εk : ℝ) (hbark htildek : Fin N → ℂ) :
    userRisChannel αk εk hbark htildek =
      (Real.sqrt αk : ℂ) •
        ((Real.sqrt (εk / (εk + 1)) : ℂ) • hbark +
          (Real.sqrt (1 / (εk + 1)) : ℂ) • htildek) := by rfl

@[simp, grind =]
theorem userRisChannel_apply (αk εk : ℝ) (hbark htildek : Fin N → ℂ) (n : Fin N) :
    userRisChannel αk εk hbark htildek n =
      (Real.sqrt αk : ℂ) *
        ((Real.sqrt (εk / (εk + 1)) : ℂ) * hbark n +
          (Real.sqrt (1 / (εk + 1)) : ℂ) * htildek n) := by rfl

/-- Multi-user $N \times K$ user-to-RIS channel matrix
$\mathbf{H}_1 = [\mathbf{h}_1, \dots, \mathbf{h}_K]$ (Section II, line 112). -/
def userRisMatrix (α ε : Fin K → ℝ) (hbar htilde : Fin K → Fin N → ℂ) :
    Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun n k ↦ userRisChannel (α k) (ε k) (hbar k) (htilde k) n

theorem userRisMatrix_def (α ε : Fin K → ℝ) (hbar htilde : Fin K → Fin N → ℂ) :
    userRisMatrix α ε hbar htilde =
      Matrix.of fun n k ↦ userRisChannel (α k) (ε k) (hbar k) (htilde k) n := by rfl

@[simp, grind =]
theorem userRisMatrix_apply (α ε : Fin K → ℝ) (hbar htilde : Fin K → Fin N → ℂ)
    (n : Fin N) (k : Fin K) :
    userRisMatrix α ε hbar htilde n k =
      userRisChannel (α k) (ε k) (hbar k) (htilde k) n := by rfl

/-- Rician fading RIS-to-BS channel matrix (Section II, Eq. (2), line 122):
$$\mathbf{H}_2 = \sqrt{\beta}\left(\sqrt{\frac{\delta}{\delta + 1}} \bar{\mathbf{H}}_2 +
\sqrt{\frac{1}{\delta + 1}} \tilde{\mathbf{H}}_2\right) \in \mathbb{C}^{M \times N}.$$ -/
def risBsChannel (β δ : ℝ) (Hbar2 Htilde2 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  (Real.sqrt β : ℂ) •
    ((Real.sqrt (δ / (δ + 1)) : ℂ) • Hbar2 + (Real.sqrt (1 / (δ + 1)) : ℂ) • Htilde2)

theorem risBsChannel_def (β δ : ℝ) (Hbar2 Htilde2 : Matrix (Fin M) (Fin N) ℂ) :
    risBsChannel β δ Hbar2 Htilde2 =
      (Real.sqrt β : ℂ) •
        ((Real.sqrt (δ / (δ + 1)) : ℂ) • Hbar2 +
          (Real.sqrt (1 / (δ + 1)) : ℂ) • Htilde2) := by rfl

@[simp, grind =]
theorem risBsChannel_apply (β δ : ℝ) (Hbar2 Htilde2 : Matrix (Fin M) (Fin N) ℂ)
    (m : Fin M) (n : Fin N) :
    risBsChannel β δ Hbar2 Htilde2 m n =
      (Real.sqrt β : ℂ) *
        ((Real.sqrt (δ / (δ + 1)) : ℂ) * Hbar2 m n +
          (Real.sqrt (1 / (δ + 1)) : ℂ) * Htilde2 m n) := by rfl

/-- Cascaded $M \times K$ user-RIS-BS channel matrix
$\mathbf{G} = \mathbf{H}_2 \mathbf{\Phi} \mathbf{H}_1$ (Section II, line 112). -/
def cascadedChannelMatrix (H2 : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  H2 * Φ * H1

theorem cascadedChannelMatrix_def (H2 : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) :
    cascadedChannelMatrix H2 Φ H1 = H2 * Φ * H1 := by rfl

/-- Cascaded channel vector $\mathbf{g}_k \triangleq \mathbf{H}_2 \mathbf{\Phi} \mathbf{h}_k \in
\mathbb{C}^M$ of user $k$ (Section II, line 155). -/
def cascadedChannelVec (H2 : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (hk : Fin N → ℂ) : Fin M → ℂ :=
  (H2 * Φ) *ᵥ hk

theorem cascadedChannelVec_def (H2 : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (hk : Fin N → ℂ) :
    cascadedChannelVec H2 Φ hk = (H2 * Φ) *ᵥ hk := by rfl

theorem cascadedChannelVec_eq_mulVec_mulVec (H2 : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (hk : Fin N → ℂ) :
    cascadedChannelVec H2 Φ hk = H2 *ᵥ (Φ *ᵥ hk) := by
  rw [cascadedChannelVec_def, Matrix.mulVec_mulVec]

/-- The $(m, k)$-entry of $\mathbf{G} = \mathbf{H}_2 \mathbf{\Phi} \mathbf{H}_1$ equals the
$m$-th coordinate of $\mathbf{g}_k = \mathbf{H}_2 \mathbf{\Phi} \mathbf{h}_k$
(Section II, line 155). -/
@[simp, grind =]
theorem cascadedChannelMatrix_apply_eq_cascadedChannelVec (H2 : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (α ε : Fin K → ℝ) (hbar htilde : Fin K → Fin N → ℂ)
    (m : Fin M) (k : Fin K) :
    cascadedChannelMatrix H2 Φ (userRisMatrix α ε hbar htilde) m k =
      cascadedChannelVec H2 Φ (userRisChannel (α k) (ε k) (hbar k) (htilde k)) m := by
  simp [cascadedChannelMatrix, cascadedChannelVec, userRisMatrix, Matrix.mul_apply, Matrix.mulVec,
    dotProduct]

/-- The $k$-th column of $\mathbf{G} = \mathbf{H}_2 \mathbf{\Phi} \mathbf{H}_1$ equals
$\mathbf{g}_k = \mathbf{H}_2 \mathbf{\Phi} \mathbf{h}_k$ (Section II, line 155). -/
theorem cascadedChannelMatrix_col_eq_cascadedChannelVec (H2 : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (α ε : Fin K → ℝ) (hbar htilde : Fin K → Fin N → ℂ)
    (k : Fin K) :
    (fun m : Fin M ↦ cascadedChannelMatrix H2 Φ (userRisMatrix α ε hbar htilde) m k) =
      cascadedChannelVec H2 Φ (userRisChannel (α k) (ε k) (hbar k) (htilde k)) :=
  funext fun m ↦ cascadedChannelMatrix_apply_eq_cascadedChannelVec H2 Φ α ε hbar htilde m k

/-- Effective cascaded scale factor
$c_k \triangleq \frac{\beta \alpha_k}{(\delta + 1)(\varepsilon_k + 1)}$
defined in Theorem 1 (Section III, line 191). -/
def cascadedScale (β αk δ εk : ℝ) : ℝ :=
  (β * αk) / ((δ + 1) * (εk + 1))

theorem cascadedScale_def (β αk δ εk : ℝ) :
    cascadedScale β αk δ εk = (β * αk) / ((δ + 1) * (εk + 1)) := by rfl

theorem cascadedScale_nonneg {β αk δ εk : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ αk) (hδ : 0 ≤ δ)
    (hε : 0 ≤ εk) : 0 ≤ cascadedScale β αk δ εk := by
  rw [cascadedScale_def]; positivity

/-- Algebraic factorization of the Rician cascaded channel vector $\mathbf{g}_k$:
$$\mathbf{g}_k = \sqrt{c_k} \left(\sqrt{\delta} \bar{\mathbf{H}}_2 + \tilde{\mathbf{H}}_2\right)
\mathbf{\Phi} \left(\sqrt{\varepsilon_k} \bar{\mathbf{h}}_k + \tilde{\mathbf{h}}_k\right).$$ -/
theorem cascadedChannelVec_eq_sqrt_cascadedScale_smul {β αk δ εk : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ αk)
    (hδ : 0 ≤ δ) (hε : 0 ≤ εk) (Hbar2 Htilde2 : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (hbark htildek : Fin N → ℂ) :
    cascadedChannelVec (risBsChannel β δ Hbar2 Htilde2) Φ
        (userRisChannel αk εk hbark htildek) =
      (Real.sqrt (cascadedScale β αk δ εk) : ℂ) •
        (((Real.sqrt δ : ℂ) • Hbar2 + Htilde2) *ᵥ
          (Φ *ᵥ ((Real.sqrt εk : ℂ) • hbark + htildek))) := by
  have hδ1 : 0 < δ + 1 := by linarith
  have hε1 : 0 < εk + 1 := by linarith
  have hH2 : risBsChannel β δ Hbar2 Htilde2 =
      (Real.sqrt (β / (δ + 1)) : ℂ) • ((Real.sqrt δ : ℂ) • Hbar2 + Htilde2) := by
    ext m n
    simp only [risBsChannel_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [Real.sqrt_div hδ, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_div hβ]
    push_cast; ring
  have hhk : userRisChannel αk εk hbark htildek =
      (Real.sqrt (αk / (εk + 1)) : ℂ) • ((Real.sqrt εk : ℂ) • hbark + htildek) := by
    ext n
    simp only [userRisChannel_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [Real.sqrt_div hε, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_div hα]
    push_cast; ring
  have hscale : Real.sqrt (cascadedScale β αk δ εk) =
      Real.sqrt (β / (δ + 1)) * Real.sqrt (αk / (εk + 1)) := by
    rw [cascadedScale_def, ← Real.sqrt_mul (div_nonneg hβ hδ1.le), div_mul_div_comm]
  rw [cascadedChannelVec_eq_mulVec_mulVec, hH2, hhk, hscale, Complex.ofReal_mul,
    Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]

/-- Rayleigh fading direct-link channel vector $\mathbf{d}_k = \sqrt{\gamma_k} \tilde{\mathbf{d}}_k
\in \mathbb{C}^M$ for user $k$ (Section II, lines 137–139). -/
def directChannelVec (γk : ℝ) (dtildek : Fin M → ℂ) : Fin M → ℂ :=
  (Real.sqrt γk : ℂ) • dtildek

theorem directChannelVec_def (γk : ℝ) (dtildek : Fin M → ℂ) :
    directChannelVec γk dtildek = (Real.sqrt γk : ℂ) • dtildek := by rfl

@[simp, grind =]
theorem directChannelVec_apply (γk : ℝ) (dtildek : Fin M → ℂ) (m : Fin M) :
    directChannelVec γk dtildek m = (Real.sqrt γk : ℂ) * dtildek m := by rfl

/-- Multi-user $M \times K$ direct-link channel matrix
$\mathbf{D} = [\mathbf{d}_1, \dots, \mathbf{d}_K]$ (Section II, line 138). -/
def directChannelMatrix (γ : Fin K → ℝ) (dtilde : Fin K → Fin M → ℂ) :
    Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦ directChannelVec (γ k) (dtilde k) m

theorem directChannelMatrix_def (γ : Fin K → ℝ) (dtilde : Fin K → Fin M → ℂ) :
    directChannelMatrix γ dtilde =
      Matrix.of fun m k ↦ directChannelVec (γ k) (dtilde k) m := by rfl

@[simp, grind =]
theorem directChannelMatrix_apply (γ : Fin K → ℝ) (dtilde : Fin K → Fin M → ℂ)
    (m : Fin M) (k : Fin K) :
    directChannelMatrix γ dtilde m k = directChannelVec (γ k) (dtilde k) m := by rfl

end ChannelModel

/-! ### 2. Signal Model, MRC Receiver, Instantaneous SINR, and Eq. (5) → Eq. (6) Derivation -/

section SignalAndRateModel

variable {M N K : ℕ}

/-- Diagonal transmit power matrix $\mathbf{P} = \mathrm{diag}(\sqrt{p_1}, \dots, \sqrt{p_K}) \in
\mathbb{C}^{K \times K}$ (Section II, line 145). -/
def transmitPowerMatrix (p : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal (fun k : Fin K ↦ (Real.sqrt (p k) : ℂ))

theorem transmitPowerMatrix_def (p : Fin K → ℝ) :
    transmitPowerMatrix p = Matrix.diagonal (fun k : Fin K ↦ (Real.sqrt (p k) : ℂ)) := by rfl

@[simp, grind =]
theorem transmitPowerMatrix_mulVec_apply (p : Fin K → ℝ) (x : Fin K → ℂ) (k : Fin K) :
    (transmitPowerMatrix p *ᵥ x) k = (Real.sqrt (p k) : ℂ) * x k := by
  simp [transmitPowerMatrix, Matrix.mulVec_diagonal]

/-- Uplink received signal vector at the BS (Section II, Eq. (4), line 143):
$$\mathbf{y} = (\mathbf{G} + \mathbf{D})\mathbf{P}\mathbf{x} + \mathbf{n} \in \mathbb{C}^M.$$ -/
def receivedSignal (G D : Matrix (Fin M) (Fin K) ℂ) (p : Fin K → ℝ) (x : Fin K → ℂ)
    (n : Fin M → ℂ) : Fin M → ℂ :=
  (G + D) *ᵥ (transmitPowerMatrix p *ᵥ x) + n

theorem receivedSignal_def (G D : Matrix (Fin M) (Fin K) ℂ) (p : Fin K → ℝ) (x : Fin K → ℂ)
    (n : Fin M → ℂ) :
    receivedSignal G D p x n = (G + D) *ᵥ (transmitPowerMatrix p *ᵥ x) + n := by rfl

/-- Expanded form of Eq. (4) (Section II, line 143):
$$\mathbf{y} = (\mathbf{H}_2 \mathbf{\Phi} \mathbf{H}_1 + \mathbf{D})\mathbf{P}\mathbf{x} +
\mathbf{n}.$$ -/
theorem receivedSignal_eq_cascaded (H2 : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    (D : Matrix (Fin M) (Fin K) ℂ) (p : Fin K → ℝ) (x : Fin K → ℂ) (n : Fin M → ℂ) :
    receivedSignal (cascadedChannelMatrix H2 Φ H1) D p x n =
      (H2 * Φ * H1 + D) *ᵥ (transmitPowerMatrix p *ᵥ x) + n := by
  rw [receivedSignal_def, cascadedChannelMatrix_def]

/-- Maximal-ratio combining (MRC) receiver matrix $(\mathbf{G} + \mathbf{D})^H \in
\mathbb{C}^{K \times M}$ (Section II, line 147). -/
def mrcMatrix (G D : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin K) (Fin M) ℂ :=
  (G + D)ᴴ

theorem mrcMatrix_def (G D : Matrix (Fin M) (Fin K) ℂ) :
    mrcMatrix G D = (G + D)ᴴ := by rfl

/-- MRC post-processed received vector $\mathbf{r} = (\mathbf{G} + \mathbf{D})^H \mathbf{y} \in
\mathbb{C}^K$ at the BS (Section II, line 147). -/
def mrcOutput (G D : Matrix (Fin M) (Fin K) ℂ) (p : Fin K → ℝ) (x : Fin K → ℂ)
    (n : Fin M → ℂ) : Fin K → ℂ :=
  mrcMatrix G D *ᵥ receivedSignal G D p x n

theorem mrcOutput_def (G D : Matrix (Fin M) (Fin K) ℂ) (p : Fin K → ℝ) (x : Fin K → ℂ)
    (n : Fin M → ℂ) :
    mrcOutput G D p x n = mrcMatrix G D *ᵥ receivedSignal G D p x n := by rfl

/-- Desired signal term $\sqrt{p_k}(\mathbf{g}_k^H + \mathbf{d}_k^H)(\mathbf{g}_k + \mathbf{d}_k)
x_k$ in the MRC user-$k$ output (Eq. (5)). -/
def mrcDesiredTerm (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K) (x : Fin K → ℂ) : ℂ :=
  (Real.sqrt (p k) : ℂ) * hermInner (g k + d k) (g k + d k) * x k

theorem mrcDesiredTerm_def (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K)
    (x : Fin K → ℂ) :
    mrcDesiredTerm p g d k x =
      (Real.sqrt (p k) : ℂ) * hermInner (g k + d k) (g k + d k) * x k := by rfl

/-- Multi-user interference term $\sum_{i \neq k} \sqrt{p_i}(\mathbf{g}_k^H + \mathbf{d}_k^H)
(\mathbf{g}_i + \mathbf{d}_i) x_i$ in the MRC user-$k$ output (Eq. (5)).
-/
def mrcInterferenceTerm (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K)
    (x : Fin K → ℂ) : ℂ :=
  ∑ i ∈ Finset.univ.erase k,
    (Real.sqrt (p i) : ℂ) * hermInner (g k + d k) (g i + d i) * x i

theorem mrcInterferenceTerm_def (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K)
    (x : Fin K → ℂ) :
    mrcInterferenceTerm p g d k x =
      ∑ i ∈ Finset.univ.erase k,
        (Real.sqrt (p i) : ℂ) * hermInner (g k + d k) (g i + d i) * x i := by rfl

/-- Combined receiver noise term $(\mathbf{g}_k^H + \mathbf{d}_k^H) (\sigma \tilde{\mathbf{n}})$
in the MRC user-$k$ output (Eq. (5)). -/
def mrcNoiseTerm (σSq : ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K)
    (nTilde : Fin M → ℂ) : ℂ :=
  hermInner (g k + d k) ((Real.sqrt σSq : ℂ) • nTilde)

theorem mrcNoiseTerm_def (σSq : ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K)
    (nTilde : Fin M → ℂ) :
    mrcNoiseTerm σSq g d k nTilde =
      hermInner (g k + d k) ((Real.sqrt σSq : ℂ) • nTilde) := by rfl

/-- **MRC User-$k$ Received Signal Decomposition (Section II, Eq. (5),
lines 151–155)**:
$$r_k = \sqrt{p_k} (\mathbf{g}_k^H + \mathbf{d}_k^H)(\mathbf{g}_k + \mathbf{d}_k) x_k +
\sum_{i=1, i \neq k}^K \sqrt{p_i} (\mathbf{g}_k^H + \mathbf{d}_k^H)(\mathbf{g}_i + \mathbf{d}_i)
x_i + (\mathbf{g}_k^H + \mathbf{d}_k^H)\mathbf{n}.$$ -/
theorem mrcOutput_apply_eq_decomp (g d : Fin K → Fin M → ℂ) (p : Fin K → ℝ) (x : Fin K → ℂ)
    (n : Fin M → ℂ) (k : Fin K) :
    mrcOutput (Matrix.of fun m i ↦ g i m) (Matrix.of fun m i ↦ d i m) p x n k =
      (Real.sqrt (p k) : ℂ) * hermInner (g k + d k) (g k + d k) * x k +
        (∑ i ∈ Finset.univ.erase k,
          (Real.sqrt (p i) : ℂ) * hermInner (g k + d k) (g i + d i) * x i) +
        hermInner (g k + d k) n := by
  let G : Matrix (Fin M) (Fin K) ℂ := Matrix.of fun m i ↦ g i m
  let D : Matrix (Fin M) (Fin K) ℂ := Matrix.of fun m i ↦ d i m
  rw [mrcOutput_def, mrcMatrix_def, receivedSignal_def]
  change ((G + D)ᴴ *ᵥ ((G + D) *ᵥ (transmitPowerMatrix p *ᵥ x) + n)) k = _
  rw [Matrix.mulVec_add]
  simp only [Pi.add_apply]
  have hnoise : ((G + D)ᴴ *ᵥ n) k = hermInner (g k + d k) n := by
    simp [G, D, Matrix.mulVec, dotProduct, hermInner_apply]
  have hPx : transmitPowerMatrix p *ᵥ x = fun i : Fin K ↦ (Real.sqrt (p i) : ℂ) * x i :=
    funext (transmitPowerMatrix_mulVec_apply p x)
  have hsig : ((G + D)ᴴ *ᵥ ((G + D) *ᵥ (transmitPowerMatrix p *ᵥ x))) k =
      ∑ i : Fin K, (Real.sqrt (p i) : ℂ) * hermInner (g k + d k) (g i + d i) * x i := by
    rw [hPx]
    simp only [G, D, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.of_apply, Finset.mul_sum, hermInner_apply, Pi.add_apply, star_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hnoise, hsig, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]

/-- Decomposition of Eq. (5) at noise realization
$\mathbf{n} = \sqrt{\sigma^2}\tilde{\mathbf{n}}$ into `mrcDesiredTerm`, `mrcInterferenceTerm`,
and `mrcNoiseTerm`. -/
theorem mrcOutput_eq_desired_add_interference_add_noise (σSq : ℝ) (g d : Fin K → Fin M → ℂ)
    (p : Fin K → ℝ) (x : Fin K → ℂ) (nTilde : Fin M → ℂ) (k : Fin K) :
    mrcOutput (Matrix.of fun m i ↦ g i m) (Matrix.of fun m i ↦ d i m) p x
        ((Real.sqrt σSq : ℂ) • nTilde) k =
      mrcDesiredTerm p g d k x + mrcInterferenceTerm p g d k x + mrcNoiseTerm σSq g d k nTilde := by
  rw [mrcOutput_apply_eq_decomp, mrcDesiredTerm_def, mrcInterferenceTerm_def, mrcNoiseTerm_def]

/-- Instantaneous desired signal power $p_k \lVert \mathbf{g}_k + \mathbf{d}_k \rVert^4$ of user $k$
after MRC processing (numerator of Eq. (6)). -/
def instSignalPower (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  p k * vecNormSq (g k + d k) ^ 2

theorem instSignalPower_def (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K) :
    instSignalPower p g d k = p k * vecNormSq (g k + d k) ^ 2 := by rfl

/-- Instantaneous multi-user interference power
$\sum_{i=1, i \neq k}^K p_i |(\mathbf{g}_k^H + \mathbf{d}_k^H)(\mathbf{g}_i + \mathbf{d}_i)|^2$
experienced by user $k$ after MRC processing (Eq. (6)). -/
def instInterferencePower (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  ∑ i ∈ Finset.univ.erase k, p i * ‖hermInner (g k + d k) (g i + d i)‖ ^ 2

theorem instInterferencePower_def (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K) :
    instInterferencePower p g d k =
      ∑ i ∈ Finset.univ.erase k, p i * ‖hermInner (g k + d k) (g i + d i)‖ ^ 2 := by rfl

/-- Instantaneous noise power $\sigma^2 \lVert \mathbf{g}_k + \mathbf{d}_k \rVert^2$ of user $k$
after MRC processing (Eq. (6)). -/
def instNoisePower (σSq : ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  σSq * vecNormSq (g k + d k)

theorem instNoisePower_def (σSq : ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K) :
    instNoisePower σSq g d k = σSq * vecNormSq (g k + d k) := by rfl

/-- Instantaneous signal-to-interference-plus-noise ratio $\mathrm{SINR}_k$ of user $k$
(Section II, Eq. (6), line 157):
$$\mathrm{SINR}_k = \frac{p_k \lVert \mathbf{g}_k + \mathbf{d}_k \rVert^4}
{\sum_{i=1, i \neq k}^K p_i |(\mathbf{g}_k^H + \mathbf{d}_k^H)(\mathbf{g}_i + \mathbf{d}_i)|^2 +
\sigma^2 \lVert \mathbf{g}_k + \mathbf{d}_k \rVert^2}.$$ -/
def instSinr (p : Fin K → ℝ) (σSq : ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  instSignalPower p g d k / (instInterferencePower p g d k + instNoisePower σSq g d k)

theorem instSinr_def (p : Fin K → ℝ) (σSq : ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K) :
    instSinr p σSq g d k =
      (p k * vecNormSq (g k + d k) ^ 2) /
        ((∑ i ∈ Finset.univ.erase k, p i * ‖hermInner (g k + d k) (g i + d i)‖ ^ 2) +
          σSq * vecNormSq (g k + d k)) := by rfl

/-- Under nonnegative transmit powers and noise variance, the instantaneous SINR is nonnegative. -/
theorem instSinr_nonneg {p : Fin K → ℝ} {σSq : ℝ} (hp : ∀ i : Fin K, 0 ≤ p i) (hσ : 0 ≤ σSq)
    (g d : Fin K → Fin M → ℂ) (k : Fin K) :
    0 ≤ instSinr p σSq g d k := by
  rw [instSinr_def]
  refine div_nonneg (mul_nonneg (hp k) (sq_nonneg _)) (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _)
  · exact mul_nonneg hσ (vecNormSq_nonneg _)

private def desiredWeight (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K) : Fin K → ℂ :=
  Pi.single k (star ((Real.sqrt (p k) : ℂ) * hermInner (g k + d k) (g k + d k)))

private lemma mrcDesiredTerm_eq_star_dotProduct (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ)
    (k : Fin K) (x : Fin K → ℂ) :
    mrcDesiredTerm p g d k x = star (desiredWeight p g d k) ⬝ᵥ x := by
  rw [mrcDesiredTerm_def, dotProduct, Finset.sum_eq_single k]
  · simp [desiredWeight]
  · intro i _ hik; simp [desiredWeight, Pi.single_eq_of_ne hik]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private def interferenceWeight (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K) :
    Fin K → ℂ :=
  fun i ↦ if i = k then 0 else star ((Real.sqrt (p i) : ℂ) * hermInner (g k + d k) (g i + d i))

private lemma mrcInterferenceTerm_eq_star_dotProduct (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ)
    (k : Fin K) (x : Fin K → ℂ) :
    mrcInterferenceTerm p g d k x = star (interferenceWeight p g d k) ⬝ᵥ x := by
  rw [mrcInterferenceTerm_def, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hk0 : star (interferenceWeight p g d k) k * x k = 0 := by simp [interferenceWeight]
  rw [hk0, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [interferenceWeight, Finset.ne_of_mem_erase hi]

private lemma star_ofReal_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma mrcNoiseTerm_eq_star_dotProduct (σSq : ℝ) (g d : Fin K → Fin M → ℂ) (k : Fin K)
    (nTilde : Fin M → ℂ) :
    mrcNoiseTerm σSq g d k nTilde = star ((Real.sqrt σSq : ℂ) • (g k + d k)) ⬝ᵥ nTilde := by
  rw [mrcNoiseTerm_def, hermInner_smul_right, hermInner_def, dotProduct, dotProduct]
  simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_ofReal_eq,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Conditional expectation of the squared desired-signal term in Eq. (5) over
$x \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$ and
$\tilde{\mathbf{n}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ equals
`instSignalPower p g d k` ($p_k \lVert \mathbf{g}_k + \mathbf{d}_k \rVert^4$). -/
theorem integral_norm_sq_mrcDesiredTerm {p : Fin K → ℝ} (g d : Fin K → Fin M → ℂ) {k : Fin K}
    (hpk : 0 ≤ p k) :
    ∫ ω : (Fin K → ℂ) × (Fin M → ℂ), ‖mrcDesiredTerm p g d k ω.1‖ ^ 2
        ∂((properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)) =
      instSignalPower p g d k := by
  simp_rw [mrcDesiredTerm_eq_star_dotProduct]
  have hint := ((hasAllLp_star_dotProduct_properComplexGaussian (0 : Fin K → ℂ)
    (desiredWeight p g d k) 1).norm.pow 2).comp_fst
    (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)
  rw [integral_prod _ hint.integrable]
  simp_rw [integral_const, probReal_univ, one_smul,
    integral_norm_sq_star_dotProduct_properComplexGaussian]
  rw [Finset.sum_eq_single k]
  · simp only [desiredWeight, Pi.single_eq_same, norm_star, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hpk,
      hermInner_self_eq_vecNormSq, Real.norm_of_nonneg (vecNormSq_nonneg _), instSignalPower_def]
  · intro i _ hik; simp [desiredWeight, Pi.single_eq_of_ne hik]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Conditional expectation of the squared multi-user interference term in Eq. (5) over
$x \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$ and
$\tilde{\mathbf{n}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ equals
`instInterferencePower p g d k`. -/
theorem integral_norm_sq_mrcInterferenceTerm {p : Fin K → ℝ} (g d : Fin K → Fin M → ℂ)
    (k : Fin K) (hp : ∀ i, 0 ≤ p i) :
    ∫ ω : (Fin K → ℂ) × (Fin M → ℂ), ‖mrcInterferenceTerm p g d k ω.1‖ ^ 2
        ∂((properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)) =
      instInterferencePower p g d k := by
  simp_rw [mrcInterferenceTerm_eq_star_dotProduct]
  have hint := ((hasAllLp_star_dotProduct_properComplexGaussian (0 : Fin K → ℂ)
    (interferenceWeight p g d k) 1).norm.pow 2).comp_fst
    (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)
  rw [integral_prod _ hint.integrable]
  simp_rw [integral_const, probReal_univ, one_smul,
    integral_norm_sq_star_dotProduct_properComplexGaussian]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hk0 : ‖interferenceWeight p g d k k‖ ^ 2 = 0 := by simp [interferenceWeight]
  rw [hk0, zero_add, instInterferencePower_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≠ k := Finset.ne_of_mem_erase hi
  simp only [interferenceWeight, hik, ↓reduceIte, norm_star, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hp i)]

/-- Conditional expectation of the squared receiver noise term in Eq. (5) over
$x \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$ and
$\tilde{\mathbf{n}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ equals
`instNoisePower σSq g d k` ($\sigma^2 \lVert \mathbf{g}_k + \mathbf{d}_k \rVert^2$). -/
theorem integral_norm_sq_mrcNoiseTerm {σSq : ℝ} (hσ : 0 ≤ σSq) (g d : Fin K → Fin M → ℂ)
    (k : Fin K) :
    ∫ ω : (Fin K → ℂ) × (Fin M → ℂ), ‖mrcNoiseTerm σSq g d k ω.2‖ ^ 2
        ∂((properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)) =
      instNoisePower σSq g d k := by
  simp_rw [mrcNoiseTerm_eq_star_dotProduct]
  have hint := ((hasAllLp_star_dotProduct_properComplexGaussian (0 : Fin M → ℂ)
    ((Real.sqrt σSq : ℂ) • (g k + d k)) 1).norm.pow 2).comp_snd
    (properComplexGaussianMeasure (0 : Fin K → ℂ) 1)
  rw [integral_prod _ hint.integrable]
  simp_rw [integral_norm_sq_star_dotProduct_properComplexGaussian, integral_const, probReal_univ,
    one_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hσ, ← Finset.mul_sum,
    instNoisePower_def, vecNormSq_apply]

/-- Orthogonality between `mrcDesiredTerm` and `mrcInterferenceTerm` under independent zero-mean
proper complex Gaussian information symbols. -/
theorem integral_star_mrcDesired_mul_interference (p : Fin K → ℝ) (g d : Fin K → Fin M → ℂ)
    (k : Fin K) :
    ∫ ω : (Fin K → ℂ) × (Fin M → ℂ),
        star (mrcDesiredTerm p g d k ω.1) * mrcInterferenceTerm p g d k ω.1
        ∂((properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)) = 0 := by
  simp_rw [mrcDesiredTerm_eq_star_dotProduct, mrcInterferenceTerm_eq_star_dotProduct]
  have hint := ((hasAllLp_star_dotProduct_properComplexGaussian (0 : Fin K → ℂ)
    (desiredWeight p g d k) 1).star.mul
    (hasAllLp_star_dotProduct_properComplexGaussian (0 : Fin K → ℂ)
      (interferenceWeight p g d k) 1)).comp_fst
    (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)
  rw [integral_prod _ hint.integrable]
  simp_rw [integral_const, probReal_univ, one_smul, integral_star_dotProduct_mul_dotProduct]
  rw [dotProduct, Finset.sum_eq_single k]
  · simp [interferenceWeight]
  · intro i _ hik; simp [desiredWeight, Pi.single_eq_of_ne hik]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Orthogonality between `mrcDesiredTerm` and `mrcNoiseTerm` under independent zero-mean
symbols and receiver noise. -/
theorem integral_star_mrcDesired_mul_noise (p : Fin K → ℝ) (σSq : ℝ)
    (g d : Fin K → Fin M → ℂ) (k : Fin K) :
    ∫ ω : (Fin K → ℂ) × (Fin M → ℂ),
        star (mrcDesiredTerm p g d k ω.1) * mrcNoiseTerm σSq g d k ω.2
        ∂((properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)) = 0 := by
  simp_rw [mrcDesiredTerm_eq_star_dotProduct, mrcNoiseTerm_eq_star_dotProduct]
  have hint := ((hasAllLp_star_dotProduct_properComplexGaussian (0 : Fin K → ℂ)
    (desiredWeight p g d k) 1).star.comp_fst (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)).mul
    ((hasAllLp_star_dotProduct_properComplexGaussian (0 : Fin M → ℂ)
      ((Real.sqrt σSq : ℂ) • (g k + d k)) 1).comp_snd
      (properComplexGaussianMeasure (0 : Fin K → ℂ) 1))
  rw [integral_prod _ hint.integrable]
  simp_rw [integral_const_mul]
  have hzero : ∫ nTilde : Fin M → ℂ,
      star ((Real.sqrt σSq : ℂ) • (g k + d k)) ⬝ᵥ nTilde
      ∂(properComplexGaussianMeasure (0 : Fin M → ℂ) 1) = 0 :=
    integral_eq_zero_of_neg_properComplexGaussian 1 fun z ↦ by simp
  simp_rw [hzero, mul_zero, integral_zero]

/-- Orthogonality between `mrcInterferenceTerm` and `mrcNoiseTerm` under independent zero-mean
symbols and receiver noise. -/
theorem integral_star_mrcInterference_mul_noise (p : Fin K → ℝ) (σSq : ℝ)
    (g d : Fin K → Fin M → ℂ) (k : Fin K) :
    ∫ ω : (Fin K → ℂ) × (Fin M → ℂ),
        star (mrcInterferenceTerm p g d k ω.1) * mrcNoiseTerm σSq g d k ω.2
        ∂((properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)) = 0 := by
  simp_rw [mrcInterferenceTerm_eq_star_dotProduct, mrcNoiseTerm_eq_star_dotProduct]
  have hint := ((hasAllLp_star_dotProduct_properComplexGaussian (0 : Fin K → ℂ)
    (interferenceWeight p g d k) 1).star.comp_fst
    (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)).mul
    ((hasAllLp_star_dotProduct_properComplexGaussian (0 : Fin M → ℂ)
      ((Real.sqrt σSq : ℂ) • (g k + d k)) 1).comp_snd
      (properComplexGaussianMeasure (0 : Fin K → ℂ) 1))
  rw [integral_prod _ hint.integrable]
  simp_rw [integral_const_mul]
  have hzero : ∫ nTilde : Fin M → ℂ,
      star ((Real.sqrt σSq : ℂ) • (g k + d k)) ⬝ᵥ nTilde
      ∂(properComplexGaussianMeasure (0 : Fin M → ℂ) 1) = 0 :=
    integral_eq_zero_of_neg_properComplexGaussian 1 fun z ↦ by simp
  simp_rw [hzero, mul_zero, integral_zero]

/-- **Derivation of Eq. (6) from Eq. (5)**:
For fixed channel realizations $\mathbf{g}_i, \mathbf{d}_i$, the ratio of conditional second
moments of desired signal, interference, and noise in Eq. (5) over i.i.d.
$\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$ and
$\tilde{\mathbf{n}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ equals `instSinr p σSq g d k`. -/
theorem mrcSinr_eq_instSinr {p : Fin K → ℝ} {σSq : ℝ} (hp : ∀ i, 0 ≤ p i) (hσ : 0 ≤ σSq)
    (g d : Fin K → Fin M → ℂ) (k : Fin K) :
    let μ := (properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)
    (∫ ω, ‖mrcDesiredTerm p g d k ω.1‖ ^ 2 ∂μ) /
        ((∫ ω, ‖mrcInterferenceTerm p g d k ω.1‖ ^ 2 ∂μ) +
          (∫ ω, ‖mrcNoiseTerm σSq g d k ω.2‖ ^ 2 ∂μ)) =
      instSinr p σSq g d k := by
  dsimp only
  rw [integral_norm_sq_mrcDesiredTerm g d (hp k),
    integral_norm_sq_mrcInterferenceTerm g d k hp,
    integral_norm_sq_mrcNoiseTerm hσ g d k, instSinr]

end SignalAndRateModel

/-! ### 3. Canonical Product Proper Complex Gaussian Channel Space and Exact Ergodic Rate -/

section ChannelProbabilitySpace

variable {M N K : ℕ}

/-- Sample space of NLoS channel realizations:
`(Htilde2, htilde)` for the cascaded user-RIS-BS links and `dtilde` for the direct links. -/
abbrev ChannelSample (M N K : ℕ) : Type :=
  ((Fin M × Fin N → ℂ) × (Fin K × Fin N → ℂ)) × (Fin K × Fin M → ℂ)

/-- Law of the i.i.d. $\mathcal{CN}(0, 1)$ NLoS RIS-to-BS matrix entries
$\tilde{\mathbf{H}}_2 \in \mathbb{C}^{M \times N}$ (Section II, line 124). -/
def risBsNlosMeasure (M N : ℕ) : Measure (Fin M × Fin N → ℂ) :=
  properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1

theorem risBsNlosMeasure_def (M N : ℕ) :
    risBsNlosMeasure M N = properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1 := by rfl

/-- `risBsNlosMeasure M N` equals the product of i.i.d. $\mathcal{CN}(0, 1)$ marginals. -/
theorem risBsNlosMeasure_eq_pi (M N : ℕ) :
    risBsNlosMeasure M N =
      Measure.pi (fun _ : Fin M × Fin N ↦ ProbabilityTheory.stdComplexGaussianMeasure) := by
  rw [risBsNlosMeasure_def, ProbabilityTheory.properComplexGaussianMeasure_zero_one_eq_pi]

/-- Law of the i.i.d. $\mathcal{CN}(0, 1)$ NLoS user-to-RIS vector entries
$\tilde{\mathbf{h}}_1, \dots, \tilde{\mathbf{h}}_K \in \mathbb{C}^N$ (Section II, line 124). -/
def userRisNlosMeasure (K N : ℕ) : Measure (Fin K × Fin N → ℂ) :=
  properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1

theorem userRisNlosMeasure_def (K N : ℕ) :
    userRisNlosMeasure K N = properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1 := by rfl

/-- `userRisNlosMeasure K N` equals the product of i.i.d. $\mathcal{CN}(0, 1)$ marginals. -/
theorem userRisNlosMeasure_eq_pi (K N : ℕ) :
    userRisNlosMeasure K N =
      Measure.pi (fun _ : Fin K × Fin N ↦ ProbabilityTheory.stdComplexGaussianMeasure) := by
  rw [userRisNlosMeasure_def, ProbabilityTheory.properComplexGaussianMeasure_zero_one_eq_pi]

/-- Law of the i.i.d. $\mathcal{CN}(0, 1)$ NLoS direct-link vector entries
$\tilde{\mathbf{d}}_1, \dots, \tilde{\mathbf{d}}_K \in \mathbb{C}^M$ (Section II, line 139). -/
def directNlosMeasure (K M : ℕ) : Measure (Fin K × Fin M → ℂ) :=
  properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1

theorem directNlosMeasure_def (K M : ℕ) :
    directNlosMeasure K M = properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1 := by rfl

/-- `directNlosMeasure K M` equals the product of i.i.d. $\mathcal{CN}(0, 1)$ marginals. -/
theorem directNlosMeasure_eq_pi (K M : ℕ) :
    directNlosMeasure K M =
      Measure.pi (fun _ : Fin K × Fin M ↦ ProbabilityTheory.stdComplexGaussianMeasure) := by
  rw [directNlosMeasure_def, ProbabilityTheory.properComplexGaussianMeasure_zero_one_eq_pi]

/-- Joint law of the independent NLoS cascaded-channel components
$(\tilde{\mathbf{H}}_2, \tilde{\mathbf{h}})$. -/
def cascadedNlosMeasure (M N K : ℕ) : Measure ((Fin M × Fin N → ℂ) × (Fin K × Fin N → ℂ)) :=
  (risBsNlosMeasure M N).prod (userRisNlosMeasure K N)

theorem cascadedNlosMeasure_def (M N K : ℕ) :
    cascadedNlosMeasure M N K = (risBsNlosMeasure M N).prod (userRisNlosMeasure K N) := by rfl

/-- Joint probability measure of all mutually independent NLoS channel components
$(\tilde{\mathbf{H}}_2, \tilde{\mathbf{h}}, \tilde{\mathbf{d}})$ on `ChannelSample M N K`. -/
def channelMeasure (M N K : ℕ) : Measure (ChannelSample M N K) :=
  (cascadedNlosMeasure M N K).prod (directNlosMeasure K M)

theorem channelMeasure_def (M N K : ℕ) :
    channelMeasure M N K = (cascadedNlosMeasure M N K).prod (directNlosMeasure K M) := by rfl

instance instIsProbabilityMeasureRisBsNlosMeasure (M N : ℕ) :
    IsProbabilityMeasure (risBsNlosMeasure M N) := by rw [risBsNlosMeasure_def]; infer_instance

instance instIsProbabilityMeasureUserRisNlosMeasure (K N : ℕ) :
    IsProbabilityMeasure (userRisNlosMeasure K N) := by rw [userRisNlosMeasure_def]; infer_instance

instance instIsProbabilityMeasureDirectNlosMeasure (K M : ℕ) :
    IsProbabilityMeasure (directNlosMeasure K M) := by rw [directNlosMeasure_def]; infer_instance

instance instIsProbabilityMeasureCascadedNlosMeasure (M N K : ℕ) :
    IsProbabilityMeasure (cascadedNlosMeasure M N K) := by
  rw [cascadedNlosMeasure_def]; infer_instance

instance instIsProbabilityMeasureChannelMeasure (M N K : ℕ) :
    IsProbabilityMeasure (channelMeasure M N K) := by rw [channelMeasure_def]; infer_instance

instance instIsGaussianRisBsNlosMeasure (M N : ℕ) :
    IsGaussian (risBsNlosMeasure M N) := by rw [risBsNlosMeasure_def]; infer_instance

instance instIsGaussianUserRisNlosMeasure (K N : ℕ) :
    IsGaussian (userRisNlosMeasure K N) := by rw [userRisNlosMeasure_def]; infer_instance

instance instIsGaussianDirectNlosMeasure (K M : ℕ) :
    IsGaussian (directNlosMeasure K M) := by rw [directNlosMeasure_def]; infer_instance

instance instIsGaussianCascadedNlosMeasure (M N K : ℕ) :
    IsGaussian (cascadedNlosMeasure M N K) := by rw [cascadedNlosMeasure_def]; infer_instance

instance instIsGaussianChannelMeasure (M N K : ℕ) :
    IsGaussian (channelMeasure M N K) := by rw [channelMeasure_def]; infer_instance

/-- Cascaded channel vector realization $\mathbf{g}_k(\omega_1) \in \mathbb{C}^M$ on a cascaded NLoS
sample $\omega_1 = (\tilde{\mathbf{H}}_2, \tilde{\mathbf{h}})$. -/
def sampleCascadedVec (β δ : ℝ) (α ε : Fin K → ℝ) (Hbar2 : Matrix (Fin M) (Fin N) ℂ)
    (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (ω₁ : (Fin M × Fin N → ℂ) × (Fin K × Fin N → ℂ)) (k : Fin K) : Fin M → ℂ :=
  cascadedChannelVec (risBsChannel β δ Hbar2 (Matrix.of fun m n ↦ ω₁.1 (m, n))) Φ
    (userRisChannel (α k) (ε k) (hbar k) (fun n ↦ ω₁.2 (k, n)))

theorem sampleCascadedVec_def (β δ : ℝ) (α ε : Fin K → ℝ) (Hbar2 : Matrix (Fin M) (Fin N) ℂ)
    (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (ω₁ : (Fin M × Fin N → ℂ) × (Fin K × Fin N → ℂ)) (k : Fin K) :
    sampleCascadedVec β δ α ε Hbar2 hbar Φ ω₁ k =
      cascadedChannelVec (risBsChannel β δ Hbar2 (Matrix.of fun m n ↦ ω₁.1 (m, n))) Φ
        (userRisChannel (α k) (ε k) (hbar k) (fun n ↦ ω₁.2 (k, n))) := by rfl

/-- Direct-link channel vector realization $\mathbf{d}_k(\omega_2) \in \mathbb{C}^M$ on a
direct-link NLoS sample $\omega_2 = \tilde{\mathbf{d}}$. -/
def sampleDirectVec (γ : Fin K → ℝ) (ω₂ : Fin K × Fin M → ℂ) (k : Fin K) : Fin M → ℂ :=
  directChannelVec (γ k) (fun m ↦ ω₂ (k, m))

theorem sampleDirectVec_def (γ : Fin K → ℝ) (ω₂ : Fin K × Fin M → ℂ) (k : Fin K) :
    sampleDirectVec γ ω₂ k = directChannelVec (γ k) (fun m ↦ ω₂ (k, m)) := by rfl

/-- Overall user-$k$ combined channel realization
$\mathbf{g}_k(\omega.1) + \mathbf{d}_k(\omega.2) \in \mathbb{C}^M$ on `ω : ChannelSample M N K`. -/
def sampleTotalVec (β δ : ℝ) (α ε γ : Fin K → ℝ) (Hbar2 : Matrix (Fin M) (Fin N) ℂ)
    (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (ω : ChannelSample M N K) (k : Fin K) : Fin M → ℂ :=
  sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 k + sampleDirectVec γ ω.2 k

theorem sampleTotalVec_def (β δ : ℝ) (α ε γ : Fin K → ℝ) (Hbar2 : Matrix (Fin M) (Fin N) ℂ)
    (hbar : Fin K → Fin N → ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (ω : ChannelSample M N K) (k : Fin K) :
    sampleTotalVec β δ α ε γ Hbar2 hbar Φ ω k =
      sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1 k + sampleDirectVec γ ω.2 k := by rfl

/-- Exact uplink ergodic data rate $R_k = \mathbb{E}\{\log_2(1 + \mathrm{SINR}_k)\}$ of user $k$
(Section II, line 155). -/
def exactErgodicRate (β δ σSq : ℝ) (α ε γ p : Fin K → ℝ)
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : ℝ :=
  ∫ ω : ChannelSample M N K,
    Real.logb 2
      (1 + instSinr p σSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1)
        (sampleDirectVec γ ω.2) k) ∂(channelMeasure M N K)

theorem exactErgodicRate_def (β δ σSq : ℝ) (α ε γ p : Fin K → ℝ)
    (Hbar2 : Matrix (Fin M) (Fin N) ℂ) (hbar : Fin K → Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    exactErgodicRate β δ σSq α ε γ p Hbar2 hbar Φ k =
      ∫ ω : ChannelSample M N K,
        Real.logb 2
          (1 + instSinr p σSq (sampleCascadedVec β δ α ε Hbar2 hbar Φ ω.1)
            (sampleDirectVec γ ω.2) k) ∂(channelMeasure M N K) := by rfl

end ChannelProbabilitySpace

end Papers.arxiv_2012_07030
