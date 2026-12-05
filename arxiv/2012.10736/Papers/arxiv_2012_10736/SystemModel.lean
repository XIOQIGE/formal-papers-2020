module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongliang Zhang, Boya Di, Zhu Han, H.
   Vincent Poor, Lingyang Song, "Reconfigurable Intelligent Surface assisted Multi-user
   Communications: How Many Reflective Elements Do We Need?", arXiv:2012.10736 (v1),
   https://arxiv.org/abs/2012.10736. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-!
# RIS-Assisted Multi-User Downlink MISO System Model and Zero-Forcing Precoding

Formalizes the system model, channel gain decomposition, zero-forcing (ZF) precoding SNR
simplification, and dirty-paper coding (DPC) capacity expressions for a reconfigurable intelligent
surface (RIS) assisted downlink multi-user MISO system (`arXiv:2012.10736v1`).

## Main declarations
- `risReflectionCoeff`: Reflection factor $\Gamma_n = \Gamma e^{-j\theta_n}$ of an RIS element.
- `elementChannelGain`: Single-element channel power gain $\beta_n^k$ in 3D RIS coordinates.
- `risChannelMatrix`: Effective downlink channel matrix $\mathbf{G} = \mathbf{B}^{1/2}\mathbf{H}^T$.
- `zfPrecoderUnnorm`, `zfPrecoderCol`, `zfUserSnr`, `zfUserRate`: ZF precoding matrix
  $\mathbf{V} = \mathbf{G}^H(\mathbf{G}\mathbf{G}^H)^{-1}$, normalized beamforming vectors
  $\mathbf{w}_k$, per-user SNR $\gamma_k$, and expected rate $r_k$.
- `dpcSystemCapacity`, `asymptoticChannelGainLimit`, `asymptoticCapacityLimit`: DPC sum capacity
  $C$ and infinite-RIS capacity ceiling $\tilde{C}$.
- `rateToCapacityRatio`, `rateToCapacityRatioLowerBound`: Ratio $\epsilon = R/\tilde{C}$ and its
  closed-form lower bound $\hat{\epsilon}$.
- `proposition_zf_user_rate`: Rewrites $r_k$ in terms of $[(\mathbf{G}\mathbf{G}^H)^{-1}]_{k,k}$.

## Source correspondence
- Section II, Eqs. (1)–(7): `risReflectionCoeff`, `risChannelMatrix`,
  `zfPrecoderUnnorm`, `zfPrecoderCol`, `zfUserSnr`, `zfUserRate`.
- Section III, Eqs. (8), (10): `dpcSystemCapacity`, `asymptoticCapacityLimit`.
- Section IV & Appendix C, Proposition `\ref{Sinr}`
  and Eqs. (11)–(12), (17), (30)–(33): `proposition_zf_user_rate`, `rateToCapacityRatio`,
  `rateToCapacityRatioLowerBound`.

## Formalization Notes
- In Section II.B (line 115), $\beta_n^k$ is written as the free-space path-loss ratio
  $\frac{64\pi^3}{Aab\lambda^2}\frac{(l_n d_n^k)^2}{\cos^3(\alpha_n^k)}$, whereas in Appendix B
  Eq. (27) (line 379) and all capacity/rate formulas (Eqs. (9), (10), (17), (20), (23)),
  $\beta_n^k$ and $\bar{\beta}^k$ denote its reciprocal (channel power gain). Both are defined
  explicitly and related by `elementPathLossRatio_mul_elementChannelGain_eq_one`.
-/

namespace Papers.arxiv_2012_10736

open MeasureTheory
open scoped Matrix ComplexConjugate

public section

/-- Reflection coefficient $\Gamma_n = \Gamma e^{-j\theta_n}$ of an RIS element with reflection
amplitude $\Gamma \in \mathbb{R}$ and phase shift $\theta_n \in \mathbb{R}$. -/
noncomputable def risReflectionCoeff (Γ θ : ℝ) : ℂ :=
  (Γ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))

/-- Definitional unfolding of `risReflectionCoeff`. -/
theorem risReflectionCoeff_def (Γ θ : ℝ) :
    risReflectionCoeff Γ θ = (Γ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
  rw [risReflectionCoeff]

/-- For `0 ≤ Γ`, the modulus of `risReflectionCoeff Γ θ` equals `Γ`. -/
@[simp]
theorem norm_risReflectionCoeff {Γ : ℝ} (hΓ : 0 ≤ Γ) (θ : ℝ) :
    ‖risReflectionCoeff Γ θ‖ = Γ := by
  rw [risReflectionCoeff_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΓ]
  have hexp :
      Complex.exp (-((θ : ℂ) * Complex.I)) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring_nf
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Product of `risReflectionCoeff Γ θ` with its complex conjugate equals `Γ ^ 2`. -/
theorem risReflectionCoeff_mul_star (Γ θ : ℝ) :
    risReflectionCoeff Γ θ * star (risReflectionCoeff Γ θ) = ((Γ ^ 2 : ℝ) : ℂ) := by
  have hnormSq : Complex.normSq (risReflectionCoeff Γ θ) = Γ ^ 2 := by
    by_cases hΓ : 0 ≤ Γ
    · rw [← Complex.sq_norm, norm_risReflectionCoeff hΓ]
    · push Not at hΓ
      have hneg : 0 ≤ -Γ := by linarith
      have heq : risReflectionCoeff Γ θ = -risReflectionCoeff (-Γ) θ := by
        simp [risReflectionCoeff_def]
      rw [← Complex.sq_norm, heq, norm_neg, norm_risReflectionCoeff hneg]
      ring
  have hmul : risReflectionCoeff Γ θ * star (risReflectionCoeff Γ θ) =
      (Complex.normSq (risReflectionCoeff Γ θ) : ℂ) := by
    exact Complex.mul_conj _
  rw [hmul, hnormSq]

/-- Squared Euclidean distance $l_n^2 = (x + x_0)^2 + y^2 + z_0^2$ from the base station at
$(-x_0, 0, z_0)$ to an RIS element at $(x, y, 0)$. -/
def bsToElementDistSq (x₀ z₀ x y : ℝ) : ℝ :=
  (x + x₀) ^ 2 + y ^ 2 + z₀ ^ 2

/-- Definitional unfolding of `bsToElementDistSq`. -/
theorem bsToElementDistSq_def (x₀ z₀ x y : ℝ) :
    bsToElementDistSq x₀ z₀ x y = (x + x₀) ^ 2 + y ^ 2 + z₀ ^ 2 := by
  rw [bsToElementDistSq]

/-- `bsToElementDistSq` is always nonnegative. -/
theorem bsToElementDistSq_nonneg (x₀ z₀ x y : ℝ) : 0 ≤ bsToElementDistSq x₀ z₀ x y := by
  rw [bsToElementDistSq_def]
  positivity

/-- When `0 < z₀`, `bsToElementDistSq` is strictly positive. -/
theorem bsToElementDistSq_pos (x₀ : ℝ) {z₀ : ℝ} (hz₀ : 0 < z₀) (x y : ℝ) :
    0 < bsToElementDistSq x₀ z₀ x y := by
  rw [bsToElementDistSq_def]
  positivity

/-- Squared Euclidean distance $(d_n^k)^2 = (x - x_0)^2 + y^2 + z_k^2$ from an RIS element at
$(x, y, 0)$ to user $k$ at $(x_0, 0, z_k)$. -/
def elementToUserDistSq (x₀ zₖ x y : ℝ) : ℝ :=
  (x - x₀) ^ 2 + y ^ 2 + zₖ ^ 2

/-- Definitional unfolding of `elementToUserDistSq`. -/
theorem elementToUserDistSq_def (x₀ zₖ x y : ℝ) :
    elementToUserDistSq x₀ zₖ x y = (x - x₀) ^ 2 + y ^ 2 + zₖ ^ 2 := by
  rw [elementToUserDistSq]

/-- `elementToUserDistSq` is always nonnegative. -/
theorem elementToUserDistSq_nonneg (x₀ zₖ x y : ℝ) : 0 ≤ elementToUserDistSq x₀ zₖ x y := by
  rw [elementToUserDistSq_def]
  positivity

/-- When `0 < zₖ`, `elementToUserDistSq` is strictly positive. -/
theorem elementToUserDistSq_pos (x₀ : ℝ) {zₖ : ℝ} (hzₖ : 0 < zₖ) (x y : ℝ) :
    0 < elementToUserDistSq x₀ zₖ x y := by
  rw [elementToUserDistSq_def]
  positivity

/-- Single-element channel power gain
$\beta_n^k = \frac{A a b z_0^3 \lambda^2}
{64\pi^3 ((x - x_0)^2 + y^2 + z_k^2)((x + x_0)^2 + y^2 + z_0^2)^{5/2}}$
from Appendix B Eq. (27). -/
noncomputable def elementChannelGain (A a b z₀ lam x₀ zₖ x y : ℝ) : ℝ :=
  A * a * b * z₀ ^ 3 * lam ^ 2 /
    (64 * Real.pi ^ 3 * elementToUserDistSq x₀ zₖ x y *
      (bsToElementDistSq x₀ z₀ x y) ^ ((5 : ℝ) / 2))

/-- Definitional unfolding of `elementChannelGain`. -/
theorem elementChannelGain_def (A a b z₀ lam x₀ zₖ x y : ℝ) :
    elementChannelGain A a b z₀ lam x₀ zₖ x y =
      A * a * b * z₀ ^ 3 * lam ^ 2 /
        (64 * Real.pi ^ 3 * elementToUserDistSq x₀ zₖ x y *
          (bsToElementDistSq x₀ z₀ x y) ^ ((5 : ℝ) / 2)) := by
  rw [elementChannelGain]

/-- `elementChannelGain` is nonnegative when `A, a, b, z₀ ≥ 0`. -/
theorem elementChannelGain_nonneg {A a b z₀ : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz₀ : 0 ≤ z₀) (lam x₀ zₖ x y : ℝ) :
    0 ≤ elementChannelGain A a b z₀ lam x₀ zₖ x y := by
  rw [elementChannelGain_def]
  have hnum : 0 ≤ A * a * b * z₀ ^ 3 * lam ^ 2 := by positivity
  have hden : 0 ≤ 64 * Real.pi ^ 3 * elementToUserDistSq x₀ zₖ x y *
      (bsToElementDistSq x₀ z₀ x y) ^ ((5 : ℝ) / 2) := by
    have h1 := elementToUserDistSq_nonneg x₀ zₖ x y
    have h2 := Real.rpow_nonneg (bsToElementDistSq_nonneg x₀ z₀ x y) ((5 : ℝ) / 2)
    positivity
  exact div_nonneg hnum hden

/-- Free-space path-loss ratio
$\frac{64\pi^3}{Aab\lambda^2}\frac{(l_n d_n^k)^2}{\cos^3(\alpha_n^k)}$
written in Section II.B (line 115). -/
noncomputable def elementPathLossRatio (A a b lam l d cosα : ℝ) : ℝ :=
  64 * Real.pi ^ 3 * (l * d) ^ 2 / (A * a * b * lam ^ 2 * cosα ^ 3)

/-- Definitional unfolding of `elementPathLossRatio`. -/
theorem elementPathLossRatio_def (A a b lam l d cosα : ℝ) :
    elementPathLossRatio A a b lam l d cosα =
      64 * Real.pi ^ 3 * (l * d) ^ 2 / (A * a * b * lam ^ 2 * cosα ^ 3) := by
  rw [elementPathLossRatio]

/-- Under $l^2 = (x+x_0)^2 + y^2 + z_0^2$, $d^2 = (x-x_0)^2 + y^2 + z_k^2$, and
$\cos\alpha = z_0/l$, the path-loss ratio of line 115 is the exact reciprocal of
`elementChannelGain` (Eq. (27)). -/
theorem elementPathLossRatio_mul_elementChannelGain_eq_one
    {A a b z₀ lam x₀ zₖ x y l d : ℝ}
    (hA : A ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hz₀ : 0 < z₀) (hlam : lam ≠ 0) (hzₖ : 0 < zₖ)
    (hl_pos : 0 < l)
    (hl : l ^ 2 = bsToElementDistSq x₀ z₀ x y)
    (hd : d ^ 2 = elementToUserDistSq x₀ zₖ x y) :
    elementPathLossRatio A a b lam l d (z₀ / l) *
      elementChannelGain A a b z₀ lam x₀ zₖ x y = 1 := by
  rw [elementPathLossRatio_def, elementChannelGain_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd_pos : 0 < elementToUserDistSq x₀ zₖ x y := elementToUserDistSq_pos x₀ hzₖ x y
  have hl_sq_pos : 0 < bsToElementDistSq x₀ z₀ x y := bsToElementDistSq_pos x₀ hz₀ x y
  have hpow5 : (bsToElementDistSq x₀ z₀ x y) ^ ((5 : ℝ) / 2) = l ^ 5 := by
    rw [← hl]
    have hsq : (l ^ (2 : ℕ) : ℝ) = l ^ (2 : ℝ) := (Real.rpow_natCast l 2).symm
    rw [hsq, ← Real.rpow_mul hl_pos.le 2 ((5 : ℝ) / 2)]
    norm_num
  rw [hpow5, ← hd]
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0] at hd
    norm_num at hd
    linarith
  field_simp [hA, ha, hb, hz₀.ne', hlam, hl_pos.ne', hd_ne, hpi]

/-- Downlink RIS-assisted channel matrix $\mathbf{G} \in \mathbb{C}^{K \times M}$ constructed from
user channel gains $\bar{\beta}^k$ and normalized fading matrix
$\mathbf{H} \in \mathbb{C}^{M \times K}$ via $g^{km} = (\bar{\beta}^k)^{1/2} H_{m,k}$. -/
noncomputable def risChannelMatrix {K M : ℕ} (βbar : Fin K → ℝ)
    (H : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin K) (Fin M) ℂ :=
  Matrix.of fun k m ↦ ((Real.sqrt (βbar k) : ℝ) : ℂ) * H m k

/-- Definitional unfolding of `risChannelMatrix`. -/
theorem risChannelMatrix_def {K M : ℕ} (βbar : Fin K → ℝ) (H : Matrix (Fin M) (Fin K) ℂ) :
    risChannelMatrix βbar H =
      Matrix.of fun k m ↦ ((Real.sqrt (βbar k) : ℝ) : ℂ) * H m k := by
  rw [risChannelMatrix]

/-- Entrywise evaluation of `risChannelMatrix`. -/
@[simp]
theorem risChannelMatrix_apply {K M : ℕ} (βbar : Fin K → ℝ) (H : Matrix (Fin M) (Fin K) ℂ)
    (k : Fin K) (m : Fin M) :
    risChannelMatrix βbar H k m = ((Real.sqrt (βbar k) : ℝ) : ℂ) * H m k := by
  rw [risChannelMatrix_def, Matrix.of_apply]

/-- Diagonal entries of $\mathbf{G}\mathbf{G}^H$ for
$\mathbf{G} = \mathrm{risChannelMatrix}\;\bar{\beta}\;\mathbf{H}$ when $0 \le \bar{\beta}^k$. -/
theorem risChannelMatrix_mul_conjTranspose_apply {K M : ℕ} {βbar : Fin K → ℝ}
    (hβ : ∀ k, 0 ≤ βbar k) (H : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    (risChannelMatrix βbar H * (risChannelMatrix βbar H)ᴴ) k k =
      ((βbar k : ℝ) : ℂ) * (Hᴴ * H) k k := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, risChannelMatrix_apply, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (βbar k) : ℝ) : ℂ) * ((Real.sqrt (βbar k) : ℝ) : ℂ) =
      ((βbar k : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hβ k)
  calc
    ∑ m : Fin M,
        (((Real.sqrt (βbar k) : ℝ) : ℂ) * H m k) *
          (star (H m k) * ((Real.sqrt (βbar k) : ℝ) : ℂ))
      = ∑ m : Fin M,
          (((Real.sqrt (βbar k) : ℝ) : ℂ) * ((Real.sqrt (βbar k) : ℝ) : ℂ)) *
            (star (H m k) * H m k) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
    _ = ((βbar k : ℝ) : ℂ) * ∑ m : Fin M, star (H m k) * H m k := by
        rw [hsq, ← Finset.mul_sum]

/-- Full matrix identity
$\mathbf{G}\mathbf{G}^H = \mathbf{B}^{1/2}(\mathbf{H}^H\mathbf{H})^T\mathbf{B}^{1/2}$. -/
theorem risChannelMatrix_mul_conjTranspose {K M : ℕ} (βbar : Fin K → ℝ)
    (H : Matrix (Fin M) (Fin K) ℂ) :
    risChannelMatrix βbar H * (risChannelMatrix βbar H)ᴴ =
      Matrix.diagonal (fun k ↦ ((Real.sqrt (βbar k) : ℝ) : ℂ)) *
        (Hᴴ * H).transpose *
        Matrix.diagonal (fun k ↦ ((Real.sqrt (βbar k) : ℝ) : ℂ)) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, risChannelMatrix_apply,
    Matrix.transpose_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Unnormalized zero-forcing precoding matrix
$\mathbf{V} = \mathbf{G}^H(\mathbf{G}\mathbf{G}^H)^{-1}$ (Eq. (5)). -/
noncomputable def zfPrecoderUnnorm {K M : ℕ} (G : Matrix (Fin K) (Fin M) ℂ) :
    Matrix (Fin M) (Fin K) ℂ :=
  Gᴴ * (G * Gᴴ)⁻¹

/-- Definitional unfolding of `zfPrecoderUnnorm`. -/
theorem zfPrecoderUnnorm_def {K M : ℕ} (G : Matrix (Fin K) (Fin M) ℂ) :
    zfPrecoderUnnorm G = Gᴴ * (G * Gᴴ)⁻¹ := by
  rw [zfPrecoderUnnorm]

/-- Squared Euclidean/Frobenius norm $\|\mathbf{v}_k\|_F^2 = \sum_m |V_{m,k}|^2$ of the $k$-th
column of $\mathbf{V} = \mathrm{zfPrecoderUnnorm}\;\mathbf{G}$. -/
noncomputable def zfColumnNormSq {K M : ℕ} (G : Matrix (Fin K) (Fin M) ℂ) (k : Fin K) : ℝ :=
  ∑ m : Fin M, ‖zfPrecoderUnnorm G m k‖ ^ 2

/-- Definitional unfolding of `zfColumnNormSq`. -/
theorem zfColumnNormSq_def {K M : ℕ} (G : Matrix (Fin K) (Fin M) ℂ) (k : Fin K) :
    zfColumnNormSq G k = ∑ m : Fin M, ‖zfPrecoderUnnorm G m k‖ ^ 2 := by
  rw [zfColumnNormSq]

/-- `zfColumnNormSq` is always nonnegative. -/
theorem zfColumnNormSq_nonneg {K M : ℕ} (G : Matrix (Fin K) (Fin M) ℂ) (k : Fin K) :
    0 ≤ zfColumnNormSq G k := by
  rw [zfColumnNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Normalized zero-forcing beamforming vector $\mathbf{w}_k = \mathbf{v}_k / \|\mathbf{v}_k\|_F$
for user $k$ (Eq. (4)). -/
noncomputable def zfPrecoderCol {K M : ℕ} (G : Matrix (Fin K) (Fin M) ℂ) (k : Fin K) (m : Fin M) :
    ℂ :=
  zfPrecoderUnnorm G m k / (Real.sqrt (zfColumnNormSq G k) : ℂ)

/-- Definitional unfolding of `zfPrecoderCol`. -/
theorem zfPrecoderCol_def {K M : ℕ} (G : Matrix (Fin K) (Fin M) ℂ) (k : Fin K) (m : Fin M) :
    zfPrecoderCol G k m = zfPrecoderUnnorm G m k / (Real.sqrt (zfColumnNormSq G k) : ℂ) := by
  rw [zfPrecoderCol]

/-- Entrywise evaluation of `zfPrecoderCol`. -/
@[simp]
theorem zfPrecoderCol_apply {K M : ℕ} (G : Matrix (Fin K) (Fin M) ℂ) (k : Fin K) (m : Fin M) :
    zfPrecoderCol G k m = zfPrecoderUnnorm G m k / (Real.sqrt (zfColumnNormSq G k) : ℂ) :=
  zfPrecoderCol_def G k m

/-- Zero-forcing received SNR $\gamma_k = \frac{P\Lambda_k}{K\sigma^2}|\mathbf{g}_k \mathbf{w}_k|^2$
for user $k$ (Eq. (6)). -/
noncomputable def zfUserSnr {K M : ℕ} (P σSq : ℝ) (Λ : Fin K → ℝ)
    (G : Matrix (Fin K) (Fin M) ℂ) (k : Fin K) : ℝ :=
  (P * Λ k / ((K : ℝ) * σSq)) * ‖∑ m : Fin M, G k m * zfPrecoderCol G k m‖ ^ 2

/-- Definitional unfolding of `zfUserSnr`. -/
theorem zfUserSnr_def {K M : ℕ} (P σSq : ℝ) (Λ : Fin K → ℝ)
    (G : Matrix (Fin K) (Fin M) ℂ) (k : Fin K) :
    zfUserSnr P σSq Λ G k =
      (P * Λ k / ((K : ℝ) * σSq)) * ‖∑ m : Fin M, G k m * zfPrecoderCol G k m‖ ^ 2 := by
  rw [zfUserSnr]

/-- Expected zero-forcing data rate $r_k = \mathbb{E}[\log_2(1 + \gamma_k)]$ for user $k$
(Eq. (7)). -/
noncomputable def zfUserRate {Ω : Type*} [MeasurableSpace Ω] {K M : ℕ} (μ : Measure Ω)
    (P σSq : ℝ) (Λ : Fin K → ℝ) (G : Ω → Matrix (Fin K) (Fin M) ℂ) (k : Fin K) : ℝ :=
  ∫ ω, Real.logb 2 (1 + zfUserSnr P σSq Λ (G ω) k) ∂μ

/-- Definitional unfolding of `zfUserRate`. -/
theorem zfUserRate_def {Ω : Type*} [MeasurableSpace Ω] {K M : ℕ} (μ : Measure Ω)
    (P σSq : ℝ) (Λ : Fin K → ℝ) (G : Ω → Matrix (Fin K) (Fin M) ℂ) (k : Fin K) :
    zfUserRate μ P σSq Λ G k = ∫ ω, Real.logb 2 (1 + zfUserSnr P σSq Λ (G ω) k) ∂μ := by
  rw [zfUserRate]

/-- Dirty-paper coding (DPC) system sum capacity
$C = \mathbb{E}\left[\sum_k \log_2\left(1 + \frac{P\Lambda_k}{K\sigma^2}
[\mathbf{G}\mathbf{G}^H]_{k,k}\right)\right]$ (Eq. (8)). -/
noncomputable def dpcSystemCapacity {Ω : Type*} [MeasurableSpace Ω] {K M : ℕ} (μ : Measure Ω)
    (P σSq : ℝ) (Λ : Fin K → ℝ) (G : Ω → Matrix (Fin K) (Fin M) ℂ) : ℝ :=
  ∫ ω, ∑ k : Fin K,
    Real.logb 2 (1 + (P * Λ k / ((K : ℝ) * σSq)) * ((G ω * (G ω)ᴴ) k k).re) ∂μ

/-- Definitional unfolding of `dpcSystemCapacity`. -/
theorem dpcSystemCapacity_def {Ω : Type*} [MeasurableSpace Ω] {K M : ℕ} (μ : Measure Ω)
    (P σSq : ℝ) (Λ : Fin K → ℝ) (G : Ω → Matrix (Fin K) (Fin M) ℂ) :
    dpcSystemCapacity μ P σSq Λ G =
      ∫ ω, ∑ k : Fin K,
        Real.logb 2 (1 + (P * Λ k / ((K : ℝ) * σSq)) * ((G ω * (G ω)ᴴ) k k).re) ∂μ := by
  rw [dpcSystemCapacity]

/-- Exact asymptotic scaled channel gain limit
$\beta_\infty^k = \frac{A z_0^3 \lambda^2}{5\pi^2(z_0 + z_k)^5}$
as $N \to \infty$ (Proposition `\ref{pro_channel}`, corrected radial integral factor). -/
noncomputable def asymptoticChannelGainLimit (A z₀ zₖ lam : ℝ) : ℝ :=
  A * z₀ ^ 3 * lam ^ 2 / (5 * Real.pi ^ 2 * (z₀ + zₖ) ^ 5)

/-- Definitional unfolding of `asymptoticChannelGainLimit`. -/
theorem asymptoticChannelGainLimit_def (A z₀ zₖ lam : ℝ) :
    asymptoticChannelGainLimit A z₀ zₖ lam =
      A * z₀ ^ 3 * lam ^ 2 / (5 * Real.pi ^ 2 * (z₀ + zₖ) ^ 5) := by
  rw [asymptoticChannelGainLimit]

/-- `asymptoticChannelGainLimit` is nonnegative when `0 ≤ A`, `0 ≤ z₀`, and `0 ≤ z₀ + zₖ`. -/
theorem asymptoticChannelGainLimit_nonneg {A z₀ zₖ : ℝ} (hA : 0 ≤ A) (hz₀ : 0 ≤ z₀)
    (hsum : 0 ≤ z₀ + zₖ) (lam : ℝ) :
    0 ≤ asymptoticChannelGainLimit A z₀ zₖ lam := by
  rw [asymptoticChannelGainLimit_def]
  positivity

/-- `asymptoticChannelGainLimit` is strictly positive when `0 < A`, `0 < z₀`, `lam ≠ 0`, and
`0 < z₀ + zₖ`. -/
theorem asymptoticChannelGainLimit_pos {A z₀ zₖ lam : ℝ} (hA : 0 < A) (hz₀ : 0 < z₀)
    (hsum : 0 < z₀ + zₖ) (hlam : lam ≠ 0) :
    0 < asymptoticChannelGainLimit A z₀ zₖ lam := by
  rw [asymptoticChannelGainLimit_def]
  have hlam_sq : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  positivity

/-- Infinite-RIS asymptotic capacity ceiling
$\tilde{C} = \sum_k \log_2\left(1 + \frac{P\Lambda_k\Gamma^2 M}{K\sigma^2} \beta_\infty^k\right)$
(Proposition `\ref{systembound}`, Eq. (10)). -/
noncomputable def asymptoticCapacityLimit {K : ℕ} (P σSq Γ : ℝ) (M : ℕ)
    (Λ : Fin K → ℝ) (βinf : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Real.logb 2 (1 + (P * Λ k * Γ ^ 2 * (M : ℝ) / ((K : ℝ) * σSq)) * βinf k)

/-- Definitional unfolding of `asymptoticCapacityLimit`. -/
theorem asymptoticCapacityLimit_def {K : ℕ} (P σSq Γ : ℝ) (M : ℕ)
    (Λ : Fin K → ℝ) (βinf : Fin K → ℝ) :
    asymptoticCapacityLimit P σSq Γ M Λ βinf =
      ∑ k : Fin K, Real.logb 2 (1 + (P * Λ k * Γ ^ 2 * (M : ℝ) / ((K : ℝ) * σSq)) * βinf k) := by
  rw [asymptoticCapacityLimit]

/-- `asymptoticCapacityLimit` is nonnegative when all system parameters are nonnegative. -/
theorem asymptoticCapacityLimit_nonneg {K : ℕ} {P σSq Γ : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σSq)
    (M : ℕ) {Λ βinf : Fin K → ℝ} (hΛ : ∀ k, 0 ≤ Λ k) (hβ : ∀ k, 0 ≤ βinf k) :
    0 ≤ asymptoticCapacityLimit P σSq Γ M Λ βinf := by
  rw [asymptoticCapacityLimit_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hterm : 0 ≤ (P * Λ k * Γ ^ 2 * (M : ℝ) / ((K : ℝ) * σSq)) * βinf k := by
    have h1 := hΛ k
    have h2 := hβ k
    positivity
  exact Real.logb_nonneg (by norm_num) (by linarith)

/-- Ratio $\epsilon = R / \tilde{C}$ of ZF sum-rate to asymptotic capacity ceiling (Eq. (12)). -/
noncomputable def rateToCapacityRatio (R Ctilde : ℝ) : ℝ :=
  R / Ctilde

/-- Definitional unfolding of `rateToCapacityRatio`. -/
theorem rateToCapacityRatio_def (R Ctilde : ℝ) :
    rateToCapacityRatio R Ctilde = R / Ctilde := by
  rw [rateToCapacityRatio]

/-- Closed-form lower bound $\hat{\epsilon}$ on $\epsilon = R / \tilde{C}$
(Section IV.A, Eq. (17)). -/
noncomputable def rateToCapacityRatioLowerBound {K : ℕ} (P σSq Γ : ℝ) (N : ℕ)
    (Λ βbar βinf : Fin K → ℝ) (μ : ℝ) : ℝ :=
  (∑ k : Fin K, Real.logb 2 (1 + (P / σSq) * Λ k * Γ ^ 2 * βbar k * (N : ℝ) * (μ - 1))) /
    (∑ k : Fin K, Real.logb 2 (1 + (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k))

/-- Definitional unfolding of `rateToCapacityRatioLowerBound`. -/
theorem rateToCapacityRatioLowerBound_def {K : ℕ} (P σSq Γ : ℝ) (N : ℕ)
    (Λ βbar βinf : Fin K → ℝ) (μ : ℝ) :
    rateToCapacityRatioLowerBound P σSq Γ N Λ βbar βinf μ =
      (∑ k : Fin K, Real.logb 2 (1 + (P / σSq) * Λ k * Γ ^ 2 * βbar k * (N : ℝ) * (μ - 1))) /
        (∑ k : Fin K, Real.logb 2 (1 + (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k)) := by
  rw [rateToCapacityRatioLowerBound]

/-- Right-inversion property $\mathbf{G}\mathbf{V} = \mathbf{I}_K$ for
$\mathbf{V} = \mathbf{G}^H(\mathbf{G}\mathbf{G}^H)^{-1}$ when $\mathbf{G}\mathbf{G}^H$ is
invertible. -/
theorem zfPrecoderUnnorm_mul_left {K M : ℕ} {G : Matrix (Fin K) (Fin M) ℂ}
    (hG : IsUnit (G * Gᴴ).det) :
    G * zfPrecoderUnnorm G = 1 := by
  rw [zfPrecoderUnnorm_def, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (G * Gᴴ) hG

/-- Gram identity $\mathbf{V}^H \mathbf{V} = (\mathbf{G}\mathbf{G}^H)^{-1}$
(Eq. (33) in Appendix C). -/
theorem zfPrecoderUnnorm_conjTranspose_mul_self {K M : ℕ} {G : Matrix (Fin K) (Fin M) ℂ}
    (hG : IsUnit (G * Gᴴ).det) :
    (zfPrecoderUnnorm G)ᴴ * zfPrecoderUnnorm G = (G * Gᴴ)⁻¹ := by
  have hHerm : (G * Gᴴ)ᴴ = G * Gᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hInvHerm : ((G * Gᴴ)⁻¹)ᴴ = (G * Gᴴ)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hHerm]
  rw [zfPrecoderUnnorm_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hInvHerm, Matrix.mul_assoc, ← Matrix.mul_assoc G Gᴴ (G * Gᴴ)⁻¹,
    Matrix.mul_nonsing_inv (G * Gᴴ) hG, Matrix.mul_one]

/-- The squared norm $\|\mathbf{v}_k\|_F^2$ equals $[(\mathbf{G}\mathbf{G}^H)^{-1}]_{k,k}$ and is
strictly positive whenever $\mathbf{G}\mathbf{G}^H$ is invertible (Appendix C, Eqs. (32)–(33)). -/
theorem zfColumnNormSq_eq_inv_diag {K M : ℕ} {G : Matrix (Fin K) (Fin M) ℂ}
    (hG : IsUnit (G * Gᴴ).det) (k : Fin K) :
    ((zfColumnNormSq G k : ℝ) : ℂ) = (G * Gᴴ)⁻¹ k k ∧
      zfColumnNormSq G k = ((G * Gᴴ)⁻¹ k k).re ∧
      0 < zfColumnNormSq G k := by
  have hgram := zfPrecoderUnnorm_conjTranspose_mul_self hG
  have hentry : ∑ m : Fin M, star (zfPrecoderUnnorm G m k) * zfPrecoderUnnorm G m k =
      (G * Gᴴ)⁻¹ k k := by
    have h := congrFun (congrFun hgram k) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hcomplex : ((zfColumnNormSq G k : ℝ) : ℂ) = (G * Gᴴ)⁻¹ k k := by
    rw [zfColumnNormSq_def, ← hentry]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : ((‖zfPrecoderUnnorm G m k‖ ^ 2 : ℝ) : ℂ) =
        star (zfPrecoderUnnorm G m k) * zfPrecoderUnnorm G m k := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def, mul_comm]
    exact hm
  have hre : zfColumnNormSq G k = ((G * Gᴴ)⁻¹ k k).re := by
    have := congrArg Complex.re hcomplex
    simpa using this
  have hpos : 0 < zfColumnNormSq G k := by
    by_contra hle
    push Not at hle
    have hzero : zfColumnNormSq G k = 0 := le_antisymm hle (zfColumnNormSq_nonneg G k)
    rw [zfColumnNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _)] at hzero
    have hv0 : ∀ m : Fin M, zfPrecoderUnnorm G m k = 0 := fun m ↦ by
      have hm := hzero m (Finset.mem_univ m)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)
    have hGV := congrFun (congrFun (zfPrecoderUnnorm_mul_left hG) k) k
    simp [Matrix.mul_apply, hv0] at hGV
  exact ⟨hcomplex, hre, hpos⟩

/-- Pointwise zero-forcing SNR identity
$\gamma_k = \frac{P\Lambda_k}{K\sigma^2 [(\mathbf{G}\mathbf{G}^H)^{-1}]_{k,k}}$
when $\mathbf{G}\mathbf{G}^H$ is invertible (Appendix C, Eqs. (30)–(33)). -/
theorem zfUserSnr_eq_inv_diag {K M : ℕ} (P σSq : ℝ) (Λ : Fin K → ℝ)
    {G : Matrix (Fin K) (Fin M) ℂ} (hG : IsUnit (G * Gᴴ).det) (k : Fin K) :
    zfUserSnr P σSq Λ G k = P * Λ k / ((K : ℝ) * σSq * ((G * Gᴴ)⁻¹ k k).re) := by
  obtain ⟨_, hre, hpos⟩ := zfColumnNormSq_eq_inv_diag hG k
  rw [zfUserSnr_def]
  have hdot1 : ∑ m : Fin M, G k m * zfPrecoderUnnorm G m k = 1 := by
    have h := congrFun (congrFun (zfPrecoderUnnorm_mul_left hG) k) k
    simpa [Matrix.mul_apply] using h
  have hdot : ∑ m : Fin M, G k m * zfPrecoderCol G k m =
      1 / (Real.sqrt (zfColumnNormSq G k) : ℂ) := by
    simp only [zfPrecoderCol_apply, ← mul_div_assoc, ← Finset.sum_div, hdot1]
  rw [hdot, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div, inv_pow, Real.sq_sqrt hpos.le, ← hre]
  ring

/-- **Proposition `\ref{Sinr}`**: Under zero-forcing precoding, whenever $\mathbf{G}\mathbf{G}^H$
is almost surely invertible, user $k$'s expected data rate equals
$r_k = \mathbb{E}\left[\log_2\left(1 + \frac{P\Lambda_k}
{K\sigma^2[(\mathbf{G}\mathbf{G}^H)^{-1}]_{k,k}}\right)\right]$. -/
theorem proposition_zf_user_rate {Ω : Type*} [MeasurableSpace Ω] {K M : ℕ}
    (μ : Measure Ω) (P σSq : ℝ) (Λ : Fin K → ℝ) (G : Ω → Matrix (Fin K) (Fin M) ℂ)
    (hG : ∀ᵐ ω ∂μ, IsUnit (G ω * (G ω)ᴴ).det) (k : Fin K) :
    zfUserRate μ P σSq Λ G k =
      ∫ ω, Real.logb 2
        (1 + P * Λ k / ((K : ℝ) * σSq * ((G ω * (G ω)ᴴ)⁻¹ k k).re)) ∂μ := by
  rw [zfUserRate_def]
  refine integral_congr_ae ?_
  filter_upwards [hG] with ω hω
  rw [zfUserSnr_eq_inv_diag P σSq Λ hω k]

end

end Papers.arxiv_2012_10736
