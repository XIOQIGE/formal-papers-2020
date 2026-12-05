module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Mohammad Javad Emadi, Hamzeh
   Beyranvand, "Designing Cost- and Energy-Efficient Cell-Free Massive MIMO Network with Fiber
   and FSO Fronthaul Links", arXiv:2011.08511 (v1), https://arxiv.org/abs/2011.08511. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# System Model, Proper Complex Gaussian Uplink Space, and Wireless Access Channel

This module formalizes the system model, wireless access channel model, and uplink received
signal for a cell-free massive multiple-input multiple-output (CF-mMIMO) wireless network with
hybrid free-space optical (FSO) and optical-fiber (OF) capacity-limited fronthaul links under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.08511».fiberFronthaulCapacity` and
  `Papers.«arxiv-2011.08511».apFronthaulCapacity`: optical-fiber fronthaul link capacity
  $C_{\mathrm{OF}} = N C_{\mathrm{FSO}}$ and per-AP fronthaul capacity assignment $C_m$ across
  `M_FSO` FSO-connected access points (APs) of capacity `C_FSO` and `M_OF = M - M_FSO`
  fiber-connected APs of capacity `C_OF`.
* `Papers.«arxiv-2011.08511».uplinkMeasure`: joint proper complex Gaussian probability measure
  $\mathcal{CN}(0, \Sigma)$ over the coordinate space `UplinkRVIdx M K → ℂ` bundling small-scale
  fading coefficients $h_{mk} \sim \mathcal{CN}(0, 1)$, user data symbols
  $q_k \sim \mathcal{CN}(0, 1)$, AP thermal noise $\omega_m \sim \mathcal{CN}(0, \delta_m^2)$,
  and AP quantization noise $n_m \sim \mathcal{CN}(0, D_m)$.
* `Papers.«arxiv-2011.08511».uplinkMeasure_eq_pi` and
  `Papers.«arxiv-2011.08511».iIndepFun_eval_uplinkMeasure`: product-measure factorization of
  `uplinkMeasure` into canonical `InformationTheory.complexGaussian1D` coordinate laws and mutual
  independence of all coordinate random variables under `uplinkMeasure`, together with marginal
  laws (`map_eval_uplinkMeasure`, `map_smallScaleFadingRV_uplinkMeasure`,
  `hasLaw_smallScaleFadingRV_uplinkMeasure`, `map_dataSymbolRV_uplinkMeasure`,
  `hasLaw_dataSymbolRV_uplinkMeasure`, `map_receiverNoiseRV_uplinkMeasure`,
  `hasLaw_receiverNoiseRV_uplinkMeasure`, `map_quantizationNoiseRV_uplinkMeasure`, and
  `hasLaw_quantizationNoiseRV_uplinkMeasure`).
* `Papers.«arxiv-2011.08511».channelGain` and `Papers.«arxiv-2011.08511».channelGainRV`:
  flat-fading channel coefficient $g_{mk} = \sqrt{\beta_{mk}} h_{mk}$ and its first, second,
  and fourth moments under `uplinkMeasure`.
* `Papers.«arxiv-2011.08511».receivedSignal` and `Papers.«arxiv-2011.08511».receivedSignalRV`:
  superimposed uplink signal
  $y_m = \sqrt{\rho_u} \sum_{k=1}^K \sqrt{\eta_k} g_{mk} q_k + \omega_m$, its mean-square
  power $\mathbb{E}[|y_m|^2] = \rho_u \sum_{k=1}^K \eta_k \beta_{mk} + \delta_m^2$, and
  independence from the quantization noise variables
  (`indepFun_receivedSignalRV_family_quantizationNoiseRV`,
  `indepFun_receivedSignalRV_quantizationNoiseRV`).

## Source correspondence

* Section II (`\label{Sec:Sec2}`), fronthaul capacity allocation $M_{\mathrm{OF}} = M -
  M_{\mathrm{FSO}}$ and $C_{\mathrm{OF}} = N C_{\mathrm{FSO}}$: `fiberFronthaulCapacity`,
  `le_fiberFronthaulCapacity`, `fiberFronthaulCapacity_pos`, `apFronthaulCapacity`,
  `sum_fin_ite_lt`, `sum_fin_ite_lt_of_eq_sub`, `sum_apFronthaulCapacity`,
  `sum_apFronthaulCapacity_mul_ite`.
* Section II-A, Equation (1) (`\label{Eq:Eq1}`): `channelGain`, `channelGainRV`,
  `map_smallScaleFadingRV_uplinkMeasure`, `integral_channelGainRV`,
  `integral_norm_sq_channelGainRV`, `integral_norm_pow_four_channelGainRV`,
  `integral_norm_sq_mul_conj_channelGainRV_of_ne`.
* Section II-B, Equation (2) (`\label{Eq:Eq7}`): `receivedSignal`, `receivedSignalRV`,
  `integral_norm_sq_receivedSignalRV`, `uplinkMeasure_eq_pi`, `iIndepFun_eval_uplinkMeasure`,
  `map_dataSymbolRV_uplinkMeasure`, `map_receiverNoiseRV_uplinkMeasure`,
  `map_quantizationNoiseRV_uplinkMeasure`, `indepFun_receivedSignalRV_family_quantizationNoiseRV`,
  `indepFun_receivedSignalRV_quantizationNoiseRV`.

## Source notes

* None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Real

namespace Papers.arxiv_2011_08511

/-! ### Fronthaul Link Partition and Capacities -/

/-- Information capacity $C_{\mathrm{OF}} = N C_{\mathrm{FSO}}$ of an optical-fiber fronthaul link
with capacity multiplier $N$ relative to an FSO fronthaul link of capacity $C_{\mathrm{FSO}}$. -/
def fiberFronthaulCapacity (N C_FSO : ℝ) : ℝ :=
  N * C_FSO

/-- Definitional expansion of `fiberFronthaulCapacity`. -/
theorem fiberFronthaulCapacity_def (N C_FSO : ℝ) :
    fiberFronthaulCapacity N C_FSO = N * C_FSO := by rfl

/-- The optical-fiber fronthaul capacity simplifies to `N * C_FSO`. -/
@[simp]
theorem fiberFronthaulCapacity_eq (N C_FSO : ℝ) :
    fiberFronthaulCapacity N C_FSO = N * C_FSO := by rfl

/-- When $C_{\mathrm{FSO}} \ge 0$ and $N \ge 1$, the optical-fiber link capacity is at least the
FSO link capacity. -/
theorem le_fiberFronthaulCapacity {N C_FSO : ℝ} (hC : 0 ≤ C_FSO) (hN : 1 ≤ N) :
    C_FSO ≤ fiberFronthaulCapacity N C_FSO :=
  le_mul_of_one_le_left hC hN

/-- When $C_{\mathrm{FSO}} > 0$ and $N \ge 1$, the optical-fiber fronthaul capacity is strictly
positive. -/
theorem fiberFronthaulCapacity_pos {N C_FSO : ℝ} (hC : 0 < C_FSO) (hN : 1 ≤ N) :
    0 < fiberFronthaulCapacity N C_FSO :=
  lt_of_lt_of_le hC (le_fiberFronthaulCapacity hC.le hN)

/-- Fronthaul link capacity $C_m$ assigned to the $m$th access point: the first `M_FSO` access
points use FSO links of capacity `C_FSO` and the remaining access points use optical-fiber links
of capacity $C_{\mathrm{OF}} = N C_{\mathrm{FSO}}$. -/
def apFronthaulCapacity {M : ℕ} (M_FSO : ℕ) (C_FSO N : ℝ) (m : Fin M) : ℝ :=
  if m.1 < M_FSO then C_FSO else fiberFronthaulCapacity N C_FSO

/-- Definitional expansion of `apFronthaulCapacity`. -/
theorem apFronthaulCapacity_def {M : ℕ} (M_FSO : ℕ) (C_FSO N : ℝ) (m : Fin M) :
    apFronthaulCapacity M_FSO C_FSO N m =
      if m.1 < M_FSO then C_FSO else fiberFronthaulCapacity N C_FSO := by rfl

/-- An access point with index below `M_FSO` has fronthaul capacity `C_FSO`. -/
theorem apFronthaulCapacity_of_lt {M : ℕ} (M_FSO : ℕ) (C_FSO N : ℝ) {m : Fin M}
    (hm : m.1 < M_FSO) : apFronthaulCapacity M_FSO C_FSO N m = C_FSO := by
  simp [apFronthaulCapacity_def, hm]

/-- An access point with index at least `M_FSO` has fronthaul capacity
`fiberFronthaulCapacity N C_FSO`. -/
theorem apFronthaulCapacity_of_le {M : ℕ} (M_FSO : ℕ) (C_FSO N : ℝ) {m : Fin M}
    (hm : M_FSO ≤ m.1) :
    apFronthaulCapacity M_FSO C_FSO N m = fiberFronthaulCapacity N C_FSO := by
  rw [apFronthaulCapacity_def, ite_eq_right_iff]
  intro hlt
  omega

/-- Partition sum over `Fin M` of a two-branch conditional expression split at `M_FSO ≤ M`. -/
theorem sum_fin_ite_lt {M M_FSO : ℕ} (hM : M_FSO ≤ M) (v_FSO v_OF : ℝ) :
    ∑ m : Fin M, (if m.1 < M_FSO then v_FSO else v_OF) =
      (M_FSO : ℝ) * v_FSO + ((M - M_FSO : ℕ) : ℝ) * v_OF := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < M_FSO then v_FSO else v_OF)]
  have hsplit : M = M_FSO + (M - M_FSO) := (Nat.add_sub_of_le hM).symm
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  have hleft :
      ∑ x ∈ Finset.range M_FSO, (if x < M_FSO then v_FSO else v_OF) =
        (M_FSO : ℝ) * v_FSO := by
    calc
      ∑ x ∈ Finset.range M_FSO, (if x < M_FSO then v_FSO else v_OF) =
          ∑ _x ∈ Finset.range M_FSO, v_FSO := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hlt : x < M_FSO := Finset.mem_range.mp hx
        simp [hlt]
      _ = (M_FSO : ℝ) * v_FSO := by simp
  have hright :
      ∑ x ∈ Finset.range (M - M_FSO), (if M_FSO + x < M_FSO then v_FSO else v_OF) =
        ((M - M_FSO : ℕ) : ℝ) * v_OF := by
    calc
      ∑ x ∈ Finset.range (M - M_FSO), (if M_FSO + x < M_FSO then v_FSO else v_OF) =
          ∑ _x ∈ Finset.range (M - M_FSO), v_OF := by
        refine Finset.sum_congr rfl fun x _hx ↦ ?_
        have hnot : ¬ (M_FSO + x < M_FSO) := by omega
        simp [hnot]
      _ = ((M - M_FSO : ℕ) : ℝ) * v_OF := by simp
  rw [hleft, hright]

/-- Sum over all access points of a quantity taking value `v_FSO` on the first `M_FSO`
FSO-connected APs and `v_OF` on the remaining `M_OF = M - M_FSO` fiber-connected APs. -/
theorem sum_fin_ite_lt_of_eq_sub {M M_FSO M_OF : ℕ} (hM : M_FSO ≤ M) (hOF : M_OF = M - M_FSO)
    (v_FSO v_OF : ℝ) :
    ∑ m : Fin M, (if m.1 < M_FSO then v_FSO else v_OF) =
      (M_FSO : ℝ) * v_FSO + (M_OF : ℝ) * v_OF := by
  rw [sum_fin_ite_lt hM, ← hOF]

/-- Total fronthaul capacity across all `M` access points equals
$M_{\mathrm{FSO}} C_{\mathrm{FSO}} + M_{\mathrm{OF}} C_{\mathrm{OF}}$. -/
theorem sum_apFronthaulCapacity {M M_FSO M_OF : ℕ} (hM : M_FSO ≤ M) (hOF : M_OF = M - M_FSO)
    (C_FSO N : ℝ) :
    ∑ m : Fin M, apFronthaulCapacity M_FSO C_FSO N m =
      (M_FSO : ℝ) * C_FSO + (M_OF : ℝ) * fiberFronthaulCapacity N C_FSO :=
  sum_fin_ite_lt_of_eq_sub hM hOF C_FSO (fiberFronthaulCapacity N C_FSO)

/-- Weighted sum of per-AP fronthaul capacities when the weight takes value `w_FSO` on FSO links
and `w_OF` on optical-fiber links. -/
theorem sum_apFronthaulCapacity_mul_ite {M M_FSO M_OF : ℕ} (hM : M_FSO ≤ M)
    (hOF : M_OF = M - M_FSO) (C_FSO N w_FSO w_OF : ℝ) :
    ∑ m : Fin M, apFronthaulCapacity M_FSO C_FSO N m * (if m.1 < M_FSO then w_FSO else w_OF) =
      (M_FSO : ℝ) * (C_FSO * w_FSO) +
        (M_OF : ℝ) * (fiberFronthaulCapacity N C_FSO * w_OF) := by
  have hcongr :
      (fun m : Fin M ↦
        apFronthaulCapacity M_FSO C_FSO N m * (if m.1 < M_FSO then w_FSO else w_OF)) =
        fun m : Fin M ↦
          if m.1 < M_FSO then C_FSO * w_FSO else fiberFronthaulCapacity N C_FSO * w_OF := by
    ext m
    simp only [apFronthaulCapacity_def]
    split_ifs <;> rfl
  rw [hcongr, sum_fin_ite_lt_of_eq_sub hM hOF]

/-! ### Joint Proper Complex Gaussian Probability Space for Uplink CF-mMIMO -/

/-- Index type for the independent complex Gaussian random variables in the uplink of an
`M`-AP, `K`-UE cell-free massive MIMO network:
* `Sum.inl (m, k)` indexes the small-scale Rayleigh fading coefficient $h_{mk}$,
* `Sum.inr (Sum.inl k)` indexes the transmitted user data symbol $q_k$,
* `Sum.inr (Sum.inr (Sum.inl m))` indexes the receiver thermal noise $\omega_m$ at AP $m$, and
* `Sum.inr (Sum.inr (Sum.inr m))` indexes the quantization noise $n_m$ at AP $m$. -/
abbrev UplinkRVIdx (M K : ℕ) : Type :=
  (Fin M × Fin K) ⊕ Fin K ⊕ Fin M ⊕ Fin M

/-- Marginal complex variance assigned to each coordinate in `UplinkRVIdx M K`: unit variance for
small-scale fading coefficients $h_{mk}$ and user data symbols $q_k$, thermal noise variance
$\delta_m^2$ for $\omega_m$, and quantization distortion variance $D_m$ for $n_m$. -/
def uplinkVariance {M K : ℕ} (δSq D : Fin M → ℝ) : UplinkRVIdx M K → ℝ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl m)) => δSq m
  | Sum.inr (Sum.inr (Sum.inr m)) => D m

/-- Small-scale fading coordinates have unit variance. -/
@[simp]
theorem uplinkVariance_inl {M K : ℕ} (δSq D : Fin M → ℝ) (mk : Fin M × Fin K) :
    uplinkVariance δSq D (Sum.inl mk) = 1 := by rfl

/-- User data symbol coordinates have unit variance. -/
@[simp]
theorem uplinkVariance_inr_inl {M K : ℕ} (δSq D : Fin M → ℝ) (k : Fin K) :
    uplinkVariance δSq D (Sum.inr (Sum.inl k)) = 1 := by rfl

/-- Receiver thermal noise coordinate $m$ has variance `δSq m`. -/
@[simp]
theorem uplinkVariance_inr_inr_inl {M K : ℕ} (δSq D : Fin M → ℝ) (m : Fin M) :
    uplinkVariance (K := K) δSq D (Sum.inr (Sum.inr (Sum.inl m))) = δSq m := by rfl

/-- Quantization noise coordinate $m$ has variance `D m`. -/
@[simp]
theorem uplinkVariance_inr_inr_inr {M K : ℕ} (δSq D : Fin M → ℝ) (m : Fin M) :
    uplinkVariance (K := K) δSq D (Sum.inr (Sum.inr (Sum.inr m))) = D m := by rfl

/-- When the thermal and quantization noise variances are nonnegative, every coordinate variance
in `uplinkVariance` is nonnegative. -/
theorem uplinkVariance_nonneg {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (i : UplinkRVIdx M K) :
    0 ≤ uplinkVariance δSq D i := by
  rcases i with ⟨m, k⟩ | (k | (m | m))
  · exact zero_le_one
  · exact zero_le_one
  · exact hδ m
  · exact hD m

/-- Diagonal complex covariance matrix for the joint uplink random vector on `UplinkRVIdx M K`. -/
def uplinkCovarianceMatrix {M K : ℕ} (δSq D : Fin M → ℝ) :
    Matrix (UplinkRVIdx M K) (UplinkRVIdx M K) ℂ :=
  Matrix.diagonal (fun i ↦ (uplinkVariance δSq D i : ℂ))

/-- Definitional expansion of `uplinkCovarianceMatrix`. -/
theorem uplinkCovarianceMatrix_def {M K : ℕ} (δSq D : Fin M → ℝ) :
    uplinkCovarianceMatrix (K := K) δSq D =
      Matrix.diagonal (fun i : UplinkRVIdx M K ↦ (uplinkVariance δSq D i : ℂ)) := by rfl

/-- Entry of `uplinkCovarianceMatrix` at `(i, j)`. -/
@[simp]
theorem uplinkCovarianceMatrix_apply {M K : ℕ} (δSq D : Fin M → ℝ) (i j : UplinkRVIdx M K) :
    uplinkCovarianceMatrix δSq D i j =
      if i = j then (uplinkVariance δSq D i : ℂ) else 0 := by
  simp [uplinkCovarianceMatrix, Matrix.diagonal_apply]

/-- Diagonal entry of `uplinkCovarianceMatrix`. -/
theorem uplinkCovarianceMatrix_apply_same {M K : ℕ} (δSq D : Fin M → ℝ) (i : UplinkRVIdx M K) :
    uplinkCovarianceMatrix δSq D i i = (uplinkVariance δSq D i : ℂ) := by
  simp

/-- Off-diagonal entry of `uplinkCovarianceMatrix`. -/
theorem uplinkCovarianceMatrix_apply_ne {M K : ℕ} (δSq D : Fin M → ℝ) {i j : UplinkRVIdx M K}
    (h : i ≠ j) : uplinkCovarianceMatrix δSq D i j = 0 := by
  simp [h]

/-- The diagonal uplink covariance matrix is Hermitian positive semidefinite whenever the thermal
and quantization noise variances are nonnegative. -/
theorem posSemidef_uplinkCovarianceMatrix {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) :
    (uplinkCovarianceMatrix (K := K) δSq D).PosSemidef := by
  rw [uplinkCovarianceMatrix_def]
  refine Matrix.PosSemidef.diagonal ?_
  intro i
  simp only [Pi.zero_apply, Complex.zero_le_real]
  exact uplinkVariance_nonneg hδ hD i

/-- Joint proper complex Gaussian probability measure $\mathcal{CN}(0, \Sigma)$ for the uplink
small-scale fading coefficients, user data symbols, receiver thermal noise, and quantization
noise. -/
noncomputable def uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ) :
    Measure (UplinkRVIdx M K → ℂ) :=
  properComplexGaussianMeasure 0 (uplinkCovarianceMatrix δSq D)

/-- Definitional expansion of `uplinkMeasure`. -/
theorem uplinkMeasure_def {M K : ℕ} (δSq D : Fin M → ℝ) :
    uplinkMeasure (K := K) δSq D =
      properComplexGaussianMeasure 0 (uplinkCovarianceMatrix (K := K) δSq D) := by rfl

instance instIsProbabilityMeasureUplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ) :
    IsProbabilityMeasure (uplinkMeasure (K := K) δSq D) := by
  rw [uplinkMeasure_def]
  infer_instance

/-- Small-scale fading random variable $h_{mk}$ between AP $m$ and UE $k$. -/
def smallScaleFadingRV {M K : ℕ} (m : Fin M) (k : Fin K) (z : UplinkRVIdx M K → ℂ) : ℂ :=
  z (Sum.inl (m, k))

/-- Definitional expansion of `smallScaleFadingRV`. -/
theorem smallScaleFadingRV_def {M K : ℕ} (m : Fin M) (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    smallScaleFadingRV m k z = z (Sum.inl (m, k)) := by rfl

/-- Transmitted data symbol random variable $q_k$ of user $k$. -/
def dataSymbolRV {M K : ℕ} (k : Fin K) (z : UplinkRVIdx M K → ℂ) : ℂ :=
  z (Sum.inr (Sum.inl k))

/-- Definitional expansion of `dataSymbolRV`. -/
theorem dataSymbolRV_def {M K : ℕ} (k : Fin K) (z : UplinkRVIdx M K → ℂ) :
    dataSymbolRV k z = z (Sum.inr (Sum.inl k)) := by rfl

/-- Additive thermal noise random variable $\omega_m$ at access point $m$. -/
def receiverNoiseRV {M K : ℕ} (m : Fin M) (z : UplinkRVIdx M K → ℂ) : ℂ :=
  z (Sum.inr (Sum.inr (Sum.inl m)))

/-- Definitional expansion of `receiverNoiseRV`. -/
theorem receiverNoiseRV_def {M K : ℕ} (m : Fin M) (z : UplinkRVIdx M K → ℂ) :
    receiverNoiseRV m z = z (Sum.inr (Sum.inr (Sum.inl m))) := by rfl

/-- Fronthaul quantization noise random variable $n_m$ at access point $m$. -/
def quantizationNoiseRV {M K : ℕ} (m : Fin M) (z : UplinkRVIdx M K → ℂ) : ℂ :=
  z (Sum.inr (Sum.inr (Sum.inr m)))

/-- Definitional expansion of `quantizationNoiseRV`. -/
theorem quantizationNoiseRV_def {M K : ℕ} (m : Fin M) (z : UplinkRVIdx M K → ℂ) :
    quantizationNoiseRV m z = z (Sum.inr (Sum.inr (Sum.inr m))) := by rfl

/-- Every coordinate evaluation belongs to $L^p$ for all finite $p$ under `uplinkMeasure`. -/
theorem memLp_eval_uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ) (i : UplinkRVIdx M K)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z ↦ z i) p (uplinkMeasure δSq D) := by
  rw [uplinkMeasure_def]
  exact memLp_apply_properComplexGaussianMeasure 0 (uplinkCovarianceMatrix δSq D) i p hp

/-- Every coordinate evaluation is Bochner integrable under `uplinkMeasure`. -/
theorem integrable_eval_uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ) (i : UplinkRVIdx M K) :
    Integrable (fun z ↦ z i) (uplinkMeasure δSq D) :=
  (memLp_eval_uplinkMeasure δSq D i 1 (by simp)).integrable le_rfl

/-- Every quadratic coordinate product $z_i \overline{z_j}$ is integrable under
`uplinkMeasure`. -/
theorem integrable_mul_conj_uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ) (i j : UplinkRVIdx M K) :
    Integrable (fun z ↦ z i * star (z j)) (uplinkMeasure δSq D) := by
  rw [uplinkMeasure_def]
  simpa using integrable_mul_conj_sub_properComplexGaussianMeasure
    0 (uplinkCovarianceMatrix δSq D) i j

/-- The squared norm $\|z_i\|^2$ of any coordinate is integrable under `uplinkMeasure`. -/
theorem integrable_norm_sq_uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ) (i : UplinkRVIdx M K) :
    Integrable (fun z ↦ ‖z i‖ ^ 2) (uplinkMeasure δSq D) := by
  rw [uplinkMeasure_def]
  simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure
    0 (uplinkCovarianceMatrix δSq D) i

/-- Every fourth-degree mixed coordinate product $z_i \overline{z_j} (z_k \overline{z_l})$ is
integrable under `uplinkMeasure`. -/
theorem integrable_four_uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ) (i j k l : UplinkRVIdx M K) :
    Integrable (fun z ↦ z i * star (z j) * (z k * star (z l))) (uplinkMeasure δSq D) := by
  rw [uplinkMeasure_def]
  have h := integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
    (0 : UplinkRVIdx M K → ℂ) (uplinkCovarianceMatrix δSq D)
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    ![i, k] ![j, l] 0 0
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, sub_zero] at h
  have heq :
      (fun z : UplinkRVIdx M K → ℂ ↦ z i * z k * (star (z j) * star (z l))) =
        fun z ↦ z i * star (z j) * (z k * star (z l)) := by
    ext z
    ring
  rwa [heq] at h

/-- Every cubic coordinate product $z_i \overline{z_j} z_k$ is integrable under
`uplinkMeasure`. -/
theorem integrable_three_uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ) (i j k : UplinkRVIdx M K) :
    Integrable (fun z ↦ z i * star (z j) * z k) (uplinkMeasure δSq D) := by
  have hdom :
      Integrable (fun z : UplinkRVIdx M K → ℂ ↦
        ‖z i * star (z j) * (z i * star (z j))‖ + ‖z k‖ ^ 2) (uplinkMeasure δSq D) :=
    (integrable_four_uplinkMeasure δSq D i j i j).norm.add
      (integrable_norm_sq_uplinkMeasure δSq D k)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  have h1 : ‖z i * star (z j) * z k‖ = ‖z i * star (z j)‖ * ‖z k‖ := norm_mul _ _
  have h2 : ‖z i * star (z j) * (z i * star (z j))‖ = ‖z i * star (z j)‖ ^ 2 := by
    rw [norm_mul, sq]
  rw [h1, h2]
  have ha : 0 ≤ ‖z i * star (z j)‖ := norm_nonneg _
  have hb : 0 ≤ ‖z k‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖z i * star (z j)‖ - ‖z k‖), mul_nonneg ha hb]

/-- Negation preserves the centered proper complex Gaussian law `uplinkMeasure`. -/
theorem map_neg_uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ) :
    (uplinkMeasure (K := K) δSq D).map (fun z : UplinkRVIdx M K → ℂ ↦ -z) =
      uplinkMeasure (K := K) δSq D := by
  have h := properComplexGaussianMeasure_centered_rotation
    (uplinkCovarianceMatrix (K := K) δSq D) (u := (-1 : ℂ)) (by simp)
  simpa [uplinkMeasure_def] using h

/-- Any complex-valued function that is odd under negation integrates to zero against
`uplinkMeasure`. -/
theorem integral_odd_uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ)
    {f : (UplinkRVIdx M K → ℂ) → ℂ} (hodd : ∀ z, f (-z) = -f z) :
    ∫ z, f z ∂uplinkMeasure δSq D = 0 := by
  let e : (UplinkRVIdx M K → ℂ) ≃ᵐ (UplinkRVIdx M K → ℂ) :=
    (Homeomorph.neg (UplinkRVIdx M K → ℂ)).toMeasurableEquiv
  have hmp : MeasurePreserving e (uplinkMeasure δSq D) (uplinkMeasure δSq D) :=
    ⟨e.measurable, map_neg_uplinkMeasure δSq D⟩
  have heq : ∫ z, f z ∂uplinkMeasure δSq D = -(∫ z, f z ∂uplinkMeasure δSq D) := by
    calc
      ∫ z, f z ∂uplinkMeasure δSq D = ∫ z, f (e z) ∂uplinkMeasure δSq D :=
        (hmp.integral_comp' f).symm
      _ = ∫ z, -f z ∂uplinkMeasure δSq D := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        exact hodd z
      _ = -(∫ z, f z ∂uplinkMeasure δSq D) := integral_neg f
  exact CharZero.eq_neg_self_iff.mp heq

/-- Every coordinate has mean zero under `uplinkMeasure`. -/
@[simp]
theorem integral_eval_uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ) (i : UplinkRVIdx M K) :
    ∫ z, z i ∂uplinkMeasure δSq D = 0 :=
  integral_odd_uplinkMeasure δSq D fun _ ↦ rfl

/-- Any real-valued function that is odd under negation integrates to zero against
`uplinkMeasure`. -/
theorem integral_odd_real_uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ)
    {f : (UplinkRVIdx M K → ℂ) → ℝ} (hodd : ∀ z, f (-z) = -f z) :
    ∫ z, f z ∂uplinkMeasure δSq D = 0 := by
  let e : (UplinkRVIdx M K → ℂ) ≃ᵐ (UplinkRVIdx M K → ℂ) :=
    (Homeomorph.neg (UplinkRVIdx M K → ℂ)).toMeasurableEquiv
  have hmp : MeasurePreserving e (uplinkMeasure δSq D) (uplinkMeasure δSq D) :=
    ⟨e.measurable, map_neg_uplinkMeasure δSq D⟩
  have heq : ∫ z, f z ∂uplinkMeasure δSq D = -(∫ z, f z ∂uplinkMeasure δSq D) := by
    calc
      ∫ z, f z ∂uplinkMeasure δSq D = ∫ z, f (e z) ∂uplinkMeasure δSq D :=
        (hmp.integral_comp' f).symm
      _ = ∫ z, -f z ∂uplinkMeasure δSq D := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        exact hodd z
      _ = -(∫ z, f z ∂uplinkMeasure δSq D) := integral_neg f
  linarith

/-- Single-coordinate sign flip on `UplinkRVIdx M K → ℂ` that negates coordinate `i₀` and leaves
all other coordinates unchanged. -/
def flipUplinkCoord {M K : ℕ} (i₀ : UplinkRVIdx M K) (z : UplinkRVIdx M K → ℂ) :
    UplinkRVIdx M K → ℂ :=
  fun i ↦ if i = i₀ then -z i else z i

/-- Definitional expansion of `flipUplinkCoord`. -/
theorem flipUplinkCoord_def {M K : ℕ} (i₀ : UplinkRVIdx M K) (z : UplinkRVIdx M K → ℂ) :
    flipUplinkCoord i₀ z = fun i ↦ if i = i₀ then -z i else z i := by rfl

/-- Evaluating `flipUplinkCoord i₀ z` at `i₀` negates `z i₀`. -/
@[simp]
theorem flipUplinkCoord_apply_same {M K : ℕ} (i₀ : UplinkRVIdx M K) (z : UplinkRVIdx M K → ℂ) :
    flipUplinkCoord i₀ z i₀ = -z i₀ := by
  simp [flipUplinkCoord]

/-- Evaluating `flipUplinkCoord i₀ z` at any coordinate `i ≠ i₀` leaves `z i` unchanged. -/
theorem flipUplinkCoord_apply_of_ne {M K : ℕ} {i i₀ : UplinkRVIdx M K} (h : i ≠ i₀)
    (z : UplinkRVIdx M K → ℂ) :
    flipUplinkCoord i₀ z i = z i := by
  simp [flipUplinkCoord, h]

/-- `flipUplinkCoord i₀` is an involution. -/
@[simp]
theorem flipUplinkCoord_involutive {M K : ℕ} (i₀ : UplinkRVIdx M K) (z : UplinkRVIdx M K → ℂ) :
    flipUplinkCoord i₀ (flipUplinkCoord i₀ z) = z := by
  ext i
  by_cases h : i = i₀ <;> simp [flipUplinkCoord, h]

private theorem continuous_flipUplinkCoord {M K : ℕ} (i₀ : UplinkRVIdx M K) :
    Continuous (flipUplinkCoord i₀) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : i = i₀ <;> simp only [flipUplinkCoord, h, ↓reduceIte] <;> fun_prop

/-- Negating a single coordinate preserves the diagonal proper complex Gaussian law
`uplinkMeasure`. -/
theorem map_flipUplinkCoord_uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ) (i₀ : UplinkRVIdx M K) :
    (uplinkMeasure (K := K) δSq D).map (flipUplinkCoord i₀) =
      uplinkMeasure (K := K) δSq D := by
  open scoped Matrix in
  by_cases hC : (uplinkCovarianceMatrix (K := K) δSq D).PosSemidef
  · let L : Matrix (UplinkRVIdx M K) (UplinkRVIdx M K) ℂ :=
      Matrix.diagonal (fun i ↦ if i = i₀ then -1 else 1)
    have hL : (fun z : UplinkRVIdx M K → ℂ ↦ L *ᵥ z) = flipUplinkCoord i₀ := by
      ext z i
      simp only [L, Matrix.mulVec, dotProduct,
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        flipUplinkCoord]
      split_ifs <;> ring
    have hcov : L * uplinkCovarianceMatrix (K := K) δSq D * Lᴴ =
        uplinkCovarianceMatrix (K := K) δSq D := by
      ext i j
      simp only [L, uplinkCovarianceMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, ite_mul, mul_ite, zero_mul,
        mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = i₀ <;> simp [hi]
      · simp [hij, Ne.symm hij]
    have h := map_affine_properComplexGaussianMeasure (0 : UplinkRVIdx M K → ℂ) hC L 0
    simpa only [uplinkMeasure_def, add_zero, hL, hcov, Matrix.mulVec_zero] using h
  · have hzero : flipUplinkCoord i₀ (0 : UplinkRVIdx M K → ℂ) = 0 := by
      ext i; simp [flipUplinkCoord]
    simp [uplinkMeasure_def, properComplexGaussianMeasure_of_not_posSemidef _ hC,
      Measure.map_dirac' (continuous_flipUplinkCoord i₀).measurable, hzero]

/-- Any complex-valued function that is negated when coordinate `i₀` is sign-flipped integrates
to zero against `uplinkMeasure`. -/
theorem integral_odd_flipUplinkCoord_uplinkMeasure {M K : ℕ} (δSq D : Fin M → ℝ)
    (i₀ : UplinkRVIdx M K) {f : (UplinkRVIdx M K → ℂ) → ℂ}
    (hodd : ∀ z, f (flipUplinkCoord i₀ z) = -f z) :
    ∫ z, f z ∂uplinkMeasure δSq D = 0 := by
  let e : (UplinkRVIdx M K → ℂ) ≃ᵐ (UplinkRVIdx M K → ℂ) :=
    { toFun := flipUplinkCoord i₀
      invFun := flipUplinkCoord i₀
      left_inv := flipUplinkCoord_involutive i₀
      right_inv := flipUplinkCoord_involutive i₀
      measurable_toFun := (continuous_flipUplinkCoord i₀).measurable
      measurable_invFun := (continuous_flipUplinkCoord i₀).measurable }
  have hmp : MeasurePreserving e (uplinkMeasure δSq D) (uplinkMeasure δSq D) :=
    ⟨e.measurable, map_flipUplinkCoord_uplinkMeasure δSq D i₀⟩
  have heq : ∫ z, f z ∂uplinkMeasure δSq D = -(∫ z, f z ∂uplinkMeasure δSq D) := by
    calc
      ∫ z, f z ∂uplinkMeasure δSq D = ∫ z, f (e z) ∂uplinkMeasure δSq D :=
        (hmp.integral_comp' f).symm
      _ = ∫ z, -f z ∂uplinkMeasure δSq D :=
        integral_congr_ae (ae_of_all _ fun z ↦ hodd z)
      _ = -(∫ z, f z ∂uplinkMeasure δSq D) := integral_neg f
  exact CharZero.eq_neg_self_iff.mp heq

/-- Second-order complex covariance $\mathbb{E}[z_i \overline{z_j}]$ under `uplinkMeasure`. -/
theorem integral_mul_conj_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (i j : UplinkRVIdx M K) :
    ∫ z, z i * star (z j) ∂uplinkMeasure δSq D =
      if i = j then (uplinkVariance δSq D i : ℂ) else 0 := by
  rw [uplinkMeasure_def]
  have h := integral_mul_conj_sub_properComplexGaussianMeasure 0
    (posSemidef_uplinkCovarianceMatrix hδ hD) i j
  simpa using h

/-- Second moment $\mathbb{E}[\|z_i\|^2]$ of coordinate $i$ under `uplinkMeasure`. -/
@[simp]
theorem integral_norm_sq_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (i : UplinkRVIdx M K) :
    ∫ z, ‖z i‖ ^ 2 ∂uplinkMeasure δSq D = uplinkVariance δSq D i := by
  rw [uplinkMeasure_def]
  have h := integral_norm_sq_sub_eval_properComplexGaussianMeasure 0
    (posSemidef_uplinkCovarianceMatrix hδ hD) i
  simpa using h

/-- Fourth-order proper complex Wick identity
$\mathbb{E}[z_i \overline{z_j} z_k \overline{z_l}] = C_{ij} C_{kl} + C_{il} C_{kj}$ under
`uplinkMeasure`. -/
theorem integral_four_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (i j k l : UplinkRVIdx M K) :
    ∫ z, z i * star (z j) * (z k * star (z l)) ∂uplinkMeasure δSq D =
      (if i = j then (uplinkVariance δSq D i : ℂ) else 0) *
        (if k = l then (uplinkVariance δSq D k : ℂ) else 0) +
      (if i = l then (uplinkVariance δSq D i : ℂ) else 0) *
        (if k = j then (uplinkVariance δSq D k : ℂ) else 0) := by
  rw [uplinkMeasure_def]
  have h := integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent
    0 (posSemidef_uplinkCovarianceMatrix hδ hD) ![i, k] ![j, l]
  simp only [Pi.zero_apply, sub_zero, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have heq :
      (fun z : UplinkRVIdx M K → ℂ ↦ z i * z k * (star (z j) * star (z l))) =
        fun z ↦ z i * star (z j) * (z k * star (z l)) := by
    ext z
    ring
  rw [heq, Matrix.permanent_succ_column _ 0, Fin.sum_univ_two] at h
  simp only [Matrix.permanent_unique, Matrix.submatrix_apply, Fin.default_eq_zero,
    Fin.succAbove_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succAbove, Fin.castSucc_zero, Fin.isValue, ↓reduceIte,
    Fin.zero_lt_one, uplinkCovarianceMatrix_apply] at h
  exact h.trans (by ring)

/-! ### Channel Model and Uplink Received Signal -/

/-- Flat-fading wireless access channel coefficient $g_{mk} = \sqrt{\beta_{mk}} h_{mk}$ combining
large-scale fading $\beta_{mk}$ and small-scale fading $h_{mk}$. -/
noncomputable def channelGain (β_mk : ℝ) (h_mk : ℂ) : ℂ :=
  (Real.sqrt β_mk : ℂ) * h_mk

/-- Definitional expansion of `channelGain`. -/
theorem channelGain_def (β_mk : ℝ) (h_mk : ℂ) :
    channelGain β_mk h_mk = (Real.sqrt β_mk : ℂ) * h_mk := by rfl

/-- Squared modulus of a channel gain when $\beta_{mk} \ge 0$. -/
@[simp]
theorem norm_sq_channelGain {β_mk : ℝ} (hβ : 0 ≤ β_mk) (h_mk : ℂ) :
    ‖channelGain β_mk h_mk‖ ^ 2 = β_mk * ‖h_mk‖ ^ 2 := by
  rw [channelGain_def, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hβ]

/-- Channel gain random variable $g_{mk}(z) = \sqrt{\beta_{mk}} h_{mk}(z)$ on the joint uplink
probability space. -/
noncomputable def channelGainRV {M K : ℕ} (β : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K)
    (z : UplinkRVIdx M K → ℂ) : ℂ :=
  channelGain (β m k) (smallScaleFadingRV m k z)

/-- Definitional expansion of `channelGainRV`. -/
theorem channelGainRV_def {M K : ℕ} (β : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K)
    (z : UplinkRVIdx M K → ℂ) :
    channelGainRV β m k z = (Real.sqrt (β m k) : ℂ) * z (Sum.inl (m, k)) := by rfl

/-- The squared norm of `channelGainRV` is integrable under `uplinkMeasure`. -/
theorem integrable_norm_sq_channelGainRV {M K : ℕ} (β : Fin M → Fin K → ℝ)
    (δSq D : Fin M → ℝ) (m : Fin M) (k : Fin K) :
    Integrable (fun z ↦ ‖channelGainRV β m k z‖ ^ 2) (uplinkMeasure δSq D) := by
  have h : (fun z ↦ ‖channelGainRV β m k z‖ ^ 2) =
      fun z ↦ ‖(Real.sqrt (β m k) : ℂ)‖ ^ 2 * ‖z (Sum.inl (m, k))‖ ^ 2 := by
    ext z
    rw [channelGainRV_def, norm_mul, mul_pow]
  rw [h]
  exact (integrable_norm_sq_uplinkMeasure δSq D (Sum.inl (m, k))).const_mul _

/-- Each channel gain $g_{mk}$ has zero mean under `uplinkMeasure`. -/
@[simp]
theorem integral_channelGainRV {M K : ℕ} (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ)
    (m : Fin M) (k : Fin K) :
    ∫ z, channelGainRV β m k z ∂uplinkMeasure δSq D = 0 := by
  simp_rw [channelGainRV_def]
  rw [integral_const_mul, integral_eval_uplinkMeasure, mul_zero]

/-- Second moment $\mathbb{E}[|g_{mk}|^2] = \beta_{mk}$ of the channel gain between AP $m$ and
UE $k$. -/
@[simp]
theorem integral_norm_sq_channelGainRV {M K : ℕ} {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hβ : ∀ m k, 0 ≤ β m k) (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m)
    (m : Fin M) (k : Fin K) :
    ∫ z, ‖channelGainRV β m k z‖ ^ 2 ∂uplinkMeasure δSq D = β m k := by
  have h : (fun z ↦ ‖channelGainRV β m k z‖ ^ 2) =
      fun z ↦ β m k * ‖z (Sum.inl (m, k))‖ ^ 2 := by
    ext z
    exact norm_sq_channelGain (hβ m k) (z (Sum.inl (m, k)))
  rw [h, integral_const_mul, integral_norm_sq_uplinkMeasure hδ hD, uplinkVariance_inl, mul_one]

/-- Fourth moment $\mathbb{E}[|g_{mk}|^4] = 2 \beta_{mk}^2$ of a proper complex Gaussian channel
gain. -/
theorem integral_norm_pow_four_channelGainRV {M K : ℕ} {β : Fin M → Fin K → ℝ}
    {δSq D : Fin M → ℝ} (hβ : ∀ m k, 0 ≤ β m k) (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m)
    (m : Fin M) (k : Fin K) :
    ∫ z, ‖channelGainRV β m k z‖ ^ 4 ∂uplinkMeasure δSq D = 2 * (β m k) ^ 2 := by
  let idx : UplinkRVIdx M K := Sum.inl (m, k)
  have hfour := integral_four_uplinkMeasure hδ hD idx idx idx idx
  simp only [idx, ↓reduceIte, uplinkVariance_inl, Complex.ofReal_one, mul_one] at hfour
  have hcast :
      (fun z : UplinkRVIdx M K → ℂ ↦ ((‖z idx‖ ^ 4 : ℝ) : ℂ)) =
        fun z ↦ z idx * star (z idx) * (z idx * star (z idx)) := by
    ext z
    have hmul : z idx * star (z idx) = ((‖z idx‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, ← Complex.ofReal_mul]
    congr 1
    ring
  have hintC :
      Integrable (fun z : UplinkRVIdx M K → ℂ ↦ ((‖z idx‖ ^ 4 : ℝ) : ℂ))
        (uplinkMeasure δSq D) := by
    rw [hcast]
    exact integrable_four_uplinkMeasure δSq D idx idx idx idx
  have hnorm4 : ∫ z, ‖z idx‖ ^ 4 ∂uplinkMeasure δSq D = 2 := by
    calc
      ∫ z, ‖z idx‖ ^ 4 ∂uplinkMeasure δSq D =
          ∫ z, RCLike.re (((‖z idx‖ ^ 4 : ℝ) : ℂ)) ∂uplinkMeasure δSq D := by
        simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
      _ = RCLike.re (∫ z, ((‖z idx‖ ^ 4 : ℝ) : ℂ) ∂uplinkMeasure δSq D) :=
          integral_re hintC
      _ = 2 := by
          rw [hcast, hfour]
          norm_num
  have hgain4 : (fun z ↦ ‖channelGainRV β m k z‖ ^ 4) =
      fun z ↦ (β m k) ^ 2 * ‖z idx‖ ^ 4 := by
    ext z
    have h2 := norm_sq_channelGain (hβ m k) (z idx)
    calc
      ‖channelGainRV β m k z‖ ^ 4 = (‖channelGain (β m k) (z idx)‖ ^ 2) ^ 2 := by
        rw [channelGainRV_def, channelGain_def]; ring
      _ = (β m k * ‖z idx‖ ^ 2) ^ 2 := by rw [h2]
      _ = (β m k) ^ 2 * ‖z idx‖ ^ 4 := by ring
  rw [hgain4, integral_const_mul, hnorm4]
  ring

/-- Second moment $\mathbb{E}[|g_{mk'} g_{mk}^*|^2] = \beta_{mk'} \beta_{mk}$ of the product of
distinct users' channel gains at access point $m$. -/
theorem integral_norm_sq_mul_conj_channelGainRV_of_ne {M K : ℕ} {β : Fin M → Fin K → ℝ}
    {δSq D : Fin M → ℝ} (hβ : ∀ m k, 0 ≤ β m k) (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m)
    (m : Fin M) {k k' : Fin K} (hne : k' ≠ k) :
    ∫ z, ‖channelGainRV β m k' z * star (channelGainRV β m k z)‖ ^ 2 ∂uplinkMeasure δSq D =
      β m k' * β m k := by
  let idx' : UplinkRVIdx M K := Sum.inl (m, k')
  let idx : UplinkRVIdx M K := Sum.inl (m, k)
  have hidx_ne : idx' ≠ idx := by
    intro h
    exact hne (Prod.mk.inj (Sum.inl.inj h)).2
  have hfour := integral_four_uplinkMeasure hδ hD idx' idx' idx idx
  simp only [↓reduceIte, hidx_ne, zero_mul, add_zero] at hfour
  simp only [idx', idx, uplinkVariance_inl, Complex.ofReal_one, mul_one] at hfour
  have hcast :
      (fun z : UplinkRVIdx M K → ℂ ↦ ((‖z idx'‖ ^ 2 * ‖z idx‖ ^ 2 : ℝ) : ℂ)) =
        fun z ↦ z idx' * star (z idx') * (z idx * star (z idx)) := by
    ext z
    have h1 : z idx' * star (z idx') = ((‖z idx'‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : z idx * star (z idx) = ((‖z idx‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2, Complex.ofReal_mul]
  have hintC :
      Integrable (fun z : UplinkRVIdx M K → ℂ ↦ ((‖z idx'‖ ^ 2 * ‖z idx‖ ^ 2 : ℝ) : ℂ))
        (uplinkMeasure δSq D) := by
    rw [hcast]
    exact integrable_four_uplinkMeasure δSq D idx' idx' idx idx
  have hprod : ∫ z, ‖z idx'‖ ^ 2 * ‖z idx‖ ^ 2 ∂uplinkMeasure δSq D = 1 := by
    calc
      ∫ z, ‖z idx'‖ ^ 2 * ‖z idx‖ ^ 2 ∂uplinkMeasure δSq D =
          ∫ z, RCLike.re (((‖z idx'‖ ^ 2 * ‖z idx‖ ^ 2 : ℝ) : ℂ))
            ∂uplinkMeasure δSq D := by
        simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
      _ = RCLike.re
            (∫ z, ((‖z idx'‖ ^ 2 * ‖z idx‖ ^ 2 : ℝ) : ℂ) ∂uplinkMeasure δSq D) :=
          integral_re hintC
      _ = 1 := by
          rw [hcast, hfour]
          norm_num
  have hfun :
      (fun z ↦ ‖channelGainRV β m k' z * star (channelGainRV β m k z)‖ ^ 2) =
        fun z ↦ (β m k' * β m k) * (‖z idx'‖ ^ 2 * ‖z idx‖ ^ 2) := by
    ext z
    rw [norm_mul, norm_star, mul_pow, channelGainRV, channelGainRV,
      norm_sq_channelGain (hβ m k'), norm_sq_channelGain (hβ m k),
      smallScaleFadingRV_def, smallScaleFadingRV_def]
    ring
  rw [hfun, integral_const_mul, hprod, mul_one]

/-- Superimposed uplink received signal
$y_m = \sqrt{\rho_u} \sum_{k=1}^K \sqrt{\eta_k} g_{mk} q_k + \omega_m$ at access point $m$. -/
noncomputable def receivedSignal {K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ) (g_m q : Fin K → ℂ)
    (ω_m : ℂ) : ℂ :=
  (Real.sqrt ρ_u : ℂ) * (∑ k : Fin K, (Real.sqrt (η k) : ℂ) * g_m k * q k) + ω_m

/-- Definitional expansion of `receivedSignal`. -/
theorem receivedSignal_def {K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ) (g_m q : Fin K → ℂ) (ω_m : ℂ) :
    receivedSignal ρ_u η g_m q ω_m =
      (Real.sqrt ρ_u : ℂ) * (∑ k : Fin K, (Real.sqrt (η k) : ℂ) * g_m k * q k) + ω_m := by rfl

/-- Uplink received signal random variable $y_m(z)$ on the joint proper complex Gaussian space. -/
noncomputable def receivedSignalRV {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (m : Fin M) (z : UplinkRVIdx M K → ℂ) : ℂ :=
  receivedSignal ρ_u η (fun k ↦ channelGainRV β m k z) (fun k ↦ dataSymbolRV k z)
    (receiverNoiseRV m z)

/-- Definitional expansion of `receivedSignalRV`. -/
theorem receivedSignalRV_def {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (m : Fin M) (z : UplinkRVIdx M K → ℂ) :
    receivedSignalRV ρ_u η β m z =
      receivedSignal ρ_u η (fun k ↦ channelGainRV β m k z) (fun k ↦ dataSymbolRV k z)
        (receiverNoiseRV m z) := by rfl

/-- Signal-plus-fading component $\sqrt{\rho_u} \sum_{k=1}^K \sqrt{\eta_k} g_{mk} q_k$ of the
uplink received signal at access point $m$. -/
private noncomputable def receivedSignalDataPart {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (m : Fin M) (z : UplinkRVIdx M K → ℂ) : ℂ :=
  ∑ k : Fin K, ((Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k) : ℝ) : ℂ) *
    (z (Sum.inl (m, k)) * z (Sum.inr (Sum.inl k)))

private theorem receivedSignalRV_eq_dataPart_add_noise {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (m : Fin M) (z : UplinkRVIdx M K → ℂ) :
    receivedSignalRV ρ_u η β m z =
      receivedSignalDataPart ρ_u η β m z + z (Sum.inr (Sum.inr (Sum.inl m))) := by
  simp only [receivedSignalRV_def, receivedSignal_def, receivedSignalDataPart,
    channelGainRV_def, dataSymbolRV_def, receiverNoiseRV_def, Finset.mul_sum,
    Complex.ofReal_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem receivedSignalDataPart_neg {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (m : Fin M) (z : UplinkRVIdx M K → ℂ) :
    receivedSignalDataPart ρ_u η β m (-z) = receivedSignalDataPart ρ_u η β m z := by
  simp only [receivedSignalDataPart, Pi.neg_apply, neg_mul_neg]

private theorem integrable_receivedSignalDataPart_mul_conj_noise {M K : ℕ} (ρ_u : ℝ)
    (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (m : Fin M) :
    Integrable (fun z ↦
      receivedSignalDataPart ρ_u η β m z * star (z (Sum.inr (Sum.inr (Sum.inl m)))))
      (uplinkMeasure δSq D) := by
  simp only [receivedSignalDataPart, Finset.sum_mul]
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have h3 := integrable_three_uplinkMeasure δSq D
    (Sum.inl (m, k)) (Sum.inr (Sum.inr (Sum.inl m))) (Sum.inr (Sum.inl k))
  have hcongr :
      (fun z : UplinkRVIdx M K → ℂ ↦
        ((Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k) : ℝ) : ℂ) *
          (z (Sum.inl (m, k)) * z (Sum.inr (Sum.inl k))) *
          star (z (Sum.inr (Sum.inr (Sum.inl m))))) =
      fun z ↦
        ((Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k) : ℝ) : ℂ) *
          (z (Sum.inl (m, k)) * star (z (Sum.inr (Sum.inr (Sum.inl m)))) *
            z (Sum.inr (Sum.inl k))) := by
    ext z
    ring
  rw [hcongr]
  exact h3.const_mul _

private theorem receivedSignalDataPart_norm_sq_eq_double_sum {M K : ℕ} (ρ_u : ℝ)
    (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) (m : Fin M) (z : UplinkRVIdx M K → ℂ) :
    ((‖receivedSignalDataPart ρ_u η β m z‖ ^ 2 : ℝ) : ℂ) =
      ∑ k : Fin K, ∑ k' : Fin K,
        (((Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k) : ℝ) : ℂ) *
          star (((Real.sqrt ρ_u * Real.sqrt (η k') * Real.sqrt (β m k') : ℝ) : ℂ))) *
          (z (Sum.inl (m, k)) * star (z (Sum.inl (m, k'))) *
            (z (Sum.inr (Sum.inl k)) * star (z (Sum.inr (Sum.inl k'))))) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
    receivedSignalDataPart, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  simp only [star_mul]
  ring

private theorem integrable_norm_sq_receivedSignalDataPart {M K : ℕ} (ρ_u : ℝ) (η : Fin K → ℝ)
    (β : Fin M → Fin K → ℝ) (δSq D : Fin M → ℝ) (m : Fin M) :
    Integrable (fun z ↦ ‖receivedSignalDataPart ρ_u η β m z‖ ^ 2)
      (uplinkMeasure δSq D) := by
  let c : Fin K → ℂ := fun k ↦ ((Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k) : ℝ) : ℂ)
  have hterm (k k' : Fin K) :
      Integrable (fun z : UplinkRVIdx M K → ℂ ↦
        (c k * star (c k')) *
          (z (Sum.inl (m, k)) * star (z (Sum.inl (m, k'))) *
            (z (Sum.inr (Sum.inl k)) * star (z (Sum.inr (Sum.inl k'))))))
        (uplinkMeasure δSq D) :=
    (integrable_four_uplinkMeasure δSq D
      (Sum.inl (m, k)) (Sum.inl (m, k'))
      (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl k'))).const_mul _
  have hsum :
      Integrable (fun z : UplinkRVIdx M K → ℂ ↦
        ∑ k : Fin K, ∑ k' : Fin K,
          (c k * star (c k')) *
            (z (Sum.inl (m, k)) * star (z (Sum.inl (m, k'))) *
              (z (Sum.inr (Sum.inl k)) * star (z (Sum.inr (Sum.inl k'))))))
        (uplinkMeasure δSq D) :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun k' _ ↦ hterm k k'
  have hC :
      Integrable (fun z ↦ ((‖receivedSignalDataPart ρ_u η β m z‖ ^ 2 : ℝ) : ℂ))
        (uplinkMeasure δSq D) := by
    simpa only [receivedSignalDataPart_norm_sq_eq_double_sum] using hsum
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hC.re

private theorem integral_norm_sq_receivedSignalDataPart {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (m : Fin M) :
    ∫ z, ‖receivedSignalDataPart ρ_u η β m z‖ ^ 2 ∂uplinkMeasure δSq D =
      ρ_u * ∑ k : Fin K, η k * β m k := by
  let c : Fin K → ℂ := fun k ↦ ((Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k) : ℝ) : ℂ)
  have hterm_int (k k' : Fin K) :
      Integrable (fun z : UplinkRVIdx M K → ℂ ↦
        (c k * star (c k')) *
          (z (Sum.inl (m, k)) * star (z (Sum.inl (m, k'))) *
            (z (Sum.inr (Sum.inl k)) * star (z (Sum.inr (Sum.inl k'))))))
        (uplinkMeasure δSq D) :=
    (integrable_four_uplinkMeasure δSq D
      (Sum.inl (m, k)) (Sum.inl (m, k'))
      (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl k'))).const_mul _
  have hterm_eval (k k' : Fin K) :
      ∫ z, (c k * star (c k')) *
          (z (Sum.inl (m, k)) * star (z (Sum.inl (m, k'))) *
            (z (Sum.inr (Sum.inl k)) * star (z (Sum.inr (Sum.inl k')))))
          ∂uplinkMeasure δSq D =
        if k = k' then ((ρ_u * (η k * β m k) : ℝ) : ℂ) else 0 := by
    rw [integral_const_mul, integral_four_uplinkMeasure hδ hD]
    by_cases hkk : k = k'
    · subst hkk
      simp only [↓reduceIte, uplinkVariance_inl, uplinkVariance_inr_inl, Complex.ofReal_one,
        mul_one, reduceCtorEq, zero_mul, add_zero, c, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      congr 1
      calc
        (Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k)) *
            (Real.sqrt ρ_u * Real.sqrt (η k) * Real.sqrt (β m k)) =
          Real.sqrt ρ_u ^ 2 * (Real.sqrt (η k) ^ 2 * Real.sqrt (β m k) ^ 2) := by ring
        _ = ρ_u * (η k * β m k) := by
          rw [Real.sq_sqrt hρ, Real.sq_sqrt (hη k), Real.sq_sqrt (hβ m k)]
    · have h1 : (Sum.inl (m, k) : UplinkRVIdx M K) ≠ Sum.inl (m, k') := by
        intro h
        exact hkk (Prod.mk.inj (Sum.inl.inj h)).2
      simp only [h1, hkk, ↓reduceIte, reduceCtorEq, zero_mul, add_zero, mul_zero]
  have hsum_int :
      Integrable (fun z : UplinkRVIdx M K → ℂ ↦
        ∑ k : Fin K, ∑ k' : Fin K,
          (c k * star (c k')) *
            (z (Sum.inl (m, k)) * star (z (Sum.inl (m, k'))) *
              (z (Sum.inr (Sum.inl k)) * star (z (Sum.inr (Sum.inl k'))))))
        (uplinkMeasure δSq D) :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun k' _ ↦ hterm_int k k'
  have hC_int :
      Integrable (fun z ↦ ((‖receivedSignalDataPart ρ_u η β m z‖ ^ 2 : ℝ) : ℂ))
        (uplinkMeasure δSq D) := by
    simpa only [receivedSignalDataPart_norm_sq_eq_double_sum] using hsum_int
  have hcomplex :
      ∫ z, ((‖receivedSignalDataPart ρ_u η β m z‖ ^ 2 : ℝ) : ℂ) ∂uplinkMeasure δSq D =
        ((ρ_u * ∑ k : Fin K, η k * β m k : ℝ) : ℂ) := by
    simp_rw [receivedSignalDataPart_norm_sq_eq_double_sum]
    rw [integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ fun k' _ ↦ hterm_int k k')]
    simp_rw [integral_finsetSum _ (fun k' _ ↦ hterm_int _ k'), hterm_eval]
    simp [Finset.mul_sum]
  calc
    ∫ z, ‖receivedSignalDataPart ρ_u η β m z‖ ^ 2 ∂uplinkMeasure δSq D =
        ∫ z, RCLike.re (((‖receivedSignalDataPart ρ_u η β m z‖ ^ 2 : ℝ) : ℂ))
          ∂uplinkMeasure δSq D := by
      simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
    _ = RCLike.re
          (∫ z, ((‖receivedSignalDataPart ρ_u η β m z‖ ^ 2 : ℝ) : ℂ)
            ∂uplinkMeasure δSq D) := integral_re hC_int
    _ = ρ_u * ∑ k : Fin K, η k * β m k := by
        rw [hcomplex]
        simp

/-- Average power $\mathbb{E}[|y_m|^2] = \rho_u \sum_{k=1}^K \eta_k \beta_{mk} + \delta_m^2$ of
the uplink received signal at access point $m$. -/
theorem integral_norm_sq_receivedSignalRV {M K : ℕ} {ρ_u : ℝ} {η : Fin K → ℝ}
    {β : Fin M → Fin K → ℝ} {δSq D : Fin M → ℝ}
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (m : Fin M) :
    ∫ z, ‖receivedSignalRV ρ_u η β m z‖ ^ 2 ∂uplinkMeasure δSq D =
      ρ_u * (∑ k : Fin K, η k * β m k) + δSq m := by
  let S := receivedSignalDataPart ρ_u η β m
  let ω : (UplinkRVIdx M K → ℂ) → ℂ := fun z ↦ z (Sum.inr (Sum.inr (Sum.inl m)))
  have hnorm_add (a b : ℂ) : ‖a + b‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * (a * star b).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hexpand :
      (fun z ↦ ‖receivedSignalRV ρ_u η β m z‖ ^ 2) =
        fun z ↦ (‖S z‖ ^ 2 + ‖ω z‖ ^ 2) + 2 * (S z * star (ω z)).re := by
    ext z
    rw [receivedSignalRV_eq_dataPart_add_noise]
    exact hnorm_add (S z) (ω z)
  have hintS : Integrable (fun z ↦ ‖S z‖ ^ 2) (uplinkMeasure δSq D) :=
    integrable_norm_sq_receivedSignalDataPart ρ_u η β δSq D m
  have hintω : Integrable (fun z ↦ ‖ω z‖ ^ 2) (uplinkMeasure δSq D) :=
    integrable_norm_sq_uplinkMeasure δSq D (Sum.inr (Sum.inr (Sum.inl m)))
  have hintSω : Integrable (fun z ↦ ‖S z‖ ^ 2 + ‖ω z‖ ^ 2) (uplinkMeasure δSq D) :=
    hintS.add hintω
  have hintCross : Integrable (fun z ↦ 2 * (S z * star (ω z)).re) (uplinkMeasure δSq D) :=
    ((integrable_receivedSignalDataPart_mul_conj_noise ρ_u η β δSq D m).re).const_mul 2
  have hoddCross :
      ∫ z, 2 * (S z * star (ω z)).re ∂uplinkMeasure δSq D = 0 := by
    refine integral_odd_real_uplinkMeasure δSq D fun z ↦ ?_
    have hS : S (-z) = S z := receivedSignalDataPart_neg ρ_u η β m z
    have hω : star (ω (-z)) = -star (ω z) := by simp [ω]
    rw [hS, hω, mul_neg, Complex.neg_re, mul_neg]
  rw [hexpand, integral_add hintSω hintCross, integral_add hintS hintω, hoddCross, add_zero,
    integral_norm_sq_receivedSignalDataPart hρ hη hβ hδ hD m,
    integral_norm_sq_uplinkMeasure hδ hD (Sum.inr (Sum.inr (Sum.inl m))),
    uplinkVariance_inr_inr_inl]

/-! ### Product-Measure Factorization, Marginal Laws, and Independence -/

private lemma map_eval_zero_finOne_eq_complexGaussian1D {v : ℝ} (hv : 0 ≤ v) :
    (properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.diagonal fun _ : Fin 1 ↦ (v : ℂ))).map (fun w ↦ w 0) =
      InformationTheory.complexGaussian1D 0 v := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ : Fin 1 ↦ (v : ℂ)
  have hC : C.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i; simp [Complex.zero_le_real, hv]
  have hmap := map_comp_properComplexGaussianMeasure (0 : Fin 1 → ℂ) hC
    (fun _ : Unit ↦ (0 : Fin 1))
  have hcov : C.submatrix (fun _ : Unit ↦ (0 : Fin 1)) (fun _ : Unit ↦ (0 : Fin 1)) =
      Matrix.of fun _ _ : Unit ↦ (v : ℂ) := by
    ext i j
    simp [C]
  have hmean : (0 : Fin 1 → ℂ) ∘ (fun _ : Unit ↦ (0 : Fin 1)) = fun _ : Unit ↦ (0 : ℂ) := rfl
  rw [hcov, hmean] at hmap
  have hpush := congrArg (Measure.map (fun z : Unit → ℂ ↦ z ())) hmap
  rw [InformationTheory.complexGaussian1D_def 0 v, ← hpush,
    Measure.map_map (measurable_pi_apply ()) (by fun_prop)]
  rfl

private theorem properComplexGaussianMeasure_diagonal_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    properComplexGaussianMeasure (0 : ι → ℂ) (Matrix.diagonal fun i ↦ (d i : ℂ)) =
      Measure.pi fun i : ι ↦
        (properComplexGaussianMeasure (0 : Fin 1 → ℂ)
          (Matrix.diagonal fun _ : Fin 1 ↦ (d i : ℂ))).map (fun w ↦ w 0) := by
  let C : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hC : C.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    simp only [Pi.zero_apply, Complex.zero_le_real]
    exact hd i
  have hS : (complexGaussianRealCovariance C).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  let μ := multivariateGaussian (TauCeti.complexToRealEuclidean ι 0)
    (complexGaussianRealCovariance C)
  let X : ι → Bool → EuclideanSpace ℝ (ι ⊕ ι) → ℝ :=
    fun i b x ↦ bif b then x (Sum.inr i) else x (Sum.inl i)
  have hX_gauss : HasGaussianLaw (fun x i b ↦ X i b x) μ := by
    convert (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.pi fun b ↦
        bif b then EuclideanSpace.proj (Sum.inr i) else EuclideanSpace.proj (Sum.inl i)) using 1
    ext x i b
    cases b <;> rfl
  have hX_ind : iIndepFun (fun i x b ↦ X i b x) μ := by
    refine hX_gauss.iIndepFun_of_covariance_eval fun i j hij b c ↦ ?_
    cases b <;> cases c
    · simpa [X, μ, C, complexGaussianRealCovariance_inl_inl,
        Matrix.diagonal_apply, hij] using covariance_eval_multivariateGaussian
          (μ := TauCeti.complexToRealEuclidean ι 0) hS (Sum.inl i) (Sum.inl j)
    · simpa [X, μ, C, complexGaussianRealCovariance_inl_inr,
        Matrix.diagonal_apply, hij] using covariance_eval_multivariateGaussian
          (μ := TauCeti.complexToRealEuclidean ι 0) hS (Sum.inl i) (Sum.inr j)
    · simpa [X, μ, C, complexGaussianRealCovariance_inr_inl,
        Matrix.diagonal_apply, hij] using covariance_eval_multivariateGaussian
          (μ := TauCeti.complexToRealEuclidean ι 0) hS (Sum.inr i) (Sum.inl j)
    · simpa [X, μ, C, complexGaussianRealCovariance_inr_inr,
        Matrix.diagonal_apply, hij] using covariance_eval_multivariateGaussian
          (μ := TauCeti.complexToRealEuclidean ι 0) hS (Sum.inr i) (Sum.inr j)
  let combine : (Bool → ℝ) → ℂ := fun u ↦ (u false : ℂ) + (u true : ℂ) * Complex.I
  have hlaw_μ (i : ι) :
      HasLaw (fun x ↦ combine (fun b ↦ X i b x))
        ((properComplexGaussianMeasure (0 : Fin 1 → ℂ)
          (Matrix.diagonal fun _ : Fin 1 ↦ (d i : ℂ))).map (fun w ↦ w 0)) μ := by
    rw [show (fun x ↦ combine (fun b ↦ X i b x)) =
        (fun z : ι → ℂ ↦ z i) ∘ (TauCeti.complexToRealEuclidean ι).symm by
      ext x
      simp [combine, X, TauCeti.complexToRealEuclidean_symm_apply]]
    refine ⟨((measurable_pi_apply i).comp
      (TauCeti.complexToRealEuclidean ι).symm.continuous.measurable).aemeasurable, ?_⟩
    have hc := map_comp_properComplexGaussianMeasure
      (0 : ι → ℂ) hC (fun _ : Fin 1 ↦ i)
    have hsub : C.submatrix (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i) =
        Matrix.diagonal fun _ : Fin 1 ↦ (d i : ℂ) := by
      ext a b
      fin_cases a
      fin_cases b
      simp [C]
    rw [show (0 : ι → ℂ) ∘ (fun _ : Fin 1 ↦ i) = 0 from rfl, hsub] at hc
    rw [← Measure.map_map (measurable_pi_apply i)
        (TauCeti.complexToRealEuclidean ι).symm.continuous.measurable,
      ← properComplexGaussianMeasure_def (0 : ι → ℂ) C,
      ← hc, Measure.map_map (measurable_pi_apply 0) (by fun_prop)]
    rfl
  have hpi := ((hX_ind.comp (fun _ ↦ combine) (fun _ ↦ by fun_prop)).hasLaw_pi hlaw_μ).map_eq
  rw [show (fun x i ↦ combine (fun b ↦ X i b x)) = (TauCeti.complexToRealEuclidean ι).symm by
    ext x i
    simp [combine, X, TauCeti.complexToRealEuclidean_symm_apply]] at hpi
  exact (properComplexGaussianMeasure_def (0 : ι → ℂ) C).trans hpi

/-- Product-measure factorization of the joint uplink proper complex Gaussian law
`uplinkMeasure δSq D` into independent one-dimensional centered proper complex Gaussian
coordinates `InformationTheory.complexGaussian1D 0 (uplinkVariance δSq D i)`. -/
theorem uplinkMeasure_eq_pi {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) :
    uplinkMeasure (K := K) δSq D =
      Measure.pi fun i : UplinkRVIdx M K ↦
        InformationTheory.complexGaussian1D 0 (uplinkVariance δSq D i) := by
  rw [uplinkMeasure_def, uplinkCovarianceMatrix_def,
    properComplexGaussianMeasure_diagonal_eq_pi (uplinkVariance_nonneg hδ hD)]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  exact map_eval_zero_finOne_eq_complexGaussian1D (uplinkVariance_nonneg hδ hD i)

/-- All coordinate random variables `z ↦ z i` for `i : UplinkRVIdx M K` are mutually
independent under `uplinkMeasure δSq D`. -/
theorem iIndepFun_eval_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) :
    iIndepFun (fun i (z : UplinkRVIdx M K → ℂ) ↦ z i) (uplinkMeasure (K := K) δSq D) := by
  rw [uplinkMeasure_eq_pi hδ hD]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Marginal law of coordinate `i : UplinkRVIdx M K` under `uplinkMeasure δSq D`. -/
theorem map_eval_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (i : UplinkRVIdx M K) :
    (uplinkMeasure (K := K) δSq D).map (fun z ↦ z i) =
      InformationTheory.complexGaussian1D 0 (uplinkVariance δSq D i) := by
  rw [uplinkMeasure_eq_pi hδ hD]
  exact (measurePreserving_eval
    (fun j : UplinkRVIdx M K ↦ InformationTheory.complexGaussian1D 0 (uplinkVariance δSq D j))
    i).map_eq

/-- Marginal law $h_{mk} \sim \mathcal{CN}(0, 1)$ of the small-scale fading coefficient
`smallScaleFadingRV m k` under `uplinkMeasure δSq D`. -/
theorem map_smallScaleFadingRV_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (m : Fin M) (k : Fin K) :
    (uplinkMeasure (K := K) δSq D).map (smallScaleFadingRV m k) =
      InformationTheory.complexGaussian1D 0 1 := by
  have hfun : smallScaleFadingRV (M := M) (K := K) m k = fun z ↦ z (Sum.inl (m, k)) :=
    funext (smallScaleFadingRV_def m k)
  rw [hfun]
  simpa using map_eval_uplinkMeasure (K := K) hδ hD (Sum.inl (m, k))

/-- `HasLaw` witness for $h_{mk} \sim \mathcal{CN}(0, 1)$ under `uplinkMeasure δSq D`. -/
theorem hasLaw_smallScaleFadingRV_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (m : Fin M) (k : Fin K) :
    HasLaw (smallScaleFadingRV m k)
      (InformationTheory.complexGaussian1D 0 1)
      (uplinkMeasure (K := K) δSq D) :=
  ⟨(measurable_pi_apply _).aemeasurable, map_smallScaleFadingRV_uplinkMeasure hδ hD m k⟩

/-- Marginal law $q_k \sim \mathcal{CN}(0, 1)$ of the transmitted user data symbol
`dataSymbolRV k` under `uplinkMeasure δSq D`. -/
theorem map_dataSymbolRV_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    (uplinkMeasure (K := K) δSq D).map (dataSymbolRV k) =
      InformationTheory.complexGaussian1D 0 1 := by
  have hfun : dataSymbolRV (M := M) (K := K) k = fun z ↦ z (Sum.inr (Sum.inl k)) :=
    funext (dataSymbolRV_def k)
  rw [hfun]
  simpa using map_eval_uplinkMeasure (K := K) hδ hD (Sum.inr (Sum.inl k))

/-- `HasLaw` witness for $q_k \sim \mathcal{CN}(0, 1)$ under `uplinkMeasure δSq D`. -/
theorem hasLaw_dataSymbolRV_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (k : Fin K) :
    HasLaw (dataSymbolRV k)
      (InformationTheory.complexGaussian1D 0 1)
      (uplinkMeasure (K := K) δSq D) :=
  ⟨(measurable_pi_apply _).aemeasurable, map_dataSymbolRV_uplinkMeasure hδ hD k⟩

/-- Marginal law $\omega_m \sim \mathcal{CN}(0, \delta_m^2)$ of the receiver thermal noise
`receiverNoiseRV m` under `uplinkMeasure δSq D`. -/
theorem map_receiverNoiseRV_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (m : Fin M) :
    (uplinkMeasure (K := K) δSq D).map (receiverNoiseRV m) =
      InformationTheory.complexGaussian1D 0 (δSq m) := by
  have hfun : receiverNoiseRV (M := M) (K := K) m = fun z ↦ z (Sum.inr (Sum.inr (Sum.inl m))) :=
    funext (receiverNoiseRV_def m)
  rw [hfun]
  simpa using map_eval_uplinkMeasure (K := K) hδ hD (Sum.inr (Sum.inr (Sum.inl m)))

/-- `HasLaw` witness for $\omega_m \sim \mathcal{CN}(0, \delta_m^2)$ under
`uplinkMeasure δSq D`. -/
theorem hasLaw_receiverNoiseRV_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (m : Fin M) :
    HasLaw (receiverNoiseRV m)
      (InformationTheory.complexGaussian1D 0 (δSq m))
      (uplinkMeasure (K := K) δSq D) :=
  ⟨(measurable_pi_apply _).aemeasurable, map_receiverNoiseRV_uplinkMeasure hδ hD m⟩

/-- Marginal law $n_m \sim \mathcal{CN}(0, D_m)$ of the quantization noise
`quantizationNoiseRV m` under `uplinkMeasure δSq D`. -/
theorem map_quantizationNoiseRV_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (m : Fin M) :
    (uplinkMeasure (K := K) δSq D).map (quantizationNoiseRV m) =
      InformationTheory.complexGaussian1D 0 (D m) := by
  have hfun :
      quantizationNoiseRV (M := M) (K := K) m = fun z ↦ z (Sum.inr (Sum.inr (Sum.inr m))) :=
    funext (quantizationNoiseRV_def m)
  rw [hfun]
  simpa using map_eval_uplinkMeasure (K := K) hδ hD (Sum.inr (Sum.inr (Sum.inr m)))

/-- `HasLaw` witness for $n_m \sim \mathcal{CN}(0, D_m)$ under `uplinkMeasure δSq D`. -/
theorem hasLaw_quantizationNoiseRV_uplinkMeasure {M K : ℕ} {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (m : Fin M) :
    HasLaw (quantizationNoiseRV m)
      (InformationTheory.complexGaussian1D 0 (D m))
      (uplinkMeasure (K := K) δSq D) :=
  ⟨(measurable_pi_apply _).aemeasurable, map_quantizationNoiseRV_uplinkMeasure hδ hD m⟩

/-- The family of uplink received signals $(y_m)_{m=1}^M$ is independent of the family of
fronthaul quantization noises $(n_m)_{m=1}^M$ under `uplinkMeasure δSq D`. -/
theorem indepFun_receivedSignalRV_family_quantizationNoiseRV {M K : ℕ} (ρ_u : ℝ)
    (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) :
    IndepFun (fun z m ↦ receivedSignalRV ρ_u η β m z)
      (fun z m ↦ quantizationNoiseRV m z) (uplinkMeasure (K := K) δSq D) := by
  let T : Finset (UplinkRVIdx M K) :=
    Finset.univ.image fun m : Fin M ↦ Sum.inr (Sum.inr (Sum.inr m))
  let S : Finset (UplinkRVIdx M K) := Finset.univ \ T
  have hST : Disjoint S T := Finset.sdiff_disjoint
  have h_inl (m : Fin M) (k : Fin K) : (Sum.inl (m, k) : UplinkRVIdx M K) ∈ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [T]⟩
  have h_inr_inl (k : Fin K) : (Sum.inr (Sum.inl k) : UplinkRVIdx M K) ∈ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [T]⟩
  have h_inr_inr_inl (m : Fin M) : (Sum.inr (Sum.inr (Sum.inl m)) : UplinkRVIdx M K) ∈ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [T]⟩
  have h_inr_inr_inr (m : Fin M) : (Sum.inr (Sum.inr (Sum.inr m)) : UplinkRVIdx M K) ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_univ m)
  have hST_indep :
      IndepFun (fun z (i : S) ↦ z i) (fun z (i : T) ↦ z i) (uplinkMeasure (K := K) δSq D) :=
    (iIndepFun_eval_uplinkMeasure hδ hD).indepFun_finset S T hST fun i ↦ measurable_pi_apply i
  let φ : (S → ℂ) → Fin M → ℂ := fun u m ↦
    receivedSignal ρ_u η
      (fun k ↦ channelGain (β m k) (u ⟨Sum.inl (m, k), h_inl m k⟩))
      (fun k ↦ u ⟨Sum.inr (Sum.inl k), h_inr_inl k⟩)
      (u ⟨Sum.inr (Sum.inr (Sum.inl m)), h_inr_inr_inl m⟩)
  let ψ : (T → ℂ) → Fin M → ℂ := fun v m ↦
    v ⟨Sum.inr (Sum.inr (Sum.inr m)), h_inr_inr_inr m⟩
  have hφ : Measurable φ := by
    refine Measurable.of_eval fun m ↦ ?_
    simp only [φ, receivedSignal_def, channelGain_def]
    refine Measurable.add ?_ (measurable_pi_apply _)
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact Measurable.mul
      (((measurable_pi_apply _).const_mul _).const_mul _)
      (measurable_pi_apply _)
  have hψ : Measurable ψ :=
    Measurable.of_eval fun m ↦ measurable_pi_apply _
  exact hST_indep.comp hφ hψ

/-- At each access point $m$, the received signal $y_m$ is independent of the quantization noise
$n_m$ under `uplinkMeasure δSq D`. -/
theorem indepFun_receivedSignalRV_quantizationNoiseRV {M K : ℕ} (ρ_u : ℝ)
    (η : Fin K → ℝ) (β : Fin M → Fin K → ℝ) {δSq D : Fin M → ℝ}
    (hδ : ∀ m, 0 ≤ δSq m) (hD : ∀ m, 0 ≤ D m) (m : Fin M) :
    IndepFun (receivedSignalRV ρ_u η β m) (quantizationNoiseRV m)
      (uplinkMeasure (K := K) δSq D) :=
  (indepFun_receivedSignalRV_family_quantizationNoiseRV ρ_u η β hδ hD).comp
    (measurable_pi_apply m) (measurable_pi_apply m)

end Papers.arxiv_2011_08511
