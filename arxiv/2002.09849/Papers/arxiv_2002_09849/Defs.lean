module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwei Zhang, Yong Zeng, Rui Zhang,
   "Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization",
   arXiv:2002.09849 (v1), https://arxiv.org/abs/2002.09849. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Multi-Antenna UAV Data Harvesting: System Model and Problem Formulations

Core carriers, physical-layer signal model, rate approximations, optimization problems, and
propulsion energy model for *Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication
Optimization* by Jingwei Zhang, Yong Zeng, and Rui Zhang (`arXiv:2002.09849v1`).

All declarations live in `namespace Papers.arxiv_2002_09849` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Geometry and large-scale channel model (`Section II-A`, eqs. (1)–(3))**:
  - `PlanePos`: horizontal position carrier `EuclideanSpace ℝ (Fin 2)`.
  - `to3DPos`, `uavDist`, `pathLossGain`, `refSNR`: 3D embedding `[d_k^T, 0]^T` and
    `[q[n]^T, z[n]]^T`, 3D link distance `d_k[n] = √(z[n]^2 + ‖q[n] - d_k‖^2)`, large-scale
    channel power gain `β_k[n] = β_0 d_k[n]^{-α}`, and reference SNR `γ_0 = β_0 / σ^2`.
  - `losVec`, `ricianSmallScale`, `channelVec`, `ricianSmallScaleMeasure`: unit-modulus LoS
    steering vector `ḡ_k[n] = [e^{j θ_{k,1}[n]}, ..., e^{j θ_{k,M}[n]}]^T`, Rician small-scale
    fading `g_k[n]`, baseband channel `h_k[n] = √(β_k[n]) g_k[n]`, and proper complex Gaussian
    Rician measure via `TauCeti.Probability.properComplexGaussianMeasure`.
- **Scheduling, uplink signal model, and ZF/MRC beamforming (`Section II-A`, eqs. (4)–(10))**:
  - `IsBinarySchedule`, `activeUsers`, `numActiveUsers`: binary scheduling indicators
    `a_k[n] ∈ {0, 1}`, active sensor set `𝒦_n`, and active count `K_n = |𝒦_n|`.
  - `activeChannelMatrix`, `rxSignal`, `zfRawMatrix`, `zfBeamVec`, `mrcBeamVec`: active channel
    matrix `H[n]`, uplink received signal `y[n]`, unnormalized ZF pseudo-inverse
    `W̄[n] = H[n] (H[n]^H H[n])⁻¹`, unit-norm ZF beamformer `w_k[n]`, and MRC beamformer.
  - `beamSNR`, `zfSNRFormula`, `ergodicSlotRate`, `ergodicAvgRate`: post-combining SNR `γ_k[n]`,
    inverse-Gram SNR formula, ergodic slot rate `R_k[n]`, and horizon-averaged rate `R̄_k`.
  - `muxGain`, `approxSlotRate`, `approxAvgRate`: spatial multiplexing gain `κ_n` (`M` for
    `K_n = 1`, `M - K_n` for `K_n ≥ 2`), closed-form rate `r_k[n]`, and average rate `r̄_k`.
- **Optimization formulations (`Section II-B`, `Section III`, `Section IV`, eqs. (11)–(37))**:
  - `IsFeasibleP2`, `IsOptimalP2`, `IsFeasibleP1`, `IsOptimalP1`: relaxed problem `(P2)` and
    speed/endpoint-constrained problem `(P1)`, plus `IsMRCFeasible`.
  - `IsFeasibleTimeSharingP2`: continuous time-sharing relaxation of `(P2)` over finite hovering
    mode ensembles.
  - `IsFeasibleP21`, `IsFeasibleRepairedP21`: hovering-duration LP `(P2.1)` (eqs. (32a)–(32c))
    and its power-constrained repair.
  - `IsFeasibleP3`, `IsOptimalP3`, `IsFeasibleP4`: BCD subproblems `(P3)` and `(P4)`.
- **Rotary-wing UAV propulsion power and energy (`Section V`, eq. (38))**:
  - `PropulsionParams`, `defaultPropulsionParams`, `uavHorizSpeed`, `propulsionPower`,
    `propulsionEnergy`.

## Source correspondence

- `arXiv:2002.09849v1`, Section II-A (`paper.tex:241–365`), Section II-B (`paper.tex:366–401`),
  Section III-C (`paper.tex:528–565`), Section IV-B/C (`paper.tex:601–665`), and Section V
  (`paper.tex:691–830`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for documented mathematical observations regarding
eq. (4), eq. (13), finite-`N` `(P2)` duality, eq. (25) scaling, problem `(P2.1)`, Appendix
line 930 (`(D3)`), and `(P4)` constraint `(34a)`, all paired with compiling counterexamples and
adjusted formulations in the downstream modules.
-/

public section

namespace Papers.arxiv_2002_09849

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix ComplexConjugate

/-! ### 1. Spatial Geometry and Large-Scale Channel Model (Section II-A, eqs. (1)–(3)) -/

/-- Horizontal position carrier in `ℝ²` equipped with the Euclidean `ℓ₂` norm. -/
abbrev PlanePos : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional Cartesian position carrier in `ℝ³` equipped with the Euclidean `ℓ₂` norm. -/
abbrev SpacePos : Type := EuclideanSpace ℝ (Fin 3)

/-- Embeds a horizontal coordinate `q = [x, y]^T` and altitude `z` into 3D space `[x, y, z]^T`. -/
noncomputable def to3DPos (q : PlanePos) (z : ℝ) : SpacePos :=
  WithLp.toLp 2 ![q 0, q 1, z]

theorem to3DPos_def (q : PlanePos) (z : ℝ) :
    to3DPos q z = WithLp.toLp 2 ![q 0, q 1, z] := by rfl

@[simp, grind =]
theorem to3DPos_zero (q : PlanePos) (z : ℝ) : to3DPos q z 0 = q 0 := by rfl

@[simp, grind =]
theorem to3DPos_one (q : PlanePos) (z : ℝ) : to3DPos q z 1 = q 1 := by rfl

@[simp, grind =]
theorem to3DPos_two (q : PlanePos) (z : ℝ) : to3DPos q z 2 = z := by rfl

/-- Euclidean link distance `d_k[n] = √(z^2 + ‖q - d_k‖^2)` between UAV horizontal position `q` at
altitude `z` and ground sensor `d_k` at altitude `0` (eq. (1)). -/
noncomputable def uavDist (q d : PlanePos) (z : ℝ) : ℝ :=
  Real.sqrt (z ^ 2 + ‖q - d‖ ^ 2)

theorem uavDist_def (q d : PlanePos) (z : ℝ) :
    uavDist q d z = Real.sqrt (z ^ 2 + ‖q - d‖ ^ 2) := by rfl

@[simp, grind =]
theorem uavDist_apply (q d : PlanePos) (z : ℝ) :
    uavDist q d z = Real.sqrt (z ^ 2 + ‖q - d‖ ^ 2) := by rfl

/-- The formula `√(z^2 + ‖q - d‖^2)` coincides with the 3D Euclidean distance between
`[q^T, z]^T` and `[d^T, 0]^T`. -/
theorem uavDist_eq_norm_to3DPos (q d : PlanePos) (z : ℝ) :
    uavDist q d z = ‖to3DPos q z - to3DPos d 0‖ := by
  rw [uavDist_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, to3DPos_zero, to3DPos_one, to3DPos_two, sub_zero, Real.norm_eq_abs,
    sq_abs]
  ring

/-- `uavDist` is always nonnegative. -/
theorem uavDist_nonneg (q d : PlanePos) (z : ℝ) : 0 ≤ uavDist q d z :=
  Real.sqrt_nonneg _

/-- `uavDist` is strictly positive whenever the altitude `z` is nonzero. -/
theorem uavDist_pos_of_ne_zero (q d : PlanePos) {z : ℝ} (hz : z ≠ 0) : 0 < uavDist q d z := by
  rw [uavDist_def]
  apply Real.sqrt_pos.mpr
  have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
  have hn2 : 0 ≤ ‖q - d‖ ^ 2 := sq_nonneg _
  linarith

/-- Squared link distance `d_k[n]^2 = z^2 + ‖q - d_k‖^2`. -/
@[grind =]
theorem sq_uavDist (q d : PlanePos) (z : ℝ) :
    uavDist q d z ^ 2 = z ^ 2 + ‖q - d‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Raising `uavDist q d z` to a real path-loss exponent `α` equals `(z^2 + ‖q - d‖^2)^{α / 2}`. -/
theorem uavDist_rpow (q d : PlanePos) (z α : ℝ) :
    uavDist q d z ^ α = (z ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2) := by
  rw [uavDist_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- Large-scale channel power gain `β_k[n] = β_0 d_k[n]^{-α}` (eq. (3)). -/
noncomputable def pathLossGain (β₀ α : ℝ) (q d : PlanePos) (z : ℝ) : ℝ :=
  β₀ * (uavDist q d z) ^ (-α)

theorem pathLossGain_def (β₀ α : ℝ) (q d : PlanePos) (z : ℝ) :
    pathLossGain β₀ α q d z = β₀ * (uavDist q d z) ^ (-α) := by rfl

@[simp, grind =]
theorem pathLossGain_apply (β₀ α : ℝ) (q d : PlanePos) (z : ℝ) :
    pathLossGain β₀ α q d z = β₀ * (uavDist q d z) ^ (-α) := by rfl

/-- Equivalent division form `β_k[n] = β_0 / (z^2 + ‖q - d‖^2)^{α / 2}` for `z ≠ 0`. -/
theorem pathLossGain_eq_div (β₀ α : ℝ) (q d : PlanePos) {z : ℝ} (hz : z ≠ 0) :
    pathLossGain β₀ α q d z = β₀ / (z ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2) := by
  have hd : 0 < uavDist q d z := uavDist_pos_of_ne_zero q d hz
  rw [pathLossGain_def, Real.rpow_neg hd.le, ← div_eq_mul_inv, uavDist_rpow]

/-- Positivity of `pathLossGain` when `β₀ > 0` and `z ≠ 0`. -/
theorem pathLossGain_pos {β₀ : ℝ} (hβ₀ : 0 < β₀) (α : ℝ) (q d : PlanePos) {z : ℝ} (hz : z ≠ 0) :
    0 < pathLossGain β₀ α q d z := by
  rw [pathLossGain_def]
  exact mul_pos hβ₀ (Real.rpow_pos_of_pos (uavDist_pos_of_ne_zero q d hz) _)

/-- Reference signal-to-noise ratio `γ_0 = β_0 / σ^2` at `d_0 = 1` m (line 347). -/
noncomputable def refSNR (β₀ σSq : ℝ) : ℝ :=
  β₀ / σSq

theorem refSNR_def (β₀ σSq : ℝ) : refSNR β₀ σSq = β₀ / σSq := by rfl

@[simp, grind =]
theorem refSNR_apply (β₀ σSq : ℝ) : refSNR β₀ σSq = β₀ / σSq := by rfl

/-! ### 2. Rician Small-Scale Fading and Multi-Antenna Channels (Section II-A, eqs. (2)–(4)) -/

/-- Unit-modulus LoS steering vector `ḡ_k = [e^{j θ_1}, ..., e^{j θ_M}]^T` across `M` UAV antennas
(line 280). -/
noncomputable def losVec {M : ℕ} (θ : Fin M → ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (Complex.I * (θ m : ℂ))

theorem losVec_def {M : ℕ} (θ : Fin M → ℝ) :
    losVec θ = fun m ↦ Complex.exp (Complex.I * (θ m : ℂ)) := by rfl

@[simp, grind =]
theorem losVec_apply {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    losVec θ m = Complex.exp (Complex.I * (θ m : ℂ)) := by rfl

/-- Each entry of `losVec θ` has unit modulus `‖e^{j θ_m}‖ = 1`. -/
@[grind =]
theorem norm_losVec_apply {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    ‖losVec θ m‖ = 1 := by
  rw [losVec_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (θ m)

/-- Normalized LoS steering vector `(1 / √M) [e^{j θ_1}, ..., e^{j θ_M}]^T` satisfying unit total
squared norm `∑ m, ‖v_m‖^2 = 1` for `M ≥ 1`. -/
noncomputable def unitNormLosVec {M : ℕ} (θ : Fin M → ℝ) : Fin M → ℂ :=
  fun m ↦ (1 / Real.sqrt (M : ℝ) : ℝ) * losVec θ m

theorem unitNormLosVec_def {M : ℕ} (θ : Fin M → ℝ) :
    unitNormLosVec θ = fun m ↦ (1 / Real.sqrt (M : ℝ) : ℝ) * losVec θ m := by rfl

@[simp, grind =]
theorem unitNormLosVec_apply {M : ℕ} (θ : Fin M → ℝ) (m : Fin M) :
    unitNormLosVec θ m = (1 / Real.sqrt (M : ℝ) : ℝ) * losVec θ m := by rfl

/-- Rician small-scale fading vector `g_k = √(G / (G + 1)) ḡ_k + √(1 / (G + 1)) g̃_k` (eq. (4)). -/
noncomputable def ricianSmallScale {M : ℕ} (G : ℝ) (gBar gTilde : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ (Real.sqrt (G / (G + 1)) : ℂ) * gBar m + (Real.sqrt (1 / (G + 1)) : ℂ) * gTilde m

theorem ricianSmallScale_def {M : ℕ} (G : ℝ) (gBar gTilde : Fin M → ℂ) :
    ricianSmallScale G gBar gTilde =
      fun m ↦ (Real.sqrt (G / (G + 1)) : ℂ) * gBar m +
        (Real.sqrt (1 / (G + 1)) : ℂ) * gTilde m := by rfl

@[simp, grind =]
theorem ricianSmallScale_apply {M : ℕ} (G : ℝ) (gBar gTilde : Fin M → ℂ) (m : Fin M) :
    ricianSmallScale G gBar gTilde m =
      (Real.sqrt (G / (G + 1)) : ℂ) * gBar m + (Real.sqrt (1 / (G + 1)) : ℂ) * gTilde m := by rfl

/-- Baseband complex channel vector `h_k = √β_k g_k` (eq. (2)). -/
noncomputable def channelVec {M : ℕ} (β : ℝ) (g : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ (Real.sqrt β : ℂ) * g m

theorem channelVec_def {M : ℕ} (β : ℝ) (g : Fin M → ℂ) :
    channelVec β g = fun m ↦ (Real.sqrt β : ℂ) * g m := by rfl

@[simp, grind =]
theorem channelVec_apply {M : ℕ} (β : ℝ) (g : Fin M → ℂ) (m : Fin M) :
    channelVec β g m = (Real.sqrt β : ℂ) * g m := by rfl

/-- Proper complex Gaussian law `𝒞𝒩(√(G/(G+1)) ḡ, (1/(G+1)) I_M)` of a single sensor's Rician
small-scale fading vector `g_k` when `g̃_k ~ 𝒞𝒩(0, I_M)` (eq. (4)). -/
noncomputable def ricianSmallScaleMeasure {M : ℕ} (G : ℝ) (gBar : Fin M → ℂ) :
    Measure (Fin M → ℂ) :=
  properComplexGaussianMeasure
    (fun m ↦ (Real.sqrt (G / (G + 1)) : ℂ) * gBar m)
    (((1 / (G + 1) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))

theorem ricianSmallScaleMeasure_def {M : ℕ} (G : ℝ) (gBar : Fin M → ℂ) :
    ricianSmallScaleMeasure G gBar =
      properComplexGaussianMeasure
        (fun m ↦ (Real.sqrt (G / (G + 1)) : ℂ) * gBar m)
        (((1 / (G + 1) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by rfl

/-- Joint product distribution over a finite set of sensors `ι` with independent Rician fading
across sensors (Section II-A, line 339). -/
noncomputable def jointRicianMeasure {ι : Type*} [Fintype ι] {M : ℕ}
    (G : ℝ) (gBar : ι → Fin M → ℂ) : Measure (ι → Fin M → ℂ) :=
  Measure.pi fun k ↦ ricianSmallScaleMeasure G (gBar k)

theorem jointRicianMeasure_def {ι : Type*} [Fintype ι] {M : ℕ}
    (G : ℝ) (gBar : ι → Fin M → ℂ) :
    jointRicianMeasure G gBar = Measure.pi fun k ↦ ricianSmallScaleMeasure G (gBar k) := by rfl

/-! ### 3. Scheduling, Uplink Signal Model, and ZF/MRC Beamforming (eqs. (5)–(10)) -/

/-- Binary scheduling constraint `a_k[n] ∈ {0, 1}` (eq. (5)). -/
def IsBinarySchedule {K N : ℕ} (a : Fin K → Fin N → ℝ) : Prop :=
  ∀ k n, a k n = 0 ∨ a k n = 1

theorem isBinarySchedule_def {K N : ℕ} (a : Fin K → Fin N → ℝ) :
    IsBinarySchedule a = ∀ k n, a k n = 0 ∨ a k n = 1 := by rfl

@[simp, grind =]
theorem isBinarySchedule_iff {K N : ℕ} {a : Fin K → Fin N → ℝ} :
    IsBinarySchedule a ↔ ∀ k n, a k n = 0 ∨ a k n = 1 := by rfl

/-- Active sensor set `𝒦_n = {k ∈ 𝒦 : a_k[n] = 1}` in time slot `n` for a single-slot or indexed
binary schedule `a_n : Fin K → ℝ`. -/
noncomputable def activeUsers {K : ℕ} (a : Fin K → ℝ) : Finset (Fin K) :=
  @Finset.filter (Fin K) (fun k ↦ a k = 1) (fun _ ↦ Classical.propDecidable _) Finset.univ

theorem activeUsers_def {K : ℕ} (a : Fin K → ℝ) :
    activeUsers a = @Finset.filter (Fin K) (fun k ↦ a k = 1)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_activeUsers_iff {K : ℕ} {a : Fin K → ℝ} {k : Fin K} :
    k ∈ activeUsers a ↔ a k = 1 := by
  classical
  change k ∈ Finset.univ.filter (fun j ↦ a j = 1) ↔ a k = 1
  simp

/-- Number of active transmitting sensors `K_n = |𝒦_n|` (line 286). -/
noncomputable def numActiveUsers {K : ℕ} (a : Fin K → ℝ) : ℕ :=
  (activeUsers a).card

theorem numActiveUsers_def {K : ℕ} (a : Fin K → ℝ) :
    numActiveUsers a = (activeUsers a).card := by rfl

@[simp, grind =]
theorem numActiveUsers_apply {K : ℕ} (a : Fin K → ℝ) :
    numActiveUsers a = (activeUsers a).card := by rfl

/-- Under a binary schedule `a k ∈ {0, 1}`, the sum `∑ k, a k` equals `(numActiveUsers a : ℝ)`. -/
theorem sum_eq_numActiveUsers_of_binary {K : ℕ} {a : Fin K → ℝ}
    (ha : ∀ k, a k = 0 ∨ a k = 1) :
    ∑ k : Fin K, a k = (numActiveUsers a : ℝ) := by
  classical
  rw [numActiveUsers_def, activeUsers_def]
  have hrew : ∀ k : Fin K, a k = if a k = 1 then (1 : ℝ) else 0 := by
    intro k
    rcases ha k with h0 | h1
    · simp [h0]
    · simp [h1]
  calc
    ∑ k : Fin K, a k = ∑ k : Fin K, if a k = 1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ hrew k
    _ = ∑ _k ∈ @Finset.filter (Fin K) (fun k ↦ a k = 1)
          (fun _ ↦ Classical.propDecidable _) Finset.univ, (1 : ℝ) := by
      rw [Finset.sum_filter]
    _ = _ := by simp

/-- Active channel matrix `H = [h_k]_{k ∈ S} ∈ ℂ^{M × S}` indexed by an active sensor subset `S`. -/
def activeChannelMatrix {ι : Type*} {M : ℕ} (h : ι → Fin M → ℂ) : Matrix (Fin M) ι ℂ :=
  Matrix.of fun m k ↦ h k m

theorem activeChannelMatrix_def {ι : Type*} {M : ℕ} (h : ι → Fin M → ℂ) :
    activeChannelMatrix h = Matrix.of fun m k ↦ h k m := by rfl

@[simp, grind =]
theorem activeChannelMatrix_apply {ι : Type*} {M : ℕ} (h : ι → Fin M → ℂ) (m : Fin M) (k : ι) :
    activeChannelMatrix h m k = h k m := by rfl

/-- Uplink received signal `y = ∑_{k ∈ S} √p_k s_k h_k + z` at the `M`-antenna UAV (eq. (6)). -/
noncomputable def rxSignal {ι : Type*} [Fintype ι] {M : ℕ}
    (h : ι → Fin M → ℂ) (p : ι → ℝ) (s : ι → ℂ) (z : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ (∑ k : ι, (Real.sqrt (p k) : ℂ) * h k m * s k) + z m

theorem rxSignal_def {ι : Type*} [Fintype ι] {M : ℕ}
    (h : ι → Fin M → ℂ) (p : ι → ℝ) (s : ι → ℂ) (z : Fin M → ℂ) :
    rxSignal h p s z = fun m ↦ (∑ k : ι, (Real.sqrt (p k) : ℂ) * h k m * s k) + z m := by rfl

@[simp, grind =]
theorem rxSignal_apply {ι : Type*} [Fintype ι] {M : ℕ}
    (h : ι → Fin M → ℂ) (p : ι → ℝ) (s : ι → ℂ) (z : Fin M → ℂ) (m : Fin M) :
    rxSignal h p s z m = (∑ k : ι, (Real.sqrt (p k) : ℂ) * h k m * s k) + z m := by rfl

/-- Matrix form `y = H P + z` of the uplink received signal (eq. (6), second line). -/
theorem rxSignal_eq_mulVec {ι : Type*} [Fintype ι] {M : ℕ}
    (h : ι → Fin M → ℂ) (p : ι → ℝ) (s : ι → ℂ) (z : Fin M → ℂ) :
    rxSignal h p s z =
      activeChannelMatrix h *ᵥ (fun k ↦ (Real.sqrt (p k) : ℂ) * s k) + z := by
  ext m
  simp only [rxSignal_apply, Pi.add_apply, Matrix.mulVec, dotProduct, activeChannelMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Linear receive beamforming combiner output `s̃ = W^H y` (eq. (7)). -/
def linearCombiner {ι : Type*} {M : ℕ} (W : Matrix (Fin M) ι ℂ) (y : Fin M → ℂ) : ι → ℂ :=
  Wᴴ *ᵥ y

theorem linearCombiner_def {ι : Type*} {M : ℕ} (W : Matrix (Fin M) ι ℂ) (y : Fin M → ℂ) :
    linearCombiner W y = Wᴴ *ᵥ y := by rfl

@[simp, grind =]
theorem linearCombiner_apply {ι : Type*} {M : ℕ}
    (W : Matrix (Fin M) ι ℂ) (y : Fin M → ℂ) (k : ι) :
    linearCombiner W y k = ∑ m : Fin M, star (W m k) * y m := by
  simp [linearCombiner_def, Matrix.mulVec, dotProduct]

/-- Complex Euclidean norm `√(∑ m, ‖v_m‖^2)` of an antenna vector `v : Fin M → ℂ`. -/
noncomputable def vecNorm2 {M : ℕ} (v : Fin M → ℂ) : ℝ :=
  Real.sqrt (∑ m : Fin M, ‖v m‖ ^ 2)

theorem vecNorm2_def {M : ℕ} (v : Fin M → ℂ) :
    vecNorm2 v = Real.sqrt (∑ m : Fin M, ‖v m‖ ^ 2) := by rfl

@[simp, grind =]
theorem vecNorm2_apply {M : ℕ} (v : Fin M → ℂ) :
    vecNorm2 v = Real.sqrt (∑ m : Fin M, ‖v m‖ ^ 2) := by rfl

/-- `vecNorm2` is always nonnegative. -/
theorem vecNorm2_nonneg {M : ℕ} (v : Fin M → ℂ) : 0 ≤ vecNorm2 v :=
  Real.sqrt_nonneg _

/-- Squared Euclidean norm `vecNorm2 v ^ 2 = ∑ m, ‖v m‖ ^ 2`. -/
@[grind =]
theorem sq_vecNorm2 {M : ℕ} (v : Fin M → ℂ) :
    vecNorm2 v ^ 2 = ∑ m : Fin M, ‖v m‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Hermitian inner product `w^H h = ∑_{m=1}^M conj(w_m) h_m` of antenna vectors. -/
def vecInner {M : ℕ} (w h : Fin M → ℂ) : ℂ :=
  ∑ m : Fin M, star (w m) * h m

theorem vecInner_def {M : ℕ} (w h : Fin M → ℂ) :
    vecInner w h = ∑ m : Fin M, star (w m) * h m := by rfl

@[simp, grind =]
theorem vecInner_apply {M : ℕ} (w h : Fin M → ℂ) :
    vecInner w h = ∑ m : Fin M, star (w m) * h m := by rfl

/-- Unnormalized zero-forcing matrix `W̄ = H (H^H H)⁻¹` (eq. (8)). -/
noncomputable def zfRawMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) : Matrix (Fin M) ι ℂ :=
  H * (Hᴴ * H)⁻¹

theorem zfRawMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) :
    zfRawMatrix H = H * (Hᴴ * H)⁻¹ := by rfl

@[simp, grind =]
theorem zfRawMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) (m : Fin M) (k : ι) :
    zfRawMatrix H m k = (H * (Hᴴ * H)⁻¹) m k := by rfl

/-- Column `w̄_k` of the unnormalized zero-forcing matrix `W̄ = H (H^H H)⁻¹`. -/
noncomputable def zfRawVec {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) (k : ι) : Fin M → ℂ :=
  fun m ↦ zfRawMatrix H m k

theorem zfRawVec_def {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) (k : ι) :
    zfRawVec H k = fun m ↦ zfRawMatrix H m k := by rfl

@[simp, grind =]
theorem zfRawVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) (k : ι) (m : Fin M) :
    zfRawVec H k m = zfRawMatrix H m k := by rfl

/-- Normalized zero-forcing receive beamforming vector `w_k = w̄_k / ‖w̄_k‖` (eq. (9)). -/
noncomputable def zfBeamVec {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) (k : ι) : Fin M → ℂ :=
  fun m ↦ zfRawVec H k m / (vecNorm2 (zfRawVec H k) : ℂ)

theorem zfBeamVec_def {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) (k : ι) :
    zfBeamVec H k = fun m ↦ zfRawVec H k m / (vecNorm2 (zfRawVec H k) : ℂ) := by rfl

@[simp, grind =]
theorem zfBeamVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) (k : ι) (m : Fin M) :
    zfBeamVec H k m = zfRawVec H k m / (vecNorm2 (zfRawVec H k) : ℂ) := by rfl

/-- Maximal-ratio combining (MRC) receive beamforming vector `w_k = h_k / ‖h_k‖` for a single
active sensor (`K_n = 1`, line 347). -/
noncomputable def mrcBeamVec {M : ℕ} (h : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ h m / (vecNorm2 h : ℂ)

theorem mrcBeamVec_def {M : ℕ} (h : Fin M → ℂ) :
    mrcBeamVec h = fun m ↦ h m / (vecNorm2 h : ℂ) := by rfl

@[simp, grind =]
theorem mrcBeamVec_apply {M : ℕ} (h : Fin M → ℂ) (m : Fin M) :
    mrcBeamVec h m = h m / (vecNorm2 h : ℂ) := by rfl

/-- Post-combining receive SNR `γ_k = p_k |w_k^H h_k|^2 / σ^2` (eq. (10), first line). -/
noncomputable def beamSNR {M : ℕ} (p σSq : ℝ) (w h : Fin M → ℂ) : ℝ :=
  p * ‖vecInner w h‖ ^ 2 / σSq

theorem beamSNR_def {M : ℕ} (p σSq : ℝ) (w h : Fin M → ℂ) :
    beamSNR p σSq w h = p * ‖vecInner w h‖ ^ 2 / σSq := by rfl

@[simp, grind =]
theorem beamSNR_apply {M : ℕ} (p σSq : ℝ) (w h : Fin M → ℂ) :
    beamSNR p σSq w h = p * ‖vecInner w h‖ ^ 2 / σSq := by rfl

/-- Closed-form zero-forcing SNR `p_k / ([(H^H H)⁻¹]_{k,k} σ^2)` (eq. (10), second line). -/
noncomputable def zfSNRFormula {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (p σSq : ℝ) (H : Matrix (Fin M) ι ℂ) (k : ι) : ℝ :=
  p / (((Hᴴ * H)⁻¹ k k).re * σSq)

theorem zfSNRFormula_def {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (p σSq : ℝ) (H : Matrix (Fin M) ι ℂ) (k : ι) :
    zfSNRFormula p σSq H k = p / (((Hᴴ * H)⁻¹ k k).re * σSq) := by rfl

@[simp, grind =]
theorem zfSNRFormula_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (p σSq : ℝ) (H : Matrix (Fin M) ι ℂ) (k : ι) :
    zfSNRFormula p σSq H k = p / (((Hᴴ * H)⁻¹ k k).re * σSq) := by rfl

/-- Ergodic achievable slot rate `R_k[n] = a_k[n] 𝔼[log_2(1 + p_k[n] |w_k[n]^H h_k[n]|^2 / σ^2)]`
under ZF receive beamforming over a joint small-scale channel measure `μ` (eq. (11)). -/
noncomputable def ergodicSlotRate {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (a p σSq : ℝ) (β : ι → ℝ) (μ : Measure (ι → Fin M → ℂ)) (k : ι) : ℝ :=
  a * ∫ g, Real.logb 2 (1 + beamSNR p σSq
    (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) k)
    (channelVec (β k) (g k))) ∂μ

theorem ergodicSlotRate_def {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (a p σSq : ℝ) (β : ι → ℝ) (μ : Measure (ι → Fin M → ℂ)) (k : ι) :
    ergodicSlotRate a p σSq β μ k =
      a * ∫ g, Real.logb 2 (1 + beamSNR p σSq
        (zfBeamVec (activeChannelMatrix fun j ↦ channelVec (β j) (g j)) k)
        (channelVec (β k) (g k))) ∂μ := by rfl

/-- Horizon-averaged ergodic rate `R̄_k = (1 / N) ∑_{n=1}^N R_k[n]` (eq. (12)). -/
noncomputable def ergodicAvgRate {N : ℕ} (R : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, R n

theorem ergodicAvgRate_def {N : ℕ} (R : Fin N → ℝ) :
    ergodicAvgRate R = (1 / (N : ℝ)) * ∑ n : Fin N, R n := by rfl

@[simp, grind =]
theorem ergodicAvgRate_apply {N : ℕ} (R : Fin N → ℝ) :
    ergodicAvgRate R = (1 / (N : ℝ)) * ∑ n : Fin N, R n := by rfl

/-! ### 4. Spatial Multiplexing Gain and Closed-Form Rate Approximation (eqs. (14)–(15)) -/

/-- Effective spatial multiplexing / array gain `κ_n` (eq. (15)):
equals `M` when `K_n = 1` (MRC), `(M : ℝ) - (K_n : ℝ)` when `K_n ≥ 2` (ZF), and `0` when `K_n = 0`
(since no sensor transmits in slot `n`). Using real subtraction `(M : ℝ) - (K_n : ℝ)` avoids `ℕ`
truncation at `K_n ≥ M`. -/
def muxGain (M Kn : ℕ) : ℝ :=
  if Kn = 0 then 0 else if Kn = 1 then (M : ℝ) else (M : ℝ) - (Kn : ℝ)

theorem muxGain_def (M Kn : ℕ) :
    muxGain M Kn = if Kn = 0 then 0 else if Kn = 1 then (M : ℝ) else (M : ℝ) - (Kn : ℝ) := by rfl

@[simp, grind =]
theorem muxGain_zero (M : ℕ) : muxGain M 0 = 0 := by rfl

@[simp, grind =]
theorem muxGain_one (M : ℕ) : muxGain M 1 = (M : ℝ) := by rfl

@[simp, grind =]
theorem muxGain_of_two_le (M : ℕ) {Kn : ℕ} (hKn : 2 ≤ Kn) :
    muxGain M Kn = (M : ℝ) - (Kn : ℝ) := by
  have h0 : Kn ≠ 0 := by omega
  have h1 : Kn ≠ 1 := by omega
  simp [muxGain_def, h0, h1]

/-- `muxGain M Kn` is strictly positive whenever `1 ≤ Kn` and `(Kn = 1 ∧ 1 ≤ M) ∨ Kn < M`. -/
theorem muxGain_pos {M Kn : ℕ} (hM : 1 ≤ M) (hKn1 : 1 ≤ Kn) (hlt : Kn = 1 ∨ Kn < M) :
    0 < muxGain M Kn := by
  rcases eq_or_lt_of_le hKn1 with rfl | hgt
  · simp only [muxGain_one, Nat.cast_pos]
    omega
  · have h2 : 2 ≤ Kn := by omega
    rw [muxGain_of_two_le M h2]
    rcases hlt with h1 | hltM
    · omega
    · exact sub_pos.mpr (Nat.cast_lt.mpr hltM)

/-- Closed-form slot rate
`r_k[n] = a_k[n] log_2(1 + κ_n p_k[n] γ_0 / (z[n]^2 + ‖q[n] - d_k‖^2)^{α/2})`
with explicit spatial gain parameter `κ` (eq. (14)). -/
noncomputable def slotRateWithKappa (γ₀ α : ℝ) (d : PlanePos) (z a κ p : ℝ) (q : PlanePos) : ℝ :=
  a * Real.logb 2 (1 + κ * p * γ₀ / (z ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2))

theorem slotRateWithKappa_def (γ₀ α : ℝ) (d : PlanePos) (z a κ p : ℝ) (q : PlanePos) :
    slotRateWithKappa γ₀ α d z a κ p q =
      a * Real.logb 2 (1 + κ * p * γ₀ / (z ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2)) := by rfl

@[simp, grind =]
theorem slotRateWithKappa_apply (γ₀ α : ℝ) (d : PlanePos) (z a κ p : ℝ) (q : PlanePos) :
    slotRateWithKappa γ₀ α d z a κ p q =
      a * Real.logb 2 (1 + κ * p * γ₀ / (z ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2)) := by rfl

/-- Closed-form approximated slot rate `r_k[n]` for sensor `k` in slot `n`, coupling `a` through
`κ_n = muxGain M (numActiveUsers (a · n))` (eqs. (14)–(15)). -/
noncomputable def approxSlotRate {K N : ℕ} (M : ℕ) (γ₀ α : ℝ) (d : Fin K → PlanePos)
    (z : Fin N → ℝ) (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ)
    (k : Fin K) (n : Fin N) : ℝ :=
  slotRateWithKappa γ₀ α (d k) (z n) (a k n)
    (muxGain M (numActiveUsers fun j ↦ a j n)) (p k n) (q n)

theorem approxSlotRate_def {K N : ℕ} (M : ℕ) (γ₀ α : ℝ) (d : Fin K → PlanePos)
    (z : Fin N → ℝ) (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ)
    (k : Fin K) (n : Fin N) :
    approxSlotRate M γ₀ α d z q a p k n =
      slotRateWithKappa γ₀ α (d k) (z n) (a k n)
        (muxGain M (numActiveUsers fun j ↦ a j n)) (p k n) (q n) := by rfl

@[simp, grind =]
theorem approxSlotRate_apply {K N : ℕ} (M : ℕ) (γ₀ α : ℝ) (d : Fin K → PlanePos)
    (z : Fin N → ℝ) (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ)
    (k : Fin K) (n : Fin N) :
    approxSlotRate M γ₀ α d z q a p k n =
      a k n * Real.logb 2 (1 + muxGain M (numActiveUsers fun j ↦ a j n) * p k n * γ₀ /
        (z n ^ 2 + ‖q n - d k‖ ^ 2) ^ (α / 2)) := by rfl

/-- Horizon-averaged approximated rate `r̄_k = (1 / N) ∑_{n=1}^N r_k[n]` (line 362). -/
noncomputable def approxAvgRate {K N : ℕ} (M : ℕ) (γ₀ α : ℝ) (d : Fin K → PlanePos)
    (z : Fin N → ℝ) (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (k : Fin K) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, approxSlotRate M γ₀ α d z q a p k n

theorem approxAvgRate_def {K N : ℕ} (M : ℕ) (γ₀ α : ℝ) (d : Fin K → PlanePos)
    (z : Fin N → ℝ) (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (k : Fin K) :
    approxAvgRate M γ₀ α d z q a p k =
      (1 / (N : ℝ)) * ∑ n : Fin N, approxSlotRate M γ₀ α d z q a p k n := by rfl

@[simp, grind =]
theorem approxAvgRate_apply {K N : ℕ} (M : ℕ) (γ₀ α : ℝ) (d : Fin K → PlanePos)
    (z : Fin N → ℝ) (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (k : Fin K) :
    approxAvgRate M γ₀ α d z q a p k =
      (1 / (N : ℝ)) * ∑ n : Fin N, approxSlotRate M γ₀ α d z q a p k n := by rfl

/-- Minimum altitude optimality principle (line 364): whenever `0 < Hmin ≤ z` and `α ≥ 0`, `κ ≥ 0`,
`p ≥ 0`, `γ₀ ≥ 0`, `a ≥ 0`, flying at `z = Hmin` maximizes `slotRateWithKappa` at every horizontal
location `q`. -/
theorem slotRateWithKappa_le_of_altitude_ge {γ₀ α Hmin z a κ p : ℝ}
    (hH : 0 < Hmin) (hz : Hmin ≤ z) (hα : 0 ≤ α) (ha : 0 ≤ a)
    (hκ : 0 ≤ κ) (hp : 0 ≤ p) (hγ : 0 ≤ γ₀) (d q : PlanePos) :
    slotRateWithKappa γ₀ α d z a κ p q ≤ slotRateWithKappa γ₀ α d Hmin a κ p q := by
  rw [slotRateWithKappa_apply, slotRateWithKappa_apply]
  apply mul_le_mul_of_nonneg_left _ ha
  have hbase1 : 0 < Hmin ^ 2 + ‖q - d‖ ^ 2 := by positivity
  have hbase_le : Hmin ^ 2 + ‖q - d‖ ^ 2 ≤ z ^ 2 + ‖q - d‖ ^ 2 := by
    nlinarith
  have hrpow_pos : 0 < (Hmin ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2) := Real.rpow_pos_of_pos hbase1 _
  have hrpow_le : (Hmin ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2) ≤ (z ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2) :=
    Real.rpow_le_rpow hbase1.le hbase_le (by positivity)
  have hnum : 0 ≤ κ * p * γ₀ := by positivity
  have hdiv : κ * p * γ₀ / (z ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2) ≤
      κ * p * γ₀ / (Hmin ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2) :=
    div_le_div_of_nonneg_left hnum hrpow_pos hrpow_le
  have harg1 : 0 < 1 + κ * p * γ₀ / (z ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2) := by
    have : 0 ≤ κ * p * γ₀ / (z ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2) :=
      div_nonneg hnum (le_trans hrpow_pos.le hrpow_le)
    linarith
  exact Real.logb_le_logb_of_le one_lt_two harg1 (by linarith)

/-! ### 5. Optimization Formulations (P1), (P2), Time-Sharing, (P2.1), (P3), (P4) -/

/-- Bundled system parameters for multi-antenna UAV data harvesting (Section II). -/
structure SystemConfig (K N : ℕ) where
  /-- Number of receive antennas `M` at the UAV. -/
  M : ℕ
  /-- Reference SNR `γ_0 = β_0 / σ^2`. -/
  γ₀ : ℝ
  /-- Path-loss exponent `α`. -/
  α : ℝ
  /-- Average transmit power limit `P̄` per sensor node. -/
  Pbar : ℝ
  /-- Horizontal coordinates `d_k ∈ ℝ²` of the `K` sensor nodes. -/
  d : Fin K → PlanePos
  /-- Vertical trajectory / altitude profile `z[n]` across the `N` time slots. -/
  z : Fin N → ℝ

/-- Feasibility of `(q, a, p, r)` for the relaxed max-min rate problem `(P2)` (eq. (17),
constraints (16a)–(16e)). -/
def IsFeasibleP2 {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (r : ℝ) : Prop :=
  (∀ k : Fin K, r ≤ approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k) ∧
  (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
  IsBinarySchedule a ∧
  (∀ k : Fin K, (1 / (N : ℝ)) * ∑ n : Fin N, p k n ≤ cfg.Pbar) ∧
  (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n)

theorem isFeasibleP2_def {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (r : ℝ) :
    IsFeasibleP2 cfg q a p r =
      ((∀ k : Fin K, r ≤ approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k) ∧
        (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
        IsBinarySchedule a ∧
        (∀ k : Fin K, (1 / (N : ℝ)) * ∑ n : Fin N, p k n ≤ cfg.Pbar) ∧
        (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n)) := by rfl

@[simp, grind =]
theorem isFeasibleP2_iff {K N : ℕ} {cfg : SystemConfig K N}
    {q : Fin N → PlanePos} {a p : Fin K → Fin N → ℝ} {r : ℝ} :
    IsFeasibleP2 cfg q a p r ↔
      (∀ k : Fin K, r ≤ approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k) ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      IsBinarySchedule a ∧
      (∀ k : Fin K, (1 / (N : ℝ)) * ∑ n : Fin N, p k n ≤ cfg.Pbar) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) := by rfl

/-- Global optimality of `(q, a, p, r)` for problem `(P2)` (eq. (17)). -/
def IsOptimalP2 {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (r : ℝ) : Prop :=
  IsFeasibleP2 cfg q a p r ∧
    ∀ q' a' p' r', IsFeasibleP2 cfg q' a' p' r' → r' ≤ r

theorem isOptimalP2_def {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (r : ℝ) :
    IsOptimalP2 cfg q a p r =
      (IsFeasibleP2 cfg q a p r ∧
        ∀ q' a' p' r', IsFeasibleP2 cfg q' a' p' r' → r' ≤ r) := by rfl

@[simp, grind =]
theorem isOptimalP2_iff {K N : ℕ} {cfg : SystemConfig K N}
    {q : Fin N → PlanePos} {a p : Fin K → Fin N → ℝ} {r : ℝ} :
    IsOptimalP2 cfg q a p r ↔
      IsFeasibleP2 cfg q a p r ∧
        ∀ q' a' p' r', IsFeasibleP2 cfg q' a' p' r' → r' ≤ r := by rfl

/-- Trajectory speed and initial/final endpoint constraints (16f)–(16g) in problem `(P1)`:
`‖q[n+1] - q[n]‖ ≤ V_h` for `n = 1, ..., N - 1`, `q[1] = q_I`, and `q[N] = q_F`. -/
def IsSpeedEndpointFeasible {N : ℕ} [NeZero N]
    (Vh : ℝ) (qI qF : PlanePos) (q : Fin N → PlanePos) : Prop :=
  (∀ n : Fin N, ∀ h : n.val + 1 < N, ‖q ⟨n.val + 1, h⟩ - q n‖ ≤ Vh) ∧
  q ⟨0, NeZero.pos N⟩ = qI ∧
  q ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ = qF

theorem isSpeedEndpointFeasible_def {N : ℕ} [NeZero N]
    (Vh : ℝ) (qI qF : PlanePos) (q : Fin N → PlanePos) :
    IsSpeedEndpointFeasible Vh qI qF q =
      ((∀ n : Fin N, ∀ h : n.val + 1 < N, ‖q ⟨n.val + 1, h⟩ - q n‖ ≤ Vh) ∧
        q ⟨0, NeZero.pos N⟩ = qI ∧
        q ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ = qF) := by rfl

@[simp, grind =]
theorem isSpeedEndpointFeasible_iff {N : ℕ} [NeZero N]
    {Vh : ℝ} {qI qF : PlanePos} {q : Fin N → PlanePos} :
    IsSpeedEndpointFeasible Vh qI qF q ↔
      (∀ n : Fin N, ∀ h : n.val + 1 < N, ‖q ⟨n.val + 1, h⟩ - q n‖ ≤ Vh) ∧
      q ⟨0, NeZero.pos N⟩ = qI ∧
      q ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ = qF := by rfl

/-- Feasibility of `(q, a, p, r)` for the general max-min rate problem `(P1)` (eq. (16a)–(16g)). -/
def IsFeasibleP1 {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (r : ℝ) : Prop :=
  IsFeasibleP2 cfg q a p r ∧ IsSpeedEndpointFeasible Vh qI qF q

theorem isFeasibleP1_def {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (r : ℝ) :
    IsFeasibleP1 cfg Vh qI qF q a p r =
      (IsFeasibleP2 cfg q a p r ∧ IsSpeedEndpointFeasible Vh qI qF q) := by rfl

@[simp, grind =]
theorem isFeasibleP1_iff {K N : ℕ} [NeZero N] {cfg : SystemConfig K N}
    {Vh : ℝ} {qI qF : PlanePos} {q : Fin N → PlanePos} {a p : Fin K → Fin N → ℝ} {r : ℝ} :
    IsFeasibleP1 cfg Vh qI qF q a p r ↔
      IsFeasibleP2 cfg q a p r ∧ IsSpeedEndpointFeasible Vh qI qF q := by rfl

/-- Global optimality of `(q, a, p, r)` for problem `(P1)` (eq. (16)). -/
def IsOptimalP1 {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (r : ℝ) : Prop :=
  IsFeasibleP1 cfg Vh qI qF q a p r ∧
    ∀ q' a' p' r', IsFeasibleP1 cfg Vh qI qF q' a' p' r' → r' ≤ r

theorem isOptimalP1_def {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (r : ℝ) :
    IsOptimalP1 cfg Vh qI qF q a p r =
      (IsFeasibleP1 cfg Vh qI qF q a p r ∧
        ∀ q' a' p' r', IsFeasibleP1 cfg Vh qI qF q' a' p' r' → r' ≤ r) := by rfl

/-- Relaxation upper-bound property (Section IV, line 574): every feasible value `r₁` of `(P1)` is
bounded above by any optimal value `r₂*` of the speed-relaxed problem `(P2)`. -/
theorem feasibleP1_le_optimalP2 {K N : ℕ} [NeZero N] {cfg : SystemConfig K N}
    {Vh : ℝ} {qI qF : PlanePos} {q₁ q₂ : Fin N → PlanePos}
    {a₁ p₁ a₂ p₂ : Fin K → Fin N → ℝ} {r₁ r₂ : ℝ}
    (h₁ : IsFeasibleP1 cfg Vh qI qF q₁ a₁ p₁ r₁)
    (h₂ : IsOptimalP2 cfg q₂ a₂ p₂ r₂) :
    r₁ ≤ r₂ :=
  h₂.2 q₁ a₁ p₁ r₁ h₁.1

/-- Benchmark MRC scheduling restriction (Section V, line 700): at most one sensor is scheduled in
each time slot (`∑ k, a_k[n] ≤ 1`). -/
def IsMRCFeasible {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (r : ℝ) : Prop :=
  IsFeasibleP2 cfg q a p r ∧ ∀ n : Fin N, ∑ k : Fin K, a k n ≤ 1

theorem isMRCFeasible_def {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ) (r : ℝ) :
    IsMRCFeasible cfg q a p r =
      (IsFeasibleP2 cfg q a p r ∧ ∀ n : Fin N, ∑ k : Fin K, a k n ≤ 1) := by rfl

/-- Every MRC-feasible point with `M ≥ 1` is feasible for the multi-antenna ZF/MRC problem `(P2)`,
so the multi-antenna optimal value dominates the MRC benchmark. -/
theorem mrcFeasible_le_optimalP2 {K N : ℕ} {cfg : SystemConfig K N}
    {q₁ q₂ : Fin N → PlanePos} {a₁ p₁ a₂ p₂ : Fin K → Fin N → ℝ} {r₁ r₂ : ℝ}
    (h₁ : IsMRCFeasible cfg q₁ a₁ p₁ r₁) (h₂ : IsOptimalP2 cfg q₂ a₂ p₂ r₂) :
    r₁ ≤ r₂ :=
  h₂.2 q₁ a₁ p₁ r₁ h₁.1

/-- Single-slot rate `r_k(q, a, p)` at a fixed altitude `z` for stationary/time-shared hovering
modes (Section III). -/
noncomputable def stationarySlotRate {K : ℕ} (M : ℕ) (γ₀ α z : ℝ) (d : Fin K → PlanePos)
    (q : PlanePos) (a p : Fin K → ℝ) (k : Fin K) : ℝ :=
  slotRateWithKappa γ₀ α (d k) z (a k) (muxGain M (numActiveUsers a)) (p k) q

theorem stationarySlotRate_def {K : ℕ} (M : ℕ) (γ₀ α z : ℝ) (d : Fin K → PlanePos)
    (q : PlanePos) (a p : Fin K → ℝ) (k : Fin K) :
    stationarySlotRate M γ₀ α z d q a p k =
      slotRateWithKappa γ₀ α (d k) z (a k) (muxGain M (numActiveUsers a)) (p k) q := by rfl

@[simp, grind =]
theorem stationarySlotRate_apply {K : ℕ} (M : ℕ) (γ₀ α z : ℝ) (d : Fin K → PlanePos)
    (q : PlanePos) (a p : Fin K → ℝ) (k : Fin K) :
    stationarySlotRate M γ₀ α z d q a p k =
      a k * Real.logb 2 (1 + muxGain M (numActiveUsers a) * p k * γ₀ /
        (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2)) := by rfl

/-- Single-slot primal feasibility of a hovering mode `(q, a, p)`: binary `a_k ∈ {0, 1}`,
`∑ k, a_k ≤ M`, and `p_k ≥ 0`. -/
def IsValidHoverMode {K : ℕ} (M : ℕ) (a p : Fin K → ℝ) : Prop :=
  (∑ k : Fin K, a k ≤ (M : ℝ)) ∧
  (∀ k : Fin K, a k = 0 ∨ a k = 1) ∧
  (∀ k : Fin K, 0 ≤ p k)

theorem isValidHoverMode_def {K : ℕ} (M : ℕ) (a p : Fin K → ℝ) :
    IsValidHoverMode M a p =
      ((∑ k : Fin K, a k ≤ (M : ℝ)) ∧
        (∀ k : Fin K, a k = 0 ∨ a k = 1) ∧
        (∀ k : Fin K, 0 ≤ p k)) := by rfl

@[simp, grind =]
theorem isValidHoverMode_iff {K : ℕ} {M : ℕ} {a p : Fin K → ℝ} :
    IsValidHoverMode M a p ↔
      (∑ k : Fin K, a k ≤ (M : ℝ)) ∧
      (∀ k : Fin K, a k = 0 ∨ a k = 1) ∧
      (∀ k : Fin K, 0 ≤ p k) := by rfl

/-- Continuous time-sharing relaxation of `(P2)` at constant altitude `z` (Yu–Lui time-sharing
formulation cited in Section III, line 406): a finite ensemble of `Ω` hovering modes
`(q_ω, a_{·,ω}, p_{·,ω})` with hovering durations `τ_ω ≥ 0`, `∑ ω, τ_ω = T`, satisfying average
rate `≥ r` and average power `≤ P̄`. -/
def IsFeasibleTimeSharingP2 {K Ω : ℕ} (M : ℕ) (γ₀ α z Pbar T : ℝ) (d : Fin K → PlanePos)
    (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ) (τ : Fin Ω → ℝ) (r : ℝ) : Prop :=
  (∀ ω : Fin Ω, IsValidHoverMode M (a ω) (p ω)) ∧
  (∀ ω : Fin Ω, 0 ≤ τ ω) ∧
  (∑ ω : Fin Ω, τ ω = T) ∧
  (∀ k : Fin K,
    r ≤ (1 / T) * ∑ ω : Fin Ω, τ ω * stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k) ∧
  (∀ k : Fin K, (1 / T) * ∑ ω : Fin Ω, τ ω * p ω k ≤ Pbar)

theorem isFeasibleTimeSharingP2_def {K Ω : ℕ} (M : ℕ) (γ₀ α z Pbar T : ℝ) (d : Fin K → PlanePos)
    (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ) (τ : Fin Ω → ℝ) (r : ℝ) :
    IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r =
      ((∀ ω : Fin Ω, IsValidHoverMode M (a ω) (p ω)) ∧
        (∀ ω : Fin Ω, 0 ≤ τ ω) ∧
        (∑ ω : Fin Ω, τ ω = T) ∧
        (∀ k : Fin K,
          r ≤ (1 / T) * ∑ ω : Fin Ω, τ ω * stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k) ∧
        (∀ k : Fin K, (1 / T) * ∑ ω : Fin Ω, τ ω * p ω k ≤ Pbar)) := by rfl

/-- Feasibility for problem `(P2.1)` literally as written in eqs. (32a)–(32c) (lines 535–539),
omitting the average transmit power constraint `(1 / T) ∑_ω τ_ω p*_{k,ω} ≤ P̄`. -/
def IsFeasibleP21 {K Ω : ℕ} (T : ℝ) (rStar : Fin K → Fin Ω → ℝ)
    (τ : Fin Ω → ℝ) (r : ℝ) : Prop :=
  (∀ k : Fin K, r ≤ (1 / T) * ∑ ω : Fin Ω, τ ω * rStar k ω) ∧
  (∑ ω : Fin Ω, τ ω = T) ∧
  (∀ ω : Fin Ω, 0 ≤ τ ω)

theorem isFeasibleP21_def {K Ω : ℕ} (T : ℝ) (rStar : Fin K → Fin Ω → ℝ)
    (τ : Fin Ω → ℝ) (r : ℝ) :
    IsFeasibleP21 T rStar τ r =
      ((∀ k : Fin K, r ≤ (1 / T) * ∑ ω : Fin Ω, τ ω * rStar k ω) ∧
        (∑ ω : Fin Ω, τ ω = T) ∧
        (∀ ω : Fin Ω, 0 ≤ τ ω)) := by rfl

@[simp, grind =]
theorem isFeasibleP21_iff {K Ω : ℕ} {T : ℝ} {rStar : Fin K → Fin Ω → ℝ}
    {τ : Fin Ω → ℝ} {r : ℝ} :
    IsFeasibleP21 T rStar τ r ↔
      (∀ k : Fin K, r ≤ (1 / T) * ∑ ω : Fin Ω, τ ω * rStar k ω) ∧
      (∑ ω : Fin Ω, τ ω = T) ∧
      (∀ ω : Fin Ω, 0 ≤ τ ω) := by rfl

/-- Repaired feasibility for `(P2.1)` incorporating the per-sensor average power constraint
`(1 / T) ∑_ω τ_ω p*_{k,ω} ≤ P̄` needed when `Ω ≥ 3` non-unique dual modes have unequal powers. -/
def IsFeasibleRepairedP21 {K Ω : ℕ} (T Pbar : ℝ) (rStar pStar : Fin K → Fin Ω → ℝ)
    (τ : Fin Ω → ℝ) (r : ℝ) : Prop :=
  IsFeasibleP21 T rStar τ r ∧
    ∀ k : Fin K, (1 / T) * ∑ ω : Fin Ω, τ ω * pStar k ω ≤ Pbar

theorem isFeasibleRepairedP21_def {K Ω : ℕ} (T Pbar : ℝ) (rStar pStar : Fin K → Fin Ω → ℝ)
    (τ : Fin Ω → ℝ) (r : ℝ) :
    IsFeasibleRepairedP21 T Pbar rStar pStar τ r =
      (IsFeasibleP21 T rStar τ r ∧
        ∀ k : Fin K, (1 / T) * ∑ ω : Fin Ω, τ ω * pStar k ω ≤ Pbar) := by rfl

/-- Feasibility of `(a, p, r)` for the fixed-trajectory scheduling and power allocation subproblem
`(P3)` (Section IV-B, eqs. (33a)–(33e)). -/
def IsFeasibleP3 {K N : ℕ} (cfg : SystemConfig K N) (q : Fin N → PlanePos)
    (a p : Fin K → Fin N → ℝ) (r : ℝ) : Prop :=
  IsFeasibleP2 cfg q a p r

theorem isFeasibleP3_def {K N : ℕ} (cfg : SystemConfig K N) (q : Fin N → PlanePos)
    (a p : Fin K → Fin N → ℝ) (r : ℝ) :
    IsFeasibleP3 cfg q a p r = IsFeasibleP2 cfg q a p r := by rfl

/-- Global optimality of `(a, p, r)` for subproblem `(P3)` with fixed trajectory `q`. -/
def IsOptimalP3 {K N : ℕ} (cfg : SystemConfig K N) (q : Fin N → PlanePos)
    (a p : Fin K → Fin N → ℝ) (r : ℝ) : Prop :=
  IsFeasibleP3 cfg q a p r ∧
    ∀ a' p' r', IsFeasibleP3 cfg q a' p' r' → r' ≤ r

theorem isOptimalP3_def {K N : ℕ} (cfg : SystemConfig K N) (q : Fin N → PlanePos)
    (a p : Fin K → Fin N → ℝ) (r : ℝ) :
    IsOptimalP3 cfg q a p r =
      (IsFeasibleP3 cfg q a p r ∧
        ∀ a' p' r', IsFeasibleP3 cfg q a' p' r' → r' ≤ r) := by rfl

/-- Effective SNR numerator `ε_k[n] = κ_n p_k[n] γ_0` for trajectory optimization `(P4)`
(line 637). -/
noncomputable def trajectoryEps {K N : ℕ} (M : ℕ) (γ₀ : ℝ)
    (a p : Fin K → Fin N → ℝ) (k : Fin K) (n : Fin N) : ℝ :=
  muxGain M (numActiveUsers fun j ↦ a j n) * p k n * γ₀

theorem trajectoryEps_def {K N : ℕ} (M : ℕ) (γ₀ : ℝ)
    (a p : Fin K → Fin N → ℝ) (k : Fin K) (n : Fin N) :
    trajectoryEps M γ₀ a p k n = muxGain M (numActiveUsers fun j ↦ a j n) * p k n * γ₀ := by rfl

@[simp, grind =]
theorem trajectoryEps_apply {K N : ℕ} (M : ℕ) (γ₀ : ℝ)
    (a p : Fin K → Fin N → ℝ) (k : Fin K) (n : Fin N) :
    trajectoryEps M γ₀ a p k n = muxGain M (numActiveUsers fun j ↦ a j n) * p k n * γ₀ := by rfl

/-- Feasibility for problem `(P4)` literally as written in eqs. (34a)–(34c) (omitting the outer
factor `a_k[n]` before `log_2`). -/
def IsFeasibleLiteralP4 {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) (ε : Fin K → Fin N → ℝ)
    (q : Fin N → PlanePos) (r : ℝ) : Prop :=
  (∀ k : Fin K,
    r ≤ (1 / (N : ℝ)) * ∑ n : Fin N,
      Real.logb 2 (1 + ε k n / (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2))) ∧
  IsSpeedEndpointFeasible Vh qI qF q

theorem isFeasibleLiteralP4_def {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) (ε : Fin K → Fin N → ℝ)
    (q : Fin N → PlanePos) (r : ℝ) :
    IsFeasibleLiteralP4 cfg Vh qI qF ε q r =
      ((∀ k : Fin K,
        r ≤ (1 / (N : ℝ)) * ∑ n : Fin N,
          Real.logb 2 (1 + ε k n / (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2))) ∧
        IsSpeedEndpointFeasible Vh qI qF q) := by rfl

/-- Faithful trajectory subproblem `(P4)` retaining `a_k[n]` (matching `(P1)` and Lemma 1;
equivalent to `IsFeasibleLiteralP4` whenever `p_k[n] = 0` outside active slots). -/
def IsFeasibleP4 {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) (a p : Fin K → Fin N → ℝ)
    (q : Fin N → PlanePos) (r : ℝ) : Prop :=
  (∀ k : Fin K, r ≤ approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k) ∧
  IsSpeedEndpointFeasible Vh qI qF q

theorem isFeasibleP4_def {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) (a p : Fin K → Fin N → ℝ)
    (q : Fin N → PlanePos) (r : ℝ) :
    IsFeasibleP4 cfg Vh qI qF a p q r =
      ((∀ k : Fin K, r ≤ approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k) ∧
        IsSpeedEndpointFeasible Vh qI qF q) := by rfl

/-- Equivalence of literal `(P4)` (eq. (34a)) and faithful `(P4)` whenever inactive sensors are
assigned zero transmit power (`a_k[n] = 0 → p_k[n] = 0`), as holds for water-filling solutions of
`(P3)` (eq. (42)). -/
theorem isFeasibleLiteralP4_iff_isFeasibleP4_of_inactive_zero {K N : ℕ} [NeZero N]
    (cfg : SystemConfig K N) (Vh : ℝ) (qI qF : PlanePos)
    {a p : Fin K → Fin N → ℝ} (ha : IsBinarySchedule a)
    (hp0 : ∀ k n, a k n = 0 → p k n = 0)
    (q : Fin N → PlanePos) (r : ℝ) :
    IsFeasibleLiteralP4 cfg Vh qI qF (trajectoryEps cfg.M cfg.γ₀ a p) q r ↔
      IsFeasibleP4 cfg Vh qI qF a p q r := by
  rw [isFeasibleLiteralP4_def, isFeasibleP4_def]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun k ↦ ?_
  rw [approxAvgRate_apply]
  have hsum : (∑ n : Fin N, Real.logb 2
      (1 + trajectoryEps cfg.M cfg.γ₀ a p k n /
        (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2))) =
      ∑ n : Fin N, approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [approxSlotRate_apply, trajectoryEps_apply]
    rcases ha k n with h0 | h1
    · simp [h0, hp0 k n h0]
    · simp [h1]
  rw [hsum]

/-! ### 6. Rotary-Wing UAV Propulsion Power and Energy Model (Section V, eq. (38)) -/

/-- Physical parameters of a rotary-wing UAV propulsion power model (Section V, lines 808–812). -/
structure PropulsionParams where
  /-- Blade profile power constant `P_0` in hover. -/
  P₀ : ℝ
  /-- Induced power constant `P_i` in hover. -/
  Pᵢ : ℝ
  /-- Tip speed `U_{tip}` of the rotor blade. -/
  Utip : ℝ
  /-- Mean rotor induced velocity `v_0` in hover. -/
  v₀ : ℝ
  /-- Fuselage drag ratio `d_1`. -/
  d₁ : ℝ
  /-- Air density `ϱ`. -/
  ρ : ℝ
  /-- Rotor solidity `s`. -/
  s : ℝ
  /-- Rotor disc area `A`. -/
  A : ℝ

/-- Numerical rotary-wing UAV parameters specified in Section V (lines 811–812). -/
noncomputable def defaultPropulsionParams : PropulsionParams where
  P₀ := 79.8563
  Pᵢ := 88.6279
  Utip := 120
  v₀ := 4.03
  d₁ := 0.6
  ρ := 1.225
  s := 0.05
  A := 0.503

/-- Horizontal UAV speed `v_h[n] = ‖q[n+1] - q[n]‖ / δ` in transition `n` (line 811). -/
noncomputable def uavHorizSpeed {N : ℕ} (δ : ℝ) (q : Fin (N + 1) → PlanePos) (n : Fin N) : ℝ :=
  ‖q n.succ - q n.castSucc‖ / δ

theorem uavHorizSpeed_def {N : ℕ} (δ : ℝ) (q : Fin (N + 1) → PlanePos) (n : Fin N) :
    uavHorizSpeed δ q n = ‖q n.succ - q n.castSucc‖ / δ := by rfl

@[simp, grind =]
theorem uavHorizSpeed_apply {N : ℕ} (δ : ℝ) (q : Fin (N + 1) → PlanePos) (n : Fin N) :
    uavHorizSpeed δ q n = ‖q n.succ - q n.castSucc‖ / δ := by rfl

/-- Rotary-wing UAV propulsion power `P_h(v)` at horizontal speed `v` (eq. (38)):
blade profile, induced, and parasite drag components. -/
noncomputable def propulsionPower (prm : PropulsionParams) (v : ℝ) : ℝ :=
  prm.P₀ * (1 + 3 * v ^ 2 / prm.Utip ^ 2) +
    prm.Pᵢ * Real.sqrt (Real.sqrt (1 + v ^ 4 / (4 * prm.v₀ ^ 4)) - v ^ 2 / (2 * prm.v₀ ^ 2)) +
    (1 / 2) * prm.d₁ * prm.ρ * prm.s * prm.A * v ^ 3

theorem propulsionPower_def (prm : PropulsionParams) (v : ℝ) :
    propulsionPower prm v =
      prm.P₀ * (1 + 3 * v ^ 2 / prm.Utip ^ 2) +
        prm.Pᵢ * Real.sqrt (Real.sqrt (1 + v ^ 4 / (4 * prm.v₀ ^ 4)) - v ^ 2 / (2 * prm.v₀ ^ 2)) +
        (1 / 2) * prm.d₁ * prm.ρ * prm.s * prm.A * v ^ 3 := by rfl

@[simp, grind =]
theorem propulsionPower_zero (prm : PropulsionParams) :
    propulsionPower prm 0 = prm.P₀ + prm.Pᵢ := by
  simp [propulsionPower_def]

/-- The inner radicand `√(1 + v^4 / (4 v_0^4)) - v^2 / (2 v_0^2)` in `propulsionPower` is strictly
positive for all real speeds `v` and `v₀ ≠ 0`, guarding `Real.sqrt` against negative junk values. -/
theorem inducedPowerRadicand_pos {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (v : ℝ) :
    0 < Real.sqrt (1 + v ^ 4 / (4 * v₀ ^ 4)) - v ^ 2 / (2 * v₀ ^ 2) := by
  have hv₀4 : 0 < 4 * v₀ ^ 4 := by positivity
  have hsq : (v ^ 2 / (2 * v₀ ^ 2)) ^ 2 < 1 + v ^ 4 / (4 * v₀ ^ 4) := by
    have h1 : (v ^ 2 / (2 * v₀ ^ 2)) ^ 2 = v ^ 4 / (4 * v₀ ^ 4) := by ring
    linarith
  have hlt : v ^ 2 / (2 * v₀ ^ 2) < Real.sqrt (1 + v ^ 4 / (4 * v₀ ^ 4)) :=
    Real.lt_sqrt_of_sq_lt hsq
  linarith

/-- Nonnegativity of `propulsionPower prm v` for `v ≥ 0` under nonnegative physical parameters. -/
theorem propulsionPower_nonneg (prm : PropulsionParams)
    (hP₀ : 0 ≤ prm.P₀) (hPᵢ : 0 ≤ prm.Pᵢ) (hd₁ : 0 ≤ prm.d₁)
    (hρ : 0 ≤ prm.ρ) (hs : 0 ≤ prm.s) (hA : 0 ≤ prm.A) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ propulsionPower prm v := by
  rw [propulsionPower_def]
  have h1 : 0 ≤ prm.P₀ * (1 + 3 * v ^ 2 / prm.Utip ^ 2) := by positivity
  have h2 : 0 ≤ prm.Pᵢ * Real.sqrt
      (Real.sqrt (1 + v ^ 4 / (4 * prm.v₀ ^ 4)) - v ^ 2 / (2 * prm.v₀ ^ 2)) :=
    mul_nonneg hPᵢ (Real.sqrt_nonneg _)
  have h3 : 0 ≤ (1 / 2) * prm.d₁ * prm.ρ * prm.s * prm.A * v ^ 3 := by positivity
  linarith

/-- Total propulsion energy `∑_{n=1}^N δ P_h(v_h[n])` over `N` time steps of length `δ`. -/
noncomputable def propulsionEnergy {N : ℕ} (prm : PropulsionParams) (δ : ℝ)
    (q : Fin (N + 1) → PlanePos) : ℝ :=
  ∑ n : Fin N, δ * propulsionPower prm (uavHorizSpeed δ q n)

theorem propulsionEnergy_def {N : ℕ} (prm : PropulsionParams) (δ : ℝ)
    (q : Fin (N + 1) → PlanePos) :
    propulsionEnergy prm δ q = ∑ n : Fin N, δ * propulsionPower prm (uavHorizSpeed δ q n) := by rfl

end Papers.arxiv_2002_09849
