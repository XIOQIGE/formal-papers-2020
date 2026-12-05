module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hieu Tran-Dinh, Sumit Gautam, Symeon
   Chatzinotas, Bjorn Ottersten, "Throughput Maximization for Wireless Communication systems
   with Backscatter- and Cache-assisted UAV Technology", arXiv:2011.07955 (v1),
   https://arxiv.org/abs/2011.07955. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Backscatter- and Cache-Assisted UAV Communications: System Model and Energy Harvesting

Ground-to-air geometry, UAV mobility constraints, Rician fading channels, linear and non-linear
energy harvesting models, and energy feasibility predicates for Dinh-Hieu Tran, Sumit Gautam,
Symeon Chatzinotas, and Björn Ottersten, *Throughput Maximization for Wireless Communication
systems with Backscatter- and Cache-assisted UAV Technology* (`arXiv:2011.07955v1`,
`Main_Arxiv.tex`).

## Main declarations

- **Interval clipping**: `clipInterval`, `le_clipInterval_left`, `clipInterval_le_right`,
  `clipInterval_eq_self`, `clipInterval_le_self`, `le_clipInterval`.
- **Ground-to-air geometry & mobility**: `HorizPos`, `vec2`, `vec2_apply_zero`, `vec2_apply_one`,
  `norm_sq_vec2_sub`, `slotDuration`, `maxStepDist`, `IsTrajectoryFeasible`, `groundToAirDistSq`,
  `groundToAirDist`.
- **Channel & Rician fading**: `largeScaleFading`, `largeScaleFading_eq_div_rpow`,
  `ricianSmallScaleFading`, `channelCoeff`, `normSq_channelCoeff`, `rician_weights_sum_sq_eq_one`,
  `integral_normSq_ricianSmallScaleFading`, `integral_normSq_channelCoeff`.
- **Linear & non-linear energy harvesting**: `lehHarvestedEnergy`, `nlehOffset`,
  `nlehHarvestedPower`, `nlehHarvestedEnergy`, `nlehHarvestedPower_zero`,
  `nlehHarvestedPower_nonneg`, `nlehHarvestedPower_strictMono`, `nlehHarvestedPower_lt_max`,
  `tendsto_nlehHarvestedPower_atTop`, `backcomEnergyConsumption`, slot/cumulative/total LEH and
  NLEH energy feasibility predicates and equivalence lemmas (`cumulative_leh_eq_iff_slot_eq`,
  `cumulative_nleh_eq_iff_slot_eq`).

## Source correspondence

Anchored to `Main_Arxiv.tex` (`arXiv:2011.07955v1`):
- Section II, ground-to-air channel (Eqs. (1)–(6)):
  `HorizPos` through `integral_normSq_channelCoeff`.
- Section II-B, LEH & NLEH constraints (Eqs. (7)–(9)): `lehHarvestedEnergy`
  through `cumulative_nleh_eq_iff_slot_eq`.

## Implementation notes

- In Eqs. (7a), (7b), and line 255, the source writes `\mathbb{E}[h_{su}^n]`
  for the expected channel power gain `\mathbb{E}[|h_{su}^n|^2] = \psi_{su}^n` substituted in
  Eqs. (9a)–(9b); `Defs.lean` uses the channel power gain directly.
- Equations (8) and (9) write `\sum_{i=1}^n \tau_n \delta_t P_c` with
  summand index `n`; `IsCumulativeLEHEnergyFeasible` and `IsCumulativeNLEHEnergyFeasible` sum
  over `i ∈ Finset.Iic n`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2011_07955

open Filter MeasureTheory
open scoped Topology

section IntervalClipping

/-- Interval clipping projection `[x]_a^b = max a (min b x)` onto `[a, b]`. -/
noncomputable def clipInterval (a b x : ℝ) : ℝ := max a (min b x)

/-- Unfolding lemma for `clipInterval`. -/
theorem clipInterval_def (a b x : ℝ) : clipInterval a b x = max a (min b x) := by rfl

/-- The clipped value `clipInterval a b x` is always at least the lower bound `a`. -/
@[simp]
theorem le_clipInterval_left (a b x : ℝ) : a ≤ clipInterval a b x := le_max_left a (min b x)

/-- The clipped value `clipInterval a b x` is at most `b` whenever `a ≤ b`. -/
@[simp]
theorem clipInterval_le_right {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clipInterval a b x ≤ b :=
  max_le hab (min_le_left b x)

/-- Clipping leaves any `x` already in `[a, b]` unchanged. -/
@[simp]
theorem clipInterval_eq_self {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    clipInterval a b x = x := by
  rw [clipInterval_def, min_eq_right hxb, max_eq_right hax]

/-- Clipping an element `x ≥ a` onto `[a, b]` never exceeds `x`. -/
theorem clipInterval_le_self {a : ℝ} (b : ℝ) {x : ℝ} (hax : a ≤ x) :
    clipInterval a b x ≤ x := by
  rw [clipInterval_def]
  exact max_le hax (min_le_right b x)

/-- Monotonicity of lower-bound insertion into `clipInterval a b x`. -/
theorem le_clipInterval (a : ℝ) {b c x : ℝ} (hcb : c ≤ b) (hcx : c ≤ x) :
    c ≤ clipInterval a b x := by
  rw [clipInterval_def]
  exact le_max_of_le_right (le_min hcb hcx)

end IntervalClipping

section GeometryAndMobility

/-- Horizontal position of a ground or aerial node in `ℝ²`. -/
abbrev HorizPos := EuclideanSpace ℝ (Fin 2)

/-- Constructs a 2D horizontal position vector `[x, y]^T` in `HorizPos`. -/
noncomputable def vec2 (x y : ℝ) : HorizPos := WithLp.toLp 2 ![x, y]

/-- First coordinate of `vec2 x y`. -/
@[simp]
theorem vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := by rfl

/-- Second coordinate of `vec2 x y`. -/
@[simp]
theorem vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := by rfl

/-- Squared Euclidean distance between `vec2 x1 y1` and `vec2 x2 y2`. -/
theorem norm_sq_vec2_sub (x1 y1 x2 y2 : ℝ) :
    ‖vec2 x1 y1 - vec2 x2 y2‖ ^ 2 = (x1 - x2) ^ 2 + (y1 - y2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Duration of each equal time slot `δ_t = T / N` over total flight time `T` and `N` slots. -/
noncomputable def slotDuration (T : ℝ) (N : ℕ) : ℝ := T / N

/-- Unfolding lemma for `slotDuration`. -/
theorem slotDuration_def (T : ℝ) (N : ℕ) : slotDuration T N = T / N := by rfl

/-- Slot duration is positive whenever total flight time `T` and slot count `N` are positive. -/
@[simp]
theorem slotDuration_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) : 0 < slotDuration T N :=
  div_pos hT (Nat.cast_pos.mpr hN)

/-- Multiplying the slot count `N` by `slotDuration T N` recovers total flight time `T` when
`N ≠ 0`. -/
@[simp]
theorem mul_slotDuration (T : ℝ) {N : ℕ} (hN : N ≠ 0) :
    (N : ℝ) * slotDuration T N = T := by
  rw [slotDuration_def]
  exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN)

/-- The sum of slot durations across `N` slots recovers total flight time `T` when `N ≠ 0`. -/
theorem sum_slotDuration (T : ℝ) {N : ℕ} (hN : N ≠ 0) :
    ∑ _ : Fin N, slotDuration T N = T := by
  simp [hN]

/-- Maximum horizontal step distance `δ_d = V_max * δ_t` allowed per time slot. -/
noncomputable def maxStepDist (Vmax δt : ℝ) : ℝ := Vmax * δt

/-- Unfolding lemma for `maxStepDist`. -/
theorem maxStepDist_def (Vmax δt : ℝ) : maxStepDist Vmax δt = Vmax * δt := by rfl

/-- Maximum step distance is non-negative when speed bound and slot duration are non-negative. -/
@[simp]
theorem maxStepDist_nonneg {Vmax δt : ℝ} (hV : 0 ≤ Vmax) (hδ : 0 ≤ δt) :
    0 ≤ maxStepDist Vmax δt :=
  mul_nonneg hV hδ

/-- Trajectory feasibility: bounded per-slot displacement and prescribed initial/final endpoints. -/
def IsTrajectoryFeasible {N : ℕ} (q : Fin (N + 1) → HorizPos) (qI qF : HorizPos)
    (Vmax δt : ℝ) : Prop :=
  (∀ n : Fin N, ‖q n.succ - q n.castSucc‖ ≤ maxStepDist Vmax δt) ∧
    q 0 = qI ∧ q (Fin.last N) = qF

/-- Characterization of `IsTrajectoryFeasible`. -/
@[simp, grind =]
theorem isTrajectoryFeasible_iff {N : ℕ} (q : Fin (N + 1) → HorizPos) (qI qF : HorizPos)
    (Vmax δt : ℝ) :
    IsTrajectoryFeasible q qI qF Vmax δt ↔
      (∀ n : Fin N, ‖q n.succ - q n.castSucc‖ ≤ maxStepDist Vmax δt) ∧
        q 0 = qI ∧ q (Fin.last N) = qF :=
  Iff.rfl

/-- Squared 3D ground-to-air distance `H ^ 2 + ‖q - w‖ ^ 2` at fixed UAV altitude `H`. -/
noncomputable def groundToAirDistSq (H : ℝ) (q w : HorizPos) : ℝ := H ^ 2 + ‖q - w‖ ^ 2

/-- Unfolding lemma for `groundToAirDistSq`. -/
theorem groundToAirDistSq_def (H : ℝ) (q w : HorizPos) :
    groundToAirDistSq H q w = H ^ 2 + ‖q - w‖ ^ 2 := by rfl

/-- Squared ground-to-air distance is non-negative. -/
@[simp]
theorem groundToAirDistSq_nonneg (H : ℝ) (q w : HorizPos) : 0 ≤ groundToAirDistSq H q w := by
  rw [groundToAirDistSq_def]
  positivity

/-- Squared ground-to-air distance is strictly positive whenever altitude `H ≠ 0`. -/
@[simp]
theorem groundToAirDistSq_pos {H : ℝ} (hH : H ≠ 0) (q w : HorizPos) :
    0 < groundToAirDistSq H q w := by
  rw [groundToAirDistSq_def]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hH) (sq_nonneg _)

/-- Squared ground-to-air distance is bounded below by `H ^ 2`. -/
theorem le_groundToAirDistSq (H : ℝ) (q w : HorizPos) : H ^ 2 ≤ groundToAirDistSq H q w := by
  rw [groundToAirDistSq_def]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- 3D ground-to-air Euclidean distance `√(H ^ 2 + ‖q - w‖ ^ 2)` at fixed UAV altitude `H`. -/
noncomputable def groundToAirDist (H : ℝ) (q w : HorizPos) : ℝ :=
  Real.sqrt (H ^ 2 + ‖q - w‖ ^ 2)

/-- Unfolding lemma for `groundToAirDist`. -/
theorem groundToAirDist_def (H : ℝ) (q w : HorizPos) :
    groundToAirDist H q w = Real.sqrt (H ^ 2 + ‖q - w‖ ^ 2) := by rfl

/-- Ground-to-air distance is non-negative. -/
@[simp]
theorem groundToAirDist_nonneg (H : ℝ) (q w : HorizPos) : 0 ≤ groundToAirDist H q w :=
  Real.sqrt_nonneg _

/-- Ground-to-air distance is strictly positive whenever altitude `H ≠ 0`. -/
@[simp]
theorem groundToAirDist_pos {H : ℝ} (hH : H ≠ 0) (q w : HorizPos) :
    0 < groundToAirDist H q w := by
  rw [groundToAirDist_def, Real.sqrt_pos]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hH) (sq_nonneg _)

/-- Squaring the ground-to-air distance yields `H ^ 2 + ‖q - w‖ ^ 2`. -/
theorem groundToAirDist_sq (H : ℝ) (q w : HorizPos) :
    (groundToAirDist H q w) ^ 2 = H ^ 2 + ‖q - w‖ ^ 2 := by
  rw [groundToAirDist_def]
  exact Real.sq_sqrt (by positivity)

end GeometryAndMobility

section ChannelAndRicianFading

/-- Large-scale path-loss channel gain `ω0 * d ^ (-α)` with reference gain `ω0` and exponent `α`.
-/
noncomputable def largeScaleFading (ω0 α H : ℝ) (q w : HorizPos) : ℝ :=
  ω0 * (groundToAirDist H q w) ^ (-α)

/-- Unfolding lemma for `largeScaleFading`. -/
theorem largeScaleFading_def (ω0 α H : ℝ) (q w : HorizPos) :
    largeScaleFading ω0 α H q w = ω0 * (groundToAirDist H q w) ^ (-α) := by rfl

/-- Algebraic form of large-scale fading as `ω0 / (H ^ 2 + ‖q - w‖ ^ 2) ^ (α / 2)` for `0 < H`.
-/
theorem largeScaleFading_eq_div_rpow {ω0 α H : ℝ} (hH : 0 < H) (q w : HorizPos) :
    largeScaleFading ω0 α H q w = ω0 / (H ^ 2 + ‖q - w‖ ^ 2) ^ (α / 2) := by
  have hsq : 0 < H ^ 2 + ‖q - w‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hH) (sq_nonneg _)
  rw [largeScaleFading_def, groundToAirDist_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hsq.le]
  have hexp : (1 / 2 : ℝ) * -α = -(α / 2) := by ring
  rw [hexp, Real.rpow_neg hsq.le]
  exact (div_eq_mul_inv _ _).symm

/-- Large-scale fading is strictly positive when `0 < ω0` and `0 < H`. -/
theorem largeScaleFading_pos {ω0 α H : ℝ} (hω0 : 0 < ω0) (hH : 0 < H) (q w : HorizPos) :
    0 < largeScaleFading ω0 α H q w := by
  rw [largeScaleFading_eq_div_rpow hH]
  have hsq : 0 < H ^ 2 + ‖q - w‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hH) (sq_nonneg _)
  exact div_pos hω0 (Real.rpow_pos_of_pos hsq _)

/-- Rician small-scale fading coefficient combining deterministic LoS and scattered NLoS paths. -/
noncomputable def ricianSmallScaleFading (K : ℝ) (hLoS hNLoS : ℂ) : ℂ :=
  ((Real.sqrt (K / (1 + K)) : ℝ) : ℂ) * hLoS + ((Real.sqrt (1 / (1 + K)) : ℝ) : ℂ) * hNLoS

/-- Unfolding lemma for `ricianSmallScaleFading`. -/
theorem ricianSmallScaleFading_def (K : ℝ) (hLoS hNLoS : ℂ) :
    ricianSmallScaleFading K hLoS hNLoS =
      ((Real.sqrt (K / (1 + K)) : ℝ) : ℂ) * hLoS +
        ((Real.sqrt (1 / (1 + K)) : ℝ) : ℂ) * hNLoS := by rfl

/-- Composite baseband channel coefficient `√ψ * hTilde`. -/
noncomputable def channelCoeff (ψ : ℝ) (hTilde : ℂ) : ℂ :=
  ((Real.sqrt ψ : ℝ) : ℂ) * hTilde

/-- Unfolding lemma for `channelCoeff`. -/
theorem channelCoeff_def (ψ : ℝ) (hTilde : ℂ) :
    channelCoeff ψ hTilde = ((Real.sqrt ψ : ℝ) : ℂ) * hTilde := by rfl

/-- Squared magnitude of the channel coefficient equals `ψ * Complex.normSq hTilde` for `0 ≤ ψ`. -/
theorem normSq_channelCoeff {ψ : ℝ} (hψ : 0 ≤ ψ) (hTilde : ℂ) :
    Complex.normSq (channelCoeff ψ hTilde) = ψ * Complex.normSq hTilde := by
  rw [channelCoeff_def, map_mul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hψ]

/-- The squared Rician power weights `√(K / (1 + K))` and `√(1 / (1 + K))` sum to `1` for
`0 ≤ K`. -/
theorem rician_weights_sum_sq_eq_one {K : ℝ} (hK : 0 ≤ K) :
    (Real.sqrt (K / (1 + K))) ^ 2 + (Real.sqrt (1 / (1 + K))) ^ 2 = 1 := by
  have h1K : 0 < 1 + K := by linarith
  rw [Real.sq_sqrt (div_nonneg hK h1K.le), Real.sq_sqrt (div_nonneg zero_le_one h1K.le)]
  field_simp [h1K.ne']
  ring

/-- Expected squared magnitude of Rician small-scale fading equals `1` when the LoS component has
unit modulus and the NLoS component has zero mean and unit expected power. -/
theorem integral_normSq_ricianSmallScaleFading {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K) {hLoS : ℂ}
    (hLoS_sq : Complex.normSq hLoS = 1) {hNLoS : Ω → ℂ} (hNLoS_int : Integrable hNLoS μ)
    (hNLoS_sq_int : Integrable (fun ω ↦ Complex.normSq (hNLoS ω)) μ)
    (hNLoS_mean : ∫ ω, hNLoS ω ∂μ = 0)
    (hNLoS_pow : ∫ ω, Complex.normSq (hNLoS ω) ∂μ = 1) :
    ∫ ω, Complex.normSq (ricianSmallScaleFading K hLoS (hNLoS ω)) ∂μ = 1 := by
  let a : ℝ := Real.sqrt (K / (1 + K))
  let b : ℝ := Real.sqrt (1 / (1 + K))
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star hLoS))
  have h_expand : ∀ ω, Complex.normSq (ricianSmallScaleFading K hLoS (hNLoS ω)) =
      a ^ 2 * Complex.normSq hLoS + b ^ 2 * Complex.normSq (hNLoS ω) +
        2 * a * b * L (hNLoS ω) := by
    intro ω
    rw [ricianSmallScaleFading_def]
    simp only [L, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.mul_apply', Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
    change (a * hLoS.re + b * (hNLoS ω).re) * (a * hLoS.re + b * (hNLoS ω).re) +
        (a * hLoS.im + b * (hNLoS ω).im) * (a * hLoS.im + b * (hNLoS ω).im) =
      a ^ 2 * (hLoS.re * hLoS.re + hLoS.im * hLoS.im) +
        b ^ 2 * ((hNLoS ω).re * (hNLoS ω).re + (hNLoS ω).im * (hNLoS ω).im) +
        2 * a * b * (hLoS.re * (hNLoS ω).re - -hLoS.im * (hNLoS ω).im)
    ring
  simp_rw [h_expand]
  have hL_int : Integrable (fun ω ↦ L (hNLoS ω)) μ := L.integrable_comp hNLoS_int
  have h_cross_int : Integrable (fun ω ↦ 2 * a * b * L (hNLoS ω)) μ :=
    hL_int.const_mul (2 * a * b)
  have h_cross_zero : ∫ ω, 2 * a * b * L (hNLoS ω) ∂μ = 0 := by
    rw [integral_const_mul, L.integral_comp_comm hNLoS_int, hNLoS_mean, map_zero, mul_zero]
  have h_term1_int : Integrable (fun _ : Ω ↦ a ^ 2 * Complex.normSq hLoS) μ :=
    integrable_const _
  have h_term2_int : Integrable (fun ω ↦ b ^ 2 * Complex.normSq (hNLoS ω)) μ :=
    hNLoS_sq_int.const_mul (b ^ 2)
  have h12_int :
      Integrable (fun ω ↦ a ^ 2 * Complex.normSq hLoS + b ^ 2 * Complex.normSq (hNLoS ω)) μ :=
    h_term1_int.add h_term2_int
  rw [integral_add h12_int h_cross_int, integral_add h_term1_int h_term2_int, h_cross_zero,
    add_zero, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul, hLoS_sq, hNLoS_pow, mul_one, mul_one]
  exact rician_weights_sum_sq_eq_one hK

/-- Expected squared magnitude of `channelCoeff (largeScaleFading ω0 α H q w) hTilde` equals
`ω0 / (H ^ 2 + ‖q - w‖ ^ 2) ^ (α / 2)` whenever `0 ≤ ω0`, `0 < H`, and `𝔼[|hTilde|²] = 1`. -/
theorem integral_normSq_channelCoeff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ω0 α H : ℝ} (hω0 : 0 ≤ ω0) (hH : 0 < H) (q w : HorizPos) {hTilde : Ω → ℂ}
    (hpow : ∫ ω, Complex.normSq (hTilde ω) ∂μ = 1) :
    ∫ ω, Complex.normSq (channelCoeff (largeScaleFading ω0 α H q w) (hTilde ω)) ∂μ =
      ω0 / (H ^ 2 + ‖q - w‖ ^ 2) ^ (α / 2) := by
  have hψ_nn : 0 ≤ largeScaleFading ω0 α H q w := by
    rw [largeScaleFading_eq_div_rpow hH]
    exact div_nonneg hω0 (Real.rpow_nonneg (by positivity) _)
  simp_rw [normSq_channelCoeff hψ_nn, integral_const_mul, hpow, mul_one]
  exact largeScaleFading_eq_div_rpow hH q w

end ChannelAndRicianFading

section EnergyHarvesting

/-- Harvested energy under the linear energy harvesting (LEH) model at one time slot. -/
noncomputable def lehHarvestedEnergy (μ τ δt Ps ω0 α H : ℝ) (q ws : HorizPos) : ℝ :=
  μ * (1 - τ) * δt * ω0 * Ps / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2)

/-- Unfolding lemma for `lehHarvestedEnergy`. -/
theorem lehHarvestedEnergy_def (μ τ δt Ps ω0 α H : ℝ) (q ws : HorizPos) :
    lehHarvestedEnergy μ τ δt Ps ω0 α H q ws =
      μ * (1 - τ) * δt * ω0 * Ps / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) := by rfl

/-- Relation between `lehHarvestedEnergy` and `largeScaleFading` for positive altitude `H`. -/
theorem lehHarvestedEnergy_eq_mul_largeScaleFading {μ τ δt Ps ω0 α H : ℝ} (hH : 0 < H)
    (q ws : HorizPos) :
    lehHarvestedEnergy μ τ δt Ps ω0 α H q ws =
      μ * (1 - τ) * δt * Ps * largeScaleFading ω0 α H q ws := by
  rw [lehHarvestedEnergy_def, largeScaleFading_eq_div_rpow hH]
  ring

/-- Linear harvested energy is non-negative under non-negative physical parameters and `τ ≤ 1`. -/
theorem lehHarvestedEnergy_nonneg {μ τ δt Ps ω0 α H : ℝ} (hμ : 0 ≤ μ) (hτ : τ ≤ 1)
    (hδt : 0 ≤ δt) (hPs : 0 ≤ Ps) (hω0 : 0 ≤ ω0) (q ws : HorizPos) :
    0 ≤ lehHarvestedEnergy μ τ δt Ps ω0 α H q ws := by
  rw [lehHarvestedEnergy_def]
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ
  have hden : 0 ≤ (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) := Real.rpow_nonneg (by positivity) _
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hμ h1τ) hδt) hω0) hPs) hden

/-- Zero-input offset `φ = 1 / (1 + exp (β * ν))` of the sigmoidal non-linear EH model. -/
noncomputable def nlehOffset (β ν : ℝ) : ℝ := 1 / (1 + Real.exp (β * ν))

/-- Unfolding lemma for `nlehOffset`. -/
theorem nlehOffset_def (β ν : ℝ) : nlehOffset β ν = 1 / (1 + Real.exp (β * ν)) := by rfl

/-- The NLEH offset `φ` is strictly positive. -/
theorem nlehOffset_pos (β ν : ℝ) : 0 < nlehOffset β ν := by
  rw [nlehOffset_def]
  positivity

/-- The NLEH offset `φ` is strictly less than `1` when `0 < β * ν`. -/
theorem nlehOffset_lt_one {β ν : ℝ} (h : 0 < β * ν) : nlehOffset β ν < 1 := by
  rw [nlehOffset_def]
  have hexp : 1 < Real.exp (β * ν) := Real.one_lt_exp_iff.mpr h
  exact div_lt_one (by linarith) |>.mpr (by linarith)

/-- The NLEH offset `φ` is strictly less than `1` when both `β` and `ν` are positive. -/
theorem nlehOffset_lt_one_of_pos {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) : nlehOffset β ν < 1 :=
  nlehOffset_lt_one (mul_pos hβ hν)

/-- The normalization denominator `1 - φ` of the NLEH model is strictly positive. -/
theorem one_sub_nlehOffset_pos (β ν : ℝ) : 0 < 1 - nlehOffset β ν := by
  rw [nlehOffset_def]
  have hexp : 0 < Real.exp (β * ν) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (β * ν) := by linarith
  rw [sub_pos, div_lt_one hden]
  linarith

/-- Instantaneous harvested power under the sigmoidal non-linear energy harvesting (NLEH) model
as a function of received RF power `Prx`. -/
noncomputable def nlehHarvestedPower (Ξ β ν Prx : ℝ) : ℝ :=
  (Ξ / (1 - nlehOffset β ν)) * (1 / (1 + Real.exp (-β * Prx + β * ν)) - nlehOffset β ν)

/-- Unfolding lemma for `nlehHarvestedPower`. -/
theorem nlehHarvestedPower_def (Ξ β ν Prx : ℝ) :
    nlehHarvestedPower Ξ β ν Prx =
      (Ξ / (1 - nlehOffset β ν)) * (1 / (1 + Real.exp (-β * Prx + β * ν)) - nlehOffset β ν) :=
  by rfl

/-- Harvested energy under the sigmoidal non-linear energy harvesting (NLEH) model at one time
slot. -/
noncomputable def nlehHarvestedEnergy (τ δt Ξ β ν Ps ω0 α H : ℝ) (q ws : HorizPos) : ℝ :=
  (1 - τ) * δt * (Ξ / (1 - nlehOffset β ν)) *
    (1 / (1 + Real.exp (-β * Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) + β * ν)) -
      nlehOffset β ν)

/-- Unfolding lemma for `nlehHarvestedEnergy`. -/
theorem nlehHarvestedEnergy_def (τ δt Ξ β ν Ps ω0 α H : ℝ) (q ws : HorizPos) :
    nlehHarvestedEnergy τ δt Ξ β ν Ps ω0 α H q ws =
      (1 - τ) * δt * (Ξ / (1 - nlehOffset β ν)) *
        (1 / (1 + Real.exp (-β * Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) + β * ν)) -
          nlehOffset β ν) :=
  by rfl

/-- Expresses `nlehHarvestedEnergy` in terms of `nlehHarvestedPower` evaluated at expected
received RF power. -/
theorem nlehHarvestedEnergy_eq_mul_nlehHarvestedPower (τ δt Ξ β ν Ps ω0 α H : ℝ)
    (q ws : HorizPos) :
    nlehHarvestedEnergy τ δt Ξ β ν Ps ω0 α H q ws =
      (1 - τ) * δt * nlehHarvestedPower Ξ β ν (Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2)) := by
  rw [nlehHarvestedEnergy_def, nlehHarvestedPower_def]
  have hexp : -β * (Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2)) + β * ν =
      -β * Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) + β * ν := by
    ring
  rw [hexp]
  ring

/-- Non-linear harvested power vanishes at zero received RF power. -/
@[simp]
theorem nlehHarvestedPower_zero (Ξ β ν : ℝ) : nlehHarvestedPower Ξ β ν 0 = 0 := by
  rw [nlehHarvestedPower_def, nlehOffset_def]
  simp

/-- Non-linear harvested power is non-negative for non-negative RF power and circuit parameters
satisfying `0 < β * ν`. -/
theorem nlehHarvestedPower_nonneg {Ξ β ν Prx : ℝ} (hΞ : 0 ≤ Ξ) (hβ : 0 ≤ β)
    (hβν : 0 < β * ν) (hPrx : 0 ≤ Prx) : 0 ≤ nlehHarvestedPower Ξ β ν Prx := by
  rw [nlehHarvestedPower_def]
  have h1φ : 0 < 1 - nlehOffset β ν := sub_pos.mpr (nlehOffset_lt_one hβν)
  have hcoeff : 0 ≤ Ξ / (1 - nlehOffset β ν) := div_nonneg hΞ h1φ.le
  have h_le : -β * Prx + β * ν ≤ β * ν := by
    have hmul : 0 ≤ β * Prx := mul_nonneg hβ hPrx
    linarith
  have hexp_le : Real.exp (-β * Prx + β * ν) ≤ Real.exp (β * ν) := Real.exp_le_exp.mpr h_le
  have hden_pos : 0 < 1 + Real.exp (-β * Prx + β * ν) := by positivity
  have hdiff : 0 ≤ 1 / (1 + Real.exp (-β * Prx + β * ν)) - nlehOffset β ν := by
    rw [nlehOffset_def, sub_nonneg]
    exact one_div_le_one_div_of_le hden_pos (by linarith)
  exact mul_nonneg hcoeff hdiff

/-- Non-linear harvested energy is non-negative under valid slot fractions and non-negative system
parameters. -/
theorem nlehHarvestedEnergy_nonneg {τ δt Ξ β ν Ps ω0 α H : ℝ} (hτ : τ ≤ 1) (hδt : 0 ≤ δt)
    (hΞ : 0 ≤ Ξ) (hβ : 0 ≤ β) (hβν : 0 < β * ν) (hPs : 0 ≤ Ps) (hω0 : 0 ≤ ω0)
    (q ws : HorizPos) : 0 ≤ nlehHarvestedEnergy τ δt Ξ β ν Ps ω0 α H q ws := by
  rw [nlehHarvestedEnergy_eq_mul_nlehHarvestedPower]
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ
  have hPrx : 0 ≤ Ps * ω0 / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) :=
    div_nonneg (mul_nonneg hPs hω0) (Real.rpow_nonneg (by positivity) _)
  exact mul_nonneg (mul_nonneg h1τ hδt) (nlehHarvestedPower_nonneg hΞ hβ hβν hPrx)

/-- Non-linear harvested power is strictly increasing in the received RF power when `0 < Ξ`,
`0 < β`, and `0 < ν`. -/
theorem nlehHarvestedPower_strictMono {Ξ β ν : ℝ} (hΞ : 0 < Ξ) (hβ : 0 < β) (hν : 0 < ν) :
    StrictMono (nlehHarvestedPower Ξ β ν) := by
  intro p₁ p₂ hp
  rw [nlehHarvestedPower_def, nlehHarvestedPower_def]
  have h1φ : 0 < 1 - nlehOffset β ν := sub_pos.mpr (nlehOffset_lt_one_of_pos hβ hν)
  have hcoeff : 0 < Ξ / (1 - nlehOffset β ν) := div_pos hΞ h1φ
  have hexp_lt : Real.exp (-β * p₂ + β * ν) < Real.exp (-β * p₁ + β * ν) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hden_pos : 0 < 1 + Real.exp (-β * p₂ + β * ν) := by positivity
  have hsig_lt :
      1 / (1 + Real.exp (-β * p₁ + β * ν)) < 1 / (1 + Real.exp (-β * p₂ + β * ν)) :=
    one_div_lt_one_div_of_lt hden_pos (by linarith)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hsig_lt _) hcoeff

/-- Non-linear harvested power is strictly bounded above by the saturation power `Ξ`. -/
theorem nlehHarvestedPower_lt_max {Ξ β ν : ℝ} (hΞ : 0 < Ξ) (hβ : 0 < β) (hν : 0 < ν)
    (Prx : ℝ) : nlehHarvestedPower Ξ β ν Prx < Ξ := by
  rw [nlehHarvestedPower_def]
  have h1φ : 0 < 1 - nlehOffset β ν := sub_pos.mpr (nlehOffset_lt_one_of_pos hβ hν)
  have hcoeff : 0 < Ξ / (1 - nlehOffset β ν) := div_pos hΞ h1φ
  have hsig_lt_one : 1 / (1 + Real.exp (-β * Prx + β * ν)) < 1 := by
    have hexp : 0 < Real.exp (-β * Prx + β * ν) := Real.exp_pos _
    exact (div_lt_one (by linarith)).mpr (by linarith)
  calc
    (Ξ / (1 - nlehOffset β ν)) * (1 / (1 + Real.exp (-β * Prx + β * ν)) - nlehOffset β ν)
        < (Ξ / (1 - nlehOffset β ν)) * (1 - nlehOffset β ν) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_right hsig_lt_one _) hcoeff
    _ = Ξ := div_mul_cancel₀ Ξ h1φ.ne'

/-- Non-linear harvested power saturates at `Ξ` as the received RF power tends to `∞`. -/
theorem tendsto_nlehHarvestedPower_atTop (Ξ : ℝ) {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) :
    Tendsto (nlehHarvestedPower Ξ β ν) atTop (𝓝 Ξ) := by
  have h1φ : 0 < 1 - nlehOffset β ν := sub_pos.mpr (nlehOffset_lt_one_of_pos hβ hν)
  have h_arg : Tendsto (fun Prx : ℝ ↦ -β * Prx + β * ν) atTop atBot := by
    have h_neg : Tendsto (fun Prx : ℝ ↦ (-β) * Prx) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ) tendsto_id
    exact h_neg.atBot_add tendsto_const_nhds
  have h_exp : Tendsto (fun Prx : ℝ ↦ Real.exp (-β * Prx + β * ν)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h_arg
  have h_den : Tendsto (fun Prx : ℝ ↦ 1 + Real.exp (-β * Prx + β * ν)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add h_exp
  have h_inv : Tendsto (fun Prx : ℝ ↦ 1 / (1 + Real.exp (-β * Prx + β * ν))) atTop (𝓝 1) := by
    have h_div : Tendsto (fun Prx : ℝ ↦ (1 : ℝ) / (1 + Real.exp (-β * Prx + β * ν)))
        atTop (𝓝 (1 / 1)) :=
      tendsto_const_nhds.div h_den one_ne_zero
    rwa [div_one] at h_div
  have h_diff :
      Tendsto (fun Prx : ℝ ↦ 1 / (1 + Real.exp (-β * Prx + β * ν)) - nlehOffset β ν)
        atTop (𝓝 (1 - nlehOffset β ν)) :=
    h_inv.sub tendsto_const_nhds
  have h_prod :
      Tendsto (fun Prx : ℝ ↦ nlehHarvestedPower Ξ β ν Prx)
        atTop (𝓝 ((Ξ / (1 - nlehOffset β ν)) * (1 - nlehOffset β ν))) := by
    simpa only [nlehHarvestedPower_def] using h_diff.const_mul (Ξ / (1 - nlehOffset β ν))
  rwa [div_mul_cancel₀ Ξ h1φ.ne'] at h_prod

/-- Backscatter circuit energy consumption `τ * δ_t * P_c` at one time slot. -/
noncomputable def backcomEnergyConsumption (τ δt Pc : ℝ) : ℝ := τ * δt * Pc

/-- Unfolding lemma for `backcomEnergyConsumption`. -/
theorem backcomEnergyConsumption_def (τ δt Pc : ℝ) :
    backcomEnergyConsumption τ δt Pc = τ * δt * Pc := by rfl

/-- Slot-wise LEH energy feasibility: harvested energy meets circuit consumption in every slot. -/
def IsSlotLEHEnergyFeasible {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc μ Ps ω0 α H : ℝ) (ws : HorizPos) : Prop :=
  ∀ n : Fin N,
    backcomEnergyConsumption (τ n) δt Pc ≤ lehHarvestedEnergy μ (τ n) δt Ps ω0 α H (q n) ws

/-- Characterization of `IsSlotLEHEnergyFeasible`. -/
@[simp, grind =]
theorem isSlotLEHEnergyFeasible_iff {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc μ Ps ω0 α H : ℝ) (ws : HorizPos) :
    IsSlotLEHEnergyFeasible τ q δt Pc μ Ps ω0 α H ws ↔
      ∀ n, backcomEnergyConsumption (τ n) δt Pc ≤
        lehHarvestedEnergy μ (τ n) δt Ps ω0 α H (q n) ws := Iff.rfl

/-- Cumulative LEH energy feasibility: prefix harvested energy meets cumulative consumption up to
every time slot `n`. -/
def IsCumulativeLEHEnergyFeasible {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc μ Ps ω0 α H : ℝ) (ws : HorizPos) : Prop :=
  ∀ n : Fin N, ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc ≤
    ∑ i ∈ Finset.Iic n, lehHarvestedEnergy μ (τ i) δt Ps ω0 α H (q i) ws

/-- Characterization of `IsCumulativeLEHEnergyFeasible`. -/
@[simp, grind =]
theorem isCumulativeLEHEnergyFeasible_iff {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc μ Ps ω0 α H : ℝ) (ws : HorizPos) :
    IsCumulativeLEHEnergyFeasible τ q δt Pc μ Ps ω0 α H ws ↔
      ∀ n, ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc ≤
        ∑ i ∈ Finset.Iic n, lehHarvestedEnergy μ (τ i) δt Ps ω0 α H (q i) ws := Iff.rfl

/-- Total LEH energy feasibility across the full flight horizon. -/
def IsTotalLEHEnergyFeasible {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc μ Ps ω0 α H : ℝ) (ws : HorizPos) : Prop :=
  ∑ n : Fin N, backcomEnergyConsumption (τ n) δt Pc ≤
    ∑ n : Fin N, lehHarvestedEnergy μ (τ n) δt Ps ω0 α H (q n) ws

/-- Characterization of `IsTotalLEHEnergyFeasible`. -/
@[simp, grind =]
theorem isTotalLEHEnergyFeasible_iff {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc μ Ps ω0 α H : ℝ) (ws : HorizPos) :
    IsTotalLEHEnergyFeasible τ q δt Pc μ Ps ω0 α H ws ↔
      ∑ n : Fin N, backcomEnergyConsumption (τ n) δt Pc ≤
        ∑ n : Fin N, lehHarvestedEnergy μ (τ n) δt Ps ω0 α H (q n) ws := Iff.rfl

/-- Slot-wise NLEH energy feasibility: non-linear harvested energy meets consumption in every
slot. -/
def IsSlotNLEHEnergyFeasible {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc Ξ β ν Ps ω0 α H : ℝ) (ws : HorizPos) : Prop :=
  ∀ n : Fin N, backcomEnergyConsumption (τ n) δt Pc ≤
    nlehHarvestedEnergy (τ n) δt Ξ β ν Ps ω0 α H (q n) ws

/-- Characterization of `IsSlotNLEHEnergyFeasible`. -/
@[simp, grind =]
theorem isSlotNLEHEnergyFeasible_iff {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc Ξ β ν Ps ω0 α H : ℝ) (ws : HorizPos) :
    IsSlotNLEHEnergyFeasible τ q δt Pc Ξ β ν Ps ω0 α H ws ↔
      ∀ n, backcomEnergyConsumption (τ n) δt Pc ≤
        nlehHarvestedEnergy (τ n) δt Ξ β ν Ps ω0 α H (q n) ws := Iff.rfl

/-- Cumulative NLEH energy feasibility: prefix harvested energy meets cumulative consumption up to
every time slot `n`. -/
def IsCumulativeNLEHEnergyFeasible {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc Ξ β ν Ps ω0 α H : ℝ) (ws : HorizPos) : Prop :=
  ∀ n : Fin N, ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc ≤
    ∑ i ∈ Finset.Iic n, nlehHarvestedEnergy (τ i) δt Ξ β ν Ps ω0 α H (q i) ws

/-- Characterization of `IsCumulativeNLEHEnergyFeasible`. -/
@[simp, grind =]
theorem isCumulativeNLEHEnergyFeasible_iff {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc Ξ β ν Ps ω0 α H : ℝ) (ws : HorizPos) :
    IsCumulativeNLEHEnergyFeasible τ q δt Pc Ξ β ν Ps ω0 α H ws ↔
      ∀ n, ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc ≤
        ∑ i ∈ Finset.Iic n, nlehHarvestedEnergy (τ i) δt Ξ β ν Ps ω0 α H (q i) ws := Iff.rfl

/-- Total NLEH energy feasibility across the full flight horizon. -/
def IsTotalNLEHEnergyFeasible {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc Ξ β ν Ps ω0 α H : ℝ) (ws : HorizPos) : Prop :=
  ∑ n : Fin N, backcomEnergyConsumption (τ n) δt Pc ≤
    ∑ n : Fin N, nlehHarvestedEnergy (τ n) δt Ξ β ν Ps ω0 α H (q n) ws

/-- Characterization of `IsTotalNLEHEnergyFeasible`. -/
@[simp, grind =]
theorem isTotalNLEHEnergyFeasible_iff {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc Ξ β ν Ps ω0 α H : ℝ) (ws : HorizPos) :
    IsTotalNLEHEnergyFeasible τ q δt Pc Ξ β ν Ps ω0 α H ws ↔
      ∑ n : Fin N, backcomEnergyConsumption (τ n) δt Pc ≤
        ∑ n : Fin N, nlehHarvestedEnergy (τ n) δt Ξ β ν Ps ω0 α H (q n) ws := Iff.rfl

/-- Slot-wise LEH energy feasibility implies cumulative LEH energy feasibility. -/
theorem IsSlotLEHEnergyFeasible.isCumulativeLEHEnergyFeasible {N : ℕ} {τ : Fin N → ℝ}
    {q : Fin N → HorizPos} {δt Pc μ Ps ω0 α H : ℝ} {ws : HorizPos}
    (h : IsSlotLEHEnergyFeasible τ q δt Pc μ Ps ω0 α H ws) :
    IsCumulativeLEHEnergyFeasible τ q δt Pc μ Ps ω0 α H ws :=
  fun _ ↦ Finset.sum_le_sum (fun i _ ↦ h i)

/-- Slot-wise LEH energy feasibility implies total LEH energy feasibility. -/
theorem IsSlotLEHEnergyFeasible.isTotalLEHEnergyFeasible {N : ℕ} {τ : Fin N → ℝ}
    {q : Fin N → HorizPos} {δt Pc μ Ps ω0 α H : ℝ} {ws : HorizPos}
    (h : IsSlotLEHEnergyFeasible τ q δt Pc μ Ps ω0 α H ws) :
    IsTotalLEHEnergyFeasible τ q δt Pc μ Ps ω0 α H ws :=
  Finset.sum_le_sum (fun n _ ↦ h n)

/-- Cumulative LEH energy feasibility implies total LEH energy feasibility. -/
theorem IsCumulativeLEHEnergyFeasible.isTotalLEHEnergyFeasible {N : ℕ} {τ : Fin N → ℝ}
    {q : Fin N → HorizPos} {δt Pc μ Ps ω0 α H : ℝ} {ws : HorizPos}
    (h : IsCumulativeLEHEnergyFeasible τ q δt Pc μ Ps ω0 α H ws) :
    IsTotalLEHEnergyFeasible τ q δt Pc μ Ps ω0 α H ws := by
  rcases N with _ | m
  · simp [IsTotalLEHEnergyFeasible]
  · have hIic : Finset.Iic (Fin.last m) = Finset.univ := by
      ext i
      simp [Fin.le_last]
    simpa [IsTotalLEHEnergyFeasible, hIic] using h (Fin.last m)

/-- Slot-wise NLEH energy feasibility implies cumulative NLEH energy feasibility. -/
theorem IsSlotNLEHEnergyFeasible.isCumulativeNLEHEnergyFeasible {N : ℕ} {τ : Fin N → ℝ}
    {q : Fin N → HorizPos} {δt Pc Ξ β ν Ps ω0 α H : ℝ} {ws : HorizPos}
    (h : IsSlotNLEHEnergyFeasible τ q δt Pc Ξ β ν Ps ω0 α H ws) :
    IsCumulativeNLEHEnergyFeasible τ q δt Pc Ξ β ν Ps ω0 α H ws :=
  fun _ ↦ Finset.sum_le_sum (fun i _ ↦ h i)

/-- Slot-wise NLEH energy feasibility implies total NLEH energy feasibility. -/
theorem IsSlotNLEHEnergyFeasible.isTotalNLEHEnergyFeasible {N : ℕ} {τ : Fin N → ℝ}
    {q : Fin N → HorizPos} {δt Pc Ξ β ν Ps ω0 α H : ℝ} {ws : HorizPos}
    (h : IsSlotNLEHEnergyFeasible τ q δt Pc Ξ β ν Ps ω0 α H ws) :
    IsTotalNLEHEnergyFeasible τ q δt Pc Ξ β ν Ps ω0 α H ws :=
  Finset.sum_le_sum (fun n _ ↦ h n)

/-- Cumulative NLEH energy feasibility implies total NLEH energy feasibility. -/
theorem IsCumulativeNLEHEnergyFeasible.isTotalNLEHEnergyFeasible {N : ℕ} {τ : Fin N → ℝ}
    {q : Fin N → HorizPos} {δt Pc Ξ β ν Ps ω0 α H : ℝ} {ws : HorizPos}
    (h : IsCumulativeNLEHEnergyFeasible τ q δt Pc Ξ β ν Ps ω0 α H ws) :
    IsTotalNLEHEnergyFeasible τ q δt Pc Ξ β ν Ps ω0 α H ws := by
  rcases N with _ | m
  · simp [IsTotalNLEHEnergyFeasible]
  · have hIic : Finset.Iic (Fin.last m) = Finset.univ := by
      ext i
      simp [Fin.le_last]
    simpa [IsTotalNLEHEnergyFeasible, hIic] using h (Fin.last m)

private lemma forall_sum_Iic_eq_iff {N : ℕ} (f g : Fin N → ℝ) :
    (∀ n : Fin N, ∑ i ∈ Finset.Iic n, f i = ∑ i ∈ Finset.Iic n, g i) ↔
      ∀ n : Fin N, f n = g n := by
  constructor
  · intro h n
    rcases N with _ | m
    · exact Fin.elim0 n
    · refine Fin.cases ?_ ?_ n
      · have hIic0 : Finset.Iic (0 : Fin (m + 1)) = {0} := by
          ext i
          simp
        simpa [hIic0] using h 0
      · intro k
        have hIic : Finset.Iic k.succ = insert k.succ (Finset.Iic k.castSucc) := by
          ext i
          simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
            Fin.val_succ, Fin.val_castSucc]
          omega
        have hnotmem : k.succ ∉ Finset.Iic k.castSucc := by
          simp [Fin.le_iff_val_le_val]
        have hk_succ := h k.succ
        have hk_prev := h k.castSucc
        rw [hIic, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem] at hk_succ
        linarith
  · intro h n
    exact Finset.sum_congr rfl (fun i _ ↦ h i)

/-- Cumulative LEH energy equality at every prefix holds if and only if slot-wise LEH energy
equality holds at every slot. -/
theorem cumulative_leh_eq_iff_slot_eq {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc μ Ps ω0 α H : ℝ) (ws : HorizPos) :
    (∀ n : Fin N,
      ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc =
        ∑ i ∈ Finset.Iic n, lehHarvestedEnergy μ (τ i) δt Ps ω0 α H (q i) ws) ↔
      ∀ n : Fin N,
        backcomEnergyConsumption (τ n) δt Pc =
          lehHarvestedEnergy μ (τ n) δt Ps ω0 α H (q n) ws :=
  forall_sum_Iic_eq_iff _ _

/-- Cumulative NLEH energy equality at every prefix holds if and only if slot-wise NLEH energy
equality holds at every slot. -/
theorem cumulative_nleh_eq_iff_slot_eq {N : ℕ} (τ : Fin N → ℝ) (q : Fin N → HorizPos)
    (δt Pc Ξ β ν Ps ω0 α H : ℝ) (ws : HorizPos) :
    (∀ n : Fin N,
      ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc =
        ∑ i ∈ Finset.Iic n, nlehHarvestedEnergy (τ i) δt Ξ β ν Ps ω0 α H (q i) ws) ↔
      ∀ n : Fin N,
        backcomEnergyConsumption (τ n) δt Pc =
          nlehHarvestedEnergy (τ n) δt Ξ β ν Ps ω0 α H (q n) ws :=
  forall_sum_Iic_eq_iff _ _

end EnergyHarvesting

end Papers.arxiv_2011_07955
