module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanket S. Kalamkar, François Baccelli, Fuad M. Abinader Jr., Andrea S. Marcano Fani, and
Luis G. Uzeda Garcia, "Beam Management in 5G: A Stochastic Geometry Analysis",
arXiv:2012.03181 (v1), https://arxiv.org/abs/2012.03181. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2012_03181.ErgodicRate
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Stochastic Marked-PPP Downlink Cellular Network Model and PGFL Laplace Functional

Formalizes the marked Poisson point process (PPP) downlink cellular network model (Sections II-A,
II-D, II-E, II-F, and Appendix A) of Kalamkar, Baccelli, Abinader, Marcano Fani, and Uzeda Garcia,
*Beam Management in 5G: A Stochastic Geometry Analysis* (`arXiv:2012.03181v1`), using standard Lean
axioms: four-state antenna gains (`AntennaGainState`), independent Rayleigh fading and gain mark
measures, nearest-BS association and a.s. uniqueness (`ae_exists_unique_nearestBS_dirac`), a.s.
finiteness of exterior interference (`ae_exteriorInterferenceENNReal_lt_top`), and the PGFL
Laplace functional formulas (`lintegral_expNeg_exteriorInterference_of_lt_Rc`,
`lintegral_expNeg_exteriorInterference_of_ge_Rc`, Appendix A, Eqs. 27–28).
-/

public section

noncomputable section

namespace Papers.arxiv_2012_03181

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Four-State Antenna Gain Type and Mark Measures -/

/-- Four-state directional antenna alignment between a BS and the typical MT: main–main (`mm`),
main–side (`ms`), side–main (`sm`), and side–side (`ss`). -/
inductive AntennaGainState : Type
  | mm | ms | sm | ss
  deriving DecidableEq

instance : Fintype AntennaGainState where
  elems := {.mm, .ms, .sm, .ss}
  complete s := by cases s <;> simp

instance : MeasurableSpace AntennaGainState := ⊤
instance : MeasurableSingletonClass AntennaGainState := ⟨fun _ ↦ trivial⟩
instance : DiscreteMeasurableSpace AntennaGainState := ⟨fun _ ↦ trivial⟩

private instance : MeasurableSpace.CountablyGenerated AntennaGainState := by
  refine ⟨Set.range (fun s : AntennaGainState ↦ ({s} : Set AntennaGainState)),
    Set.countable_range _, le_antisymm (fun s _ ↦ ?_) le_top⟩
  rw [show s = ⋃ x ∈ s, ({x} : Set AntennaGainState) by ext y; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦
    MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩

/-- Effective directional antenna power gain for each of the four BS–MT alignment states. -/
def AntennaGainState.gain (gMainBS gSideBS gMainMT gSideMT : ℝ) : AntennaGainState → ℝ
  | .mm => gMainBS * gMainMT
  | .ms => gMainBS * gSideMT
  | .sm => gSideBS * gMainMT
  | .ss => gSideBS * gSideMT

/-- Gain at `.mm`. -/
@[simp, grind =] theorem AntennaGainState.gain_mm (a b c d : ℝ) :
    AntennaGainState.mm.gain a b c d = a * c := (rfl)
/-- Gain at `.ms`. -/
@[simp, grind =] theorem AntennaGainState.gain_ms (a b c d : ℝ) :
    AntennaGainState.ms.gain a b c d = a * d := (rfl)
/-- Gain at `.sm`. -/
@[simp, grind =] theorem AntennaGainState.gain_sm (a b c d : ℝ) :
    AntennaGainState.sm.gain a b c d = b * c := (rfl)
/-- Gain at `.ss`. -/
@[simp, grind =] theorem AntennaGainState.gain_ss (a b c d : ℝ) :
    AntennaGainState.ss.gain a b c d = b * d := (rfl)

/-- For nonnegative main/side gains, `AntennaGainState.gain` is nonnegative in every state. -/
theorem AntennaGainState.gain_nonneg {gMainBS gSideBS gMainMT gSideMT : ℝ}
    (h1 : 0 ≤ gMainBS) (h2 : 0 ≤ gSideBS) (h3 : 0 ≤ gMainMT) (h4 : 0 ≤ gSideMT)
    (s : AntennaGainState) : 0 ≤ s.gain gMainBS gSideBS gMainMT gSideMT := by
  cases s <;> dsimp [AntennaGainState.gain] <;> positivity

private theorem sum_antennaGainState {α : Type*} [AddCommMonoid α] (f : AntennaGainState → α) :
    ∑ s : AntennaGainState, f s = f .mm + f .ms + f .sm + f .ss := by
  change ∑ s ∈ ({.mm, .ms, .sm, .ss} : Finset AntennaGainState), f s = _; simp [add_assoc]

private theorem lintegral_antennaGainMeasure (w : AntennaGainState → ℝ)
    (f : AntennaGainState → ℝ≥0∞) :
    ∫⁻ s, f s ∂(∑ s : AntennaGainState, ENNReal.ofReal (w s) • Measure.dirac s) =
      ∑ s : AntennaGainState, ENNReal.ofReal (w s) * f s := by
  rw [sum_antennaGainState, sum_antennaGainState]
  simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]

private theorem isProb_antennaGainMeasure {w : AntennaGainState → ℝ}
    (hnn : ∀ s, 0 ≤ w s) (hsum : ∑ s, w s = 1) :
    IsProbabilityMeasure (∑ s : AntennaGainState, ENNReal.ofReal (w s) • Measure.dirac s) := by
  refine ⟨?_⟩; rw [sum_antennaGainState]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, mul_one]
  rw [← sum_antennaGainState (fun s ↦ ENNReal.ofReal (w s)),
    ← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hnn s), hsum, ENNReal.ofReal_one]

/-- Probability weight of each alignment state for an interfering BS ($2^n$ BS, $2^k$ MT beams). -/
def interfGainWeight (n k : ℕ) : AntennaGainState → ℝ
  | .mm => interfGainProbMM n k
  | .ms => interfGainProbMS n k
  | .sm => interfGainProbSM n k
  | .ss => interfGainProbSS n k

/-- Weight at `.mm`. -/
@[simp, grind =] theorem interfGainWeight_mm (n k : ℕ) :
    interfGainWeight n k .mm = interfGainProbMM n k := (rfl)
/-- Weight at `.ms`. -/
@[simp, grind =] theorem interfGainWeight_ms (n k : ℕ) :
    interfGainWeight n k .ms = interfGainProbMS n k := (rfl)
/-- Weight at `.sm`. -/
@[simp, grind =] theorem interfGainWeight_sm (n k : ℕ) :
    interfGainWeight n k .sm = interfGainProbSM n k := (rfl)
/-- Weight at `.ss`. -/
@[simp, grind =] theorem interfGainWeight_ss (n k : ℕ) :
    interfGainWeight n k .ss = interfGainProbSS n k := (rfl)

/-- Every interfering antenna gain state weight is nonnegative. -/
theorem interfGainWeight_nonneg (n k : ℕ) (s : AntennaGainState) :
    0 ≤ interfGainWeight n k s := by
  cases s
  · exact (interfGainProbMM_pos n k).le
  · exact interfGainProbMS_nonneg n k
  · exact interfGainProbSM_nonneg n k
  · exact interfGainProbSS_nonneg n k

/-- The four interfering antenna gain weights sum to `1`. -/
@[simp, grind =] theorem sum_interfGainWeight (n k : ℕ) :
    ∑ s : AntennaGainState, interfGainWeight n k s = 1 := by
  rw [sum_antennaGainState]; exact sum_interfGainProb n k

/-- Discrete probability measure on `AntennaGainState` for an interfering BS link. -/
def interfGainMeasure (n k : ℕ) : Measure AntennaGainState :=
  ∑ s : AntennaGainState, ENNReal.ofReal (interfGainWeight n k s) • Measure.dirac s
/-- Defining equation for `interfGainMeasure`. -/
theorem interfGainMeasure_def (n k : ℕ) :
    interfGainMeasure n k =
      ∑ s : AntennaGainState, ENNReal.ofReal (interfGainWeight n k s) • Measure.dirac s := (rfl)
/-- `interfGainMeasure n k` is a probability measure on `AntennaGainState`. -/
theorem isProbabilityMeasure_interfGainMeasure (n k : ℕ) :
    IsProbabilityMeasure (interfGainMeasure n k) :=
  isProb_antennaGainMeasure (interfGainWeight_nonneg n k) (sum_interfGainWeight n k)

/-- Probability weight of each alignment state for the serving link. -/
def servingGainWeight (lam v tau : ℝ) (n k : ℕ) : AntennaGainState → ℝ
  | .mm => servingGainProbMM lam v tau n k
  | .ms => servingGainProbMS lam v tau n k
  | .sm => servingGainProbSM lam v tau n k
  | .ss => servingGainProbSS lam v tau n k
/-- Serving weight at `.mm`. -/
@[simp, grind =] theorem servingGainWeight_mm (lam v tau : ℝ) (n k : ℕ) :
    servingGainWeight lam v tau n k .mm = servingGainProbMM lam v tau n k := (rfl)
/-- Serving weight at `.ms`. -/
@[simp, grind =] theorem servingGainWeight_ms (lam v tau : ℝ) (n k : ℕ) :
    servingGainWeight lam v tau n k .ms = servingGainProbMS lam v tau n k := (rfl)
/-- Serving weight at `.sm`. -/
@[simp, grind =] theorem servingGainWeight_sm (lam v tau : ℝ) (n k : ℕ) :
    servingGainWeight lam v tau n k .sm = servingGainProbSM lam v tau n k := (rfl)
/-- Serving weight at `.ss`. -/
@[simp, grind =] theorem servingGainWeight_ss (lam v tau : ℝ) (n k : ℕ) :
    servingGainWeight lam v tau n k .ss = servingGainProbSS lam v tau n k := (rfl)
/-- For nonnegative `lam`, `v`, and `tau`, every serving antenna gain weight is nonnegative. -/
theorem servingGainWeight_nonneg {lam v tau : ℝ} (hlam : 0 ≤ lam) (hv : 0 ≤ v) (htau : 0 ≤ tau)
    (n k : ℕ) (s : AntennaGainState) : 0 ≤ servingGainWeight lam v tau n k s := by
  cases s
  · exact (servingGainProbMM_pos lam v tau n k).le
  · exact servingGainProbMS_nonneg hlam hv htau n k
  · exact servingGainProbSM_nonneg hlam hv htau n k
  · exact servingGainProbSS_nonneg hlam hv htau n k
/-- The four serving antenna gain weights sum to `1`. -/
@[simp, grind =] theorem sum_servingGainWeight (lam v tau : ℝ) (n k : ℕ) :
    ∑ s : AntennaGainState, servingGainWeight lam v tau n k s = 1 := by
  rw [sum_antennaGainState]; exact sum_servingGainProb lam v tau n k

/-- Discrete probability measure on `AntennaGainState` for the serving link. -/
def servingGainMeasure (lam v tau : ℝ) (n k : ℕ) : Measure AntennaGainState :=
  ∑ s : AntennaGainState, ENNReal.ofReal (servingGainWeight lam v tau n k s) • Measure.dirac s
/-- Defining equation for `servingGainMeasure`. -/
theorem servingGainMeasure_def (lam v tau : ℝ) (n k : ℕ) :
    servingGainMeasure lam v tau n k =
      ∑ s : AntennaGainState,
        ENNReal.ofReal (servingGainWeight lam v tau n k s) • Measure.dirac s := (rfl)
/-- For nonnegative `lam`, `v`, and `tau`, `servingGainMeasure` is a probability measure. -/
theorem isProbabilityMeasure_servingGainMeasure {lam v tau : ℝ}
    (hlam : 0 ≤ lam) (hv : 0 ≤ v) (htau : 0 ≤ tau) (n k : ℕ) :
    IsProbabilityMeasure (servingGainMeasure lam v tau n k) :=
  isProb_antennaGainMeasure (servingGainWeight_nonneg hlam hv htau n k)
    (sum_servingGainWeight lam v tau n k)

/-- Unit-mean exponential Rayleigh fading power gain measure $\mathrm{Exp}(1)$. -/
def rayleighFadingMeasure : Measure ℝ := ProbabilityTheory.expMeasure 1
/-- Defining equation for `rayleighFadingMeasure`. -/
theorem rayleighFadingMeasure_def : rayleighFadingMeasure = ProbabilityTheory.expMeasure 1 := (rfl)
/-- `rayleighFadingMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_rayleighFadingMeasure :
    IsProbabilityMeasure rayleighFadingMeasure := by
  rw [rayleighFadingMeasure_def]; exact isProbabilityMeasure_expMeasure zero_lt_one

private theorem gammaPDF_one_one_of_nonneg {h : ℝ} (hh : 0 ≤ h) :
    gammaPDF 1 1 h = ENNReal.ofReal (Real.exp (-h)) := by rw [gammaPDF_of_nonneg hh]; simp
private theorem measurable_gammaPDF_one_one : Measurable (gammaPDF 1 1) :=
  (measurable_gammaPDFReal 1 1).ennreal_ofReal

private theorem lintegral_rayleighFadingMeasure {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, f h ∂rayleighFadingMeasure =
      ∫⁻ h in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-h)) * f h := by
  rw [rayleighFadingMeasure_def, expMeasure, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ measurable_gammaPDF_one_one hf,
    ← lintegral_add_compl _ measurableSet_Ioi, show (Ioi (0 : ℝ))ᶜ = Iic 0 by ext; simp]
  have hzero : ∫⁻ x in Iic (0 : ℝ), (gammaPDF 1 1 * f) x = 0 := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
      setLIntegral_eq_zero_iff' measurableSet_Iio (measurable_gammaPDF_one_one.mul hf).aemeasurable]
    exact Eventually.of_forall fun _ hh ↦ by simp [gammaPDF_of_neg (mem_Iio.mp hh)]
  rw [hzero, add_zero]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ hh ↦ by
    dsimp only [Pi.mul_apply]; rw [gammaPDF_one_one_of_nonneg (mem_Ioi.mp hh).le]

private theorem expNeg_ofReal_eq {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  simp [ENNReal.ofReal, ENNReal.expNeg_coe, Real.coe_toNNReal _ hx]

/-- Laplace transform of `rayleighFadingMeasure` for `0 ≤ c`. -/
theorem lintegral_expNeg_rayleighFading {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ h, (ENNReal.expNeg (ENNReal.ofReal (c * h)) : ℝ≥0∞) ∂rayleighFadingMeasure =
      ENNReal.ofReal (1 / (1 + c)) := by
  have hm : Measurable fun h : ℝ ↦ (ENNReal.expNeg (ENNReal.ofReal (c * h)) : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)))
  rw [lintegral_rayleighFadingMeasure hm]
  have hcongr : EqOn (fun h : ℝ ↦ ENNReal.ofReal (Real.exp (-h)) *
      (ENNReal.expNeg (ENNReal.ofReal (c * h)) : ℝ≥0∞))
      (fun h : ℝ ↦ ENNReal.ofReal (Real.exp (-c * h) * Real.exp (-h))) (Ioi 0) := fun _ hh ↦ by
    dsimp only; rw [expNeg_ofReal_eq (mul_nonneg hc (mem_Ioi.mp hh).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm, neg_mul]
  have hint : IntegrableOn (fun h : ℝ ↦ Real.exp (-c * h) * Real.exp (-h)) (Ioi 0) := by
    rw [show (fun h : ℝ ↦ Real.exp (-c * h) * Real.exp (-h)) =
        fun h : ℝ ↦ Real.exp (-(1 + c) * h) from funext fun _ ↦ by
      rw [← Real.exp_add]; congr 1; ring]
    exact integrableOn_exp_mul_Ioi (by linarith : -(1 + c) < 0) 0
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by positivity),
    integral_fading_laplace hc]

/-- Complementary Laplace transform of `rayleighFadingMeasure` for `0 ≤ c`. -/
theorem lintegral_one_sub_expNeg_rayleighFading {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ h, (1 - (ENNReal.expNeg (ENNReal.ofReal (c * h)) : ℝ≥0∞)) ∂rayleighFadingMeasure =
      ENNReal.ofReal (1 - 1 / (1 + c)) := by
  have : IsProbabilityMeasure rayleighFadingMeasure := isProbabilityMeasure_rayleighFadingMeasure
  have hm : Measurable fun h : ℝ ↦ (ENNReal.expNeg (ENNReal.ofReal (c * h)) : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)))
  rw [lintegral_sub hm (by rw [lintegral_expNeg_rayleighFading hc]; exact ENNReal.ofReal_ne_top)
      (Eventually.of_forall fun _ ↦ by dsimp; exact_mod_cast ENNReal.expNeg_le_one _),
    lintegral_const, measure_univ, mul_one, lintegral_expNeg_rayleighFading hc,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]

/-- Tail probability of `rayleighFadingMeasure` on `(a, ∞)` for `0 ≤ a`. -/
theorem rayleighFadingMeasure_Ioi_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    rayleighFadingMeasure (Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [rayleighFadingMeasure_def, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi]
  have hcongr : EqOn (gammaPDF 1 1) (fun h ↦ ENNReal.ofReal (Real.exp (-h))) (Ioi a) :=
    fun _ hh ↦ gammaPDF_one_one_of_nonneg (ha.trans (mem_Ioi.mp hh).le)
  have hint : IntegrableOn (fun h : ℝ ↦ Real.exp (-h)) (Ioi a) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_Ioi_fading]

/-- Almost every Rayleigh fading power gain under `rayleighFadingMeasure` is strictly positive. -/
theorem rayleighFadingMeasure_pos_ae : ∀ᵐ h ∂rayleighFadingMeasure, 0 < h := by
  rw [ae_iff, show {h : ℝ | ¬ 0 < h} = Iic 0 by ext h; simp,
    rayleighFadingMeasure_def, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
    setLIntegral_eq_zero_iff' measurableSet_Iio measurable_gammaPDF_one_one.aemeasurable]
  exact Eventually.of_forall fun _ hh ↦ gammaPDF_of_neg (mem_Iio.mp hh)

private theorem lintegral_ofReal_rayleighFading :
    ∫⁻ h, ENNReal.ofReal h ∂rayleighFadingMeasure = 1 := by
  rw [lintegral_rayleighFadingMeasure ENNReal.measurable_ofReal]
  have hcongr : EqOn (fun h : ℝ ↦ ENNReal.ofReal (Real.exp (-h)) * ENNReal.ofReal h)
      (fun h : ℝ ↦ ENNReal.ofReal (h * Real.exp (-h))) (Ioi 0) := fun _ _ ↦ by
    dsimp only; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  have hderiv : ∀ h ∈ Ici (0 : ℝ),
      HasDerivAt (fun x ↦ -(x + 1) * Real.exp (-x)) (h * Real.exp (-h)) h := fun h _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x + 1)) (-1) h := ((hasDerivAt_id h).add_const (1 : ℝ)).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-h)) h := by
      simpa using (hasDerivAt_id h).neg.exp
    convert h1.mul h2 using 1; ring
  have hnn : ∀ h ∈ Ioi (0 : ℝ), 0 ≤ h * Real.exp (-h) := fun _ hh ↦
    mul_nonneg (mem_Ioi.mp hh).le (Real.exp_pos _).le
  have htend : Tendsto (fun x : ℝ ↦ -(x + 1) * Real.exp (-x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    exact (by simpa using (h1.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).neg :
      Tendsto (fun x : ℝ ↦ -(x * Real.exp (-x) + Real.exp (-x))) atTop (𝓝 0)).congr fun _ ↦ by ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg
      (by fun_prop : Continuous fun x : ℝ ↦ -(x + 1) * Real.exp (-x)).continuousWithinAt
      (fun h hh ↦ hderiv h (mem_Ioi.mp hh).le) hnn htend)
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn),
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]
  norm_num

/-- Point of the marked planar BS PPP: location `x ∈ ℝ²`, fading `h ∈ ℝ`, and gain state `s`. -/
abbrev MarkedBSPoint := EuclideanSpace ℝ (Fin 2) × (ℝ × AntennaGainState)

/-- Joint mark probability measure on `(h, s) ∈ ℝ × AntennaGainState`. -/
def bsMarkMeasure (n k : ℕ) : Measure (ℝ × AntennaGainState) :=
  rayleighFadingMeasure.prod (interfGainMeasure n k)
/-- Defining equation for `bsMarkMeasure`. -/
theorem bsMarkMeasure_def (n k : ℕ) :
    bsMarkMeasure n k = rayleighFadingMeasure.prod (interfGainMeasure n k) := (rfl)
/-- `bsMarkMeasure n k` is a probability measure. -/
theorem isProbabilityMeasure_bsMarkMeasure (n k : ℕ) :
    IsProbabilityMeasure (bsMarkMeasure n k) := by
  have : IsProbabilityMeasure rayleighFadingMeasure := isProbabilityMeasure_rayleighFadingMeasure
  have : IsProbabilityMeasure (interfGainMeasure n k) := isProbabilityMeasure_interfGainMeasure n k
  rw [bsMarkMeasure_def]; infer_instance

/-- Intensity measure of the independently marked homogeneous planar BS PPP. -/
def markedBSIntensity (rate : ℝ≥0) (n k : ℕ) : Measure MarkedBSPoint :=
  ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod (bsMarkMeasure n k)
/-- Defining equation for `markedBSIntensity`. -/
theorem markedBSIntensity_def (rate : ℝ≥0) (n k : ℕ) :
    markedBSIntensity rate n k =
      ((rate : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod (bsMarkMeasure n k) :=
  (rfl)
/-- `markedBSIntensity rate n k` is `σ`-finite. -/
theorem sigmaFinite_markedBSIntensity (rate : ℝ≥0) (n k : ℕ) :
    SigmaFinite (markedBSIntensity rate n k) := by
  have : IsProbabilityMeasure (bsMarkMeasure n k) := isProbabilityMeasure_bsMarkMeasure n k
  rw [markedBSIntensity_def]; infer_instance

/-! ### Section 2: Marked-PPP Interference and Downlink SINR Definitions -/

/-- Received interfering power from a single marked BS `p` at the typical MT at the origin. -/
def interfererPower (P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT : ℝ)
    (p : MarkedBSPoint) : ℝ :=
  P * p.2.2.gain gMainBS gSideBS gMainMT gSideMT * p.2.1 * pathLoss K Rc alphaL alphaN ‖p.1‖
/-- Defining equation for `interfererPower`. -/
theorem interfererPower_def (P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT : ℝ)
    (p : MarkedBSPoint) :
    interfererPower P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT p =
      P * p.2.2.gain gMainBS gSideBS gMainMT gSideMT * p.2.1 *
        pathLoss K Rc alphaL alphaN ‖p.1‖ := (rfl)

/-- Extended nonnegative exterior interference from all BSs strictly outside radius `r`. -/
def exteriorInterferenceENNReal (P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT : ℝ)
    (μ : Measure MarkedBSPoint) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, {p : MarkedBSPoint | r < ‖p.1‖}.indicator
    (fun p ↦ ENNReal.ofReal
      (interfererPower P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT p)) p ∂μ
/-- Defining equation for `exteriorInterferenceENNReal`. -/
theorem exteriorInterferenceENNReal_def (P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT : ℝ)
    (μ : Measure MarkedBSPoint) (r : ℝ) :
    exteriorInterferenceENNReal P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT μ r =
      ∫⁻ p, {p : MarkedBSPoint | r < ‖p.1‖}.indicator
        (fun p ↦ ENNReal.ofReal
          (interfererPower P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT p)) p ∂μ := (rfl)

/-- Real-valued exterior interference from all BSs strictly outside radius `r`. -/
def exteriorInterference (P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT : ℝ)
    (μ : Measure MarkedBSPoint) (r : ℝ) : ℝ :=
  (exteriorInterferenceENNReal P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT μ r).toReal
/-- Defining equation for `exteriorInterference`. -/
theorem exteriorInterference_def (P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT : ℝ)
    (μ : Measure MarkedBSPoint) (r : ℝ) :
    exteriorInterference P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT μ r =
      (exteriorInterferenceENNReal P K Rc alphaL alphaN
        gMainBS gSideBS gMainMT gSideMT μ r).toReal := (rfl)

/-- Set of marked points whose open interior disk around the origin is empty of points of `μ`. -/
def nearestBSRegion (μ : Measure MarkedBSPoint) : Set MarkedBSPoint :=
  {p | μ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ‖p.1‖ ×ˢ Set.univ) = 0}
/-- Defining equation for `nearestBSRegion`. -/
theorem nearestBSRegion_def (μ : Measure MarkedBSPoint) :
    nearestBSRegion μ =
      {p | μ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ‖p.1‖ ×ˢ Set.univ) = 0} := (rfl)

/-- Nearest-BS distance $R = \|X_0\|$ extracted from `μ` via `nearestBSRegion μ`. -/
def nearestBSDist (μ : Measure MarkedBSPoint) : ℝ := ∫ p in nearestBSRegion μ, ‖p.1‖ ∂μ
/-- Defining equation for `nearestBSDist`. -/
theorem nearestBSDist_def (μ : Measure MarkedBSPoint) :
    nearestBSDist μ = ∫ p in nearestBSRegion μ, ‖p.1‖ ∂μ := (rfl)

/-- Serving-BS Rayleigh fading gain $h_{X_0}$ extracted from `μ`. -/
def servingFading (μ : Measure MarkedBSPoint) : ℝ := ∫ p in nearestBSRegion μ, p.2.1 ∂μ
/-- Defining equation for `servingFading`. -/
theorem servingFading_def (μ : Measure MarkedBSPoint) :
    servingFading μ = ∫ p in nearestBSRegion μ, p.2.1 ∂μ := (rfl)

/-- Aggregate interference $I_{n,k}$ from all base stations strictly beyond `nearestBSDist μ`. -/
def pppInterference (P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT : ℝ)
    (μ : Measure MarkedBSPoint) : ℝ :=
  exteriorInterference P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT μ (nearestBSDist μ)
/-- Defining equation for `pppInterference`. -/
theorem pppInterference_def (P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT : ℝ)
    (μ : Measure MarkedBSPoint) :
    pppInterference P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT μ =
      exteriorInterference P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT μ
        (nearestBSDist μ) := (rfl)

/-- Downlink SINR random variable $\mathsf{SINR}_{n,k}$ under the two-slope LOS-ball model. -/
def pppDownlinkSINR (P K Rc alphaL alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT : ℝ)
    (μ : Measure MarkedBSPoint) (G0 : ℝ) : ℝ :=
  downlinkSINR P G0 (servingFading μ) (pathLoss K Rc alphaL alphaN (nearestBSDist μ)) sigmaSq
    (pppInterference P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT μ)
/-- Defining equation for `pppDownlinkSINR`. -/
theorem pppDownlinkSINR_def (P K Rc alphaL alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT : ℝ)
    (μ : Measure MarkedBSPoint) (G0 : ℝ) :
    pppDownlinkSINR P K Rc alphaL alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT μ G0 =
      downlinkSINR P G0 (servingFading μ) (pathLoss K Rc alphaL alphaN (nearestBSDist μ)) sigmaSq
        (pppInterference P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT μ) := (rfl)

/-- Sub-6 GHz pure-NLOS downlink SINR random variable (`Rc = 0`, `alphaL = alphaN`). -/
def pppSub6DownlinkSINR (P K alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT : ℝ)
    (μ : Measure MarkedBSPoint) (G0 : ℝ) : ℝ :=
  pppDownlinkSINR P K 0 alphaN alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT μ G0
/-- Defining equation for `pppSub6DownlinkSINR`. -/
theorem pppSub6DownlinkSINR_def (P K alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT : ℝ)
    (μ : Measure MarkedBSPoint) (G0 : ℝ) :
    pppSub6DownlinkSINR P K alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT μ G0 =
      pppDownlinkSINR P K 0 alphaN alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT μ G0 := (rfl)

/-! ### Section 3: Joint Measurability Lemmas -/

private abbrev ballR (r : ℝ) : Set MarkedBSPoint := Metric.ball (0 : R2) r ×ˢ Set.univ
private abbrev cballR (r : ℝ) : Set MarkedBSPoint := Metric.closedBall (0 : R2) r ×ˢ Set.univ

private theorem measurable_pathLoss (K Rc αL αN : ℝ) : Measurable (pathLoss K Rc αL αN) := by
  rw [show pathLoss K Rc αL αN = fun r ↦ if r < Rc then K * r ^ (-αL) else K * r ^ (-αN) from
    funext (pathLoss_def K Rc αL αN)]
  exact Measurable.ite measurableSet_Iio (measurable_const.mul (measurable_id.pow_const (-αL)))
    (measurable_const.mul (measurable_id.pow_const (-αN)))

private theorem measurable_interfererPower (P K Rc αL αN g₁ g₂ g₃ g₄ : ℝ) :
    Measurable (interfererPower P K Rc αL αN g₁ g₂ g₃ g₄) := by
  rw [show interfererPower P K Rc αL αN g₁ g₂ g₃ g₄ =
      fun p : MarkedBSPoint ↦ P * p.2.2.gain g₁ g₂ g₃ g₄ * p.2.1 * pathLoss K Rc αL αN ‖p.1‖ from
    funext (interfererPower_def P K Rc αL αN g₁ g₂ g₃ g₄)]
  have hg : Measurable fun p : MarkedBSPoint ↦ p.2.2.gain g₁ g₂ g₃ g₄ :=
    (measurable_of_countable (AntennaGainState.gain g₁ g₂ g₃ g₄)).comp
      (measurable_snd.comp measurable_snd)
  exact ((measurable_const.mul hg).mul (measurable_fst.comp measurable_snd)).mul
    ((measurable_pathLoss K Rc αL αN).comp (continuous_norm.measurable.comp measurable_fst))

/-- Joint measurability of `p ∈ nearestBSRegion μ` on `MarkedBSPoint × Measure MarkedBSPoint`. -/
theorem measurableSet_nearestBSRegion_prod :
    MeasurableSet {q : MarkedBSPoint × Measure MarkedBSPoint | q.1 ∈ nearestBSRegion q.2} := by
  rw [show {q : MarkedBSPoint × Measure MarkedBSPoint | q.1 ∈ nearestBSRegion q.2} =
      ⋂ r : ℚ, ({q : MarkedBSPoint × Measure MarkedBSPoint | (r : ℝ) < ‖q.1.1‖}ᶜ ∪
        {q : MarkedBSPoint × Measure MarkedBSPoint | q.2 (ballR (r : ℝ)) = 0}) from by
    ext ⟨p, μ⟩
    simp only [mem_ofPred_eq, nearestBSRegion_def, mem_iInter, mem_union, mem_compl_iff,
      ← imp_iff_not_or]
    refine ⟨fun h0 r hr ↦ measure_mono_null (Set.prod_mono (Metric.ball_subset_ball hr.le)
        Subset.rfl) h0, fun hall ↦ measure_mono_null (fun x hx ↦ ?_)
        (measure_iUnion_null fun r ↦ measure_iUnion_null fun hr ↦ hall r hr)⟩
    rw [mem_prod, Metric.mem_ball, dist_zero_right] at hx
    obtain ⟨r, hxr, hrp⟩ := exists_rat_btwn hx.1
    exact mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨hrp, by simp [ballR, Metric.mem_ball, hxr]⟩⟩]
  exact MeasurableSet.iInter fun _ ↦
    (measurableSet_lt measurable_const
      (continuous_norm.measurable.comp (measurable_fst.comp measurable_fst))).compl.union
      (((Measure.measurable_coe (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ)).comp
        measurable_snd) (measurableSet_singleton 0))

private def dyadicUp (m : ℕ) (r : ℝ) : ℝ := ((⌊(2 : ℝ) ^ m * r⌋ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m

private theorem lt_dyadicUp (m : ℕ) (r : ℝ) : r < dyadicUp m r := by
  dsimp [dyadicUp]; rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  have := Int.lt_floor_add_one ((2 : ℝ) ^ m * r); push_cast; linarith

private theorem dyadicUp_le (m : ℕ) (r : ℝ) : dyadicUp m r ≤ r + 1 / (2 : ℝ) ^ m := by
  dsimp [dyadicUp]; have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpos]; push_cast
  have := Int.floor_le ((2 : ℝ) ^ m * r)
  have heq : (r + 1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m = (2 : ℝ) ^ m * r + 1 := by field_simp [hpos.ne']
  linarith

private theorem dyadicUp_antitone (r : ℝ) : Antitone (fun m ↦ dyadicUp m r) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_; dsimp [dyadicUp]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlt : (2 : ℝ) ^ (m + 1) * r < ((2 * (⌊(2 : ℝ) ^ m * r⌋ + 1) : ℤ) : ℝ) := by
    have h1 := Int.lt_floor_add_one ((2 : ℝ) ^ m * r); rw [pow_succ']; push_cast; linarith
  have hle_real : ((⌊(2 : ℝ) ^ (m + 1) * r⌋ + 1 : ℤ) : ℝ) ≤
      2 * ((⌊(2 : ℝ) ^ m * r⌋ + 1 : ℤ) : ℝ) := by
    have : ⌊(2 : ℝ) ^ (m + 1) * r⌋ < 2 * (⌊(2 : ℝ) ^ m * r⌋ + 1) := Int.floor_lt.mpr hlt
    exact_mod_cast (by omega : ⌊(2 : ℝ) ^ (m + 1) * r⌋ + 1 ≤ 2 * (⌊(2 : ℝ) ^ m * r⌋ + 1))
  rw [div_le_div_iff₀ (by positivity) hpos, pow_succ']; rw [pow_succ'] at hle_real; nlinarith

private theorem lt_iff_exists_dyadicUp_lt (r x : ℝ) : r < x ↔ ∃ m : ℕ, dyadicUp m r < x := by
  refine ⟨fun hrx ↦ ?_, fun ⟨m, hm⟩ ↦ (lt_dyadicUp m r).trans hm⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hrx) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [one_div_pow] at hm; exact ⟨m, lt_of_le_of_lt (dyadicUp_le m r) (by linarith)⟩

private theorem measurable_dyadic_step {α : Type*} [MeasurableSpace α]
    (m : ℕ) (g : ℤ → α → ℝ≥0∞) (hg : ∀ k, Measurable (g k)) :
    Measurable fun q : ℝ × α ↦ g ⌊(2 : ℝ) ^ m * q.1⌋ q.2 := by
  rw [show (fun q : ℝ × α ↦ g ⌊(2 : ℝ) ^ m * q.1⌋ q.2) = fun q ↦ ⨆ s : Finset ℤ, ∑ k ∈ s,
      (Ico ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m) ×ˢ Set.univ).indicator
        (fun p : ℝ × α ↦ g k p.2) q from by
    ext ⟨r, a⟩; rw [← tsum_eq_iSup_sum]; have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [tsum_eq_single ⌊(2 : ℝ) ^ m * r⌋]
    · rw [indicator_of_mem]
      exact ⟨⟨(div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact Int.floor_le _),
        (lt_div_iff₀ hpos).mpr (by rw [mul_comm]; push_cast; exact Int.lt_floor_add_one _)⟩,
        mem_univ a⟩
    · intro k hne; rw [indicator_of_notMem]; rintro ⟨⟨h1, h2⟩, _⟩; apply hne
      rw [div_le_iff₀ hpos, mul_comm] at h1; rw [lt_div_iff₀ hpos, mul_comm] at h2
      exact (Int.floor_eq_iff.mpr ⟨h1, by push_cast at h2; exact h2⟩).symm]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun k _ ↦
    ((hg k).comp measurable_snd).indicator (measurableSet_Ico.prod MeasurableSet.univ)

/-- Joint measurability of `exteriorInterferenceENNReal` in `(r, μ)`. -/
theorem measurable_exteriorInterferenceENNReal_prod
    (P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT : ℝ) :
    Measurable (fun q : ℝ × Measure MarkedBSPoint ↦
      exteriorInterferenceENNReal P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT q.2 q.1)
        := by
  let f : MarkedBSPoint → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (interfererPower P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT p)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (measurable_interfererPower P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT)
  rw [show (fun q : ℝ × Measure MarkedBSPoint ↦
      exteriorInterferenceENNReal P K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT q.2 q.1) =
      fun q ↦ ⨆ m : ℕ, ∫⁻ p, {p : MarkedBSPoint | dyadicUp m q.1 < ‖p.1‖}.indicator f p ∂q.2 from by
    ext ⟨r, μ⟩; dsimp only; rw [exteriorInterferenceENNReal_def]
    have hpt : (fun p : MarkedBSPoint ↦ {p : MarkedBSPoint | r < ‖p.1‖}.indicator f p) =
        fun p ↦ ⨆ m : ℕ, {p : MarkedBSPoint | dyadicUp m r < ‖p.1‖}.indicator f p := by
      ext p; by_cases hr : r < ‖p.1‖
      · rw [indicator_of_mem hr]; obtain ⟨m₀, hm₀⟩ := (lt_iff_exists_dyadicUp_lt r ‖p.1‖).mp hr
        exact le_antisymm (le_iSup_of_le m₀ (by rw [indicator_of_mem hm₀]))
          (iSup_le fun _ ↦ indicator_le_self _ _ _)
      · rw [indicator_of_notMem hr]
        exact (iSup_eq_bot.mpr fun m ↦
          indicator_of_notMem (fun hm ↦ hr ((lt_dyadicUp m r).trans hm)) _).symm
    have hmono : Monotone fun m (p : MarkedBSPoint) ↦
        {p : MarkedBSPoint | dyadicUp m r < ‖p.1‖}.indicator f p := fun m₁ m₂ hm p ↦ by
      by_cases h1 : dyadicUp m₁ r < ‖p.1‖
      · simp [h1, lt_of_le_of_lt (dyadicUp_antitone r hm) h1]
      · simp [h1]
    have hm_ind : ∀ m : ℕ, Measurable fun p : MarkedBSPoint ↦
        {p : MarkedBSPoint | dyadicUp m r < ‖p.1‖}.indicator f p := fun _ ↦
      hf.indicator (measurableSet_lt measurable_const
        (continuous_norm.measurable.comp measurable_fst))
    rw [hpt, lintegral_iSup hm_ind hmono]]
  exact Measurable.iSup fun m ↦ measurable_dyadic_step m
    (fun k μ ↦ ∫⁻ p, {p : MarkedBSPoint | (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m) < ‖p.1‖}.indicator
      f p ∂μ)
    fun _ ↦ Measure.measurable_lintegral (hf.indicator (measurableSet_lt measurable_const
      (continuous_norm.measurable.comp measurable_fst)))

/-! ### Section 4: Almost-Sure Existence and Uniqueness of the Nearest Base Station -/

private theorem volume_univ_fin_two : (volume : Measure R2) Set.univ = ∞ := by
  by_contra hne; obtain ⟨n, hn⟩ := exists_nat_gt ((volume (Set.univ : Set R2)).toReal + 1)
  have hle : volume (Metric.ball (0 : R2) (n : ℝ)) ≤ volume Set.univ := measure_mono (subset_univ _)
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Nat.cast_nonneg n),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_toReal hne] at hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hn1 : (1 : ℝ) ≤ n := by linarith [ENNReal.toReal_nonneg (a := volume (Set.univ : Set R2))]
  nlinarith

private theorem lintegral_nearestBSRegion_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    (hrate : 0 < rate) : ∫⁻ ω, M ω (nearestBSRegion (M ω)) ∂P = 1 := by
  have : SigmaFinite (markedBSIntensity rate n k) := sigmaFinite_markedBSIntensity rate n k
  have : IsProbabilityMeasure (bsMarkMeasure n k) := isProbabilityMeasure_bsMarkMeasure n k
  let S : Set (MarkedBSPoint × Measure MarkedBSPoint) := {q | q.1 ∈ nearestBSRegion q.2}
  have hS : MeasurableSet S := measurableSet_nearestBSRegion_prod
  have hstep1 : ∀ ω, M ω (nearestBSRegion (M ω)) =
      ∫⁻ p, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, M ω) ∂M ω := fun ω ↦ by
    have hms : MeasurableSet (nearestBSRegion (M ω)) :=
      hS.preimage (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator_one hms]; exact lintegral_congr fun _ ↦ by simp [S, indicator]
  simp_rw [hstep1]
  rw [lintegral_mecke_of_isPoissonRandomMeasure hM (measurable_const.indicator hS)]
  have hinner : ∀ p : MarkedBSPoint,
      ∫⁻ ω, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, M ω + Measure.dirac p) ∂P =
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * Real.pi * ‖p.1‖ ^ 2)) := fun p ↦ by
    have hball : MeasurableSet (ballR ‖p.1‖) :=
      Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ
    have hev : ∀ ω, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, M ω + Measure.dirac p) =
        {ω | M ω (ballR ‖p.1‖) = 0}.indicator 1 ω := fun ω ↦ by
      have hnp : p ∉ ballR ‖p.1‖ := by simp [ballR, Metric.mem_ball]
      have hmem : (p, M ω + Measure.dirac p) ∈ S ↔ M ω (ballR ‖p.1‖) = 0 := by
        simp [S, nearestBSRegion_def, ballR, Measure.dirac_apply' _ hball, hnp]
      by_cases h0 : M ω (ballR ‖p.1‖) = 0
      · rw [indicator_of_mem (hmem.mpr h0), indicator_of_mem h0]; rfl
      · rw [indicator_of_notMem (mt hmem.mp h0), indicator_of_notMem h0]
    simp_rw [hev]
    have hm0 : MeasurableSet {ω | M ω (ballR ‖p.1‖) = 0} :=
      ((Measure.measurable_coe hball).comp hM.measurable) (measurableSet_singleton 0)
    rw [lintegral_indicator_one hm0, voidProb_eq_expNeg hM hball,
      markedBSIntensity_def, Measure.prod_prod, smul_apply, smul_eq_mul, measure_univ, mul_one,
      EuclideanSpace.volume_ball_fin_two,
      show (rate : ℝ≥0∞) = ENNReal.ofReal (rate : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
      ← ENNReal.ofReal_pow (norm_nonneg p.1), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate), expNeg_ofReal_eq (by positivity)]
    congr 2; ring
  simp_rw [hinner]
  rw [markedBSIntensity_def, lintegral_prod (fun p : MarkedBSPoint ↦
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * Real.pi * ‖p.1‖ ^ 2))) (by fun_prop)]
  simp only [lintegral_const, measure_univ, mul_one]
  have hm_rad : Measurable fun r : ℝ ↦
      ENNReal.ofReal r * ENNReal.ofReal (Real.exp (-(rate : ℝ) * Real.pi * r ^ 2)) := by fun_prop
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_radial_fin_two (by fun_prop : Measurable fun r : ℝ ↦
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * Real.pi * r ^ 2))),
    show (rate : ℝ≥0∞) = ENNReal.ofReal (rate : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
    ← mul_assoc, ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate), ← lintegral_const_mul _ hm_rad]
  have hcongr : EqOn (fun r : ℝ ↦ ENNReal.ofReal ((rate : ℝ) * (2 * Real.pi)) *
      (ENNReal.ofReal r * ENNReal.ofReal (Real.exp (-(rate : ℝ) * Real.pi * r ^ 2))))
      (fun r : ℝ ↦ ENNReal.ofReal (nearestBSDistPdf (rate : ℝ) r)) (Ioi 0) := fun r hr ↦ by
    dsimp only; rw [← ENNReal.ofReal_mul (mem_Ioi.mp hr).le, ← ENNReal.ofReal_mul (by positivity),
      nearestBSDistPdf_def]; congr 1; ring
  have hrate' : (0 : ℝ) < (rate : ℝ) := NNReal.coe_pos.mpr hrate
  have hfun : (fun x ↦ -nearestBSDistSurvival (rate : ℝ) x) =
      fun x ↦ -Real.exp (-(rate : ℝ) * Real.pi * x ^ 2) :=
    funext fun _ ↦ by rw [nearestBSDistSurvival_def]
  have htend : Tendsto (fun x ↦ -nearestBSDistSurvival (rate : ℝ) x) atTop (𝓝 (0 : ℝ)) := by
    rw [hfun, ← neg_zero]
    exact Tendsto.neg (Real.tendsto_exp_atBot.comp <|
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (mul_pos hrate' Real.pi_pos)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).congr fun _ ↦ by dsimp; ring)
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg
      (by rw [hfun]; exact (by fun_prop : Continuous fun x : ℝ ↦ _).continuousWithinAt)
      (fun r _ ↦ hasDerivAt_neg_nearestBSDistSurvival (rate : ℝ) r)
      (fun r hr ↦ nearestBSDistPdf_nonneg hrate'.le (mem_Ioi.mp hr).le) htend)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        nearestBSDistPdf_nonneg hrate'.le (mem_Ioi.mp hr).le),
    integral_nearestBSDistPdf_Ioi_zero hrate', ENNReal.ofReal_one]

private abbrev NonnegRat := {q : ℚ // 0 ≤ q}

private def nearestRadiusENN (μ : Measure MarkedBSPoint) : ℝ≥0∞ :=
  ⨅ q : NonnegRat, if 1 ≤ μ (cballR (q.1 : ℝ)) then ENNReal.ofReal (q.1 : ℝ) else ∞

private theorem measurable_nearestRadiusENN : Measurable nearestRadiusENN :=
  Measurable.iInf fun _ ↦ Measurable.ite
    (((Measure.measurable_coe (Metric.isClosed_closedBall.measurableSet.prod
      MeasurableSet.univ))) measurableSet_Ici) measurable_const measurable_const

private def nearestCountApprox (A : Set MarkedBSPoint) (μ : Measure MarkedBSPoint) : ℝ≥0∞ :=
  ⨅ m : ℕ, μ (cballR (dyadicUp m (nearestRadiusENN μ).toReal) ∩ A)

private theorem measurable_nearestCountApprox {A : Set MarkedBSPoint} (hA : MeasurableSet A) :
    Measurable (nearestCountApprox A) :=
  Measurable.iInf fun m ↦ (measurable_dyadic_step m
    (fun k (μ : Measure MarkedBSPoint) ↦ μ (cballR (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m) ∩ A))
    fun _ ↦ Measure.measurable_coe
      ((Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ).inter hA)).comp
    ((measurable_nearestRadiusENN.ennreal_toReal).prodMk measurable_id)

private theorem nearestBS_deterministic {μ : Measure MarkedBSPoint}
    (hint : μ.IsIntegerValued) (hne : μ Set.univ ≠ 0) (hfin : ∀ m : ℕ, μ (cballR (m : ℝ)) < ∞) :
    let r₀ := (nearestRadiusENN μ).toReal
    0 ≤ r₀ ∧ μ (ballR r₀) = 0 ∧ 1 ≤ μ (cballR r₀) ∧
    (∀ A : Set MarkedBSPoint, MeasurableSet A →
      nearestCountApprox A μ = μ (nearestBSRegion μ ∩ A)) ∧
    1 ≤ μ (nearestBSRegion μ) := by
  have hex_m : ∃ m : ℕ, 1 ≤ μ (cballR (m : ℝ)) := by
    by_contra hall; push Not at hall
    exact hne (measure_mono_null (fun p _ ↦ by
      obtain ⟨m, hm⟩ := exists_nat_ge ‖p.1‖
      exact mem_iUnion.mpr ⟨m, by simp [cballR, Metric.mem_closedBall, hm]⟩)
      (measure_iUnion_null fun m ↦ by_contra fun hm ↦
        not_le_of_gt (hall m) (hint.one_le_apply hm)))
  obtain ⟨m₀, hm₀⟩ := hex_m
  have hlt_top : nearestRadiusENN μ < ∞ :=
    lt_of_le_of_lt (iInf_le _ (⟨(m₀ : ℚ), Nat.cast_nonneg m₀⟩ : NonnegRat)) (by simp [hm₀])
  set r₀ := (nearestRadiusENN μ).toReal
  have hr₀_nn : 0 ≤ r₀ := ENNReal.toReal_nonneg
  have hr₀_eq : ENNReal.ofReal r₀ = nearestRadiusENN μ := ENNReal.ofReal_toReal hlt_top.ne
  have hball_zero : μ (ballR r₀) = 0 := by
    refine measure_mono_null (t := ⋃ (q : NonnegRat) (_ : (q.1 : ℝ) < r₀), cballR (q.1 : ℝ))
      (fun p hp ↦ ?_) (measure_iUnion_null fun q ↦ measure_iUnion_null fun hq ↦ ?_)
    · rw [mem_prod, Metric.mem_ball, dist_zero_right] at hp
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hp.1
      exact mem_iUnion.mpr ⟨⟨q, by exact_mod_cast (norm_nonneg p.1).trans h1.le⟩,
        mem_iUnion.mpr ⟨h2, by simp [cballR, Metric.mem_closedBall, h1.le]⟩⟩
    · by_contra hqne
      have hle : nearestRadiusENN μ ≤ ENNReal.ofReal (q.1 : ℝ) :=
        le_trans (iInf_le _ q) (by simp [hint.one_le_apply hqne])
      rw [← hr₀_eq] at hle
      linarith [(ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr q.2)).mp hle, hq]
  have hdyad_one : ∀ m : ℕ, 1 ≤ μ (cballR (dyadicUp m r₀)) := fun m ↦ by
    have hlt : nearestRadiusENN μ < ENNReal.ofReal (dyadicUp m r₀) := by
      rw [← hr₀_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hr₀_nn (lt_dyadicUp m r₀))).mpr
        (lt_dyadicUp m r₀)
    obtain ⟨q, hq⟩ := iInf_lt_iff.mp hlt
    by_cases hc : 1 ≤ μ (cballR (q.1 : ℝ))
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h] at hq
      have hqr : (q.1 : ℝ) < dyadicUp m r₀ :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hr₀_nn (lt_dyadicUp m r₀))).mp hq
      exact hc.trans (measure_mono (Set.prod_mono (Metric.closedBall_subset_closedBall hqr.le)
        Subset.rfl))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc] at hq; exact absurd hq (not_lt_of_ge le_top)
  have hfin_dyad : μ (cballR (dyadicUp 0 r₀)) < ∞ := by
    obtain ⟨M, hM⟩ := exists_nat_ge (dyadicUp 0 r₀)
    exact lt_of_le_of_lt
      (measure_mono (Set.prod_mono (Metric.closedBall_subset_closedBall hM) Subset.rfl)) (hfin M)
  have hinter : ∀ A : Set MarkedBSPoint, MeasurableSet A →
      nearestCountApprox A μ = μ (cballR r₀ ∩ A) := fun A hA ↦ by
    let E : ℕ → Set MarkedBSPoint := fun m ↦ cballR (dyadicUp m r₀) ∩ A
    have hE_anti : Antitone E := fun _ _ hm ↦ inter_subset_inter_left A
      (Set.prod_mono (Metric.closedBall_subset_closedBall (dyadicUp_antitone r₀ hm)) Subset.rfl)
    have hE_inter : (⋂ m : ℕ, E m) = cballR r₀ ∩ A := by
      ext p; simp only [E, cballR, mem_iInter, mem_inter_iff, mem_prod, Metric.mem_closedBall,
        dist_zero_right, mem_univ, and_true]
      refine ⟨fun hp ↦ ⟨by_contra fun hgt ↦ ?_, (hp 0).2⟩,
        fun ⟨hle, hpA⟩ m ↦ ⟨hle.trans (lt_dyadicUp m r₀).le, hpA⟩⟩
      obtain ⟨m, hm⟩ :=
        (lt_iff_exists_dyadicUp_lt r₀ ‖p.1‖).mp (lt_of_not_ge hgt); linarith [(hp m).1]
    have htend := MeasureTheory.tendsto_measure_iInter_atTop
      (fun _ ↦ ((Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ).inter
        hA).nullMeasurableSet)
      hE_anti ⟨0, (lt_of_le_of_lt (measure_mono inter_subset_left) hfin_dyad).ne⟩
    rw [hE_inter] at htend
    exact tendsto_nhds_unique (tendsto_atTop_iInf fun _ _ hm ↦ measure_mono (hE_anti hm)) htend
  have hclosed_one : 1 ≤ μ (cballR r₀) := by
    rw [← inter_univ (cballR r₀), ← hinter Set.univ MeasurableSet.univ]
    exact le_iInf fun m ↦ by simpa [nearestCountApprox] using hdyad_one m
  have hsub1 : nearestBSRegion μ ⊆ cballR r₀ := fun p hp ↦ by
    simp only [cballR, mem_prod, Metric.mem_closedBall, dist_zero_right, mem_univ, and_true]
    by_contra hgt; have hle := hclosed_one.trans (measure_mono
      (Set.prod_mono (Metric.closedBall_subset_ball (lt_of_not_ge hgt)) Subset.rfl))
    rw [nearestBSRegion_def] at hp; rw [hp] at hle; exact not_lt_of_ge hle zero_lt_one
  have hsub2 : cballR r₀ \ ballR r₀ ⊆ nearestBSRegion μ := fun p hp ↦ by
    simp only [Set.mem_sdiff, cballR, ballR, mem_prod, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right, mem_univ, and_true, not_lt] at hp
    rw [nearestBSRegion_def, mem_ofPred_eq, le_antisymm hp.1 hp.2]; exact hball_zero
  have hcount_eq : ∀ A : Set MarkedBSPoint, MeasurableSet A →
      nearestCountApprox A μ = μ (nearestBSRegion μ ∩ A) := fun A hA ↦ by
    rw [hinter A hA]
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_left A hsub1))
    calc
      μ (cballR r₀ ∩ A) ≤ μ (nearestBSRegion μ ∩ A) + μ (ballR r₀) :=
        (measure_mono fun p hp ↦ by
          by_cases hb : p ∈ ballR r₀
          · exact Or.inr hb
          · exact Or.inl ⟨hsub2 ⟨hp.1, hb⟩, hp.2⟩).trans (measure_union_le _ _)
      _ = μ (nearestBSRegion μ ∩ A) := by rw [hball_zero, add_zero]
  refine ⟨hr₀_nn, hball_zero, hclosed_one, hcount_eq, ?_⟩
  have h1 := hcount_eq Set.univ MeasurableSet.univ; rw [inter_univ] at h1
  rw [← h1, hinter Set.univ MeasurableSet.univ, inter_univ]; exact hclosed_one

private theorem isIntegerValued_prob_eq_dirac_metric {α : Type*} [MetricSpace α]
    [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α] {ρ : Measure α}
    (hρ : ρ.IsIntegerValued) (h1 : ρ Set.univ = 1) : ∃ x₀ : α, ρ {x₀} = 1 := by
  have : IsProbabilityMeasure ρ := ⟨h1⟩
  have : Nonempty α := by_contra fun hne ↦ by
    rw [not_nonempty_iff] at hne
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set α), measure_empty] at h1; exact zero_ne_one h1
  let d := TopologicalSpace.denseSeq α
  have hstep : ∀ k : ℕ, ∃ n : ℕ, ρ (Metric.closedBall (d n) (1 / (2 : ℝ) ^ k)) = 1 := fun k ↦ by
    by_contra hall; push Not at hall
    have := measure_mono_null (s := (Set.univ : Set α)) (fun x _ ↦ by
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq α).exists_dist_lt x
        (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ k)
      exact mem_iUnion.mpr ⟨n, by rw [Metric.mem_closedBall]; exact hn.le⟩)
      (measure_iUnion_null fun n ↦ by_contra fun hne0 ↦
        hall n (le_antisymm (h1 ▸ measure_mono (subset_univ _)) (hρ.one_le_apply hne0)))
    rw [h1] at this; exact one_ne_zero this
  choose n hn using hstep
  let I : Set α := ⋂ k : ℕ, Metric.closedBall (d (n k)) (1 / (2 : ℝ) ^ k)
  have hI_compl : ρ Iᶜ = 0 := by
    rw [show Iᶜ = ⋃ k : ℕ, (Metric.closedBall (d (n k)) (1 / (2 : ℝ) ^ k))ᶜ from compl_iInter _]
    exact measure_iUnion_null fun k ↦ by
      rw [prob_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet, hn k, tsub_self]
  have hI_one : ρ I = 1 := by
    have hIm : MeasurableSet I :=
      MeasurableSet.iInter fun _ ↦ Metric.isClosed_closedBall.measurableSet
    rw [← compl_compl I, prob_compl_eq_one_sub hIm.compl, hI_compl, tsub_zero]
  have hI_ne : I.Nonempty := by_contra fun he ↦ by
    rw [Set.not_nonempty_iff_eq_empty] at he; rw [he,
      measure_empty] at hI_one; exact zero_ne_one hI_one
  obtain ⟨x₀, hx₀⟩ := hI_ne; refine ⟨x₀, ?_⟩
  rw [show ({x₀} : Set α) = I from by
    ext y; refine ⟨by rintro rfl; exact hx₀, fun hy ↦ ?_⟩; rw [mem_singleton_iff]
    refine dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)
    rw [zero_add]
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    have hx := mem_iInter.mp hx₀ k; have hyk := mem_iInter.mp hy k
    rw [Metric.mem_closedBall] at hx hyk; rw [one_div_pow] at hk
    linarith [dist_triangle y (d (n k)) x₀, dist_comm (d (n k)) x₀]]
  exact hI_one

private theorem isIntegerValued_prob_eq_dirac_marked {ν : Measure MarkedBSPoint}
    (hν : ν.IsIntegerValued) (h1 : ν Set.univ = 1) : ∃ p₀ : MarkedBSPoint, ν =
      Measure.dirac p₀ := by
  have : IsProbabilityMeasure ν := ⟨h1⟩
  have hsum : ∑ s : AntennaGainState, ν (Set.univ ×ˢ (Set.univ ×ˢ {s})) = 1 := by
    rw [← h1, ← show (⋃ s : AntennaGainState,
        (Set.univ ×ˢ (Set.univ ×ˢ {s}) : Set MarkedBSPoint)) = Set.univ by ext; simp,
      measure_iUnion (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (by simpa using h1.2.2.symm.trans h2.2.2))
        (fun s ↦ MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_singleton s))),
      tsum_fintype]
  have hex_s : ∃ s₀ : AntennaGainState, ν (Set.univ ×ˢ (Set.univ ×ˢ {s₀})) = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∀ s, ν (Set.univ ×ˢ (Set.univ ×ˢ {s})) = 0 := fun s ↦ by_contra fun hne0 ↦
      hall s (le_antisymm (h1 ▸ measure_mono (subset_univ _)) (hν.one_le_apply hne0))
    simp [h0] at hsum
  obtain ⟨s₀, hs₀⟩ := hex_s
  let proj : MarkedBSPoint → R2 × ℝ := fun p ↦ (p.1, p.2.1)
  have hproj : Measurable proj := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  obtain ⟨x₀, hx₀⟩ := isIntegerValued_prob_eq_dirac_metric (hν.map (f := proj))
    (by rw [Measure.map_apply hproj MeasurableSet.univ, preimage_univ, h1])
  rw [Measure.map_apply hproj (measurableSet_singleton x₀)] at hx₀
  let p₀ : MarkedBSPoint := (x₀.1, (x₀.2, s₀))
  have hp₀_compl : ν {p₀}ᶜ = 0 :=
    measure_mono_null (t := (proj ⁻¹' {x₀})ᶜ ∪ (Set.univ ×ˢ (Set.univ ×ˢ {s₀}))ᶜ) (fun p hp ↦ by
      by_contra hmem
      simp only [mem_union, mem_compl_iff, not_or, not_not, mem_preimage, mem_singleton_iff,
        mem_prod, mem_univ, true_and] at hmem
      rcases p with ⟨x, h, s⟩; rcases x₀ with ⟨x', h'⟩; dsimp [proj, p₀] at hmem hp
      have hxh := Prod.mk.inj hmem.1; exact hp (by simp [hxh.1, hxh.2, hmem.2]))
      (measure_union_null
        (by rw [prob_compl_eq_one_sub (hproj (measurableSet_singleton x₀)), hx₀, tsub_self])
        (by rw [prob_compl_eq_one_sub
          (MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_singleton s₀))),
          hs₀, tsub_self]))
  have hp₀_one : ν {p₀} = 1 := by
    rw [← compl_compl ({p₀} : Set MarkedBSPoint),
      prob_compl_eq_one_sub (measurableSet_singleton p₀).compl, hp₀_compl, tsub_zero]
  refine ⟨p₀, Measure.ext fun A hA ↦ ?_⟩; rw [Measure.dirac_apply' p₀ hA]
  by_cases hp : p₀ ∈ A
  · rw [indicator_of_mem hp, Pi.one_apply]
    exact le_antisymm (h1 ▸ measure_mono (subset_univ _))
      (hp₀_one ▸ measure_mono (singleton_subset_iff.mpr hp))
  · rw [indicator_of_notMem hp]
    exact measure_mono_null (subset_compl_singleton_iff.mpr hp) hp₀_compl

private theorem ae_markedPPP_regular {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    (hrate : 0 < rate) :
    ∀ᵐ ω ∂P, (M ω).IsIntegerValued ∧ M ω Set.univ ≠ 0 ∧ ∀ m : ℕ, M ω (cballR (m : ℝ)) < ∞ := by
  have : SigmaFinite (markedBSIntensity rate n k) := sigmaFinite_markedBSIntensity rate n k
  have : IsProbabilityMeasure (bsMarkMeasure n k) := isProbabilityMeasure_bsMarkMeasure n k
  have hae_fin : ∀ᵐ ω ∂P, ∀ m : ℕ, M ω (cballR (m : ℝ)) < ∞ :=
    ae_all_iff.mpr fun _ ↦ hM.ae_lt_top
      (Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ) <| by
        rw [markedBSIntensity_def, Measure.prod_prod, smul_apply, smul_eq_mul, measure_univ,
          mul_one]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top measure_closedBall_lt_top
  have hae_ne : ∀ᵐ ω ∂P, M ω Set.univ ≠ 0 := by
    rw [ae_iff, show {ω | ¬ M ω Set.univ ≠ 0} = {ω | M ω Set.univ = 0} by ext; simp,
      voidProb_eq_expNeg hM MeasurableSet.univ, markedBSIntensity_def, ← Set.univ_prod_univ,
      Measure.prod_prod, smul_apply, smul_eq_mul, measure_univ (μ := bsMarkMeasure n k), mul_one,
      volume_univ_fin_two, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hrate.ne'),
      ENNReal.expNeg_top, ENNReal.coe_zero]
  filter_upwards [hM.ae_isIntegerValued, hae_ne, hae_fin] with ω h1 h2 h3; exact ⟨h1, h2, h3⟩

/-- **Almost-sure existence and uniqueness of the nearest base station.** -/
theorem ae_exists_unique_nearestBS_dirac {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    (hrate : 0 < rate) :
    ∀ᵐ ω ∂P, ∃ p₀ : MarkedBSPoint,
      (M ω).restrict (nearestBSRegion (M ω)) = Measure.dirac p₀ ∧ 0 < ‖p₀.1‖ ∧ 0 < p₀.2.1 := by
  have : IsProbabilityMeasure (bsMarkMeasure n k) := isProbabilityMeasure_bsMarkMeasure n k
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have hae_zero_dist : ∀ᵐ ω ∂P, M ω ({p : MarkedBSPoint | ‖p.1‖ = 0}) = 0 := hM.ae_eq_zero <| by
    rw [show ({p : MarkedBSPoint | ‖p.1‖ = 0}) = ({(0 : R2)} ×ˢ Set.univ) by ext; simp,
      markedBSIntensity_def, Measure.prod_prod, smul_apply, smul_eq_mul, measure_singleton,
      mul_zero, zero_mul]
  have hae_nonpos_fade : ∀ᵐ ω ∂P, M ω ({p : MarkedBSPoint | p.2.1 ≤ 0}) = 0 := hM.ae_eq_zero <| by
    rw [show ({p : MarkedBSPoint | p.2.1 ≤ 0}) = (Set.univ ×ˢ (Iic (0 : ℝ) ×ˢ Set.univ))
      by ext; simp, markedBSIntensity_def, Measure.prod_prod, bsMarkMeasure_def, Measure.prod_prod]
    have hray0 : rayleighFadingMeasure (Iic (0 : ℝ)) = 0 := by
      have hpos := rayleighFadingMeasure_pos_ae; rw [ae_iff] at hpos
      change rayleighFadingMeasure {a : ℝ | a ≤ 0} = 0; simpa only [not_lt] using hpos
    rw [hray0, zero_mul, mul_zero]
  have hae_det : ∀ᵐ ω ∂P, 1 ≤ M ω (nearestBSRegion (M ω)) ∧
      nearestCountApprox Set.univ (M ω) = M ω (nearestBSRegion (M ω)) := by
    filter_upwards [ae_markedPPP_regular hM hrate] with ω ⟨hint, hne, hfin⟩
    have hd := nearestBS_deterministic hint hne hfin
    exact ⟨hd.2.2.2.2, by simpa using hd.2.2.2.1 Set.univ MeasurableSet.univ⟩
  have hcount_one : ∀ᵐ ω ∂P, M ω (nearestBSRegion (M ω)) = 1 := by
    have hlint : ∫⁻ ω, nearestCountApprox Set.univ (M ω) ∂P = 1 := by
      rw [lintegral_congr_ae (hae_det.mono fun _ hω ↦ hω.2),
        lintegral_nearestBSRegion_eq_one hM hrate]
    have hsub0 : ∫⁻ ω, (nearestCountApprox Set.univ (M ω) - 1) ∂P = 0 := by
      rw [lintegral_congr_ae (hae_det.mono fun _ hω ↦
          (add_tsub_cancel_of_le (hω.2 ▸ hω.1)).symm),
        lintegral_add_left measurable_const, lintegral_one, measure_univ] at hlint
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hlint)
    have hm_sub : Measurable fun ω ↦ nearestCountApprox Set.univ (M ω) - 1 :=
      ((measurable_nearestCountApprox MeasurableSet.univ).comp hM.measurable).sub measurable_const
    filter_upwards [hae_det, (lintegral_eq_zero_iff hm_sub).mp hsub0] with ω hω h0
    rw [← hω.2]; exact le_antisymm (tsub_eq_zero_iff_le.mp h0) (hω.2 ▸ hω.1)
  filter_upwards [ae_markedPPP_regular hM hrate, hcount_one, hae_zero_dist, hae_nonpos_fade]
    with ω ⟨hint, _, _⟩ h1 hz hnf
  obtain ⟨p₀, hp₀⟩ := isIntegerValued_prob_eq_dirac_marked hint.restrict
    (by rw [Measure.restrict_apply_univ]; exact h1)
  have hnot_null : ∀ {A : Set MarkedBSPoint}, MeasurableSet A → M ω A = 0 → p₀ ∉ A :=
    fun {A} hA h0 hpA ↦ by
      have hle0 := Measure.restrict_apply_le (nearestBSRegion (M ω)) A (μ := M ω)
      rw [hp₀, Measure.dirac_apply' _ hA, indicator_of_mem hpA, Pi.one_apply, h0] at hle0
      exact not_le_of_gt zero_lt_one hle0
  refine ⟨p₀, hp₀, by_contra fun hle ↦ hnot_null
    ((continuous_norm.measurable.comp measurable_fst) (measurableSet_singleton 0)) hz
    (le_antisymm (not_lt.mp hle) (norm_nonneg _)), by_contra fun hle ↦ hnot_null
    ((measurable_fst.comp measurable_snd) measurableSet_Iic) hnf (not_lt.mp hle)⟩

/-- Almost surely, `nearestBSDist`, `servingFading`, and `pppDownlinkSINR` evaluate at the unique
nearest base station `p₀`. -/
theorem ae_pppDownlinkSINR_eq_at_nearest {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    (hrate : 0 < rate)
    (Ptx K Rc alphaL alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT G0 : ℝ) :
    ∀ᵐ ω ∂P, ∃ p₀ : MarkedBSPoint,
      (M ω).restrict (nearestBSRegion (M ω)) = Measure.dirac p₀ ∧
      0 < ‖p₀.1‖ ∧ 0 < p₀.2.1 ∧ nearestBSDist (M ω) = ‖p₀.1‖ ∧ servingFading (M ω) = p₀.2.1 ∧
      pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT (M ω) G0 =
        downlinkSINR Ptx G0 p₀.2.1 (pathLoss K Rc alphaL alphaN ‖p₀.1‖) sigmaSq
          (exteriorInterference Ptx K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT
            (M ω) ‖p₀.1‖) := by
  filter_upwards [ae_exists_unique_nearestBS_dirac hM hrate] with ω ⟨p₀, hp₀, hdist, hfade⟩
  have hR : nearestBSDist (M ω) = ‖p₀.1‖ := by rw [nearestBSDist_def, hp₀, integral_dirac]
  have hF : servingFading (M ω) = p₀.2.1 := by rw [servingFading_def, hp₀, integral_dirac]
  exact ⟨p₀, hp₀, hdist, hfade, hR, hF, by rw [pppDownlinkSINR_def, pppInterference_def, hR, hF]⟩

/-- Almost surely, `pppDownlinkSINR` is nonnegative under nonnegative physical parameters. -/
theorem ae_pppDownlinkSINR_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    (hrate : 0 < rate)
    {Ptx K sigmaSq G0 : ℝ} (Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT : ℝ)
    (hPtx : 0 ≤ Ptx) (hK : 0 ≤ K) (hsigma : 0 ≤ sigmaSq) (hG0 : 0 ≤ G0) :
    ∀ᵐ ω ∂P, 0 ≤ pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (M ω) G0 := by
  filter_upwards [ae_pppDownlinkSINR_eq_at_nearest hM hrate Ptx K Rc alphaL alphaN sigmaSq
    gMainBS gSideBS gMainMT gSideMT G0] with ω ⟨p₀, _, hdist, hfade, _, _, hsinr⟩
  rw [hsinr, downlinkSINR_def, exteriorInterference_def]
  have hpl : 0 ≤ pathLoss K Rc alphaL alphaN ‖p₀.1‖ := by
    rw [pathLoss_def]; split_ifs <;> positivity
  have hI : 0 ≤ (exteriorInterferenceENNReal Ptx K Rc alphaL alphaN
      gMainBS gSideBS gMainMT gSideMT (M ω) ‖p₀.1‖).toReal := ENNReal.toReal_nonneg
  positivity

/-- Almost-everywhere measurability of `pppDownlinkSINR` for a marked homogeneous planar PPP. -/
theorem aemeasurable_pppDownlinkSINR {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    (hrate : 0 < rate)
    (Ptx K Rc alphaL alphaN sigmaSq gMainBS gSideBS gMainMT gSideMT G0 : ℝ) :
    AEMeasurable (fun ω ↦ pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (M ω) G0) P := by
  have hm_dist : AEMeasurable (fun ω ↦ nearestBSDist (M ω)) P := by
    refine ((measurable_nearestRadiusENN.ennreal_toReal).comp hM.measurable).aemeasurable.congr ?_
    filter_upwards [ae_markedPPP_regular hM hrate, ae_exists_unique_nearestBS_dirac hM hrate]
      with ω ⟨hint, hne, hfin⟩ ⟨p₀, hp₀, _, _⟩
    dsimp only [Function.comp_def]; have hd := nearestBS_deterministic hint hne hfin
    rw [nearestBSDist_def, hp₀, integral_dirac]; set r₀ := (nearestRadiusENN (M ω)).toReal
    have hmR : MeasurableSet (nearestBSRegion (M ω)) :=
      measurableSet_nearestBSRegion_prod.preimage (measurable_id.prodMk measurable_const)
    have hp₀_mem : p₀ ∈ nearestBSRegion (M ω) := by_contra fun hnot ↦ by
      have h0 : ((M ω).restrict (nearestBSRegion (M ω))) (nearestBSRegion (M ω))ᶜ = 0 := by
        rw [Measure.restrict_apply hmR.compl, compl_inter_self, measure_empty]
      rw [hp₀, Measure.dirac_apply' _ hmR.compl, indicator_of_mem hnot, Pi.one_apply] at h0
      exact one_ne_zero h0
    refine le_antisymm (by_contra fun hlt ↦ ?_) (by_contra fun hgt ↦ ?_)
    · have hle := Measure.restrict_apply_le (nearestBSRegion (M ω)) (ballR r₀) (μ := M ω)
      rw [hp₀, Measure.dirac_apply' _ (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ),
        indicator_of_mem (by simp [Metric.mem_ball, lt_of_not_ge hlt]), Pi.one_apply, hd.2.1] at hle
      exact not_lt_of_ge hle zero_lt_one
    · have hle := hd.2.2.1.trans (measure_mono
        (Set.prod_mono (Metric.closedBall_subset_ball (lt_of_not_ge hgt)) Subset.rfl))
      rw [nearestBSRegion_def] at hp₀_mem; rw [hp₀_mem] at hle; exact not_lt_of_ge hle zero_lt_one
  let fadeENN : Measure MarkedBSPoint → ℝ≥0∞ := fun μ ↦
    ⨆ q : NonnegRat, if 1 ≤ nearestCountApprox {p : MarkedBSPoint | (q.1 : ℝ) < p.2.1} μ
      then ENNReal.ofReal (q.1 : ℝ) else 0
  have hm_fadeENN : Measurable fadeENN := Measurable.iSup fun _ ↦ Measurable.ite
    ((measurable_nearestCountApprox
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)))
      measurableSet_Ici) measurable_const measurable_const
  have hm_fade : AEMeasurable (fun ω ↦ servingFading (M ω)) P := by
    refine ((hm_fadeENN.ennreal_toReal).comp hM.measurable).aemeasurable.congr ?_
    filter_upwards [ae_markedPPP_regular hM hrate, ae_exists_unique_nearestBS_dirac hM hrate]
      with ω ⟨hint, hne, hfin⟩ ⟨p₀, hp₀, _, hfade⟩
    dsimp only [Function.comp_def]; have hd := nearestBS_deterministic hint hne hfin
    rw [servingFading_def, hp₀, integral_dirac]
    have hsup_eq : fadeENN (M ω) = ENNReal.ofReal p₀.2.1 := by
      refine le_antisymm (iSup_le fun q ↦ ?_) ?_
      · split_ifs with hq
        · have hmA : MeasurableSet {p : MarkedBSPoint | (q.1 : ℝ) < p.2.1} :=
            measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
          have h1 : 1 ≤ (Measure.dirac p₀) {p : MarkedBSPoint | (q.1 : ℝ) < p.2.1} := by
            rw [← hp₀, Measure.restrict_apply hmA, inter_comm, ← hd.2.2.2.1 _ hmA]; exact hq
          rw [Measure.dirac_apply' _ hmA] at h1
          exact ENNReal.ofReal_le_ofReal (by_contra fun hnot ↦ by
            rw [indicator_of_notMem (by
              simp only [mem_ofPred_eq, not_lt]; exact le_of_not_ge hnot :
              p₀ ∉ {p : MarkedBSPoint | (q.1 : ℝ) < p.2.1})] at h1
            exact not_lt_of_ge h1 zero_lt_one)
        · exact bot_le
      · rw [ENNReal.ofReal_eq_coe_nnreal hfade.le]
        refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
        have hlt_top : c < ∞ := hc.trans ENNReal.coe_lt_top
        have hcr : c.toReal < p₀.2.1 := by
          rw [← ENNReal.ofReal_toReal hlt_top.ne] at hc
          exact (ENNReal.ofReal_lt_ofReal_iff hfade).mp (by
            simpa [ENNReal.ofReal_eq_coe_nnreal hfade.le] using hc)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hcr hfade)
        let q' : NonnegRat := ⟨q, by exact_mod_cast (le_max_right c.toReal 0).trans hq1.le⟩
        have hmA : MeasurableSet {p : MarkedBSPoint | (q'.1 : ℝ) < p.2.1} :=
          measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
        have hge1 : 1 ≤ nearestCountApprox {p : MarkedBSPoint | (q'.1 : ℝ) < p.2.1} (M ω) := by
          rw [hd.2.2.2.1 _ hmA, inter_comm, ← Measure.restrict_apply hmA, hp₀,
            Measure.dirac_apply' _ hmA, indicator_of_mem (show (q'.1 : ℝ) < p₀.2.1 from hq2),
            Pi.one_apply]
        refine le_trans ?_ (le_iSup _ q')
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hge1 h, ← ENNReal.ofReal_toReal hlt_top.ne]
        exact ENNReal.ofReal_le_ofReal ((le_max_left c.toReal 0).trans hq1.le)
    rw [hsup_eq, ENNReal.toReal_ofReal hfade.le]
  have hm_interf : AEMeasurable (fun ω ↦
      pppInterference Ptx K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT (M ω)) P :=
    (measurable_exteriorInterferenceENNReal_prod Ptx K Rc alphaL alphaN
      gMainBS gSideBS gMainMT gSideMT).ennreal_toReal.comp_aemeasurable
      (hm_dist.prodMk hM.measurable.aemeasurable)
  rw [show (fun ω ↦ pppDownlinkSINR Ptx K Rc alphaL alphaN sigmaSq
      gMainBS gSideBS gMainMT gSideMT (M ω) G0) =
      fun ω ↦ Ptx * G0 * servingFading (M ω) *
        pathLoss K Rc alphaL alphaN (nearestBSDist (M ω)) /
        (sigmaSq + pppInterference Ptx K Rc alphaL alphaN gMainBS gSideBS
          gMainMT gSideMT (M ω)) from
    funext fun _ ↦ by rw [pppDownlinkSINR_def, downlinkSINR_def]]
  exact ((aemeasurable_const.mul hm_fade).mul
    ((measurable_pathLoss K Rc alphaL alphaN).comp_aemeasurable hm_dist)).div
    (aemeasurable_const.add hm_interf)

/-! ### Section 5: A.s. Finiteness and PGFL Laplace Functional of Exterior Interference -/

/-- Almost-sure finiteness of exterior interference for `0 < r` and `2 < alphaN`. -/
theorem ae_exteriorInterferenceENNReal_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {Rc alphaL alphaN r Ptx K gMainBS gSideBS gMainMT gSideMT : ℝ}
    (halphaN : 2 < alphaN) (hr : 0 < r)
    (hPtx : 0 ≤ Ptx) (hK : 0 ≤ K)
    (hgMainBS : 0 ≤ gMainBS) (hgSideBS : 0 ≤ gSideBS)
    (hgMainMT : 0 ≤ gMainMT) (hgSideMT : 0 ≤ gSideMT) :
    ∀ᵐ ω ∂P, exteriorInterferenceENNReal Ptx K Rc alphaL alphaN
      gMainBS gSideBS gMainMT gSideMT (M ω) r < ∞ := by
  have : SigmaFinite (markedBSIntensity rate n k) := sigmaFinite_markedBSIntensity rate n k
  have : IsProbabilityMeasure rayleighFadingMeasure := isProbabilityMeasure_rayleighFadingMeasure
  have : IsProbabilityMeasure (interfGainMeasure n k) := isProbabilityMeasure_interfGainMeasure n k
  have : IsProbabilityMeasure (bsMarkMeasure n k) := isProbabilityMeasure_bsMarkMeasure n k
  refine ae_lt_top ((measurable_exteriorInterferenceENNReal_prod Ptx K Rc alphaL alphaN
      gMainBS gSideBS gMainMT gSideMT).comp (measurable_const.prodMk hM.measurable)) (ne_of_lt ?_)
  let f : MarkedBSPoint → ℝ≥0∞ := {p : MarkedBSPoint | r < ‖p.1‖}.indicator
    (fun p ↦ ENNReal.ofReal (interfererPower Ptx K Rc alphaL alphaN
      gMainBS gSideBS gMainMT gSideMT p))
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp
    (measurable_interfererPower Ptx K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT)).indicator
    (measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_fst))
  change ∫⁻ ω, ∫⁻ p, f p ∂M ω ∂P < ∞
  rw [lintegral_lintegral_of_isPoissonRandomMeasure hM hf, markedBSIntensity_def]
  let gMax : ℝ := max (gMainBS * gMainMT) (max (gMainBS * gSideMT)
    (max (gSideBS * gMainMT) (gSideBS * gSideMT)))
  have hgMax_le : ∀ s : AntennaGainState, s.gain gMainBS gSideBS gMainMT gSideMT ≤ gMax :=
    fun s ↦ by
    cases s <;> dsimp [AntennaGainState.gain, gMax] <;> grind
  have hgMax_nn : 0 ≤ gMax := le_trans (mul_nonneg hgMainBS hgMainMT) (le_max_left _ _)
  let u : MarkedBSPoint → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Ptx * gMax) * ENNReal.ofReal p.2.1 *
    ({x : R2 | r < ‖x‖}.indicator (fun x ↦ ENNReal.ofReal (pathLoss K Rc alphaL alphaN ‖x‖)) p.1)
  have hm_pl : Measurable fun x : R2 ↦ {x : R2 | r < ‖x‖}.indicator
      (fun x ↦ ENNReal.ofReal (pathLoss K Rc alphaL alphaN ‖x‖)) x :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_pathLoss K Rc alphaL alphaN).comp continuous_norm.measurable)).indicator
      (measurableSet_lt measurable_const continuous_norm.measurable)
  have hu : Measurable u := (measurable_const.mul (ENNReal.measurable_ofReal.comp
    (measurable_fst.comp measurable_snd))).mul (hm_pl.comp measurable_fst)
  have hle : f ≤ u := fun p ↦ by
    dsimp [f, u]; by_cases hp : r < ‖p.1‖
    · rw [indicator_of_mem hp, indicator_of_mem hp, interfererPower_def]
      have hpl_nn : 0 ≤ pathLoss K Rc alphaL alphaN ‖p.1‖ := by
        rw [pathLoss_def]; split_ifs <;> positivity
      by_cases hh : 0 ≤ p.2.1
      · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgMax_le p.2.2) hPtx) hh) hpl_nn)
      · have hh' : p.2.1 ≤ 0 := le_of_not_ge hh
        have hg_nn := p.2.2.gain_nonneg hgMainBS hgSideBS hgMainMT hgSideMT
        rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hPtx hg_nn) hh') hpl_nn)]; exact bot_le
    · rw [indicator_of_notMem hp]; exact bot_le
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_prod u hu.aemeasurable]
  have hfac : ∀ x : R2, ∫⁻ m, u (x, m) ∂bsMarkMeasure n k = ENNReal.ofReal (Ptx * gMax) *
      {x : R2 | r < ‖x‖}.indicator (fun x ↦ ENNReal.ofReal (pathLoss K Rc alphaL alphaN ‖x‖)) x :=
    fun x ↦ by
      rw [bsMarkMeasure_def, lintegral_prod (fun m ↦ u (x, m))
        (hu.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      simp only [u, lintegral_const, measure_univ, mul_one]
      rw [show (fun h : ℝ ↦ ENNReal.ofReal (Ptx * gMax) * ENNReal.ofReal h *
          {x : R2 | r < ‖x‖}.indicator
            (fun x ↦ ENNReal.ofReal (pathLoss K Rc alphaL alphaN ‖x‖)) x) =
          fun h ↦ (ENNReal.ofReal (Ptx * gMax) * {x : R2 | r < ‖x‖}.indicator
            (fun x ↦ ENNReal.ofReal (pathLoss K Rc alphaL alphaN ‖x‖)) x) * ENNReal.ofReal h from
          funext fun _ ↦ by ring,
        lintegral_const_mul _ ENNReal.measurable_ofReal, lintegral_ofReal_rayleighFading, mul_one]
  simp_rw [hfac]; rw [lintegral_smul_measure, smul_eq_mul, lintegral_const_mul _ hm_pl]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  let g : ℝ → ℝ≥0∞ := (Ioi r).indicator (fun w ↦ ENNReal.ofReal (pathLoss K Rc alphaL alphaN w))
  have hg : Measurable g :=
    (ENNReal.measurable_ofReal.comp (measurable_pathLoss K Rc alphaL alphaN)).indicator
      measurableSet_Ioi
  rw [show (fun x : R2 ↦ {x : R2 | r < ‖x‖}.indicator
        (fun x ↦ ENNReal.ofReal (pathLoss K Rc alphaL alphaN ‖x‖)) x) = fun x ↦ g ‖x‖ by
      ext x; by_cases hx : r < ‖x‖ <;> simp [g, hx], lintegral_radial_fin_two hg]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [show ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal w * g w =
      ∫⁻ w in Ioi r, ENNReal.ofReal (w * pathLoss K Rc alphaL alphaN w) from by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    exact lintegral_congr fun w ↦ by
      by_cases hw : r < w
      · have hw0 : 0 < w := hr.trans hw; simp [g, hw, hw0, ENNReal.ofReal_mul hw0.le]
      · simp [g, hw]]
  set R' := max r Rc; have hR' : 0 < R' := lt_of_lt_of_le hr (le_max_left r Rc)
  rw [(Ioc_union_Ioi_eq_Ioi (le_max_left r Rc)).symm,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hc : ∀ a : ℝ, ContinuousOn (fun w : ℝ ↦ w * (K * w ^ (-a))) (Icc r R') := fun _ ↦
      continuousOn_id.mul (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun _ hw ↦ Or.inl (lt_of_lt_of_le hr hw.1).ne'))
    obtain ⟨BL, hBL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc alphaL)
    obtain ⟨BN, hBN⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc alphaN)
    calc
      ∫⁻ w in Ioc r R', ENNReal.ofReal (w * pathLoss K Rc alphaL alphaN w)
        ≤ ∫⁻ _ in Ioc r R', ENNReal.ofReal (max BL BN) :=
          setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun w hw ↦
            ENNReal.ofReal_le_ofReal <| by
              rw [pathLoss_def]; have hw' := Ioc_subset_Icc_self hw; split_ifs
              · exact (le_abs_self _).trans ((hBL w hw').trans (le_max_left _ _))
              · exact (le_abs_self _).trans ((hBN w hw').trans (le_max_right _ _)))
      _ = ENNReal.ofReal (max BL BN) * volume (Ioc r R') := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  · have hcongr : EqOn (fun w : ℝ ↦ ENNReal.ofReal (w * pathLoss K Rc alphaL alphaN w))
        (fun w : ℝ ↦ ENNReal.ofReal (K * w ^ (1 - alphaN))) (Ioi R') := fun w hw ↦ by
      dsimp only; have hw0 : 0 < w := hR'.trans (mem_Ioi.mp hw)
      rw [pathLoss_of_le K Rc alphaL alphaN ((le_max_right r Rc).trans (mem_Ioi.mp hw).le)]
      congr 1; calc
        w * (K * w ^ (-alphaN)) = K * (w ^ (1 : ℝ) * w ^ (-alphaN)) := by rw [Real.rpow_one]; ring
        _ = K * w ^ (1 - alphaN) := by rw [← Real.rpow_add hw0, sub_eq_add_neg]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_Ioi_rpow_of_lt (by linarith : 1 - alphaN < -1) hR').const_mul K)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦
        mul_nonneg hK (Real.rpow_nonneg (hR'.trans (mem_Ioi.mp hw)).le _))]
    exact ENNReal.ofReal_lt_top

private theorem continuousOn_interferenceLaplaceIntegrand (lam : ℝ) (n k : ℕ) (αS αI : ℝ)
    {g₁ g₂ g₃ g₄ β r G0 : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hg₃ : 0 ≤ g₃) (hg₄ : 0 ≤ g₄)
    (hβ : 0 ≤ β) (hr : 0 ≤ r) (hG0 : 0 < G0) :
    ContinuousOn (fun w ↦ interferenceLaplaceIntegrand lam n k g₁ g₂ g₃ g₄ β r αS αI w G0) (Ioi 0)
      := by
  rw [show (fun w ↦ interferenceLaplaceIntegrand lam n k g₁ g₂ g₃ g₄ β r αS αI w G0) =
      fun w ↦ 2 * Real.pi * lam *
        (1 - interfGainProbMM n k / (1 + β * r ^ αS * g₁ * g₃ / (G0 * w ^ αI))
           - interfGainProbMS n k / (1 + β * r ^ αS * g₁ * g₄ / (G0 * w ^ αI))
           - interfGainProbSM n k / (1 + β * r ^ αS * g₂ * g₃ / (G0 * w ^ αI))
           - interfGainProbSS n k / (1 + β * r ^ αS * g₂ * g₄ / (G0 * w ^ αI))) * w from
    funext fun _ ↦ interferenceLaplaceIntegrand_def _ _ _ _ _ _ _ _ _ _ _ _ _]
  have hrpow : 0 ≤ r ^ αS := Real.rpow_nonneg hr αS
  have hterm : ∀ (p c : ℝ), 0 ≤ c →
      ContinuousOn (fun w : ℝ ↦ p / (1 + c / (G0 * w ^ αI))) (Ioi 0) := fun _ c hc ↦
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.div
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ hw ↦
        Or.inl (mem_Ioi.mp hw).ne'))
      fun _ hw ↦ (mul_pos hG0 (Real.rpow_pos_of_pos (mem_Ioi.mp hw) _)).ne')) fun w hw ↦ by
        have : (0 : ℝ) < w ^ αI := Real.rpow_pos_of_pos (mem_Ioi.mp hw) αI; positivity
  exact (continuousOn_const.mul ((((continuousOn_const.sub (hterm _ _ (by positivity))).sub
    (hterm _ _ (by positivity))).sub (hterm _ _ (by positivity))).sub
    (hterm _ _ (by positivity)))).mul continuousOn_id

/-- Integrability of `interferenceLaplaceIntegrand` on `(r, Rc]` for `0 < r`. -/
theorem integrableOn_interferenceLaplaceIntegrand_Ioc (lam : ℝ) (n k : ℕ)
    {gMainBS gSideBS gMainMT gSideMT beta r Rc alphaS alphaI G0 : ℝ}
    (hgMainBS : 0 ≤ gMainBS) (hgSideBS : 0 ≤ gSideBS)
    (hgMainMT : 0 ≤ gMainMT) (hgSideMT : 0 ≤ gSideMT)
    (hbeta : 0 ≤ beta) (hr : 0 < r) (hG0 : 0 < G0) :
    IntegrableOn (fun w ↦ interferenceLaplaceIntegrand lam n k
      gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI w G0) (Ioc r Rc) :=
  ((continuousOn_interferenceLaplaceIntegrand lam n k alphaS alphaI hgMainBS hgSideBS hgMainMT
    hgSideMT hbeta hr.le hG0).mono (show Icc r Rc ⊆ Ioi 0 from fun _ hw ↦
      lt_of_lt_of_le hr hw.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Integrability of `interferenceLaplaceIntegrand` on `(a, ∞)` for `0 < a` and `2 < alphaI`. -/
theorem integrableOn_interferenceLaplaceIntegrand_Ioi {lam : ℝ} (n k : ℕ)
    {gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI a G0 : ℝ}
    (hlam : 0 ≤ lam) (hgMainBS : 0 ≤ gMainBS) (hgSideBS : 0 ≤ gSideBS)
    (hgMainMT : 0 ≤ gMainMT) (hgSideMT : 0 ≤ gSideMT)
    (hbeta : 0 ≤ beta) (hr : 0 ≤ r) (halphaI : 2 < alphaI) (ha : 0 < a) (hG0 : 0 < G0) :
    IntegrableOn (fun w ↦ interferenceLaplaceIntegrand lam n k
      gMainBS gSideBS gMainMT gSideMT beta r alphaS alphaI w G0) (Ioi a) := by
  have hc := (continuousOn_interferenceLaplaceIntegrand lam n k alphaS alphaI hgMainBS hgSideBS
    hgMainMT hgSideMT hbeta hr hG0).mono (show Ioi a ⊆ Ioi 0 from fun _ hw ↦ ha.trans hw)
  let C : ℝ := 2 * Real.pi * lam *
    (interfGainProbMM n k * (beta * r ^ alphaS * gMainBS * gMainMT / G0) +
     interfGainProbMS n k * (beta * r ^ alphaS * gMainBS * gSideMT / G0) +
     interfGainProbSM n k * (beta * r ^ alphaS * gSideBS * gMainMT / G0) +
     interfGainProbSS n k * (beta * r ^ alphaS * gSideBS * gSideMT / G0))
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : 1 - alphaI < -1) ha).const_mul C).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ ?_)
  have hw0 : 0 < w := ha.trans (mem_Ioi.mp hw)
  rw [Real.norm_of_nonneg (interferenceLaplaceIntegrand_nonneg n k hlam hgMainBS hgSideBS
    hgMainMT hgSideMT hbeta hr hw0.le hG0.le),
    interferenceLaplaceIntegrand_eq_pos_sum lam n k hgMainBS hgSideBS hgMainMT hgSideMT
      hbeta hr hw0.le hG0.le]
  have hdiv : ∀ c : ℝ, 0 ≤ c →
      (c / (G0 * w ^ alphaI)) / (1 + c / (G0 * w ^ alphaI)) ≤ (c / G0) * w ^ (-alphaI) :=
    fun c hc ↦ by
      have : 0 < w ^ alphaI := Real.rpow_pos_of_pos hw0 alphaI
      have hnn : 0 ≤ c / (G0 * w ^ alphaI) := by positivity
      calc
        (c / (G0 * w ^ alphaI)) / (1 + c / (G0 * w ^ alphaI))
          ≤ c / (G0 * w ^ alphaI) := div_le_self hnn (by linarith)
        _ = (c / G0) * w ^ (-alphaI) := by rw [Real.rpow_neg hw0.le, ← div_eq_mul_inv, div_div]
  have hrpow : 0 ≤ r ^ alphaS := Real.rpow_nonneg hr alphaS
  have h1 := mul_le_mul_of_nonneg_left
    (hdiv (beta * r ^ alphaS * gMainBS * gMainMT) (by positivity)) (interfGainProbMM_pos n k).le
  have h2 := mul_le_mul_of_nonneg_left
    (hdiv (beta * r ^ alphaS * gMainBS * gSideMT) (by positivity)) (interfGainProbMS_nonneg n k)
  have h3 := mul_le_mul_of_nonneg_left
    (hdiv (beta * r ^ alphaS * gSideBS * gMainMT) (by positivity)) (interfGainProbSM_nonneg n k)
  have h4 := mul_le_mul_of_nonneg_left
    (hdiv (beta * r ^ alphaS * gSideBS * gSideMT) (by positivity)) (interfGainProbSS_nonneg n k)
  calc
    2 * Real.pi * lam * _ * w ≤ 2 * Real.pi * lam *
        ((interfGainProbMM n k * (beta * r ^ alphaS * gMainBS * gMainMT / G0) +
          interfGainProbMS n k * (beta * r ^ alphaS * gMainBS * gSideMT / G0) +
          interfGainProbSM n k * (beta * r ^ alphaS * gSideBS * gMainMT / G0) +
          interfGainProbSS n k * (beta * r ^ alphaS * gSideBS * gSideMT / G0)) *
          w ^ (-alphaI)) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hw0.le
    _ = C * (w ^ (1 : ℝ) * w ^ (-alphaI)) := by dsimp [C]; rw [Real.rpow_one]; ring
    _ = C * w ^ (1 - alphaI) := by rw [← Real.rpow_add hw0, sub_eq_add_neg]

private theorem integrableOn_piecewise_Ioi {lam K : ℝ} (Rc αL αN : ℝ) (n k : ℕ) (αS : ℝ)
    {g₁ g₂ g₃ g₄ β r G0 : ℝ} (hlam : 0 ≤ lam) (hK : 0 < K)
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hg₃ : 0 ≤ g₃) (hg₄ : 0 ≤ g₄)
    (hβ : 0 ≤ β) (hr : 0 < r) (hαN : 2 < αN) (hG0 : 0 < G0) :
    IntegrableOn (fun w ↦ piecewiseInterferenceIntegrand lam K Rc αL αN n k
      g₁ g₂ g₃ g₄ β r αS w G0) (Ioi r) := by
  by_cases hrc : r ≤ Rc
  · rw [(Ioc_union_Ioi_eq_Ioi hrc).symm]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_interferenceLaplaceIntegrand_Ioc lam n k (Rc := Rc) (alphaS := αS)
        (alphaI := αL) hg₁ hg₂ hg₃ hg₄ hβ hr hG0).congr_fun_ae ?_
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hw ↦
        (piecewiseInterferenceIntegrand_eq_of_lt lam αL αN n k g₁ g₂ g₃ g₄ β r αS G0
          hK.ne' (hr.le.trans hw.1.le) hw.2).symm
    · exact (integrableOn_interferenceLaplaceIntegrand_Ioi n k (lam := lam) (alphaS := αS)
        (alphaI := αN) (a := Rc) hlam hg₁ hg₂ hg₃ hg₄ hβ hr.le hαN
        (lt_of_lt_of_le hr hrc) hG0).congr_fun (fun _ hw ↦
          (piecewiseInterferenceIntegrand_eq_of_le lam αL αN n k g₁ g₂ g₃ g₄ β r αS G0
            hK.ne' ((hr.le.trans hrc).trans (mem_Ioi.mp hw).le) (mem_Ioi.mp hw).le).symm)
        measurableSet_Ioi
  · exact (integrableOn_interferenceLaplaceIntegrand_Ioi n k (lam := lam) (alphaS := αS)
      (alphaI := αN) (a := r) hlam hg₁ hg₂ hg₃ hg₄ hβ hr.le hαN hr hG0).congr_fun (fun _ hw ↦
        (piecewiseInterferenceIntegrand_eq_of_le lam αL αN n k g₁ g₂ g₃ g₄ β r αS G0
          hK.ne' (hr.le.trans (mem_Ioi.mp hw).le)
          ((le_of_not_ge hrc).trans (mem_Ioi.mp hw).le)).symm) measurableSet_Ioi

private def pgflRad (K Rc αL αN : ℝ) (n k : ℕ) (g₁ g₂ g₃ g₄ β r αS w G0 : ℝ) : ℝ :=
  1 - interfGainProbMM n k / (1 + β * r ^ αS * pathLoss K Rc αL αN w * g₁ * g₃ / (K * G0))
    - interfGainProbMS n k / (1 + β * r ^ αS * pathLoss K Rc αL αN w * g₁ * g₄ / (K * G0))
    - interfGainProbSM n k / (1 + β * r ^ αS * pathLoss K Rc αL αN w * g₂ * g₃ / (K * G0))
    - interfGainProbSS n k / (1 + β * r ^ αS * pathLoss K Rc αL αN w * g₂ * g₄ / (K * G0))

private theorem measurable_pgflRad (K Rc αL αN : ℝ) (n k : ℕ) (g₁ g₂ g₃ g₄ β r αS G0 : ℝ) :
    Measurable fun w ↦ pgflRad K Rc αL αN n k g₁ g₂ g₃ g₄ β r αS w G0 := by
  have hpl := measurable_pathLoss K Rc αL αN
  have hterm : ∀ (p a b : ℝ), Measurable fun w ↦ p /
      (1 + β * r ^ αS * pathLoss K Rc αL αN w * a * b / (K * G0)) := fun _ _ _ ↦
    measurable_const.div (measurable_const.add
      ((((measurable_const.mul hpl).mul measurable_const).mul measurable_const).div_const _))
  exact (((measurable_const.sub (hterm _ _ _)).sub (hterm _ _ _)).sub
    (hterm _ _ _)).sub (hterm _ _ _)

private theorem piecewise_nonneg {lam K Rc : ℝ} (αL αN : ℝ) (n k : ℕ) {g₁ g₂ g₃ g₄ β r αS w G0 : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hg₃ : 0 ≤ g₃) (hg₄ : 0 ≤ g₄)
    (hβ : 0 ≤ β) (hr : 0 ≤ r) (hw : 0 < w) (hG0 : 0 ≤ G0) :
    0 ≤ piecewiseInterferenceIntegrand lam K Rc αL αN n k g₁ g₂ g₃ g₄ β r αS w G0 := by
  by_cases hlt : w < Rc
  · rw [piecewiseInterferenceIntegrand_eq_of_lt _ αL αN n k _ _ _ _ _ _ _ _ hK.ne' hw.le hlt]
    exact interferenceLaplaceIntegrand_nonneg n k hlam hg₁ hg₂ hg₃ hg₄ hβ hr hw.le hG0
  · rw [piecewiseInterferenceIntegrand_eq_of_le _ αL αN n k _ _ _ _ _ _ _ _
      hK.ne' hw.le (le_of_not_gt hlt)]
    exact interferenceLaplaceIntegrand_nonneg n k hlam hg₁ hg₂ hg₃ hg₄ hβ hr hw.le hG0

private theorem lintegral_expNeg_piecewise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {Rc αL αN αS r Ptx K G0 g₁ g₂ g₃ g₄ β : ℝ}
    (hr : 0 < r) (hαN : 2 < αN) (hPtx : 0 < Ptx) (hK : 0 < K) (hG0 : 0 < G0)
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hg₃ : 0 ≤ g₃) (hg₄ : 0 ≤ g₄) (hβ : 0 ≤ β) :
    ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (β * r ^ αS / (Ptx * K * G0)) *
        exteriorInterferenceENNReal Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω) r) : ℝ≥0∞) ∂P =
      ENNReal.ofReal (Real.exp (
        -(∫ w in Ioi r, piecewiseInterferenceIntegrand (rate : ℝ) K Rc αL αN n k
            g₁ g₂ g₃ g₄ β r αS w G0))) := by
  have : SigmaFinite (markedBSIntensity rate n k) := sigmaFinite_markedBSIntensity rate n k
  have : IsProbabilityMeasure rayleighFadingMeasure := isProbabilityMeasure_rayleighFadingMeasure
  have : IsProbabilityMeasure (interfGainMeasure n k) := isProbabilityMeasure_interfGainMeasure n k
  have : IsProbabilityMeasure (bsMarkMeasure n k) := isProbabilityMeasure_bsMarkMeasure n k
  set s : ℝ := β * r ^ αS / (Ptx * K * G0)
  have hs_nn : 0 ≤ s := by have : 0 ≤ r ^ αS := Real.rpow_nonneg hr.le αS; positivity
  let f : MarkedBSPoint → ℝ≥0∞ := {p : MarkedBSPoint | r < ‖p.1‖}.indicator
    (fun p ↦ ENNReal.ofReal (s * interfererPower Ptx K Rc αL αN g₁ g₂ g₃ g₄ p))
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp (measurable_const.mul
    (measurable_interfererPower Ptx K Rc αL αN g₁ g₂ g₃ g₄))).indicator
    (measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_fst))
  have hbase_m : Measurable fun p : MarkedBSPoint ↦ {p : MarkedBSPoint | r < ‖p.1‖}.indicator
      (fun p ↦ ENNReal.ofReal (interfererPower Ptx K Rc αL αN g₁ g₂ g₃ g₄ p)) p :=
    (ENNReal.measurable_ofReal.comp
      (measurable_interfererPower Ptx K Rc αL αN g₁ g₂ g₃ g₄)).indicator
      (measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_fst))
  have hmul_eq : ∀ ω, ENNReal.ofReal s *
      exteriorInterferenceENNReal Ptx K Rc αL αN g₁ g₂ g₃ g₄ (M ω) r = ∫⁻ p, f p ∂M ω := fun ω ↦ by
    rw [exteriorInterferenceENNReal_def, ← lintegral_const_mul (ENNReal.ofReal s) hbase_m]
    exact lintegral_congr fun p ↦ by
      by_cases hp : r < ‖p.1‖
      · simp [f, hp, ENNReal.ofReal_mul hs_nn]
      · simp [f, hp]
  simp_rw [hmul_eq]; rw [← Measure.laplaceFunctional_def, hM.laplaceFunctional_eq_expNeg hf]
  have hmeas1 : Measurable fun p : MarkedBSPoint ↦ 1 - (ENNReal.expNeg (f p) : ℝ≥0∞) :=
    measurable_const.sub
      (ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp hf))
  have hexp_eval : ∫⁻ p, (1 - (ENNReal.expNeg (f p) : ℝ≥0∞)) ∂markedBSIntensity rate n k =
      ENNReal.ofReal (∫ w in Ioi r, piecewiseInterferenceIntegrand (rate : ℝ) K Rc αL αN n k
        g₁ g₂ g₃ g₄ β r αS w G0) := by
    rw [markedBSIntensity_def, lintegral_prod _ hmeas1.aemeasurable]
    have hinner : ∀ x : R2, ∫⁻ m, (1 - (ENNReal.expNeg (f (x, m)) : ℝ≥0∞)) ∂bsMarkMeasure n k =
        {x : R2 | r < ‖x‖}.indicator
          (fun x ↦ ENNReal.ofReal (pgflRad K Rc αL αN n k g₁ g₂ g₃ g₄ β r αS ‖x‖ G0)) x :=
            fun x ↦ by
      rw [bsMarkMeasure_def, lintegral_prod_symm (fun m ↦ 1 - (ENNReal.expNeg (f (x, m)) : ℝ≥0∞))
        (hmeas1.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      by_cases hx : r < ‖x‖
      · rw [indicator_of_mem hx, interfGainMeasure_def, lintegral_antennaGainMeasure]
        have hpl_nn : 0 ≤ pathLoss K Rc αL αN ‖x‖ := (pathLoss_pos Rc αL αN hK (hr.trans hx)).le
        have hterm : ∀ st : AntennaGainState,
            ∫⁻ h, (1 - (ENNReal.expNeg (f (x, (h, st))) : ℝ≥0∞)) ∂rayleighFadingMeasure =
              ENNReal.ofReal (1 - 1 / (1 + β * r ^ αS * pathLoss K Rc αL αN ‖x‖ *
                st.gain g₁ g₂ g₃ g₄ / (K * G0))) := fun st ↦ by
          let c : ℝ := β * r ^ αS * pathLoss K Rc αL αN ‖x‖ * st.gain g₁ g₂ g₃ g₄ / (K * G0)
          have hc : 0 ≤ c := by
            have := Real.rpow_nonneg hr.le αS; have := st.gain_nonneg hg₁ hg₂ hg₃ hg₄; positivity
          have hfeq : ∀ h : ℝ, f (x, (h, st)) = ENNReal.ofReal (c * h) := fun h ↦ by
            simp only [f, indicator_of_mem (show (x, (h, st)) ∈ {p : MarkedBSPoint | r < ‖p.1‖}
              from hx), interfererPower_def]
            congr 1; dsimp [s, c]; field_simp [hPtx.ne', hK.ne', hG0.ne']
          simp_rw [hfeq]; exact lintegral_one_sub_expNeg_rayleighFading hc
        simp_rw [hterm]
        rw [Finset.sum_congr rfl fun st _ ↦
              (ENNReal.ofReal_mul (interfGainWeight_nonneg n k st)).symm,
          ← ENNReal.ofReal_sum_of_nonneg fun st _ ↦ mul_nonneg (interfGainWeight_nonneg n k st) (by
            have := Real.rpow_nonneg hr.le αS; have := st.gain_nonneg hg₁ hg₂ hg₃ hg₄
            have h1 : 0 ≤ β * r ^ αS * pathLoss K Rc αL αN ‖x‖ *
                st.gain g₁ g₂ g₃ g₄ / (K * G0) := by positivity
            exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith)))]
        congr 1; rw [sum_antennaGainState]
        simp only [interfGainWeight_mm, interfGainWeight_ms, interfGainWeight_sm,
          interfGainWeight_ss, AntennaGainState.gain_mm, AntennaGainState.gain_ms,
          AntennaGainState.gain_sm, AntennaGainState.gain_ss, pgflRad]
        have hring : ∀ (a b c d x1 x2 x3 x4 : ℝ), a + b + c + d = 1 →
            a * (1 - 1 / x1) + b * (1 - 1 / x2) + c * (1 - 1 / x3) + d * (1 - 1 / x4) =
              1 - a / x1 - b / x2 - c / x3 - d / x4 :=
          fun _ _ _ _ _ _ _ _ h ↦ by linear_combination h
        convert hring _ _ _ _ _ _ _ _ (sum_interfGainProb n k) using 2 <;> ring
      · rw [indicator_of_notMem hx]
        have h0 : ∀ s' h, 1 - (ENNReal.expNeg (f (x, (h, s'))) : ℝ≥0∞) = 0 := fun s' h ↦ by
          rw [show f (x, (h, s')) = 0 from indicator_of_notMem
            (show (x, (h, s')) ∉ {p : MarkedBSPoint | r < ‖p.1‖} from hx) _]; simp
        simp [h0]
    simp_rw [hinner]
    let g : ℝ → ℝ≥0∞ := (Ioi r).indicator fun w ↦
      ENNReal.ofReal (pgflRad K Rc αL αN n k g₁ g₂ g₃ g₄ β r αS w G0)
    have hg : Measurable g :=
      (ENNReal.measurable_ofReal.comp (measurable_pgflRad K Rc αL αN n k
        g₁ g₂ g₃ g₄ β r αS G0)).indicator measurableSet_Ioi
    have hm_rg : Measurable fun w : ℝ ↦ ENNReal.ofReal w * g w := ENNReal.measurable_ofReal.mul hg
    rw [show (fun x : R2 ↦ {x : R2 | r < ‖x‖}.indicator
          (fun x ↦ ENNReal.ofReal (pgflRad K Rc αL αN n k g₁ g₂ g₃ g₄ β r αS ‖x‖ G0)) x) =
          fun x ↦ g ‖x‖ by ext x; by_cases hx : r < ‖x‖ <;> simp [g, hx],
      lintegral_smul_measure, smul_eq_mul, lintegral_radial_fin_two hg,
      show (rate : ℝ≥0∞) = ENNReal.ofReal (rate : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
      ← mul_assoc, ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate), ← lintegral_const_mul _ hm_rg,
      ← lintegral_indicator measurableSet_Ioi,
      show (∫⁻ w, (Ioi (0 : ℝ)).indicator (fun w ↦
            ENNReal.ofReal ((rate : ℝ) * (2 * Real.pi)) * (ENNReal.ofReal w * g w)) w) =
          ∫⁻ w in Ioi r, ENNReal.ofReal (piecewiseInterferenceIntegrand (rate : ℝ) K Rc αL αN n k
            g₁ g₂ g₃ g₄ β r αS w G0) from by
        rw [← lintegral_indicator measurableSet_Ioi]
        exact lintegral_congr fun w ↦ by
          by_cases hw : r < w
          · have hw0 : 0 < w := hr.trans hw
            simp only [indicator_of_mem (show w ∈ Ioi (0 : ℝ) from hw0),
              indicator_of_mem (show w ∈ Ioi r from hw), g]
            rw [← ENNReal.ofReal_mul hw0.le, ← ENNReal.ofReal_mul (by positivity),
              piecewiseInterferenceIntegrand_def, pgflRad]; congr 1; ring
          · simp [g, hw]]
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_piecewise_Ioi Rc αL αN n k αS (NNReal.coe_nonneg rate) hK
        hg₁ hg₂ hg₃ hg₄ hβ hr hαN hG0)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hw ↦
        piecewise_nonneg αL αN n k (NNReal.coe_nonneg rate) hK hg₁ hg₂ hg₃ hg₄
          hβ hr.le (hr.trans (mem_Ioi.mp hw)) hG0.le)).symm
  rw [hexp_eval]
  exact expNeg_ofReal_eq (setIntegral_nonneg measurableSet_Ioi fun _ hw ↦
    piecewise_nonneg αL αN n k (NNReal.coe_nonneg rate) hK hg₁ hg₂ hg₃ hg₄
      hβ hr.le (hr.trans (mem_Ioi.mp hw)) hG0.le)

/-- **PGFL / Laplace functional of exterior interference inside the LOS ball ($0 < r < R_c$)**
(Appendix A, Equation 28). -/
theorem lintegral_expNeg_exteriorInterference_of_lt_Rc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {Rc alphaL alphaN r Ptx K G0 gMainBS gSideBS gMainMT gSideMT beta : ℝ}
    (hr : 0 < r) (hrRc : r < Rc) (halphaN : 2 < alphaN)
    (hPtx : 0 < Ptx) (hK : 0 < K) (hG0 : 0 < G0)
    (hgMainBS : 0 ≤ gMainBS) (hgSideBS : 0 ≤ gSideBS)
    (hgMainMT : 0 ≤ gMainMT) (hgSideMT : 0 ≤ gSideMT) (hbeta : 0 ≤ beta) :
    ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (beta * r ^ alphaL / (Ptx * K * G0)) *
        exteriorInterferenceENNReal Ptx K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT
          (M ω) r) : ℝ≥0∞) ∂P =
      ENNReal.ofReal (Real.exp (
        -(∫ w in Ioc r Rc, interferenceLaplaceIntegrand (rate : ℝ) n k
            gMainBS gSideBS gMainMT gSideMT beta r alphaL alphaL w G0) -
        (∫ w in Ioi Rc, interferenceLaplaceIntegrand (rate : ℝ) n k
            gMainBS gSideBS gMainMT gSideMT beta r alphaL alphaN w G0))) := by
  rw [lintegral_expNeg_piecewise hM hr halphaN hPtx hK hG0
        hgMainBS hgSideBS hgMainMT hgSideMT hbeta,
    integral_piecewiseInterferenceIntegrand_Ioi_of_le (rate : ℝ) alphaL alphaN n k
      gMainBS gSideBS gMainMT gSideMT beta alphaL G0 hK.ne' hr.le hrRc.le
      (integrableOn_piecewise_Ioi Rc alphaL alphaN n k alphaL (NNReal.coe_nonneg rate) hK
        hgMainBS hgSideBS hgMainMT hgSideMT hbeta hr halphaN hG0),
    neg_add, sub_eq_add_neg]

/-- **PGFL / Laplace functional of exterior interference outside the LOS ball ($R_c \le r$)**
(Appendix A, Equation 28). -/
theorem lintegral_expNeg_exteriorInterference_of_ge_Rc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedBSPoint} {rate : ℝ≥0} {n k : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (markedBSIntensity rate n k))
    {Rc alphaL alphaN r Ptx K G0 gMainBS gSideBS gMainMT gSideMT beta : ℝ}
    (hr : 0 < r) (hrRc : Rc ≤ r) (halphaN : 2 < alphaN)
    (hPtx : 0 < Ptx) (hK : 0 < K) (hG0 : 0 < G0)
    (hgMainBS : 0 ≤ gMainBS) (hgSideBS : 0 ≤ gSideBS)
    (hgMainMT : 0 ≤ gMainMT) (hgSideMT : 0 ≤ gSideMT) (hbeta : 0 ≤ beta) :
    ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (beta * r ^ alphaN / (Ptx * K * G0)) *
        exteriorInterferenceENNReal Ptx K Rc alphaL alphaN gMainBS gSideBS gMainMT gSideMT
          (M ω) r) : ℝ≥0∞) ∂P =
      ENNReal.ofReal (Real.exp (
        -(∫ w in Ioi r, interferenceLaplaceIntegrand (rate : ℝ) n k
            gMainBS gSideBS gMainMT gSideMT beta r alphaN alphaN w G0))) := by
  rw [lintegral_expNeg_piecewise hM hr halphaN hPtx hK hG0
        hgMainBS hgSideBS hgMainMT hgSideMT hbeta,
    integral_piecewiseInterferenceIntegrand_Ioi_of_ge (rate : ℝ) alphaL alphaN n k
      gMainBS gSideBS gMainMT gSideMT beta alphaN G0 hK.ne' hr.le hrRc]

end Papers.arxiv_2012_03181
end
