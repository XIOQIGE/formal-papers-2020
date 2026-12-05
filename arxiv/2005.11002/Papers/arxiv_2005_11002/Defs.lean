module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mutaz Melhem, Christiana Chamon, Shahriar
   Ferdous, Laszlo B. Kish, "AC Loop Current Attacks Against The KLJN Secure Key Exchange
   Scheme", arXiv:2005.11002, https://arxiv.org/abs/2005.11002, DOI:
   https://doi.org/10.1142/S0219477521500504. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for AC Loop Current Attacks Against the KLJN Scheme

Core mathematical carriers and circuit quantities for the Kirchhoff-Law-Johnson-Noise (KLJN)
secure key exchange scheme compromised by a periodic AC voltage source at Alice's terminal,
following Melhem, Chamon, Ferdous, and Kish (`arXiv:2005.11002`, Sections 1.1, 2, 3.1, 3.2, and 4).

## Main definitions

- `Papers.arxiv_2005_11002.ResistorChoice`: choice between low (`R_L`) and high (`R_H`)
  resistors.
- `Papers.arxiv_2005_11002.ResistorPair`: Alice–Bob resistor configuration (`LL`, `LH`, `HL`,
  `HH`), together with `ResistorPair.IsSecure` (`alice ≠ bob`) and `ResistorPair.keyBit`.
- `Papers.arxiv_2005_11002.KLJNParams`: physical circuit parameters (`rL`, `rH`, Boltzmann
  constant `kB`, effective noise temperature `tEff`, and noise bandwidth `bandwidth`), all
  strictly positive.
- `Papers.arxiv_2005_11002.KLJNParams.voltagePSD`, `currentPSD`: Johnson–Nyquist wire voltage and
  current power spectral densities (Equations (1) and (2)).
- `Papers.arxiv_2005_11002.KLJNParams.wireNoiseVar`, `wireNoiseRMS`: band-limited wire noise
  variance and effective (RMS) noise voltage `U_eff`.
- `Papers.arxiv_2005_11002.KLJNParams.acDivider`, `wireACVoltage`, `wireNoiseVoltage`,
  `wireTotalVoltage`: wire voltage decomposition under an AC source at Alice's end (Eqs. (3)–(5)).
- `Papers.arxiv_2005_11002.KLJNParams.wireSampleMeasure`: exact product Gaussian law of `N`
  independent wire voltage samples during a bit exchange period.
- `Papers.arxiv_2005_11002.EveGuess`: eavesdropper decision outcome (`lh`, `hl`, or
  `undetermined`).
- `Papers.arxiv_2005_11002.paperSimParams`: concrete simulation parameters from Section 4
  (`R_L = 1 kΩ`, `R_H = 10 kΩ`, `f_B = 100 kHz`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2005_11002

/-- Choice of resistor value from the identical pair `{R_L, R_H}` available to Alice and Bob. -/
inductive ResistorChoice : Type
  | low
  | high
  deriving DecidableEq, Repr

instance : Fintype ResistorChoice where
  elems := {.low, .high}
  complete x := by cases x <;> simp

/-- A resistor configuration `(R_A, R_B)` selected by Alice and Bob in a single bit exchange period.
-/
@[ext]
structure ResistorPair : Type where
  /-- Resistor chosen by Alice. -/
  alice : ResistorChoice
  /-- Resistor chosen by Bob. -/
  bob : ResistorChoice
  deriving DecidableEq, Repr

namespace ResistorPair

/-- Both Alice and Bob connect `R_L` (non-secure `LL` state). -/
@[expose] def LL : ResistorPair := ⟨.low, .low⟩

/-- Alice connects `R_L` and Bob connects `R_H` (secure `LH` state, key bit `0`). -/
@[expose] def LH : ResistorPair := ⟨.low, .high⟩

/-- Alice connects `R_H` and Bob connects `R_L` (secure `HL` state, key bit `1`). -/
@[expose] def HL : ResistorPair := ⟨.high, .low⟩

/-- Both Alice and Bob connect `R_H` (non-secure `HH` state). -/
@[expose] def HH : ResistorPair := ⟨.high, .high⟩

/-- Swapping Alice's and Bob's resistor choices. -/
@[expose] def swap (cfg : ResistorPair) : ResistorPair := ⟨cfg.bob, cfg.alice⟩

/-- A resistor configuration is secure when Alice and Bob connect distinct resistances (`LH` or
`HL`). -/
def IsSecure (cfg : ResistorPair) : Prop := cfg.alice ≠ cfg.bob

/-- Decidable instance for `IsSecure`. -/
instance instDecidablePredIsSecure : DecidablePred IsSecure :=
  fun cfg ↦ inferInstanceAs (Decidable (cfg.alice ≠ cfg.bob))

/-- Publicly agreed key-bit interpretation on secure states: `LH` maps to `false` (bit `0`) and
`HL` maps to `true` (bit `1`). -/
def keyBit (cfg : ResistorPair) : Option Bool :=
  match cfg.alice, cfg.bob with
  | .low, .high => some false
  | .high, .low => some true
  | _, _ => none

instance : Fintype ResistorPair where
  elems := {LL, LH, HL, HH}
  complete cfg := by
    rcases cfg with ⟨a, b⟩
    cases a <;> cases b <;> simp [LL, LH, HL, HH]

/-- There are four possible Alice–Bob resistor combinations (`LL`, `LH`, `HL`, `HH`). -/
lemma card_resistorPair : Fintype.card ResistorPair = 4 := by decide

/-- Exactly two of the four resistor configurations (`LH` and `HL`) are secure. -/
lemma card_filter_isSecure : (Finset.univ.filter ResistorPair.IsSecure).card = 2 := by decide

/-- Equivalence of `IsSecure` with distinct Alice and Bob resistor choices. -/
lemma isSecure_eq_ne (cfg : ResistorPair) : cfg.IsSecure ↔ cfg.alice ≠ cfg.bob := Iff.rfl

/-- A resistor pair is secure if and only if it is `LH` or `HL`. -/
lemma isSecure_iff (cfg : ResistorPair) : cfg.IsSecure ↔ cfg = LH ∨ cfg = HL := by
  rcases cfg with ⟨a, b⟩
  cases a <;> cases b <;> simp [IsSecure, LH, HL]

@[simp] lemma isSecure_LH : LH.IsSecure := by decide

@[simp] lemma isSecure_HL : HL.IsSecure := by decide

@[simp] lemma not_isSecure_LL : ¬ LL.IsSecure := by decide

@[simp] lemma not_isSecure_HH : ¬ HH.IsSecure := by decide

@[simp] lemma swap_LH : LH.swap = HL := rfl

@[simp] lemma swap_HL : HL.swap = LH := rfl

@[simp] lemma swap_LL : LL.swap = LL := rfl

@[simp] lemma swap_HH : HH.swap = HH := rfl

@[simp] lemma swap_swap (cfg : ResistorPair) : cfg.swap.swap = cfg := rfl

@[simp] lemma keyBit_LH : LH.keyBit = some false := by unfold keyBit; rfl

@[simp] lemma keyBit_HL : HL.keyBit = some true := by unfold keyBit; rfl

@[simp] lemma keyBit_LL : LL.keyBit = none := by unfold keyBit; rfl

@[simp] lemma keyBit_HH : HH.keyBit = none := by unfold keyBit; rfl

end ResistorPair

/-- Eavesdropper's decision outcome in a bit exchange period (Equations (8)–(10) and (14)–(15)). -/
inductive EveGuess : Type
  | lh
  | hl
  | undetermined
  deriving DecidableEq, Repr

namespace EveGuess

/-- The target eavesdropper decision corresponding to a secure resistor configuration. -/
def ofSecure : ResistorPair → EveGuess
  | ⟨.low, .high⟩ => .lh
  | ⟨.high, .low⟩ => .hl
  | _ => .undetermined

@[simp] lemma ofSecure_LH : ofSecure .LH = .lh := by unfold ofSecure; rfl

@[simp] lemma ofSecure_HL : ofSecure .HL = .hl := by unfold ofSecure; rfl

end EveGuess

/-- Physical parameters of a KLJN key exchange loop: resistor pair `(R_L, R_H)`, Boltzmann's
constant `k`, effective noise temperature `T_eff`, and noise bandwidth `f_B`. Note that `rL < rH`
is kept as an explicit theorem hypothesis where needed so both the intended physical ordering
(`R_L < R_H`, Figure 3 and Section 4) and the literal Section 1.1 text (`R_L > R_H`) can be
analyzed on the same carrier. -/
@[ext]
structure KLJNParams : Type where
  /-- Low resistance value `R_L` (in Ohms). -/
  rL : ℝ
  /-- High resistance value `R_H` (in Ohms). -/
  rH : ℝ
  /-- Boltzmann's constant `k` (in J/K). -/
  kB : ℝ
  /-- Effective noise temperature `T_eff` (in K). -/
  tEff : ℝ
  /-- Noise bandwidth `f_B` (in Hz). -/
  bandwidth : ℝ
  /-- Positivity of `R_L`. -/
  hrL : 0 < rL
  /-- Positivity of `R_H`. -/
  hrH : 0 < rH
  /-- Positivity of Boltzmann's constant `k`. -/
  hkB : 0 < kB
  /-- Positivity of effective temperature `T_eff`. -/
  htEff : 0 < tEff
  /-- Positivity of noise bandwidth `f_B`. -/
  hB : 0 < bandwidth

namespace KLJNParams

/-- Return the parameters with effective noise temperature replaced by `T > 0`. -/
def withTemp (p : KLJNParams) (T : ℝ) (hT : 0 < T) : KLJNParams :=
  { p with tEff := T, htEff := hT }

@[simp] lemma withTemp_rL (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).rL = p.rL := by unfold withTemp; rfl

@[simp] lemma withTemp_rH (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).rH = p.rH := by unfold withTemp; rfl

@[simp] lemma withTemp_kB (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).kB = p.kB := by unfold withTemp; rfl

@[simp] lemma withTemp_tEff (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).tEff = T := by unfold withTemp; rfl

@[simp] lemma withTemp_bandwidth (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).bandwidth = p.bandwidth := by unfold withTemp; rfl

/-- Resistance value selected by a single party. -/
def resistorVal (p : KLJNParams) : ResistorChoice → ℝ
  | .low => p.rL
  | .high => p.rH

/-- Alice's connected resistance `R_A`. -/
def rA (p : KLJNParams) (cfg : ResistorPair) : ℝ := p.resistorVal cfg.alice

/-- Bob's connected resistance `R_B`. -/
def rB (p : KLJNParams) (cfg : ResistorPair) : ℝ := p.resistorVal cfg.bob

/-- Projection equation for Alice's connected resistance. -/
lemma rA_eq (p : KLJNParams) (cfg : ResistorPair) : p.rA cfg = p.resistorVal cfg.alice := by
  unfold rA; rfl

/-- Projection equation for Bob's connected resistance. -/
lemma rB_eq (p : KLJNParams) (cfg : ResistorPair) : p.rB cfg = p.resistorVal cfg.bob := by
  unfold rB; rfl

@[simp] lemma resistorVal_low (p : KLJNParams) : p.resistorVal .low = p.rL := by
  unfold resistorVal; rfl

@[simp] lemma resistorVal_high (p : KLJNParams) : p.resistorVal .high = p.rH := by
  unfold resistorVal; rfl

@[simp] lemma withTemp_resistorVal (p : KLJNParams) (T : ℝ) (hT : 0 < T) (c : ResistorChoice) :
    (p.withTemp T hT).resistorVal c = p.resistorVal c := by
  cases c <;> simp

@[simp] lemma withTemp_rA (p : KLJNParams) (T : ℝ) (hT : 0 < T) (cfg : ResistorPair) :
    (p.withTemp T hT).rA cfg = p.rA cfg := by
  unfold rA; exact withTemp_resistorVal p T hT cfg.alice

@[simp] lemma withTemp_rB (p : KLJNParams) (T : ℝ) (hT : 0 < T) (cfg : ResistorPair) :
    (p.withTemp T hT).rB cfg = p.rB cfg := by
  unfold rB; exact withTemp_resistorVal p T hT cfg.bob

@[simp] lemma rA_LL (p : KLJNParams) : p.rA .LL = p.rL := by unfold rA; exact p.resistorVal_low

@[simp] lemma rB_LL (p : KLJNParams) : p.rB .LL = p.rL := by unfold rB; exact p.resistorVal_low

@[simp] lemma rA_LH (p : KLJNParams) : p.rA .LH = p.rL := by unfold rA; exact p.resistorVal_low

@[simp] lemma rB_LH (p : KLJNParams) : p.rB .LH = p.rH := by unfold rB; exact p.resistorVal_high

@[simp] lemma rA_HL (p : KLJNParams) : p.rA .HL = p.rH := by unfold rA; exact p.resistorVal_high

@[simp] lemma rB_HL (p : KLJNParams) : p.rB .HL = p.rL := by unfold rB; exact p.resistorVal_low

@[simp] lemma rA_HH (p : KLJNParams) : p.rA .HH = p.rH := by unfold rA; exact p.resistorVal_high

@[simp] lemma rB_HH (p : KLJNParams) : p.rB .HH = p.rH := by unfold rB; exact p.resistorVal_high

@[simp] lemma rA_swap (p : KLJNParams) (cfg : ResistorPair) : p.rA cfg.swap = p.rB cfg := by
  unfold rA rB; rfl

@[simp] lemma rB_swap (p : KLJNParams) (cfg : ResistorPair) : p.rB cfg.swap = p.rA cfg := by
  unfold rA rB; rfl

lemma rA_pos (p : KLJNParams) (cfg : ResistorPair) : 0 < p.rA cfg := by
  unfold rA
  cases cfg.alice with
  | low => simpa using p.hrL
  | high => simpa using p.hrH

lemma rB_pos (p : KLJNParams) (cfg : ResistorPair) : 0 < p.rB cfg := by
  unfold rB
  cases cfg.bob with
  | low => simpa using p.hrL
  | high => simpa using p.hrH

lemma rA_add_rB_pos (p : KLJNParams) (cfg : ResistorPair) : 0 < p.rA cfg + p.rB cfg :=
  add_pos (p.rA_pos cfg) (p.rB_pos cfg)

lemma rA_add_rB_ne_zero (p : KLJNParams) (cfg : ResistorPair) : p.rA cfg + p.rB cfg ≠ 0 :=
  (p.rA_add_rB_pos cfg).ne'

/-- One-sided Johnson–Nyquist noise voltage PSD `4 k T_eff R` of a single resistor `R`. -/
def generatorNoisePSD (p : KLJNParams) (R : ℝ) : ℝ := 4 * p.kB * p.tEff * R

/-- Unscaled generator PSD `k T_eff R` written in Section 1.1 (omitting the factor of `4`). -/
def generatorNoisePSDUnscaled (p : KLJNParams) (R : ℝ) : ℝ := p.kB * p.tEff * R

/-- Wire noise voltage power spectral density `S_{u,w}(f) = 4 k T_eff R_A R_B / (R_A + R_B)`
(Equation (1)). -/
def voltagePSD (p : KLJNParams) (cfg : ResistorPair) : ℝ :=
  4 * p.kB * p.tEff * (p.rA cfg * p.rB cfg) / (p.rA cfg + p.rB cfg)

/-- Wire noise current power spectral density `S_{i,w}(f) = 4 k T_eff / (R_A + R_B)`
(Equation (2)). -/
def currentPSD (p : KLJNParams) (cfg : ResistorPair) : ℝ :=
  4 * p.kB * p.tEff / (p.rA cfg + p.rB cfg)

/-- Band-limited wire noise voltage variance `σ_u² = S_{u,w} · f_B`. -/
def wireNoiseVar (p : KLJNParams) (cfg : ResistorPair) : ℝ :=
  p.voltagePSD cfg * p.bandwidth

/-- Band-limited wire noise voltage variance as an `ℝ≥0` for `ProbabilityTheory.gaussianReal`. -/
def wireNoiseVarNN (p : KLJNParams) (cfg : ResistorPair) : ℝ≥0 :=
  ⟨p.wireNoiseVar cfg, by
    unfold wireNoiseVar voltagePSD
    have hA := p.rA_pos cfg
    have hB := p.rB_pos cfg
    have hk := p.hkB
    have hT := p.htEff
    have hf := p.hB
    positivity⟩

/-- Effective (RMS) wire noise voltage `U_eff = √(S_{u,w} · f_B)` (Sections 4.2 and 4.3). -/
def wireNoiseRMS (p : KLJNParams) (cfg : ResistorPair) : ℝ :=
  Real.sqrt (p.wireNoiseVar cfg)

/-- Band-limited wire noise current variance `σ_i² = S_{i,w} · f_B`. -/
def wireCurrentVar (p : KLJNParams) (cfg : ResistorPair) : ℝ :=
  p.currentPSD cfg * p.bandwidth

/-- Band-limited wire noise current variance as an `ℝ≥0`. -/
def wireCurrentVarNN (p : KLJNParams) (cfg : ResistorPair) : ℝ≥0 :=
  ⟨p.wireCurrentVar cfg, by
    unfold wireCurrentVar currentPSD
    have hsum := p.rA_add_rB_pos cfg
    have hk := p.hkB
    have hT := p.htEff
    have hf := p.hB
    positivity⟩

/-- Band-limited thermal noise variance `4 k T_eff f_B R_A` of Alice's voltage generator. -/
def aliceNoiseVar (p : KLJNParams) (cfg : ResistorPair) : ℝ :=
  p.generatorNoisePSD (p.rA cfg) * p.bandwidth

/-- Band-limited thermal noise variance of Alice's generator as an `ℝ≥0`. -/
def aliceNoiseVarNN (p : KLJNParams) (cfg : ResistorPair) : ℝ≥0 :=
  ⟨p.aliceNoiseVar cfg, by
    unfold aliceNoiseVar generatorNoisePSD
    have hA := p.rA_pos cfg
    have hk := p.hkB
    have hT := p.htEff
    have hf := p.hB
    positivity⟩

/-- Band-limited thermal noise variance `4 k T_eff f_B R_B` of Bob's voltage generator. -/
def bobNoiseVar (p : KLJNParams) (cfg : ResistorPair) : ℝ :=
  p.generatorNoisePSD (p.rB cfg) * p.bandwidth

/-- Band-limited thermal noise variance of Bob's generator as an `ℝ≥0`. -/
def bobNoiseVarNN (p : KLJNParams) (cfg : ResistorPair) : ℝ≥0 :=
  ⟨p.bobNoiseVar cfg, by
    unfold bobNoiseVar generatorNoisePSD
    have hB := p.rB_pos cfg
    have hk := p.hkB
    have hT := p.htEff
    have hf := p.hB
    positivity⟩

/-- Voltage divider coefficient `R_B / (R_A + R_B)` multiplying Alice's parasitic AC source on the
wire (Equation (4)). -/
def acDivider (p : KLJNParams) (cfg : ResistorPair) : ℝ :=
  p.rB cfg / (p.rA cfg + p.rB cfg)

/-- Symmetric resistor contrast factor `κ = (R_H - R_L) / (2 (R_L + R_H))`, governing the margin
between `LH` and `HL` in both the low-frequency and high-frequency attacks. -/
def resistorContrast (p : KLJNParams) : ℝ :=
  (p.rH - p.rL) / (2 * (p.rL + p.rH))

/-- Periodic AC component of the wire voltage `U_AC(t) = R_B U_AAC(t) / (R_A + R_B)`
(Equation (4)). -/
def wireACVoltage (p : KLJNParams) (cfg : ResistorPair) (uAAC : ℝ) : ℝ :=
  p.acDivider cfg * uAAC

/-- Stochastic Johnson-noise component of the wire voltage
`U_n(t) = (R_A U_Bn(t) + R_B U_An(t)) / (R_A + R_B)` (Equation (5)). -/
def wireNoiseVoltage (p : KLJNParams) (cfg : ResistorPair) (uAn uBn : ℝ) : ℝ :=
  (p.rA cfg * uBn + p.rB cfg * uAn) / (p.rA cfg + p.rB cfg)

/-- Total wire voltage `U(t) = U_AC(t) + U_n(t)` (Equation (3)). -/
def wireTotalVoltage (p : KLJNParams) (cfg : ResistorPair) (uAAC uAn uBn : ℝ) : ℝ :=
  p.wireACVoltage cfg uAAC + p.wireNoiseVoltage cfg uAn uBn

/-- Periodic AC component of the loop current `I_AC(t) = U_AAC(t) / (R_A + R_B)`. -/
def wireACCurrent (p : KLJNParams) (cfg : ResistorPair) (uAAC : ℝ) : ℝ :=
  uAAC / (p.rA cfg + p.rB cfg)

/-- Stochastic noise component of the loop current `I_n(t) = (U_An(t) - U_Bn(t)) / (R_A + R_B)`. -/
def wireNoiseCurrent (p : KLJNParams) (cfg : ResistorPair) (uAn uBn : ℝ) : ℝ :=
  (uAn - uBn) / (p.rA cfg + p.rB cfg)

/-- Total loop current `I(t) = I_AC(t) + I_n(t)`. -/
def wireTotalCurrent (p : KLJNParams) (cfg : ResistorPair) (uAAC uAn uBn : ℝ) : ℝ :=
  p.wireACCurrent cfg uAAC + p.wireNoiseCurrent cfg uAn uBn

/-- Exact product Gaussian probability measure on `Fin N → ℝ` for `N` independent wire voltage
samples during a bit exchange period with deterministic AC samples `uAAC : Fin N → ℝ` and
band-limited Johnson noise variance `wireNoiseVar p cfg`. -/
def wireSampleMeasure (p : KLJNParams) (cfg : ResistorPair) {N : ℕ}
    (uAAC : Fin N → ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun k ↦ gaussianReal (p.wireACVoltage cfg (uAAC k)) (p.wireNoiseVarNN cfg)

instance instIsProbabilityMeasureWireSampleMeasure (p : KLJNParams) (cfg : ResistorPair) {N : ℕ}
    (uAAC : Fin N → ℝ) : IsProbabilityMeasure (p.wireSampleMeasure cfg uAAC) := by
  unfold wireSampleMeasure
  infer_instance

/-- Formula for the wire voltage PSD (Equation (1)). -/
lemma voltagePSD_eq (p : KLJNParams) (cfg : ResistorPair) :
    p.voltagePSD cfg = 4 * p.kB * p.tEff * (p.rA cfg * p.rB cfg) / (p.rA cfg + p.rB cfg) := by
  unfold voltagePSD; rfl

/-- Formula for the wire current PSD (Equation (2)). -/
lemma currentPSD_eq (p : KLJNParams) (cfg : ResistorPair) :
    p.currentPSD cfg = 4 * p.kB * p.tEff / (p.rA cfg + p.rB cfg) := by
  unfold currentPSD; rfl

/-- Formula for the band-limited wire noise voltage variance. -/
lemma wireNoiseVar_eq (p : KLJNParams) (cfg : ResistorPair) :
    p.wireNoiseVar cfg = p.voltagePSD cfg * p.bandwidth := by
  unfold wireNoiseVar; rfl

/-- Formula for the effective (RMS) wire noise voltage `U_eff`. -/
lemma wireNoiseRMS_eq (p : KLJNParams) (cfg : ResistorPair) :
    p.wireNoiseRMS cfg = Real.sqrt (p.wireNoiseVar cfg) := by
  unfold wireNoiseRMS; rfl

/-- Formula for the band-limited wire noise current variance. -/
lemma wireCurrentVar_eq (p : KLJNParams) (cfg : ResistorPair) :
    p.wireCurrentVar cfg = p.currentPSD cfg * p.bandwidth := by
  unfold wireCurrentVar; rfl

/-- Formula for the one-sided Johnson–Nyquist generator PSD. -/
lemma generatorNoisePSD_eq (p : KLJNParams) (R : ℝ) :
    p.generatorNoisePSD R = 4 * p.kB * p.tEff * R := by
  unfold generatorNoisePSD; rfl

/-- Formula for the unscaled generator PSD from Section 1.1. -/
lemma generatorNoisePSDUnscaled_eq (p : KLJNParams) (R : ℝ) :
    p.generatorNoisePSDUnscaled R = p.kB * p.tEff * R := by
  unfold generatorNoisePSDUnscaled; rfl

/-- Formula for Alice's band-limited noise variance. -/
lemma aliceNoiseVar_eq (p : KLJNParams) (cfg : ResistorPair) :
    p.aliceNoiseVar cfg = p.generatorNoisePSD (p.rA cfg) * p.bandwidth := by
  unfold aliceNoiseVar; rfl

/-- Formula for Bob's band-limited noise variance. -/
lemma bobNoiseVar_eq (p : KLJNParams) (cfg : ResistorPair) :
    p.bobNoiseVar cfg = p.generatorNoisePSD (p.rB cfg) * p.bandwidth := by
  unfold bobNoiseVar; rfl

/-- Formula for the voltage divider coefficient. -/
lemma acDivider_eq (p : KLJNParams) (cfg : ResistorPair) :
    p.acDivider cfg = p.rB cfg / (p.rA cfg + p.rB cfg) := by
  unfold acDivider; rfl

/-- Formula for the symmetric resistor contrast `κ`. -/
lemma resistorContrast_eq (p : KLJNParams) :
    p.resistorContrast = (p.rH - p.rL) / (2 * (p.rL + p.rH)) := by
  unfold resistorContrast; rfl

/-- Formula for the wire AC voltage (Equation (4)). -/
lemma wireACVoltage_eq (p : KLJNParams) (cfg : ResistorPair) (uAAC : ℝ) :
    p.wireACVoltage cfg uAAC = p.acDivider cfg * uAAC := by
  unfold wireACVoltage; rfl

/-- Expanded voltage-divider formula for `wireACVoltage` (Equation (4)). -/
lemma wireACVoltage_eq_div (p : KLJNParams) (cfg : ResistorPair) (uAAC : ℝ) :
    p.wireACVoltage cfg uAAC = p.rB cfg * uAAC / (p.rA cfg + p.rB cfg) := by
  rw [wireACVoltage_eq, acDivider_eq, div_mul_eq_mul_div]

/-- Formula for the wire Johnson-noise voltage (Equation (5)). -/
lemma wireNoiseVoltage_eq (p : KLJNParams) (cfg : ResistorPair) (uAn uBn : ℝ) :
    p.wireNoiseVoltage cfg uAn uBn =
      (p.rA cfg * uBn + p.rB cfg * uAn) / (p.rA cfg + p.rB cfg) := by
  unfold wireNoiseVoltage; rfl

/-- Formula for the total wire voltage (Equation (3)). -/
lemma wireTotalVoltage_eq (p : KLJNParams) (cfg : ResistorPair) (uAAC uAn uBn : ℝ) :
    p.wireTotalVoltage cfg uAAC uAn uBn =
      p.wireACVoltage cfg uAAC + p.wireNoiseVoltage cfg uAn uBn := by
  unfold wireTotalVoltage; rfl

/-- Formula for the wire AC current. -/
lemma wireACCurrent_eq (p : KLJNParams) (cfg : ResistorPair) (uAAC : ℝ) :
    p.wireACCurrent cfg uAAC = uAAC / (p.rA cfg + p.rB cfg) := by
  unfold wireACCurrent; rfl

/-- Formula for the wire noise current. -/
lemma wireNoiseCurrent_eq (p : KLJNParams) (cfg : ResistorPair) (uAn uBn : ℝ) :
    p.wireNoiseCurrent cfg uAn uBn = (uAn - uBn) / (p.rA cfg + p.rB cfg) := by
  unfold wireNoiseCurrent; rfl

/-- Formula for the total loop current. -/
lemma wireTotalCurrent_eq (p : KLJNParams) (cfg : ResistorPair) (uAAC uAn uBn : ℝ) :
    p.wireTotalCurrent cfg uAAC uAn uBn =
      p.wireACCurrent cfg uAAC + p.wireNoiseCurrent cfg uAn uBn := by
  unfold wireTotalCurrent; rfl

/-- Product-measure formula for `wireSampleMeasure`. -/
lemma wireSampleMeasure_eq (p : KLJNParams) (cfg : ResistorPair) {N : ℕ} (uAAC : Fin N → ℝ) :
    p.wireSampleMeasure cfg uAAC =
      Measure.pi fun k ↦ gaussianReal (p.wireACVoltage cfg (uAAC k)) (p.wireNoiseVarNN cfg) := by
  unfold wireSampleMeasure; rfl

lemma voltagePSD_pos (p : KLJNParams) (cfg : ResistorPair) : 0 < p.voltagePSD cfg := by
  unfold voltagePSD
  have hA := p.rA_pos cfg
  have hB := p.rB_pos cfg
  have hk := p.hkB
  have hT := p.htEff
  positivity

lemma currentPSD_pos (p : KLJNParams) (cfg : ResistorPair) : 0 < p.currentPSD cfg := by
  unfold currentPSD
  have hsum := p.rA_add_rB_pos cfg
  have hk := p.hkB
  have hT := p.htEff
  positivity

lemma wireNoiseVar_pos (p : KLJNParams) (cfg : ResistorPair) : 0 < p.wireNoiseVar cfg :=
  mul_pos (p.voltagePSD_pos cfg) p.hB

@[simp] lemma wireNoiseVarNN_coe (p : KLJNParams) (cfg : ResistorPair) :
    (p.wireNoiseVarNN cfg : ℝ) = p.wireNoiseVar cfg := by
  unfold wireNoiseVarNN; rfl

@[simp] lemma wireCurrentVarNN_coe (p : KLJNParams) (cfg : ResistorPair) :
    (p.wireCurrentVarNN cfg : ℝ) = p.wireCurrentVar cfg := by
  unfold wireCurrentVarNN; rfl

@[simp] lemma aliceNoiseVarNN_coe (p : KLJNParams) (cfg : ResistorPair) :
    (p.aliceNoiseVarNN cfg : ℝ) = p.aliceNoiseVar cfg := by
  unfold aliceNoiseVarNN; rfl

@[simp] lemma bobNoiseVarNN_coe (p : KLJNParams) (cfg : ResistorPair) :
    (p.bobNoiseVarNN cfg : ℝ) = p.bobNoiseVar cfg := by
  unfold bobNoiseVarNN; rfl

lemma wireNoiseVarNN_ne_zero (p : KLJNParams) (cfg : ResistorPair) :
    p.wireNoiseVarNN cfg ≠ 0 := by
  intro h
  have h0 : p.wireNoiseVar cfg = 0 := by
    have := congrArg NNReal.toReal h
    simpa using this
  linarith [p.wireNoiseVar_pos cfg]

lemma wireNoiseRMS_pos (p : KLJNParams) (cfg : ResistorPair) : 0 < p.wireNoiseRMS cfg :=
  Real.sqrt_pos.mpr (p.wireNoiseVar_pos cfg)

lemma wireNoiseRMS_sq (p : KLJNParams) (cfg : ResistorPair) :
    (p.wireNoiseRMS cfg) ^ 2 = p.wireNoiseVar cfg :=
  Real.sq_sqrt (p.wireNoiseVar_pos cfg).le

lemma wireCurrentVar_pos (p : KLJNParams) (cfg : ResistorPair) : 0 < p.wireCurrentVar cfg :=
  mul_pos (p.currentPSD_pos cfg) p.hB

lemma wireCurrentVarNN_ne_zero (p : KLJNParams) (cfg : ResistorPair) :
    p.wireCurrentVarNN cfg ≠ 0 := by
  intro h
  have h0 : p.wireCurrentVar cfg = 0 := by
    have := congrArg NNReal.toReal h
    simpa using this
  linarith [p.wireCurrentVar_pos cfg]

lemma aliceNoiseVar_pos (p : KLJNParams) (cfg : ResistorPair) : 0 < p.aliceNoiseVar cfg := by
  unfold aliceNoiseVar generatorNoisePSD
  have hA := p.rA_pos cfg
  have hk := p.hkB
  have hT := p.htEff
  have hf := p.hB
  positivity

lemma bobNoiseVar_pos (p : KLJNParams) (cfg : ResistorPair) : 0 < p.bobNoiseVar cfg := by
  unfold bobNoiseVar generatorNoisePSD
  have hB := p.rB_pos cfg
  have hk := p.hkB
  have hT := p.htEff
  have hf := p.hB
  positivity

lemma voltagePSD_swap (p : KLJNParams) (cfg : ResistorPair) :
    p.voltagePSD cfg.swap = p.voltagePSD cfg := by
  unfold voltagePSD
  simp only [rA_swap, rB_swap]
  ring

lemma currentPSD_swap (p : KLJNParams) (cfg : ResistorPair) :
    p.currentPSD cfg.swap = p.currentPSD cfg := by
  unfold currentPSD
  simp only [rA_swap, rB_swap]
  ring

lemma wireNoiseVar_LH_eq_HL (p : KLJNParams) :
    p.wireNoiseVar .LH = p.wireNoiseVar .HL := by
  unfold wireNoiseVar
  rw [← ResistorPair.swap_LH, p.voltagePSD_swap]

lemma wireNoiseVarNN_LH_eq_HL (p : KLJNParams) :
    p.wireNoiseVarNN .LH = p.wireNoiseVarNN .HL := by
  ext
  simpa using p.wireNoiseVar_LH_eq_HL

lemma wireNoiseRMS_LH_eq_HL (p : KLJNParams) :
    p.wireNoiseRMS .LH = p.wireNoiseRMS .HL := by
  unfold wireNoiseRMS
  rw [p.wireNoiseVar_LH_eq_HL]

lemma wireCurrentVar_LH_eq_HL (p : KLJNParams) :
    p.wireCurrentVar .LH = p.wireCurrentVar .HL := by
  unfold wireCurrentVar
  rw [← ResistorPair.swap_LH, p.currentPSD_swap]

lemma wireCurrentVarNN_LH_eq_HL (p : KLJNParams) :
    p.wireCurrentVarNN .LH = p.wireCurrentVarNN .HL := by
  ext
  simpa using p.wireCurrentVar_LH_eq_HL

lemma wireNoiseVar_withTemp (p : KLJNParams) (cfg : ResistorPair) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).wireNoiseVar cfg = (T / p.tEff) * p.wireNoiseVar cfg := by
  simp only [wireNoiseVar_eq, voltagePSD_eq, withTemp_kB, withTemp_tEff, withTemp_bandwidth,
    withTemp_rA, withTemp_rB]
  have ht : p.tEff ≠ 0 := p.htEff.ne'
  have hsum : p.rA cfg + p.rB cfg ≠ 0 := p.rA_add_rB_ne_zero cfg
  field_simp [ht, hsum]

lemma wireNoiseRMS_withTemp (p : KLJNParams) (cfg : ResistorPair) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).wireNoiseRMS cfg = Real.sqrt (T / p.tEff) * p.wireNoiseRMS cfg := by
  unfold wireNoiseRMS
  rw [p.wireNoiseVar_withTemp cfg T hT, Real.sqrt_mul (div_nonneg hT.le p.htEff.le)]

@[simp] lemma acDivider_withTemp (p : KLJNParams) (cfg : ResistorPair) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).acDivider cfg = p.acDivider cfg := by
  simp only [acDivider_eq, withTemp_rA, withTemp_rB]

@[simp] lemma resistorContrast_withTemp (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemp T hT).resistorContrast = p.resistorContrast := by
  simp only [resistorContrast_eq, withTemp_rL, withTemp_rH]

@[simp] lemma wireACVoltage_withTemp (p : KLJNParams) (cfg : ResistorPair) (T : ℝ) (hT : 0 < T)
    (u : ℝ) : (p.withTemp T hT).wireACVoltage cfg u = p.wireACVoltage cfg u := by
  simp only [wireACVoltage_eq, acDivider_withTemp]

lemma acDivider_pos (p : KLJNParams) (cfg : ResistorPair) : 0 < p.acDivider cfg :=
  div_pos (p.rB_pos cfg) (p.rA_add_rB_pos cfg)

lemma acDivider_lt_one (p : KLJNParams) (cfg : ResistorPair) : p.acDivider cfg < 1 := by
  unfold acDivider
  rw [div_lt_one (p.rA_add_rB_pos cfg)]
  linarith [p.rA_pos cfg]

lemma acDivider_LL (p : KLJNParams) : p.acDivider .LL = 1 / 2 := by
  unfold acDivider
  simp only [rA_LL, rB_LL]
  have h : p.rL ≠ 0 := p.hrL.ne'
  field_simp [h]
  ring

lemma acDivider_HH (p : KLJNParams) : p.acDivider .HH = 1 / 2 := by
  unfold acDivider
  simp only [rA_HH, rB_HH]
  have h : p.rH ≠ 0 := p.hrH.ne'
  field_simp [h]
  ring

lemma acDivider_LH_add_HL (p : KLJNParams) : p.acDivider .LH + p.acDivider .HL = 1 := by
  unfold acDivider
  simp only [rA_LH, rB_LH, rA_HL, rB_HL]
  have hsum : p.rL + p.rH ≠ 0 := (add_pos p.hrL p.hrH).ne'
  rw [add_comm p.rH p.rL, ← add_div, add_comm p.rH p.rL, div_self hsum]

lemma acDivider_LH_sub_half (p : KLJNParams) :
    p.acDivider .LH - 1 / 2 = p.resistorContrast := by
  unfold acDivider resistorContrast
  simp only [rA_LH, rB_LH]
  have hsum : p.rL + p.rH ≠ 0 := (add_pos p.hrL p.hrH).ne'
  field_simp [hsum]
  ring

lemma half_sub_acDivider_HL (p : KLJNParams) :
    1 / 2 - p.acDivider .HL = p.resistorContrast := by
  unfold acDivider resistorContrast
  simp only [rA_HL, rB_HL]
  rw [add_comm p.rH p.rL]
  have hsum : p.rL + p.rH ≠ 0 := (add_pos p.hrL p.hrH).ne'
  field_simp [hsum]
  ring

lemma acDivider_LH_sub_HL (p : KLJNParams) :
    p.acDivider .LH - p.acDivider .HL = 2 * p.resistorContrast := by
  linarith [p.acDivider_LH_sub_half, p.half_sub_acDivider_HL]

lemma resistorContrast_pos (p : KLJNParams) (hlt : p.rL < p.rH) :
    0 < p.resistorContrast := by
  unfold resistorContrast
  exact div_pos (sub_pos.mpr hlt) (by linarith [p.hrL, p.hrH])

lemma resistorContrast_lt_half (p : KLJNParams) : p.resistorContrast < 1 / 2 := by
  unfold resistorContrast
  have hsum : 0 < p.rL + p.rH := add_pos p.hrL p.hrH
  rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
  linarith [p.hrL]

lemma wireACVoltage_zero (p : KLJNParams) (cfg : ResistorPair) :
    p.wireACVoltage cfg 0 = 0 := by
  simp [wireACVoltage]

lemma wireACVoltage_LH_add_HL_div_two (p : KLJNParams) (u : ℝ) :
    (p.wireACVoltage .LH u + p.wireACVoltage .HL u) / 2 = u / 2 := by
  unfold wireACVoltage
  have h := p.acDivider_LH_add_HL
  calc
    (p.acDivider .LH * u + p.acDivider .HL * u) / 2
      = (p.acDivider .LH + p.acDivider .HL) * u / 2 := by ring
    _ = 1 * u / 2 := by rw [h]
    _ = u / 2 := by ring

lemma wireACVoltage_LH_sub_half (p : KLJNParams) (u : ℝ) :
    p.wireACVoltage .LH u - u / 2 = p.resistorContrast * u := by
  unfold wireACVoltage
  have h := p.acDivider_LH_sub_half
  calc
    p.acDivider .LH * u - u / 2 = (p.acDivider .LH - 1 / 2) * u := by ring
    _ = p.resistorContrast * u := by rw [h]

lemma half_sub_wireACVoltage_HL (p : KLJNParams) (u : ℝ) :
    u / 2 - p.wireACVoltage .HL u = p.resistorContrast * u := by
  unfold wireACVoltage
  have h := p.half_sub_acDivider_HL
  calc
    u / 2 - p.acDivider .HL * u = (1 / 2 - p.acDivider .HL) * u := by ring
    _ = p.resistorContrast * u := by rw [h]

end KLJNParams

/-- Concrete simulation parameters from Section 4 and Figure 4 of `arXiv:2005.11002`:
`R_L = 1 kΩ`, `R_H = 10 kΩ`, `k_B = 1.380649 × 10⁻²³ J/K`, `T_eff = 9 × 10¹⁵ K`, and noise
bandwidth `f_B = 100 kHz`. -/
def paperSimParams : KLJNParams where
  rL := 1000
  rH := 10000
  kB := (1380649 : ℝ) / (10 : ℝ) ^ 29
  tEff := (9 : ℝ) * (10 : ℝ) ^ 15
  bandwidth := 100000
  hrL := by positivity
  hrH := by positivity
  hkB := by positivity
  htEff := by positivity
  hB := by positivity

@[simp] lemma paperSimParams_rL : paperSimParams.rL = 1000 := by unfold paperSimParams; rfl

@[simp] lemma paperSimParams_rH : paperSimParams.rH = 10000 := by unfold paperSimParams; rfl

@[simp] lemma paperSimParams_bandwidth : paperSimParams.bandwidth = 100000 := by
  unfold paperSimParams; rfl

lemma paperSimParams_rL_lt_rH : paperSimParams.rL < paperSimParams.rH := by
  rw [paperSimParams_rL, paperSimParams_rH]
  norm_num

end Papers.arxiv_2005_11002
