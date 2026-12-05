module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiana Chamon, Shahriar Ferdous, Laszlo
   Kish, "Deterministic Random Number Generator Attack against the Kirchhoff-Law-Johnson-Noise
   Secure Key Exchange Protocol", arXiv:2012.02848, https://arxiv.org/abs/2012.02848, DOI:
   https://doi.org/10.1142/S0219477521500462. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Circuit Laws for the KLJN Protocol

This module defines the physical circuit model and fundamental algebraic equations for the
Kirchhoff-Law-Johnson-Noise (KLJN) secure key exchange protocol formalized from
Chamon, Ferdous, and Kish (`arXiv:2012.02848`, Section I.B, `main.tex:89-136`).

## Main definitions

* `Papers.arxiv_2012_02848.ResistorChoice`: Binary resistor selection (`low` for $R_{\mathrm{L}}$,
  `high` for $R_{\mathrm{H}}$).
* `Papers.arxiv_2012_02848.KLJNCircuit`: Positive physical parameters
  $(R_{\mathrm{L}}, R_{\mathrm{H}}, k, T_{\mathrm{eff}}, \Delta f_{\mathrm{B}})$ with
  $0 < R_{\mathrm{L}} < R_{\mathrm{H}}$.
* `Papers.arxiv_2012_02848.KLJNNoiseGenerators`: The four resistor thermal noise voltage
  waveforms $U_{\mathrm{H,A}}, U_{\mathrm{L,A}}, U_{\mathrm{H,B}}, U_{\mathrm{L,B}}$.
* `Papers.arxiv_2012_02848.wireCurrent` and `Papers.arxiv_2012_02848.wireVoltage`:
  Equations (4) and (3).
* `Papers.arxiv_2012_02848.parallelResistance` and
  `Papers.arxiv_2012_02848.johnsonMeanSquareVoltage`:
  Equations (6) and (5).
* `Papers.arxiv_2012_02848.fig4Circuit`: The concrete physical circuit parameters from
  Section II.A / Fig. 4 (`main.tex:154,160`).

## Main results

* Kirchhoff loop identities (`wireVoltage_eq_weighted_avg`, `wireVoltage_eq_alice`).
* Parallel resistance symmetry, strict bounds, reciprocal law, and exact inversion
  (`parallelResistance_comm`, `parallelResistance_inv`, `recover_rA_from_parallelResistance`).
* Johnson mean-square voltage inversion (`parallelResistance_of_johnsonMeanSquareVoltage`).
-/

public section

namespace Papers.arxiv_2012_02848

/-- Binary choice of resistor connected to the KLJN wire by either Alice or Bob
(`main.tex:93-101`): `low` selects $R_{\mathrm{L}}$ and `high` selects $R_{\mathrm{H}}$. -/
inductive ResistorChoice : Type
  /-- Selection of the lower resistance $R_{\mathrm{L}}$. -/
  | low
  /-- Selection of the higher resistance $R_{\mathrm{H}}$. -/
  | high
  deriving DecidableEq, Repr

namespace ResistorChoice

/-- The opposite resistor choice (`low ↔ high`). -/
@[expose] def other : ResistorChoice → ResistorChoice
  | .low => .high
  | .high => .low

@[simp]
theorem other_low : other .low = .high := rfl

@[simp]
theorem other_high : other .high = .low := rfl

@[simp]
theorem other_other (c : ResistorChoice) : c.other.other = c := by
  cases c <;> rfl

/-- Every resistor choice is distinct from its opposite. -/
theorem other_ne (c : ResistorChoice) : c.other ≠ c := by
  cases c <;> decide

/-- Every resistor choice is distinct from its opposite (symmetric orientation). -/
theorem ne_other (c : ResistorChoice) : c ≠ c.other :=
  (other_ne c).symm

/-- Every resistor choice equals either a fixed choice `c` or `c.other`. -/
theorem eq_or_eq_other (c c' : ResistorChoice) : c' = c ∨ c' = c.other := by
  cases c <;> cases c' <;> simp

/-- If `c'` differs from `c`, then `c'` must be `c.other`. -/
theorem eq_other_of_ne {c c' : ResistorChoice} (h : c' ≠ c) : c' = c.other :=
  (eq_or_eq_other c c').resolve_left h

instance instFintypeResistorChoice : Fintype ResistorChoice where
  elems := {.low, .high}
  complete c := by cases c <;> simp

instance instNonemptyResistorChoice : Nonempty ResistorChoice := ⟨.low⟩

/-- There are exactly two resistor choices (`low` and `high`). -/
@[simp]
theorem card_eq_two : Fintype.card ResistorChoice = 2 := rfl

/-- There are exactly four resistor pairs `(a, b)` corresponding to `LL`, `LH`, `HL`, `HH`
(`main.tex:125`). -/
theorem card_prod_eq_four : Fintype.card (ResistorChoice × ResistorChoice) = 4 := by
  simp [Fintype.card_prod]

end ResistorChoice

/-- Predicate marking the secure bit-exchange configurations `HL` and `LH` (`a ≠ b`),
as opposed to the discarded insecure states `HH` and `LL` (`main.tex:125-134`). -/
def IsSecureState (a b : ResistorChoice) : Prop := a ≠ b

/-- Predicate marking the insecure bit-exchange configurations `HH` and `LL` (`a = b`),
which are discarded by Alice and Bob (`main.tex:125-134`). -/
def IsInsecureState (a b : ResistorChoice) : Prop := a = b

/-- Characterization of secure KLJN configurations (`HL` and `LH`). -/
theorem isSecureState_iff (a b : ResistorChoice) :
    IsSecureState a b ↔ (a = .high ∧ b = .low) ∨ (a = .low ∧ b = .high) := by
  cases a <;> cases b <;> simp [IsSecureState]

/-- Characterization of insecure KLJN configurations (`HH` and `LL`). -/
theorem isInsecureState_iff (a b : ResistorChoice) :
    IsInsecureState a b ↔ (a = .high ∧ b = .high) ∨ (a = .low ∧ b = .low) := by
  cases a <;> cases b <;> simp [IsInsecureState]

/-- A state is secure if and only if Alice and Bob chose different resistors. -/
theorem isSecureState_iff_ne (a b : ResistorChoice) : IsSecureState a b ↔ a ≠ b := by
  rfl

/-- A state is insecure if and only if Alice and Bob chose the same resistor. -/
theorem isInsecureState_iff_eq (a b : ResistorChoice) : IsInsecureState a b ↔ a = b := by
  rfl

@[simp]
theorem isSecureState_high_low : IsSecureState .high .low := by
  simp [IsSecureState]

@[simp]
theorem isSecureState_low_high : IsSecureState .low .high := by
  simp [IsSecureState]

@[simp]
theorem not_isSecureState_self (c : ResistorChoice) : ¬ IsSecureState c c :=
  fun h ↦ h rfl

@[simp]
theorem isInsecureState_self (c : ResistorChoice) : IsInsecureState c c := by
  rfl

/-- Physical parameters of an ideal KLJN secure key exchange circuit
(`main.tex:93-123`). -/
@[ext]
structure KLJNCircuit where
  /-- Low resistor value $R_{\mathrm{L}} > 0$. -/
  rLow : ℝ
  /-- High resistor value $R_{\mathrm{H}} > R_{\mathrm{L}}$. -/
  rHigh : ℝ
  /-- Boltzmann constant $k > 0$. -/
  boltzmann : ℝ
  /-- Publicly agreed effective noise temperature $T_{\mathrm{eff}} > 0$. -/
  tempEff : ℝ
  /-- Noise bandwidth $\Delta f_{\mathrm{B}} > 0$ of the voltage generators. -/
  bandwidth : ℝ
  /-- Positivity of $R_{\mathrm{L}}$. -/
  rLow_pos : 0 < rLow
  /-- Ordering $R_{\mathrm{L}} < R_{\mathrm{H}}$ (`main.tex:93`). -/
  rLow_lt_rHigh : rLow < rHigh
  /-- Positivity of the Boltzmann constant $k$. -/
  boltzmann_pos : 0 < boltzmann
  /-- Positivity of the effective temperature $T_{\mathrm{eff}}$. -/
  tempEff_pos : 0 < tempEff
  /-- Positivity of the noise bandwidth $\Delta f_{\mathrm{B}}$. -/
  bandwidth_pos : 0 < bandwidth

namespace KLJNCircuit

/-- The high resistor value $R_{\mathrm{H}}$ is strictly positive. -/
theorem rHigh_pos (p : KLJNCircuit) : 0 < p.rHigh :=
  lt_trans p.rLow_pos p.rLow_lt_rHigh

/-- Resistance selected by a party's binary resistor choice. -/
def resistor (p : KLJNCircuit) : ResistorChoice → ℝ
  | .low => p.rLow
  | .high => p.rHigh

@[simp]
theorem resistor_low (p : KLJNCircuit) : p.resistor .low = p.rLow := by
  rfl

@[simp]
theorem resistor_high (p : KLJNCircuit) : p.resistor .high = p.rHigh := by
  rfl

/-- Every chosen resistance is strictly positive. -/
theorem resistor_pos (p : KLJNCircuit) (c : ResistorChoice) : 0 < p.resistor c := by
  cases c
  · exact p.rLow_pos
  · exact p.rHigh_pos

/-- Every chosen resistance is nonzero. -/
theorem resistor_ne_zero (p : KLJNCircuit) (c : ResistorChoice) : p.resistor c ≠ 0 :=
  ne_of_gt (p.resistor_pos c)

/-- Because $R_{\mathrm{L}} < R_{\mathrm{H}}$, distinct choices give distinct resistances. -/
theorem resistor_injective (p : KLJNCircuit) : Function.Injective p.resistor := by
  intro c₁ c₂ h
  cases c₁ <;> cases c₂
  · rfl
  · exact absurd h (ne_of_lt p.rLow_lt_rHigh)
  · exact absurd h.symm (ne_of_lt p.rLow_lt_rHigh)
  · rfl

/-- Two resistor choices have equal resistance if and only if they are equal. -/
@[simp]
theorem resistor_eq_iff (p : KLJNCircuit) (c₁ c₂ : ResistorChoice) :
    p.resistor c₁ = p.resistor c₂ ↔ c₁ = c₂ :=
  p.resistor_injective.eq_iff

/-- A resistor choice has a strictly different resistance from its opposite. -/
theorem resistor_ne_other (p : KLJNCircuit) (c : ResistorChoice) :
    p.resistor c ≠ p.resistor c.other :=
  fun h ↦ c.ne_other (p.resistor_injective h)

/-- The common thermal prefactor $4 k T_{\mathrm{eff}} \Delta f_{\mathrm{B}}$ appearing in
Johnson's formula Eq. (5) (`main.tex:114`). -/
def thermalFactor (p : KLJNCircuit) : ℝ :=
  4 * p.boltzmann * p.tempEff * p.bandwidth

/-- Explicit formula for the thermal prefactor $4 k T_{\mathrm{eff}} \Delta f_{\mathrm{B}}$. -/
theorem thermalFactor_eq (p : KLJNCircuit) :
    p.thermalFactor = 4 * p.boltzmann * p.tempEff * p.bandwidth := by
  rfl

/-- The thermal prefactor $4 k T_{\mathrm{eff}} \Delta f_{\mathrm{B}}$ is strictly positive. -/
theorem thermalFactor_pos (p : KLJNCircuit) : 0 < p.thermalFactor := by
  rw [thermalFactor_eq]
  have hk := p.boltzmann_pos
  have hT := p.tempEff_pos
  have hf := p.bandwidth_pos
  positivity

/-- The Johnson noise variance $4 k T_{\mathrm{eff}} R \Delta f_{\mathrm{B}}$ of a single
resistor $R$ in the KLJN circuit. -/
def generatorVariance (p : KLJNCircuit) (c : ResistorChoice) : ℝ :=
  p.thermalFactor * p.resistor c

/-- Explicit formula for a resistor's Johnson noise variance. -/
theorem generatorVariance_eq (p : KLJNCircuit) (c : ResistorChoice) :
    p.generatorVariance c = p.thermalFactor * p.resistor c := by
  rfl

/-- Every resistor's Johnson noise variance is strictly positive. -/
theorem generatorVariance_pos (p : KLJNCircuit) (c : ResistorChoice) :
    0 < p.generatorVariance c :=
  mul_pos p.thermalFactor_pos (p.resistor_pos c)

end KLJNCircuit

/-- The four thermal noise voltage generators $(U_{\mathrm{L,A}}, U_{\mathrm{H,A}},
U_{\mathrm{L,B}}, U_{\mathrm{H,B}})$ over a time/sample index type `ι` (`main.tex:93`). -/
@[ext]
structure KLJNNoiseGenerators (ι : Type*) where
  /-- Alice's noise voltage generators $U_{c,\mathrm{A}}(t)$ for
  $c \in \{\mathrm{L}, \mathrm{H}\}$. -/
  alice : ResistorChoice → ι → ℝ
  /-- Bob's noise voltage generators $U_{c,\mathrm{B}}(t)$ for
  $c \in \{\mathrm{L}, \mathrm{H}\}$. -/
  bob : ResistorChoice → ι → ℝ

/-- Instantaneous wire current $I_{\mathrm{w}} = \frac{U_{\mathrm{A}} - U_{\mathrm{B}}}
{R_{\mathrm{A}} + R_{\mathrm{B}}}$ from Eq. (4) (, `main.tex:107-109`). -/
noncomputable def wireCurrent (rA rB uA uB : ℝ) : ℝ :=
  (uA - uB) / (rA + rB)

/-- Instantaneous wire voltage $U_{\mathrm{w}} = I_{\mathrm{w}} R_{\mathrm{B}} + U_{\mathrm{B}}$
from Eq. (3) (, `main.tex:103-105`). -/
noncomputable def wireVoltage (rA rB uA uB : ℝ) : ℝ :=
  wireCurrent rA rB uA uB * rB + uB

/-- Parallel resistance $R_{\mathrm{P}} = \frac{R_{\mathrm{A}} R_{\mathrm{B}}}
{R_{\mathrm{A}} + R_{\mathrm{B}}}$ from Eq. (6) (, `main.tex:119-121`). -/
noncomputable def parallelResistance (rA rB : ℝ) : ℝ :=
  (rA * rB) / (rA + rB)

/-- Mean-square wire voltage $U_{\mathrm{w,eff}}^2 = 4 k T_{\mathrm{eff}} R_{\mathrm{P}}
\Delta f_{\mathrm{B}}$ from Johnson's formula Eq. (5) (,
`main.tex:113-115`). -/
noncomputable def johnsonMeanSquareVoltage (p : KLJNCircuit) (rA rB : ℝ) : ℝ :=
  4 * p.boltzmann * p.tempEff * parallelResistance rA rB * p.bandwidth

/-- Explicit expression for the wire current Eq. (4). -/
theorem wireCurrent_eq (rA rB uA uB : ℝ) :
    wireCurrent rA rB uA uB = (uA - uB) / (rA + rB) := by
  rfl

/-- Explicit expression for the wire voltage Eq. (3). -/
theorem wireVoltage_eq_bob (rA rB uA uB : ℝ) :
    wireVoltage rA rB uA uB = wireCurrent rA rB uA uB * rB + uB := by
  rfl

/-- Explicit expression for the parallel resistance Eq. (6). -/
theorem parallelResistance_eq (rA rB : ℝ) :
    parallelResistance rA rB = (rA * rB) / (rA + rB) := by
  rfl

/-- Explicit expression for the Johnson mean-square wire voltage Eq. (5). -/
theorem johnsonMeanSquareVoltage_eq (p : KLJNCircuit) (rA rB : ℝ) :
    johnsonMeanSquareVoltage p rA rB =
      4 * p.boltzmann * p.tempEff * parallelResistance rA rB * p.bandwidth := by
  rfl

/-- Factored form $U_{\mathrm{w,eff}}^2 = (4 k T_{\mathrm{eff}} \Delta f_{\mathrm{B}})
R_{\mathrm{P}}$. -/
theorem johnsonMeanSquareVoltage_eq_thermalFactor_mul (p : KLJNCircuit) (rA rB : ℝ) :
    johnsonMeanSquareVoltage p rA rB = p.thermalFactor * parallelResistance rA rB := by
  rw [johnsonMeanSquareVoltage_eq, KLJNCircuit.thermalFactor_eq]
  ring

/-- Ohm's law around the KLJN loop: $I_{\mathrm{w}}(R_{\mathrm{A}} + R_{\mathrm{B}}) =
U_{\mathrm{A}} - U_{\mathrm{B}}$ whenever $R_{\mathrm{A}} + R_{\mathrm{B}} \ne 0$. -/
theorem wireCurrent_mul_add {rA rB : ℝ} (hsum : rA + rB ≠ 0) (uA uB : ℝ) :
    wireCurrent rA rB uA uB * (rA + rB) = uA - uB := by
  rw [wireCurrent_eq]
  exact div_mul_cancel₀ (uA - uB) hsum

/-- The wire current vanishes if and only if $U_{\mathrm{A}} = U_{\mathrm{B}}$
(for positive resistances). -/
theorem wireCurrent_eq_zero_iff {rA rB : ℝ} (hsum : rA + rB ≠ 0) (uA uB : ℝ) :
    wireCurrent rA rB uA uB = 0 ↔ uA = uB := by
  rw [wireCurrent_eq, div_eq_zero_iff]
  simp [hsum, sub_eq_zero]

/-- Wire voltage drop across Bob's resistor: $U_{\mathrm{w}} - U_{\mathrm{B}} =
I_{\mathrm{w}} R_{\mathrm{B}}$. -/
theorem wireVoltage_sub_bob (rA rB uA uB : ℝ) :
    wireVoltage rA rB uA uB - uB = wireCurrent rA rB uA uB * rB := by
  rw [wireVoltage_eq_bob]
  ring

/-- Symmetric weighted-average form of the wire voltage:
$U_{\mathrm{w}} = \frac{R_{\mathrm{B}} U_{\mathrm{A}} + R_{\mathrm{A}} U_{\mathrm{B}}}
{R_{\mathrm{A}} + R_{\mathrm{B}}}$. -/
theorem wireVoltage_eq_weighted_avg {rA rB : ℝ} (hsum : rA + rB ≠ 0) (uA uB : ℝ) :
    wireVoltage rA rB uA uB = (rB * uA + rA * uB) / (rA + rB) := by
  rw [wireVoltage_eq_bob, wireCurrent_eq]
  field_simp [hsum]
  ring

/-- Kirchhoff's voltage law from Alice's side:
$U_{\mathrm{w}} = U_{\mathrm{A}} - I_{\mathrm{w}} R_{\mathrm{A}}$. -/
theorem wireVoltage_eq_alice {rA rB : ℝ} (hsum : rA + rB ≠ 0) (uA uB : ℝ) :
    wireVoltage rA rB uA uB = uA - wireCurrent rA rB uA uB * rA := by
  rw [wireVoltage_eq_bob, wireCurrent_eq]
  field_simp [hsum]
  ring

/-- Voltage drop across Alice's resistor:
$U_{\mathrm{A}} - U_{\mathrm{w}} = I_{\mathrm{w}} R_{\mathrm{A}}$. -/
theorem alice_sub_wireVoltage {rA rB : ℝ} (hsum : rA + rB ≠ 0) (uA uB : ℝ) :
    uA - wireVoltage rA rB uA uB = wireCurrent rA rB uA uB * rA := by
  rw [wireVoltage_eq_alice hsum]
  ring

/-- Parallel resistance is symmetric in $(R_{\mathrm{A}}, R_{\mathrm{B}})$. -/
theorem parallelResistance_comm (rA rB : ℝ) :
    parallelResistance rA rB = parallelResistance rB rA := by
  rw [parallelResistance_eq, parallelResistance_eq, mul_comm, add_comm]

/-- Parallel resistance of two positive resistors is strictly positive. -/
theorem parallelResistance_pos {rA rB : ℝ} (hrA : 0 < rA) (hrB : 0 < rB) :
    0 < parallelResistance rA rB := by
  rw [parallelResistance_eq]
  positivity

/-- Parallel combination of two identical positive resistors is half the resistance:
$R_{\mathrm{P}}(R, R) = R / 2$. -/
theorem parallelResistance_self {r : ℝ} (hr : r ≠ 0) :
    parallelResistance r r = r / 2 := by
  rw [parallelResistance_eq]
  field_simp [hr]
  ring

/-- Parallel resistance is strictly smaller than the left resistor
($R_{\mathrm{P}} < R_{\mathrm{A}}$). -/
theorem parallelResistance_lt_left {rA rB : ℝ} (hrA : 0 < rA) (hrB : 0 < rB) :
    parallelResistance rA rB < rA := by
  rw [parallelResistance_eq, div_lt_iff₀ (by linarith)]
  nlinarith

/-- Parallel resistance is strictly smaller than the right resistor
($R_{\mathrm{P}} < R_{\mathrm{B}}$). -/
theorem parallelResistance_lt_right {rA rB : ℝ} (hrA : 0 < rA) (hrB : 0 < rB) :
    parallelResistance rA rB < rB := by
  rw [parallelResistance_comm]
  exact parallelResistance_lt_left hrB hrA

/-- Reciprocal formula for parallel resistors:
$R_{\mathrm{P}}^{-1} = R_{\mathrm{A}}^{-1} + R_{\mathrm{B}}^{-1}$. -/
theorem parallelResistance_inv {rA rB : ℝ} (hrA : rA ≠ 0) (hrB : rB ≠ 0) :
    (parallelResistance rA rB)⁻¹ = rA⁻¹ + rB⁻¹ := by
  rw [parallelResistance_eq, inv_div]
  field_simp [hrA, hrB]
  ring

/-- Exact recovery of Alice's resistance $R_{\mathrm{A}}$ from the parallel resistance
$R_{\mathrm{P}}$ and Bob's resistance $R_{\mathrm{B}}$ (`main.tex:166`):
$R_{\mathrm{A}} = \frac{R_{\mathrm{P}} R_{\mathrm{B}}}{R_{\mathrm{B}} - R_{\mathrm{P}}}$. -/
theorem recover_rA_from_parallelResistance {rA rB : ℝ} (hrA : 0 < rA) (hrB : 0 < rB) :
    (parallelResistance rA rB * rB) / (rB - parallelResistance rA rB) = rA := by
  have hsum : rA + rB ≠ 0 := by linarith
  have hlt : parallelResistance rA rB < rB := parallelResistance_lt_right hrA hrB
  have hsub : rB - parallelResistance rA rB ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  have hrB_ne : rB ≠ 0 := ne_of_gt hrB
  rw [parallelResistance_eq]
  field_simp [hsum, hsub, hrB_ne]
  ring

/-- Exact recovery of Bob's resistance $R_{\mathrm{B}}$ from the parallel resistance
$R_{\mathrm{P}}$ and Alice's resistance $R_{\mathrm{A}}$:
$R_{\mathrm{B}} = \frac{R_{\mathrm{P}} R_{\mathrm{A}}}{R_{\mathrm{A}} - R_{\mathrm{P}}}$. -/
theorem recover_rB_from_parallelResistance {rA rB : ℝ} (hrA : 0 < rA) (hrB : 0 < rB) :
    (parallelResistance rA rB * rA) / (rA - parallelResistance rA rB) = rB := by
  rw [parallelResistance_comm]
  exact recover_rA_from_parallelResistance hrB hrA

/-- Parallel resistance is strictly increasing in its first argument on $(0, \infty)$. -/
theorem parallelResistance_strictMono_left {rA₁ rA₂ rB : ℝ}
    (hrA₁ : 0 < rA₁) (hrB : 0 < rB) (hlt : rA₁ < rA₂) :
    parallelResistance rA₁ rB < parallelResistance rA₂ rB := by
  have : 0 < rA₂ := lt_trans hrA₁ hlt
  rw [parallelResistance_eq, parallelResistance_eq,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  have hdiff : 0 < (rA₂ - rA₁) * rB ^ 2 := by
    have : 0 < rA₂ - rA₁ := sub_pos.mpr hlt
    positivity
  linarith

/-- Parallel resistance is strictly increasing in its second argument on $(0, \infty)$. -/
theorem parallelResistance_strictMono_right {rA rB₁ rB₂ : ℝ}
    (hrA : 0 < rA) (hrB₁ : 0 < rB₁) (hlt : rB₁ < rB₂) :
    parallelResistance rA rB₁ < parallelResistance rA rB₂ := by
  rw [parallelResistance_comm rA rB₁, parallelResistance_comm rA rB₂]
  exact parallelResistance_strictMono_left hrB₁ hrA hlt

/-- Johnson mean-square wire voltage is symmetric in $(R_{\mathrm{A}}, R_{\mathrm{B}})$. -/
theorem johnsonMeanSquareVoltage_comm (p : KLJNCircuit) (rA rB : ℝ) :
    johnsonMeanSquareVoltage p rA rB = johnsonMeanSquareVoltage p rB rA := by
  rw [johnsonMeanSquareVoltage_eq, johnsonMeanSquareVoltage_eq, parallelResistance_comm]

/-- Johnson mean-square wire voltage is strictly positive for positive resistances. -/
theorem johnsonMeanSquareVoltage_pos (p : KLJNCircuit) {rA rB : ℝ}
    (hrA : 0 < rA) (hrB : 0 < rB) :
    0 < johnsonMeanSquareVoltage p rA rB := by
  rw [johnsonMeanSquareVoltage_eq_thermalFactor_mul]
  exact mul_pos p.thermalFactor_pos (parallelResistance_pos hrA hrB)

/-- Inversion of Johnson's formula Eq. (5) (`main.tex:114,166`):
$R_{\mathrm{P}} = \frac{U_{\mathrm{w,eff}}^2}{4 k T_{\mathrm{eff}} \Delta f_{\mathrm{B}}}$. -/
theorem parallelResistance_of_johnsonMeanSquareVoltage (p : KLJNCircuit) (rA rB : ℝ) :
    johnsonMeanSquareVoltage p rA rB / (4 * p.boltzmann * p.tempEff * p.bandwidth) =
      parallelResistance rA rB := by
  have htf : 4 * p.boltzmann * p.tempEff * p.bandwidth ≠ 0 := by
    rw [← KLJNCircuit.thermalFactor_eq]
    exact ne_of_gt p.thermalFactor_pos
  rw [johnsonMeanSquareVoltage_eq_thermalFactor_mul, KLJNCircuit.thermalFactor_eq]
  exact mul_div_cancel_left₀ (parallelResistance rA rB) htf

namespace KLJNCircuit

/-- Wire current for resistor choices `(a, b)` and instantaneous noises `(uA, uB)`. -/
noncomputable def stateCurrent (p : KLJNCircuit) (a b : ResistorChoice) (uA uB : ℝ) : ℝ :=
  wireCurrent (p.resistor a) (p.resistor b) uA uB

/-- Wire voltage for resistor choices `(a, b)` and instantaneous noises `(uA, uB)`. -/
noncomputable def stateVoltage (p : KLJNCircuit) (a b : ResistorChoice) (uA uB : ℝ) : ℝ :=
  wireVoltage (p.resistor a) (p.resistor b) uA uB

/-- Parallel resistance $R_{\mathrm{P}}(R_{\mathrm{A}}, R_{\mathrm{B}})$ for resistor choices
`(a, b)`. -/
noncomputable def stateParallelResistance (p : KLJNCircuit) (a b : ResistorChoice) : ℝ :=
  parallelResistance (p.resistor a) (p.resistor b)

/-- Johnson mean-square wire voltage $U_{\mathrm{w,eff}}^2(a, b)$ for resistor choices `(a, b)`. -/
noncomputable def stateMeanSquareVoltage (p : KLJNCircuit) (a b : ResistorChoice) : ℝ :=
  johnsonMeanSquareVoltage p (p.resistor a) (p.resistor b)

/-- State wire current unfolds to `wireCurrent` on the selected resistances. -/
theorem stateCurrent_eq (p : KLJNCircuit) (a b : ResistorChoice) (uA uB : ℝ) :
    p.stateCurrent a b uA uB = wireCurrent (p.resistor a) (p.resistor b) uA uB := by
  rfl

/-- State wire voltage unfolds to `wireVoltage` on the selected resistances. -/
theorem stateVoltage_eq (p : KLJNCircuit) (a b : ResistorChoice) (uA uB : ℝ) :
    p.stateVoltage a b uA uB = wireVoltage (p.resistor a) (p.resistor b) uA uB := by
  rfl

/-- State parallel resistance unfolds to `parallelResistance` on the selected resistances. -/
theorem stateParallelResistance_eq (p : KLJNCircuit) (a b : ResistorChoice) :
    p.stateParallelResistance a b = parallelResistance (p.resistor a) (p.resistor b) := by
  rfl

/-- State mean-square voltage unfolds to `johnsonMeanSquareVoltage` on the selected resistances. -/
theorem stateMeanSquareVoltage_eq (p : KLJNCircuit) (a b : ResistorChoice) :
    p.stateMeanSquareVoltage a b =
      johnsonMeanSquareVoltage p (p.resistor a) (p.resistor b) := by
  rfl

/-- The sum of Alice's and Bob's selected resistances is strictly positive. -/
theorem resistor_add_pos (p : KLJNCircuit) (a b : ResistorChoice) :
    0 < p.resistor a + p.resistor b :=
  add_pos (p.resistor_pos a) (p.resistor_pos b)

/-- The sum of Alice's and Bob's selected resistances is nonzero. -/
theorem resistor_add_ne_zero (p : KLJNCircuit) (a b : ResistorChoice) :
    p.resistor a + p.resistor b ≠ 0 :=
  ne_of_gt (p.resistor_add_pos a b)

/-- The parallel resistance of a state is symmetric in `(a, b)`. -/
theorem stateParallelResistance_comm (p : KLJNCircuit) (a b : ResistorChoice) :
    p.stateParallelResistance a b = p.stateParallelResistance b a :=
  parallelResistance_comm _ _

/-- The mean-square wire voltage of a state is symmetric in `(a, b)`. -/
theorem stateMeanSquareVoltage_comm (p : KLJNCircuit) (a b : ResistorChoice) :
    p.stateMeanSquareVoltage a b = p.stateMeanSquareVoltage b a :=
  johnsonMeanSquareVoltage_comm p _ _

end KLJNCircuit

/-- Concrete KLJN circuit parameters from Section II.A / Fig. 4 (`main.tex:154,160`):
$R_{\mathrm{H}} = 100\text{ k}\Omega$, $R_{\mathrm{L}} = 10\text{ k}\Omega$,
$k = 1.38 \times 10^{-23}\text{ J/K}$, $T_{\mathrm{eff}} = 10^{18}\text{ K}$, and
$\Delta f_{\mathrm{B}} = 500\text{ Hz}$. -/
noncomputable def fig4Circuit : KLJNCircuit where
  rLow := 10000
  rHigh := 100000
  boltzmann := 138 / (10 : ℝ) ^ 25
  tempEff := (10 : ℝ) ^ 18
  bandwidth := 500
  rLow_pos := by norm_num
  rLow_lt_rHigh := by norm_num
  boltzmann_pos := by norm_num
  tempEff_pos := by norm_num
  bandwidth_pos := by norm_num

@[simp]
theorem fig4Circuit_rLow : fig4Circuit.rLow = 10000 := by
  rfl

@[simp]
theorem fig4Circuit_rHigh : fig4Circuit.rHigh = 100000 := by
  rfl

@[simp]
theorem fig4Circuit_boltzmann : fig4Circuit.boltzmann = 138 / (10 : ℝ) ^ 25 := by
  rfl

@[simp]
theorem fig4Circuit_tempEff : fig4Circuit.tempEff = (10 : ℝ) ^ 18 := by
  rfl

@[simp]
theorem fig4Circuit_bandwidth : fig4Circuit.bandwidth = 500 := by
  rfl

end Papers.arxiv_2012_02848
