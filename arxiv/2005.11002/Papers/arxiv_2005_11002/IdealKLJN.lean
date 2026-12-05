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

public import Papers.arxiv_2005_11002.Defs
public import PaperLib.InformationTheory.Coding.EntropyTail

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ideal KLJN Circuit Laws, Unconditional Security, and AC Symmetry Breaking

Formalizes Sections 1.1 and 2 of Melhem, Chamon, Ferdous, and Kish (`arXiv:2005.11002`):

- Exact Kirchhoff loop derivation of the wire voltage and loop current decomposition
  (Equations (3), (4), and (5)).
- Measure-theoretic derivation of the Johnson–Nyquist wire voltage and current PSDs
  (Equations (1) and (2)) and zero net power flow (`E[U_n · I_n] = 0`) from independent Gaussian
  thermal voltage generators `U_An ~ N(0, 4 k T_eff f_B R_A)` and
  `U_Bn ~ N(0, 4 k T_eff f_B R_B)`, proving that `(U_n, I_n)` is an independent bivariate Gaussian
  whose joint law is strictly identical in `LH` and `HL`.
- Algebraic recovery of `{R_A, R_B}` from `(S_{u,w}, S_{i,w})` (Equations (1)–(2)), uniqueness of
  the opposite party's resistor for Alice and Bob, insecurity of `LL`/`HH`, the 50% secure-state
  rate, and 1-bit Shannon binary entropy under ideal conditions (`U_AAC = 0`).
- AC symmetry breaking in the wire voltage `U_AC(t) = R_B U_AAC(t) / (R_A + R_B)` (Equation (4)),
  invariance of the AC loop current `I_AC(t)`, and Figure 3 resistor-divider values
  (`R_L = 1 kΩ`, `R_H = 10 kΩ`).
- Formalization note on Section 1.1 (`paper.md:55`): propagating the unscaled generator PSD
  `k T_eff R` yields `1/4` of Equation (1)'s `4 k T_eff R_A R_B / (R_A + R_B)`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

namespace Papers.arxiv_2005_11002

/-! ### Section 1: Kirchhoff Loop Equations (Equations (3), (4), and (5)) -/

/-- Unique solution of Kirchhoff's voltage and current laws for the KLJN loop with a parasitic
AC source `uAAC` at Alice's side and noise voltage generators `uAn`, `uBn`:
`U - uBn = R_B · I` and `uAAC + uAn - U = R_A · I` hold if and only if
`U = U_AC + U_n` (Equations (3)–(5)) and `I = I_AC + I_n`. -/
theorem kirchhoff_loop_unique_solution (p : KLJNParams) (cfg : ResistorPair)
    (uAAC uAn uBn U I : ℝ) :
    (U - uBn = p.rB cfg * I ∧ uAAC + uAn - U = p.rA cfg * I) ↔
      (U = p.wireTotalVoltage cfg uAAC uAn uBn ∧ I = p.wireTotalCurrent cfg uAAC uAn uBn) := by
  have hsum : p.rA cfg + p.rB cfg ≠ 0 := p.rA_add_rB_ne_zero cfg
  rw [p.wireTotalVoltage_eq, p.wireACVoltage_eq_div, p.wireNoiseVoltage_eq,
    p.wireTotalCurrent_eq, p.wireACCurrent_eq, p.wireNoiseCurrent_eq]
  constructor
  · rintro ⟨hB, hA⟩
    have hI : I = (uAAC + (uAn - uBn)) / (p.rA cfg + p.rB cfg) := by
      have hadd : (p.rA cfg + p.rB cfg) * I = uAAC + (uAn - uBn) := by linarith
      exact eq_div_of_mul_eq hsum (by linarith)
    refine ⟨?_, ?_⟩
    · have hU : U = uBn + p.rB cfg * I := by linarith
      rw [hU, hI]
      field_simp [hsum]
      ring
    · rw [hI]
      field_simp [hsum]
  · rintro ⟨rfl, rfl⟩
    constructor <;> · field_simp [hsum]; ring

/-! ### Section 2: Derivation of Equations (1)–(2) and Ideal Joint `(U_n, I_n)` Law -/

/-- Joint Gaussian law of the independent thermal noise voltage generators
`(U_An, U_Bn) ~ N(0, 4 k T_eff f_B R_A) × N(0, 4 k T_eff f_B R_B)`. -/
def KLJNParams.generatorNoiseMeasure (p : KLJNParams) (cfg : ResistorPair) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (p.aliceNoiseVarNN cfg)).prod (gaussianReal 0 (p.bobNoiseVarNN cfg))

instance KLJNParams.instIsProbabilityMeasureGeneratorNoiseMeasure (p : KLJNParams)
    (cfg : ResistorPair) : IsProbabilityMeasure (p.generatorNoiseMeasure cfg) := by
  unfold generatorNoiseMeasure
  infer_instance

/-- Joint Gaussian pushforward law of the wire noise pair `(U_n, I_n)` induced by the independent
generator noises `(U_An, U_Bn)` through Kirchhoff's laws (Equation (5)). -/
def KLJNParams.wireNoisePairMeasure (p : KLJNParams) (cfg : ResistorPair) : Measure (ℝ × ℝ) :=
  (p.generatorNoiseMeasure cfg).map fun z ↦
    (p.wireNoiseVoltage cfg z.1 z.2, p.wireNoiseCurrent cfg z.1 z.2)

instance KLJNParams.instIsProbabilityMeasureWireNoisePairMeasure (p : KLJNParams)
    (cfg : ResistorPair) : IsProbabilityMeasure (p.wireNoisePairMeasure cfg) := by
  unfold wireNoisePairMeasure
  have hm : Measurable fun z : ℝ × ℝ ↦
      (p.wireNoiseVoltage cfg z.1 z.2, p.wireNoiseCurrent cfg z.1 z.2) := by
    simp_rw [p.wireNoiseVoltage_eq, p.wireNoiseCurrent_eq]
    fun_prop
  exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Key algebraic identity underlying the Johnson–Nyquist formula and thermal equilibrium:
the quadratic form of `(s U_n + r I_n)` decouples with zero cross term `s · r` and exact
diagonal coefficients `wireNoiseVar` (Equation (1)) and `wireCurrentVar` (Equation (2)). -/
lemma johnson_quadratic_decoupling (p : KLJNParams) (cfg : ResistorPair) (s r : ℝ) :
    p.aliceNoiseVar cfg * ((s * p.rB cfg + r) / (p.rA cfg + p.rB cfg)) ^ 2 +
      p.bobNoiseVar cfg * ((s * p.rA cfg - r) / (p.rA cfg + p.rB cfg)) ^ 2 =
      p.wireNoiseVar cfg * s ^ 2 + p.wireCurrentVar cfg * r ^ 2 := by
  simp only [KLJNParams.aliceNoiseVar_eq, KLJNParams.bobNoiseVar_eq,
    KLJNParams.generatorNoisePSD_eq, KLJNParams.wireNoiseVar_eq, KLJNParams.wireCurrentVar_eq,
    KLJNParams.voltagePSD_eq, KLJNParams.currentPSD_eq]
  have hsum : p.rA cfg + p.rB cfg ≠ 0 := p.rA_add_rB_ne_zero cfg
  field_simp [hsum]
  ring

/-- Measure-theoretic derivation of Equations (1) and (2) and thermal-equilibrium independence:
pushing the independent thermal noise generators `(U_An, U_Bn)` through Kirchhoff's laws yields
independent zero-mean Gaussians `(U_n, I_n) ~ N(0, S_{u,w} f_B) × N(0, S_{i,w} f_B)`. -/
theorem map_wireNoisePair_eq_prod_gaussianReal (p : KLJNParams) (cfg : ResistorPair) :
    p.wireNoisePairMeasure cfg =
      (gaussianReal 0 (p.wireNoiseVarNN cfg)).prod (gaussianReal 0 (p.wireCurrentVarNN cfg)) := by
  rw [← charFun_eq_prod_iff]
  intro t
  set s : ℝ := (WithLp.ofLp t).1
  set r : ℝ := (WithLp.ofLp t).2
  set cA : ℝ := (s * p.rB cfg + r) / (p.rA cfg + p.rB cfg)
  set cB : ℝ := (s * p.rA cfg - r) / (p.rA cfg + p.rB cfg)
  have hmap : Measurable fun z : ℝ × ℝ ↦
      (p.wireNoiseVoltage cfg z.1 z.2, p.wireNoiseCurrent cfg z.1 z.2) := by
    simp_rw [p.wireNoiseVoltage_eq, p.wireNoiseCurrent_eq]
    fun_prop
  have hlin : ∀ a b : ℝ,
      s * p.wireNoiseVoltage cfg a b + r * p.wireNoiseCurrent cfg a b = cA * a + cB * b := by
    intro a b
    dsimp only [cA, cB]
    rw [p.wireNoiseVoltage_eq, p.wireNoiseCurrent_eq]
    have hsum : p.rA cfg + p.rB cfg ≠ 0 := p.rA_add_rB_ne_zero cfg
    field_simp [hsum]
    ring
  have hcf_lhs : charFun ((p.wireNoisePairMeasure cfg).map (WithLp.toLp 2)) t =
      charFun (gaussianReal 0 (p.aliceNoiseVarNN cfg)) cA *
      charFun (gaussianReal 0 (p.bobNoiseVarNN cfg)) cB := by
    unfold KLJNParams.wireNoisePairMeasure KLJNParams.generatorNoiseMeasure
    rw [charFun_apply, Measure.map_map (by fun_prop) hmap,
      integral_map (by fun_prop) (by fun_prop)]
    have hexp : ∀ z : ℝ × ℝ,
        Complex.exp (↑(@inner ℝ _ _
          (WithLp.toLp 2 (p.wireNoiseVoltage cfg z.1 z.2, p.wireNoiseCurrent cfg z.1 z.2)) t) *
          Complex.I) =
        Complex.exp (↑(cA * z.1) * Complex.I) * Complex.exp (↑(cB * z.2) * Complex.I) := by
      intro z
      rw [← Complex.exp_add]
      congr 1
      have hinner : @inner ℝ _ _
          (WithLp.toLp 2 (p.wireNoiseVoltage cfg z.1 z.2, p.wireNoiseCurrent cfg z.1 z.2)) t =
          s * p.wireNoiseVoltage cfg z.1 z.2 + r * p.wireNoiseCurrent cfg z.1 z.2 := by
        rw [WithLp.prod_inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp only [s, r]
      rw [hinner, hlin z.1 z.2, Complex.ofReal_add, add_mul]
    simp_rw [Function.comp_apply, hexp]
    rw [integral_prod_mul (f := fun x : ℝ ↦ Complex.exp (↑(cA * x) * Complex.I))
      (g := fun y : ℝ ↦ Complex.exp (↑(cB * y) * Complex.I))]
    simp_rw [charFun_apply_real]
    congr 1 <;> congr 1 <;> ext x <;> congr 1
    · push_cast; ring
    · push_cast; ring
  rw [hcf_lhs, charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal,
    charFun_gaussianReal, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [KLJNParams.aliceNoiseVarNN_coe, KLJNParams.bobNoiseVarNN_coe,
    KLJNParams.wireNoiseVarNN_coe, KLJNParams.wireCurrentVarNN_coe,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  have hdec := johnson_quadratic_decoupling p cfg s r
  have hdecC : (p.aliceNoiseVar cfg : ℂ) * (cA : ℂ) ^ 2 +
      (p.bobNoiseVar cfg : ℂ) * (cB : ℂ) ^ 2 =
      (p.wireNoiseVar cfg : ℂ) * (s : ℂ) ^ 2 + (p.wireCurrentVar cfg : ℂ) * (r : ℂ) ^ 2 := by
    dsimp only [cA, cB]
    exact_mod_cast hdec
  dsimp only [s, r] at hdecC ⊢
  linear_combination -(hdecC / 2)

/-- Marginal wire noise voltage law derived directly from independent thermal voltage generators
(Equation (1)): `U_n ~ N(0, 4 k T_eff f_B R_A R_B / (R_A + R_B))`. -/
theorem map_wireNoiseVoltage_eq_gaussianReal (p : KLJNParams) (cfg : ResistorPair) :
    (p.generatorNoiseMeasure cfg).map (fun z ↦ p.wireNoiseVoltage cfg z.1 z.2) =
      gaussianReal 0 (p.wireNoiseVarNN cfg) := by
  have hmap : Measurable fun z : ℝ × ℝ ↦
      (p.wireNoiseVoltage cfg z.1 z.2, p.wireNoiseCurrent cfg z.1 z.2) := by
    simp_rw [p.wireNoiseVoltage_eq, p.wireNoiseCurrent_eq]
    fun_prop
  have hcomp : (fun z : ℝ × ℝ ↦ p.wireNoiseVoltage cfg z.1 z.2) =
      Prod.fst ∘ (fun z : ℝ × ℝ ↦
        (p.wireNoiseVoltage cfg z.1 z.2, p.wireNoiseCurrent cfg z.1 z.2)) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst hmap]
  change (p.wireNoisePairMeasure cfg).map Prod.fst = _
  rw [map_wireNoisePair_eq_prod_gaussianReal p cfg, Measure.map_fst_prod, measure_univ, one_smul]

/-- Marginal wire noise current law derived directly from independent thermal voltage generators
(Equation (2)): `I_n ~ N(0, 4 k T_eff f_B / (R_A + R_B))`. -/
theorem map_wireNoiseCurrent_eq_gaussianReal (p : KLJNParams) (cfg : ResistorPair) :
    (p.generatorNoiseMeasure cfg).map (fun z ↦ p.wireNoiseCurrent cfg z.1 z.2) =
      gaussianReal 0 (p.wireCurrentVarNN cfg) := by
  have hmap : Measurable fun z : ℝ × ℝ ↦
      (p.wireNoiseVoltage cfg z.1 z.2, p.wireNoiseCurrent cfg z.1 z.2) := by
    simp_rw [p.wireNoiseVoltage_eq, p.wireNoiseCurrent_eq]
    fun_prop
  have hcomp : (fun z : ℝ × ℝ ↦ p.wireNoiseCurrent cfg z.1 z.2) =
      Prod.snd ∘ (fun z : ℝ × ℝ ↦
        (p.wireNoiseVoltage cfg z.1 z.2, p.wireNoiseCurrent cfg z.1 z.2)) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd hmap]
  change (p.wireNoisePairMeasure cfg).map Prod.snd = _
  rw [map_wireNoisePair_eq_prod_gaussianReal p cfg, Measure.map_snd_prod, measure_univ, one_smul]

/-- Zero net thermal power flow in the ideal KLJN loop (Second Law of Thermodynamics):
`E[U_n · I_n] = 0` for every resistor configuration. -/
theorem integral_wireNoiseVoltage_mul_wireNoiseCurrent_eq_zero (p : KLJNParams)
    (cfg : ResistorPair) :
    ∫ z, p.wireNoiseVoltage cfg z.1 z.2 * p.wireNoiseCurrent cfg z.1 z.2
      ∂(p.generatorNoiseMeasure cfg) = 0 := by
  have hmap : Measurable fun z : ℝ × ℝ ↦
      (p.wireNoiseVoltage cfg z.1 z.2, p.wireNoiseCurrent cfg z.1 z.2) := by
    simp_rw [p.wireNoiseVoltage_eq, p.wireNoiseCurrent_eq]
    fun_prop
  have hEq :
      (∫ z, p.wireNoiseVoltage cfg z.1 z.2 * p.wireNoiseCurrent cfg z.1 z.2
          ∂(p.generatorNoiseMeasure cfg)) =
        ∫ w : ℝ × ℝ, w.1 * w.2 ∂(p.wireNoisePairMeasure cfg) := by
    unfold KLJNParams.wireNoisePairMeasure
    rw [integral_map hmap.aemeasurable (by fun_prop)]
  rw [hEq, map_wireNoisePair_eq_prod_gaussianReal p cfg,
    integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y),
    integral_id_gaussianReal, zero_mul]

/-- Exact indistinguishability of the ideal joint `(U_n, I_n)` wire law between the two secure
states `LH` and `HL` (Section 1.1). -/
theorem wireNoisePairMeasure_LH_eq_HL (p : KLJNParams) :
    p.wireNoisePairMeasure .LH = p.wireNoisePairMeasure .HL := by
  rw [map_wireNoisePair_eq_prod_gaussianReal p .LH,
    map_wireNoisePair_eq_prod_gaussianReal p .HL,
    p.wireNoiseVarNN_LH_eq_HL, p.wireCurrentVarNN_LH_eq_HL]

/-! ### Section 3: Algebraic Recovery from Equations (1)–(2) and Ideal Security -/

/-- Solving Equation (2) for the sum of the two connected resistances:
`R_A + R_B = 4 k T_eff / S_{i,w}`. -/
theorem rA_add_rB_eq_of_currentPSD (p : KLJNParams) (cfg : ResistorPair) :
    p.rA cfg + p.rB cfg = 4 * p.kB * p.tEff / p.currentPSD cfg := by
  rw [p.currentPSD_eq]
  have hk : p.kB ≠ 0 := p.hkB.ne'
  have hT : p.tEff ≠ 0 := p.htEff.ne'
  have hsum : p.rA cfg + p.rB cfg ≠ 0 := p.rA_add_rB_ne_zero cfg
  field_simp [hk, hT, hsum]

/-- Solving Equations (1) and (2) for the product of the two connected resistances:
`R_A · R_B = S_{u,w} / S_{i,w}`. -/
theorem rA_mul_rB_eq_of_psd (p : KLJNParams) (cfg : ResistorPair) :
    p.rA cfg * p.rB cfg = p.voltagePSD cfg / p.currentPSD cfg := by
  rw [p.voltagePSD_eq, p.currentPSD_eq]
  have hk : p.kB ≠ 0 := p.hkB.ne'
  have hT : p.tEff ≠ 0 := p.htEff.ne'
  have hsum : p.rA cfg + p.rB cfg ≠ 0 := p.rA_add_rB_ne_zero cfg
  field_simp [hk, hT, hsum]

/-- Equations (1) and (2) uniquely determine the unordered pair `{R_A, R_B}`: any two resistor
configurations with identical voltage and current PSDs are either equal or Alice–Bob swaps of each
other (Section 1.1). -/
theorem eq_or_swap_of_psd_eq (p : KLJNParams) (hne : p.rL ≠ p.rH) {cfg₁ cfg₂ : ResistorPair}
    (hV : p.voltagePSD cfg₁ = p.voltagePSD cfg₂) (hI : p.currentPSD cfg₁ = p.currentPSD cfg₂) :
    cfg₁ = cfg₂ ∨ cfg₁ = cfg₂.swap := by
  have hsum : p.rA cfg₁ + p.rB cfg₁ = p.rA cfg₂ + p.rB cfg₂ := by
    rw [rA_add_rB_eq_of_currentPSD p cfg₁, rA_add_rB_eq_of_currentPSD p cfg₂, hI]
  have hprod : p.rA cfg₁ * p.rB cfg₁ = p.rA cfg₂ * p.rB cfg₂ := by
    rw [rA_mul_rB_eq_of_psd p cfg₁, rA_mul_rB_eq_of_psd p cfg₂, hV, hI]
  have hquad : (p.rA cfg₁ - p.rA cfg₂) * (p.rA cfg₁ - p.rB cfg₂) = 0 := by
    calc
      (p.rA cfg₁ - p.rA cfg₂) * (p.rA cfg₁ - p.rB cfg₂)
        = p.rA cfg₁ * (p.rA cfg₁ - (p.rA cfg₂ + p.rB cfg₂)) + p.rA cfg₂ * p.rB cfg₂ := by ring
      _ = p.rA cfg₁ * (p.rA cfg₁ - (p.rA cfg₁ + p.rB cfg₁)) + p.rA cfg₁ * p.rB cfg₁ := by
          rw [← hsum, ← hprod]
      _ = 0 := by ring
  have hinj : Function.Injective p.resistorVal := by
    intro x y hxy
    cases x <;> cases y <;> simp_all
  rcases mul_eq_zero.mp hquad with h1 | h2
  · have hA : p.rA cfg₁ = p.rA cfg₂ := sub_eq_zero.mp h1
    have hB : p.rB cfg₁ = p.rB cfg₂ := by linarith
    rw [p.rA_eq, p.rA_eq] at hA
    rw [p.rB_eq, p.rB_eq] at hB
    left
    exact ResistorPair.ext (hinj hA) (hinj hB)
  · have hA : p.rA cfg₁ = p.rB cfg₂ := sub_eq_zero.mp h2
    have hB : p.rB cfg₁ = p.rA cfg₂ := by linarith
    rw [p.rA_eq, p.rB_eq] at hA
    rw [p.rB_eq, p.rA_eq] at hB
    right
    exact ResistorPair.ext (hinj hA) (hinj hB)

/-- Alice, knowing her own connected resistance `R_A`, uniquely determines Bob's resistance `R_B`
from Equation (2) (Section 1.1). -/
theorem bob_unique_of_alice_and_currentPSD (p : KLJNParams) (hne : p.rL ≠ p.rH)
    {cfg₁ cfg₂ : ResistorPair} (hA : cfg₁.alice = cfg₂.alice)
    (hI : p.currentPSD cfg₁ = p.currentPSD cfg₂) : cfg₁ = cfg₂ := by
  have hsum : p.rA cfg₁ + p.rB cfg₁ = p.rA cfg₂ + p.rB cfg₂ := by
    rw [rA_add_rB_eq_of_currentPSD p cfg₁, rA_add_rB_eq_of_currentPSD p cfg₂, hI]
  have hrA : p.rA cfg₁ = p.rA cfg₂ := by
    rw [p.rA_eq, p.rA_eq, hA]
  have hrB : p.rB cfg₁ = p.rB cfg₂ := by linarith
  rw [p.rB_eq, p.rB_eq] at hrB
  have hinj : Function.Injective p.resistorVal := by
    intro x y hxy
    cases x <;> cases y <;> simp_all
  exact ResistorPair.ext hA (hinj hrB)

/-- Bob, knowing his own connected resistance `R_B`, uniquely determines Alice's resistance `R_A`
from Equation (2) (Section 1.1). -/
theorem alice_unique_of_bob_and_currentPSD (p : KLJNParams) (hne : p.rL ≠ p.rH)
    {cfg₁ cfg₂ : ResistorPair} (hB : cfg₁.bob = cfg₂.bob)
    (hI : p.currentPSD cfg₁ = p.currentPSD cfg₂) : cfg₁ = cfg₂ := by
  have hsum : p.rA cfg₁ + p.rB cfg₁ = p.rA cfg₂ + p.rB cfg₂ := by
    rw [rA_add_rB_eq_of_currentPSD p cfg₁, rA_add_rB_eq_of_currentPSD p cfg₂, hI]
  have hrB : p.rB cfg₁ = p.rB cfg₂ := by
    rw [p.rB_eq, p.rB_eq, hB]
  have hrA : p.rA cfg₁ = p.rA cfg₂ := by linarith
  rw [p.rA_eq, p.rA_eq] at hrA
  have hinj : Function.Injective p.resistorVal := by
    intro x y hxy
    cases x <;> cases y <;> simp_all
  exact ResistorPair.ext (hinj hrA) hB

/-- Non-secure states (`R_A = R_B`, i.e., `LL` and `HH`) are uniquely identified by Eve from the
wire voltage and current PSDs (Section 1.1). -/
theorem eq_of_psd_eq_of_not_isSecure (p : KLJNParams) (hne : p.rL ≠ p.rH)
    {cfg₁ cfg₂ : ResistorPair} (hns : ¬ cfg₁.IsSecure)
    (hV : p.voltagePSD cfg₁ = p.voltagePSD cfg₂) (hI : p.currentPSD cfg₁ = p.currentPSD cfg₂) :
    cfg₁ = cfg₂ := by
  rcases eq_or_swap_of_psd_eq p hne hV hI with h | h
  · exact h
  · have heq : cfg₁.alice = cfg₁.bob := by
      rw [ResistorPair.isSecure_eq_ne] at hns
      exact Classical.not_not.mp hns
    have hsw : cfg₁.swap = cfg₁ := ResistorPair.ext heq.symm heq
    have h2 : cfg₁.swap = cfg₂ := by
      rw [h, ResistorPair.swap_swap]
    rw [hsw] at h2
    exact h2

/-- Under uniform independent choices of `R_A, R_B ∈ {R_L, R_H}`, secure situations (`LH` and `HL`)
occur 50% of the time (Section 1.1). -/
theorem secure_state_fraction :
    ((Finset.univ.filter ResistorPair.IsSecure).card : ℝ) /
      (Fintype.card ResistorPair : ℝ) = 1 / 2 := by
  rw [ResistorPair.card_filter_isSecure, ResistorPair.card_resistorPair]
  norm_num

/-- In the ideal KLJN system (`U_AAC = 0`), the `N`-sample wire voltage probability distribution is
identical in the `LH` and `HL` states (Section 1.1). -/
theorem wireSampleMeasure_zero_LH_eq_HL (p : KLJNParams) (N : ℕ) :
    p.wireSampleMeasure .LH (fun _ : Fin N ↦ 0) =
      p.wireSampleMeasure .HL (fun _ : Fin N ↦ 0) := by
  simp only [KLJNParams.wireSampleMeasure_eq, KLJNParams.wireACVoltage_zero,
    KLJNParams.wireNoiseVarNN_LH_eq_HL]

/-- Under ideal KLJN conditions (`U_AAC = 0`), any measurable eavesdropper decision region
`A ⊆ (Fin N → ℝ)` guessing `LH` on `A` and `HL` on `Aᶜ` achieves exact guessing probability `1/2`
over equiprobable secure states `LH` and `HL` (Section 1.1). -/
theorem ideal_eve_guessing_prob_eq_half (p : KLJNParams) {N : ℕ}
    {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    (1 / 2 : ℝ) * (p.wireSampleMeasure .LH (fun _ ↦ 0)).real A +
      (1 / 2 : ℝ) * (p.wireSampleMeasure .HL (fun _ ↦ 0)).real Aᶜ = 1 / 2 := by
  rw [wireSampleMeasure_zero_LH_eq_HL p N, measureReal_compl hA, probReal_univ]
  ring

/-- Binary Shannon entropy in bits (`Real.qaryEntropyReal 2`) attains its unique maximum of `1` bit
on `[0, 1]` at `p = 1/2` (perfect information-theoretic security, Section 1.1 and Section 4). -/
theorem perfect_security_entropy_iff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.qaryEntropyReal 2 q = 1 ↔ q = 1 / 2 := by
  constructor
  · intro h
    by_contra hne
    have hlt := Real.qaryEntropyReal_lt_one (s := 2) (by norm_num) hq0 hq1 (by norm_num; exact hne)
    linarith
  · rintro rfl
    exact Real.qaryEntropyReal_two_half

/-! ### Section 4: AC Symmetry Breaking (Section 2, Equation (4), and Figure 3) -/

/-- Under the physical resistor ordering `0 < R_L < R_H`, the AC voltage divider factors satisfy
`0 < α_HL < 1/2 < α_LH < 1` (Section 2, Equation (4)). -/
theorem acDivider_HL_lt_half_lt_LH (p : KLJNParams) (hlt : p.rL < p.rH) :
    0 < p.acDivider .HL ∧ p.acDivider .HL < 1 / 2 ∧
      1 / 2 < p.acDivider .LH ∧ p.acDivider .LH < 1 := by
  have hκ : 0 < p.resistorContrast := p.resistorContrast_pos hlt
  refine ⟨p.acDivider_pos .HL, ?_, ?_, p.acDivider_lt_one .LH⟩
  · linarith [p.half_sub_acDivider_HL]
  · linarith [p.acDivider_LH_sub_half]

/-- A nonzero AC voltage source at Alice's end breaks the `LH`/`HL` symmetry of the wire voltage
whenever `R_L ≠ R_H` (Section 2, Equation (4)). -/
theorem wireACVoltage_LH_sub_HL (p : KLJNParams) (uAAC : ℝ) :
    p.wireACVoltage .LH uAAC - p.wireACVoltage .HL uAAC =
      ((p.rH - p.rL) / (p.rL + p.rH)) * uAAC := by
  rw [p.wireACVoltage_eq, p.wireACVoltage_eq, ← sub_mul, p.acDivider_LH_sub_HL,
    p.resistorContrast_eq]
  have hsum : p.rL + p.rH ≠ 0 := (add_pos p.hrL p.hrH).ne'
  field_simp [hsum]

/-- Whenever `R_L ≠ R_H` and `U_AAC ≠ 0`, the AC wire voltages in `LH` and `HL` are strictly
distinct. -/
theorem wireACVoltage_LH_ne_HL (p : KLJNParams) (hne : p.rL ≠ p.rH) {uAAC : ℝ} (hu : uAAC ≠ 0) :
    p.wireACVoltage .LH uAAC ≠ p.wireACVoltage .HL uAAC := by
  intro heq
  have hsub := wireACVoltage_LH_sub_HL p uAAC
  rw [heq, sub_self] at hsub
  have hsum : p.rL + p.rH ≠ 0 := (add_pos p.hrL p.hrH).ne'
  have hdiff : p.rH - p.rL ≠ 0 := sub_ne_zero.mpr hne.symm
  have hprod : ((p.rH - p.rL) / (p.rL + p.rH)) * uAAC ≠ 0 :=
    mul_ne_zero (div_ne_zero hdiff hsum) hu
  exact hprod hsub.symm

/-- Unlike the wire voltage, the parasitic AC loop current `I_AC = U_AAC / (R_A + R_B)` remains
identical in the `LH` and `HL` states. -/
theorem wireACCurrent_LH_eq_HL (p : KLJNParams) (uAAC : ℝ) :
    p.wireACCurrent .LH uAAC = p.wireACCurrent .HL uAAC := by
  simp only [KLJNParams.wireACCurrent_eq, KLJNParams.rA_LH, KLJNParams.rB_LH,
    KLJNParams.rA_HL, KLJNParams.rB_HL, add_comm]

/-- Exact Figure 3 voltage-divider ratios for the paper's simulation resistors
`R_L = 1 kΩ` and `R_H = 10 kΩ`: `α_LH = 10/11`, `α_HL = 1/11`, `α_LL = α_HH = 1/2`, and
symmetric contrast `κ = 9/22`. -/
theorem paperSimParams_acDivider_values :
    paperSimParams.acDivider .LH = 10 / 11 ∧
      paperSimParams.acDivider .HL = 1 / 11 ∧
      paperSimParams.acDivider .LL = 1 / 2 ∧
      paperSimParams.acDivider .HH = 1 / 2 ∧
      paperSimParams.resistorContrast = 9 / 22 := by
  refine ⟨?_, ?_, paperSimParams.acDivider_LL, paperSimParams.acDivider_HH, ?_⟩
  · simp only [KLJNParams.acDivider_eq, KLJNParams.rA_LH, KLJNParams.rB_LH,
      paperSimParams_rL, paperSimParams_rH]
    norm_num
  · simp only [KLJNParams.acDivider_eq, KLJNParams.rA_HL, KLJNParams.rB_HL,
      paperSimParams_rL, paperSimParams_rH]
    norm_num
  · simp only [KLJNParams.resistorContrast_eq, paperSimParams_rL, paperSimParams_rH]
    norm_num

/-! ### Section 5: Formalization Note on Section 1.1 Generator PSD Coefficient -/

/-- Formalization Note (`paper.md:55`): Section 1.1 writes generator noise PSDs as
`S_{u,n,m}(f) = V R` with `V = k T_eff` (omitting the factor of `4` in the one-sided Johnson
formula). Propagating independent generators of PSD `k T_eff R_A` and `k T_eff R_B` through
Equation (5) yields `(1 / 4) · S_{u,w}(f)`, which is strictly less than Equation (1)'s
`4 k T_eff R_A R_B / (R_A + R_B)` for all positive physical parameters. -/
theorem unscaled_generator_psd_gives_quarter_voltagePSD (p : KLJNParams) (cfg : ResistorPair) :
    (p.rB cfg / (p.rA cfg + p.rB cfg)) ^ 2 * p.generatorNoisePSDUnscaled (p.rA cfg) +
      (p.rA cfg / (p.rA cfg + p.rB cfg)) ^ 2 * p.generatorNoisePSDUnscaled (p.rB cfg) =
      (1 / 4 : ℝ) * p.voltagePSD cfg ∧
    (1 / 4 : ℝ) * p.voltagePSD cfg < p.voltagePSD cfg := by
  have hsum : p.rA cfg + p.rB cfg ≠ 0 := p.rA_add_rB_ne_zero cfg
  constructor
  · simp only [KLJNParams.generatorNoisePSDUnscaled_eq, KLJNParams.voltagePSD_eq]
    field_simp [hsum]
    ring
  · linarith [p.voltagePSD_pos cfg]

end Papers.arxiv_2005_11002
