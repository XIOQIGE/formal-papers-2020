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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2012_02848.Defs

import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric-Key Preliminaries and Ideal KLJN Security

This module formalizes Section I.A and Section I.B of Chamon, Ferdous, and Kish
(`arXiv:2012.02848`, `main.tex:63-136`):

* Symmetric-key encryption/decryption invertibility Eqs. (1)–(2) and One-Time Pad perfect
  secrecy via upstream
  `Cslib.Crypto.Protocols.PerfectSecrecy`.
* The three mean-square wire voltage levels (Fig. 3, `main.tex:125-134`), unique identification
  of the discarded insecure states `LL` and `HH`, indistinguishability of the secure states `HL`
  and `LH` from $U_{\mathrm{w,eff}}^2$, and unique partner-resistor recovery by Alice and Bob.
* First-principles derivation of Johnson's formula Eq. (5), thermal
  equilibrium ($\mathrm{Cov}(U_{\mathrm{w}}, I_{\mathrm{w}}) = 0$), independence of $U_{\mathrm{w}}$
  and $I_{\mathrm{w}}$, and exact identity of the joint Gaussian law of $(U_{\mathrm{w}},
  I_{\mathrm{w}})$ in configurations `HL` and `LH`.

## Main results

* `Papers.arxiv_2012_02848.symmetricCipher_dec_enc` and
  `Papers.arxiv_2012_02848.oneTimePad_perfectlySecret`: Eqs. (1)–(2) and OTP perfect secrecy.
* `Papers.arxiv_2012_02848.stateMeanSquareVoltage_strict_order` and
  `Papers.arxiv_2012_02848.card_image_stateMeanSquareVoltage`: the three voltage levels (Fig. 3).
* `Papers.arxiv_2012_02848.bob_recovers_alice_resistance_from_meanSquareVoltage`: exact
  honest-party decoding from $U_{\mathrm{w,eff}}^2$ and $R_{\mathrm{B}}$.
* `Papers.arxiv_2012_02848.wireVoltage_second_moment_eq_johnson`: probabilistic proof of
  Johnson's formula Eq. (5) from Kirchhoff's laws Eqs. (3)–(4).
* `Papers.arxiv_2012_02848.idealKLJN_jointLaw_high_low_eq_low_high`: unconditional security of
  ideal Gaussian KLJN against passive wire observation of $(U_{\mathrm{w}}, I_{\mathrm{w}})$.
-/

public section

namespace Papers.arxiv_2012_02848

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Section I.A: Symmetric-Key Cryptography and One-Time Pad (`main.tex:63-88`) -/

/-- Upstream `Cslib` information-theoretic symmetric-key encryption scheme, modeling
$C = C(P, K)$ and $P = C^{-1}[C(P, K), K]$ (`main.tex:75-83`). -/
abbrev SymmetricEncryptionScheme :=
  Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme

/-- Upstream `Cslib` One-Time Pad over `l`-bit strings (`main.tex:85`). -/
noncomputable abbrev oneTimePad (l : ℕ) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp l

/-- Equations (1)–(2) (, , `main.tex:75-83`):
for any symmetric-key cipher constructed from encryption `enc` and inverse decryption `dec`,
decryption recovers every plaintext `m` under every key `k`. -/
theorem symmetricCipher_dec_enc.{u} {M K C : Type u} (gen : PMF K)
    (enc : K → M → C) (dec : K → C → M)
    (hinv : ∀ k, Function.LeftInverse (dec k) (enc k))
    (k : K) (m : M) :
    (Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ofPure gen enc dec hinv).dec k (enc k m) =
      m :=
  hinv k m

/-- The One-Time Pad achieves perfect secrecy (`main.tex:85`, Shannon \cite{b2}). -/
theorem oneTimePad_perfectlySecret (l : ℕ) :
    (oneTimePad l).PerfectlySecret :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret l

/-- Shannon's key-space bound (`main.tex:85`, \cite{b2}): any perfectly secret symmetric
encryption scheme with a finite key space satisfies $|K| \ge |M|$. -/
theorem perfectlySecret_keySpace_ge.{u} {M K C : Type u} [Finite K]
    (scheme : SymmetricEncryptionScheme M K C) (h : scheme.PerfectlySecret) :
    Nat.card M ≤ Nat.card K :=
  scheme.perfectlySecret_keySpace_ge h

/-! ### Section I.B: Three Voltage Levels & Honest-Party Decoding (`main.tex:113-135`) -/

/-- In the `LL` state, the parallel resistance is $R_{\mathrm{L}} / 2$. -/
theorem stateParallelResistance_low_low (p : KLJNCircuit) :
    p.stateParallelResistance .low .low = p.rLow / 2 := by
  rw [KLJNCircuit.stateParallelResistance_eq, KLJNCircuit.resistor_low]
  exact parallelResistance_self (ne_of_gt p.rLow_pos)

/-- In the `HH` state, the parallel resistance is $R_{\mathrm{H}} / 2$. -/
theorem stateParallelResistance_high_high (p : KLJNCircuit) :
    p.stateParallelResistance .high .high = p.rHigh / 2 := by
  rw [KLJNCircuit.stateParallelResistance_eq, KLJNCircuit.resistor_high]
  exact parallelResistance_self (ne_of_gt p.rHigh_pos)

/-- The parallel resistances of the four KLJN configurations satisfy the strict ordering
$R_{\mathrm{P}}(\mathrm{L}, \mathrm{L}) < R_{\mathrm{P}}(\mathrm{H}, \mathrm{L}) =
R_{\mathrm{P}}(\mathrm{L}, \mathrm{H}) < R_{\mathrm{P}}(\mathrm{H}, \mathrm{H})$. -/
theorem stateParallelResistance_strict_order (p : KLJNCircuit) :
    p.stateParallelResistance .low .low < p.stateParallelResistance .high .low ∧
      p.stateParallelResistance .high .low = p.stateParallelResistance .low .high ∧
      p.stateParallelResistance .high .low < p.stateParallelResistance .high .high := by
  refine ⟨?_, p.stateParallelResistance_comm .high .low, ?_⟩
  · rw [KLJNCircuit.stateParallelResistance_eq, KLJNCircuit.stateParallelResistance_eq,
      KLJNCircuit.resistor_low, KLJNCircuit.resistor_high]
    exact parallelResistance_strictMono_left p.rLow_pos p.rLow_pos p.rLow_lt_rHigh
  · rw [KLJNCircuit.stateParallelResistance_eq, KLJNCircuit.stateParallelResistance_eq,
      KLJNCircuit.resistor_low, KLJNCircuit.resistor_high]
    exact parallelResistance_strictMono_right p.rHigh_pos p.rLow_pos p.rLow_lt_rHigh

/-- **Three Mean-Square Voltage Levels Theorem** (Fig. 3, `main.tex:125-134`):
using Johnson's formula Eq. (5), the four configurations satisfy
$U_{\mathrm{w,eff}}^2(\mathrm{L},\mathrm{L}) < U_{\mathrm{w,eff}}^2(\mathrm{H},\mathrm{L}) =
U_{\mathrm{w,eff}}^2(\mathrm{L},\mathrm{H}) < U_{\mathrm{w,eff}}^2(\mathrm{H},\mathrm{H})$. -/
theorem stateMeanSquareVoltage_strict_order (p : KLJNCircuit) :
    p.stateMeanSquareVoltage .low .low < p.stateMeanSquareVoltage .high .low ∧
      p.stateMeanSquareVoltage .high .low = p.stateMeanSquareVoltage .low .high ∧
      p.stateMeanSquareVoltage .high .low < p.stateMeanSquareVoltage .high .high := by
  obtain ⟨h1, _, h3⟩ := stateParallelResistance_strict_order p
  have htf : 0 < p.thermalFactor := p.thermalFactor_pos
  refine ⟨?_, ?_, ?_⟩
  · simp only [KLJNCircuit.stateMeanSquareVoltage_eq,
      johnsonMeanSquareVoltage_eq_thermalFactor_mul, ← KLJNCircuit.stateParallelResistance_eq]
    exact mul_lt_mul_of_pos_left h1 htf
  · exact p.stateMeanSquareVoltage_comm .high .low
  · simp only [KLJNCircuit.stateMeanSquareVoltage_eq,
      johnsonMeanSquareVoltage_eq_thermalFactor_mul, ← KLJNCircuit.stateParallelResistance_eq]
    exact mul_lt_mul_of_pos_left h3 htf

/-- The four possible resistor configurations `{LL, LH, HL, HH}` map onto exactly `3` distinct
mean-square wire voltage levels (Fig. 3, `main.tex:125`). -/
theorem card_image_stateMeanSquareVoltage (p : KLJNCircuit) :
    (Finset.univ.image
      (fun s : ResistorChoice × ResistorChoice ↦ p.stateMeanSquareVoltage s.1 s.2)).card = 3 := by
  classical
  obtain ⟨h1, h2, h3⟩ := stateMeanSquareVoltage_strict_order p
  have h_eq :
      Finset.univ.image
          (fun s : ResistorChoice × ResistorChoice ↦ p.stateMeanSquareVoltage s.1 s.2) =
        {p.stateMeanSquareVoltage .low .low, p.stateMeanSquareVoltage .high .low,
          p.stateMeanSquareVoltage .high .high} := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨a, b, rfl⟩
      cases a <;> cases b
      · left; rfl
      · right; left; exact h2.symm
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨.low, .low, rfl⟩
      · exact ⟨.high, .low, rfl⟩
      · exact ⟨.high, .high, rfl⟩
  rw [h_eq]
  have h12 : p.stateMeanSquareVoltage .low .low ≠ p.stateMeanSquareVoltage .high .low :=
    ne_of_lt h1
  have h13 : p.stateMeanSquareVoltage .low .low ≠ p.stateMeanSquareVoltage .high .high :=
    ne_of_lt (lt_trans h1 h3)
  have h23 : p.stateMeanSquareVoltage .high .low ≠ p.stateMeanSquareVoltage .high .high :=
    ne_of_lt h3
  simp [Finset.card_insert_of_notMem, h12, h13, h23]

/-- The lowest mean-square voltage level uniquely identifies the insecure `LL` configuration
(`main.tex:129,133`). -/
theorem stateMeanSquareVoltage_eq_low_low_iff (p : KLJNCircuit) (a b : ResistorChoice) :
    p.stateMeanSquareVoltage a b = p.stateMeanSquareVoltage .low .low ↔
      a = .low ∧ b = .low := by
  obtain ⟨h1, h2, h3⟩ := stateMeanSquareVoltage_strict_order p
  cases a <;> cases b
  · simp
  · exact ⟨fun h ↦ absurd (h2.trans h) (ne_of_gt h1), fun h ↦ absurd h.2 (by decide)⟩
  · exact ⟨fun h ↦ absurd h (ne_of_gt h1), fun h ↦ absurd h.1 (by decide)⟩
  · exact ⟨fun h ↦ absurd h (ne_of_gt (lt_trans h1 h3)), fun h ↦ absurd h.1 (by decide)⟩

/-- The highest mean-square voltage level uniquely identifies the insecure `HH` configuration
(`main.tex:129,133`). -/
theorem stateMeanSquareVoltage_eq_high_high_iff (p : KLJNCircuit) (a b : ResistorChoice) :
    p.stateMeanSquareVoltage a b = p.stateMeanSquareVoltage .high .high ↔
      a = .high ∧ b = .high := by
  obtain ⟨h1, h2, h3⟩ := stateMeanSquareVoltage_strict_order p
  cases a <;> cases b
  · exact ⟨fun h ↦ absurd h (ne_of_lt (lt_trans h1 h3)), fun h ↦ absurd h.1 (by decide)⟩
  · exact ⟨fun h ↦ absurd (h2.trans h) (ne_of_lt h3), fun h ↦ absurd h.1 (by decide)⟩
  · exact ⟨fun h ↦ absurd h (ne_of_lt h3), fun h ↦ absurd h.2 (by decide)⟩
  · simp

/-- The middle mean-square voltage level corresponds precisely to the secure bit-exchange
configurations `HL` and `LH` (`main.tex:129,133`). -/
theorem stateMeanSquareVoltage_eq_middle_iff (p : KLJNCircuit) (a b : ResistorChoice) :
    p.stateMeanSquareVoltage a b = p.stateMeanSquareVoltage .high .low ↔
      IsSecureState a b := by
  obtain ⟨h1, h2, h3⟩ := stateMeanSquareVoltage_strict_order p
  rw [isSecureState_iff]
  cases a <;> cases b
  · simp [ne_of_lt h1]
  · simp [h2]
  · simp
  · simp [ne_of_gt h3]

/-- Given Bob's connected resistor `b`, the mean-square wire voltage uniquely determines Alice's
resistor `a` (`main.tex:129,133,166`). -/
theorem stateMeanSquareVoltage_injective_given_bob (p : KLJNCircuit) (b : ResistorChoice) :
    Function.Injective (fun a ↦ p.stateMeanSquareVoltage a b) := by
  obtain ⟨h1, h2, h3⟩ := stateMeanSquareVoltage_strict_order p
  intro a₁ a₂ h
  dsimp only at h
  cases b <;> cases a₁ <;> cases a₂
  · rfl
  · exact absurd h (ne_of_lt h1)
  · exact absurd h (ne_of_gt h1)
  · rfl
  · rfl
  · exact absurd (h2.trans h) (ne_of_lt h3)
  · exact absurd (h.trans h2.symm) (ne_of_gt h3)
  · rfl

/-- Given Alice's connected resistor `a`, the mean-square wire voltage uniquely determines Bob's
resistor `b` (`main.tex:129,133`). -/
theorem stateMeanSquareVoltage_injective_given_alice (p : KLJNCircuit) (a : ResistorChoice) :
    Function.Injective (fun b ↦ p.stateMeanSquareVoltage a b) := by
  intro b₁ b₂ h
  dsimp only at h
  apply stateMeanSquareVoltage_injective_given_bob p a
  dsimp only
  rwa [p.stateMeanSquareVoltage_comm b₁ a, p.stateMeanSquareVoltage_comm b₂ a]

/-- Explicit algebraic decoding by Bob (or by Eve in the unilateral attack, `main.tex:166`):
from the measured mean-square wire voltage $U_{\mathrm{w,eff}}^2$ and Bob's resistance
$R_{\mathrm{B}}$, computing $R_{\mathrm{P}} = U_{\mathrm{w,eff}}^2 / (4 k T_{\mathrm{eff}}
\Delta f_{\mathrm{B}})$ yields $R_{\mathrm{B}} - R_{\mathrm{P}} > 0$ and
$R_{\mathrm{A}} = R_{\mathrm{P}} R_{\mathrm{B}} / (R_{\mathrm{B}} - R_{\mathrm{P}})$. -/
theorem bob_recovers_alice_resistance_from_meanSquareVoltage (p : KLJNCircuit)
    (a b : ResistorChoice) :
    let uSq := p.stateMeanSquareVoltage a b
    let rP := uSq / (4 * p.boltzmann * p.tempEff * p.bandwidth)
    0 < p.resistor b - rP ∧ (rP * p.resistor b) / (p.resistor b - rP) = p.resistor a := by
  dsimp only
  have hrP :
      p.stateMeanSquareVoltage a b / (4 * p.boltzmann * p.tempEff * p.bandwidth) =
        parallelResistance (p.resistor a) (p.resistor b) := by
    rw [KLJNCircuit.stateMeanSquareVoltage_eq]
    exact parallelResistance_of_johnsonMeanSquareVoltage p (p.resistor a) (p.resistor b)
  rw [hrP]
  refine ⟨sub_pos.mpr (parallelResistance_lt_right (p.resistor_pos a) (p.resistor_pos b)), ?_⟩
  exact recover_rA_from_parallelResistance (p.resistor_pos a) (p.resistor_pos b)

/-! ### Section I.B: Probabilistic Johnson Formula & Unconditional Ideal Gaussian KLJN Security -/

section IdealGaussianKLJN

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Continuous linear map `(uA, uB) ↦ (Uw, Iw)` defined by Kirchhoff's laws Eqs. (3)–(4). -/
private noncomputable def circuitLinearMap (rA rB : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  let α := rB / (rA + rB)
  let β := rA / (rA + rB)
  let γ := 1 / (rA + rB)
  let L₁ : ℝ × ℝ →L[ℝ] ℝ :=
    α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ
  let L₂ : ℝ × ℝ →L[ℝ] ℝ :=
    γ • ContinuousLinearMap.fst ℝ ℝ ℝ - γ • ContinuousLinearMap.snd ℝ ℝ ℝ
  L₁.prod L₂

private lemma circuitLinearMap_apply (p : KLJNCircuit) (a b : ResistorChoice) (uA uB : ℝ) :
    circuitLinearMap (p.resistor a) (p.resistor b) (uA, uB) =
      (p.stateVoltage a b uA uB, p.stateCurrent a b uA uB) := by
  have hsum : p.resistor a + p.resistor b ≠ 0 := p.resistor_add_ne_zero a b
  apply Prod.ext
  · change (p.resistor b / (p.resistor a + p.resistor b)) * uA +
        (p.resistor a / (p.resistor a + p.resistor b)) * uB = p.stateVoltage a b uA uB
    rw [KLJNCircuit.stateVoltage_eq, wireVoltage_eq_weighted_avg hsum]
    ring
  · change (1 / (p.resistor a + p.resistor b)) * uA -
        (1 / (p.resistor a + p.resistor b)) * uB = p.stateCurrent a b uA uB
    rw [KLJNCircuit.stateCurrent_eq, wireCurrent_eq]
    ring

private lemma hasLaw_gaussian_integral_zero {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ∂P = 0 := by
  have h1 : ∫ ω, X ω ∂P = ∫ x, x ∂(P.map X) :=
    (integral_map hX.aemeasurable aestronglyMeasurable_id).symm
  rw [h1, hX.map_eq, integral_id_gaussianReal]

private lemma hasLaw_gaussian_variance_eq {X : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (gaussianReal 0 v.toNNReal) P) :
    Var[X; P] = v := by
  have h1 : Var[X; P] = Var[id; P.map X] := (variance_id_map hX.aemeasurable).symm
  rw [h1, hX.map_eq, variance_id_gaussianReal, Real.coe_toNNReal v hv]

/-- Under independent zero-mean Gaussian thermal noise generators with Johnson variances
$4 k T_{\mathrm{eff}} R_{\mathrm{A}} \Delta f_{\mathrm{B}}$ and
$4 k T_{\mathrm{eff}} R_{\mathrm{B}} \Delta f_{\mathrm{B}}$, the wire pair
$(U_{\mathrm{w}}, I_{\mathrm{w}})$ is jointly Gaussian. -/
theorem hasGaussianLaw_wirePair (p : KLJNCircuit) (a b : ResistorChoice)
    {uA uB : Ω → ℝ}
    (hA : HasLaw uA (gaussianReal 0 (p.generatorVariance a).toNNReal) P)
    (hB : HasLaw uB (gaussianReal 0 (p.generatorVariance b).toNNReal) P)
    (hindep : IndepFun uA uB P) :
    HasGaussianLaw (fun ω ↦ (p.stateVoltage a b (uA ω) (uB ω),
      p.stateCurrent a b (uA ω) (uB ω))) P := by
  have hjoint : HasGaussianLaw (fun ω ↦ (uA ω, uB ω)) P :=
    hindep.hasGaussianLaw hA.hasGaussianLaw hB.hasGaussianLaw
  have hmap := hjoint.map (circuitLinearMap (p.resistor a) (p.resistor b))
  have heq : (circuitLinearMap (p.resistor a) (p.resistor b) ∘ fun ω ↦ (uA ω, uB ω)) =
      fun ω ↦ (p.stateVoltage a b (uA ω) (uB ω), p.stateCurrent a b (uA ω) (uB ω)) := by
    ext ω
    · exact congrArg Prod.fst (circuitLinearMap_apply p a b (uA ω) (uB ω))
    · exact congrArg Prod.snd (circuitLinearMap_apply p a b (uA ω) (uB ω))
  rwa [← heq]

/-- The wire voltage $U_{\mathrm{w}}$ has zero mean under independent zero-mean Gaussian thermal
noise generators. -/
theorem integral_wireVoltage_eq_zero (p : KLJNCircuit) (a b : ResistorChoice)
    {uA uB : Ω → ℝ}
    (hA : HasLaw uA (gaussianReal 0 (p.generatorVariance a).toNNReal) P)
    (hB : HasLaw uB (gaussianReal 0 (p.generatorVariance b).toNNReal) P) :
    ∫ ω, p.stateVoltage a b (uA ω) (uB ω) ∂P = 0 := by
  have hsum : p.resistor a + p.resistor b ≠ 0 := p.resistor_add_ne_zero a b
  have hIntA : Integrable uA P := hA.hasGaussianLaw.integrable
  have hIntB : Integrable uB P := hB.hasGaussianLaw.integrable
  have hfun : (fun ω ↦ p.stateVoltage a b (uA ω) (uB ω)) =
      fun ω ↦ (p.resistor b / (p.resistor a + p.resistor b)) * uA ω +
        (p.resistor a / (p.resistor a + p.resistor b)) * uB ω := by
    ext ω
    rw [KLJNCircuit.stateVoltage_eq, wireVoltage_eq_weighted_avg hsum]
    ring
  rw [hfun, integral_add (hIntA.const_mul _) (hIntB.const_mul _),
    integral_const_mul, integral_const_mul,
    hasLaw_gaussian_integral_zero hA, hasLaw_gaussian_integral_zero hB]
  ring

/-- The wire current $I_{\mathrm{w}}$ has zero mean under independent zero-mean Gaussian thermal
noise generators. -/
theorem integral_wireCurrent_eq_zero (p : KLJNCircuit) (a b : ResistorChoice)
    {uA uB : Ω → ℝ}
    (hA : HasLaw uA (gaussianReal 0 (p.generatorVariance a).toNNReal) P)
    (hB : HasLaw uB (gaussianReal 0 (p.generatorVariance b).toNNReal) P) :
    ∫ ω, p.stateCurrent a b (uA ω) (uB ω) ∂P = 0 := by
  have hIntA : Integrable uA P := hA.hasGaussianLaw.integrable
  have hIntB : Integrable uB P := hB.hasGaussianLaw.integrable
  have hfun : (fun ω ↦ p.stateCurrent a b (uA ω) (uB ω)) =
      fun ω ↦ (1 / (p.resistor a + p.resistor b)) * uA ω -
        (1 / (p.resistor a + p.resistor b)) * uB ω := by
    ext ω
    rw [KLJNCircuit.stateCurrent_eq, wireCurrent_eq]
    ring
  rw [hfun, integral_sub (hIntA.const_mul _) (hIntB.const_mul _),
    integral_const_mul, integral_const_mul,
    hasLaw_gaussian_integral_zero hA, hasLaw_gaussian_integral_zero hB]
  ring

/-- **Derivation of Johnson's Formula Eq. (5) (, `main.tex:113-115`)**:
from Kirchhoff's laws Eqs. (3)–(4) and independent zero-mean Gaussian thermal noises with
variances $4 k T_{\mathrm{eff}} R_{\mathrm{A}} \Delta f_{\mathrm{B}}$ and
$4 k T_{\mathrm{eff}} R_{\mathrm{B}} \Delta f_{\mathrm{B}}$, the variance of the wire voltage
equals $4 k T_{\mathrm{eff}} R_{\mathrm{P}} \Delta f_{\mathrm{B}}$. -/
theorem variance_wireVoltage_eq_johnson (p : KLJNCircuit) (a b : ResistorChoice)
    {uA uB : Ω → ℝ}
    (hA : HasLaw uA (gaussianReal 0 (p.generatorVariance a).toNNReal) P)
    (hB : HasLaw uB (gaussianReal 0 (p.generatorVariance b).toNNReal) P)
    (hindep : IndepFun uA uB P) :
    Var[fun ω ↦ p.stateVoltage a b (uA ω) (uB ω); P] = p.stateMeanSquareVoltage a b := by
  have : IsProbabilityMeasure P := hA.hasGaussianLaw.isProbabilityMeasure
  have hsum : p.resistor a + p.resistor b ≠ 0 := p.resistor_add_ne_zero a b
  set α := p.resistor b / (p.resistor a + p.resistor b)
  set β := p.resistor a / (p.resistor a + p.resistor b)
  have hfun : (fun ω ↦ p.stateVoltage a b (uA ω) (uB ω)) =
      fun ω ↦ α * uA ω + β * uB ω := by
    ext ω
    rw [KLJNCircuit.stateVoltage_eq, wireVoltage_eq_weighted_avg hsum]
    ring
  have hMemA : MemLp uA 2 P := hA.hasGaussianLaw.memLp_two
  have hMemB : MemLp uB 2 P := hB.hasGaussianLaw.memLp_two
  have hIndScaled : IndepFun (fun ω ↦ α * uA ω) (fun ω ↦ β * uB ω) P :=
    hindep.comp (measurable_const_mul α) (measurable_const_mul β)
  rw [hfun, hIndScaled.variance_fun_add (hMemA.const_mul α) (hMemB.const_mul β),
    variance_const_mul, variance_const_mul,
    hasLaw_gaussian_variance_eq (le_of_lt (p.generatorVariance_pos a)) hA,
    hasLaw_gaussian_variance_eq (le_of_lt (p.generatorVariance_pos b)) hB,
    KLJNCircuit.generatorVariance_eq, KLJNCircuit.generatorVariance_eq,
    KLJNCircuit.stateMeanSquareVoltage_eq, johnsonMeanSquareVoltage_eq_thermalFactor_mul,
    parallelResistance_eq]
  dsimp only [α, β]
  field_simp [hsum]
  ring

/-- The mean-square wire voltage $\mathbb{E}[U_{\mathrm{w}}^2]$ equals Johnson's formula
$4 k T_{\mathrm{eff}} R_{\mathrm{P}} \Delta f_{\mathrm{B}}$ (,
`main.tex:113-115`). -/
theorem wireVoltage_second_moment_eq_johnson (p : KLJNCircuit) (a b : ResistorChoice)
    {uA uB : Ω → ℝ}
    (hA : HasLaw uA (gaussianReal 0 (p.generatorVariance a).toNNReal) P)
    (hB : HasLaw uB (gaussianReal 0 (p.generatorVariance b).toNNReal) P)
    (hindep : IndepFun uA uB P) :
    ∫ ω, (p.stateVoltage a b (uA ω) (uB ω)) ^ 2 ∂P = p.stateMeanSquareVoltage a b := by
  have : IsProbabilityMeasure P := hA.hasGaussianLaw.isProbabilityMeasure
  have hUwG : HasGaussianLaw (fun ω ↦ p.stateVoltage a b (uA ω) (uB ω)) P :=
    (hasGaussianLaw_wirePair p a b hA hB hindep).fst
  have hvar := variance_eq_sub hUwG.memLp_two
  have hmean : ∫ ω, p.stateVoltage a b (uA ω) (uB ω) ∂P = 0 :=
    integral_wireVoltage_eq_zero p a b hA hB
  rw [variance_wireVoltage_eq_johnson p a b hA hB hindep, hmean] at hvar
  simpa [Pi.pow_apply] using hvar.symm

/-- Variance (mean-square value) of the wire current $I_{\mathrm{w}}$:
$\mathrm{Var}(I_{\mathrm{w}}) = \frac{4 k T_{\mathrm{eff}} \Delta f_{\mathrm{B}}}
{R_{\mathrm{A}} + R_{\mathrm{B}}}$. -/
theorem variance_wireCurrent_eq (p : KLJNCircuit) (a b : ResistorChoice)
    {uA uB : Ω → ℝ}
    (hA : HasLaw uA (gaussianReal 0 (p.generatorVariance a).toNNReal) P)
    (hB : HasLaw uB (gaussianReal 0 (p.generatorVariance b).toNNReal) P)
    (hindep : IndepFun uA uB P) :
    Var[fun ω ↦ p.stateCurrent a b (uA ω) (uB ω); P] =
      p.thermalFactor / (p.resistor a + p.resistor b) := by
  have : IsProbabilityMeasure P := hA.hasGaussianLaw.isProbabilityMeasure
  have hsum : p.resistor a + p.resistor b ≠ 0 := p.resistor_add_ne_zero a b
  set γ := 1 / (p.resistor a + p.resistor b)
  have hfun : (fun ω ↦ p.stateCurrent a b (uA ω) (uB ω)) =
      fun ω ↦ γ * uA ω + (-γ) * uB ω := by
    ext ω
    rw [KLJNCircuit.stateCurrent_eq, wireCurrent_eq]
    ring
  have hMemA : MemLp uA 2 P := hA.hasGaussianLaw.memLp_two
  have hMemB : MemLp uB 2 P := hB.hasGaussianLaw.memLp_two
  have hIndScaled : IndepFun (fun ω ↦ γ * uA ω) (fun ω ↦ (-γ) * uB ω) P :=
    hindep.comp (measurable_const_mul γ) (measurable_const_mul (-γ))
  rw [hfun, hIndScaled.variance_fun_add (hMemA.const_mul γ) (hMemB.const_mul (-γ)),
    variance_const_mul, variance_const_mul,
    hasLaw_gaussian_variance_eq (le_of_lt (p.generatorVariance_pos a)) hA,
    hasLaw_gaussian_variance_eq (le_of_lt (p.generatorVariance_pos b)) hB,
    KLJNCircuit.generatorVariance_eq, KLJNCircuit.generatorVariance_eq]
  dsimp only [γ]
  field_simp [hsum]

/-- Thermal equilibrium (Second Law of Thermodynamics in the ideal KLJN loop):
the instantaneous wire voltage $U_{\mathrm{w}}$ and wire current $I_{\mathrm{w}}$ have zero
covariance, hence zero mean net power flow $\mathbb{E}[U_{\mathrm{w}} I_{\mathrm{w}}] = 0$. -/
theorem covariance_wireVoltage_wireCurrent_eq_zero (p : KLJNCircuit) (a b : ResistorChoice)
    {uA uB : Ω → ℝ}
    (hA : HasLaw uA (gaussianReal 0 (p.generatorVariance a).toNNReal) P)
    (hB : HasLaw uB (gaussianReal 0 (p.generatorVariance b).toNNReal) P)
    (hindep : IndepFun uA uB P) :
    cov[fun ω ↦ p.stateVoltage a b (uA ω) (uB ω),
        fun ω ↦ p.stateCurrent a b (uA ω) (uB ω); P] = 0 := by
  have : IsProbabilityMeasure P := hA.hasGaussianLaw.isProbabilityMeasure
  have hsum : p.resistor a + p.resistor b ≠ 0 := p.resistor_add_ne_zero a b
  set α := p.resistor b / (p.resistor a + p.resistor b)
  set β := p.resistor a / (p.resistor a + p.resistor b)
  set γ := 1 / (p.resistor a + p.resistor b)
  have hU : (fun ω ↦ p.stateVoltage a b (uA ω) (uB ω)) =
      (fun ω ↦ α * uA ω) + (fun ω ↦ β * uB ω) := by
    ext ω
    simp only [Pi.add_apply]
    rw [KLJNCircuit.stateVoltage_eq, wireVoltage_eq_weighted_avg hsum]
    ring
  have hI : (fun ω ↦ p.stateCurrent a b (uA ω) (uB ω)) =
      (fun ω ↦ γ * uA ω) - (fun ω ↦ γ * uB ω) := by
    ext ω
    simp only [Pi.sub_apply]
    rw [KLJNCircuit.stateCurrent_eq, wireCurrent_eq]
    ring
  have hMemA : MemLp uA 2 P := hA.hasGaussianLaw.memLp_two
  have hMemB : MemLp uB 2 P := hB.hasGaussianLaw.memLp_two
  have hcovAB : cov[uA, uB; P] = 0 := hindep.covariance_eq_zero hMemA hMemB
  have hcovBA : cov[uB, uA; P] = 0 := by rw [covariance_comm, hcovAB]
  rw [hU, hI,
    covariance_add_left (hMemA.const_mul α) (hMemB.const_mul β)
      ((hMemA.const_mul γ).sub (hMemB.const_mul γ)),
    covariance_sub_right (hMemA.const_mul α) (hMemA.const_mul γ) (hMemB.const_mul γ),
    covariance_sub_right (hMemB.const_mul β) (hMemA.const_mul γ) (hMemB.const_mul γ),
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_self hA.aemeasurable, covariance_self hB.aemeasurable,
    hcovAB, hcovBA,
    hasLaw_gaussian_variance_eq (le_of_lt (p.generatorVariance_pos a)) hA,
    hasLaw_gaussian_variance_eq (le_of_lt (p.generatorVariance_pos b)) hB,
    KLJNCircuit.generatorVariance_eq, KLJNCircuit.generatorVariance_eq]
  dsimp only [α, β, γ]
  ring

/-- In the ideal Gaussian KLJN circuit, the wire voltage $U_{\mathrm{w}}$ and wire current
$I_{\mathrm{w}}$ are statistically independent. -/
theorem indepFun_wireVoltage_wireCurrent (p : KLJNCircuit) (a b : ResistorChoice)
    {uA uB : Ω → ℝ}
    (hA : HasLaw uA (gaussianReal 0 (p.generatorVariance a).toNNReal) P)
    (hB : HasLaw uB (gaussianReal 0 (p.generatorVariance b).toNNReal) P)
    (hindep : IndepFun uA uB P) :
    IndepFun (fun ω ↦ p.stateVoltage a b (uA ω) (uB ω))
      (fun ω ↦ p.stateCurrent a b (uA ω) (uB ω)) P :=
  (hasGaussianLaw_wirePair p a b hA hB hindep).indepFun_of_covariance_eq_zero
    (covariance_wireVoltage_wireCurrent_eq_zero p a b hA hB hindep)

/-- Exact product-Gaussian joint law of the wire observables $(U_{\mathrm{w}}, I_{\mathrm{w}})$
in the ideal Gaussian KLJN circuit. -/
theorem map_wirePair_eq_prod_gaussianReal (p : KLJNCircuit) (a b : ResistorChoice)
    {uA uB : Ω → ℝ}
    (hA : HasLaw uA (gaussianReal 0 (p.generatorVariance a).toNNReal) P)
    (hB : HasLaw uB (gaussianReal 0 (p.generatorVariance b).toNNReal) P)
    (hindep : IndepFun uA uB P) :
    P.map (fun ω ↦ (p.stateVoltage a b (uA ω) (uB ω), p.stateCurrent a b (uA ω) (uB ω))) =
      (gaussianReal 0 (p.stateMeanSquareVoltage a b).toNNReal).prod
        (gaussianReal 0 (p.thermalFactor / (p.resistor a + p.resistor b)).toNNReal) := by
  have : IsProbabilityMeasure P := hA.hasGaussianLaw.isProbabilityMeasure
  have hpairG := hasGaussianLaw_wirePair p a b hA hB hindep
  have hUwG := hpairG.fst
  have hIwG := hpairG.snd
  have hindepUI := indepFun_wireVoltage_wireCurrent p a b hA hB hindep
  rw [(indepFun_iff_map_prod_eq_prod_map_map hUwG.aemeasurable hIwG.aemeasurable).mp hindepUI,
    hUwG.map_eq_gaussianReal, hIwG.map_eq_gaussianReal,
    integral_wireVoltage_eq_zero p a b hA hB, integral_wireCurrent_eq_zero p a b hA hB,
    variance_wireVoltage_eq_johnson p a b hA hB hindep,
    variance_wireCurrent_eq p a b hA hB hindep]

/-- **Unconditional Security of Ideal Gaussian KLJN** (`main.tex:93,129-135`):
with true independent Gaussian thermal noise generators, the joint probability distribution of the
wire observables $(U_{\mathrm{w}}, I_{\mathrm{w}})$ in the `HL` configuration is identical to that
in the `LH` configuration. Eve cannot distinguish `HL` from `LH` from wire measurements alone. -/
theorem idealKLJN_jointLaw_high_low_eq_low_high (p : KLJNCircuit)
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {uA₁ uB₁ : Ω₁ → ℝ} {uA₂ uB₂ : Ω₂ → ℝ}
    (hA₁ : HasLaw uA₁ (gaussianReal 0 (p.generatorVariance .high).toNNReal) P₁)
    (hB₁ : HasLaw uB₁ (gaussianReal 0 (p.generatorVariance .low).toNNReal) P₁)
    (hindep₁ : IndepFun uA₁ uB₁ P₁)
    (hA₂ : HasLaw uA₂ (gaussianReal 0 (p.generatorVariance .low).toNNReal) P₂)
    (hB₂ : HasLaw uB₂ (gaussianReal 0 (p.generatorVariance .high).toNNReal) P₂)
    (hindep₂ : IndepFun uA₂ uB₂ P₂) :
    P₁.map (fun ω ↦ (p.stateVoltage .high .low (uA₁ ω) (uB₁ ω),
        p.stateCurrent .high .low (uA₁ ω) (uB₁ ω))) =
      P₂.map (fun ω ↦ (p.stateVoltage .low .high (uA₂ ω) (uB₂ ω),
        p.stateCurrent .low .high (uA₂ ω) (uB₂ ω))) := by
  rw [map_wirePair_eq_prod_gaussianReal p .high .low hA₁ hB₁ hindep₁,
    map_wirePair_eq_prod_gaussianReal p .low .high hA₂ hB₂ hindep₂,
    p.stateMeanSquareVoltage_comm .high .low, add_comm (p.resistor .high) (p.resistor .low)]

/-- Non-vacuity witness for the ideal Gaussian KLJN hypotheses on any `KLJNCircuit` (in particular
`fig4Circuit`): the canonical product Gaussian measure on `ℝ × ℝ` furnishes independent zero-mean
Gaussian thermal noise generators with the exact Johnson variances for both `HL` and `LH`. -/
theorem idealKLJN_gaussian_witness (p : KLJNCircuit) (a b : ResistorChoice) :
    ∃ (P : Measure (ℝ × ℝ)),
      IsProbabilityMeasure P ∧
      HasLaw Prod.fst (gaussianReal 0 (p.generatorVariance a).toNNReal) P ∧
      HasLaw Prod.snd (gaussianReal 0 (p.generatorVariance b).toNNReal) P ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P := by
  let μA := gaussianReal 0 (p.generatorVariance a).toNNReal
  let μB := gaussianReal 0 (p.generatorVariance b).toNNReal
  refine ⟨μA.prod μB, inferInstance, ?_, ?_, ?_⟩
  · exact ⟨measurable_fst.aemeasurable, by simp [μA, μB, Measure.map_fst_prod]⟩
  · exact ⟨measurable_snd.aemeasurable, by simp [μA, μB, Measure.map_snd_prod]⟩
  · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [Measure.map_fst_prod, Measure.map_snd_prod]

end IdealGaussianKLJN

end Papers.arxiv_2012_02848
