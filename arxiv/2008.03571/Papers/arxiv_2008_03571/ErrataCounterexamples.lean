module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Koroliouk, V. S. Koroliuk, "Differential
   diffusion model with two equilibrium states", arXiv:2008.03571,
   https://arxiv.org/abs/2008.03571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2008_03571.DifferenceEvolution
public import Papers.arxiv_2008_03571.NormalApproximation
public import Papers.arxiv_2008_03571.StimulationRestraint
public import Papers.arxiv_2008_03571.StochasticModel

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Counterexamples to Unamended Source Statements

Explicit Lean 4 counterexamples on genuine mathematical carriers (`ℝ`, `ℕ → ℝ`, `Measure Bool`,
and Lebesgue interval integrals) for all six compiled-source discrepancies in D. Koroliouk and
V. S. Koroliuk, "Differential diffusion model with two equilibrium states" (`arXiv:2008.03571`),
formalized under standard Lean axioms.

## Main declarations
- Unamended source formulas for Sections 4–7: `paperRawCondMeanPlus`, `paperRawCondMeanMinus`,
  `paperAttrClassifier`, `paperRepClassifier`, `zeroNoiseSaBinary`, `dynkinBernoulliState`,
  `dynkinContTimeState`, `dynkinNormGenerator`, `paperDynkinProcess`, and
  `correctedDynkinProcess`.
- Erratum 1 counterexamples (Eq. (0.14) vs. Eq. (2.4)):
  `erratum1_binaryDrift_ne_paperRawBinaryDrift`,
  `erratum1_paperRawBinaryDrift_neg_on_lower_zone`.
- Erratum 2 counterexamples (Theorem 2.1, Eqs. (2.7)–(2.9), and step-size bound `V ≤ 4`):
  `erratum2_freqEvolPlus_one_ne_piPlus`, `erratum2_freqEvolMinus_upper_basin_tendsto_one`,
  `erratum2_large_V_escapes_unit_interval`, `erratum2_large_V_jumps_below_zero`.
- Erratum 3 counterexamples (Theorem 2.2, Eq. (2.11)):
  `erratum3_empty_source_interval`, `erratum3_repulsive_binaryEvol_tendsto_neg_one`.
- Erratum 4 counterexamples (conditional expectation sign in Eqs. (4.8) and (6.6)):
  `erratum4_paperRawCondMean_violates_balance`,
  `erratum4_paperRawCondMeanPlus_ne_expectation`.
- Erratum 5 counterexamples (Section 5 classifiers Eq. (5.5), step-size sum Eq. (5.1),
  Nevelson–Hasminskii condition Eq. (5.7), and Theorem 3.2(II) Eq. (5.9)):
  `erratum5_paperAttrClassifier_pos_at_zero`, `erratum5_stepSize_sq_tsum_ne`,
  `erratum5_nonneg_lyapunov_unsatisfiable`, `erratum5_nonneg_lyapunov_unsatisfiable_of_interior`,
  `erratum5_repulsive_zero_noise_sa_tendsto_neg_one`.
- Erratum 6 counterexamples (Section 7 unstandardized innovation variance Eqs. (7.1)+(7.4) and
  Dynkin integral upper limit Eq. (7.7)):
  `erratum6_unstandardized_diffusion_coeff_ne`,
  `erratum6_unstandardized_diffusion_coeff_ne_of_mem_Ioo`,
  `erratum6_dynkin_upper_limit_ne`.

## Source correspondence
- Introduction Eq. (0.14) and Section 2 Eq. (2.4): `erratum1_binaryDrift_ne_paperRawBinaryDrift`,
  `erratum1_paperRawBinaryDrift_neg_on_lower_zone`.
- Section 2 Theorem 2.1 (Eqs. (2.7)–(2.9)): `erratum2_freqEvolPlus_one_ne_piPlus`,
  `erratum2_freqEvolMinus_upper_basin_tendsto_one`, `erratum2_large_V_escapes_unit_interval`,
  `erratum2_large_V_jumps_below_zero`.
- Section 2 Theorem 2.2 (Eq. (2.11)): `erratum3_empty_source_interval`,
  `erratum3_repulsive_binaryEvol_tendsto_neg_one`.
- Section 4 Eq. (4.8) and Section 6 Eq. (6.6): `paperRawCondMeanPlus`, `paperRawCondMeanMinus`,
  `erratum4_paperRawCondMean_violates_balance`, `erratum4_paperRawCondMeanPlus_ne_expectation`.
- Section 5 Eqs. (5.1), (5.2), (5.4)–(5.5), Theorem 3.1 Eq. (5.7), and Theorem 3.2(II) Eq. (5.9):
  `paperAttrClassifier`, `paperRepClassifier`, `zeroNoiseSaBinary`,
  `erratum5_paperAttrClassifier_pos_at_zero`, `erratum5_stepSize_sq_tsum_ne`,
  `erratum5_nonneg_lyapunov_unsatisfiable`, `erratum5_nonneg_lyapunov_unsatisfiable_of_interior`,
  `erratum5_repulsive_zero_noise_sa_tendsto_neg_one`.
- Section 7 Eqs. (7.1), (7.4), (7.6)–(7.9): `dynkinBernoulliState`, `dynkinContTimeState`,
  `dynkinNormGenerator`, `paperDynkinProcess`, `correctedDynkinProcess`,
  `erratum6_unstandardized_diffusion_coeff_ne`,
  `erratum6_unstandardized_diffusion_coeff_ne_of_mem_Ioo`,
  `erratum6_dynkin_upper_limit_ne`.

## Formalization Notes
- Erratum 1: Eq. (0.14) defines `V₀(c) = -(V⁺((1 + c) / 2) - V⁻((1 - c) / 2))`, which equals
  `(V / 8)(1 - c^2)(c + π)(c - π)`, whereas Eq. (2.4) prints `-(V / 4)(1 - c^2)(c + π)(c - π)`.
- Erratum 2: Theorem 2.1 Eq. (2.7) includes `P₊(0) = 1` (which is a fixed point `1 ≠ π₊`),
  claims `P₋(k) → π₋` on `π₋ < P₋(0) ≤ 1` (which fails on `(π₊, 1)` where `P₋(k) → 1`), and
  omits the upper step-size bound `V ≤ 4` needed to keep trajectories inside `[0, 1]`.
- Erratum 3: Theorem 2.2 Eq. (2.11) writes `0 < C(0) < -π` (empty since `π = π₊ - π₋ > 0`) and
  states the limit `0` instead of `-1` on the lower zone `-1 < C(0) < -π`.
- Erratum 4: Eqs. (4.8) and (6.6) write `V±(p±) := p± ∓ V±(p±)`, giving `p₊ - V⁺(p₊)` with a
  minus sign for `+`, violating `V₊(p₊) + V₋(p₋) = 1` and `E[δₙ⁺(k + 1) | S_N⁺(k) = p₊] = V₊(p₊)`.
- Erratum 5: Eq. (5.1) writes `∑ a_k^2 = a (π^2 / 6)` instead of `a^2 (π^2 / 6)`; Eq. (5.5) claims
  `Λ₊(c) < 0` on all of `(-π, 1)` whereas `Λ₊(c) > 0` on `(-π, π)`; Theorem 3.1 Eq. (5.7)
  combines `Λ₀(c) ≥ 0` with `Λ₀(c)(c - c₀) < 0` on `1/h ≤ |c - c₀| ≤ h`; and Theorem 3.2(II)
  Eq. (5.9) states limit `0` instead of `-1` on `-1 < α_N(0) < -π`.
- Erratum 6: Using unstandardized conditional variance `E[(Δμ_N)^2 | ζ_N(t) = c] = 1 - V(c)^2`
  (Eq. (7.4)) inside Eq. (7.1) yields diffusion coefficient `σ(c)^4` instead of `σ(c)^2` in
  Eq. (7.6); and Eq. (7.7) integrates over `0` to `N [t / N]` instead of `[Nt] / N`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory Interval

namespace Papers.arxiv_2008_03571

/-! ### Unamended source definitions from Sections 4, 5, and 7 -/

/-- Unamended source positive conditional mean `V₊^raw(p) = p - V⁺(p)` from Eq. (4.8) / (6.6). -/
noncomputable def paperRawCondMeanPlus (πPlus πMinus V p : ℝ) : ℝ :=
  p - freqDriftPlus πPlus πMinus V p

/-- Definitional unfolding of `paperRawCondMeanPlus`. -/
theorem paperRawCondMeanPlus_def (πPlus πMinus V p : ℝ) :
    paperRawCondMeanPlus πPlus πMinus V p = p - freqDriftPlus πPlus πMinus V p :=
  rfl

/-- Simplification rule for `paperRawCondMeanPlus`. -/
@[simp, grind =]
theorem paperRawCondMeanPlus_apply (πPlus πMinus V p : ℝ) :
    paperRawCondMeanPlus πPlus πMinus V p = p - freqDriftPlus πPlus πMinus V p :=
  rfl

/-- Unamended source negative conditional mean `V₋^raw(p) = p + V⁻(p)` from the lower sign of
`p₋ ∓ V⁻(p₋)` in Eq. (4.8) / (6.6). -/
noncomputable def paperRawCondMeanMinus (πPlus πMinus V p : ℝ) : ℝ :=
  p + freqDriftMinus πPlus πMinus V p

/-- Definitional unfolding of `paperRawCondMeanMinus`. -/
theorem paperRawCondMeanMinus_def (πPlus πMinus V p : ℝ) :
    paperRawCondMeanMinus πPlus πMinus V p = p + freqDriftMinus πPlus πMinus V p :=
  rfl

/-- Simplification rule for `paperRawCondMeanMinus`. -/
@[simp, grind =]
theorem paperRawCondMeanMinus_apply (πPlus πMinus V p : ℝ) :
    paperRawCondMeanMinus πPlus πMinus V p = p + freqDriftMinus πPlus πMinus V p :=
  rfl

/-- Unamended source attractive classifier `Λ₊(c) = -(V / 4)(1 - c^2)(c - π)` from Eq. (5.4). -/
noncomputable def paperAttrClassifier (π V c : ℝ) : ℝ :=
  -(V / 4) * (1 - c ^ 2) * (c - π)

/-- Definitional unfolding of `paperAttrClassifier`. -/
theorem paperAttrClassifier_def (π V c : ℝ) :
    paperAttrClassifier π V c = -(V / 4) * (1 - c ^ 2) * (c - π) :=
  rfl

/-- Simplification rule for `paperAttrClassifier`. -/
@[simp, grind =]
theorem paperAttrClassifier_apply (π V c : ℝ) :
    paperAttrClassifier π V c = -(V / 4) * (1 - c ^ 2) * (c - π) :=
  rfl

/-- Unamended source repulsive classifier `Λ₋(c) = -(V / 4)(1 - c^2)(c + π)` from Eq. (5.4). -/
noncomputable def paperRepClassifier (π V c : ℝ) : ℝ :=
  -(V / 4) * (1 - c ^ 2) * (c + π)

/-- Definitional unfolding of `paperRepClassifier`. -/
theorem paperRepClassifier_def (π V c : ℝ) :
    paperRepClassifier π V c = -(V / 4) * (1 - c ^ 2) * (c + π) :=
  rfl

/-- Simplification rule for `paperRepClassifier`. -/
@[simp, grind =]
theorem paperRepClassifier_apply (π V c : ℝ) :
    paperRepClassifier π V c = -(V / 4) * (1 - c ^ 2) * (c + π) :=
  rfl

/-- Deterministic (zero-noise) discrete Markov diffusion trajectory solving
`c_{k + 1} = c_k - (a / (k + 1)) V₀(c_k)` from Eq. (5.2). -/
noncomputable def zeroNoiseSaBinary (πPlus πMinus V a c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | k + 1 =>
    let c := zeroNoiseSaBinary πPlus πMinus V a c₀ k
    c - (a / ((k : ℝ) + 1)) * binaryDrift πPlus πMinus V c

/-- Definitional unfolding of `zeroNoiseSaBinary`. -/
theorem zeroNoiseSaBinary_def (πPlus πMinus V a c₀ : ℝ) (k : ℕ) :
    zeroNoiseSaBinary πPlus πMinus V a c₀ k =
      match k with
      | 0 => c₀
      | n + 1 =>
        let c := zeroNoiseSaBinary πPlus πMinus V a c₀ n
        c - (a / ((n : ℝ) + 1)) * binaryDrift πPlus πMinus V c := by
  cases k <;> rfl

/-- Initial value `c₀` of `zeroNoiseSaBinary` at step `0`. -/
@[simp, grind =]
theorem zeroNoiseSaBinary_zero (πPlus πMinus V a c₀ : ℝ) :
    zeroNoiseSaBinary πPlus πMinus V a c₀ 0 = c₀ :=
  rfl

/-- One-step recurrence of `zeroNoiseSaBinary`. -/
@[simp, grind =]
theorem zeroNoiseSaBinary_succ (πPlus πMinus V a c₀ : ℝ) (k : ℕ) :
    zeroNoiseSaBinary πPlus πMinus V a c₀ (k + 1) =
      zeroNoiseSaBinary πPlus πMinus V a c₀ k -
        (a / ((k : ℝ) + 1)) * binaryDrift πPlus πMinus V
          (zeroNoiseSaBinary πPlus πMinus V a c₀ k) :=
  rfl

/-- Homogeneous `{0, 1/2, 1}`-valued Markov chain on `Bool` starting at `1 / 2` and jumping at
step `1` to `if b then 1 else 0`, matching transition probability `V₊(p)` for `(3/4, 1/4, 2)`. -/
noncomputable def dynkinBernoulliState : ℕ → Bool → ℝ
  | 0, _ => 1 / 2
  | _ + 1, b => if b then 1 else 0

/-- Definitional unfolding of `dynkinBernoulliState`. -/
theorem dynkinBernoulliState_def (k : ℕ) (b : Bool) :
    dynkinBernoulliState k b =
      match k with
      | 0 => 1 / 2
      | _ + 1 => if b then 1 else 0 := by
  cases k <;> rfl

/-- Initial value `1 / 2` of `dynkinBernoulliState` at step `0`. -/
@[simp, grind =]
theorem dynkinBernoulliState_zero (b : Bool) :
    dynkinBernoulliState 0 b = 1 / 2 :=
  rfl

/-- Post-initial value of `dynkinBernoulliState` at step `k + 1`. -/
@[simp, grind =]
theorem dynkinBernoulliState_succ (k : ℕ) (b : Bool) :
    dynkinBernoulliState (k + 1) b = if b then 1 else 0 :=
  rfl

/-- Piecewise-constant continuous-time interpolation `ζ_N(s) = X_{⌊Ns⌋}` on `Bool`. -/
noncomputable def dynkinContTimeState (N : ℕ) (s : ℝ) (b : Bool) : ℝ :=
  dynkinBernoulliState (Nat.floor ((N : ℝ) * s)) b

/-- Definitional unfolding of `dynkinContTimeState`. -/
theorem dynkinContTimeState_def (N : ℕ) (s : ℝ) (b : Bool) :
    dynkinContTimeState N s b = dynkinBernoulliState (Nat.floor ((N : ℝ) * s)) b :=
  rfl

/-- Simplification rule for `dynkinContTimeState`. -/
@[simp, grind =]
theorem dynkinContTimeState_apply (N : ℕ) (s : ℝ) (b : Bool) :
    dynkinContTimeState N s b = dynkinBernoulliState (Nat.floor ((N : ℝ) * s)) b :=
  rfl

/-- Normalized discrete Markov generator `L_N φ(x) = N (V₊(x) φ(1) + (1 - V₊(x)) φ(0) - φ(x))`
from Eq. (7.8) for parameters `πPlus = 3 / 4`, `πMinus = 1 / 4`, `V = 2`. -/
noncomputable def dynkinNormGenerator (N : ℕ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  let q := freqCondMeanPlus (3 / 4) (1 / 4) 2 x
  (N : ℝ) * (q * φ 1 + (1 - q) * φ 0 - φ x)

/-- Definitional unfolding of `dynkinNormGenerator`. -/
theorem dynkinNormGenerator_def (N : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    dynkinNormGenerator N φ x =
      let q := freqCondMeanPlus (3 / 4) (1 / 4) 2 x
      (N : ℝ) * (q * φ 1 + (1 - q) * φ 0 - φ x) :=
  rfl

/-- Simplification rule for `dynkinNormGenerator`. -/
@[simp, grind =]
theorem dynkinNormGenerator_apply (N : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    dynkinNormGenerator N φ x =
      let q := freqCondMeanPlus (3 / 4) (1 / 4) 2 x
      (N : ℝ) * (q * φ 1 + (1 - q) * φ 0 - φ x) :=
  rfl

/-- Unamended Dynkin compensator process from Eq. (7.7) with upper integral limit `N ⌊t / N⌋`. -/
noncomputable def paperDynkinProcess (N : ℕ) (φ : ℝ → ℝ) (t : ℝ) (b : Bool) : ℝ :=
  φ (dynkinContTimeState N t b) - φ (dynkinContTimeState N 0 b) -
    ∫ s in (0 : ℝ)..((N : ℝ) * (Nat.floor (t / (N : ℝ)) : ℝ)),
      dynkinNormGenerator N φ (dynkinContTimeState N s b)

/-- Definitional unfolding of `paperDynkinProcess`. -/
theorem paperDynkinProcess_def (N : ℕ) (φ : ℝ → ℝ) (t : ℝ) (b : Bool) :
    paperDynkinProcess N φ t b =
      φ (dynkinContTimeState N t b) - φ (dynkinContTimeState N 0 b) -
        ∫ s in (0 : ℝ)..((N : ℝ) * (Nat.floor (t / (N : ℝ)) : ℝ)),
          dynkinNormGenerator N φ (dynkinContTimeState N s b) :=
  rfl

/-- Simplification rule for `paperDynkinProcess`. -/
@[simp, grind =]
theorem paperDynkinProcess_apply (N : ℕ) (φ : ℝ → ℝ) (t : ℝ) (b : Bool) :
    paperDynkinProcess N φ t b =
      φ (dynkinContTimeState N t b) - φ (dynkinContTimeState N 0 b) -
        ∫ s in (0 : ℝ)..((N : ℝ) * (Nat.floor (t / (N : ℝ)) : ℝ)),
          dynkinNormGenerator N φ (dynkinContTimeState N s b) :=
  rfl

/-- Corrected Dynkin martingale process with upper integral limit `⌊Nt⌋ / N`. -/
noncomputable def correctedDynkinProcess (N : ℕ) (φ : ℝ → ℝ) (t : ℝ) (b : Bool) : ℝ :=
  φ (dynkinContTimeState N t b) - φ (dynkinContTimeState N 0 b) -
    ∫ s in (0 : ℝ)..((Nat.floor ((N : ℝ) * t) : ℝ) / (N : ℝ)),
      dynkinNormGenerator N φ (dynkinContTimeState N s b)

/-- Definitional unfolding of `correctedDynkinProcess`. -/
theorem correctedDynkinProcess_def (N : ℕ) (φ : ℝ → ℝ) (t : ℝ) (b : Bool) :
    correctedDynkinProcess N φ t b =
      φ (dynkinContTimeState N t b) - φ (dynkinContTimeState N 0 b) -
        ∫ s in (0 : ℝ)..((Nat.floor ((N : ℝ) * t) : ℝ) / (N : ℝ)),
          dynkinNormGenerator N φ (dynkinContTimeState N s b) :=
  rfl

/-- Simplification rule for `correctedDynkinProcess`. -/
@[simp, grind =]
theorem correctedDynkinProcess_apply (N : ℕ) (φ : ℝ → ℝ) (t : ℝ) (b : Bool) :
    correctedDynkinProcess N φ t b =
      φ (dynkinContTimeState N t b) - φ (dynkinContTimeState N 0 b) -
        ∫ s in (0 : ℝ)..((Nat.floor ((N : ℝ) * t) : ℝ) / (N : ℝ)),
          dynkinNormGenerator N φ (dynkinContTimeState N s b) :=
  rfl

/-! ### Erratum 1: Binary RFI sign and factor discrepancy (Eq. (0.14) vs. Eq. (2.4)) -/

/-- Counterexample to Eq. (2.4): at `π₊ = 3 / 4`, `π₋ = 1 / 4`, `V = 4`, `c = 0`, the binary
drift `binaryDrift` defined by Eq. (0.14) evaluates to `-1 / 8`, whereas the polynomial formula
`paperRawBinaryDrift` of Eq. (2.4) evaluates to `1 / 4` (opposite sign and factor of `2`). -/
theorem erratum1_binaryDrift_ne_paperRawBinaryDrift :
    binaryDrift (3 / 4) (1 / 4) 4 0 = -1 / 8 ∧
      paperRawBinaryDrift (3 / 4 - 1 / 4) 4 0 = 1 / 4 ∧
      binaryDrift (3 / 4) (1 / 4) 4 0 ≠ paperRawBinaryDrift (3 / 4 - 1 / 4) 4 0 := by
  have h1 : binaryDrift (3 / 4) (1 / 4) 4 0 = -1 / 8 := by
    rw [binaryDrift_eq (by norm_num)]
    norm_num
  have h2 : paperRawBinaryDrift (3 / 4 - 1 / 4) 4 0 = 1 / 4 := by
    rw [paperRawBinaryDrift_apply]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- On the lower binary zone `-1 < c < -(π₊ - π₋)` (with `π₊ + π₋ = 1`, `0 < V`, `π₋ < π₊`),
`binaryDrift` is strictly positive whereas `paperRawBinaryDrift` is strictly negative. -/
theorem erratum1_paperRawBinaryDrift_neg_on_lower_zone {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV : 0 < V) (hπ_lt : πMinus < πPlus)
    (hc1 : -1 < c) (hc2 : c < -(πPlus - πMinus)) :
    0 < binaryDrift πPlus πMinus V c ∧
      paperRawBinaryDrift (πPlus - πMinus) V c < 0 :=
  ⟨binaryDrift_pos_of_lt_neg_pi hπ hV hπ_lt hc1 hc2,
   paperRawBinaryDrift_neg_of_lt_neg_pi hV (sub_pos.mpr hπ_lt) hc1 hc2⟩

/-! ### Erratum 2: Difference evolution endpoints, `P₋` basin, and step-size bound `V ≤ 4` -/

/-- Counterexample to Theorem 2.1 Eq. (2.7) at the upper endpoint `P₊(0) = 1`: for `π₊ = 3 / 4`,
`π₋ = 1 / 4`, `V = 2`, the initial point `P₊(0) = 1` satisfies `π₋ < P₊(0) ≤ 1`, yet `P₊(k) = 1`
for all `k` and does not converge to `3 / 4`. -/
theorem erratum2_freqEvolPlus_one_ne_piPlus :
    (1 / 4 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      (∀ k : ℕ, freqEvolPlus (3 / 4) (1 / 4) 2 1 k = 1 ∧
        freqEvolPlus (3 / 4) (1 / 4) 2 1 k ≠ 3 / 4) ∧
      ¬ Filter.Tendsto (freqEvolPlus (3 / 4) (1 / 4) 2 1) Filter.atTop (nhds (3 / 4)) := by
  refine ⟨by norm_num, by norm_num, fun k ↦ ?_,
    freqEvolPlus_one_not_tendsto_piPlus (by norm_num) (by norm_num)⟩
  rw [freqEvolPlus_const_one]
  exact ⟨rfl, by norm_num⟩

/-- Counterexample to Theorem 2.1 Eq. (2.7) for `P₋`: for `π₊ = 3 / 4`, `π₋ = 1 / 4`, `V = 2`,
the initial point `P₋(0) = 7 / 8` satisfies `π₋ < P₋(0) ≤ 1`, yet `P₋(k)` converges to `1`
rather than `1 / 4`. -/
theorem erratum2_freqEvolMinus_upper_basin_tendsto_one :
    (1 / 4 : ℝ) < 7 / 8 ∧ (7 / 8 : ℝ) ≤ 1 ∧
      Filter.Tendsto (freqEvolMinus (3 / 4) (1 / 4) 2 (7 / 8)) Filter.atTop (nhds 1) ∧
      ¬ Filter.Tendsto (freqEvolMinus (3 / 4) (1 / 4) 2 (7 / 8))
        Filter.atTop (nhds (1 / 4)) := by
  have hlim : Filter.Tendsto (freqEvolMinus (3 / 4) (1 / 4) 2 (7 / 8))
      Filter.atTop (nhds 1) :=
    thm2_1_repulsive_minus (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, hlim, fun hpi ↦ ?_⟩
  have heq : (1 : ℝ) = 1 / 4 := tendsto_nhds_unique hlim hpi
  norm_num at heq

/-- Counterexample to Theorem 2.1 when `V > 4`: for `π₊ = 3 / 4`, `π₋ = 1 / 4`, `V = 64 > 0`, and
`p₀ = 3 / 8 ∈ (π₋, π₊)`, step `1` escapes `[0, 1]` to `69 / 64 > 1`, and the trajectory diverges
monotonically to `+∞` (failing to converge to `3 / 4`). -/
theorem erratum2_large_V_escapes_unit_interval :
    (3 / 8 : ℝ) ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) ∧
      freqEvolPlus (3 / 4) (1 / 4) 64 (3 / 8) 1 = 69 / 64 ∧
      freqEvolPlus (3 / 4) (1 / 4) 64 (3 / 8) 1 ∉ Set.Icc (0 : ℝ) 1 ∧
      Filter.Tendsto (freqEvolPlus (3 / 4) (1 / 4) 64 (3 / 8)) Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto (freqEvolPlus (3 / 4) (1 / 4) 64 (3 / 8))
        Filter.atTop (nhds (3 / 4)) := by
  set P := freqEvolPlus (3 / 4) (1 / 4) 64 (3 / 8)
  have hp1 : P 1 = 69 / 64 := by
    simp only [P, freqEvolPlus_succ, freqEvolPlus_zero, freqDriftPlus_apply]
    norm_num
  have hlower : ∀ k : ℕ, 69 / 64 + (15 / 16 : ℝ) * (k : ℝ) ≤ P (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero, zero_add]
      exact hp1.ge
    | succ k ih =>
      have hk0 : (0 : ℝ) ≤ (15 / 16 : ℝ) * (k : ℝ) := by positivity
      have hx : 69 / 64 ≤ P (k + 1) := by linarith
      have hdrift : (15 / 16 : ℝ) ≤ freqDriftPlus (3 / 4) (1 / 4) 64 (P (k + 1)) := by
        have hfac : freqDriftPlus (3 / 4) (1 / 4) 64 (P (k + 1)) =
            64 * P (k + 1) * (P (k + 1) - 1) *
              (P (k + 1) - 3 / 4) * (P (k + 1) - 1 / 4) := by
          rw [freqDriftPlus_apply]
          ring
        rw [hfac]
        have ha1 : (1 : ℝ) ≤ P (k + 1) := by linarith
        have ha2 : (5 / 64 : ℝ) ≤ P (k + 1) - 1 := by linarith
        have ha3 : (1 / 4 : ℝ) ≤ P (k + 1) - 3 / 4 := by linarith
        have ha4 : (3 / 4 : ℝ) ≤ P (k + 1) - 1 / 4 := by linarith
        have hprod : (64 : ℝ) * 1 * (5 / 64) * (1 / 4) * (3 / 4) ≤
            64 * P (k + 1) * (P (k + 1) - 1) *
              (P (k + 1) - 3 / 4) * (P (k + 1) - 1 / 4) := by
          gcongr
        linarith
      change 69 / 64 + (15 / 16 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
        P (k + 1) + freqDriftPlus (3 / 4) (1 / 4) 64 (P (k + 1))
      push_cast
      linarith
  have hshift_top : Filter.Tendsto (fun k : ℕ ↦ P (k + 1)) Filter.atTop Filter.atTop := by
    have hlin : Filter.Tendsto (fun k : ℕ ↦ 69 / 64 + (15 / 16 : ℝ) * (k : ℝ))
        Filter.atTop Filter.atTop :=
      tendsto_const_nhds.add_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    exact Filter.tendsto_atTop_mono hlower hlin
  have htop : Filter.Tendsto P Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hshift_top
  refine ⟨⟨by norm_num, by norm_num⟩, hp1, ?_, htop, ?_⟩
  · rw [hp1, Set.mem_Icc]
    norm_num
  · exact not_tendsto_nhds_of_tendsto_atTop htop (3 / 4)

/-- Step-size counterexample below `0`: for `π₊ = 3 / 4`, `π₋ = 1 / 4`, `V = 64`, and
`p₀ = 1 / 8 ∈ (0, π₋)`, step `1` jumps to `-27 / 64 < 0`, leaving `[0, 1]`. -/
theorem erratum2_large_V_jumps_below_zero :
    (1 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
      freqEvolPlus (3 / 4) (1 / 4) 64 (1 / 8) 1 = -27 / 64 ∧
      freqEvolPlus (3 / 4) (1 / 4) 64 (1 / 8) 1 < 0 := by
  have hp1 : freqEvolPlus (3 / 4) (1 / 4) 64 (1 / 8) 1 = -27 / 64 := by
    simp only [freqEvolPlus_succ, freqEvolPlus_zero, freqDriftPlus_apply]
    norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, hp1, ?_⟩
  rw [hp1]
  norm_num

/-! ### Erratum 3: Binary difference evolution repulsive zone and limit (Eq. (2.11)) -/

/-- Counterexample to the source interval condition `0 < C(0) < -π` in Eq. (2.11): whenever
`0 < π₋ < π₊`, `0 < π < π₊` for `π = π₊ - π₋`, so `{c : ℝ | 0 < c ∧ c < -π}` is empty. -/
theorem erratum3_empty_source_interval {πPlus πMinus : ℝ}
    (hπMinus : 0 < πMinus) (hπ : πMinus < πPlus) :
    0 < πPlus - πMinus ∧ πPlus - πMinus < πPlus ∧
      ¬ ∃ c : ℝ, 0 < c ∧ c < -(πPlus - πMinus) := by
  refine ⟨sub_pos.mpr hπ, sub_lt_self πPlus hπMinus, ?_⟩
  rintro ⟨c, hc1, hc2⟩
  linarith

/-- Counterexample to Theorem 2.2 Eq. (2.11): for `π₊ = 3 / 4`, `π₋ = 1 / 4`, `V = 2`, and
`c₀ = -3 / 4 ∈ (-1, -π)`, `binaryEvol` converges to `-1` and does not converge to `0`. -/
theorem erratum3_repulsive_binaryEvol_tendsto_neg_one :
    (-1 : ℝ) < -3 / 4 ∧ (-3 / 4 : ℝ) < -(3 / 4 - 1 / 4) ∧
      Filter.Tendsto (binaryEvol (3 / 4) (1 / 4) 2 (-3 / 4)) Filter.atTop (nhds (-1)) ∧
      ¬ Filter.Tendsto (binaryEvol (3 / 4) (1 / 4) 2 (-3 / 4)) Filter.atTop (nhds 0) :=
  ⟨by norm_num, by norm_num,
   thm2_2_repulsive (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num) (by norm_num),
   binaryEvol_repulsive_not_tendsto_zero (by norm_num) (by norm_num) (by norm_num)
     (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### Erratum 4: Conditional expectation sign in Eqs. (4.8) and (6.6) -/

/-- Counterexample to the printed sign `V±(p±) := p± ∓ V±(p±)` in Eqs. (4.8) and (6.6): for
`π₊ = 3 / 4`, `π₋ = 1 / 4`, `V = 2`, `p₊ = 1 / 2`, `p₋ = 1 / 2`, the raw sum equals
`1 - 1 / 16 ≠ 1`, whereas `freqCondMeanPlus + freqCondMeanMinus = 1`. -/
theorem erratum4_paperRawCondMean_violates_balance :
    paperRawCondMeanPlus (3 / 4) (1 / 4) 2 (1 / 2) +
        (1 / 2 + freqDriftMinus (3 / 4) (1 / 4) 2 (1 / 2)) = 1 - 1 / 16 ∧
      paperRawCondMeanPlus (3 / 4) (1 / 4) 2 (1 / 2) +
        (1 / 2 + freqDriftMinus (3 / 4) (1 / 4) 2 (1 / 2)) ≠ 1 ∧
      freqCondMeanPlus (3 / 4) (1 / 4) 2 (1 / 2) +
        freqCondMeanMinus (3 / 4) (1 / 4) 2 (1 / 2) = 1 := by
  have hraw : paperRawCondMeanPlus (3 / 4) (1 / 4) 2 (1 / 2) +
      (1 / 2 + freqDriftMinus (3 / 4) (1 / 4) 2 (1 / 2)) = 1 - 1 / 16 := by
    simp only [paperRawCondMeanPlus_apply, freqDriftPlus_apply, freqDriftMinus_apply]
    norm_num
  refine ⟨hraw, ?_, freqCondMeanPlus_add_freqCondMeanMinus (by norm_num) (by norm_num)⟩
  rw [hraw]
  norm_num

/-- On the nontrivial Bernoulli probability space `Bool` with success probability
`freqCondMeanPlus (3 / 4) (1 / 4) 2 (1 / 2) = 17 / 32`, the sample expectation equals `17 / 32`,
disagreeing with `paperRawCondMeanPlus (3 / 4) (1 / 4) 2 (1 / 2) = 15 / 32`. -/
theorem erratum4_paperRawCondMeanPlus_ne_expectation :
    let q : ℝ := freqCondMeanPlus (3 / 4) (1 / 4) 2 (1 / 2)
    let μ : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q)
    (∫ b : Bool, (if b then (1 : ℝ) else 0) ∂μ) = 17 / 32 ∧
      paperRawCondMeanPlus (3 / 4) (1 / 4) 2 (1 / 2) = 15 / 32 ∧
      (∫ b : Bool, (if b then (1 : ℝ) else 0) ∂μ) ≠
        paperRawCondMeanPlus (3 / 4) (1 / 4) 2 (1 / 2) := by
  intro q μ
  have hq : q = 17 / 32 := by
    simp only [q, freqCondMeanPlus_apply, freqDriftPlus_apply]
    norm_num
  have hint : (∫ b : Bool, (if b then (1 : ℝ) else 0) ∂μ) = 17 / 32 := by
    dsimp only [μ]
    rw [ProbabilityTheory.integral_bernoulliMeasure,
      Set.projIcc_of_mem zero_le_one (by rw [hq]; norm_num)]
    simp only [smul_eq_mul, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero, hq]
  have hraw : paperRawCondMeanPlus (3 / 4) (1 / 4) 2 (1 / 2) = 15 / 32 := by
    simp only [paperRawCondMeanPlus_apply, freqDriftPlus_apply]
    norm_num
  refine ⟨hint, hraw, ?_⟩
  rw [hint, hraw]
  norm_num

/-! ### Erratum 5: Section 5 classifiers, step-size sum, Eq. (5.7), and Theorem 3.2(II) -/

/-- Counterexample to Eq. (5.5): for `π₊ = 3 / 4`, `π₋ = 1 / 4` (`π = 1 / 2`), `V = 4`, and
`c = 0 ∈ (-π, 1)`, the classifier `Λ₊(0)` equals `1 / 2 > 0`, falsifying `Λ₊(c) < 0` on
`(-π, 1)`. -/
theorem erratum5_paperAttrClassifier_pos_at_zero :
    (0 : ℝ) ∈ Set.Ioo (-(3 / 4 - 1 / 4 : ℝ)) 1 ∧
      paperAttrClassifier (3 / 4 - 1 / 4) 4 0 = 1 / 2 ∧
      0 < paperAttrClassifier (3 / 4 - 1 / 4) 4 0 ∧
      ¬ (paperAttrClassifier (3 / 4 - 1 / 4) 4 0 < 0) := by
  have hval : paperAttrClassifier (3 / 4 - 1 / 4) 4 0 = 1 / 2 := by
    rw [paperAttrClassifier_apply]
    norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, hval, ?_, ?_⟩ <;> rw [hval] <;> norm_num

/-- Counterexample to Eq. (5.1): for `a = 2`, the squared step-size sum
`∑' k : ℕ, (2 / ((k : ℝ) + 1)) ^ 2` equals `4 * (Real.pi ^ 2 / 6)` rather than
`2 * (Real.pi ^ 2 / 6)`. -/
theorem erratum5_stepSize_sq_tsum_ne :
    (∑' k : ℕ, (2 / ((k : ℝ) + 1)) ^ 2) = 4 * (Real.pi ^ 2 / 6) ∧
      (∑' k : ℕ, (2 / ((k : ℝ) + 1)) ^ 2) ≠ 2 * (Real.pi ^ 2 / 6) := by
  have hshift : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h0 : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)
        (Real.pi ^ 2 / 6 + ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2) := by
      simpa using hasSum_zeta_two
    have h1 := (hasSum_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h0
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hmul : HasSum (fun k : ℕ ↦ (2 / ((k : ℝ) + 1)) ^ 2) (4 * (Real.pi ^ 2 / 6)) := by
    have h := hshift.mul_left 4
    refine h.congr_fun fun k ↦ ?_
    rw [div_pow]
    ring
  have htsum : (∑' k : ℕ, (2 / ((k : ℝ) + 1)) ^ 2) = 4 * (Real.pi ^ 2 / 6) := hmul.tsum_eq
  refine ⟨htsum, ?_⟩
  rw [htsum]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- Counterexample to Nevelson–Hasminskii condition Eq. (5.7) in Theorem 3.1: for `h ≥ 1`, if
some `c ∈ [u, v]` satisfies `1 / h ≤ c - c₀ ≤ h`, there is no nonnegative function `Λ₀`
satisfying `Λ₀(c)(c - c₀) < 0` on `1 / h ≤ |c - c₀| ≤ h`. -/
theorem erratum5_nonneg_lyapunov_unsatisfiable {u v c₀ h : ℝ}
    (hh : 1 ≤ h) (hc : ∃ c ∈ Set.Icc u v, 1 / h ≤ c - c₀ ∧ c - c₀ ≤ h) :
    (¬ ∃ Λ₀ : ℝ → ℝ, (∀ c ∈ Set.Icc u v, 0 ≤ Λ₀ c) ∧
      ∀ c ∈ Set.Icc u v, 1 / h ≤ |c - c₀| → |c - c₀| ≤ h → Λ₀ c * (c - c₀) < 0) ∧
    (¬ ∃ Λ₀ : ℝ → ℝ, (∀ c, 0 ≤ Λ₀ c) ∧
      ∀ c, 1 / h ≤ |c - c₀| → |c - c₀| ≤ h → Λ₀ c * (c - c₀) < 0) := by
  obtain ⟨c, hc_mem, hc1, hc2⟩ := hc
  have hh_pos : 0 < h := by linarith
  have hdiff_pos : 0 < c - c₀ := lt_of_lt_of_le (one_div_pos.mpr hh_pos) hc1
  have habs : |c - c₀| = c - c₀ := abs_of_pos hdiff_pos
  have h1 : 1 / h ≤ |c - c₀| := habs.symm ▸ hc1
  have h2 : |c - c₀| ≤ h := habs.symm ▸ hc2
  refine ⟨?_, ?_⟩
  · rintro ⟨Λ₀, hnonneg, hneg⟩
    have h0 : 0 ≤ Λ₀ c := hnonneg c hc_mem
    have hlt : Λ₀ c * (c - c₀) < 0 := hneg c hc_mem h1 h2
    have hge : 0 ≤ Λ₀ c * (c - c₀) := mul_nonneg h0 hdiff_pos.le
    linarith
  · rintro ⟨Λ₀, hnonneg, hneg⟩
    have h0 : 0 ≤ Λ₀ c := hnonneg c
    have hlt : Λ₀ c * (c - c₀) < 0 := hneg c h1 h2
    have hge : 0 ≤ Λ₀ c * (c - c₀) := mul_nonneg h0 hdiff_pos.le
    linarith

/-- Interior-point corollary for Eq. (5.7): whenever `u < c₀ < v` and `h ≥ max 1 (1 / (v - c₀))`,
the point `c = c₀ + 1 / h` lies in `[u, v]` with `1 / h ≤ c - c₀ ≤ h`, refuting Eq. (5.7). -/
theorem erratum5_nonneg_lyapunov_unsatisfiable_of_interior {u v c₀ : ℝ} (h : ℝ)
    (hu : u < c₀) (hv : c₀ < v) (hh1 : 1 ≤ h) (hh2 : 1 / (v - c₀) ≤ h) :
    ¬ ∃ Λ₀ : ℝ → ℝ, (∀ c ∈ Set.Icc u v, 0 ≤ Λ₀ c) ∧
      ∀ c ∈ Set.Icc u v, 1 / h ≤ |c - c₀| → |c - c₀| ≤ h → Λ₀ c * (c - c₀) < 0 := by
  have hh_pos : 0 < h := by linarith
  have hv_pos : 0 < v - c₀ := sub_pos.mpr hv
  have hinv_pos : 0 < 1 / h := one_div_pos.mpr hh_pos
  have hinv_le_one : 1 / h ≤ 1 := by
    rw [one_div_le hh_pos zero_lt_one, div_one]
    exact hh1
  have hinv_le_v : 1 / h ≤ v - c₀ := (one_div_le hh_pos hv_pos).mpr hh2
  have hinv_le_h : 1 / h ≤ h := le_trans hinv_le_one hh1
  refine (erratum5_nonneg_lyapunov_unsatisfiable hh1 ⟨c₀ + 1 / h, ⟨?_, ?_⟩, ?_, ?_⟩).1
  · linarith
  · linarith
  · simp
  · simp only [add_sub_cancel_left]
    exact hinv_le_h

/-- Counterexample to Theorem 3.2(II) Eq. (5.9): for `π₊ = 3 / 4`, `π₋ = 1 / 4`, `V = 2`,
`a = 1`, and `c₀ = -3 / 4 ∈ (-1, -π)`, the zero-noise DMD trajectory `zeroNoiseSaBinary`
remains inside `(-1, -π)` for all `k` and converges to `-1` rather than `0`. -/
theorem erratum5_repulsive_zero_noise_sa_tendsto_neg_one :
    (-3 / 4 : ℝ) ∈ Set.Ioo (-1 : ℝ) (-(3 / 4 - 1 / 4)) ∧
      (∀ k : ℕ, zeroNoiseSaBinary (3 / 4) (1 / 4) 2 1 (-3 / 4) k ∈
        Set.Ioo (-1 : ℝ) (-(3 / 4 - 1 / 4))) ∧
      Filter.Tendsto (zeroNoiseSaBinary (3 / 4) (1 / 4) 2 1 (-3 / 4))
        Filter.atTop (nhds (-1)) ∧
      ¬ Filter.Tendsto (zeroNoiseSaBinary (3 / 4) (1 / 4) 2 1 (-3 / 4))
        Filter.atTop (nhds 0) := by
  set C := zeroNoiseSaBinary (3 / 4) (1 / 4) 2 1 (-3 / 4)
  have hdrift_eq : ∀ c : ℝ,
      binaryDrift (3 / 4) (1 / 4) 2 c =
        (1 / 4) * (1 - c) * (1 + c) * (c + 1 / 2) * (c - 1 / 2) := by
    intro c
    rw [binaryDrift_eq (by norm_num)]
    ring
  have hmem : ∀ k : ℕ, C k ∈ Set.Ioo (-1 : ℝ) (-(3 / 4 - 1 / 4)) := by
    intro k
    induction k with
    | zero =>
      simp only [C, zeroNoiseSaBinary_zero, Set.mem_Ioo]
      norm_num
    | succ k ih =>
      have hk1 : -1 < C k := ih.1
      have hk2 : C k < -1 / 2 := by linarith [ih.2]
      have hpos_drift : 0 < binaryDrift (3 / 4) (1 / 4) 2 (C k) :=
        binaryDrift_pos_of_lt_neg_pi (by norm_num) (by norm_num) (by norm_num) hk1 ih.2
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hstep_pos : 0 < (1 / ((k : ℝ) + 1)) * binaryDrift (3 / 4) (1 / 4) 2 (C k) :=
        mul_pos (one_div_pos.mpr hk_pos) hpos_drift
      have hsucc : C (k + 1) =
          C k - (1 / ((k : ℝ) + 1)) * binaryDrift (3 / 4) (1 / 4) 2 (C k) :=
        zeroNoiseSaBinary_succ (3 / 4) (1 / 4) 2 1 (-3 / 4) k
      have hupper : C (k + 1) < -(3 / 4 - 1 / 4 : ℝ) := by
        rw [hsucc]
        linarith [ih.2]
      have hfac : C (k + 1) + 1 =
          (1 + C k) * (1 - (1 / ((k : ℝ) + 1)) *
            ((1 / 4) * (1 - C k) * (-(C k + 1 / 2)) * (-(C k - 1 / 2)))) := by
        rw [hsucc, hdrift_eq (C k)]
        ring
      have h1k_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [one_div_le hk_pos zero_lt_one, div_one]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have ha1 : 0 < 1 - C k := by linarith
      have ha2 : 1 - C k < 2 := by linarith
      have hb1 : 0 < -(C k + 1 / 2) := by linarith
      have hb2 : -(C k + 1 / 2) < 1 / 2 := by linarith
      have hc1 : 0 < -(C k - 1 / 2) := by linarith
      have hc2 : -(C k - 1 / 2) < 3 / 2 := by linarith
      have hprod_lt : (1 / 4 : ℝ) * (1 - C k) * (-(C k + 1 / 2)) * (-(C k - 1 / 2)) < 3 / 8 := by
        have h1 : (1 / 4 : ℝ) * (1 - C k) * (-(C k + 1 / 2)) * (-(C k - 1 / 2)) <
            (1 / 4 : ℝ) * 2 * (1 / 2) * (3 / 2) := by
          gcongr
        linarith
      have hcoeff_pos : 0 < 1 - (1 / ((k : ℝ) + 1)) *
          ((1 / 4) * (1 - C k) * (-(C k + 1 / 2)) * (-(C k - 1 / 2))) := by
        have hmul_le : (1 / ((k : ℝ) + 1)) *
            ((1 / 4) * (1 - C k) * (-(C k + 1 / 2)) * (-(C k - 1 / 2))) ≤
            1 * ((1 / 4) * (1 - C k) * (-(C k + 1 / 2)) * (-(C k - 1 / 2))) :=
          mul_le_mul_of_nonneg_right h1k_le (by positivity)
        linarith
      have hlower : -1 < C (k + 1) := by
        have hpos1 : 0 < (1 + C k) * (1 - (1 / ((k : ℝ) + 1)) *
            ((1 / 4) * (1 - C k) * (-(C k + 1 / 2)) * (-(C k - 1 / 2)))) :=
          mul_pos (by linarith) hcoeff_pos
        linarith
      exact ⟨hlower, hupper⟩
  have hanti : StrictAnti C := by
    refine strictAnti_nat_of_succ_lt fun k ↦ ?_
    have hk := hmem k
    have hpos_drift : 0 < binaryDrift (3 / 4) (1 / 4) 2 (C k) :=
      binaryDrift_pos_of_lt_neg_pi (by norm_num) (by norm_num) (by norm_num) hk.1 hk.2
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsucc : C (k + 1) =
        C k - (1 / ((k : ℝ) + 1)) * binaryDrift (3 / 4) (1 / 4) 2 (C k) :=
      zeroNoiseSaBinary_succ (3 / 4) (1 / 4) 2 1 (-3 / 4) k
    rw [hsucc]
    linarith [mul_pos (one_div_pos.mpr hk_pos) hpos_drift]
  have hbdd : BddBelow (Set.range C) := ⟨-1, by rintro _ ⟨k, rfl⟩; exact (hmem k).1.le⟩
  set L : ℝ := ⨅ k, C k
  have hL_lim : Filter.Tendsto C Filter.atTop (nhds L) := tendsto_atTop_ciInf hanti.antitone hbdd
  have hL_ge : -1 ≤ L := le_ciInf fun k ↦ (hmem k).1.le
  have hL_eq : L = -1 := by
    by_contra hne
    have hL_gt : -1 < L := lt_of_le_of_ne hL_ge (Ne.symm hne)
    have h1L_pos : 0 < 1 + L := by linarith
    set δ : ℝ := (1 / 4) * (1 + L) * (1 / 4)
    have hδ_pos : 0 < δ := by positivity
    have hdrift_ge : ∀ k : ℕ, δ ≤ binaryDrift (3 / 4) (1 / 4) 2 (C k) := by
      intro k
      have hk_le0 : C k ≤ -3 / 4 := by
        simpa [C] using hanti.antitone (Nat.zero_le k)
      have hL_le_k : L ≤ C k := ciInf_le hbdd k
      rw [hdrift_eq (C k)]
      have hfac2 : (1 / 4 : ℝ) * (1 - C k) * (1 + C k) * (C k + 1 / 2) * (C k - 1 / 2) =
          ((1 / 4) * (1 + C k) * (-(C k + 1 / 2))) * ((1 - C k) * (-(C k - 1 / 2))) := by
        ring
      rw [hfac2]
      have h1k : 1 + L ≤ 1 + C k := by linarith
      have h2k : (1 / 4 : ℝ) ≤ -(C k + 1 / 2) := by linarith
      have h1c_nonneg : 0 ≤ (1 / 4 : ℝ) * (1 + C k) := by linarith
      have hleft : δ ≤ (1 / 4) * (1 + C k) * (-(C k + 1 / 2)) := by
        dsimp only [δ]
        gcongr
      have hleft_nonneg : 0 ≤ (1 / 4 : ℝ) * (1 + C k) * (-(C k + 1 / 2)) := by linarith
      have hright : (1 : ℝ) ≤ (1 - C k) * (-(C k - 1 / 2)) := by nlinarith
      calc δ = δ * 1 := (mul_one δ).symm
        _ ≤ ((1 / 4) * (1 + C k) * (-(C k + 1 / 2))) * ((1 - C k) * (-(C k - 1 / 2))) :=
            mul_le_mul hleft hright zero_le_one hleft_nonneg
    have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 / 4) / δ := by
      intro N
      have hterm : ∀ k : ℕ, δ * ((1 : ℝ) / ((k : ℝ) + 1)) ≤ C k - C (k + 1) := by
        intro k
        have hsucc : C (k + 1) =
            C k - (1 / ((k : ℝ) + 1)) * binaryDrift (3 / 4) (1 / 4) 2 (C k) :=
          zeroNoiseSaBinary_succ (3 / 4) (1 / 4) 2 1 (-3 / 4) k
        rw [hsucc]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 : δ * ((1 : ℝ) / ((k : ℝ) + 1)) ≤
            binaryDrift (3 / 4) (1 / 4) 2 (C k) * ((1 : ℝ) / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (hdrift_ge k) (one_div_nonneg.mpr hk_pos.le)
        linarith
      have htel : ∑ k ∈ Finset.range N, (C k - C (k + 1)) = C 0 - C N :=
        Finset.sum_range_sub' C N
      have hN_gt : -1 < C N := (hmem N).1
      have hC0 : C 0 = -3 / 4 := rfl
      have hsum_mul : δ * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) < 1 / 4 := by
        calc δ * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)
            = ∑ k ∈ Finset.range N, δ * ((1 : ℝ) / ((k : ℝ) + 1)) := Finset.mul_sum _ _ _
          _ ≤ ∑ k ∈ Finset.range N, (C k - C (k + 1)) :=
              Finset.sum_le_sum fun k _ ↦ hterm k
          _ = C 0 - C N := htel
          _ < 1 / 4 := by linarith
      exact (le_div_iff₀' hδ_pos).mpr hsum_mul.le
    have hsumm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) :=
      summable_of_sum_range_le (fun k ↦ by positivity) hsum_le
    have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hsumm
    exact Real.not_summable_one_div_natCast hharm
  rw [hL_eq] at hL_lim
  refine ⟨⟨by norm_num, by norm_num⟩, hmem, hL_lim, fun h0 ↦ ?_⟩
  have heq : (-1 : ℝ) = 0 := tendsto_nhds_unique hL_lim h0
  norm_num at heq

/-! ### Erratum 6: Section 7 unstandardized variance and Dynkin integral upper limit -/

/-- Counterexample to Eqs. (7.1)+(7.4): for `π₊ = 3 / 4`, `π₋ = 1 / 4`, `V = 2`, `c = 0`, we have
`σ^2(0) = 255 / 256 ∈ (0, 1)`, so for `φ(x) = x ^ 2` the unstandardized second-order generator
term `(1 / 2) σ(0)^4 φ''(0) = (255 / 256)^2` disagrees with `(1 / 2) σ(0)^2 φ''(0) = 255 / 256`.
-/
theorem erratum6_unstandardized_diffusion_coeff_ne :
    binaryDiffCoeffSq (3 / 4) (1 / 4) 2 0 = 255 / 256 ∧
      0 < binaryDiffCoeffSq (3 / 4) (1 / 4) 2 0 ∧
      binaryDiffCoeffSq (3 / 4) (1 / 4) 2 0 < 1 ∧
      (1 / 2 : ℝ) * binaryDiffCoeffSq (3 / 4) (1 / 4) 2 0 ^ 2 * 2 = (255 / 256 : ℝ) ^ 2 ∧
      (1 / 2 : ℝ) * binaryDiffCoeffSq (3 / 4) (1 / 4) 2 0 * 2 = 255 / 256 ∧
      (1 / 2 : ℝ) * binaryDiffCoeffSq (3 / 4) (1 / 4) 2 0 ^ 2 * 2 ≠
        (1 / 2 : ℝ) * binaryDiffCoeffSq (3 / 4) (1 / 4) 2 0 * 2 := by
  have hsq : binaryDiffCoeffSq (3 / 4) (1 / 4) 2 0 = 255 / 256 := by
    rw [binaryDiffCoeffSq_apply, binaryCondMean_apply, binaryDrift_eq (by norm_num)]
    norm_num
  refine ⟨hsq, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hsq] <;> norm_num

/-- General form of the Section 7 unstandardized diffusion-coefficient discrepancy: on `(-1, 1)`
under admissible parameters, whenever `V(c) ≠ 0`, `0 < σ^2(c) < 1`, so `σ^4(c) ≠ σ^2(c)`. -/
theorem erratum6_unstandardized_diffusion_coeff_ne_of_mem_Ioo {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus)
    (hc : c ∈ Set.Ioo (-1) 1) (hVc : binaryCondMean πPlus πMinus V c ≠ 0) :
    0 < binaryDiffCoeffSq πPlus πMinus V c ∧
      binaryDiffCoeffSq πPlus πMinus V c < 1 ∧
      (1 / 2 : ℝ) * binaryDiffCoeffSq πPlus πMinus V c ^ 2 * 2 ≠
        (1 / 2 : ℝ) * binaryDiffCoeffSq πPlus πMinus V c * 2 := by
  have hpos : 0 < binaryDiffCoeffSq πPlus πMinus V c :=
    binaryDiffCoeffSq_pos hπ hV0 hV4 hπMinus hπ_lt hc
  have hVc_sq : 0 < binaryCondMean πPlus πMinus V c ^ 2 := sq_pos_of_ne_zero hVc
  have hlt1 : binaryDiffCoeffSq πPlus πMinus V c < 1 := by
    rw [binaryDiffCoeffSq_apply]
    linarith
  refine ⟨hpos, hlt1, fun heq ↦ ?_⟩
  have hsq_eq : binaryDiffCoeffSq πPlus πMinus V c ^ 2 = binaryDiffCoeffSq πPlus πMinus V c := by
    linarith
  nlinarith

private lemma intervalIntegral_dynkin_const_on_Ico {a b c : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ∀ s ∈ Set.Ico a b, f s = c) :
    (∫ s in a..b, f s) = (b - a) * c := by
  have hae : ∀ᵐ s ∂volume, s ∈ Ι a b → f s = c := by
    rw [Set.uIoc_of_le hab]
    have hne : ({a, b} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact (Set.Finite.insert a (Set.finite_singleton b)).measure_zero volume
    filter_upwards [hne] with s hs hsIoc
    have hsb : s ≠ b := fun h ↦ hs (by simp [h])
    exact hf s ⟨hsIoc.1.le, lt_of_le_of_ne hsIoc.2 hsb⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]

private lemma intervalIntegrable_dynkin_const_on_Ico {a b c : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ∀ s ∈ Set.Ico a b, f s = c) :
    IntervalIntegrable f volume a b := by
  refine IntervalIntegrable.congr_ae (f := fun _ ↦ c) intervalIntegrable_const ?_
  change ∀ᵐ s ∂(volume.restrict (Ι a b)), c = f s
  rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
  have hne : ({a, b} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact (Set.Finite.insert a (Set.finite_singleton b)).measure_zero volume
  filter_upwards [hne] with s hs hsu
  have hsb : s ≠ b := fun h ↦ hs (by simp [h])
  exact (hf s ⟨hsu.1.le, lt_of_le_of_ne hsu.2 hsb⟩).symm

/-- Counterexample to Eq. (7.7): for `N = 2` and `t = 1` (and `t = 1 / 2`), the printed integral
upper limit `N ⌊t / N⌋` equals `0` whereas `⌊Nt⌋ / N` equals `1` (resp. `1 / 2`). Moreover, on the
nontrivial Bernoulli space `(Bool, ProbabilityTheory.bernoulliMeasure true false ⟨17 / 32, _⟩)`,
the unamended Dynkin process `paperDynkinProcess 2 id 1` has expectation `1 / 32 ≠ 0`, whereas
`correctedDynkinProcess 2 φ 1` has expectation `0` for every test function `φ`. -/
theorem erratum6_dynkin_upper_limit_ne :
    (2 : ℝ) * (Nat.floor ((1 : ℝ) / (2 : ℝ)) : ℝ) = 0 ∧
      (Nat.floor ((2 : ℝ) * (1 : ℝ)) : ℝ) / (2 : ℝ) = 1 ∧
      (2 : ℝ) * (Nat.floor ((1 : ℝ) / (2 : ℝ)) : ℝ) ≠
        (Nat.floor ((2 : ℝ) * (1 : ℝ)) : ℝ) / (2 : ℝ) ∧
      (2 : ℝ) * (Nat.floor ((1 / 2 : ℝ) / (2 : ℝ)) : ℝ) = 0 ∧
      (Nat.floor ((2 : ℝ) * (1 / 2 : ℝ)) : ℝ) / (2 : ℝ) = 1 / 2 ∧
      (2 : ℝ) * (Nat.floor ((1 / 2 : ℝ) / (2 : ℝ)) : ℝ) ≠
        (Nat.floor ((2 : ℝ) * (1 / 2 : ℝ)) : ℝ) / (2 : ℝ) ∧
      (let μ : Measure Bool :=
        ProbabilityTheory.bernoulliMeasure true false ⟨17 / 32, by norm_num⟩
       (∫ b : Bool, paperDynkinProcess 2 id 1 b ∂μ) = 1 / 32 ∧
       (∫ b : Bool, paperDynkinProcess 2 id 1 b ∂μ) ≠ 0 ∧
       ∀ φ : ℝ → ℝ, (∫ b : Bool, correctedDynkinProcess 2 φ 1 b ∂μ) = 0) := by
  have hfl1 : Nat.floor ((1 : ℝ) / (2 : ℝ)) = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hfl2 : Nat.floor ((2 : ℝ) * (1 : ℝ)) = 2 := by
    rw [show (2 : ℝ) * (1 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Nat.floor_natCast]
  have hfl3 : Nat.floor ((1 / 2 : ℝ) / (2 : ℝ)) = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hfl4 : Nat.floor ((2 : ℝ) * (1 / 2 : ℝ)) = 1 := by
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) from by norm_num, Nat.floor_natCast]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfl1]; norm_num
  · rw [hfl2]; norm_num
  · rw [hfl1, hfl2]; norm_num
  · rw [hfl3]; norm_num
  · rw [hfl4]; norm_num
  · rw [hfl3, hfl4]; norm_num
  intro μ
  have hint_bool : ∀ f : Bool → ℝ,
      (∫ b : Bool, f b ∂μ) = (17 / 32) * f true + (15 / 32) * f false := fun f ↦ by
    dsimp only [μ]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    ring
  have hpaper_pt : ∀ b : Bool,
      paperDynkinProcess 2 id 1 b = (if b then (1 : ℝ) else 0) - 1 / 2 := by
    intro b
    rw [paperDynkinProcess_apply]
    have hul : ((2 : ℕ) : ℝ) * (Nat.floor ((1 : ℝ) / ((2 : ℕ) : ℝ)) : ℝ) = 0 := by
      have hf0 : Nat.floor ((1 : ℝ) / ((2 : ℕ) : ℝ)) = 0 :=
        Nat.floor_eq_zero.mpr (by norm_num)
      rw [hf0]
      norm_num
    rw [hul, intervalIntegral.integral_same, sub_zero]
    have hf2 : Nat.floor (((2 : ℕ) : ℝ) * (1 : ℝ)) = 2 := by
      rw [show ((2 : ℕ) : ℝ) * (1 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Nat.floor_natCast]
    simp only [id_eq, dynkinContTimeState_apply, hf2, mul_zero, Nat.floor_zero,
      dynkinBernoulliState_zero, dynkinBernoulliState_succ]
  have hpaper_int : (∫ b : Bool, paperDynkinProcess 2 id 1 b ∂μ) = 1 / 32 := by
    simp_rw [hpaper_pt]
    rw [hint_bool]
    norm_num
  refine ⟨hpaper_int, by rw [hpaper_int]; norm_num, fun φ ↦ ?_⟩
  have hgen0 : dynkinNormGenerator 2 φ (1 / 2) =
      2 * ((17 / 32) * φ 1 + (15 / 32) * φ 0 - φ (1 / 2)) := by
    have hq : freqCondMeanPlus (3 / 4) (1 / 4) 2 (1 / 2) = 17 / 32 := by
      simp only [freqCondMeanPlus_apply, freqDriftPlus_apply]
      norm_num
    rw [dynkinNormGenerator_apply, hq]
    ring
  have hgen1 : ∀ b : Bool, dynkinNormGenerator 2 φ (dynkinBernoulliState 1 b) = 0 := by
    intro b
    cases b
    · have hq0 : freqCondMeanPlus (3 / 4) (1 / 4) 2 0 = 0 := by
        simp only [freqCondMeanPlus_apply, freqDriftPlus_zero, add_zero]
      simp only [dynkinNormGenerator_apply, dynkinBernoulliState_succ, Bool.false_eq_true,
        ↓reduceIte, hq0]
      ring
    · have hq1 : freqCondMeanPlus (3 / 4) (1 / 4) 2 1 = 1 := by
        simp only [freqCondMeanPlus_apply, freqDriftPlus_one, add_zero]
      simp only [dynkinNormGenerator_apply, dynkinBernoulliState_succ, ↓reduceIte, hq1]
      ring
  have hcorr_pt : ∀ b : Bool,
      correctedDynkinProcess 2 φ 1 b =
        φ (if b then (1 : ℝ) else 0) - ((17 / 32) * φ 1 + (15 / 32) * φ 0) := by
    intro b
    rw [correctedDynkinProcess_apply]
    have hf2 : Nat.floor (((2 : ℕ) : ℝ) * (1 : ℝ)) = 2 := by
      rw [show ((2 : ℕ) : ℝ) * (1 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Nat.floor_natCast]
    have hul : (Nat.floor (((2 : ℕ) : ℝ) * (1 : ℝ)) : ℝ) / ((2 : ℕ) : ℝ) = 1 := by
      rw [hf2]
      norm_num
    rw [hul]
    have hf0 : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2),
        dynkinNormGenerator 2 φ (dynkinContTimeState 2 s b) = dynkinNormGenerator 2 φ (1 / 2) := by
      intro s hs
      have hfl : Nat.floor (((2 : ℕ) : ℝ) * s) = 0 := by
        rw [Nat.floor_eq_zero]
        have hs2 : s < 1 / 2 := hs.2
        norm_num
        linarith
      rw [dynkinContTimeState_apply, hfl, dynkinBernoulliState_zero]
    have hf1 : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
        dynkinNormGenerator 2 φ (dynkinContTimeState 2 s b) = 0 := by
      intro s hs
      have hfl : Nat.floor (((2 : ℕ) : ℝ) * s) = 1 := by
        rw [Nat.floor_eq_iff (by positivity [hs.1])]
        norm_num
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [dynkinContTimeState_apply, hfl]
      exact hgen1 b
    have hint0 : (∫ s in (0 : ℝ)..(1 / 2),
        dynkinNormGenerator 2 φ (dynkinContTimeState 2 s b)) =
        (1 / 2) * dynkinNormGenerator 2 φ (1 / 2) := by
      rw [intervalIntegral_dynkin_const_on_Ico (by norm_num) _ hf0]
      ring
    have hint1 : (∫ s in (1 / 2 : ℝ)..1,
        dynkinNormGenerator 2 φ (dynkinContTimeState 2 s b)) = 0 := by
      rw [intervalIntegral_dynkin_const_on_Ico (by norm_num) _ hf1, mul_zero]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_dynkin_const_on_Ico (by norm_num) _ hf0)
      (intervalIntegrable_dynkin_const_on_Ico (by norm_num) _ hf1)
    rw [← hadj, hint0, hint1, add_zero, hgen0]
    have h0_eval : dynkinContTimeState 2 0 b = 1 / 2 := by
      simp [dynkinContTimeState_apply]
    have h1_eval : dynkinContTimeState 2 1 b = if b then 1 else 0 := by
      rw [dynkinContTimeState_apply, hf2]
      rfl
    rw [h0_eval, h1_eval]
    ring
  simp_rw [hcorr_pt]
  rw [hint_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

end Papers.arxiv_2008_03571
