module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Bordg, Hanna Lachnitt, Yijun He,
   "Certified Quantum Computation in Isabelle/HOL", arXiv:2012.13925v1,
   https://arxiv.org/abs/2012.13925v1, DOI: https://doi.org/10.1007/s10817-020-09584-7. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13925.PrisonersDilemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Unfair Version of the Quantum Prisoner's Dilemma

Formalization of Section 6 (*The Unfair Version of the Quantum Prisoner's Dilemma*) of Anthony
Bordg, Hanna Lachnitt, and Yijun He, *"Certified Quantum Computation in Isabelle/HOL"*
(`arXiv:2012.13925`, `main.tex`, lines 656–706), establishing the
paper's original counterexample to Eisert–Wilkens–Lewenstein's "miracle move" claim under
standard Lean axioms.

## Main definitions

- `miracleMat`: the miracle move `M̂ = Û(π / 2, π / 2)` (`main.tex:660`).
- `downToEarthMat`: Bob's classical "down-to-earth" move `Ê = Û(π / 2, 0)` (`main.tex:679-686`).

## Main results

- `downToEarthMat_apply`: `Ê = (1 / √2) [[1, 1], [-1, 1]]` (`main.tex:681-686`).
- `alicePayoff_miracle_classical`, `bobPayoff_miracle_classical`: Equations (1) and (2)
  (`main.tex:670-671`) giving `$_A(M̂, Û(θ, 0))` and `$_B(M̂, Û(θ, 0))` for all `γ, θ`.
- `alicePayoff_max_entangled_miracle_classical`, `bobPayoff_max_entangled_miracle_classical`,
  `payoff_diff_max_entangled_miracle_classical`: at `γ = π / 2`, `$_A = 3 - 2 sin θ`,
  `$_B = (1 + sin θ) / 2`, and `$_A - $_B = (5 / 2)(1 - sin θ)` with minimum `0` at `θ = π / 2`
  (`main.tex:673-678`).
- `miracle_vs_downToEarth_payoffs`, `not_miracle_move_guarantees_three`: refutation of the claim
  that `$_A(M̂, Û(θ, 0)) ≥ 3` and `$_B(M̂, Û(θ, 0)) ≤ 1 / 2` for all `θ ∈ [0, π]`
  (`main.tex:660-667`).
- `downToEarth_optimal_classical_response`, `downToEarth_strictly_better_classical_response`:
  `Ê` is Bob's unique optimal classical response against `M̂` (`main.tex:679-702`).
- `unfair_payoff_table`: complete verification of all 12 entries of the `4 × 3` payoff table
  for Alice in `{Ĉ, D̂, Q̂, M̂}` against Bob in `{Ĉ, D̂, Ê}` at `γ = π / 2` (`main.tex:690-701`).
-/

public section

namespace Papers.arxiv_2012_13925

open Matrix

/-- The miracle move `M̂ = Û(π / 2, π / 2)` (`main.tex:660`). -/
noncomputable abbrev miracleMat : Matrix Bool Bool ℂ :=
  strategyMatrix (Real.pi / 2) (Real.pi / 2)

/-- Bob's classical "down-to-earth" move `Ê = Û(π / 2, 0)` (`main.tex:679-686`). -/
noncomputable abbrev downToEarthMat : Matrix Bool Bool ℂ :=
  strategyMatrix (Real.pi / 2) 0

private theorem pi_div_two_div_two : Real.pi / 2 / 2 = Real.pi / 4 := by ring

/-- Explicit matrix entries `Ê = (1 / √2) [[1, 1], [-1, 1]]` (`main.tex:681-686`). -/
theorem downToEarthMat_apply (a b : Bool) :
    downToEarthMat a b =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        match a, b with
        | false, false => 1
        | false, true => 1
        | true, false => -1
        | true, true => 1 := by
  have hcos : Real.cos (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.cos_pi_div_four, Real.sqrt_div_self]
  have hsin : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sin_pi_div_four, Real.sqrt_div_self]
  rw [downToEarthMat, strategyMatrix_apply]
  cases a <;> cases b <;> simp [pi_div_two_div_two, hcos, hsin]

private theorem cos_pi_div_four_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sin_pi_div_four_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem norm_sq_real_imag (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private theorem half_angle_identities (θ : ℝ) :
    Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 ∧
      Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ ∧
      2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
  refine ⟨Real.cos_sq_add_sin_sq (θ / 2), ?_, ?_⟩
  · have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    linarith
  · have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    linarith

/-- Equation (1) (`main.tex:670`): Alice's expected payoff when she plays the miracle move `M̂`
and Bob plays any classical strategy `Û(θ, 0)` at entanglement parameter `γ`. -/
theorem alicePayoff_miracle_classical (γ θ : ℝ) :
    alicePayoff γ (Real.pi / 2) (Real.pi / 2) θ 0 =
      (21 + Real.cos γ ^ 2 * (-3 + 14 * Real.cos θ) + 3 * Real.sin γ ^ 2 -
        16 * Real.sin γ * Real.sin θ) / 8 := by
  rw [alicePayoff_eq, finalState_apply_ff, finalState_apply_tf, finalState_apply_tt]
  simp only [pi_div_two_div_two, add_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_zero, Real.sin_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_add, mul_zero,
    mul_one]
  have hff : ‖(Real.cos (Real.pi / 4) : ℂ) * (Real.cos (θ / 2) : ℂ) *
      (Complex.I * (Real.cos γ : ℂ))‖ ^ 2 =
      (Real.cos (Real.pi / 4) * Real.cos (θ / 2) * Real.cos γ) ^ 2 := by
    have heq : (Real.cos (Real.pi / 4) : ℂ) * (Real.cos (θ / 2) : ℂ) *
        (Complex.I * (Real.cos γ : ℂ)) =
        (0 : ℝ) +
          Complex.I * ((Real.cos (Real.pi / 4) * Real.cos (θ / 2) * Real.cos γ : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, norm_sq_real_imag]
    ring
  have htf : ‖-((Real.sin (Real.pi / 4) : ℂ) * (Real.cos (θ / 2) : ℂ)) +
      (Real.cos (Real.pi / 4) : ℂ) * (Real.sin (θ / 2) : ℂ) * (Real.sin γ : ℂ)‖ ^ 2 =
      (Real.cos (Real.pi / 4) * Real.sin (θ / 2) * Real.sin γ -
        Real.sin (Real.pi / 4) * Real.cos (θ / 2)) ^ 2 := by
    have heq : -((Real.sin (Real.pi / 4) : ℂ) * (Real.cos (θ / 2) : ℂ)) +
        (Real.cos (Real.pi / 4) : ℂ) * (Real.sin (θ / 2) : ℂ) * (Real.sin γ : ℂ) =
        ((Real.cos (Real.pi / 4) * Real.sin (θ / 2) * Real.sin γ -
          Real.sin (Real.pi / 4) * Real.cos (θ / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have htt : ‖(Real.sin (Real.pi / 4) : ℂ) * (Real.sin (θ / 2) : ℂ) +
      (Real.cos (Real.pi / 4) : ℂ) * (Real.cos (θ / 2) : ℂ) * (Real.sin γ : ℂ)‖ ^ 2 =
      (Real.sin (Real.pi / 4) * Real.sin (θ / 2) +
        Real.cos (Real.pi / 4) * Real.cos (θ / 2) * Real.sin γ) ^ 2 := by
    have heq : (Real.sin (Real.pi / 4) : ℂ) * (Real.sin (θ / 2) : ℂ) +
        (Real.cos (Real.pi / 4) : ℂ) * (Real.cos (θ / 2) : ℂ) * (Real.sin γ : ℂ) =
        ((Real.sin (Real.pi / 4) * Real.sin (θ / 2) +
          Real.cos (Real.pi / 4) * Real.cos (θ / 2) * Real.sin γ : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hff, htf, htt, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hth := half_angle_identities θ
  have hct2 : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by linarith
  have hst2 : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by linarith
  have hg := Real.cos_sq_add_sin_sq γ
  have hred :
      3 * (Real.sqrt 2 / 2 * Real.cos (θ / 2) * Real.cos γ) ^ 2 +
        (Real.sqrt 2 / 2 * Real.sin (θ / 2) +
          Real.sqrt 2 / 2 * Real.cos (θ / 2) * Real.sin γ) ^ 2 +
        5 * (Real.sqrt 2 / 2 * Real.sin (θ / 2) * Real.sin γ -
          Real.sqrt 2 / 2 * Real.cos (θ / 2)) ^ 2 =
      (3 * Real.cos (θ / 2) ^ 2 * Real.cos γ ^ 2 + Real.sin (θ / 2) ^ 2 +
        5 * Real.cos (θ / 2) ^ 2 +
        (Real.cos (θ / 2) ^ 2 + 5 * Real.sin (θ / 2) ^ 2) * Real.sin γ ^ 2 -
        4 * (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) * Real.sin γ) / 2 := by
    linear_combination
      (3 * (Real.cos (θ / 2) * Real.cos γ) ^ 2 +
        (Real.sin (θ / 2) + Real.cos (θ / 2) * Real.sin γ) ^ 2 +
        5 * (Real.sin (θ / 2) * Real.sin γ - Real.cos (θ / 2)) ^ 2) / 4 * hsq2
  rw [hred, hct2, hst2, hth.2.2]
  linear_combination (9 / 8 - Real.cos θ) * hg

/-- Equation (2) (`main.tex:671`): Bob's expected payoff when Alice plays the miracle move `M̂`
and Bob plays any classical strategy `Û(θ, 0)` at entanglement parameter `γ`. -/
theorem bobPayoff_miracle_classical (γ θ : ℝ) :
    bobPayoff γ (Real.pi / 2) (Real.pi / 2) θ 0 =
      (11 + Real.cos γ ^ 2 * (7 - 6 * Real.cos θ) - 7 * Real.sin γ ^ 2 +
        4 * Real.sin γ * Real.sin θ) / 8 := by
  rw [bobPayoff_eq, finalState_apply_ff, finalState_apply_ft, finalState_apply_tt]
  simp only [pi_div_two_div_two, add_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.sin_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_add, mul_zero,
    mul_one]
  have hff : ‖(Real.cos (Real.pi / 4) : ℂ) * (Real.cos (θ / 2) : ℂ) *
      (Complex.I * (Real.cos γ : ℂ))‖ ^ 2 =
      (Real.cos (Real.pi / 4) * Real.cos (θ / 2) * Real.cos γ) ^ 2 := by
    have heq : (Real.cos (Real.pi / 4) : ℂ) * (Real.cos (θ / 2) : ℂ) *
        (Complex.I * (Real.cos γ : ℂ)) =
        (0 : ℝ) +
          Complex.I * ((Real.cos (Real.pi / 4) * Real.cos (θ / 2) * Real.cos γ : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, norm_sq_real_imag]
    ring
  have hft : ‖-((Real.cos (Real.pi / 4) : ℂ) * (Real.sin (θ / 2) : ℂ) *
      (Complex.I * (Real.cos γ : ℂ)))‖ ^ 2 =
      (Real.cos (Real.pi / 4) * Real.sin (θ / 2) * Real.cos γ) ^ 2 := by
    have heq : -((Real.cos (Real.pi / 4) : ℂ) * (Real.sin (θ / 2) : ℂ) *
        (Complex.I * (Real.cos γ : ℂ))) =
        (0 : ℝ) + Complex.I *
          ((-(Real.cos (Real.pi / 4) * Real.sin (θ / 2) * Real.cos γ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, norm_sq_real_imag]
    ring
  have htt : ‖(Real.sin (Real.pi / 4) : ℂ) * (Real.sin (θ / 2) : ℂ) +
      (Real.cos (Real.pi / 4) : ℂ) * (Real.cos (θ / 2) : ℂ) * (Real.sin γ : ℂ)‖ ^ 2 =
      (Real.sin (Real.pi / 4) * Real.sin (θ / 2) +
        Real.cos (Real.pi / 4) * Real.cos (θ / 2) * Real.sin γ) ^ 2 := by
    have heq : (Real.sin (Real.pi / 4) : ℂ) * (Real.sin (θ / 2) : ℂ) +
        (Real.cos (Real.pi / 4) : ℂ) * (Real.cos (θ / 2) : ℂ) * (Real.sin γ : ℂ) =
        ((Real.sin (Real.pi / 4) * Real.sin (θ / 2) +
          Real.cos (Real.pi / 4) * Real.cos (θ / 2) * Real.sin γ : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hff, hft, htt, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hth := half_angle_identities θ
  have hct2 : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by linarith
  have hst2 : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by linarith
  have hg := Real.cos_sq_add_sin_sq γ
  have hred :
      3 * (Real.sqrt 2 / 2 * Real.cos (θ / 2) * Real.cos γ) ^ 2 +
        (Real.sqrt 2 / 2 * Real.sin (θ / 2) +
          Real.sqrt 2 / 2 * Real.cos (θ / 2) * Real.sin γ) ^ 2 +
        5 * (Real.sqrt 2 / 2 * Real.sin (θ / 2) * Real.cos γ) ^ 2 =
      ((3 * Real.cos (θ / 2) ^ 2 + 5 * Real.sin (θ / 2) ^ 2) * Real.cos γ ^ 2 +
        Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 * Real.sin γ ^ 2 +
        (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) * Real.sin γ) / 2 := by
    linear_combination
      (3 * (Real.cos (θ / 2) * Real.cos γ) ^ 2 +
        (Real.sin (θ / 2) + Real.cos (θ / 2) * Real.sin γ) ^ 2 +
        5 * (Real.sin (θ / 2) * Real.cos γ) ^ 2) / 4 * hsq2
  rw [hred, hct2, hst2, hth.2.2]
  linear_combination (9 / 8 + Real.cos θ / 4) * hg

/-- At maximal entanglement `γ = π / 2`, Alice's payoff against classical Bob `Û(θ, 0)` is
`3 - 2 sin θ` (`main.tex:678`). -/
theorem alicePayoff_max_entangled_miracle_classical (θ : ℝ) :
    alicePayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) θ 0 = 3 - 2 * Real.sin θ := by
  rw [alicePayoff_miracle_classical, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- At maximal entanglement `γ = π / 2`, Bob's payoff against Alice's miracle move `M̂` is
`(1 + sin θ) / 2` (`main.tex:678`). -/
theorem bobPayoff_max_entangled_miracle_classical (θ : ℝ) :
    bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) θ 0 = (1 + Real.sin θ) / 2 := by
  rw [bobPayoff_miracle_classical, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Payoff advantage of Alice over classical Bob at `γ = π / 2`:
`$_A(M̂, Û(θ, 0)) - $_B(M̂, Û(θ, 0)) = (5 / 2)(1 - sin θ)` (`main.tex:675`). -/
theorem payoff_diff_max_entangled_miracle_classical (θ : ℝ) :
    alicePayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) θ 0 -
      bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) θ 0 =
      5 / 2 * (1 - Real.sin θ) := by
  rw [alicePayoff_max_entangled_miracle_classical, bobPayoff_max_entangled_miracle_classical]
  ring

/-- The payoff difference `$_A(M̂, Û(θ, 0)) - $_B(M̂, Û(θ, 0))` is always nonnegative and attains
its minimum `0` at `θ = π / 2` (`main.tex:677`). -/
theorem payoff_diff_min_at_downToEarth :
    (∀ θ : ℝ, 0 ≤ alicePayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) θ 0 -
      bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) θ 0) ∧
    alicePayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 -
      bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 = 0 := by
  constructor
  · intro θ
    rw [payoff_diff_max_entangled_miracle_classical]
    have hle := Real.sin_le_one θ
    linarith
  · rw [payoff_diff_max_entangled_miracle_classical, Real.sin_pi_div_two]
    ring

/-- Against Alice's miracle move `M̂` at `γ = π / 2`, Bob's down-to-earth move `Ê = Û(π / 2, 0)`
forces the draw `1/2 < $_A(M̂, Ê) = $_B(M̂, Ê) = 1 < 3` (`main.tex:666, 687`). -/
theorem miracle_vs_downToEarth_payoffs :
    1 / 2 < alicePayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 ∧
      alicePayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 = 1 ∧
      bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 = 1 ∧
      bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 < 3 := by
  rw [alicePayoff_max_entangled_miracle_classical, bobPayoff_max_entangled_miracle_classical,
    Real.sin_pi_div_two]
  norm_num

/-- **Refutation of Eisert–Wilkens–Lewenstein's miracle-move claim** (`main.tex:660-667`):
it is false that `$_A(M̂, Û(θ, 0)) ≥ 3` and `$_B(M̂, Û(θ, 0)) ≤ 1/2` for all `θ ∈ [0, π]`. -/
theorem not_miracle_move_guarantees_three :
    ¬ (∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      3 ≤ alicePayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) θ 0 ∧
        bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) θ 0 ≤ 1 / 2) := by
  intro h
  have hE := h (Real.pi / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hpay := miracle_vs_downToEarth_payoffs
  linarith [hE.1, hpay.2.1]

/-- Bob's down-to-earth move `Ê = Û(π / 2, 0)` maximizes Bob's payoff against Alice's miracle
move `M̂` over all classical strategies `Û(θ, 0)` (`main.tex:702`). -/
theorem downToEarth_optimal_classical_response (θ : ℝ) :
    bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) θ 0 ≤
      bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 := by
  rw [bobPayoff_max_entangled_miracle_classical, bobPayoff_max_entangled_miracle_classical,
    Real.sin_pi_div_two]
  have hle := Real.sin_le_one θ
  linarith

/-- On `θ ∈ [0, π]`, `Ê = Û(π / 2, 0)` strictly beats every other classical response `Û(θ, 0)`
against Alice's miracle move `M̂`. -/
theorem downToEarth_strictly_better_classical_response {θ : ℝ}
    (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) (hne : θ ≠ Real.pi / 2) :
    bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) θ 0 <
      bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 := by
  rw [bobPayoff_max_entangled_miracle_classical, bobPayoff_max_entangled_miracle_classical,
    Real.sin_pi_div_two]
  have hlt : Real.sin θ < 1 := by
    by_contra hge
    push Not at hge
    have hsin1 : Real.sin θ = 1 := le_antisymm (Real.sin_le_one θ) hge
    have hcos0 : Real.cos θ = 0 := by
      have hsq := Real.cos_sq_add_sin_sq θ
      nlinarith
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have hpos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt'⟩
      linarith
    · have hneg : Real.cos θ < 0 := by
        have h1 : Real.cos (Real.pi - θ) = -Real.cos θ := Real.cos_pi_sub θ
        have h2 : 0 < Real.cos (Real.pi - θ) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
        linarith
      linarith
  linarith

/-! ### Complete 4 × 3 Unfair Payoff Table (`main.tex:690-701`) -/

private theorem payoff_max_entangled_real (θA φA θB φB : ℝ) :
    alicePayoff (Real.pi / 2) θA φA θB φB =
      3 * (Real.cos (θA / 2) * Real.cos (θB / 2) * Real.cos (φA + φB)) ^ 2 +
        (Real.sin (θA / 2) * Real.sin (θB / 2) +
          Real.cos (θA / 2) * Real.cos (θB / 2) * Real.sin (φA + φB)) ^ 2 +
        5 * (Real.cos (θA / 2) * Real.sin (θB / 2) * Real.sin φA -
          Real.sin (θA / 2) * Real.cos (θB / 2) * Real.cos φB) ^ 2 ∧
    bobPayoff (Real.pi / 2) θA φA θB φB =
      3 * (Real.cos (θA / 2) * Real.cos (θB / 2) * Real.cos (φA + φB)) ^ 2 +
        (Real.sin (θA / 2) * Real.sin (θB / 2) +
          Real.cos (θA / 2) * Real.cos (θB / 2) * Real.sin (φA + φB)) ^ 2 +
        5 * (Real.sin (θA / 2) * Real.cos (θB / 2) * Real.sin φB -
          Real.cos (θA / 2) * Real.sin (θB / 2) * Real.cos φA) ^ 2 := by
  have hreal : ∀ r : ℝ, ‖(r : ℂ)‖ ^ 2 = r ^ 2 := fun r => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  constructor
  · rw [alicePayoff_eq, finalState_apply_ff, finalState_apply_tf, finalState_apply_tt]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
      mul_zero, zero_mul, add_zero, mul_one]
    rw [show (Real.cos (θA / 2) : ℂ) * (Real.cos (θB / 2) : ℂ) * (Real.cos (φA + φB) : ℂ) =
        ((Real.cos (θA / 2) * Real.cos (θB / 2) * Real.cos (φA + φB) : ℝ) : ℂ) by push_cast; ring,
      show (Real.sin (θA / 2) : ℂ) * (Real.sin (θB / 2) : ℂ) +
        (Real.cos (θA / 2) : ℂ) * (Real.cos (θB / 2) : ℂ) * (Real.sin (φA + φB) : ℂ) =
        ((Real.sin (θA / 2) * Real.sin (θB / 2) +
          Real.cos (θA / 2) * Real.cos (θB / 2) * Real.sin (φA + φB) : ℝ) : ℂ) by push_cast; ring,
      show -((Real.sin (θA / 2) : ℂ) * (Real.cos (θB / 2) : ℂ) * (Real.cos φB : ℂ)) +
        (Real.cos (θA / 2) : ℂ) * (Real.sin (θB / 2) : ℂ) * (Real.sin φA : ℂ) =
        ((Real.cos (θA / 2) * Real.sin (θB / 2) * Real.sin φA -
          Real.sin (θA / 2) * Real.cos (θB / 2) * Real.cos φB : ℝ) : ℂ) by push_cast; ring,
      hreal, hreal, hreal]
  · rw [bobPayoff_eq, finalState_apply_ff, finalState_apply_ft, finalState_apply_tt]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
      mul_zero, zero_mul, add_zero, mul_one]
    rw [show (Real.cos (θA / 2) : ℂ) * (Real.cos (θB / 2) : ℂ) * (Real.cos (φA + φB) : ℂ) =
        ((Real.cos (θA / 2) * Real.cos (θB / 2) * Real.cos (φA + φB) : ℝ) : ℂ) by push_cast; ring,
      show (Real.sin (θA / 2) : ℂ) * (Real.sin (θB / 2) : ℂ) +
        (Real.cos (θA / 2) : ℂ) * (Real.cos (θB / 2) : ℂ) * (Real.sin (φA + φB) : ℂ) =
        ((Real.sin (θA / 2) * Real.sin (θB / 2) +
          Real.cos (θA / 2) * Real.cos (θB / 2) * Real.sin (φA + φB) : ℝ) : ℂ) by push_cast; ring,
      show -((Real.cos (θA / 2) : ℂ) * (Real.sin (θB / 2) : ℂ) * (Real.cos φA : ℂ)) +
        (Real.sin (θA / 2) : ℂ) * (Real.cos (θB / 2) : ℂ) * (Real.sin φB : ℂ) =
        ((Real.sin (θA / 2) * Real.cos (θB / 2) * Real.sin φB -
          Real.cos (θA / 2) * Real.sin (θB / 2) * Real.cos φA : ℝ) : ℂ) by push_cast; ring,
      hreal, hreal, hreal]

/-- Complete verification of the `4 × 3` payoff table in Section 6 (`main.tex:690-701`) for
`γ = π / 2`, `φ_B = 0`, Alice playing `{Ĉ, D̂, Q̂, M̂}` and Bob playing `{Ĉ, D̂, Ê}`:
- `(Ĉ, Ĉ) = (3, 3)`, `(Ĉ, D̂) = (0, 5)`, `(Ĉ, Ê) = (3/2, 4)`
- `(D̂, Ĉ) = (5, 0)`, `(D̂, D̂) = (1, 1)`, `(D̂, Ê) = (3, 1/2)`
- `(Q̂, Ĉ) = (1, 1)`, `(Q̂, D̂) = (5, 0)`, `(Q̂, Ê) = (3, 1/2)`
- `(M̂, Ĉ) = (3, 1/2)`, `(M̂, D̂) = (3, 1/2)`, `(M̂, Ê) = (1, 1)`. -/
theorem unfair_payoff_table :
    -- Row 1: Alice plays Ĉ = Û(0, 0)
    (alicePayoff (Real.pi / 2) 0 0 0 0 = 3 ∧ bobPayoff (Real.pi / 2) 0 0 0 0 = 3) ∧
    (alicePayoff (Real.pi / 2) 0 0 Real.pi 0 = 0 ∧
      bobPayoff (Real.pi / 2) 0 0 Real.pi 0 = 5) ∧
    (alicePayoff (Real.pi / 2) 0 0 (Real.pi / 2) 0 = 3 / 2 ∧
      bobPayoff (Real.pi / 2) 0 0 (Real.pi / 2) 0 = 4) ∧
    -- Row 2: Alice plays D̂ = Û(π, 0)
    (alicePayoff (Real.pi / 2) Real.pi 0 0 0 = 5 ∧
      bobPayoff (Real.pi / 2) Real.pi 0 0 0 = 0) ∧
    (alicePayoff (Real.pi / 2) Real.pi 0 Real.pi 0 = 1 ∧
      bobPayoff (Real.pi / 2) Real.pi 0 Real.pi 0 = 1) ∧
    (alicePayoff (Real.pi / 2) Real.pi 0 (Real.pi / 2) 0 = 3 ∧
      bobPayoff (Real.pi / 2) Real.pi 0 (Real.pi / 2) 0 = 1 / 2) ∧
    -- Row 3: Alice plays Q̂ = Û(0, π / 2)
    (alicePayoff (Real.pi / 2) 0 (Real.pi / 2) 0 0 = 1 ∧
      bobPayoff (Real.pi / 2) 0 (Real.pi / 2) 0 0 = 1) ∧
    (alicePayoff (Real.pi / 2) 0 (Real.pi / 2) Real.pi 0 = 5 ∧
      bobPayoff (Real.pi / 2) 0 (Real.pi / 2) Real.pi 0 = 0) ∧
    (alicePayoff (Real.pi / 2) 0 (Real.pi / 2) (Real.pi / 2) 0 = 3 ∧
      bobPayoff (Real.pi / 2) 0 (Real.pi / 2) (Real.pi / 2) 0 = 1 / 2) ∧
    -- Row 4: Alice plays M̂ = Û(π / 2, π / 2)
    (alicePayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 0 = 3 ∧
      bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 0 = 1 / 2) ∧
    (alicePayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) Real.pi 0 = 3 ∧
      bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) Real.pi 0 = 1 / 2) ∧
    (alicePayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 = 1 ∧
      bobPayoff (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 = 1) := by
  have hc4 := cos_pi_div_four_sq
  have hs4 := sin_pi_div_four_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(payoff_max_entangled_real 0 0 0 0).1, (payoff_max_entangled_real 0 0 0 0).2]
    norm_num
  · rw [(payoff_max_entangled_real 0 0 Real.pi 0).1, (payoff_max_entangled_real 0 0 Real.pi 0).2]
    norm_num
  · rw [(payoff_max_entangled_real 0 0 (Real.pi / 2) 0).1,
      (payoff_max_entangled_real 0 0 (Real.pi / 2) 0).2]
    simp only [zero_div, pi_div_two_div_two, add_zero, Real.cos_zero, Real.sin_zero, mul_zero,
      zero_mul, one_mul, mul_one, zero_sub, neg_sq]
    constructor <;> linarith
  · rw [(payoff_max_entangled_real Real.pi 0 0 0).1, (payoff_max_entangled_real Real.pi 0 0 0).2]
    norm_num
  · rw [(payoff_max_entangled_real Real.pi 0 Real.pi 0).1,
      (payoff_max_entangled_real Real.pi 0 Real.pi 0).2]
    norm_num
  · rw [(payoff_max_entangled_real Real.pi 0 (Real.pi / 2) 0).1,
      (payoff_max_entangled_real Real.pi 0 (Real.pi / 2) 0).2]
    simp only [pi_div_two_div_two, add_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_zero, Real.sin_zero, mul_zero, zero_mul, one_mul, mul_one, zero_sub, neg_sq]
    constructor <;> linarith
  · rw [(payoff_max_entangled_real 0 (Real.pi / 2) 0 0).1,
      (payoff_max_entangled_real 0 (Real.pi / 2) 0 0).2]
    norm_num
  · rw [(payoff_max_entangled_real 0 (Real.pi / 2) Real.pi 0).1,
      (payoff_max_entangled_real 0 (Real.pi / 2) Real.pi 0).2]
    norm_num
  · rw [(payoff_max_entangled_real 0 (Real.pi / 2) (Real.pi / 2) 0).1,
      (payoff_max_entangled_real 0 (Real.pi / 2) (Real.pi / 2) 0).2]
    simp only [zero_div, pi_div_two_div_two, add_zero, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_mul, one_mul, mul_one,
      zero_add, sub_zero]
    constructor <;> linarith
  · rw [alicePayoff_max_entangled_miracle_classical, bobPayoff_max_entangled_miracle_classical]
    norm_num
  · rw [alicePayoff_max_entangled_miracle_classical, bobPayoff_max_entangled_miracle_classical]
    norm_num
  · rw [alicePayoff_max_entangled_miracle_classical, bobPayoff_max_entangled_miracle_classical]
    norm_num

end Papers.arxiv_2012_13925
