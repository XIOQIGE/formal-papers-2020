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

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2008_03571.StimulationRestraint

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Difference Evolutionary Equations, Equilibrium Basins, and Economic Interpretation

Deterministic discrete-time frequency and binary evolutionary processes, zone invariance, strict
monotonicity, equilibrium convergence classification, and economic relative-capital corollaries from
Sections 2 and 3 of D. Koroliouk and V. S. Koroliuk, "Differential diffusion model with two
equilibrium states" (`arXiv:2008.03571`), formalized under standard Lean axioms.

## Main declarations
- Difference evolution trajectories: `freqEvolPlus`, `freqEvolMinus`, `binaryEvol`, and
  `paperRawBinaryEvol`, with definitional unfolding lemmas (`*_def`) and `@[simp, grind =]`
  recurrence lemmas (`*_zero`, `*_succ`).
- Exact conservation, affine coupling, and equilibrium invariance identities:
  `freqEvolPlus_add_freqEvolMinus`, `freqEvolMinus_eq_one_sub`,
  `binaryEvol_eq_two_mul_freqEvolPlus_sub_one`, `freqEvolPlus_half_add_eq`,
  `freqEvolMinus_half_sub_eq`, and constant-trajectory lemmas at the boundary and interior
  equilibria.
- Zone invariance and strict monotonicity on `(0, π₋)`, `(π₋, π₊)`, and `(π₊, 1)` under
  `0 < V ≤ 4`: `freqEvolPlus_mem_Ioo_zero_piMinus`, `freqEvolPlus_strictAnti_of_lt_piMinus`,
  `freqEvolPlus_mem_Ioo_piMinus_piPlus`, `freqEvolPlus_strictMono_of_mem_Ioo`,
  `freqEvolPlus_mem_Ioo_piPlus_one`, and `freqEvolPlus_strictAnti_of_piPlus_lt`, together with
  analogous results for `binaryEvol`.
- Repaired asymptotic classification theorems: `thm2_1_attractive_plus`,
  `thm2_1_attractive_minus`, `thm2_1_repulsive_plus`, `thm2_1_repulsive_minus`,
  `thm2_2_attractive`, and `thm2_2_repulsive`.
- Economic relative-capital interpretation corollaries: `econ_capital_reduction`,
  `econ_capital_growth`, and `econ_impoverishment`.
- Formal counterexamples to the unamended source statements: `freqEvolPlus_one_not_tendsto_piPlus`,
  `freqEvolMinus_one_not_tendsto_piMinus`, `binaryEvol_repulsive_not_tendsto_zero`, and
  `paperRawBinaryEvol_strictAnti_of_mem_Ioo`.

## Source correspondence
- Section 2, Definition (Eqs. 2.1–2.2): `freqEvolPlus`, `freqEvolMinus`, `binaryEvol`, and
  `paperRawBinaryEvol`.
- Section 2, Theorem 2.1 (Eqs. 2.7–2.9): `thm2_1_attractive_plus`, `thm2_1_attractive_minus`,
  `thm2_1_repulsive_plus`, and `thm2_1_repulsive_minus` (under the discrete step-size condition
  `0 < V ≤ 4` ensuring zone invariance).
- Section 2, Theorem 2.2 (Eqs. 2.10–2.11): `thm2_2_attractive` and `thm2_2_repulsive`.
- Section 3, Economic space interpretation (Eqs. 3.1–3.2): `econ_capital_reduction`,
  `econ_capital_growth`, and `econ_impoverishment`.

## Formalization Notes
- In Theorem 2.1, Eq. (2.7) of `arXiv:2008.03571` states `lim_{k→∞} P±(k) = π±` on the half-open
  interval `π₋ < P±(0) ≤ 1`. At the upper endpoint `P±(0) = 1`, `V±(1) = 0`, so the trajectory
  remains constant at `1 ≠ π±` (`freqEvolPlus_one_not_tendsto_piPlus`,
  `freqEvolMinus_one_not_tendsto_piMinus`). Moreover, because `P₊(k) + P₋(k) = 1` and
  `π₊ + π₋ = 1`, `P₋(k)` converges to `π₋` precisely on `0 < P₋(0) < π₊`
  (`thm2_1_attractive_minus`), whereas on `π₊ < P₋(0) < 1` it converges to `1`
  (`thm2_1_repulsive_minus`, Eq. (2.9)).
- In Theorem 2.2, Eq. (2.11) writes `lim_{k→∞} C(k) = 0` for `0 < C(0) < -π` (where
  `π = π₊ - π₋ > 0`). Because `-π < 0`, the condition `0 < C(0) < -π` is empty; on the intended
  lower zone `-1 < C(0) < -π` of Eq. (2.6), `C(k) = 2 P₊(k) - 1` converges to `-1` rather than
  `0` (`thm2_2_repulsive`, `binaryEvol_repulsive_not_tendsto_zero`).
- Using the verbatim polynomial `V₀(c) = -(V / 4)(1 - c^2)(c + π)(c - π)` of Eq. (2.4)
  (`paperRawBinaryEvol`) in Eq. (2.2) reverses the sign of every increment: on `(-π, π)`,
  `paperRawBinaryEvol` strictly decreases away from `π`
  (`paperRawBinaryEvol_strictAnti_of_mem_Ioo`).
-/

@[expose] public section

namespace Papers.arxiv_2008_03571

/-! ### Difference evolution trajectories -/

/-- Deterministic positive-frequency evolutionary process solving `P₊(k + 1) = P₊(k) + V⁺(P₊(k))`
with initial state `P₊(0) = p₀`. -/
def freqEvolPlus (πPlus πMinus V p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | k + 1 =>
    freqEvolPlus πPlus πMinus V p₀ k +
      freqDriftPlus πPlus πMinus V (freqEvolPlus πPlus πMinus V p₀ k)

/-- Definitional unfolding of `freqEvolPlus`. -/
theorem freqEvolPlus_def (πPlus πMinus V p₀ : ℝ) (k : ℕ) :
    freqEvolPlus πPlus πMinus V p₀ k =
      match k with
      | 0 => p₀
      | n + 1 =>
        freqEvolPlus πPlus πMinus V p₀ n +
          freqDriftPlus πPlus πMinus V (freqEvolPlus πPlus πMinus V p₀ n) := by
  cases k <;> rfl

/-- Initial state `P₊(0) = p₀` of `freqEvolPlus`. -/
@[simp, grind =]
theorem freqEvolPlus_zero (πPlus πMinus V p₀ : ℝ) :
    freqEvolPlus πPlus πMinus V p₀ 0 = p₀ :=
  rfl

/-- One-step recurrence `P₊(k + 1) = P₊(k) + V⁺(P₊(k))` of `freqEvolPlus`. -/
@[simp, grind =]
theorem freqEvolPlus_succ (πPlus πMinus V p₀ : ℝ) (k : ℕ) :
    freqEvolPlus πPlus πMinus V p₀ (k + 1) =
      freqEvolPlus πPlus πMinus V p₀ k +
        freqDriftPlus πPlus πMinus V (freqEvolPlus πPlus πMinus V p₀ k) :=
  rfl

/-- Deterministic negative-frequency evolutionary process solving `P₋(k + 1) = P₋(k) + V⁻(P₋(k))`
with initial state `P₋(0) = q₀`. -/
def freqEvolMinus (πPlus πMinus V q₀ : ℝ) : ℕ → ℝ
  | 0 => q₀
  | k + 1 =>
    freqEvolMinus πPlus πMinus V q₀ k +
      freqDriftMinus πPlus πMinus V (freqEvolMinus πPlus πMinus V q₀ k)

/-- Definitional unfolding of `freqEvolMinus`. -/
theorem freqEvolMinus_def (πPlus πMinus V q₀ : ℝ) (k : ℕ) :
    freqEvolMinus πPlus πMinus V q₀ k =
      match k with
      | 0 => q₀
      | n + 1 =>
        freqEvolMinus πPlus πMinus V q₀ n +
          freqDriftMinus πPlus πMinus V (freqEvolMinus πPlus πMinus V q₀ n) := by
  cases k <;> rfl

/-- Initial state `P₋(0) = q₀` of `freqEvolMinus`. -/
@[simp, grind =]
theorem freqEvolMinus_zero (πPlus πMinus V q₀ : ℝ) :
    freqEvolMinus πPlus πMinus V q₀ 0 = q₀ :=
  rfl

/-- One-step recurrence `P₋(k + 1) = P₋(k) + V⁻(P₋(k))` of `freqEvolMinus`. -/
@[simp, grind =]
theorem freqEvolMinus_succ (πPlus πMinus V q₀ : ℝ) (k : ℕ) :
    freqEvolMinus πPlus πMinus V q₀ (k + 1) =
      freqEvolMinus πPlus πMinus V q₀ k +
        freqDriftMinus πPlus πMinus V (freqEvolMinus πPlus πMinus V q₀ k) :=
  rfl

/-- Deterministic binary evolutionary process solving `C(k + 1) = C(k) - V₀(C(k))` with initial
state `C(0) = c₀`. -/
noncomputable def binaryEvol (πPlus πMinus V c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | k + 1 =>
    binaryEvol πPlus πMinus V c₀ k -
      binaryDrift πPlus πMinus V (binaryEvol πPlus πMinus V c₀ k)

/-- Definitional unfolding of `binaryEvol`. -/
theorem binaryEvol_def (πPlus πMinus V c₀ : ℝ) (k : ℕ) :
    binaryEvol πPlus πMinus V c₀ k =
      match k with
      | 0 => c₀
      | n + 1 =>
        binaryEvol πPlus πMinus V c₀ n -
          binaryDrift πPlus πMinus V (binaryEvol πPlus πMinus V c₀ n) := by
  cases k <;> rfl

/-- Initial state `C(0) = c₀` of `binaryEvol`. -/
@[simp, grind =]
theorem binaryEvol_zero (πPlus πMinus V c₀ : ℝ) :
    binaryEvol πPlus πMinus V c₀ 0 = c₀ :=
  rfl

/-- One-step recurrence `C(k + 1) = C(k) - V₀(C(k))` of `binaryEvol`. -/
@[simp, grind =]
theorem binaryEvol_succ (πPlus πMinus V c₀ : ℝ) (k : ℕ) :
    binaryEvol πPlus πMinus V c₀ (k + 1) =
      binaryEvol πPlus πMinus V c₀ k -
        binaryDrift πPlus πMinus V (binaryEvol πPlus πMinus V c₀ k) :=
  rfl

/-- Binary evolutionary trajectory driven by `paperRawBinaryDrift` for erratum comparison against
`binaryEvol`. -/
noncomputable def paperRawBinaryEvol (π V c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | k + 1 =>
    paperRawBinaryEvol π V c₀ k -
      paperRawBinaryDrift π V (paperRawBinaryEvol π V c₀ k)

/-- Definitional unfolding of `paperRawBinaryEvol`. -/
theorem paperRawBinaryEvol_def (π V c₀ : ℝ) (k : ℕ) :
    paperRawBinaryEvol π V c₀ k =
      match k with
      | 0 => c₀
      | n + 1 =>
        paperRawBinaryEvol π V c₀ n -
          paperRawBinaryDrift π V (paperRawBinaryEvol π V c₀ n) := by
  cases k <;> rfl

/-- Initial state of `paperRawBinaryEvol` at step `0`. -/
@[simp, grind =]
theorem paperRawBinaryEvol_zero (π V c₀ : ℝ) :
    paperRawBinaryEvol π V c₀ 0 = c₀ :=
  rfl

/-- One-step recurrence of `paperRawBinaryEvol`. -/
@[simp, grind =]
theorem paperRawBinaryEvol_succ (π V c₀ : ℝ) (k : ℕ) :
    paperRawBinaryEvol π V c₀ (k + 1) =
      paperRawBinaryEvol π V c₀ k -
        paperRawBinaryDrift π V (paperRawBinaryEvol π V c₀ k) :=
  rfl

/-! ### Conservation, coupling, and equilibrium invariance identities -/

/-- Conservation of total probability `P₊(k) + P₋(k) = 1` along solutions of the frequency
difference evolution equations whenever `π₊ + π₋ = 1` and `p₀ + q₀ = 1`. -/
theorem freqEvolPlus_add_freqEvolMinus {πPlus πMinus V p₀ q₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hp : p₀ + q₀ = 1) :
    ∀ k : ℕ, freqEvolPlus πPlus πMinus V p₀ k + freqEvolMinus πPlus πMinus V q₀ k = 1 := by
  intro k
  induction k with
  | zero => simp [hp]
  | succ k ih =>
    simp only [freqEvolPlus_succ, freqEvolMinus_succ]
    have hdrift := freqDriftPlus_add_freqDriftMinus (V := V) hπ ih
    linarith

/-- Expresses `P₋(k)` starting from `1 - p₀` as `1 - P₊(k)` when `π₊ + π₋ = 1`. -/
theorem freqEvolMinus_eq_one_sub {πPlus πMinus V p₀ : ℝ} (hπ : πPlus + πMinus = 1) :
    ∀ k : ℕ, freqEvolMinus πPlus πMinus V (1 - p₀) k = 1 - freqEvolPlus πPlus πMinus V p₀ k := by
  intro k
  have hsum := freqEvolPlus_add_freqEvolMinus (V := V) hπ (add_sub_cancel p₀ 1) k
  linarith

/-- Expresses `C(k)` starting from `2 p₀ - 1` as `2 P₊(k) - 1` when `π₊ + π₋ = 1`. -/
theorem binaryEvol_eq_two_mul_freqEvolPlus_sub_one {πPlus πMinus V p₀ : ℝ}
    (hπ : πPlus + πMinus = 1) :
    ∀ k : ℕ, binaryEvol πPlus πMinus V (2 * p₀ - 1) k =
      2 * freqEvolPlus πPlus πMinus V p₀ k - 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [binaryEvol_succ, freqEvolPlus_succ]
    have hhalf : (1 + binaryEvol πPlus πMinus V (2 * p₀ - 1) k) / 2 =
        freqEvolPlus πPlus πMinus V p₀ k := by
      linarith
    have hdrift :=
      freqDriftPlus_half_add_eq (V := V) (c := binaryEvol πPlus πMinus V (2 * p₀ - 1) k) hπ
    rw [hhalf] at hdrift
    linarith

/-- Expresses `P₊(k)` starting from `(1 + c₀) / 2` as `(1 + C(k)) / 2` when `π₊ + π₋ = 1`. -/
theorem freqEvolPlus_half_add_eq {πPlus πMinus V c₀ : ℝ} (hπ : πPlus + πMinus = 1) :
    ∀ k : ℕ, freqEvolPlus πPlus πMinus V ((1 + c₀) / 2) k =
      (1 + binaryEvol πPlus πMinus V c₀ k) / 2 := by
  intro k
  have hbin := binaryEvol_eq_two_mul_freqEvolPlus_sub_one (V := V) (p₀ := (1 + c₀) / 2) hπ k
  have hc : 2 * ((1 + c₀) / 2) - 1 = c₀ := by ring
  rw [hc] at hbin
  linarith

/-- Expresses `P₋(k)` starting from `(1 - c₀) / 2` as `(1 - C(k)) / 2` when `π₊ + π₋ = 1`. -/
theorem freqEvolMinus_half_sub_eq {πPlus πMinus V c₀ : ℝ} (hπ : πPlus + πMinus = 1) :
    ∀ k : ℕ, freqEvolMinus πPlus πMinus V ((1 - c₀) / 2) k =
      (1 - binaryEvol πPlus πMinus V c₀ k) / 2 := by
  intro k
  have hsub : (1 - c₀) / 2 = 1 - (1 + c₀) / 2 := by ring
  rw [hsub, freqEvolMinus_eq_one_sub hπ k, freqEvolPlus_half_add_eq hπ k]
  ring

/-- Boundary equilibrium invariance of `freqEvolPlus` at `0`. -/
@[simp]
theorem freqEvolPlus_const_zero (πPlus πMinus V : ℝ) (k : ℕ) :
    freqEvolPlus πPlus πMinus V 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Boundary equilibrium invariance of `freqEvolPlus` at `1`. -/
@[simp]
theorem freqEvolPlus_const_one (πPlus πMinus V : ℝ) (k : ℕ) :
    freqEvolPlus πPlus πMinus V 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Interior equilibrium invariance of `freqEvolPlus` at `π₊`. -/
@[simp]
theorem freqEvolPlus_const_piPlus (πPlus πMinus V : ℝ) (k : ℕ) :
    freqEvolPlus πPlus πMinus V πPlus k = πPlus := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Interior equilibrium invariance of `freqEvolPlus` at `π₋`. -/
@[simp]
theorem freqEvolPlus_const_piMinus (πPlus πMinus V : ℝ) (k : ℕ) :
    freqEvolPlus πPlus πMinus V πMinus k = πMinus := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Boundary equilibrium invariance of `freqEvolMinus` at `0`. -/
@[simp]
theorem freqEvolMinus_const_zero (πPlus πMinus V : ℝ) (k : ℕ) :
    freqEvolMinus πPlus πMinus V 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [freqEvolMinus_succ, ih, freqDriftMinus_apply]
    ring

/-- Boundary equilibrium invariance of `freqEvolMinus` at `1`. -/
@[simp]
theorem freqEvolMinus_const_one (πPlus πMinus V : ℝ) (k : ℕ) :
    freqEvolMinus πPlus πMinus V 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [freqEvolMinus_succ, ih, freqDriftMinus_apply]
    ring

/-- Interior equilibrium invariance of `freqEvolMinus` at `π₊`. -/
@[simp]
theorem freqEvolMinus_const_piPlus (πPlus πMinus V : ℝ) (k : ℕ) :
    freqEvolMinus πPlus πMinus V πPlus k = πPlus := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [freqEvolMinus_succ, ih, freqDriftMinus_apply]
    ring

/-- Interior equilibrium invariance of `freqEvolMinus` at `π₋`. -/
@[simp]
theorem freqEvolMinus_const_piMinus (πPlus πMinus V : ℝ) (k : ℕ) :
    freqEvolMinus πPlus πMinus V πMinus k = πMinus := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [freqEvolMinus_succ, ih, freqDriftMinus_apply]
    ring

/-- Boundary equilibrium invariance of `binaryEvol` at `-1`. -/
@[simp]
theorem binaryEvol_const_neg_one (πPlus πMinus V : ℝ) (k : ℕ) :
    binaryEvol πPlus πMinus V (-1) k = -1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Boundary equilibrium invariance of `binaryEvol` at `1`. -/
@[simp]
theorem binaryEvol_const_one (πPlus πMinus V : ℝ) (k : ℕ) :
    binaryEvol πPlus πMinus V 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Interior equilibrium invariance of `binaryEvol` at `π₊ - π₋` when `π₊ + π₋ = 1`. -/
@[simp]
theorem binaryEvol_const_sub {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1) (k : ℕ) :
    binaryEvol πPlus πMinus V (πPlus - πMinus) k = πPlus - πMinus := by
  induction k with
  | zero => rfl
  | succ k ih => rw [binaryEvol_succ, ih, binaryDrift_sub hπ, sub_zero]

/-- Interior equilibrium invariance of `binaryEvol` at `-(π₊ - π₋)` when `π₊ + π₋ = 1`. -/
theorem binaryEvol_const_neg_sub {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1) (k : ℕ) :
    binaryEvol πPlus πMinus V (-(πPlus - πMinus)) k = -(πPlus - πMinus) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [binaryEvol_succ, ih, binaryDrift_neg_sub hπ, sub_zero]

/-! ### Zone invariance, strict monotonicity, and equilibrium convergence -/

/-- Invariance of the lower zone `(0, π₋)` under `freqEvolPlus` when `π₊ + π₋ = 1`, `0 < V ≤ 4`,
and `π₋ < π₊`. -/
theorem freqEvolPlus_mem_Ioo_zero_piMinus {πPlus πMinus V p₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπ_lt : πMinus < πPlus)
    (hp0 : 0 < p₀) (hp : p₀ < πMinus) :
    ∀ k : ℕ, freqEvolPlus πPlus πMinus V p₀ k ∈ Set.Ioo 0 πMinus := by
  intro k
  induction k with
  | zero => exact ⟨hp0, hp⟩
  | succ k ih =>
    have hstep := freqCondMeanPlus_mem_Ioo_zero_piMinus hπ hV0 hV4 hπ_lt ih.1 ih.2
    rw [freqEvolPlus_succ]
    exact ⟨hstep.1, lt_trans hstep.2 ih.2⟩

/-- Strict antitonicity of `freqEvolPlus` on the lower zone `0 < p₀ < π₋` when `π₊ + π₋ = 1`,
`0 < V ≤ 4`, and `π₋ < π₊`. -/
theorem freqEvolPlus_strictAnti_of_lt_piMinus {πPlus πMinus V p₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπ_lt : πMinus < πPlus)
    (hp0 : 0 < p₀) (hp : p₀ < πMinus) :
    StrictAnti (freqEvolPlus πPlus πMinus V p₀) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hk := freqEvolPlus_mem_Ioo_zero_piMinus hπ hV0 hV4 hπ_lt hp0 hp k
  rw [freqEvolPlus_succ]
  exact (freqCondMeanPlus_mem_Ioo_zero_piMinus hπ hV0 hV4 hπ_lt hk.1 hk.2).2

/-- Invariance of the middle zone `(π₋, π₊)` under `freqEvolPlus` when `π₊ + π₋ = 1`,
`0 < V ≤ 4`, and `0 < π₋`. -/
theorem freqEvolPlus_mem_Ioo_piMinus_piPlus {πPlus πMinus V p₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hp1 : πMinus < p₀) (hp2 : p₀ < πPlus) :
    ∀ k : ℕ, freqEvolPlus πPlus πMinus V p₀ k ∈ Set.Ioo πMinus πPlus := by
  have hπPlus : πPlus < 1 := by linarith
  intro k
  induction k with
  | zero => exact ⟨hp1, hp2⟩
  | succ k ih =>
    have hstep := freqCondMeanPlus_mem_Ioo_piMinus_piPlus hV0 hV4 hπMinus hπPlus ih.1 ih.2
    rw [freqEvolPlus_succ]
    exact ⟨lt_trans ih.1 hstep.1, hstep.2⟩

/-- Strict monotonicity of `freqEvolPlus` on the middle zone `π₋ < p₀ < π₊` when `π₊ + π₋ = 1`,
`0 < V ≤ 4`, and `0 < π₋`. -/
theorem freqEvolPlus_strictMono_of_mem_Ioo {πPlus πMinus V p₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hp1 : πMinus < p₀) (hp2 : p₀ < πPlus) :
    StrictMono (freqEvolPlus πPlus πMinus V p₀) := by
  have hπPlus : πPlus < 1 := by linarith
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hk := freqEvolPlus_mem_Ioo_piMinus_piPlus hπ hV0 hV4 hπMinus hp1 hp2 k
  rw [freqEvolPlus_succ]
  exact (freqCondMeanPlus_mem_Ioo_piMinus_piPlus hV0 hV4 hπMinus hπPlus hk.1 hk.2).1

/-- Invariance of the upper zone `(π₊, 1)` under `freqEvolPlus` when `0 < V ≤ 4` and
`0 < π₋ < π₊`. -/
theorem freqEvolPlus_mem_Ioo_piPlus_one {πPlus πMinus V p₀ : ℝ}
    (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus) (hπ : πMinus < πPlus)
    (hp1 : πPlus < p₀) (hp2 : p₀ < 1) :
    ∀ k : ℕ, freqEvolPlus πPlus πMinus V p₀ k ∈ Set.Ioo πPlus 1 := by
  intro k
  induction k with
  | zero => exact ⟨hp1, hp2⟩
  | succ k ih =>
    have hstep := freqCondMeanPlus_mem_Ioo_piPlus_one hV0 hV4 hπMinus hπ ih.1 ih.2
    rw [freqEvolPlus_succ]
    exact ⟨hstep.1, lt_trans hstep.2 ih.2⟩

/-- Strict antitonicity of `freqEvolPlus` on the upper zone `π₊ < p₀ < 1` when `0 < V ≤ 4` and
`0 < π₋ < π₊`. -/
theorem freqEvolPlus_strictAnti_of_piPlus_lt {πPlus πMinus V p₀ : ℝ}
    (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus) (hπ : πMinus < πPlus)
    (hp1 : πPlus < p₀) (hp2 : p₀ < 1) :
    StrictAnti (freqEvolPlus πPlus πMinus V p₀) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hk := freqEvolPlus_mem_Ioo_piPlus_one hV0 hV4 hπMinus hπ hp1 hp2 k
  rw [freqEvolPlus_succ]
  exact (freqCondMeanPlus_mem_Ioo_piPlus_one hV0 hV4 hπMinus hπ hk.1 hk.2).2

private lemma freqDriftPlus_limit_eq_zero {πPlus πMinus V p₀ L : ℝ}
    (hL : Filter.Tendsto (freqEvolPlus πPlus πMinus V p₀) Filter.atTop (nhds L)) :
    freqDriftPlus πPlus πMinus V L = 0 := by
  have hshift : Filter.Tendsto (fun k ↦ freqEvolPlus πPlus πMinus V p₀ (k + 1))
      Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hL
  have hcont : Continuous (fun p ↦ p + freqDriftPlus πPlus πMinus V p) :=
    continuous_id.add continuous_freqDriftPlus
  have hstep : Filter.Tendsto (fun k ↦ freqEvolPlus πPlus πMinus V p₀ (k + 1))
      Filter.atTop (nhds (L + freqDriftPlus πPlus πMinus V L)) :=
    (hcont.continuousAt.tendsto.comp hL).congr fun k ↦
      (freqEvolPlus_succ πPlus πMinus V p₀ k).symm
  have heq : L + freqDriftPlus πPlus πMinus V L = L := tendsto_nhds_unique hstep hshift
  linarith

private lemma tendsto_piPlus_of_mem_Ioo {πPlus πMinus V p₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hp1 : πMinus < p₀) (hp2 : p₀ < πPlus) :
    Filter.Tendsto (freqEvolPlus πPlus πMinus V p₀) Filter.atTop (nhds πPlus) := by
  set P := freqEvolPlus πPlus πMinus V p₀
  have hmono : StrictMono P := freqEvolPlus_strictMono_of_mem_Ioo hπ hV0 hV4 hπMinus hp1 hp2
  have hmem := freqEvolPlus_mem_Ioo_piMinus_piPlus hπ hV0 hV4 hπMinus hp1 hp2
  have hbdd : BddAbove (Set.range P) := ⟨πPlus, by rintro _ ⟨k, rfl⟩; exact (hmem k).2.le⟩
  have hL : Filter.Tendsto P Filter.atTop (nhds (⨆ k, P k)) :=
    tendsto_atTop_ciSup hmono.monotone hbdd
  have h0_le : p₀ ≤ ⨆ k, P k := le_ciSup hbdd 0
  have hle_pi : (⨆ k, P k) ≤ πPlus := ciSup_le fun k ↦ (hmem k).2.le
  have hπPlus : πPlus < 1 := by linarith
  have hroot := (freqDriftPlus_eq_zero_iff hV0.ne').mp (freqDriftPlus_limit_eq_zero hL)
  have heq : (⨆ k, P k) = πPlus := by
    rcases hroot with h0 | h1 | hpp | hpm <;> linarith
  rw [heq] at hL
  exact hL

private lemma tendsto_piPlus_of_piPlus_lt {πPlus πMinus V p₀ : ℝ}
    (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus) (hπ : πMinus < πPlus)
    (hp1 : πPlus < p₀) (hp2 : p₀ < 1) :
    Filter.Tendsto (freqEvolPlus πPlus πMinus V p₀) Filter.atTop (nhds πPlus) := by
  set P := freqEvolPlus πPlus πMinus V p₀
  have hanti : StrictAnti P := freqEvolPlus_strictAnti_of_piPlus_lt hV0 hV4 hπMinus hπ hp1 hp2
  have hmem := freqEvolPlus_mem_Ioo_piPlus_one hV0 hV4 hπMinus hπ hp1 hp2
  have hbdd : BddBelow (Set.range P) := ⟨πPlus, by rintro _ ⟨k, rfl⟩; exact (hmem k).1.le⟩
  have hL : Filter.Tendsto P Filter.atTop (nhds (⨅ k, P k)) :=
    tendsto_atTop_ciInf hanti.antitone hbdd
  have hpi_le : πPlus ≤ ⨅ k, P k := le_ciInf fun k ↦ (hmem k).1.le
  have hle_0 : (⨅ k, P k) ≤ p₀ := ciInf_le hbdd 0
  have hroot := (freqDriftPlus_eq_zero_iff hV0.ne').mp (freqDriftPlus_limit_eq_zero hL)
  have heq : (⨅ k, P k) = πPlus := by
    rcases hroot with h0 | h1 | hpp | hpm <;> linarith
  rw [heq] at hL
  exact hL

/-- Convergence of the positive-frequency evolutionary process `P₊(k)` to the attractive
equilibrium `π₊` across the entire open basin `π₋ < p₀ < 1` when `π₊ + π₋ = 1`, `0 < V ≤ 4`,
and `0 < π₋ < π₊`. -/
theorem thm2_1_attractive_plus {πPlus πMinus V p₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hπ_lt : πMinus < πPlus) (hp0 : πMinus < p₀) (hp1 : p₀ < 1) :
    Filter.Tendsto (freqEvolPlus πPlus πMinus V p₀) Filter.atTop (nhds πPlus) := by
  rcases lt_trichotomy p₀ πPlus with hp_lt | hp_eq | hp_gt
  · exact tendsto_piPlus_of_mem_Ioo hπ hV0 hV4 hπMinus hp0 hp_lt
  · rw [hp_eq]
    exact tendsto_const_nhds.congr fun k ↦ (freqEvolPlus_const_piPlus πPlus πMinus V k).symm
  · exact tendsto_piPlus_of_piPlus_lt hV0 hV4 hπMinus hπ_lt hp_gt hp1

private lemma tendsto_one_sub_freqEvolPlus {πPlus πMinus V q₀ L : ℝ}
    (hπ : πPlus + πMinus = 1)
    (hlim : Filter.Tendsto (freqEvolPlus πPlus πMinus V (1 - q₀)) Filter.atTop (nhds L)) :
    Filter.Tendsto (freqEvolMinus πPlus πMinus V q₀) Filter.atTop (nhds (1 - L)) := by
  have heq : freqEvolMinus πPlus πMinus V q₀ =
      fun k ↦ 1 - freqEvolPlus πPlus πMinus V (1 - q₀) k := by
    ext k
    have h := freqEvolMinus_eq_one_sub (V := V) (p₀ := 1 - q₀) hπ k
    simpa only [sub_sub_cancel] using h
  rw [heq]
  exact (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

/-- Convergence of the negative-frequency evolutionary process `P₋(k)` to the attractive
equilibrium `π₋` across the open basin `0 < q₀ < π₊` when `π₊ + π₋ = 1`, `0 < V ≤ 4`, and
`0 < π₋ < π₊`. -/
theorem thm2_1_attractive_minus {πPlus πMinus V q₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hπ_lt : πMinus < πPlus) (hq0 : 0 < q₀) (hq1 : q₀ < πPlus) :
    Filter.Tendsto (freqEvolMinus πPlus πMinus V q₀) Filter.atTop (nhds πMinus) := by
  have hlim := tendsto_one_sub_freqEvolPlus hπ
    (thm2_1_attractive_plus (p₀ := 1 - q₀) hπ hV0 hV4 hπMinus hπ_lt
      (by linarith) (by linarith))
  have hsub : (1 : ℝ) - πPlus = πMinus := by linarith
  rw [hsub] at hlim
  exact hlim

/-- Convergence of the positive-frequency evolutionary process `P₊(k)` to the boundary state `0`
on the repulsive lower zone `0 < p₀ < π₋` when `π₊ + π₋ = 1`, `0 < V ≤ 4`, and `π₋ < π₊`. -/
theorem thm2_1_repulsive_plus {πPlus πMinus V p₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπ_lt : πMinus < πPlus)
    (hp0 : 0 < p₀) (hp1 : p₀ < πMinus) :
    Filter.Tendsto (freqEvolPlus πPlus πMinus V p₀) Filter.atTop (nhds 0) := by
  set P := freqEvolPlus πPlus πMinus V p₀
  have hanti : StrictAnti P := freqEvolPlus_strictAnti_of_lt_piMinus hπ hV0 hV4 hπ_lt hp0 hp1
  have hmem := freqEvolPlus_mem_Ioo_zero_piMinus hπ hV0 hV4 hπ_lt hp0 hp1
  have hbdd : BddBelow (Set.range P) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hmem k).1.le⟩
  have hL : Filter.Tendsto P Filter.atTop (nhds (⨅ k, P k)) :=
    tendsto_atTop_ciInf hanti.antitone hbdd
  have h0_le : 0 ≤ ⨅ k, P k := le_ciInf fun k ↦ (hmem k).1.le
  have hle_p0 : (⨅ k, P k) ≤ p₀ := ciInf_le hbdd 0
  have hπPlus : πPlus < 1 := by linarith
  have hroot := (freqDriftPlus_eq_zero_iff hV0.ne').mp (freqDriftPlus_limit_eq_zero hL)
  have heq : (⨅ k, P k) = 0 := by
    rcases hroot with h0 | h1 | hpp | hpm <;> linarith
  rw [heq] at hL
  exact hL

/-- Convergence of the negative-frequency evolutionary process `P₋(k)` to the boundary state `1`
on the repulsive upper zone `π₊ < q₀ < 1` when `π₊ + π₋ = 1`, `0 < V ≤ 4`, and `π₋ < π₊`. -/
theorem thm2_1_repulsive_minus {πPlus πMinus V q₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπ_lt : πMinus < πPlus)
    (hq0 : πPlus < q₀) (hq1 : q₀ < 1) :
    Filter.Tendsto (freqEvolMinus πPlus πMinus V q₀) Filter.atTop (nhds 1) := by
  have hlim := tendsto_one_sub_freqEvolPlus hπ
    (thm2_1_repulsive_plus (p₀ := 1 - q₀) hπ hV0 hV4 hπ_lt (by linarith) (by linarith))
  rw [sub_zero] at hlim
  exact hlim

/-! ### Binary evolutionary process zone invariance and convergence -/

/-- Invariance of the lower binary zone `(-1, -(π₊ - π₋))` under `binaryEvol` when
`π₊ + π₋ = 1`, `0 < V ≤ 4`, and `π₋ < π₊`. -/
theorem binaryEvol_mem_Ioo_neg_one_neg_sub {πPlus πMinus V c₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπ_lt : πMinus < πPlus)
    (hc0 : -1 < c₀) (hc1 : c₀ < -(πPlus - πMinus)) :
    ∀ k : ℕ, binaryEvol πPlus πMinus V c₀ k ∈ Set.Ioo (-1) (-(πPlus - πMinus)) := by
  intro k
  have hk := freqEvolPlus_mem_Ioo_zero_piMinus hπ hV0 hV4 hπ_lt
    (by linarith : 0 < (1 + c₀) / 2) (by linarith : (1 + c₀) / 2 < πMinus) k
  rw [freqEvolPlus_half_add_eq hπ k] at hk
  exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- Strict antitonicity of `binaryEvol` on the lower binary zone `-1 < c₀ < -(π₊ - π₋)` when
`π₊ + π₋ = 1`, `0 < V ≤ 4`, and `π₋ < π₊`. -/
theorem binaryEvol_strictAnti_of_lt_neg_sub {πPlus πMinus V c₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπ_lt : πMinus < πPlus)
    (hc0 : -1 < c₀) (hc1 : c₀ < -(πPlus - πMinus)) :
    StrictAnti (binaryEvol πPlus πMinus V c₀) := by
  have hanti := freqEvolPlus_strictAnti_of_lt_piMinus hπ hV0 hV4 hπ_lt
    (by linarith : 0 < (1 + c₀) / 2) (by linarith : (1 + c₀) / 2 < πMinus)
  intro m n hmn
  have hm := freqEvolPlus_half_add_eq (V := V) (c₀ := c₀) hπ m
  have hn := freqEvolPlus_half_add_eq (V := V) (c₀ := c₀) hπ n
  linarith [hanti hmn]

/-- Invariance of the middle binary zone `(-(π₊ - π₋), π₊ - π₋)` under `binaryEvol` when
`π₊ + π₋ = 1`, `0 < V ≤ 4`, and `0 < π₋`. -/
theorem binaryEvol_mem_Ioo_neg_sub_sub {πPlus πMinus V c₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hc0 : -(πPlus - πMinus) < c₀) (hc1 : c₀ < πPlus - πMinus) :
    ∀ k : ℕ, binaryEvol πPlus πMinus V c₀ k ∈ Set.Ioo (-(πPlus - πMinus)) (πPlus - πMinus) := by
  intro k
  have hk := freqEvolPlus_mem_Ioo_piMinus_piPlus hπ hV0 hV4 hπMinus
    (by linarith : πMinus < (1 + c₀) / 2) (by linarith : (1 + c₀) / 2 < πPlus) k
  rw [freqEvolPlus_half_add_eq hπ k] at hk
  exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- Strict monotonicity of `binaryEvol` on the middle binary zone
`-(π₊ - π₋) < c₀ < π₊ - π₋` when `π₊ + π₋ = 1`, `0 < V ≤ 4`, and `0 < π₋`. -/
theorem binaryEvol_strictMono_of_mem_Ioo {πPlus πMinus V c₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hc0 : -(πPlus - πMinus) < c₀) (hc1 : c₀ < πPlus - πMinus) :
    StrictMono (binaryEvol πPlus πMinus V c₀) := by
  have hmono := freqEvolPlus_strictMono_of_mem_Ioo hπ hV0 hV4 hπMinus
    (by linarith : πMinus < (1 + c₀) / 2) (by linarith : (1 + c₀) / 2 < πPlus)
  intro m n hmn
  have hm := freqEvolPlus_half_add_eq (V := V) (c₀ := c₀) hπ m
  have hn := freqEvolPlus_half_add_eq (V := V) (c₀ := c₀) hπ n
  linarith [hmono hmn]

/-- Invariance of the upper binary zone `(π₊ - π₋, 1)` under `binaryEvol` when
`π₊ + π₋ = 1`, `0 < V ≤ 4`, and `0 < π₋ < π₊`. -/
theorem binaryEvol_mem_Ioo_sub_one {πPlus πMinus V c₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hπ_lt : πMinus < πPlus) (hc0 : πPlus - πMinus < c₀) (hc1 : c₀ < 1) :
    ∀ k : ℕ, binaryEvol πPlus πMinus V c₀ k ∈ Set.Ioo (πPlus - πMinus) 1 := by
  intro k
  have hk := freqEvolPlus_mem_Ioo_piPlus_one hV0 hV4 hπMinus hπ_lt
    (by linarith : πPlus < (1 + c₀) / 2) (by linarith : (1 + c₀) / 2 < 1) k
  rw [freqEvolPlus_half_add_eq hπ k] at hk
  exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- Strict antitonicity of `binaryEvol` on the upper binary zone `π₊ - π₋ < c₀ < 1` when
`π₊ + π₋ = 1`, `0 < V ≤ 4`, and `0 < π₋ < π₊`. -/
theorem binaryEvol_strictAnti_of_sub_lt {πPlus πMinus V c₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hπ_lt : πMinus < πPlus) (hc0 : πPlus - πMinus < c₀) (hc1 : c₀ < 1) :
    StrictAnti (binaryEvol πPlus πMinus V c₀) := by
  have hanti := freqEvolPlus_strictAnti_of_piPlus_lt hV0 hV4 hπMinus hπ_lt
    (by linarith : πPlus < (1 + c₀) / 2) (by linarith : (1 + c₀) / 2 < 1)
  intro m n hmn
  have hm := freqEvolPlus_half_add_eq (V := V) (c₀ := c₀) hπ m
  have hn := freqEvolPlus_half_add_eq (V := V) (c₀ := c₀) hπ n
  linarith [hanti hmn]

private lemma tendsto_two_mul_freqEvolPlus_sub_one {πPlus πMinus V c₀ L : ℝ}
    (hπ : πPlus + πMinus = 1)
    (hlim : Filter.Tendsto (freqEvolPlus πPlus πMinus V ((1 + c₀) / 2))
      Filter.atTop (nhds L)) :
    Filter.Tendsto (binaryEvol πPlus πMinus V c₀) Filter.atTop (nhds (2 * L - 1)) := by
  have heq : binaryEvol πPlus πMinus V c₀ =
      fun k ↦ 2 * freqEvolPlus πPlus πMinus V ((1 + c₀) / 2) k - 1 := by
    ext k
    have h := binaryEvol_eq_two_mul_freqEvolPlus_sub_one (V := V) (p₀ := (1 + c₀) / 2) hπ k
    have hc : 2 * ((1 + c₀) / 2) - 1 = c₀ := by ring
    simpa only [hc] using h
  rw [heq]
  exact ((tendsto_const_nhds (x := (2 : ℝ))).mul hlim).sub (tendsto_const_nhds (x := (1 : ℝ)))

/-- Convergence of the binary evolutionary process `C(k)` to the attractive equilibrium `π₊ - π₋`
across the open basin `-(π₊ - π₋) < c₀ < 1` when `π₊ + π₋ = 1`, `0 < V ≤ 4`, and
`0 < π₋ < π₊`. -/
theorem thm2_2_attractive {πPlus πMinus V c₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hπ_lt : πMinus < πPlus) (hc0 : -(πPlus - πMinus) < c₀) (hc1 : c₀ < 1) :
    Filter.Tendsto (binaryEvol πPlus πMinus V c₀) Filter.atTop (nhds (πPlus - πMinus)) := by
  have hlim := tendsto_two_mul_freqEvolPlus_sub_one hπ
    (thm2_1_attractive_plus (p₀ := (1 + c₀) / 2) hπ hV0 hV4 hπMinus hπ_lt
      (by linarith) (by linarith))
  have hsub : 2 * πPlus - 1 = πPlus - πMinus := by linarith
  rw [hsub] at hlim
  exact hlim

/-- Convergence of the binary evolutionary process `C(k)` to the boundary state `-1` on the
repulsive lower zone `-1 < c₀ < -(π₊ - π₋)` when `π₊ + π₋ = 1`, `0 < V ≤ 4`, and
`π₋ < π₊`. -/
theorem thm2_2_repulsive {πPlus πMinus V c₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπ_lt : πMinus < πPlus)
    (hc0 : -1 < c₀) (hc1 : c₀ < -(πPlus - πMinus)) :
    Filter.Tendsto (binaryEvol πPlus πMinus V c₀) Filter.atTop (nhds (-1)) := by
  have hlim := tendsto_two_mul_freqEvolPlus_sub_one hπ
    (thm2_1_repulsive_plus (p₀ := (1 + c₀) / 2) hπ hV0 hV4 hπ_lt
      (by linarith) (by linarith))
  have hsub : (2 : ℝ) * 0 - 1 = -1 := by norm_num
  rw [hsub] at hlim
  exact hlim

/-! ### Economic space interpretation corollaries -/

/-- Economic capital reduction regime: when `K > 0` and initial relative capital `K p₀` exceeds
`K π₊` (with `p₀ < 1`), `K P₊(k)` strictly decreases toward the equilibrium capital `K π₊`. -/
theorem econ_capital_reduction {πPlus πMinus V p₀ K : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hπ_lt : πMinus < πPlus) (hp0 : πPlus < p₀) (hp1 : p₀ < 1) (hK : 0 < K) :
    StrictAnti (fun k ↦ K * freqEvolPlus πPlus πMinus V p₀ k) ∧
      Filter.Tendsto (fun k ↦ K * freqEvolPlus πPlus πMinus V p₀ k)
        Filter.atTop (nhds (K * πPlus)) := by
  have hanti := freqEvolPlus_strictAnti_of_piPlus_lt hV0 hV4 hπMinus hπ_lt hp0 hp1
  have hlim := thm2_1_attractive_plus hπ hV0 hV4 hπMinus hπ_lt (lt_trans hπ_lt hp0) hp1
  exact ⟨fun _ _ h ↦ mul_lt_mul_of_pos_left (hanti h) hK, (tendsto_const_nhds (x := K)).mul hlim⟩

/-- Economic capital growth regime: when `K > 0` and initial relative capital `K p₀` lies in
`(K π₋, K π₊)`, `K P₊(k)` strictly increases toward the equilibrium capital `K π₊`. -/
theorem econ_capital_growth {πPlus πMinus V p₀ K : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπMinus : 0 < πMinus)
    (hp1 : πMinus < p₀) (hp2 : p₀ < πPlus) (hK : 0 < K) :
    StrictMono (fun k ↦ K * freqEvolPlus πPlus πMinus V p₀ k) ∧
      Filter.Tendsto (fun k ↦ K * freqEvolPlus πPlus πMinus V p₀ k)
        Filter.atTop (nhds (K * πPlus)) := by
  have hmono := freqEvolPlus_strictMono_of_mem_Ioo hπ hV0 hV4 hπMinus hp1 hp2
  have hlim := thm2_1_attractive_plus hπ hV0 hV4 hπMinus (lt_trans hp1 hp2) hp1 (by linarith)
  exact ⟨fun _ _ h ↦ mul_lt_mul_of_pos_left (hmono h) hK, (tendsto_const_nhds (x := K)).mul hlim⟩

/-- Economic impoverishment regime: when `K > 0` and initial relative capital `K p₀` lies below
`K π₋` (with `0 < p₀`), `K P₊(k)` strictly decreases toward `0`. -/
theorem econ_impoverishment {πPlus πMinus V p₀ K : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπ_lt : πMinus < πPlus)
    (hp0 : 0 < p₀) (hp1 : p₀ < πMinus) (hK : 0 < K) :
    StrictAnti (fun k ↦ K * freqEvolPlus πPlus πMinus V p₀ k) ∧
      Filter.Tendsto (fun k ↦ K * freqEvolPlus πPlus πMinus V p₀ k)
        Filter.atTop (nhds 0) := by
  have hanti := freqEvolPlus_strictAnti_of_lt_piMinus hπ hV0 hV4 hπ_lt hp0 hp1
  have hlim := (tendsto_const_nhds (x := K)).mul
    (thm2_1_repulsive_plus hπ hV0 hV4 hπ_lt hp0 hp1)
  rw [mul_zero] at hlim
  exact ⟨fun _ _ h ↦ mul_lt_mul_of_pos_left (hanti h) hK, hlim⟩

/-! ### Source discrepancy counterexamples -/

/-- Counterexample showing that at the upper boundary `P₊(0) = 1`, `freqEvolPlus` stays constant
at `1` and does not converge to `π₊` when `π₊ + π₋ = 1` and `0 < π₋`. -/
theorem freqEvolPlus_one_not_tendsto_piPlus {πPlus πMinus V : ℝ}
    (hπ : πPlus + πMinus = 1) (hπMinus : 0 < πMinus) :
    ¬ Filter.Tendsto (freqEvolPlus πPlus πMinus V 1) Filter.atTop (nhds πPlus) := by
  intro hlim
  have hconst : Filter.Tendsto (freqEvolPlus πPlus πMinus V 1) Filter.atTop (nhds 1) := by
    have hfun : freqEvolPlus πPlus πMinus V 1 = fun _ ↦ 1 :=
      funext (freqEvolPlus_const_one πPlus πMinus V)
    rw [hfun]
    exact tendsto_const_nhds
  have heq : (1 : ℝ) = πPlus := tendsto_nhds_unique hconst hlim
  linarith

/-- Counterexample showing that at the upper boundary `P₋(0) = 1`, `freqEvolMinus` stays constant
at `1` and does not converge to `π₋` when `π₊ + π₋ = 1` and `0 < π₊`. -/
theorem freqEvolMinus_one_not_tendsto_piMinus {πPlus πMinus V : ℝ}
    (hπ : πPlus + πMinus = 1) (hπPlus : 0 < πPlus) :
    ¬ Filter.Tendsto (freqEvolMinus πPlus πMinus V 1) Filter.atTop (nhds πMinus) := by
  intro hlim
  have hconst : Filter.Tendsto (freqEvolMinus πPlus πMinus V 1) Filter.atTop (nhds 1) := by
    have hfun : freqEvolMinus πPlus πMinus V 1 = fun _ ↦ 1 :=
      funext (freqEvolMinus_const_one πPlus πMinus V)
    rw [hfun]
    exact tendsto_const_nhds
  have heq : (1 : ℝ) = πMinus := tendsto_nhds_unique hconst hlim
  linarith

/-- Counterexample showing that on the lower binary zone `-1 < c₀ < -(π₊ - π₋)`, `binaryEvol`
converges to `-1` and cannot converge to `0`. -/
theorem binaryEvol_repulsive_not_tendsto_zero {πPlus πMinus V c₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4) (hπ_lt : πMinus < πPlus)
    (hc0 : -1 < c₀) (hc1 : c₀ < -(πPlus - πMinus)) :
    ¬ Filter.Tendsto (binaryEvol πPlus πMinus V c₀) Filter.atTop (nhds 0) := by
  intro hlim
  have hneg1 := thm2_2_repulsive hπ hV0 hV4 hπ_lt hc0 hc1
  have heq : (-1 : ℝ) = 0 := tendsto_nhds_unique hneg1 hlim
  norm_num at heq

private lemma paperRawBinaryDrift_pos_of_mem_Ioo {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hπMinus : 0 < πMinus)
    (hc : c ∈ Set.Ioo (-(πPlus - πMinus)) (πPlus - πMinus)) :
    0 < paperRawBinaryDrift (πPlus - πMinus) V c := by
  have hbin := binaryDrift_eq_neg_half_paperRawBinaryDrift (V := V) (c := c) hπ
  have hneg := binaryDrift_neg_of_mem_Ioo hπ hV0 hπMinus hc
  linarith

/-- Counterexample showing that on the middle binary zone `-(π₊ - π₋) < c₀ < π₊ - π₋` with
`0 < π₋ < π₊`, `π₊ + π₋ = 1`, and `0 < V ≤ 2`, the raw polynomial recurrence `paperRawBinaryEvol`
is strictly decreasing rather than increasing toward `π₊ - π₋`. -/
theorem paperRawBinaryEvol_strictAnti_of_mem_Ioo {πPlus πMinus V c₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV2 : V ≤ 2) (hπMinus : 0 < πMinus)
    (hc1 : -(πPlus - πMinus) < c₀) (hc2 : c₀ < πPlus - πMinus) :
    StrictAnti (paperRawBinaryEvol (πPlus - πMinus) V c₀) := by
  have hmem : ∀ k : ℕ,
      paperRawBinaryEvol (πPlus - πMinus) V c₀ k ∈
        Set.Ioo (-(πPlus - πMinus)) (πPlus - πMinus) := by
    intro k
    induction k with
    | zero => exact ⟨hc1, hc2⟩
    | succ k ih =>
      set c := paperRawBinaryEvol (πPlus - πMinus) V c₀ k
      have hpos := paperRawBinaryDrift_pos_of_mem_Ioo hπ hV0 hπMinus ih
      rw [paperRawBinaryEvol_succ]
      refine ⟨?_, by linarith [ih.2]⟩
      have hsub_pos : 0 < (c + (πPlus - πMinus)) -
          paperRawBinaryDrift (πPlus - πMinus) V c := by
        have hfac : (c + (πPlus - πMinus)) - paperRawBinaryDrift (πPlus - πMinus) V c =
            (c + (πPlus - πMinus)) * (1 - (V / 4) * (1 - c ^ 2) * ((πPlus - πMinus) - c)) := by
          rw [paperRawBinaryDrift_apply]
          ring
        rw [hfac]
        have hπ_lt_one : πPlus - πMinus < 1 := by linarith
        have h1c : 1 - c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
        have hdiff : (πPlus - πMinus) - c < 2 := by linarith [ih.1, ih.2]
        have h1c_pos : 0 < 1 - c ^ 2 := by nlinarith [ih.1, ih.2]
        have hdiff_pos : 0 < (πPlus - πMinus) - c := sub_pos.mpr ih.2
        have hprod1 : (1 - c ^ 2) * ((πPlus - πMinus) - c) < 2 := by nlinarith
        have hV4_le : V / 4 ≤ 1 / 2 := by linarith
        have hbound : (V / 4) * (1 - c ^ 2) * ((πPlus - πMinus) - c) < 1 := by
          have h1 : (V / 4) * ((1 - c ^ 2) * ((πPlus - πMinus) - c)) ≤
              (1 / 2) * ((1 - c ^ 2) * ((πPlus - πMinus) - c)) :=
            mul_le_mul_of_nonneg_right hV4_le (by positivity)
          linarith
        exact mul_pos (by linarith [ih.1]) (sub_pos.mpr hbound)
      linarith
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hpos := paperRawBinaryDrift_pos_of_mem_Ioo hπ hV0 hπMinus (hmem k)
  rw [paperRawBinaryEvol_succ]
  linarith

end Papers.arxiv_2008_03571
