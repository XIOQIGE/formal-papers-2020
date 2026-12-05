module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bishop, Michal Ferov, "Density of
   Metric Small Cancellation in Finitely Presented Groups", arXiv:2002.07356 (updated 2020-09-08),
   https://arxiv.org/abs/2002.07356, DOI: https://doi.org/10.46298/jgcc.2020.12.2.6200 (J. Groups
   Complex. Cryptol. 12(2), 2020, gcc:6200). Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2002_07356.Presentations
import PaperLib.GroupTheory.Equations.PowerEquation

/-!
# Upper Bounds on Metric Small Cancellation Density

This module formalizes Subsection 3.2 (Proposition 3.5 and Corollary 3.6) of Alex Bishop and
Michal Ferov, *Density of Metric Small Cancellation in Finitely Presented Groups*
(`arXiv:2002.07356`, DOI `10.46298/jgcc.2020.12.2.6200`).

## Main declarations

* **Proposition 3.5 components**: `upperOmega`, `upperBeta`, `upperBetaFormula`, `upperAlpha`,
  `upperRepairedCap`, `upperFactor`, `upperProbBound`, `upperProbBoundFormula`,
  `upperProbBoundPrinted`, `upperOmega_pos`, `upperOmega_le_crCount`, `upperOmega_antitone`,
  `two_le_upperAlpha`, `upperFactor_pos`, `upperFactor_le_crCount`, `upperProbBound_pos`,
  `upperProbBound_nonneg`, `upperProbBound_le_one`, `upperProbBound_le_upperProbBoundFormula`.
* **Proposition 3.5 & Corollary 3.6**: `smallCancProb_eq_zero_of_frCount_lt`,
  `smallCancProb_le_upperProbBound`, `smallCancProb_le_upperProbBoundFormula`,
  `upperProbBound_le_rough_upper`, `smallCancProb_le_rough_upper`.
* **Boundary witnesses for Proposition 3.5**: `erratum_prop_upper_bound_exact_fr_witness_one`,
  `erratum_prop_upper_bound_exact_fr_witness_two`.

## Formalization notes

* **Boundary block cap in Proposition 3.5 ($\ell \bmod \lceil \lambda \ell \rceil = 0$)**:
  when $\ell_2 = 0$, the remainder prefix $b_i$ is empty ($\mathrm{FR}(r, 0) = 1$), so $a_{i,1}$
  has $\mathrm{FR}(r, \lceil \lambda \ell \rceil)$ choices rather than
  $(2r - 1)^{\lceil \lambda \ell \rceil}$ (`erratum_prop_upper_bound_exact_fr_witness_one` and
  `erratum_prop_upper_bound_exact_fr_witness_two`). `upperRepairedCap` repairs this boundary case
  sharply in `upperProbBound`, while `smallCancProb_le_upperProbBoundFormula` proves the literal
  `frFormula` variant. See `README.md`.
-/

@[expose] public section

open FreeGroup

namespace Papers.arxiv_2002_07356

section UpperBoundDefinitions

/-- The prefix-exclusion upper bound $\omega_i(r, \lambda, \ell)$ on the number of valid choices
for the $i$-th relator ($1$-based index `i`), given `2 * (i - 1) * l` avoided length-`c`
prefixes of the preceding relators. Uses an integer exponent
`(l : ℤ) - (Nat.ceil (lam * l) : ℤ) - 1` so the boundary `l = Nat.ceil (lam * l)` gives `-1`. -/
noncomputable def upperOmega (r : ℕ) (lam : ℝ) (l i : ℕ) : ℝ :=
  (crCount r l : ℝ) -
    4 * ((i : ℝ) - 1) * (l : ℝ) * ((r : ℝ) - 1) *
      (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (Nat.ceil (lam * l) : ℤ) - 1)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.upperOmega`. -/
lemma upperOmega_def (r : ℕ) (lam : ℝ) (l i : ℕ) :
    upperOmega r lam l i =
      (crCount r l : ℝ) -
        4 * ((i : ℝ) - 1) * (l : ℝ) * ((r : ℝ) - 1) *
          (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (Nat.ceil (lam * l) : ℤ) - 1) := rfl

/-- At `i = 1`, `upperOmega r lam l 1` equals `crCount r l`. -/
@[simp, grind =]
lemma upperOmega_one (r : ℕ) (lam : ℝ) (l : ℕ) :
    upperOmega r lam l 1 = (crCount r l : ℝ) := by simp [upperOmega_def]

/-- Exact freely reduced count $\beta(r, \lambda, \ell) = \mathrm{frCount}(r, \ell \bmod c)$ for
the initial remainder block $b_i$ of length $\ell \bmod \lceil \lambda \ell \rceil$. -/
noncomputable def upperBeta (r : ℕ) (lam : ℝ) (l : ℕ) : ℕ := frCount r (l % Nat.ceil (lam * l))

/-- Definitional unfolding of `Papers.arxiv_2002_07356.upperBeta`. -/
lemma upperBeta_def (r : ℕ) (lam : ℝ) (l : ℕ) :
    upperBeta r lam l = frCount r (l % Nat.ceil (lam * l)) := rfl

/-- For `1 ≤ r`, `upperBeta r lam l` is strictly positive. -/
lemma upperBeta_pos {r : ℕ} (hr : 1 ≤ r) (lam : ℝ) (l : ℕ) : 0 < upperBeta r lam l :=
  frCount_pos hr _

/-- Closed-form $\mathrm{frFormula}$ variant of `upperBeta`, equal to `2 * r` when
$\ell \bmod \lceil \lambda \ell \rceil = 0$. -/
noncomputable def upperBetaFormula (r : ℕ) (lam : ℝ) (l : ℕ) : ℕ :=
  frFormula r (l % Nat.ceil (lam * l))

/-- Definitional unfolding of `Papers.arxiv_2002_07356.upperBetaFormula`. -/
lemma upperBetaFormula_def (r : ℕ) (lam : ℝ) (l : ℕ) :
    upperBetaFormula r lam l = frFormula r (l % Nat.ceil (lam * l)) := rfl

/-- For `1 ≤ r`, `upperBeta r lam l ≤ upperBetaFormula r lam l`. -/
lemma upperBeta_le_upperBetaFormula {r : ℕ} (hr : 1 ≤ r) (lam : ℝ) (l : ℕ) :
    upperBeta r lam l ≤ upperBetaFormula r lam l := by
  rw [upperBeta_def, upperBetaFormula_def]
  rcases Nat.eq_zero_or_pos (l % Nat.ceil (lam * l)) with h0 | hpos
  · rw [h0, frCount_zero, frFormula_zero]; omega
  · rw [frCount_eq_frFormula r hpos]

/-- When `0 < l % Nat.ceil (lam * l)`, `upperBeta r lam l` equals `upperBetaFormula r lam l`. -/
lemma upperBeta_eq_upperBetaFormula_of_mod_pos (r : ℕ) {lam : ℝ} {l : ℕ}
    (h : 0 < l % Nat.ceil (lam * l)) : upperBeta r lam l = upperBetaFormula r lam l := by
  rw [upperBeta_def, upperBetaFormula_def, frCount_eq_frFormula r h]

/-- Remaining freely reduced prefix count $\alpha_{i,k}(r, \lambda, \ell)$ available for the
$k$-th block $a_{i,k}$ ($1$-based `i`, `k`). -/
noncomputable def upperAlpha (r : ℕ) (lam : ℝ) (l i k : ℕ) : ℕ :=
  frCount r (Nat.ceil (lam * l)) - 2 * (i - 1) * l -
    if k ≤ 1 then 0 else 2 * ((k - 2) * Nat.ceil (lam * l) + l % Nat.ceil (lam * l) + 1)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.upperAlpha`. -/
lemma upperAlpha_def (r : ℕ) (lam : ℝ) (l i k : ℕ) :
    upperAlpha r lam l i k =
      frCount r (Nat.ceil (lam * l)) - 2 * (i - 1) * l -
        if k ≤ 1 then 0
        else 2 * ((k - 2) * Nat.ceil (lam * l) + l % Nat.ceil (lam * l) + 1) := rfl

/-- At `k = 1`, `upperAlpha r lam l i 1 = frCount r (Nat.ceil (lam * l)) - 2 * (i - 1) * l`. -/
@[simp, grind =]
lemma upperAlpha_one (r : ℕ) (lam : ℝ) (l i : ℕ) :
    upperAlpha r lam l i 1 = frCount r (Nat.ceil (lam * l)) - 2 * (i - 1) * l := by
  simp [upperAlpha_def]

/-- `upperAlpha r lam l i k` is always at most `frCount r (Nat.ceil (lam * l))`. -/
lemma upperAlpha_le_frCount (r : ℕ) (lam : ℝ) (l i k : ℕ) :
    upperAlpha r lam l i k ≤ frCount r (Nat.ceil (lam * l)) :=
  (Nat.sub_le _ _).trans (Nat.sub_le _ _)

/-- Evaluation of `upperAlpha` for `2 ≤ k`. -/
lemma upperAlpha_of_two_le (r : ℕ) (lam : ℝ) (l i : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    upperAlpha r lam l i k =
      frCount r (Nat.ceil (lam * l)) - 2 * (i - 1) * l -
        2 * ((k - 2) * Nat.ceil (lam * l) + l % Nat.ceil (lam * l) + 1) := by
  have hk' : ¬ k ≤ 1 := by omega
  simp [upperAlpha_def, hk']

/-- Repaired local extension cap for the $k$-th block $a_{i,k}$ of length
`c = Nat.ceil (lam * l)`: when `k = 1` and `l % c = 0`, $a_{i,1}$ starts at offset $0$ of $w_i$
with $b_i = 1$, giving `frCount r c` choices rather than `(2 * r - 1) ^ c`. -/
noncomputable def upperRepairedCap (r : ℕ) (lam : ℝ) (l k : ℕ) : ℕ :=
  if k = 1 ∧ l % Nat.ceil (lam * l) = 0 then frCount r (Nat.ceil (lam * l))
  else (2 * r - 1) ^ Nat.ceil (lam * l)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.upperRepairedCap`. -/
lemma upperRepairedCap_def (r : ℕ) (lam : ℝ) (l k : ℕ) :
    upperRepairedCap r lam l k =
      if k = 1 ∧ l % Nat.ceil (lam * l) = 0 then frCount r (Nat.ceil (lam * l))
      else (2 * r - 1) ^ Nat.ceil (lam * l) := rfl

/-- When `l % Nat.ceil (lam * l) = 0`,
`upperRepairedCap r lam l 1 = frCount r (Nat.ceil (lam * l))`. -/
lemma upperRepairedCap_one_of_mod_eq_zero (r : ℕ) {lam : ℝ} {l : ℕ}
    (h : l % Nat.ceil (lam * l) = 0) :
    upperRepairedCap r lam l 1 = frCount r (Nat.ceil (lam * l)) := by simp [upperRepairedCap_def, h]

/-- When `k ≠ 1`, `upperRepairedCap r lam l k = (2 * r - 1) ^ Nat.ceil (lam * l)`. -/
lemma upperRepairedCap_eq_pow_of_ne_one (r : ℕ) (lam : ℝ) (l : ℕ) {k : ℕ} (hk : k ≠ 1) :
    upperRepairedCap r lam l k = (2 * r - 1) ^ Nat.ceil (lam * l) := by
  simp [upperRepairedCap_def, hk]

/-- When `l % Nat.ceil (lam * l) ≠ 0`,
`upperRepairedCap r lam l k = (2 * r - 1) ^ Nat.ceil (lam * l)`. -/
lemma upperRepairedCap_eq_pow_of_mod_ne_zero (r : ℕ) {lam : ℝ} {l : ℕ}
    (h : l % Nat.ceil (lam * l) ≠ 0) (k : ℕ) :
    upperRepairedCap r lam l k = (2 * r - 1) ^ Nat.ceil (lam * l) := by
  simp [upperRepairedCap_def, h]

/-- For `1 ≤ r`, `upperRepairedCap r lam l k` is strictly positive. -/
lemma upperRepairedCap_pos {r : ℕ} (hr : 1 ≤ r) (lam : ℝ) (l k : ℕ) :
    0 < upperRepairedCap r lam l k := by
  rw [upperRepairedCap_def]; split_ifs
  · exact frCount_pos hr _
  · exact Nat.pow_pos (by omega)

/-- Repaired inductive upper bound on the number of valid choices for the $i$-th relator ($1$-based
index `i`) given the first `i - 1` relators. -/
noncomputable def upperFactor (r : ℕ) (lam : ℝ) (l i : ℕ) : ℝ :=
  min (upperOmega r lam l i)
    ((upperBeta r lam l : ℝ) *
      ∏ k ∈ Finset.Icc 1 (l / Nat.ceil (lam * l)),
        ((min (upperRepairedCap r lam l k) (upperAlpha r lam l i k) : ℕ) : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2002_07356.upperFactor`. -/
lemma upperFactor_def (r : ℕ) (lam : ℝ) (l i : ℕ) :
    upperFactor r lam l i =
      min (upperOmega r lam l i)
        ((upperBeta r lam l : ℝ) *
          ∏ k ∈ Finset.Icc 1 (l / Nat.ceil (lam * l)),
            ((min (upperRepairedCap r lam l k) (upperAlpha r lam l i k) : ℕ) : ℝ)) := rfl

/-- Repaired upper bound on the metric small cancellation probability $p_\lambda(r, \ell, \ell, m)$
using exact `frCount` and `upperRepairedCap`. -/
noncomputable def upperProbBound (r : ℕ) (lam : ℝ) (l m : ℕ) : ℝ :=
  if frCount r (Nat.ceil (lam * l)) < 2 * m * l then 0
  else ((crCount r l : ℝ) ^ m)⁻¹ * ∏ i ∈ Finset.Icc 1 m, upperFactor r lam l i

/-- Definitional unfolding of `Papers.arxiv_2002_07356.upperProbBound`. -/
lemma upperProbBound_def (r : ℕ) (lam : ℝ) (l m : ℕ) :
    upperProbBound r lam l m =
      if frCount r (Nat.ceil (lam * l)) < 2 * m * l then 0
      else ((crCount r l : ℝ) ^ m)⁻¹ * ∏ i ∈ Finset.Icc 1 m, upperFactor r lam l i := rfl

/-- At `m = 0`, `upperProbBound r lam l 0 = 1`. -/
@[simp, grind =]
lemma upperProbBound_zero (r : ℕ) (lam : ℝ) (l : ℕ) : upperProbBound r lam l 0 = 1 := by
  simp [upperProbBound_def]

/-- Literal printed closed-form upper bound on $p_\lambda(r, \ell, \ell, m)$ interpreting
$\mathrm{FR}$ as `frFormula` (`upperBetaFormula`) and capping each block by
`(2 * r - 1) ^ Nat.ceil (lam * l)`. -/
noncomputable def upperProbBoundFormula (r : ℕ) (lam : ℝ) (l m : ℕ) : ℝ :=
  if frCount r (Nat.ceil (lam * l)) < 2 * m * l then 0
  else ((crCount r l : ℝ) ^ m)⁻¹ *
    ∏ i ∈ Finset.Icc 1 m,
      min (upperOmega r lam l i)
        ((upperBetaFormula r lam l : ℝ) *
          ∏ k ∈ Finset.Icc 1 (l / Nat.ceil (lam * l)),
            ((min ((2 * r - 1) ^ Nat.ceil (lam * l)) (upperAlpha r lam l i k) : ℕ) : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2002_07356.upperProbBoundFormula`. -/
lemma upperProbBoundFormula_def (r : ℕ) (lam : ℝ) (l m : ℕ) :
    upperProbBoundFormula r lam l m =
      if frCount r (Nat.ceil (lam * l)) < 2 * m * l then 0
      else ((crCount r l : ℝ) ^ m)⁻¹ *
        ∏ i ∈ Finset.Icc 1 m,
          min (upperOmega r lam l i)
            ((upperBetaFormula r lam l : ℝ) *
              ∏ k ∈ Finset.Icc 1 (l / Nat.ceil (lam * l)),
                ((min ((2 * r - 1) ^ Nat.ceil (lam * l)) (upperAlpha r lam l i k) : ℕ) : ℝ)) :=
  rfl

/-- At `m = 0`, `upperProbBoundFormula r lam l 0 = 1`. -/
@[simp, grind =]
lemma upperProbBoundFormula_zero (r : ℕ) (lam : ℝ) (l : ℕ) :
    upperProbBoundFormula r lam l 0 = 1 := by simp [upperProbBoundFormula_def]

/-- Unrepaired printed upper bound using exact `upperBeta` (`frCount`) together with the
printed block cap `(2 * r - 1) ^ Nat.ceil (lam * l)`, which undercounts valid relators when
`l % Nat.ceil (lam * l) = 0`. -/
noncomputable def upperProbBoundPrinted (r : ℕ) (lam : ℝ) (l m : ℕ) : ℝ :=
  if frCount r (Nat.ceil (lam * l)) < 2 * m * l then 0
  else ((crCount r l : ℝ) ^ m)⁻¹ *
    ∏ i ∈ Finset.Icc 1 m,
      min (upperOmega r lam l i)
        ((upperBeta r lam l : ℝ) *
          ∏ k ∈ Finset.Icc 1 (l / Nat.ceil (lam * l)),
            ((min ((2 * r - 1) ^ Nat.ceil (lam * l)) (upperAlpha r lam l i k) : ℕ) : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2002_07356.upperProbBoundPrinted`. -/
lemma upperProbBoundPrinted_def (r : ℕ) (lam : ℝ) (l m : ℕ) :
    upperProbBoundPrinted r lam l m =
      if frCount r (Nat.ceil (lam * l)) < 2 * m * l then 0
      else ((crCount r l : ℝ) ^ m)⁻¹ *
        ∏ i ∈ Finset.Icc 1 m,
          min (upperOmega r lam l i)
            ((upperBeta r lam l : ℝ) *
              ∏ k ∈ Finset.Icc 1 (l / Nat.ceil (lam * l)),
                ((min ((2 * r - 1) ^ Nat.ceil (lam * l)) (upperAlpha r lam l i k) : ℕ) : ℝ)) :=
  rfl

/-- At `m = 0`, `upperProbBoundPrinted r lam l 0 = 1`. -/
@[simp, grind =]
lemma upperProbBoundPrinted_zero (r : ℕ) (lam : ℝ) (l : ℕ) :
    upperProbBoundPrinted r lam l 0 = 1 := by simp [upperProbBoundPrinted_def]

end UpperBoundDefinitions

section UpperBoundProperties

private lemma one_le_ceil_mul {lam : ℝ} (hlam0 : 0 < lam) {l : ℕ} (hl : 1 ≤ l) :
    1 ≤ Nat.ceil (lam * l) :=
  Nat.ceil_pos.mpr (mul_pos hlam0 (Nat.cast_pos.mpr hl))

private lemma ceil_mul_le_self {lam : ℝ} (hlam1 : lam ≤ 1) (l : ℕ) :
    Nat.ceil (lam * l) ≤ l :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg l) hlam1)

private lemma one_le_div_ceil_mul {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {l : ℕ} (hl : 1 ≤ l) :
    1 ≤ l / Nat.ceil (lam * l) :=
  Nat.div_pos (ceil_mul_le_self hlam1 l) (one_le_ceil_mul hlam0 hl)

/-- For `1 ≤ r` and `1 ≤ i`, `upperOmega r lam l i ≤ crCount r l`. -/
theorem upperOmega_le_crCount {r : ℕ} (hr : 1 ≤ r) (lam : ℝ) (l : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    upperOmega r lam l i ≤ (crCount r l : ℝ) := by
  rw [upperOmega_def]
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hi1 : (0 : ℝ) ≤ (i : ℝ) - 1 := by linarith
  have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have hq : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by linarith
  have hz : 0 ≤ (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (Nat.ceil (lam * l) : ℤ) - 1) :=
    zpow_nonneg hq _
  have hsub : 0 ≤ 4 * ((i : ℝ) - 1) * (l : ℝ) * ((r : ℝ) - 1) *
      (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (Nat.ceil (lam * l) : ℤ) - 1) := by positivity
  linarith

/-- For `1 ≤ r`, `upperOmega r lam l` is antitone in the relator index `i`. -/
theorem upperOmega_antitone {r : ℕ} (hr : 1 ≤ r) (lam : ℝ) (l : ℕ) {i j : ℕ} (hij : i ≤ j) :
    upperOmega r lam l j ≤ upperOmega r lam l i := by
  rw [upperOmega_def, upperOmega_def]
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hij_cast : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have hq : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by linarith
  have hz : 0 ≤ (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (Nat.ceil (lam * l) : ℤ) - 1) :=
    zpow_nonneg hq _
  have hijR : (i : ℝ) - 1 ≤ (j : ℝ) - 1 := by linarith
  have hmul : 0 ≤ 4 * (l : ℝ) * ((r : ℝ) - 1) *
      (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (Nat.ceil (lam * l) : ℤ) - 1) := by positivity
  linarith [mul_le_mul_of_nonneg_right hijR hmul]

/-- Positivity of `upperOmega r lam l i` for all `i ≤ m + 1` whenever `2 ≤ r`, `1 ≤ l`,
`0 < lam`, and `2 * m * l ≤ frCount r (Nat.ceil (lam * l))`. -/
theorem upperOmega_pos {r l m i : ℕ} {lam : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l) (hlam0 : 0 < lam)
    (hfr : 2 * m * l ≤ frCount r (Nat.ceil (lam * l))) (him : i ≤ m + 1) :
    0 < upperOmega r lam l i := by
  rw [upperOmega_def]
  set c := Nat.ceil (lam * l)
  have hc1 : 1 ≤ c := one_le_ceil_mul hlam0 hl
  have hfr' : 2 * m * l ≤ 2 * r * (2 * r - 1) ^ (c - 1) := by
    rwa [frCount_eq_frFormula r hc1, frFormula_def] at hfr
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hq_pos : (0 : ℝ) < 2 * (r : ℝ) - 1 := by linarith
  have h2r_sub : 1 ≤ 2 * r := by omega
  have hfrR : 2 * (m : ℝ) * (l : ℝ) ≤ 2 * (r : ℝ) * (2 * (r : ℝ) - 1) ^ (c - 1) := by
    have hcast : ((2 * m * l : ℕ) : ℝ) ≤ ((2 * r * (2 * r - 1) ^ (c - 1) : ℕ) : ℝ) := by
      exact_mod_cast hfr'
    push_cast [Nat.cast_sub h2r_sub] at hcast; exact hcast
  have him_cast : (i : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast him
  have hi_le : (i : ℝ) - 1 ≤ (m : ℝ) := by linarith
  have hzadd : (2 * (r : ℝ) - 1) ^ (c - 1) * (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) =
      (2 * (r : ℝ) - 1) ^ ((l : ℤ) - 2) := by
    rw [← zpow_natCast, ← zpow_add₀ hq_pos.ne', show ((c - 1 : ℕ) : ℤ) + ((l : ℤ) - c - 1) =
      (l : ℤ) - 2 by omega]
  have h12 : 4 * ((i : ℝ) - 1) * (l : ℝ) * ((r : ℝ) - 1) *
        (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) ≤
      4 * (r : ℝ) * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) ^ ((l : ℤ) - 2) := by
    have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
    have hz : 0 ≤ (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) := zpow_nonneg hq_pos.le _
    have hmul1 : 0 ≤ 4 * (l : ℝ) * ((r : ℝ) - 1) *
        (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) := by positivity
    have hmul2 : 0 ≤ 2 * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) := by
      positivity
    calc 4 * ((i : ℝ) - 1) * (l : ℝ) * ((r : ℝ) - 1) *
          (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1)
        ≤ (2 * (m : ℝ) * (l : ℝ)) * (2 * ((r : ℝ) - 1) *
            (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1)) := by
          linarith [mul_le_mul_of_nonneg_right hi_le hmul1]
      _ ≤ (2 * (r : ℝ) * (2 * (r : ℝ) - 1) ^ (c - 1)) * (2 * ((r : ℝ) - 1) *
            (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1)) :=
          mul_le_mul_of_nonneg_right hfrR hmul2
      _ = 4 * (r : ℝ) * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) ^ ((l : ℤ) - 2) := by
          rw [← hzadd]; ring
  have hstep3 : 4 * (r : ℝ) * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) ^ ((l : ℤ) - 2) <
      (crCount r l : ℝ) := by
    rcases eq_or_lt_of_le hl with rfl | hl2
    · rw [crCount_one (by omega), show ((1 : ℕ) : ℤ) - 2 = -1 by norm_num, zpow_neg_one,
        ← div_eq_mul_inv, div_lt_iff₀ hq_pos]; push_cast; nlinarith
    · rw [show (l : ℤ) - 2 = ((l - 2 : ℕ) : ℤ) by omega, zpow_natCast]
      have hsq : 4 * (r : ℝ) * ((r : ℝ) - 1) < (2 * (r : ℝ) - 1) ^ 2 := by
        nlinarith [show (2 * (r : ℝ) - 1) ^ 2 - 4 * (r : ℝ) * ((r : ℝ) - 1) = 1 by ring]
      have hpow_lt : 4 * (r : ℝ) * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) ^ (l - 2) <
          (2 * (r : ℝ) - 1) ^ l := by
        calc 4 * (r : ℝ) * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) ^ (l - 2)
            < (2 * (r : ℝ) - 1) ^ 2 * (2 * (r : ℝ) - 1) ^ (l - 2) :=
              mul_lt_mul_of_pos_right hsq (pow_pos hq_pos _)
          _ = (2 * (r : ℝ) - 1) ^ l := by rw [← pow_add, show 2 + (l - 2) = l by omega]
      have hcr : (2 * (r : ℝ) - 1) ^ l ≤ (crCount r l : ℝ) := by
        have hcast : (((2 * r - 1) ^ l : ℕ) : ℝ) ≤ (crCount r l : ℝ) := by
          exact_mod_cast pow_le_crCount r l
        push_cast [Nat.cast_sub h2r_sub] at hcast; exact hcast
      exact lt_of_lt_of_le hpow_lt hcr
  have h13 := h12.trans_lt hstep3; linarith

/-- Under `1 ≤ l`, `0 < lam`, and `2 * m * l ≤ frCount r (Nat.ceil (lam * l))`, every
`upperAlpha r lam l i k` (`1 ≤ i ≤ m`, `k ≤ l / Nat.ceil (lam * l)`) is at least `2`. -/
theorem two_le_upperAlpha {r l m i k : ℕ} {lam : ℝ} (hl : 1 ≤ l) (hlam0 : 0 < lam)
    (hfr : 2 * m * l ≤ frCount r (Nat.ceil (lam * l)))
    (hi1 : 1 ≤ i) (him : i ≤ m) (hkl : k ≤ l / Nat.ceil (lam * l)) :
    2 ≤ upperAlpha r lam l i k := by
  set c := Nat.ceil (lam * l)
  have hc1 : 1 ≤ c := one_le_ceil_mul hlam0 hl
  have hdiv : l / c * c + l % c = l := Nat.div_add_mod' l c
  have hk_mul : k * c ≤ l / c * c := Nat.mul_le_mul_right c hkl
  have h1 : 2 * (i - 1) * l ≤ 2 * (m - 1) * l := by
    have hsub : i - 1 ≤ m - 1 := Nat.sub_le_sub_right him 1; nlinarith
  have hm1 : 2 * (m - 1) * l + 2 * l = 2 * m * l := by
    have hm : 1 ≤ m := hi1.trans him
    calc 2 * (m - 1) * l + 2 * l = 2 * ((m - 1) + 1) * l := by ring
      _ = 2 * m * l := by rw [Nat.sub_add_cancel hm]
  rw [upperAlpha_def]
  change 2 ≤ frCount r c - 2 * (i - 1) * l -
    if k ≤ 1 then 0 else 2 * ((k - 2) * c + l % c + 1)
  split_ifs with hk_le
  · omega
  · have hk2 : 2 ≤ k := by omega
    have h2c : (k - 2) * c + 2 * c = k * c := by
      calc (k - 2) * c + 2 * c = ((k - 2) + 2) * c := by ring
        _ = k * c := by rw [Nat.sub_add_cancel hk2]
    have hle_l : (k - 2) * c + l % c + 1 + 1 ≤ l := by omega
    omega

/-- Under `2 ≤ r`, `1 ≤ l`, `0 < lam`, and `2 * m * l ≤ frCount r (Nat.ceil (lam * l))`,
every `upperFactor r lam l i` (`1 ≤ i ≤ m`) is strictly positive. -/
theorem upperFactor_pos {r l m i : ℕ} {lam : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l) (hlam0 : 0 < lam)
    (hfr : 2 * m * l ≤ frCount r (Nat.ceil (lam * l))) (hi1 : 1 ≤ i) (him : i ≤ m) :
    0 < upperFactor r lam l i := by
  rw [upperFactor_def]
  refine lt_min (upperOmega_pos hr hl hlam0 hfr (him.trans (Nat.le_succ m)))
    (mul_pos (Nat.cast_pos.mpr (upperBeta_pos (by omega) lam l))
      (Finset.prod_pos fun k hk ↦ ?_))
  have hcap := upperRepairedCap_pos (by omega : 1 ≤ r) lam l k
  have halpha := two_le_upperAlpha hl hlam0 hfr hi1 him (Finset.mem_Icc.mp hk).2
  exact Nat.cast_pos.mpr (lt_min hcap (by omega : 0 < upperAlpha r lam l i k))

/-- For `1 ≤ r` and `1 ≤ i`, `upperFactor r lam l i ≤ crCount r l`. -/
theorem upperFactor_le_crCount {r : ℕ} (hr : 1 ≤ r) (lam : ℝ) (l : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    upperFactor r lam l i ≤ (crCount r l : ℝ) :=
  (min_le_left _ _).trans (upperOmega_le_crCount hr lam l hi)

/-- When `2 ≤ r`, `1 ≤ l`, `0 < lam`, and `2 * m * l ≤ frCount r (Nat.ceil (lam * l))`,
`upperProbBound r lam l m` is strictly positive. -/
theorem upperProbBound_pos {r l m : ℕ} {lam : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l) (hlam0 : 0 < lam)
    (hfr : 2 * m * l ≤ frCount r (Nat.ceil (lam * l))) : 0 < upperProbBound r lam l m := by
  have hnot : ¬ frCount r (Nat.ceil (lam * l)) < 2 * m * l := not_lt.mpr hfr
  rw [upperProbBound_def]; simp only [hnot, ↓reduceIte]
  exact mul_pos (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (crCount_pos r l)) m))
    (Finset.prod_pos fun i hi ↦
      upperFactor_pos hr hl hlam0 hfr (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)

/-- When `2 ≤ r`, `1 ≤ l`, and `0 < lam`, `upperProbBound r lam l m` is nonnegative for all
`m`. -/
theorem upperProbBound_nonneg {r l : ℕ} {lam : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l) (hlam0 : 0 < lam)
    (m : ℕ) : 0 ≤ upperProbBound r lam l m := by
  by_cases hfr : frCount r (Nat.ceil (lam * l)) < 2 * m * l
  · rw [upperProbBound_def]; simp only [hfr, ↓reduceIte, le_refl]
  · exact (upperProbBound_pos hr hl hlam0 (not_lt.mp hfr)).le

/-- When `2 ≤ r`, `1 ≤ l`, and `0 < lam`, `upperProbBound r lam l m ≤ 1` for all `m`. -/
theorem upperProbBound_le_one {r l : ℕ} {lam : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l) (hlam0 : 0 < lam)
    (m : ℕ) : upperProbBound r lam l m ≤ 1 := by
  by_cases hfr : frCount r (Nat.ceil (lam * l)) < 2 * m * l
  · rw [upperProbBound_def]; simp only [hfr, ↓reduceIte]; norm_num
  · have hfr' : 2 * m * l ≤ frCount r (Nat.ceil (lam * l)) := not_lt.mp hfr
    rw [upperProbBound_def]; simp only [hfr, ↓reduceIte]
    rw [← div_eq_inv_mul, div_le_one (pow_pos (Nat.cast_pos.mpr (crCount_pos r l)) m)]
    calc ∏ i ∈ Finset.Icc 1 m, upperFactor r lam l i
        ≤ ∏ _i ∈ Finset.Icc 1 m, (crCount r l : ℝ) :=
          Finset.prod_le_prod₀
            (fun i hi ↦ (upperFactor_pos hr hl hlam0 hfr'
              (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).le)
            (fun i hi ↦ upperFactor_le_crCount (by omega) lam l (Finset.mem_Icc.mp hi).1)
      _ = (crCount r l : ℝ) ^ m := by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- The repaired upper bound `upperProbBound` never exceeds the literal `frFormula` bound
`upperProbBoundFormula` when `2 ≤ r`, `1 ≤ l`, and `0 < lam ≤ 1`. -/
theorem upperProbBound_le_upperProbBoundFormula {r l : ℕ} {lam : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (m : ℕ) :
    upperProbBound r lam l m ≤ upperProbBoundFormula r lam l m := by
  by_cases hfr : frCount r (Nat.ceil (lam * l)) < 2 * m * l
  · rw [upperProbBound_def, upperProbBoundFormula_def]; simp only [hfr, ↓reduceIte, le_refl]
  · have hfr' : 2 * m * l ≤ frCount r (Nat.ceil (lam * l)) := not_lt.mp hfr
    rw [upperProbBound_def, upperProbBoundFormula_def]; simp only [hfr, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) m))
    refine Finset.prod_le_prod₀
      (fun i hi ↦ (upperFactor_pos hr hl hlam0 hfr'
        (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).le) fun i _ ↦ ?_
    rw [upperFactor_def]; refine min_le_min le_rfl ?_
    set c := Nat.ceil (lam * l); have hc1 : 1 ≤ c := one_le_ceil_mul hlam0 hl
    by_cases hmod : l % c = 0
    · have hl1 : 1 ≤ l / c := one_le_div_ceil_mul hlam0 hlam1 hl
      have hsplit : Finset.Icc 1 (l / c) = insert 1 (Finset.Icc 2 (l / c)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (1 : ℕ) ∉ Finset.Icc 2 (l / c) := by simp
      rw [hsplit, Finset.prod_insert hnot, Finset.prod_insert hnot]
      have hrest :
          ∏ k ∈ Finset.Icc 2 (l / c),
              ((min (upperRepairedCap r lam l k) (upperAlpha r lam l i k) : ℕ) : ℝ) =
            ∏ k ∈ Finset.Icc 2 (l / c),
              ((min ((2 * r - 1) ^ c) (upperAlpha r lam l i k) : ℕ) : ℝ) :=
        Finset.prod_congr rfl fun k hk ↦ by
          rw [upperRepairedCap_eq_pow_of_ne_one r lam l (by rw [Finset.mem_Icc] at hk; omega)]
      rw [hrest]
      have hhead_nat :
          upperBeta r lam l * min (upperRepairedCap r lam l 1) (upperAlpha r lam l i 1) ≤
            upperBetaFormula r lam l * min ((2 * r - 1) ^ c) (upperAlpha r lam l i 1) := by
        rw [upperBeta_def, upperBetaFormula_def, hmod, frCount_zero, frFormula_zero, one_mul,
          upperRepairedCap_one_of_mod_eq_zero r hmod]
        set a := upperAlpha r lam l i 1
        have ha_le : a ≤ frCount r c := upperAlpha_le_frCount r lam l i 1
        rw [min_eq_right ha_le]
        by_cases hac : a ≤ (2 * r - 1) ^ c
        · rw [min_eq_right hac]; exact Nat.le_mul_of_pos_left a (by omega)
        · have hfr_le : frCount r c ≤ 2 * r * (2 * r - 1) ^ c := by
            rw [frCount_eq_frFormula r hc1, frFormula_def]
            exact Nat.mul_le_mul_left (2 * r) (Nat.pow_le_pow_right (by omega) (Nat.sub_le c 1))
          rw [min_eq_left (Nat.le_of_not_ge hac)]; exact ha_le.trans hfr_le
      have hheadR :
          (upperBeta r lam l : ℝ) *
              ((min (upperRepairedCap r lam l 1) (upperAlpha r lam l i 1) : ℕ) : ℝ) ≤
            (upperBetaFormula r lam l : ℝ) *
              ((min ((2 * r - 1) ^ c) (upperAlpha r lam l i 1) : ℕ) : ℝ) := by
        exact_mod_cast hhead_nat
      have hrest_nonneg : 0 ≤ ∏ k ∈ Finset.Icc 2 (l / c),
          ((min ((2 * r - 1) ^ c) (upperAlpha r lam l i k) : ℕ) : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      nlinarith
    · rw [upperBeta_eq_upperBetaFormula_of_mod_pos r (Nat.pos_of_ne_zero hmod)]
      have hprod_eq :
          ∏ k ∈ Finset.Icc 1 (l / c),
              ((min (upperRepairedCap r lam l k) (upperAlpha r lam l i k) : ℕ) : ℝ) =
            ∏ k ∈ Finset.Icc 1 (l / c),
              ((min ((2 * r - 1) ^ c) (upperAlpha r lam l i k) : ℕ) : ℝ) :=
        Finset.prod_congr rfl fun k _ ↦ by
          rw [upperRepairedCap_eq_pow_of_mod_ne_zero r hmod k]
      rw [hprod_eq]

end UpperBoundProperties

section SmallCancellationUpperBound

private lemma toWord_mk_take {α : Type*} [DecidableEq α] (w : FreeGroup α) (n : ℕ) :
    (mk (w.toWord.take n)).toWord = w.toWord.take n := by
  rw [toWord_mk, (isReduced_toWord.infix (List.take_prefix n _).isInfix).reduce_eq]

private lemma toWord_mk_drop {α : Type*} [DecidableEq α] (w : FreeGroup α) (n : ℕ) :
    (mk (w.toWord.drop n)).toWord = w.toWord.drop n := by
  rw [toWord_mk, (isReduced_toWord.infix (List.drop_suffix n _).isInfix).reduce_eq]

private lemma toWord_mk_drop_take {α : Type*} [DecidableEq α] (w : FreeGroup α) (a b : ℕ) :
    (mk ((w.toWord.drop a).take b)).toWord = (w.toWord.drop a).take b := by
  have hred : FreeGroup.IsReduced ((w.toWord.drop a).take b) :=
    (isReduced_toWord.infix (List.drop_suffix a _).isInfix).infix (List.take_prefix b _).isInfix
  rw [toWord_mk, hred.reduce_eq]

private lemma mem_wordSphereFinset_mk_take {α : Type*} [DecidableEq α] [Fintype α]
    {w : FreeGroup α} {c : ℕ} (hc : c ≤ w.toWord.length) :
    mk (w.toWord.take c) ∈ wordSphereFinset α c := by
  rw [mem_wordSphereFinset_iff, toWord_mk_take, List.length_take_of_le hc]

private lemma list_ofFn_snoc {β : Type*} {t : ℕ} (V : Fin t → β) (w : β) :
    List.ofFn (Fin.snoc V w) = List.ofFn V ++ [w] := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  have hi1' : i < t + 1 := by simpa using hi1
  rw [List.getElem_ofFn]
  rcases lt_or_ge i t with hit | hit
  · have hcast : (⟨i, hi1'⟩ : Fin (t + 1)) = (⟨i, hit⟩ : Fin t).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc, List.getElem_append_left (by simp [hit]), List.getElem_ofFn]
  · have hit' : i = t := by omega
    have hlast : (⟨i, hi1'⟩ : Fin (t + 1)) = Fin.last t := Fin.ext (by simp [hit'])
    rw [hlast, Fin.snoc_last, List.getElem_append_right (by simpa using hit)]
    simp [hit']

private noncomputable def relatorFiber (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l : ℕ) {t : ℕ} (V : Fin t → FreeGroup α) : Finset (FreeGroup α) := by
  classical
  exact (cycWordSphereFinset α l).filter fun w ↦
    IsMetricSmallCancellation lam (List.ofFn (Fin.snoc V w))

private lemma mem_relatorFiber {α : Type*} [DecidableEq α] [Fintype α]
    {lam : ℝ} {l t : ℕ} {V : Fin t → FreeGroup α} {w : FreeGroup α} :
    w ∈ relatorFiber α lam l V ↔
      w ∈ cycWordSphereFinset α l ∧ IsMetricSmallCancellation lam (List.ofFn (Fin.snoc V w)) := by
  classical
  simp [relatorFiber]

private lemma mem_cyclicSymmFinset_ofFn_prop {α : Type*} [DecidableEq α] [Fintype α]
    {t l : ℕ} {V : Fin t → FreeGroup α} (hV : V ∈ presSpace α l l t)
    {u : FreeGroup α} (hu : u ∈ cyclicSymmFinset (List.ofFn V)) :
    u.toWord.length = l ∧ IsCyclicallyReduced u.toWord := by
  rw [mem_presSpace_iff] at hV; rw [mem_cyclicSymmFinset_iff] at hu
  obtain ⟨w, hw, d, _, rfl | rfl⟩ := hu <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw <;>
    have hj := (mem_cycWordSphereFinset_iff α).mp (cycWordBallFinset_self α l ▸ hV j)
  · exact ⟨hj.1 ▸ hj.2.length_toWord_cyclicRotate d, hj.2.isCyclicallyReduced_cyclicRotate d⟩
  · exact ⟨by simpa [hj.1] using hj.2.length_toWord_cyclicRotate d,
      isCyclicallyReduced_toWord_inv_iff.mpr (hj.2.isCyclicallyReduced_cyclicRotate d)⟩

private lemma take_injOn_snoc {α : Type*} [DecidableEq α] [Fintype α]
    {t l : ℕ} {lam : ℝ} (hlam1 : lam ≤ 1)
    {V : Fin t → FreeGroup α} (hV : V ∈ presSpace α l l t) {w : FreeGroup α}
    (hw : w ∈ cycWordSphereFinset α l)
    (hW : IsMetricSmallCancellation lam (List.ofFn (Fin.snoc V w))) :
    Set.InjOn (fun u : FreeGroup α ↦ mk (u.toWord.take (Nat.ceil (lam * l))))
      (cyclicSymmFinset (List.ofFn (Fin.snoc V w))) := by
  have hw_prop := (mem_cycWordSphereFinset_iff α).mp hw
  have hsnoc : List.ofFn (Fin.snoc V w) = List.ofFn V ++ [w] := list_ofFn_snoc V w
  refine hW.take_injOn Set.Subset.rfl fun u hu ↦ ?_
  have hu_len : u.toWord.length = l := by
    rw [mem_cyclicSymmFinset_iff] at hu
    obtain ⟨w', hw', d', hd', hz_eq⟩ := hu
    rw [hsnoc, List.mem_append, List.mem_singleton] at hw'
    rcases hw' with hw' | rfl
    · exact (mem_cyclicSymmFinset_ofFn_prop hV
        (mem_cyclicSymmFinset_iff.mpr ⟨w', hw', d', hd', hz_eq⟩)).1
    · rcases hz_eq with rfl | rfl
      · rw [hw_prop.2.length_toWord_cyclicRotate, hw_prop.1]
      · simp [hw_prop.1, hw_prop.2.length_toWord_cyclicRotate]
  rw [hu_len]; exact ⟨Nat.le_ceil _, ceil_mul_le_self hlam1 l⟩

private lemma eq_of_take_rot_snoc {α : Type*} [DecidableEq α] [Fintype α]
    {t l : ℕ} {lam : ℝ} (hlam1 : lam ≤ 1)
    {V : Fin t → FreeGroup α} (hV : V ∈ presSpace α l l t) {w : FreeGroup α}
    (hw : w ∈ cycWordSphereFinset α l)
    (hW : IsMetricSmallCancellation lam (List.ofFn (Fin.snoc V w)))
    {d₁ d₂ : ℕ} (hd₁ : d₁ < l) (hd₂ : d₂ < l) {s₁ s₂ : Bool}
    (heq : mk ((if s₁ then cyclicRotate w d₁ else (cyclicRotate w d₁)⁻¹).toWord.take
        (Nat.ceil (lam * l))) =
      mk ((if s₂ then cyclicRotate w d₂ else (cyclicRotate w d₂)⁻¹).toWord.take
        (Nat.ceil (lam * l)))) :
    d₁ = d₂ ∧ s₁ = s₂ := by
  have hw_len := ((mem_cycWordSphereFinset_iff α).mp hw).1
  have hsnoc : List.ofFn (Fin.snoc V w) = List.ofFn V ++ [w] := list_ofFn_snoc V w
  have hmem : ∀ d < l, ∀ s : Bool,
      (if s then cyclicRotate w d else (cyclicRotate w d)⁻¹) ∈
        cyclicSymmFinset (List.ofFn (Fin.snoc V w)) := fun d hd s ↦ by
    rw [mem_cyclicSymmFinset_iff]
    refine ⟨w, by rw [hsnoc]; simp, d, hw_len ▸ hd, ?_⟩; cases s <;> simp
  have hrot_eq := take_injOn_snoc hlam1 hV hw hW (hmem d₁ hd₁ s₁) (hmem d₂ hd₂ s₂) heq
  have hsc := hW; rw [isMetricSmallCancellation_iff_lcp] at hsc
  have hw_last : (List.ofFn (Fin.snoc V w))[t]'(by simp) = w := by
    rw [List.getElem_ofFn]
    have hlast : (⟨t, by simp⟩ : Fin (t + 1)) = Fin.last t := rfl
    rw [hlast]; simp
  have hmk_rm : ∀ (d : ℕ) (hd : d < l) (s : Bool),
      relatorSymmMap (List.ofFn (Fin.snoc V w))
          (⟨⟨t, by simp⟩, ⟨d, by rw [hw_last, hw_len]; exact hd⟩⟩, s) =
        if s then cyclicRotate w d else (cyclicRotate w d)⁻¹ := by
    intro d hd s; rw [relatorSymmMap_def]; dsimp only; simp only [hw_last]
  have heq_rm := (hmk_rm d₁ hd₁ s₁).trans (hrot_eq.trans (hmk_rm d₂ hd₂ s₂).symm)
  have hidx := relatorSymmMap_injective hsc.1 hsc.2.1 hsc.2.2.1 heq_rm
  exact ⟨by simpa using congrArg (fun p ↦ p.1.2.1) hidx, congrArg Prod.snd hidx⟩

private def avoidedPrefixSet (α : Type*) [DecidableEq α]
    {t : ℕ} (V : Fin t → FreeGroup α) (c : ℕ) : Finset (FreeGroup α) :=
  (cyclicSymmFinset (List.ofFn V)).image fun u ↦ mk (u.toWord.take c)

private lemma avoidedPrefixSet_subset {α : Type*} [DecidableEq α] [Fintype α]
    {t l : ℕ} {V : Fin t → FreeGroup α} (hV : V ∈ presSpace α l l t) {c : ℕ} (hc : c ≤ l) :
    avoidedPrefixSet α V c ⊆ wordSphereFinset α c := by
  intro p hp; rw [avoidedPrefixSet, Finset.mem_image] at hp; obtain ⟨u, hu, rfl⟩ := hp
  exact mem_wordSphereFinset_mk_take ((mem_cyclicSymmFinset_ofFn_prop hV hu).1 ▸ hc)

private lemma avoidedPrefixSet_isCyclicallyReduced_of_eq {α : Type*} [DecidableEq α] [Fintype α]
    {t l : ℕ} {V : Fin t → FreeGroup α} (hV : V ∈ presSpace α l l t)
    {p : FreeGroup α} (hp : p ∈ avoidedPrefixSet α V l) :
    IsCyclicallyReduced p.toWord := by
  rw [avoidedPrefixSet, Finset.mem_image] at hp; obtain ⟨u, hu, rfl⟩ := hp
  have hu_prop := mem_cyclicSymmFinset_ofFn_prop hV hu
  rw [toWord_mk_take, hu_prop.1.symm, List.take_length]; exact hu_prop.2

private lemma card_avoidedPrefixSet {α : Type*} [DecidableEq α] [Fintype α]
    {t l : ℕ} {lam : ℝ} (hlam1 : lam ≤ 1)
    {V : Fin t → FreeGroup α} (hV : V ∈ smallCancFinset α lam l l t) :
    (avoidedPrefixSet α V (Nat.ceil (lam * l))).card = 2 * t * l := by
  rw [mem_smallCancFinset_iff] at hV
  set c := Nat.ceil (lam * l)
  have hcl : c ≤ l := ceil_mul_le_self hlam1 l
  have hinj : Set.InjOn (fun u : FreeGroup α ↦ mk (u.toWord.take c))
      (cyclicSymmFinset (List.ofFn V)) := by
    refine hV.2.take_injOn Set.Subset.rfl fun u hu ↦ ?_
    rw [(mem_cyclicSymmFinset_ofFn_prop hV.1 hu).1]; exact ⟨Nat.le_ceil _, hcl⟩
  have hsc := hV.2; rw [isMetricSmallCancellation_iff_lcp] at hsc
  have hcard_symm := card_cyclicSymmFinset_of_minimal hsc.1 hsc.2.1 hsc.2.2.1
  have hsum_len : ∑ j : Fin (List.ofFn V).length, ((List.ofFn V)[j.1]).toWord.length = t * l := by
    have hV_mem := mem_presSpace_iff.mp hV.1
    have hterm : ∀ j : Fin (List.ofFn V).length, ((List.ofFn V)[j.1]).toWord.length = l := by
      intro j; rw [List.getElem_ofFn]
      exact ((mem_cycWordSphereFinset_iff α).mp (cycWordBallFinset_self α l ▸
        hV_mem ⟨j.1, by simpa using j.2⟩)).1
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, List.length_ofFn, smul_eq_mul]
  rw [avoidedPrefixSet, Finset.card_image_of_injOn hinj, hcard_symm, hsum_len, mul_assoc]

/-- If `FR(Fintype.card α, ⌈λ l⌉) < 2 m l`, then no `m`-tuple of length-`l` cyclically reduced
relators satisfies `C'(λ)`, so `smallCancProb α lam l l m = 0`. -/
theorem smallCancProb_eq_zero_of_frCount_lt (α : Type*) [DecidableEq α] [Fintype α]
    {lam : ℝ} (hlam1 : lam ≤ 1) (l m : ℕ)
    (hfr : frCount (Fintype.card α) (Nat.ceil (lam * l)) < 2 * m * l) :
    smallCancProb α lam l l m = 0 := by
  set c := Nat.ceil (lam * l)
  have hcl : c ≤ l := ceil_mul_le_self hlam1 l
  have hempty : smallCancFinset α lam l l m = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro W hW
    have hcard_p : (avoidedPrefixSet α W c).card = 2 * m * l := card_avoidedPrefixSet hlam1 hW
    have hle : (avoidedPrefixSet α W c).card ≤ (wordSphereFinset α c).card :=
      Finset.card_le_card (avoidedPrefixSet_subset (mem_smallCancFinset_iff.mp hW).1 hcl)
    rw [hcard_p, card_wordSphereFinset_eq_frCount] at hle; omega
  rw [smallCancProb_def, hempty, Finset.card_empty, Nat.cast_zero, zero_div]

private lemma take_rot_notMem_avoidedPrefixSet {α : Type*} [DecidableEq α] [Fintype α]
    {t l : ℕ} {lam : ℝ} (hlam1 : lam ≤ 1)
    {V : Fin t → FreeGroup α} (hV : V ∈ presSpace α l l t) {w : FreeGroup α}
    (hw : w ∈ cycWordSphereFinset α l)
    (hW : IsMetricSmallCancellation lam (List.ofFn (Fin.snoc V w)))
    (d : ℕ) (hd : d < l) (s : Bool) :
    mk ((if s then cyclicRotate w d else (cyclicRotate w d)⁻¹).toWord.take
      (Nat.ceil (lam * l))) ∉ avoidedPrefixSet α V (Nat.ceil (lam * l)) := by
  set u := if s then cyclicRotate w d else (cyclicRotate w d)⁻¹
  intro hmem
  rw [avoidedPrefixSet, Finset.mem_image] at hmem
  obtain ⟨v, hv, heq⟩ := hmem
  have hw_len := ((mem_cycWordSphereFinset_iff α).mp hw).1
  have hsnoc : List.ofFn (Fin.snoc V w) = List.ofFn V ++ [w] := list_ofFn_snoc V w
  have hu_mem : u ∈ cyclicSymmFinset (List.ofFn (Fin.snoc V w)) := by
    rw [mem_cyclicSymmFinset_iff]
    refine ⟨w, by rw [hsnoc]; simp, d, hw_len ▸ hd, ?_⟩; cases s <;> simp [u]
  have hv_mem : v ∈ cyclicSymmFinset (List.ofFn (Fin.snoc V w)) :=
    cyclicSymmFinset_mono (by rw [hsnoc]; exact (List.prefix_append _ _).sublist) hv
  have hsc := hW; rw [isMetricSmallCancellation_iff_lcp] at hsc
  have hdisj := ((isMinimalRelatorList_iff_disjoint hsc.2.1).mp hsc.1).2
  have huv_eq : u = v := take_injOn_snoc hlam1 hV hw hW hu_mem hv_mem heq.symm
  rw [mem_cyclicSymmFinset_iff] at hv
  obtain ⟨w', hw', d', hd', hv_eq⟩ := hv
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw'
  have hj_lt : j.1 < (List.ofFn (Fin.snoc V w)).length := by simp
  have ht_lt : t < (List.ofFn (Fin.snoc V w)).length := by simp
  have hv_sing : v ∈ cyclicSymmFinset [(List.ofFn (Fin.snoc V w))[j.1]] := by
    have hj_cast : (⟨j.1, by simp⟩ : Fin (t + 1)) = j.castSucc := rfl
    rw [List.getElem_ofFn, hj_cast, Fin.snoc_castSucc, mem_cyclicSymmFinset_iff]
    exact ⟨V j, List.mem_singleton.mpr rfl, d', hd', hv_eq⟩
  have hu_sing : u ∈ cyclicSymmFinset [(List.ofFn (Fin.snoc V w))[t]] := by
    have ht_last : (⟨t, by simp⟩ : Fin (t + 1)) = Fin.last t := rfl
    rw [List.getElem_ofFn, ht_last, Fin.snoc_last, mem_cyclicSymmFinset_iff]
    refine ⟨w, List.mem_singleton.mpr rfl, d, hw_len ▸ hd, ?_⟩; cases s <;> simp [u]
  exact Finset.disjoint_left.mp
    (hdisj ⟨j.1, hj_lt⟩ ⟨t, ht_lt⟩ (fun h ↦ j.2.ne (congrArg Fin.val h)))
    hv_sing (huv_eq ▸ hu_sing)

private lemma card_fiber_le_upperOmega (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 1 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {l t : ℕ} (hl : 1 ≤ l) {V : Fin t → FreeGroup α} (hV : V ∈ smallCancFinset α lam l l t) :
    ((relatorFiber α lam l V).card : ℝ) ≤ upperOmega (Fintype.card α) lam l (t + 1) := by
  set c := Nat.ceil (lam * l)
  have hc1 : 1 ≤ c := one_le_ceil_mul hlam0 hl
  have hcl : c ≤ l := ceil_mul_le_self hlam1 l
  have hVpres := (mem_smallCancFinset_iff.mp hV).1
  set S := relatorFiber α lam l V
  set P := avoidedPrefixSet α V c
  let B : FreeGroup α → Finset (FreeGroup α) :=
    fun p ↦ (cycWordSphereFinset α l).filter fun w ↦ p.toWord <+: w.toWord
  have hP_sub : P ⊆ wordSphereFinset α c := avoidedPrefixSet_subset hVpres hcl
  have hB_disj : Set.PairwiseDisjoint (P : Set (FreeGroup α)) B := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (B p₁) (B p₂); rw [Finset.disjoint_left]; intro w hw₁ hw₂
    have hp₁_len : p₁.toWord.length = c := (mem_wordSphereFinset_iff α).mp (hP_sub hp₁)
    have hp₂_len : p₂.toWord.length = c := (mem_wordSphereFinset_iff α).mp (hP_sub hp₂)
    obtain ⟨_, ht₁⟩ := (Finset.mem_filter.mp hw₁).2; obtain ⟨_, ht₂⟩ := (Finset.mem_filter.mp hw₂).2
    exact hne (toWord_injective (by
      rw [← List.take_left' hp₁_len, ht₁, ← List.take_left' hp₂_len, ht₂]))
  have hdisj_SB : Disjoint S (P.biUnion B) := by
    rw [Finset.disjoint_left]; intro w hwS hwB; rw [Finset.mem_biUnion] at hwB
    obtain ⟨p, hpP, hwBp⟩ := hwB; obtain ⟨hw_cyc, hW⟩ := mem_relatorFiber.mp hwS
    have hnot := take_rot_notMem_avoidedPrefixSet hlam1 hVpres hw_cyc hW 0 hl true
    simp only [↓reduceIte, cyclicRotate_zero] at hnot
    have hp_len : p.toWord.length = c := (mem_wordSphereFinset_iff α).mp (hP_sub hpP)
    obtain ⟨_, ht'⟩ := (Finset.mem_filter.mp hwBp).2
    have hmk : mk (w.toWord.take c) = p := toWord_injective (by
      rw [toWord_mk_take, ← ht', List.take_left' hp_len])
    exact hnot (hmk.symm ▸ hpP)
  have hcard_nat : S.card + ∑ p ∈ P, (B p).card ≤ crCount (Fintype.card α) l := by
    have hsub_sph : S ∪ P.biUnion B ⊆ cycWordSphereFinset α l :=
      Finset.union_subset (fun _ hw ↦ (mem_relatorFiber.mp hw).1)
        (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
    have h1 := Finset.card_le_card hsub_sph
    rwa [Finset.card_union_of_disjoint hdisj_SB, Finset.card_biUnion hB_disj,
      card_cycWordSphereFinset_eq_crCount α hr l] at h1
  have hcardR : (S.card : ℝ) + ∑ p ∈ P, ((B p).card : ℝ) ≤ (crCount (Fintype.card α) l : ℝ) := by
    exact_mod_cast hcard_nat
  have hsum_ge :
      (P.card : ℝ) * (2 * (Fintype.card α : ℝ) - 2) *
          (2 * (Fintype.card α : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) ≤
        ∑ p ∈ P, ((B p).card : ℝ) := by
    calc (P.card : ℝ) * (2 * (Fintype.card α : ℝ) - 2) *
          (2 * (Fintype.card α : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1)
        = ∑ _p ∈ P, (2 * (Fintype.card α : ℝ) - 2) *
            (2 * (Fintype.card α : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ P, ((B p).card : ℝ) := Finset.sum_le_sum fun p hp ↦
          card_cycWordSphereFinset_filter_prefix_ge_real α hr hc1 hcl (hP_sub hp) fun heq ↦
            avoidedPrefixSet_isCyclicallyReduced_of_eq hVpres
              (show p ∈ avoidedPrefixSet α V l by rw [← heq]; exact hp)
  have hP_card : (P.card : ℝ) = 2 * (t : ℝ) * (l : ℝ) := by
    exact_mod_cast card_avoidedPrefixSet hlam1 hV
  rw [hP_card] at hsum_ge; rw [upperOmega_def]; push_cast; linarith

private lemma take_rot_of_prefix_eq {α : Type*} [DecidableEq α] [Fintype α] {l c N : ℕ}
    {w z : FreeGroup α} (hw : w ∈ cycWordSphereFinset α l) (hc : 1 ≤ c)
    (hNc : N + c < l) (hz : w.toWord.take (N + c) = z.toWord) {j : ℕ} (hj : j ≤ N) :
    mk ((z.toWord.drop j).take c) = mk ((cyclicRotate w j).toWord.take c) ∧
      (mk ((z.toWord.drop j).take c))⁻¹ = mk (((cyclicRotate w (j + c))⁻¹).toWord.take c) := by
  rw [mem_cycWordSphereFinset_iff] at hw
  have htake_j : (w.toWord.drop j).take c = (z.toWord.drop j).take c := by
    have h := congrArg (fun L : List (α × Bool) ↦ (L.drop j).take c) hz
    simpa [List.drop_take, show N + c - j = (N - j) + c by omega,
      List.take_take, Nat.min_eq_left (by omega : c ≤ N - j + c)] using h
  have hrot1 : (cyclicRotate w j).toWord.take c = (w.toWord.drop j).take c := by
    rw [hw.2.toWord_cyclicRotate, List.rotate_eq_drop_append_take (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have hrot2 : ((cyclicRotate w (j + c))⁻¹).toWord.take c =
      invRev ((w.toWord.drop j).take c) := by
    have hjc_le : j + c ≤ w.toWord.length := by omega
    have hinv_len : c ≤ (invRev (List.take (j + c) w.toWord)).length := by
      rw [invRev_length, List.length_take_of_le hjc_le]; omega
    rw [toWord_inv, hw.2.toWord_cyclicRotate, List.rotate_eq_drop_append_take hjc_le,
      invRev_append, List.take_append_of_le_length hinv_len, invRev, List.take_reverse,
      List.length_map, List.length_take_of_le hjc_le, show j + c - c = j by omega,
      ← List.map_drop, List.drop_take, show j + c - j = c by omega]; rfl
  exact ⟨by rw [← htake_j, ← hrot1], by rw [inv_mk, hrot2, htake_j]⟩

private lemma card_subwordSet {α : Type*} [DecidableEq α] [Fintype α]
    {t l c N : ℕ} {lam : ℝ} (hc1 : 1 ≤ c) (hNc : N + c < l) (hlam1 : lam ≤ 1)
    {V : Fin t → FreeGroup α} (hV : V ∈ presSpace α l l t)
    {w₀ z : FreeGroup α} (hw₀ : w₀ ∈ cycWordSphereFinset α l)
    (hW₀ : IsMetricSmallCancellation lam (List.ofFn (Fin.snoc V w₀)))
    (hz : w₀.toWord.take (N + c) = z.toWord) (hc_eq : c = Nat.ceil (lam * l)) :
    let f : Fin (N + 1) × Bool → FreeGroup α := fun p ↦
      if p.2 then mk ((z.toWord.drop p.1.1).take c)
      else (mk ((z.toWord.drop p.1.1).take c))⁻¹
    (Finset.univ.image f).card = 2 * (N + 1) ∧
      Finset.univ.image f ⊆ wordSphereFinset α c ∧
      Disjoint (Finset.univ.image f) (avoidedPrefixSet α V c) := by
  intro f
  have hw₀_len := ((mem_cycWordSphereFinset_iff α).mp hw₀).1
  have hz_len : z.toWord.length = N + c := by rw [← hz, List.length_take_of_le (by omega)]
  have hsub_sph : Finset.univ.image f ⊆ wordSphereFinset α c := by
    intro y hy; rw [Finset.mem_image] at hy; obtain ⟨⟨j, s⟩, -, rfl⟩ := hy
    have hm : mk ((z.toWord.drop j.1).take c) ∈ wordSphereFinset α c := by
      rw [mem_wordSphereFinset_iff, toWord_mk_drop_take, List.length_take, List.length_drop,
        hz_len]; omega
    cases s <;> [exact (inv_mem_wordSphereFinset_iff α).mpr hm; exact hm]
  have hdisj : Disjoint (Finset.univ.image f) (avoidedPrefixSet α V c) := by
    rw [Finset.disjoint_left]; intro y hyQ hyP; rw [Finset.mem_image] at hyQ
    obtain ⟨⟨j, s⟩, -, rfl⟩ := hyQ
    have htr := take_rot_of_prefix_eq hw₀ hc1 hNc hz (Nat.le_of_lt_succ j.2)
    cases s
    · have hnot := take_rot_notMem_avoidedPrefixSet hlam1 hV hw₀ hW₀ (j.1 + c) (by omega) false
      simp only [Bool.false_eq_true, ↓reduceIte] at hnot; rw [← hc_eq] at hnot
      dsimp only [f] at hyP; simp only [Bool.false_eq_true, ↓reduceIte, htr.2] at hyP
      exact hnot hyP
    · have hnot := take_rot_notMem_avoidedPrefixSet hlam1 hV hw₀ hW₀ j.1 (by omega) true
      simp only [↓reduceIte] at hnot; rw [← hc_eq] at hnot
      dsimp only [f] at hyP; simp only [↓reduceIte, htr.1] at hyP
      exact hnot hyP
  have hinj_f : Function.Injective f := by
    rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ hfeq
    have hj₁ : j₁.1 ≤ N := Nat.le_of_lt_succ j₁.2
    have hj₂ : j₂.1 ≤ N := Nat.le_of_lt_succ j₂.2
    have hf_rot : ∀ (j : Fin (N + 1)) (s : Bool),
        f (j, s) = mk ((if s then cyclicRotate w₀ (if s then j.1 else j.1 + c)
          else (cyclicRotate w₀ (if s then j.1 else j.1 + c))⁻¹).toWord.take
            (Nat.ceil (lam * l))) := by
      intro j s; have htr := take_rot_of_prefix_eq hw₀ hc1 hNc hz (Nat.le_of_lt_succ j.2)
      rw [← hc_eq]; cases s <;> [simpa [f] using htr.2; simpa [f] using htr.1]
    have heq' := (hf_rot j₁ s₁).symm.trans (hfeq.trans (hf_rot j₂ s₂))
    obtain ⟨hd, hs⟩ := eq_of_take_rot_snoc hlam1 hV hw₀ hW₀
      (by cases s₁ <;> dsimp <;> omega) (by cases s₂ <;> dsimp <;> omega) heq'
    subst hs; cases s₁
    · simp only [Bool.false_eq_true, ↓reduceIte] at hd
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hd)) rfl
    · simp only [↓reduceIte] at hd; exact Prod.ext (Fin.ext hd) rfl
  exact ⟨by rw [Finset.card_image_of_injective _ hinj_f, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm], hsub_sph, hdisj⟩

private lemma card_prefixLayer_fiber_le (α : Type*) [DecidableEq α] [Fintype α]
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {l t : ℕ} (hl : 1 ≤ l)
    {V : Fin t → FreeGroup α} (hV : V ∈ smallCancFinset α lam l l t)
    {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l / Nat.ceil (lam * l))
    {w₀ : FreeGroup α} (hw₀ : w₀ ∈ cycWordSphereFinset α l)
    (hW₀ : IsMetricSmallCancellation lam (List.ofFn (Fin.snoc V w₀))) :
    let c := Nat.ceil (lam * l)
    let pLen := l % c + (k - 1) * c
    let z₀ := mk (w₀.toWord.take pLen)
    let F := ((relatorFiber α lam l V).image fun w ↦ mk (w.toWord.take (l % c + k * c))).filter
      fun u ↦ mk (u.toWord.take pLen) = z₀
    F.card ≤ min (upperRepairedCap (Fintype.card α) lam l k)
      (upperAlpha (Fintype.card α) lam l (t + 1) k) := by
  intro c pLen z₀ F
  have hc1 : 1 ≤ c := one_le_ceil_mul hlam0 hl
  have hVpres := (mem_smallCancFinset_iff.mp hV).1
  have hpLen_add : pLen + c = l % c + k * c := by
    calc pLen + c = l % c + ((k - 1) * c + c) := by ring
      _ = l % c + ((k - 1) + 1) * c := by ring
      _ = l % c + k * c := by rw [Nat.sub_add_cancel hk1]
  have hdiv : l % c + l / c * c = l := Nat.mod_add_div' l c
  have hpLen_le : pLen + c ≤ l := by
    have hmul : k * c ≤ l / c * c := Nat.mul_le_mul_right c hkl; rw [hpLen_add]; omega
  have hw₀_len : w₀.toWord.length = l := ((mem_cycWordSphereFinset_iff α).mp hw₀).1
  have hz₀_word : z₀.toWord = w₀.toWord.take pLen := toWord_mk_take w₀ pLen
  have hz₀_len : z₀.toWord.length = pLen := by rw [hz₀_word, List.length_take_of_le (by omega)]
  let tail : FreeGroup α → FreeGroup α := fun u ↦ mk (u.toWord.drop pLen)
  set A := F.image tail
  have hF_prop : ∀ u ∈ F, u.toWord.length = pLen + c ∧ u.toWord.take pLen = z₀.toWord ∧
      (tail u).toWord = u.toWord.drop pLen ∧ u.toWord = z₀.toWord ++ (tail u).toWord ∧
      tail u ∈ wordSphereFinset α c := by
    intro u huF; obtain ⟨huL, hproj⟩ := Finset.mem_filter.mp huF
    rw [Finset.mem_image] at huL; obtain ⟨w, hwS, rfl⟩ := huL
    have hw_len := ((mem_cycWordSphereFinset_iff α).mp (mem_relatorFiber.mp hwS).1).1
    have hlen_u : (mk (w.toWord.take (l % c + k * c))).toWord.length = pLen + c := by
      rw [toWord_mk_take, List.length_take_of_le (by omega), ← hpLen_add]
    have htake_u : (mk (w.toWord.take (l % c + k * c))).toWord.take pLen = z₀.toWord := by
      have h := congrArg toWord hproj; rwa [toWord_mk_take] at h
    have htail_word : (tail (mk (w.toWord.take (l % c + k * c)))).toWord =
        (mk (w.toWord.take (l % c + k * c))).toWord.drop pLen := toWord_mk_drop _ pLen
    exact ⟨hlen_u, htake_u, htail_word, by rw [htail_word, ← htake_u, List.take_append_drop],
      by rw [mem_wordSphereFinset_iff, htail_word, List.length_drop, hlen_u]; omega⟩
  have hFA : F.card = A.card := (Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦
    toWord_injective (by rw [(hF_prop u₁ hu₁).2.2.2.1, (hF_prop u₂ hu₂).2.2.2.1, heq])).symm
  have hA_sub : A ⊆ wordSphereFinset α c := fun x hx ↦ by
    rw [Finset.mem_image] at hx; obtain ⟨u, hu, rfl⟩ := hx; exact (hF_prop u hu).2.2.2.2
  have hcap_le : F.card ≤ upperRepairedCap (Fintype.card α) lam l k := by
    by_cases hmod : k = 1 ∧ l % c = 0
    · rw [hFA, hmod.1, upperRepairedCap_one_of_mod_eq_zero _ hmod.2,
        ← card_wordSphereFinset_eq_frCount α c]
      exact Finset.card_le_card hA_sub
    · rw [upperRepairedCap_def]
      simp only [show ¬ (k = 1 ∧ l % Nat.ceil (lam * l) = 0) from hmod, ↓reduceIte]
      have hpLen_pos : 1 ≤ pLen := by
        by_cases hk_eq : k = 1
        · have : l % c ≠ 0 := fun h ↦ hmod ⟨hk_eq, h⟩; omega
        · have : 1 ≤ (k - 1) * c := Nat.mul_pos (by omega) hc1; omega
      have hz₀_ne : z₀ ≠ 1 := fun h1 ↦ by simp [h1] at hz₀_len; omega
      have hF_sub : F ⊆ (wordSphereFinset α (z₀.toWord.length + c)).filter
          fun u ↦ z₀.toWord <+: u.toWord := fun u hu ↦ Finset.mem_filter.mpr
        ⟨(mem_wordSphereFinset_iff α).mpr (by rw [(hF_prop u hu).1, hz₀_len]),
          ⟨(tail u).toWord, (hF_prop u hu).2.2.2.1.symm⟩⟩
      exact (Finset.card_le_card hF_sub).trans
        (card_wordSphereFinset_filter_prefix α hz₀_ne c).le
  have htail_rot : ∀ w (huF : mk (w.toWord.take (l % c + k * c)) ∈ F),
      w ∈ relatorFiber α lam l V →
        tail (mk (w.toWord.take (l % c + k * c))) =
          mk ((cyclicRotate w pLen).toWord.take c) := fun w huF hwS ↦ by
    have hw_prop := (mem_cycWordSphereFinset_iff α).mp (mem_relatorFiber.mp hwS).1
    exact toWord_injective (by
      rw [(hF_prop _ huF).2.2.1, toWord_mk_take, toWord_mk_take, List.drop_take,
        show l % c + k * c - pLen = c by omega, hw_prop.2.toWord_cyclicRotate,
        List.rotate_eq_drop_append_take (by omega),
        List.take_append_of_le_length (by rw [List.length_drop, hw_prop.1]; omega)])
  have halpha_le : A.card ≤ upperAlpha (Fintype.card α) lam l (t + 1) k := by
    have hA_disj_P : Disjoint A (avoidedPrefixSet α V c) := by
      rw [Finset.disjoint_left]; intro x hxA hxP; rw [Finset.mem_image] at hxA
      obtain ⟨u, huF, rfl⟩ := hxA; have huL := (Finset.mem_filter.mp huF).1
      rw [Finset.mem_image] at huL; obtain ⟨w, hwS, rfl⟩ := huL
      obtain ⟨hw_cyc, hW⟩ := mem_relatorFiber.mp hwS
      have hnot := take_rot_notMem_avoidedPrefixSet hlam1 hVpres hw_cyc hW pLen (by omega) true
      simp only [↓reduceIte] at hnot; exact hnot ((htail_rot w huF hwS) ▸ hxP)
    have hP_sub : avoidedPrefixSet α V c ⊆ wordSphereFinset α c :=
      avoidedPrefixSet_subset hVpres (ceil_mul_le_self hlam1 l)
    have hP_card : (avoidedPrefixSet α V c).card = 2 * t * l := card_avoidedPrefixSet hlam1 hV
    by_cases hk_le1 : k ≤ 1
    · have hdisj_sum : A.card + (avoidedPrefixSet α V c).card ≤ (wordSphereFinset α c).card := by
        rw [← Finset.card_union_of_disjoint hA_disj_P]
        exact Finset.card_le_card (Finset.union_subset hA_sub hP_sub)
      rw [card_wordSphereFinset_eq_frCount, hP_card] at hdisj_sum
      rw [upperAlpha_def]; simp only [hk_le1, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_zero]
      change A.card ≤ frCount (Fintype.card α) c - 2 * t * l; omega
    · have hk2 : 2 ≤ k := by omega
      set N := (k - 2) * c + l % c
      have hNc : N + c = pLen := by
        have hk_mul : (k - 2) * c + c = (k - 1) * c := by
          calc (k - 2) * c + c = ((k - 2) + 1) * c := by ring
            _ = (k - 1) * c := by rw [show k - 2 + 1 = k - 1 by omega]
        dsimp only [N, pLen]; linarith
      have hNc_lt : N + c < l := by omega
      let fQ : Fin (N + 1) × Bool → FreeGroup α := fun p ↦
        if p.2 then mk ((z₀.toWord.drop p.1.1).take c)
        else (mk ((z₀.toWord.drop p.1.1).take c))⁻¹
      set Q := Finset.univ.image fQ
      obtain ⟨hQ_card, hQ_sub, hQ_disj_P⟩ :=
        card_subwordSet hc1 hNc_lt hlam1 hVpres hw₀ hW₀ (by rw [hNc, hz₀_word]) rfl
      have hA_disj_Q : Disjoint A Q := by
        rw [Finset.disjoint_left]; intro x hxA hxQ; rw [Finset.mem_image] at hxA hxQ
        obtain ⟨u, huF, rfl⟩ := hxA; obtain ⟨⟨j, s⟩, -, hfx⟩ := hxQ
        have huL := (Finset.mem_filter.mp huF).1
        rw [Finset.mem_image] at huL; obtain ⟨w, hwS, rfl⟩ := huL
        obtain ⟨hw_cyc, hW⟩ := mem_relatorFiber.mp hwS
        have hw_take : w.toWord.take (N + c) = z₀.toWord := by
          have h1 := (hF_prop _ huF).2.1
          rwa [toWord_mk_take, List.take_take, Nat.min_eq_left (by omega : pLen ≤ l % c + k * c),
            ← hNc] at h1
        have hx_rot : tail (mk (w.toWord.take (l % c + k * c))) =
            mk ((cyclicRotate w (N + c)).toWord.take c) := by rw [htail_rot w huF hwS, hNc]
        have hj_le : j.1 ≤ N := Nat.le_of_lt_succ j.2
        have htr := take_rot_of_prefix_eq hw_cyc hc1 hNc_lt hw_take hj_le
        have heq_take :
            mk ((if true then cyclicRotate w (N + c) else (cyclicRotate w (N + c))⁻¹).toWord.take
                (Nat.ceil (lam * l))) =
              mk ((if s then cyclicRotate w (if s then j.1 else j.1 + c)
                else (cyclicRotate w (if s then j.1 else j.1 + c))⁻¹).toWord.take
                  (Nat.ceil (lam * l))) := by
          simp only [↓reduceIte]; change mk ((cyclicRotate w (N + c)).toWord.take c) = _
          rw [← hx_rot, ← hfx]; cases s <;> [simpa [fQ] using htr.2; simpa [fQ] using htr.1]
        obtain ⟨hj, hs⟩ := eq_of_take_rot_snoc hlam1 hVpres hw_cyc hW
          hNc_lt (by cases s <;> dsimp <;> omega) heq_take
        subst hs; simp only [↓reduceIte] at hj; omega
      have hsum_nat : A.card + (avoidedPrefixSet α V c).card + Q.card ≤
          (wordSphereFinset α c).card := by
        rw [add_assoc, ← Finset.card_union_of_disjoint hQ_disj_P.symm,
          ← Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hA_disj_P, hA_disj_Q⟩)]
        exact Finset.card_le_card (Finset.union_subset hA_sub (Finset.union_subset hP_sub hQ_sub))
      rw [card_wordSphereFinset_eq_frCount, hP_card] at hsum_nat
      dsimp only [Q, fQ] at hsum_nat; rw [hQ_card] at hsum_nat
      rw [upperAlpha_of_two_le _ _ _ _ hk2, Nat.add_sub_cancel]
      change A.card ≤ frCount (Fintype.card α) c - 2 * t * l - 2 * (N + 1); omega
  exact le_min hcap_le (hFA ▸ halpha_le)

private lemma card_prefixLayer_step (α : Type*) [DecidableEq α] [Fintype α]
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {l t : ℕ} (hl : 1 ≤ l)
    {V : Fin t → FreeGroup α} (hV : V ∈ smallCancFinset α lam l l t)
    {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l / Nat.ceil (lam * l)) :
    let c := Nat.ceil (lam * l)
    let layer : ℕ → Finset (FreeGroup α) :=
      fun j ↦ (relatorFiber α lam l V).image fun w ↦ mk (w.toWord.take (l % c + j * c))
    (layer k).card ≤ (layer (k - 1)).card *
      min (upperRepairedCap (Fintype.card α) lam l k)
        (upperAlpha (Fintype.card α) lam l (t + 1) k) := by
  intro c layer; set pLen := l % c + (k - 1) * c
  let proj : FreeGroup α → FreeGroup α := fun u ↦ mk (u.toWord.take pLen)
  have hpLen_le : pLen ≤ l % c + k * c := by
    have : (k - 1) * c ≤ k * c := Nat.mul_le_mul_right c (Nat.sub_le k 1); omega
  have hpart : layer k = (layer (k - 1)).biUnion fun z ↦ (layer k).filter fun u ↦ proj u = z := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun hu ↦ ?_, fun ⟨_, _, hu, _⟩ ↦ hu⟩
    have hu' := hu; rw [Finset.mem_image] at hu'; obtain ⟨w, hwS, rfl⟩ := hu'
    refine ⟨mk (w.toWord.take pLen), Finset.mem_image.mpr ⟨w, hwS, rfl⟩, hu, ?_⟩
    dsimp only [proj]; rw [toWord_mk_take, List.take_take, Nat.min_eq_left hpLen_le]
  calc (layer k).card
      ≤ ∑ z ∈ layer (k - 1), ((layer k).filter fun u ↦ proj u = z).card := by
        conv_lhs => rw [hpart]
        exact Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ layer (k - 1),
          min (upperRepairedCap (Fintype.card α) lam l k)
            (upperAlpha (Fintype.card α) lam l (t + 1) k) := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        rw [Finset.mem_image] at hz; obtain ⟨w₀, hw₀S, rfl⟩ := hz
        obtain ⟨hw₀, hW₀⟩ := mem_relatorFiber.mp hw₀S
        exact card_prefixLayer_fiber_le α hlam0 hlam1 hl hV hk1 hkl hw₀ hW₀
    _ = (layer (k - 1)).card *
          min (upperRepairedCap (Fintype.card α) lam l k)
            (upperAlpha (Fintype.card α) lam l (t + 1) k) := by rw [Finset.sum_const, smul_eq_mul]

private lemma card_fiber_le_upperBeta_prod (α : Type*) [DecidableEq α] [Fintype α]
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {l t : ℕ} (hl : 1 ≤ l)
    {V : Fin t → FreeGroup α} (hV : V ∈ smallCancFinset α lam l l t) :
    ((relatorFiber α lam l V).card : ℝ) ≤
      (upperBeta (Fintype.card α) lam l : ℝ) *
        ∏ k ∈ Finset.Icc 1 (l / Nat.ceil (lam * l)),
          ((min (upperRepairedCap (Fintype.card α) lam l k)
            (upperAlpha (Fintype.card α) lam l (t + 1) k) : ℕ) : ℝ) := by
  set c := Nat.ceil (lam * l)
  let layer : ℕ → Finset (FreeGroup α) :=
    fun j ↦ (relatorFiber α lam l V).image fun w ↦ mk (w.toWord.take (l % c + j * c))
  have hlayer_bound : ∀ j ≤ l / c, (layer j).card ≤ upperBeta (Fintype.card α) lam l *
      ∏ k ∈ Finset.Icc 1 j,
        min (upperRepairedCap (Fintype.card α) lam l k)
          (upperAlpha (Fintype.card α) lam l (t + 1) k) := by
    intro j; induction j with
    | zero =>
      intro _
      simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.prod_empty, mul_one]
      have hsub : layer 0 ⊆ wordSphereFinset α (l % c) := by
        intro z hz; dsimp only [layer] at hz; rw [Finset.mem_image] at hz
        obtain ⟨w, hwS, rfl⟩ := hz
        have hw_len := ((mem_cycWordSphereFinset_iff α).mp (mem_relatorFiber.mp hwS).1).1
        simpa using mem_wordSphereFinset_mk_take (hw_len ▸ Nat.mod_le l c)
      rw [upperBeta_def, ← card_wordSphereFinset_eq_frCount]; exact Finset.card_le_card hsub
    | succ j ih =>
      intro hj_le
      have hstep := card_prefixLayer_step α hlam0 hlam1 hl hV (by omega : 1 ≤ j + 1) hj_le
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1) _, ← mul_assoc]
      exact hstep.trans (Nat.mul_le_mul_right _ (ih (by omega)))
  have htop : layer (l / c) = relatorFiber α lam l V := by
    ext w; dsimp only [layer]; rw [Finset.mem_image]; refine ⟨?_, fun hwS ↦ ?_⟩
    · rintro ⟨w', hw'S, rfl⟩
      have hw'_len := ((mem_cycWordSphereFinset_iff α).mp (mem_relatorFiber.mp hw'S).1).1
      have hmk : mk (w'.toWord.take (l % c + l / c * c)) = w' := by
        rw [Nat.mod_add_div' l c, ← hw'_len, List.take_length, mk_toWord]
      rwa [hmk]
    · have hw_len := ((mem_cycWordSphereFinset_iff α).mp (mem_relatorFiber.mp hwS).1).1
      exact ⟨w, hwS, by rw [Nat.mod_add_div' l c, ← hw_len, List.take_length, mk_toWord]⟩
  have hnat := hlayer_bound (l / c) le_rfl; rw [htop] at hnat
  have hcast : ((relatorFiber α lam l V).card : ℝ) ≤ ((upperBeta (Fintype.card α) lam l *
      ∏ k ∈ Finset.Icc 1 (l / c),
        min (upperRepairedCap (Fintype.card α) lam l k)
          (upperAlpha (Fintype.card α) lam l (t + 1) k) : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa only [Nat.cast_mul, Nat.cast_prod] using hcast

private lemma card_smallCancFinset_succ (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) (l t : ℕ) :
    (smallCancFinset α lam l l (t + 1)).card =
      ∑ V ∈ smallCancFinset α lam l l t, (relatorFiber α lam l V).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun W _ ↦ ⟨Fin.init W, W (Fin.last t)⟩) ?_ ?_ ?_
  · intro W hW; rw [mem_smallCancFinset_iff, mem_presSpace_iff] at hW
    have hsnoc : W = Fin.snoc (Fin.init W) (W (Fin.last t)) := (Fin.snoc_init_self W).symm
    have hsub : List.Sublist (List.ofFn (Fin.init W)) (List.ofFn W) := by
      conv_rhs => rw [hsnoc, list_ofFn_snoc]
      exact (List.prefix_append _ _).sublist
    refine Finset.mem_sigma.mpr ⟨mem_smallCancFinset_iff.mpr
      ⟨mem_presSpace_iff.mpr fun i ↦ hW.1 i.castSucc, hW.2.sublist hsub⟩,
      mem_relatorFiber.mpr ⟨cycWordBallFinset_self α l ▸ hW.1 (Fin.last t), by
        rw [← hsnoc]; exact hW.2⟩⟩
  · intro W₁ _ W₂ _ heq
    have hinit : Fin.init W₁ = Fin.init W₂ := congrArg Sigma.fst heq
    have hlast : W₁ (Fin.last t) = W₂ (Fin.last t) := by
      simpa using heq_of_eq (congrArg Sigma.snd heq)
    rw [← Fin.snoc_init_self W₁, ← Fin.snoc_init_self W₂, hinit, hlast]
  · rintro ⟨V, w⟩ hmem
    rw [Finset.mem_sigma, mem_smallCancFinset_iff, mem_presSpace_iff, mem_relatorFiber] at hmem
    obtain ⟨⟨hVpres, _⟩, hw_cyc, hw_sc⟩ := hmem
    refine ⟨Fin.snoc V w, mem_smallCancFinset_iff.mpr
      ⟨mem_presSpace_iff.mpr fun i ↦ ?_, hw_sc⟩, Sigma.ext (by simp) (by simp)⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      [simpa [cycWordBallFinset_self] using hw_cyc; simpa using hVpres j]

/-- Repaired upper bound on the metric small cancellation probability
`smallCancProb α lam l l m ≤ upperProbBound (Fintype.card α) lam l m` for `2 ≤ Fintype.card α`,
`1 ≤ l`, `0 < lam ≤ 1`, and all `m : ℕ`. -/
theorem smallCancProb_le_upperProbBound (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    smallCancProb α lam l l m ≤ upperProbBound (Fintype.card α) lam l m := by
  by_cases hfr : frCount (Fintype.card α) (Nat.ceil (lam * l)) < 2 * m * l
  · rw [smallCancProb_eq_zero_of_frCount_lt α hlam1 l m hfr, upperProbBound_def]
    simp only [hfr, ↓reduceIte, le_refl]
  · have hfr' : 2 * m * l ≤ frCount (Fintype.card α) (Nat.ceil (lam * l)) := not_lt.mp hfr
    have hcard_le : ∀ t ≤ m, ((smallCancFinset α lam l l t).card : ℝ) ≤
        ∏ i ∈ Finset.Icc 1 t, upperFactor (Fintype.card α) lam l i := by
      intro t; induction t with
      | zero =>
        intro _; simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.prod_empty]
        have hle := Finset.card_le_card (smallCancFinset_subset_presSpace α lam l l 0)
        rw [card_presSpace, pow_zero] at hle; exact_mod_cast hle
      | succ t ih =>
        intro ht
        have hfac_nonneg : 0 ≤ upperFactor (Fintype.card α) lam l (t + 1) :=
          (upperFactor_pos hr hl hlam0 hfr' (by omega) ht).le
        have hsum_le : ∑ V ∈ smallCancFinset α lam l l t, ((relatorFiber α lam l V).card : ℝ) ≤
              ∑ _V ∈ smallCancFinset α lam l l t,
                upperFactor (Fintype.card α) lam l (t + 1) :=
          Finset.sum_le_sum fun V hV ↦ by
            rw [upperFactor_def]
            exact le_min (card_fiber_le_upperOmega α (by omega) hlam0 hlam1 hl hV)
              (card_fiber_le_upperBeta_prod α hlam0 hlam1 hl hV)
        have hcast : ((smallCancFinset α lam l l (t + 1)).card : ℝ) =
            ∑ V ∈ smallCancFinset α lam l l t, ((relatorFiber α lam l V).card : ℝ) := by
          rw [card_smallCancFinset_succ α lam l t]; push_cast; rfl
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ t + 1) _]
        calc ((smallCancFinset α lam l l (t + 1)).card : ℝ)
            ≤ ((smallCancFinset α lam l l t).card : ℝ) *
                upperFactor (Fintype.card α) lam l (t + 1) := by
              rw [hcast]; simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le
          _ ≤ (∏ i ∈ Finset.Icc 1 t, upperFactor (Fintype.card α) lam l i) *
                upperFactor (Fintype.card α) lam l (t + 1) :=
              mul_le_mul_of_nonneg_right (ih (by omega)) hfac_nonneg
    rw [smallCancProb_def, upperProbBound_def, card_presSpace_eq_crRange α (by omega),
      crRange_self]
    simp only [hfr, ↓reduceIte]; push_cast; rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hcard_le m le_rfl)
      (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) m))

/-- The literal printed closed-form formula `upperProbBoundFormula` is also a valid upper bound
on `smallCancProb α lam l l m` for `2 ≤ Fintype.card α`, `1 ≤ l`, `0 < lam ≤ 1`, and all
`m : ℕ`. -/
theorem smallCancProb_le_upperProbBoundFormula (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    smallCancProb α lam l l m ≤ upperProbBoundFormula (Fintype.card α) lam l m :=
  (smallCancProb_le_upperProbBound α hr hlam0 hlam1 hl m).trans
    (upperProbBound_le_upperProbBoundFormula hr hl hlam0 hlam1 m)

end SmallCancellationUpperBound

section ErratumFourWitnesses

private lemma smallCancProb_fin2_one_one : smallCancProb (Fin 2) (1 / 6) 1 1 1 = 1 := by
  have hpres : (presSpace (Fin 2) 1 1 1).card = 4 := by
    rw [card_presSpace_eq_crRange (Fin 2) (by decide), crRange_self, Fintype.card_fin,
      crCount_one (by decide), pow_one]
  have hsc_eq : smallCancFinset (Fin 2) (1 / 6) 1 1 1 = presSpace (Fin 2) 1 1 1 := by
    ext W; simp only [mem_smallCancFinset_iff, and_iff_left_iff_imp, mem_presSpace_iff]; intro hW
    have hw : W 0 ∈ cycWordSphereFinset (Fin 2) 1 := by simpa using hW 0
    have hw_len : (W 0).toWord.length = 1 := ((mem_cycWordSphereFinset_iff (Fin 2)).mp hw).1
    rw [show List.ofFn W = [W 0] by simp [List.ofFn_succ], isMetricSmallCancellation_iff_lcp]
    refine ⟨isMinimalRelatorList_singleton_iff.mpr fun h ↦ by simp [h] at hw_len,
      fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact ((mem_cycWordSphereFinset_iff (Fin 2)).mp
        hw).2, fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · rw [List.mem_singleton.mp hv]
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hw_len
      rw [show W 0 = mk [a] by rw [← mk_toWord (x := W 0), ha]]
      rcases a with ⟨x, _ | _⟩
      · change ¬ Group.IsProperPower (of x)⁻¹
        rw [Group.isProperPower_inv]; exact FreeGroup.not_isProperPower_of x
      · change ¬ Group.IsProperPower (of x); exact FreeGroup.not_isProperPower_of x
    · simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left] at hu hv
      have hlen1 : ∀ z, (∃ d < (W 0).toWord.length,
          z = cyclicRotate (W 0) d ∨ z = (cyclicRotate (W 0) d)⁻¹) → z.toWord.length = 1 := by
        rintro z ⟨d, hd, rfl | rfl⟩ <;>
          [simpa [show d = 0 by omega] using hw_len; simpa [show d = 0 by omega] using hw_len]
      have hu1 := hlen1 u hu; have hv1 := hlen1 v hv
      have hlcp0 : lcp u v = 0 := by
        by_contra hne0
        have htake : u.toWord.take u.toWord.length = v.toWord.take v.toWord.length := by
          simpa [hu1, hv1] using (le_lcp_iff.mp (Nat.pos_of_ne_zero hne0)).2.2
        rw [List.take_length, List.take_length] at htake; exact huv (toWord_injective htake)
      rw [hlcp0, hu1, hv1, min_self]; norm_num
  rw [smallCancProb_def, hsc_eq, hpres]; norm_num

/-- Erratum 4 counterexample at `l = 1`: for `(Fin 2, 1/6, 1, 1)`, the exact probability is
`1`, whereas the unrepaired printed bound `upperProbBoundPrinted 2 (1/6) 1 1` evaluates to
`3 / 4 < 1`. -/
theorem erratum_prop_upper_bound_exact_fr_witness_one :
    smallCancProb (Fin 2) (1 / 6) 1 1 1 = 1 ∧
      upperProbBoundPrinted 2 (1 / 6) 1 1 = 3 / 4 ∧
      upperProbBoundPrinted 2 (1 / 6) 1 1 < smallCancProb (Fin 2) (1 / 6) 1 1 1 := by
  have hp : smallCancProb (Fin 2) (1 / 6) 1 1 1 = 1 := smallCancProb_fin2_one_one
  have hceil : Nat.ceil ((1 / 6 : ℝ) * (1 : ℕ)) = 1 :=
    Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hfr : frCount 2 1 = 4 := by rw [frCount_eq_frFormula _ le_rfl, frFormula_def]; norm_num
  have hcr : crCount 2 1 = 4 := by rw [crCount_one (by decide)]
  have hub : upperProbBoundPrinted 2 (1 / 6) 1 1 = 3 / 4 := by
    rw [upperProbBoundPrinted_def, hceil, hfr]
    simp only [show ¬ (4 < 2 * 1 * 1) by decide, ↓reduceIte, Finset.Icc_self,
      Finset.prod_singleton, pow_one, upperOmega_one, upperBeta_def, hceil, Nat.mod_self,
      frCount_zero, upperAlpha_one, hfr]
    rw [hcr]; norm_num
  exact ⟨hp, hub, by rw [hp, hub]; norm_num⟩

private lemma isReduced_pair_of_ne {a b : Fin 2 × Bool} (hab : a.1 ≠ b.1) :
    FreeGroup.IsReduced [a, b] := by
  simp only [FreeGroup.IsReduced, List.isChain_cons_cons]
  exact ⟨fun h ↦ False.elim (hab h), List.isChain_singleton _⟩

private lemma isMetricSmallCancellation_two_of_ne {a b : Fin 2 × Bool} (hab : a.1 ≠ b.1) :
    IsMetricSmallCancellation (1 / 6) [mk [a, b]] := by
  have hred := isReduced_pair_of_ne hab
  have hword : (mk [a, b]).toWord = [a, b] := by rw [toWord_mk, hred.reduce_eq]
  have hcr : IsCyclicallyReduced (mk [a, b]).toWord := by
    rw [hword, isCyclicallyReduced_iff]
    refine ⟨hred, fun x hx y hy hfst ↦ ?_⟩
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
      Option.mem_some_iff] at hx hy
    subst hx hy; exact False.elim (hab hfst.symm)
  have hpf : ¬ Group.IsProperPower (mk [a, b]) := by
    intro hpow
    let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift fun i ↦ if i = a.1 then Multiplicative.ofAdd 1 else 1
    have hmap : f (mk [a, b]) = Multiplicative.ofAdd (if a.2 then 1 else -1) := by
      rw [← List.singleton_append (l := [b]), ← mul_mk, MonoidHom.map_mul]
      have ha_map : f (mk [a]) = Multiplicative.ofAdd (if a.2 then 1 else -1) := by
        cases h2 : a.2 <;> simp [f, h2, ← ofAdd_neg]
      have hb_map : f (mk [b]) = 1 := by
        have hba : b.1 ≠ a.1 := hab.symm; cases b.2 <;> simp [f, hba]
      rw [ha_map, hb_map, mul_one]
    have hnot : ¬ Group.IsProperPower (Multiplicative.ofAdd (if a.2 then (1 : ℤ) else -1)) := by
      cases a.2
      · simpa [Group.isProperPower_inv] using
          (Group.not_isProperPower_ofAdd_one : ¬ Group.IsProperPower (Multiplicative.ofAdd (1 : ℤ)))
      · exact Group.not_isProperPower_ofAdd_one
    exact hnot (hmap ▸ Group.IsProperPower.map f hpow)
  rw [isMetricSmallCancellation_iff_lcp]
  refine ⟨isMinimalRelatorList_singleton_iff.mpr fun h ↦
      absurd (congrArg toWord h) (by rw [hword, toWord_one]; simp),
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact hcr,
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact hpf, fun u hu v hv huv ↦ ?_⟩
  simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left, hword,
    List.length_cons, List.length_nil] at hu hv
  have hrot1 : [a, b].rotate 1 = [b, a] := by simp [List.rotate_eq_drop_append_take]
  have hlcp0 : lcp u v = 0 := by
    by_contra hne0
    have htake : u.toWord.take 1 = v.toWord.take 1 :=
      (le_lcp_iff.mp (Nat.pos_of_ne_zero hne0)).2.2
    obtain ⟨d₁, hd₁, hu_eq⟩ := hu; obtain ⟨d₂, hd₂, hv_eq⟩ := hv
    rcases (by omega : d₁ = 0 ∨ d₁ = 1) with rfl | rfl <;>
      rcases (by omega : d₂ = 0 ∨ d₂ = 1) with rfl | rfl <;>
      rcases hu_eq with rfl | rfl <;> rcases hv_eq with rfl | rfl <;>
      (try exact huv rfl) <;>
      · simp only [cyclicRotate_zero, toWord_inv, hcr.toWord_cyclicRotate, hword, hrot1,
          invRev, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
          List.cons_eq_cons] at htake
        have hf := congrArg Prod.fst htake.1; have hs := congrArg Prod.snd htake.1
        first | exact hab hf | exact hab hf.symm | (cases a.2 <;> simp at hs)
  have hlen : ∀ z, (∃ d < 2, z = cyclicRotate (mk [a, b]) d ∨
      z = (cyclicRotate (mk [a, b]) d)⁻¹) → z.toWord.length = 2 := by
    rintro z ⟨d, -, rfl | rfl⟩ <;> simp [hcr.length_toWord_cyclicRotate, hword]
  rw [hlcp0, hlen u hu, hlen v hv, min_self]; norm_num

private lemma smallCancProb_fin2_two_two : smallCancProb (Fin 2) (1 / 6) 2 2 1 = 2 / 3 := by
  have hpres : (presSpace (Fin 2) 2 2 1).card = 12 := by
    rw [card_presSpace_eq_crRange (Fin 2) (by decide), crRange_self, Fintype.card_fin,
      crCount_two (by decide), pow_one]
  let g : (Fin 2 × Bool) × Bool → Fin 1 → FreeGroup (Fin 2) :=
    fun ⟨a, sb⟩ _ ↦ mk [a, (⟨1 - a.1.1, by omega⟩, sb)]
  have hg_ne : ∀ a : Fin 2 × Bool, a.1 ≠ (⟨1 - a.1.1, by omega⟩ : Fin 2) := by
    intro ⟨i, _⟩ h; have := congrArg Fin.val h; dsimp at this; omega
  have hbij : (Finset.univ : Finset ((Fin 2 × Bool) × Bool)).card =
      (smallCancFinset (Fin 2) (1 / 6) 2 2 1).card := by
    refine Finset.card_bij (fun p _ ↦ g p) ?_ ?_ ?_
    · rintro ⟨a, sb⟩ _
      have hne := hg_ne a
      have hred := isReduced_pair_of_ne (a := a) (b := (⟨1 - a.1.1, by omega⟩, sb)) hne
      have hword : (mk [a, (⟨1 - a.1.1, by omega⟩, sb)]).toWord =
          [a, (⟨1 - a.1.1, by omega⟩, sb)] := by rw [toWord_mk, hred.reduce_eq]
      have hcr : IsCyclicallyReduced [a, (⟨1 - a.1.1, by omega⟩, sb)] := by
        rw [isCyclicallyReduced_iff]; refine ⟨hred, fun x hx y hy hfst ↦ ?_⟩
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
          Option.mem_some_iff] at hx hy; subst hx hy; exact False.elim (hne hfst.symm)
      rw [mem_smallCancFinset_iff, mem_presSpace_iff]
      refine ⟨fun _ ↦ cycWordBallFinset_self (Fin 2) 2 ▸
          (mem_cycWordSphereFinset_iff (Fin 2)).mpr
            ⟨by dsimp only [g]; rw [hword]; rfl, by dsimp only [g]; rwa [hword]⟩, ?_⟩
      have hlist : List.ofFn (g ⟨a, sb⟩) = [mk [a, (⟨1 - a.1.1, by omega⟩, sb)]] := by
        rw [List.ofFn_succ, List.ofFn_zero]
      rw [hlist]
      exact isMetricSmallCancellation_two_of_ne (a := a) (b := (⟨1 - a.1.1, by omega⟩, sb)) hne
    · rintro ⟨a₁, sb₁⟩ _ ⟨a₂, sb₂⟩ _ heq
      have h0 := congrArg (fun f ↦ (f 0).toWord) heq
      have h1 := (isReduced_pair_of_ne (a := a₁) (b := (⟨1 - a₁.1.1, by omega⟩, sb₁))
        (hg_ne a₁)).reduce_eq
      have h2 := (isReduced_pair_of_ne (a := a₂) (b := (⟨1 - a₂.1.1, by omega⟩, sb₂))
        (hg_ne a₂)).reduce_eq
      dsimp only [g] at h0; rw [toWord_mk, toWord_mk, h1, h2, List.cons_eq_cons] at h0
      have hs : sb₁ = sb₂ := congrArg Prod.snd (List.cons_eq_cons.mp h0.2).1
      exact Prod.ext h0.1 hs
    · intro W hW; rw [mem_smallCancFinset_iff, mem_presSpace_iff] at hW
      have hlen : (W 0).toWord.length = 2 := ((mem_cycWordSphereFinset_iff (Fin 2)).mp
        (cycWordBallFinset_self (Fin 2) 2 ▸ hW.1 0)).1
      obtain ⟨a, b, hw⟩ := List.length_eq_two.mp hlen
      have hred : FreeGroup.IsReduced [a, b] := hw ▸ isReduced_toWord (x := W 0)
      have hnp : ¬ Group.IsProperPower (W 0) :=
        (isMetricSmallCancellation_iff_lcp.mp hW.2).2.2.1 (W 0) (List.mem_ofFn.mpr ⟨0, rfl⟩)
      have hab : a.1 ≠ b.1 := by
        intro hfst; apply hnp
        have hsnd : a.2 = b.2 := by
          simp only [FreeGroup.IsReduced, List.isChain_cons_cons] at hred; exact hred.1 hfst
        have heq_ab : a = b := Prod.ext hfst hsnd; subst heq_ab
        exact Group.isProperPower_iff.mpr ⟨mk [a], 2, le_rfl, toWord_injective
          (by rw [pow_two, mul_mk, List.singleton_append, hw, toWord_mk, hred.reduce_eq])⟩
      have hne_val : a.1.1 ≠ b.1.1 := fun h ↦ hab (Fin.ext h)
      have hb_eq : b = (⟨1 - a.1.1, by omega⟩, b.2) :=
        Prod.ext (Fin.ext (by dsimp; omega)) rfl
      refine ⟨⟨a, b.2⟩, Finset.mem_univ _, ?_⟩; ext i; fin_cases i
      change g ⟨a, b.2⟩ 0 = W 0
      have h1 := (isReduced_pair_of_ne (a := a) (b := (⟨1 - a.1.1, by omega⟩, b.2))
        (hg_ne a)).reduce_eq
      exact toWord_injective (by dsimp only [g]; rw [toWord_mk, h1, hw, hb_eq])
  have hsc : (smallCancFinset (Fin 2) (1 / 6) 2 2 1).card = 8 := by
    rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
  rw [smallCancProb_def, hsc, hpres]; norm_num

/-- Erratum 4 counterexample at `l = 2`: for `(Fin 2, 1/6, 2, 1)`, the exact probability is
`2 / 3`, whereas the unrepaired printed bound `upperProbBoundPrinted 2 (1/6) 2 1` evaluates to
`1 / 2 < 2 / 3`. -/
theorem erratum_prop_upper_bound_exact_fr_witness_two :
    smallCancProb (Fin 2) (1 / 6) 2 2 1 = 2 / 3 ∧
      upperProbBoundPrinted 2 (1 / 6) 2 1 = 1 / 2 ∧
      upperProbBoundPrinted 2 (1 / 6) 2 1 < smallCancProb (Fin 2) (1 / 6) 2 2 1 := by
  have hp : smallCancProb (Fin 2) (1 / 6) 2 2 1 = 2 / 3 := smallCancProb_fin2_two_two
  have hceil : Nat.ceil ((1 / 6 : ℝ) * (2 : ℕ)) = 1 :=
    Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hfr : frCount 2 1 = 4 := by rw [frCount_eq_frFormula _ le_rfl, frFormula_def]; norm_num
  have hcr : crCount 2 2 = 12 := by rw [crCount_two (by decide)]
  have hub : upperProbBoundPrinted 2 (1 / 6) 2 1 = 1 / 2 := by
    rw [upperProbBoundPrinted_def, hceil, hfr]
    simp only [show ¬ (4 < 2 * 1 * 2) by decide, ↓reduceIte, Finset.Icc_self,
      Finset.prod_singleton, pow_one, upperOmega_one, upperBeta_def, hceil,
      show 2 / 1 = 2 by decide, show 2 % 1 = 0 by decide, frCount_zero,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
      upperAlpha_one, upperAlpha_of_two_le _ _ _ _ (by decide : 2 ≤ 2), hfr]
    rw [hcr]; norm_num
  exact ⟨hp, hub, by rw [hp, hub]; norm_num⟩

end ErratumFourWitnesses

section RoughUpperBound

/-- Rough upper bound (`cor:rough-upper-bound`) on `upperProbBound`: for `2 ≤ r`, `1 ≤ l`,
`0 < lam`, and `2 * m * l ≤ frCount r (Nat.ceil (lam * l))`, letting `m' = m / 2`, we have
`upperProbBound r lam l m ≤ ((crCount r l : ℝ) ^ m')⁻¹ *
  ((crCount r l : ℝ) - 4 * m' * l * (r - 1) * (2 * r - 1) ^ ((l : ℤ) - ⌈λ l⌉ - 1)) ^ m'`. -/
theorem upperProbBound_le_rough_upper {r l m : ℕ} {lam : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l)
    (hlam0 : 0 < lam) (hfr : 2 * m * l ≤ frCount r (Nat.ceil (lam * l))) :
    upperProbBound r lam l m ≤
      ((crCount r l : ℝ) ^ (m / 2))⁻¹ *
        ((crCount r l : ℝ) -
          4 * ((m / 2 : ℕ) : ℝ) * (l : ℝ) * ((r : ℝ) - 1) *
            (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (Nat.ceil (lam * l) : ℤ) - 1)) ^ (m / 2) := by
  set m' := m / 2; have hm'_le_m : m' ≤ m := by omega
  have hcr_pos : (0 : ℝ) < (crCount r l : ℝ) := Nat.cast_pos.mpr (crCount_pos r l)
  have hnot : ¬ frCount r (Nat.ceil (lam * l)) < 2 * m * l := not_lt.mpr hfr
  rw [upperProbBound_def]; simp only [hnot, ↓reduceIte]
  set S := Finset.Icc (m' + 1) (2 * m')
  have hS_sub : S ⊆ Finset.Icc 1 m := fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega
  have hS_card : S.card = m' := by rw [Nat.card_Icc]; omega
  have hsplit : Finset.Icc 1 m = (Finset.Icc 1 m \ S) ∪ S :=
    (Finset.sdiff_union_of_subset hS_sub).symm
  have hdiff_card : (Finset.Icc 1 m \ S).card = m - m' := by
    rw [Finset.card_sdiff_of_subset hS_sub, Nat.card_Icc, Nat.add_sub_cancel, hS_card]
  have hpos_of_mem : ∀ i ∈ Finset.Icc 1 m, 0 ≤ upperFactor r lam l i := fun i hi ↦
    (upperFactor_pos hr hl hlam0 hfr (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).le
  have hleft_le : ∏ i ∈ Finset.Icc 1 m \ S, upperFactor r lam l i ≤ (crCount r l : ℝ) ^ (m - m') :=
    (Finset.prod_le_prod₀ (fun i hi ↦ hpos_of_mem i (Finset.mem_sdiff.mp hi).1) fun i hi ↦
      upperFactor_le_crCount (by omega) lam l
        (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1).1).trans_eq
      (by rw [Finset.prod_const, hdiff_card])
  have hright_le : ∏ i ∈ S, upperFactor r lam l i ≤ (upperOmega r lam l (m' + 1)) ^ m' :=
    (Finset.prod_le_prod₀ (fun i hi ↦ hpos_of_mem i (hS_sub hi)) fun i hi ↦
      (min_le_left _ _).trans
        (upperOmega_antitone (by omega) lam l (Finset.mem_Icc.mp hi).1)).trans_eq
      (by rw [Finset.prod_const, hS_card])
  have hprod_le : ∏ i ∈ Finset.Icc 1 m, upperFactor r lam l i ≤
      (crCount r l : ℝ) ^ (m - m') * (upperOmega r lam l (m' + 1)) ^ m' := by
    conv_lhs => rw [hsplit, Finset.prod_union disjoint_sdiff_self_left]
    exact mul_le_mul hleft_le hright_le
      (Finset.prod_nonneg fun i hi ↦ hpos_of_mem i (hS_sub hi)) (pow_nonneg hcr_pos.le _)
  have hm_pow : (crCount r l : ℝ) ^ m = (crCount r l : ℝ) ^ (m - m') * (crCount r l : ℝ) ^ m' := by
    rw [← pow_add, Nat.sub_add_cancel hm'_le_m]
  have homega_eq : upperOmega r lam l (m' + 1) = (crCount r l : ℝ) -
      4 * (m' : ℝ) * (l : ℝ) * ((r : ℝ) - 1) *
        (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (Nat.ceil (lam * l) : ℤ) - 1) := by
    rw [upperOmega_def]; push_cast; ring
  rw [← homega_eq]
  calc ((crCount r l : ℝ) ^ m)⁻¹ * ∏ i ∈ Finset.Icc 1 m, upperFactor r lam l i
      ≤ ((crCount r l : ℝ) ^ m)⁻¹ *
          ((crCount r l : ℝ) ^ (m - m') * (upperOmega r lam l (m' + 1)) ^ m') :=
        mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr (pow_nonneg hcr_pos.le m))
    _ = ((crCount r l : ℝ) ^ m')⁻¹ * (upperOmega r lam l (m' + 1)) ^ m' := by
        rw [hm_pow]; field_simp [hcr_pos.ne']

/-- Rough upper bound (`cor:rough-upper-bound`) on `smallCancProb`: for `2 ≤ Fintype.card α`,
`1 ≤ l`, `0 < lam ≤ 1`, and `2 * m * l ≤ frCount (Fintype.card α) (Nat.ceil (lam * l))`,
`smallCancProb α lam l l m` is at most the `m' = m / 2` rough upper bound. -/
theorem smallCancProb_le_rough_upper (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {l : ℕ} (hl : 1 ≤ l) (m : ℕ)
    (hfr : 2 * m * l ≤ frCount (Fintype.card α) (Nat.ceil (lam * l))) :
    smallCancProb α lam l l m ≤
      ((crCount (Fintype.card α) l : ℝ) ^ (m / 2))⁻¹ *
        ((crCount (Fintype.card α) l : ℝ) -
          4 * ((m / 2 : ℕ) : ℝ) * (l : ℝ) * ((Fintype.card α : ℝ) - 1) *
            (2 * (Fintype.card α : ℝ) - 1) ^ ((l : ℤ) - (Nat.ceil (lam * l) : ℤ) - 1)) ^
          (m / 2) :=
  (smallCancProb_le_upperProbBound α hr hlam0 hlam1 hl m).trans
    (upperProbBound_le_rough_upper hr hl hlam0 hfr)

end RoughUpperBound

end Papers.arxiv_2002_07356
