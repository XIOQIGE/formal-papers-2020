module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina V. Gromova, Anna V. Tur, Polina
   I. Barsuk, "A Pollution Control Problem for the Aluminum Production in Eastern Siberia:
   Differential Game Approach", arXiv:2005.08260, https://arxiv.org/abs/2005.08260. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Switching-Time Inequality Counterexamples for arXiv:2005.08260v1

Formal counterexamples refuting the two reversed switching-time inequalities in the open-loop
Nash equilibrium and cooperative solution analyses of `Gromova_Tur_Barsuk.tex`
(`arXiv:2005.08260v1`).

In the boundary-active regime $0 < \delta < d / b$ (with $b, d > 0$), the switching time at
which the unconstrained optimal control crosses zero is
$t_{\mathrm{sw}} = T + \frac{1}{\delta} \ln\bigl(1 - \frac{b \delta}{d}\bigr)$.
Because $\ln(1 - x) < -x$ for every $x \in (0, 1)$, one always has the strict upper bound
$T + \frac{1}{\delta} \ln\bigl(1 - \frac{b \delta}{d}\bigr) < T - \frac{b}{d}$. Both Section 2.1
and Section 2.2 of the source text state the opposite inequality ($\ge$), whereas the corrected
strict upper bound is what justifies the paper's subsequent deduction that $T \le t_0 + b / d$
prevents any interior switching point in $(t_0, T]$.

## Main declarations

- `Papers.arxiv_2005_08260.not_forall_nash_switching_time_ge`: refutation of the universal
  non-cooperative switching-time lower bound using $(T, \delta, b, d) = (1, 1/2, 1, 1)$.
- `Papers.arxiv_2005_08260.not_forall_coop_switching_time_ge`: refutation of the universal
  cooperative switching-time lower bound for $n = 2$ players with positive bounds
  $b_0 = b_1 = 1$ and positive fines $d_0 = d_1 = 1/2$.

## Source correspondence

- `Gromova_Tur_Barsuk.tex`, Section 2.1 (line 264) and
  Section 2.2 (line 329), `arXiv:2005.08260v1`.

## Formalization notes

- Reversed inequality signs in the switching-time estimates of Section 2.1 (line 264) and
  Section 2.2 (line 329), disproved below on concrete positive-parameter instances.
-/

public section

namespace Papers.arxiv_2005_08260

private lemma nash_witness_eval :
    (1 : ℝ) + (1 / (1 / 2 : ℝ)) * Real.log (1 - 1 * (1 / 2) / 1) < 1 - 1 / 1 := by
  have harg : (1 : ℝ) - 1 * (1 / 2) / 1 = 1 / 2 := by norm_num
  have hcoeff : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  have hrhs : (1 : ℝ) - 1 / 1 = 0 := by norm_num
  have hlog : Real.log (1 / 2 : ℝ) < (1 / 2 : ℝ) - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  rw [harg, hcoeff, hrhs]
  linarith

private lemma two_player_unit_fine_sum :
    (∑ _ : Fin 2, (1 / 2 : ℝ)) = 1 := by
  rw [Fin.sum_univ_two]
  norm_num

private lemma coop_witness_eval :
    (1 : ℝ) + (1 / (1 / 2 : ℝ)) * Real.log (1 - 1 * (1 / 2) / ∑ _ : Fin 2, (1 / 2 : ℝ)) <
      1 - 1 / ∑ _ : Fin 2, (1 / 2 : ℝ) := by
  rw [two_player_unit_fine_sum]
  exact nash_witness_eval

/-- Disproof of the universal non-cooperative switching-time inequality
$T - b / d \le T + \delta^{-1} \ln(1 - b \delta / d)$ under $0 < \delta < d / b$ and $b, d > 0$.
Instantiating at $T = 1$, $\delta = 1/2$, $b = 1$, and $d = 1$ gives $1 - b \delta / d = 1/2$ and
$\ln(1/2) < -1/2$, so $1 + 2 \ln(1/2) < 0 = 1 - b / d$. -/
theorem not_forall_nash_switching_time_ge :
    ¬ ∀ (T δ b d : ℝ), 0 < δ → 0 < b → 0 < d → δ < d / b →
      T - b / d ≤ T + (1 / δ) * Real.log (1 - b * δ / d) := by
  intro hall
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : (0 : ℝ) < 1 := by norm_num
  have hd : (0 : ℝ) < 1 := by norm_num
  have hδ_lt : (1 / 2 : ℝ) < 1 / 1 := by norm_num
  have hineq := hall 1 (1 / 2) 1 1 hδ hb hd hδ_lt
  linarith [nash_witness_eval]

/-- Disproof of the universal cooperative switching-time inequality
$T - b_i / d_N \le T + \delta^{-1} \ln(1 - b_i \delta / d_N)$ for $n$ players with positive
revenue bounds $b_j > 0$, nonnegative fines $d_j \ge 0$, positive aggregate fine
$d_N = \sum_{j=0}^{n-1} d_j > 0$, and $0 < \delta < d_N / b_i$. Instantiating with $n = 2$ players,
$T = 1$, $\delta = 1/2$, $b_0 = b_1 = 1$, $d_0 = d_1 = 1/2$ ($d_N = 1$), and $i = 0$ gives
$1 + 2 \ln(1/2) < 0 = 1 - b_0 / d_N$. -/
theorem not_forall_coop_switching_time_ge :
    ¬ ∀ (n : ℕ) (T δ : ℝ) (b d : Fin n → ℝ) (i : Fin n),
      0 < δ → (∀ j, 0 < b j) → (∀ j, 0 ≤ d j) → 0 < ∑ j, d j → δ < (∑ j, d j) / b i →
        T - b i / (∑ j, d j) ≤ T + (1 / δ) * Real.log (1 - b i * δ / ∑ j, d j) := by
  intro hall
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : ∀ j : Fin 2, (0 : ℝ) < (fun _ : Fin 2 ↦ (1 : ℝ)) j := fun _ ↦ by norm_num
  have hd : ∀ j : Fin 2, (0 : ℝ) ≤ (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) j := fun _ ↦ by norm_num
  have hd_pos : 0 < ∑ _ : Fin 2, (1 / 2 : ℝ) := by
    rw [two_player_unit_fine_sum]
    norm_num
  have hδ_lt : (1 / 2 : ℝ) < (∑ _ : Fin 2, (1 / 2 : ℝ)) / (fun _ : Fin 2 ↦ (1 : ℝ)) 0 := by
    rw [two_player_unit_fine_sum]
    norm_num
  have hineq := hall 2 1 (1 / 2) (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 hδ hb hd hd_pos hδ_lt
  linarith [coop_witness_eval]

end Papers.arxiv_2005_08260
