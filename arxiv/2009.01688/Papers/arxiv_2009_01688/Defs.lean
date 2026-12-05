module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Chesneau, Marko Kostic, Branko
   Malesevic, Bojan Banjac, Yogesh J. Bagul, "New Refinements of Cusa-Huygens inequality",
   arXiv:2009.01688v1, https://arxiv.org/abs/2009.01688, DOI:
   https://doi.org/10.1007/s00025-021-01392-8. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.MonotoneRatio.BernoulliSeries
public import PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz
public import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SpecialFunctions.Sinc
import PaperLib.Analysis.SpecialFunctions.Tanc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cusa–Huygens Refinement Templates, Classical Bounds, and Monotonicity Lemmas

Foundational definitions, classical inequalities, Bernoulli trigonometric series, and preliminary
monotonicity lemmas for Christophe Chesneau, Marko Kostić, Branko Malešević, Bojan Banjac, and
Yogesh J. Bagul, *New refinements of Cusa-Huygens inequality* (`arXiv:2009.01688v1`,
`Refinements_Cusa-Huygens__1_.TeX`).

## Main declarations

* **Core Cusa–Huygens refinement template and candidate functions**:
  `Papers.arxiv_2009_01688.cusaHuygensBound`, `Papers.arxiv_2009_01688.cusaHuygensBound_def`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_of_eq_zero`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_of_eq_one`,
  `Papers.arxiv_2009_01688.two_div_three_sub_two_div_pi_pos`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_lt_two_add_cos_div_three`,
  `Papers.arxiv_2009_01688.phi1`, `Papers.arxiv_2009_01688.phi2`,
  `Papers.arxiv_2009_01688.phi1_def`, `Papers.arxiv_2009_01688.phi2_def`,
  `Papers.arxiv_2009_01688.phi2_eq_sq`, `Papers.arxiv_2009_01688.phi1_zero`,
  `Papers.arxiv_2009_01688.phi1_pi_div_two`, `Papers.arxiv_2009_01688.phi2_zero`,
  `Papers.arxiv_2009_01688.phi2_pi_div_two`, `Papers.arxiv_2009_01688.phi1_pos`,
  `Papers.arxiv_2009_01688.phi2_pos`, `Papers.arxiv_2009_01688.phi1_lt_one`,
  `Papers.arxiv_2009_01688.phi2_lt_phi1`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_phi1_zero`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_phi1_pi_div_two`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_phi2_zero`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_phi2_pi_div_two`,
  `Papers.arxiv_2009_01688.psi1`, `Papers.arxiv_2009_01688.psi2`,
  `Papers.arxiv_2009_01688.psi1_def`, `Papers.arxiv_2009_01688.psi2_def`,
  `Papers.arxiv_2009_01688.psi2_eq_sq`, `Papers.arxiv_2009_01688.psi1_zero`,
  `Papers.arxiv_2009_01688.psi1_pi_div_two`, `Papers.arxiv_2009_01688.psi2_zero`,
  `Papers.arxiv_2009_01688.psi2_pi_div_two`, `Papers.arxiv_2009_01688.psi1_pos`,
  `Papers.arxiv_2009_01688.psi2_pos`, `Papers.arxiv_2009_01688.psi1_lt_one`,
  `Papers.arxiv_2009_01688.psi2_lt_psi1`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_psi1_zero`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_psi1_pi_div_two`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_psi2_zero`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_psi2_pi_div_two`.
* **Classical Cusa–Huygens inequality and sharp Chen–Cheung / Sándor power bounds**:
  `Papers.arxiv_2009_01688.cusa_huygens_Ioo`, `Papers.arxiv_2009_01688.cusa_huygens_of_ne_zero`,
  `Papers.arxiv_2009_01688.chenSandorAlpha`, `Papers.arxiv_2009_01688.chenSandorAlpha_def`,
  `Papers.arxiv_2009_01688.one_lt_chenSandorAlpha`,
  `Papers.arxiv_2009_01688.chen_sandor_double_ineq`,
  `Papers.arxiv_2009_01688.chen_sandor_alpha_optimal`,
  `Papers.arxiv_2009_01688.chen_sandor_zeta_optimal`.
* **Bernoulli trigonometric series and derivative sign counterexample**:
  `Papers.arxiv_2009_01688.cot_bernoulli_series`,
  `Papers.arxiv_2009_01688.inv_sin_bernoulli_series`,
  `Papers.arxiv_2009_01688.div_sin_bernoulli_series`,
  `Papers.arxiv_2009_01688.div_sin_sq_bernoulli_series`,
  `Papers.arxiv_2009_01688.cos_div_sin_sq_bernoulli_series`,
  `Papers.arxiv_2009_01688.cos_div_sin_sq_ne_deriv_inv_sin_pi_div_four`.
* **Preliminary monotonicity lemmas and auxiliary functions**:
  `Papers.arxiv_2009_01688.lhopital_monotoneOn`, `Papers.arxiv_2009_01688.lhopital_antitoneOn`,
  `Papers.arxiv_2009_01688.lhopital_strictMonoOn`, `Papers.arxiv_2009_01688.lhopital_strictAntiOn`,
  `Papers.arxiv_2009_01688.auxP`, `Papers.arxiv_2009_01688.auxP_def`,
  `Papers.arxiv_2009_01688.auxP_pos`, `Papers.arxiv_2009_01688.strictAntiOn_auxP`,
  `Papers.arxiv_2009_01688.powerSeries_ratio_strictMonoOn`,
  `Papers.arxiv_2009_01688.powerSeries_ratio_strictAntiOn`,
  `Papers.arxiv_2009_01688.bernoulli_even_ratio_bounds`,
  `Papers.arxiv_2009_01688.auxQ`, `Papers.arxiv_2009_01688.auxQ_def`,
  `Papers.arxiv_2009_01688.auxQ_neg`, `Papers.arxiv_2009_01688.strictMonoOn_auxQ`,
  `Papers.arxiv_2009_01688.auxR`, `Papers.arxiv_2009_01688.auxR_def`,
  `Papers.arxiv_2009_01688.auxR_pos`, `Papers.arxiv_2009_01688.strictAntiOn_auxR`,
  `Papers.arxiv_2009_01688.auxT`, `Papers.arxiv_2009_01688.auxT_def`,
  `Papers.arxiv_2009_01688.auxT_pos`, `Papers.arxiv_2009_01688.strictAntiOn_auxT`.

## Source correspondence

In `Refinements_Cusa-Huygens__1_.TeX` (`arXiv:2009.01688v1`):
* Equation `(1.1)` (Section 1, p. 1): `Papers.arxiv_2009_01688.cusa_huygens_Ioo`,
  `Papers.arxiv_2009_01688.cusa_huygens_of_ne_zero`.
* Equation `(1.2)` (Section 1, pp. 1–2): `Papers.arxiv_2009_01688.chenSandorAlpha`,
  `Papers.arxiv_2009_01688.one_lt_chenSandorAlpha`,
  `Papers.arxiv_2009_01688.chen_sandor_double_ineq`,
  `Papers.arxiv_2009_01688.chen_sandor_alpha_optimal`,
  `Papers.arxiv_2009_01688.chen_sandor_zeta_optimal`.
* Equation `(1.3)`, Theorem 1, and Theorem 2 (Sections 1–2, p. 2, candidate functions):
  `Papers.arxiv_2009_01688.cusaHuygensBound`, `Papers.arxiv_2009_01688.phi1`,
  `Papers.arxiv_2009_01688.phi2`, `Papers.arxiv_2009_01688.psi1`,
  `Papers.arxiv_2009_01688.psi2`.
* Equation `(3.1)` (Section 3.1, p. 3): `Papers.arxiv_2009_01688.cot_bernoulli_series`.
* Equation `(3.2)` (Section 3.1, p. 3): `Papers.arxiv_2009_01688.inv_sin_bernoulli_series`.
* Equation `(3.3)` (Section 3.1, p. 3): `Papers.arxiv_2009_01688.div_sin_bernoulli_series`.
* Equation `(3.4)` (Section 3.1, p. 3): `Papers.arxiv_2009_01688.div_sin_sq_bernoulli_series`.
* Equation `(3.5)` (Section 3.1, p. 3):
  `Papers.arxiv_2009_01688.cos_div_sin_sq_bernoulli_series`,
  `Papers.arxiv_2009_01688.cos_div_sin_sq_ne_deriv_inv_sin_pi_div_four`.
* Lemma 1 (Section 3.1, p. 3): `Papers.arxiv_2009_01688.lhopital_monotoneOn`,
  `Papers.arxiv_2009_01688.lhopital_antitoneOn`,
  `Papers.arxiv_2009_01688.lhopital_strictMonoOn`,
  `Papers.arxiv_2009_01688.lhopital_strictAntiOn`.
* Lemma 2 (Section 3.1, p. 4): `Papers.arxiv_2009_01688.auxP`,
  `Papers.arxiv_2009_01688.auxP_pos`, `Papers.arxiv_2009_01688.strictAntiOn_auxP`.
* Lemma 3 (Section 3.1, p. 4): `Papers.arxiv_2009_01688.powerSeries_ratio_strictMonoOn`,
  `Papers.arxiv_2009_01688.powerSeries_ratio_strictAntiOn`.
* Lemma 4 (Section 3.1, p. 4): `Papers.arxiv_2009_01688.bernoulli_even_ratio_bounds`.
* Lemma 5 (Section 3.1, p. 4): `Papers.arxiv_2009_01688.auxQ`,
  `Papers.arxiv_2009_01688.auxQ_neg`, `Papers.arxiv_2009_01688.strictMonoOn_auxQ`.
* Lemma 6 (Section 3.1, p. 5) and Remark 1 (Section 3.2, p. 8, `R(x)`):
  `Papers.arxiv_2009_01688.auxR`, `Papers.arxiv_2009_01688.auxR_pos`,
  `Papers.arxiv_2009_01688.strictAntiOn_auxR`, `Papers.arxiv_2009_01688.auxT`,
  `Papers.arxiv_2009_01688.auxT_pos`, `Papers.arxiv_2009_01688.strictAntiOn_auxT`.

## Formalization notes

* Equation `(3.5)` (Section 3.1, p. 3) of `arXiv:2009.01688v1` prints the middle equality
  `cos x / sin^2 x = (1 / sin x)'` on `(0, π)` without a minus sign, whereas
  `(1 / sin x)' = -cos x / sin^2 x`. This derivative sign discrepancy is witnessed at
  `x = π / 4 ∈ (0, π)` by `Papers.arxiv_2009_01688.cos_div_sin_sq_ne_deriv_inv_sin_pi_div_four`
  and amended in `Papers.arxiv_2009_01688.cos_div_sin_sq_bernoulli_series`.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2009_01688

/-! ### Core Bound Template and Candidate Functions -/

/-- General Cusa–Huygens refinement bound template
`Z(x) = (2 + cos x) / 3 - (2 / 3 - 2 / π) * Upsilon x`. -/
noncomputable def cusaHuygensBound (Upsilon : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * Upsilon x

/-- Definitional unfolding of `cusaHuygensBound`. -/
theorem cusaHuygensBound_def (Upsilon : ℝ → ℝ) (x : ℝ) :
    cusaHuygensBound Upsilon x = (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * Upsilon x :=
  rfl

/-- When `Upsilon 0 = 0`, the bound template `cusaHuygensBound Upsilon` evaluates to `1` at `0`. -/
@[simp, grind =]
theorem cusaHuygensBound_of_eq_zero {Upsilon : ℝ → ℝ} (h0 : Upsilon 0 = 0) :
    cusaHuygensBound Upsilon 0 = 1 := by
  rw [cusaHuygensBound_def, h0, Real.cos_zero]
  norm_num

/-- When `Upsilon (π / 2) = 1`, `cusaHuygensBound Upsilon (π / 2)` coincides with both `2 / π` and
`sin (π / 2) / (π / 2)`. -/
theorem cusaHuygensBound_of_eq_one {Upsilon : ℝ → ℝ} (h1 : Upsilon (Real.pi / 2) = 1) :
    cusaHuygensBound Upsilon (Real.pi / 2) = 2 / Real.pi ∧
      cusaHuygensBound Upsilon (Real.pi / 2) = Real.sin (Real.pi / 2) / (Real.pi / 2) := by
  have hval : cusaHuygensBound Upsilon (Real.pi / 2) = 2 / Real.pi := by
    rw [cusaHuygensBound_def, h1, Real.cos_pi_div_two]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, Real.sin_pi_div_two, one_div_div]

/-- The endpoint-matching weight `2 / 3 - 2 / π` is strictly positive. -/
theorem two_div_three_sub_two_div_pi_pos : 0 < 2 / 3 - 2 / Real.pi := by
  have hlt : 2 / Real.pi < 2 / 3 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_three
  linarith

/-- Whenever `0 < Upsilon x`, `cusaHuygensBound Upsilon x` strictly refines `(2 + cos x) / 3`. -/
theorem cusaHuygensBound_lt_two_add_cos_div_three {Upsilon : ℝ → ℝ} {x : ℝ} (h : 0 < Upsilon x) :
    cusaHuygensBound Upsilon x < (2 + Real.cos x) / 3 := by
  rw [cusaHuygensBound_def]
  linarith [mul_pos two_div_three_sub_two_div_pi_pos h]

/-- First candidate correction function `Φ₁(x) = (π / 2 - 1)⁻¹ * (x - sin x)`. -/
noncomputable def phi1 (x : ℝ) : ℝ :=
  (Real.pi / 2 - 1)⁻¹ * (x - Real.sin x)

/-- Second candidate correction function `Φ₂(x) = (π / 2 - 1)⁻¹ ^ 2 * (x - sin x) ^ 2`. -/
noncomputable def phi2 (x : ℝ) : ℝ :=
  (Real.pi / 2 - 1)⁻¹ ^ 2 * (x - Real.sin x) ^ 2

/-- Definitional unfolding of `phi1`. -/
theorem phi1_def (x : ℝ) : phi1 x = (Real.pi / 2 - 1)⁻¹ * (x - Real.sin x) := rfl

/-- Definitional unfolding of `phi2`. -/
theorem phi2_def (x : ℝ) : phi2 x = (Real.pi / 2 - 1)⁻¹ ^ 2 * (x - Real.sin x) ^ 2 := rfl

/-- Pointwise identity `phi2 x = phi1 x ^ 2`. -/
theorem phi2_eq_sq (x : ℝ) : phi2 x = phi1 x ^ 2 := by
  simp only [phi1, phi2, mul_pow]

/-- Origin evaluation `phi1 0 = 0`. -/
@[simp, grind =]
theorem phi1_zero : phi1 0 = 0 := by
  simp [phi1]

/-- Right-endpoint evaluation `phi1 (π / 2) = 1`. -/
@[simp, grind =]
theorem phi1_pi_div_two : phi1 (Real.pi / 2) = 1 := by
  have hne : Real.pi / 2 - 1 ≠ 0 := by linarith [Real.pi_gt_three]
  rw [phi1_def, Real.sin_pi_div_two, inv_mul_cancel₀ hne]

/-- Origin evaluation `phi2 0 = 0`. -/
@[simp, grind =]
theorem phi2_zero : phi2 0 = 0 := by
  simp [phi2]

/-- Right-endpoint evaluation `phi2 (π / 2) = 1`. -/
@[simp, grind =]
theorem phi2_pi_div_two : phi2 (Real.pi / 2) = 1 := by
  rw [phi2_eq_sq, phi1_pi_div_two, one_pow]

private lemma strictMonoOn_sub_sin_Icc :
    StrictMonoOn (fun t : ℝ ↦ t - Real.sin t) (Set.Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) (by fun_prop) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hd : HasDerivAt (fun s : ℝ ↦ s - Real.sin s) (1 - Real.cos t) t :=
    (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)
  rw [hd.deriv, sub_pos]
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩ ht.1

/-- Strict positivity of `phi1` on `(0, π / 2)`. -/
theorem phi1_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < phi1 x := by
  have hc : 0 < (Real.pi / 2 - 1)⁻¹ := inv_pos.mpr (by linarith [Real.pi_gt_three])
  exact mul_pos hc (sub_pos.mpr (Real.sin_lt hx.1))

/-- Strict positivity of `phi2` on `(0, π / 2)`. -/
theorem phi2_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < phi2 x := by
  rw [phi2_eq_sq]
  exact sq_pos_of_pos (phi1_pos hx)

/-- Strict upper bound `phi1 x < 1` on `(0, π / 2)`. -/
theorem phi1_lt_one {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : phi1 x < 1 := by
  have hden : 0 < Real.pi / 2 - 1 := by linarith [Real.pi_gt_three]
  have hlt : x - Real.sin x < Real.pi / 2 - Real.sin (Real.pi / 2) :=
    strictMonoOn_sub_sin_Icc ⟨hx.1.le, hx.2.le⟩
      (right_mem_Icc.mpr Real.pi_div_two_pos.le) hx.2
  rw [Real.sin_pi_div_two] at hlt
  rw [phi1_def, inv_mul_lt_iff₀ hden, mul_one]
  exact hlt

/-- Strict comparison `phi2 x < phi1 x` on `(0, π / 2)`. -/
theorem phi2_lt_phi1 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : phi2 x < phi1 x := by
  rw [phi2_eq_sq]
  nlinarith [phi1_pos hx, phi1_lt_one hx]

/-- Origin value `cusaHuygensBound phi1 0 = 1`. -/
theorem cusaHuygensBound_phi1_zero : cusaHuygensBound phi1 0 = 1 :=
  cusaHuygensBound_of_eq_zero phi1_zero

/-- Right-endpoint value `cusaHuygensBound phi1 (π / 2) = 2 / π`. -/
@[simp, grind =]
theorem cusaHuygensBound_phi1_pi_div_two :
    cusaHuygensBound phi1 (Real.pi / 2) = 2 / Real.pi :=
  (cusaHuygensBound_of_eq_one phi1_pi_div_two).1

/-- Origin value `cusaHuygensBound phi2 0 = 1`. -/
theorem cusaHuygensBound_phi2_zero : cusaHuygensBound phi2 0 = 1 :=
  cusaHuygensBound_of_eq_zero phi2_zero

/-- Right-endpoint value `cusaHuygensBound phi2 (π / 2) = 2 / π`. -/
@[simp, grind =]
theorem cusaHuygensBound_phi2_pi_div_two :
    cusaHuygensBound phi2 (Real.pi / 2) = 2 / Real.pi :=
  (cusaHuygensBound_of_eq_one phi2_pi_div_two).1

/-- Third candidate correction function `Ψ₁(x) = sin x - x * cos x`. -/
noncomputable def psi1 (x : ℝ) : ℝ :=
  Real.sin x - x * Real.cos x

/-- Fourth candidate correction function `Ψ₂(x) = (sin x - x * cos x) ^ 2`. -/
noncomputable def psi2 (x : ℝ) : ℝ :=
  (Real.sin x - x * Real.cos x) ^ 2

/-- Definitional unfolding of `psi1`. -/
theorem psi1_def (x : ℝ) : psi1 x = Real.sin x - x * Real.cos x := rfl

/-- Definitional unfolding of `psi2`. -/
theorem psi2_def (x : ℝ) : psi2 x = (Real.sin x - x * Real.cos x) ^ 2 := rfl

/-- Pointwise identity `psi2 x = psi1 x ^ 2`. -/
theorem psi2_eq_sq (x : ℝ) : psi2 x = psi1 x ^ 2 := rfl

/-- Origin evaluation `psi1 0 = 0`. -/
@[simp, grind =]
theorem psi1_zero : psi1 0 = 0 := by
  simp [psi1]

/-- Right-endpoint evaluation `psi1 (π / 2) = 1`. -/
@[simp, grind =]
theorem psi1_pi_div_two : psi1 (Real.pi / 2) = 1 := by
  simp [psi1]

/-- Origin evaluation `psi2 0 = 0`. -/
@[simp, grind =]
theorem psi2_zero : psi2 0 = 0 := by
  simp [psi2]

/-- Right-endpoint evaluation `psi2 (π / 2) = 1`. -/
@[simp, grind =]
theorem psi2_pi_div_two : psi2 (Real.pi / 2) = 1 := by
  simp [psi2]

private lemma strictMonoOn_psi1_Icc : StrictMonoOn psi1 (Set.Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (by unfold psi1; fun_prop) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hd : HasDerivAt psi1 (t * Real.sin t) t := by
    unfold psi1
    exact ((Real.hasDerivAt_sin t).sub
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))).congr_deriv (by ring)
  rw [hd.deriv]
  exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))

/-- Strict positivity of `psi1` on `(0, π / 2)`. -/
theorem psi1_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < psi1 x := by
  rw [← psi1_zero]
  exact strictMonoOn_psi1_Icc (left_mem_Icc.mpr Real.pi_div_two_pos.le)
    ⟨hx.1.le, hx.2.le⟩ hx.1

/-- Strict positivity of `psi2` on `(0, π / 2)`. -/
theorem psi2_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < psi2 x := by
  rw [psi2_eq_sq]
  exact sq_pos_of_pos (psi1_pos hx)

/-- Strict upper bound `psi1 x < 1` on `(0, π / 2)`. -/
theorem psi1_lt_one {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : psi1 x < 1 := by
  rw [← psi1_pi_div_two]
  exact strictMonoOn_psi1_Icc ⟨hx.1.le, hx.2.le⟩
    (right_mem_Icc.mpr Real.pi_div_two_pos.le) hx.2

/-- Strict comparison `psi2 x < psi1 x` on `(0, π / 2)`. -/
theorem psi2_lt_psi1 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : psi2 x < psi1 x := by
  rw [psi2_eq_sq]
  nlinarith [psi1_pos hx, psi1_lt_one hx]

/-- Origin value `cusaHuygensBound psi1 0 = 1`. -/
theorem cusaHuygensBound_psi1_zero : cusaHuygensBound psi1 0 = 1 :=
  cusaHuygensBound_of_eq_zero psi1_zero

/-- Right-endpoint value `cusaHuygensBound psi1 (π / 2) = 2 / π`. -/
@[simp, grind =]
theorem cusaHuygensBound_psi1_pi_div_two :
    cusaHuygensBound psi1 (Real.pi / 2) = 2 / Real.pi :=
  (cusaHuygensBound_of_eq_one psi1_pi_div_two).1

/-- Origin value `cusaHuygensBound psi2 0 = 1`. -/
theorem cusaHuygensBound_psi2_zero : cusaHuygensBound psi2 0 = 1 :=
  cusaHuygensBound_of_eq_zero psi2_zero

/-- Right-endpoint value `cusaHuygensBound psi2 (π / 2) = 2 / π`. -/
@[simp, grind =]
theorem cusaHuygensBound_psi2_pi_div_two :
    cusaHuygensBound psi2 (Real.pi / 2) = 2 / Real.pi :=
  (cusaHuygensBound_of_eq_one psi2_pi_div_two).1

/-! ### Classical Cusa–Huygens Inequality and Sharp Chen–Cheung / Sándor Power Bounds -/

/-- Classical Cusa–Huygens inequality on `(0, π / 2)`: `sin x / x < (2 + cos x) / 3`. -/
theorem cusa_huygens_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sin x / x < (2 + Real.cos x) / 3 :=
  PaperLib.Real.sin_div_lt_two_add_cos_div_three hx.1.ne'

/-- Global Cusa–Huygens inequality away from `0`: `sin x / x < (2 + cos x) / 3` for all `x ≠ 0`. -/
theorem cusa_huygens_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Real.sin x / x < (2 + Real.cos x) / 3 :=
  PaperLib.Real.sin_div_lt_two_add_cos_div_three hx

/-- Optimal lower exponent `α = log (π / 2) / log (3 / 2)` in the Chen–Cheung / Sándor power
refinement of the Cusa–Huygens inequality on `(0, π / 2)`. -/
noncomputable def chenSandorAlpha : ℝ :=
  Real.log (Real.pi / 2) / Real.log (3 / 2)

/-- Definitional unfolding of `chenSandorAlpha`. -/
theorem chenSandorAlpha_def :
    chenSandorAlpha = Real.log (Real.pi / 2) / Real.log (3 / 2) :=
  rfl

/-- The optimal exponent `chenSandorAlpha` strictly exceeds `1`. -/
theorem one_lt_chenSandorAlpha : 1 < chenSandorAlpha := by
  rw [chenSandorAlpha_def, one_lt_div (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by linarith [Real.pi_gt_three])

private noncomputable def csLogNum (x : ℝ) : ℝ := Real.log (Real.sinc x)

private noncomputable def csLogDen (x : ℝ) : ℝ := Real.log ((2 + Real.cos x) / 3)

private noncomputable def csStepNum (x : ℝ) : ℝ :=
  (2 + Real.cos x) * (Real.sin x - x * Real.cos x)

private noncomputable def csStepDen (x : ℝ) : ℝ := x * Real.sin x ^ 2

private noncomputable def csLeafRatio (x : ℝ) : ℝ :=
  1 + 2 * ((1 - Real.sinc x) / (Real.sinc x + 2 * Real.cos x))

private lemma csLogDen_neg {x : ℝ} (hx : x ∈ Set.Ioc 0 (Real.pi / 2)) : csLogDen x < 0 := by
  have hcos_lt : Real.cos x < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩ hx.1
  have hcos_nn : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  exact Real.log_neg (by linarith) (by linarith)

private lemma strictMonoOn_csLeafRatio :
    StrictMonoOn csLeafRatio (Set.Icc 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have hx_pi : x ∈ Set.Icc 0 Real.pi := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have hy_pi : y ∈ Set.Icc 0 Real.pi := ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩
  have hsinc_lt : Real.sinc y < Real.sinc x := Real.strictAntiOn_sinc_Icc hx_pi hy_pi hxy
  have hsinc_le_one : Real.sinc x ≤ 1 := Real.sinc_le_one x
  have hcos_lt : Real.cos y < Real.cos x := Real.strictAntiOn_cos hx_pi hy_pi hxy
  have hsinc_y_pos : 0 < Real.sinc y :=
    Real.sinc_pos (by rw [abs_of_nonneg hy.1]; linarith [hy.2, Real.pi_pos])
  have hcos_y_nn : 0 ≤ Real.cos y :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  have hden_y : 0 < Real.sinc y + 2 * Real.cos y := by linarith
  have hden_x : 0 < Real.sinc x + 2 * Real.cos x := by linarith
  have hfrac : (1 - Real.sinc x) / (Real.sinc x + 2 * Real.cos x) <
      (1 - Real.sinc y) / (Real.sinc y + 2 * Real.cos y) := by
    rw [div_lt_div_iff₀ hden_x hden_y]
    nlinarith
  unfold csLeafRatio
  linarith

private lemma csStep_deriv_info {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt csStepNum (Real.sin x * (2 * x + 2 * x * Real.cos x - Real.sin x)) x ∧
      HasDerivAt csStepDen (Real.sin x * (Real.sin x + 2 * x * Real.cos x)) x ∧
      0 < Real.sin x * (Real.sin x + 2 * x * Real.cos x) ∧
      deriv csStepNum x / deriv csStepDen x = csLeafRatio x := by
  have hx_pos : 0 < x := hx.1
  have hd_num : HasDerivAt csStepNum
      (Real.sin x * (2 * x + 2 * x * Real.cos x - Real.sin x)) x := by
    unfold csStepNum
    refine (((Real.hasDerivAt_cos x).const_add 2).mul
      ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)))).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have hd_den : HasDerivAt csStepDen
      (Real.sin x * (Real.sin x + 2 * x * Real.cos x)) x := by
    unfold csStepDen
    have hsq : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin x * Real.cos x) x :=
      ((Real.hasDerivAt_sin x).fun_pow 2).congr_deriv (by push_cast; ring)
    exact ((hasDerivAt_id' x).mul hsq).congr_deriv (by ring)
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [hx.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx_pos, Real.pi_pos], hx.2⟩
  have hden_pos : 0 < Real.sin x * (Real.sin x + 2 * x * Real.cos x) := by
    positivity
  refine ⟨hd_num, hd_den, hden_pos, ?_⟩
  rw [hd_num.deriv, hd_den.deriv]
  unfold csLeafRatio
  rw [Real.sinc_of_ne_zero hx_pos.ne']
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hsin_ne : Real.sin x ≠ 0 := hsin_pos.ne'
  have hsum_pos : 0 < Real.sin x / x + 2 * Real.cos x := by positivity
  have hsum2_pos : 0 < Real.sin x + 2 * x * Real.cos x := by positivity
  field_simp [hx_ne, hsin_ne, hsum_pos.ne', hsum2_pos.ne']
  ring

private lemma csLog_deriv_info {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt csLogNum ((x * Real.cos x - Real.sin x) / (x * Real.sin x)) x ∧
      HasDerivAt csLogDen (-Real.sin x / (2 + Real.cos x)) x ∧
      -Real.sin x / (2 + Real.cos x) < 0 ∧
      deriv csLogNum x / deriv csLogDen x = csStepNum x / csStepDen x := by
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hsinc_pos : 0 < Real.sinc x := by
    rw [Real.sinc_of_ne_zero hx.1.ne']
    exact div_pos hsin_pos hx.1
  have hd_num : HasDerivAt csLogNum ((x * Real.cos x - Real.sin x) / (x * Real.sin x)) x := by
    unfold csLogNum
    refine ((Real.hasDerivAt_sinc_of_ne_zero hx.1.ne').log hsinc_pos.ne').congr_deriv ?_
    rw [Real.sinc_of_ne_zero hx.1.ne']
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hsin_ne : Real.sin x ≠ 0 := hsin_pos.ne'
    field_simp [hx_ne, hsin_ne]
  have hd_den : HasDerivAt csLogDen (-Real.sin x / (2 + Real.cos x)) x := by
    unfold csLogDen
    have hpos : (2 + Real.cos x) / 3 ≠ 0 := by positivity
    refine ((((Real.hasDerivAt_cos x).const_add 2).div_const 3).log hpos).congr_deriv ?_
    have hc2 : 2 + Real.cos x ≠ 0 := by positivity
    field_simp [hc2]
  have hden_neg : -Real.sin x / (2 + Real.cos x) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hsin_pos) (by positivity)
  refine ⟨hd_num, hd_den, hden_neg, ?_⟩
  rw [hd_num.deriv, hd_den.deriv]
  unfold csStepNum csStepDen
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hsin_ne : Real.sin x ≠ 0 := hsin_pos.ne'
  have hc2 : 2 + Real.cos x ≠ 0 := by positivity
  field_simp [hx_ne, hsin_ne, hc2]
  ring

private lemma csLog_continuousOn :
    ContinuousOn csLogNum (Set.Icc 0 (Real.pi / 2)) ∧
      ContinuousOn csLogDen (Set.Icc 0 (Real.pi / 2)) := by
  constructor
  · intro x hx
    refine (Real.continuous_sinc.continuousAt.log ?_).continuousWithinAt
    exact (Real.sinc_pos (by rw [abs_of_nonneg hx.1]; linarith [hx.2, Real.pi_pos])).ne'
  · intro x hx
    have hcos_nn : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    refine (((Real.continuous_cos.continuousAt.const_add 2).div_const 3).log ?_).continuousWithinAt
    positivity

private lemma strictMonoOn_csLogRatio_Ioc :
    StrictMonoOn (fun x ↦ csLogNum x / csLogDen x) (Set.Ioc 0 (Real.pi / 2)) := by
  have hstep_mono : StrictMonoOn (fun x ↦ csStepNum x / csStepDen x)
      (Set.Ioo 0 (Real.pi / 2)) := by
    refine PaperLib.Real.strictMonoOn_div_of_deriv_div
      (by unfold csStepNum; fun_prop) (by unfold csStepDen; fun_prop)
      (fun x hx ↦ (csStep_deriv_info hx).1.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (csStep_deriv_info hx).2.1.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(csStep_deriv_info hx).2.1.deriv]; exact (csStep_deriv_info hx).2.2.1.ne')
      (by simp [csStepNum]) (by simp [csStepDen]) ?_
    intro x hx y hy hxy
    dsimp only
    rw [(csStep_deriv_info hx).2.2.2, (csStep_deriv_info hy).2.2.2]
    exact strictMonoOn_csLeafRatio ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy
  have hlog_oo : StrictMonoOn (fun x ↦ csLogNum x / csLogDen x)
      (Set.Ioo 0 (Real.pi / 2)) := by
    refine PaperLib.Real.strictMonoOn_div_of_deriv_div
      csLog_continuousOn.1 csLog_continuousOn.2
      (fun x hx ↦ (csLog_deriv_info hx).1.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (csLog_deriv_info hx).2.1.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(csLog_deriv_info hx).2.1.deriv]; exact (csLog_deriv_info hx).2.2.1.ne)
      (by simp [csLogNum]) (by norm_num [csLogDen]) ?_
    intro x hx y hy hxy
    dsimp only
    rw [(csLog_deriv_info hx).2.2.2, (csLog_deriv_info hy).2.2.2]
    exact hstep_mono hx hy hxy
  refine PaperLib.Real.strictMonoOn_Ioc_of_strictMonoOn_Ioo hlog_oo ?_
  have hb_mem : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) :=
    right_mem_Icc.mpr Real.pi_div_two_pos.le
  have hc_num : ContinuousWithinAt csLogNum (Set.Ioc 0 (Real.pi / 2)) (Real.pi / 2) :=
    (csLog_continuousOn.1 _ hb_mem).mono Set.Ioc_subset_Icc_self
  have hc_den : ContinuousWithinAt csLogDen (Set.Ioc 0 (Real.pi / 2)) (Real.pi / 2) :=
    (csLog_continuousOn.2 _ hb_mem).mono Set.Ioc_subset_Icc_self
  exact hc_num.div hc_den (csLogDen_neg ⟨Real.pi_div_two_pos, le_rfl⟩).ne

private lemma csLogRatio_pi_div_two :
    csLogNum (Real.pi / 2) / csLogDen (Real.pi / 2) = chenSandorAlpha := by
  unfold csLogNum csLogDen
  rw [Real.sinc_pi_div_two, Real.cos_pi_div_two, add_zero, chenSandorAlpha_def]
  have h1 : Real.log (2 / Real.pi) = -Real.log (Real.pi / 2) := by
    rw [show (2 : ℝ) / Real.pi = (Real.pi / 2)⁻¹ by field_simp, Real.log_inv]
  have h2 : Real.log (2 / 3) = -Real.log (3 / 2) := by
    rw [show (2 : ℝ) / 3 = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [h1, h2, neg_div_neg_eq]

/-- Sharp Chen–Cheung / Sándor power refinement of the Cusa–Huygens inequality on `(0, π / 2)`:
`((2 + cos x) / 3) ^ chenSandorAlpha < sin x / x < ((2 + cos x) / 3) ^ (1 : ℝ)`. -/
theorem chen_sandor_double_ineq {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    ((2 + Real.cos x) / 3) ^ chenSandorAlpha < Real.sin x / x ∧
      Real.sin x / x < ((2 + Real.cos x) / 3) ^ (1 : ℝ) := by
  refine ⟨?_, by rw [Real.rpow_one]; exact cusa_huygens_Ioo hx⟩
  have hratio : csLogNum x / csLogDen x < chenSandorAlpha := by
    rw [← csLogRatio_pi_div_two]
    exact strictMonoOn_csLogRatio_Ioc ⟨hx.1, hx.2.le⟩ ⟨Real.pi_div_two_pos, le_rfl⟩ hx.2
  have hden_neg : csLogDen x < 0 := csLogDen_neg ⟨hx.1, hx.2.le⟩
  have hlog_lt : csLogDen x * chenSandorAlpha < csLogNum x := by
    have hmul := mul_lt_mul_of_neg_left hratio hden_neg
    rwa [mul_div_cancel₀ _ hden_neg.ne] at hmul
  have hbase_pos : 0 < (2 + Real.cos x) / 3 := by
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    positivity
  have hsinc_pos : 0 < Real.sin x / x :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])) hx.1
  rw [Real.rpow_def_of_pos hbase_pos, ← Real.exp_log hsinc_pos, Real.exp_lt_exp]
  unfold csLogNum csLogDen at hlog_lt
  rwa [Real.sinc_of_ne_zero hx.1.ne'] at hlog_lt

/-- Optimality of the lower exponent `chenSandorAlpha`: if `((2 + cos x) / 3) ^ a < sin x / x`
holds throughout `(0, π / 2)`, then `chenSandorAlpha ≤ a`. -/
theorem chen_sandor_alpha_optimal {a : ℝ}
    (ha : ∀ x ∈ Set.Ioo 0 (Real.pi / 2), ((2 + Real.cos x) / 3) ^ a < Real.sin x / x) :
    chenSandorAlpha ≤ a := by
  have hlt_a : ∀ x ∈ Set.Ioo 0 (Real.pi / 2), csLogNum x / csLogDen x < a := by
    intro x hx
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hbase_pos : 0 < (2 + Real.cos x) / 3 := by positivity
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hbase_pos a) (ha x hx)
    rw [Real.log_rpow hbase_pos, ← Real.sinc_of_ne_zero hx.1.ne'] at hlog
    have hden_neg : csLogDen x < 0 := csLogDen_neg ⟨hx.1, hx.2.le⟩
    have hpos : 0 < -csLogDen x := neg_pos.mpr hden_neg
    have h1 : -csLogNum x < a * (-csLogDen x) := by
      unfold csLogNum csLogDen
      linarith
    have h2 : (-csLogNum x) / (-csLogDen x) < a := (div_lt_iff₀ hpos).mpr h1
    rwa [neg_div_neg_eq] at h2
  have hne : (𝓝[Set.Ioo 0 (Real.pi / 2)] (Real.pi / 2)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo Real.pi_div_two_pos.ne]
    exact right_mem_Icc.mpr Real.pi_div_two_pos.le
  have hb_mem : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) :=
    right_mem_Icc.mpr Real.pi_div_two_pos.le
  have hc_num : ContinuousWithinAt csLogNum (Set.Ioo 0 (Real.pi / 2)) (Real.pi / 2) :=
    (csLog_continuousOn.1 _ hb_mem).mono Set.Ioo_subset_Icc_self
  have hc_den : ContinuousWithinAt csLogDen (Set.Ioo 0 (Real.pi / 2)) (Real.pi / 2) :=
    (csLog_continuousOn.2 _ hb_mem).mono Set.Ioo_subset_Icc_self
  have htend : Tendsto (fun x ↦ csLogNum x / csLogDen x)
      (𝓝[Set.Ioo 0 (Real.pi / 2)] (Real.pi / 2)) (𝓝 chenSandorAlpha) := by
    rw [← csLogRatio_pi_div_two]
    exact hc_num.div hc_den (csLogDen_neg ⟨Real.pi_div_two_pos, le_rfl⟩).ne
  exact le_of_tendsto htend
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx ↦ (hlt_a x hx).le))

/-- Optimality of the upper exponent `1`: if `sin x / x < ((2 + cos x) / 3) ^ z` holds throughout
`(0, π / 2)`, then `z ≤ 1`. -/
theorem chen_sandor_zeta_optimal {z : ℝ}
    (hz : ∀ x ∈ Set.Ioo 0 (Real.pi / 2), Real.sin x / x < ((2 + Real.cos x) / 3) ^ z) :
    z ≤ 1 := by
  have hlt_leaf : ∀ x ∈ Set.Ioo 0 (Real.pi / 2), z < csLeafRatio x := by
    intro x hx
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hbase_pos : 0 < (2 + Real.cos x) / 3 := by positivity
    have hsinc_pos : 0 < Real.sin x / x :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])) hx.1
    have hlog := Real.log_lt_log hsinc_pos (hz x hx)
    rw [Real.log_rpow hbase_pos, ← Real.sinc_of_ne_zero hx.1.ne'] at hlog
    have hden_neg : csLogDen x < 0 := csLogDen_neg ⟨hx.1, hx.2.le⟩
    have hz_lt_ratio : z < csLogNum x / csLogDen x := by
      have hpos : 0 < -csLogDen x := neg_pos.mpr hden_neg
      have h1 : z * (-csLogDen x) < -csLogNum x := by
        unfold csLogNum csLogDen
        linarith
      have h2 : z < (-csLogNum x) / (-csLogDen x) := (lt_div_iff₀ hpos).mpr h1
      rwa [neg_div_neg_eq] at h2
    have hsub1_cc : Set.Icc 0 x ⊆ Set.Icc 0 (Real.pi / 2) := Set.Icc_subset_Icc_right hx.2.le
    have hsub1_oo : Set.Ioo 0 x ⊆ Set.Ioo 0 (Real.pi / 2) := Set.Ioo_subset_Ioo_right hx.2.le
    obtain ⟨ξ₁, hξ₁_ox, hcmvt₁⟩ := exists_ratio_deriv_eq_ratio_slope csLogNum hx.1
      (csLog_continuousOn.1.mono hsub1_cc)
      (fun t ht ↦ (csLog_deriv_info (hsub1_oo ht)).1.differentiableAt.differentiableWithinAt)
      csLogDen (csLog_continuousOn.2.mono hsub1_cc)
      (fun t ht ↦ (csLog_deriv_info (hsub1_oo ht)).2.1.differentiableAt.differentiableWithinAt)
    have hξ₁ : ξ₁ ∈ Set.Ioo 0 (Real.pi / 2) := hsub1_oo hξ₁_ox
    have hd_g₀ : deriv csLogDen ξ₁ ≠ 0 := by
      rw [(csLog_deriv_info hξ₁).2.1.deriv]; exact (csLog_deriv_info hξ₁).2.2.1.ne
    have hden0 : csLogDen 0 = 0 := by norm_num [csLogDen]
    have hnum0 : csLogNum 0 = 0 := by simp [csLogNum]
    have hslope₁ : csLogNum x / csLogDen x = csStepNum ξ₁ / csStepDen ξ₁ := by
      have hg₀_ne : csLogDen x - csLogDen 0 ≠ 0 := by rw [hden0, sub_zero]; exact hden_neg.ne
      have h0 : (csLogNum x - csLogNum 0) / (csLogDen x - csLogDen 0) =
          deriv csLogNum ξ₁ / deriv csLogDen ξ₁ := by
        rw [div_eq_div_iff hg₀_ne hd_g₀]
        linarith [hcmvt₁]
      rw [hnum0, hden0, sub_zero, sub_zero, (csLog_deriv_info hξ₁).2.2.2] at h0
      exact h0
    have hsub2_oo : Set.Ioo 0 ξ₁ ⊆ Set.Ioo 0 (Real.pi / 2) := Set.Ioo_subset_Ioo_right hξ₁.2.le
    obtain ⟨ξ₂, hξ₂_ox, hcmvt₂⟩ := exists_ratio_deriv_eq_ratio_slope csStepNum hξ₁.1
      (by unfold csStepNum; fun_prop)
      (fun t ht ↦ (csStep_deriv_info (hsub2_oo ht)).1.differentiableAt.differentiableWithinAt)
      csStepDen (by unfold csStepDen; fun_prop)
      (fun t ht ↦ (csStep_deriv_info (hsub2_oo ht)).2.1.differentiableAt.differentiableWithinAt)
    have hξ₂ : ξ₂ ∈ Set.Ioo 0 (Real.pi / 2) := hsub2_oo hξ₂_ox
    have hd_g₁ : deriv csStepDen ξ₂ ≠ 0 := by
      rw [(csStep_deriv_info hξ₂).2.1.deriv]; exact (csStep_deriv_info hξ₂).2.2.1.ne'
    have hg₁_ne : csStepDen ξ₁ ≠ 0 := by
      unfold csStepDen
      have hξ₁_pos : 0 < ξ₁ := hξ₁.1
      have hsin₁ : 0 < Real.sin ξ₁ :=
        Real.sin_pos_of_pos_of_lt_pi hξ₁_pos (by linarith [hξ₁.2, Real.pi_pos])
      positivity
    have hslope₂ : csStepNum ξ₁ / csStepDen ξ₁ = csLeafRatio ξ₂ := by
      have hsden0 : csStepDen 0 = 0 := by simp [csStepDen]
      have hsnum0 : csStepNum 0 = 0 := by simp [csStepNum]
      have hg₁_sub : csStepDen ξ₁ - csStepDen 0 ≠ 0 := by rw [hsden0, sub_zero]; exact hg₁_ne
      have h0 : (csStepNum ξ₁ - csStepNum 0) / (csStepDen ξ₁ - csStepDen 0) =
          deriv csStepNum ξ₂ / deriv csStepDen ξ₂ := by
        rw [div_eq_div_iff hg₁_sub hd_g₁]
        linarith [hcmvt₂]
      rw [hsnum0, hsden0, sub_zero, sub_zero, (csStep_deriv_info hξ₂).2.2.2] at h0
      exact h0
    have hleaf_lt : csLeafRatio ξ₂ < csLeafRatio x :=
      strictMonoOn_csLeafRatio ⟨hξ₂.1.le, hξ₂.2.le⟩ ⟨hx.1.le, hx.2.le⟩ (hξ₂_ox.2.trans hξ₁_ox.2)
    linarith
  have hne : (𝓝[Set.Ioo 0 (Real.pi / 2)] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo Real.pi_div_two_pos.ne]
    exact left_mem_Icc.mpr Real.pi_div_two_pos.le
  have hcont : ContinuousAt csLeafRatio 0 := by
    unfold csLeafRatio
    refine continuousAt_const.add (continuousAt_const.mul ?_)
    exact (continuousAt_const.sub Real.continuous_sinc.continuousAt).div
      (Real.continuous_sinc.continuousAt.add
        (continuousAt_const.mul Real.continuous_cos.continuousAt))
      (by norm_num)
  have htend : Tendsto csLeafRatio (𝓝[Set.Ioo 0 (Real.pi / 2)] 0) (𝓝 1) := by
    have hval : csLeafRatio 0 = 1 := by norm_num [csLeafRatio]
    simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx ↦ (hlt_leaf x hx).le))

/-! ### Bernoulli Trigonometric Series and Derivative Sign Counterexample -/

/-- Laurent series expansion of `cot x` on `(0, π)` in terms of even Bernoulli numbers. -/
theorem cot_bernoulli_series {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    Real.cot x =
      1 / x -
        ∑' k : ℕ,
          (2 : ℝ) ^ (2 * (k + 1)) * |(bernoulli (2 * (k + 1)) : ℝ)| /
            ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k + 1) :=
  PaperLib.Real.cot_eq_inv_sub_tsum_bernoulli hx

/-- Laurent series expansion of `1 / sin x` on `(0, π)` in terms of even Bernoulli numbers. -/
theorem inv_sin_bernoulli_series {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    1 / Real.sin x =
      1 / x +
        ∑' k : ℕ,
          2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
            ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k + 1) :=
  PaperLib.Real.inv_sin_eq_inv_add_tsum_bernoulli hx

/-- Maclaurin series expansion of `x / sin x` on `(0, π)` in terms of even Bernoulli numbers. -/
theorem div_sin_bernoulli_series {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    x / Real.sin x =
      1 +
        ∑' k : ℕ,
          2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
            ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)) :=
  PaperLib.Real.div_sin_eq_one_add_tsum_bernoulli hx

/-- Derivative representation `-x ^ 2 * deriv cot x` and Bernoulli Maclaurin series for
`(x / sin x) ^ 2` on `(0, π)`. -/
theorem div_sin_sq_bernoulli_series {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    (x / Real.sin x) ^ 2 = -x ^ 2 * deriv Real.cot x ∧
      (x / Real.sin x) ^ 2 =
        1 +
          ∑' k : ℕ,
            (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
              ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)) :=
  ⟨PaperLib.Real.div_sin_sq_eq_neg_sq_mul_deriv_cot hx,
    PaperLib.Real.div_sin_sq_eq_one_add_tsum_bernoulli hx⟩

/-- Negated derivative representation `-deriv (fun t ↦ 1 / sin t) x` and Bernoulli Laurent series
for `cos x / sin x ^ 2` on `(0, π)`. -/
theorem cos_div_sin_sq_bernoulli_series {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    Real.cos x / Real.sin x ^ 2 = -deriv (fun t : ℝ ↦ 1 / Real.sin t) x ∧
      Real.cos x / Real.sin x ^ 2 =
        1 / x ^ 2 -
          ∑' k : ℕ,
            (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 2) *
              |(bernoulli (2 * (k + 1)) : ℝ)| /
              ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k) :=
  ⟨PaperLib.Real.cos_div_sin_sq_eq_neg_deriv_inv_sin hx,
    PaperLib.Real.cos_div_sin_sq_eq_inv_sq_sub_tsum_bernoulli hx⟩

/-- At `x = π / 4 ∈ (0, π)`, `cos x / sin x ^ 2` is strictly positive whereas
`deriv (fun t ↦ 1 / sin t) x` has the opposite sign, so the unnegated equality fails. -/
theorem cos_div_sin_sq_ne_deriv_inv_sin_pi_div_four :
    Real.pi / 4 ∈ Set.Ioo 0 Real.pi ∧
      Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) ^ 2 ≠
        deriv (fun t : ℝ ↦ 1 / Real.sin t) (Real.pi / 4) := by
  have hmem : Real.pi / 4 ∈ Set.Ioo 0 Real.pi :=
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨hmem, fun heq ↦ ?_⟩
  have hneg := PaperLib.Real.cos_div_sin_sq_eq_neg_deriv_inv_sin hmem
  have hcos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_mem_Ioo hmem
  have hpos : 0 < Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) ^ 2 :=
    div_pos hcos (sq_pos_of_pos hsin)
  linarith

/-! ### Monotonicity Lemmas and Auxiliary Functions -/

/-- **Monotone l'Hôpital rule (nondecreasing)**: if `f` and `g` are continuous on `[m, n]` and
differentiable on `(m, n)` with `deriv g x ≠ 0` on `(m, n)`, and if `x ↦ deriv f x / deriv g x`
is nondecreasing on `(m, n)`, then both endpoint chord quotients `(f x - f m) / (g x - g m)` and
`(f x - f n) / (g x - g n)` are nondecreasing on `(m, n)`. -/
theorem lhopital_monotoneOn {f g : ℝ → ℝ} {m n : ℝ}
    (hfc : ContinuousOn f (Set.Icc m n)) (hgc : ContinuousOn g (Set.Icc m n))
    (hfd : DifferentiableOn ℝ f (Set.Ioo m n)) (hgd : DifferentiableOn ℝ g (Set.Ioo m n))
    (hg' : ∀ x ∈ Set.Ioo m n, deriv g x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo m n)) :
    MonotoneOn (fun x ↦ (f x - f m) / (g x - g m)) (Set.Ioo m n) ∧
      MonotoneOn (fun x ↦ (f x - f n) / (g x - g n)) (Set.Ioo m n) :=
  ⟨PaperLib.Real.monotoneOn_div_sub_left_of_deriv_div hfc hgc hfd hgd hg' hmono,
    PaperLib.Real.monotoneOn_div_sub_right_of_deriv_div hfc hgc hfd hgd hg' hmono⟩

/-- **Monotone l'Hôpital rule (nonincreasing)**: if `f` and `g` are continuous on `[m, n]` and
differentiable on `(m, n)` with `deriv g x ≠ 0` on `(m, n)`, and if `x ↦ deriv f x / deriv g x`
is nonincreasing on `(m, n)`, then both endpoint chord quotients `(f x - f m) / (g x - g m)` and
`(f x - f n) / (g x - g n)` are nonincreasing on `(m, n)`. -/
theorem lhopital_antitoneOn {f g : ℝ → ℝ} {m n : ℝ}
    (hfc : ContinuousOn f (Set.Icc m n)) (hgc : ContinuousOn g (Set.Icc m n))
    (hfd : DifferentiableOn ℝ f (Set.Ioo m n)) (hgd : DifferentiableOn ℝ g (Set.Ioo m n))
    (hg' : ∀ x ∈ Set.Ioo m n, deriv g x ≠ 0)
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo m n)) :
    AntitoneOn (fun x ↦ (f x - f m) / (g x - g m)) (Set.Ioo m n) ∧
      AntitoneOn (fun x ↦ (f x - f n) / (g x - g n)) (Set.Ioo m n) :=
  ⟨PaperLib.Real.antitoneOn_div_sub_left_of_deriv_div hfc hgc hfd hgd hg' hanti,
    PaperLib.Real.antitoneOn_div_sub_right_of_deriv_div hfc hgc hfd hgd hg' hanti⟩

/-- **Monotone l'Hôpital rule (strictly increasing)**: if `f` and `g` are continuous on `[m, n]`
and differentiable on `(m, n)` with `deriv g x ≠ 0` on `(m, n)`, and if `x ↦ deriv f x / deriv g x`
is strictly increasing on `(m, n)`, then both endpoint chord quotients `(f x - f m) / (g x - g m)`
and `(f x - f n) / (g x - g n)` are strictly increasing on `(m, n)`. -/
theorem lhopital_strictMonoOn {f g : ℝ → ℝ} {m n : ℝ}
    (hfc : ContinuousOn f (Set.Icc m n)) (hgc : ContinuousOn g (Set.Icc m n))
    (hfd : DifferentiableOn ℝ f (Set.Ioo m n)) (hgd : DifferentiableOn ℝ g (Set.Ioo m n))
    (hg' : ∀ x ∈ Set.Ioo m n, deriv g x ≠ 0)
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo m n)) :
    StrictMonoOn (fun x ↦ (f x - f m) / (g x - g m)) (Set.Ioo m n) ∧
      StrictMonoOn (fun x ↦ (f x - f n) / (g x - g n)) (Set.Ioo m n) :=
  ⟨PaperLib.Real.strictMonoOn_div_sub_left_of_deriv_div hfc hgc hfd hgd hg' hmono,
    PaperLib.Real.strictMonoOn_div_sub_right_of_deriv_div hfc hgc hfd hgd hg' hmono⟩

/-- **Monotone l'Hôpital rule (strictly decreasing)**: if `f` and `g` are continuous on `[m, n]`
and differentiable on `(m, n)` with `deriv g x ≠ 0` on `(m, n)`, and if `x ↦ deriv f x / deriv g x`
is strictly decreasing on `(m, n)`, then both endpoint chord quotients `(f x - f m) / (g x - g m)`
and `(f x - f n) / (g x - g n)` are strictly decreasing on `(m, n)`. -/
theorem lhopital_strictAntiOn {f g : ℝ → ℝ} {m n : ℝ}
    (hfc : ContinuousOn f (Set.Icc m n)) (hgc : ContinuousOn g (Set.Icc m n))
    (hfd : DifferentiableOn ℝ f (Set.Ioo m n)) (hgd : DifferentiableOn ℝ g (Set.Ioo m n))
    (hg' : ∀ x ∈ Set.Ioo m n, deriv g x ≠ 0)
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo m n)) :
    StrictAntiOn (fun x ↦ (f x - f m) / (g x - g m)) (Set.Ioo m n) ∧
      StrictAntiOn (fun x ↦ (f x - f n) / (g x - g n)) (Set.Ioo m n) :=
  ⟨PaperLib.Real.strictAntiOn_div_sub_left_of_deriv_div hfc hgc hfd hgd hg' hanti,
    PaperLib.Real.strictAntiOn_div_sub_right_of_deriv_div hfc hgc hfd hgd hg' hanti⟩

/-- Auxiliary trigonometric quotient `P(x) = x ^ 2 * sin x / (sin x - x * cos x)`. -/
noncomputable def auxP (x : ℝ) : ℝ :=
  x ^ 2 * Real.sin x / (Real.sin x - x * Real.cos x)

/-- Definitional unfolding of `auxP`. -/
theorem auxP_def (x : ℝ) : auxP x = x ^ 2 * Real.sin x / (Real.sin x - x * Real.cos x) := rfl

/-- Strict positivity of `auxP` on `(0, π / 2)`. -/
theorem auxP_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < auxP x := by
  rw [auxP_def]
  have hsin : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  exact div_pos (mul_pos (sq_pos_of_pos hx.1) hsin) (psi1_pos hx)

private lemma strictMonoOn_tanc_Ioo : StrictMonoOn Real.tanc (Set.Ioo 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2))
    (fun z hz ↦ (Real.continuousAt_tanc
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩).ne').continuousWithinAt)
    fun z hz ↦ ?_
  rw [interior_Ioo] at hz
  exact Real.deriv_tanc_pos_of_pos hz.1
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩).ne'

/-- `auxP` is strictly decreasing on `(0, π / 2)`. -/
theorem strictAntiOn_auxP : StrictAntiOn auxP (Set.Ioo 0 (Real.pi / 2)) := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 * Real.sin x
  have hg_deriv : ∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt g (2 * x * Real.sin x + x ^ 2 * Real.cos x) x := fun x _ ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by push_cast; ring)
    exact (hpow.mul (Real.hasDerivAt_sin x)).congr_deriv (by ring)
  have hpsi_deriv : ∀ x ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt psi1 (x * Real.sin x) x :=
    fun x _ ↦ by
      unfold psi1
      exact ((Real.hasDerivAt_sin x).sub
        ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv (by ring)
  have hg'_pos : ∀ x ∈ Set.Ioo 0 (Real.pi / 2), 0 < deriv g x := fun x hx ↦ by
    rw [(hg_deriv x hx).deriv]
    have hsin : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hcos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    positivity [hx.1]
  have hinv_mono : StrictMonoOn (fun x ↦ psi1 x / g x) (Set.Ioo 0 (Real.pi / 2)) := by
    refine PaperLib.Real.strictMonoOn_div_of_deriv_div
      (by unfold psi1; fun_prop) (by dsimp only [g]; fun_prop)
      (fun x hx ↦ (hpsi_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hg'_pos x hx).ne') psi1_zero (by simp [g]) ?_
    intro x hx y hy hxy
    dsimp only
    have hrew : ∀ z ∈ Set.Ioo 0 (Real.pi / 2),
        deriv psi1 z / deriv g z = 1 / (2 + 1 / Real.tanc z) := fun z hz ↦ by
      rw [(hpsi_deriv z hz).deriv, (hg_deriv z hz).deriv, Real.tanc_of_ne_zero hz.1.ne',
        Real.tan_eq_sin_div_cos]
      have hz_ne : z ≠ 0 := hz.1.ne'
      have hsin : 0 < Real.sin z :=
        Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])
      have hcos : 0 < Real.cos z :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩
      have hd1 : 2 * z * Real.sin z + z ^ 2 * Real.cos z ≠ 0 := by positivity [hz.1]
      have hd2 : 2 + 1 / (Real.sin z / Real.cos z / z) ≠ 0 := by positivity [hz.1]
      field_simp [hz_ne, hsin.ne', hcos.ne', hd1, hd2]
    rw [hrew x hx, hrew y hy]
    have htx : 0 < Real.tanc x :=
      Real.tanc_pos_of_abs_lt_pi_div_two (by rw [abs_of_pos hx.1]; exact hx.2)
    have hty : 0 < Real.tanc y :=
      Real.tanc_pos_of_abs_lt_pi_div_two (by rw [abs_of_pos hy.1]; exact hy.2)
    have ht_lt : Real.tanc x < Real.tanc y := strictMonoOn_tanc_Ioo hx hy hxy
    have hinv_lt : 1 / Real.tanc y < 1 / Real.tanc x := one_div_lt_one_div_of_lt htx ht_lt
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  intro x hx y hy hxy
  have hgx : 0 < g x :=
    mul_pos (sq_pos_of_pos hx.1)
      (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos]))
  have hpos_x : 0 < psi1 x / g x := div_pos (psi1_pos hx) hgx
  have hlt := hinv_mono hx hy hxy
  have hinv_anti := inv_strictAnti₀ hpos_x hlt
  simpa only [inv_div, psi1_def, g, auxP_def] using hinv_anti

/-- **Biernacki–Krzyż power series ratio theorem (strictly increasing)**: if `0 < T`, the power
series `∑ a_n x^n` and `∑ b_n x^n` converge for all `|x| < T` with `0 < b_n` for all `n`, and
`n ↦ a_n / b_n` is strictly increasing, then `x ↦ (∑' n, a_n x^n) / (∑' n, b_n x^n)` is strictly
increasing on `(0, T)`. -/
theorem powerSeries_ratio_strictMonoOn {a b : ℕ → ℝ} {T : ℝ} (hT : 0 < T)
    (hA : ∀ x : ℝ, |x| < T →
      ∃ S : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * x ^ n) atTop (𝓝 S))
    (hB : ∀ x : ℝ, |x| < T →
      ∃ S : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * x ^ n) atTop (𝓝 S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictMono (fun n : ℕ ↦ a n / b n)) :
    StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ioo 0 T) := by
  let a' : ℕ → ℝ := fun n ↦ a n * T ^ n
  let b' : ℕ → ℝ := fun n ↦ b n * T ^ n
  have hscale : ∀ (c : ℕ → ℝ) (u : ℝ), |u| < 1 →
      (∀ x : ℝ, |x| < T →
        ∃ S : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, c n * x ^ n) atTop (𝓝 S)) →
      ∃ S : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (c n * T ^ n) * u ^ n) atTop (𝓝 S) := by
    intro c u hu hconv
    have huT : |u * T| < T := by
      rw [abs_mul, abs_of_pos hT]
      exact mul_lt_of_lt_one_left hT hu
    obtain ⟨S, hS⟩ := hconv (u * T) huT
    refine ⟨S, hS.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_⟩
    rw [mul_pow]
    ring
  have hb'_pos : ∀ n : ℕ, 0 < b' n := fun n ↦ mul_pos (hb_pos n) (pow_pos hT n)
  have hc' : StrictMono (fun n : ℕ ↦ a' n / b' n) := by
    have heq : (fun n : ℕ ↦ a' n / b' n) = fun n : ℕ ↦ a n / b n := by
      ext n
      exact mul_div_mul_right (a n) (b n) (pow_pos hT n).ne'
    rwa [heq]
  have hunit := PaperLib.Real.strictMonoOn_tsum_pow_div_of_tendsto_sum_range (T := 1)
    (fun u hu ↦ hscale a u hu hA) (fun u hu ↦ hscale b u hu hB) hb'_pos hc'
  intro x hx y hy hxy
  have hrew : ∀ z : ℝ,
      (∑' n : ℕ, a' n * (z / T) ^ n) / (∑' n : ℕ, b' n * (z / T) ^ n) =
        (∑' n : ℕ, a n * z ^ n) / (∑' n : ℕ, b n * z ^ n) := fun z ↦ by
    have hterm : ∀ c : ℕ → ℝ,
        (fun n : ℕ ↦ (c n * T ^ n) * (z / T) ^ n) = fun n : ℕ ↦ c n * z ^ n := fun c ↦ by
      ext n
      rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hT n).ne']
    simp only [a', b', hterm]
  have hlt := hunit
    ⟨div_pos hx.1 hT, (div_lt_one hT).mpr hx.2⟩
    ⟨div_pos hy.1 hT, (div_lt_one hT).mpr hy.2⟩
    (div_lt_div_of_pos_right hxy hT)
  dsimp only at hlt ⊢
  rwa [hrew x, hrew y] at hlt

/-- **Biernacki–Krzyż power series ratio theorem (strictly decreasing)**: if `0 < T`, the power
series `∑ a_n x^n` and `∑ b_n x^n` converge for all `|x| < T` with `0 < b_n` for all `n`, and
`n ↦ a_n / b_n` is strictly decreasing, then `x ↦ (∑' n, a_n x^n) / (∑' n, b_n x^n)` is strictly
decreasing on `(0, T)`. -/
theorem powerSeries_ratio_strictAntiOn {a b : ℕ → ℝ} {T : ℝ} (hT : 0 < T)
    (hA : ∀ x : ℝ, |x| < T →
      ∃ S : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * x ^ n) atTop (𝓝 S))
    (hB : ∀ x : ℝ, |x| < T →
      ∃ S : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, b n * x ^ n) atTop (𝓝 S))
    (hb_pos : ∀ n : ℕ, 0 < b n) (hc : StrictAnti (fun n : ℕ ↦ a n / b n)) :
    StrictAntiOn (fun x : ℝ ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ioo 0 T) := by
  have hneg : StrictMonoOn (fun x : ℝ ↦ (∑' n : ℕ, -a n * x ^ n) / (∑' n : ℕ, b n * x ^ n))
      (Set.Ioo 0 T) :=
    powerSeries_ratio_strictMonoOn hT
      (fun x hx ↦ by
        obtain ⟨S, hS⟩ := hA x hx
        refine ⟨-S, ?_⟩
        simpa only [neg_mul, Finset.sum_neg_distrib] using hS.neg)
      hB hb_pos (by simpa only [neg_div] using hc.neg)
  intro x hx y hy hxy
  have hlt := hneg hx hy hxy
  simp only [neg_mul, tsum_neg, neg_div, neg_lt_neg_iff] at hlt
  exact hlt

/-- Qi's sharp double inequality for the ratio `|B_{2k+2}| / |B_{2k}|` of neighbouring even
Bernoulli numbers for `k ≥ 1`. -/
theorem bernoulli_even_ratio_bounds {k : ℕ} (hk : 1 ≤ k) :
    ((2 : ℝ) ^ (2 * k - 1) - 1) / ((2 : ℝ) ^ (2 * k + 1) - 1) *
        ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / Real.pi ^ 2) <
      |(bernoulli (2 * k + 2) : ℝ)| / |(bernoulli (2 * k) : ℝ)| ∧
    |(bernoulli (2 * k + 2) : ℝ)| / |(bernoulli (2 * k) : ℝ)| <
      ((2 : ℝ) ^ (2 * k) - 1) / ((2 : ℝ) ^ (2 * k + 2) - 1) *
        ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / Real.pi ^ 2) :=
  PaperLib.Real.abs_bernoulli_even_ratio_bounds hk

/-- Auxiliary function `Q(x) = (3 * sin x - 2 * x - x * cos x) / x ^ 5`. -/
noncomputable def auxQ (x : ℝ) : ℝ :=
  (3 * Real.sin x - 2 * x - x * Real.cos x) / x ^ 5

/-- Definitional unfolding of `auxQ`. -/
theorem auxQ_def (x : ℝ) : auxQ x = (3 * Real.sin x - 2 * x - x * Real.cos x) / x ^ 5 := rfl

/-- Strict negativity of `auxQ` on `(0, π / 2)`. -/
theorem auxQ_neg {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : auxQ x < 0 := by
  rw [auxQ_def]
  have hch := (div_lt_div_iff₀ hx.1 (by norm_num)).mp (cusa_huygens_Ioo hx)
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos hx.1 5)

/-- `auxQ` is strictly increasing on `(0, π / 2)`. -/
theorem strictMonoOn_auxQ : StrictMonoOn auxQ (Set.Ioo 0 (Real.pi / 2)) := by
  let q₃ : ℝ → ℝ := fun x ↦ x * Real.cos x - Real.sin x
  let h₃ : ℝ → ℝ := fun x ↦ 20 * x ^ 3
  let q₂ : ℝ → ℝ := fun x ↦ x * Real.sin x + 2 * Real.cos x - 2
  let h₂ : ℝ → ℝ := fun x ↦ 5 * x ^ 4
  let q₁ : ℝ → ℝ := fun x ↦ 3 * Real.sin x - 2 * x - x * Real.cos x
  let h₁ : ℝ → ℝ := fun x ↦ x ^ 5
  have hd_q₃ : ∀ x : ℝ, HasDerivAt q₃ (-x * Real.sin x) x := fun x ↦
    (((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).sub (Real.hasDerivAt_sin x)).congr_deriv
      (by ring)
  have hd_h₃ : ∀ x : ℝ, HasDerivAt h₃ (60 * x ^ 2) x := fun x ↦
    ((hasDerivAt_pow 3 x).const_mul 20).congr_deriv (by push_cast; ring)
  have hd_q₂ : ∀ x : ℝ, HasDerivAt q₂ (q₃ x) x := fun x ↦
    ((((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)).add
      ((Real.hasDerivAt_cos x).const_mul 2)).sub (hasDerivAt_const x 2)).congr_deriv
      (by simp only [q₃]; ring)
  have hd_h₂ : ∀ x : ℝ, HasDerivAt h₂ (h₃ x) x := fun x ↦
    ((hasDerivAt_pow 4 x).const_mul 5).congr_deriv (by simp only [h₃]; push_cast; ring)
  have hd_q₁ : ∀ x : ℝ, HasDerivAt q₁ (q₂ x) x := fun x ↦
    ((((Real.hasDerivAt_sin x).const_mul 3).sub ((hasDerivAt_id' x).const_mul 2)).sub
      ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv
      (by simp only [q₂]; ring)
  have hd_h₁ : ∀ x : ℝ, HasDerivAt h₁ (h₂ x) x := fun x ↦
    (hasDerivAt_pow 5 x).congr_deriv (by simp only [h₂]; push_cast; ring)
  have hm₃ : StrictMonoOn (fun x ↦ q₃ x / h₃ x) (Set.Ioo 0 (Real.pi / 2)) := by
    refine PaperLib.Real.strictMonoOn_div_of_deriv_div
      (by dsimp only [q₃]; fun_prop) (by dsimp only [h₃]; fun_prop)
      (fun x _ ↦ (hd_q₃ x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ (hd_h₃ x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hd_h₃ x).deriv]; positivity [hx.1])
      (by simp [q₃]) (by simp [h₃]) ?_
    intro x hx y hy hxy
    dsimp only
    have hrew : ∀ z : ℝ, z ≠ 0 → deriv q₃ z / deriv h₃ z = -(1 / 60) * Real.sinc z :=
      fun z hz ↦ by
        rw [(hd_q₃ z).deriv, (hd_h₃ z).deriv, Real.sinc_of_ne_zero hz]
        field_simp [hz]
    rw [hrew x hx.1.ne', hrew y hy.1.ne']
    have hsinc_lt : Real.sinc y < Real.sinc x :=
      Real.strictAntiOn_sinc_Icc ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩
        ⟨hy.1.le, by linarith [hy.2, Real.pi_pos]⟩ hxy
    linarith
  have hm₂ : StrictMonoOn (fun x ↦ q₂ x / h₂ x) (Set.Ioo 0 (Real.pi / 2)) := by
    refine PaperLib.Real.strictMonoOn_div_of_deriv_div
      (by dsimp only [q₂]; fun_prop) (by dsimp only [h₂]; fun_prop)
      (fun x _ ↦ (hd_q₂ x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ (hd_h₂ x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hd_h₂ x).deriv]; dsimp only [h₃]; positivity [hx.1])
      (by simp [q₂]) (by simp [h₂]) ?_
    intro x hx y hy hxy
    dsimp only
    rw [(hd_q₂ x).deriv, (hd_h₂ x).deriv, (hd_q₂ y).deriv, (hd_h₂ y).deriv]
    exact hm₃ hx hy hxy
  refine PaperLib.Real.strictMonoOn_div_of_deriv_div
    (by fun_prop) (by fun_prop)
    (fun x _ ↦ (hd_q₁ x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ (hd_h₁ x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hd_h₁ x).deriv]; dsimp only [h₂]; positivity [hx.1])
    (by simp) (by simp) ?_
  intro x hx y hy hxy
  dsimp only
  rw [(hd_q₁ x).deriv, (hd_h₁ x).deriv, (hd_q₁ y).deriv, (hd_h₁ y).deriv]
  exact hm₂ hx hy hxy

/-- Auxiliary function `R(x) = 1 / sin x ^ 2`. -/
noncomputable def auxR (x : ℝ) : ℝ :=
  1 / Real.sin x ^ 2

/-- Definitional unfolding of `auxR`. -/
theorem auxR_def (x : ℝ) : auxR x = 1 / Real.sin x ^ 2 := rfl

/-- Strict positivity of `auxR` on `(0, π)`. -/
theorem auxR_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : 0 < auxR x := by
  rw [auxR_def]
  exact div_pos one_pos (sq_pos_of_pos (Real.sin_pos_of_mem_Ioo hx))

/-- `auxR` is strictly decreasing on `(0, π / 2)`. -/
theorem strictAntiOn_auxR : StrictAntiOn auxR (Set.Ioo 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have hsin_x : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hsin_lt : Real.sin x < Real.sin y :=
    Real.strictMonoOn_sin ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
      ⟨by linarith [hy.1, Real.pi_pos], hy.2.le⟩ hxy
  have hsq_lt : Real.sin x ^ 2 < Real.sin y ^ 2 :=
    pow_lt_pow_left₀ hsin_lt hsin_x.le two_ne_zero
  rw [auxR_def, auxR_def]
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hsin_x) hsq_lt

/-- Auxiliary trigonometric quotient `T(x) = x ^ 2 * sin x / (x - sin x)`. -/
noncomputable def auxT (x : ℝ) : ℝ :=
  x ^ 2 * Real.sin x / (x - Real.sin x)

/-- Definitional unfolding of `auxT`. -/
theorem auxT_def (x : ℝ) : auxT x = x ^ 2 * Real.sin x / (x - Real.sin x) := rfl

/-- Strict positivity of `auxT` on `(0, π)`. -/
theorem auxT_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : 0 < auxT x := by
  rw [auxT_def]
  exact div_pos (mul_pos (sq_pos_of_pos hx.1) (Real.sin_pos_of_mem_Ioo hx))
    (sub_pos.mpr (Real.sin_lt hx.1))

/-- `auxT` is strictly decreasing on `(0, π)`. -/
theorem strictAntiOn_auxT : StrictAntiOn auxT (Set.Ioo 0 Real.pi) :=
  PaperLib.Real.strictAntiOn_sq_mul_sin_div_sub_sin

end Papers.arxiv_2009_01688
