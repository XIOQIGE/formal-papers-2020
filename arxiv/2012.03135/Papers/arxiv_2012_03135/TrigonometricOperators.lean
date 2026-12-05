module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Noumi, Ayako Sano, "An infinite
   family of higher-order difference operators that commute with Ruijsenaars operators of type
   A", arXiv:2012.03135, https://arxiv.org/abs/2012.03135, DOI:
   https://doi.org/10.1007/s11005-021-01435-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03135.WronskiRecurrence
public import PaperLib.Analysis.RuijsenaarsMacdonald.MacdonaldWronskiSeries
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Trigonometric $q$-Difference Operators, Multiplicative Bridge, and Wronski Generating Series

This module formalizes the trigonometric specialization of the Ruijsenaars and higher-order
difference operators of type $A$, their multiplicative $q$-difference algebra realization, the
additive-to-multiplicative normalization bridge, the trigonometric Wronski recurrence and
commutativity theorems, and the formal power-series generating functional equation, all proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_03135.trigExp`, `Papers.arxiv_2012_03135.trigTheta`,
  `Papers.arxiv_2012_03135.isHirotaEntire_trigTheta`,
  `Papers.arxiv_2012_03135.thetaShiftFac_trigTheta`.
* `Papers.arxiv_2012_03135.MultRegularShiftLocus`, `Papers.arxiv_2012_03135.multQShiftAct`,
  `Papers.arxiv_2012_03135.MultDiffOp`, `Papers.arxiv_2012_03135.trigRuijsenaarsOp`,
  `Papers.arxiv_2012_03135.trigRuijsenaarsSubalgebra`, `Papers.arxiv_2012_03135.trigHigherOp`.
* `Papers.arxiv_2012_03135.pullbackExpDiffOp`,
  `Papers.arxiv_2012_03135.ruijsenaarsOp_trigTheta_eq`,
  `Papers.arxiv_2012_03135.higherRuijsenaarsOp_trigTheta_eq`,
  `Papers.arxiv_2012_03135.trig_wronski_recurrence`,
  `Papers.arxiv_2012_03135.trigHigherOp_mem_trigRuijsenaarsSubalgebra`.
* `Papers.arxiv_2012_03135.trigRuijsenaarsGenSeries`,
  `Papers.arxiv_2012_03135.trigHigherGenSeries`, `Papers.arxiv_2012_03135.rescalePowerSeries`,
  `Papers.arxiv_2012_03135.trigGenSeries_qdiff_iff_wronski`,
  `Papers.arxiv_2012_03135.trigGenSeries_qdiff_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.03135`, Section 5):
lines 973--1025 (equations (5.1)--(5.5), ), lines 1042--1050 (equation (5.7)),
and lines 1099--1123 (equations (5.16) and (5.18)).

## Formalization Notes

* Line 983 (`arXiv:2012.03135`, eq. (5.1)): prints $z^{-1/2}$ instead of $z^{-k/2} = e(-kx/2)$
  (`not_thetaShiftFac_trigTheta_literal_half`, `not_thetaShiftFac_trigTheta_literal_half_two`).
* Line 1000 (`arXiv:2012.03135`, eq. (5.2) left): prints $t^{-r(n-r)/2}$ instead of
  $t^{-r(n-1)/2}$ (`not_ruijsenaarsOp_trigTheta_literal_exponent`).
* Line 1002 (`arXiv:2012.03135`, eq. (5.2) right): prints $q^{-l/2} t^{-ln/2}$ instead of
  $q^{+l/2} t^{-ln/2}$ (`not_higherRuijsenaarsOp_trigTheta_literal_exponent`).
* Line 1018 (`arXiv:2012.03135`, eq. (5.4)): prints $T_{q, x}^\mu$ instead of $T_{q, z}^\mu$.
* Line 1046 (`arXiv:2012.03135`, eq. (5.7) RHS): omits $(-u)^{|I|}$ in the subset sum, restored
  in `trigRuijsenaarsGenSeries_eq_sum_powerset` and refuted in
  `not_trigRuijsenaarsGenSeries_eq_sum_powerset_unweighted`.
-/

public section

namespace Papers.arxiv_2012_03135

open Finset RuijsenaarsMacdonald
open scoped BigOperators

/-! ### 1. Trigonometric Hirota function and $q$-shifted factorial identity -/

/-- The normalized complex exponential $e(u) = \exp(2\pi i u)$. -/
noncomputable def trigExp (u : ℂ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * u)

/-- Unapplied definitional formula for `trigExp`. -/
theorem trigExp_def (u : ℂ) : trigExp u = Complex.exp (2 * ↑Real.pi * Complex.I * u) := by rfl

/-- At `0`, `trigExp 0 = 1`. -/
@[simp, grind =] theorem trigExp_zero : trigExp 0 = 1 := by simp [trigExp_def]

/-- Multiplicativity $e(u + v) = e(u) e(v)$ of `trigExp`. -/
theorem trigExp_add (u v : ℂ) : trigExp (u + v) = trigExp u * trigExp v := by
  rw [trigExp_def, trigExp_def, trigExp_def, mul_add, Complex.exp_add]

/-- Subtraction law $e(u - v) = e(u) / e(v)$ of `trigExp`. -/
theorem trigExp_sub (u v : ℂ) : trigExp (u - v) = trigExp u / trigExp v := by
  rw [trigExp_def, trigExp_def, trigExp_def, mul_sub, Complex.exp_sub]

/-- Negation law $e(-u) = e(u)^{-1}$ of `trigExp`. -/
theorem trigExp_neg (u : ℂ) : trigExp (-u) = (trigExp u)⁻¹ := by
  rw [trigExp_def, trigExp_def, mul_neg, Complex.exp_neg]

/-- Natural-multiple law $e(k u) = e(u)^k$ for `trigExp`. -/
theorem trigExp_natMul (k : ℕ) (u : ℂ) : trigExp ((k : ℂ) * u) = trigExp u ^ k := by
  rw [trigExp_def, trigExp_def, ← Complex.exp_nat_mul]; congr 1; ring

/-- Integer-multiple law $e(k u) = e(u)^k$ for `trigExp`. -/
theorem trigExp_intMul (k : ℤ) (u : ℂ) : trigExp ((k : ℂ) * u) = trigExp u ^ k := by
  rw [trigExp_def, trigExp_def, ← Complex.exp_int_mul]; congr 1; ring

/-- `trigExp u` never vanishes on $\mathbb{C}$. -/
@[simp] theorem trigExp_ne_zero (u : ℂ) : trigExp u ≠ 0 := Complex.exp_ne_zero _

/-- Right-inverse of `trigExp` on $\mathbb{C}^\times$ via the principal complex logarithm. -/
theorem trigExp_log_div (w : ℂ) (hw : w ≠ 0) :
    trigExp (Complex.log w / (2 * ↑Real.pi * Complex.I)) = w := by
  have hc : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [trigExp_def, mul_div_cancel₀ _ hc, Complex.exp_log hw]

/-- Norm formula $\|e(u)\| = \exp(-2\pi\,\mathrm{Im}(u))$. -/
theorem norm_trigExp (u : ℂ) : ‖trigExp u‖ = Real.exp (-2 * Real.pi * u.im) := by
  rw [trigExp_def, Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

/-- Open unit-disc characterization $\|e(\delta)\| < 1 \iff 0 < \mathrm{Im}(\delta)$. -/
@[simp, grind =] theorem norm_trigExp_lt_one_iff (δ : ℂ) : ‖trigExp δ‖ < 1 ↔ 0 < δ.im := by
  rw [norm_trigExp, Real.exp_lt_one_iff]; constructor <;> intro h <;> nlinarith [Real.pi_pos]

private lemma trigExp_sum {α : Type*} (s : Finset α) (g : α → ℂ) :
    trigExp (∑ a ∈ s, g a) = ∏ a ∈ s, trigExp (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, trigExp_add, ih]

private lemma trigExp_of_sin_ne_zero {r : ℝ} (hsin : Real.sin (2 * Real.pi * r) ≠ 0) :
    trigExp (r : ℂ) ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [trigExp_def, show 2 * ↑Real.pi * Complex.I * (r : ℂ) = ↑(2 * Real.pi * r) * Complex.I by
    push_cast; ring, Complex.exp_mul_I] at him
  simp only [Complex.one_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
    Complex.sin_ofReal_re, Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero,
    add_zero, zero_add] at him
  exact hsin him

/-- The trigonometric Hirota function $[x] = e(x/2) - e(-x/2)$. -/
noncomputable def trigTheta (x : ℂ) : ℂ := trigExp (x / 2) - trigExp (-x / 2)

/-- Unapplied definitional formula for `trigTheta`. -/
theorem trigTheta_def (x : ℂ) : trigTheta x = trigExp (x / 2) - trigExp (-x / 2) := by rfl

/-- At `0`, `trigTheta 0 = 0`. -/
@[simp, grind =] theorem trigTheta_zero : trigTheta 0 = 0 := by simp [trigTheta_def]

/-- Oddness $[-x] = -[x]$ of `trigTheta`. -/
theorem trigTheta_neg (x : ℂ) : trigTheta (-x) = -trigTheta x := by
  rw [trigTheta_def, trigTheta_def, neg_div, neg_neg]; ring

/-- Trigonometric sine representation $[x] = 2i \sin(\pi x)$. -/
theorem trigTheta_eq_mul_sin (x : ℂ) :
    trigTheta x = (2 * Complex.I) * Complex.sin (↑Real.pi * x) := by
  rw [trigTheta_def, trigExp_def, trigExp_def, Complex.sin,
    show 2 * ↑Real.pi * Complex.I * (x / 2) = ↑Real.pi * x * Complex.I by ring,
    show 2 * ↑Real.pi * Complex.I * (-x / 2) = -(↑Real.pi * x * Complex.I) by ring]
  ring_nf; rw [Complex.I_sq]; ring

/-- `trigTheta` is an entire Hirota function (`Complex.IsHirotaEntire`). -/
theorem isHirotaEntire_trigTheta : Complex.IsHirotaEntire trigTheta := by
  have hC : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hb : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  convert Complex.isHirotaEntire_sin.const_mul_exp_sq_comp_mul hC 0 hb using 1
  ext x; simp [trigTheta_eq_mul_sin]

/-- Multiplicative factorization $[x] = -e(-x/2)(1 - e(x))$. -/
theorem trigTheta_eq_neg_half_mul (x : ℂ) : trigTheta x = -trigExp (-x / 2) * (1 - trigExp x) := by
  have h : trigExp (-x / 2) * trigExp x = trigExp (x / 2) := by
    rw [← trigExp_add]; congr 1; ring
  rw [trigTheta_def]; linear_combination -h

/-- Difference factorization $[u - v] = e(-(u + v)/2)(e(u) - e(v))$. -/
theorem trigTheta_sub (u v : ℂ) :
    trigTheta (u - v) = trigExp (-(u + v) / 2) * (trigExp u - trigExp v) := by
  rw [trigTheta_def, mul_sub, ← trigExp_add, ← trigExp_add]; congr 1 <;> (congr 1; ring)

/-- Nonvanishing characterization $[x] \ne 0 \iff e(x) \ne 1$. -/
@[simp, grind =] theorem trigTheta_ne_zero_iff (x : ℂ) : trigTheta x ≠ 0 ↔ trigExp x ≠ 1 := by
  rw [trigTheta_eq_neg_half_mul, mul_ne_zero_iff, neg_ne_zero, sub_ne_zero]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨trigExp_ne_zero _, h.symm⟩⟩

/-- Trigonometric $\delta$-shifted factorial identity in terms of $q$-Pochhammer symbols:
$[x]_k = (-1)^k e(-\binom{k}{2}\delta/2) e(-kx/2) (e(x); e(\delta))_k$. -/
theorem thetaShiftFac_trigTheta (x δ : ℂ) (k : ℕ) :
    thetaShiftFac trigTheta x δ k =
      (-1 : ℂ) ^ k * trigExp (-((k.choose 2 : ℕ) : ℂ) * δ / 2) *
        trigExp (-(k : ℂ) * x / 2) * TauCeti.qPochhammer (trigExp x) (trigExp δ) k := by
  induction k with
  | zero => simp [thetaShiftFac_zero, TauCeti.qPochhammer_zero]
  | succ k ih =>
    rw [thetaShiftFac_succ, ih, trigTheta_eq_neg_half_mul, TauCeti.qPochhammer_succ]
    have hchoose : ((k + 1).choose 2 : ℂ) = (k.choose 2 : ℂ) + (k : ℂ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_comm]
    have hexp_δ :
        trigExp (-((k.choose 2 : ℕ) : ℂ) * δ / 2) * trigExp (-(k : ℂ) * x / 2) *
          trigExp (-(x + (k : ℂ) * δ) / 2) =
        trigExp (-(((k + 1).choose 2 : ℕ) : ℂ) * δ / 2) * trigExp (-((k + 1 : ℕ) : ℂ) * x / 2) := by
      rw [← trigExp_add, ← trigExp_add, ← trigExp_add, hchoose]; congr 1; push_cast; ring
    rw [trigExp_add, trigExp_natMul, pow_succ]
    linear_combination (-1 : ℂ) ^ k * (-1) * TauCeti.qPochhammer (trigExp x) (trigExp δ) k *
      (1 - trigExp x * trigExp δ ^ k) * hexp_δ

/-- Counterexample to the literal $z^{-1/2}$ exponent in the $\delta$-shifted factorial formula
at $x = 1/3$, $\delta = i$ ($\mathrm{Im}(\delta) > 0$), and $k = 0$. -/
theorem not_thetaShiftFac_trigTheta_literal_half :
    thetaShiftFac trigTheta (1 / 3) Complex.I 0 ≠
      (-1 : ℂ) ^ 0 * trigExp (-((Nat.choose 0 2 : ℕ) : ℂ) * Complex.I / 2) *
        trigExp (-(1 / 3 : ℂ) / 2) *
        TauCeti.qPochhammer (trigExp (1 / 3)) (trigExp Complex.I) 0 := by
  rw [thetaShiftFac_zero, pow_zero, Nat.choose_zero_succ, Nat.cast_zero, neg_zero, zero_mul,
    zero_div, trigExp_zero, one_mul, one_mul, TauCeti.qPochhammer_zero, mul_one,
    show (-(1 / 3 : ℂ) / 2) = ((-1 / 6 : ℝ) : ℂ) by push_cast; ring]
  refine Ne.symm (trigExp_of_sin_ne_zero ?_)
  rw [show 2 * Real.pi * (-1 / 6) = -(Real.pi / 3) by ring, Real.sin_neg, neg_ne_zero,
    Real.sin_pi_div_three]; positivity

/-- Counterexample at positive order $k = 2$, $x = 1/4$, $\delta = i$ ($\mathrm{Im}(\delta) > 0$)
showing that replacing $z^{-k/2}$ by $z^{-1/2}$ also fails for positive $k \ne 1$. -/
theorem not_thetaShiftFac_trigTheta_literal_half_two :
    thetaShiftFac trigTheta (1 / 4) Complex.I 2 ≠
      (-1 : ℂ) ^ 2 * trigExp (-((Nat.choose 2 2 : ℕ) : ℂ) * Complex.I / 2) *
        trigExp (-(1 / 4 : ℂ) / 2) *
        TauCeti.qPochhammer (trigExp (1 / 4)) (trigExp Complex.I) 2 := by
  rw [thetaShiftFac_trigTheta]; intro h
  have hz_ne1 : trigExp (1 / 4) ≠ 1 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring]
    exact trigExp_of_sin_ne_zero
      (by rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num)
  have hpoch_ne : TauCeti.qPochhammer (trigExp (1 / 4)) (trigExp Complex.I) 2 ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]; intro m hm; interval_cases m
    · simpa using hz_ne1
    · intro h1
      have hn : ‖trigExp (1 / 4) * trigExp Complex.I ^ 1‖ < 1 := by
        rw [pow_one, norm_mul, norm_trigExp (1 / 4), show ((1 / 4 : ℂ)).im = 0 by norm_num]; simp
      exact lt_irrefl _ (h1 ▸ norm_one (α := ℂ) ▸ hn)
  have hfac_ne : (-1 : ℂ) ^ 2 * trigExp (-((Nat.choose 2 2 : ℕ) : ℂ) * Complex.I / 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by norm_num)) (trigExp_ne_zero _)
  have hexp_eq : trigExp (-(2 : ℂ) * (1 / 4) / 2) = trigExp (-(1 / 4 : ℂ) / 2) :=
    mul_left_cancel₀ hfac_ne (mul_right_cancel₀ hpoch_ne (by simpa [mul_assoc] using h))
  have hdiv : trigExp (((1 / 8 : ℝ) : ℂ)) = 1 := by
    rw [show (((1 / 8 : ℝ) : ℂ)) = -(1 / 4 : ℂ) / 2 - (-(2 : ℂ) * (1 / 4) / 2) by push_cast; ring,
      trigExp_sub, hexp_eq, div_self (trigExp_ne_zero _)]
  refine trigExp_of_sin_ne_zero ?_ hdiv
  rw [show 2 * Real.pi * (1 / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four]; positivity

/-! ### 2. Multiplicative regular locus and $q$-difference operator algebra -/

/-- The multiplicative regular $q$-shift locus in $\mathbb{C}^n$: tuples $z$ with $q^k z_i \ne 0$
for all $k \in \mathbb{N}$ and $z_i \ne q^k z_j$ for all $i \ne j$ and $k \in \mathbb{Z}$. -/
def MultRegularShiftLocus (n : ℕ) (q : ℂ) : Set (Fin n → ℂ) :=
  {z | (∀ i : Fin n, ∀ k : ℕ, q ^ k * z i ≠ 0) ∧
    ∀ i j : Fin n, i ≠ j → ∀ k : ℤ, z i ≠ q ^ k * z j}

/-- Definitional expansion of `MultRegularShiftLocus`. -/
theorem multRegularShiftLocus_def (n : ℕ) (q : ℂ) :
    MultRegularShiftLocus n q = {z | (∀ i : Fin n, ∀ k : ℕ, q ^ k * z i ≠ 0) ∧
      ∀ i j : Fin n, i ≠ j → ∀ k : ℤ, z i ≠ q ^ k * z j} := by rfl

/-- Membership characterization for `MultRegularShiftLocus n q`. -/
@[simp, grind =] theorem mem_multRegularShiftLocus_iff {n : ℕ} {q : ℂ} {z : Fin n → ℂ} :
    z ∈ MultRegularShiftLocus n q ↔ (∀ i : Fin n, ∀ k : ℕ, q ^ k * z i ≠ 0) ∧
      ∀ i j : Fin n, i ≠ j → ∀ k : ℤ, z i ≠ q ^ k * z j := Iff.rfl

/-- Simplified membership characterization for `MultRegularShiftLocus n q` when $q \ne 0$. -/
theorem mem_multRegularShiftLocus_iff_of_ne_zero {n : ℕ} {q : ℂ} (hq : q ≠ 0) {z : Fin n → ℂ} :
    z ∈ MultRegularShiftLocus n q ↔
      (∀ i : Fin n, z i ≠ 0) ∧ ∀ i j : Fin n, i ≠ j → ∀ k : ℤ, z i ≠ q ^ k * z j := by
  rw [mem_multRegularShiftLocus_iff]
  exact and_congr_left' ⟨fun h i ↦ by simpa using h i 0,
    fun h i k ↦ mul_ne_zero (pow_ne_zero k hq) (h i)⟩

/-- Every coordinate of $z \in \mathrm{MultRegularShiftLocus}\,n\,q$ is nonzero. -/
theorem MultRegularShiftLocus.coord_ne_zero {n : ℕ} {q : ℂ}
    (z : MultRegularShiftLocus n q) (i : Fin n) : z.1 i ≠ 0 := by simpa using z.2.1 i 0

/-- Distinct coordinates of $z \in \mathrm{MultRegularShiftLocus}\,n\,q$ have nonzero difference. -/
theorem MultRegularShiftLocus.sub_ne_zero {n : ℕ} {q : ℂ}
    (z : MultRegularShiftLocus n q) {i j : Fin n} (hij : i ≠ j) : z.1 i - z.1 j ≠ 0 :=
  _root_.sub_ne_zero.mpr (by simpa using z.2.2 i j hij 0)

/-- Closure of `MultRegularShiftLocus n q` under nonnegative multiplicative $q$-shifts. -/
theorem mem_multRegularShiftLocus_qShift {n : ℕ} {q : ℂ} {z : Fin n → ℂ}
    (hz : z ∈ MultRegularShiftLocus n q) (μ : Fin n → ℕ) :
    (fun i ↦ q ^ (μ i) * z i) ∈ MultRegularShiftLocus n q := by
  refine ⟨fun i k ↦ by rw [← mul_assoc, ← pow_add]; exact hz.1 i (k + μ i), fun i j hij k h ↦ ?_⟩
  dsimp only at h
  have hq : q ≠ 0 := fun hq0 ↦ hz.1 i 1 (by simp [hq0])
  refine hz.2 i j hij (k + (μ j : ℤ) - (μ i : ℤ)) ?_
  rw [sub_eq_add_neg, zpow_add₀ hq, zpow_add₀ hq, zpow_natCast, zpow_neg, zpow_natCast]
  calc z i = (q ^ (μ i))⁻¹ * (q ^ (μ i) * z i) := by rw [inv_mul_cancel_left₀ (pow_ne_zero _ hq)]
    _ = q ^ k * q ^ (μ j) * (q ^ (μ i))⁻¹ * z j := by rw [h]; ring

/-- Multiplicative $q$-shift $(z, \mu) \mapsto (q^{\mu_1} z_1, \ldots, q^{\mu_n} z_n)$ on
`MultRegularShiftLocus n q`. -/
def multQShiftPoint {n : ℕ} {q : ℂ} (z : MultRegularShiftLocus n q) (μ : Fin n → ℕ) :
    MultRegularShiftLocus n q := ⟨fun i ↦ q ^ (μ i) * z.1 i, mem_multRegularShiftLocus_qShift z.2 μ⟩

/-- Definitional expansion of `multQShiftPoint`. -/
theorem multQShiftPoint_def {n : ℕ} {q : ℂ} (z : MultRegularShiftLocus n q) (μ : Fin n → ℕ) :
    multQShiftPoint z μ = ⟨fun i ↦ q ^ (μ i) * z.1 i, mem_multRegularShiftLocus_qShift z.2 μ⟩ := by
  rfl

/-- Coordinatewise evaluation of `multQShiftPoint`. -/
@[simp, grind =] theorem coe_multQShiftPoint_apply {n : ℕ} {q : ℂ}
    (z : MultRegularShiftLocus n q) (μ : Fin n → ℕ) (i : Fin n) :
    (multQShiftPoint z μ).1 i = q ^ (μ i) * z.1 i := by rfl

/-- Trivial shift identity `multQShiftPoint z 0 = z`. -/
@[simp, grind =] theorem multQShiftPoint_zero {n : ℕ} {q : ℂ} (z : MultRegularShiftLocus n q) :
    multQShiftPoint z 0 = z := by ext i; simp

/-- Composition law `multQShiftPoint (multQShiftPoint z μ) ν = multQShiftPoint z (μ + ν)`. -/
@[simp, grind =] theorem multQShiftPoint_add {n : ℕ} {q : ℂ}
    (z : MultRegularShiftLocus n q) (μ ν : Fin n → ℕ) :
    multQShiftPoint (multQShiftPoint z μ) ν = multQShiftPoint z (μ + ν) := by
  ext i; simp [pow_add]; ring

private lemma isOpen_dense_coord_ne {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ)
    (hf_cont : Continuous f)
    (hf_indep : ∀ (p : Fin n → ℂ) (t : ℂ), f (p + t • Function.update (0 : Fin n → ℂ) i 1) = f p) :
    IsOpen {z : Fin n → ℂ | z i ≠ f z} ∧ Dense {z : Fin n → ℂ | z i ≠ f z} := by
  let L : (Fin n → ℂ) → ℂ := fun z ↦ z i - f z
  rw [show {z : Fin n → ℂ | z i ≠ f z} = {z : Fin n → ℂ | L z ≠ 0} by ext z; simp [L, sub_ne_zero]]
  refine ⟨isOpen_compl_singleton.preimage ((continuous_apply i).sub hf_cont), fun p ↦ ?_⟩
  by_cases hp : L p ≠ 0
  · exact subset_closure hp
  · push Not at hp
    let v : Fin n → ℂ := Function.update 0 i 1
    have hev : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, p + t • v ∈ {z : Fin n → ℂ | L z ≠ 0} :=
      eventually_nhdsWithin_of_forall fun t ht ↦ by
        change (p + t • v) i - f (p + t • v) ≠ 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, Function.update_self, mul_one,
          hf_indep p t]
        rw [show p i + t - f p = L p + t by dsimp [L]; ring, hp, zero_add]; exact ht
    have htend : Filter.Tendsto (fun t : ℂ ↦ p + t • v) (nhdsWithin 0 {0}ᶜ) (nhds p) := by
      conv_rhs => rw [← show p + (0 : ℂ) • v = p by simp]
      exact ((continuous_const.add
        (continuous_id.smul continuous_const)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto htend hev

/-- When $q \ne 0$, `MultRegularShiftLocus n q` is dense in $\mathbb{C}^n$. -/
theorem dense_multRegularShiftLocus {n : ℕ} {q : ℂ} (hq : q ≠ 0) :
    Dense (MultRegularShiftLocus n q) := by
  let U₁ : Fin n → Set (Fin n → ℂ) := fun i ↦ {z | z i ≠ 0}
  let U₂ : Fin n × Fin n × ℤ → Set (Fin n → ℂ) := fun p ↦
    if p.1 ≠ p.2.1 then {z | z p.1 ≠ q ^ p.2.2 * z p.2.1} else Set.univ
  have hU_eq : MultRegularShiftLocus n q = (⋂ i, U₁ i) ∩ (⋂ p, U₂ p) := by
    ext z; simp only [mem_multRegularShiftLocus_iff_of_ne_zero hq, Set.mem_inter_iff,
      Set.mem_iInter, Prod.forall, U₁, U₂]
    refine and_congr_right' ⟨fun hz i j k ↦ ?_, fun hz i j hij k ↦ by simpa [hij] using hz i j k⟩
    by_cases hij : i ≠ j <;> simp [hij, hz]
  rw [hU_eq]
  have h0 := fun i : Fin n ↦ isOpen_dense_coord_ne i (fun _ ↦ 0) continuous_const (fun _ _ ↦ rfl)
  have h1 : Dense (⋂ i, U₁ i) := dense_iInter_of_isOpen (fun i ↦ (h0 i).1) (fun i ↦ (h0 i).2)
  have h2 : Dense (⋂ p, U₂ p) := by
    refine dense_iInter_of_isOpen (fun p ↦ ?_) (fun p ↦ ?_) <;>
      (dsimp only [U₂]; split_ifs with hij)
    · exact (isOpen_dense_coord_ne p.1 (fun z ↦ q ^ p.2.2 * z p.2.1)
        (continuous_const.mul (continuous_apply p.2.1))
        (fun z t ↦ by simp [Function.update_of_ne hij.symm])).1
    · exact isOpen_univ
    · exact (isOpen_dense_coord_ne p.1 (fun z ↦ q ^ p.2.2 * z p.2.1)
        (continuous_const.mul (continuous_apply p.2.1))
        (fun z t ↦ by simp [Function.update_of_ne hij.symm])).2
    · exact dense_univ
  exact h1.inter_of_isOpen_left h2 (isOpen_iInter_of_finite fun i ↦ (h0 i).1)

/-- When $q \ne 0$, `MultRegularShiftLocus n q` is nonempty. -/
theorem nonempty_multRegularShiftLocus {n : ℕ} {q : ℂ} (hq : q ≠ 0) :
    (MultRegularShiftLocus n q).Nonempty := (dense_multRegularShiftLocus hq).nonempty

/-- Multiplicative $q$-shift action of `Multiplicative (Fin n → ℕ)` by $\mathbb{C}$-algebra
endomorphisms on `MultRegularShiftLocus n q → ℂ`. -/
def multQShiftAct (n : ℕ) (q : ℂ) :
    Multiplicative (Fin n → ℕ) →*
      ((MultRegularShiftLocus n q → ℂ) →ₐ[ℂ] (MultRegularShiftLocus n q → ℂ)) where
  toFun μ :=
    { toFun := fun g z ↦ g (multQShiftPoint z (Multiplicative.toAdd μ))
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  map_one' := by ext g z; simp
  map_mul' μ₁ μ₂ := by ext g z; rw [AlgHom.mul_apply]; change g _ = g _; simp

/-- Evaluation of `multQShiftAct` at `μ : Multiplicative (Fin n → ℕ)`. -/
@[simp, grind =] theorem multQShiftAct_apply (n : ℕ) (q : ℂ) (μ : Multiplicative (Fin n → ℕ))
    (g : MultRegularShiftLocus n q → ℂ) (z : MultRegularShiftLocus n q) :
    multQShiftAct n q μ g z = g (multQShiftPoint z (Multiplicative.toAdd μ)) := by rfl

/-- Evaluation of `multQShiftAct` at `Multiplicative.ofAdd μ` for `μ : Fin n → ℕ`. -/
@[grind =] theorem multQShiftAct_ofAdd_apply (n : ℕ) (q : ℂ) (μ : Fin n → ℕ)
    (g : MultRegularShiftLocus n q → ℂ) (z : MultRegularShiftLocus n q) :
    multQShiftAct n q (Multiplicative.ofAdd μ) g z = g (multQShiftPoint z μ) := by rfl

/-- Algebra of formal $q$-difference operators on `MultRegularShiftLocus n q → ℂ`. -/
abbrev MultDiffOp (n : ℕ) (q : ℂ) : Type := ShiftDiffOp (multQShiftAct n q)

/-- Faithfulness of operator evaluation on `MultDiffOp n q` when $q \ne 0$ is not a root of
unity. -/
theorem evalHom_multQShiftAct_injective {n : ℕ} {q : ℂ} (hq0 : q ≠ 0)
    (hq1 : ∀ k : ℕ, 1 ≤ k → q ^ k ≠ 1) :
    Function.Injective (ShiftDiffOp.evalHom (act := multQShiftAct n q)) := by
  classical
  rw [injective_iff_map_eq_zero]; intro D hD; ext μ₀ z₀
  let target : MultRegularShiftLocus n q := multQShiftPoint z₀ μ₀
  let g : MultRegularShiftLocus n q → ℂ := fun w ↦ if w = target then 1 else 0
  have hev : ShiftDiffOp.evalHom D g z₀ = 0 := by simp [hD]
  rw [ShiftDiffOp.evalHom_apply] at hev
  change (D.toFinsupp.sum fun μ c ↦ c * multQShiftAct n q (Multiplicative.ofAdd μ) g) z₀ = 0 at hev
  rw [Finsupp.sum, Finset.sum_apply] at hev
  have hshift_inj : ∀ μ : Fin n → ℕ, multQShiftPoint z₀ μ = target ↔ μ = μ₀ := fun μ ↦ by
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hpow : q ^ (μ i) = q ^ (μ₀ i) := mul_right_cancel₀
      (MultRegularShiftLocus.coord_ne_zero z₀ i) (congrFun (congrArg Subtype.val h) i)
    rcases lt_trichotomy (μ i) (μ₀ i) with hlt | heq | hgt
    · refine False.elim (hq1 (μ₀ i - μ i) (by omega) (mul_left_cancel₀ (pow_ne_zero (μ i) hq0) ?_))
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hpow]
    · exact heq
    · refine False.elim (hq1 (μ i - μ₀ i) (by omega) (mul_left_cancel₀ (pow_ne_zero (μ₀ i) hq0) ?_))
      rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hpow]
  have hterm : ∀ μ : Fin n → ℕ,
      (D.toFinsupp μ * multQShiftAct n q (Multiplicative.ofAdd μ) g) z₀ =
        if μ = μ₀ then D.toFinsupp μ₀ z₀ else 0 := fun μ ↦ by
    simp only [Pi.mul_apply, multQShiftAct_ofAdd_apply, g, hshift_inj μ]
    by_cases hμ : μ = μ₀ <;> simp [hμ]
  simp only [hterm, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq] at hev
  by_cases hzero : D.toFinsupp μ₀ = 0 <;> simp_all

/-- Subset coefficient $t^{\binom{|I|}{2}} \prod_{i \in I, j \notin I} (t z_i - z_j)/(z_i - z_j)$
of the multiplicative Macdonald--Ruijsenaars operator $\mathcal{D}_r^z$. -/
noncomputable def trigRuijsenaarsCoeff (t : ℂ) {n : ℕ} (q : ℂ) (I : Finset (Fin n))
    (z : MultRegularShiftLocus n q) : ℂ :=
  t ^ I.card.choose 2 * ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t * z.1 i - z.1 j) / (z.1 i - z.1 j)

/-- Unapplied definitional formula for `trigRuijsenaarsCoeff`. -/
theorem trigRuijsenaarsCoeff_def (t : ℂ) {n : ℕ} (q : ℂ) (I : Finset (Fin n)) :
    trigRuijsenaarsCoeff t q I = fun z ↦
      t ^ I.card.choose 2 *
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t * z.1 i - z.1 j) / (z.1 i - z.1 j) := by rfl

/-- Pointwise evaluation of `trigRuijsenaarsCoeff`. -/
@[simp, grind =] theorem trigRuijsenaarsCoeff_apply (t : ℂ) {n : ℕ} (q : ℂ) (I : Finset (Fin n))
    (z : MultRegularShiftLocus n q) :
    trigRuijsenaarsCoeff t q I z =
      t ^ I.card.choose 2 *
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t * z.1 i - z.1 j) / (z.1 i - z.1 j) := by rfl

/-- At $I = \emptyset$, `trigRuijsenaarsCoeff t q ∅ = 1`. -/
@[simp, grind =] theorem trigRuijsenaarsCoeff_empty (t : ℂ) {n : ℕ} (q : ℂ) :
    trigRuijsenaarsCoeff t (n := n) q ∅ = 1 := by ext z; simp

/-- Multiplicative Macdonald--Ruijsenaars $q$-difference operator $\mathcal{D}_r^z$. -/
noncomputable def trigRuijsenaarsOp (n : ℕ) (q t : ℂ) (r : ℕ) : MultDiffOp n q :=
  ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
    ShiftDiffOp.single (indicatorVec I) (trigRuijsenaarsCoeff t q I)

/-- Definitional expansion of `trigRuijsenaarsOp`. -/
theorem trigRuijsenaarsOp_def (n : ℕ) (q t : ℂ) (r : ℕ) :
    trigRuijsenaarsOp n q t r = ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      ShiftDiffOp.single (indicatorVec I) (trigRuijsenaarsCoeff t q I) := by rfl

/-- Factored form pulling $t^{\binom{r}{2}}$ outside the subset sum of `trigRuijsenaarsOp`. -/
theorem trigRuijsenaarsOp_eq_smul_sum (n : ℕ) (q t : ℂ) (r : ℕ) :
    trigRuijsenaarsOp n q t r =
      (t ^ r.choose 2) • ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ShiftDiffOp.single (indicatorVec I) (fun z ↦
          ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t * z.1 i - z.1 j) / (z.1 i - z.1 j)) := by
  rw [trigRuijsenaarsOp_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun I hI ↦ by
    rw [ShiftDiffOp.smul_single, ← (Finset.mem_powersetCard.mp hI).2]; rfl

/-- At order $r = 0$, $\mathcal{D}_0^z = 1$. -/
@[simp, grind =] theorem trigRuijsenaarsOp_zero (n : ℕ) (q t : ℂ) :
    trigRuijsenaarsOp n q t 0 = 1 := by
  rw [trigRuijsenaarsOp_def, Finset.powersetCard_zero, Finset.sum_singleton, indicatorVec_empty,
    trigRuijsenaarsCoeff_empty, ShiftDiffOp.single_zero_one]

/-- Vanishing $\mathcal{D}_r^z = 0$ for $r > n$. -/
@[simp, grind =] theorem trigRuijsenaarsOp_gt (n : ℕ) (q t : ℂ) {r : ℕ} (hr : n < r) :
    trigRuijsenaarsOp n q t r = 0 := by
  rw [trigRuijsenaarsOp_def, Finset.powersetCard_eq_empty.mpr (by simpa using hr), Finset.sum_empty]

/-- Pointwise evaluation of `trigRuijsenaarsOp` on `g : MultRegularShiftLocus n q → ℂ`. -/
theorem evalHom_trigRuijsenaarsOp_apply (n : ℕ) (q t : ℂ) (r : ℕ)
    (g : MultRegularShiftLocus n q → ℂ) (z : MultRegularShiftLocus n q) :
    ShiftDiffOp.evalHom (trigRuijsenaarsOp n q t r) g z =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        trigRuijsenaarsCoeff t q I z * g (multQShiftPoint z (indicatorVec I)) := by
  rw [trigRuijsenaarsOp_def, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun I _ ↦ by
    rw [ShiftDiffOp.evalHom_single, Pi.mul_apply, multQShiftAct_ofAdd_apply]

/-- The $\mathbb{C}$-subalgebra $\mathbb{C}[\mathcal{D}_1^z, \ldots, \mathcal{D}_n^z]$ generated
by the multiplicative Macdonald--Ruijsenaars operators in `MultDiffOp n q`. -/
noncomputable def trigRuijsenaarsSubalgebra (n : ℕ) (q t : ℂ) : Subalgebra ℂ (MultDiffOp n q) :=
  Algebra.adjoin ℂ (Set.range fun r : Fin n ↦ trigRuijsenaarsOp n q t (r.1 + 1))

/-- Definitional expansion of `trigRuijsenaarsSubalgebra`. -/
theorem trigRuijsenaarsSubalgebra_def (n : ℕ) (q t : ℂ) :
    trigRuijsenaarsSubalgebra n q t =
      Algebra.adjoin ℂ (Set.range fun r : Fin n ↦ trigRuijsenaarsOp n q t (r.1 + 1)) := by rfl

/-- Every operator $\mathcal{D}_r^z$ belongs to `trigRuijsenaarsSubalgebra n q t`. -/
theorem trigRuijsenaarsOp_mem_trigRuijsenaarsSubalgebra (n : ℕ) (q t : ℂ) (r : ℕ) :
    trigRuijsenaarsOp n q t r ∈ trigRuijsenaarsSubalgebra n q t := by
  rw [trigRuijsenaarsSubalgebra_def]; rcases r with _ | m
  · rw [trigRuijsenaarsOp_zero]; exact Subalgebra.one_mem _
  · by_cases hmn : m < n
    · exact Algebra.subset_adjoin ⟨⟨m, hmn⟩, rfl⟩
    · rw [trigRuijsenaarsOp_gt n q t (by omega)]; exact Subalgebra.zero_mem _

/-- Multi-index coefficient of the higher-order $q$-difference operator $\mathcal{H}_l^z$. -/
noncomputable def trigHigherCoeff (q t : ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (z : MultRegularShiftLocus n q) : ℂ :=
  (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    (q ^ (μ i) * z.1 i - q ^ (μ j) * z.1 j) / (z.1 i - z.1 j)) *
  (∏ i : Fin n, ∏ j : Fin n,
    TauCeti.qPochhammer (t * z.1 i / z.1 j) q (μ i) /
      TauCeti.qPochhammer (q * z.1 i / z.1 j) q (μ i))

/-- Unapplied definitional formula for `trigHigherCoeff`. -/
theorem trigHigherCoeff_def (q t : ℂ) {n : ℕ} (μ : Fin n → ℕ) :
    trigHigherCoeff q t μ = fun z ↦
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (q ^ (μ i) * z.1 i - q ^ (μ j) * z.1 j) / (z.1 i - z.1 j)) *
      (∏ i : Fin n, ∏ j : Fin n,
        TauCeti.qPochhammer (t * z.1 i / z.1 j) q (μ i) /
          TauCeti.qPochhammer (q * z.1 i / z.1 j) q (μ i)) := by rfl

/-- Pointwise evaluation of `trigHigherCoeff`. -/
@[simp, grind =] theorem trigHigherCoeff_apply (q t : ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (z : MultRegularShiftLocus n q) :
    trigHigherCoeff q t μ z =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (q ^ (μ i) * z.1 i - q ^ (μ j) * z.1 j) / (z.1 i - z.1 j)) *
      (∏ i : Fin n, ∏ j : Fin n,
        TauCeti.qPochhammer (t * z.1 i / z.1 j) q (μ i) /
          TauCeti.qPochhammer (q * z.1 i / z.1 j) q (μ i)) := by rfl

/-- At $\mu = 0$, `trigHigherCoeff q t 0 = 1`. -/
@[simp, grind =] theorem trigHigherCoeff_zero (q t : ℂ) {n : ℕ} :
    trigHigherCoeff q t (0 : Fin n → ℕ) = 1 := by
  ext z
  simp only [trigHigherCoeff_apply, Pi.zero_apply, pow_zero, one_mul, TauCeti.qPochhammer_zero,
    div_one, Finset.prod_const_one, mul_one, Pi.one_apply]
  exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦
    div_self (MultRegularShiftLocus.sub_ne_zero z (ne_of_lt (Finset.mem_Ioi.mp hj)))

/-- The higher-order multiplicative $q$-difference operator $\mathcal{H}_l^z$. -/
noncomputable def trigHigherOp (n : ℕ) (q t : ℂ) (l : ℕ) : MultDiffOp n q :=
  ∑ μ ∈ (Finset.univ : Finset (Fin n)).piAntidiag l,
    ShiftDiffOp.single μ (trigHigherCoeff q t μ)

/-- Definitional expansion of `trigHigherOp`. -/
theorem trigHigherOp_def (n : ℕ) (q t : ℂ) (l : ℕ) :
    trigHigherOp n q t l = ∑ μ ∈ (Finset.univ : Finset (Fin n)).piAntidiag l,
      ShiftDiffOp.single μ (trigHigherCoeff q t μ) := by rfl

/-- At order $l = 0$, $\mathcal{H}_0^z = 1$. -/
@[simp, grind =] theorem trigHigherOp_zero (n : ℕ) (q t : ℂ) : trigHigherOp n q t 0 = 1 := by
  rw [trigHigherOp_def, Finset.piAntidiag_zero, Finset.sum_singleton, trigHigherCoeff_zero,
    ShiftDiffOp.single_zero_one]

/-- Pointwise evaluation of `trigHigherOp` on `g : MultRegularShiftLocus n q → ℂ`. -/
theorem evalHom_trigHigherOp_apply (n : ℕ) (q t : ℂ) (l : ℕ)
    (g : MultRegularShiftLocus n q → ℂ) (z : MultRegularShiftLocus n q) :
    ShiftDiffOp.evalHom (trigHigherOp n q t l) g z =
      ∑ μ ∈ (Finset.univ : Finset (Fin n)).piAntidiag l,
        trigHigherCoeff q t μ z * g (multQShiftPoint z μ) := by
  rw [trigHigherOp_def, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [ShiftDiffOp.evalHom_single, Pi.mul_apply, multQShiftAct_ofAdd_apply]

/-! ### 3. Additive-to-multiplicative bridge, Wronski recurrence, and commutativity -/

/-- Equivalence between membership of $x$ in `Complex.RegularShiftLocus trigTheta n δ` and
membership of $z_i = e(x_i)$ in `MultRegularShiftLocus n (trigExp δ)`. -/
theorem mem_multRegularShiftLocus_trigExp_iff {n : ℕ} {δ : ℂ} {x : Fin n → ℂ} :
    (fun i ↦ trigExp (x i)) ∈ MultRegularShiftLocus n (trigExp δ) ↔
      x ∈ Complex.RegularShiftLocus trigTheta n δ := by
  rw [mem_multRegularShiftLocus_iff_of_ne_zero (trigExp_ne_zero δ),
    Complex.mem_regularShiftLocus_iff]
  refine ⟨fun ⟨_, hz⟩ i j hij k ↦ ?_,
    fun hx ↦ ⟨fun i ↦ trigExp_ne_zero (x i), fun i j hij k h ↦ ?_⟩⟩
  · rw [trigTheta_ne_zero_iff]
    intro h1
    rw [trigExp_add, trigExp_sub, trigExp_intMul] at h1
    have hzj : trigExp (x j) ≠ 0 := trigExp_ne_zero (x j)
    have hqk : trigExp δ ^ k ≠ 0 := zpow_ne_zero k (trigExp_ne_zero δ)
    refine hz i j hij (-k) ?_
    rw [zpow_neg]; field_simp [hzj, hqk] at h1 ⊢; linear_combination h1
  · refine (trigTheta_ne_zero_iff _).mp (hx i j hij (-k)) ?_
    rw [trigExp_add, trigExp_sub, trigExp_intMul, h, zpow_neg]
    have hzj : trigExp (x j) ≠ 0 := trigExp_ne_zero (x j)
    have hqk : trigExp δ ^ k ≠ 0 := zpow_ne_zero k (trigExp_ne_zero δ)
    field_simp [hzj, hqk]

/-- Exponential coordinate map $x \mapsto (e(x_1), \ldots, e(x_n))$ from the additive regular
locus of `trigTheta` to `MultRegularShiftLocus n (trigExp δ)`. -/
noncomputable def expShiftPoint (δ : ℂ) {n : ℕ}
    (x : Complex.RegularShiftLocus trigTheta n δ) : MultRegularShiftLocus n (trigExp δ) :=
  ⟨fun i ↦ trigExp (x.1 i), mem_multRegularShiftLocus_trigExp_iff.mpr x.2⟩

/-- Definitional expansion of `expShiftPoint`. -/
theorem expShiftPoint_def (δ : ℂ) {n : ℕ} (x : Complex.RegularShiftLocus trigTheta n δ) :
    expShiftPoint δ x =
      ⟨fun i ↦ trigExp (x.1 i), mem_multRegularShiftLocus_trigExp_iff.mpr x.2⟩ := by rfl

/-- Coordinatewise evaluation of `expShiftPoint`. -/
@[simp, grind =]
theorem coe_expShiftPoint_apply (δ : ℂ) {n : ℕ}
    (x : Complex.RegularShiftLocus trigTheta n δ) (i : Fin n) :
    (expShiftPoint δ x).1 i = trigExp (x.1 i) := by rfl

/-- Intertwining of additive $\delta$-shifts and multiplicative $e(\delta)$-shifts under
`expShiftPoint`. -/
@[simp, grind =]
theorem expShiftPoint_shiftPoint (δ : ℂ) {n : ℕ}
    (x : Complex.RegularShiftLocus trigTheta n δ) (μ : Fin n → ℕ) :
    expShiftPoint δ (shiftPoint x μ) = multQShiftPoint (expShiftPoint δ x) μ := by
  ext i; simp [trigExp_add, ← trigExp_natMul, mul_comm]

/-- Surjectivity of `expShiftPoint δ` onto `MultRegularShiftLocus n (trigExp δ)` for every
$\delta \in \mathbb{C}$. -/
theorem expShiftPoint_surjective (δ : ℂ) (n : ℕ) :
    Function.Surjective (expShiftPoint δ (n := n)) := by
  intro z
  let x₀ : Fin n → ℂ := fun i ↦ Complex.log (z.1 i) / (2 * ↑Real.pi * Complex.I)
  have hx₀ : (fun i ↦ trigExp (x₀ i)) = z.1 :=
    funext fun i ↦ trigExp_log_div (z.1 i) (MultRegularShiftLocus.coord_ne_zero z i)
  exact ⟨⟨x₀, mem_multRegularShiftLocus_trigExp_iff.mp (hx₀ ▸ z.2)⟩, Subtype.ext hx₀⟩

private noncomputable def pullbackExpLinear (n : ℕ) (δ : ℂ) :
    MultDiffOp n (trigExp δ) →ₗ[ℂ] DiffOp trigTheta n δ where
  toFun a := ⟨Finsupp.mapRange (fun c ↦ c ∘ expShiftPoint δ) rfl a.toFinsupp⟩
  map_add' _ _ := by ext μ x; simp
  map_smul' _ _ := by ext μ x; simp

private lemma pullbackExpLinear_single (n : ℕ) (δ : ℂ) (μ : Fin n → ℕ)
    (c : MultRegularShiftLocus n (trigExp δ) → ℂ) :
    pullbackExpLinear n δ (ShiftDiffOp.single μ c) =
      ShiftDiffOp.single μ (c ∘ expShiftPoint δ) := by
  ext m x
  simp only [pullbackExpLinear, LinearMap.coe_mk, AddHom.coe_mk, ShiftDiffOp.toFinsupp_ofFinsupp,
    ShiftDiffOp.toFinsupp_single, Finsupp.mapRange_single, Finsupp.single_apply]

/-- The $\mathbb{C}$-algebra homomorphism pulling back multiplicative $q$-difference operators in
`MultDiffOp n (trigExp δ)` to additive $\delta$-shift operators in `DiffOp trigTheta n δ` along
$z_i = e(x_i)$. -/
noncomputable def pullbackExpDiffOp (n : ℕ) (δ : ℂ) :
    MultDiffOp n (trigExp δ) →ₐ[ℂ] DiffOp trigTheta n δ :=
  AlgHom.ofLinearMap (pullbackExpLinear n δ)
    (by rw [ShiftDiffOp.one_def, pullbackExpLinear_single]; exact ShiftDiffOp.single_zero_one)
    (fun a b ↦ by
      induction a using ShiftDiffOp.induction_on with
      | zero => simp
      | add x y hx hy => simp [add_mul, hx, hy]
      | single m₁ r₁ =>
        induction b using ShiftDiffOp.induction_on with
        | zero => simp
        | add x y hx hy => simp [mul_add, hx, hy]
        | single m₂ r₂ =>
          simp only [ShiftDiffOp.single_mul_single, pullbackExpLinear_single]
          congr 1; ext x; simp [Function.comp_apply, ← shiftPoint_def])

/-- Action of `pullbackExpDiffOp` on a monomial $q$-difference operator `ShiftDiffOp.single μ c`. -/
@[simp, grind =]
theorem pullbackExpDiffOp_single (n : ℕ) (δ : ℂ) (μ : Fin n → ℕ)
    (c : MultRegularShiftLocus n (trigExp δ) → ℂ) :
    pullbackExpDiffOp n δ (ShiftDiffOp.single μ c) =
      ShiftDiffOp.single μ (c ∘ expShiftPoint δ) :=
  pullbackExpLinear_single n δ μ c

/-- Underlying `toFinsupp` of `pullbackExpDiffOp n δ a`. -/
@[simp]
theorem toFinsupp_pullbackExpDiffOp_apply (n : ℕ) (δ : ℂ)
    (a : MultDiffOp n (trigExp δ)) (μ : Fin n → ℕ)
    (x : Complex.RegularShiftLocus trigTheta n δ) :
    (pullbackExpDiffOp n δ a).toFinsupp μ x = a.toFinsupp μ (expShiftPoint δ x) := by rfl

/-- Intertwining of `ShiftDiffOp.evalHom` with `pullbackExpDiffOp` along `expShiftPoint`. -/
theorem evalHom_pullbackExpDiffOp_apply (n : ℕ) (δ : ℂ)
    (a : MultDiffOp n (trigExp δ)) (g : MultRegularShiftLocus n (trigExp δ) → ℂ)
    (x : Complex.RegularShiftLocus trigTheta n δ) :
    ShiftDiffOp.evalHom (pullbackExpDiffOp n δ a) (g ∘ expShiftPoint δ) x =
      ShiftDiffOp.evalHom a g (expShiftPoint δ x) := by
  induction a using ShiftDiffOp.induction_on with
  | zero => simp
  | add b c hb hc => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hb, hc]
  | single μ c => simp [ShiftDiffOp.evalHom_single, ← shiftPoint_def]

/-- Injectivity of `pullbackExpDiffOp n δ` for every $\delta \in \mathbb{C}$. -/
theorem pullbackExpDiffOp_injective (n : ℕ) (δ : ℂ) :
    Function.Injective (pullbackExpDiffOp n δ) := by
  intro a b h
  ext μ z
  obtain ⟨x, rfl⟩ := expShiftPoint_surjective δ n z
  exact congrFun (DFunLike.congr_fun (congrArg ShiftDiffOp.toFinsupp h) μ) x

private lemma nat_mul_sub_add_two_choose_two {n r : ℕ} (hr : r ≤ n) :
    r * (n - r) + 2 * r.choose 2 = r * (n - 1) := by
  rcases r with _ | m
  · simp
  · have hchoose : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
    rw [hchoose, ← Nat.mul_add]; congr 1; omega

/-- Trigonometric normalization identity relating the additive Ruijsenaars operator $D_r^x$ and
the multiplicative operator $\mathcal{D}_r^z$:
$$D_r^x = e\left(-\frac{r(n - 1)\kappa}{2}\right) \mathcal{D}_r^z.$$ -/
theorem ruijsenaarsOp_trigTheta_eq (n : ℕ) (δ κ : ℂ) (r : ℕ) :
    ruijsenaarsOp trigTheta n δ κ r =
      trigExp (-((r : ℂ) * ((n - 1 : ℕ) : ℂ) * κ) / 2) •
        pullbackExpDiffOp n δ (trigRuijsenaarsOp n (trigExp δ) (trigExp κ) r) := by
  by_cases hr : n < r
  · simp [hr]
  · push Not at hr
    rw [ruijsenaarsOp_def, trigRuijsenaarsOp_def, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
    have hcard_compl : (Finset.univ \ I).card = n - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_fin, hcard]
    rw [pullbackExpDiffOp_single, ShiftDiffOp.smul_single]
    congr 1; ext x
    simp only [ruijsenaarsCoeff_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      trigRuijsenaarsCoeff_apply, coe_expShiftPoint_apply, hcard]
    have hpair : ∀ i ∈ I, ∀ j ∈ Finset.univ \ I,
        trigTheta (x.1 i - x.1 j + κ) / trigTheta (x.1 i - x.1 j) =
          trigExp (-κ / 2) *
            ((trigExp κ * trigExp (x.1 i) - trigExp (x.1 j)) /
              (trigExp (x.1 i) - trigExp (x.1 j))) := fun i _ j _ ↦ by
      rw [show x.1 i - x.1 j + κ = (x.1 i + κ) - x.1 j by ring, trigTheta_sub, trigTheta_sub,
        trigExp_add, mul_comm (trigExp (x.1 i)) (trigExp κ), ← div_mul_div_comm, ← trigExp_sub]
      congr 2; ring
    rw [Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ hpair i hi j hj]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_compl, hcard, ← pow_mul,
      mul_comm (n - r) r]
    rw [← mul_assoc]
    congr 1
    rw [← trigExp_natMul, ← trigExp_natMul, ← trigExp_add]
    have hnat := congrArg (Nat.cast (R := ℂ)) (nat_mul_sub_add_two_choose_two hr)
    push_cast at hnat ⊢
    congr 1; linear_combination -(κ / 2) * hnat

private lemma sum_Ioi_add_eq_pred_mul_sum {n : ℕ} (hn : 1 ≤ n) (μ : Fin n → ℕ) :
    (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (μ i + μ j)) = (n - 1) * ∑ i : Fin n, μ i := by
  have htot : (∑ i : Fin n, ∑ j : Fin n, (μ i + μ j)) = 2 * (n * ∑ i : Fin n, μ i) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      ← Finset.mul_sum]; ring
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, (μ i + μ j)) =
      2 * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (μ i + μ j)) + 2 * ∑ i : Fin n, μ i := by
    have hpoint : ∀ i j : Fin n, μ i + μ j =
        (if i < j then μ i + μ j else 0) + (if j < i then μ j + μ i else 0) +
          (if i = j then 2 * μ i else 0) := fun i j ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (asymm hlt),
          ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt)]; omega
      · simp only [lt_irrefl, ↓reduceIte]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (asymm hgt),
          ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hgt)]; omega
    have h1 : (∑ x : Fin n, ∑ y : Fin n, if x < y then μ x + μ y else 0) =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (μ i + μ j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    have h2 : (∑ x : Fin n, ∑ y : Fin n, if y < x then μ y + μ x else 0) =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (μ i + μ j) := by rw [Finset.sum_comm, h1]
    have h3 : (∑ x : Fin n, ∑ y : Fin n, if x = y then 2 * μ x else 0) =
        2 * ∑ i : Fin n, μ i := by simp [Finset.mul_sum]
    calc (∑ i : Fin n, ∑ j : Fin n, (μ i + μ j))
        = (∑ x : Fin n, ∑ y : Fin n, if x < y then μ x + μ y else 0) +
            (∑ x : Fin n, ∑ y : Fin n, if y < x then μ y + μ x else 0) +
            (∑ x : Fin n, ∑ y : Fin n, if x = y then 2 * μ x else 0) := by
          rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpoint i j]
          simp only [Finset.sum_add_distrib]
      _ = _ := by rw [h1, h2, h3]; ring
  have hmul : (n - 1) * (∑ i : Fin n, μ i) + ∑ i : Fin n, μ i = n * ∑ i : Fin n, μ i := by
    simpa [Nat.succ_mul] using congrArg (· * ∑ i : Fin n, μ i) (Nat.sub_add_cancel hn)
  omega

/-- Trigonometric normalization identity relating the additive higher-order operator $H_l^x$ and
the multiplicative operator $\mathcal{H}_l^z$:
$$H_l^x = e\left(\frac{l\delta}{2}\right) e\left(-\frac{ln\kappa}{2}\right) \mathcal{H}_l^z.$$ -/
theorem higherRuijsenaarsOp_trigTheta_eq (n : ℕ) (δ κ : ℂ) (l : ℕ) :
    higherRuijsenaarsOp trigTheta n δ κ l =
      (trigExp ((l : ℂ) * δ / 2) * trigExp (-((l : ℂ) * (n : ℂ) * κ) / 2)) •
        pullbackExpDiffOp n δ (trigHigherOp n (trigExp δ) (trigExp κ) l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rcases l with _ | m
    · simp
    · simp [higherRuijsenaarsOp_def, trigHigherOp_def]
  · have hn : 1 ≤ n := hn_pos
    rw [higherRuijsenaarsOp_def, trigHigherOp_def, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hsum : ∑ i : Fin n, μ i = l := (Finset.mem_piAntidiag.mp hμ).1
    rw [pullbackExpDiffOp_single, ShiftDiffOp.smul_single]
    congr 1; ext x
    simp only [higherCoeff_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      trigHigherCoeff_apply, coe_expShiftPoint_apply]
    have hdiff :
        diffProd trigTheta (fun i ↦ x.1 i + (μ i : ℂ) * δ) / diffProd trigTheta x.1 =
          trigExp (-(((n - 1 : ℕ) : ℂ) * (l : ℂ) * δ) / 2) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (trigExp δ ^ (μ i) * trigExp (x.1 i) - trigExp δ ^ (μ j) * trigExp (x.1 j)) /
                (trigExp (x.1 i) - trigExp (x.1 j)) := by
      rw [diffProd_def, diffProd_def, ← Finset.prod_div_distrib]
      simp_rw [← Finset.prod_div_distrib]
      have hterm : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
          trigTheta (x.1 i + (μ i : ℂ) * δ - (x.1 j + (μ j : ℂ) * δ)) /
              trigTheta (x.1 i - x.1 j) =
            trigExp (-(((μ i : ℂ) + (μ j : ℂ)) * δ) / 2) *
              ((trigExp δ ^ (μ i) * trigExp (x.1 i) - trigExp δ ^ (μ j) * trigExp (x.1 j)) /
                (trigExp (x.1 i) - trigExp (x.1 j))) := fun i j _ ↦ by
        rw [trigTheta_sub, trigTheta_sub, trigExp_add, trigExp_add, trigExp_natMul, trigExp_natMul,
          mul_comm (trigExp (x.1 i)), mul_comm (trigExp (x.1 j)), ← div_mul_div_comm, ← trigExp_sub]
        congr 2; ring
      rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ hterm i j hj]
      simp_rw [Finset.prod_mul_distrib, ← trigExp_sum]
      congr 1; congr 1
      have hsum_cast := congrArg (Nat.cast (R := ℂ)) (sum_Ioi_add_eq_pred_mul_sum hn μ)
      rw [hsum] at hsum_cast; push_cast at hsum_cast
      have hlin : (∑ a : Fin n, ∑ b ∈ Finset.Ioi a, -(((μ a : ℂ) + (μ b : ℂ)) * δ) / 2) =
          -(δ / 2) * ∑ a : Fin n, ∑ b ∈ Finset.Ioi a, ((μ a : ℂ) + (μ b : ℂ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlin, hsum_cast]; ring
    have hpoch :
        (∏ i : Fin n, ∏ j : Fin n,
          thetaShiftFac trigTheta (x.1 i - x.1 j + κ) δ (μ i) /
            thetaShiftFac trigTheta (x.1 i - x.1 j + δ) δ (μ i)) =
        (trigExp (((n : ℂ) * (l : ℂ) * δ) / 2) * trigExp (-((l : ℂ) * (n : ℂ) * κ) / 2)) *
          ∏ i : Fin n, ∏ j : Fin n,
            TauCeti.qPochhammer (trigExp κ * trigExp (x.1 i) / trigExp (x.1 j)) (trigExp δ) (μ i) /
              TauCeti.qPochhammer (trigExp δ * trigExp (x.1 i) / trigExp (x.1 j)) (trigExp δ)
                (μ i) := by
      have hij_eq : ∀ i j : Fin n,
          thetaShiftFac trigTheta (x.1 i - x.1 j + κ) δ (μ i) /
              thetaShiftFac trigTheta (x.1 i - x.1 j + δ) δ (μ i) =
            trigExp ((μ i : ℂ) * (δ - κ) / 2) *
              (TauCeti.qPochhammer (trigExp κ * trigExp (x.1 i) / trigExp (x.1 j)) (trigExp δ)
                  (μ i) /
                TauCeti.qPochhammer (trigExp δ * trigExp (x.1 i) / trigExp (x.1 j)) (trigExp δ)
                  (μ i)) := fun i j ↦ by
        rw [thetaShiftFac_trigTheta, thetaShiftFac_trigTheta, ← div_mul_div_comm]
        congr 1
        · have hc_ne : (-1 : ℂ) ^ (μ i) * trigExp (-(((μ i).choose 2 : ℕ) : ℂ) * δ / 2) ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ (by norm_num)) (trigExp_ne_zero _)
          rw [mul_div_mul_left _ _ hc_ne, ← trigExp_sub]; congr 1; ring
        · congr 2 <;> (rw [trigExp_add, trigExp_sub]; ring)
      rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hij_eq i j]
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← trigExp_natMul,
        ← trigExp_sum, ← trigExp_add]
      congr 1; congr 1
      have hsum_c : (∑ i : Fin n, (μ i : ℂ)) = (l : ℂ) := by exact_mod_cast hsum
      rw [← hsum_c, show ((n : ℂ) * (∑ i : Fin n, (μ i : ℂ)) * δ / 2 +
          -((∑ i : Fin n, (μ i : ℂ)) * (n : ℂ) * κ) / 2) =
        ((n : ℂ) * (δ - κ) / 2) * ∑ i : Fin n, (μ i : ℂ) by ring, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff, hpoch]
    have hcombine :
        trigExp (-(((n - 1 : ℕ) : ℂ) * (l : ℂ) * δ) / 2) *
          (trigExp (((n : ℂ) * (l : ℂ) * δ) / 2) * trigExp (-((l : ℂ) * (n : ℂ) * κ) / 2)) =
        trigExp ((l : ℂ) * δ / 2) * trigExp (-((l : ℂ) * (n : ℂ) * κ) / 2) := by
      rw [← mul_assoc, ← trigExp_add]; congr 2
      have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
      rw [hn1]; ring
    linear_combination
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (trigExp δ ^ (μ i) * trigExp (x.1 i) - trigExp δ ^ (μ j) * trigExp (x.1 j)) /
          (trigExp (x.1 i) - trigExp (x.1 j))) *
      (∏ i : Fin n, ∏ j : Fin n,
        TauCeti.qPochhammer (trigExp κ * trigExp (x.1 i) / trigExp (x.1 j)) (trigExp δ) (μ i) /
          TauCeti.qPochhammer (trigExp δ * trigExp (x.1 i) / trigExp (x.1 j)) (trigExp δ) (μ i)) *
      hcombine

/-- Counterexample to the literal $t^{-r(n-r)/2}$ exponent for $D_r^x$ at $n = 2$, $r = 2$,
$\delta = i$ ($\mathrm{Im}(\delta) > 0$), and $\kappa = 1/3$. -/
theorem not_ruijsenaarsOp_trigTheta_literal_exponent :
    ruijsenaarsOp trigTheta 2 Complex.I (1 / 3) 2 ≠
      trigExp (-((2 : ℂ) * ((2 - 2 : ℕ) : ℂ) * (1 / 3)) / 2) •
        pullbackExpDiffOp 2 Complex.I
          (trigRuijsenaarsOp 2 (trigExp Complex.I) (trigExp (1 / 3)) 2) := by
  rw [ruijsenaarsOp_trigTheta_eq]
  intro h
  obtain ⟨z₀, hz₀⟩ := nonempty_multRegularShiftLocus (n := 2) (trigExp_ne_zero Complex.I)
  obtain ⟨x₀, _⟩ := expShiftPoint_surjective Complex.I 2 ⟨z₀, hz₀⟩
  have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
    ext I; rw [Finset.mem_powersetCard, Finset.mem_singleton]
    exact ⟨fun ⟨_, hc⟩ ↦ Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc]),
      fun hI ↦ by
        subst hI; exact ⟨Finset.subset_univ _, by rw [Finset.card_univ, Fintype.card_fin]⟩⟩
  have hpull : pullbackExpDiffOp 2 Complex.I
      (trigRuijsenaarsOp 2 (trigExp Complex.I) (trigExp (1 / 3)) 2) ≠ 0 := by
    rw [trigRuijsenaarsOp_def, hpow, Finset.sum_singleton, pullbackExpDiffOp_single, ne_eq,
      ShiftDiffOp.single_eq_zero]
    intro h0
    have hx := congrFun h0 x₀
    simp only [Function.comp_apply, trigRuijsenaarsCoeff_apply, Finset.card_univ, Fintype.card_fin,
      Nat.choose_self, pow_one, sdiff_self, bot_eq_empty, Finset.prod_empty,
      Finset.prod_const_one, mul_one, Pi.zero_apply] at hx
    exact trigExp_ne_zero (1 / 3) hx
  push_cast at h
  have hsub : (trigExp (-((2 : ℂ) * ((2 - 1 : ℕ) : ℂ) * (1 / 3)) / 2) -
      trigExp (-((2 : ℂ) * ((2 - 2 : ℕ) : ℂ) * (1 / 3)) / 2)) •
      pullbackExpDiffOp 2 Complex.I
        (trigRuijsenaarsOp 2 (trigExp Complex.I) (trigExp (1 / 3)) 2) = 0 := by
    push_cast; rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp hsub with hsc | hzero
  · have hexp1 : trigExp (((-1 / 3 : ℝ) : ℂ)) = 1 := by
      rw [show -((2 : ℂ) * ((2 - 1 : ℕ) : ℂ) * (1 / 3)) / 2 = ((-1 / 3 : ℝ) : ℂ) by push_cast; ring,
        show -((2 : ℂ) * ((2 - 2 : ℕ) : ℂ) * (1 / 3)) / 2 = 0 by norm_num, trigExp_zero,
        sub_eq_zero] at hsc
      exact hsc
    refine trigExp_of_sin_ne_zero ?_ hexp1
    rw [show 2 * Real.pi * (-1 / 3) = -(Real.pi - Real.pi / 3) by ring, Real.sin_neg, neg_ne_zero,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    positivity
  · exact hpull hzero

/-- Counterexample to the literal $q^{-l/2} t^{-ln/2}$ exponent for $H_l^x$ at $n = 1$, $l = 1$,
$\delta = i$ ($\mathrm{Im}(\delta) > 0$), and $\kappa = 1/3$. -/
theorem not_higherRuijsenaarsOp_trigTheta_literal_exponent :
    higherRuijsenaarsOp trigTheta 1 Complex.I (1 / 3) 1 ≠
      (trigExp (-(1 : ℂ) * Complex.I / 2) * trigExp (-(1 : ℂ) * (1 : ℂ) * (1 / 3) / 2)) •
        pullbackExpDiffOp 1 Complex.I
          (trigHigherOp 1 (trigExp Complex.I) (trigExp (1 / 3)) 1) := by
  rw [higherRuijsenaarsOp_trigTheta_eq]
  intro h
  have hx₀_mem : (fun _ : Fin 1 ↦ (0 : ℂ)) ∈ Complex.RegularShiftLocus trigTheta 1 Complex.I :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  let x₀ : Complex.RegularShiftLocus trigTheta 1 Complex.I := ⟨fun _ ↦ 0, hx₀_mem⟩
  have hpi : (Finset.univ : Finset (Fin 1)).piAntidiag 1 = {fun _ ↦ 1} := by
    ext μ; simp [funext_iff]
  have hq1 : 1 - trigExp Complex.I ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
    have hn : ‖trigExp Complex.I‖ < 1 := (norm_trigExp_lt_one_iff Complex.I).mpr (by simp)
    rw [← h0, norm_one] at hn; exact lt_irrefl _ hn
  have ht1 : 1 - trigExp (1 / 3) ≠ 0 := sub_ne_zero.mpr (Ne.symm (by
    rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring]
    exact trigExp_of_sin_ne_zero (by
      rw [show 2 * Real.pi * (1 / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]; positivity)))
  have hpull_ne : pullbackExpDiffOp 1 Complex.I
      (trigHigherOp 1 (trigExp Complex.I) (trigExp (1 / 3)) 1) ≠ 0 := by
    rw [trigHigherOp_def, hpi, Finset.sum_singleton, pullbackExpDiffOp_single, ne_eq,
      ShiftDiffOp.single_eq_zero]
    intro h0
    have hx := congrFun h0 x₀
    have hIoi : Finset.Ioi (0 : Fin 1) = ∅ := by ext j; fin_cases j; simp
    simp only [Function.comp_apply, trigHigherCoeff_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, hIoi, Finset.prod_empty, one_mul, TauCeti.qPochhammer_one,
      Pi.zero_apply] at hx
    have hz0 : (expShiftPoint Complex.I x₀).1 0 ≠ 0 :=
      MultRegularShiftLocus.coord_ne_zero (expShiftPoint Complex.I x₀) 0
    rw [mul_div_cancel_right₀ _ hz0, mul_div_cancel_right₀ _ hz0] at hx
    exact div_ne_zero ht1 hq1 hx
  push_cast at h
  have hsub : (trigExp (1 * Complex.I / 2) * trigExp (-(1 * 1 * (1 / 3)) / 2) -
      trigExp (-1 * Complex.I / 2) * trigExp (-1 * 1 * (1 / 3) / 2)) •
      pullbackExpDiffOp 1 Complex.I
        (trigHigherOp 1 (trigExp Complex.I) (trigExp (1 / 3)) 1) = 0 := by
    rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp hsub with hsc | hzero
  · have hsc' : (trigExp (Complex.I / 2) - trigExp (-Complex.I / 2)) *
        trigExp (-(1 / 6 : ℂ)) = 0 := by
      rwa [show (1 : ℂ) * Complex.I / 2 = Complex.I / 2 by ring,
        show -(1 : ℂ) * Complex.I / 2 = -Complex.I / 2 by ring,
        show -((1 : ℂ) * 1 * (1 / 3)) / 2 = -(1 / 6 : ℂ) by norm_num,
        show -(1 : ℂ) * 1 * (1 / 3) / 2 = -(1 / 6 : ℂ) by norm_num, ← sub_mul] at hsc
    have hexp_eq : trigExp (Complex.I / 2) = trigExp (-Complex.I / 2) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hsc').resolve_right (trigExp_ne_zero _))
    have h1 : trigExp Complex.I = 1 := by
      rw [show Complex.I = Complex.I / 2 - (-Complex.I / 2) by ring, trigExp_sub, hexp_eq,
        div_self (trigExp_ne_zero _)]
    exact hq1 (by rw [h1, sub_self])
  · exact hpull_ne hzero

private def leBox {n : ℕ} (μ : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  ((Finset.range (∑ i : Fin n, μ i + 1)).biUnion
    (Finset.univ : Finset (Fin n)).piAntidiag).filter fun m ↦ ∀ i, m i ≤ μ i

private lemma mem_leBox_iff {n : ℕ} {μ m : Fin n → ℕ} :
    m ∈ leBox μ ↔ ∀ i : Fin n, m i ≤ μ i := by
  simp only [leBox, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨∑ i, m i, Nat.lt_succ_of_le (Finset.sum_le_sum fun i _ ↦ h i),
    rfl⟩, h⟩⟩

private lemma toFinsupp_mul_apply {n : ℕ} {q : ℂ} (a b : MultDiffOp n q)
    (μ : Fin n → ℕ) (z : MultRegularShiftLocus n q) :
    (a * b).toFinsupp μ z =
      ∑ m ∈ leBox μ, a.toFinsupp m z * b.toFinsupp (μ - m) (multQShiftPoint z m) := by
  induction a using ShiftDiffOp.induction_on with
  | zero => simp
  | add x y hx hy => simp [add_mul, hx, hy, add_mul, Finset.sum_add_distrib]
  | single m₁ r₁ =>
    induction b using ShiftDiffOp.induction_on with
    | zero => simp
    | add x y hx hy => simp [mul_add, hx, hy, mul_add, Finset.sum_add_distrib]
    | single m₂ r₂ =>
      classical
      rw [ShiftDiffOp.single_mul_single]
      simp only [ShiftDiffOp.toFinsupp_single, Finsupp.single_apply]
      by_cases heq : m₁ + m₂ = μ
      · subst heq
        have hm₁ : m₁ ∈ leBox (m₁ + m₂) := mem_leBox_iff.mpr fun i ↦ Nat.le_add_right _ _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← Finset.add_sum_erase _ _ hm₁]
        have hrest : ∑ m ∈ (leBox (m₁ + m₂)).erase m₁,
            (if m₁ = m then r₁ else 0) z *
              (if m₂ = m₁ + m₂ - m then r₂ else 0) (multQShiftPoint z m) = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by simp [Ne.symm (Finset.ne_of_mem_erase hm)]
        have hsub_eq : m₁ + m₂ - m₁ = m₂ := funext fun i ↦ Nat.add_sub_cancel_left _ _
        simp [hrest, hsub_eq]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
        refine (Finset.sum_eq_zero fun m hm ↦ ?_).symm
        by_cases hm₁ : m₁ = m
        · subst hm₁
          have hne₂ : m₂ ≠ μ - m₁ := fun h2 ↦ heq (funext fun i ↦ by
            have hle := mem_leBox_iff.mp hm i
            have hi := congrFun h2 i
            simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; omega)
          simp [hne₂]
        · simp [hm₁]

private def ContOp {n : ℕ} {q : ℂ} (A : ℂ → MultDiffOp n q) : Prop :=
  ∀ (μ : Fin n → ℕ) (z : MultRegularShiftLocus n q), Continuous fun t ↦ (A t).toFinsupp μ z

private lemma contOp_single {n : ℕ} {q : ℂ} (m : Fin n → ℕ)
    (c : ℂ → MultRegularShiftLocus n q → ℂ) (hc : ∀ z, Continuous fun t ↦ c t z) :
    ContOp (fun t ↦ ShiftDiffOp.single m (c t)) := fun μ z ↦ by
  simp only [ShiftDiffOp.toFinsupp_single, Finsupp.single_apply]
  split_ifs
  · exact hc z
  · exact continuous_const

private lemma contOp_finsetSum {α : Type*} {n : ℕ} {q : ℂ} (s : Finset α)
    (A : α → ℂ → MultDiffOp n q) (hA : ∀ a ∈ s, ContOp (A a)) :
    ContOp (fun t ↦ ∑ a ∈ s, A a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _; simpa using continuous_const
  | insert a s ha ih =>
    intro μ z
    simp only [Finset.sum_insert ha, ShiftDiffOp.toFinsupp_add, Finsupp.add_apply, Pi.add_apply]
    exact (hA a (Finset.mem_insert_self a s) μ z).add
      (ih (fun b hb ↦ hA b (Finset.mem_insert_of_mem hb)) μ z)

private lemma ContOp.mul {n : ℕ} {q : ℂ} {A B : ℂ → MultDiffOp n q}
    (hA : ContOp A) (hB : ContOp B) : ContOp (fun t ↦ A t * B t) := fun μ z ↦ by
  simp_rw [toFinsupp_mul_apply]
  classical
  induction leBox μ using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert m s hm ih =>
    simp_rw [Finset.sum_insert hm]
    exact ((hA m z).mul (hB (μ - m) (multQShiftPoint z m))).add ih

private lemma ContOp.smul {n : ℕ} {q : ℂ} {φ : ℂ → ℂ} (hφ : Continuous φ)
    {A : ℂ → MultDiffOp n q} (hA : ContOp A) : ContOp (fun t ↦ φ t • A t) :=
  fun μ z ↦ hφ.mul (hA μ z)

private lemma ContOp.sub {n : ℕ} {q : ℂ} {A B : ℂ → MultDiffOp n q}
    (hA : ContOp A) (hB : ContOp B) : ContOp (fun t ↦ A t - B t) :=
  fun μ z ↦ (hA μ z).sub (hB μ z)

private lemma ContOp.eq_zero_of_ne_zero {n : ℕ} {q : ℂ} {A : ℂ → MultDiffOp n q}
    (hA : ContOp A) (hne : ∀ t : ℂ, t ≠ 0 → A t = 0) (t : ℂ) : A t = 0 := by
  by_cases ht : t ≠ 0
  · exact hne t ht
  · push Not at ht; subst ht; ext μ z
    have hseq : (fun k : ℕ ↦ (A ((2⁻¹ : ℂ) ^ k)).toFinsupp μ z) = fun _ ↦ 0 :=
      funext fun k ↦ by rw [hne _ (pow_ne_zero k (by norm_num))]; rfl
    exact tendsto_nhds_unique
      (((hA μ z).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)))
      (hseq ▸ tendsto_const_nhds)

private lemma continuous_prod_finset {α : Type*} (s : Finset α) (g : α → ℂ → ℂ)
    (hg : ∀ a ∈ s, Continuous (g a)) : Continuous (fun t ↦ ∏ a ∈ s, g a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma contOp_trigRuijsenaarsOp (n : ℕ) (q : ℂ) (r : ℕ) :
    ContOp (fun t ↦ trigRuijsenaarsOp n q t r) :=
  contOp_finsetSum _ _ fun I _ ↦ contOp_single _ _ fun z ↦ by
    simp only [trigRuijsenaarsCoeff_apply]
    exact (continuous_pow _).mul (continuous_prod_finset I _ fun _ _ ↦
      continuous_prod_finset _ _ fun _ _ ↦
        (((continuous_id.mul continuous_const).sub continuous_const).mul continuous_const))

private lemma contOp_trigHigherOp (n : ℕ) (q : ℂ) (l : ℕ) :
    ContOp (fun t ↦ trigHigherOp n q t l) :=
  contOp_finsetSum _ _ fun μ _ ↦ contOp_single _ _ fun z ↦ by
    simp only [trigHigherCoeff_apply, TauCeti.qPochhammer_def]
    exact continuous_const.mul (continuous_prod_finset _ _ fun _ _ ↦
      continuous_prod_finset _ _ fun _ _ ↦
        (continuous_prod_finset _ _ fun _ _ ↦ continuous_const.sub
          (((continuous_id.mul continuous_const).mul continuous_const).mul continuous_const)).mul
        continuous_const)

/-- **Pairwise commutativity of multiplicative Macdonald--Ruijsenaars operators**: for any
$q \ne 0$, $t \in \mathbb{C}$, and $r, s \in \mathbb{N}$,
$\mathcal{D}_r^z \mathcal{D}_s^z = \mathcal{D}_s^z \mathcal{D}_r^z$. -/
theorem trigRuijsenaarsOp_mul_comm {n : ℕ} {q : ℂ} (hq0 : q ≠ 0) (t : ℂ) (r s : ℕ) :
    trigRuijsenaarsOp n q t r * trigRuijsenaarsOp n q t s =
      trigRuijsenaarsOp n q t s * trigRuijsenaarsOp n q t r := by
  rw [← sub_eq_zero]
  refine ContOp.eq_zero_of_ne_zero
    (((contOp_trigRuijsenaarsOp n q r).mul (contOp_trigRuijsenaarsOp n q s)).sub
      ((contOp_trigRuijsenaarsOp n q s).mul (contOp_trigRuijsenaarsOp n q r)))
    (fun t' ht' ↦ ?_) t
  rw [sub_eq_zero]
  let δ : ℂ := Complex.log q / (2 * ↑Real.pi * Complex.I)
  let κ : ℂ := Complex.log t' / (2 * ↑Real.pi * Complex.I)
  rw [← trigExp_log_div q hq0, ← trigExp_log_div t' ht']
  change trigRuijsenaarsOp n (trigExp δ) (trigExp κ) r *
      trigRuijsenaarsOp n (trigExp δ) (trigExp κ) s =
    trigRuijsenaarsOp n (trigExp δ) (trigExp κ) s *
      trigRuijsenaarsOp n (trigExp δ) (trigExp κ) r
  apply pullbackExpDiffOp_injective n δ
  rw [map_mul, map_mul]
  have hcomm := ruijsenaarsOp_mul_comm isHirotaEntire_trigTheta (n := n) δ κ r s
  rw [ruijsenaarsOp_trigTheta_eq, ruijsenaarsOp_trigTheta_eq, smul_mul_smul_comm,
    smul_mul_smul_comm, mul_comm (trigExp (-((s : ℂ) * ((n - 1 : ℕ) : ℂ) * κ) / 2))] at hcomm
  exact (smul_right_inj (mul_ne_zero (trigExp_ne_zero _) (trigExp_ne_zero _))).mp hcomm

/-- **Commutativity of the multiplicative Macdonald--Ruijsenaars subalgebra
$\mathbb{C}[\mathcal{D}_1^z, \ldots, \mathcal{D}_n^z]$** for any $q \ne 0$ and
$t \in \mathbb{C}$. -/
theorem trigRuijsenaarsSubalgebra_mul_comm {n : ℕ} {q : ℂ} (hq0 : q ≠ 0) (t : ℂ)
    {A B : MultDiffOp n q}
    (hA : A ∈ trigRuijsenaarsSubalgebra n q t)
    (hB : B ∈ trigRuijsenaarsSubalgebra n q t) :
    A * B = B * A := by
  rw [trigRuijsenaarsSubalgebra_def] at hA hB
  let S := Set.range fun r : Fin n ↦ trigRuijsenaarsOp n q t (r.1 + 1)
  have hgen_comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩; exact trigRuijsenaarsOp_mul_comm hq0 t (r.1 + 1) (s.1 + 1)
  have hcentral_gen : ∀ x ∈ S, ∀ b ∈ Algebra.adjoin ℂ S, x * b = b * x := by
    intro x hx b hb
    induction hb using Algebra.adjoin_induction with
    | mem y hy => exact hgen_comm x hx y hy
    | algebraMap c => exact (Algebra.commutes c x).symm
    | add y z _ _ hy hz => rw [mul_add, add_mul, hy, hz]
    | mul y z _ _ hy hz => rw [← mul_assoc, hy, mul_assoc, hz, ← mul_assoc]
  induction hA using Algebra.adjoin_induction with
  | mem x hx => exact hcentral_gen x hx B hB
  | algebraMap c => exact Algebra.commutes c B
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- **Trigonometric Wronski-type recurrence relation**: for any $q \ne 0$ with $1 - q^m \ne 0$
($1 \le m \le l$), any $t \in \mathbb{C}$, and any $l \ge 1$,
$$\sum_{r=0}^l (-1)^r (1 - t^r q^{l - r})\, \mathcal{D}_r^z\, \mathcal{H}_{l - r}^z = 0.$$ -/
theorem trig_wronski_recurrence {n : ℕ} {q : ℂ} (hq0 : q ≠ 0) (t : ℂ) {l : ℕ} (hl : 1 ≤ l)
    (hq : ∀ m : ℕ, 1 ≤ m → m ≤ l → 1 - q ^ m ≠ 0) :
    ∑ r ∈ Finset.range (l + 1),
      (-1 : ℂ) ^ r • ((1 - t ^ r * q ^ (l - r)) •
        (trigRuijsenaarsOp n q t r * trigHigherOp n q t (l - r))) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      simp [trigHigherOp_def]
    · simp [trigRuijsenaarsOp_gt 0 q t hr_pos]
  · have hn : 1 ≤ n := hn_pos
    refine ContOp.eq_zero_of_ne_zero
      (contOp_finsetSum (Finset.range (l + 1)) _ fun r _ ↦ ContOp.smul continuous_const
        (ContOp.smul (continuous_const.sub ((continuous_pow r).mul continuous_const))
          ((contOp_trigRuijsenaarsOp n q r).mul (contOp_trigHigherOp n q (l - r)))))
      (fun t' ht' ↦ ?_) t
    let δ : ℂ := Complex.log q / (2 * ↑Real.pi * Complex.I)
    let κ : ℂ := Complex.log t' / (2 * ↑Real.pi * Complex.I)
    have hδ_exp : trigExp δ = q := trigExp_log_div q hq0
    have hκ_exp : trigExp κ = t' := trigExp_log_div t' ht'
    have hδ_ne : ∀ m : ℕ, 1 ≤ m → m ≤ l → trigTheta ((m : ℂ) * δ) ≠ 0 := fun m hm1 hm2 ↦ by
      rw [trigTheta_ne_zero_iff, trigExp_natMul, hδ_exp]
      exact fun h1 ↦ hq m hm1 hm2 (by rw [h1, sub_self])
    have hrec := wronski_recurrence isHirotaEntire_trigTheta (n := n) δ κ hl hδ_ne
    rw [← hδ_exp, ← hκ_exp]
    let c₀ : ℂ := -trigExp (-((l : ℂ) * (n : ℂ) * κ) / 2)
    have hc₀_ne : c₀ ≠ 0 := neg_ne_zero.mpr (trigExp_ne_zero _)
    have hterm_eq : ∀ r ∈ Finset.range (l + 1),
        (-1 : ℂ) ^ r •
          (trigTheta ((r : ℂ) * κ + ((l - r : ℕ) : ℂ) * δ) •
            (ruijsenaarsOp trigTheta n δ κ r * higherRuijsenaarsOp trigTheta n δ κ (l - r))) =
        c₀ • pullbackExpDiffOp n δ
          ((-1 : ℂ) ^ r • ((1 - trigExp κ ^ r * trigExp δ ^ (l - r)) •
            (trigRuijsenaarsOp n (trigExp δ) (trigExp κ) r *
              trigHigherOp n (trigExp δ) (trigExp κ) (l - r)))) := by
      intro r hr
      have hr_le : r ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      rw [ruijsenaarsOp_trigTheta_eq, higherRuijsenaarsOp_trigTheta_eq,
        trigTheta_eq_neg_half_mul, trigExp_add, trigExp_natMul, trigExp_natMul,
        smul_mul_smul_comm, map_smul, map_smul, map_mul, smul_smul, smul_smul, smul_smul,
        smul_smul]
      congr 1
      have hexp_combine :
          trigExp (-((r : ℂ) * κ + ((l - r : ℕ) : ℂ) * δ) / 2) *
            trigExp (-((r : ℂ) * ((n - 1 : ℕ) : ℂ) * κ) / 2) *
            (trigExp (((l - r : ℕ) : ℂ) * δ / 2) *
              trigExp (-(((l - r : ℕ) : ℂ) * (n : ℂ) * κ) / 2)) =
          trigExp (-((l : ℂ) * (n : ℂ) * κ) / 2) := by
        rw [← mul_assoc, ← trigExp_add, ← trigExp_add, ← trigExp_add]; congr 1
        have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
        have hrl : ((l - r : ℕ) : ℂ) = (l : ℂ) - (r : ℂ) := Nat.cast_sub hr_le
        rw [hn1, hrl]; ring
      dsimp only [c₀]
      linear_combination
        (-1 : ℂ) ^ r * (-1) * (1 - trigExp κ ^ r * trigExp δ ^ (l - r)) * hexp_combine
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.smul_sum, ← map_sum] at hrec
    exact pullbackExpDiffOp_injective n δ
      ((map_zero (pullbackExpDiffOp n δ)).symm ▸ (smul_eq_zero.mp hrec).resolve_left hc₀_ne)

/-- Antidiagonal formulation of `trig_wronski_recurrence` matching
$\sum_{r + s = l} (-1)^r (1 - t^r q^s) \mathcal{D}_r^z \mathcal{H}_s^z = 0$. -/
theorem trig_wronski_recurrence_antidiagonal {n : ℕ} {q : ℂ} (hq0 : q ≠ 0) (t : ℂ) {l : ℕ}
    (hl : 1 ≤ l) (hq : ∀ m : ℕ, 1 ≤ m → m ≤ l → 1 - q ^ m ≠ 0) :
    ∑ rs ∈ Finset.antidiagonal l,
      (-1 : ℂ) ^ rs.1 • ((1 - t ^ rs.1 * q ^ rs.2) •
        (trigRuijsenaarsOp n q t rs.1 * trigHigherOp n q t rs.2)) = 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r s ↦ (-1 : ℂ) ^ r • ((1 - t ^ r * q ^ s) •
      (trigRuijsenaarsOp n q t r * trigHigherOp n q t s)))]
  exact trig_wronski_recurrence hq0 t hl hq

/-- **Subalgebra membership $\mathcal{H}_l^z \in \mathbb{C}[\mathcal{D}_1^z, \ldots,
\mathcal{D}_n^z]$** for any $q \ne 0$ with $1 - q^m \ne 0$ ($1 \le m \le l$) and any
$t \in \mathbb{C}$. -/
theorem trigHigherOp_mem_trigRuijsenaarsSubalgebra {n : ℕ} {q : ℂ} (hq0 : q ≠ 0) (t : ℂ) (l : ℕ)
    (hq : ∀ m : ℕ, 1 ≤ m → m ≤ l → 1 - q ^ m ≠ 0) :
    trigHigherOp n q t l ∈ trigRuijsenaarsSubalgebra n q t := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rcases l with _ | m
    · rw [trigHigherOp_zero]; exact Subalgebra.one_mem _
    · have hrec := trig_wronski_recurrence hq0 (n := n) t (Nat.succ_pos m) hq
      rw [Finset.sum_range_succ'] at hrec
      simp only [Nat.sub_zero, pow_zero, one_smul, one_mul, trigRuijsenaarsOp_zero] at hrec
      have hc0 : 1 - q ^ (m + 1) ≠ 0 := hq (m + 1) (Nat.succ_pos m) le_rfl
      have hsolve : trigHigherOp n q t (m + 1) =
          -(1 - q ^ (m + 1))⁻¹ •
            ∑ r ∈ Finset.range (m + 1),
              (-1 : ℂ) ^ (r + 1) • ((1 - t ^ (r + 1) * q ^ (m + 1 - (r + 1))) •
                (trigRuijsenaarsOp n q t (r + 1) *
                  trigHigherOp n q t (m + 1 - (r + 1)))) := by
        rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hrec, smul_smul,
          inv_mul_cancel₀ hc0, one_smul]
      rw [hsolve]
      refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun r _ ↦ ?_) _
      refine Subalgebra.smul_mem _ (Subalgebra.smul_mem _ ?_ _) _
      refine Subalgebra.mul_mem _ (trigRuijsenaarsOp_mem_trigRuijsenaarsSubalgebra n q t (r + 1)) ?_
      exact ih _ (by omega) fun k hk1 hk2 ↦ hq k hk1 (by omega)

/-- **Commutativity $\mathcal{D}_r^z \mathcal{H}_s^z = \mathcal{H}_s^z \mathcal{D}_r^z$** for any
$q \ne 0$ with $1 - q^m \ne 0$ ($1 \le m \le s$) and any $t \in \mathbb{C}$. -/
theorem trigRuijsenaarsOp_mul_trigHigherOp_comm {n : ℕ} {q : ℂ} (hq0 : q ≠ 0) (t : ℂ)
    (r s : ℕ) (hq : ∀ m : ℕ, 1 ≤ m → m ≤ s → 1 - q ^ m ≠ 0) :
    trigRuijsenaarsOp n q t r * trigHigherOp n q t s =
      trigHigherOp n q t s * trigRuijsenaarsOp n q t r :=
  trigRuijsenaarsSubalgebra_mul_comm hq0 t
    (trigRuijsenaarsOp_mem_trigRuijsenaarsSubalgebra n q t r)
    (trigHigherOp_mem_trigRuijsenaarsSubalgebra hq0 t s hq)

/-- **Pairwise commutativity $\mathcal{H}_r^z \mathcal{H}_s^z = \mathcal{H}_s^z \mathcal{H}_r^z$**
for any $q \ne 0$ with $1 - q^m \ne 0$ ($1 \le m \le \max(r, s)$) and any $t \in \mathbb{C}$. -/
theorem trigHigherOp_mul_comm {n : ℕ} {q : ℂ} (hq0 : q ≠ 0) (t : ℂ)
    (r s : ℕ) (hq : ∀ m : ℕ, 1 ≤ m → m ≤ max r s → 1 - q ^ m ≠ 0) :
    trigHigherOp n q t r * trigHigherOp n q t s =
      trigHigherOp n q t s * trigHigherOp n q t r :=
  trigRuijsenaarsSubalgebra_mul_comm hq0 t
    (trigHigherOp_mem_trigRuijsenaarsSubalgebra hq0 t r
      fun m hm1 hm2 ↦ hq m hm1 (hm2.trans (le_max_left r s)))
    (trigHigherOp_mem_trigRuijsenaarsSubalgebra hq0 t s
      fun m hm1 hm2 ↦ hq m hm1 (hm2.trans (le_max_right r s)))

/-! ### 4. Formal generating series and $q$-difference functional equation -/

/-- Formal generating series $\mathcal{D}^z(u) = \sum_{r=0}^\infty (-u)^r \mathcal{D}_r^z$ in
`PowerSeries (MultDiffOp n q)`. -/
noncomputable def trigRuijsenaarsGenSeries (n : ℕ) (q t : ℂ) : PowerSeries (MultDiffOp n q) :=
  PowerSeries.mk fun r ↦ (-1 : ℂ) ^ r • trigRuijsenaarsOp n q t r

/-- Definitional expansion of `trigRuijsenaarsGenSeries`. -/
theorem trigRuijsenaarsGenSeries_def (n : ℕ) (q t : ℂ) :
    trigRuijsenaarsGenSeries n q t =
      PowerSeries.mk fun r ↦ (-1 : ℂ) ^ r • trigRuijsenaarsOp n q t r := by rfl

/-- Coefficient extraction for `trigRuijsenaarsGenSeries`. -/
@[simp, grind =] theorem coeff_trigRuijsenaarsGenSeries (n : ℕ) (q t : ℂ) (r : ℕ) :
    PowerSeries.coeff r (trigRuijsenaarsGenSeries n q t) =
      (-1 : ℂ) ^ r • trigRuijsenaarsOp n q t r := by simp [trigRuijsenaarsGenSeries_def]

/-- Finite polynomial truncation $\mathcal{D}^z(u) = \sum_{r=0}^n (-u)^r \mathcal{D}_r^z$ in
`PowerSeries (MultDiffOp n q)`. -/
theorem trigRuijsenaarsGenSeries_eq_sum_range (n : ℕ) (q t : ℂ) :
    trigRuijsenaarsGenSeries n q t = ∑ r ∈ Finset.range (n + 1),
      PowerSeries.C ((-1 : ℂ) ^ r • trigRuijsenaarsOp n q t r) * PowerSeries.X ^ r := by
  ext m; rw [coeff_trigRuijsenaarsGenSeries, map_sum]
  have hterm : ∀ r : ℕ,
      PowerSeries.coeff m
          (PowerSeries.C ((-1 : ℂ) ^ r • trigRuijsenaarsOp n q t r) * PowerSeries.X ^ r) =
        if m = r then (-1 : ℂ) ^ r • trigRuijsenaarsOp n q t r else 0 := fun r ↦ by
    rw [← PowerSeries.monomial_zero_eq_C_apply, PowerSeries.X_pow_eq,
      PowerSeries.monomial_mul_monomial, zero_add, mul_one, PowerSeries.coeff_monomial]
  simp_rw [hterm, Finset.sum_ite_eq]; split_ifs with hmem
  · rfl
  · rw [Finset.mem_range, not_lt] at hmem; rw [trigRuijsenaarsOp_gt n q t hmem, smul_zero]

/-- Subset-sum expansion of $\mathcal{D}^z(u)$ over all $I \subseteq \{1, \ldots, n\}$ with the
$(-u)^{|I|}$ factor explicit. -/
theorem trigRuijsenaarsGenSeries_eq_sum_powerset (n : ℕ) (q t : ℂ) :
    trigRuijsenaarsGenSeries n q t =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
        PowerSeries.C ((-1 : ℂ) ^ I.card •
          ShiftDiffOp.single (indicatorVec I) (trigRuijsenaarsCoeff t q I)) *
        PowerSeries.X ^ I.card := by
  rw [trigRuijsenaarsGenSeries_eq_sum_range]
  have hmaps : ∀ I ∈ (Finset.univ : Finset (Fin n)).powerset, I.card ∈ Finset.range (n + 1) :=
    fun I _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (I.card_le_univ.trans_eq (Finset.card_fin n)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfib : (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card = r) =
      (Finset.univ : Finset (Fin n)).powersetCard r := by ext I; simp [Finset.mem_powersetCard]
  rw [hfib, trigRuijsenaarsOp_def, Finset.smul_sum, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2]

/-- Counterexample at $n = 2$, $q = 1 / 2$, $t = 1 / 3$ showing that omitting $(-u)^{|I|}$ in the
subset-sum formula for $\mathcal{D}^z(u)$ yields a different formal power series. -/
theorem not_trigRuijsenaarsGenSeries_eq_sum_powerset_unweighted :
    trigRuijsenaarsGenSeries 2 (1 / 2) (1 / 3) ≠
      ∑ I ∈ (Finset.univ : Finset (Fin 2)).powerset,
        PowerSeries.C
          (ShiftDiffOp.single (indicatorVec I) (trigRuijsenaarsCoeff (1 / 3) (1 / 2) I) :
            MultDiffOp 2 (1 / 2)) := by
  intro hbad
  have hc := congrArg (PowerSeries.coeff 2) hbad
  rw [coeff_trigRuijsenaarsGenSeries, map_sum] at hc
  have hrhs : (∑ I ∈ (Finset.univ : Finset (Fin 2)).powerset,
      PowerSeries.coeff 2 (PowerSeries.C
        (ShiftDiffOp.single (indicatorVec I) (trigRuijsenaarsCoeff (1 / 3) (1 / 2) I) :
          MultDiffOp 2 (1 / 2)))) = 0 :=
    Finset.sum_eq_zero fun I _ ↦ by rw [PowerSeries.coeff_C]; simp
  have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
    ext I; rw [Finset.mem_powersetCard, Finset.mem_singleton]
    exact ⟨fun ⟨_, hcI⟩ ↦ Finset.eq_univ_of_card I (by simpa using hcI),
      fun hI ↦ ⟨Finset.subset_univ _, by simp [hI]⟩⟩
  rw [hrhs, trigRuijsenaarsOp_def, hpow, Finset.sum_singleton] at hc
  obtain ⟨z₀, hz₀⟩ := nonempty_multRegularShiftLocus (n := 2) (by norm_num : (1 / 2 : ℂ) ≠ 0)
  have hev := congrFun (DFunLike.congr_fun (congrArg ShiftDiffOp.toFinsupp hc)
    (indicatorVec (Finset.univ : Finset (Fin 2)))) ⟨z₀, hz₀⟩
  simp only [ShiftDiffOp.smul_single, ShiftDiffOp.toFinsupp_single, Finsupp.single_eq_same,
    Pi.smul_apply, smul_eq_mul, trigRuijsenaarsCoeff_apply, Finset.card_univ, Fintype.card_fin,
    Nat.choose_self, pow_one, sdiff_self, bot_eq_empty, Finset.prod_empty,
    Finset.prod_const_one, mul_one, ShiftDiffOp.toFinsupp_zero, Finsupp.coe_zero, Pi.zero_apply]
    at hev
  norm_num at hev

/-- Formal generating series $\mathcal{H}^z(u) = \sum_{l=0}^\infty u^l \mathcal{H}_l^z$ in
`PowerSeries (MultDiffOp n q)`. -/
noncomputable def trigHigherGenSeries (n : ℕ) (q t : ℂ) : PowerSeries (MultDiffOp n q) :=
  PowerSeries.mk fun l ↦ trigHigherOp n q t l

/-- Definitional expansion of `trigHigherGenSeries`. -/
theorem trigHigherGenSeries_def (n : ℕ) (q t : ℂ) :
    trigHigherGenSeries n q t = PowerSeries.mk fun l ↦ trigHigherOp n q t l := by rfl

/-- Coefficient extraction for `trigHigherGenSeries`. -/
@[simp, grind =] theorem coeff_trigHigherGenSeries (n : ℕ) (q t : ℂ) (l : ℕ) :
    PowerSeries.coeff l (trigHigherGenSeries n q t) = trigHigherOp n q t l := by
  simp [trigHigherGenSeries_def]

/-- Parameter rescaling $F(u) \mapsto F(c u)$ on `PowerSeries (MultDiffOp n q)`. -/
noncomputable def rescalePowerSeries {n : ℕ} {q : ℂ} (c : ℂ)
    (F : PowerSeries (MultDiffOp n q)) : PowerSeries (MultDiffOp n q) :=
  PowerSeries.mk fun k ↦ c ^ k • PowerSeries.coeff k F

/-- Definitional expansion of `rescalePowerSeries`. -/
theorem rescalePowerSeries_def {n : ℕ} {q : ℂ} (c : ℂ) (F : PowerSeries (MultDiffOp n q)) :
    rescalePowerSeries c F = PowerSeries.mk fun k ↦ c ^ k • PowerSeries.coeff k F := by rfl

/-- Coefficient extraction for `rescalePowerSeries`. -/
@[simp, grind =] theorem coeff_rescalePowerSeries {n : ℕ} {q : ℂ} (c : ℂ)
    (F : PowerSeries (MultDiffOp n q)) (k : ℕ) :
    PowerSeries.coeff k (rescalePowerSeries c F) = c ^ k • PowerSeries.coeff k F := by
  simp [rescalePowerSeries_def]

/-- **Equivalence between the formal generating-series $q$-difference equation
$\mathcal{D}^z(u)\mathcal{H}^z(u) = \mathcal{D}^z(tu)\mathcal{H}^z(qu)$ and the trigonometric
Wronski recurrence**. -/
theorem trigGenSeries_qdiff_iff_wronski (n : ℕ) (q t : ℂ) :
    trigRuijsenaarsGenSeries n q t * trigHigherGenSeries n q t =
      rescalePowerSeries t (trigRuijsenaarsGenSeries n q t) *
        rescalePowerSeries q (trigHigherGenSeries n q t) ↔
    ∀ l : ℕ, 1 ≤ l → ∑ r ∈ Finset.range (l + 1),
      (-1 : ℂ) ^ r • ((1 - t ^ r * q ^ (l - r)) •
        (trigRuijsenaarsOp n q t r * trigHigherOp n q t (l - r))) = 0 := by
  rw [PowerSeries.ext_iff]
  have hcoeff_eq : ∀ l : ℕ,
      (PowerSeries.coeff l (trigRuijsenaarsGenSeries n q t * trigHigherGenSeries n q t) =
        PowerSeries.coeff l (rescalePowerSeries t (trigRuijsenaarsGenSeries n q t) *
          rescalePowerSeries q (trigHigherGenSeries n q t))) ↔
      ∑ r ∈ Finset.range (l + 1), (-1 : ℂ) ^ r • ((1 - t ^ r * q ^ (l - r)) •
        (trigRuijsenaarsOp n q t r * trigHigherOp n q t (l - r))) = 0 := fun l ↦ by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp only [coeff_trigRuijsenaarsGenSeries, coeff_trigHigherGenSeries, coeff_rescalePowerSeries]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun r s ↦ ((-1 : ℂ) ^ r • trigRuijsenaarsOp n q t r) * trigHigherOp n q t s),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun r s ↦ (t ^ r • (-1 : ℂ) ^ r • trigRuijsenaarsOp n q t r) *
          (q ^ s • trigHigherOp n q t s)), ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Iff.of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun r _ ↦ ?_))
    rw [smul_mul_assoc, smul_mul_smul_comm, smul_mul_assoc, sub_smul, one_smul, smul_sub,
      smul_smul, smul_smul]; congr 2; ring
  refine ⟨fun h l _ ↦ (hcoeff_eq l).mp (h l), fun h l ↦ ?_⟩
  rcases l with _ | m
  · simp [PowerSeries.coeff_mul]
  · exact (hcoeff_eq (m + 1)).mpr (h (m + 1) (Nat.succ_pos m))

/-- **Formal generating-series $q$-difference identity
$\mathcal{D}^z(u)\mathcal{H}^z(u) = \mathcal{D}^z(tu)\mathcal{H}^z(qu)$** when $q \ne 0$ and
$1 - q^m \ne 0$ for all $m \ge 1$. -/
theorem trigGenSeries_qdiff_eq {n : ℕ} {q : ℂ} (hq0 : q ≠ 0) (t : ℂ)
    (hq : ∀ m : ℕ, 1 ≤ m → 1 - q ^ m ≠ 0) :
    trigRuijsenaarsGenSeries n q t * trigHigherGenSeries n q t =
      rescalePowerSeries t (trigRuijsenaarsGenSeries n q t) *
        rescalePowerSeries q (trigHigherGenSeries n q t) :=
  (trigGenSeries_qdiff_iff_wronski n q t).mpr fun _ hl ↦
    trig_wronski_recurrence hq0 t hl fun m hm _ ↦ hq m hm

/-- Specialization of `trigGenSeries_qdiff_eq` to the open punctured unit disc $0 < \|q\| < 1$. -/
theorem trigGenSeries_qdiff_eq_of_norm_lt_one {n : ℕ} {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (t : ℂ) :
    trigRuijsenaarsGenSeries n q t * trigHigherGenSeries n q t =
      rescalePowerSeries t (trigRuijsenaarsGenSeries n q t) *
        rescalePowerSeries q (trigHigherGenSeries n q t) :=
  trigGenSeries_qdiff_eq hq0 t fun m hm ↦ sub_ne_zero.mpr fun h1 ↦ by
    have hp := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.ne_of_gt hm)
    rw [← norm_pow, ← h1, norm_one] at hp; exact lt_irrefl _ hp

end Papers.arxiv_2012_03135
