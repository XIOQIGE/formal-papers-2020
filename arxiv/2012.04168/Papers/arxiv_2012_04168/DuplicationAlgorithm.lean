module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Crespo, Salomón Rebollo-perdomo,
   Jorge L. Zapata, "Addition theorems for Ck real functions and applications in ordinary
   differential equations", arXiv:2012.04168, https://arxiv.org/abs/2012.04168. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2012_04168.AdditionDomain
public import TauCeti.Analysis.Calculus.Taylor.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Duplication Algorithm and Convergence Analysis

This module formalizes Section 3.2 of Crespo, Rebollo-Perdomo, and Zapata (`arXiv:2012.04168v1`),
introducing the dyadic partition polygonal interpolants `P_n`, `P_n^{m_1, m_2}`, and `\hat{x}`,
the auxiliary quadratic polygonal approximation bound `|P_n(t) - x(t)| ≤ (M_2 / 8) (r / 2^n)^2`,
iterative Lipschitz error propagation for exact and Taylor-approximated double-angle formulas,
repaired uniform convergence theorems with explicit Taylor-order scaling on local intervals, a sharp
counterexample showing that fixed Taylor orders `(m_1, m_2) = (1, 1)` fail to converge uniformly,
and concrete convergence witnesses on `Real.exp` and the rational Riccati solution
`x(t) = 1 / (1 - t)`.

## Main declarations

- `dyadicGrid`, `piecewiseLinearOnGrid`: uniform `2^n`-subinterval dyadic grid on `[a, b]` and
  piecewise-linear nodal interpolation.
- `exactPolygonalInterp`, `duplicationPolygonalApprox`, `exactDuplicationPolygonalApprox`: the
  auxiliary polygonal interpolant `P_n`, the approximate duplication interpolant `P_n^{m_1, m_2}`,
  and the exact-`R` duplication interpolant.
- `dyadicGrid_div_two_pow_mem_Icc`: grid contraction into any neighborhood `[-r₀, r₀]` of `0`.
- `exactPolygonalInterp_sub_le`, `tendstoUniformlyOn_exactPolygonalInterp`: quadratic error bound
  and uniform convergence of `P_n` to `x` on `[a, b]`.
- `duplicationPolygonalApprox_sub_le`, `iterate_lipschitz_error_bound`,
  `exactDuplicationPolygonalApprox_converges`, `duplicationPolygonalApprox_joint_converges`:
  triangle decomposition, `n`-step Lipschitz error propagation, and uniform `O((r / 2^n)^2)`
  convergence under joint Taylor-order growth.
- `duplicationPolygonalApprox_counterexample`: explicit rational counterexample `x(t) = 1 / (1 - t)`
  on `[0, 1 / 2]` with `(m₁, m₂) = (1, 1)` where the error at `t = 1 / 2` stays `1 / 2` and
  uniform convergence fails.
- `iterate_doubleAngle_eq`, `duplicationPolygonalApprox_converges_of_two_pow_le`,
  `exp_duplicationPolygonalApprox_witness`, `toy_exactDuplicationPolygonalApprox_witness`:
  domain-local `n`-fold duplication identity, geometric fixed-`m₁` convergence corollary, and
  concrete exponential and rational convergence witnesses.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_04168

/-! ### Dyadic Grid and Piecewise-Linear Polygonal Interpolation -/

/-- The `i`-th node `t_i = a + i * ((b - a) / 2^n)` of the uniform `2^n`-subinterval dyadic
partition of `[a, b]`. -/
noncomputable def dyadicGrid (a b : ℝ) (n i : ℕ) : ℝ :=
  a + (i : ℝ) * ((b - a) / (2 : ℝ) ^ n)

theorem dyadicGrid_def :
    dyadicGrid = fun a b n (i : ℕ) ↦ a + (i : ℝ) * ((b - a) / (2 : ℝ) ^ n) := by
  delta dyadicGrid
  rfl

@[simp]
theorem dyadicGrid_apply (a b : ℝ) (n i : ℕ) :
    dyadicGrid a b n i = a + (i : ℝ) * ((b - a) / (2 : ℝ) ^ n) := by
  rw [dyadicGrid_def]

theorem dyadicGrid_zero (a b : ℝ) (n : ℕ) : dyadicGrid a b n 0 = a := by
  simp

theorem dyadicGrid_two_pow (a b : ℝ) (n : ℕ) : dyadicGrid a b n (2 ^ n) = b := by
  simp only [dyadicGrid_apply, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2]
  ring

theorem dyadicGrid_succ_sub (a b : ℝ) (n i : ℕ) :
    dyadicGrid a b n (i + 1) - dyadicGrid a b n i = (b - a) / (2 : ℝ) ^ n := by
  simp only [dyadicGrid_apply, Nat.cast_add, Nat.cast_one]
  ring

theorem dyadicGrid_sub_succ (a b : ℝ) (n i : ℕ) :
    dyadicGrid a b n i - dyadicGrid a b n (i + 1) = -((b - a) / (2 : ℝ) ^ n) := by
  linarith [dyadicGrid_succ_sub a b n i]

theorem dyadicGrid_lt_succ {a b : ℝ} (hab : a < b) (n i : ℕ) :
    dyadicGrid a b n i < dyadicGrid a b n (i + 1) := by
  have hpos : 0 < (b - a) / (2 : ℝ) ^ n :=
    div_pos (sub_pos.mpr hab) (pow_pos (by norm_num) n)
  linarith [dyadicGrid_succ_sub a b n i]

theorem dyadicGrid_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) {i : ℕ} (hi : i ≤ 2 ^ n) :
    dyadicGrid a b n i ∈ Set.Icc a b := by
  have hstep : 0 ≤ (b - a) / (2 : ℝ) ^ n :=
    div_nonneg (sub_nonneg.mpr hab) (pow_nonneg (by norm_num) n)
  have hiR : (i : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hi
  refine ⟨?_, ?_⟩
  · simp only [dyadicGrid_apply]
    nlinarith
  · simp only [dyadicGrid_apply]
    have hmul : (i : ℝ) * ((b - a) / (2 : ℝ) ^ n) ≤ (2 : ℝ) ^ n * ((b - a) / (2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_right hiR hstep
    have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hprod : (2 : ℝ) ^ n * ((b - a) / (2 : ℝ) ^ n) = b - a := by
      field_simp [h2]
    linarith

theorem abs_dyadicGrid_le {a b : ℝ} (hab : a ≤ b) (n : ℕ) {i : ℕ} (hi : i ≤ 2 ^ n) :
    |dyadicGrid a b n i| ≤ max |a| |b| := by
  rcases dyadicGrid_mem_Icc hab n hi with ⟨h1, h2⟩
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have ha : -max |a| |b| ≤ a := by
      linarith [neg_abs_le a, le_max_left |a| |b|]
    linarith
  · have hb : b ≤ max |a| |b| := le_trans (le_abs_self b) (le_max_right |a| |b|)
    linarith

theorem abs_dyadicGrid_le_sub {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc a b) (n : ℕ)
    {i : ℕ} (hi : i ≤ 2 ^ n) :
    |dyadicGrid a b n i| ≤ b - a := by
  have hab : a ≤ b := le_trans h0.1 h0.2
  rcases dyadicGrid_mem_Icc hab n hi with ⟨h1, h2⟩
  rw [abs_le]
  refine ⟨by linarith [h0.2], by linarith [h0.1]⟩

/-- Piecewise-linear interpolation of nodal values `vals : ℕ → ℝ` on the uniform `2^n`-subinterval
dyadic grid of `[a, b]`. -/
noncomputable def piecewiseLinearOnGrid (a b : ℝ) (n : ℕ) (vals : ℕ → ℝ) (t : ℝ) : ℝ :=
  let i := min (2 ^ n - 1) ⌊(t - a) / ((b - a) / (2 : ℝ) ^ n)⌋₊
  let ti := dyadicGrid a b n i
  let ti1 := dyadicGrid a b n (i + 1)
  vals i * ((t - ti1) / (ti - ti1)) + vals (i + 1) * ((ti - t) / (ti - ti1))

theorem piecewiseLinearOnGrid_def :
    piecewiseLinearOnGrid = fun a b n vals t ↦
      let i := min (2 ^ n - 1) ⌊(t - a) / ((b - a) / (2 : ℝ) ^ n)⌋₊
      let ti := dyadicGrid a b n i
      let ti1 := dyadicGrid a b n (i + 1)
      vals i * ((t - ti1) / (ti - ti1)) + vals (i + 1) * ((ti - t) / (ti - ti1)) := by
  delta piecewiseLinearOnGrid
  rfl

@[simp]
theorem piecewiseLinearOnGrid_apply (a b : ℝ) (n : ℕ) (vals : ℕ → ℝ) (t : ℝ) :
    piecewiseLinearOnGrid a b n vals t =
      let i := min (2 ^ n - 1) ⌊(t - a) / ((b - a) / (2 : ℝ) ^ n)⌋₊
      let ti := dyadicGrid a b n i
      let ti1 := dyadicGrid a b n (i + 1)
      vals i * ((t - ti1) / (ti - ti1)) + vals (i + 1) * ((ti - t) / (ti - ti1)) := by
  rw [piecewiseLinearOnGrid_def]

private theorem gridIndex_succ_le (n : ℕ) (t a b : ℝ) :
    min (2 ^ n - 1) ⌊(t - a) / ((b - a) / (2 : ℝ) ^ n)⌋₊ + 1 ≤ 2 ^ n := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hle : min (2 ^ n - 1) ⌊(t - a) / ((b - a) / (2 : ℝ) ^ n)⌋₊ ≤ 2 ^ n - 1 := min_le_left _ _
  omega

private theorem mem_Icc_dyadicGrid_gridIndex {a b : ℝ} (hab : a < b) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    let i := min (2 ^ n - 1) ⌊(t - a) / ((b - a) / (2 : ℝ) ^ n)⌋₊
    t ∈ Set.Icc (dyadicGrid a b n i) (dyadicGrid a b n (i + 1)) := by
  intro i
  set h : ℝ := (b - a) / (2 : ℝ) ^ n
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (pow_pos (by norm_num) n)
  set q : ℝ := (t - a) / h
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr ht.1) hh.le
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hq_top : q ≤ ((2 ^ n : ℕ) : ℝ) := by
    simp only [q, h, Nat.cast_pow, Nat.cast_ofNat]
    have hdiv : (t - a) / ((b - a) / (2 : ℝ) ^ n) = (t - a) * (2 : ℝ) ^ n / (b - a) := by
      field_simp [h2]
    rw [hdiv, div_le_iff₀ (sub_pos.mpr hab)]
    nlinarith [ht.2, pow_pos (by norm_num : (0 : ℝ) < 2) n]
  by_cases hfl : ⌊q⌋₊ ≤ 2 ^ n - 1
  · have hi_eq : i = ⌊q⌋₊ := min_eq_right hfl
    have hle_q : (i : ℝ) ≤ q := hi_eq ▸ Nat.floor_le hq0
    have hq_lt : q < (i : ℝ) + 1 := hi_eq ▸ Nat.lt_floor_add_one q
    refine ⟨?_, ?_⟩
    · simp only [dyadicGrid_apply]; linarith [(le_div_iff₀ hh).mp hle_q]
    · simp only [dyadicGrid_apply, Nat.cast_add, Nat.cast_one]; linarith [(div_lt_iff₀ hh).mp hq_lt]
  · push Not at hfl
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2n_le : 2 ^ n ≤ ⌊q⌋₊ := by omega
    have hi_eq : i = 2 ^ n - 1 := by
      change min (2 ^ n - 1) ⌊q⌋₊ = 2 ^ n - 1; exact min_eq_left (by omega)
    have hi1 : i + 1 = 2 ^ n := by omega
    have hq_eq : q = ((2 ^ n : ℕ) : ℝ) := le_antisymm hq_top ((Nat.le_floor_iff hq0).mp h2n_le)
    have ht_eq : t = b := by
      have hta : t - a = ((2 ^ n : ℕ) : ℝ) * h := (div_eq_iff hh.ne').mp hq_eq
      simp only [h, Nat.cast_pow, Nat.cast_ofNat] at hta
      have hprod : (2 : ℝ) ^ n * ((b - a) / (2 : ℝ) ^ n) = b - a := by field_simp [h2]
      linarith
    have htop_eq : dyadicGrid a b n (i + 1) = b := by rw [hi1, dyadicGrid_two_pow]
    exact ⟨by
      calc dyadicGrid a b n i ≤ dyadicGrid a b n (i + 1) := (dyadicGrid_lt_succ hab n i).le
        _ = b := htop_eq
        _ = t := ht_eq.symm, by rw [ht_eq, htop_eq]⟩

theorem piecewiseLinearOnGrid_sub (a b : ℝ) (n : ℕ) (vals₁ vals₂ : ℕ → ℝ) (t : ℝ) :
    piecewiseLinearOnGrid a b n vals₁ t - piecewiseLinearOnGrid a b n vals₂ t =
      piecewiseLinearOnGrid a b n (fun i ↦ vals₁ i - vals₂ i) t := by
  simp only [piecewiseLinearOnGrid_apply]
  ring

theorem abs_piecewiseLinearOnGrid_le {a b E : ℝ} (hab : a < b) (n : ℕ) {vals : ℕ → ℝ}
    (hvals : ∀ i ≤ 2 ^ n, |vals i| ≤ E) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |piecewiseLinearOnGrid a b n vals t| ≤ E := by
  simp only [piecewiseLinearOnGrid_apply]
  set i := min (2 ^ n - 1) ⌊(t - a) / ((b - a) / (2 : ℝ) ^ n)⌋₊
  set ti := dyadicGrid a b n i
  set ti1 := dyadicGrid a b n (i + 1)
  have hmem : t ∈ Set.Icc ti ti1 := mem_Icc_dyadicGrid_gridIndex hab n ht
  have hneg : ti - ti1 < 0 := sub_neg.mpr (dyadicGrid_lt_succ hab n i)
  have hw0 : 0 ≤ (t - ti1) / (ti - ti1) := div_nonneg_of_nonpos (sub_nonpos.mpr hmem.2) hneg.le
  have hw1 : 0 ≤ (ti - t) / (ti - ti1) := div_nonneg_of_nonpos (sub_nonpos.mpr hmem.1) hneg.le
  have hwsum : (t - ti1) / (ti - ti1) + (ti - t) / (ti - ti1) = 1 := by
    rw [← add_div, show t - ti1 + (ti - t) = ti - ti1 by ring, div_self hneg.ne]
  have hi1 : i + 1 ≤ 2 ^ n := gridIndex_succ_le n t a b
  calc |vals i * ((t - ti1) / (ti - ti1)) + vals (i + 1) * ((ti - t) / (ti - ti1))|
    _ ≤ |vals i * ((t - ti1) / (ti - ti1))| + |vals (i + 1) * ((ti - t) / (ti - ti1))| :=
        abs_add_le _ _
    _ = |vals i| * ((t - ti1) / (ti - ti1)) + |vals (i + 1)| * ((ti - t) / (ti - ti1)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hw1]
    _ ≤ E * ((t - ti1) / (ti - ti1)) + E * ((ti - t) / (ti - ti1)) := by
        have h1 : |vals i| ≤ E := hvals i (Nat.le_of_succ_le hi1)
        have h2 : |vals (i + 1)| ≤ E := hvals (i + 1) hi1
        gcongr
    _ = E := by linear_combination E * hwsum

theorem piecewiseLinearOnGrid_right_endpoint {a b : ℝ} (hab : a < b) (n : ℕ) (vals : ℕ → ℝ) :
    piecewiseLinearOnGrid a b n vals b = vals (2 ^ n) := by
  simp only [piecewiseLinearOnGrid_apply]
  set i := min (2 ^ n - 1) ⌊(b - a) / ((b - a) / (2 : ℝ) ^ n)⌋₊
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hq : (b - a) / ((b - a) / (2 : ℝ) ^ n) = ((2 ^ n : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; field_simp [h2, (sub_pos.mpr hab).ne']
  have hfl : ⌊(b - a) / ((b - a) / (2 : ℝ) ^ n)⌋₊ = 2 ^ n := by rw [hq, Nat.floor_natCast]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hi : i = 2 ^ n - 1 := by
    change min (2 ^ n - 1) ⌊(b - a) / ((b - a) / (2 : ℝ) ^ n)⌋₊ = 2 ^ n - 1
    rw [hfl]; exact min_eq_left (by omega)
  have hi1 : i + 1 = 2 ^ n := by omega
  have hlt : dyadicGrid a b n i < b := by
    calc dyadicGrid a b n i < dyadicGrid a b n (i + 1) := dyadicGrid_lt_succ hab n i
      _ = dyadicGrid a b n (2 ^ n) := by rw [hi1]
      _ = b := dyadicGrid_two_pow a b n
  have hne : dyadicGrid a b n i - b ≠ 0 := sub_ne_zero.mpr hlt.ne
  rw [hi1, dyadicGrid_two_pow, sub_self, zero_div, mul_zero, zero_add, div_self hne, mul_one]

/-- The auxiliary exact-nodal-value polygonal interpolant `P_n(t)` on `[a, b]`. -/
noncomputable def exactPolygonalInterp (x : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ → ℝ :=
  piecewiseLinearOnGrid a b n (fun i ↦ x (dyadicGrid a b n i))

theorem exactPolygonalInterp_def :
    exactPolygonalInterp = fun x a b n ↦
      piecewiseLinearOnGrid a b n (fun i ↦ x (dyadicGrid a b n i)) := by
  delta exactPolygonalInterp; rfl

@[simp]
theorem exactPolygonalInterp_apply (x : ℝ → ℝ) (a b : ℝ) (n : ℕ) (t : ℝ) :
    exactPolygonalInterp x a b n t =
      piecewiseLinearOnGrid a b n (fun i ↦ x (dyadicGrid a b n i)) t := by
  rw [exactPolygonalInterp_def]

/-- The duplication-algorithm polygonal approximation `P_n^{m_1, m_2}(t)` using the `m_1`-th order
Taylor polynomial of `x` at `0` and `n` iterations of the `m_2`-th order Taylor polynomial of `R`
at `x₀`. -/
noncomputable def duplicationPolygonalApprox (x R : ℝ → ℝ) (x₀ : ℝ) (m₁ m₂ n : ℕ)
    (a b : ℝ) : ℝ → ℝ :=
  piecewiseLinearOnGrid a b n
    (fun i ↦ (taylorWithinEval R m₂ Set.univ x₀)^[n]
      (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n)))

theorem duplicationPolygonalApprox_def :
    duplicationPolygonalApprox = fun x R x₀ m₁ m₂ n a b ↦
      piecewiseLinearOnGrid a b n
        (fun i ↦ (taylorWithinEval R m₂ Set.univ x₀)^[n]
          (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n))) := by
  delta duplicationPolygonalApprox; rfl

@[simp]
theorem duplicationPolygonalApprox_apply (x R : ℝ → ℝ) (x₀ : ℝ) (m₁ m₂ n : ℕ)
    (a b t : ℝ) :
    duplicationPolygonalApprox x R x₀ m₁ m₂ n a b t =
      piecewiseLinearOnGrid a b n
        (fun i ↦ (taylorWithinEval R m₂ Set.univ x₀)^[n]
          (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n))) t := by
  rw [duplicationPolygonalApprox_def]

/-- The exact-`R` duplication polygonal approximation using `n` iterations of the exact
double-angle map `R` applied to the `m_1`-th order Taylor polynomial of `x` at `0`. -/
noncomputable def exactDuplicationPolygonalApprox (x R : ℝ → ℝ) (m₁ n : ℕ)
    (a b : ℝ) : ℝ → ℝ :=
  piecewiseLinearOnGrid a b n
    (fun i ↦ R^[n] (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n)))

theorem exactDuplicationPolygonalApprox_def :
    exactDuplicationPolygonalApprox = fun x R m₁ n a b ↦
      piecewiseLinearOnGrid a b n
        (fun i ↦ R^[n] (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n))) := by
  delta exactDuplicationPolygonalApprox; rfl

@[simp]
theorem exactDuplicationPolygonalApprox_apply (x R : ℝ → ℝ) (m₁ n : ℕ) (a b t : ℝ) :
    exactDuplicationPolygonalApprox x R m₁ n a b t =
      piecewiseLinearOnGrid a b n
        (fun i ↦ R^[n] (taylorWithinEval x m₁ Set.univ 0
          (dyadicGrid a b n i / (2 : ℝ) ^ n))) t := by
  rw [exactDuplicationPolygonalApprox_def]

/-! ### Grid Contraction into a Neighborhood of the Origin -/

private theorem tendsto_const_div_two_pow (C : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ C / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- For any compact interval `[a, b]` and any `r₀ > 0`, for all sufficiently large `n : ℕ` every
scaled dyadic node `t_i / 2^n` (`0 ≤ i ≤ 2^n`) lies in `[-r₀, r₀]`. -/
theorem dyadicGrid_div_two_pow_mem_Icc {a b r₀ : ℝ} (hab : a ≤ b) (hr₀ : 0 < r₀) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ i ≤ 2 ^ n,
      dyadicGrid a b n i / (2 : ℝ) ^ n ∈ Set.Icc (-r₀) r₀ := by
  have hlim := tendsto_const_div_two_pow (max |a| |b|)
  filter_upwards [hlim.eventually (ge_mem_nhds hr₀)] with n hn i hi
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have habs : |dyadicGrid a b n i / (2 : ℝ) ^ n| ≤ r₀ := by
    rw [abs_div, abs_of_pos h2pos]
    exact le_trans (div_le_div_of_nonneg_right (abs_dyadicGrid_le hab n hi) h2pos.le) hn
  exact abs_le.mp habs

/-! ### Auxiliary Polygonal Convergence -/

private theorem linear_interp_error_bound_of_Ioo {x : ℝ → ℝ} {a b u v M₂ : ℝ}
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b)
    (hx : ContDiffOn ℝ 2 x (Set.Icc a b))
    (hM₂ : ∀ z ∈ Set.Ioo a b, |iteratedDeriv 2 x z| ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc u v) :
    |x u * ((t - v) / (u - v)) + x v * ((u - t) / (u - v)) - x t| ≤ M₂ / 8 * (v - u) ^ 2 := by
  have huv_ne : u - v ≠ 0 := sub_ne_zero.mpr huv.ne
  have h_mid_nonneg : 0 ≤ M₂ :=
    le_trans (abs_nonneg _) (hM₂ ((a + b) / 2) ⟨by linarith, by linarith⟩)
  rcases eq_or_lt_of_le ht.1 with hut_eq | hut
  · rw [← hut_eq]
    have hval : x u * ((u - v) / (u - v)) + x v * ((u - u) / (u - v)) - x u = 0 := by
      simp [div_self huv_ne]
    rw [hval, abs_zero]; positivity
  rcases eq_or_lt_of_le ht.2 with htv_eq | htv
  · rw [htv_eq]
    have hval : x u * ((v - v) / (u - v)) + x v * ((u - v) / (u - v)) - x v = 0 := by
      simp [div_self huv_ne]
    rw [hval, abs_zero]; positivity
  let L : ℝ → ℝ := fun s ↦ x u * ((s - v) / (u - v)) + x v * ((u - s) / (u - v))
  let φ : ℝ → ℝ := fun s ↦ (x s - L s) * (t - u) * (t - v) - (x t - L t) * (s - u) * (s - v)
  have hLu : L u = x u := by simp [L, div_self huv_ne]
  have hLv : L v = x v := by simp [L, div_self huv_ne]
  have hφu : φ u = 0 := by simp [φ, hLu]
  have hφt : φ t = 0 := by simp [φ]
  have hφv : φ v = 0 := by simp [φ, hLv]
  have hx_cont : ContinuousOn x (Set.Icc u v) := hx.continuousOn.mono (Set.Icc_subset_Icc hau hvb)
  have hL_cont : Continuous L := by unfold L; fun_prop
  have hφ_cont : ContinuousOn φ (Set.Icc u v) := by
    unfold φ
    exact ((hx_cont.sub hL_cont.continuousOn).mul continuousOn_const |>.mul
      continuousOn_const).sub ((continuousOn_const.mul
        (continuous_id.sub continuous_const).continuousOn).mul
        (continuous_id.sub continuous_const).continuousOn)
  obtain ⟨c₁, hc₁, hφ'c₁⟩ := exists_deriv_eq_zero hut
    (hφ_cont.mono (Set.Icc_subset_Icc le_rfl htv.le)) (hφu.trans hφt.symm)
  obtain ⟨c₂, hc₂, hφ'c₂⟩ := exists_deriv_eq_zero htv
    (hφ_cont.mono (Set.Icc_subset_Icc hut.le le_rfl)) (hφt.trans hφv.symm)
  have hc₁c₂ : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hφ'_cont : ContinuousOn (deriv φ) (Set.Icc c₁ c₂) := fun z hz ↦ by
    have hz_ab : z ∈ Set.Ioo a b :=
      ⟨by linarith [hau, hc₁.1, hz.1], by linarith [hvb, hc₂.2, hz.2]⟩
    have hxz : ContDiffAt ℝ 2 x z :=
      hx.contDiffAt (Filter.mem_of_superset (Ioo_mem_nhds hz_ab.1 hz_ab.2) Set.Ioo_subset_Icc_self)
    have hLz : ContDiffAt ℝ 2 L z := by unfold L; fun_prop
    have hφz : ContDiffAt ℝ 2 φ z := by
      unfold φ
      exact ((hxz.sub hLz).mul contDiffAt_const |>.mul contDiffAt_const).sub
        ((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).mul
          (contDiffAt_id.sub contDiffAt_const))
    exact (hφz.derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hφ''ξ⟩ := exists_deriv_eq_zero hc₁c₂ hφ'_cont (hφ'c₁.trans hφ'c₂.symm)
  have hξ_ab : ξ ∈ Set.Ioo a b :=
    ⟨by linarith [hau, hc₁.1, hξ.1], by linarith [hvb, hc₂.2, hξ.2]⟩
  have hxξ : ContDiffAt ℝ 2 x ξ :=
    hx.contDiffAt (Filter.mem_of_superset (Ioo_mem_nhds hξ_ab.1 hξ_ab.2) Set.Ioo_subset_Icc_self)
  have hx''ξ : DifferentiableAt ℝ (deriv x) ξ :=
    (hxξ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hφ''_eq : deriv (deriv φ) ξ =
      deriv (deriv x) ξ * (t - u) * (t - v) - (x t - L t) * 2 := by
    have hd1 : deriv φ =ᶠ[nhds ξ] fun s ↦
        (deriv x s - (x u - x v) / (u - v)) * (t - u) * (t - v) -
          (x t - L t) * (2 * s - u - v) := by
      filter_upwards [(hxξ.eventually (by norm_num)).mono fun s hs ↦
        hs.differentiableAt (by norm_num)] with s hs
      have hLs : HasDerivAt L ((x u - x v) / (u - v)) s := by
        have h1 : HasDerivAt (fun w ↦ x u * ((w - v) / (u - v))) (x u * (1 / (u - v))) s :=
          ((hasDerivAt_id s).sub_const v |>.div_const (u - v)).const_mul (x u)
        have h2 : HasDerivAt (fun w ↦ x v * ((u - w) / (u - v))) (x v * (-1 / (u - v))) s :=
          (((hasDerivAt_id s).const_sub u).div_const (u - v)).const_mul (x v)
        convert h1.add h2 using 1; ring
      have hqs : HasDerivAt (fun w ↦ (x t - L t) * (w - u) * (w - v))
          ((x t - L t) * (2 * s - u - v)) s := by
        have h1 : HasDerivAt (fun w ↦ w - u) 1 s := (hasDerivAt_id s).sub_const u
        have h2 : HasDerivAt (fun w ↦ w - v) 1 s := (hasDerivAt_id s).sub_const v
        have h12 : HasDerivAt (fun w ↦ (x t - L t) * (w - u) * (w - v))
            ((x t - L t) * 1 * (s - v) + (x t - L t) * (s - u) * 1) s :=
          ((h1.const_mul (x t - L t)).mul h2)
        refine h12.congr_deriv (by ring)
      exact (((hs.hasDerivAt.sub hLs).mul_const (t - u) |>.mul_const (t - v)).sub hqs).deriv
    rw [hd1.deriv_eq]
    have hd2a : HasDerivAt (fun s ↦ (deriv x s - (x u - x v) / (u - v)) * (t - u) * (t - v))
        (deriv (deriv x) ξ * (t - u) * (t - v)) ξ :=
      ((hx''ξ.hasDerivAt.sub_const _).mul_const (t - u)).mul_const (t - v)
    have hd2b : HasDerivAt (fun s ↦ (x t - L t) * (2 * s - u - v)) ((x t - L t) * 2) ξ := by
      have hlin : HasDerivAt (fun s ↦ 2 * s - u - v) 2 ξ := by
        convert (((hasDerivAt_id ξ).const_mul 2).sub_const u).sub_const v using 1
        · ext s; simp
        · norm_num
      exact hlin.const_mul (x t - L t)
    exact (hd2a.sub hd2b).deriv
  have h_identity : L t - x t = -(deriv (deriv x) ξ * (t - u) * (t - v)) / 2 := by
    linarith [hφ''ξ, hφ''_eq]
  have h_iter2 : deriv (deriv x) ξ = iteratedDeriv 2 x ξ := by
    simp [iteratedDeriv_succ, iteratedDeriv_zero]
  have h_quad : |(t - u) * (t - v)| ≤ (v - u) ^ 2 / 4 := by
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (sub_nonpos.mpr ht.2))]
    nlinarith [sq_nonneg ((t - u) - (v - t))]
  have h_bound2 : |iteratedDeriv 2 x ξ| ≤ M₂ := hM₂ ξ hξ_ab
  calc |x u * ((t - v) / (u - v)) + x v * ((u - t) / (u - v)) - x t|
    _ = |L t - x t| := rfl
    _ = |-(iteratedDeriv 2 x ξ * ((t - u) * (t - v))) / 2| := by
        rw [h_identity, h_iter2]; ring_nf
    _ = |iteratedDeriv 2 x ξ| * |(t - u) * (t - v)| / 2 := by
        rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ M₂ * ((v - u) ^ 2 / 4) / 2 := by gcongr
    _ = M₂ / 8 * (v - u) ^ 2 := by ring

private theorem exactPolygonalInterp_sub_le_of_Ioo {x : ℝ → ℝ} {a b M₂ : ℝ} (hab : a < b)
    (hx : ContDiffOn ℝ 2 x (Set.Icc a b))
    (hM₂ : ∀ t ∈ Set.Ioo a b, |iteratedDeriv 2 x t| ≤ M₂)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |exactPolygonalInterp x a b n t - x t| ≤ M₂ / 8 * ((b - a) / (2 : ℝ) ^ n) ^ 2 := by
  simp only [exactPolygonalInterp_apply, piecewiseLinearOnGrid_apply]
  set i := min (2 ^ n - 1) ⌊(t - a) / ((b - a) / (2 : ℝ) ^ n)⌋₊
  have hi1 : i + 1 ≤ 2 ^ n := gridIndex_succ_le n t a b
  have hi0 : i ≤ 2 ^ n := Nat.le_of_succ_le hi1
  have hmem : t ∈ Set.Icc (dyadicGrid a b n i) (dyadicGrid a b n (i + 1)) :=
    mem_Icc_dyadicGrid_gridIndex hab n ht
  have hstep : dyadicGrid a b n (i + 1) - dyadicGrid a b n i = (b - a) / (2 : ℝ) ^ n :=
    dyadicGrid_succ_sub a b n i
  rw [← hstep]
  exact linear_interp_error_bound_of_Ioo
    (dyadicGrid_mem_Icc hab.le n hi0).1
    (dyadicGrid_lt_succ hab n i)
    (dyadicGrid_mem_Icc hab.le n hi1).2
    hx hM₂ hmem

/-- Quadratic polygonal approximation error bound `|P_n(t) - x(t)| ≤ (M₂ / 8) * ((b - a) / 2^n)^2`
for `x ∈ C^2([a, b])` with `|x''| ≤ M₂` on `[a, b]`. -/
theorem exactPolygonalInterp_sub_le {x : ℝ → ℝ} {a b M₂ : ℝ} (hab : a < b)
    (hx : ContDiffOn ℝ 2 x (Set.Icc a b))
    (hM₂ : ∀ t ∈ Set.Icc a b, |iteratedDeriv 2 x t| ≤ M₂)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |exactPolygonalInterp x a b n t - x t| ≤ M₂ / 8 * ((b - a) / (2 : ℝ) ^ n) ^ 2 :=
  exactPolygonalInterp_sub_le_of_Ioo hab hx (fun z hz ↦ hM₂ z ⟨hz.1.le, hz.2.le⟩) n ht

/-- The auxiliary polygonal interpolants `P_n` converge uniformly to `x` on `[a, b]` whenever
`x ∈ C^2([a, b])`. -/
theorem tendstoUniformlyOn_exactPolygonalInterp {x : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hx : ContDiffOn ℝ 2 x (Set.Icc a b)) :
    TendstoUniformlyOn (exactPolygonalInterp x a b) x Filter.atTop (Set.Icc a b) := by
  have hcont2 : ContinuousOn (iteratedDerivWithin 2 x (Set.Icc a b)) (Set.Icc a b) :=
    hx.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  obtain ⟨M₂, hM₂_within⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2
  have hM₂_Ioo : ∀ z ∈ Set.Ioo a b, |iteratedDeriv 2 x z| ≤ M₂ := by
    intro z hz
    have hcontAt : ContDiffAt ℝ 2 x z :=
      hx.contDiffAt (Filter.mem_of_superset (Ioo_mem_nhds hz.1 hz.2) Set.Ioo_subset_Icc_self)
    have heq : iteratedDerivWithin 2 x (Set.Icc a b) z = iteratedDeriv 2 x z :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcontAt ⟨hz.1.le, hz.2.le⟩
    rw [← heq]
    simpa [Real.norm_eq_abs] using hM₂_within z ⟨hz.1.le, hz.2.le⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ M₂ / 8 * ((b - a) / (2 : ℝ) ^ n) ^ 2)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_const_div_two_pow (b - a)
    simpa using (tendsto_const_nhds.mul (h0.pow 2))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (exactPolygonalInterp_sub_le_of_Ioo hab hx hM₂_Ioo n ht) hn

/-! ### Duplication Iteration Error Propagation and Convergence Theorems -/

/-- Triangle-inequality decomposition
`|P_n^{m_1, m_2}(t) - x(t)| ≤ E_node + |P_n(t) - x(t)|` into the nodal duplication error bound
`E_node` and the polygonal interpolation error `|P_n(t) - x(t)|`. -/
theorem duplicationPolygonalApprox_sub_le {x R : ℝ → ℝ} {x₀ a b E_node : ℝ}
    (hab : a < b) (m₁ m₂ n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc a b)
    (h_node : ∀ i ≤ 2 ^ n,
      |(taylorWithinEval R m₂ Set.univ x₀)^[n]
          (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n)) -
        x (dyadicGrid a b n i)| ≤ E_node) :
    |duplicationPolygonalApprox x R x₀ m₁ m₂ n a b t - x t| ≤
      E_node + |exactPolygonalInterp x a b n t - x t| := by
  have hdiff :
      |duplicationPolygonalApprox x R x₀ m₁ m₂ n a b t - exactPolygonalInterp x a b n t| ≤
        E_node := by
    rw [duplicationPolygonalApprox_apply, exactPolygonalInterp_apply, piecewiseLinearOnGrid_sub]
    exact abs_piecewiseLinearOnGrid_le hab n h_node ht
  calc
    |duplicationPolygonalApprox x R x₀ m₁ m₂ n a b t - x t|
      ≤ |duplicationPolygonalApprox x R x₀ m₁ m₂ n a b t - exactPolygonalInterp x a b n t| +
          |exactPolygonalInterp x a b n t - x t| := abs_sub_le _ _ _
    _ ≤ E_node + |exactPolygonalInterp x a b n t - x t| := add_le_add hdiff le_rfl

/-- Triangle-inequality decomposition for the exact-`R` duplication polygonal approximation. -/
theorem exactDuplicationPolygonalApprox_sub_le {x R : ℝ → ℝ} {a b E_node : ℝ}
    (hab : a < b) (m₁ n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc a b)
    (h_node : ∀ i ≤ 2 ^ n,
      |R^[n] (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n)) -
        x (dyadicGrid a b n i)| ≤ E_node) :
    |exactDuplicationPolygonalApprox x R m₁ n a b t - x t| ≤
      E_node + |exactPolygonalInterp x a b n t - x t| := by
  have hdiff :
      |exactDuplicationPolygonalApprox x R m₁ n a b t - exactPolygonalInterp x a b n t| ≤
        E_node := by
    rw [exactDuplicationPolygonalApprox_apply, exactPolygonalInterp_apply,
      piecewiseLinearOnGrid_sub]
    exact abs_piecewiseLinearOnGrid_le hab n h_node ht
  calc
    |exactDuplicationPolygonalApprox x R m₁ n a b t - x t|
      ≤ |exactDuplicationPolygonalApprox x R m₁ n a b t - exactPolygonalInterp x a b n t| +
          |exactPolygonalInterp x a b n t - x t| := abs_sub_le _ _ _
    _ ≤ E_node + |exactPolygonalInterp x a b n t - x t| := add_le_add hdiff le_rfl

/-- Inductive `n`-step error propagation when iterating an `ε_R`-accurate approximation `R_approx`
of an `L_R`-Lipschitz double-angle map `R` starting from an `ε_x`-accurate initial value `y₀`. -/
theorem iterate_lipschitz_error_bound {x R R_approx : ℝ → ℝ} {S : Set ℝ}
    {L_R ε_x ε_R s y₀ : ℝ} (hL : 0 ≤ L_R)
    (hR_lip : ∀ y₁ ∈ S, ∀ y₂ ∈ S, |R y₁ - R y₂| ≤ L_R * |y₁ - y₂|)
    (hR_approx : ∀ y ∈ S, |R_approx y - R y| ≤ ε_R)
    (hR_self : ∀ y ∈ S, R_approx y ∈ S)
    (n : ℕ) (hR_eq : ∀ k < n, R (x (2 ^ k * s)) = x (2 * (2 ^ k * s)))
    (hx_mem : ∀ k ≤ n, x (2 ^ k * s) ∈ S)
    (hy₀_mem : y₀ ∈ S) (hy₀_err : |y₀ - x s| ≤ ε_x) :
    |R_approx^[n] y₀ - x (2 ^ n * s)| ≤
      L_R ^ n * ε_x + (∑ k ∈ Finset.range n, L_R ^ k) * ε_R := by
  suffices h : ∀ k ≤ n, R_approx^[k] y₀ ∈ S ∧
      |R_approx^[k] y₀ - x (2 ^ k * s)| ≤
        L_R ^ k * ε_x + (∑ j ∈ Finset.range k, L_R ^ j) * ε_R from (h n le_rfl).2
  intro k
  induction k with
  | zero => intro _; simpa using ⟨hy₀_mem, hy₀_err⟩
  | succ k ih =>
    intro hk1
    obtain ⟨hmem_k, herr_k⟩ := ih (Nat.le_of_succ_le hk1)
    have hmem_succ : R_approx^[k + 1] y₀ ∈ S := by
      rw [Function.iterate_succ_apply']; exact hR_self _ hmem_k
    have hx_succ : x (2 ^ (k + 1) * s) = R (x (2 ^ k * s)) := by
      rw [pow_succ', mul_assoc, hR_eq k hk1]
    have hstep1 : |R_approx (R_approx^[k] y₀) - R (R_approx^[k] y₀)| ≤ ε_R := hR_approx _ hmem_k
    have hstep2 : |R (R_approx^[k] y₀) - R (x (2 ^ k * s))| ≤
        L_R * (L_R ^ k * ε_x + (∑ j ∈ Finset.range k, L_R ^ j) * ε_R) :=
      le_trans (hR_lip _ hmem_k _ (hx_mem k (Nat.le_of_succ_le hk1)))
        (mul_le_mul_of_nonneg_left herr_k hL)
    refine ⟨hmem_succ, ?_⟩
    rw [Function.iterate_succ_apply', hx_succ]
    calc |R_approx (R_approx^[k] y₀) - R (x (2 ^ k * s))|
      _ ≤ |R_approx (R_approx^[k] y₀) - R (R_approx^[k] y₀)| +
          |R (R_approx^[k] y₀) - R (x (2 ^ k * s))| := abs_sub_le _ _ _
      _ ≤ ε_R + L_R * (L_R ^ k * ε_x + (∑ j ∈ Finset.range k, L_R ^ j) * ε_R) :=
          add_le_add hstep1 hstep2
      _ = L_R ^ (k + 1) * ε_x + (∑ j ∈ Finset.range (k + 1), L_R ^ j) * ε_R := by
          rw [Finset.sum_range_succ', pow_zero]; simp_rw [pow_succ']; rw [← Finset.mul_sum]; ring

private theorem iterate_lipschitz_error_bound_of_closedBall {x R R_approx : ℝ → ℝ}
    {S : Set ℝ} {L_R ε_x ε_R δ s y₀ : ℝ} (hL : 0 ≤ L_R)
    (hR_lip : ∀ y₁ ∈ S, ∀ y₂ ∈ S, |R y₁ - R y₂| ≤ L_R * |y₁ - y₂|)
    (hR_approx : ∀ y ∈ S, |R_approx y - R y| ≤ ε_R)
    (n : ℕ) (hR_eq : ∀ k < n, R (x (2 ^ k * s)) = x (2 * (2 ^ k * s)))
    (hball : ∀ k ≤ n, Metric.closedBall (x (2 ^ k * s)) δ ⊆ S)
    (hstay : ∀ k ≤ n, L_R ^ k * ε_x + (∑ j ∈ Finset.range k, L_R ^ j) * ε_R ≤ δ)
    (hy₀_err : |y₀ - x s| ≤ ε_x) :
    |R_approx^[n] y₀ - x (2 ^ n * s)| ≤
      L_R ^ n * ε_x + (∑ k ∈ Finset.range n, L_R ^ k) * ε_R := by
  suffices h : ∀ k ≤ n, R_approx^[k] y₀ ∈ S ∧
      |R_approx^[k] y₀ - x (2 ^ k * s)| ≤
        L_R ^ k * ε_x + (∑ j ∈ Finset.range k, L_R ^ j) * ε_R from (h n le_rfl).2
  intro k
  induction k with
  | zero =>
    intro hk0
    have hy0_ball : y₀ ∈ Metric.closedBall (x (2 ^ 0 * s)) δ := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      have h0 : |y₀ - x s| ≤ δ := le_trans hy₀_err (by simpa using hstay 0 hk0)
      simpa using h0
    simpa using ⟨hball 0 hk0 hy0_ball, hy₀_err⟩
  | succ k ih =>
    intro hk1
    obtain ⟨hmem_k, herr_k⟩ := ih (Nat.le_of_succ_le hk1)
    have hx_succ : x (2 ^ (k + 1) * s) = R (x (2 ^ k * s)) := by
      rw [pow_succ', mul_assoc, hR_eq k hk1]
    have hx_mem_k : x (2 ^ k * s) ∈ S := hball k (Nat.le_of_succ_le hk1)
      (by rw [Metric.mem_closedBall, dist_self]
          exact le_trans (abs_nonneg _) (le_trans herr_k (hstay k (Nat.le_of_succ_le hk1))))
    have hstep1 : |R_approx (R_approx^[k] y₀) - R (R_approx^[k] y₀)| ≤ ε_R := hR_approx _ hmem_k
    have hstep2 : |R (R_approx^[k] y₀) - R (x (2 ^ k * s))| ≤
        L_R * (L_R ^ k * ε_x + (∑ j ∈ Finset.range k, L_R ^ j) * ε_R) :=
      le_trans (hR_lip _ hmem_k _ hx_mem_k) (mul_le_mul_of_nonneg_left herr_k hL)
    have herr_succ :
        |R_approx^[k + 1] y₀ - x (2 ^ (k + 1) * s)| ≤
          L_R ^ (k + 1) * ε_x + (∑ j ∈ Finset.range (k + 1), L_R ^ j) * ε_R := by
      rw [Function.iterate_succ_apply', hx_succ]
      calc |R_approx (R_approx^[k] y₀) - R (x (2 ^ k * s))|
        _ ≤ |R_approx (R_approx^[k] y₀) - R (R_approx^[k] y₀)| +
            |R (R_approx^[k] y₀) - R (x (2 ^ k * s))| := abs_sub_le _ _ _
        _ ≤ ε_R + L_R * (L_R ^ k * ε_x + (∑ j ∈ Finset.range k, L_R ^ j) * ε_R) :=
            add_le_add hstep1 hstep2
        _ = L_R ^ (k + 1) * ε_x + (∑ j ∈ Finset.range (k + 1), L_R ^ j) * ε_R := by
            rw [Finset.sum_range_succ', pow_zero]; simp_rw [pow_succ']; rw [← Finset.mul_sum]; ring
    exact ⟨hball (k + 1) hk1
      (by rw [Metric.mem_closedBall, Real.dist_eq]; exact le_trans herr_succ (hstay (k + 1) hk1)),
      herr_succ⟩

private theorem dyadicGrid_two_pow_mul_div_mem_Icc {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc a b)
    {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ 2 ^ n) :
    2 ^ k * (dyadicGrid a b n i / (2 : ℝ) ^ n) ∈ Set.Icc a b := by
  have hmem := dyadicGrid_mem_Icc (le_trans h0.1 h0.2) n hi
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hratio_le : (2 : ℝ) ^ k / (2 : ℝ) ^ n ≤ 1 :=
    (div_le_one h2n).mpr (pow_le_pow_right₀ (by norm_num) hk)
  have hratio_nonneg : 0 ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ n :=
    div_nonneg (pow_nonneg (by norm_num) k) h2n.le
  rw [show 2 ^ k * (dyadicGrid a b n i / (2 : ℝ) ^ n) =
    ((2 : ℝ) ^ k / (2 : ℝ) ^ n) * dyadicGrid a b n i by ring]
  exact ⟨by nlinarith [h0.1, hmem.1], by nlinarith [h0.2, hmem.2]⟩

private theorem two_pow_mul_dyadicGrid_div {a b : ℝ} (n i : ℕ) :
    2 ^ n * (dyadicGrid a b n i / (2 : ℝ) ^ n) = dyadicGrid a b n i := by
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2n]

private theorem pow_mul_step_le_max_one_C {r L_R C : ℝ} {m₁ n k : ℕ}
    (hr : 0 < r) (hr1 : r / (2 : ℝ) ^ n ≤ 1) (hm₁ : 1 ≤ m₁) (hL : 0 ≤ L_R) (hk : k ≤ n)
    (hC : L_R ^ n * (r / (2 : ℝ) ^ n) ^ (m₁ + 1) ≤ C * (r / (2 : ℝ) ^ n) ^ 2) :
    L_R ^ k * (r / (2 : ℝ) ^ n) ^ (m₁ + 1) ≤ max 1 C * (r / (2 : ℝ) ^ n) ^ 2 := by
  have hstep_nonneg : 0 ≤ r / (2 : ℝ) ^ n := div_nonneg hr.le (pow_nonneg (by norm_num) n)
  by_cases hL1 : L_R ≤ 1
  · have hLk : L_R ^ k ≤ 1 := pow_le_one₀ hL hL1
    have hpow : (r / (2 : ℝ) ^ n) ^ (m₁ + 1) ≤ (r / (2 : ℝ) ^ n) ^ 2 :=
      pow_le_pow_of_le_one hstep_nonneg hr1 (by omega)
    calc L_R ^ k * (r / (2 : ℝ) ^ n) ^ (m₁ + 1)
      _ ≤ 1 * (r / (2 : ℝ) ^ n) ^ 2 := mul_le_mul hLk hpow (pow_nonneg hstep_nonneg _) zero_le_one
      _ ≤ max 1 C * (r / (2 : ℝ) ^ n) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left 1 C) (sq_nonneg _)
  · push Not at hL1
    calc L_R ^ k * (r / (2 : ℝ) ^ n) ^ (m₁ + 1)
      _ ≤ L_R ^ n * (r / (2 : ℝ) ^ n) ^ (m₁ + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1.le hk) (pow_nonneg hstep_nonneg _)
      _ ≤ C * (r / (2 : ℝ) ^ n) ^ 2 := hC
      _ ≤ max 1 C * (r / (2 : ℝ) ^ n) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right 1 C) (sq_nonneg _)

private theorem polygonalApprox_converges_gen {x R : ℝ → ℝ} {R_approx : ℕ → ℝ → ℝ}
    {S : Set ℝ} {a b r₀ M_x M₂ L_R δ C₀ C₁ : ℝ} {m₁ : ℕ} {ε_R : ℕ → ℝ}
    (hab : a < b) (h0 : (0 : ℝ) ∈ Set.Icc a b) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hx_V : ∀ z ∈ Set.Icc (-r₀) r₀, ContDiffAt ℝ (m₁ + 1) x z)
    (hM_x : ∀ z ∈ Set.Icc (-r₀) r₀, |iteratedDeriv (m₁ + 1) x z| ≤ M_x)
    (hx_D : ContDiffOn ℝ 2 x (Set.Icc a b))
    (hM₂ : ∀ t ∈ Set.Icc a b, |iteratedDeriv 2 x t| ≤ M₂)
    (hR_eq : ∀ t ∈ Set.Icc a b, 2 * t ∈ Set.Icc a b → R (x t) = x (2 * t))
    (hL : 0 ≤ L_R) (hR_lip : ∀ y₁ ∈ S, ∀ y₂ ∈ S, |R y₁ - R y₂| ≤ L_R * |y₁ - y₂|)
    (hS_ball : ∀ t ∈ Set.Icc a b, Metric.closedBall (x t) δ ⊆ S)
    (hm₁ : 1 ≤ m₁)
    (hC₀ : ∀ n : ℕ,
      L_R ^ n * ((b - a) / (2 : ℝ) ^ n) ^ (m₁ + 1) ≤ C₀ * ((b - a) / (2 : ℝ) ^ n) ^ 2)
    (hεR_nonneg : ∀ n : ℕ, 0 ≤ ε_R n)
    (hR_approx : ∀ n : ℕ, ∀ y ∈ S, |R_approx n y - R y| ≤ ε_R n)
    (hC₁ : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, L_R ^ k) * ε_R n ≤ C₁ * ((b - a) / (2 : ℝ) ^ n) ^ 2) :
    (∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Set.Icc a b,
      |piecewiseLinearOnGrid a b n (fun i ↦ (R_approx n)^[n]
          (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n))) t - x t| ≤
        (M_x / ((m₁ + 1).factorial : ℝ) * C₀ + C₁ + M₂ / 8) *
          ((b - a) / (2 : ℝ) ^ n) ^ 2) ∧
    TendstoUniformlyOn (fun n ↦ piecewiseLinearOnGrid a b n (fun i ↦ (R_approx n)^[n]
        (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n)))) x
      Filter.atTop (Set.Icc a b) := by
  have hr : 0 < b - a := sub_pos.mpr hab
  have hMx_nonneg : 0 ≤ M_x := le_trans (abs_nonneg _) (hM_x 0 ⟨by linarith, by linarith⟩)
  set K_x : ℝ := M_x / ((m₁ + 1).factorial : ℝ)
  have hKx_nonneg : 0 ≤ K_x := div_nonneg hMx_nonneg (Nat.cast_nonneg _)
  set C_stay : ℝ := K_x * max 1 C₀ + C₁
  set C' : ℝ := K_x * C₀ + C₁ + M₂ / 8
  have hstep_lim := tendsto_const_div_two_pow (b - a)
  have hquad_stay_lim : Filter.Tendsto (fun n : ℕ ↦ C_stay * ((b - a) / (2 : ℝ) ^ n) ^ 2)
      Filter.atTop (nhds 0) := by simpa using (tendsto_const_nhds.mul (hstep_lim.pow 2))
  have hev_bound : ∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Set.Icc a b,
      |piecewiseLinearOnGrid a b n (fun i ↦ (R_approx n)^[n]
          (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n))) t - x t| ≤
        C' * ((b - a) / (2 : ℝ) ^ n) ^ 2 := by
    filter_upwards [dyadicGrid_div_two_pow_mem_Icc hab.le hr₀,
      hstep_lim.eventually (ge_mem_nhds zero_lt_one),
      hquad_stay_lim.eventually (ge_mem_nhds hδ)] with n hn_grid hn_step1 hn_stay t ht
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    set ε_x : ℝ := K_x * ((b - a) / (2 : ℝ) ^ n) ^ (m₁ + 1)
    have h_node : ∀ i ≤ 2 ^ n,
        |(R_approx n)^[n]
            (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n)) -
          x (dyadicGrid a b n i)| ≤ (K_x * C₀ + C₁) * ((b - a) / (2 : ℝ) ^ n) ^ 2 := by
      intro i hi
      set s_i : ℝ := dyadicGrid a b n i / (2 : ℝ) ^ n
      have huIcc : Set.uIcc 0 s_i ⊆ Set.Icc (-r₀) r₀ :=
        Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ (hn_grid i hi)
      have htaylor := TauCeti.abs_sub_taylorWithinEval_le
        (fun z hz ↦ hx_V z (huIcc hz)) (fun z hz ↦ hM_x z (huIcc (Set.Ioo_subset_Icc_self hz)))
      have hs_abs : |s_i - 0| ≤ (b - a) / (2 : ℝ) ^ n := by
        rw [sub_zero, abs_div, abs_of_pos h2pos]
        exact div_le_div_of_nonneg_right (abs_dyadicGrid_le_sub h0 n hi) h2pos.le
      have hy₀_err : |taylorWithinEval x m₁ Set.univ 0 s_i - x s_i| ≤ ε_x := by
        rw [abs_sub_comm]
        calc |x s_i - taylorWithinEval x m₁ Set.univ 0 s_i|
          _ ≤ M_x * |s_i - 0| ^ (m₁ + 1) / ((m₁ + 1).factorial : ℝ) := htaylor
          _ ≤ M_x * ((b - a) / (2 : ℝ) ^ n) ^ (m₁ + 1) / ((m₁ + 1).factorial : ℝ) := by gcongr
          _ = ε_x := by simp only [ε_x, K_x]; ring
      have hprop := iterate_lipschitz_error_bound_of_closedBall
        (R := R) (R_approx := R_approx n) hL hR_lip (hR_approx n) n
        (fun k hk ↦ hR_eq _ (dyadicGrid_two_pow_mul_div_mem_Icc h0 hk.le hi)
          (by rw [← mul_assoc, ← pow_succ']; exact dyadicGrid_two_pow_mul_div_mem_Icc h0 hk hi))
        (fun k hk ↦ hS_ball _ (dyadicGrid_two_pow_mul_div_mem_Icc h0 hk hi))
        (fun k hk ↦ by
          have hterm1 : L_R ^ k * ε_x ≤ (K_x * max 1 C₀) * ((b - a) / (2 : ℝ) ^ n) ^ 2 := by
            calc L_R ^ k * ε_x
              _ = K_x * (L_R ^ k * ((b - a) / (2 : ℝ) ^ n) ^ (m₁ + 1)) := by
                  simp only [ε_x]; ring
              _ ≤ K_x * (max 1 C₀ * ((b - a) / (2 : ℝ) ^ n) ^ 2) :=
                  mul_le_mul_of_nonneg_left
                    (pow_mul_step_le_max_one_C hr hn_step1 hm₁ hL hk (hC₀ n)) hKx_nonneg
              _ = (K_x * max 1 C₀) * ((b - a) / (2 : ℝ) ^ n) ^ 2 := by ring
          have hsum_le : ∑ j ∈ Finset.range k, L_R ^ j ≤ ∑ j ∈ Finset.range n, L_R ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
              (fun _ _ _ ↦ pow_nonneg hL _)
          have hterm2 : (∑ j ∈ Finset.range k, L_R ^ j) * ε_R n ≤
              C₁ * ((b - a) / (2 : ℝ) ^ n) ^ 2 :=
            le_trans (mul_le_mul_of_nonneg_right hsum_le (hεR_nonneg n)) (hC₁ n)
          calc L_R ^ k * ε_x + (∑ j ∈ Finset.range k, L_R ^ j) * ε_R n
            _ ≤ (K_x * max 1 C₀) * ((b - a) / (2 : ℝ) ^ n) ^ 2 +
                C₁ * ((b - a) / (2 : ℝ) ^ n) ^ 2 := add_le_add hterm1 hterm2
            _ = C_stay * ((b - a) / (2 : ℝ) ^ n) ^ 2 := by simp only [C_stay]; ring
            _ ≤ δ := hn_stay)
        hy₀_err
      rw [two_pow_mul_dyadicGrid_div] at hprop
      have hfinal1 : L_R ^ n * ε_x ≤ (K_x * C₀) * ((b - a) / (2 : ℝ) ^ n) ^ 2 := by
        calc L_R ^ n * ε_x
          _ = K_x * (L_R ^ n * ((b - a) / (2 : ℝ) ^ n) ^ (m₁ + 1)) := by simp only [ε_x]; ring
          _ ≤ K_x * (C₀ * ((b - a) / (2 : ℝ) ^ n) ^ 2) :=
              mul_le_mul_of_nonneg_left (hC₀ n) hKx_nonneg
          _ = (K_x * C₀) * ((b - a) / (2 : ℝ) ^ n) ^ 2 := by ring
      calc |(R_approx n)^[n] (taylorWithinEval x m₁ Set.univ 0 s_i) - x (dyadicGrid a b n i)|
        _ ≤ L_R ^ n * ε_x + (∑ k ∈ Finset.range n, L_R ^ k) * ε_R n := hprop
        _ ≤ (K_x * C₀) * ((b - a) / (2 : ℝ) ^ n) ^ 2 + C₁ * ((b - a) / (2 : ℝ) ^ n) ^ 2 :=
            add_le_add hfinal1 (hC₁ n)
        _ = (K_x * C₀ + C₁) * ((b - a) / (2 : ℝ) ^ n) ^ 2 := by ring
    have hdiff : |piecewiseLinearOnGrid a b n (fun i ↦ (R_approx n)^[n]
        (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n))) t -
        exactPolygonalInterp x a b n t| ≤ (K_x * C₀ + C₁) * ((b - a) / (2 : ℝ) ^ n) ^ 2 := by
      rw [exactPolygonalInterp_apply, piecewiseLinearOnGrid_sub]
      exact abs_piecewiseLinearOnGrid_le hab n h_node ht
    calc |piecewiseLinearOnGrid a b n (fun i ↦ (R_approx n)^[n]
          (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n))) t - x t|
      _ ≤ |piecewiseLinearOnGrid a b n (fun i ↦ (R_approx n)^[n]
            (taylorWithinEval x m₁ Set.univ 0 (dyadicGrid a b n i / (2 : ℝ) ^ n))) t -
            exactPolygonalInterp x a b n t| + |exactPolygonalInterp x a b n t - x t| :=
          abs_sub_le _ _ _
      _ ≤ (K_x * C₀ + C₁) * ((b - a) / (2 : ℝ) ^ n) ^ 2 +
          M₂ / 8 * ((b - a) / (2 : ℝ) ^ n) ^ 2 :=
          add_le_add hdiff (exactPolygonalInterp_sub_le hab hx_D hM₂ n ht)
      _ = C' * ((b - a) / (2 : ℝ) ^ n) ^ 2 := by simp only [C']; ring
  refine ⟨hev_bound, ?_⟩
  have hquad_lim : Filter.Tendsto (fun n : ℕ ↦ C' * ((b - a) / (2 : ℝ) ^ n) ^ 2)
      Filter.atTop (nhds 0) := by simpa using (tendsto_const_nhds.mul (hstep_lim.pow 2))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hev_bound, hquad_lim.eventually (gt_mem_nhds hε)] with n hn_b hn_lim t ht
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hn_b t ht) hn_lim

/-- When `R` is exact (`ε_R = 0`), `m₁ ≥ 1`, and
`L_R^n ((b - a) / 2^n)^(m₁ + 1) ≤ C ((b - a) / 2^n)^2`, the exact-`R` duplication polygonal
approximation `exactDuplicationPolygonalApprox x R m₁ n a b` satisfies an
`O(((b - a) / 2^n)^2)` error bound and converges uniformly to `x` on `[a, b]`. -/
theorem exactDuplicationPolygonalApprox_converges {x R : ℝ → ℝ} {S : Set ℝ}
    {a b r₀ M_x M₂ L_R δ C : ℝ} {m₁ : ℕ}
    (hab : a < b) (h0 : (0 : ℝ) ∈ Set.Icc a b) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hx_V : ∀ z ∈ Set.Icc (-r₀) r₀, ContDiffAt ℝ (m₁ + 1) x z)
    (hM_x : ∀ z ∈ Set.Icc (-r₀) r₀, |iteratedDeriv (m₁ + 1) x z| ≤ M_x)
    (hx_D : ContDiffOn ℝ 2 x (Set.Icc a b))
    (hM₂ : ∀ t ∈ Set.Icc a b, |iteratedDeriv 2 x t| ≤ M₂)
    (hR_eq : ∀ t ∈ Set.Icc a b, 2 * t ∈ Set.Icc a b → R (x t) = x (2 * t))
    (hL : 0 ≤ L_R) (hR_lip : ∀ y₁ ∈ S, ∀ y₂ ∈ S, |R y₁ - R y₂| ≤ L_R * |y₁ - y₂|)
    (hS_ball : ∀ t ∈ Set.Icc a b, Metric.closedBall (x t) δ ⊆ S)
    (hm₁ : 1 ≤ m₁)
    (hC : ∀ n : ℕ,
      L_R ^ n * ((b - a) / (2 : ℝ) ^ n) ^ (m₁ + 1) ≤ C * ((b - a) / (2 : ℝ) ^ n) ^ 2) :
    (∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Set.Icc a b,
      |exactDuplicationPolygonalApprox x R m₁ n a b t - x t| ≤
        (M_x / ((m₁ + 1).factorial : ℝ) * C + M₂ / 8) * ((b - a) / (2 : ℝ) ^ n) ^ 2) ∧
    TendstoUniformlyOn (fun n ↦ exactDuplicationPolygonalApprox x R m₁ n a b) x
      Filter.atTop (Set.Icc a b) := by
  have h := polygonalApprox_converges_gen (R_approx := fun _ ↦ R) (C₁ := 0) (ε_R := fun _ ↦ 0)
    hab h0 hr₀ hδ hx_V hM_x hx_D hM₂ hR_eq hL hR_lip hS_ball hm₁ hC
    (fun _ ↦ le_rfl) (fun _ y _ ↦ by simp) (fun _ ↦ by simp)
  simpa only [exactDuplicationPolygonalApprox_def, add_zero] using h

/-- When `m₂ = m₂(n)` grows with `n` so that `(∑ k < n, L_R^k) * ε_R(n) ≤ C₁ ((b - a) / 2^n)^2`,
`duplicationPolygonalApprox x R x₀ m₁ (m₂ n) n a b` satisfies an `O(((b - a) / 2^n)^2)` error
bound and converges uniformly to `x` on `[a, b]`. -/
theorem duplicationPolygonalApprox_joint_converges {x R : ℝ → ℝ} {S : Set ℝ}
    {a b x₀ r₀ M_x M₂ L_R δ C₀ C₁ : ℝ} {m₁ : ℕ} {m₂ : ℕ → ℕ} {ε_R : ℕ → ℝ}
    (hab : a < b) (h0 : (0 : ℝ) ∈ Set.Icc a b) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hx_V : ∀ z ∈ Set.Icc (-r₀) r₀, ContDiffAt ℝ (m₁ + 1) x z)
    (hM_x : ∀ z ∈ Set.Icc (-r₀) r₀, |iteratedDeriv (m₁ + 1) x z| ≤ M_x)
    (hx_D : ContDiffOn ℝ 2 x (Set.Icc a b))
    (hM₂ : ∀ t ∈ Set.Icc a b, |iteratedDeriv 2 x t| ≤ M₂)
    (hR_eq : ∀ t ∈ Set.Icc a b, 2 * t ∈ Set.Icc a b → R (x t) = x (2 * t))
    (hL : 0 ≤ L_R) (hR_lip : ∀ y₁ ∈ S, ∀ y₂ ∈ S, |R y₁ - R y₂| ≤ L_R * |y₁ - y₂|)
    (hS_ball : ∀ t ∈ Set.Icc a b, Metric.closedBall (x t) δ ⊆ S)
    (hm₁ : 1 ≤ m₁)
    (hC₀ : ∀ n : ℕ,
      L_R ^ n * ((b - a) / (2 : ℝ) ^ n) ^ (m₁ + 1) ≤ C₀ * ((b - a) / (2 : ℝ) ^ n) ^ 2)
    (hεR_nonneg : ∀ n : ℕ, 0 ≤ ε_R n)
    (hR_approx : ∀ n : ℕ, ∀ y ∈ S, |taylorWithinEval R (m₂ n) Set.univ x₀ y - R y| ≤ ε_R n)
    (hC₁ : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, L_R ^ k) * ε_R n ≤ C₁ * ((b - a) / (2 : ℝ) ^ n) ^ 2) :
    (∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Set.Icc a b,
      |duplicationPolygonalApprox x R x₀ m₁ (m₂ n) n a b t - x t| ≤
        (M_x / ((m₁ + 1).factorial : ℝ) * C₀ + C₁ + M₂ / 8) *
          ((b - a) / (2 : ℝ) ^ n) ^ 2) ∧
    TendstoUniformlyOn (fun n ↦ duplicationPolygonalApprox x R x₀ m₁ (m₂ n) n a b) x
      Filter.atTop (Set.Icc a b) := by
  have h := polygonalApprox_converges_gen
    (R_approx := fun n ↦ taylorWithinEval R (m₂ n) Set.univ x₀)
    hab h0 hr₀ hδ hx_V hM_x hx_D hM₂ hR_eq hL hR_lip hS_ball hm₁ hC₀ hεR_nonneg hR_approx hC₁
  simpa only [duplicationPolygonalApprox_def] using h

/-! ### Counterexample to Unguarded Fixed-`(m₁, m₂)` Convergence -/

private theorem taylorWithinEval_univ_one (f : ℝ → ℝ) (x₀ y : ℝ) :
    taylorWithinEval f 1 Set.univ x₀ y = f x₀ + deriv f x₀ * (y - x₀) := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_zero, Nat.cast_one,
    zero_add, one_mul, inv_one, pow_one, smul_eq_mul]
  ring

private theorem iterate_two_mul_sub_one (n : ℕ) (u : ℝ) :
    (fun w : ℝ ↦ 2 * w - 1)^[n] u = 1 + (2 : ℝ) ^ n * (u - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    ring

/-- The blow-up solution `x(t) = 1 / (1 - t)` of `x' = x^2`, `x(0) = 1` on `(-∞, 1)` admits the
double-angle formula `R(u) = u / (2 - u)` on `(-∞, 2)` and is `C^2` on `[0, 1 / 2]`. -/
theorem counterexample_isDoubleAngleFormula :
    IsDoubleAngleFormulaOn (fun t : ℝ ↦ 1 / (1 - t)) (Set.Iio 1) (Set.Iio 2)
      (fun u : ℝ ↦ u / (2 - u)) ∧
    ContDiffOn ℝ 2 (fun t : ℝ ↦ 1 / (1 - t)) (Set.Icc 0 (1 / 2)) := by
  refine ⟨?_, ?_⟩
  · rw [isDoubleAngleFormulaOn_iff]
    intro t ht h2t
    simp only [Set.mem_Iio] at ht h2t
    have ht1 : 1 - t ≠ 0 := by linarith
    have h2t1 : 1 - 2 * t ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · rw [Set.mem_Iio, div_lt_iff₀ (by linarith)]
      linarith
    · field_simp [ht1, h2t1]
      ring
  · have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Iio 1 := fun t ht ↦ by
      simp only [Set.mem_Icc] at ht
      simp only [Set.mem_Iio]
      linarith [ht.2]
    refine ContDiffOn.mono ?_ hsub
    exact contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id)
      (fun t ht ↦ by
        simp only [Set.mem_Iio] at ht
        linarith)

/-- Full standing-hypothesis check of Theorem 3.4 for the counterexample `f(y) = y^2`,
`x(t) = 1 / (1 - t)` on `I_M = (-∞, 1)`, `R(u) = u / (2 - u)` on `(-∞, 2)`, and `D = [0, 1 / 2]`
with `m₁ = 1` and `m₂ = 1`: all ODE, smoothness, double-angle, grid-containment, and
order-1 iterate-domain conditions hold on `D`, while `P_n^{1, 1}` still fails to converge. -/
theorem counterexample_standing_hypotheses :
    let f : ℝ → ℝ := fun y ↦ y ^ 2
    let x : ℝ → ℝ := fun t ↦ 1 / (1 - t)
    let R : ℝ → ℝ := fun u ↦ u / (2 - u)
    (ContDiff ℝ ⊤ f ∧ f 1 ≠ 0) ∧
    (x 0 = 1 ∧ (∀ t ∈ Set.Iio (1 : ℝ), HasDerivAt x (f (x t)) t)) ∧
    (ContDiffOn ℝ ⊤ x (Set.Iio (1 : ℝ)) ∧ ContDiffOn ℝ ⊤ R (Set.Iio (2 : ℝ))) ∧
    IsDoubleAngleFormulaOn x (Set.Iio (1 : ℝ)) (Set.Iio (2 : ℝ)) R ∧
    ((0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Iio (1 : ℝ)) ∧
    (∀ n : ℕ, ∀ i ≤ 2 ^ n,
      dyadicGrid 0 (1 / 2) n i / (2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
    (∀ n : ℕ, ∀ i ≤ 2 ^ n, ∀ k ≤ n,
      (taylorWithinEval R 1 Set.univ 1)^[k]
          (taylorWithinEval x 1 Set.univ 0 (dyadicGrid 0 (1 / 2) n i / (2 : ℝ) ^ n)) ∈
        Set.Icc (1 : ℝ) (3 / 2)) := by
  intro f x R
  have hx_ode : ∀ t ∈ Set.Iio (1 : ℝ), HasDerivAt x (f (x t)) t := fun t ht ↦ by
    have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Set.mem_Iio.mp ht))
    have hd := (((hasDerivAt_id t).const_sub 1).inv ht1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ one_div (1 - s))
    convert hd using 1
    simp only [x, f, id_eq, one_div, inv_pow, neg_neg]
  have hx_cd : ContDiffOn ℝ ⊤ x (Set.Iio (1 : ℝ)) :=
    contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id)
      fun t ht ↦ sub_ne_zero.mpr (ne_of_gt (Set.mem_Iio.mp ht))
  have hR_cd : ContDiffOn ℝ ⊤ R (Set.Iio (2 : ℝ)) :=
    contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id)
      fun u hu ↦ sub_ne_zero.mpr (ne_of_gt (Set.mem_Iio.mp hu))
  have hgrid : ∀ n : ℕ, ∀ i ≤ 2 ^ n,
      dyadicGrid 0 (1 / 2) n i / (2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) (1 / 2) := fun n i hi ↦ by
    have hmem := dyadicGrid_mem_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) n hi
    exact ⟨div_nonneg hmem.1 (by positivity),
      le_trans (div_le_self hmem.1 (one_le_pow₀ (by norm_num))) hmem.2⟩
  have hx_taylor : ∀ s : ℝ, taylorWithinEval x 1 Set.univ 0 s = 1 + s := fun s ↦ by
    have hd := (((hasDerivAt_id (0 : ℝ)).const_sub 1).inv (by norm_num)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ one_div (1 - t))
    rw [taylorWithinEval_univ_one, hd.deriv]; simp [x]
  have hR_taylor : taylorWithinEval R 1 Set.univ 1 = fun u : ℝ ↦ 2 * u - 1 := by
    ext u
    have hd : HasDerivAt R ((1 * (2 - (1 : ℝ)) - 1 * (-1)) / (2 - (1 : ℝ)) ^ 2) 1 :=
      (hasDerivAt_id (1 : ℝ)).div ((hasDerivAt_id (1 : ℝ)).const_sub 2) (by norm_num)
    rw [taylorWithinEval_univ_one, hd.deriv]; simp [R]; ring
  have hiter : ∀ n : ℕ, ∀ i ≤ 2 ^ n, ∀ k ≤ n,
      (taylorWithinEval R 1 Set.univ 1)^[k]
          (taylorWithinEval x 1 Set.univ 0 (dyadicGrid 0 (1 / 2) n i / (2 : ℝ) ^ n)) ∈
        Set.Icc (1 : ℝ) (3 / 2) := fun n i hi k hk ↦ by
    rw [hx_taylor, hR_taylor, iterate_two_mul_sub_one, add_sub_cancel_left]
    have hmem := dyadicGrid_mem_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) n hi
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hratio : (2 : ℝ) ^ k / (2 : ℝ) ^ n ≤ 1 :=
      (div_le_one h2n).mpr (pow_le_pow_right₀ (by norm_num) hk)
    rw [show (2 : ℝ) ^ k * (dyadicGrid 0 (1 / 2) n i / (2 : ℝ) ^ n) =
      ((2 : ℝ) ^ k / (2 : ℝ) ^ n) * dyadicGrid 0 (1 / 2) n i by ring]
    exact ⟨by nlinarith [div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k) h2n.le, hmem.1],
      by nlinarith [hmem.1, hmem.2]⟩
  exact ⟨⟨contDiff_id.pow 2, by simp [f]⟩, ⟨by simp [x], hx_ode⟩, ⟨hx_cd, hR_cd⟩,
    counterexample_isDoubleAngleFormula.1,
    ⟨⟨le_rfl, by norm_num⟩, fun t ht ↦ lt_of_le_of_lt ht.2 (by norm_num)⟩, hgrid, hiter⟩

/-- Explicit rational counterexample to unguarded fixed-`(m₁, m₂)` convergence: for
`x(t) = 1 / (1 - t)` and `R(u) = u / (2 - u)` on `D = [0, 1 / 2]` with `x₀ = 1` and
`(m₁, m₂) = (1, 1)`, at the right endpoint `t = 1 / 2` we have
`P_n^{1, 1}(1 / 2) = 3 / 2` while `x(1 / 2) = 2`, so the approximation error equals `1 / 2`
for every `n : ℕ` and `P_n^{1, 1}` fails to converge uniformly to `x` on `[0, 1 / 2]`. -/
theorem duplicationPolygonalApprox_counterexample :
    let x : ℝ → ℝ := fun t ↦ 1 / (1 - t)
    let R : ℝ → ℝ := fun u ↦ u / (2 - u)
    (∀ n : ℕ, duplicationPolygonalApprox x R 1 1 1 n 0 (1 / 2) (1 / 2) = 3 / 2) ∧
    x (1 / 2) = 2 ∧
    (∀ n : ℕ, |duplicationPolygonalApprox x R 1 1 1 n 0 (1 / 2) (1 / 2) - x (1 / 2)| = 1 / 2) ∧
    ¬ TendstoUniformlyOn (fun n ↦ duplicationPolygonalApprox x R 1 1 1 n 0 (1 / 2)) x
        Filter.atTop (Set.Icc 0 (1 / 2)) := by
  intro x R
  have hx_deriv0 : deriv x 0 = 1 := by
    have hd := (((hasDerivAt_id (0 : ℝ)).const_sub 1).inv (by norm_num)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ one_div (1 - t))
    rw [hd.deriv]; norm_num
  have hR_deriv1 : deriv R 1 = 2 := by
    have hd : HasDerivAt R ((1 * (2 - (1 : ℝ)) - 1 * (-1)) / (2 - (1 : ℝ)) ^ 2) 1 :=
      (hasDerivAt_id (1 : ℝ)).div ((hasDerivAt_id (1 : ℝ)).const_sub 2) (by norm_num)
    rw [hd.deriv]; norm_num
  have hx_taylor : ∀ s : ℝ, taylorWithinEval x 1 Set.univ 0 s = 1 + s := fun s ↦ by
    rw [taylorWithinEval_univ_one, hx_deriv0]; simp [x]
  have hR_taylor : taylorWithinEval R 1 Set.univ 1 = fun u : ℝ ↦ 2 * u - 1 := by
    ext u; rw [taylorWithinEval_univ_one, hR_deriv1]; simp [R]; ring
  have hval_half : x (1 / 2) = 2 := by simp only [x]; norm_num
  have happrox : ∀ n : ℕ,
      duplicationPolygonalApprox x R 1 1 1 n 0 (1 / 2) (1 / 2) = 3 / 2 := fun n ↦ by
    rw [duplicationPolygonalApprox_apply,
      piecewiseLinearOnGrid_right_endpoint (by norm_num : (0 : ℝ) < 1 / 2),
      dyadicGrid_two_pow, hx_taylor, hR_taylor, iterate_two_mul_sub_one]
    have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [h2]; ring
  have herr : ∀ n : ℕ,
      |duplicationPolygonalApprox x R 1 1 1 n 0 (1 / 2) (1 / 2) - x (1 / 2)| = 1 / 2 := fun n ↦ by
    rw [happrox n, hval_half]; norm_num
  refine ⟨happrox, hval_half, herr, fun htend ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (1 / 2) (by norm_num))
  have hlt := hN N le_rfl (1 / 2) ⟨by norm_num, le_rfl⟩
  rw [Real.dist_eq, abs_sub_comm, herr N] at hlt
  linarith

private theorem isBigO_taylorWithinEval_sub_of_contDiffAt {f : ℝ → ℝ} {m : ℕ} {a : ℝ}
    (hf : ContDiffAt ℝ (m + 1) f a) :
    (fun y : ℝ ↦ f y - taylorWithinEval f m Set.univ a y) =O[nhds a]
      fun y ↦ (y - a) ^ (m + 1) := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := m + 1) le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hball_cd : ContDiffOn ℝ (m + 1) f (Metric.ball a δ) := hU_cd.mono hball
  have hcont : ContinuousOn (iteratedDeriv (m + 1) f) (Metric.closedBall a (δ / 2)) := fun z hz ↦ by
    have hzb : z ∈ Metric.ball a δ := Metric.closedBall_subset_ball (half_lt_self hδ) hz
    have heq : iteratedDerivWithin (m + 1) f (Metric.ball a δ) =ᶠ[nhds z]
        iteratedDeriv (m + 1) f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hzb] with w hw
      exact iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hball_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw)) hw
    exact (((hball_cd.continuousOn_iteratedDerivWithin le_rfl Metric.isOpen_ball.uniqueDiffOn z
      hzb).continuousAt (Metric.isOpen_ball.mem_nhds hzb)).congr heq).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall a (δ / 2)).exists_bound_of_continuousOn hcont
  refine Asymptotics.IsBigO.of_bound (|M| / ((m + 1).factorial : ℝ)) ?_
  filter_upwards [Metric.ball_mem_nhds a (half_pos hδ)] with y hy
  have hseg : Set.uIcc a y ⊆ Metric.closedBall a (δ / 2) :=
    Real.closedBall_eq_Icc.symm ▸ Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
      (Real.closedBall_eq_Icc ▸ Metric.ball_subset_closedBall hy)
  have htay := TauCeti.abs_sub_taylorWithinEval_le
    (fun z hz ↦ hball_cd.contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (half_lt_self hδ) (hseg hz))))
    fun z hz ↦ le_trans (by
      simpa only [Real.norm_eq_abs] using hM z (hseg (Set.Ioo_subset_Icc_self hz)))
      (le_abs_self M)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  calc |f y - taylorWithinEval f m Set.univ a y|
    _ ≤ |M| * |y - a| ^ (m + 1) / ((m + 1).factorial : ℝ) := htay
    _ = (|M| / ((m + 1).factorial : ℝ)) * |y - a| ^ (m + 1) := by ring

/-- Fixed-`n` asymptotic error estimate of Eq. (19): as `t → 0` for fixed `n : ℕ`,
`x(t) - R_{m₂}^n(x_{m₁}(t / 2^n)) = O((t / 2^n)^m)` where `m = min (m₁ + 1) (m₂ + 1)`. -/
theorem duplicationApprox_fixed_n_isBigO {x R : ℝ → ℝ} {x₀ : ℝ} {m₁ m₂ : ℕ} (n : ℕ)
    (hx₀ : x 0 = x₀) (hx : ContDiffAt ℝ (m₁ + 1) x 0) (hR : ContDiffAt ℝ (m₂ + 1) R x₀)
    (hR_eq : ∀ᶠ s in nhds (0 : ℝ), R (x s) = x (2 * s)) :
    (fun t : ℝ ↦
        x t - (taylorWithinEval R m₂ Set.univ x₀)^[n]
          (taylorWithinEval x m₁ Set.univ 0 (t / (2 : ℝ) ^ n))) =O[nhds (0 : ℝ)]
      fun t : ℝ ↦ (t / (2 : ℝ) ^ n) ^ min (m₁ + 1) (m₂ + 1) := by
  set m : ℕ := min (m₁ + 1) (m₂ + 1)
  let g : ℕ → ℝ → ℝ := fun k t ↦
    (taylorWithinEval R m₂ Set.univ x₀)^[k] (taylorWithinEval x m₁ Set.univ 0 (t / (2 : ℝ) ^ n))
  have hm_pos : 1 ≤ m := le_min (Nat.succ_pos m₁) (Nat.succ_pos m₂)
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow_le : ∀ {p q : ℕ}, p ≤ q → (fun t : ℝ ↦ t ^ q) =O[nhds (0 : ℝ)] fun t : ℝ ↦ t ^ p :=
    fun {p q} hpq ↦ Asymptotics.IsBigO.of_bound 1 <| by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      have ht1 : |t| ≤ 1 := by
        simpa [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.mp ht).le
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
      rw [pow_add, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, one_mul]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) p) (pow_le_one₀ (abs_nonneg t) ht1)
  have htend_mul : ∀ c : ℝ,
      Filter.Tendsto (fun t : ℝ ↦ c * (t / (2 : ℝ) ^ n)) (nhds (0 : ℝ)) (nhds 0) := fun c ↦ by
    have hc : Continuous fun t : ℝ ↦ c * (t / (2 : ℝ) ^ n) :=
      continuous_const.mul (continuous_id.div_const _)
    simpa only [zero_div, mul_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have h_lin_t : (fun t : ℝ ↦ t / (2 : ℝ) ^ n) =O[nhds (0 : ℝ)] fun t : ℝ ↦ t := by
    simpa only [div_eq_inv_mul] using
      (Asymptotics.isBigO_refl (fun t : ℝ ↦ t) (nhds 0)).const_mul_left ((2 : ℝ) ^ n)⁻¹
  have h_tend_div : Filter.Tendsto (fun t : ℝ ↦ t / (2 : ℝ) ^ n) (nhds (0 : ℝ)) (nhds 0) := by
    simpa only [one_mul] using htend_mul 1
  have hx_tay0 : (fun s : ℝ ↦ x s - taylorWithinEval x m₁ Set.univ 0 s) =O[nhds (0 : ℝ)]
      fun s : ℝ ↦ s ^ (m₁ + 1) := by
    simpa only [sub_zero] using isBigO_taylorWithinEval_sub_of_contDiffAt hx
  have hx_tay_t : (fun t : ℝ ↦ x (t / (2 : ℝ) ^ n) -
        taylorWithinEval x m₁ Set.univ 0 (t / (2 : ℝ) ^ n)) =O[nhds (0 : ℝ)] fun t : ℝ ↦ t ^ m :=
    ((hx_tay0.comp_tendsto h_tend_div).trans (h_lin_t.pow (m₁ + 1))).trans
      (hpow_le (min_le_left _ _))
  have hR_tay0 := isBigO_taylorWithinEval_sub_of_contDiffAt hR
  have hx_diff0 : DifferentiableAt ℝ x 0 := hx.differentiableAt (by simp)
  have hx_O : (fun s : ℝ ↦ x s - x₀) =O[nhds (0 : ℝ)] fun s : ℝ ↦ s := by
    simpa only [hx₀, sub_zero] using hx_diff0.isBigO_sub
  have hg_ind : ∀ k ≤ n,
      (fun t : ℝ ↦ g k t - x₀) =O[nhds (0 : ℝ)] (fun t : ℝ ↦ t) ∧
      (fun t : ℝ ↦ g k t - x ((2 : ℝ) ^ k * (t / (2 : ℝ) ^ n))) =O[nhds (0 : ℝ)]
        fun t : ℝ ↦ t ^ m := by
    intro k
    induction k with
    | zero =>
      intro _
      have hdiff_g0 : (fun t : ℝ ↦ g 0 t - x (t / (2 : ℝ) ^ n)) =O[nhds (0 : ℝ)]
          fun t : ℝ ↦ t ^ m := by
        simpa only [g, Function.iterate_zero, id_eq, neg_sub] using hx_tay_t.neg_left
      have h1 : (fun t : ℝ ↦ g 0 t - x (t / (2 : ℝ) ^ n)) =O[nhds (0 : ℝ)] fun t : ℝ ↦ t := by
        simpa only [pow_one] using hdiff_g0.trans (hpow_le hm_pos)
      have h2 : (fun t : ℝ ↦ x (t / (2 : ℝ) ^ n) - x₀) =O[nhds (0 : ℝ)] fun t : ℝ ↦ t :=
        (hx_O.comp_tendsto h_tend_div).trans h_lin_t
      exact ⟨by simpa only [sub_add_sub_cancel] using h1.add h2,
        by simpa only [pow_zero, one_mul] using hdiff_g0⟩
    | succ k ih =>
      intro hk1
      obtain ⟨ih_O, ih_err⟩ := ih (Nat.le_of_succ_le hk1)
      have h_tend_g : Filter.Tendsto (fun t : ℝ ↦ g k t) (nhds (0 : ℝ)) (nhds x₀) := by
        simpa using (ih_O.trans_tendsto continuous_id.continuousAt.tendsto).add_const x₀
      have h_tend_x : Filter.Tendsto (fun t : ℝ ↦ x ((2 : ℝ) ^ k * (t / (2 : ℝ) ^ n)))
          (nhds (0 : ℝ)) (nhds x₀) := by
        simpa only [Function.comp_def, hx₀] using
          hx_diff0.continuousAt.tendsto.comp (htend_mul ((2 : ℝ) ^ k))
      have hR_tay_g :
          (fun t : ℝ ↦ taylorWithinEval R m₂ Set.univ x₀ (g k t) - R (g k t)) =O[nhds 0]
            fun t : ℝ ↦ t ^ m := by
        have h1 : (fun t : ℝ ↦ taylorWithinEval R m₂ Set.univ x₀ (g k t) - R (g k t)) =O[nhds 0]
            fun t : ℝ ↦ (g k t - x₀) ^ (m₂ + 1) := by
          simpa only [Function.comp_def, neg_sub] using
            (hR_tay0.neg_left).comp_tendsto h_tend_g
        exact (h1.trans (ih_O.pow (m₂ + 1))).trans (hpow_le (min_le_right _ _))
      have hR_lip_g :
          (fun t : ℝ ↦ R (g k t) - R (x ((2 : ℝ) ^ k * (t / (2 : ℝ) ^ n)))) =O[nhds 0]
            fun t : ℝ ↦ t ^ m := by
        obtain ⟨U, hU_nhds, hU_cd⟩ := hR.contDiffOn (m := 1) (by simp) (by simp)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
        obtain ⟨K, hK⟩ := (hU_cd.mono (fun z hz ↦ hball
          (Metric.closedBall_subset_ball (half_lt_self hδ) hz))).exists_lipschitzOnWith one_ne_zero
          (convex_closedBall x₀ (δ / 2)) (isCompact_closedBall x₀ (δ / 2))
        refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound (K : ℝ) ?_) ih_err
        filter_upwards [h_tend_g.eventually (Metric.closedBall_mem_nhds x₀ (half_pos hδ)),
          h_tend_x.eventually (Metric.closedBall_mem_nhds x₀ (half_pos hδ))] with t hgt hxt
        simpa only [Real.norm_eq_abs, ← Real.dist_eq] using hK.dist_le_mul _ hgt _ hxt
      have herr_succ :
          (fun t : ℝ ↦ g (k + 1) t - x ((2 : ℝ) ^ (k + 1) * (t / (2 : ℝ) ^ n))) =O[nhds (0 : ℝ)]
            fun t : ℝ ↦ t ^ m := by
        have hsum : (fun t : ℝ ↦ g (k + 1) t - R (x ((2 : ℝ) ^ k * (t / (2 : ℝ) ^ n)))) =O[nhds 0]
            fun t : ℝ ↦ t ^ m := by
          have heq : (fun t : ℝ ↦ (taylorWithinEval R m₂ Set.univ x₀ (g k t) - R (g k t)) +
              (R (g k t) - R (x ((2 : ℝ) ^ k * (t / (2 : ℝ) ^ n))))) =
              fun t : ℝ ↦ g (k + 1) t - R (x ((2 : ℝ) ^ k * (t / (2 : ℝ) ^ n))) := by
            ext t; simp only [g, Function.iterate_succ_apply']; ring
          simpa only [heq] using hR_tay_g.add hR_lip_g
        refine hsum.congr' ?_ Filter.EventuallyEq.rfl
        filter_upwards [(htend_mul ((2 : ℝ) ^ k)).eventually hR_eq] with t ht
        rw [ht, ← mul_assoc, ← pow_succ']
      have h1 : (fun t : ℝ ↦ g (k + 1) t - x ((2 : ℝ) ^ (k + 1) * (t / (2 : ℝ) ^ n))) =O[nhds 0]
          fun t : ℝ ↦ t := by simpa only [pow_one] using herr_succ.trans (hpow_le hm_pos)
      have h2 : (fun t : ℝ ↦ x ((2 : ℝ) ^ (k + 1) * (t / (2 : ℝ) ^ n)) - x₀) =O[nhds 0]
          fun t : ℝ ↦ t :=
        (hx_O.comp_tendsto (htend_mul ((2 : ℝ) ^ (k + 1)))).trans (h_lin_t.const_mul_left _)
      exact ⟨by simpa only [sub_add_sub_cancel] using h1.add h2, herr_succ⟩
  have hpow_scale : (fun t : ℝ ↦ t ^ m) =O[nhds (0 : ℝ)] fun t : ℝ ↦ (t / (2 : ℝ) ^ n) ^ m := by
    refine (Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ n)
      (Filter.Eventually.of_forall fun t ↦ ?_)).pow m
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n)]
    have hmul : (2 : ℝ) ^ n * (|t| / (2 : ℝ) ^ n) = |t| := by field_simp [h2n_ne]
    linarith
  have hmain_eq : (fun t : ℝ ↦ -(g n t - x ((2 : ℝ) ^ n * (t / (2 : ℝ) ^ n)))) =
      fun t : ℝ ↦ x t - g n t := by
    ext t
    rw [show (2 : ℝ) ^ n * (t / (2 : ℝ) ^ n) = t by field_simp [h2n_ne], neg_sub]
  have h_neg : (fun t : ℝ ↦ x t - g n t) =O[nhds (0 : ℝ)] fun t : ℝ ↦ t ^ m := by
    simpa only [hmain_eq] using (hg_ind n le_rfl).2.neg_left
  exact h_neg.trans hpow_scale
/-! ### Exact `n`-Fold Duplication Formula, Fixed-`m₁` Corollary, and Convergence Witnesses -/

private theorem div_two_pow_mem_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected)
    (h0 : (0 : ℝ) ∈ I) {t : ℝ} (ht : t ∈ I) (k : ℕ) :
    t / (2 : ℝ) ^ k ∈ I := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rcases le_total 0 t with ht0 | ht0
  · exact hI.out h0 ht ⟨div_nonneg ht0 hpos.le, div_le_self ht0 h1⟩
  · refine hI.out ht h0 ⟨?_, div_nonpos_of_nonpos_of_nonneg ht0 hpos.le⟩
    rw [le_div_iff₀ hpos]
    nlinarith

/-- Exact `n`-fold duplication identity `R^[n] (x (t / 2^n)) = x t` on an order-connected domain
`I` containing `0` (Eq. (16) of the paper). -/
theorem iterate_doubleAngle_eq {x R : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (h0 : (0 : ℝ) ∈ I)
    (hR_eq : ∀ s ∈ I, 2 * s ∈ I → R (x s) = x (2 * s))
    (n : ℕ) {t : ℝ} (ht : t ∈ I) :
    R^[n] (x (t / (2 : ℝ) ^ n)) = x t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have harg : 2 * (t / (2 : ℝ) ^ (n + 1)) = t / (2 : ℝ) ^ n := by
      rw [pow_succ']
      field_simp [(pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0))]
    have hs_mem : t / (2 : ℝ) ^ (n + 1) ∈ I :=
      div_two_pow_mem_of_ordConnected hI h0 ht (n + 1)
    have h2s_mem : 2 * (t / (2 : ℝ) ^ (n + 1)) ∈ I := by
      rw [harg]
      exact div_two_pow_mem_of_ordConnected hI h0 ht n
    rw [Function.iterate_succ_apply, hR_eq _ hs_mem h2s_mem, harg]
    exact ih

/-- Global specialization of `iterate_doubleAngle_eq` when `R (x s) = x (2 * s)` holds on all of
`ℝ`. -/
theorem iterate_doubleAngle_eq_univ {x R : ℝ → ℝ} (hR_eq : ∀ s, R (x s) = x (2 * s))
    (n : ℕ) (t : ℝ) :
    R^[n] (x (t / (2 : ℝ) ^ n)) = x t :=
  iterate_doubleAngle_eq ⟨fun _ _ _ _ _ _ ↦ Set.mem_univ _⟩ (Set.mem_univ 0)
    (fun s _ _ ↦ hR_eq s) n (Set.mem_univ t)

private theorem two_pow_mul_step_le {a b L_R : ℝ} {m₁ : ℕ} (hab : a < b) (hm₁ : 2 ≤ m₁)
    (hL : 0 ≤ L_R) (hL_pow : L_R ≤ (2 : ℝ) ^ (m₁ - 1)) (n : ℕ) :
    L_R ^ n * ((b - a) / (2 : ℝ) ^ n) ^ (m₁ + 1) ≤
      (b - a) ^ (m₁ - 1) * ((b - a) / (2 : ℝ) ^ n) ^ 2 := by
  have hr : 0 < b - a := sub_pos.mpr hab
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hL_n : L_R ^ n ≤ ((2 : ℝ) ^ n) ^ (m₁ - 1) := by
    calc
      L_R ^ n ≤ ((2 : ℝ) ^ (m₁ - 1)) ^ n := pow_le_pow_left₀ hL hL_pow n
      _ = (2 : ℝ) ^ ((m₁ - 1) * n) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ (n * (m₁ - 1)) := by rw [mul_comm]
      _ = ((2 : ℝ) ^ n) ^ (m₁ - 1) := by rw [pow_mul]
  have hsplit : ((b - a) / (2 : ℝ) ^ n) ^ (m₁ + 1) =
      ((b - a) / (2 : ℝ) ^ n) ^ 2 * ((b - a) ^ (m₁ - 1) / ((2 : ℝ) ^ n) ^ (m₁ - 1)) := by
    have hexp : m₁ + 1 = 2 + (m₁ - 1) := by omega
    rw [hexp, pow_add, ← div_pow]
  rw [hsplit]
  have hden : (0 : ℝ) < ((2 : ℝ) ^ n) ^ (m₁ - 1) := pow_pos h2n _
  have hfrac : L_R ^ n * (1 / ((2 : ℝ) ^ n) ^ (m₁ - 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one hden]
    exact hL_n
  calc
    L_R ^ n * (((b - a) / (2 : ℝ) ^ n) ^ 2 * ((b - a) ^ (m₁ - 1) / ((2 : ℝ) ^ n) ^ (m₁ - 1)))
      = (L_R ^ n * (1 / ((2 : ℝ) ^ n) ^ (m₁ - 1))) *
          ((b - a) ^ (m₁ - 1) * ((b - a) / (2 : ℝ) ^ n) ^ 2) := by ring
    _ ≤ 1 * ((b - a) ^ (m₁ - 1) * ((b - a) / (2 : ℝ) ^ n) ^ 2) :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = (b - a) ^ (m₁ - 1) * ((b - a) / (2 : ℝ) ^ n) ^ 2 := one_mul _

/-- Fixed-`m₁` geometric convergence corollary: when `2 ≤ m₁` and `L_R ≤ 2 ^ (m₁ - 1)`, the
condition `L_R ^ n ((b - a) / 2^n)^(m₁ + 1) ≤ C₀ ((b - a) / 2^n)^2` holds automatically with
`C₀ = (b - a) ^ (m₁ - 1)`. -/
theorem duplicationPolygonalApprox_converges_of_two_pow_le {x R : ℝ → ℝ} {S : Set ℝ}
    {a b x₀ r₀ M_x M₂ L_R δ C₁ : ℝ} {m₁ : ℕ} {m₂ : ℕ → ℕ} {ε_R : ℕ → ℝ}
    (hab : a < b) (h0 : (0 : ℝ) ∈ Set.Icc a b) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hx_V : ∀ z ∈ Set.Icc (-r₀) r₀, ContDiffAt ℝ (m₁ + 1) x z)
    (hM_x : ∀ z ∈ Set.Icc (-r₀) r₀, |iteratedDeriv (m₁ + 1) x z| ≤ M_x)
    (hx_D : ContDiffOn ℝ 2 x (Set.Icc a b))
    (hM₂ : ∀ t ∈ Set.Icc a b, |iteratedDeriv 2 x t| ≤ M₂)
    (hR_eq : ∀ t ∈ Set.Icc a b, 2 * t ∈ Set.Icc a b → R (x t) = x (2 * t))
    (hL : 0 ≤ L_R) (hR_lip : ∀ y₁ ∈ S, ∀ y₂ ∈ S, |R y₁ - R y₂| ≤ L_R * |y₁ - y₂|)
    (hS_ball : ∀ t ∈ Set.Icc a b, Metric.closedBall (x t) δ ⊆ S)
    (hm₁ : 2 ≤ m₁) (hL_pow : L_R ≤ (2 : ℝ) ^ (m₁ - 1))
    (hεR_nonneg : ∀ n : ℕ, 0 ≤ ε_R n)
    (hR_approx : ∀ n : ℕ, ∀ y ∈ S, |taylorWithinEval R (m₂ n) Set.univ x₀ y - R y| ≤ ε_R n)
    (hC₁ : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, L_R ^ k) * ε_R n ≤ C₁ * ((b - a) / (2 : ℝ) ^ n) ^ 2) :
    (∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Set.Icc a b,
      |duplicationPolygonalApprox x R x₀ m₁ (m₂ n) n a b t - x t| ≤
        (M_x / ((m₁ + 1).factorial : ℝ) * (b - a) ^ (m₁ - 1) + C₁ + M₂ / 8) *
          ((b - a) / (2 : ℝ) ^ n) ^ 2) ∧
    TendstoUniformlyOn (fun n ↦ duplicationPolygonalApprox x R x₀ m₁ (m₂ n) n a b) x
      Filter.atTop (Set.Icc a b) :=
  duplicationPolygonalApprox_joint_converges (C₀ := (b - a) ^ (m₁ - 1))
    hab h0 hr₀ hδ hx_V hM_x hx_D hM₂ hR_eq hL hR_lip hS_ball
    (by omega) (two_pow_mul_step_le hab hm₁ hL hL_pow) hεR_nonneg hR_approx hC₁

/-- Concrete non-vacuity witness instantiating `exactDuplicationPolygonalApprox_converges` and
`duplicationPolygonalApprox_joint_converges` on `x = Real.exp`, `R(y) = y^2`, `x₀ = 1` on
`[0, 1 / 2]` with `m₁ = 4`, `m₂ = 2`, `L_R = 6`, and `ε_R = 0`. -/
theorem exp_duplicationPolygonalApprox_witness :
    let x : ℝ → ℝ := Real.exp
    let R : ℝ → ℝ := fun y ↦ y ^ 2
    (∀ y : ℝ, taylorWithinEval R 2 Set.univ 1 y = R y) ∧
    (∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |exactDuplicationPolygonalApprox x R 4 n 0 (1 / 2) t - x t| ≤
        (3 / 120 * (1 / 8) + 3 / 8) * ((1 / 2 - 0) / (2 : ℝ) ^ n) ^ 2) ∧
    TendstoUniformlyOn (fun n ↦ exactDuplicationPolygonalApprox x R 4 n 0 (1 / 2)) x
      Filter.atTop (Set.Icc 0 (1 / 2)) ∧
    (∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |duplicationPolygonalApprox x R 1 4 2 n 0 (1 / 2) t - x t| ≤
        (3 / 120 * (1 / 8) + 0 + 3 / 8) * ((1 / 2 - 0) / (2 : ℝ) ^ n) ^ 2) ∧
    TendstoUniformlyOn (fun n ↦ duplicationPolygonalApprox x R 1 4 2 n 0 (1 / 2)) x
      Filter.atTop (Set.Icc 0 (1 / 2)) := by
  intro x R
  have htaylor_R : ∀ y : ℝ, taylorWithinEval R 2 Set.univ 1 y = R y := by
    intro y
    have hderiv_R : deriv R = fun u : ℝ ↦ 2 * u := by ext u; simp [R]
    have hR1 : iteratedDeriv 1 R 1 = 2 := by rw [iteratedDeriv_one, hderiv_R]; norm_num
    have hR2 : iteratedDeriv 2 R 1 = 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_R]; simp
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDerivWithin_univ,
      iteratedDeriv_zero, hR1, hR2, smul_eq_mul, R]
    norm_num [Nat.factorial]; ring
  have hexp_le_three : ∀ z : ℝ, z ≤ 1 → Real.exp z ≤ 3 := fun z hz ↦
    le_trans (Real.exp_le_exp.mpr hz) (le_trans Real.exp_one_lt_d9.le (by norm_num))
  have hiter_exp : ∀ (k : ℕ) (z : ℝ), iteratedDeriv k Real.exp z = Real.exp z := by
    intro k z
    have hfn : Real.exp = fun s : ℝ ↦ Real.exp (1 * s) := by ext s; rw [one_mul]
    rw [hfn, iteratedDeriv_exp_const_mul]; simp
  have hM_x : ∀ z ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), |iteratedDeriv 5 x z| ≤ 3 := fun z hz ↦ by
    rw [hiter_exp 5 z, abs_of_pos (Real.exp_pos z)]; exact hexp_le_three z (by linarith [hz.2])
  have hM₂ : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), |iteratedDeriv 2 x t| ≤ 3 := fun t ht ↦ by
    rw [hiter_exp 2 t, abs_of_pos (Real.exp_pos t)]; exact hexp_le_three t (by linarith [ht.2])
  have hR_eq : ∀ t : ℝ, R (x t) = x (2 * t) := fun t ↦ by
    simp only [x, R, ← Real.exp_nat_mul]; ring_nf
  have hR_lip : ∀ y₁ ∈ Set.Icc (-3 : ℝ) 3, ∀ y₂ ∈ Set.Icc (-3 : ℝ) 3,
      |R y₁ - R y₂| ≤ 6 * |y₁ - y₂| := by
    intro y₁ hy₁ y₂ hy₂
    have hsum : |y₁ + y₂| ≤ 6 :=
      abs_le.mpr ⟨by linarith [hy₁.1, hy₂.1], by linarith [hy₁.2, hy₂.2]⟩
    have hdiff_eq : R y₁ - R y₂ = (y₁ + y₂) * (y₁ - y₂) := by simp only [R]; ring
    rw [hdiff_eq, abs_mul]
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  have hS_ball : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      Metric.closedBall (x t) 1 ⊆ Set.Icc (-3 : ℝ) 3 := by
    intro t ht y hy
    simp only [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
    have hexp_lo : 1 ≤ x t := Real.one_le_exp ht.1
    have hexp_sq : x t ^ 2 ≤ 4 := by
      have h2t : Real.exp (2 * t) ≤ 3 := hexp_le_three (2 * t) (by linarith [ht.2])
      have hmul : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; ring_nf
      dsimp [x]; linarith
    have hexp_hi : x t ≤ 2 := by nlinarith [Real.exp_pos t]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h_exact := exactDuplicationPolygonalApprox_converges
    (x := x) (R := R) (S := Set.Icc (-3 : ℝ) 3)
    (a := 0) (b := 1 / 2) (r₀ := 1 / 2) (M_x := 3) (M₂ := 3)
    (L_R := 6) (δ := 1) (C := (1 / 2 - 0 : ℝ) ^ (4 - 1)) (m₁ := 4)
    (by norm_num) ⟨le_rfl, by norm_num⟩ (by norm_num) zero_lt_one
    (fun z _ ↦ Real.contDiff_exp.contDiffAt) hM_x
    Real.contDiff_exp.contDiffOn hM₂ (fun t _ _ ↦ hR_eq t) (by norm_num) hR_lip hS_ball
    (by norm_num)
    (two_pow_mul_step_le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num) (by norm_num))
  have h_joint := duplicationPolygonalApprox_converges_of_two_pow_le
    (x := x) (R := R) (S := Set.Icc (-3 : ℝ) 3)
    (a := 0) (b := 1 / 2) (x₀ := 1) (r₀ := 1 / 2) (M_x := 3) (M₂ := 3)
    (L_R := 6) (δ := 1) (C₁ := 0) (m₁ := 4) (m₂ := fun _ ↦ 2) (ε_R := fun _ ↦ 0)
    (by norm_num) ⟨le_rfl, by norm_num⟩ (by norm_num) zero_lt_one
    (fun z _ ↦ Real.contDiff_exp.contDiffAt) hM_x
    Real.contDiff_exp.contDiffOn hM₂ (fun t _ _ ↦ hR_eq t) (by norm_num) hR_lip hS_ball
    (by norm_num) (by norm_num) (fun _ ↦ le_rfl)
    (fun _ y _ ↦ by rw [htaylor_R, sub_self, abs_zero]) (fun _ ↦ by simp)
  have hconst1 : (3 : ℝ) / ((4 + 1).factorial : ℝ) * (1 / 2 - 0) ^ (4 - 1) + 3 / 8 =
      3 / 120 * (1 / 8) + 3 / 8 := by norm_num [Nat.factorial]
  have hconst2 : (3 : ℝ) / ((4 + 1).factorial : ℝ) * (1 / 2 - 0) ^ (4 - 1) + 0 + 3 / 8 =
      3 / 120 * (1 / 8) + 0 + 3 / 8 := by norm_num [Nat.factorial]
  exact ⟨htaylor_R, hconst1 ▸ h_exact.1, h_exact.2, hconst2 ▸ h_joint.1, h_joint.2⟩

private theorem iteratedDeriv_one_div_one_sub (k : ℕ) :
    ∀ z < (1 : ℝ), iteratedDeriv k (fun t : ℝ ↦ 1 / (1 - t)) z =
      (k.factorial : ℝ) / (1 - z) ^ (k + 1) := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have hev : iteratedDeriv k (fun t : ℝ ↦ 1 / (1 - t)) =ᶠ[nhds z]
        fun w : ℝ ↦ (k.factorial : ℝ) * ((1 - w) ^ (k + 1))⁻¹ := by
      filter_upwards [Iio_mem_nhds hz] with w hw
      rw [ih w hw, div_eq_mul_inv]
    have hpow : HasDerivAt (fun w : ℝ ↦ (1 - w) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 - z) ^ k * (-1)) z :=
      ((hasDerivAt_id z).const_sub 1).pow (k + 1)
    have hne : (1 - z) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by linarith)
    have hinv : HasDerivAt (fun w : ℝ ↦ (k.factorial : ℝ) * ((1 - w) ^ (k + 1))⁻¹)
        ((k.factorial : ℝ) * (-(((k + 1 : ℕ) : ℝ) * (1 - z) ^ k * (-1)) /
          ((1 - z) ^ (k + 1)) ^ 2)) z :=
      (hpow.inv hne).const_mul (k.factorial : ℝ)
    rw [iteratedDeriv_succ, hev.deriv_eq, hinv.deriv]
    have hz1 : 1 - z ≠ 0 := by linarith
    rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hz1]; ring

/-- Concrete rational convergence witness instantiating `iterate_doubleAngle_eq` and
`exactDuplicationPolygonalApprox_converges` on the paper's First Example `x(t) = 1 / (1 - t)` and
`R(u) = u / (2 - u)` on `[0, 1 / 3]` with `S = Set.Icc (3 / 4) (7 / 4)`, `δ = 1 / 4`, `L_R = 32`,
and `m₁ = 6`. -/
theorem toy_exactDuplicationPolygonalApprox_witness :
    let x : ℝ → ℝ := fun t ↦ 1 / (1 - t)
    let R : ℝ → ℝ := fun u ↦ u / (2 - u)
    (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), R^[n] (x (t / (2 : ℝ) ^ n)) = x t) ∧
    TendstoUniformlyOn (fun n ↦ exactDuplicationPolygonalApprox x R 6 n 0 (1 / 3)) x
      Filter.atTop (Set.Icc 0 (1 / 3)) := by
  intro x R
  have hI_conn : (Set.Iio (1 : ℝ)).OrdConnected := ⟨fun _ _ _ hy _ hz ↦ lt_of_le_of_lt hz.2 hy⟩
  have hR_Iio : ∀ s ∈ Set.Iio (1 : ℝ), 2 * s ∈ Set.Iio (1 : ℝ) → R (x s) = x (2 * s) :=
    fun s hs h2s ↦
      ((isDoubleAngleFormulaOn_iff _ _ _ _).mp counterexample_isDoubleAngleFormula.1 s hs h2s).2
  have h_iter : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
      R^[n] (x (t / (2 : ℝ) ^ n)) = x t := fun n t ht ↦
    iterate_doubleAngle_eq hI_conn (by norm_num) hR_Iio n
      (by simp only [Set.mem_Iio]; linarith [ht.2])
  have hx_Iio : ContDiffOn ℝ (6 + 1) x (Set.Iio 1) :=
    contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id)
      (fun t ht ↦ by simp only [Set.mem_Iio] at ht; linarith)
  have hx_V : ∀ z ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), ContDiffAt ℝ (6 + 1) x z := fun z hz ↦
    hx_Iio.contDiffAt (Iio_mem_nhds (by linarith [hz.2]))
  have hderiv_bound : ∀ (k : ℕ) (z : ℝ), z ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) →
      |iteratedDeriv k x z| ≤ (k.factorial : ℝ) * 2 ^ (k + 1) := by
    intro k z hz
    have h1z_pos : 0 < 1 - z := by linarith [hz.2]
    have hinv_le : 1 / (1 - z) ≤ 2 := by rw [div_le_iff₀ h1z_pos]; linarith [hz.2]
    rw [iteratedDeriv_one_div_one_sub k z (by linarith [hz.2]), abs_div,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos h1z_pos _),
      div_eq_mul_inv, ← inv_pow, ← one_div]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_le _) (Nat.cast_nonneg _)
  have hM_x : ∀ z ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      |iteratedDeriv (6 + 1) x z| ≤ ((7 : ℕ).factorial : ℝ) * 2 ^ 8 := fun z hz ↦
    hderiv_bound 7 z hz
  have hx_D : ContDiffOn ℝ 2 x (Set.Icc (0 : ℝ) (1 / 3)) :=
    (hx_Iio.of_le (by norm_num)).mono
      (fun t ht ↦ by simp only [Set.mem_Iio]; linarith [ht.2])
  have hM₂ : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
      |iteratedDeriv 2 x t| ≤ ((2 : ℕ).factorial : ℝ) * 2 ^ 3 := fun t ht ↦
    hderiv_bound 2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hR_eq : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), 2 * t ∈ Set.Icc (0 : ℝ) (1 / 3) →
      R (x t) = x (2 * t) := fun t ht h2t ↦
    hR_Iio t (by simp only [Set.mem_Iio]; linarith [ht.2])
      (by simp only [Set.mem_Iio]; linarith [h2t.2])
  have hR_lip : ∀ y₁ ∈ Set.Icc (3 / 4 : ℝ) (7 / 4), ∀ y₂ ∈ Set.Icc (3 / 4 : ℝ) (7 / 4),
      |R y₁ - R y₂| ≤ 32 * |y₁ - y₂| := by
    intro y₁ hy₁ y₂ hy₂
    have hden1 : (1 / 4 : ℝ) ≤ 2 - y₁ := by linarith [hy₁.2]
    have hden2 : (1 / 4 : ℝ) ≤ 2 - y₂ := by linarith [hy₂.2]
    have hprod : (1 / 16 : ℝ) ≤ (2 - y₁) * (2 - y₂) := by nlinarith
    have hdiff : R y₁ - R y₂ = 2 * (y₁ - y₂) / ((2 - y₁) * (2 - y₂)) := by
      simp only [R]; field_simp [(by linarith : 2 - y₁ ≠ 0), (by linarith : 2 - y₂ ≠ 0)]; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < (2 - y₁) * (2 - y₂)), div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (y₁ - y₂)]
  have hS_ball : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
      Metric.closedBall (x t) (1 / 4) ⊆ Set.Icc (3 / 4 : ℝ) (7 / 4) := by
    intro t ht y hy
    simp only [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
    have h1t_lo : (2 / 3 : ℝ) ≤ 1 - t := by linarith [ht.2]
    have hx_lo : (1 : ℝ) ≤ x t := by simp only [x]; rw [le_div_iff₀ (by linarith)]; linarith [ht.1]
    have hx_hi : x t ≤ 3 / 2 := by simp only [x]; rw [div_le_iff₀ (by linarith)]; linarith
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h_conv := exactDuplicationPolygonalApprox_converges
    (x := x) (R := R) (S := Set.Icc (3 / 4 : ℝ) (7 / 4))
    (a := 0) (b := 1 / 3) (r₀ := 1 / 2)
    (M_x := ((7 : ℕ).factorial : ℝ) * 2 ^ 8) (M₂ := ((2 : ℕ).factorial : ℝ) * 2 ^ 3)
    (L_R := 32) (δ := 1 / 4) (C := (1 / 3 - 0 : ℝ) ^ (6 - 1)) (m₁ := 6)
    (by norm_num) ⟨le_rfl, by norm_num⟩ (by norm_num) (by norm_num)
    hx_V hM_x hx_D hM₂ hR_eq (by norm_num) hR_lip hS_ball (by norm_num)
    (two_pow_mul_step_le (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨h_iter, h_conv.2⟩

end Papers.arxiv_2012_04168
