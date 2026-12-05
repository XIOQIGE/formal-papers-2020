module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   polyexponential functions and degenerate Bell polynomials", arXiv:2002.02665,
   https://arxiv.org/abs/2002.02665, DOI: https://doi.org/10.1016/j.jmaa.2020.124017. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Core Definitions and Basic API for Degenerate Polyexponential and Bell Functions

Formalizes the core definitions and foundational analytic/algebraic API for Kim and Kim
(arXiv:2002.02665, JMAA 2020, `main.tex`), built on canonical
`PaperLib` carriers (`degenerateDescFactorial`, `Real.degenerateExp`):

- `cDegExp`: complex degenerate exponential $e_\lambda^x(t) = (1 + \lambda t)^{x/\lambda}$
  (reducing to $\exp(x t)$ at $\lambda = 0$), with power-series and derivative API.
- `polyExp`: Hardy's classical polyexponential function $e(x, a \mid s)$ (eq. (6)), pole-guarded
  away from $a \in \{0, -1, -2, \dots\}$.
- `degPolyExp`: degenerate polyexponential function $e_\lambda(x, \delta \mid s)$ (eq. (14)),
  pole-guarded away from $\delta \in \{0, -1, -2, \dots\}$, with summability and series API.
- `newDegBellPoly`, `newDegBellNum`: new-type degenerate Bell polynomials
  $\mathrm{Bel}_{n,\lambda}(x)$ (eq. (35)) and numbers $\mathrm{Bel}_{n,\lambda}$, defined via the
  generating function $t \mapsto e_\lambda(x e^t) e_\lambda^{-1}(x)$, together with analyticity
  and local factorization near $t = 0$.
- `one_add_mul_mem_slitPlane_of_norm_lt_one`, `one_add_mul_ne_zero_of_norm_lt_one`,
  `forall_add_ne_zero_of_re_pos`, `forall_add_ne_zero_one`: slit-plane and pole-free domain
  guards used throughout downstream modules.

## Source correspondence

- `main.tex`:
  - Eq. (6)–(7): `polyExp`, `mul_polyExp_one_one`.
  - Eq. (8): `cDegExp`, `cDegExp_ofReal`, `hasSum_cDegExp`, `tendsto_cDegExp_zero`.
  - Eq. (14): `degPolyExp`, `degPolyExp_zero_arg`, `degPolyExp_zero_left`.
  - Eq. (15) (part 1): `degPolyExp_zero_exp`.
  - Eq. (35): `newDegBellPoly`, `newDegBellNum`, `analyticAt_cDegExp_mul_exp_mul_inv`.

## Formalization Notes

None in the definitions module itself; convergence restrictions (`|λ x| < 1`, `λ = 0`, or
terminating `λ = 1 / m`) and denominator/branch guards are documented in
`README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped Topology Complex

namespace Papers.arxiv_2002_02665

/-! ### 1. Complex degenerate exponential $e_\lambda^x(t)$ -/

section ComplexDegExp

/-- The complex degenerate exponential function
$e_\lambda^x(t) = (1 + \lambda t)^{x / \lambda}$ for $\lambda \neq 0$ and $\exp(x t)$ for
$\lambda = 0$. -/
noncomputable def cDegExp (lam x t : ℂ) : ℂ :=
  if lam = 0 then Complex.exp (x * t) else (1 + lam * t) ^ (x / lam)

/-- Definitional unfolding of `cDegExp`. -/
theorem cDegExp_def (lam x t : ℂ) :
    cDegExp lam x t = if lam = 0 then Complex.exp (x * t) else (1 + lam * t) ^ (x / lam) := by
  unfold cDegExp; rfl

@[simp, grind =]
theorem cDegExp_zero_left (x t : ℂ) : cDegExp 0 x t = Complex.exp (x * t) := by
  simp [cDegExp_def]

theorem cDegExp_of_ne_zero {lam : ℂ} (hlam : lam ≠ 0) (x t : ℂ) :
    cDegExp lam x t = (1 + lam * t) ^ (x / lam) := by
  simp [cDegExp_def, hlam]

@[simp, grind =]
theorem cDegExp_zero_right (lam t : ℂ) : cDegExp lam 0 t = 1 := by
  by_cases h : lam = 0 <;> simp [cDegExp_def, h]

@[simp, grind =]
theorem cDegExp_zero_arg (lam x : ℂ) : cDegExp lam x 0 = 1 := by
  by_cases h : lam = 0 <;> simp [cDegExp_def, h]

/-- Compatibility with `Real.degenerateExp` on the real positivity domain $1 + \lambda t > 0$. -/
theorem cDegExp_ofReal {lam x t : ℝ} (hpos : 0 < 1 + lam * t) :
    cDegExp (lam : ℂ) (x : ℂ) (t : ℂ) = (Real.degenerateExp lam x t : ℂ) := by
  by_cases h : lam = 0
  · subst h
    simp [cDegExp_def, Real.degenerateExp_zero_left, Complex.ofReal_exp]
  · have hc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    rw [cDegExp_of_ne_zero hc, Real.degenerateExp_of_ne_zero h]
    norm_cast
    exact (Complex.ofReal_cpow hpos.le (x / lam)).symm

/-- When $\|\lambda t\| < 1$, we have $\mathrm{Re}(1 + \lambda t) > 0$, hence
$1 + \lambda t \in \mathrm{slitPlane}$ and $1 + \lambda t \neq 0$. -/
theorem one_add_mul_mem_slitPlane_of_norm_lt_one {lam t : ℂ} (h : ‖lam * t‖ < 1) :
    1 + lam * t ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : -(lam * t).re ≤ ‖lam * t‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  simp only [Complex.add_re, Complex.one_re]
  linarith

theorem one_add_mul_ne_zero_of_norm_lt_one {lam t : ℂ} (h : ‖lam * t‖ < 1) :
    1 + lam * t ≠ 0 :=
  Complex.slitPlane_ne_zero (one_add_mul_mem_slitPlane_of_norm_lt_one h)

/-- Multiplicative addition law $e_\lambda^{x + y}(t) = e_\lambda^x(t) e_\lambda^y(t)$ whenever
$1 + \lambda t \neq 0$. -/
theorem cDegExp_add {lam : ℂ} (x y t : ℂ) (h : 1 + lam * t ≠ 0) :
    cDegExp lam (x + y) t = cDegExp lam x t * cDegExp lam y t := by
  by_cases hlam : lam = 0
  · subst hlam; simp [add_mul, Complex.exp_add]
  · simp only [cDegExp_of_ne_zero hlam, add_div, Complex.cpow_add _ _ h]

/-- Inversion identity $e_\lambda^{-x}(t) = (e_\lambda^x(t))^{-1}$ whenever $1 + \lambda t \neq 0$.
-/
theorem cDegExp_neg {lam : ℂ} (x t : ℂ) (h : 1 + lam * t ≠ 0) :
    cDegExp lam (-x) t = (cDegExp lam x t)⁻¹ := by
  by_cases hlam : lam = 0
  · subst hlam; simp [← Complex.exp_neg]
  · simp only [cDegExp_of_ne_zero hlam, neg_div, Complex.cpow_neg]

theorem cDegExp_ne_zero {lam x t : ℂ} (h : lam = 0 ∨ 1 + lam * t ≠ 0) :
    cDegExp lam x t ≠ 0 := by
  rcases h with rfl | hne
  · simp [Complex.exp_ne_zero]
  · by_cases hlam : lam = 0
    · subst hlam; simp [Complex.exp_ne_zero]
    · rw [cDegExp_of_ne_zero hlam]
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl hne)

/-- Algebraic conversion between `Ring.choose (x / lam) k` and
`degenerateDescFactorial lam x k`. -/
private lemma factorial_mul_choose_mul_pow_eq_degDesc {lam : ℂ} (hlam : lam ≠ 0) (x : ℂ)
    (k : ℕ) :
    (k.factorial : ℂ) * Ring.choose (x / lam) k * lam ^ k = degenerateDescFactorial lam x k := by
  have h1 : (k.factorial : ℂ) * Ring.choose (x / lam) k =
      (descPochhammer ℤ k).smeval (x / lam) := by
    simpa [nsmul_eq_mul] using (Ring.descPochhammer_eq_factorial_smul_choose (x / lam) k).symm
  rw [h1]
  clear h1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, pow_one, ← Polynomial.C_eq_natCast, Polynomial.smeval_C, pow_zero,
      zsmul_eq_mul, mul_one, pow_succ, degenerateDescFactorial_succ, ← ih]
    calc ((descPochhammer ℤ k).smeval (x / lam) * (x / lam - (k : ℂ))) * (lam ^ k * lam)
        = ((descPochhammer ℤ k).smeval (x / lam) * lam ^ k) * ((x / lam - (k : ℂ)) * lam) := by
          ring
      _ = ((descPochhammer ℤ k).smeval (x / lam) * lam ^ k) * (x - (k : ℂ) * lam) := by
          congr 1; field_simp [hlam]

/-- Generalized binomial expansion
$\sum_{k=0}^{\infty} \frac{(x)_{k,\lambda}}{k!} t^k = e_\lambda^x(t)$ on $\{|\lambda t| < 1\}$
(and for all $t \in \mathbb{C}$ when $\lambda = 0$). -/
theorem hasSum_cDegExp {lam x t : ℂ} (ht : lam = 0 ∨ ‖lam * t‖ < 1) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam x k * t ^ k / (k.factorial : ℂ))
      (cDegExp lam x t) := by
  rcases ht with rfl | hlt
  · simp only [cDegExp_zero_left, degenerateDescFactorial_zero_left]
    have hs := NormedSpace.expSeries_div_hasSum_exp (x * t)
    rw [← Complex.exp_eq_exp_ℂ] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [mul_pow, mul_div_assoc]
  · by_cases hlam : lam = 0
    · subst hlam
      simp only [cDegExp_zero_left, degenerateDescFactorial_zero_left]
      have hs := NormedSpace.expSeries_div_hasSum_exp (x * t)
      rw [← Complex.exp_eq_exp_ℂ] at hs
      refine hs.congr_fun fun k ↦ ?_
      rw [mul_pow, mul_div_assoc]
    · rw [cDegExp_of_ne_zero hlam]
      have hs := Complex.hasSum_choose_mul_pow (x / lam) hlt
      refine hs.congr_fun fun k ↦ ?_
      have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [mul_pow, ← factorial_mul_choose_mul_pow_eq_degDesc hlam x k]
      field_simp [hk0]

/-- Finite polynomial expansion at $\lambda = 1 / m$ ($m \ge 1$) for $e_\lambda(t) = (1 + t / m)^m$,
valid for all $t \in \mathbb{C}$. -/
theorem hasSum_cDegExp_one_of_inv_nat {m : ℕ} (hm : 1 ≤ m) (t : ℂ) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial ((m : ℂ)⁻¹) 1 k * t ^ k / (k.factorial : ℂ))
      (cDegExp ((m : ℂ)⁻¹) 1 t) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam : ((m : ℂ)⁻¹) ≠ 0 := inv_ne_zero hm0
  rw [cDegExp_of_ne_zero hlam, one_div, inv_inv, Complex.cpow_natCast]
  have hbin : (1 + (m : ℂ)⁻¹ * t) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        degenerateDescFactorial ((m : ℂ)⁻¹) 1 k * t ^ k / (k.factorial : ℂ) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdesc : degenerateDescFactorial ((m : ℂ)⁻¹) 1 k =
        (m : ℂ)⁻¹ ^ k * ((m.factorial / (m - k).factorial : ℕ) : ℂ) := by
      have h1 := degenerateDescFactorial_def ((m : ℂ)⁻¹) (1 : ℂ) k
      have hnat : (∏ j ∈ Finset.range k, ((m : ℂ) - (j : ℂ))) =
          ((m.factorial / (m - k).factorial : ℕ) : ℂ) := by
        rw [← Nat.descFactorial_eq_div hkm]
        clear h1
        have hch : ∀ l ≤ m, (∏ j ∈ Finset.range l, ((m : ℂ) - (j : ℂ))) =
            (m.descFactorial l : ℂ) := by
          intro l hl
          induction l with
          | zero => simp
          | succ l ihl =>
            rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul,
              Nat.cast_sub (by omega : l ≤ m), ihl (by omega)]
            ring
        exact hch k hkm
      rw [h1]
      calc ∏ j ∈ Finset.range k, ((1 : ℂ) - (j : ℂ) * (m : ℂ)⁻¹)
          = ∏ j ∈ Finset.range k, (m : ℂ)⁻¹ * ((m : ℂ) - (j : ℂ)) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            field_simp [hm0]
        _ = (m : ℂ)⁻¹ ^ k * ∏ j ∈ Finset.range k, ((m : ℂ) - (j : ℂ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        _ = (m : ℂ)⁻¹ ^ k * ((m.factorial / (m - k).factorial : ℕ) : ℂ) := by rw [hnat]
    have hch_eq : (m.choose k : ℂ) =
        ((m.factorial / (m - k).factorial : ℕ) : ℂ) / (k.factorial : ℂ) := by
      have hdvd : (m - k).factorial ∣ m.factorial := Nat.factorial_dvd_factorial (by omega)
      have hfac := Nat.choose_mul_factorial_mul_factorial hkm
      have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmk0 : ((m - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hdiv : ((m.factorial / (m - k).factorial : ℕ) : ℂ) * ((m - k).factorial : ℂ) =
          (m.factorial : ℂ) := by exact_mod_cast Nat.div_mul_cancel hdvd
      have hfac_c : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
          (m.factorial : ℂ) := by exact_mod_cast hfac
      field_simp [hk0]
      exact mul_right_cancel₀ hmk0 (by rw [hfac_c, hdiv])
    rw [hdesc, hch_eq, mul_pow, one_pow, mul_one]
    ring
  rw [hbin]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hzero : degenerateDescFactorial ((m : ℂ)⁻¹) 1 k = 0 := by
    rw [degenerateDescFactorial_def]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m < k)) ?_
    simp [hm0]
  simp [hzero]

/-- Derivative of $x \mapsto e_\lambda(x)$ whenever $\lambda = 0$ or $1 + \lambda x \in
\mathrm{slitPlane}$. -/
theorem hasDerivAt_cDegExp_one {lam x : ℂ} (hx : lam = 0 ∨ 1 + lam * x ∈ Complex.slitPlane) :
    HasDerivAt (fun t ↦ cDegExp lam 1 t) (cDegExp lam 1 x * (1 + lam * x)⁻¹) x := by
  by_cases hlam : lam = 0
  · subst hlam
    simpa [cDegExp_zero_left] using (hasDerivAt_id x).cexp
  · have hsp : 1 + lam * x ∈ Complex.slitPlane := hx.resolve_left hlam
    have hlin : HasDerivAt (fun t : ℂ ↦ 1 + lam * t) lam x := by
      simpa using ((hasDerivAt_id x).const_mul lam).const_add 1
    have hcpow := hlin.cpow_const (c := 1 / lam) hsp
    have heq : (fun t ↦ cDegExp lam 1 t) = fun t ↦ (1 + lam * t) ^ (1 / lam) :=
      funext (cDegExp_of_ne_zero hlam 1)
    rw [heq]
    refine hcpow.congr_deriv ?_
    have h1 : (1 / lam) * (1 + lam * x) ^ (1 / lam - 1) * lam =
        (1 + lam * x) ^ (1 / lam - 1) := by
      field_simp [hlam]
    rw [h1, cDegExp_of_ne_zero hlam]
    have hne : 1 + lam * x ≠ 0 := Complex.slitPlane_ne_zero hsp
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hne, Complex.cpow_neg_one]

/-- Classical exponential limit $\lim_{\lambda \to 0} e_\lambda^x(t) = \exp(x t)$ for all
$x, t \in \mathbb{C}$. -/
theorem tendsto_cDegExp_zero (x t : ℂ) :
    Tendsto (fun lam : ℂ ↦ cDegExp lam x t) (𝓝 0) (𝓝 (Complex.exp (x * t))) := by
  have hlog : HasDerivAt (fun lam : ℂ ↦ Complex.log (1 + lam * t)) t 0 := by
    have hlin : HasDerivAt (fun lam : ℂ ↦ 1 + lam * t) t 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const t).const_add 1
    simpa using hlin.clog (by simp : (1 : ℂ) + 0 * t ∈ Complex.slitPlane)
  have hslope : Tendsto (fun lam : ℂ ↦ Complex.log (1 + lam * t) / lam)
      (𝓝[≠] (0 : ℂ)) (𝓝 t) := by
    simpa [div_eq_inv_mul] using hlog.tendsto_slope_zero
  have hexp : Tendsto (fun lam : ℂ ↦ Complex.exp (x * (Complex.log (1 + lam * t) / lam)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (Complex.exp (x * t))) :=
    (Complex.continuous_exp.tendsto _).comp (hslope.const_mul x)
  have hmem : ∀ᶠ lam in 𝓝[≠] (0 : ℂ), 1 + lam * t ≠ 0 := by
    have hc : Continuous (fun lam : ℂ ↦ 1 + lam * t) := by fun_prop
    have ht1 : Tendsto (fun lam : ℂ ↦ 1 + lam * t) (𝓝 0) (𝓝 1) := by
      simpa using hc.tendsto 0
    exact nhdsWithin_le_nhds (ht1.eventually (isOpen_ne.mem_nhds one_ne_zero))
  have heq : (fun lam : ℂ ↦ Complex.exp (x * (Complex.log (1 + lam * t) / lam))) =ᶠ[𝓝[≠] 0]
      fun lam : ℂ ↦ cDegExp lam x t := by
    filter_upwards [self_mem_nhdsWithin, hmem] with lam hlam hne
    rw [cDegExp_of_ne_zero hlam, Complex.cpow_def_of_ne_zero hne]
    congr 1; ring
  have hlim_ne : Tendsto (fun lam : ℂ ↦ cDegExp lam x t) (𝓝[≠] (0 : ℂ))
      (𝓝 (Complex.exp (x * t))) := hexp.congr' heq
  have hcont : ContinuousWithinAt (fun lam : ℂ ↦ cDegExp lam x t) {(0 : ℂ)}ᶜ 0 := by
    simpa [ContinuousWithinAt, cDegExp_zero_left] using hlim_ne
  simpa [ContinuousAt, cDegExp_zero_left] using (continuousWithinAt_compl_self.mp hcont).tendsto

end ComplexDegExp

/-! ### 2. Polyexponential functions $e(x, a \mid s)$ and $e_\lambda(x, \delta \mid s)$ -/

section Polyexponential

/-- Hardy's classical polyexponential function
$e(x, a \mid s) = \sum_{n=0}^{\infty} \frac{x^n}{(n + a)^s n!}$ (eq. (6)), guarded to return
`0` if $n + a = 0$ for some $n \in \mathbb{N}$. -/
noncomputable def polyExp (x a s : ℂ) : ℂ :=
  by classical
    exact if ∀ n : ℕ, (n : ℂ) + a ≠ 0 then
      ∑' n : ℕ, x ^ n / (((n : ℂ) + a) ^ s * (n.factorial : ℂ))
    else 0

theorem polyExp_def (x a s : ℂ) :
    polyExp x a s =
      let _ := Classical.propDecidable
      if ∀ n : ℕ, (n : ℂ) + a ≠ 0 then
        ∑' n : ℕ, x ^ n / (((n : ℂ) + a) ^ s * (n.factorial : ℂ))
      else 0 := by
  unfold polyExp; rfl

theorem polyExp_of_forall_add_ne_zero (x : ℂ) {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0)
    (s : ℂ) :
    polyExp x a s = ∑' n : ℕ, x ^ n / (((n : ℂ) + a) ^ s * (n.factorial : ℂ)) := by
  classical rw [polyExp_def, ite_eq_left ha]

/-- Eq. (7): $x \cdot e(x, 1 \mid 1) = e^x - 1$ for all $x \in \mathbb{C}$. -/
theorem mul_polyExp_one_one (x : ℂ) : x * polyExp x 1 1 = Complex.exp x - 1 := by
  have ha : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 := fun n ↦ by exact_mod_cast Nat.succ_ne_zero n
  rw [polyExp_of_forall_add_ne_zero x ha 1]
  have hs := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Complex.exp_eq_exp_ℂ] at hs
  have h1 := hs.summable.tsum_eq_zero_add
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  have hshift : (∑' n : ℕ, x ^ (n + 1) / ((n + 1).factorial : ℂ)) =
      x * ∑' n : ℕ, x ^ n / (((n : ℂ) + 1) ^ (1 : ℂ) * (n.factorial : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ', Complex.cpow_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [hs.tsum_eq] at h1
  rw [← hshift]
  linear_combination -h1

/-- The degenerate polyexponential function
$e_\lambda(x, \delta \mid s) = \sum_{n=0}^{\infty} \frac{(1)_{n,\lambda}}{n!(n + \delta)^s} x^n$
(eq. (14)), guarded to return `0` if $n + \delta = 0$ for some $n \in \mathbb{N}$. -/
noncomputable def degPolyExp (lam x δ s : ℂ) : ℂ :=
  by classical
    exact if ∀ n : ℕ, (n : ℂ) + δ ≠ 0 then
      ∑' n : ℕ, degenerateDescFactorial lam 1 n * x ^ n / ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ s)
    else 0

theorem degPolyExp_def (lam x δ s : ℂ) :
    degPolyExp lam x δ s =
      let _ := Classical.propDecidable
      if ∀ n : ℕ, (n : ℂ) + δ ≠ 0 then
        ∑' n : ℕ,
          degenerateDescFactorial lam 1 n * x ^ n / ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ s)
      else 0 := by
  unfold degPolyExp; rfl

theorem degPolyExp_of_forall_add_ne_zero (lam x : ℂ) {δ : ℂ}
    (hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0) (s : ℂ) :
    degPolyExp lam x δ s =
      ∑' n : ℕ,
        degenerateDescFactorial lam 1 n * x ^ n / ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ s) := by
  classical rw [degPolyExp_def, ite_eq_left hδ]

@[simp, grind =]
theorem degPolyExp_of_exists_add_eq_zero (lam x : ℂ) {δ : ℂ}
    (hδ : ∃ n : ℕ, (n : ℂ) + δ = 0) (s : ℂ) : degPolyExp lam x δ s = 0 := by
  classical rw [degPolyExp_def, ite_eq_right (by push Not; exact hδ)]

theorem forall_add_ne_zero_of_re_pos {δ : ℂ} (hδ : 0 < δ.re) :
    ∀ n : ℕ, (n : ℂ) + δ ≠ 0 := fun n h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem forall_add_ne_zero_one : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 :=
  fun n ↦ by exact_mod_cast Nat.succ_ne_zero n

@[simp, grind =]
theorem degPolyExp_zero_arg (lam : ℂ) {δ : ℂ} (hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0) (s : ℂ) :
    degPolyExp lam 0 δ s = δ ^ (-s) := by
  rw [degPolyExp_of_forall_add_ne_zero lam 0 hδ s, tsum_eq_single 0]
  · simp [Complex.cpow_neg]
  · intro n hn; simp [zero_pow hn]

@[simp, grind =]
theorem degPolyExp_zero_left (x δ s : ℂ) : degPolyExp 0 x δ s = polyExp x δ s := by
  by_cases hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0
  · rw [degPolyExp_of_forall_add_ne_zero 0 x hδ s, polyExp_of_forall_add_ne_zero x hδ s]
    refine tsum_congr fun n ↦ ?_
    simp [degenerateDescFactorial_zero_left, mul_comm ((n.factorial : ℂ))]
  · classical rw [degPolyExp_def, polyExp_def, ite_eq_right hδ, ite_eq_right hδ]

@[simp]
theorem degenerateDescFactorial_inv_nat_one_eq_zero {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    degenerateDescFactorial ((m : ℂ)⁻¹) 1 n = 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [degenerateDescFactorial_def]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hmn) ?_
  simp [hm0]

/-- Polynomial-weighted exponential bound on the degenerate series terms
$(1)_{n,\lambda} x^n / n!$ when $\lambda = 0$ or $\|\lambda x\| < 1$: for every $M \in \mathbb{N}$,
$(n + 1)^M \|(1)_{n,\lambda} x^n / n!\|$ is summable. -/
theorem summable_pow_mul_norm_degExpTerm {lam x : ℂ} (hx : lam = 0 ∨ ‖lam * x‖ < 1) (M : ℕ) :
    Summable (fun n : ℕ ↦
      ((n + 1 : ℝ) ^ M) * ‖degenerateDescFactorial lam 1 n * x ^ n / (n.factorial : ℂ)‖) := by
  have hlt : ‖lam * x‖ < 1 := by
    rcases hx with rfl | h
    · simp
    · exact h
  set r : ℝ := (‖lam * x‖ + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hlr : ‖lam * x‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  let u : ℕ → ℝ := fun n ↦
    ((n + 1 : ℝ) ^ M) * ‖degenerateDescFactorial lam 1 n * x ^ n / (n.factorial : ℂ)‖
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ by positivity
  have ht_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio_lim :
      Tendsto (fun n : ℕ ↦
        (1 + 1 / ((n : ℝ) + 1)) ^ M * (‖x‖ / ((n : ℝ) + 1) + ‖lam * x‖))
        atTop (𝓝 ‖lam * x‖) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) ^ M) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add ht_inv).pow M
    have h2 : Tendsto (fun n : ℕ ↦ ‖x‖ / ((n : ℝ) + 1) + ‖lam * x‖) atTop (𝓝 ‖lam * x‖) := by
      have hdiv : Tendsto (fun n : ℕ ↦ ‖x‖ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using ht_inv.const_mul ‖x‖
      simpa using hdiv.add tendsto_const_nhds
    simpa using h1.mul h2
  obtain ⟨N, hN⟩ := (hratio_lim.eventually (eventually_le_nhds hlr)).exists_forall_of_atTop
  have hu_step : ∀ n ≥ N, u (n + 1) ≤ r * u n := fun n hn ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfac : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hu_eq : u (n + 1) = u n *
        ((1 + 1 / ((n : ℝ) + 1)) ^ M * (‖(1 - (n : ℂ) * lam) * x‖ / ((n : ℝ) + 1))) := by
      dsimp [u]
      rw [degenerateDescFactorial_succ, pow_succ, hfac, Nat.cast_mul]
      have hnorm :
          ‖degenerateDescFactorial lam 1 n * (1 - (n : ℂ) * lam) * (x ^ n * x) /
              (((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ))‖ =
            ‖degenerateDescFactorial lam 1 n * x ^ n / (n.factorial : ℂ)‖ *
              (‖(1 - (n : ℂ) * lam) * x‖ / ((n : ℝ) + 1)) := by
        rw [show degenerateDescFactorial lam 1 n * (1 - (n : ℂ) * lam) * (x ^ n * x) /
              (((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ)) =
            (degenerateDescFactorial lam 1 n * x ^ n / (n.factorial : ℂ)) *
              (((1 - (n : ℂ) * lam) * x) / ((n + 1 : ℕ) : ℂ)) by ring]
        rw [norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
          Nat.cast_add, Nat.cast_one]
      rw [hnorm, show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring,
        show ((n : ℝ) + 2) ^ M = ((n : ℝ) + 1) ^ M * ((1 + 1 / ((n : ℝ) + 1)) ^ M) by
          rw [← mul_pow]; congr 1; field_simp [hn1.ne']; ring]
      ring
    have hsub : ‖(1 - (n : ℂ) * lam) * x‖ / ((n : ℝ) + 1) ≤
        ‖x‖ / ((n : ℝ) + 1) + ‖lam * x‖ := by
      rw [sub_mul, one_mul, mul_assoc]
      have htri : ‖x - (n : ℂ) * (lam * x)‖ ≤ ‖x‖ + (n : ℝ) * ‖lam * x‖ := by
        calc ‖x - (n : ℂ) * (lam * x)‖ ≤ ‖x‖ + ‖(n : ℂ) * (lam * x)‖ := norm_sub_le _ _
          _ = ‖x‖ + (n : ℝ) * ‖lam * x‖ := by rw [norm_mul, Complex.norm_natCast]
      have hnum : ‖x‖ + (n : ℝ) * ‖lam * x‖ ≤ ‖x‖ + ((n : ℝ) + 1) * ‖lam * x‖ := by
        have : 0 ≤ ‖lam * x‖ := norm_nonneg _
        linarith
      calc ‖x - (n : ℂ) * (lam * x)‖ / ((n : ℝ) + 1)
          ≤ (‖x‖ + ((n : ℝ) + 1) * ‖lam * x‖) / ((n : ℝ) + 1) :=
            div_le_div_of_nonneg_right (htri.trans hnum) hn1.le
        _ = ‖x‖ / ((n : ℝ) + 1) + ‖lam * x‖ := by field_simp [hn1.ne']
    have hcoeff_nn : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) ^ M := by positivity
    calc u (n + 1)
        ≤ u n * ((1 + 1 / ((n : ℝ) + 1)) ^ M * (‖x‖ / ((n : ℝ) + 1) + ‖lam * x‖)) := by
          rw [hu_eq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub hcoeff_nn) (hu_nn n)
      _ ≤ u n * r := mul_le_mul_of_nonneg_left (hN n hn) (hu_nn n)
      _ = r * u n := mul_comm _ _
  have hu_le : ∀ k : ℕ, u (N + k) ≤ u N * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc u (N + (k + 1)) = u (N + k + 1) := by ring_nf
        _ ≤ r * u (N + k) := hu_step (N + k) (Nat.le_add_right N k)
        _ ≤ r * (u N * r ^ k) := mul_le_mul_of_nonneg_left ih hr0
        _ = u N * r ^ (k + 1) := by rw [pow_succ]; ring
  have hsum_tail : Summable (fun k : ℕ ↦ u (N + k)) :=
    Summable.of_nonneg_of_le (fun k ↦ hu_nn (N + k)) hu_le
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (u N))
  have hshift : (fun n ↦ u (n + N)) = fun k ↦ u (N + k) := funext fun n ↦ by rw [add_comm]
  exact (summable_nat_add_iff N).mp (hshift ▸ hsum_tail)

private lemma norm_inv_add_cpow_le_of_le {δ s : ℂ} {N₀ : ℕ}
    (hN₀ : 2 * (‖δ‖ + 1) ≤ (N₀ : ℝ)) {n : ℕ} (hn : N₀ ≤ n) :
    ‖(((n : ℂ) + δ) ^ s)⁻¹‖ ≤
      Real.exp (Real.pi * |s.im|) * (2 : ℝ) ^ (Nat.ceil (max (-s.re) 0)) *
        ((n + 1 : ℝ) ^ (Nat.ceil (max (-s.re) 0))) := by
  have hn_ge : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn : 0 ≤ ‖δ‖ := norm_nonneg δ
  have h1 : (1 : ℝ) ≤ (n : ℝ) / 2 := by linarith
  have h2 : (n : ℝ) / 2 ≤ ‖(n : ℂ) + δ‖ := by
    have htri : (n : ℝ) - ‖δ‖ ≤ ‖(n : ℂ) + δ‖ := by
      have := norm_sub_norm_le (n : ℂ) (-δ)
      simpa [Complex.norm_natCast] using this
    linarith
  have h3 : ‖(n : ℂ) + δ‖ ≤ 2 * (n + 1 : ℝ) := by
    calc ‖(n : ℂ) + δ‖ ≤ ‖(n : ℂ)‖ + ‖δ‖ := norm_add_le _ _
      _ ≤ (n : ℝ) + (N₀ : ℝ) / 2 := by rw [Complex.norm_natCast]; linarith
      _ ≤ 2 * (n + 1 : ℝ) := by linarith
  have hne : (n : ℂ) + δ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h2
    linarith
  have hc : ‖(((n : ℂ) + δ) ^ s)⁻¹‖ ≤ Real.exp (Real.pi * |s.im|) * ‖(n : ℂ) + δ‖ ^ (-s.re) := by
    rw [← Complex.cpow_neg, Complex.norm_cpow_of_ne_zero hne (-s), Complex.neg_re, Complex.neg_im,
      mul_neg, Real.exp_neg, div_inv_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (Real.rpow_nonneg (norm_nonneg _) _)
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)))
  set M : ℕ := Nat.ceil (max (-s.re) 0)
  have hM : -s.re ≤ (M : ℝ) := (le_max_left (-s.re) 0).trans (Nat.le_ceil _)
  have hbase_ge1 : (1 : ℝ) ≤ ‖(n : ℂ) + δ‖ := h1.trans h2
  have hrpow : ‖(n : ℂ) + δ‖ ^ (-s.re) ≤ (2 * (n + 1 : ℝ)) ^ M := by
    calc ‖(n : ℂ) + δ‖ ^ (-s.re) ≤ ‖(n : ℂ) + δ‖ ^ (M : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge1 hM
      _ = ‖(n : ℂ) + δ‖ ^ M := Real.rpow_natCast _ M
      _ ≤ (2 * (n + 1 : ℝ)) ^ M := pow_le_pow_left₀ (by linarith) h3 M
  calc ‖(((n : ℂ) + δ) ^ s)⁻¹‖
      ≤ Real.exp (Real.pi * |s.im|) * (2 * (n + 1 : ℝ)) ^ M :=
        hc.trans (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le)
    _ = Real.exp (Real.pi * |s.im|) * (2 : ℝ) ^ M * ((n + 1 : ℝ) ^ M) := by
        rw [mul_pow]; ring

/-- Absolute summability of the degenerate polyexponential series when $\lambda = 0$ or
$\|\lambda x\| < 1$, for all $s \in \mathbb{C}$ and $\delta \notin -\mathbb{N}$. -/
theorem summable_norm_degPolyExpTerm {lam x δ s : ℂ} (hx : lam = 0 ∨ ‖lam * x‖ < 1) :
    Summable (fun n : ℕ ↦
      ‖degenerateDescFactorial lam 1 n * x ^ n / ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ s)‖) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * (‖δ‖ + 1))
  set M : ℕ := Nat.ceil (max (-s.re) 0)
  set C : ℝ := Real.exp (Real.pi * |s.im|) * (2 : ℝ) ^ M
  have hbase : Summable (fun k : ℕ ↦
      C * (((k + N₀ : ℕ) + 1 : ℝ) ^ M *
        ‖degenerateDescFactorial lam 1 (k + N₀) * x ^ (k + N₀) /
          ((k + N₀).factorial : ℂ)‖)) := by
    have hs := ((summable_pow_mul_norm_degExpTerm hx M).comp_injective
      (add_left_injective N₀ : Function.Injective (fun k ↦ k + N₀)))
    exact hs.mul_left C
  have htail : Summable (fun k : ℕ ↦
      ‖degenerateDescFactorial lam 1 (k + N₀) * x ^ (k + N₀) /
        (((k + N₀).factorial : ℂ) * (((k + N₀ : ℕ) : ℂ) + δ) ^ s)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbase
    have hsplit :
        degenerateDescFactorial lam 1 (k + N₀) * x ^ (k + N₀) /
            (((k + N₀).factorial : ℂ) * (((k + N₀ : ℕ) : ℂ) + δ) ^ s) =
          (degenerateDescFactorial lam 1 (k + N₀) * x ^ (k + N₀) /
            ((k + N₀).factorial : ℂ)) * ((((k + N₀ : ℕ) : ℂ) + δ) ^ s)⁻¹ := by
      ring
    rw [hsplit, norm_mul]
    have hinv := norm_inv_add_cpow_le_of_le (δ := δ) (s := s) hN₀ (Nat.le_add_left N₀ k)
    calc ‖degenerateDescFactorial lam 1 (k + N₀) * x ^ (k + N₀) /
            ((k + N₀).factorial : ℂ)‖ * ‖((((k + N₀ : ℕ) : ℂ) + δ) ^ s)⁻¹‖
        ≤ ‖degenerateDescFactorial lam 1 (k + N₀) * x ^ (k + N₀) /
            ((k + N₀).factorial : ℂ)‖ * (C * ((k + N₀ : ℕ) + 1 : ℝ) ^ M) :=
          mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
      _ = C * (((k + N₀ : ℕ) + 1 : ℝ) ^ M *
            ‖degenerateDescFactorial lam 1 (k + N₀) * x ^ (k + N₀) /
              ((k + N₀).factorial : ℂ)‖) := by
          push_cast; ring
  exact (summable_nat_add_iff N₀).mp (by simpa [add_comm] using htail)

theorem summable_degPolyExpTerm {lam x δ s : ℂ} (hx : lam = 0 ∨ ‖lam * x‖ < 1) :
    Summable (fun n : ℕ ↦
      degenerateDescFactorial lam 1 n * x ^ n / ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ s)) :=
  (summable_norm_degPolyExpTerm hx).of_norm

theorem summable_degPolyExpTerm_of_inv_nat {m : ℕ} (hm : 1 ≤ m) (x δ s : ℂ) :
    Summable (fun n : ℕ ↦
      degenerateDescFactorial ((m : ℂ)⁻¹) 1 n * x ^ n /
        ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ s)) := by
  refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  simp [degenerateDescFactorial_inv_nat_one_eq_zero hm hn]

theorem hasSum_degPolyExp {lam x δ s : ℂ} (hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    HasSum (fun n : ℕ ↦
      degenerateDescFactorial lam 1 n * x ^ n / ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ s))
      (degPolyExp lam x δ s) := by
  rw [degPolyExp_of_forall_add_ne_zero lam x hδ s]
  rcases hx with hx0 | ⟨m, hm, rfl⟩
  · exact (summable_degPolyExpTerm hx0).hasSum
  · exact (summable_degPolyExpTerm_of_inv_nat hm x δ s).hasSum

/-- Eq. (15), part 1: $e_\lambda(x, \delta \mid 0) = e_\lambda(x)$ whenever
$\delta \notin -\mathbb{N}$ and either $\lambda = 0$, $\|\lambda x\| < 1$, or $\lambda = 1 / m$
($m \ge 1$). -/
theorem degPolyExp_zero_exp {lam x δ : ℂ} (hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    degPolyExp lam x δ 0 = cDegExp lam 1 x := by
  have hs := hasSum_degPolyExp hδ hx (s := 0)
  have h1 : HasSum (fun n : ℕ ↦ degenerateDescFactorial lam 1 n * x ^ n / (n.factorial : ℂ))
      (cDegExp lam 1 x) := by
    rcases hx with hx0 | ⟨m, hm, rfl⟩
    · exact hasSum_cDegExp hx0
    · exact hasSum_cDegExp_one_of_inv_nat hm x
  exact hs.unique (h1.congr_fun fun n ↦ by simp)

end Polyexponential

/-! ### 3. New-type degenerate Bell polynomials $\mathrm{Bel}_{n,\lambda}(x)$ -/

section NewDegBell

/-- The new-type degenerate Bell polynomial $\mathrm{Bel}_{n,\lambda}(x)$ defined by the
exponential generating relation
$e_\lambda(x e^t) e_\lambda^{-1}(x) =
\sum_{n=0}^{\infty} \mathrm{Bel}_{n,\lambda}(x) \frac{t^n}{n!}$ (eq. (35)),
i.e., as the $n$-th derivative at $t = 0$ of $t \mapsto e_\lambda(x e^t) e_\lambda(x)^{-1}$. -/
noncomputable def newDegBellPoly (lam x : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun t : ℂ ↦ cDegExp lam 1 (x * Complex.exp t) * (cDegExp lam 1 x)⁻¹) 0

/-- The $n$-th new-type degenerate Bell number
$\mathrm{Bel}_{n,\lambda} = \mathrm{Bel}_{n,\lambda}(1)$. -/
noncomputable def newDegBellNum (lam : ℂ) (n : ℕ) : ℂ :=
  newDegBellPoly lam 1 n

theorem newDegBellPoly_def (lam x : ℂ) (n : ℕ) :
    newDegBellPoly lam x n =
      iteratedDeriv n (fun t : ℂ ↦ cDegExp lam 1 (x * Complex.exp t) * (cDegExp lam 1 x)⁻¹) 0 := by
  unfold newDegBellPoly; rfl

theorem newDegBellNum_def (lam : ℂ) (n : ℕ) :
    newDegBellNum lam n = newDegBellPoly lam 1 n := by
  unfold newDegBellNum; rfl

@[simp]
theorem newDegBellPoly_zero_nat {lam x : ℂ} (h : lam = 0 ∨ 1 + lam * x ≠ 0) :
    newDegBellPoly lam x 0 = 1 := by
  rw [newDegBellPoly_def, iteratedDeriv_zero]
  simp [mul_inv_cancel₀ (cDegExp_ne_zero h)]

@[simp]
theorem newDegBellPoly_zero_arg (lam : ℂ) (n : ℕ) :
    newDegBellPoly lam 0 n = if n = 0 then 1 else 0 := by
  rw [newDegBellPoly_def]
  simp only [zero_mul, cDegExp_zero_arg, inv_one, mul_one]
  cases n with
  | zero => simp
  | succ n => simp [iteratedDeriv_const]

/-- Local algebraic factorization of the generating function near $t = 0$: whenever $\lambda = 0$
or $1 + \lambda x \in \mathrm{slitPlane}$, for $t$ near $0$,
$e_\lambda(x e^t) e_\lambda(x)^{-1} = e_\lambda\!\left(\frac{x}{1+\lambda x}(e^t - 1)\right)$. -/
theorem cDegExp_mul_exp_mul_inv_eventuallyEq {lam x : ℂ}
    (hx : lam = 0 ∨ 1 + lam * x ∈ Complex.slitPlane) :
    ∀ᶠ t : ℂ in 𝓝 0,
      cDegExp lam 1 (x * Complex.exp t) * (cDegExp lam 1 x)⁻¹ =
        cDegExp lam 1 (x / (1 + lam * x) * (Complex.exp t - 1)) := by
  by_cases hlam : lam = 0
  · subst hlam
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [cDegExp_zero_left, one_mul, zero_mul, add_zero, div_one]
    rw [← Complex.exp_neg, ← Complex.exp_add]
    ring_nf
  · have hsp : 1 + lam * x ∈ Complex.slitPlane := hx.resolve_left hlam
    have hne : 1 + lam * x ≠ 0 := Complex.slitPlane_ne_zero hsp
    let w : ℂ := 1 + lam * x
    let u : ℂ → ℂ := fun t ↦ 1 + lam * (x / w * (Complex.exp t - 1))
    have hu_cont : Continuous u := by fun_prop
    have hu0 : u 0 = 1 := by simp [u]
    have hu_ne : ∀ᶠ t in 𝓝 (0 : ℂ), u t ≠ 0 := by
      have ht := hu_cont.tendsto 0
      rw [hu0] at ht
      exact ht.eventually (isOpen_ne.mem_nhds one_ne_zero)
    have harg_lim : Tendsto (fun t : ℂ ↦ w.arg + (u t).arg) (𝓝 0) (𝓝 w.arg) := by
      have hua : ContinuousAt (fun t ↦ (u t).arg) 0 := by
        refine (Complex.continuousAt_arg ?_).comp hu_cont.continuousAt
        rw [hu0]
        exact Complex.one_mem_slitPlane
      simpa [hu0] using tendsto_const_nhds.add hua
    have hw_arg : w.arg ∈ Ioo (-Real.pi) Real.pi :=
      ⟨Complex.neg_pi_lt_arg w,
        lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.mem_slitPlane_iff_arg.mp hsp).1⟩
    have harg_mem : ∀ᶠ t in 𝓝 (0 : ℂ), w.arg + (u t).arg ∈ Ioo (-Real.pi) Real.pi :=
      harg_lim.eventually (isOpen_Ioo.mem_nhds hw_arg)
    filter_upwards [hu_ne, harg_mem] with t hut harg
    have hwu : w * u t = 1 + lam * (x * Complex.exp t) := by
      dsimp [w, u]
      field_simp [hne]
      ring
    have hlog : Complex.log (1 + lam * (x * Complex.exp t)) =
        Complex.log w + Complex.log (u t) := by
      rw [← hwu]
      exact Complex.log_mul hne hut (Ioo_subset_Ioc_self harg)
    have hw_mul : 1 + lam * (x * Complex.exp t) ≠ 0 := by
      rw [← hwu]; exact mul_ne_zero hne hut
    rw [cDegExp_of_ne_zero hlam, cDegExp_of_ne_zero hlam, cDegExp_of_ne_zero hlam]
    change (1 + lam * (x * Complex.exp t)) ^ (1 / lam) * ((w ^ (1 / lam))⁻¹) = u t ^ (1 / lam)
    rw [Complex.cpow_def_of_ne_zero hw_mul, Complex.cpow_def_of_ne_zero hne,
      Complex.cpow_def_of_ne_zero hut, hlog, add_mul, Complex.exp_add, mul_assoc,
      mul_left_comm (Complex.exp _), mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]

/-- Analyticity at $t = 0$ of the new-type degenerate Bell generating function
$t \mapsto e_\lambda(x e^t) e_\lambda^{-1}(x)$ whenever $\lambda = 0$ or
$1 + \lambda x \in \mathrm{slitPlane}$. -/
theorem analyticAt_cDegExp_mul_exp_mul_inv {lam x : ℂ}
    (hx : lam = 0 ∨ 1 + lam * x ∈ Complex.slitPlane) :
    AnalyticAt ℂ
      (fun t : ℂ ↦ cDegExp lam 1 (x * Complex.exp t) * (cDegExp lam 1 x)⁻¹) 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  by_cases hlam : lam = 0
  · subst hlam
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [cDegExp_zero_left, one_mul]
    have hd : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.exp (x * Complex.exp s)) t :=
      (Complex.differentiableAt_exp.const_mul x).cexp
    exact hd.mul_const _
  · have hsp : 1 + lam * x ∈ Complex.slitPlane := hx.resolve_left hlam
    have hf : Continuous (fun t : ℂ ↦ 1 + lam * (x * Complex.exp t)) := by fun_prop
    have hf0 : 1 + lam * (x * Complex.exp 0) ∈ Complex.slitPlane := by simpa using hsp
    have hev : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + lam * (x * Complex.exp t) ∈ Complex.slitPlane :=
      (hf.tendsto 0).eventually (Complex.isOpen_slitPlane.mem_nhds hf0)
    filter_upwards [hev] with t ht
    have hd : DifferentiableAt ℂ (fun s : ℂ ↦ (1 + lam * (x * Complex.exp s)) ^ (1 / lam)) t := by
      have hlin : DifferentiableAt ℂ (fun s : ℂ ↦ 1 + lam * (x * Complex.exp s)) t :=
        ((Complex.differentiableAt_exp.const_mul x).const_mul lam).const_add 1
      exact (hlin.hasDerivAt.cpow_const ht).differentiableAt
    have heq : (fun s ↦ cDegExp lam 1 (x * Complex.exp s) * (cDegExp lam 1 x)⁻¹) =
        fun s ↦ (1 + lam * (x * Complex.exp s)) ^ (1 / lam) * (cDegExp lam 1 x)⁻¹ := by
      ext s; rw [cDegExp_of_ne_zero hlam]
    rw [heq]
    exact hd.mul_const _

end NewDegBell

end Papers.arxiv_2002_02665
