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

public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateBernoulli
public import PaperLib.NumberTheory.LSeries.HurwitzLerchZeta
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2002_02665.Defs

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Degenerate Zeta Functions, Laplace Integrals, and Degenerate Factorial Power Sums

Formalizes Section 3 ("Further Remarks", `main.tex` lines 504–555)
under standard Lean axioms:

1. **Degenerate Lerch, Hurwitz, and Riemann zeta functions (Eqs. (55)–(60))**:
   `degLerchZeta` $\Phi_\lambda(x, s, \delta)$, `degHurwitzZeta` $\zeta_\lambda(s, \delta)$, and
   `degRiemannZeta` $\zeta_\lambda(s)$, pole-guarded away from $\delta \in \{0, -1, -2, \dots\}$,
   with $\lambda = 0$ specializations to `hurwitzLerchZeta`, `HurwitzZeta.hurwitzZeta`, and
   `riemannZeta`.
2. **Laplace integral representation and $\lambda = 1 / m \to 0$ limit (Eq. (54),
   lines 514 & 530)**: `integral_degPolyExp_mul_exp_neg_zero_left` ($\lambda = 0$ on $\|x\| < 1$
   or $\|x\| \le 1, \mathrm{Re}(s) > 1$), `integral_degPolyExp_mul_exp_neg_of_inv_nat`
   ($\lambda = 1 / m$, $m \ge 1$), and dominated-convergence limits
   `tendsto_degLerchZeta_inv_nat`, `tendsto_degHurwitzZeta_inv_nat`, and
   `tendsto_degRiemannZeta_inv_nat`.
3. **Degenerate Bernoulli bridge and degenerate factorial sums (Eqs. (61)–(63) and sharp
   line 554)**: compatibility bridge between `Ring.degBernoulli` / `Ring.degBernoulliPoly` and
   `Bernoulli.degenerateBernoulliNum` / `Bernoulli.degenerateBernoulli`, formal generating series
   identities, Eq. (63) (`sum_degenerateDescFactorial_eq_degBernoulli`), and the corrected
   binomial expansion `sum_degenerateDescFactorial_eq_sum_choose`.

## Source correspondence

- `main.tex`:
  - Eq. (54): `integral_degPolyExp_mul_exp_neg_zero_left`,
    `integral_degPolyExp_mul_exp_neg_of_inv_nat`.
  - Eqs. (55)–(60): `degLerchZeta`, `degHurwitzZeta`, `degRiemannZeta`, and $\lambda = 0$ /
    $\lambda = 1 / m \to 0$ specializations and limits.
  - Eqs. (61)–(63): `sum_degExp_eq_mk_sum_degenerateDescFactorial`,
    `X_mul_sum_degExp_eq_degenerateBernoulliSeries_sub`,
    `sum_degenerateDescFactorial_eq_degBernoulli`.
  - Line 554 (repaired): `sum_degenerateDescFactorial_eq_sum_choose`,
    `sum_degenerateDescFactorial_eq_sum_range_choose`.

## Formalization Notes

- `main.tex:506–538` (Eqs. (54)–(60)): the series $\Phi_\lambda(x, s, \delta)$ diverges for all
  $x \neq 0$ unless $\lambda = 0$ or $\lambda = 1 / m$ ($m \in \mathbb{N}_{\ge 1}$), and for
  $\lambda = 0$ converges when $\|x\| < 1$ or ($\|x\| \le 1$ and $\mathrm{Re}(s) > 1$). The
  Laplace identity and $\lambda \to 0$ limits are formalized on the convergent regimes
  $\lambda = 0$ and $\lambda = 1 / m$ ($m \to \infty$).
- `main.tex:554`: the printed right-hand side writes
  $\frac{1}{p + 1}\sum_{l=0}^{p}\binom{p + 1}{l}(n)_{l,\lambda}\beta_{p + 1 - l,\lambda}$, which
  erroneously includes the $l = 0$ term $\beta_{p + 1, \lambda}$ and omits the $l = p + 1$ term
  $(n)_{p + 1, \lambda}$. The sharp corrected range is $\sum_{l=1}^{p + 1}$ (equivalently
  $\sum_{l=0}^p \binom{p + 1}{l} (n)_{p + 1 - l, \lambda} \beta_{l, \lambda}$).
-/

public section

open Complex Filter MeasureTheory Set
open scoped PowerSeries Topology

namespace Papers.arxiv_2002_02665

/-! ### 1. Degenerate Lerch, Hurwitz, and Riemann zeta functions (Eqs. (55)–(60)) -/

section DegenerateZeta

/-- The degenerate Lerch zeta function
$\Phi_\lambda(x, s, \delta) = \sum_{n=0}^{\infty} \frac{(1)_{n,\lambda}}{(n + \delta)^s} x^n$
(eq. (55)), guarded to return `0` if $n + \delta = 0$ for some $n \in \mathbb{N}$. -/
noncomputable def degLerchZeta (lam x s δ : ℂ) : ℂ :=
  by classical
    exact if ∀ n : ℕ, (n : ℂ) + δ ≠ 0 then
      ∑' n : ℕ, degenerateDescFactorial lam 1 n * x ^ n / ((n : ℂ) + δ) ^ s
    else 0

/-- Definitional unfolding of `degLerchZeta`. -/
theorem degLerchZeta_def (lam x s δ : ℂ) :
    degLerchZeta lam x s δ =
      let _ := Classical.propDecidable
      if ∀ n : ℕ, (n : ℂ) + δ ≠ 0 then
        ∑' n : ℕ, degenerateDescFactorial lam 1 n * x ^ n / ((n : ℂ) + δ) ^ s
      else 0 := by
  unfold degLerchZeta; rfl

/-- Series evaluation of `degLerchZeta` away from the nonpositive-integer poles in $\delta$. -/
theorem degLerchZeta_of_forall_add_ne_zero (lam x s : ℂ) {δ : ℂ}
    (hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0) :
    degLerchZeta lam x s δ =
      ∑' n : ℕ, degenerateDescFactorial lam 1 n * x ^ n / ((n : ℂ) + δ) ^ s := by
  classical rw [degLerchZeta_def, ite_eq_left_iff.mpr fun h ↦ absurd hδ h]

/-- Pole guard: `degLerchZeta lam x s δ = 0` when $n + \delta = 0$ for some $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem degLerchZeta_of_exists_add_eq_zero (lam x s : ℂ) {δ : ℂ}
    (hδ : ∃ n : ℕ, (n : ℂ) + δ = 0) : degLerchZeta lam x s δ = 0 := by
  classical
  rw [degLerchZeta_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (let ⟨n, hn⟩ := hδ; h n hn)

/-- At $\lambda = 0$, `degLerchZeta` specializes to the classical Hurwitz–Lerch zeta function
$\Phi(x, s, \delta)$. -/
@[simp, grind =]
theorem degLerchZeta_zero_left (x s δ : ℂ) :
    degLerchZeta 0 x s δ = hurwitzLerchZeta x s δ := by
  by_cases hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0
  · rw [degLerchZeta_of_forall_add_ne_zero 0 x s hδ,
      hurwitzLerchZeta_of_forall_add_ne_zero x s hδ]
    refine tsum_congr fun n ↦ ?_
    simp [degenerateDescFactorial_zero_left]
  · push Not at hδ
    rw [degLerchZeta_of_exists_add_eq_zero 0 x s hδ,
      hurwitzLerchZeta_of_exists_add_eq_zero x s hδ]

/-- The degenerate Hurwitz zeta function
$\zeta_\lambda(s, \delta) = \Phi_\lambda(1, s, \delta)$ (eqs. (56), (58)). -/
noncomputable def degHurwitzZeta (lam s δ : ℂ) : ℂ :=
  degLerchZeta lam 1 s δ

/-- Definitional unfolding of `degHurwitzZeta`. -/
theorem degHurwitzZeta_def (lam s δ : ℂ) :
    degHurwitzZeta lam s δ = degLerchZeta lam 1 s δ := by
  unfold degHurwitzZeta; rfl

/-- Series evaluation of `degHurwitzZeta` away from the nonpositive-integer poles in $\delta$. -/
theorem degHurwitzZeta_of_forall_add_ne_zero (lam s : ℂ) {δ : ℂ}
    (hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0) :
    degHurwitzZeta lam s δ =
      ∑' n : ℕ, degenerateDescFactorial lam 1 n / ((n : ℂ) + δ) ^ s := by
  rw [degHurwitzZeta_def, degLerchZeta_of_forall_add_ne_zero lam 1 s hδ]
  simp

/-- At $\lambda = 0$, `degHurwitzZeta` reduces to `hurwitzLerchZeta 1 s δ`. -/
@[simp, grind =]
theorem degHurwitzZeta_zero_left (s δ : ℂ) :
    degHurwitzZeta 0 s δ = hurwitzLerchZeta 1 s δ := by
  rw [degHurwitzZeta_def, degLerchZeta_zero_left]

/-- Classical Hurwitz zeta specialization for $\lambda = 0$, $\beta \in (0, 1]$, and
$\mathrm{Re}(s) > 1$. -/
theorem degHurwitzZeta_zero_left_eq_hurwitzZeta {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1) {s : ℂ}
    (hs : 1 < s.re) :
    degHurwitzZeta 0 s (β : ℂ) = HurwitzZeta.hurwitzZeta (β : UnitAddCircle) s := by
  rw [degHurwitzZeta_zero_left]
  exact hurwitzLerchZeta_one_eq_hurwitzZeta hβ hs

/-- The degenerate Riemann zeta function $\zeta_\lambda(s) = \zeta_\lambda(s, 1)$
(eqs. (59)–(60)). -/
noncomputable def degRiemannZeta (lam s : ℂ) : ℂ :=
  degHurwitzZeta lam s 1

/-- Definitional unfolding of `degRiemannZeta`. -/
theorem degRiemannZeta_def (lam s : ℂ) :
    degRiemannZeta lam s = degHurwitzZeta lam s 1 := by
  unfold degRiemannZeta; rfl

/-- Shifted Dirichlet series for the degenerate Riemann zeta function (eq. (60)):
$\zeta_\lambda(s) = \sum_{n=0}^{\infty} \frac{(1)_{n,\lambda}}{(n + 1)^s}$. -/
theorem degRiemannZeta_eq_tsum_shift (lam s : ℂ) :
    degRiemannZeta lam s = ∑' n : ℕ, degenerateDescFactorial lam 1 n / ((n + 1 : ℕ) : ℂ) ^ s := by
  rw [degRiemannZeta_def, degHurwitzZeta_of_forall_add_ne_zero lam s forall_add_ne_zero_one]
  refine tsum_congr fun n ↦ ?_
  rw [Nat.cast_add_one]

/-- At $\lambda = 0$ with $\mathrm{Re}(s) > 1$, `degRiemannZeta` equals `riemannZeta s`. -/
@[simp, grind =]
theorem degRiemannZeta_zero_left {s : ℂ} (hs : 1 < s.re) :
    degRiemannZeta 0 s = riemannZeta s := by
  rw [degRiemannZeta_def, degHurwitzZeta_zero_left]
  exact hurwitzLerchZeta_one_one_eq_riemannZeta hs

end DegenerateZeta

/-! ### 2. Eq. (54) Laplace transform and $\lambda = 1 / m \to 0$ limit -/

section LaplaceAndLimit

private lemma norm_inv_add_cpow_le_local {δ s : ℂ} {n : ℕ} (hn : (n : ℂ) + δ ≠ 0) :
    ‖(((n : ℂ) + δ) ^ s)⁻¹‖ ≤ Real.exp (Real.pi * |s.im|) * ‖(n : ℂ) + δ‖ ^ (-s.re) := by
  rw [← Complex.cpow_neg, Complex.norm_cpow_of_ne_zero hn (-s), Complex.neg_re, Complex.neg_im,
    mul_neg, Real.exp_neg, div_inv_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)))

private lemma summable_norm_hurwitzLerchTerm {x s δ : ℂ} (hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0)
    (hx : ‖x‖ < 1 ∨ (‖x‖ ≤ 1 ∧ 1 < s.re)) :
    Summable (fun n : ℕ ↦ ‖x ^ n / ((n : ℂ) + δ) ^ s‖) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * (‖δ‖ + 1))
  have hgeom : ∀ m : ℕ, 1 ≤ ((m + N₀ : ℕ) : ℝ) / 2 ∧
      ((m + N₀ : ℕ) : ℝ) / 2 ≤ ‖((m + N₀ : ℕ) : ℂ) + δ‖ ∧
      ‖((m + N₀ : ℕ) : ℂ) + δ‖ ≤ 2 * ((m + N₀ : ℕ) : ℝ) := fun m ↦ by
    have hnN : (N₀ : ℝ) ≤ ((m + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N₀ m
    have hδ_nn : 0 ≤ ‖δ‖ := norm_nonneg δ
    have htri1 : ((m + N₀ : ℕ) : ℝ) ≤ ‖((m + N₀ : ℕ) : ℂ) + δ‖ + ‖δ‖ := by
      have h := norm_add_le (((m + N₀ : ℕ) : ℂ) + δ) (-δ)
      rw [add_neg_cancel_right, norm_neg, Complex.norm_natCast] at h
      exact h
    have htri2 : ‖((m + N₀ : ℕ) : ℂ) + δ‖ ≤ ((m + N₀ : ℕ) : ℝ) + ‖δ‖ :=
      (norm_add_le _ _).trans_eq (by rw [Complex.norm_natCast])
    exact ⟨by linarith, by linarith, by linarith⟩
  rcases hx with hlt | ⟨hle, hs⟩
  · obtain ⟨k, hk⟩ := exists_nat_ge (-s.re)
    have hnz : ‖‖x‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg x)]
    have hbase0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ‖x‖ ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one k hnz
    have hbase := ((summable_nat_add_iff N₀).mpr hbase0).mul_left
      (Real.exp (Real.pi * |s.im|) * (2 : ℝ) ^ k)
    refine (summable_nat_add_iff N₀).mp (hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
    obtain ⟨h1, hhalf, htwo⟩ := hgeom m
    have hrpow : ‖((m + N₀ : ℕ) : ℂ) + δ‖ ^ (-s.re) ≤
        (2 : ℝ) ^ k * ((m + N₀ : ℕ) : ℝ) ^ k :=
      (Real.rpow_le_rpow_of_exponent_le (h1.trans hhalf) hk).trans
        ((Real.rpow_natCast _ k).trans_le
          ((pow_le_pow_left₀ (norm_nonneg _) htwo k).trans_eq (mul_pow _ _ _)))
    calc ‖x ^ (m + N₀) / (((m + N₀ : ℕ) : ℂ) + δ) ^ s‖
        = ‖((((m + N₀ : ℕ) : ℂ) + δ) ^ s)⁻¹‖ * ‖x‖ ^ (m + N₀) := by
          rw [div_eq_inv_mul, norm_mul, norm_pow]
      _ ≤ (Real.exp (Real.pi * |s.im|) *
            ((2 : ℝ) ^ k * ((m + N₀ : ℕ) : ℝ) ^ k)) * ‖x‖ ^ (m + N₀) :=
          mul_le_mul_of_nonneg_right
            ((norm_inv_add_cpow_le_local (hδ (m + N₀))).trans
              (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le))
            (pow_nonneg (norm_nonneg x) _)
      _ = Real.exp (Real.pi * |s.im|) * (2 : ℝ) ^ k *
            (((m + N₀ : ℕ) : ℝ) ^ k * ‖x‖ ^ (m + N₀)) := by ring
  · have hs0 : 0 < s.re := zero_lt_one.trans hs
    have hpseries0 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ s.re) :=
      Real.summable_one_div_nat_rpow.mpr hs
    have hpseries := ((summable_nat_add_iff N₀).mpr hpseries0).mul_left
      (Real.exp (Real.pi * |s.im|) * (2 : ℝ) ^ s.re)
    refine (summable_nat_add_iff N₀).mp
      (hpseries.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
    obtain ⟨h1, hhalf, -⟩ := hgeom m
    have hhalf_pos : 0 < ((m + N₀ : ℕ) : ℝ) / 2 := zero_lt_one.trans_le h1
    have hn_pos : 0 < ((m + N₀ : ℕ) : ℝ) := by linarith
    have hrpow : ‖((m + N₀ : ℕ) : ℂ) + δ‖ ^ (-s.re) ≤
        (2 : ℝ) ^ s.re * (1 / ((m + N₀ : ℕ) : ℝ) ^ s.re) := by
      rw [Real.rpow_neg (norm_nonneg _)]
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hhalf_pos s.re)
        (Real.rpow_le_rpow hhalf_pos.le hhalf hs0.le)
      rwa [Real.div_rpow hn_pos.le zero_le_two s.re, inv_div, div_eq_mul_one_div] at hinv
    have hrhs_nn : 0 ≤ Real.exp (Real.pi * |s.im|) *
        ((2 : ℝ) ^ s.re * (1 / ((m + N₀ : ℕ) : ℝ) ^ s.re)) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (div_nonneg zero_le_one (Real.rpow_nonneg hn_pos.le _)))
    calc ‖x ^ (m + N₀) / (((m + N₀ : ℕ) : ℂ) + δ) ^ s‖
        = ‖((((m + N₀ : ℕ) : ℂ) + δ) ^ s)⁻¹‖ * ‖x‖ ^ (m + N₀) := by
          rw [div_eq_inv_mul, norm_mul, norm_pow]
      _ ≤ (Real.exp (Real.pi * |s.im|) *
            ((2 : ℝ) ^ s.re * (1 / ((m + N₀ : ℕ) : ℝ) ^ s.re))) * 1 :=
          mul_le_mul ((norm_inv_add_cpow_le_local (hδ (m + N₀))).trans
            (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le))
            (pow_le_one₀ (norm_nonneg x) hle) (pow_nonneg (norm_nonneg x) _) hrhs_nn
      _ = Real.exp (Real.pi * |s.im|) * (2 : ℝ) ^ s.re *
            (1 / ((m + N₀ : ℕ) : ℝ) ^ s.re) := by ring

private lemma integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t)) (Set.Ioi 0) := by
  have hconv := Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  refine hconv.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

private lemma integral_pow_mul_exp_neg_Ioi (n : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-t)) = (n.factorial : ℝ) := by
  have hGamma := Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  rw [Real.Gamma_nat_eq_factorial] at hGamma
  rw [hGamma]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

private lemma integral_degPolyExp_mul_exp_neg_of_hasSum
    {lam x s δ : ℂ} (hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0)
    (hpoly : ∀ t : ℝ, HasSum (fun n : ℕ ↦
      degenerateDescFactorial lam 1 n * ((t : ℂ) * x) ^ n /
        ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ s))
      (degPolyExp lam ((t : ℂ) * x) δ s))
    (hnorm : Summable (fun n : ℕ ↦
      ‖degenerateDescFactorial lam 1 n * x ^ n / ((n : ℂ) + δ) ^ s‖)) :
    (∫ t in Set.Ioi (0 : ℝ), degPolyExp lam ((t : ℂ) * x) δ s * Complex.exp (-t : ℂ)) =
      degLerchZeta lam x s δ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let c : ℕ → ℂ := fun n ↦
    degenerateDescFactorial lam 1 n * x ^ n / ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ s)
  let F : ℕ → ℝ → ℂ := fun n t ↦ c n * ((t ^ n * Real.exp (-t) : ℝ) : ℂ)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    (Complex.ofRealCLM.integrable_comp (integrableOn_pow_mul_exp_neg_Ioi n)).const_mul (c n)
  have hF_int_eq : ∀ n : ℕ, (∫ t, F n t ∂μ) = c n * (n.factorial : ℂ) := fun n ↦ by
    have hof : (∫ t : ℝ, ((t ^ n * Real.exp (-t) : ℝ) : ℂ) ∂μ) =
        ((∫ t : ℝ, t ^ n * Real.exp (-t) ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [show F n = fun t ↦ c n * ((t ^ n * Real.exp (-t) : ℝ) : ℂ) from rfl,
      integral_const_mul, hof, integral_pow_mul_exp_neg_Ioi n, Complex.ofReal_natCast]
  have hF_eval : ∀ n : ℕ, (∫ t, F n t ∂μ) =
      degenerateDescFactorial lam 1 n * x ^ n / ((n : ℂ) + δ) ^ s := fun n ↦ by
    rw [hF_int_eq n]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    dsimp only [c]; field_simp [hfac]
  have hF_norm : ∀ n : ℕ, (∫ t, ‖F n t‖ ∂μ) =
      ‖degenerateDescFactorial lam 1 n * x ^ n / ((n : ℂ) + δ) ^ s‖ := fun n ↦ by
    have hcongr : (∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) =
        ∫ t in Set.Ioi (0 : ℝ), ‖c n‖ * (t ^ n * Real.exp (-t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le n) (Real.exp_pos _).le)]
    change (∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) = _
    rw [hcongr, integral_const_mul, integral_pow_mul_exp_neg_Ioi n, ← Complex.norm_natCast,
      ← norm_mul, ← hF_int_eq n, hF_eval n]
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int
    (by simpa [hF_norm] using hnorm)
  have hsum_F : (fun t : ℝ ↦ ∑' n : ℕ, F n t) =
      fun t : ℝ ↦ degPolyExp lam ((t : ℂ) * x) δ s * Complex.exp (-t : ℂ) := by
    ext t
    have ht := (hpoly t).mul_right (Complex.exp (-t : ℂ))
    have hcongr : (fun n : ℕ ↦ F n t) = fun n : ℕ ↦
        (degenerateDescFactorial lam 1 n * ((t : ℂ) * x) ^ n /
          ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ s)) * Complex.exp (-t : ℂ) := by
      ext n
      dsimp only [F, c]
      rw [mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.ofReal_neg,
        Complex.ofReal_exp]
      ring
    rw [hcongr]
    exact ht.tsum_eq
  change _ = degLerchZeta lam x s δ
  rw [← hsum_F, ← htsum_eq, degLerchZeta_of_forall_add_ne_zero lam x s hδ]
  exact tsum_congr hF_eval

/-- Eq. (54) at $\lambda = 0$: Laplace transform representation of $\Phi_0(x, s, \delta)$ whenever
$\mathrm{Re}(\delta) > 0$ and either $\|x\| < 1$ or ($\|x\| \le 1$ and $\mathrm{Re}(s) > 1$). -/
theorem integral_degPolyExp_mul_exp_neg_zero_left {x s δ : ℂ} (hδ : 0 < δ.re)
    (hx : ‖x‖ < 1 ∨ (‖x‖ ≤ 1 ∧ 1 < s.re)) :
    (∫ t in Set.Ioi (0 : ℝ), degPolyExp 0 ((t : ℂ) * x) δ s * Complex.exp (-t : ℂ)) =
      degLerchZeta 0 x s δ := by
  have hδ' := forall_add_ne_zero_of_re_pos hδ
  refine integral_degPolyExp_mul_exp_neg_of_hasSum hδ'
    (fun t ↦ hasSum_degPolyExp hδ' (Or.inl (Or.inl rfl))) ?_
  simpa [degenerateDescFactorial_zero_left] using summable_norm_hurwitzLerchTerm hδ' hx

/-- Eq. (54) at $\lambda = 1 / m$ ($m \ge 1$): Laplace transform representation of
$\Phi_{1 / m}(x, s, \delta)$ for all $x, s \in \mathbb{C}$ and $\mathrm{Re}(\delta) > 0$. -/
theorem integral_degPolyExp_mul_exp_neg_of_inv_nat {m : ℕ} (hm : 1 ≤ m) (x s : ℂ) {δ : ℂ}
    (hδ : 0 < δ.re) :
    (∫ t in Set.Ioi (0 : ℝ),
        degPolyExp ((m : ℂ)⁻¹) ((t : ℂ) * x) δ s * Complex.exp (-t : ℂ)) =
      degLerchZeta ((m : ℂ)⁻¹) x s δ := by
  have hδ' := forall_add_ne_zero_of_re_pos hδ
  refine integral_degPolyExp_mul_exp_neg_of_hasSum hδ'
    (fun t ↦ hasSum_degPolyExp hδ' (Or.inr ⟨m, hm, rfl⟩)) ?_
  refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  simp [degenerateDescFactorial_inv_nat_one_eq_zero hm hn]

private lemma norm_degenerateDescFactorial_inv_nat_one_le (m n : ℕ) :
    ‖degenerateDescFactorial ((m : ℂ)⁻¹) 1 n‖ ≤ 1 := by
  by_cases hm : m = 0
  · subst hm; simp [degenerateDescFactorial_zero_left]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    by_cases hmn : m < n
    · simp [degenerateDescFactorial_inv_nat_one_eq_zero hm1 hmn]
    · have hnm : n ≤ m := Nat.le_of_not_lt hmn
      rw [degenerateDescFactorial_def, norm_prod]
      refine Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j hj ↦ ?_
      have hj_lt : j < m := (Finset.mem_range.mp hj).trans_le hnm
      have hreal : (1 : ℂ) - (j : ℂ) * (m : ℂ)⁻¹ = (((1 - (j : ℝ) / (m : ℝ) : ℝ) : ℂ)) := by
        push_cast; rw [div_eq_mul_inv]
      have hj_le : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj_lt.le
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hnonneg : 0 ≤ 1 - (j : ℝ) / (m : ℝ) := sub_nonneg.mpr ((div_le_one hm_pos).mpr hj_le)
      have hle_one : 1 - (j : ℝ) / (m : ℝ) ≤ 1 :=
        sub_le_self 1 (div_nonneg (Nat.cast_nonneg j) hm_pos.le)
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      exact hle_one

private lemma tendsto_degenerateDescFactorial_inv_nat_one (n : ℕ) :
    Tendsto (fun m : ℕ ↦ degenerateDescFactorial ((m : ℂ)⁻¹) 1 n) atTop (𝓝 1) := by
  have hinv : Tendsto (fun m : ℕ ↦ (m : ℂ)⁻¹) atTop (𝓝 0) := by
    have hr : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hr
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [degenerateDescFactorial_succ]
    simpa using ih.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv))

/-- Limit along $\lambda = 1 / m \to 0$ ($m \to \infty$, line 514):
$\lim_{m \to \infty} \Phi_{1 / m}(x, s, \delta) = \Phi(x, s, \delta)$ whenever
$\delta \notin -\mathbb{N}$ and $\|x\| < 1$ or ($\|x\| \le 1$ and $\mathrm{Re}(s) > 1$). -/
theorem tendsto_degLerchZeta_inv_nat {x s δ : ℂ} (hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0)
    (hx : ‖x‖ < 1 ∨ (‖x‖ ≤ 1 ∧ 1 < s.re)) :
    Tendsto (fun m : ℕ ↦ degLerchZeta ((m : ℂ)⁻¹) x s δ) atTop
      (𝓝 (hurwitzLerchZeta x s δ)) := by
  simp_rw [degLerchZeta_of_forall_add_ne_zero _ _ _ hδ]
  rw [hurwitzLerchZeta_of_forall_add_ne_zero x s hδ]
  refine tendsto_tsum_of_dominated_convergence (summable_norm_hurwitzLerchTerm hδ hx)
    (fun n ↦ ?_) (Eventually.of_forall fun m n ↦ ?_)
  · simp_rw [mul_div_assoc]
    simpa using (tendsto_degenerateDescFactorial_inv_nat_one n).mul_const
      (x ^ n / ((n : ℂ) + δ) ^ s)
  · rw [mul_div_assoc, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (norm_degenerateDescFactorial_inv_nat_one_le m n)

/-- Limit along $\lambda = 1 / m \to 0$ ($m \to \infty$, line 530) for the degenerate Hurwitz
zeta function. -/
theorem tendsto_degHurwitzZeta_inv_nat {s δ : ℂ} (hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0)
    (hs : 1 < s.re) :
    Tendsto (fun m : ℕ ↦ degHurwitzZeta ((m : ℂ)⁻¹) s δ) atTop
      (𝓝 (hurwitzLerchZeta 1 s δ)) :=
  tendsto_degLerchZeta_inv_nat hδ (Or.inr ⟨by simp, hs⟩)

/-- Limit along $\lambda = 1 / m \to 0$ ($m \to \infty$) for the degenerate Riemann zeta function
when $\mathrm{Re}(s) > 1$. -/
theorem tendsto_degRiemannZeta_inv_nat {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun m : ℕ ↦ degRiemannZeta ((m : ℂ)⁻¹) s) atTop (𝓝 (riemannZeta s)) := by
  simpa [degRiemannZeta_def, hurwitzLerchZeta_one_one_eq_riemannZeta hs] using
    tendsto_degHurwitzZeta_inv_nat forall_add_ne_zero_one hs

end LaplaceAndLimit

/-! ### 3. Degenerate Bernoulli bridge & degenerate factorial sums (Eqs. (61)–(63)) -/

section DegenerateBernoulliAndSums

/-- Compatibility alias for `PowerSeries.degExpShift`. -/
noncomputable abbrev _root_.PowerSeries.degBernoulliDenom {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) : R⟦X⟧ :=
  PowerSeries.degExpShift lam

/-- Compatibility alias for `PowerSeries.degenerateBernoulliNumberSeries`. -/
noncomputable abbrev _root_.PowerSeries.degBernoulliSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) : R⟦X⟧ :=
  PowerSeries.degenerateBernoulliNumberSeries lam

/-- Compatibility alias for `Bernoulli.degenerateBernoulliNum`. -/
noncomputable abbrev _root_.Ring.degBernoulli {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (k : ℕ) : R :=
  Bernoulli.degenerateBernoulliNum lam k

/-- Compatibility alias for `Bernoulli.degenerateBernoulli`. -/
noncomputable abbrev _root_.Ring.degBernoulliPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (k : ℕ) : R :=
  Bernoulli.degenerateBernoulli lam x k

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Compatibility bridge between `PowerSeries.degBernoulliDenom` and
`PowerSeries.degExpShift`. -/
theorem degBernoulliDenom_eq_degExpShift (lam : R) :
    PowerSeries.degBernoulliDenom lam = PowerSeries.degExpShift lam := rfl

/-- Compatibility bridge between `PowerSeries.degBernoulliSeries` and
`PowerSeries.degenerateBernoulliNumberSeries`. -/
theorem degBernoulliSeries_eq_degenerateBernoulliNumberSeries (lam : R) :
    PowerSeries.degBernoulliSeries lam = PowerSeries.degenerateBernoulliNumberSeries lam := rfl

/-- Compatibility bridge between `Ring.degBernoulli` and
`Bernoulli.degenerateBernoulliNum`. -/
theorem degBernoulli_eq_degenerateBernoulliNum (lam : R) (k : ℕ) :
    Ring.degBernoulli lam k = Bernoulli.degenerateBernoulliNum lam k := rfl

/-- Compatibility bridge between `Ring.degBernoulliPoly` and
`Bernoulli.degenerateBernoulli`. -/
theorem degBernoulliPoly_eq_degenerateBernoulli (lam x : R) (k : ℕ) :
    Ring.degBernoulliPoly lam x k = Bernoulli.degenerateBernoulli lam x k := rfl

/-- Eq. (62): coefficient expansion of $\sum_{k=0}^{n-1} e_\lambda^k(X)$ in
$R\llbracket X \rrbracket$. -/
theorem sum_degExp_eq_mk_sum_degenerateDescFactorial (lam : R) (n : ℕ) :
    ∑ k ∈ Finset.range n, PowerSeries.degExp lam (k : R) =
      PowerSeries.mk fun p ↦
        algebraMap ℚ R ((p.factorial : ℚ)⁻¹) *
          ∑ k ∈ Finset.range n, degenerateDescFactorial lam (k : R) p := by
  ext p
  simp only [map_sum, PowerSeries.coeff_degExp, PowerSeries.coeff_mk, Algebra.smul_def,
    Finset.mul_sum]

private lemma degExp_natCast_local {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (k : ℕ) :
    PowerSeries.degExp lam (k : R) = PowerSeries.degExp lam 1 ^ k := by
  induction k with
  | zero =>
    have h0 : PowerSeries.degExp lam 0 = PowerSeries.degExp lam 0 * PowerSeries.degExp lam 0 := by
      rw [← PowerSeries.degExp_add, add_zero]
    have h1 : PowerSeries.degExp lam 0 * PowerSeries.degExp lam 0 = 1 := by
      simp
    simp [h0.trans h1]
  | succ k ih =>
    rw [Nat.cast_add_one, PowerSeries.degExp_add, ih, pow_succ]

/-- Eq. (61):
$X \sum_{k=0}^{n-1} e_\lambda^k(X) = \mathcal{B}_\lambda(n, X) - \mathcal{B}_\lambda(X)$ in
$R\llbracket X \rrbracket$. -/
theorem X_mul_sum_degExp_eq_degenerateBernoulliSeries_sub (lam : R) (n : ℕ) :
    PowerSeries.X * ∑ k ∈ Finset.range n, PowerSeries.degExp lam (k : R) =
      PowerSeries.degenerateBernoulliSeries lam (n : R) -
        PowerSeries.degenerateBernoulliNumberSeries lam := by
  cases n with
  | zero =>
    simp [PowerSeries.degenerateBernoulliSeries_zero_right]
  | succ n =>
    have hsum :
        (PowerSeries.degExp lam 1 - 1) *
            ∑ k ∈ Finset.range (n + 1), PowerSeries.degExp lam (k : R) =
          PowerSeries.degExp lam ((n + 1 : ℕ) : R) - 1 := by
      have hcongr : ∑ k ∈ Finset.range (n + 1), PowerSeries.degExp lam (k : R) =
          ∑ k ∈ Finset.range (n + 1), PowerSeries.degExp lam 1 ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [degExp_natCast_local]
      rw [hcongr, mul_comm, geom_sum_mul, ← degExp_natCast_local]
    calc PowerSeries.X * ∑ k ∈ Finset.range (n + 1), PowerSeries.degExp lam (k : R)
        = (PowerSeries.degenerateBernoulliNumberSeries lam * (PowerSeries.degExp lam 1 - 1)) *
            ∑ k ∈ Finset.range (n + 1), PowerSeries.degExp lam (k : R) := by
          rw [PowerSeries.degenerateBernoulliNumberSeries_mul_degExp_sub_one]
      _ = PowerSeries.degenerateBernoulliNumberSeries lam *
            (PowerSeries.degExp lam ((n + 1 : ℕ) : R) - 1) := by
          rw [mul_assoc, hsum]
      _ = PowerSeries.degenerateBernoulliSeries lam ((n + 1 : ℕ) : R) -
            PowerSeries.degenerateBernoulliNumberSeries lam := by
          rw [mul_sub, mul_one, PowerSeries.degenerateBernoulliSeries_def]

/-- Eq. (63): $\sum_{k=0}^{n-1} (k)_{p,\lambda} =
\frac{1}{p+1}(\beta_{p+1,\lambda}(n) - \beta_{p+1,\lambda})$ for all $n, p \in \mathbb{N}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem sum_degenerateDescFactorial_eq_degBernoulli (lam : R) (n p : ℕ) :
    ∑ k ∈ Finset.range n, degenerateDescFactorial lam (k : R) p =
      algebraMap ℚ R (1 / (p + 1 : ℚ)) *
        (Bernoulli.degenerateBernoulli lam (n : R) (p + 1) -
          Bernoulli.degenerateBernoulliNum lam (p + 1)) := by
  have hps := congr_arg (PowerSeries.coeff (p + 1))
    (X_mul_sum_degExp_eq_degenerateBernoulliSeries_sub lam n)
  rw [PowerSeries.coeff_succ_X_mul, sum_degExp_eq_mk_sum_degenerateDescFactorial,
    PowerSeries.coeff_mk, map_sub, ← PowerSeries.degenerateBernoulliSeries_zero_right,
    PowerSeries.coeff_degenerateBernoulliSeries, PowerSeries.coeff_degenerateBernoulliSeries,
    ← Bernoulli.degenerateBernoulliNum_def] at hps
  have hmul := congr_arg (algebraMap ℚ R (p.factorial : ℚ) * ·) hps
  have hp0 : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hp1 : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hcancel1 :
      algebraMap ℚ R (p.factorial : ℚ) * algebraMap ℚ R ((p.factorial : ℚ)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hp0, map_one]
  have hcancel2 :
      algebraMap ℚ R (p.factorial : ℚ) * algebraMap ℚ R (((p + 1).factorial : ℚ)⁻¹) =
        algebraMap ℚ R (1 / (p + 1 : ℚ)) := by
    rw [← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [hp0, hp1]
  rw [← mul_assoc, hcancel1, one_mul, ← mul_sub, ← mul_assoc, hcancel2] at hmul
  exact hmul

/-- Eq. (63) in terms of `Ring.degBernoulliPoly` and `Ring.degBernoulli`. -/
theorem sum_degenerateDescFactorial_eq_ringDegBernoulli (lam : R) (n p : ℕ) :
    ∑ k ∈ Finset.range n, degenerateDescFactorial lam (k : R) p =
      algebraMap ℚ R (1 / (p + 1 : ℚ)) *
        (Ring.degBernoulliPoly lam (n : R) (p + 1) - Ring.degBernoulli lam (p + 1)) := by
  rw [degBernoulliPoly_eq_degenerateBernoulli, degBernoulli_eq_degenerateBernoulliNum]
  exact sum_degenerateDescFactorial_eq_degBernoulli lam n p

/-- Binomial expansion equivalent to the sharp repair of `main.tex:554`:
$\sum_{k=0}^{n-1} (k)_{p,\lambda} = \frac{1}{p+1} \sum_{l=0}^{p} \binom{p+1}{l}
(n)_{p+1-l,\lambda} \beta_{l,\lambda}$. -/
theorem sum_degenerateDescFactorial_eq_sum_range_choose (lam : R) (n p : ℕ) :
    ∑ k ∈ Finset.range n, degenerateDescFactorial lam (k : R) p =
      algebraMap ℚ R (1 / (p + 1 : ℚ)) *
        ∑ l ∈ Finset.range (p + 1),
          ((p + 1).choose l : R) * degenerateDescFactorial lam (n : R) (p + 1 - l) *
            Bernoulli.degenerateBernoulliNum lam l := by
  rw [sum_degenerateDescFactorial_eq_degBernoulli, Bernoulli.degenerateBernoulli_eq_sum_choose,
    Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, degenerateDescFactorial_zero,
    Nat.cast_one, mul_one, one_mul, add_sub_cancel_right]

/-- Sharp repair of `main.tex:554` (fixing the summation index bounds from $l \in [0, p]$ to
$l \in [1, p + 1]$):
$\sum_{k=0}^{n-1} (k)_{p,\lambda} = \frac{1}{p+1} \sum_{l=1}^{p+1} \binom{p+1}{l}
(n)_{l,\lambda} \beta_{p+1-l,\lambda}$. -/
theorem sum_degenerateDescFactorial_eq_sum_choose (lam : R) (n p : ℕ) :
    ∑ k ∈ Finset.range n, degenerateDescFactorial lam (k : R) p =
      algebraMap ℚ R (1 / (p + 1 : ℚ)) *
        ∑ l ∈ Finset.Icc 1 (p + 1),
          ((p + 1).choose l : R) * degenerateDescFactorial lam (n : R) l *
            Bernoulli.degenerateBernoulliNum lam (p + 1 - l) := by
  rw [sum_degenerateDescFactorial_eq_sum_range_choose]
  congr 1
  refine Finset.sum_bij (fun l _ ↦ p + 1 - l) (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦ ?_)
    (fun b hb ↦ ?_) (fun l hl ↦ ?_)
  · have hlt : l < p + 1 := Finset.mem_range.mp hl
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have h1 : l₁ < p + 1 := Finset.mem_range.mp hl₁
    have h2 : l₂ < p + 1 := Finset.mem_range.mp hl₂
    omega
  · obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
    exact ⟨p + 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
  · have hlt : l < p + 1 := Finset.mem_range.mp hl
    rw [Nat.choose_symm hlt.le, show p + 1 - (p + 1 - l) = l by omega]

end DegenerateBernoulliAndSums

end Papers.arxiv_2002_02665
