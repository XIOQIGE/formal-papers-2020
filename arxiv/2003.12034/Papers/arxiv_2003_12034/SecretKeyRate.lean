module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Mitev, Arsenia Chorti, E. Veronica
   Belmega, Martin Reed, "Man-in-the-Middle and Denial of Service Attacks in Wireless Secret Key
   Generation", arXiv:2003.12034 (v1), https://arxiv.org/abs/2003.12034. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Wireless Secret Key Generation Rate under Reactive Jamming

This module formalizes Section III (lines 200–231) of Mitev, Chorti, Belmega, and Reed
(`arXiv:2003.12034v1`), defining the per-subcarrier W-SKG secret key rate $R(p, \gamma_i)$ and the
$N$-subcarrier sum-rate $C_K(p, \underline{\gamma})$ in block-fading AWGN channels with randomized
QPSK pilots, together with their exact algebraic normal form, monotonicity in transmit power $p$
and jamming power $\gamma$, and convexity in $\gamma$.

## Main declarations

- `Papers.arxiv_2003_12034.subcarrierRate`: per-subcarrier W-SKG secret key rate $R(p, \gamma)$
  from Eq. (17).
- `Papers.arxiv_2003_12034.sumKeyRate`: total W-SKG sum-rate $C_K(p, \underline{\gamma})$ across
  $N$ parallel subcarriers from Eq. (18).
- `Papers.arxiv_2003_12034.subcarrierRate_eq_logb_div`: algebraic normal form
  $R(p, \gamma) = \log_2\bigl((p\sigma^2 + 1 + \gamma\sigma_J^2)^2 /
  ((1 + \gamma\sigma_J^2)(2p\sigma^2 + 1 + \gamma\sigma_J^2))\bigr)$.
- `Papers.arxiv_2003_12034.subcarrierRate_strictAntiOn_gamma`,
  `Papers.arxiv_2003_12034.subcarrierRate_antitoneOn_gamma`: strict and weak monotonicity of
  $R(p, \gamma)$ in jamming power $\gamma \ge 0$.
- `Papers.arxiv_2003_12034.subcarrierRate_strictMonoOn_power`,
  `Papers.arxiv_2003_12034.subcarrierRate_monotoneOn_power`: strict and weak monotonicity of
  $R(p, \gamma)$ in pilot transmit power $p \ge 0$.
- `Papers.arxiv_2003_12034.subcarrierRate_convexOn_gamma`,
  `Papers.arxiv_2003_12034.subcarrierRate_strictConvexOn_gamma`: convexity and strict convexity
  of $\gamma \mapsto R(p, \gamma)$ on $[0, \infty)$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2003.12034v1`, Section III,
lines 200–231):

- Eq. (17) (`main.tex:223-225`): `subcarrierRate`, `subcarrierRate_def`,
  `subcarrierRate_eq_logb_div`, `subcarrierRate_zero_left`, `subcarrierRate_nonneg`,
  `subcarrierRate_pos`.
- Eq. (18) (`main.tex:228-230`): `sumKeyRate`, `sumKeyRate_def`, `sumKeyRate_const`,
  `sumKeyRate_nonneg`.
- Monotonicity and convexity properties used in Section IV (`main.tex:270, 319, 406, 429`):
  `subcarrierRate_strictAntiOn_gamma`, `subcarrierRate_antitoneOn_gamma`,
  `subcarrierRate_strictMonoOn_power`, `subcarrierRate_monotoneOn_power`,
  `subcarrierRate_convexOn_gamma`, `subcarrierRate_strictConvexOn_gamma`.
-/

public section

namespace Papers.arxiv_2003_12034

/-- Per-subcarrier W-SKG secret key rate $R(p, \gamma)$ in a block-fading AWGN channel with
legitimate pilot power $p$, channel variance $\sigma^2$, jammer power $\gamma$, and jammer link
variance $\sigma_J^2$ (Eq. (17) of `arXiv:2003.12034v1`). -/
@[expose] noncomputable def subcarrierRate (σSq σJSq p γ : ℝ) : ℝ :=
  Real.logb 2 (1 + (p * σSq) / (2 * (1 + γ * σJSq) + (1 + γ * σJSq) ^ 2 / (p * σSq)))

/-- Definitional unfolding lemma for `subcarrierRate`. -/
theorem subcarrierRate_def (σSq σJSq p γ : ℝ) :
    subcarrierRate σSq σJSq p γ =
      Real.logb 2 (1 + (p * σSq) / (2 * (1 + γ * σJSq) + (1 + γ * σJSq) ^ 2 / (p * σSq))) :=
  rfl

/-- Total W-SKG sum-rate $C_K(p, \underline{\gamma}) = \sum_{i=1}^N R(p, \gamma_i)$ across $N$
parallel subcarriers (Eq. (18) of `arXiv:2003.12034v1`). -/
@[expose] noncomputable def sumKeyRate {N : ℕ} (σSq σJSq p : ℝ) (γ : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, subcarrierRate σSq σJSq p (γ i)

/-- Definitional unfolding lemma for `sumKeyRate`. -/
theorem sumKeyRate_def {N : ℕ} (σSq σJSq p : ℝ) (γ : Fin N → ℝ) :
    sumKeyRate σSq σJSq p γ = ∑ i : Fin N, subcarrierRate σSq σJSq p (γ i) :=
  rfl

/-- Sum-rate under a uniform jamming allocation $\gamma_i = c$ across all $N$ subcarriers. -/
@[simp]
theorem sumKeyRate_const {N : ℕ} (σSq σJSq p c : ℝ) :
    sumKeyRate σSq σJSq p (fun _ : Fin N ↦ c) = (N : ℝ) * subcarrierRate σSq σJSq p c := by
  simp [sumKeyRate]

/-- Zero pilot power yields zero secret key rate on every subcarrier. -/
@[simp]
theorem subcarrierRate_zero_left (σSq σJSq γ : ℝ) :
    subcarrierRate σSq σJSq 0 γ = 0 := by
  simp [subcarrierRate]

/-- Zero channel variance yields zero secret key rate on every subcarrier. -/
@[simp]
theorem subcarrierRate_zero_channel (σJSq p γ : ℝ) :
    subcarrierRate 0 σJSq p γ = 0 := by
  simp [subcarrierRate]

/-- Algebraic normal form for the argument inside $\log_2$ when $a = p \sigma^2 \neq 0$ and
$b = 1 + \gamma \sigma_J^2$ satisfies $b \neq 0$ and $2 a + b \neq 0$. -/
private lemma rate_arg_algebra {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : 2 * a + b ≠ 0) :
    1 + a / (2 * b + b ^ 2 / a) = (a + b) ^ 2 / (b * (2 * a + b)) := by
  have hden : 2 * b + b ^ 2 / a = b * (2 * a + b) / a := by
    field_simp
  rw [hden, div_div_eq_mul_div, one_add_div (mul_ne_zero hb hab)]
  congr 1
  ring

/-- Simplified rational normal form for `subcarrierRate` when $p > 0$, $\sigma^2 > 0$,
$\gamma \ge 0$, and $\sigma_J^2 \ge 0$. -/
theorem subcarrierRate_eq_logb_div {σSq σJSq p γ : ℝ} (hσ : 0 < σSq) (hσJ : 0 ≤ σJSq)
    (hp : 0 < p) (hγ : 0 ≤ γ) :
    subcarrierRate σSq σJSq p γ =
      Real.logb 2 ((p * σSq + (1 + γ * σJSq)) ^ 2 /
        ((1 + γ * σJSq) * (2 * (p * σSq) + (1 + γ * σJSq)))) := by
  have ha : p * σSq ≠ 0 := (mul_pos hp hσ).ne'
  have hb : 0 < 1 + γ * σJSq := by positivity
  have hab : 0 < 2 * (p * σSq) + (1 + γ * σJSq) := by positivity
  rw [subcarrierRate_def, rate_arg_algebra ha hb.ne' hab.ne']

/-- Log-combination form $R(p, \gamma) = \bigl(2 \ln(a + b) - \ln b - \ln(2a + b)\bigr) / \ln 2$
for $a = p \sigma^2 > 0$ and $b = 1 + \gamma \sigma_J^2 > 0$. -/
private lemma subcarrierRate_eq_log_combo {σSq σJSq p γ : ℝ} (hσ : 0 < σSq) (hσJ : 0 ≤ σJSq)
    (hp : 0 < p) (hγ : 0 ≤ γ) :
    subcarrierRate σSq σJSq p γ =
      (2 * Real.log (p * σSq + (1 + γ * σJSq)) - Real.log (1 + γ * σJSq) -
        Real.log (2 * (p * σSq) + (1 + γ * σJSq))) / Real.log 2 := by
  rw [subcarrierRate_eq_logb_div hσ hσJ hp hγ, Real.logb]
  have ha : 0 < p * σSq := mul_pos hp hσ
  have hb : 0 < 1 + γ * σJSq := by positivity
  have hab : 0 < p * σSq + (1 + γ * σJSq) := by positivity
  have h2ab : 0 < 2 * (p * σSq) + (1 + γ * σJSq) := by positivity
  rw [Real.log_div (pow_ne_zero 2 hab.ne') (mul_ne_zero hb.ne' h2ab.ne'),
    Real.log_pow, Real.log_mul hb.ne' h2ab.ne']
  push_cast
  ring

/-- The subcarrier secret key rate is nonnegative for all valid physical parameters. -/
theorem subcarrierRate_nonneg {σSq σJSq p γ : ℝ} (hσ : 0 ≤ σSq) (hσJ : 0 ≤ σJSq)
    (hp : 0 ≤ p) (hγ : 0 ≤ γ) :
    0 ≤ subcarrierRate σSq σJSq p γ := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · simp
  rcases eq_or_lt_of_le hσ with rfl | hσ'
  · simp
  rw [subcarrierRate_eq_logb_div hσ' hσJ hp' hγ]
  apply Real.logb_nonneg (by norm_num)
  have ha : 0 < p * σSq := mul_pos hp' hσ'
  have hb : 0 < 1 + γ * σJSq := by positivity
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (p * σSq)]

/-- The subcarrier secret key rate is strictly positive when $p > 0$ and $\sigma^2 > 0$. -/
theorem subcarrierRate_pos {σSq σJSq p γ : ℝ} (hσ : 0 < σSq) (hσJ : 0 ≤ σJSq)
    (hp : 0 < p) (hγ : 0 ≤ γ) :
    0 < subcarrierRate σSq σJSq p γ := by
  rw [subcarrierRate_eq_logb_div hσ hσJ hp hγ]
  apply Real.logb_pos (by norm_num)
  have ha : 0 < p * σSq := mul_pos hp hσ
  have hb : 0 < 1 + γ * σJSq := by positivity
  rw [one_lt_div (by positivity)]
  nlinarith [sq_nonneg (p * σSq)]

/-- The sum-rate is nonnegative for all valid power allocations. -/
theorem sumKeyRate_nonneg {N : ℕ} {σSq σJSq p : ℝ} {γ : Fin N → ℝ}
    (hσ : 0 ≤ σSq) (hσJ : 0 ≤ σJSq) (hp : 0 ≤ p) (hγ : ∀ i, 0 ≤ γ i) :
    0 ≤ sumKeyRate σSq σJSq p γ :=
  Finset.sum_nonneg fun i _ ↦ subcarrierRate_nonneg hσ hσJ hp (hγ i)

/-- Auxiliary function $\phi_a(b) = 2 \ln(a + b) - \ln b - \ln(2a + b)$ for $a > 0, b > 0$. -/
private noncomputable def phiRate (a b : ℝ) : ℝ :=
  2 * Real.log (a + b) - Real.log b - Real.log (2 * a + b)

/-- First derivative of $\phi_a(b)$ with respect to $b > 0$. -/
private lemma hasDerivAt_phiRate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (phiRate a) (-2 * a ^ 2 / (b * (a + b) * (2 * a + b))) b := by
  change HasDerivAt (fun x ↦ 2 * Real.log (a + x) - Real.log x - Real.log (2 * a + x)) _ b
  have hab : 0 < a + b := by linarith
  have h2ab : 0 < 2 * a + b := by linarith
  have h1 : HasDerivAt (fun x ↦ a + x) 1 b := (hasDerivAt_id b).const_add a
  have h2 : HasDerivAt (fun x ↦ 2 * a + x) 1 b := (hasDerivAt_id b).const_add (2 * a)
  have hd : HasDerivAt (fun x ↦ 2 * Real.log (a + x) - Real.log x - Real.log (2 * a + x))
      (2 * (1 / (a + b)) - b⁻¹ - 1 / (2 * a + b)) b :=
    (((h1.log hab.ne').const_mul 2).fun_sub (Real.hasDerivAt_log hb.ne')).fun_sub
      (h2.log h2ab.ne')
  convert hd using 1
  field_simp [hb.ne', hab.ne', h2ab.ne']
  ring

/-- Second derivative of $\phi_a(b)$ with respect to $b > 0$. -/
private lemma hasDerivAt_phiRate_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x ↦ -2 * a ^ 2 / (x * (a + x) * (2 * a + x)))
      (2 * a ^ 2 * (2 * a ^ 2 + 6 * a * b + 3 * b ^ 2) /
        (b ^ 2 * (a + b) ^ 2 * (2 * a + b) ^ 2)) b := by
  have hab : 0 < a + b := by linarith
  have h2ab : 0 < 2 * a + b := by linarith
  have hden_ne : b * (a + b) * (2 * a + b) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x ↦ a + x) 1 b := (hasDerivAt_id b).const_add a
  have h2 : HasDerivAt (fun x ↦ 2 * a + x) 1 b := (hasDerivAt_id b).const_add (2 * a)
  have hprod : HasDerivAt (fun x ↦ x * (a + x) * (2 * a + x))
      ((1 * (a + b) + b * 1) * (2 * a + b) + b * (a + b) * 1) b :=
    ((hasDerivAt_id b).fun_mul h1).fun_mul h2
  have hquot := (hasDerivAt_const b (-2 * a ^ 2)).fun_div hprod hden_ne
  convert hquot using 1
  field_simp [hb.ne', hab.ne', h2ab.ne']
  ring

/-- $\phi_a$ is strictly antitone on $(0, \infty)$ for $a > 0$. -/
private lemma phiRate_strictAntiOn {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (phiRate a) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro b hb
    rw [Set.mem_Ioi] at hb
    exact (hasDerivAt_phiRate ha hb).continuousAt.continuousWithinAt
  · intro b hb
    rw [interior_Ioi, Set.mem_Ioi] at hb
    rw [(hasDerivAt_phiRate ha hb).deriv]
    have hab : 0 < a + b := by linarith
    have h2ab : 0 < 2 * a + b := by linarith
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    nlinarith [sq_pos_of_pos ha]

/-- $\phi_a$ is strictly convex on $(0, \infty)$ for $a > 0$. -/
private lemma phiRate_strictConvexOn {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Set.Ioi 0) (phiRate a) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioi 0)
  · intro b hb
    rw [Set.mem_Ioi] at hb
    exact (hasDerivAt_phiRate ha hb).continuousAt.continuousWithinAt
  · intro b hb
    rw [interior_Ioi, Set.mem_Ioi] at hb
    have h2 := hasDerivAt_phiRate_deriv ha hb
    have hderiv_eq : deriv (phiRate a) =ᶠ[nhds b]
        fun x ↦ -2 * a ^ 2 / (x * (a + x) * (2 * a + x)) := by
      filter_upwards [eventually_gt_nhds hb] with x hx
      exact (hasDerivAt_phiRate ha hx).deriv
    change 0 < deriv (deriv (phiRate a)) b
    rw [hderiv_eq.deriv_eq, h2.deriv]
    have hab : 0 < a + b := by linarith
    have h2ab : 0 < 2 * a + b := by linarith
    positivity

/-- For $p > 0$, $\sigma^2 > 0$, and $\sigma_J^2 > 0$, the subcarrier rate $R(p, \gamma)$ is
strictly decreasing in the jamming power $\gamma \ge 0$. -/
theorem subcarrierRate_strictAntiOn_gamma {σSq σJSq p : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq)
    (hp : 0 < p) :
    StrictAntiOn (fun γ ↦ subcarrierRate σSq σJSq p γ) (Set.Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  rw [Set.mem_Ici] at hγ₁ hγ₂
  dsimp only
  rw [subcarrierRate_eq_log_combo hσ hσJ.le hp hγ₁,
    subcarrierRate_eq_log_combo hσ hσJ.le hp hγ₂]
  apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
  have hb₁ : 0 < 1 + γ₁ * σJSq := by positivity
  have hb₂ : 0 < 1 + γ₂ * σJSq := by positivity
  have hb_lt : 1 + γ₁ * σJSq < 1 + γ₂ * σJSq := by nlinarith
  exact phiRate_strictAntiOn (mul_pos hp hσ) hb₁ hb₂ hb_lt

/-- For all nonnegative parameters, $R(p, \gamma)$ is antitone (nonincreasing) in $\gamma \ge 0$. -/
theorem subcarrierRate_antitoneOn_gamma {σSq σJSq p : ℝ} (hσ : 0 ≤ σSq) (hσJ : 0 ≤ σJSq)
    (hp : 0 ≤ p) :
    AntitoneOn (fun γ ↦ subcarrierRate σSq σJSq p γ) (Set.Ici 0) := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · intro γ₁ _ γ₂ _ _; simp
  rcases eq_or_lt_of_le hσ with rfl | hσ'
  · intro γ₁ _ γ₂ _ _; simp
  rcases eq_or_lt_of_le hσJ with rfl | hσJ'
  · intro γ₁ _ γ₂ _ _; simp [subcarrierRate]
  exact (subcarrierRate_strictAntiOn_gamma hσ' hσJ' hp').antitoneOn

/-- For $p > 0$, $\sigma^2 > 0$, and $\sigma_J^2 > 0$, $\gamma \mapsto R(p, \gamma)$ is strictly
convex on $[0, \infty)$. -/
theorem subcarrierRate_strictConvexOn_gamma {σSq σJSq p : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq)
    (hp : 0 < p) :
    StrictConvexOn ℝ (Set.Ici 0) (fun γ ↦ subcarrierRate σSq σJSq p γ) := by
  refine ⟨convex_Ici 0, fun γ₁ hγ₁ γ₂ hγ₂ hne a b ha hb hab ↦ ?_⟩
  rw [Set.mem_Ici] at hγ₁ hγ₂
  have hγ_comb : 0 ≤ a * γ₁ + b * γ₂ := add_nonneg (mul_nonneg ha.le hγ₁) (mul_nonneg hb.le hγ₂)
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    subcarrierRate_eq_log_combo hσ hσJ.le hp hγ_comb,
    subcarrierRate_eq_log_combo hσ hσJ.le hp hγ₁,
    subcarrierRate_eq_log_combo hσ hσJ.le hp hγ₂]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb₁ : 0 < 1 + γ₁ * σJSq := by positivity
  have hb₂ : 0 < 1 + γ₂ * σJSq := by positivity
  have hb_ne : 1 + γ₁ * σJSq ≠ 1 + γ₂ * σJSq := by
    intro h
    apply hne
    linarith [mul_right_cancel₀ hσJ.ne' (by linarith : γ₁ * σJSq = γ₂ * σJSq)]
  have hb_eq : 1 + (a * γ₁ + b * γ₂) * σJSq =
      a * (1 + γ₁ * σJSq) + b * (1 + γ₂ * σJSq) := by
    calc
      1 + (a * γ₁ + b * γ₂) * σJSq = (a + b) * 1 + (a * γ₁ + b * γ₂) * σJSq := by rw [hab, one_mul]
      _ = a * (1 + γ₁ * σJSq) + b * (1 + γ₂ * σJSq) := by ring
  have hconv := (phiRate_strictConvexOn (mul_pos hp hσ)).2 hb₁ hb₂ hb_ne ha hb hab
  rw [smul_eq_mul, smul_eq_mul] at hconv
  change phiRate (p * σSq) (1 + (a * γ₁ + b * γ₂) * σJSq) / Real.log 2 <
    a * (phiRate (p * σSq) (1 + γ₁ * σJSq) / Real.log 2) +
    b * (phiRate (p * σSq) (1 + γ₂ * σJSq) / Real.log 2)
  rw [hb_eq, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_lt_div_of_pos_right hconv hlog2

/-- For all nonnegative parameters, $\gamma \mapsto R(p, \gamma)$ is convex on $[0, \infty)$. -/
theorem subcarrierRate_convexOn_gamma {σSq σJSq p : ℝ} (hσ : 0 ≤ σSq) (hσJ : 0 ≤ σJSq)
    (hp : 0 ≤ p) :
    ConvexOn ℝ (Set.Ici 0) (fun γ ↦ subcarrierRate σSq σJSq p γ) := by
  by_cases hp0 : p = 0
  · subst hp0
    simpa [subcarrierRate] using convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ))
  by_cases hσ0 : σSq = 0
  · subst hσ0
    simpa [subcarrierRate] using convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ))
  by_cases hσJ0 : σJSq = 0
  · subst hσJ0
    have hconst : (fun γ : ℝ ↦ subcarrierRate σSq 0 p γ) =
        fun _ ↦ subcarrierRate σSq 0 p 0 := by
      ext γ
      simp [subcarrierRate]
    rw [hconst]
    exact convexOn_const _ (convex_Ici (0 : ℝ))
  exact (subcarrierRate_strictConvexOn_gamma (lt_of_le_of_ne hσ (Ne.symm hσ0))
    (lt_of_le_of_ne hσJ (Ne.symm hσJ0)) (lt_of_le_of_ne hp (Ne.symm hp0))).convexOn

/-- Auxiliary function $\psi_b(a) = 2 \ln(a + b) - \ln b - \ln(2a + b)$ for $a > 0, b > 0$. -/
private noncomputable def psiRate (b a : ℝ) : ℝ :=
  2 * Real.log (a + b) - Real.log b - Real.log (2 * a + b)

/-- First derivative of $\psi_b(a)$ with respect to $a > 0$. -/
private lemma hasDerivAt_psiRate {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    HasDerivAt (psiRate b) (2 * a / ((a + b) * (2 * a + b))) a := by
  change HasDerivAt (fun x ↦ 2 * Real.log (x + b) - Real.log b - Real.log (2 * x + b)) _ a
  have hab : 0 < a + b := by linarith
  have h2ab : 0 < 2 * a + b := by linarith
  have h1 : HasDerivAt (fun x ↦ x + b) 1 a := (hasDerivAt_id a).add_const b
  have h2 : HasDerivAt (fun x ↦ 2 * x + b) 2 a := by
    simpa using ((hasDerivAt_id a).const_mul 2).add_const b
  have hd : HasDerivAt (fun x ↦ 2 * Real.log (x + b) - Real.log b - Real.log (2 * x + b))
      (2 * (1 / (a + b)) - 0 - 2 / (2 * a + b)) a :=
    (((h1.log hab.ne').const_mul 2).fun_sub (hasDerivAt_const a (Real.log b))).fun_sub
      (h2.log h2ab.ne')
  convert hd using 1
  field_simp [hab.ne', h2ab.ne']
  ring

/-- $\psi_b$ is strictly monotone on $(0, \infty)$ for $b > 0$. -/
private lemma psiRate_strictMonoOn {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (psiRate b) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro a ha
    rw [Set.mem_Ioi] at ha
    exact (hasDerivAt_psiRate hb ha).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioi, Set.mem_Ioi] at ha
    rw [(hasDerivAt_psiRate hb ha).deriv]
    have hab : 0 < a + b := by linarith
    have h2ab : 0 < 2 * a + b := by linarith
    positivity

/-- For $\sigma^2 > 0$, $\sigma_J^2 \ge 0$, and $\gamma \ge 0$, the subcarrier rate $R(p, \gamma)$
is strictly increasing in the pilot transmit power $p \ge 0$. -/
theorem subcarrierRate_strictMonoOn_power {σSq σJSq γ : ℝ} (hσ : 0 < σSq) (hσJ : 0 ≤ σJSq)
    (hγ : 0 ≤ γ) :
    StrictMonoOn (fun p ↦ subcarrierRate σSq σJSq p γ) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  dsimp only
  rcases eq_or_lt_of_le hp₁ with rfl | hp₁'
  · rw [subcarrierRate_zero_left]
    exact subcarrierRate_pos hσ hσJ hlt hγ
  have hp₂' : 0 < p₂ := lt_trans hp₁' hlt
  rw [subcarrierRate_eq_log_combo hσ hσJ hp₁' hγ,
    subcarrierRate_eq_log_combo hσ hσJ hp₂' hγ]
  apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
  have hb : 0 < 1 + γ * σJSq := by positivity
  exact psiRate_strictMonoOn hb (mul_pos hp₁' hσ) (mul_pos hp₂' hσ) (mul_lt_mul_of_pos_right hlt hσ)

/-- For all nonnegative parameters, $R(p, \gamma)$ is monotone (nondecreasing) in $p \ge 0$. -/
theorem subcarrierRate_monotoneOn_power {σSq σJSq γ : ℝ} (hσ : 0 ≤ σSq) (hσJ : 0 ≤ σJSq)
    (hγ : 0 ≤ γ) :
    MonotoneOn (fun p ↦ subcarrierRate σSq σJSq p γ) (Set.Ici 0) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ'
  · intro p₁ _ p₂ _ _; simp
  exact (subcarrierRate_strictMonoOn_power hσ' hσJ hγ).monotoneOn

end Papers.arxiv_2003_12034
