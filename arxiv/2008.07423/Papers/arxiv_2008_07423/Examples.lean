module

public import PaperLib.InformationTheory.Entropy.DifferentialVarentropy
public import Papers.arxiv_2008_07423.Defs

/-!
# Past Entropy and Past Varentropy of Benchmark Lifetime Distributions

Exact evaluations of the cumulative distribution function `pastCdf`, past lifetime entropy
`pastEntropy`, and past lifetime varentropy `pastVarentropy` for the three parametric and
nonparametric reliability distributions in Section 2 (Example 1) of F. Buono and M. Longobardi,
*Varentropy of past lifetimes* (`arXiv:2008.07423v1`, CC0 1.0, `main.tex` lines 152–173):

1. **Uniform distribution** $X \sim U(0, b)$ ($b > 0$): $H({}_t X) = \log t$ and
   $V({}_t X) = 0$ for $t \in (0, b)$.
2. **Exponential distribution** $X \sim \mathrm{Exp}(r)$ ($r > 0$):
   $H({}_t X) = 1 + \log\bigl((1 - e^{-rt})/r\bigr) - \frac{r t e^{-rt}}{1 - e^{-rt}}$ and
   $V({}_t X) = 1 - \frac{r^2 t^2 e^{-rt}}{(1 - e^{-rt})^2}$ for $t > 0$, together with the
   printed expression `paperClaimedExpPastVarentropy` (`main.tex` lines 163–164) and a concrete
   counterexample at $(r, t) = (2, 1)$.
3. **Linear density on $(0, 1)$** ($f(x) = 2x$, $F(x) = x^2$):
   $H({}_t X) = \frac{1}{2} + \log(t/2)$ and $V({}_t X) = \frac{1}{4}$ for $t \in (0, 1)$,
   including the unsimplified logarithmic identity from `main.tex` line 170.

## Main declarations

- **Uniform distribution**: `uniformPdf`, `uniformPdf_def`, `uniformPdf_apply`,
  `isProbabilityDensity_uniformPdf`, `pastCdf_uniformPdf`, `pastEntropy_uniformPdf`,
  `pastVarentropy_uniformPdf`.
- **Exponential distribution**: `expPdf`, `expPdf_def`, `expPdf_apply`,
  `isProbabilityDensity_expPdf`, `pastCdf_expPdf`, `pastEntropy_expPdf`,
  `pastVarentropy_expPdf`, `paperClaimedExpPastVarentropy`,
  `paperClaimedExpPastVarentropy_def`, `paperClaimedExpPastVarentropy_apply`,
  `pastVarentropy_expPdf_ne_paperClaimed`.
- **Linear unit-interval density**: `linearUnitPdf`, `linearUnitPdf_def`, `linearUnitPdf_apply`,
  `isProbabilityDensity_linearUnitPdf`, `pastCdf_linearUnitPdf`, `pastEntropy_linearUnitPdf`,
  `pastVarentropy_linearUnitPdf_paper_form`, `pastVarentropy_linearUnitPdf`.

## Formalization notes

In Section 2 (Example 1, Item 2, `main.tex` lines 163–164), the printed formula
`paperClaimedExpPastVarentropy` for the exponential past varentropy retains uncancelled $\log r$
terms that do not vanish when $r \ne 1$. Theorem `pastVarentropy_expPdf` proves the repaired
scale-invariant formula, and `pastVarentropy_expPdf_ne_paperClaimed` exhibits the discrepancy at
$r = 2, t = 1$ (see `README.md` `## Formalization Notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2008_07423

/-! ### 1. Uniform distribution on `(0, b)` -/

section UniformExample

/-- Probability density function $f(x) = b^{-1} \mathbf{1}_{(0, b)}(x)$ of the uniform
distribution $U(0, b)$ (`main.tex` line 154). -/
@[expose] noncomputable def uniformPdf (b x : ℝ) : ℝ :=
  if x ∈ Set.Ioo 0 b then b⁻¹ else 0

/-- Definitional expansion of `uniformPdf`. -/
theorem uniformPdf_def (b x : ℝ) :
    uniformPdf b x = if x ∈ Set.Ioo 0 b then b⁻¹ else 0 := rfl

/-- Evaluation lemma for `uniformPdf`. -/
@[simp, grind =]
theorem uniformPdf_apply (b x : ℝ) :
    uniformPdf b x = if x ∈ Set.Ioo 0 b then b⁻¹ else 0 := rfl

/-- For `0 < b`, `uniformPdf b` is a Lebesgue probability density on `ℝ`. -/
theorem isProbabilityDensity_uniformPdf {b : ℝ} (hb : 0 < b) :
    InformationTheory.IsProbabilityDensity (uniformPdf b) := by
  have heq : (fun x : ℝ ↦ if x ∈ Set.Ioo (0 : ℝ) b then (b - 0)⁻¹ else 0) = uniformPdf b := by
    ext x
    simp
  rw [← heq]
  exact (InformationTheory.isLogConcaveDensity_uniform_Ioo hb).isProbabilityDensity

/-- Cumulative distribution function $F(t) = t / b$ of $U(0, b)$ for $0 \le t \le b$. -/
theorem pastCdf_uniformPdf {b t : ℝ} (_hb : 0 < b) (ht0 : 0 ≤ t) (htb : t ≤ b) :
    pastCdf (uniformPdf b) t = t / b := by
  rw [pastCdf_def, intervalIntegral.integral_of_le ht0, integral_Ioc_eq_integral_Ioo]
  have hcongr : Set.EqOn (uniformPdf b) (fun _ ↦ b⁻¹) (Set.Ioo 0 t) := fun x hx ↦ by
    have hmem : x ∈ Set.Ioo 0 b := ⟨hx.1, hx.2.trans_le htb⟩
    simp only [uniformPdf_def, hmem, ↓reduceIte]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const,
    Real.volume_real_Ioo_of_le ht0, sub_zero, smul_eq_mul, div_eq_mul_inv]

/-- Past entropy $H({}_t X) = \log t$ for $X \sim U(0, b)$ and $t \in (0, b)$
(`main.tex` line 156). -/
theorem pastEntropy_uniformPdf {b t : ℝ} (hb : 0 < b) (ht0 : 0 < t) (htb : t < b) :
    pastEntropy (uniformPdf b) t = Real.log t := by
  have hF : pastCdf (uniformPdf b) t = t / b := pastCdf_uniformPdf hb ht0.le htb.le
  rw [pastEntropy_def, hF, intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo]
  have hcongr : Set.EqOn
      (fun x ↦ (uniformPdf b x / (t / b)) * Real.log (uniformPdf b x / (t / b)))
      (fun _ ↦ t⁻¹ * Real.log t⁻¹) (Set.Ioo 0 t) := by
    intro x hx
    dsimp only
    have hmem : x ∈ Set.Ioo 0 b := ⟨hx.1, hx.2.trans htb⟩
    simp only [uniformPdf_def, hmem, ↓reduceIte]
    have hdiv : b⁻¹ / (t / b) = t⁻¹ := by
      field_simp [hb.ne', ht0.ne']
    rw [hdiv]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const,
    Real.volume_real_Ioo_of_le ht0.le, sub_zero, smul_eq_mul, Real.log_inv]
  field_simp [ht0.ne']

/-- Past varentropy $V({}_t X) = 0$ for $X \sim U(0, b)$ and $t \in (0, b)$
(`main.tex` line 157). -/
theorem pastVarentropy_uniformPdf {b t : ℝ} (hb : 0 < b) (ht0 : 0 < t) (htb : t < b) :
    pastVarentropy (uniformPdf b) t = 0 := by
  have hF : pastCdf (uniformPdf b) t = t / b := pastCdf_uniformPdf hb ht0.le htb.le
  rw [pastVarentropy_def, pastEntropy_uniformPdf hb ht0 htb, hF,
    intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo]
  have hcongr : Set.EqOn
      (fun x ↦ (uniformPdf b x / (t / b)) * (Real.log (uniformPdf b x / (t / b))) ^ 2)
      (fun _ ↦ t⁻¹ * (Real.log t) ^ 2) (Set.Ioo 0 t) := by
    intro x hx
    dsimp only
    have hmem : x ∈ Set.Ioo 0 b := ⟨hx.1, hx.2.trans htb⟩
    simp only [uniformPdf_def, hmem, ↓reduceIte]
    have hdiv : b⁻¹ / (t / b) = t⁻¹ := by
      field_simp [hb.ne', ht0.ne']
    rw [hdiv, Real.log_inv, neg_sq]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const,
    Real.volume_real_Ioo_of_le ht0.le, sub_zero, smul_eq_mul]
  field_simp [ht0.ne']
  ring

end UniformExample

/-! ### 2. Exponential distribution with rate `r > 0` -/

section ExponentialExample

/-- Probability density function $f(x) = r e^{-rx} \mathbf{1}_{(0, \infty)}(x)$ of the
exponential distribution $\mathrm{Exp}(r)$ (`main.tex` line 160). -/
@[expose] noncomputable def expPdf (r x : ℝ) : ℝ :=
  if 0 < x then r * Real.exp (-r * x) else 0

/-- Definitional expansion of `expPdf`. -/
theorem expPdf_def (r x : ℝ) :
    expPdf r x = if 0 < x then r * Real.exp (-r * x) else 0 := rfl

/-- Evaluation lemma for `expPdf`. -/
@[simp, grind =]
theorem expPdf_apply (r x : ℝ) :
    expPdf r x = if 0 < x then r * Real.exp (-r * x) else 0 := rfl

/-- For `0 < r`, `expPdf r` is a Lebesgue probability density on `ℝ`. -/
theorem isProbabilityDensity_expPdf {r : ℝ} (hr : 0 < r) :
    InformationTheory.IsProbabilityDensity (expPdf r) :=
  (InformationTheory.isLogConcaveDensity_exponential hr).isProbabilityDensity

private lemma integral_exp_neg_mul (r t : ℝ) :
    ∫ x in (0 : ℝ)..t, r * Real.exp (-r * x) = 1 - Real.exp (-r * t) := by
  have hderiv : ∀ x ∈ Set.uIcc 0 t,
      HasDerivAt (fun y : ℝ ↦ -Real.exp (-r * y)) (r * Real.exp (-r * x)) x := by
    intro x _
    have hm : HasDerivAt (fun y : ℝ ↦ -r * y) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    convert hm.exp.neg using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ r * Real.exp (-r * x)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma integral_mul_exp_neg_mul (r t : ℝ) :
    ∫ x in (0 : ℝ)..t, r ^ 2 * x * Real.exp (-r * x) =
      (1 - Real.exp (-r * t)) - r * t * Real.exp (-r * t) := by
  have hderiv : ∀ x ∈ Set.uIcc 0 t,
      HasDerivAt (fun y : ℝ ↦ -(r * y + 1) * Real.exp (-r * y))
        (r ^ 2 * x * Real.exp (-r * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -(r * y + 1)) (-r) x := by
      have ha : HasDerivAt (fun y : ℝ ↦ r * y + 1) r x := by
        simpa using ((hasDerivAt_id x).const_mul r).add_const 1
      exact ha.neg
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-r * y)) (Real.exp (-r * x) * (-r)) x := by
      have hm : HasDerivAt (fun y : ℝ ↦ -r * y) (-r) x := by
        simpa using (hasDerivAt_id x).const_mul (-r)
      exact hm.exp
    convert h1.mul h2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ r ^ 2 * x * Real.exp (-r * x)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, zero_add, neg_mul, one_mul, Real.exp_zero]
  ring

private lemma integral_sq_mul_exp_neg_mul (r t : ℝ) :
    ∫ x in (0 : ℝ)..t, r ^ 3 * x ^ 2 * Real.exp (-r * x) =
      2 * (1 - Real.exp (-r * t)) - (r ^ 2 * t ^ 2 + 2 * r * t) * Real.exp (-r * t) := by
  have hderiv : ∀ x ∈ Set.uIcc 0 t,
      HasDerivAt (fun y : ℝ ↦ -(r ^ 2 * y ^ 2 + 2 * r * y + 2) * Real.exp (-r * y))
        (r ^ 3 * x ^ 2 * Real.exp (-r * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -(r ^ 2 * y ^ 2 + 2 * r * y + 2))
        (-(2 * r ^ 2 * x + 2 * r)) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ r ^ 2 * y ^ 2) (2 * r ^ 2 * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (r ^ 2) using 1
        ring
      have hl : HasDerivAt (fun y : ℝ ↦ 2 * r * y) (2 * r) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * r)
      exact ((hp.add hl).add_const 2).neg
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-r * y)) (Real.exp (-r * x) * (-r)) x := by
      have hm : HasDerivAt (fun y : ℝ ↦ -r * y) (-r) x := by
        simpa using (hasDerivAt_id x).const_mul (-r)
      exact hm.exp
    convert h1.mul h2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ r ^ 3 * x ^ 2 * Real.exp (-r * x)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, neg_mul,
    Real.exp_zero, mul_one]
  ring

/-- Cumulative distribution function $F(t) = 1 - e^{-rt}$ of $\mathrm{Exp}(r)$ for $t \ge 0$. -/
theorem pastCdf_expPdf {r t : ℝ} (_hr : 0 < r) (ht : 0 ≤ t) :
    pastCdf (expPdf r) t = 1 - Real.exp (-r * t) := by
  rw [pastCdf_def, intervalIntegral.integral_of_le ht]
  have hcongr : Set.EqOn (expPdf r) (fun x ↦ r * Real.exp (-r * x)) (Set.Ioc 0 t) :=
    fun x hx ↦ by simp only [expPdf_def, hx.1, ↓reduceIte]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le ht]
  exact integral_exp_neg_mul r t

/-- Past entropy
$H({}_t X) = 1 + \log\bigl((1 - e^{-rt})/r\bigr) - \frac{r t e^{-rt}}{1 - e^{-rt}}$
for $X \sim \mathrm{Exp}(r)$ and $t > 0$ (`main.tex` line 162). -/
theorem pastEntropy_expPdf {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    pastEntropy (expPdf r) t =
      1 + Real.log ((1 - Real.exp (-r * t)) / r) -
        (r * t * Real.exp (-r * t)) / (1 - Real.exp (-r * t)) := by
  have hF_eq : pastCdf (expPdf r) t = 1 - Real.exp (-r * t) := pastCdf_expPdf hr ht.le
  have hexp_lt : Real.exp (-r * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hF_pos : 0 < pastCdf (expPdf r) t := by linarith
  have hf_nn : ∀ x ∈ Set.uIcc 0 t, 0 ≤ expPdf r x := fun x _ ↦ by
    rw [expPdf_def]
    split_ifs <;> positivity
  have hf_int : IntervalIntegrable (expPdf r) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    have hcongr : Set.EqOn (expPdf r) (fun x ↦ r * Real.exp (-r * x)) (Set.Ioc 0 t) :=
      fun x hx ↦ by simp only [expPdf_def, hx.1, ↓reduceIte]
    exact (Continuous.integrableOn_Ioc (by fun_prop)).congr_fun hcongr.symm measurableSet_Ioc
  have hlog_eq : Set.EqOn
      (fun x ↦ expPdf r x * Real.log (expPdf r x))
      (fun x ↦ Real.log r * (r * Real.exp (-r * x)) - r ^ 2 * x * Real.exp (-r * x))
      (Set.Ioc 0 t) := by
    intro x hx
    dsimp only
    simp only [expPdf_def, hx.1, ↓reduceIte]
    rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlog_int : IntervalIntegrable (fun x ↦ expPdf r x * Real.log (expPdf r x)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact (Continuous.integrableOn_Ioc (by fun_prop)).congr_fun hlog_eq.symm measurableSet_Ioc
  have hint_log : ∫ x in (0 : ℝ)..t, expPdf r x * Real.log (expPdf r x) =
      (Real.log r - 1) * (1 - Real.exp (-r * t)) + r * t * Real.exp (-r * t) := by
    rw [intervalIntegral.integral_of_le ht.le, setIntegral_congr_fun measurableSet_Ioc hlog_eq,
      ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Continuous.intervalIntegrable (by fun_prop) 0 t),
      intervalIntegral.integral_const_mul, integral_exp_neg_mul, integral_mul_exp_neg_mul]
    ring
  rw [pastEntropy_eq_neg_cumRevHazard_sub hF_pos hf_nn hf_int hlog_int,
    cumRevHazardRate_def, neg_neg, hint_log, hF_eq, Real.log_div (by linarith) hr.ne']
  have hF_ne : 1 - Real.exp (-r * t) ≠ 0 := by linarith
  generalize Real.exp (-r * t) = e at hF_ne ⊢
  field_simp [hF_ne]
  ring

/-- Corrected scale-invariant past varentropy
$V({}_t X) = 1 - \frac{r^2 t^2 e^{-rt}}{(1 - e^{-rt})^2}$
for $X \sim \mathrm{Exp}(r)$ and $t > 0$. -/
theorem pastVarentropy_expPdf {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    pastVarentropy (expPdf r) t =
      1 - (r ^ 2 * t ^ 2 * Real.exp (-r * t)) / (1 - Real.exp (-r * t)) ^ 2 := by
  have hF_eq : pastCdf (expPdf r) t = 1 - Real.exp (-r * t) := pastCdf_expPdf hr ht.le
  have hexp_lt : Real.exp (-r * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hF_ne : 1 - Real.exp (-r * t) ≠ 0 := by linarith
  have hF_pos : 0 < pastCdf (expPdf r) t := by linarith
  have hf_nn : ∀ x ∈ Set.uIcc 0 t, 0 ≤ expPdf r x := fun x _ ↦ by
    rw [expPdf_def]
    split_ifs <;> positivity
  have hf_int : IntervalIntegrable (expPdf r) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    have hcongr : Set.EqOn (expPdf r) (fun x ↦ r * Real.exp (-r * x)) (Set.Ioc 0 t) :=
      fun x hx ↦ by simp only [expPdf_def, hx.1, ↓reduceIte]
    exact (Continuous.integrableOn_Ioc (by fun_prop)).congr_fun hcongr.symm measurableSet_Ioc
  have hlog1_eq : Set.EqOn
      (fun x ↦ expPdf r x * Real.log (expPdf r x))
      (fun x ↦ Real.log r * (r * Real.exp (-r * x)) - r ^ 2 * x * Real.exp (-r * x))
      (Set.Ioc 0 t) := by
    intro x hx
    dsimp only
    simp only [expPdf_def, hx.1, ↓reduceIte]
    rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlog1_int : IntervalIntegrable (fun x ↦ expPdf r x * Real.log (expPdf r x)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact (Continuous.integrableOn_Ioc (by fun_prop)).congr_fun hlog1_eq.symm measurableSet_Ioc
  have hlog2_eq : Set.EqOn
      (fun x ↦ expPdf r x * (Real.log (expPdf r x)) ^ 2)
      (fun x ↦ ((Real.log r) ^ 2 * (r * Real.exp (-r * x)) -
        2 * Real.log r * (r ^ 2 * x * Real.exp (-r * x))) +
        r ^ 3 * x ^ 2 * Real.exp (-r * x))
      (Set.Ioc 0 t) := by
    intro x hx
    dsimp only
    simp only [expPdf_def, hx.1, ↓reduceIte]
    rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlog2_int :
      IntervalIntegrable (fun x ↦ expPdf r x * (Real.log (expPdf r x)) ^ 2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact (Continuous.integrableOn_Ioc (by fun_prop)).congr_fun hlog2_eq.symm measurableSet_Ioc
  have hint_log2 : ∫ x in (0 : ℝ)..t, expPdf r x * (Real.log (expPdf r x)) ^ 2 =
      ((Real.log r) ^ 2 - 2 * Real.log r + 2) * (1 - Real.exp (-r * t)) +
        (2 * Real.log r - 2) * r * t * Real.exp (-r * t) -
        r ^ 2 * t ^ 2 * Real.exp (-r * t) := by
    have hi1 : ∫ x in (0 : ℝ)..t, (Real.log r) ^ 2 * (r * Real.exp (-r * x)) =
        (Real.log r) ^ 2 * (1 - Real.exp (-r * t)) := by
      rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul]
    have hi2 : ∫ x in (0 : ℝ)..t, 2 * Real.log r * (r ^ 2 * x * Real.exp (-r * x)) =
        2 * Real.log r * ((1 - Real.exp (-r * t)) - r * t * Real.exp (-r * t)) := by
      rw [intervalIntegral.integral_const_mul, integral_mul_exp_neg_mul]
    have hi12 : IntervalIntegrable
        (fun x : ℝ ↦ (Real.log r) ^ 2 * (r * Real.exp (-r * x)) -
          2 * Real.log r * (r ^ 2 * x * Real.exp (-r * x))) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    have hi3 : IntervalIntegrable (fun x : ℝ ↦ r ^ 3 * x ^ 2 * Real.exp (-r * x)) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    rw [intervalIntegral.integral_of_le ht.le, setIntegral_congr_fun measurableSet_Ioc hlog2_eq,
      ← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_add hi12 hi3,
      intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Continuous.intervalIntegrable (by fun_prop) 0 t),
      hi1, hi2, integral_sq_mul_exp_neg_mul]
    ring
  rw [pastVarentropy_eq_sub_sq hF_pos hf_nn hf_int hlog1_int hlog2_int,
    cumRevHazardRate_def, pastEntropy_expPdf hr ht, hint_log2, hF_eq,
    Real.log_div hF_ne hr.ne']
  generalize Real.exp (-r * t) = e at hF_ne ⊢
  field_simp [hF_ne]
  ring

/-- The expression printed in `main.tex` lines 163–164 for the past varentropy of
$\mathrm{Exp}(r)$, retaining uncancelled $\log r$ terms. -/
@[expose] noncomputable def paperClaimedExpPastVarentropy (r t : ℝ) : ℝ :=
  1 - 2 * r ^ 2 * Real.log r + 2 * Real.log r +
    (Real.exp (-r * t) / (1 - Real.exp (-r * t))) *
      (-r ^ 2 * t ^ 2 + 2 * r ^ 3 * t * Real.log r - 2 * r * t * Real.log r -
        (r ^ 2 * t ^ 2 * Real.exp (-r * t)) / (1 - Real.exp (-r * t)))

/-- Definitional expansion of `paperClaimedExpPastVarentropy`. -/
theorem paperClaimedExpPastVarentropy_def (r t : ℝ) :
    paperClaimedExpPastVarentropy r t =
      1 - 2 * r ^ 2 * Real.log r + 2 * Real.log r +
        (Real.exp (-r * t) / (1 - Real.exp (-r * t))) *
          (-r ^ 2 * t ^ 2 + 2 * r ^ 3 * t * Real.log r - 2 * r * t * Real.log r -
            (r ^ 2 * t ^ 2 * Real.exp (-r * t)) / (1 - Real.exp (-r * t))) := rfl

/-- Evaluation lemma for `paperClaimedExpPastVarentropy`. -/
@[simp, grind =]
theorem paperClaimedExpPastVarentropy_apply (r t : ℝ) :
    paperClaimedExpPastVarentropy r t =
      1 - 2 * r ^ 2 * Real.log r + 2 * Real.log r +
        (Real.exp (-r * t) / (1 - Real.exp (-r * t))) *
          (-r ^ 2 * t ^ 2 + 2 * r ^ 3 * t * Real.log r - 2 * r * t * Real.log r -
            (r ^ 2 * t ^ 2 * Real.exp (-r * t)) / (1 - Real.exp (-r * t))) := rfl

/-- Concrete counterexample showing that the printed exponential past varentropy formula
(`main.tex` lines 163–164) disagrees with the true past varentropy at $r = 2, t = 1$. -/
theorem pastVarentropy_expPdf_ne_paperClaimed :
    pastVarentropy (expPdf 2) 1 ≠ paperClaimedExpPastVarentropy 2 1 := by
  rw [pastVarentropy_expPdf two_pos zero_lt_one, paperClaimedExpPastVarentropy_def]
  have he_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_ne : 1 - Real.exp (-2) ≠ 0 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp2 : 3 < Real.exp 2 := by
    linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp_neg2 : 3 * Real.exp (-2) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]
    exact hexp2
  intro heq
  have hmul := congrArg (fun x ↦ x * (1 - Real.exp (-2)) ^ 2) heq
  field_simp [hden_ne] at hmul
  have hfac : -6 * Real.log 2 * (1 - Real.exp (-2)) * (1 - 3 * Real.exp (-2)) = 0 := by
    linear_combination -hmul
  have hpos : 0 < 6 * Real.log 2 * (1 - Real.exp (-2)) * (1 - 3 * Real.exp (-2)) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hlog2) (by linarith)) (by linarith)
  linarith

end ExponentialExample

/-! ### 3. Linear density `f(x) = 2x` on `(0, 1)` -/

section LinearUnitExample

/-- Probability density function $f(x) = 2x \mathbf{1}_{(0, 1)}(x)$ (`main.tex` line 167). -/
@[expose] noncomputable def linearUnitPdf (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo 0 1 then 2 * x else 0

/-- Definitional expansion of `linearUnitPdf`. -/
theorem linearUnitPdf_def (x : ℝ) :
    linearUnitPdf x = if x ∈ Set.Ioo 0 1 then 2 * x else 0 := rfl

/-- Evaluation lemma for `linearUnitPdf`. -/
@[simp, grind =]
theorem linearUnitPdf_apply (x : ℝ) :
    linearUnitPdf x = if x ∈ Set.Ioo 0 1 then 2 * x else 0 := rfl

/-- `linearUnitPdf` is a Lebesgue probability density on `ℝ`. -/
theorem isProbabilityDensity_linearUnitPdf :
    InformationTheory.IsProbabilityDensity linearUnitPdf := by
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · rw [linearUnitPdf_def]
    split_ifs with hx
    · linarith [hx.1]
    · exact le_rfl
  · have heq : linearUnitPdf = (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ 2 * x) := by
      ext x
      simp [Set.indicator_apply]
    have hint_ioo : IntegrableOn (fun x : ℝ ↦ 2 * x) (Set.Ioo 0 1) volume :=
      (Continuous.integrableOn_Ioc (by fun_prop)).mono_set Set.Ioo_subset_Ioc_self
    rw [heq]
    exact hint_ioo.integrable_indicator measurableSet_Ioo
  · have heq : linearUnitPdf = (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ 2 * x) := by
      ext x
      simp [Set.indicator_apply]
    rw [heq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      intro x _
      convert hasDerivAt_pow 2 x using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num

private lemma integral_id_mul_log {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..t, x * Real.log x = (t ^ 2 / 2) * Real.log t - t ^ 2 / 4 := by
  let G : ℝ → ℝ := fun x ↦ (x / 2) * (x * Real.log x) - x ^ 2 / 4
  have hG_cont : ContinuousOn G (Set.Icc 0 t) :=
    (((continuous_id.div_const 2).mul Real.continuous_mul_log).sub
      ((continuous_id.pow 2).div_const 4)).continuousOn
  have hG_deriv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt G (x * Real.log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hmul_log : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x := by
      have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
      change HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x at h
      convert h using 1
      field_simp [hx0]
    have h1 : HasDerivAt (fun y : ℝ ↦ (y / 2) * (y * Real.log y))
        ((1 / 2) * (x * Real.log x) + (x / 2) * (Real.log x + 1)) x :=
      ((hasDerivAt_id x).div_const 2).mul hmul_log
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 4) (2 * x / 4) x := by
      convert (hasDerivAt_pow 2 x).div_const 4 using 1
      ring
    convert h1.sub h2 using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht hG_deriv
    (Real.continuous_mul_log.intervalIntegrable 0 t)
    ((hG_cont.continuousWithinAt (left_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT ht))
    ((hG_cont.continuousWithinAt (right_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT ht))
  dsimp only [G] at hftc
  simp only [zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_self, sub_zero] at hftc
  rw [hftc]
  ring

private lemma continuousOn_id_mul_log_sq (t : ℝ) :
    ContinuousOn (fun x : ℝ ↦ x * (Real.log x) ^ 2) (Set.Icc 0 t) := by
  have hcont : Continuous (fun x : ℝ ↦ 4 * (Real.sqrt x * Real.log (Real.sqrt x)) ^ 2) :=
    continuous_const.mul ((Real.continuous_mul_log.comp Real.continuous_sqrt).pow 2)
  refine hcont.continuousOn.congr fun x hx ↦ ?_
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp
  · have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    calc x * (Real.log x) ^ 2
        = (Real.sqrt x * Real.sqrt x) * (Real.log (Real.sqrt x * Real.sqrt x)) ^ 2 := by rw [hsq]
      _ = (Real.sqrt x * Real.sqrt x) * (Real.log (Real.sqrt x) + Real.log (Real.sqrt x)) ^ 2 := by
          rw [Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne']
      _ = 4 * (Real.sqrt x * Real.log (Real.sqrt x)) ^ 2 := by ring

private lemma integral_id_mul_log_sq {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..t, x * (Real.log x) ^ 2 =
      (t ^ 2 / 2) * (Real.log t) ^ 2 - (t ^ 2 / 2) * Real.log t + t ^ 2 / 4 := by
  let G : ℝ → ℝ := fun x ↦
    (1 / 2) * (x * Real.log x) ^ 2 - (x / 2) * (x * Real.log x) + x ^ 2 / 4
  have hG_cont : ContinuousOn G (Set.Icc 0 t) :=
    (((continuous_const.mul (Real.continuous_mul_log.pow 2)).sub
      ((continuous_id.div_const 2).mul Real.continuous_mul_log)).add
      ((continuous_id.pow 2).div_const 4)).continuousOn
  have hG_deriv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt G (x * (Real.log x) ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hmul_log : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x := by
      have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
      change HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x at h
      convert h using 1
      field_simp [hx0]
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2) * (y * Real.log y) ^ 2)
        ((1 / 2) * (2 * (x * Real.log x) ^ 1 * (Real.log x + 1))) x :=
      (hmul_log.pow 2).const_mul (1 / 2)
    have h2 : HasDerivAt (fun y : ℝ ↦ (y / 2) * (y * Real.log y))
        ((1 / 2) * (x * Real.log x) + (x / 2) * (Real.log x + 1)) x :=
      ((hasDerivAt_id x).div_const 2).mul hmul_log
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 4) (2 * x / 4) x := by
      convert (hasDerivAt_pow 2 x).div_const 4 using 1
      ring
    convert (h1.sub h2).add h3 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * (Real.log x) ^ 2) volume 0 t :=
    (continuousOn_id_mul_log_sq t).intervalIntegrable_of_Icc ht.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht hG_deriv hint
    ((hG_cont.continuousWithinAt (left_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT ht))
    ((hG_cont.continuousWithinAt (right_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT ht))
  dsimp only [G] at hftc
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, sub_self, add_zero, sub_zero] at hftc
  rw [hftc]
  ring

/-- Cumulative distribution function $F(t) = t^2$ of `linearUnitPdf` for $0 \le t \le 1$
(`main.tex` line 167). -/
theorem pastCdf_linearUnitPdf {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pastCdf linearUnitPdf t = t ^ 2 := by
  rw [pastCdf_def, intervalIntegral.integral_of_le ht0, integral_Ioc_eq_integral_Ioo]
  have hcongr : Set.EqOn linearUnitPdf (fun x ↦ 2 * x) (Set.Ioo 0 t) := fun x hx ↦ by
    have hmem : x ∈ Set.Ioo 0 1 := ⟨hx.1, hx.2.trans_le ht1⟩
    simp only [linearUnitPdf_def, hmem, ↓reduceIte]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht0]
  have hderiv : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    intro x _
    convert hasDerivAt_pow 2 x using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  ring

/-- Past entropy $H({}_t X) = \frac{1}{2} + \log(t / 2)$ for `linearUnitPdf` and $t \in (0, 1)$
(`main.tex` line 169). -/
theorem pastEntropy_linearUnitPdf {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    pastEntropy linearUnitPdf t = 1 / 2 + Real.log (t / 2) := by
  have hF : pastCdf linearUnitPdf t = t ^ 2 := pastCdf_linearUnitPdf ht0.le ht1.le
  set c : ℝ := Real.log (2 / t ^ 2)
  have hcongr : Set.EqOn
      (fun x ↦ (linearUnitPdf x / t ^ 2) * Real.log (linearUnitPdf x / t ^ 2))
      (fun x ↦ (2 / t ^ 2) * (x * Real.log x + c * x))
      (Set.Ioo 0 t) := by
    intro x hx
    dsimp only
    have hmem : x ∈ Set.Ioo 0 1 := ⟨hx.1, hx.2.trans ht1⟩
    simp only [linearUnitPdf_def, hmem, ↓reduceIte]
    have hdiv : 2 * x / t ^ 2 = (2 / t ^ 2) * x := by ring
    rw [hdiv, Real.log_mul (by positivity) hx.1.ne']
    dsimp only [c]
    ring
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ x * Real.log x) volume 0 t :=
    Real.continuous_mul_log.intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ c * x) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hint_id : ∫ x in (0 : ℝ)..t, x = t ^ 2 / 2 := by
    have hderiv : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      intro x _
      convert (hasDerivAt_pow 2 x).div_const 2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
    ring
  rw [pastEntropy_def, hF, intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht0.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    integral_id_mul_log ht0, hint_id]
  have hc_eq : c = Real.log 2 - 2 * Real.log t := by
    dsimp only [c]
    rw [Real.log_div two_ne_zero (pow_ne_zero 2 ht0.ne'), Real.log_pow]
    push_cast
    ring
  rw [hc_eq, Real.log_div ht0.ne' two_ne_zero]
  field_simp [ht0.ne']
  ring

/-- Past varentropy $V({}_t X) = \frac{1}{4}$ for `linearUnitPdf` and $t \in (0, 1)$. -/
theorem pastVarentropy_linearUnitPdf {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    pastVarentropy linearUnitPdf t = 1 / 4 := by
  have hF : pastCdf linearUnitPdf t = t ^ 2 := pastCdf_linearUnitPdf ht0.le ht1.le
  set c : ℝ := Real.log (2 / t ^ 2)
  have hcongr : Set.EqOn
      (fun x ↦ (linearUnitPdf x / t ^ 2) * (Real.log (linearUnitPdf x / t ^ 2)) ^ 2)
      (fun x ↦ (2 / t ^ 2) * ((x * (Real.log x) ^ 2 + 2 * c * (x * Real.log x)) + c ^ 2 * x))
      (Set.Ioo 0 t) := by
    intro x hx
    dsimp only
    have hmem : x ∈ Set.Ioo 0 1 := ⟨hx.1, hx.2.trans ht1⟩
    simp only [linearUnitPdf_def, hmem, ↓reduceIte]
    have hdiv : 2 * x / t ^ 2 = (2 / t ^ 2) * x := by ring
    rw [hdiv, Real.log_mul (by positivity) hx.1.ne']
    dsimp only [c]
    ring
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ x * (Real.log x) ^ 2) volume 0 t :=
    (continuousOn_id_mul_log_sq t).intervalIntegrable_of_Icc ht0.le
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ 2 * c * (x * Real.log x)) volume 0 t :=
    (Real.continuous_mul_log.intervalIntegrable 0 t).const_mul (2 * c)
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ c ^ 2 * x) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hint_id : ∫ x in (0 : ℝ)..t, x = t ^ 2 / 2 := by
    have hderiv : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      intro x _
      convert (hasDerivAt_pow 2 x).div_const 2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
    ring
  rw [pastVarentropy_def, pastEntropy_linearUnitPdf ht0 ht1, hF,
    intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht0.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id_mul_log_sq ht0, integral_id_mul_log ht0, hint_id]
  have hc_eq : c = Real.log 2 - 2 * Real.log t := by
    dsimp only [c]
    rw [Real.log_div two_ne_zero (pow_ne_zero 2 ht0.ne'), Real.log_pow]
    push_cast
    ring
  rw [hc_eq, Real.log_div ht0.ne' two_ne_zero]
  field_simp [ht0.ne']
  ring

/-- Unsimplified logarithmic identity for the past varentropy of `linearUnitPdf` on $t \in (0, 1)$,
matching `main.tex` line 170. -/
theorem pastVarentropy_linearUnitPdf_paper_form {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    pastVarentropy linearUnitPdf t =
      1 / 4 + 4 * Real.log 2 * Real.log t + (Real.log (t ^ 2)) ^ 2 -
        2 * Real.log (2 * t) * Real.log (t ^ 2) := by
  rw [pastVarentropy_linearUnitPdf ht0 ht1, Real.log_pow, Real.log_mul two_ne_zero ht0.ne']
  push_cast
  ring

end LinearUnitExample

end Papers.arxiv_2008_07423
