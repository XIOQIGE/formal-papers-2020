module

public import PaperLib.InformationTheory.Entropy.DifferentialVarentropy
public import Papers.arxiv_2008_07423.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Past Varentropy Bounds and Proportional Reversed Hazard Rate Model

Formalization of Section 3 (Theorems 3 and 4) and Section 4 of F. Buono and M. Longobardi,
*Varentropy of past lifetimes* (`arXiv:2008.07423v1`, CC0 1.0, `main.tex`), proved under standard
Lean axioms:

- **Section 3, Theorem 3 (`main.tex` L378–410)**: The Cacoullos–Papathanasiou weight
  `cacoullosWeight` (Eq. (3.1)), the variance inequality
  `cacoullos_papathanasiou_inactivity_bound` (Eq. (3.2)), the logarithmic-derivative identity
  `cacoullosWeight_mul_log_deriv_inactivityPdf` (`main.tex` L403), and the lower bound
  `pastVarentropy_ge_varInactivityTime_mul_sq_expectation_deriv` on past varentropy in terms of
  the variance inactivity time $(\sigma^2(t))^*$ and $\mathbb{E}[\omega_{(t)}'(X_{(t)})]^2$.
- **Section 3, Theorem 4 (`main.tex` L412–421)**: The upper bound
  `pastVarentropy_le_one_of_isLogConcaveDensity` showing $V({}_t X) \le 1$ for any nonnegative
  random variable with a log-concave probability density, deduced via truncation
  (`InformationTheory.isLogConcaveDensity_trunc_Ioo`) and the Fradelizi–Madiman–Wang theorem
  (`InformationTheory.shannonDiffVarentropy_le_one_of_isLogConcaveDensity`).
- **Section 4 (`main.tex` L423–451)**: The proportional reversed hazard rate (PRHR) model
  `prhrCdf`, `prhrPdf`, and `prhrGamma`, together with `pastCdf_prhrPdf` (Eq. (4.1)),
  `revHazardRate_prhrPdf`, `cumRevHazardRate_prhrPdf`, `parallelSystem_measure_eq_prhrCdf`,
  `pastEntropy_prhrPdf_eq_change_of_variables`, and
  `pastVarentropy_prhrPdf_eq_change_of_variables`.

## Formalization notes

In Section 3, Theorem 3, Eq. (3.1) (`main.tex` L386), the integrand prints `m^*(z)` instead of
`m^*(t)`; `cacoullosWeight` uses `m^*(t)` matching `main.tex` L396 and L403 (see `README.md`
`## Formalization Notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2008_07423

private lemma ae_Ioo_of_uIoc {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂volume.restrict (Set.uIoc 0 t), x ∈ Set.Ioo 0 t := by
  rw [Set.uIoc_of_le ht.le]
  have hnet : volume.restrict (Set.Ioc (0 : ℝ) t) {t} = 0 := by simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    compl_mem_ae_iff.mpr hnet] with x hx hxt
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hxt⟩

private lemma ae_imp_Ioo_of_uIoc {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 t → x ∈ Set.Ioo 0 t := by
  rw [Set.uIoc_of_le ht.le]
  have hnet : ∀ᵐ x ∂volume, x ≠ t := ae_iff.mpr (by simp)
  filter_upwards [hnet] with x hxt hx
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hxt⟩

/-! ### 1. Section 3, Theorem 3: Cacoullos–Papathanasiou Lower Bound -/

section CacoullosPapathanasiou

@[expose] section CacoullosDefinitions

/-- The Cacoullos–Papathanasiou weight function $\omega_{(t)}(x)$ associated with the inactivity
time $X_{(t)}$, defined by
$(\sigma^2(t))^* \omega_{(t)}(x) f_{(t)}(x) = \int_0^x (m^*(t) - z) f_{(t)}(z)\,\mathrm{d}z$
(`main.tex` Eq. (3.1) and L396). -/
noncomputable def cacoullosWeight (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (∫ z in (0 : ℝ)..x, (meanInactivityTime f t - z) * inactivityPdf f t z) /
    (varInactivityTime f t * inactivityPdf f t x)

/-- Definitional expansion of `cacoullosWeight`. -/
theorem cacoullosWeight_def (f : ℝ → ℝ) (t x : ℝ) :
    cacoullosWeight f t x =
      (∫ z in (0 : ℝ)..x, (meanInactivityTime f t - z) * inactivityPdf f t z) /
        (varInactivityTime f t * inactivityPdf f t x) := rfl

/-- Evaluation lemma for `cacoullosWeight`. -/
@[simp, grind =]
theorem cacoullosWeight_apply (f : ℝ → ℝ) (t x : ℝ) :
    cacoullosWeight f t x =
      (∫ z in (0 : ℝ)..x, (meanInactivityTime f t - z) * inactivityPdf f t z) /
        (varInactivityTime f t * inactivityPdf f t x) := rfl

end CacoullosDefinitions

private lemma continuousOn_inactivityPdf {f : ℝ → ℝ} {t : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 t)) :
    ContinuousOn (inactivityPdf f t) (Set.Icc 0 t) := by
  have hsub : ContinuousOn (fun x : ℝ ↦ t - x) (Set.Icc 0 t) :=
    (continuous_const.sub continuous_id).continuousOn
  have hmaps : MapsTo (fun x : ℝ ↦ t - x) (Set.Icc 0 t) (Set.Icc 0 t) := fun x hx ↦
    ⟨sub_nonneg.mpr hx.2, sub_le_self t hx.1⟩
  exact (hf_cont.comp hsub hmaps).div_const (pastCdf f t)

private lemma inactivityPdf_pos_of_mem_Icc {f : ℝ → ℝ} {t x : ℝ}
    (hF : 0 < pastCdf f t) (hf_pos : ∀ u ∈ Set.Icc 0 t, 0 < f u) (hx : x ∈ Set.Icc 0 t) :
    0 < inactivityPdf f t x :=
  div_pos (hf_pos (t - x) ⟨sub_nonneg.mpr hx.2, sub_le_self t hx.1⟩) hF

private lemma integral_inactivityPdf_eq_one {f : ℝ → ℝ} {t : ℝ}
    (hF : 0 < pastCdf f t) :
    ∫ x in (0 : ℝ)..t, inactivityPdf f t x = 1 := by
  have h := intervalIntegral.integral_comp_sub_left f t (a := 0) (b := t)
  simp only [sub_self, sub_zero] at h
  simp_rw [inactivityPdf_def]
  rw [intervalIntegral.integral_div, h, ← pastCdf_def, div_self hF.ne']

private lemma integral_mul_inactivityPdf_eq_meanInactivityTime {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hF : 0 < pastCdf f t) (hf_int : IntervalIntegrable f volume 0 t) :
    ∫ x in (0 : ℝ)..t, x * inactivityPdf f t x = meanInactivityTime f t := by
  have _ := hF
  have h := intervalIntegral.integral_comp_sub_left (fun y ↦ (t - y) * f y) t (a := 0) (b := t)
  have hsub : (fun x ↦ (t - (t - x)) * f (t - x)) = fun x ↦ x * f (t - x) := by
    ext x; ring
  rw [hsub] at h
  simp only [sub_self, sub_zero] at h
  have hrew : (fun x ↦ x * inactivityPdf f t x) = fun x ↦ (x * f (t - x)) / pastCdf f t := by
    ext x; rw [inactivityPdf_def]; ring
  rw [hrew, intervalIntegral.integral_div, h,
    ← meanInactivityTime_eq_inactivity_expectation ht hf_int]

private lemma hasDerivAt_cacoullosNum {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf_cont : ContinuousOn f (Set.Icc 0 t)) {x : ℝ} (hx : x ∈ Set.Ioo 0 t) :
    HasDerivAt
      (fun u ↦ ∫ z in (0 : ℝ)..u, (meanInactivityTime f t - z) * inactivityPdf f t z)
      ((meanInactivityTime f t - x) * inactivityPdf f t x) x := by
  have hg_cont : ContinuousOn
      (fun z ↦ (meanInactivityTime f t - z) * inactivityPdf f t z) (Set.Icc 0 t) :=
    ((continuous_const.sub continuous_id).continuousOn).mul (continuousOn_inactivityPdf hf_cont)
  have hg_int : IntervalIntegrable
      (fun z ↦ (meanInactivityTime f t - z) * inactivityPdf f t z) volume 0 t :=
    hg_cont.intervalIntegrable_of_Icc ht.le
  exact intervalIntegral.integral_hasDerivAt_right
    (hg_int.mono_set (by
      rw [Set.uIcc_of_le ht.le, Set.uIcc_of_le hx.1.le]
      exact Set.Icc_subset_Icc_right hx.2.le))
    ((hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hg_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- **Cacoullos–Papathanasiou variance inequality** for the inactivity time $X_{(t)}$
(`main.tex` Eq. (3.2)): for any function $g$ continuous on $[0, t]$ and differentiable on
$(0, t)$ with integrable derivative $g'$,
$(\sigma^2(t))^* \left[\mathbb{E}(\omega_{(t)}(X_{(t)}) g'(X_{(t)}))\right]^2
  \le \mathrm{Var}(g(X_{(t)}))$. -/
theorem cacoullos_papathanasiou_inactivity_bound {f g g' : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hF : 0 < pastCdf f t) (hσ : 0 < varInactivityTime f t)
    (hf_cont : ContinuousOn f (Set.Icc 0 t)) (hf_pos : ∀ x ∈ Set.Icc 0 t, 0 < f x)
    (hg_cont : ContinuousOn g (Set.Icc 0 t))
    (hg_deriv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' volume 0 t) :
    varInactivityTime f t *
        (∫ x in (0 : ℝ)..t, cacoullosWeight f t x * g' x * inactivityPdf f t x) ^ 2 ≤
      ∫ x in (0 : ℝ)..t,
        (g x - ∫ u in (0 : ℝ)..t, g u * inactivityPdf f t u) ^ 2 * inactivityPdf f t x := by
  set m : ℝ := meanInactivityTime f t
  set σ2 : ℝ := varInactivityTime f t
  set μg : ℝ := ∫ u in (0 : ℝ)..t, g u * inactivityPdf f t u
  have hf_int : IntervalIntegrable f volume 0 t := hf_cont.intervalIntegrable_of_Icc ht.le
  have hfp_cont : ContinuousOn (inactivityPdf f t) (Set.Icc 0 t) :=
    continuousOn_inactivityPdf hf_cont
  have hfp_int : IntervalIntegrable (inactivityPdf f t) volume 0 t :=
    hfp_cont.intervalIntegrable_of_Icc ht.le
  have hxfp_int : IntervalIntegrable (fun z ↦ z * inactivityPdf f t z) volume 0 t :=
    hfp_int.continuousOn_mul continuous_id.continuousOn
  let W : ℝ → ℝ := fun x ↦ ∫ z in (0 : ℝ)..x, (m - z) * inactivityPdf f t z
  have hW_cont : ContinuousOn W (Set.Icc 0 t) := by
    have hmz : ContinuousOn (fun z : ℝ ↦ m - z) (Set.Icc 0 t) :=
      (continuous_const.sub continuous_id).continuousOn
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le ht.le]; exact (hmz.mul hfp_cont).integrableOn_Icc)
    rwa [Set.uIcc_of_le ht.le] at h1
  have hW0 : W 0 = 0 := by simp [W]
  have hWt : W t = 0 := by
    have hexp : (fun z ↦ (m - z) * inactivityPdf f t z) =
        fun z ↦ m * inactivityPdf f t z - z * inactivityPdf f t z := funext fun z ↦ by ring
    dsimp only [W]
    rw [hexp, intervalIntegral.integral_sub (hfp_int.const_mul m) hxfp_int,
      intervalIntegral.integral_const_mul, integral_inactivityPdf_eq_one hF,
      integral_mul_inactivityPdf_eq_meanInactivityTime ht.le hF hf_int]
    dsimp only [m]
    ring
  let P : ℝ → ℝ := fun x ↦ W x * (g x - μg)
  have hP_cont : ContinuousOn P (Set.Icc 0 t) := hW_cont.mul (hg_cont.sub continuousOn_const)
  have hP0 : P 0 = 0 := by simp [P, hW0]
  have hPt : P t = 0 := by simp [P, hWt]
  have hP_deriv : ∀ x ∈ Set.Ioo 0 t,
      HasDerivAt P ((m - x) * inactivityPdf f t x * (g x - μg) + W x * g' x) x := by
    intro x hx
    exact (hasDerivAt_cacoullosNum ht hf_cont hx).mul ((hg_deriv x hx).sub_const μg)
  have hterm1_int : IntervalIntegrable
      (fun x ↦ (m - x) * inactivityPdf f t x * (g x - μg)) volume 0 t :=
    ((((continuous_const.sub continuous_id).continuousOn).mul hfp_cont).mul
      (hg_cont.sub continuousOn_const)).intervalIntegrable_of_Icc ht.le
  have hterm2_int : IntervalIntegrable (fun x ↦ W x * g' x) volume 0 t :=
    hg'_int.continuousOn_mul (by rwa [Set.uIcc_of_le ht.le])
  have hibp_sum : ∫ x in (0 : ℝ)..t,
      ((m - x) * inactivityPdf f t x * (g x - μg) + W x * g' x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hP_cont hP_deriv
      (hterm1_int.add hterm2_int), hPt, hP0, sub_zero]
  set I : ℝ := ∫ x in (0 : ℝ)..t, (x - m) * (g x - μg) * inactivityPdf f t x
  have hW_mul_g' : ∫ x in (0 : ℝ)..t, W x * g' x = I := by
    have hsplit := intervalIntegral.integral_add hterm1_int hterm2_int
    rw [hibp_sum] at hsplit
    have hneg : ∫ x in (0 : ℝ)..t, (m - x) * inactivityPdf f t x * (g x - μg) = -I := by
      have heq : (fun x ↦ (m - x) * inactivityPdf f t x * (g x - μg)) =
          fun x ↦ -((x - m) * (g x - μg) * inactivityPdf f t x) := funext fun x ↦ by ring
      rw [heq, intervalIntegral.integral_neg]
    linarith
  have hwt_eq : ∫ x in (0 : ℝ)..t, cacoullosWeight f t x * g' x * inactivityPdf f t x =
      (1 / σ2) * I := by
    have hcongr : Set.EqOn
        (fun x ↦ cacoullosWeight f t x * g' x * inactivityPdf f t x)
        (fun x ↦ (1 / σ2) * (W x * g' x)) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.le]
      intro x hx
      have hfp_x : inactivityPdf f t x ≠ 0 :=
        (inactivityPdf_pos_of_mem_Icc hF hf_pos hx).ne'
      dsimp only [cacoullosWeight, W, σ2, m]
      field_simp [hσ.ne', hfp_x]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hW_mul_g']
  set Vg : ℝ := ∫ x in (0 : ℝ)..t, (g x - μg) ^ 2 * inactivityPdf f t x
  set lam : ℝ := -I / σ2
  have hquad_nonneg : 0 ≤ ∫ x in (0 : ℝ)..t,
      (lam * (x - m) + (g x - μg)) ^ 2 * inactivityPdf f t x := by
    refine intervalIntegral.integral_nonneg ht.le fun x hx ↦ ?_
    exact mul_nonneg (sq_nonneg _) (inactivityPdf_pos_of_mem_Icc hF hf_pos hx).le
  have hq1_int : IntervalIntegrable
      (fun x ↦ (x - m) ^ 2 * inactivityPdf f t x) volume 0 t :=
    ((((continuous_id.sub continuous_const).pow 2).continuousOn).mul
      hfp_cont).intervalIntegrable_of_Icc ht.le
  have hq2_int : IntervalIntegrable
      (fun x ↦ (x - m) * (g x - μg) * inactivityPdf f t x) volume 0 t :=
    ((((continuous_id.sub continuous_const).continuousOn).mul
      (hg_cont.sub continuousOn_const)).mul hfp_cont).intervalIntegrable_of_Icc ht.le
  have hq3_int : IntervalIntegrable
      (fun x ↦ (g x - μg) ^ 2 * inactivityPdf f t x) volume 0 t :=
    (((hg_cont.sub continuousOn_const).pow 2).mul hfp_cont).intervalIntegrable_of_Icc ht.le
  have hhexp : (fun x ↦ (lam * (x - m) + (g x - μg)) ^ 2 * inactivityPdf f t x) =
      fun x ↦ (lam ^ 2 * ((x - m) ^ 2 * inactivityPdf f t x) +
        (2 * lam) * ((x - m) * (g x - μg) * inactivityPdf f t x)) +
        (g x - μg) ^ 2 * inactivityPdf f t x := funext fun x ↦ by ring
  rw [hhexp,
    intervalIntegral.integral_add ((hq1_int.const_mul _).add (hq2_int.const_mul _)) hq3_int,
    intervalIntegral.integral_add (hq1_int.const_mul _) (hq2_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← varInactivityTime_eq_inactivity_variance ht.le hF hf_int] at hquad_nonneg
  change 0 ≤ lam ^ 2 * σ2 + 2 * lam * I + Vg at hquad_nonneg
  dsimp only [lam] at hquad_nonneg
  have hI_sq : I ^ 2 ≤ σ2 * Vg := by
    have hmul : 0 ≤ σ2 * ((-I / σ2) ^ 2 * σ2 + 2 * (-I / σ2) * I + Vg) :=
      mul_nonneg hσ.le hquad_nonneg
    have hsimp : σ2 * ((-I / σ2) ^ 2 * σ2 + 2 * (-I / σ2) * I + Vg) = σ2 * Vg - I ^ 2 := by
      field_simp [hσ.ne']
      ring
    linarith
  rw [hwt_eq]
  have hlhs : σ2 * ((1 / σ2) * I) ^ 2 = I ^ 2 / σ2 := by
    field_simp [hσ.ne']
  rw [hlhs, div_le_iff₀ hσ]
  linarith [mul_comm Vg σ2]

/-- Derivative identity for the Cacoullos–Papathanasiou weight (`main.tex` L403):
$\omega_{(t)}(x) \frac{f_{(t)}'(x)}{f_{(t)}(x)}
  = \frac{m^*(t) - x}{(\sigma^2(t))^*} - \omega_{(t)}'(x)$. -/
theorem cacoullosWeight_mul_log_deriv_inactivityPdf {f : ℝ → ℝ} {t x f' ω' : ℝ}
    (ht : 0 < t) (hσ : varInactivityTime f t ≠ 0)
    (hf_cont : ContinuousOn f (Set.Icc 0 t)) (hx : x ∈ Set.Ioo 0 t)
    (hf_pos : 0 < inactivityPdf f t x)
    (hf_deriv : HasDerivAt (inactivityPdf f t) f' x)
    (hω_deriv : HasDerivAt (cacoullosWeight f t) ω' x) :
    cacoullosWeight f t x * (f' / inactivityPdf f t x) =
      (meanInactivityTime f t - x) / varInactivityTime f t - ω' := by
  have hW_deriv := hasDerivAt_cacoullosNum ht hf_cont hx
  have hprod_deriv : HasDerivAt
      (fun u ↦ varInactivityTime f t * (cacoullosWeight f t u * inactivityPdf f t u))
      (varInactivityTime f t * (ω' * inactivityPdf f t x + cacoullosWeight f t x * f')) x :=
    (hω_deriv.mul hf_deriv).const_mul (varInactivityTime f t)
  have hev : (fun u ↦ varInactivityTime f t * (cacoullosWeight f t u * inactivityPdf f t u)) =ᶠ[𝓝 x]
      (fun u ↦ ∫ z in (0 : ℝ)..u, (meanInactivityTime f t - z) * inactivityPdf f t z) := by
    have hne : ∀ᶠ u in 𝓝 x, inactivityPdf f t u ≠ 0 :=
      hf_deriv.continuousAt.eventually_ne hf_pos.ne'
    filter_upwards [hne] with u hu
    rw [cacoullosWeight_def]
    field_simp [hσ, hu]
  have heq := (hprod_deriv.congr_of_eventuallyEq hev.symm).unique hW_deriv
  have hfp_ne : inactivityPdf f t x ≠ 0 := hf_pos.ne'
  field_simp [hσ, hfp_ne] at heq ⊢
  linarith

/-- **Theorem 3 (`main.tex` L378–388)**: Lower bound on past varentropy in terms of the variance
inactivity time $(\sigma^2(t))^*$ and the squared expectation of $\omega_{(t)}'(X_{(t)})$:
$V({}_t X) \ge (\sigma^2(t))^* \left[\mathbb{E}(\omega_{(t)}'(X_{(t)}))\right]^2$. -/
theorem pastVarentropy_ge_varInactivityTime_mul_sq_expectation_deriv
    {f f' ω' : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hF : 0 < pastCdf f t) (hσ : 0 < varInactivityTime f t)
    (hf_cont : ContinuousOn f (Set.Icc 0 t)) (hf_pos : ∀ x ∈ Set.Icc 0 t, 0 < f x)
    (hf_deriv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt (inactivityPdf f t) (f' x) x)
    (hf'_int : IntervalIntegrable f' volume 0 t)
    (hω_deriv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt (cacoullosWeight f t) (ω' x) x)
    (hω'_int : IntervalIntegrable ω' volume 0 t) :
    varInactivityTime f t * (∫ x in (0 : ℝ)..t, ω' x * inactivityPdf f t x) ^ 2 ≤
      pastVarentropy f t := by
  have hf_int : IntervalIntegrable f volume 0 t := hf_cont.intervalIntegrable_of_Icc ht.le
  have hfp_cont : ContinuousOn (inactivityPdf f t) (Set.Icc 0 t) :=
    continuousOn_inactivityPdf hf_cont
  have hfp_int : IntervalIntegrable (inactivityPdf f t) volume 0 t :=
    hfp_cont.intervalIntegrable_of_Icc ht.le
  have hxfp_int : IntervalIntegrable (fun x ↦ x * inactivityPdf f t x) volume 0 t :=
    hfp_int.continuousOn_mul continuous_id.continuousOn
  let g : ℝ → ℝ := fun x ↦ -Real.log (inactivityPdf f t x)
  let g' : ℝ → ℝ := fun x ↦ -f' x / inactivityPdf f t x
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (hfp_cont.log fun x hx ↦ (inactivityPdf_pos_of_mem_Icc hF hf_pos hx).ne').neg
  have hg_deriv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt g (g' x) x := by
    intro x hx
    have hpos_x : 0 < inactivityPdf f t x :=
      inactivityPdf_pos_of_mem_Icc hF hf_pos ⟨hx.1.le, hx.2.le⟩
    convert (hf_deriv x hx).log hpos_x.ne' |>.neg using 1
    dsimp only [g']
    ring
  have hg'_int : IntervalIntegrable g' volume 0 t := by
    have hinv_cont : ContinuousOn (fun x ↦ -(inactivityPdf f t x)⁻¹) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.le]
      exact (hfp_cont.inv₀ fun x hx ↦ (inactivityPdf_pos_of_mem_Icc hF hf_pos hx).ne').neg
    have hmul := hf'_int.continuousOn_mul hinv_cont
    refine hmul.congr fun x _ ↦ ?_
    dsimp only [g']
    ring
  have hbound := cacoullos_papathanasiou_inactivity_bound ht hF hσ hf_cont hf_pos
    hg_cont hg_deriv hg'_int
  have hmean_g : ∫ u in (0 : ℝ)..t, g u * inactivityPdf f t u = pastEntropy f t := by
    have heq : (fun u ↦ g u * inactivityPdf f t u) =
        fun u ↦ -(inactivityPdf f t u * Real.log (inactivityPdf f t u)) := funext fun u ↦ by
      dsimp only [g]; ring
    rw [heq, intervalIntegral.integral_neg, pastEntropy_eq_inactivityEntropy]
  have hvar_g : ∫ x in (0 : ℝ)..t,
      (g x - ∫ u in (0 : ℝ)..t, g u * inactivityPdf f t u) ^ 2 * inactivityPdf f t x =
      pastVarentropy f t := by
    rw [hmean_g]
    set h : ℝ := pastEntropy f t
    have h1_int : IntervalIntegrable
        (fun x ↦ inactivityPdf f t x * (Real.log (inactivityPdf f t x)) ^ 2) volume 0 t :=
      (hfp_cont.mul ((hfp_cont.log fun x hx ↦
        (inactivityPdf_pos_of_mem_Icc hF hf_pos hx).ne').pow 2)).intervalIntegrable_of_Icc ht.le
    have h2_int : IntervalIntegrable
        (fun x ↦ inactivityPdf f t x * Real.log (inactivityPdf f t x)) volume 0 t :=
      (hfp_cont.mul (hfp_cont.log fun x hx ↦
        (inactivityPdf_pos_of_mem_Icc hF hf_pos hx).ne')).intervalIntegrable_of_Icc ht.le
    have hexp : (fun x ↦ (g x - h) ^ 2 * inactivityPdf f t x) =
        fun x ↦ (inactivityPdf f t x * (Real.log (inactivityPdf f t x)) ^ 2 +
          (2 * h) * (inactivityPdf f t x * Real.log (inactivityPdf f t x))) +
          h ^ 2 * inactivityPdf f t x := funext fun x ↦ by
      dsimp only [g]; ring
    rw [hexp, intervalIntegral.integral_add ((h1_int.add (h2_int.const_mul _)))
        (hfp_int.const_mul _),
      intervalIntegral.integral_add h1_int (h2_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_inactivityPdf_eq_one hF]
    have hlog1 : ∫ x in (0 : ℝ)..t, inactivityPdf f t x * Real.log (inactivityPdf f t x) = -h := by
      dsimp only [h]; rw [← pastEntropy_eq_inactivityEntropy, neg_neg]
    rw [hlog1]
    dsimp only [h]
    rw [← pastVarentropy_eq_inactivityVarentropy, ← pastEntropy_eq_inactivityEntropy]
    ring
  have hlhs_eq : ∫ x in (0 : ℝ)..t, cacoullosWeight f t x * g' x * inactivityPdf f t x =
      ∫ x in (0 : ℝ)..t, ω' x * inactivityPdf f t x := by
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 t →
        cacoullosWeight f t x * g' x * inactivityPdf f t x =
          ω' x * inactivityPdf f t x -
            (1 / varInactivityTime f t) * ((meanInactivityTime f t - x) * inactivityPdf f t x) := by
      filter_upwards [ae_imp_Ioo_of_uIoc ht] with x hx_imp hmem
      have hx_ioo : x ∈ Set.Ioo 0 t := hx_imp hmem
      have hid := cacoullosWeight_mul_log_deriv_inactivityPdf ht hσ.ne' hf_cont hx_ioo
        (inactivityPdf_pos_of_mem_Icc hF hf_pos ⟨hx_ioo.1.le, hx_ioo.2.le⟩)
        (hf_deriv x hx_ioo) (hω_deriv x hx_ioo)
      have hg'_rew : cacoullosWeight f t x * g' x =
          -(cacoullosWeight f t x * (f' x / inactivityPdf f t x)) := by
        dsimp only [g']; ring
      rw [hg'_rew, hid]
      field_simp [hσ.ne']
      ring
    have hω_prod_int : IntervalIntegrable (fun x ↦ ω' x * inactivityPdf f t x) volume 0 t :=
      (hω'_int.continuousOn_mul (by rwa [Set.uIcc_of_le ht.le])).congr fun x _ ↦ mul_comm _ _
    have hdiff_int : IntervalIntegrable
        (fun x ↦ (1 / varInactivityTime f t) *
          ((meanInactivityTime f t - x) * inactivityPdf f t x)) volume 0 t :=
      ((((continuous_const.sub continuous_id).continuousOn).mul
        hfp_cont).intervalIntegrable_of_Icc ht.le).const_mul _
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_sub hω_prod_int hdiff_int,
      intervalIntegral.integral_const_mul]
    have hzero : ∫ x in (0 : ℝ)..t, (meanInactivityTime f t - x) * inactivityPdf f t x = 0 := by
      have hexp : (fun x ↦ (meanInactivityTime f t - x) * inactivityPdf f t x) =
          fun x ↦ meanInactivityTime f t * inactivityPdf f t x - x * inactivityPdf f t x :=
        funext fun x ↦ by ring
      rw [hexp, intervalIntegral.integral_sub (hfp_int.const_mul _) hxfp_int,
        intervalIntegral.integral_const_mul, integral_inactivityPdf_eq_one hF,
        integral_mul_inactivityPdf_eq_meanInactivityTime ht.le hF hf_int]
      ring
    rw [hzero, mul_zero, sub_zero]
  rw [hlhs_eq, hvar_g] at hbound
  exact hbound

end CacoullosPapathanasiou

/-! ### 2. Section 3, Theorem 4: Log-Concave Upper Bound -/

section LogConcaveBound

/-- **Theorem 4 (`main.tex` L412–421)**: If $X$ is a nonnegative random variable with a
log-concave probability density $f$, then its past varentropy satisfies $V({}_t X) \le 1$
for all $t > 0$ with $F(t) > 0$. -/
theorem pastVarentropy_le_one_of_isLogConcaveDensity {f : ℝ → ℝ} {t : ℝ}
    (hf : MeasureTheory.IsLogConcaveDensity f) (hf0 : ∀ x ≤ 0, f x = 0)
    (ht : 0 < t) (hF : 0 < pastCdf f t) :
    pastVarentropy f t ≤ 1 := by
  have _ := pastCdf_nonneg hf.isProbabilityDensity hf0 t
  have hm_eq : ∫ x in Set.Ioo 0 t, f x = pastCdf f t := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.le, pastCdf_def]
  have hm_pos : 0 < ∫ x in Set.Ioo 0 t, f x := hm_eq.symm ▸ hF
  let g : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioo 0 t then f x / ∫ u in Set.Ioo 0 t, f u else 0
  have hg : MeasureTheory.IsLogConcaveDensity g :=
    InformationTheory.isLogConcaveDensity_trunc_Ioo hf ht hm_pos
  have hg_simp : ∀ x : ℝ, g x = if x ∈ Set.Ioo 0 t then f x / pastCdf f t else 0 := fun x ↦ by
    simp only [g, hm_eq]
  have hent_eq : InformationTheory.shannonDiffEntropy g = pastEntropy f t := by
    rw [InformationTheory.shannonDiffEntropy_def, pastEntropy_def]
    congr 1
    have hind : (fun x : ℝ ↦ g x * Real.log (g x)) =
        (Set.Ioo 0 t).indicator (fun x ↦ (f x / pastCdf f t) * Real.log (f x / pastCdf f t)) := by
      ext x
      rw [hg_simp]
      by_cases hx : x ∈ Set.Ioo 0 t <;> simp [hx]
    rw [hind, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le ht.le]
  have hvar_eq : InformationTheory.shannonDiffVarentropy g = pastVarentropy f t := by
    rw [InformationTheory.shannonDiffVarentropy_def, pastVarentropy_def, hent_eq]
    congr 1
    have hind : (fun x : ℝ ↦ g x * (Real.log (g x)) ^ 2) =
        (Set.Ioo 0 t).indicator
          (fun x ↦ (f x / pastCdf f t) * (Real.log (f x / pastCdf f t)) ^ 2) := by
      ext x
      rw [hg_simp]
      by_cases hx : x ∈ Set.Ioo 0 t <;> simp [hx]
    rw [hind, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le ht.le]
  rw [← hvar_eq]
  exact InformationTheory.shannonDiffVarentropy_le_one_of_isLogConcaveDensity hg

end LogConcaveBound

/-! ### 3. Section 4: Proportional Reversed Hazard Rate (PRHR) Model -/

section PRHRModel

@[expose] section PRHRDefinitions

/-- Cumulative distribution function $F^{(a)}(t) = [F(t)]^a$ of the proportional reversed hazard
rate model with parameter $a > 0$ (`main.tex` Eq. (4.1)). -/
noncomputable def prhrCdf (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (pastCdf f t) ^ a

/-- Definitional expansion of `prhrCdf`. -/
theorem prhrCdf_def (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    prhrCdf a f t = (pastCdf f t) ^ a := rfl

/-- Evaluation lemma for `prhrCdf`. -/
@[simp, grind =]
theorem prhrCdf_apply (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    prhrCdf a f t = (pastCdf f t) ^ a := rfl

/-- Probability density function $f^{(a)}(t) = a [F(t)]^{a - 1} f(t)$ of the proportional reversed
hazard rate model with parameter $a > 0$ (`main.tex` Eq. (4.1)). -/
noncomputable def prhrPdf (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  a * (pastCdf f t) ^ (a - 1) * f t

/-- Definitional expansion of `prhrPdf`. -/
theorem prhrPdf_def (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    prhrPdf a f t = a * (pastCdf f t) ^ (a - 1) * f t := rfl

/-- Evaluation lemma for `prhrPdf`. -/
@[simp, grind =]
theorem prhrPdf_apply (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    prhrPdf a f t = a * (pastCdf f t) ^ (a - 1) * f t := rfl

/-- Transformed density integrand
$\gamma(y; a) = \log\left(a y^{1 - 1/a} f(F^{-1}(y^{1/a}))\right)$
in the change-of-variables formulas for the PRHR model (`main.tex` L447). -/
noncomputable def prhrGamma (a : ℝ) (f fInv : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.log (a * y ^ (1 - 1 / a) * f (fInv (y ^ (1 / a))))

/-- Definitional expansion of `prhrGamma`. -/
theorem prhrGamma_def (a : ℝ) (f fInv : ℝ → ℝ) (y : ℝ) :
    prhrGamma a f fInv y = Real.log (a * y ^ (1 - 1 / a) * f (fInv (y ^ (1 / a)))) := rfl

/-- Evaluation lemma for `prhrGamma`. -/
@[simp, grind =]
theorem prhrGamma_apply (a : ℝ) (f fInv : ℝ → ℝ) (y : ℝ) :
    prhrGamma a f fInv y = Real.log (a * y ^ (1 - 1 / a) * f (fInv (y ^ (1 / a)))) := rfl

end PRHRDefinitions

private lemma continuousOn_prhrCdf {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf_cont : ContinuousOn f (Set.Icc 0 t)) :
    ContinuousOn (prhrCdf a f) (Set.Icc 0 t) := by
  have hF_cont : ContinuousOn (pastCdf f) (Set.Icc 0 t) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le ht.le]; exact hf_cont.integrableOn_Icc)
    rwa [Set.uIcc_of_le ht.le] at h1
  exact (Real.continuous_rpow_const ha.le).comp_continuousOn hF_cont

private lemma hasDerivAt_prhrCdf {a : ℝ} {f : ℝ → ℝ} {t x : ℝ}
    (ht : 0 < t) (hf_cont : ContinuousOn f (Set.Icc 0 t))
    (hF_pos : ∀ u ∈ Set.Ioc 0 t, 0 < pastCdf f u) (hx : x ∈ Set.Ioo 0 t) :
    HasDerivAt (prhrCdf a f) (prhrPdf a f x) x := by
  have hf_int : IntervalIntegrable f volume 0 t := hf_cont.intervalIntegrable_of_Icc ht.le
  have hFx : 0 < pastCdf f x := hF_pos x ⟨hx.1, hx.2.le⟩
  have hF_deriv : HasDerivAt (pastCdf f) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hf_int.mono_set (by
        rw [Set.uIcc_of_le ht.le, Set.uIcc_of_le hx.1.le]
        exact Set.Icc_subset_Icc_right hx.2.le))
      ((hf_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hr := hF_deriv.rpow_const (p := a) (Or.inl hFx.ne')
  convert hr using 1
  · ext y
    rfl
  · rw [prhrPdf_def]
    ring

/-- Consistency of the PRHR density and cumulative distribution function (`main.tex` Eq. (4.1)):
$\int_0^t f^{(a)}(x)\,\mathrm{d}x = [F(t)]^a = F^{(a)}(t)$. -/
theorem pastCdf_prhrPdf {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf_cont : ContinuousOn f (Set.Icc 0 t))
    (hf_nn : ∀ x ∈ Set.Icc 0 t, 0 ≤ f x)
    (hF_pos : ∀ x ∈ Set.Ioc 0 t, 0 < pastCdf f x) :
    pastCdf (prhrPdf a f) t = prhrCdf a f t := by
  have hcont := continuousOn_prhrCdf ha ht hf_cont
  have hderiv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt (prhrCdf a f) (prhrPdf a f x) x :=
    fun x hx ↦ hasDerivAt_prhrCdf ht hf_cont hF_pos hx
  have hnn : ∀ x ∈ Set.Ioo 0 t, 0 ≤ prhrPdf a f x := by
    intro x hx
    rw [prhrPdf_def]
    exact mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (hF_pos x ⟨hx.1, hx.2.le⟩).le _))
      (hf_nn x ⟨hx.1.le, hx.2.le⟩)
  have hint : IntervalIntegrable (prhrPdf a f) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnn)
  rw [pastCdf_def, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hcont hderiv hint,
    prhrCdf_def, prhrCdf_def, pastCdf_zero, Real.zero_rpow ha.ne', sub_zero]

/-- Proportionality of the reversed hazard rate in the PRHR model (`main.tex` L434):
$q^{(a)}(t) = a \, q(t)$. -/
theorem revHazardRate_prhrPdf {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf_cont : ContinuousOn f (Set.Icc 0 t))
    (hf_nn : ∀ x ∈ Set.Icc 0 t, 0 ≤ f x)
    (hF_pos : ∀ x ∈ Set.Ioc 0 t, 0 < pastCdf f x) :
    revHazardRate (prhrPdf a f) t = a * revHazardRate f t := by
  have hFt : 0 < pastCdf f t := hF_pos t ⟨ht, le_rfl⟩
  rw [revHazardRate_def, pastCdf_prhrPdf ha ht hf_cont hf_nn hF_pos, prhrCdf_def,
    prhrPdf_def, revHazardRate_def, Real.rpow_sub_one hFt.ne']
  field_simp [hFt.ne', (Real.rpow_pos_of_pos hFt a).ne']

/-- Scaling of the cumulative reversed hazard rate in the PRHR model (`main.tex` L438):
$\Lambda^{(a)*}(t) = a \, \Lambda^*(t)$. -/
theorem cumRevHazardRate_prhrPdf {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf_cont : ContinuousOn f (Set.Icc 0 t))
    (hf_nn : ∀ x ∈ Set.Icc 0 t, 0 ≤ f x)
    (hF_pos : ∀ x ∈ Set.Ioc 0 t, 0 < pastCdf f x) :
    cumRevHazardRate (prhrPdf a f) t = a * cumRevHazardRate f t := by
  have hFt : 0 < pastCdf f t := hF_pos t ⟨ht, le_rfl⟩
  rw [cumRevHazardRate_def, pastCdf_prhrPdf ha ht hf_cont hf_nn hF_pos, prhrCdf_def,
    cumRevHazardRate_def, Real.log_rpow hFt]
  ring

/-- A parallel system of $n \ge 1$ i.i.d. components with lifetime density $f$ has system lifetime
$X^{(n)} = \max\{X_1, \dots, X_n\}$ following the PRHR model with parameter $a = n$
(`main.tex` L440): $\mathbb{P}(\max_{1 \le i \le n} X_i \le t) = [F(t)]^n$. -/
theorem parallelSystem_measure_eq_prhrCdf {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : InformationTheory.IsProbabilityDensity f) (hf0 : ∀ x ≤ 0, f x = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ lifetimeMeasure f).real {ω | ∀ i, ω i ≤ t} =
      prhrCdf (n : ℝ) f t := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : IsProbabilityMeasure (lifetimeMeasure f) := isProbabilityMeasure_lifetimeMeasure hf
  have hset : {ω : Fin n → ℝ | ∀ i, ω i ≤ t} = Set.univ.pi fun _ : Fin n ↦ Set.Iic t := by
    ext ω; simp [Set.pi]
  rw [hset, Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
    ENNReal.toReal_pow, ← Measure.real, ← ProbabilityTheory.cdf_eq_real,
    cdf_lifetimeMeasure_eq_pastCdf hf hf0 ht, prhrCdf_def, Real.rpow_natCast]

private lemma prhrGamma_comp_prhrCdf {a : ℝ} (ha : 0 < a) {f fInv : ℝ → ℝ} {t x : ℝ}
    (hF_pos : ∀ u ∈ Set.Ioc 0 t, 0 < pastCdf f u)
    (hfInv : ∀ u ∈ Set.Ioo 0 t, fInv (pastCdf f u) = u) (hx : x ∈ Set.Ioo 0 t) :
    prhrGamma a f fInv (prhrCdf a f x) = Real.log (prhrPdf a f x) := by
  have hFx : 0 < pastCdf f x := hF_pos x ⟨hx.1, hx.2.le⟩
  have hrpow1 : ((pastCdf f x) ^ a) ^ (1 / a) = pastCdf f x := by
    rw [← Real.rpow_mul hFx.le, mul_one_div_cancel ha.ne', Real.rpow_one]
  have hrpow2 : ((pastCdf f x) ^ a) ^ (1 - 1 / a) = (pastCdf f x) ^ (a - 1) := by
    rw [← Real.rpow_mul hFx.le]
    congr 1
    field_simp [ha.ne']
  rw [prhrGamma_def, prhrCdf_def, hrpow1, hrpow2, hfInv x hx, prhrPdf_def]

/-- Change-of-variables formula for the past entropy in the PRHR model (`main.tex` L445):
$H({}_t X^{(a)}) = -a \Lambda^*(t)
  - \frac{1}{[F(t)]^a} \int_0^{[F(t)]^a} \gamma(y; a)\,\mathrm{d}y$. -/
theorem pastEntropy_prhrPdf_eq_change_of_variables {a : ℝ} (ha : 0 < a)
    {f fInv : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf_cont : ContinuousOn f (Set.Icc 0 t))
    (hf_nn : ∀ x ∈ Set.Icc 0 t, 0 ≤ f x)
    (hF_pos : ∀ x ∈ Set.Ioc 0 t, 0 < pastCdf f x)
    (hfInv : ∀ x ∈ Set.Ioo 0 t, fInv (pastCdf f x) = x)
    (hγ1 : IntervalIntegrable (prhrGamma a f fInv) volume 0 ((pastCdf f t) ^ a)) :
    pastEntropy (prhrPdf a f) t =
      -a * cumRevHazardRate f t -
        (∫ y in (0 : ℝ)..(pastCdf f t) ^ a, prhrGamma a f fInv y) / (pastCdf f t) ^ a := by
  have hFt : 0 < pastCdf f t := hF_pos t ⟨ht, le_rfl⟩
  have hφ_cont : ContinuousOn (prhrCdf a f) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht.le]; exact continuousOn_prhrCdf ha ht hf_cont
  have hφ_deriv : ∀ x ∈ Set.Ioo (min 0 t) (max 0 t),
      HasDerivAt (prhrCdf a f) (prhrPdf a f x) x := by
    rw [min_eq_left ht.le, max_eq_right ht.le]
    exact fun x hx ↦ hasDerivAt_prhrCdf ht hf_cont hF_pos hx
  have hφ'_nn : ∀ x ∈ Set.Ioo (min 0 t) (max 0 t), 0 ≤ prhrPdf a f x := by
    rw [min_eq_left ht.le, max_eq_right ht.le]
    intro x hx
    rw [prhrPdf_def]
    exact mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (hF_pos x ⟨hx.1, hx.2.le⟩).le _))
      (hf_nn x ⟨hx.1.le, hx.2.le⟩)
  have hφ0 : prhrCdf a f 0 = 0 := by
    rw [prhrCdf_def, pastCdf_zero, Real.zero_rpow ha.ne']
  have hφt : prhrCdf a f t = (pastCdf f t) ^ a := rfl
  have hγ1' : IntervalIntegrable (prhrGamma a f fInv) volume (prhrCdf a f 0) (prhrCdf a f t) := by
    rw [hφ0, hφt]; exact hγ1
  have hcomp_int : IntervalIntegrable
      (fun x ↦ prhrPdf a f x * Real.log (prhrPdf a f x)) volume 0 t := by
    have h0 := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      hφ_cont hφ_deriv hφ'_nn).mpr hγ1'
    refine h0.congr_ae ?_
    filter_upwards [ae_Ioo_of_uIoc ht] with x hx_ioo
    dsimp only [Function.comp_apply]
    rw [prhrGamma_comp_prhrCdf ha hF_pos hfInv hx_ioo, mul_comm]
  have hsubst : ∫ x in (0 : ℝ)..t, prhrPdf a f x * Real.log (prhrPdf a f x) =
      ∫ y in (0 : ℝ)..(pastCdf f t) ^ a, prhrGamma a f fInv y := by
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := prhrGamma a f fInv) hφ_cont hφ_deriv hφ'_nn
    rw [hφ0, hφt] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo_of_uIoc ht] with x hx_imp hmem
    dsimp only [Function.comp_apply]
    rw [prhrGamma_comp_prhrCdf ha hF_pos hfInv (hx_imp hmem), mul_comm]
  have hfa_int : IntervalIntegrable (prhrPdf a f) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg
        (continuousOn_prhrCdf ha ht hf_cont)
        (fun x hx ↦ hasDerivAt_prhrCdf ht hf_cont hF_pos hx)
        (fun x hx ↦ by
          rw [prhrPdf_def]
          exact mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (hF_pos x ⟨hx.1, hx.2.le⟩).le _))
            (hf_nn x ⟨hx.1.le, hx.2.le⟩)))
  have hfa_nn : ∀ x ∈ Set.uIcc 0 t, 0 ≤ prhrPdf a f x := by
    rw [Set.uIcc_of_le ht.le]
    intro x hx
    rw [prhrPdf_def]
    exact mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (pastCdf_nonneg_of_Icc hf_nn hx) _))
      (hf_nn x hx)
  have hFa_pos : 0 < pastCdf (prhrPdf a f) t := by
    rw [pastCdf_prhrPdf ha ht hf_cont hf_nn hF_pos, prhrCdf_def]
    exact Real.rpow_pos_of_pos hFt a
  rw [pastEntropy_eq_neg_cumRevHazard_sub hFa_pos hfa_nn hfa_int hcomp_int,
    cumRevHazardRate_prhrPdf ha ht hf_cont hf_nn hF_pos,
    pastCdf_prhrPdf ha ht hf_cont hf_nn hF_pos, prhrCdf_def, hsubst]
  ring
where
  pastCdf_nonneg_of_Icc {f : ℝ → ℝ} {t x : ℝ}
      (hf_nn : ∀ u ∈ Set.Icc 0 t, 0 ≤ f u) (hx : x ∈ Set.Icc 0 t) : 0 ≤ pastCdf f x := by
    rw [pastCdf_def]
    exact intervalIntegral.integral_nonneg hx.1 fun u hu ↦ hf_nn u ⟨hu.1, hu.2.trans hx.2⟩

/-- Change-of-variables formula for the past varentropy in the PRHR model (`main.tex` L449–451):
$V({}_t X^{(a)}) = \frac{1}{[F(t)]^a} \int_0^{[F(t)]^a} [\gamma(y; a)]^2\,\mathrm{d}y
  - \left[\frac{1}{[F(t)]^a} \int_0^{[F(t)]^a} \gamma(y; a)\,\mathrm{d}y\right]^2$. -/
theorem pastVarentropy_prhrPdf_eq_change_of_variables {a : ℝ} (ha : 0 < a)
    {f fInv : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf_cont : ContinuousOn f (Set.Icc 0 t))
    (hf_nn : ∀ x ∈ Set.Icc 0 t, 0 ≤ f x)
    (hF_pos : ∀ x ∈ Set.Ioc 0 t, 0 < pastCdf f x)
    (hfInv : ∀ x ∈ Set.Ioo 0 t, fInv (pastCdf f x) = x)
    (hγ1 : IntervalIntegrable (prhrGamma a f fInv) volume 0 ((pastCdf f t) ^ a))
    (hγ2 : IntervalIntegrable (fun y ↦ (prhrGamma a f fInv y) ^ 2) volume 0 ((pastCdf f t) ^ a)) :
    pastVarentropy (prhrPdf a f) t =
      (∫ y in (0 : ℝ)..(pastCdf f t) ^ a, (prhrGamma a f fInv y) ^ 2) / (pastCdf f t) ^ a -
        ((∫ y in (0 : ℝ)..(pastCdf f t) ^ a, prhrGamma a f fInv y) / (pastCdf f t) ^ a) ^ 2 := by
  have hFt : 0 < pastCdf f t := hF_pos t ⟨ht, le_rfl⟩
  have hφ_cont : ContinuousOn (prhrCdf a f) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht.le]; exact continuousOn_prhrCdf ha ht hf_cont
  have hφ_deriv : ∀ x ∈ Set.Ioo (min 0 t) (max 0 t),
      HasDerivAt (prhrCdf a f) (prhrPdf a f x) x := by
    rw [min_eq_left ht.le, max_eq_right ht.le]
    exact fun x hx ↦ hasDerivAt_prhrCdf ht hf_cont hF_pos hx
  have hφ'_nn : ∀ x ∈ Set.Ioo (min 0 t) (max 0 t), 0 ≤ prhrPdf a f x := by
    rw [min_eq_left ht.le, max_eq_right ht.le]
    intro x hx
    rw [prhrPdf_def]
    exact mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (hF_pos x ⟨hx.1, hx.2.le⟩).le _))
      (hf_nn x ⟨hx.1.le, hx.2.le⟩)
  have hφ0 : prhrCdf a f 0 = 0 := by
    rw [prhrCdf_def, pastCdf_zero, Real.zero_rpow ha.ne']
  have hφt : prhrCdf a f t = (pastCdf f t) ^ a := rfl
  have hγ1' : IntervalIntegrable (prhrGamma a f fInv) volume (prhrCdf a f 0) (prhrCdf a f t) := by
    rw [hφ0, hφt]; exact hγ1
  have hγ2' : IntervalIntegrable (fun y ↦ (prhrGamma a f fInv y) ^ 2) volume
      (prhrCdf a f 0) (prhrCdf a f t) := by
    rw [hφ0, hφt]; exact hγ2
  have hcomp1_int : IntervalIntegrable
      (fun x ↦ prhrPdf a f x * Real.log (prhrPdf a f x)) volume 0 t := by
    have h0 := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      hφ_cont hφ_deriv hφ'_nn).mpr hγ1'
    refine h0.congr_ae ?_
    filter_upwards [ae_Ioo_of_uIoc ht] with x hx_ioo
    dsimp only [Function.comp_apply]
    rw [prhrGamma_comp_prhrCdf ha hF_pos hfInv hx_ioo, mul_comm]
  have hcomp2_int : IntervalIntegrable
      (fun x ↦ prhrPdf a f x * (Real.log (prhrPdf a f x)) ^ 2) volume 0 t := by
    have h0 := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (g := fun y ↦ (prhrGamma a f fInv y) ^ 2) hφ_cont hφ_deriv hφ'_nn).mpr hγ2'
    refine h0.congr_ae ?_
    filter_upwards [ae_Ioo_of_uIoc ht] with x hx_ioo
    dsimp only [Function.comp_apply]
    rw [prhrGamma_comp_prhrCdf ha hF_pos hfInv hx_ioo, mul_comm]
  have hsubst2 : ∫ x in (0 : ℝ)..t, prhrPdf a f x * (Real.log (prhrPdf a f x)) ^ 2 =
      ∫ y in (0 : ℝ)..(pastCdf f t) ^ a, (prhrGamma a f fInv y) ^ 2 := by
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := fun y ↦ (prhrGamma a f fInv y) ^ 2) hφ_cont hφ_deriv hφ'_nn
    rw [hφ0, hφt] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo_of_uIoc ht] with x hx_imp hmem
    dsimp only [Function.comp_apply]
    rw [prhrGamma_comp_prhrCdf ha hF_pos hfInv (hx_imp hmem), mul_comm]
  have hfa_int : IntervalIntegrable (prhrPdf a f) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg
        (continuousOn_prhrCdf ha ht hf_cont)
        (fun x hx ↦ hasDerivAt_prhrCdf ht hf_cont hF_pos hx)
        (fun x hx ↦ by
          rw [prhrPdf_def]
          exact mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (hF_pos x ⟨hx.1, hx.2.le⟩).le _))
            (hf_nn x ⟨hx.1.le, hx.2.le⟩)))
  have hfa_nn : ∀ x ∈ Set.uIcc 0 t, 0 ≤ prhrPdf a f x := by
    rw [Set.uIcc_of_le ht.le]
    intro x hx
    rw [prhrPdf_def]
    exact mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (by
      rw [pastCdf_def]
      exact intervalIntegral.integral_nonneg hx.1 fun u hu ↦ hf_nn u ⟨hu.1, hu.2.trans hx.2⟩) _))
      (hf_nn x hx)
  have hFa_pos : 0 < pastCdf (prhrPdf a f) t := by
    rw [pastCdf_prhrPdf ha ht hf_cont hf_nn hF_pos, prhrCdf_def]
    exact Real.rpow_pos_of_pos hFt a
  rw [pastVarentropy_eq_sub_sq hFa_pos hfa_nn hfa_int hcomp1_int hcomp2_int,
    cumRevHazardRate_prhrPdf ha ht hf_cont hf_nn hF_pos,
    pastEntropy_prhrPdf_eq_change_of_variables ha ht hf_cont hf_nn hF_pos hfInv hγ1,
    pastCdf_prhrPdf ha ht hf_cont hf_nn hF_pos, prhrCdf_def, hsubst2]
  have hcancel : a * cumRevHazardRate f t +
      (-a * cumRevHazardRate f t -
        (∫ y in (0 : ℝ)..(pastCdf f t) ^ a, prhrGamma a f fInv y) / (pastCdf f t) ^ a) =
      -((∫ y in (0 : ℝ)..(pastCdf f t) ^ a, prhrGamma a f fInv y) / (pastCdf f t) ^ a) := by
    ring
  rw [hcancel, neg_sq]

end PRHRModel

end Papers.arxiv_2008_07423
