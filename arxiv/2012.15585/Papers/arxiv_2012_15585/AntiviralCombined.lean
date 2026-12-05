module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Abuin, Alejandro Anderson, Antonio
   Ferramosca, Esteban A. Hernandez-Vargas, Alejandro H. Gonzalez, "Dynamical Characterization
   of Antiviral Effects in COVID-19", arXiv:2012.15585 (v1), https://arxiv.org/abs/2012.15585.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2012_15585.Antiviral

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Real

/-!
# Dead-Cell Fraction, Combined Antiviral Region, Shedding Metrics, and Peak Reduction

Formalizes the post-treatment dead-cell fraction (`\eqref{eq:D}`, `ms.tex` lines 629–634),
combined two-drug antiviral effectiveness region (`\eqref{eq:CriticalRegion}`, Figure 4, `ms.tex`
lines 636–659), and Section 6 infection-related viral-kinetics metrics and quasi-steady-state
viral peak-load reduction theorems (`ms.tex` lines 535, 629, 758–785, 843–846) of
Abuin–Anderson–Ferramosca–Hernandez-Vargas–Gonzalez (`arXiv:2012.15585v1`) under standard Lean
axioms (Appendix 1 explicit approximations continue in `PeakTimeApprox`):

1. Closed-form dead-cell fraction $D(\mathcal{R}, K) = 1 + W_0(-\mathcal{R} e^{-(\mathcal{R}+K)})
   / \mathcal{R}$, exact bridge to `finalTargetCells`, early-treatment $K = 0$ subcritical
   vanishing and supercritical strict monotonicity, delayed-treatment $K > 0$ strict monotonicity
   on $(0, \infty)$, strict monotonicity in $K \ge 0$, treated-vs-untreated dead-cell fraction
   reduction (`deadCellFraction_treated_lt_untreated`), trajectory convergence
   (`treatedSol_deadCellFraction_tendsto_lt_untreated`), and disproof of `ms.tex` line 633
   $K(t_{tr})$.
2. Combined antiviral effective region $\mathcal{H}^c(t_{tr})$, equivalence with
   $\mathcal{R}_{tr} < 1$, critical-boundary counterexample to `ms.tex` line 647, disjoint
   partition into single-drug and synergistic subregions, nonemptiness of strict synergy when
   $U_c < U(t_{tr})$, and concrete Figure 4 benchmark verification.
3. Peak viral reduction $\Delta V$ (`peakViralReduction`), Lebesgue viral-shedding duration $DI$
   (`infectionDuration`) with finiteness under `Tendsto V atTop (𝓝 0)` and monotonicity,
   combined QSS peak-load identity and derivative $(\delta / \beta)(1 - 1 / \mathcal{R})$,
   strict reduction of peak load under any positive $(\eta_\beta, \eta_p)$ across both
   super-threshold ($\mathcal{R}_{tr} \le 1$) and sub-threshold ($1 < \mathcal{R}_{tr}$) QSS
   regimes (`qss_antiviral_peak_reduction`), monotonicity of $\Delta V$ wrt both $\eta_p$ and
   $\eta_\beta$, and Section 6.2 exact delayed-treatment peak-load difference plus disproof of
   `ms.tex` line 845 $V(t_{tr2}) - V(t_{tr1})$.

## Main declarations and source correspondence (`ms.tex`)

* Section 4.1, `\eqref{eq:D}` (`ms.tex` lines 629–634): `deadCellFraction`,
  `one_sub_finalTargetCells_inhibit_div_eq_deadCellFraction`, `deadCellFraction_zero_of_le_one`,
  `deadCellFraction_zero_pos_of_one_lt`, `deadCellFraction_zero_strictMonoOn`,
  `deadCellFraction_strictMonoOn_of_pos`, `deadCellFraction_strictMono_K`,
  `deadCellFraction_treated_lt_untreated`, `finalTargetCells_untreated_lt_inhibit`,
  `treatedSol_deadCellFraction_tendsto_lt_untreated`, `deadCellFraction_printedK_ne_true`.
* Section 4.2, `\eqref{eq:CriticalRegion}` and `Figure \ref{fig:Hc}` (`ms.tex` lines 636–659):
  `combinedEffectiveRegion`, `mem_combinedEffectiveRegion_iff_treatedReprodNumber_lt_one`,
  `criticalInhibitBeta_zero_notMem_combinedEffectiveRegion`, `singleDrugEffectiveRegion`,
  `synergisticEffectiveRegion`, `singleDrug_union_synergistic_eq_combinedEffectiveRegion`,
  `exists_strict_synergistic_mem_combinedEffectiveRegion`,
  `combinedBenchmark_synergistic_half_half`.
* Section 4.1 & Section 6 (`ms.tex` lines 535, 629, 758–785, 843–846): `peakViralReduction`,
  `infectionDuration`, `measure_infectionDuration_set_lt_top`, `infectionDuration_mono`,
  `qssPeakLoadOfReprod`, `qssPeakLoadOfReprod_inhibit_eq`,
  `qss_virusLoad_at_peak_inhibit_eq_qssPeakLoadOfReprod`, `qss_virusLoad_at_peak_inhibit_eq`,
  `hasDerivAt_qssPeakLoadOfReprod`, `qssPeakLoadOfReprod_inhibitBeta_lt`,
  `qssPeakLoadOfReprod_inhibit_lt`, `peakViralReduction_qss_strictMonoOn_inhibitP`,
  `peakViralReduction_qss_strictMonoOn_inhibitP_of_inhibitBeta`,
  `peakViralReduction_qss_strictMonoOn_inhibitBeta`, `qss_antiviral_peak_reduction`,
  `qss_delayed_peakLoad_sub_eq`, `qss_delayed_peakLoad_sub_ne_virusLoad_sub_counterexample`.

## Formalization Notes

* `ms.tex` line 633 prints $K(t_{tr}) = (\beta / c)((p(1 - \eta_p)/\delta) I(t_{tr}) - V(t_{tr}))
  = \mathcal{R}(t_{tr}) I(t_{tr}) - (\beta / c) V(t_{tr})$, subtracting $V(t_{tr})$ and omitting
  $/ U(t_{tr})$ (`deadCellFraction_printedK_ne_true`).
* `ms.tex` line 647 asserts $(\eta_\beta, \eta_p) \notin \mathcal{H}^c(t_{tr}) \implies
  \mathcal{R}(t_{tr}) > 1$, failing on the boundary $\mathcal{R}(t_{tr}) = 1$
  (`criticalInhibitBeta_zero_notMem_combinedEffectiveRegion`).
* `ms.tex` line 845 omits $(1 - \eta_p)$ in $V(\hat{t}_{V,tr})$ and writes
  $V(\hat{t}_{V,tr2}) - V(\hat{t}_{V,tr1}) = V(t_{tr2}) - V(t_{tr1})$; the exact QSS difference is
  $(p \eta_p / c)(U(t_{tr1}) - U(t_{tr2})) < V(t_{tr2}) - V(t_{tr1})$
  (`qss_delayed_peakLoad_sub_eq`, `qss_delayed_peakLoad_sub_lt_virusLoad_sub`,
  `qss_delayed_peakLoad_sub_ne_virusLoad_sub_counterexample`).
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2012_15585

/-! ### Section 4.1 Dead-Cell Fraction (`\eqref{eq:D}`, `ms.tex` lines 629–634) -/

/-- Closed-form fraction of dead target cells at the end of infection as a function of the
reproduction number `R` and initial-condition constant `K`, returning `0` at `R = 0`. -/
noncomputable def deadCellFraction (R K : ℝ) : ℝ :=
  if R = 0 then 0 else 1 + Real.lambertW (-(R * Real.exp (-(R + K)))) / R

/-- Definitional unfolding of `deadCellFraction`. -/
theorem deadCellFraction_def (R K : ℝ) :
    deadCellFraction R K =
      if R = 0 then 0 else 1 + Real.lambertW (-(R * Real.exp (-(R + K)))) / R := by rfl

@[simp, grind =]
theorem deadCellFraction_zero_left (K : ℝ) : deadCellFraction 0 K = 0 := by
  simp [deadCellFraction_def]

/-- Unfolding of `deadCellFraction R K` when `R ≠ 0`. -/
theorem deadCellFraction_of_ne_zero {R : ℝ} (hR : R ≠ 0) (K : ℝ) :
    deadCellFraction R K = 1 + Real.lambertW (-(R * Real.exp (-(R + K)))) / R := by
  simp [deadCellFraction_def, hR]

/-- Exact identity expressing `1 - finalTargetCells r u_tr i_tr v_tr / u_tr` as `deadCellFraction`
for any `0 < u_tr`. -/
theorem one_sub_finalTargetCells_div_eq_deadCellFraction (r : TargetCellRates) {u_tr : ℝ}
    (hu : 0 < u_tr) (i_tr v_tr : ℝ) :
    1 - finalTargetCells r u_tr i_tr v_tr / u_tr =
      deadCellFraction (reprodNumber r u_tr) (initialConstant r i_tr v_tr) := by
  have hUc : 0 < criticalTargetCells r := criticalTargetCells_pos r
  have hR_pos : 0 < reprodNumber r u_tr := by
    rw [reprodNumber_eq_div_criticalTargetCells]; exact div_pos hu hUc
  rw [deadCellFraction_of_ne_zero hR_pos.ne', finalTargetCells_def]
  set w := Real.lambertW
    (-(reprodNumber r u_tr * Real.exp (-(reprodNumber r u_tr + initialConstant r i_tr v_tr))))
  rw [reprodNumber_eq_div_criticalTargetCells]
  field_simp [hu.ne', hUc.ne']; ring

/-- Inhibited-rate specialization bridging `1 - finalTargetCells r_tr u_tr i_tr v_tr / u_tr` to
`deadCellFraction` at `r_tr = r.inhibit η_β η_p hβ hp`. -/
theorem one_sub_finalTargetCells_inhibit_div_eq_deadCellFraction (r : TargetCellRates)
    {u_tr i_tr v_tr η_β η_p : ℝ} (hu : 0 < u_tr) (hβ : η_β < 1) (hp : η_p < 1) :
    1 - finalTargetCells (r.inhibit η_β η_p hβ hp) u_tr i_tr v_tr / u_tr =
      deadCellFraction (reprodNumber (r.inhibit η_β η_p hβ hp) u_tr)
        (initialConstant (r.inhibit η_β η_p hβ hp) i_tr v_tr) :=
  one_sub_finalTargetCells_div_eq_deadCellFraction (r.inhibit η_β η_p hβ hp) hu i_tr v_tr

private theorem mul_exp_neg_lt_exp_neg_one_aux {R : ℝ} (hR : R ≠ 1) :
    R * Real.exp (-R) < Real.exp (-1) := by
  have hadd : R < Real.exp (R - 1) := by linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hR)]
  rw [sub_eq_add_neg, Real.exp_add] at hadd
  calc R * Real.exp (-R) < Real.exp R * Real.exp (-1) * Real.exp (-R) :=
        mul_lt_mul_of_pos_right hadd (Real.exp_pos _)
    _ = (Real.exp R * Real.exp (-R)) * Real.exp (-1) := by ring
    _ = Real.exp (-1) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private theorem mul_exp_neg_le_exp_neg_one_aux (R : ℝ) : R * Real.exp (-R) ≤ Real.exp (-1) := by
  rcases eq_or_ne R 1 with rfl | hne
  · simp
  · exact (mul_exp_neg_lt_exp_neg_one_aux hne).le

private theorem neg_mul_exp_ge_neg_exp_neg_one {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) :
    -Real.exp (-1) ≤ -(R * Real.exp (-(R + K))) := by
  rw [neg_le_neg_iff, show R * Real.exp (-(R + K)) = (R * Real.exp (-R)) * Real.exp (-K) by
    rw [neg_add, Real.exp_add, mul_assoc]]
  exact (mul_le_of_le_one_right (mul_nonneg hR (Real.exp_pos _).le)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))).trans (mul_exp_neg_le_exp_neg_one_aux R)

/-- In the zero-initial-constant limit `K = 0`, `deadCellFraction R 0 = 0` for all `R ∈ (0, 1]`. -/
theorem deadCellFraction_zero_of_le_one {R : ℝ} (hR : R ∈ Ioc 0 1) :
    deadCellFraction R 0 = 0 := by
  rw [deadCellFraction_of_ne_zero hR.1.ne', add_zero]
  have hw : Real.lambertW (-(R * Real.exp (-R))) = -R := by
    simpa only [neg_mul] using Real.lambertW_mul_exp_self (w := -R) (by linarith [hR.2])
  rw [hw, neg_div, div_self hR.1.ne', add_neg_cancel]

/-- For `K = 0` and `1 < R`, `deadCellFraction R 0 ∈ (0, 1)`. -/
theorem deadCellFraction_zero_pos_of_one_lt {R : ℝ} (hR : 1 < R) :
    0 < deadCellFraction R 0 ∧ deadCellFraction R 0 < 1 := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  rw [deadCellFraction_of_ne_zero hR_pos.ne', add_zero]
  set x := -(R * Real.exp (-R))
  have hx_gt : -Real.exp (-1) < x := neg_lt_neg (mul_exp_neg_lt_exp_neg_one_aux hR.ne')
  have hx_neg : x < 0 := neg_neg_of_pos (mul_pos hR_pos (Real.exp_pos _))
  have hW_gt : -1 < Real.lambertW x := Real.lambertW_neg_one_lt hx_gt
  have hW_neg : Real.lambertW x < 0 := by
    rw [← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn hx_gt.le (neg_nonpos.mpr (Real.exp_pos _).le) hx_neg
  have hdiv_gt : -1 < Real.lambertW x / R := by rw [lt_div_iff₀ hR_pos]; linarith
  exact ⟨by linarith, by linarith [div_neg_of_neg_of_pos hW_neg hR_pos]⟩

private theorem strictMonoOn_mul_exp_neg_unit :
    StrictMonoOn (fun s : ℝ ↦ s * Real.exp (-s)) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t)) ((1 - s) * Real.exp (-s)) s := by
    convert (hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).fun_neg.exp) using 1; ring
  rw [hd.deriv]; exact mul_pos (sub_pos.mpr hs.2) (Real.exp_pos _)

private theorem strictMonoOn_neg_mul_exp_ge_one :
    StrictMonoOn (fun s : ℝ ↦ -(s * Real.exp (-s))) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) (by fun_prop) fun s hs ↦ ?_
  rw [interior_Ici] at hs
  have hd : HasDerivAt (fun t : ℝ ↦ -(t * Real.exp (-t))) ((s - 1) * Real.exp (-s)) s := by
    convert ((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).fun_neg.exp)).fun_neg using 1; ring
  rw [hd.deriv]; exact mul_pos (sub_pos.mpr hs) (Real.exp_pos _)

/-- For `K = 0`, `R ↦ deadCellFraction R 0` is strictly increasing on `[1, ∞)`. -/
theorem deadCellFraction_zero_strictMonoOn :
    StrictMonoOn (fun R ↦ deadCellFraction R 0) (Ici 1) := by
  intro R₁ hR₁ R₂ hR₂ hlt; dsimp only
  rcases eq_or_lt_of_le (mem_Ici.mp hR₁) with rfl | hR₁_gt
  · rw [deadCellFraction_zero_of_le_one ⟨zero_lt_one, le_rfl⟩]
    exact (deadCellFraction_zero_pos_of_one_lt hlt).1
  · have hR₁_pos : 0 < R₁ := zero_lt_one.trans hR₁_gt
    have hR₂_pos : 0 < R₂ := hR₁_pos.trans hlt
    rw [deadCellFraction_of_ne_zero hR₁_pos.ne', deadCellFraction_of_ne_zero hR₂_pos.ne',
      add_zero, add_zero]
    set x₁ := -(R₁ * Real.exp (-R₁)); set x₂ := -(R₂ * Real.exp (-R₂))
    have hx₁_ge : -Real.exp (-1) ≤ x₁ := neg_le_neg (mul_exp_neg_le_exp_neg_one_aux R₁)
    have hx_lt : x₁ < x₂ := strictMonoOn_neg_mul_exp_ge_one hR₁ hR₂ hlt
    have hx₂_neg : x₂ < 0 := neg_neg_of_pos (mul_pos hR₂_pos (Real.exp_pos _))
    have hW_lt := Real.lambertW_strictMonoOn hx₁_ge (hx₁_ge.trans hx_lt.le) hx_lt
    have hW₂_neg : Real.lambertW x₂ < 0 := by
      rw [← Real.lambertW_zero]
      exact Real.lambertW_strictMonoOn (hx₁_ge.trans hx_lt.le)
        (neg_nonpos.mpr (Real.exp_pos _).le) hx₂_neg
    have hpos_div : (-Real.lambertW x₂) / R₂ < (-Real.lambertW x₁) / R₁ :=
      (div_lt_div_of_pos_right (neg_lt_neg hW_lt) hR₂_pos).trans
        (div_lt_div_of_pos_left (neg_pos.mpr (hW_lt.trans hW₂_neg)) hR₁_pos hlt)
    rw [neg_div, neg_div] at hpos_div; linarith

private theorem deadCellFraction_param_inv {R K : ℝ} (hR : 0 < R) (hK : 0 < K) :
    ∃ u ∈ Ioo (0 : ℝ) 1,
      deadCellFraction R K = 1 - u ∧ (-Real.log u - K) / (1 - u) = R := by
  set x := -(R * Real.exp (-(R + K)))
  have hx_gt : -Real.exp (-1) < x := by
    rw [show x = -((R * Real.exp (-R)) * Real.exp (-K)) by
      simp only [x, neg_add, Real.exp_add, mul_assoc], neg_lt_neg_iff]
    exact (mul_lt_of_lt_one_right (mul_pos hR (Real.exp_pos _))
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hK))).trans_le (mul_exp_neg_le_exp_neg_one_aux R)
  have hx_neg : x < 0 := neg_neg_of_pos (mul_pos hR (Real.exp_pos _))
  set z := -Real.lambertW x
  have hz_pos : 0 < z := by
    dsimp [z]; rw [neg_pos, ← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn hx_gt.le (neg_nonpos.mpr (Real.exp_pos _).le) hx_neg
  have hz_lt_one : z < 1 := by dsimp [z]; linarith [Real.lambertW_neg_one_lt hx_gt]
  have hz_eq : z * Real.exp (-z) = R * Real.exp (-(R + K)) := by
    have hmul := Real.lambertW_mul_exp hx_gt.le
    rw [show -z = Real.lambertW x by dsimp [z]; ring]; dsimp [z, x] at hmul ⊢; linarith
  have hz_lt_R : z < R := by
    rcases lt_or_ge 1 R with h1R | hR1
    · exact hz_lt_one.trans h1R
    · by_contra hle; push Not at hle
      have hmono := strictMonoOn_mul_exp_neg_unit.monotoneOn ⟨hR.le, hR1⟩
        ⟨hz_pos.le, hz_lt_one.le⟩ hle
      have hstrict : R * Real.exp (-(R + K)) < R * Real.exp (-R) := by
        rw [neg_add, Real.exp_add, ← mul_assoc]
        exact mul_lt_of_lt_one_right (mul_pos hR (Real.exp_pos _))
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hK))
      linarith
  set u := z / R
  have hu_pos : 0 < u := div_pos hz_pos hR
  have hu_lt_one : u < 1 := (div_lt_one hR).mpr hz_lt_R
  refine ⟨u, ⟨hu_pos, hu_lt_one⟩, ?_, ?_⟩
  · rw [deadCellFraction_of_ne_zero hR.ne']; dsimp [u, z]; ring
  · have huR : z = u * R := by dsimp [u]; exact (div_mul_cancel₀ z hR.ne').symm
    have hexp_u : u * Real.exp (-(u * R)) = Real.exp (-(R + K)) := by
      rw [huR] at hz_eq; exact mul_left_cancel₀ hR.ne' (by linarith)
    have hlog := congrArg Real.log hexp_u
    rw [Real.log_mul hu_pos.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hlog
    rw [div_eq_iff (sub_ne_zero.mpr hu_lt_one.ne')]; linarith

private theorem strictAntiOn_log_param {K : ℝ} (hK : 0 < K) :
    StrictAntiOn (fun u : ℝ ↦ (-Real.log u - K) / (1 - u)) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ fun u hu ↦ ?_
  · exact ((Real.continuousOn_log.mono fun x (hx : x ∈ Ioo 0 1) ↦ hx.1.ne').neg.sub
      continuousOn_const).div (continuousOn_const.sub continuousOn_id) fun u hu ↦
        sub_ne_zero.mpr hu.2.ne'
  · rw [interior_Ioo] at hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
    have hd_num : HasDerivAt (fun x : ℝ ↦ -Real.log x - K) (-u⁻¹) u :=
      (Real.hasDerivAt_log hu.1.ne').fun_neg.sub_const K
    have hd_den : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      convert (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u) using 1; norm_num
    rw [(hd_num.fun_div hd_den h1u).deriv]
    have hlog_inv : -Real.log u ≤ u⁻¹ - 1 := by
      simpa [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.mpr hu.1)
    have heq : (-u⁻¹) * (1 - u) - (-Real.log u - K) * (-1) = 1 - u⁻¹ - Real.log u - K := by
      have hu_ne : u ≠ 0 := hu.1.ne'; field_simp [hu_ne]; ring
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero h1u)

/-- For any positive initial-condition constant `0 < K`, `R ↦ deadCellFraction R K` is strictly
increasing on the entire positive half-line `(0, ∞)`. -/
theorem deadCellFraction_strictMonoOn_of_pos {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (fun R ↦ deadCellFraction R K) (Ioi 0) := by
  intro R₁ hR₁ R₂ hR₂ hlt; dsimp only
  obtain ⟨u₁, hu₁, hd₁, hg₁⟩ := deadCellFraction_param_inv hR₁ hK
  obtain ⟨u₂, hu₂, hd₂, hg₂⟩ := deadCellFraction_param_inv hR₂ hK
  rw [hd₁, hd₂]
  have hu_lt : u₂ < u₁ := by
    by_contra hle; push Not at hle
    linarith [(strictAntiOn_log_param hK).antitoneOn hu₁ hu₂ hle, hg₁, hg₂]
  linarith

/-- For any `0 < R`, `K ↦ deadCellFraction R K` is strictly increasing on `[0, ∞)`. -/
theorem deadCellFraction_strictMono_K {R : ℝ} (hR : 0 < R) :
    StrictMonoOn (deadCellFraction R) (Ici 0) := by
  intro K₁ hK₁ K₂ hK₂ hlt
  rw [deadCellFraction_of_ne_zero hR.ne', deadCellFraction_of_ne_zero hR.ne']
  have hexp_lt : Real.exp (-(R + K₂)) < Real.exp (-(R + K₁)) := Real.exp_lt_exp.mpr (by linarith)
  have hx_lt : -(R * Real.exp (-(R + K₁))) < -(R * Real.exp (-(R + K₂))) :=
    neg_lt_neg (mul_lt_mul_of_pos_left hexp_lt hR)
  have hx₁_ge := neg_mul_exp_ge_neg_exp_neg_one hR.le hK₁
  have hW_lt := Real.lambertW_strictMonoOn hx₁_ge (hx₁_ge.trans hx_lt.le) hx_lt
  linarith [div_lt_div_of_pos_right hW_lt hR]

/-- Treated-vs-untreated dead-cell fraction reduction: for any `(u_tr, i_tr, v_tr)` with
`0 < u_tr`, `0 ≤ i_tr`, `0 ≤ v_tr`, `0 < i_tr + v_tr`, and positive inhibition
`(η_β, η_p) ∈ [0, 1)^2 \ {(0, 0)}`, antiviral treatment strictly reduces the asymptotic
dead-cell fraction `1 - U_∞ / u_tr`. -/
theorem deadCellFraction_treated_lt_untreated (r : TargetCellRates)
    {u_tr i_tr v_tr η_β η_p : ℝ} (hu : 0 < u_tr) (hi : 0 ≤ i_tr) (hv : 0 ≤ v_tr)
    (hne : 0 < i_tr + v_tr) (hβ0 : 0 ≤ η_β) (hβ : η_β < 1) (hp0 : 0 ≤ η_p) (hp : η_p < 1)
    (hpos : 0 < η_β ∨ 0 < η_p) :
    1 - finalTargetCells (r.inhibit η_β η_p hβ hp) u_tr i_tr v_tr / u_tr <
      1 - finalTargetCells r u_tr i_tr v_tr / u_tr := by
  let r_tr := r.inhibit η_β η_p hβ hp
  rw [one_sub_finalTargetCells_inhibit_div_eq_deadCellFraction r hu hβ hp,
    one_sub_finalTargetCells_div_eq_deadCellFraction r hu i_tr v_tr]
  have h1β_pos : 0 < 1 - η_β := sub_pos.mpr hβ
  have h1p_pos : 0 < 1 - η_p := sub_pos.mpr hp
  have h1β_le : 1 - η_β ≤ 1 := by linarith
  have h1p_le : 1 - η_p ≤ 1 := by linarith
  have hprod_lt : (1 - η_β) * (1 - η_p) < 1 := by
    rcases hpos with hβ_pos | hp_pos
    · exact (mul_le_of_le_one_right h1β_pos.le h1p_le).trans_lt (by linarith)
    · exact (mul_le_of_le_one_left h1p_pos.le h1β_le).trans_lt (by linarith)
  have hR_pos : 0 < reprodNumber r u_tr := by
    rw [reprodNumber_eq_div_criticalTargetCells]; exact div_pos hu (criticalTargetCells_pos r)
  have hR_tr_pos : 0 < reprodNumber r_tr u_tr := by
    rw [reprodNumber_eq_div_criticalTargetCells]; exact div_pos hu (criticalTargetCells_pos r_tr)
  have hR_lt : reprodNumber r_tr u_tr < reprodNumber r u_tr := by
    rw [reprodNumber_inhibit r u_tr η_β η_p hβ hp, treatedReprodNumber_eq_mul_reprodNumber]
    exact (mul_lt_of_lt_one_left hR_pos hprod_lt)
  have hterm_pos : 0 < (r.p / r.delta) * i_tr + v_tr := by
    rcases hi.eq_or_lt with h0 | hi_pos
    · rw [← h0] at hne ⊢; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (div_pos r.p_pos r.delta_pos) hi_pos) hv
  have hK_pos : 0 < initialConstant r i_tr v_tr := by
    rw [initialConstant_def]; exact mul_pos (div_pos r.beta_pos r.c_pos) hterm_pos
  have hK_tr_nn : 0 ≤ initialConstant r_tr i_tr v_tr :=
    initialConstant_nonneg r_tr hi hv
  have hK_le : initialConstant r_tr i_tr v_tr ≤ initialConstant r i_tr v_tr := by
    rw [initialConstant_def, initialConstant_def]; dsimp [r_tr]
    have hp_le : (r.p * (1 - η_p) / r.delta) * i_tr ≤ (r.p / r.delta) * i_tr := by
      have h1 : r.p * (1 - η_p) ≤ r.p := mul_le_of_le_one_right r.p_pos.le h1p_le
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 r.delta_pos.le) hi
    have hβ_le : r.beta * (1 - η_β) / r.c ≤ r.beta / r.c :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right r.beta_pos.le h1β_le) r.c_pos.le
    exact mul_le_mul hβ_le (by linarith)
      (add_nonneg (mul_nonneg (div_pos (mul_pos r.p_pos h1p_pos) r.delta_pos).le hi) hv)
      (div_pos r.beta_pos r.c_pos).le
  have hstep1 := (deadCellFraction_strictMono_K hR_tr_pos).monotoneOn hK_tr_nn hK_pos.le hK_le
  have hstep2 := deadCellFraction_strictMonoOn_of_pos hK_pos hR_tr_pos hR_pos hR_lt
  exact hstep1.trans_lt hstep2

/-- Equivalent asymptotic target-cell comparison: positive antiviral inhibition strictly increases
the surviving target-cell limit `finalTargetCells`. -/
theorem finalTargetCells_untreated_lt_inhibit (r : TargetCellRates)
    {u_tr i_tr v_tr η_β η_p : ℝ} (hu : 0 < u_tr) (hi : 0 ≤ i_tr) (hv : 0 ≤ v_tr)
    (hne : 0 < i_tr + v_tr) (hβ0 : 0 ≤ η_β) (hβ : η_β < 1) (hp0 : 0 ≤ η_p) (hp : η_p < 1)
    (hpos : 0 < η_β ∨ 0 < η_p) :
    finalTargetCells r u_tr i_tr v_tr <
      finalTargetCells (r.inhibit η_β η_p hβ hp) u_tr i_tr v_tr := by
  have hD := deadCellFraction_treated_lt_untreated r hu hi hv hne hβ0 hβ hp0 hp hpos
  have hdiv : finalTargetCells r u_tr i_tr v_tr / u_tr <
      finalTargetCells (r.inhibit η_β η_p hβ hp) u_tr i_tr v_tr / u_tr := by linarith
  exact (div_lt_div_iff_of_pos_right hu).mp hdiv

/-- Asymptotic trajectory convergence of the dead-cell fraction along `treatedSol` vs
`untreatedSol` for any `x₀ ∈ activeStateSetX` and treatment initiation `0 ≤ t_tr` with positive
inhibition `(η_β, η_p) ∈ [0, 1)^2 \ {(0, 0)}`: the treated terminal dead-cell fraction
`1 - U_{∞,tr} / U(t_tr)` is strictly smaller than the untreated `1 - U_∞ / U(t_tr)`. -/
theorem treatedSol_deadCellFraction_tendsto_lt_untreated (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ activeStateSetX) {t_tr η_β η_p : ℝ}
    (ht_tr : 0 ≤ t_tr) (hβ0 : 0 ≤ η_β) (hβ : η_β < 1) (hp0 : 0 ≤ η_p) (hp : η_p < 1)
    (hpos : 0 < η_β ∨ 0 < η_p) :
    let x_tr := untreatedSol r x₀ t_tr
    let D_tr :=
      1 - finalTargetCells (r.inhibit η_β η_p hβ hp) (x_tr 0) (x_tr 1) (x_tr 2) / x_tr 0
    let D_untr := 1 - finalTargetCells r (x_tr 0) (x_tr 1) (x_tr 2) / x_tr 0
    Tendsto (fun t ↦ 1 - treatedSol r x₀ t_tr η_β η_p hβ hp t 0 / x_tr 0) atTop (𝓝 D_tr) ∧
      Tendsto (fun t ↦ 1 - untreatedSol r x₀ t 0 / x_tr 0) atTop (𝓝 D_untr) ∧
      D_tr < D_untr := by
  intro x_tr D_tr D_untr
  have hx₀_st : x₀ ∈ stateSetX := activeStateSetX_subset_stateSetX hx₀
  have hx := (untreatedSol_spec r hx₀_st).1
  have hxtr_act : x_tr ∈ activeStateSetX := hx.mem_activeStateSetX hx₀ ht_tr
  have hxtr_st : x_tr ∈ stateSetX := activeStateSetX_subset_stateSetX hxtr_act
  have hmem_tr := mem_activeStateSetX_iff.mp hxtr_act
  let r_tr := r.inhibit η_β η_p hβ hp
  have hx_tr_sol := (untreatedSol_spec r_tr hxtr_st).1
  have hlim_tr_base := hx_tr_sol.tendsto_targetCells_eq_finalTargetCells hxtr_act
  have hsub_top : Tendsto (fun t : ℝ ↦ t - t_tr) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t_tr) tendsto_id
  have hlim_tr0 : Tendsto (fun t ↦ treatedSol r x₀ t_tr η_β η_p hβ hp t 0) atTop
      (𝓝 (finalTargetCells r_tr (x_tr 0) (x_tr 1) (x_tr 2))) := by
    refine (hlim_tr_base.comp hsub_top).congr' (eventually_atTop.mpr ⟨t_tr, fun t ht ↦ ?_⟩)
    dsimp [Function.comp_def, r_tr]; rw [treatedSol_of_ge ht]
  have hlim_tr :
      Tendsto (fun t ↦ 1 - treatedSol r x₀ t_tr η_β η_p hβ hp t 0 / x_tr 0) atTop (𝓝 D_tr) :=
    tendsto_const_nhds.sub (hlim_tr0.div_const (x_tr 0))
  have hx_untr_tr := (untreatedSol_spec r hxtr_st).1
  have hlim_untr_base := hx_untr_tr.tendsto_targetCells_eq_finalTargetCells hxtr_act
  have hlim_untr0 : Tendsto (fun t ↦ untreatedSol r x₀ t 0) atTop
      (𝓝 (finalTargetCells r (x_tr 0) (x_tr 1) (x_tr 2))) := by
    refine (hlim_untr_base.comp hsub_top).congr' (eventually_atTop.mpr ⟨t_tr, fun t ht ↦ ?_⟩)
    have hshift : untreatedSol r x_tr (t - t_tr) = untreatedSol r x₀ t := by
      have heq := IsUntreatedSol.eqOn_untreatedSol hxtr_st (hx.shift ht_tr) (sub_nonneg.mpr ht)
      simpa [sub_add_cancel] using heq.symm
    dsimp [Function.comp_def]; rw [hshift]
  have hlim_untr : Tendsto (fun t ↦ 1 - untreatedSol r x₀ t 0 / x_tr 0) atTop (𝓝 D_untr) :=
    tendsto_const_nhds.sub (hlim_untr0.div_const (x_tr 0))
  have hlt : D_tr < D_untr := deadCellFraction_treated_lt_untreated r hmem_tr.1 hmem_tr.2.1
    hmem_tr.2.2.le (add_pos_of_nonneg_of_pos hmem_tr.2.1 hmem_tr.2.2) hβ0 hβ hp0 hp hpos
  exact ⟨hlim_tr, hlim_untr, hlt⟩

/-- Synthetic benchmark kinetic rates `β = 0.5`, `δ = 0.2`, `p = 2`, `c = 5` for combined antiviral
inhibition and counterexamples. -/
def combinedBenchmarkRates : TargetCellRates :=
  ⟨0.5, 0.2, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

@[simp, grind =]
theorem combinedBenchmarkRates_beta : combinedBenchmarkRates.beta = 0.5 := by rfl
@[simp, grind =]
theorem combinedBenchmarkRates_delta : combinedBenchmarkRates.delta = 0.2 := by rfl
@[simp, grind =]
theorem combinedBenchmarkRates_p : combinedBenchmarkRates.p = 2 := by rfl
@[simp, grind =]
theorem combinedBenchmarkRates_c : combinedBenchmarkRates.c = 5 := by rfl

/-- Concrete counterexample on `combinedBenchmarkRates` (`u_tr = 3, i_tr = 1, v_tr = 0.1,
η_p = 0.5`) showing that both printed initial-constant expressions `(β / c)((p(1 - η_p)/δ) I - V)`
and `R(t_tr) I - (β / c) V` disagree with `initialConstant` and yield incorrect dead-cell
fractions. -/
theorem deadCellFraction_printedK_ne_true :
    let r := combinedBenchmarkRates
    let r_tr := r.inhibit 0 0.5 zero_lt_one (by norm_num)
    let R_tr := reprodNumber r_tr 3
    let K_printed1 := (r.beta / r.c) * ((r.p * (1 - 0.5) / r.delta) * 1 - 0.1)
    let K_printed2 := R_tr * 1 - (r.beta / r.c) * 0.1
    K_printed1 ≠ initialConstant r_tr 1 0.1 ∧ K_printed2 ≠ initialConstant r_tr 1 0.1 ∧
      K_printed1 ≠ K_printed2 ∧
      deadCellFraction R_tr K_printed1 ≠ 1 - finalTargetCells r_tr 3 1 0.1 / 3 ∧
      deadCellFraction R_tr K_printed2 ≠ 1 - finalTargetCells r_tr 3 1 0.1 / 3 := by
  intro r r_tr R_tr K_printed1 K_printed2
  have hR : R_tr = 3 / 2 := by dsimp [R_tr, r_tr, r]; rw [reprodNumber_def]; simp; norm_num
  have hK_true : initialConstant r_tr 1 0.1 = 51 / 100 := by
    dsimp [r_tr, r]; rw [initialConstant_def]; simp; norm_num
  have hK1 : K_printed1 = 49 / 100 := by dsimp [K_printed1, r]; norm_num
  have hK2 : K_printed2 = 149 / 100 := by dsimp [K_printed2, r]; rw [hR]; norm_num
  have hbridge :=
    one_sub_finalTargetCells_div_eq_deadCellFraction r_tr (by norm_num : (0 : ℝ) < 3) 1 0.1
  have hmono := deadCellFraction_strictMono_K (R := R_tr) (by rw [hR]; norm_num)
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩ <;> rw [hbridge]
  · exact (hmono (by rw [hK1]; norm_num) (by rw [hK_true]; norm_num) (by linarith)).ne
  · exact (hmono (by rw [hK_true]; norm_num) (by rw [hK2]; norm_num) (by linarith)).ne'

/-! ### Section 4.2 Combined Antiviral Effect (`\eqref{eq:CriticalRegion}`, Figure 4) -/

/-- Effective combined-inhibition region in `[0, 1) × [0, 1)` where simultaneous infection-rate
inhibition `η.1` and replication-rate inhibition `η.2` bring the treated reproduction number below
`1`. -/
def combinedEffectiveRegion (r : TargetCellRates) (u_tr : ℝ) : Set (ℝ × ℝ) :=
  {η ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 |
    1 - (r.c * r.delta) / (u_tr * r.beta * r.p * (1 - η.1)) < η.2}

/-- Definitional unfolding of `combinedEffectiveRegion`. -/
theorem combinedEffectiveRegion_def (r : TargetCellRates) (u_tr : ℝ) :
    combinedEffectiveRegion r u_tr =
      {η ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 |
        1 - (r.c * r.delta) / (u_tr * r.beta * r.p * (1 - η.1)) < η.2} := by rfl

@[simp, grind =]
theorem mem_combinedEffectiveRegion_iff {r : TargetCellRates} {u_tr : ℝ} {η : ℝ × ℝ} :
    η ∈ combinedEffectiveRegion r u_tr ↔
      η ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧
        1 - (r.c * r.delta) / (u_tr * r.beta * r.p * (1 - η.1)) < η.2 := by rfl

/-- For `0 < u_tr` and `η ∈ [0, 1) × [0, 1)`, membership in `combinedEffectiveRegion r u_tr` is
equivalent to `treatedReprodNumber r u_tr η.1 η.2 < 1`. -/
theorem mem_combinedEffectiveRegion_iff_treatedReprodNumber_lt_one (r : TargetCellRates)
    {u_tr : ℝ} (hu : 0 < u_tr) {η : ℝ × ℝ} (hη : η ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) :
    η ∈ combinedEffectiveRegion r u_tr ↔ treatedReprodNumber r u_tr η.1 η.2 < 1 := by
  rw [mem_combinedEffectiveRegion_iff, and_iff_right hη, treatedReprodNumber_def]
  have h1β : 0 < 1 - η.1 := sub_pos.mpr hη.1.2
  have hden : 0 < u_tr * r.beta * r.p * (1 - η.1) :=
    mul_pos (mul_pos (mul_pos hu r.beta_pos) r.p_pos) h1β
  have hcd : 0 < r.c * r.delta := mul_pos r.c_pos r.delta_pos
  rw [sub_lt_comm, lt_div_iff₀ hden, div_lt_one hcd]
  exact ⟨fun h ↦ by linarith [show u_tr * (r.p * (1 - η.2)) * (r.beta * (1 - η.1)) =
      (1 - η.2) * (u_tr * r.beta * r.p * (1 - η.1)) by ring],
    fun h ↦ by linarith [show (1 - η.2) * (u_tr * r.beta * r.p * (1 - η.1)) =
      u_tr * (r.p * (1 - η.2)) * (r.beta * (1 - η.1)) by ring]⟩

/-- Repaired complement characterization in `[0, 1) × [0, 1)`: for `0 < u_tr`, a pair
`η ∈ [0, 1) × [0, 1)` lies outside `combinedEffectiveRegion r u_tr` if and only if
`1 ≤ treatedReprodNumber r u_tr η.1 η.2`. -/
theorem notMem_combinedEffectiveRegion_iff_one_le_treatedReprodNumber (r : TargetCellRates)
    {u_tr : ℝ} (hu : 0 < u_tr) {η : ℝ × ℝ} (hη : η ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) :
    η ∉ combinedEffectiveRegion r u_tr ↔ 1 ≤ treatedReprodNumber r u_tr η.1 η.2 := by
  rw [mem_combinedEffectiveRegion_iff_treatedReprodNumber_lt_one r hu hη, not_lt]

/-- Boundary counterexample when `criticalTargetCells r < u_tr`: the critical pair
`(criticalInhibitBeta r u_tr, 0)` belongs to `[0, 1) × [0, 1) \ combinedEffectiveRegion r u_tr`,
yet satisfies `treatedReprodNumber r u_tr (criticalInhibitBeta r u_tr) 0 = 1` rather than `> 1`. -/
theorem criticalInhibitBeta_zero_notMem_combinedEffectiveRegion (r : TargetCellRates)
    {u_tr : ℝ} (hu : criticalTargetCells r < u_tr) :
    (criticalInhibitBeta r u_tr, (0 : ℝ)) ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧
      (criticalInhibitBeta r u_tr, (0 : ℝ)) ∉ combinedEffectiveRegion r u_tr ∧
      treatedReprodNumber r u_tr (criticalInhibitBeta r u_tr) 0 = 1 ∧
      ¬ (1 < treatedReprodNumber r u_tr (criticalInhibitBeta r u_tr) 0) := by
  have hu_pos : 0 < u_tr := (criticalTargetCells_pos r).trans hu
  have hβ_pos : 0 < criticalInhibitBeta r u_tr := by
    rwa [criticalInhibitBeta_eq_criticalInhibitP, criticalInhibitP_pos_iff r hu_pos]
  have hβ_lt : criticalInhibitBeta r u_tr < 1 := by
    rw [criticalInhibitBeta_eq_criticalInhibitP]; exact criticalInhibitP_lt_one r hu_pos
  have hmem_box : (criticalInhibitBeta r u_tr, (0 : ℝ)) ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 :=
    ⟨⟨hβ_pos.le, hβ_lt⟩, ⟨le_rfl, zero_lt_one⟩⟩
  have hR_eq : treatedReprodNumber r u_tr (criticalInhibitBeta r u_tr) 0 = 1 := by
    rw [treatedReprodNumber_eq_mul_reprodNumber, criticalInhibitBeta_eq_criticalInhibitP,
      criticalInhibitP_eq_one_sub_div, reprodNumber_eq_div_criticalTargetCells]
    field_simp [hu_pos.ne', (criticalTargetCells_pos r).ne']; ring
  have hnot_mem : (criticalInhibitBeta r u_tr, (0 : ℝ)) ∉ combinedEffectiveRegion r u_tr := by
    rw [notMem_combinedEffectiveRegion_iff_one_le_treatedReprodNumber r hu_pos hmem_box]
    exact hR_eq.symm.le
  exact ⟨hmem_box, hnot_mem, hR_eq, by rw [hR_eq]; exact lt_irrefl 1⟩

/-- Single-drug sufficient subregion of `[0, 1) × [0, 1)` where at least one inhibition exceeds its
standalone critical threshold. -/
def singleDrugEffectiveRegion (r : TargetCellRates) (u_tr : ℝ) : Set (ℝ × ℝ) :=
  {η ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 |
    criticalInhibitBeta r u_tr < η.1 ∨ criticalInhibitP r u_tr < η.2}

/-- Definitional unfolding of `singleDrugEffectiveRegion`. -/
theorem singleDrugEffectiveRegion_def (r : TargetCellRates) (u_tr : ℝ) :
    singleDrugEffectiveRegion r u_tr =
      {η ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 |
        criticalInhibitBeta r u_tr < η.1 ∨ criticalInhibitP r u_tr < η.2} := by rfl

@[simp, grind =]
theorem mem_singleDrugEffectiveRegion_iff {r : TargetCellRates} {u_tr : ℝ} {η : ℝ × ℝ} :
    η ∈ singleDrugEffectiveRegion r u_tr ↔
      η ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧
        (criticalInhibitBeta r u_tr < η.1 ∨ criticalInhibitP r u_tr < η.2) := by rfl

/-- Synergistic subregion of `combinedEffectiveRegion r u_tr` where neither drug alone exceeds its
standalone critical threshold. -/
def synergisticEffectiveRegion (r : TargetCellRates) (u_tr : ℝ) : Set (ℝ × ℝ) :=
  {η ∈ combinedEffectiveRegion r u_tr |
    η.1 ≤ criticalInhibitBeta r u_tr ∧ η.2 ≤ criticalInhibitP r u_tr}

/-- Definitional unfolding of `synergisticEffectiveRegion`. -/
theorem synergisticEffectiveRegion_def (r : TargetCellRates) (u_tr : ℝ) :
    synergisticEffectiveRegion r u_tr =
      {η ∈ combinedEffectiveRegion r u_tr |
        η.1 ≤ criticalInhibitBeta r u_tr ∧ η.2 ≤ criticalInhibitP r u_tr} := by rfl

@[simp, grind =]
theorem mem_synergisticEffectiveRegion_iff {r : TargetCellRates} {u_tr : ℝ} {η : ℝ × ℝ} :
    η ∈ synergisticEffectiveRegion r u_tr ↔
      η ∈ combinedEffectiveRegion r u_tr ∧
        η.1 ≤ criticalInhibitBeta r u_tr ∧ η.2 ≤ criticalInhibitP r u_tr := by rfl

/-- Every pair in `singleDrugEffectiveRegion r u_tr` belongs to `combinedEffectiveRegion r u_tr`
for `0 < u_tr`. -/
theorem singleDrugEffectiveRegion_subset_combinedEffectiveRegion (r : TargetCellRates)
    {u_tr : ℝ} (hu : 0 < u_tr) :
    singleDrugEffectiveRegion r u_tr ⊆ combinedEffectiveRegion r u_tr := by
  intro η ⟨hη, hor⟩
  rw [mem_combinedEffectiveRegion_iff_treatedReprodNumber_lt_one r hu hη,
    treatedReprodNumber_eq_mul_reprodNumber, reprodNumber_eq_div_criticalTargetCells]
  have hUc := criticalTargetCells_pos r
  have hR_pos : 0 < u_tr / criticalTargetCells r := div_pos hu hUc
  have h1_pos : 0 < 1 - η.1 := sub_pos.mpr hη.1.2
  have h2_pos : 0 < 1 - η.2 := sub_pos.mpr hη.2.2
  have h1_le : 1 - η.1 ≤ 1 := by linarith [hη.1.1]
  have h2_le : 1 - η.2 ≤ 1 := by linarith [hη.2.1]
  rcases hor with hβ | hp
  · rw [criticalInhibitBeta_eq_criticalInhibitP, criticalInhibitP_eq_one_sub_div] at hβ
    have hlt : 1 - η.1 < criticalTargetCells r / u_tr := by linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2_le h1_pos.le)
      hR_pos.le).trans_lt ((mul_lt_mul_of_pos_right (by simpa using hlt) hR_pos).trans_eq
        (by field_simp [hu.ne', hUc.ne']))
  · rw [criticalInhibitP_eq_one_sub_div] at hp
    have hlt : 1 - η.2 < criticalTargetCells r / u_tr := by linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_le h2_pos.le)
      hR_pos.le).trans_lt ((mul_lt_mul_of_pos_right (by simpa using hlt) hR_pos).trans_eq
        (by field_simp [hu.ne', hUc.ne']))

/-- Partition of `combinedEffectiveRegion r u_tr` into `singleDrugEffectiveRegion r u_tr` and
`synergisticEffectiveRegion r u_tr` for `0 < u_tr`. -/
theorem singleDrug_union_synergistic_eq_combinedEffectiveRegion (r : TargetCellRates)
    {u_tr : ℝ} (hu : 0 < u_tr) :
    singleDrugEffectiveRegion r u_tr ∪ synergisticEffectiveRegion r u_tr =
      combinedEffectiveRegion r u_tr := by
  ext η; constructor
  · rintro (h | h)
    · exact singleDrugEffectiveRegion_subset_combinedEffectiveRegion r hu h
    · exact h.1
  · intro h
    by_cases h1 : criticalInhibitBeta r u_tr < η.1 ∨ criticalInhibitP r u_tr < η.2
    · exact Or.inl ⟨h.1, h1⟩
    · push Not at h1; exact Or.inr ⟨h, h1⟩

/-- Disjointness of `singleDrugEffectiveRegion r u_tr` and `synergisticEffectiveRegion r u_tr`. -/
theorem disjoint_singleDrug_synergistic (r : TargetCellRates) (u_tr : ℝ) :
    Disjoint (singleDrugEffectiveRegion r u_tr) (synergisticEffectiveRegion r u_tr) := by
  refine Set.disjoint_left.mpr fun η hs hsyn ↦ ?_
  rcases hs.2 with hβ | hp <;> linarith [hsyn.2.1, hsyn.2.2]

/-- Whenever `criticalTargetCells r < u_tr`, there exists a strictly synergistic pair
`η ∈ combinedEffectiveRegion r u_tr` with `0 < η.1 < criticalInhibitBeta r u_tr` and
`0 < η.2 < criticalInhibitP r u_tr`. -/
theorem exists_strict_synergistic_mem_combinedEffectiveRegion (r : TargetCellRates)
    {u_tr : ℝ} (hu : criticalTargetCells r < u_tr) :
    ∃ η ∈ combinedEffectiveRegion r u_tr,
      0 < η.1 ∧ η.1 < criticalInhibitBeta r u_tr ∧
        0 < η.2 ∧ η.2 < criticalInhibitP r u_tr := by
  have hu_pos : 0 < u_tr := (criticalTargetCells_pos r).trans hu
  set R := reprodNumber r u_tr
  have hR : 1 < R := (one_lt_reprodNumber_iff r u_tr).mp hu
  have hR_pos : 0 < R := zero_lt_one.trans hR
  set η₀ := (R - 1) / (R + 1)
  have hR1_pos : 0 < R + 1 := by linarith
  have hη_pos : 0 < η₀ := div_pos (sub_pos.mpr hR) hR1_pos
  have hη_lt_crit : η₀ < criticalInhibitP r u_tr := by
    rw [criticalInhibitP_eq_one_sub_div, show 1 - criticalTargetCells r / u_tr = (R - 1) / R by
      dsimp [R]; rw [reprodNumber_eq_div_criticalTargetCells]
      field_simp [hu_pos.ne', (criticalTargetCells_pos r).ne']]
    exact div_lt_div_of_pos_left (sub_pos.mpr hR) hR_pos (by linarith)
  have hη_lt_one : η₀ < 1 := hη_lt_crit.trans (criticalInhibitP_lt_one r hu_pos)
  have hbox : (η₀, η₀) ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 :=
    ⟨⟨hη_pos.le, hη_lt_one⟩, ⟨hη_pos.le, hη_lt_one⟩⟩
  have hmem : (η₀, η₀) ∈ combinedEffectiveRegion r u_tr := by
    rw [mem_combinedEffectiveRegion_iff_treatedReprodNumber_lt_one r hu_pos hbox,
      treatedReprodNumber_eq_mul_reprodNumber]
    change (1 - η₀) * (1 - η₀) * R < 1
    have h1η : 1 - η₀ = 2 / (R + 1) := by dsimp [η₀]; field_simp [hR1_pos.ne']; ring
    rw [h1η, show 2 / (R + 1) * (2 / (R + 1)) * R = 4 * R / (R + 1) ^ 2 by
      field_simp [hR1_pos.ne']; ring, div_lt_one (sq_pos_of_pos hR1_pos)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hR)]
  exact ⟨(η₀, η₀), hmem, hη_pos, by rwa [criticalInhibitBeta_eq_criticalInhibitP],
    hη_pos, hη_lt_crit⟩

/-- Concrete verification on `combinedBenchmarkRates` (`β = 0.5, δ = 0.2, p = 2, c = 5`) at
`u_tr = 3`: `criticalTargetCells = 1`, standalone thresholds equal `2 / 3`, and `(0.5, 0.5)` lies
in the strict synergistic effective region with `treatedReprodNumber = 3 / 4 < 1`. -/
theorem combinedBenchmark_synergistic_half_half :
    criticalTargetCells combinedBenchmarkRates = 1 ∧
      criticalInhibitBeta combinedBenchmarkRates 3 = 2 / 3 ∧
      criticalInhibitP combinedBenchmarkRates 3 = 2 / 3 ∧
      treatedReprodNumber combinedBenchmarkRates 3 0.5 0.5 = 3 / 4 ∧
      (0.5 : ℝ) < criticalInhibitBeta combinedBenchmarkRates 3 ∧
      ((0.5 : ℝ), (0.5 : ℝ)) ∈ combinedEffectiveRegion combinedBenchmarkRates 3 ∧
      ((0.5 : ℝ), (0.5 : ℝ)) ∈ synergisticEffectiveRegion combinedBenchmarkRates 3 ∧
      ((0.5 : ℝ), (0.5 : ℝ)) ∉ singleDrugEffectiveRegion combinedBenchmarkRates 3 := by
  refine ⟨by rw [criticalTargetCells_def]; norm_num, by rw [criticalInhibitBeta_def]; norm_num,
    by rw [criticalInhibitP_def]; norm_num, by rw [treatedReprodNumber_def]; norm_num,
    by rw [criticalInhibitBeta_def]; norm_num, by rw [mem_combinedEffectiveRegion_iff]; norm_num,
    ?_, ?_⟩
  · rw [mem_synergisticEffectiveRegion_iff, mem_combinedEffectiveRegion_iff,
      criticalInhibitBeta_def, criticalInhibitP_def]; norm_num
  · rw [mem_singleDrugEffectiveRegion_iff, criticalInhibitBeta_def, criticalInhibitP_def]; norm_num

/-! ### Section 6 Infection-Related Metrics and Peak-Load Identities (`ms.tex` lines 758–846) -/

/-- Viral-load reduction at time-to-peak relative to the untreated peak viral load:
`ΔV = v_peak - v_peak_tr`. -/
def peakViralReduction (v_peak v_peak_tr : ℝ) : ℝ := v_peak - v_peak_tr

/-- Definitional unfolding of `peakViralReduction`. -/
theorem peakViralReduction_def (v_peak v_peak_tr : ℝ) :
    peakViralReduction v_peak v_peak_tr = v_peak - v_peak_tr := by rfl

/-- Duration of infection `DI`: real Lebesgue measure of the forward time set `{t ≥ 0 | DL < V t}`
spent above detection limit `DL`. -/
noncomputable def infectionDuration (DL : ℝ) (V : ℝ → ℝ) : ℝ :=
  Measure.real volume {t : ℝ | 0 ≤ t ∧ DL < V t}

/-- Definitional unfolding of `infectionDuration`. -/
theorem infectionDuration_def (DL : ℝ) (V : ℝ → ℝ) :
    infectionDuration DL V = Measure.real volume {t : ℝ | 0 ≤ t ∧ DL < V t} := by rfl

/-- Nonnegativity of `infectionDuration DL V`. -/
theorem infectionDuration_nonneg (DL : ℝ) (V : ℝ → ℝ) : 0 ≤ infectionDuration DL V :=
  measureReal_nonneg

/-- Finiteness of the superlevel time set `{t ≥ 0 | DL < V t}` whenever `0 < DL` and `V(t) → 0`
as `t → +∞` (guarding `Measure.real` against `∞.toReal = 0`). -/
theorem measure_infectionDuration_set_lt_top {DL : ℝ} (hDL : 0 < DL) {V : ℝ → ℝ}
    (hlim : Tendsto V atTop (𝓝 0)) :
    volume {t : ℝ | 0 ≤ t ∧ DL < V t} < ⊤ := by
  obtain ⟨T, hT⟩ := (hlim.eventually (Iio_mem_nhds hDL)).exists_forall_of_atTop
  have hsub : {t : ℝ | 0 ≤ t ∧ DL < V t} ⊆ Icc 0 (max T 0) := fun t ⟨ht0, hVt⟩ ↦
    ⟨ht0, le_of_not_gt fun hgt ↦ (hT t ((le_max_left T 0).trans hgt.le)).not_gt hVt⟩
  exact (measure_mono hsub).trans_lt measure_Icc_lt_top

/-- Monotonicity of `infectionDuration` with respect to pointwise viral-load comparison on `[0, ∞)`
when the larger superlevel set has finite Lebesgue measure. -/
theorem infectionDuration_mono {DL : ℝ} {V₁ V₂ : ℝ → ℝ}
    (hle : ∀ t ≥ 0, V₁ t ≤ V₂ t) (hfin : volume {t : ℝ | 0 ≤ t ∧ DL < V₂ t} < ⊤) :
    infectionDuration DL V₁ ≤ infectionDuration DL V₂ := by
  rw [infectionDuration_def, infectionDuration_def]
  exact measureReal_mono (fun t ⟨ht0, hlt⟩ ↦ ⟨ht0, hlt.trans_le (hle t ht0)⟩) hfin.ne

/-- Monotonicity of `infectionDuration` for positive detection limit `0 < DL` when `V₁ ≤ V₂` on
`[0, ∞)` and `V₂(t) → 0` as `t → +∞`. -/
theorem infectionDuration_mono_of_tendsto_zero {DL : ℝ} (hDL : 0 < DL) {V₁ V₂ : ℝ → ℝ}
    (hle : ∀ t ≥ 0, V₁ t ≤ V₂ t) (hlim : Tendsto V₂ atTop (𝓝 0)) :
    infectionDuration DL V₁ ≤ infectionDuration DL V₂ :=
  infectionDuration_mono hle (measure_infectionDuration_set_lt_top hDL hlim)

/-- Antitonicity of `infectionDuration` in the detection limit `DL` when the lower-threshold
superlevel set has finite measure. -/
theorem infectionDuration_anti_detectionLimit {DL₁ DL₂ : ℝ} (hDL : DL₁ ≤ DL₂) {V : ℝ → ℝ}
    (hfin : volume {t : ℝ | 0 ≤ t ∧ DL₁ < V t} < ⊤) :
    infectionDuration DL₂ V ≤ infectionDuration DL₁ V := by
  rw [infectionDuration_def, infectionDuration_def]
  exact measureReal_mono (fun _ ⟨ht0, hlt⟩ ↦ ⟨ht0, hDL.trans_lt hlt⟩) hfin.ne

/-- Quasi-steady-state peak viral load expressed as a function of the treated reproduction number
`R_tr`: `v_tr + (δ / β) * (R_tr - log R_tr - 1)`. -/
noncomputable def qssPeakLoadOfReprod (r : TargetCellRates) (v_tr R_tr : ℝ) : ℝ :=
  v_tr + (r.delta / r.beta) * (R_tr - Real.log R_tr - 1)

/-- Definitional unfolding of `qssPeakLoadOfReprod`. -/
theorem qssPeakLoadOfReprod_def (r : TargetCellRates) (v_tr R_tr : ℝ) :
    qssPeakLoadOfReprod r v_tr R_tr =
      v_tr + (r.delta / r.beta) * (R_tr - Real.log R_tr - 1) := by rfl

/-- Exact bridge identifying the QSS peak viral load under replication inhibition
`r_tr = r.inhibit 0 η_p zero_lt_one hp` with `qssPeakLoadOfReprod r v_tr (reprodNumber r_tr u_tr)`
whenever `1 < reprodNumber r_tr u_tr` and `0 < v_tr`. -/
theorem qss_virusLoad_at_peak_inhibit_eq_qssPeakLoadOfReprod (r : TargetCellRates)
    {u_tr v_tr η_p : ℝ} (hp : η_p < 1) (hv : 0 < v_tr)
    (hR : 1 < reprodNumber (r.inhibit 0 η_p zero_lt_one hp) u_tr) :
    let r_tr := r.inhibit 0 η_p zero_lt_one hp
    qssSol r_tr (qssMkState u_tr v_tr) (qssPeakTime r_tr u_tr v_tr) 1 =
      qssPeakLoadOfReprod r v_tr (reprodNumber r_tr u_tr) := by
  intro r_tr
  have hu : criticalTargetCells r_tr < u_tr := (one_lt_reprodNumber_iff r_tr u_tr).mpr hR
  rw [qss_virusLoad_at_peak r_tr hu hv, qssPeakLoadOfReprod_def]
  have hdβ : r_tr.delta / r_tr.beta = r.delta / r.beta := by dsimp [r_tr]; simp
  have hpu : (r_tr.p / r_tr.c) * u_tr = (r.delta / r.beta) * reprodNumber r_tr u_tr := by
    rw [reprodNumber_def]; dsimp [r_tr]; simp only [sub_zero, mul_one]
    field_simp [r.beta_pos.ne', r.delta_pos.ne', r.c_pos.ne']
  rw [hdβ, hpu]; ring

/-- Exact derivative of `R_tr ↦ qssPeakLoadOfReprod r v_tr R_tr` for `0 < R_tr`:
`∂V_peak / ∂R_tr = (δ / β) * (1 - 1 / R_tr)`. -/
theorem hasDerivAt_qssPeakLoadOfReprod (r : TargetCellRates) (v_tr : ℝ) {R_tr : ℝ}
    (hR : 0 < R_tr) :
    HasDerivAt (qssPeakLoadOfReprod r v_tr) ((r.delta / r.beta) * (1 - 1 / R_tr)) R_tr := by
  rw [funext (qssPeakLoadOfReprod_def r v_tr)]
  have hd : HasDerivAt (fun x : ℝ ↦ x - Real.log x - 1) (1 - 1 / R_tr) R_tr := by
    simpa [one_div] using ((hasDerivAt_id' R_tr).fun_sub (Real.hasDerivAt_log hR.ne')).sub_const 1
  exact (hd.const_mul (r.delta / r.beta)).const_add v_tr

/-- Strict monotonicity of `R_tr ↦ qssPeakLoadOfReprod r v_tr R_tr` on `[1, ∞)`. -/
theorem qssPeakLoadOfReprod_strictMonoOn (r : TargetCellRates) (v_tr : ℝ) :
    StrictMonoOn (qssPeakLoadOfReprod r v_tr) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ fun R hR ↦ ?_
  · rw [show qssPeakLoadOfReprod r v_tr =
        fun R ↦ v_tr + (r.delta / r.beta) * (R - Real.log R - 1) from rfl]
    refine continuousOn_const.add (continuousOn_const.mul ((continuousOn_id.sub
      (Real.continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans_le hx).ne')).sub
        continuousOn_const))
  · rw [interior_Ici] at hR
    have hR_pos : 0 < R := zero_lt_one.trans hR
    rw [(hasDerivAt_qssPeakLoadOfReprod r v_tr hR_pos).deriv]
    exact mul_pos (div_pos r.delta_pos r.beta_pos) (sub_pos.mpr ((div_lt_one hR_pos).mpr hR))

/-- Strict monotonicity of the QSS peak viral reduction `ΔV` as a function of replication
inhibition `η_p` on `{η_p < 1 | 1 < treatedReprodNumber r u_tr 0 η_p}`. -/
theorem peakViralReduction_qss_strictMonoOn_inhibitP (r : TargetCellRates)
    (v_peak u_tr v_tr : ℝ) :
    StrictMonoOn
      (fun η_p ↦ peakViralReduction v_peak
        (qssPeakLoadOfReprod r v_tr (treatedReprodNumber r u_tr 0 η_p)))
      {η_p : ℝ | η_p < 1 ∧ 1 < treatedReprodNumber r u_tr 0 η_p} := by
  intro η₁ ⟨hη₁, hR₁⟩ η₂ ⟨hη₂, hR₂⟩ hlt; dsimp only
  have hR_pos : 0 < reprodNumber r u_tr := by
    rw [treatedReprodNumber_eq_mul_reprodNumber, sub_zero, one_mul] at hR₂
    exact pos_of_mul_pos_right (zero_lt_one.trans hR₂) (sub_pos.mpr hη₂).le
  have hR_lt : treatedReprodNumber r u_tr 0 η₂ < treatedReprodNumber r u_tr 0 η₁ := by
    rw [treatedReprodNumber_eq_mul_reprodNumber, treatedReprodNumber_eq_mul_reprodNumber,
      sub_zero, one_mul, one_mul]
    exact mul_lt_mul_of_pos_right (by linarith) hR_pos
  have hv_lt := qssPeakLoadOfReprod_strictMonoOn r v_tr hR₂.le hR₁.le hR_lt
  rw [peakViralReduction_def, peakViralReduction_def]; linarith

/-- Explicit algebraic form of `qssPeakLoadOfReprod (r.inhibit η_β η_p hβ hp) v_tr R_tr`. -/
theorem qssPeakLoadOfReprod_inhibit_eq (r : TargetCellRates) {v_tr R_tr η_β η_p : ℝ}
    (hβ : η_β < 1) (hp : η_p < 1) :
    qssPeakLoadOfReprod (r.inhibit η_β η_p hβ hp) v_tr R_tr =
      v_tr + (r.delta / (r.beta * (1 - η_β))) * (R_tr - Real.log R_tr - 1) := by
  rw [qssPeakLoadOfReprod_def, TargetCellRates.inhibit_delta, TargetCellRates.inhibit_beta]

/-- Exact bridge identifying the QSS peak viral load under combined inhibition
`r_tr = r.inhibit η_β η_p hβ hp` with
`qssPeakLoadOfReprod r_tr v_tr (treatedReprodNumber r u_tr η_β η_p)` whenever
`1 < treatedReprodNumber r u_tr η_β η_p` and `0 < v_tr`. -/
theorem qss_virusLoad_at_peak_inhibit_eq (r : TargetCellRates)
    {u_tr v_tr η_β η_p : ℝ} (hβ : η_β < 1) (hp : η_p < 1) (hv : 0 < v_tr)
    (hR : 1 < treatedReprodNumber r u_tr η_β η_p) :
    let r_tr := r.inhibit η_β η_p hβ hp
    qssSol r_tr (qssMkState u_tr v_tr) (qssPeakTime r_tr u_tr v_tr) 1 =
      qssPeakLoadOfReprod r_tr v_tr (treatedReprodNumber r u_tr η_β η_p) := by
  intro r_tr
  have hR' : 1 < reprodNumber r_tr u_tr := by rwa [reprodNumber_inhibit]
  have hu : criticalTargetCells r_tr < u_tr := (one_lt_reprodNumber_iff r_tr u_tr).mpr hR'
  rw [qss_virusLoad_at_peak r_tr hu hv, qssPeakLoadOfReprod_def,
    ← reprodNumber_inhibit r u_tr η_β η_p hβ hp]
  have hpu : (r_tr.p / r_tr.c) * u_tr = (r_tr.delta / r_tr.beta) * reprodNumber r_tr u_tr := by
    rw [reprodNumber_def]
    field_simp [r_tr.beta_pos.ne', r_tr.delta_pos.ne', r_tr.c_pos.ne']
  rw [hpu]; ring

private theorem strictMonoOn_scaledPeakLoad {R_p : ℝ} (hRp : 0 < R_p) :
    StrictMonoOn (fun a : ℝ ↦ R_p - (1 + Real.log (a * R_p)) / a) (Ici (1 / R_p)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (1 / R_p)) ?_ fun a ha ↦ ?_
  · refine continuousOn_const.sub (ContinuousOn.div ?_ continuousOn_id fun a ha ↦ ?_)
    · refine continuousOn_const.add (Real.continuousOn_log.comp
        (continuousOn_id.mul continuousOn_const) fun a ha ↦ ?_)
      exact (mul_pos ((one_div_pos.mpr hRp).trans_le ha) hRp).ne'
    · exact ((one_div_pos.mpr hRp).trans_le ha).ne'
  · rw [interior_Ici] at ha
    have ha' : 1 / R_p < a := ha
    have ha_pos : 0 < a := (one_div_pos.mpr hRp).trans ha'
    have haRp : 1 < a * R_p := by rwa [one_div, inv_lt_iff_one_lt_mul₀ hRp] at ha'
    have hd_mul : HasDerivAt (fun x : ℝ ↦ x * R_p) R_p a := by
      simpa using (hasDerivAt_id' a).mul_const R_p
    have hd_num : HasDerivAt (fun x : ℝ ↦ 1 + Real.log (x * R_p)) (R_p / (a * R_p)) a :=
      (hd_mul.log (zero_lt_one.trans haRp).ne').const_add 1
    have hd_num' : HasDerivAt (fun x : ℝ ↦ 1 + Real.log (x * R_p)) a⁻¹ a :=
      hd_num.congr_deriv (by field_simp [ha_pos.ne', hRp.ne'])
    have hd_div := hd_num'.fun_div (hasDerivAt_id' a) ha_pos.ne'
    have hd_full :
        HasDerivAt (fun x : ℝ ↦ R_p - (1 + Real.log (x * R_p)) / x)
          (Real.log (a * R_p) / a ^ 2) a := by
      refine ((hasDerivAt_const a R_p).sub hd_div).congr_deriv ?_
      field_simp [ha_pos.ne']; ring
    rw [hd_full.deriv]
    exact div_pos (Real.log_pos haRp) (sq_pos_of_pos ha_pos)

/-- Strict monotonicity of the QSS peak viral reduction `ΔV` with respect to replication
inhibition `η_p` for any fixed infection inhibition `η_β < 1` on
`{η_p < 1 | 1 < treatedReprodNumber r u_tr η_β η_p}`. -/
theorem peakViralReduction_qss_strictMonoOn_inhibitP_of_inhibitBeta (r : TargetCellRates)
    (v_peak u_tr v_tr : ℝ) {η_β : ℝ} (hβ : η_β < 1) :
    StrictMonoOn
      (fun η_p ↦ peakViralReduction v_peak
        (qssPeakLoadOfReprod (r.inhibit η_β 0 hβ zero_lt_one) v_tr
          (treatedReprodNumber r u_tr η_β η_p)))
      {η_p : ℝ | η_p < 1 ∧ 1 < treatedReprodNumber r u_tr η_β η_p} := by
  intro η₁ ⟨hη₁, hR₁⟩ η₂ ⟨hη₂, hR₂⟩ hlt; dsimp only
  have h1β : 0 < 1 - η_β := sub_pos.mpr hβ
  have hR_pos : 0 < reprodNumber r u_tr := by
    rw [treatedReprodNumber_eq_mul_reprodNumber] at hR₂
    exact pos_of_mul_pos_right (zero_lt_one.trans hR₂) (mul_pos h1β (sub_pos.mpr hη₂)).le
  have hR_lt : treatedReprodNumber r u_tr η_β η₂ < treatedReprodNumber r u_tr η_β η₁ := by
    rw [treatedReprodNumber_eq_mul_reprodNumber, treatedReprodNumber_eq_mul_reprodNumber]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith) h1β) hR_pos
  have hv_lt :=
    qssPeakLoadOfReprod_strictMonoOn (r.inhibit η_β 0 hβ zero_lt_one) v_tr hR₂.le hR₁.le hR_lt
  rw [peakViralReduction_def, peakViralReduction_def]; linarith

/-- Increasing infection-rate inhibition `η_β₁ < η_β₂` at fixed `η_p < 1` strictly reduces
`qssPeakLoadOfReprod` whenever `1 < treatedReprodNumber r u_tr η_β₂ η_p`. -/
theorem qssPeakLoadOfReprod_inhibitBeta_lt (r : TargetCellRates) (v_tr : ℝ)
    {u_tr η_β1 η_β2 η_p : ℝ} (hβ₁ : η_β1 < 1) (hβ₂ : η_β2 < 1) (hp : η_p < 1)
    (hlt : η_β1 < η_β2) (hR₂ : 1 < treatedReprodNumber r u_tr η_β2 η_p) :
    qssPeakLoadOfReprod (r.inhibit η_β2 η_p hβ₂ hp) v_tr
        (treatedReprodNumber r u_tr η_β2 η_p) <
      qssPeakLoadOfReprod (r.inhibit η_β1 η_p hβ₁ hp) v_tr
        (treatedReprodNumber r u_tr η_β1 η_p) := by
  have h1β₂ : 0 < 1 - η_β2 := sub_pos.mpr hβ₂
  let R_p := (1 - η_p) * reprodNumber r u_tr
  have hR₂' : 1 < (1 - η_β2) * R_p := by
    dsimp [R_p]; rw [← mul_assoc]; rwa [← treatedReprodNumber_eq_mul_reprodNumber]
  have hRp_pos : 0 < R_p := pos_of_mul_pos_right (zero_lt_one.trans hR₂') h1β₂.le
  have hm₁ : 1 / R_p ≤ 1 - η_β1 :=
    (div_le_iff₀ hRp_pos).mpr (by nlinarith [hR₂', hRp_pos])
  have hm₂ : 1 / R_p ≤ 1 - η_β2 := (div_le_iff₀ hRp_pos).mpr hR₂'.le
  have hmono := strictMonoOn_scaledPeakLoad hRp_pos hm₂ hm₁ (by linarith : 1 - η_β2 < 1 - η_β1)
  have hrew : ∀ (η : ℝ) (hη : η < 1),
      qssPeakLoadOfReprod (r.inhibit η η_p hη hp) v_tr (treatedReprodNumber r u_tr η η_p) =
        v_tr + (r.delta / r.beta) * (R_p - (1 + Real.log ((1 - η) * R_p)) / (1 - η)) := by
    intro η hη
    rw [qssPeakLoadOfReprod_inhibit_eq, treatedReprodNumber_eq_mul_reprodNumber]
    have h1η : 1 - η ≠ 0 := (sub_pos.mpr hη).ne'
    dsimp [R_p]; field_simp [r.beta_pos.ne', h1η]; ring
  rw [hrew η_β2 hβ₂, hrew η_β1 hβ₁]
  dsimp only at hmono
  linarith [mul_lt_mul_of_pos_left hmono (div_pos r.delta_pos r.beta_pos)]

/-- Strict monotonicity of the QSS peak viral reduction `ΔV` with respect to infection-rate
inhibition `η_β` for any fixed replication inhibition `η_p < 1` on
`{η_β < 1 | 1 < treatedReprodNumber r u_tr η_β η_p}`. -/
theorem peakViralReduction_qss_strictMonoOn_inhibitBeta (r : TargetCellRates)
    (v_peak u_tr v_tr : ℝ) {η_p : ℝ} (hp : η_p < 1) :
    StrictMonoOn
      (fun η_β ↦ peakViralReduction v_peak
        (v_tr + (r.delta / (r.beta * (1 - η_β))) *
          (treatedReprodNumber r u_tr η_β η_p -
            Real.log (treatedReprodNumber r u_tr η_β η_p) - 1)))
      {η_β : ℝ | η_β < 1 ∧ 1 < treatedReprodNumber r u_tr η_β η_p} := by
  intro η₁ ⟨hη₁, _⟩ η₂ ⟨hη₂, hR₂⟩ hlt; dsimp only
  have hpeak := qssPeakLoadOfReprod_inhibitBeta_lt r v_tr hη₁ hη₂ hp hlt hR₂
  rw [qssPeakLoadOfReprod_inhibit_eq, qssPeakLoadOfReprod_inhibit_eq] at hpeak
  rw [peakViralReduction_def, peakViralReduction_def]; linarith

/-- General combined-treatment peak-load reduction in the sub-threshold QSS regime: for any
`(η_β, η_p) ∈ [0, 1)^2 \ {(0, 0)}` with `1 < treatedReprodNumber r u_tr η_β η_p`,
`qssPeakLoadOfReprod (r.inhibit η_β η_p hβ hp) v_tr (treatedReprodNumber r u_tr η_β η_p)` is
strictly smaller than the untreated `qssPeakLoadOfReprod r v_tr (reprodNumber r u_tr)`. -/
theorem qssPeakLoadOfReprod_inhibit_lt (r : TargetCellRates) {u_tr v_tr η_β η_p : ℝ}
    (hβ0 : 0 ≤ η_β) (hβ : η_β < 1) (hp0 : 0 ≤ η_p) (hp : η_p < 1) (hpos : 0 < η_β ∨ 0 < η_p)
    (hR : 1 < treatedReprodNumber r u_tr η_β η_p) :
    qssPeakLoadOfReprod (r.inhibit η_β η_p hβ hp) v_tr (treatedReprodNumber r u_tr η_β η_p) <
      qssPeakLoadOfReprod r v_tr (reprodNumber r u_tr) := by
  have h1β : 0 < 1 - η_β := sub_pos.mpr hβ
  have h1p : 0 < 1 - η_p := sub_pos.mpr hp
  have h1p_le : 1 - η_p ≤ 1 := by linarith
  have hR_untr_pos : 0 < reprodNumber r u_tr := by
    rw [treatedReprodNumber_eq_mul_reprodNumber] at hR
    exact pos_of_mul_pos_right (zero_lt_one.trans hR) (mul_pos h1β h1p).le
  have hRβ_ge : treatedReprodNumber r u_tr η_β η_p ≤ treatedReprodNumber r u_tr η_β 0 := by
    rw [treatedReprodNumber_eq_mul_reprodNumber, treatedReprodNumber_eq_mul_reprodNumber,
      sub_zero, mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h1β.le h1p_le) hR_untr_pos.le
  have h1_lt_Rβ : 1 < treatedReprodNumber r u_tr η_β 0 := hR.trans_le hRβ_ge
  have hsame : ∀ R : ℝ,
      qssPeakLoadOfReprod (r.inhibit η_β η_p hβ hp) v_tr R =
        qssPeakLoadOfReprod (r.inhibit η_β 0 hβ zero_lt_one) v_tr R := fun R ↦ by
    rw [qssPeakLoadOfReprod_inhibit_eq, qssPeakLoadOfReprod_inhibit_eq]
  have heq0 :
      qssPeakLoadOfReprod (r.inhibit 0 0 zero_lt_one zero_lt_one) v_tr
          (treatedReprodNumber r u_tr 0 0) =
        qssPeakLoadOfReprod r v_tr (reprodNumber r u_tr) := by
    rw [TargetCellRates.inhibit_zero_zero, treatedReprodNumber_eq_mul_reprodNumber, sub_zero,
      one_mul, one_mul]
  have hstep1 :
      qssPeakLoadOfReprod (r.inhibit η_β η_p hβ hp) v_tr (treatedReprodNumber r u_tr η_β η_p) ≤
        qssPeakLoadOfReprod (r.inhibit η_β 0 hβ zero_lt_one) v_tr
          (treatedReprodNumber r u_tr η_β 0) := by
    rw [hsame]
    exact (qssPeakLoadOfReprod_strictMonoOn (r.inhibit η_β 0 hβ zero_lt_one) v_tr).monotoneOn
      hR.le h1_lt_Rβ.le hRβ_ge
  have hstep2 :
      qssPeakLoadOfReprod (r.inhibit η_β 0 hβ zero_lt_one) v_tr
          (treatedReprodNumber r u_tr η_β 0) ≤
        qssPeakLoadOfReprod r v_tr (reprodNumber r u_tr) := by
    rcases hβ0.eq_or_lt with hβ_zero | hβ_pos
    · subst hβ_zero
      rw [TargetCellRates.inhibit_zero_zero, treatedReprodNumber_eq_mul_reprodNumber, sub_zero,
        one_mul, one_mul]
    · have hlt2 :=
        qssPeakLoadOfReprod_inhibitBeta_lt r v_tr zero_lt_one hβ zero_lt_one hβ_pos h1_lt_Rβ
      rw [heq0] at hlt2
      exact hlt2.le
  rcases hpos with hβ_pos | hp_pos
  · have hlt2 :=
      qssPeakLoadOfReprod_inhibitBeta_lt r v_tr zero_lt_one hβ zero_lt_one hβ_pos h1_lt_Rβ
    rw [heq0] at hlt2
    exact hstep1.trans_lt hlt2
  · have hlt_R : treatedReprodNumber r u_tr η_β η_p < treatedReprodNumber r u_tr η_β 0 := by
      rw [treatedReprodNumber_eq_mul_reprodNumber, treatedReprodNumber_eq_mul_reprodNumber,
        sub_zero, mul_one]
      exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right h1β (by linarith)) hR_untr_pos
    have hlt1 :
        qssPeakLoadOfReprod (r.inhibit η_β η_p hβ hp) v_tr (treatedReprodNumber r u_tr η_β η_p) <
          qssPeakLoadOfReprod (r.inhibit η_β 0 hβ zero_lt_one) v_tr
            (treatedReprodNumber r u_tr η_β 0) := by
      rw [hsame]
      exact qssPeakLoadOfReprod_strictMonoOn (r.inhibit η_β 0 hβ zero_lt_one) v_tr
        hR.le h1_lt_Rβ.le hlt_R
    exact hlt1.trans_le hstep2

/-- Complete QSS treated-vs-untreated viral peak reduction across `[0, 1)^2 \ {(0, 0)}` and
both super-threshold (`treatedReprodNumber ≤ 1`) and sub-threshold (`1 < treatedReprodNumber`)
regimes: for `criticalTargetCells r < u₀`, `0 < v₀`, and `0 ≤ t_tr < qssPeakTime r u₀ v₀`,
`qssTreatedSol` attains its global peak at `qssTreatedPeakTime`, stays strictly below the
untreated peak viral load `y t_p 1` for all `t ≥ 0`, and yields `0 < ΔV`.
(The analogous peak inequality for the exact non-QSS three-state ODE `\eqref{eq:SysOrigAcutAntiv}`
is observed in Section 6 simulations rather than derived analytically in `ms.tex`.) -/
theorem qss_antiviral_peak_reduction (r : TargetCellRates) {u₀ v₀ t_tr η_β η_p : ℝ}
    (hu₀ : criticalTargetCells r < u₀) (hv₀ : 0 < v₀) (ht_tr : 0 ≤ t_tr)
    (ht_lt : t_tr < qssPeakTime r u₀ v₀) (hβ0 : 0 ≤ η_β) (hβ : η_β < 1)
    (hp0 : 0 ≤ η_p) (hp : η_p < 1) (hpos : 0 < η_β ∨ 0 < η_p) :
    let y := qssSol r (qssMkState u₀ v₀)
    let y_tr := qssTreatedSol r (qssMkState u₀ v₀) t_tr η_β η_p hβ hp
    let t_p := qssPeakTime r u₀ v₀
    let t_p_tr := qssTreatedPeakTime r u₀ v₀ t_tr η_β η_p hβ hp
    (∀ t ≥ 0, y_tr t 1 < y t_p 1) ∧ (∀ t ≥ 0, y_tr t 1 ≤ y_tr t_p_tr 1) ∧
      y_tr t_p_tr 1 < y t_p 1 ∧ 0 < peakViralReduction (y t_p 1) (y_tr t_p_tr 1) := by
  intro y y_tr t_p t_p_tr
  let r_tr := r.inhibit η_β η_p hβ hp
  let u_tr := y t_tr 0
  let v_tr := y t_tr 1
  have hu₀_pos : 0 < u₀ := (criticalTargetCells_pos r).trans hu₀
  have hy₀_act : qssMkState u₀ v₀ ∈ qssActiveSet := by simp [mem_qssActiveSet_iff, hu₀_pos, hv₀]
  have hy₀_st : qssMkState u₀ v₀ ∈ qssStateSet := qssActiveSet_subset_qssStateSet hy₀_act
  have hy : IsQssSol r (qssMkState u₀ v₀) y := (qssSol_spec r hy₀_st).1
  have hytr_act : y t_tr ∈ qssActiveSet := hy.mem_qssActiveSet hy₀_act ht_tr
  have hytr_st : y t_tr ∈ qssStateSet := qssActiveSet_subset_qssStateSet hytr_act
  have hv_tr_pos : 0 < v_tr := (mem_qssActiveSet_iff.mp hytr_act).2
  have htp_pos : 0 < t_p := qssPeakTime_pos r hu₀ hv₀
  have hu_tr_untr : criticalTargetCells r < u_tr := by
    dsimp [u_tr]; rw [← qssSol_targetCells_at_qssPeakTime r hu₀ hv₀]
    exact hy.strictAnti_targetCells hy₀_act ht_tr htp_pos.le ht_lt
  have hpre_lt : ∀ t, 0 ≤ t → t < t_tr → y t 1 < v_tr := fun t ht0 ht_ttr ↦ by
    have hv_cont : ContinuousOn (fun s ↦ y s 1) (Icc 0 t_tr) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn
        (hy.continuousOn.mono Icc_subset_Ici_self)
    have hmono : StrictMonoOn (fun s ↦ y s 1) (Icc 0 t_tr) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 t_tr) hv_cont fun s hs ↦ by
        rw [interior_Icc] at hs
        exact qss_deriv_virusLoad_pos_of_lt r hu₀ hv₀ hs.1 (hs.2.trans ht_lt)
    exact hmono ⟨ht0, ht_ttr.le⟩ ⟨ht_tr, le_rfl⟩ ht_ttr
  have hmain : (∀ t ≥ 0, y_tr t 1 ≤ y_tr t_p_tr 1) ∧ y_tr t_p_tr 1 < y t_p 1 := by
    rcases le_or_gt (treatedReprodNumber r u_tr η_β η_p) 1 with hR_le | hR_gt
    · have hu_le : u_tr ≤ criticalTargetCells r_tr := by
        have hR' : reprodNumber r_tr u_tr ≤ 1 := by rwa [reprodNumber_inhibit]
        rwa [reprodNumber_eq_div_criticalTargetCells,
          div_le_one (criticalTargetCells_pos r_tr)] at hR'
      have hqss0 : qssPeakTime r_tr u_tr v_tr = 0 := by
        classical rw [qssPeakTime_def, dite_eq_right]; exact fun h ↦ not_lt_of_ge hu_le h.1
      have htp_tr_eq : t_p_tr = t_tr := by
        dsimp [t_p_tr]; rw [qssTreatedPeakTime_def]
        exact (congrArg (t_tr + ·) hqss0).trans (add_zero t_tr)
      have hytr_val : y_tr t_p_tr 1 = v_tr := by
        rw [htp_tr_eq]; dsimp [y_tr, v_tr]; rw [qssTreatedSol_at_treatment]
      have hy2 := (qssSol_spec r_tr hytr_st).1
      have hanti2 : StrictAntiOn (fun s ↦ qssSol r_tr (y t_tr) s 1) (Ici 0) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici 0)
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hy2.continuousOn)
          fun s hs ↦ ?_
        rw [interior_Ici] at hs
        have hd := ((hy2.hasDerivAt_coords hs).2).deriv
        rw [hd]
        have hu_s : qssSol r_tr (y t_tr) s 0 < criticalTargetCells r_tr :=
          (hy2.strictAnti_targetCells hytr_act le_rfl hs.le hs).trans_le (by
            simpa [qssSol_zero] using hu_le)
        have hR_lt := (reprodNumber_lt_one_iff r_tr _).mp hu_s
        have hdrift : r_tr.p * r_tr.beta / r_tr.c * qssSol r_tr (y t_tr) s 0 - r_tr.delta =
            (reprodNumber r_tr (qssSol r_tr (y t_tr) s 0) - 1) * r_tr.delta := by
          rw [reprodNumber_def]; field_simp [r_tr.c_pos.ne', r_tr.delta_pos.ne']
        rw [hdrift]
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hR_lt) r_tr.delta_pos)
          (hy2.virusLoad_pos hv_tr_pos hs.le)
      refine ⟨fun t ht0 ↦ ?_, ?_⟩
      · rw [hytr_val]
        rcases lt_or_ge t t_tr with hlt | hge
        · dsimp [y_tr]; rw [qssTreatedSol_of_lt hlt]; exact (hpre_lt t ht0 hlt).le
        · dsimp [y_tr]; rw [qssTreatedSol_of_ge hge]
          rcases eq_or_lt_of_le (sub_nonneg.mpr hge) with heq | hgt
          · rw [← heq, qssSol_zero]
          · exact (hanti2 le_rfl hgt.le hgt).le.trans (by simp [qssSol_zero, v_tr])
      · rw [hytr_val]; exact qss_virusLoad_strictMax_at_peak r hu₀ hv₀ ht_tr ht_lt.ne
    · have hR'_gt : 1 < reprodNumber r_tr u_tr := by rwa [reprodNumber_inhibit]
      have hu_gt : criticalTargetCells r_tr < u_tr := (one_lt_reprodNumber_iff r_tr u_tr).mpr hR'_gt
      have hqss_pos : 0 < qssPeakTime r_tr u_tr v_tr := qssPeakTime_pos r_tr hu_gt hv_tr_pos
      have htp_tr_gt : t_tr < t_p_tr := by
        dsimp [t_p_tr]; rw [qssTreatedPeakTime_def]; exact lt_add_of_pos_right _ hqss_pos
      have hmk_tr : qssMkState u_tr v_tr = y t_tr := by
        dsimp [u_tr, v_tr]; rw [qssMkState_coords]
      have hytr_eq :
          y_tr t_p_tr = qssSol r_tr (qssMkState u_tr v_tr) (qssPeakTime r_tr u_tr v_tr) := by
        dsimp [y_tr]
        rw [qssTreatedSol_of_ge htp_tr_gt.le,
          show t_p_tr - t_tr = qssPeakTime r_tr u_tr v_tr by
            dsimp [t_p_tr]; rw [qssTreatedPeakTime_def]; ring,
          show qssSol r (qssMkState u₀ v₀) t_tr = qssMkState u_tr v_tr from hmk_tr.symm]
      have hglob : ∀ t ≥ 0, y_tr t 1 ≤ y_tr t_p_tr 1 := fun t ht0 ↦ by
        rw [hytr_eq]
        rcases lt_or_ge t t_tr with hlt | hge
        · dsimp [y_tr]; rw [qssTreatedSol_of_lt hlt]
          have hv_lt := hpre_lt t ht0 hlt
          have h0_lt : qssSol r_tr (qssMkState u_tr v_tr) 0 1 <
              qssSol r_tr (qssMkState u_tr v_tr) (qssPeakTime r_tr u_tr v_tr) 1 :=
            qss_virusLoad_strictMax_at_peak r_tr hu_gt hv_tr_pos le_rfl hqss_pos.ne
          simp only [qssSol_zero, qssMkState_apply_one] at h0_lt
          exact (hv_lt.trans h0_lt).le
        · dsimp [y_tr]; rw [qssTreatedSol_of_ge hge,
            show qssSol r (qssMkState u₀ v₀) t_tr = qssMkState u_tr v_tr from hmk_tr.symm]
          rcases eq_or_ne (t - t_tr) (qssPeakTime r_tr u_tr v_tr) with heq | hne
          · rw [heq]
          · exact (qss_virusLoad_strictMax_at_peak r_tr hu_gt hv_tr_pos (sub_nonneg.mpr hge)
              hne).le
      have hpeak_tr_eq : y_tr t_p_tr 1 =
          qssPeakLoadOfReprod r_tr v_tr (treatedReprodNumber r u_tr η_β η_p) := by
        rw [hytr_eq]
        exact qss_virusLoad_at_peak_inhibit_eq r hβ hp hv_tr_pos hR_gt
      have hsplit := qssPeakTime_eq_add_at_treatment r hu₀ hv₀ ht_tr ht_lt
      have htp_untr_pos : 0 < qssPeakTime r u_tr v_tr := qssPeakTime_pos r hu_tr_untr hv_tr_pos
      have hy_shift :=
        IsQssSol.eqOn_qssSol hytr_st (hy.shift ht_tr) htp_untr_pos.le
      have hy_tp_eq : y t_p = qssSol r (qssMkState u_tr v_tr) (qssPeakTime r u_tr v_tr) := by
        have hsum : qssPeakTime r u_tr v_tr + t_tr = t_p := by dsimp [t_p, u_tr, v_tr]; linarith
        simpa [hsum, hmk_tr] using hy_shift
      have hpeak_untr_eq : y t_p 1 = qssPeakLoadOfReprod r v_tr (reprodNumber r u_tr) := by
        rw [hy_tp_eq, qss_virusLoad_at_peak r hu_tr_untr hv_tr_pos, qssPeakLoadOfReprod_def]
        have hpu : (r.p / r.c) * u_tr = (r.delta / r.beta) * reprodNumber r u_tr := by
          rw [reprodNumber_def]; field_simp [r.beta_pos.ne', r.delta_pos.ne', r.c_pos.ne']
        rw [hpu]; ring
      refine ⟨hglob, ?_⟩
      rw [hpeak_tr_eq, hpeak_untr_eq]
      exact qssPeakLoadOfReprod_inhibit_lt r hβ0 hβ hp0 hp hpos hR_gt
  refine ⟨fun t ht0 ↦ (hmain.1 t ht0).trans_lt hmain.2, hmain.1, hmain.2, ?_⟩
  rw [peakViralReduction_def]; linarith

/-- Exact QSS delayed-treatment peak-load difference along `y = qssSol r (qssMkState u₀ v₀)`: for
`0 ≤ t_tr1 < t_tr2` with `criticalTargetCells r_tr < y t_tr2 0`, the peak viral load difference
equals `(r.p * η_p / r.c) * (y t_tr1 0 - y t_tr2 0)`. -/
theorem qss_delayed_peakLoad_sub_eq (r : TargetCellRates) {u₀ v₀ t_tr1 t_tr2 η_p : ℝ}
    (hu₀ : criticalTargetCells r < u₀) (hv₀ : 0 < v₀)
    (ht₁ : 0 ≤ t_tr1) (ht₁₂ : t_tr1 < t_tr2) (hp : η_p < 1)
    (hu₂ : criticalTargetCells (r.inhibit 0 η_p zero_lt_one hp) <
      qssSol r (qssMkState u₀ v₀) t_tr2 0) :
    let y := qssSol r (qssMkState u₀ v₀)
    let r_tr := r.inhibit 0 η_p zero_lt_one hp
    qssSol r_tr (qssMkState (y t_tr2 0) (y t_tr2 1))
        (qssPeakTime r_tr (y t_tr2 0) (y t_tr2 1)) 1 -
      qssSol r_tr (qssMkState (y t_tr1 0) (y t_tr1 1))
        (qssPeakTime r_tr (y t_tr1 0) (y t_tr1 1)) 1 =
      (r.p * η_p / r.c) * (y t_tr1 0 - y t_tr2 0) := by
  intro y r_tr
  have hu₀_pos : 0 < u₀ := (criticalTargetCells_pos r).trans hu₀
  have hy₀_act : qssMkState u₀ v₀ ∈ qssActiveSet := by simp [mem_qssActiveSet_iff, hu₀_pos, hv₀]
  have hy : IsQssSol r (qssMkState u₀ v₀) y :=
    (qssSol_spec r (qssActiveSet_subset_qssStateSet hy₀_act)).1
  have ht₂ : 0 ≤ t_tr2 := ht₁.trans ht₁₂.le
  have hu₁ : criticalTargetCells r_tr < y t_tr1 0 :=
    hu₂.trans (hy.strictAnti_targetCells hy₀_act ht₁ ht₂ ht₁₂)
  have hv₁ : 0 < y t_tr1 1 := hy.virusLoad_pos (by simp [hv₀]) ht₁
  have hv₂ : 0 < y t_tr2 1 := hy.virusLoad_pos (by simp [hv₀]) ht₂
  have hUc_pos := criticalTargetCells_pos r_tr
  have hu₁_pos : 0 < y t_tr1 0 := hUc_pos.trans hu₁
  have hu₂_pos : 0 < y t_tr2 0 := hUc_pos.trans hu₂
  rw [qss_virusLoad_at_peak r_tr hu₂ hv₂, qss_virusLoad_at_peak r_tr hu₁ hv₁]
  have hfi₁ := hy.virusLoad_eq_of_targetCells (by simp [hu₀_pos]) ht₁
  have hfi₂ := hy.virusLoad_eq_of_targetCells (by simp [hu₀_pos]) ht₂
  simp only [qssMkState_apply_zero, qssMkState_apply_one] at hfi₁ hfi₂
  rw [Real.log_div hu₁_pos.ne' hu₀_pos.ne'] at hfi₁
  rw [Real.log_div hu₂_pos.ne' hu₀_pos.ne'] at hfi₂
  have hlog₁ : Real.log (reprodNumber r_tr (y t_tr1 0)) =
      Real.log (y t_tr1 0) - Real.log (criticalTargetCells r_tr) := by
    rw [reprodNumber_eq_div_criticalTargetCells, Real.log_div hu₁_pos.ne' hUc_pos.ne']
  have hlog₂ : Real.log (reprodNumber r_tr (y t_tr2 0)) =
      Real.log (y t_tr2 0) - Real.log (criticalTargetCells r_tr) := by
    rw [reprodNumber_eq_div_criticalTargetCells, Real.log_div hu₂_pos.ne' hUc_pos.ne']
  have hr_tr : r_tr.p = r.p * (1 - η_p) ∧ r_tr.c = r.c ∧
      r_tr.delta = r.delta ∧ r_tr.beta = r.beta := by dsimp [r_tr]; simp
  rw [hfi₁, hfi₂, hlog₁, hlog₂, hr_tr.1, hr_tr.2.1, hr_tr.2.2.1, hr_tr.2.2.2]; ring

/-- Delayed ineffective antiviral initiation (`0 < η_p < 1`) strictly increases the resulting QSS
peak viral load whenever `0 ≤ t_tr1 < t_tr2` and `criticalTargetCells r_tr < y t_tr2 0`. -/
theorem qss_delayed_peakLoad_strictMono (r : TargetCellRates) {u₀ v₀ t_tr1 t_tr2 η_p : ℝ}
    (hu₀ : criticalTargetCells r < u₀) (hv₀ : 0 < v₀)
    (ht₁ : 0 ≤ t_tr1) (ht₁₂ : t_tr1 < t_tr2) (hp₀ : 0 < η_p) (hp : η_p < 1)
    (hu₂ : criticalTargetCells (r.inhibit 0 η_p zero_lt_one hp) <
      qssSol r (qssMkState u₀ v₀) t_tr2 0) :
    let y := qssSol r (qssMkState u₀ v₀)
    let r_tr := r.inhibit 0 η_p zero_lt_one hp
    qssSol r_tr (qssMkState (y t_tr1 0) (y t_tr1 1))
        (qssPeakTime r_tr (y t_tr1 0) (y t_tr1 1)) 1 <
      qssSol r_tr (qssMkState (y t_tr2 0) (y t_tr2 1))
        (qssPeakTime r_tr (y t_tr2 0) (y t_tr2 1)) 1 := by
  intro y r_tr
  have hy₀_act : qssMkState u₀ v₀ ∈ qssActiveSet := by
    simp [mem_qssActiveSet_iff, (criticalTargetCells_pos r).trans hu₀, hv₀]
  have hy : IsQssSol r (qssMkState u₀ v₀) y :=
    (qssSol_spec r (qssActiveSet_subset_qssStateSet hy₀_act)).1
  have hu₂₁ := hy.strictAnti_targetCells hy₀_act ht₁ (ht₁.trans ht₁₂.le) ht₁₂
  have hdiff := qss_delayed_peakLoad_sub_eq r hu₀ hv₀ ht₁ ht₁₂ hp hu₂; dsimp only at hdiff
  linarith [mul_pos (div_pos (mul_pos r.p_pos hp₀) r.c_pos) (sub_pos.mpr hu₂₁)]

/-- Universal strict inequality showing that the delayed-treatment QSS peak-load difference is
strictly smaller than `y t_tr2 1 - y t_tr1 1` for every `0 ≤ t_tr1 < t_tr2` with
`criticalTargetCells r_tr < y t_tr2 0`. -/
theorem qss_delayed_peakLoad_sub_lt_virusLoad_sub (r : TargetCellRates)
    {u₀ v₀ t_tr1 t_tr2 η_p : ℝ}
    (hu₀ : criticalTargetCells r < u₀) (hv₀ : 0 < v₀)
    (ht₁ : 0 ≤ t_tr1) (ht₁₂ : t_tr1 < t_tr2) (hp : η_p < 1)
    (hu₂ : criticalTargetCells (r.inhibit 0 η_p zero_lt_one hp) <
      qssSol r (qssMkState u₀ v₀) t_tr2 0) :
    let y := qssSol r (qssMkState u₀ v₀)
    let r_tr := r.inhibit 0 η_p zero_lt_one hp
    qssSol r_tr (qssMkState (y t_tr2 0) (y t_tr2 1))
        (qssPeakTime r_tr (y t_tr2 0) (y t_tr2 1)) 1 -
      qssSol r_tr (qssMkState (y t_tr1 0) (y t_tr1 1))
        (qssPeakTime r_tr (y t_tr1 0) (y t_tr1 1)) 1 <
      y t_tr2 1 - y t_tr1 1 := by
  intro y r_tr
  have hu₀_pos : 0 < u₀ := (criticalTargetCells_pos r).trans hu₀
  have hy₀_act : qssMkState u₀ v₀ ∈ qssActiveSet := by simp [mem_qssActiveSet_iff, hu₀_pos, hv₀]
  have hy : IsQssSol r (qssMkState u₀ v₀) y :=
    (qssSol_spec r (qssActiveSet_subset_qssStateSet hy₀_act)).1
  have ht₂ : 0 ≤ t_tr2 := ht₁.trans ht₁₂.le
  have hu₂₁ : y t_tr2 0 < y t_tr1 0 := hy.strictAnti_targetCells hy₀_act ht₁ ht₂ ht₁₂
  have hUc_pos := criticalTargetCells_pos r_tr
  have hu₂_pos : 0 < y t_tr2 0 := hUc_pos.trans hu₂
  have hu₁_pos : 0 < y t_tr1 0 := hu₂_pos.trans hu₂₁
  have hdiff := qss_delayed_peakLoad_sub_eq r hu₀ hv₀ ht₁ ht₁₂ hp hu₂
  dsimp only at hdiff; rw [hdiff]
  have hfi₁ := hy.virusLoad_eq_of_targetCells (by simp [hu₀_pos]) ht₁
  have hfi₂ := hy.virusLoad_eq_of_targetCells (by simp [hu₀_pos]) ht₂
  simp only [qssMkState_apply_zero, qssMkState_apply_one] at hfi₁ hfi₂
  have hv_sub : y t_tr2 1 - y t_tr1 1 - (r.p * η_p / r.c) * (y t_tr1 0 - y t_tr2 0) =
      (r.delta / r.beta) * ((y t_tr1 0 - y t_tr2 0) / criticalTargetCells r_tr +
        Real.log (y t_tr2 0 / y t_tr1 0)) := by
    rw [hfi₁, hfi₂, Real.log_div hu₁_pos.ne' hu₀_pos.ne',
      Real.log_div hu₂_pos.ne' hu₀_pos.ne', Real.log_div hu₂_pos.ne' hu₁_pos.ne',
      show criticalTargetCells r_tr = r.c * r.delta / ((r.p * (1 - η_p)) * r.beta) by
        dsimp [r_tr]; rw [criticalTargetCells_def]; simp]
    have h1p : 1 - η_p ≠ 0 := (sub_pos.mpr hp).ne'
    field_simp [r.p_pos.ne', r.c_pos.ne', r.delta_pos.ne', r.beta_pos.ne', h1p]; ring
  have hlog_ge : -((y t_tr1 0 - y t_tr2 0) / y t_tr2 0) ≤ Real.log (y t_tr2 0 / y t_tr1 0) := by
    have hle := Real.log_le_sub_one_of_pos (div_pos hu₁_pos hu₂_pos)
    have hinv : Real.log (y t_tr2 0 / y t_tr1 0) = -Real.log (y t_tr1 0 / y t_tr2 0) := by
      rw [← Real.log_inv, inv_div]
    have hsub : y t_tr1 0 / y t_tr2 0 - 1 = (y t_tr1 0 - y t_tr2 0) / y t_tr2 0 := by
      field_simp [hu₂_pos.ne']
    linarith
  have hdiv_lt := div_lt_div_of_pos_left (sub_pos.mpr hu₂₁) hUc_pos hu₂
  have hpos_gap : 0 < y t_tr2 1 - y t_tr1 1 - (r.p * η_p / r.c) * (y t_tr1 0 - y t_tr2 0) := by
    rw [hv_sub]; exact mul_pos (div_pos r.delta_pos r.beta_pos) (by linarith)
  linarith

/-- Concrete counterexample on `combinedBenchmarkRates` (`u₀ = 3, v₀ = 0.1, η_p = 0.5,
t_tr1 = 0, t_tr2 = 0.5`) verifying `criticalTargetCells r_tr < y 0.5 0` and proving that the
delayed-treatment peak-load difference does not equal `y 0.5 1 - y 0 1`. -/
theorem qss_delayed_peakLoad_sub_ne_virusLoad_sub_counterexample :
    let r := combinedBenchmarkRates
    let y := qssSol r (qssMkState 3 0.1)
    let r_tr := r.inhibit 0 0.5 zero_lt_one (by norm_num)
    criticalTargetCells r_tr < y 0.5 0 ∧
      qssSol r_tr (qssMkState (y 0.5 0) (y 0.5 1))
          (qssPeakTime r_tr (y 0.5 0) (y 0.5 1)) 1 -
        qssSol r_tr (qssMkState (y 0 0) (y 0 1))
          (qssPeakTime r_tr (y 0 0) (y 0 1)) 1 ≠
        y 0.5 1 - y 0 1 := by
  intro r y r_tr
  have hy₀_state : qssMkState (3 : ℝ) 0.1 ∈ qssStateSet := by
    rw [mem_qssStateSet_iff]; simp; norm_num
  have hy : IsQssSol r (qssMkState 3 0.1) y := (qssSol_spec r hy₀_state).1
  have hv_le : ∀ s ∈ Icc (0 : ℝ) 0.5, r.beta * y s 1 ≤ 0.65 := fun s hs ↦ by
    have hb := hy.bounds hy₀_state hs.1
    have hnn := mem_qssStateSet_iff.mp (hy.mem_qssStateSet hy₀_state hs.1)
    dsimp [r] at hb ⊢
    simp only [combinedBenchmarkRates_c, combinedBenchmarkRates_p,
      combinedBenchmarkRates_beta] at hb ⊢; linarith
  have hv_cont : ContinuousOn (fun s ↦ r.beta * y s 1) (Icc 0 0.5) :=
    continuousOn_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn
      (hy.continuousOn.mono Icc_subset_Ici_self))
  have hint_le : ∫ s in (0 : ℝ)..0.5, r.beta * y s 1 ≤ 0.325 := by
    have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 0.5)
      (hv_cont.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
      (intervalIntegrable_const (μ := volume)) hv_le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
  have hu_gt : criticalTargetCells r_tr < y 0.5 0 := by
    rw [show criticalTargetCells r_tr = 2 by
      dsimp [r_tr, r]; rw [criticalTargetCells_def]; simp; norm_num]
    have hexp := hy.targetCells_eq_exp (by norm_num : (0 : ℝ) ≤ 0.5)
    simp only [qssMkState_apply_zero] at hexp
    have hexp_ge : (0.675 : ℝ) ≤ Real.exp (-(∫ s in (0 : ℝ)..0.5, r.beta * y s 1)) :=
      (by linarith [Real.add_one_le_exp (-0.325 : ℝ)] : (0.675 : ℝ) ≤ Real.exp (-0.325)).trans
        (Real.exp_le_exp.mpr (by linarith))
    change (2 : ℝ) < y 0.5 0; rw [hexp]; linarith
  have hu₀_gt : criticalTargetCells r < 3 := by dsimp [r]; rw [criticalTargetCells_def]; norm_num
  exact ⟨hu_gt, (qss_delayed_peakLoad_sub_lt_virusLoad_sub r hu₀_gt (by norm_num) le_rfl
    (by norm_num) (by norm_num) hu_gt).ne⟩

end Papers.arxiv_2012_15585
