module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Beta Critical for the
   Schrodinger Operator with Delta Potential", arXiv:2003.03475 (v1),
   https://arxiv.org/abs/2003.03475. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_03475.TwoDimWeakEigen

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Energy Identity and Variational Lower Bound in 2D

Proof of the global polar energy identity for arbitrary (radial or non-radial) weak `H¹₀`
eigenfunctions `IsCircleDeltaDirichletEigen a β lam u`, together with the sharp logarithmic Hardy
variational lower bound `1 / ((1 + a) * Real.log (1 + a)) < β` for negative eigenvalues
`λ = -k² < 0`.

## Main declarations

* `Papers.arxiv_2003_03475.energy_eq_of_isCircleDeltaDirichletEigen`:
  global energy identity
  `∫_{‖x‖ > 1} (‖∇ u(x)‖² - λ u(x)²) dx = β (1 + a) ∫₀^{2π} u((1 + a) e^{iθ})² dθ`.
* `Papers.arxiv_2003_03475.one_div_add_mul_log_lt_of_isCircleDeltaDirichletEigen`:
  sharp lower bound `1 / ((1 + a) * Real.log (1 + a)) < β` for any weak negative eigenmode.

## Source correspondence

Corresponds to `beta_critical.tex` (`arXiv:2003.03475v1`),
Section 3, establishing the sharp variational lower bound for
`β_{cr}` on the exterior circle delta-potential problem.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Gradient InnerProductSpace Topology Real

namespace Papers.arxiv_2003_03475

private lemma hasGradientAt_mul {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin 2)} (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (f x • g' + g x • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  convert hf.mul hg using 1
  ext v; simp

private lemma integrable_sq_and_grad_sq_of_eigen {a β lam : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsCircleDeltaDirichletEigen a β lam u) :
    IntegrableOn (fun x ↦ u x ^ 2) twoDimExterior ∧
      IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) twoDimExterior := by
  rw [isCircleDeltaDirichletEigen_iff] at hu
  obtain ⟨_, _, hu_lp, hgrad_lp, _⟩ := hu
  exact ⟨(memLp_two_iff_integrable_sq hu_lp.aestronglyMeasurable).mp hu_lp,
    (memLp_two_iff_integrable_sq_norm hgrad_lp.aestronglyMeasurable).mp hgrad_lp⟩

private lemma ae_notMem_circle_and_diffAt {a : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_in : ContDiffOn ℝ 2 u (twoDimInnerAnnulus a))
    (hu_out : ContDiffOn ℝ 2 u (twoDimOuterRegion a)) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂(volume.restrict twoDimExterior),
      x ∈ twoDimExterior ∧ DifferentiableAt ℝ u x := by
  have hsph : ∀ᵐ x ∂(volume.restrict twoDimExterior),
      x ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 + a) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr
      (Measure.addHaar_sphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 (1 + a)))
  filter_upwards [ae_restrict_mem isOpen_twoDimExterior.measurableSet, hsph] with x hx hne
  refine ⟨hx, ?_⟩
  rw [mem_twoDimExterior_iff] at hx
  have hne' : ‖x‖ ≠ 1 + a := fun h ↦
    hne (by simpa [Metric.mem_sphere, dist_zero_right] using h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact (hu_in.contDiffAt ((isOpen_twoDimInnerAnnulus a).mem_nhds
      (mem_twoDimInnerAnnulus_iff.mpr ⟨hx, hlt⟩))).differentiableAt (by norm_num)
  · exact (hu_out.contDiffAt ((isOpen_twoDimOuterRegion a).mem_nhds
      (mem_twoDimOuterRegion_iff.mpr hgt))).differentiableAt (by norm_num)

/-- Global energy identity for any (radial or non-radial) weak `H¹₀` eigenfunction `u` of the
2D exterior Dirichlet circle delta-potential Schrödinger operator:
`∫_{‖x‖ > 1} (‖∇ u(x)‖² - λ u(x)²) dx = β (1 + a) ∫₀^{2π} u((1 + a) e^{iθ})² dθ`. -/
theorem energy_eq_of_isCircleDeltaDirichletEigen {a β lam : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (ha : 0 < a)
    (hu : IsCircleDeltaDirichletEigen a β lam u) :
    ∫ x in twoDimExterior, (‖∇ u x‖ ^ 2 - lam * u x ^ 2) =
      β * (1 + a) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        u (MagneticSchrodinger.polarPoint (1 + a) θ) ^ 2 := by
  have hu0 := hu
  rw [isCircleDeltaDirichletEigen_iff] at hu0
  obtain ⟨hu_cont, hu_one, hu_lp, hgrad_lp, _, hu_c2_in, hu_c2_out, _, _, hu_weak⟩ := hu0
  obtain ⟨c, hc0, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin 2))
  have hcut' : ∀ n : ℕ, ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 2 ψ ∧ range ψ ⊆ Icc 0 1 ∧
        EqOn ψ 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 + a) + n + 1)) ∧
        tsupport ψ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 + a) + n + 2) ∧
        (∀ x, ‖∇ ψ x‖ ≤ c / (((1 + a) + n + 2) - ((1 + a) + n + 1))) := fun n ↦ by
    obtain ⟨ψ, h1, h2, h3, h4, h5, _⟩ := hcut (0 : EuclideanSpace ℝ (Fin 2))
      (r := (1 + a) + n + 1) (R := (1 + a) + n + 2) (by linarith) (by linarith)
    exact ⟨ψ, h1.of_le (by simp), h2, h3, h4, h5⟩
  choose χ hχ_c2 hχ_rng hχ_one hχ_supp hχ_grad using hcut'
  have hχ_01 : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1 := fun n x ↦ hχ_rng n ⟨x, rfl⟩
  have hχ_eq1 : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      ‖x‖ ≤ (1 + a) + (n : ℝ) + 1 → χ n x = 1 :=
    fun n x hx ↦ hχ_one n (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
  have hχ_eq0 : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      (1 + a) + (n : ℝ) + 2 + 1 ≤ ‖x‖ → χ n x = 0 :=
    fun n x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hle := mem_closedBall_zero_iff.mp (hχ_supp n hm); linarith
  have hχ_grad_le : ∀ n x, ‖∇ (χ n) x‖ ≤ c := fun n x ↦ by
    simpa [show (1 + a) + (n : ℝ) + 2 - ((1 + a) + n + 1) = 1 by ring] using hχ_grad n x
  have hae_diff := ae_notMem_circle_and_diffAt hu_c2_in hu_c2_out
  have h_test : ∀ n, IsExteriorAnnulusTestFn a (fun x ↦ χ n x * u x) := fun n ↦ by
    rw [isExteriorAnnulusTestFn_iff]
    refine ⟨((hχ_c2 n).continuous.continuousOn.mono (subset_univ _)).mul hu_cont,
      fun x hx ↦ by rw [hu_one x hx, mul_zero],
      ⟨(1 + a) + n + 3, by linarith, fun x hx ↦ by rw [hχ_eq0 n x (by linarith), zero_mul]⟩,
      ((hχ_c2 n).of_le (by norm_cast)).contDiffOn.mul (hu_c2_in.of_le (by norm_cast)),
      ((hχ_c2 n).of_le (by norm_cast)).contDiffOn.mul (hu_c2_out.of_le (by norm_cast)), ?_⟩
    have hgrad_le : ∀ᵐ x ∂(volume.restrict twoDimExterior),
        ‖∇ (fun y ↦ χ n y * u y) x‖ ≤ ‖∇ u x‖ + c * |u x| := by
      filter_upwards [hae_diff] with x ⟨_, hu_diff⟩
      have hχ_diff : DifferentiableAt ℝ (χ n) x := ((hχ_c2 n).differentiable (by simp)) x
      rw [(hasGradientAt_mul hχ_diff.hasGradientAt hu_diff.hasGradientAt).gradient]
      calc ‖χ n x • ∇ u x + u x • ∇ (χ n) x‖
          ≤ ‖χ n x • ∇ u x‖ + ‖u x • ∇ (χ n) x‖ := norm_add_le _ _
        _ = |χ n x| * ‖∇ u x‖ + |u x| * ‖∇ (χ n) x‖ := by rw [norm_smul, norm_smul]; rfl
        _ ≤ 1 * ‖∇ u x‖ + |u x| * c := by
            gcongr
            · rw [abs_of_nonneg (hχ_01 n x).1]; exact (hχ_01 n x).2
            · exact hχ_grad_le n x
        _ = ‖∇ u x‖ + c * |u x| := by ring
    exact (hgrad_lp.norm.add (hu_lp.norm.const_mul c)).of_le_mul (c := 1)
      (TauCeti.measurable_gradient _).aestronglyMeasurable
      (hgrad_le.mono fun x hx ↦ by
        rw [one_mul, Pi.add_apply,
          Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hc0 (norm_nonneg _))),
          Real.norm_eq_abs]
        exact hx)
  have h_weak_eq : ∀ n,
      ∫ x in twoDimExterior, (⟪∇ u x, ∇ (fun y ↦ χ n y * u y) x⟫_ℝ - lam * u x * (χ n x * u x)) =
        β * (1 + a) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          u (MagneticSchrodinger.polarPoint (1 + a) θ) ^ 2 := fun n ↦ by
    have hw := hu_weak (fun y ↦ χ n y * u y) (h_test n)
    have hχ_circle : ∀ θ : ℝ, χ n (MagneticSchrodinger.polarPoint (1 + a) θ) = 1 := fun θ ↦
      hχ_eq1 n _ (by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [MagneticSchrodinger.norm_polarPoint (by linarith) θ]; linarith)
    rw [hw]; congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hχ_circle θ, one_mul, sq]
  have h_lhs_tendsto :
      Tendsto (fun n ↦ ∫ x in twoDimExterior,
          (⟪∇ u x, ∇ (fun y ↦ χ n y * u y) x⟫_ℝ - lam * u x * (χ n x * u x)))
        atTop (𝓝 (∫ x in twoDimExterior, (‖∇ u x‖ ^ 2 - lam * u x ^ 2))) := by
    obtain ⟨hu_sq_int, hgrad_sq_int⟩ := integrable_sq_and_grad_sq_of_eigen hu
    have h_dom_int : IntegrableOn
        (fun x ↦ ‖∇ u x‖ ^ 2 + c * ‖∇ u x‖ * |u x| + |lam| * u x ^ 2) twoDimExterior :=
      (hgrad_sq_int.add ((hgrad_lp.norm.integrable_mul hu_lp.norm).const_mul c |>.congr
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Pi.mul_apply, Real.norm_eq_abs]; ring))).add
        (hu_sq_int.const_mul |lam|)
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖∇ u x‖ ^ 2 + c * ‖∇ u x‖ * |u x| + |lam| * u x ^ 2)
      (fun n ↦ ((TauCeti.measurable_gradient u).aestronglyMeasurable.inner
        (TauCeti.measurable_gradient _).aestronglyMeasurable).sub
        ((hu_lp.aestronglyMeasurable.const_mul lam).mul
          ((hχ_c2 n).continuous.aestronglyMeasurable.mul hu_lp.aestronglyMeasurable)))
      h_dom_int ?_ ?_
    · intro n
      filter_upwards [hae_diff] with x ⟨_, hu_diff⟩
      have hχ_diff : DifferentiableAt ℝ (χ n) x := ((hχ_c2 n).differentiable (by simp)) x
      rw [(hasGradientAt_mul hχ_diff.hasGradientAt hu_diff.hasGradientAt).gradient,
        inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
      calc ‖χ n x * ‖∇ u x‖ ^ 2 + u x * ⟪∇ u x, ∇ (χ n) x⟫_ℝ - lam * u x * (χ n x * u x)‖
          ≤ ‖χ n x * ‖∇ u x‖ ^ 2 + u x * ⟪∇ u x, ∇ (χ n) x⟫_ℝ‖ +
              ‖lam * u x * (χ n x * u x)‖ := norm_sub_le _ _
        _ ≤ ‖χ n x * ‖∇ u x‖ ^ 2‖ + ‖u x * ⟪∇ u x, ∇ (χ n) x⟫_ℝ‖ +
              ‖lam * u x * (χ n x * u x)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 1 * ‖∇ u x‖ ^ 2 + |u x| * (‖∇ u x‖ * c) + |lam| * u x ^ 2 := by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖∇ u x‖)]
            rw [show |lam| * |u x| * (|χ n x| * |u x|) = |lam| * |χ n x| * u x ^ 2 by
                rw [← sq_abs (u x)]; ring,
              show |lam| * u x ^ 2 = |lam| * 1 * u x ^ 2 by ring]
            gcongr
            · rw [abs_of_nonneg (hχ_01 n x).1]; exact (hχ_01 n x).2
            · exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (hχ_grad_le n x) (norm_nonneg _))
            · rw [abs_of_nonneg (hχ_01 n x).1]; exact (hχ_01 n x).2
        _ = ‖∇ u x‖ ^ 2 + c * ‖∇ u x‖ * |u x| + |lam| * u x ^ 2 := by ring
    · filter_upwards [hae_diff] with x _
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hball : (fun y ↦ χ n y * u y) =ᶠ[𝓝 x] u := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (show ‖x‖ < (1 + a) + n + 1 by
            have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)] with y hy
        rw [hχ_eq1 n y hy.le, one_mul]
      rw [hball.gradient_eq, hball.eq_of_nhds, real_inner_self_eq_norm_sq]; ring
  have h_rhs_tendsto :
      Tendsto (fun n ↦ ∫ x in twoDimExterior,
          (⟪∇ u x, ∇ (fun y ↦ χ n y * u y) x⟫_ℝ - lam * u x * (χ n x * u x)))
        atTop (𝓝 (β * (1 + a) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          u (MagneticSchrodinger.polarPoint (1 + a) θ) ^ 2)) := by
    simp_rw [h_weak_eq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h_lhs_tendsto h_rhs_tendsto

private lemma radial_log_hardy_ineq {a : ℝ} (ha : 0 < a) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_cont : ContinuousOn u twoDimClosedExterior)
    (hu_one : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → u x = 0)
    (hu_c2_in : ContDiffOn ℝ 2 u (twoDimInnerAnnulus a)) (θ : ℝ)
    (h_rad_int : IntegrableOn
      (fun r : ℝ ↦ r * ‖∇ u (MagneticSchrodinger.polarPoint r θ)‖ ^ 2)
      (Set.Ioo 1 (1 + a)) volume) :
    u (MagneticSchrodinger.polarPoint (1 + a) θ) ^ 2 / Real.log (1 + a) ≤
      ∫ r in Set.Ioo 1 (1 + a), r * ‖∇ u (MagneticSchrodinger.polarPoint r θ)‖ ^ 2 := by
  let gθ : ℝ → ℝ := fun r ↦ u (MagneticSchrodinger.polarPoint r θ)
  let cθ : ℝ := gθ (1 + a) / Real.log (1 + a)
  have hlog_pos : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
  have h1a : (1 : ℝ) ≤ 1 + a := by linarith
  have hp_cont : Continuous (fun r : ℝ ↦ MagneticSchrodinger.polarPoint r θ) :=
    MagneticSchrodinger.continuous_polarPoint.comp (continuous_id.prodMk continuous_const)
  have hgθ_cont : ContinuousOn gθ (Set.Icc 1 (1 + a)) :=
    hu_cont.comp hp_cont.continuousOn fun r hr ↦ by
      rw [mem_twoDimClosedExterior_iff,
        MagneticSchrodinger.norm_polarPoint (by linarith [hr.1]) θ]; exact hr.1
  have hgθ_diff : ∀ r ∈ Set.Ioo 1 (1 + a), HasDerivAt gθ
      ⟪∇ u (MagneticSchrodinger.polarPoint r θ), MagneticSchrodinger.polarPoint 1 θ⟫_ℝ r :=
    fun r hr ↦ by
    have hm : MagneticSchrodinger.polarPoint r θ ∈ twoDimInnerAnnulus a := by
      rw [mem_twoDimInnerAnnulus_iff,
        MagneticSchrodinger.norm_polarPoint (by linarith [hr.1]) θ]
      exact hr
    have hd := (hu_c2_in.contDiffAt ((isOpen_twoDimInnerAnnulus a).mem_nhds hm)).differentiableAt
      (by norm_num)
    have hc := hd.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polarPoint_const_angle r θ)
    rwa [← inner_gradient_left] at hc
  have h_deriv_norm : ∀ r ∈ Set.Ioo 1 (1 + a),
      |deriv gθ r| ≤ ‖∇ u (MagneticSchrodinger.polarPoint r θ)‖ := fun r hr ↦ by
    rw [(hgθ_diff r hr).deriv]
    have h1 : ‖MagneticSchrodinger.polarPoint 1 θ‖ = 1 :=
      MagneticSchrodinger.norm_polarPoint zero_le_one θ
    simpa [h1] using abs_real_inner_le_norm (∇ u (MagneticSchrodinger.polarPoint r θ))
      (MagneticSchrodinger.polarPoint 1 θ)
  have h_deriv_sq_int : IntegrableOn (fun r ↦ r * deriv gθ r ^ 2) (Set.Ioo 1 (1 + a)) volume := by
    refine h_rad_int.mono' ((continuous_id.measurable.mul
      ((measurable_deriv gθ).pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hle : r * deriv gθ r ^ 2 ≤ r * ‖∇ u (MagneticSchrodinger.polarPoint r θ)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h_deriv_norm r hr)) hr0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr0 (sq_nonneg _))]
    exact hle
  have h_deriv_int_oo : IntegrableOn (deriv gθ) (Set.Ioo 1 (1 + a)) volume := by
    have h_dom : IntegrableOn (fun r ↦ 1 + r * deriv gθ r ^ 2) (Set.Ioo 1 (1 + a)) volume :=
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).add
        h_deriv_sq_int
    refine h_dom.mono' (measurable_deriv gθ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs]
    have hsq1 : |deriv gθ r| ≤ 1 + deriv gθ r ^ 2 := by
      nlinarith [sq_nonneg (|deriv gθ r| - 1), sq_abs (deriv gθ r)]
    have hsq2 : deriv gθ r ^ 2 ≤ r * deriv gθ r ^ 2 := by
      nlinarith [hr.1, sq_nonneg (deriv gθ r)]
    linarith
  have h_deriv_ii : IntervalIntegrable (deriv gθ) volume 1 (1 + a) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h1a).mpr h_deriv_int_oo
  have h_ftc_g : ∫ r in (1 : ℝ)..(1 + a), deriv gθ r = gθ (1 + a) := by
    have h1 : gθ 1 = 0 := hu_one _ (MagneticSchrodinger.norm_polarPoint zero_le_one θ)
    have hd : ∀ r ∈ Set.Ioo 1 (1 + a), HasDerivAt gθ (deriv gθ r) r := fun r hr ↦
      (hgθ_diff r hr).congr_deriv (hgθ_diff r hr).deriv.symm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1a hgθ_cont hd h_deriv_ii, h1,
      sub_zero]
  have h_inv_ii : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 1 (1 + a) :=
    (continuousOn_inv₀.mono fun r hr ↦ by
      rw [Set.uIcc_of_le h1a] at hr; exact (zero_lt_one.trans_le hr.1).ne').intervalIntegrable
  have h_rsq_ii : IntervalIntegrable (fun r ↦ r * deriv gθ r ^ 2) volume 1 (1 + a) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h1a).mpr h_deriv_sq_int
  have h_quad_nonneg : 0 ≤ ∫ r in (1 : ℝ)..(1 + a),
      (r * deriv gθ r ^ 2 - 2 * cθ * deriv gθ r + cθ ^ 2 * r⁻¹) := by
    refine intervalIntegral.integral_nonneg h1a fun r hr ↦ ?_
    have hr0 : 0 < r := by linarith [hr.1]
    have hsq : r * deriv gθ r ^ 2 - 2 * cθ * deriv gθ r + cθ ^ 2 * r⁻¹ =
        (√r * deriv gθ r - cθ / √r) ^ 2 := by
      have hsr : √r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
      field_simp [hsr, hr0.ne']
      rw [Real.sq_sqrt hr0.le]; ring
    rw [hsq]; exact sq_nonneg _
  have h_quad_eq : ∫ r in (1 : ℝ)..(1 + a),
        (r * deriv gθ r ^ 2 - 2 * cθ * deriv gθ r + cθ ^ 2 * r⁻¹) =
      (∫ r in (1 : ℝ)..(1 + a), r * deriv gθ r ^ 2) - gθ (1 + a) ^ 2 / Real.log (1 + a) := by
    rw [intervalIntegral.integral_add (h_rsq_ii.sub (h_deriv_ii.const_mul (2 * cθ)))
        (h_inv_ii.const_mul (cθ ^ 2)),
      intervalIntegral.integral_sub h_rsq_ii (h_deriv_ii.const_mul (2 * cθ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h_ftc_g,
      integral_inv_of_pos zero_lt_one (by linarith), div_one]
    dsimp [cθ]
    field_simp [hlog_pos.ne']
    ring
  have h_mono : ∫ r in Set.Ioo 1 (1 + a), r * deriv gθ r ^ 2 ≤
      ∫ r in Set.Ioo 1 (1 + a), r * ‖∇ u (MagneticSchrodinger.polarPoint r θ)‖ ^ 2 := by
    refine setIntegral_mono_on h_deriv_sq_int h_rad_int measurableSet_Ioo fun r hr ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h_deriv_norm r hr))
      (by linarith [hr.1])
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le h1a] at h_mono
  linarith

/-- **Variational lower bound on the coupling constant**: any `β` admitting a negative eigenvalue
`λ = -k² < 0` (`k > 0`) for the 2D exterior Dirichlet circle delta-potential Schrödinger operator
satisfies `1 / ((1 + a) * log (1 + a)) < β`. -/
theorem one_div_add_mul_log_lt_of_isCircleDeltaDirichletEigen {a β k : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (ha : 0 < a) (hk : 0 < k)
    (hu : IsCircleDeltaDirichletEigen a β (-(k ^ 2)) u) :
    1 / ((1 + a) * Real.log (1 + a)) < β := by
  have hu0 := hu
  rw [isCircleDeltaDirichletEigen_iff] at hu0
  obtain ⟨hu_cont, hu_one, _, _, ⟨x₀, hx₀_ext, hx₀_ne⟩, hu_c2_in, _, _, _, _⟩ := hu0
  obtain ⟨hu_sq_int, hgrad_sq_int⟩ := integrable_sq_and_grad_sq_of_eigen hu
  have h_u_sq_pos : 0 < ∫ x in twoDimExterior, u x ^ 2 := by
    have hcont_at : ContinuousAt (fun x ↦ u x ^ 2) x₀ :=
      ((hu_cont x₀ (mem_twoDimClosedExterior_iff.mpr
        (mem_twoDimExterior_iff.mp hx₀_ext).le)).continuousAt
        (Filter.mem_of_superset (isOpen_twoDimExterior.mem_nhds hx₀_ext) fun _ h ↦
          mem_twoDimClosedExterior_iff.mpr (mem_twoDimExterior_iff.mp h).le)).pow 2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      ((hcont_at.eventually (Ioi_mem_nhds
        (by linarith [sq_pos_of_ne_zero hx₀_ne] : u x₀ ^ 2 / 2 < u x₀ ^ 2))).and
        (isOpen_twoDimExterior.mem_nhds hx₀_ext))
    have hball_int : IntegrableOn (fun x ↦ u x ^ 2) (Metric.ball x₀ r) :=
      hu_sq_int.mono_set fun x hx ↦ (hball hx).2
    have hvol_pos : 0 < volume (Metric.ball x₀ r) :=
      Metric.isOpen_ball.measure_pos _ ⟨x₀, Metric.mem_ball_self hr⟩
    have hvol_top : volume (Metric.ball x₀ r) ≠ ⊤ := measure_ball_lt_top.ne
    have h_ball_pos : 0 < ∫ x in Metric.ball x₀ r, u x ^ 2 := by
      have hc_pos : 0 < volume.real (Metric.ball x₀ r) • (u x₀ ^ 2 / 2) :=
        mul_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_top) (by positivity)
      exact hc_pos.trans_le (setIntegral_ge_of_const_le measurableSet_ball hvol_top
        (fun x hx ↦ (hball hx).1.le) hball_int)
    exact h_ball_pos.trans_le (setIntegral_mono_set hu_sq_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun x hx ↦ (hball hx).2))
  let F_in : EuclideanSpace ℝ (Fin 2) → ℝ := (twoDimInnerAnnulus a).indicator fun x ↦ ‖∇ u x‖ ^ 2
  have hF_in_meas : Measurable F_in :=
    ((TauCeti.measurable_gradient u).norm.pow_const 2).indicator
      (isOpen_twoDimInnerAnnulus a).measurableSet
  have hF_in_int : Integrable F_in volume := by
    rw [integrable_indicator_iff (isOpen_twoDimInnerAnnulus a).measurableSet]
    exact hgrad_sq_int.mono_set fun x hx ↦
      mem_twoDimExterior_iff.mpr (mem_twoDimInnerAnnulus_iff.mp hx).1
  have h_polar := integrableOn_polarCoord_of_measurable hF_in_meas hF_in_int
  let S : Set (ℝ × ℝ) := Set.Ioo 1 (1 + a) ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hS_sub : S ⊆ polarCoord.target := fun p hp ↦ by
    rw [polarCoord_target]; exact ⟨Set.mem_Ioi.mpr (by linarith [hp.1.1]), hp.2⟩
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have h_eq_on_S : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 * F_in (MagneticSchrodinger.polarPoint p.1 p.2))
      (fun p : ℝ × ℝ ↦ p.1 * ‖∇ u (MagneticSchrodinger.polarPoint p.1 p.2)‖ ^ 2) S :=
    fun p hp ↦ by
    have hmem : MagneticSchrodinger.polarPoint p.1 p.2 ∈ twoDimInnerAnnulus a := by
      rw [mem_twoDimInnerAnnulus_iff,
        MagneticSchrodinger.norm_polarPoint (by linarith [hp.1.1]) p.2]
      exact hp.1
    dsimp only [F_in]; rw [indicator_of_mem hmem]
  have h_zero_off_S : ∀ p ∈ polarCoord.target, p ∉ S →
      p.1 * F_in (MagneticSchrodinger.polarPoint p.1 p.2) = 0 := fun p hp hpS ↦ by
    rw [polarCoord_target] at hp
    have hna : MagneticSchrodinger.polarPoint p.1 p.2 ∉ twoDimInnerAnnulus a := fun hm ↦ by
      rw [mem_twoDimInnerAnnulus_iff,
        MagneticSchrodinger.norm_polarPoint hp.1.le p.2] at hm
      exact hpS ⟨hm, hp.2⟩
    dsimp only [F_in]; rw [indicator_of_notMem hna, mul_zero]
  have hJ_prod : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 * ‖∇ u (MagneticSchrodinger.polarPoint p.1 p.2)‖ ^ 2)
      (Set.Ioo 1 (1 + a) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (h_polar.1.mono_set hS_sub).congr_fun h_eq_on_S hS_meas
  have h_ann_eq : ∫ x in twoDimInnerAnnulus a, ‖∇ u x‖ ^ 2 =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ∫ r in Set.Ioo 1 (1 + a), r * ‖∇ u (MagneticSchrodinger.polarPoint r θ)‖ ^ 2 := by
    rw [← integral_indicator (isOpen_twoDimInnerAnnulus a).measurableSet, h_polar.2,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet
        hS_sub fun p hp ↦ h_zero_off_S p hp.1 hp.2,
      setIntegral_congr_fun hS_meas h_eq_on_S]
    change ∫ p in Set.Ioo 1 (1 + a) ×ˢ Set.Ioo (-Real.pi) Real.pi, _ ∂(volume.prod volume) = _
    rw [← setIntegral_prod_swap]
    exact setIntegral_prod
      (fun z : ℝ × ℝ ↦ z.2 * ‖∇ u (MagneticSchrodinger.polarPoint z.2 z.1)‖ ^ 2) hJ_prod.swap
  have h_int_swap : Integrable
      (fun z : ℝ × ℝ ↦ z.2 * ‖∇ u (MagneticSchrodinger.polarPoint z.2 z.1)‖ ^ 2)
      ((volume.restrict (Set.Ioo (-Real.pi) Real.pi)).prod
        (volume.restrict (Set.Ioo 1 (1 + a)))) := by
    rw [Measure.prod_restrict]; exact hJ_prod.swap
  have h_ae_rad_int : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi)),
      IntegrableOn (fun r : ℝ ↦ r * ‖∇ u (MagneticSchrodinger.polarPoint r θ)‖ ^ 2)
        (Set.Ioo 1 (1 + a)) volume :=
    h_int_swap.prod_right_ae
  have h_circle_cont : Continuous
      (fun θ : ℝ ↦ u (MagneticSchrodinger.polarPoint (1 + a) θ) ^ 2) :=
    (hu_cont.comp_continuous (MagneticSchrodinger.continuous_polarPoint.comp
      (continuous_const.prodMk continuous_id)) fun θ ↦ mem_twoDimClosedExterior_iff.mpr
        ((MagneticSchrodinger.norm_polarPoint (r := 1 + a)
          (by linarith) θ).symm ▸ (by linarith))).pow 2
  have h_circle_int : IntegrableOn
      (fun θ : ℝ ↦ u (MagneticSchrodinger.polarPoint (1 + a) θ) ^ 2 / Real.log (1 + a))
      (Set.Ioo (-Real.pi) Real.pi) :=
    ((h_circle_cont.div_const (Real.log (1 + a))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h_rhs_int : IntegrableOn
      (fun θ : ℝ ↦ ∫ r in Set.Ioo 1 (1 + a),
        r * ‖∇ u (MagneticSchrodinger.polarPoint r θ)‖ ^ 2)
      (Set.Ioo (-Real.pi) Real.pi) :=
    h_int_swap.integral_prod_left
  have h_ang_le : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        u (MagneticSchrodinger.polarPoint (1 + a) θ) ^ 2 / Real.log (1 + a) ≤
      ∫ x in twoDimInnerAnnulus a, ‖∇ u x‖ ^ 2 := by
    rw [h_ann_eq]
    refine setIntegral_mono_ae_restrict h_circle_int h_rhs_int ?_
    filter_upwards [h_ae_rad_int] with θ hθ
    exact radial_log_hardy_ineq ha hu_cont hu_one hu_c2_in θ hθ
  have h_per : Function.Periodic
      (fun θ ↦ u (MagneticSchrodinger.polarPoint (1 + a) θ) ^ 2) (2 * Real.pi) := fun θ ↦ by
    dsimp only; rw [MagneticSchrodinger.polarPoint_add_two_pi]
  have h_circle_eq : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        u (MagneticSchrodinger.polarPoint (1 + a) θ) ^ 2 / Real.log (1 + a) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        u (MagneticSchrodinger.polarPoint (1 + a) θ) ^ 2) / Real.log (1 + a) := by
    rw [integral_div, intervalIntegral_neg_pi_to_pi_eq_two_pi h_per]
  have h_grad_ge : ∫ x in twoDimInnerAnnulus a, ‖∇ u x‖ ^ 2 ≤
      ∫ x in twoDimExterior, ‖∇ u x‖ ^ 2 :=
    setIntegral_mono_set hgrad_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦
        mem_twoDimExterior_iff.mpr (mem_twoDimInnerAnnulus_iff.mp hx).1)
  have h_energy := energy_eq_of_isCircleDeltaDirichletEigen ha hu
  have h_energy_split : ∫ x in twoDimExterior, (‖∇ u x‖ ^ 2 - -(k ^ 2) * u x ^ 2) =
      (∫ x in twoDimExterior, ‖∇ u x‖ ^ 2) + k ^ 2 * ∫ x in twoDimExterior, u x ^ 2 := by
    have h_sub : ∫ x in twoDimExterior, (‖∇ u x‖ ^ 2 - -(k ^ 2) * u x ^ 2) =
        (∫ x in twoDimExterior, ‖∇ u x‖ ^ 2) -
          ∫ x in twoDimExterior, -(k ^ 2) * u x ^ 2 :=
      integral_sub hgrad_sq_int (hu_sq_int.const_mul (-(k ^ 2)))
    rw [h_sub, integral_const_mul]; ring
  set I_circ : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    u (MagneticSchrodinger.polarPoint (1 + a) θ) ^ 2
  have hlog_pos : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
  have h_key : I_circ / Real.log (1 + a) < β * (1 + a) * I_circ := by
    calc I_circ / Real.log (1 + a)
        ≤ ∫ x in twoDimInnerAnnulus a, ‖∇ u x‖ ^ 2 := by rw [← h_circle_eq]; exact h_ang_le
      _ ≤ ∫ x in twoDimExterior, ‖∇ u x‖ ^ 2 := h_grad_ge
      _ < (∫ x in twoDimExterior, ‖∇ u x‖ ^ 2) + k ^ 2 * ∫ x in twoDimExterior, u x ^ 2 := by
          linarith [mul_pos (sq_pos_of_pos hk) h_u_sq_pos]
      _ = β * (1 + a) * I_circ := by rw [← h_energy_split, h_energy]
  have h_I_circ_nonneg : 0 ≤ I_circ :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
  have h_I_circ_pos : 0 < I_circ := by
    by_contra! hle
    have h0 : I_circ = 0 := le_antisymm hle h_I_circ_nonneg
    rw [h0, zero_div, mul_zero] at h_key
    exact lt_irrefl 0 h_key
  rw [div_lt_iff₀ (mul_pos (by linarith) hlog_pos)]
  nlinarith [div_mul_cancel₀ I_circ hlog_pos.ne']

end Papers.arxiv_2003_03475
