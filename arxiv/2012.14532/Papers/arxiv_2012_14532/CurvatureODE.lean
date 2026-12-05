module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyang Lu, Dejan Slepcev,
   "Average-distance problem with curvature penalization for data parameterization: regularity
   of minimizers", arXiv:2012.14532v1, https://arxiv.org/abs/2012.14532. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2012_14532.CurvatureEnergy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# First Variations, Euler–Lagrange Equation, and Planar Elastica ODE

Variational analysis for `arXiv:2012.14532v1`: first variations of the geometric squared-curvature
(`firstVariation_geometricCurvatureAction_ibp`) and arc-length functionals, knot-free distance
invariance, `H²`-gluing local elastica minimization, the fourth-order vector Euler–Lagrange
equation, the planar elastica ODE, and length-variation / planar-ODE counterexamples.
-/

public section
namespace Papers.arxiv_2012_14532
open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Real InnerProductSpace Topology

private theorem hasDerivAt_norm_sq_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ → E} {a : E} {t : ℝ} (hu : HasDerivAt u a t) :
    HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * ⟪u t, a⟫_ℝ) t := by
  rw [show (fun s ↦ ‖u s‖ ^ 2) = fun s ↦ ⟪u s, u s⟫_ℝ from
    funext fun s ↦ (real_inner_self_eq_norm_sq (u s)).symm]
  exact (HasDerivAt.inner ℝ hu hu).congr_deriv (by rw [real_inner_comm a (u t)]; ring)

private theorem hasDerivAt_norm_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ → E} {a : E} {t : ℝ} (hu : HasDerivAt u a t) (hne : u t ≠ 0) :
    HasDerivAt (fun s ↦ ‖u s‖) (⟪u t, a⟫_ℝ / ‖u t‖) t := by
  have hp : 0 < ‖u t‖ := norm_pos_iff.2 hne
  have hc := (Real.hasDerivAt_sqrt (sq_pos_of_pos hp).ne').comp t (hasDerivAt_norm_sq_vec hu)
  rw [show Real.sqrt ∘ (fun s ↦ ‖u s‖ ^ 2) = fun s ↦ ‖u s‖ from
    funext fun s ↦ Real.sqrt_sq (norm_nonneg (u s))] at hc
  exact hc.congr_deriv (by rw [Real.sqrt_sq hp.le]; field_simp [hp.ne'])

private theorem hasDerivAt_intervalIntegral_of_continuousOn_deriv {L δ : ℝ} (hL : 0 ≤ L)
    (hδ : 0 < δ) {F F' : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (closedBall (0 : ℝ) δ ×ˢ Icc 0 L))
    (hF' : ContinuousOn (Function.uncurry F') (closedBall (0 : ℝ) δ ×ˢ Icc 0 L))
    (hd : ∀ s ∈ Icc 0 L, ∀ h ∈ ball (0 : ℝ) δ, HasDerivAt (fun x ↦ F x s) (F' h s) h) :
    HasDerivAt (fun h ↦ ∫ s in (0 : ℝ)..L, F h s) (∫ s in (0 : ℝ)..L, F' 0 s) 0 := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) δ).prod isCompact_Icc).bddAbove_image
    (continuous_norm.comp_continuousOn hF')
  have hsl : ∀ {G : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry G) (closedBall 0 δ ×ˢ Icc 0 L) →
      ∀ h ∈ closedBall (0 : ℝ) δ, ContinuousOn (G h) (Icc 0 L) :=
    fun hG h hh ↦ hG.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hh, hs⟩
  have hsub : uIoc 0 L ⊆ Icc 0 L := uIoc_of_le hL ▸ Ioc_subset_Icc_self
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 hδ)
    (by filter_upwards [closedBall_mem_nhds 0 hδ] with h hh
        exact ((hsl hF h hh).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ((hsl hF 0 (mem_closedBall_self hδ.le)).intervalIntegrable_of_Icc hL)
    (((hsl hF' 0 (mem_closedBall_self hδ.le)).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun s hs h hh ↦
      (hM ⟨(h, s), ⟨ball_subset_closedBall hh, hsub hs⟩, rfl⟩).trans (le_max_left M 0))
    intervalIntegrable_const (Filter.Eventually.of_forall fun s hs h hh ↦ hd s (hsub hs) h hh)).2

private theorem intervalIntegral_inner_deriv_eq_sub {d : ℕ} {a b : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ∫ s in a..b, ⟪u s, deriv v s⟫_ℝ =
      (⟪u b, v b⟫_ℝ - ⟪u a, v a⟫_ℝ) - ∫ s in a..b, ⟪deriv u s, v s⟫_ℝ := by
  have h1 : IntervalIntegrable (fun s ↦ ⟪u s, deriv v s⟫_ℝ) volume a b :=
    (hu.continuous.inner (hv.continuous_deriv le_rfl)).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun s ↦ ⟪deriv u s, v s⟫_ℝ) volume a b :=
    ((hu.continuous_deriv le_rfl).inner hv.continuous).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ HasDerivAt.inner ℝ
    ((hu.differentiable one_ne_zero s).hasDerivAt) ((hv.differentiable one_ne_zero s).hasDerivAt))
    (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2] at hftc; linarith

private theorem intervalIntegral_inner_smul_left {d : ℕ} {a b c : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} :
    ∫ s in a..b, ⟪c • u s, v s⟫_ℝ = c * ∫ s in a..b, ⟪u s, v s⟫_ℝ := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [inner_smul_left]; simp

private theorem exists_pos_radius_perturbed_speed {d : ℕ} {L : ℝ}
    {γ φ : ℝ → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ)
    (hunit : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1) : ∃ δ > 0, ∀ s ∈ Icc 0 L, ∀ h ∈ closedBall (0 : ℝ) δ,
      (1 / 2 : ℝ) ≤ ‖deriv γ s + h • deriv φ s‖ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (continuous_norm.comp (hφ.continuous_deriv le_rfl)).continuousOn
  refine ⟨1 / (2 * (max M 0 + 1)), by positivity, fun s hs h hh ↦ ?_⟩
  have hpos : (0 : ℝ) < max M 0 + 1 := by positivity
  have hφs : ‖deriv φ s‖ ≤ max M 0 := (hM ⟨s, hs, rfl⟩).trans (le_max_left M 0)
  have hh_le : |h| ≤ 1 / (2 * (max M 0 + 1)) := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hh
  have hmul : |h| * ‖deriv φ s‖ ≤ 1 / 2 := (mul_le_mul hh_le (hφs.trans (lt_add_one _).le)
    (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hpos.ne'])
  have htri : ‖deriv γ s‖ ≤ ‖deriv γ s + h • deriv φ s‖ + ‖h • deriv φ s‖ := by
    simpa [add_neg_cancel_right, norm_neg] using
      norm_add_le (deriv γ s + h • deriv φ s) (-(h • deriv φ s))
  rw [hunit s hs, norm_smul, Real.norm_eq_abs] at htri; linarith

private theorem hasDerivAt_fin2 {f : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (h0 : HasDerivAt (fun s ↦ f s 0) (v 0) t) (h1 : HasDerivAt (fun s ↦ f s 1) (v 1) t) :
    HasDerivAt f v t := by
  have heq : ∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ) = x :=
    fun x ↦ by ext i; fin_cases i <;> simp
  exact (((h0.smul_const _).add (h1.smul_const _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ (heq (f r)).symm)).congr_deriv (heq v)

/-! ### Section 1: Perturbed geometric curvature functional and first variation -/

/-- Perturbed geometric squared-curvature integral for a parameterized curve `σ : ℝ → ℝ^d`. -/
noncomputable def geometricCurvatureAction {d : ℕ} (L : ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s in (0 : ℝ)..L, ‖deriv σ s‖⁻¹ * ‖deriv (fun u ↦ ‖deriv σ u‖⁻¹ • deriv σ u) s‖ ^ 2

theorem geometricCurvatureAction_def {d : ℕ} (L : ℝ) (σ : ℝ → EuclideanSpace ℝ (Fin d)) :
    geometricCurvatureAction L σ =
      ∫ s in (0 : ℝ)..L, ‖deriv σ s‖⁻¹ * ‖deriv (fun u ↦ ‖deriv σ u‖⁻¹ • deriv σ u) s‖ ^ 2 := by
  rfl

/-- Along a unit-speed curve on `(0, L)`, `geometricCurvatureAction` is `∫_0^L ‖γ''(s)‖² ds`. -/
theorem geometricCurvatureAction_eq_integral_norm_deriv_deriv {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hunit : ∀ s ∈ Ioo 0 L, ‖deriv γ s‖ = 1) :
    geometricCurvatureAction L γ = ∫ s in (0 : ℝ)..L, ‖deriv (deriv γ) s‖ ^ 2 := by
  rw [geometricCurvatureAction_def, intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_of_le hL, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have heq : (fun u ↦ ‖deriv γ u‖⁻¹ • deriv γ u) =ᶠ[𝓝 s] deriv γ := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu; rw [hunit u hu, inv_one, one_smul]
  rw [hunit s hs, inv_one, one_mul, heq.deriv_eq]

/-- For an `H²` arc-length curve `γ`, `geometricCurvatureAction` equals `curvatureSqIntegral`. -/
theorem ArcLengthCurve.geometricCurvatureAction_eq_curvatureSqIntegral {d : ℕ}
    (γ : ArcLengthCurve d) (hH2 : γ.MemH2) :
    geometricCurvatureAction γ.length γ = γ.curvatureSqIntegral := by
  rcases eq_or_lt_of_le γ.length_nonneg with h0 | hL
  · rw [geometricCurvatureAction_def, ArcLengthCurve.curvatureSqIntegral_def, ← h0]; simp
  · rw [geometricCurvatureAction_eq_integral_norm_deriv_deriv hL.le
      (fun s hs ↦ γ.norm_deriv_of_memH2 hL hH2 hs), intervalIntegral.integral_of_le hL.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ArcLengthCurve.curvatureSqIntegral_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [γ.curvatureVec_eq_deriv_deriv hL hH2 hs]

/-- Differentiating `‖γ'(s)‖² = 1` gives `⟪γ'(s), γ''(s)⟫ = 0` on `[0, L]` for `0 < L`. -/
theorem inner_deriv_deriv_deriv_eq_zero {d : ℕ} {L : ℝ} (hL : 0 < L)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 2 γ)
    (hunit : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1) {s : ℝ} (hs : s ∈ Icc 0 L) :
    ⟪deriv γ s, deriv (deriv γ) s⟫_ℝ = 0 := by
  have hIoo : EqOn (fun r ↦ ⟪deriv γ r, deriv (deriv γ) r⟫_ℝ) (fun _ ↦ 0) (Ioo 0 L) := fun r hr ↦ by
    have hconst : (fun u ↦ ‖deriv γ u‖ ^ 2) =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
      rw [hunit u (Ioo_subset_Icc_self hu), one_pow]
    linarith [(hasDerivAt_norm_sq_vec ((hγ.differentiable_deriv_two r).hasDerivAt)).unique
      ((hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hconst)]
  exact (closure_Ioo hL.ne ▸ hIoo.closure ((hγ.continuous_deriv (by norm_num)).inner
    ((hγ.deriv' (n := 1)).continuous_deriv le_rfl)) continuous_const :
      EqOn (fun r ↦ ⟪deriv γ r, deriv (deriv γ) r⟫_ℝ) (fun _ ↦ 0) (Icc 0 L)) hs

/-- Algebraic identity reducing the unexpanded curvature first-variation integrand. -/
theorem geometricCurvature_firstVariation_integrand_eq {d : ℕ}
    {v a w b : EuclideanSpace ℝ (Fin d)} (horth : ⟪v, a⟫_ℝ = 0) :
    -⟪v, w⟫_ℝ * ‖a‖ ^ 2 + 2 * ⟪a, b - ⟪v, w⟫_ℝ • a - ⟪w, a⟫_ℝ • v - ⟪b, v⟫_ℝ • v⟫_ℝ =
      -3 * ‖a‖ ^ 2 * ⟪v, w⟫_ℝ + 2 * ⟪a, b⟫_ℝ := by
  rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm v a, horth]; ring

/-- First variation of `geometricCurvatureAction` for a `C²` unit-speed curve `γ`. -/
theorem hasDerivAt_geometricCurvatureAction {d : ℕ} {L : ℝ} (hL : 0 < L)
    {γ φ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 2 γ) (hφ : ContDiff ℝ 2 φ)
    (hunit : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1) :
    HasDerivAt (fun h : ℝ ↦ geometricCurvatureAction L (fun s ↦ γ s + h • φ s))
      (∫ s in (0 : ℝ)..L, (-3 * ‖deriv (deriv γ) s‖ ^ 2 * ⟪deriv γ s, deriv φ s⟫_ℝ +
        2 * ⟪deriv (deriv γ) s, deriv (deriv φ) s⟫_ℝ)) 0 := by
  obtain ⟨δ, hδ, hlow⟩ := exists_pos_radius_perturbed_speed (hφ.of_le (by norm_num)) hunit
  let u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun h s ↦ deriv γ s + h • deriv φ s
  let a : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun h s ↦ deriv (deriv γ) s + h • deriv (deriv φ) s
  let F : ℝ → ℝ → ℝ := fun h s ↦ ‖a h s‖ ^ 2 / ‖u h s‖ ^ 3 - ⟪u h s, a h s⟫_ℝ ^ 2 / ‖u h s‖ ^ 5
  let F' : ℝ → ℝ → ℝ := fun h s ↦ (2 * ⟪a h s, deriv (deriv φ) s⟫_ℝ * ‖u h s‖ ^ 3 -
      ‖a h s‖ ^ 2 * (3 * ‖u h s‖ * ⟪u h s, deriv φ s⟫_ℝ)) / (‖u h s‖ ^ 3) ^ 2 -
    (2 * ⟪u h s, a h s⟫_ℝ * (⟪deriv φ s, a h s⟫_ℝ + ⟪u h s, deriv (deriv φ) s⟫_ℝ) * ‖u h s‖ ^ 5 -
      ⟪u h s, a h s⟫_ℝ ^ 2 * (5 * ‖u h s‖ ^ 3 * ⟪u h s, deriv φ s⟫_ℝ)) / (‖u h s‖ ^ 5) ^ 2
  have hγ1 := hγ.continuous_deriv (by norm_num); have hφ1 := hφ.continuous_deriv (by norm_num)
  have hγ2 := (hγ.deriv' (n := 1)).continuous_deriv le_rfl
  have hφ2 := (hφ.deriv' (n := 1)).continuous_deriv le_rfl
  have hu_ne : ∀ p ∈ closedBall (0 : ℝ) δ ×ˢ Icc 0 L, ‖u p.1 p.2‖ ≠ 0 :=
    fun p hp ↦ by linarith [hlow p.2 hp.2 p.1 hp.1]
  have hmain := hasDerivAt_intervalIntegral_of_continuousOn_deriv (F := F) (F' := F') hL.le hδ
    (by dsimp only [Function.uncurry, F, u, a]
        fun_prop (disch := intro p hp; exact pow_ne_zero _ (hu_ne p hp)))
    (by dsimp only [Function.uncurry, F', u, a]
        fun_prop (disch := intro p hp; exact pow_ne_zero 2 (pow_ne_zero _ (hu_ne p hp))))
    fun s hs h hh ↦ by
      have hpos : 0 < ‖u h s‖ := by linarith [hlow s hs h (ball_subset_closedBall hh)]
      have hdu : HasDerivAt (fun x ↦ u x s) (deriv φ s) h := by
        simpa [u] using ((hasDerivAt_id h).smul_const (deriv φ s)).const_add (deriv γ s)
      have hda : HasDerivAt (fun x ↦ a x s) (deriv (deriv φ) s) h := by
        simpa [a] using
          ((hasDerivAt_id h).smul_const (deriv (deriv φ) s)).const_add (deriv (deriv γ) s)
      have hd_nu := hasDerivAt_norm_vec hdu (norm_pos_iff.1 hpos)
      have hd_in := (HasDerivAt.inner ℝ hdu hda).congr_deriv (add_comm _ _)
      exact ((hasDerivAt_norm_sq_vec hda).div ((hd_nu.fun_pow 3).congr_deriv
          (by norm_num; field_simp [hpos.ne'])) (pow_ne_zero 3 hpos.ne')).sub
        (((hd_in.fun_pow 2).congr_deriv (by norm_num)).div ((hd_nu.fun_pow 5).congr_deriv
          (by norm_num; field_simp [hpos.ne'])) (pow_ne_zero 5 hpos.ne'))
  refine (hmain.congr_deriv (intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le hL.le] at hs; simp only [F', u, a, zero_smul, add_zero, hunit s hs,
      inner_deriv_deriv_deriv_eq_zero hL hγ hunit hs]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [closedBall_mem_nhds 0 hδ] with h hh
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hL.le] at hs; have hvpos : 0 < ‖u h s‖ := by linarith [hlow s hs h hh]
  have hd_p : deriv (fun r ↦ γ r + h • φ r) = u h := funext fun r ↦ (HasDerivAt.add
    ((hγ.differentiable (by norm_num) r).hasDerivAt) (((hφ.differentiable (by norm_num)
      r).hasDerivAt).const_smul h) : HasDerivAt (fun x ↦ γ x + h • φ x) _ r).deriv
  have hu_d : HasDerivAt (u h) (a h s) s := ((hγ.differentiable_deriv_two s).hasDerivAt).add
    (((hφ.differentiable_deriv_two s).hasDerivAt).const_smul h)
  have hd_q : HasDerivAt (fun r ↦ ‖u h r‖⁻¹ • u h r)
      (‖u h s‖⁻¹ • a h s + (-(⟪u h s, a h s⟫_ℝ / ‖u h s‖) / ‖u h s‖ ^ 2) • u h s) s :=
    ((hasDerivAt_norm_vec hu_d (norm_pos_iff.1 hvpos)).inv hvpos.ne').smul hu_d
  rw [hd_p, hd_q.deriv, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    real_inner_comm (u h s) (a h s)]
  simp only [F, conj_trivial]; field_simp [hvpos.ne']; ring

/-- First variation of `geometricCurvatureAction` written in the unexpanded source form. -/
theorem hasDerivAt_geometricCurvatureAction_paperForm {d : ℕ} {L : ℝ} (hL : 0 < L)
    {γ φ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 2 γ) (hφ : ContDiff ℝ 2 φ)
    (hunit : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1) :
    HasDerivAt (fun h : ℝ ↦ geometricCurvatureAction L (fun s ↦ γ s + h • φ s))
      (∫ s in (0 : ℝ)..L, (-⟪deriv γ s, deriv φ s⟫_ℝ * ‖deriv (deriv γ) s‖ ^ 2 +
        2 * ⟪deriv (deriv γ) s, deriv (deriv φ) s - ⟪deriv γ s, deriv φ s⟫_ℝ • deriv (deriv γ) s -
          ⟪deriv φ s, deriv (deriv γ) s⟫_ℝ • deriv γ s -
          ⟪deriv (deriv φ) s, deriv γ s⟫_ℝ • deriv γ s⟫_ℝ)) 0 :=
  (hasDerivAt_geometricCurvatureAction hL hγ hφ hunit).congr_deriv
    (intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le hL.le] at hs; exact
      (geometricCurvature_firstVariation_integrand_eq
        (inner_deriv_deriv_deriv_eq_zero hL hγ hunit hs)).symm)

/-- Product-rule expansion of `(‖γ''‖² γ')' = 2 ⟪γ'', γ'''⟫ γ' + ‖γ''‖² γ''`. -/
theorem deriv_norm_sq_deriv_deriv_smul_deriv {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 3 γ) (s : ℝ) : deriv (fun u ↦ ‖deriv (deriv γ) u‖ ^ 2 • deriv γ u) s =
      (2 * ⟪deriv (deriv γ) s, iteratedDeriv 3 γ s⟫_ℝ) • deriv γ s +
        ‖deriv (deriv γ) s‖ ^ 2 • deriv (deriv γ) s := by
  have hd2 := (((hγ.deriv' (n := 2)).deriv' (n := 1)).differentiable one_ne_zero s).hasDerivAt
  rw [show deriv (deriv (deriv γ)) s = iteratedDeriv 3 γ s by simp [iteratedDeriv_succ]] at hd2
  exact (((hasDerivAt_norm_sq_vec hd2).smul
    ((hγ.of_le (by norm_num)).differentiable_deriv_two s).hasDerivAt).congr_deriv
    (add_comm _ _)).deriv

private theorem contDiff_norm_sq_deriv_deriv_smul_deriv {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 4 γ) :
    ContDiff ℝ 1 (fun u ↦ ‖deriv (deriv γ) u‖ ^ 2 • deriv γ u) ∧
      Continuous (iteratedDeriv 4 γ) := by
  have hγ1 := hγ.deriv' (n := 3); have hγ2 := hγ1.deriv' (n := 2)
  have h3 : deriv (deriv (deriv γ)) = iteratedDeriv 3 γ := funext fun _ ↦ by
    simp [iteratedDeriv_succ]
  have h4 : deriv (iteratedDeriv 3 γ) = iteratedDeriv 4 γ := funext fun _ ↦ by
    simp [iteratedDeriv_succ]
  refine ⟨?_, h4 ▸ (h3 ▸ hγ2.deriv' (n := 1)).continuous_deriv le_rfl⟩
  rw [show (fun u ↦ ‖deriv (deriv γ) u‖ ^ 2 • deriv γ u) =
      fun u ↦ ⟪deriv (deriv γ) u, deriv (deriv γ) u⟫_ℝ • deriv γ u from
    funext fun u ↦ by rw [real_inner_self_eq_norm_sq]]
  exact (ContDiff.inner ℝ (hγ2.of_le (by norm_num)) (hγ2.of_le (by norm_num))).smul
    (hγ1.of_le (by norm_num))

private theorem firstVariation_geometricCurvatureAction_ibp_with_boundary {d : ℕ} {L : ℝ}
    {γ φ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 4 γ) (hφ : ContDiff ℝ 2 φ) :
    (∫ s in (0 : ℝ)..L, (-3 * ‖deriv (deriv γ) s‖ ^ 2 * ⟪deriv γ s, deriv φ s⟫_ℝ +
        2 * ⟪deriv (deriv γ) s, deriv (deriv φ) s⟫_ℝ)) =
      (∫ s in (0 : ℝ)..L, ⟪(3 : ℝ) • deriv (fun u ↦ ‖deriv (deriv γ) u‖ ^ 2 • deriv γ u) s +
        (2 : ℝ) • iteratedDeriv 4 γ s, φ s⟫_ℝ) +
      (-3 * (⟪‖deriv (deriv γ) L‖ ^ 2 • deriv γ L, φ L⟫_ℝ -
          ⟪‖deriv (deriv γ) 0‖ ^ 2 • deriv γ 0, φ 0⟫_ℝ) +
        2 * (⟪deriv (deriv γ) L, deriv φ L⟫_ℝ - ⟪deriv (deriv γ) 0, deriv φ 0⟫_ℝ) -
        2 * (⟪iteratedDeriv 3 γ L, φ L⟫_ℝ - ⟪iteratedDeriv 3 γ 0, φ 0⟫_ℝ)) := by
  have hγ1 := hγ.deriv' (n := 3); have hγ2 := hγ1.deriv' (n := 2)
  have h3 : deriv (deriv (deriv γ)) = iteratedDeriv 3 γ := funext fun _ ↦ by
    simp [iteratedDeriv_succ]
  have h4 : deriv (iteratedDeriv 3 γ) = iteratedDeriv 4 γ := funext fun _ ↦ by
    simp [iteratedDeriv_succ]
  obtain ⟨hu_c1, h4c⟩ := contDiff_norm_sq_deriv_deriv_smul_deriv hγ
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num); have hφd1 := hφ.deriv' (n := 1)
  have hc1 := hγ1.continuous; have hc2 := hγ2.continuous; have hcφ := hφ1.continuous
  have hcφ1 := hφd1.continuous; have hcφ2 := hφd1.continuous_deriv le_rfl
  have hcu' := hu_c1.continuous_deriv le_rfl
  have hibp1 := intervalIntegral_inner_deriv_eq_sub (a := 0) (b := L) hu_c1 hφ1
  have hibp2 := intervalIntegral_inner_deriv_eq_sub (a := 0) (b := L)
    (hγ2.of_le (by norm_num)) hφd1
  have hibp3 := intervalIntegral_inner_deriv_eq_sub (a := 0) (b := L)
    (h3 ▸ hγ2.deriv' (n := 1)) hφ1
  rw [h3] at hibp2; rw [h4] at hibp3
  have ht1 : (∫ s in (0 : ℝ)..L, -3 * ‖deriv (deriv γ) s‖ ^ 2 * ⟪deriv γ s, deriv φ s⟫_ℝ) =
      -3 * ∫ s in (0 : ℝ)..L, ⟪‖deriv (deriv γ) s‖ ^ 2 • deriv γ s, deriv φ s⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [inner_smul_left]; simp; ring
  simp_rw [inner_add_left]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
      (Continuous.intervalIntegrable (by fun_prop) 0 L),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
      (Continuous.intervalIntegrable (by fun_prop) 0 L),
    intervalIntegral_inner_smul_left, intervalIntegral_inner_smul_left,
    ht1, intervalIntegral.integral_const_mul, hibp1, hibp2, hibp3]; ring

/-- Integration-by-parts form of the curvature first variation under clamped boundaries. -/
theorem firstVariation_geometricCurvatureAction_ibp {d : ℕ} {L : ℝ}
    {γ φ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 4 γ) (hφ : ContDiff ℝ 2 φ)
    (hφ0 : φ 0 = 0) (hφL : φ L = 0) (hdφ0 : deriv φ 0 = 0) (hdφL : deriv φ L = 0) :
    (∫ s in (0 : ℝ)..L, (-3 * ‖deriv (deriv γ) s‖ ^ 2 * ⟪deriv γ s, deriv φ s⟫_ℝ +
        2 * ⟪deriv (deriv γ) s, deriv (deriv φ) s⟫_ℝ)) =
      ∫ s in (0 : ℝ)..L, ⟪(3 : ℝ) • deriv (fun u ↦ ‖deriv (deriv γ) u‖ ^ 2 • deriv γ u) s +
        (2 : ℝ) • iteratedDeriv 4 γ s, φ s⟫_ℝ := by
  rw [firstVariation_geometricCurvatureAction_ibp_with_boundary hγ hφ, hφ0, hφL, hdφ0, hdφL]; simp

/-- Expanded integration-by-parts form of the curvature first variation. -/
theorem firstVariation_geometricCurvatureAction_ibp_expanded {d : ℕ} {L : ℝ}
    {γ φ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 4 γ) (hφ : ContDiff ℝ 2 φ)
    (hφ0 : φ 0 = 0) (hφL : φ L = 0) (hdφ0 : deriv φ 0 = 0) (hdφL : deriv φ L = 0) :
    (∫ s in (0 : ℝ)..L, (-3 * ‖deriv (deriv γ) s‖ ^ 2 * ⟪deriv γ s, deriv φ s⟫_ℝ +
        2 * ⟪deriv (deriv γ) s, deriv (deriv φ) s⟫_ℝ)) =
      ∫ s in (0 : ℝ)..L,
        ⟪(3 : ℝ) • ((2 * ⟪deriv (deriv γ) s, iteratedDeriv 3 γ s⟫_ℝ) • deriv γ s +
            ‖deriv (deriv γ) s‖ ^ 2 • deriv (deriv γ) s) +
          (2 : ℝ) • iteratedDeriv 4 γ s, φ s⟫_ℝ := by
  rw [firstVariation_geometricCurvatureAction_ibp hγ hφ hφ0 hφL hdφ0 hdφL]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [deriv_norm_sq_deriv_deriv_smul_deriv (hγ.of_le (by norm_num)) s]

/-! ### Section 2: First variation of length, knot-free invariance, and local elastica -/

/-- Arc-length functional `∫_0^L ‖σ'(s)‖ ds` for a parameterized curve `σ : ℝ → ℝ^d`. -/
noncomputable def lengthAction {d : ℕ} (L : ℝ) (σ : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s in (0 : ℝ)..L, ‖deriv σ s‖

theorem lengthAction_def {d : ℕ} (L : ℝ) (σ : ℝ → EuclideanSpace ℝ (Fin d)) :
    lengthAction L σ = ∫ s in (0 : ℝ)..L, ‖deriv σ s‖ := by rfl

/-- First variation of `lam * lengthAction L (γ + h • φ)` at `h = 0` for unit-speed `γ`. -/
theorem hasDerivAt_lengthAction {d : ℕ} {L : ℝ} (hL : 0 ≤ L) (lam : ℝ)
    {γ φ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (hφ : ContDiff ℝ 1 φ)
    (hunit : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1) :
    HasDerivAt (fun h : ℝ ↦ lam * lengthAction L (fun s ↦ γ s + h • φ s))
      (lam * ∫ s in (0 : ℝ)..L, ⟪deriv γ s, deriv φ s⟫_ℝ) 0 := by
  obtain ⟨δ, hδ, hlow⟩ := exists_pos_radius_perturbed_speed hφ hunit
  let u : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun h s ↦ deriv γ s + h • deriv φ s
  let F : ℝ → ℝ → ℝ := fun h s ↦ ‖u h s‖
  let F' : ℝ → ℝ → ℝ := fun h s ↦ ⟪u h s, deriv φ s⟫_ℝ / ‖u h s‖
  have hγ1 := hγ.continuous_deriv le_rfl; have hφ1 := hφ.continuous_deriv le_rfl
  have hmain := hasDerivAt_intervalIntegral_of_continuousOn_deriv (F := F) (F' := F') hL hδ
    (by dsimp only [Function.uncurry, F, u]; fun_prop)
    (by dsimp only [Function.uncurry, F', u]
        fun_prop (disch := intro p hp; linarith [hlow p.2 hp.2 p.1 hp.1]))
    fun s hs h hh ↦ hasDerivAt_norm_vec
      (by simpa [u] using ((hasDerivAt_id h).smul_const (deriv φ s)).const_add (deriv γ s))
      (norm_pos_iff.1 (by linarith [hlow s hs h (ball_subset_closedBall hh)]))
  have hd_eq : ∀ h s, deriv (fun r ↦ γ r + h • φ r) s = u h s := fun h s ↦
    ((hγ.differentiable one_ne_zero s).hasDerivAt.add
      ((hφ.differentiable one_ne_zero s).hasDerivAt.const_smul h)).deriv
  have heq : (fun h : ℝ ↦ lengthAction L (fun s ↦ γ s + h • φ s)) =
      fun h : ℝ ↦ ∫ s in (0 : ℝ)..L, F h s :=
    funext fun h ↦ intervalIntegral.integral_congr fun s _ ↦ by dsimp only [F]; rw [hd_eq h s]
  rw [← heq] at hmain; exact (hmain.congr_deriv (intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le hL] at hs; simp [F', u, hunit s hs])).const_mul lam

/-- Integration-by-parts form of the length first variation under `φ(0) = φ(L) = 0`. -/
theorem hasDerivAt_lengthAction_ibp {d : ℕ} {L : ℝ} (hL : 0 ≤ L) (lam : ℝ)
    {γ φ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 2 γ) (hφ : ContDiff ℝ 1 φ)
    (hunit : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1) (hφ0 : φ 0 = 0) (hφL : φ L = 0) :
    HasDerivAt (fun h : ℝ ↦ lam * lengthAction L (fun s ↦ γ s + h • φ s))
      (-lam * ∫ s in (0 : ℝ)..L, ⟪deriv (deriv γ) s, φ s⟫_ℝ) 0 := by
  have hibp := intervalIntegral_inner_deriv_eq_sub (a := 0) (b := L) (hγ.deriv' (n := 1)) hφ
  rw [hφ0, hφL] at hibp; simp only [inner_zero_right, sub_self, zero_sub] at hibp
  exact (hasDerivAt_lengthAction hL lam (hγ.of_le (by norm_num)) hφ hunit).congr_deriv
    (by rw [hibp]; ring)

/-- Local invariance of the average-distance integral on a knot-free subinterval `[a, b]`. -/
theorem eventuallyEq_integral_infDist_rpow_of_knotFree {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : IsCompact F) (hsupp : μ.support ⊆ F) (p : ℝ) {L a b : ℝ} (hab_sub : Icc a b ⊆ Ioo 0 L)
    {γ φ : ℝ → EuclideanSpace ℝ (Fin d)} (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_zero : ∀ s, s ∉ Ioo a b → φ s = 0)
    (hknot : ∀ x ∈ F, infDist x (γ '' (Icc 0 L \ Ioo a b)) < infDist x (γ '' Icc a b)) :
    (fun h : ℝ ↦ ∫ x, infDist x ((fun s ↦ γ s + h • φ s) '' Icc 0 L) ^ p ∂μ) =ᶠ[𝓝 0]
      fun _ ↦ ∫ x, infDist x (γ '' Icc 0 L) ^ p ∂μ := by
  by_cases hab : a < b
  · have h0a : 0 < a := (hab_sub (left_mem_Icc.2 hab.le)).1
    have hbL : b < L := (hab_sub (right_mem_Icc.2 hab.le)).2
    by_cases hFne : F.Nonempty
    · set S_out := γ '' (Icc 0 L \ Ioo a b); set S_in := γ '' Icc a b
      have hSout_ne : S_out.Nonempty :=
        ⟨γ 0, 0, ⟨⟨le_rfl, by linarith⟩, fun h ↦ h0a.not_ge h.1.le⟩, rfl⟩
      obtain ⟨x₀, hx₀F, hx₀_min⟩ := hF.exists_isMinOn hFne
        ((continuous_infDist_pt S_in).sub (continuous_infDist_pt S_out)).continuousOn
      set η : ℝ := infDist x₀ S_in - infDist x₀ S_out
      have hη : 0 < η := sub_pos.2 (hknot x₀ hx₀F)
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn hφ_cont)
      set δ : ℝ := η / (max M 0 + 1); have hδ : 0 < δ := by positivity
      have hstep : ∀ x ∈ F, ∀ r : ℝ, |r| < δ →
          infDist x ((fun s ↦ γ s + r • φ s) '' Icc 0 L) = infDist x S_out := fun x hx r hr ↦ by
        have hsub : S_out ⊆ (fun s ↦ γ s + r • φ s) '' Icc 0 L := by
          rintro _ ⟨s, ⟨hsIcc, hsnot⟩, rfl⟩
          exact ⟨s, hsIcc, by dsimp only; rw [hφ_zero s hsnot, smul_zero, add_zero]⟩
        refine le_antisymm (infDist_le_infDist_of_subset hsub hSout_ne)
          ((le_infDist (hSout_ne.mono hsub)).2 ?_)
        rintro _ ⟨s, hsIcc, rfl⟩; by_cases hs : s ∈ Ioo a b
        · have hpos : (0 : ℝ) < max M 0 + 1 := by positivity
          have hφ_le : ‖φ s‖ ≤ max M 0 :=
            (hM ⟨s, Ioo_subset_Icc_self hs, rfl⟩).trans (le_max_left M 0)
          have hdp : dist (γ s + r • φ s) (γ s) < η := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
            exact (by nlinarith [abs_nonneg r] : |r| * ‖φ s‖ ≤ |r| * (max M 0 + 1)).trans_lt
              ((mul_lt_mul_of_pos_right hr hpos).trans_eq
                (by simp only [δ]; field_simp [hpos.ne']))
          have hgap : η ≤ infDist x S_in - infDist x S_out := hx₀_min hx
          have hSin := infDist_le_dist_of_mem (x := x) (s := S_in) ⟨s, Ioo_subset_Icc_self hs, rfl⟩
          linarith [dist_triangle x (γ s + r • φ s) (γ s)]
        · dsimp only; rw [hφ_zero s hs, smul_zero, add_zero]
          exact infDist_le_dist_of_mem ⟨s, ⟨hsIcc, hs⟩, rfl⟩
      filter_upwards [ball_mem_nhds 0 hδ] with h hh; refine integral_congr_ae ?_
      filter_upwards [μ.support_mem_ae] with x hx
      rw [hstep x (hsupp hx) h (by simpa [Metric.mem_ball, Real.dist_eq] using hh),
        show infDist x (γ '' Icc 0 L) = infDist x S_out by
          simpa using hstep x (hsupp hx) 0 (by simpa using hδ)]
    · rw [not_nonempty_iff_eq_empty] at hFne
      exact Filter.Eventually.of_forall fun _ ↦ integral_congr_ae (by
        filter_upwards [μ.support_mem_ae] with x hx
        exact (Set.notMem_empty x (hFne ▸ hsupp hx)).elim)
  · exact Filter.Eventually.of_forall fun _ ↦ by
      simp [fun s ↦ hφ_zero s (by rw [Ioo_eq_empty hab]; exact notMem_empty s)]

/-- Zero derivative of the average-distance integral under knot-free perturbations. -/
theorem hasDerivAt_integral_infDist_rpow_of_knotFree {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : IsCompact F) (hsupp : μ.support ⊆ F) (p : ℝ) {L a b : ℝ} (hab_sub : Icc a b ⊆ Ioo 0 L)
    {γ φ : ℝ → EuclideanSpace ℝ (Fin d)} (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_zero : ∀ s, s ∉ Ioo a b → φ s = 0)
    (hknot : ∀ x ∈ F, infDist x (γ '' (Icc 0 L \ Ioo a b)) < infDist x (γ '' Icc a b)) :
    HasDerivAt (fun h : ℝ ↦ ∫ x, infDist x ((fun s ↦ γ s + h • φ s) '' Icc 0 L) ^ p ∂μ) 0 0 :=
  (hasDerivAt_const 0 _).congr_of_eventuallyEq
    (eventuallyEq_integral_infDist_rpow_of_knotFree hF hsupp p hab_sub hφ_cont hφ_zero hknot)

private theorem setIntegral_Ioo_split_two {f : ℝ → ℝ} {a b L : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbL : b ≤ L) (hint : IntegrableOn f (Ioo 0 L) volume) :
    ∫ s in Ioo 0 L, f s =
      (∫ s in Ioo 0 a, f s) + (∫ s in Ioo a b, f s) + (∫ s in Ioo b L, f s) := by
  have hI : ∀ x y : ℝ, x ≤ y → ∫ s in Ioo x y, f s = ∫ s in x..y, f s := fun x y hxy ↦ by
    rw [intervalIntegral.integral_of_le hxy, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hi : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ L → IntervalIntegrable f volume x y :=
    fun x y hx hxy hy ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hxy).2
      (hint.mono_set (Ioo_subset_Ioo hx hy))
  rw [hI 0 L (ha.trans (hab.trans hbL)), hI 0 a ha, hI a b hab, hI b L hbL]
  linarith [intervalIntegral.integral_add_adjacent_intervals
      (hi 0 a le_rfl ha (hab.trans hbL)) (hi a b ha hab hbL),
    intervalIntegral.integral_add_adjacent_intervals
      (hi 0 b le_rfl (ha.trans hab) hbL) (hi b L (ha.trans hab) hbL le_rfl)]

/-- Local elastica minimization on knot-free subintervals via `H²` arc-length gluing. -/
theorem local_elastica_minimization_of_knotFree {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {lam eps p : ℝ}
    {γ σ : ArcLengthCurve d} (hγH2 : γ.MemH2) (hσH2 : σ.MemH2)
    (hmin : ∀ ψ : ArcLengthCurve d,
      curvPenalizedEnergy μ lam eps p γ ≤ curvPenalizedEnergy μ lam eps p ψ)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ γ.length)
    (hpt0 : σ 0 = γ t₀) (hpt1 : σ σ.length = γ t₁)
    (htan0 : derivWithin σ (Icc 0 σ.length) 0 = derivWithin γ (Icc 0 γ.length) t₀)
    (htan1 : derivWithin σ (Icc 0 σ.length) σ.length = derivWithin γ (Icc 0 γ.length) t₁)
    (hknot : ∀ x ∈ μ.support, infDist x (γ '' (Icc 0 γ.length \ Ioo t₀ t₁)) ≤
      min (infDist x (γ '' Icc t₀ t₁)) (infDist x σ.curveImage)) :
    lam * (t₁ - t₀) + eps * ∫ s in Ioo t₀ t₁, ‖γ.curvatureVec s‖ ^ 2 ≤
      lam * σ.length + eps * σ.curvatureSqIntegral := by
  set S_out := γ '' (Icc 0 γ.length \ Ioo t₀ t₁)
  have hSout_ne : S_out.Nonempty :=
    ⟨γ 0, 0, ⟨left_mem_Icc.2 γ.length_nonneg, fun h ↦ ht₀.not_gt h.1⟩, rfl⟩
  have hinf : ∀ x {A : Set (EuclideanSpace ℝ (Fin d))}, A.Nonempty →
      infDist x S_out ≤ infDist x A → infDist x (S_out ∪ A) = infDist x S_out :=
    fun x {_} _ hle ↦ le_antisymm (infDist_le_infDist_of_subset subset_union_left hSout_ne)
      ((le_infDist (hSout_ne.mono subset_union_left)).2 fun y hy ↦
        hy.elim infDist_le_dist_of_mem fun hyA ↦ hle.trans (infDist_le_dist_of_mem hyA))
  rcases eq_or_lt_of_le γ.length_nonneg with hγ0 | hγL
  · have ht0 : t₀ = 0 := by linarith
    have ht1 : t₁ = 0 := by linarith
    have hγi : γ.curveImage = {γ 0} := by
      rw [ArcLengthCurve.curveImage_def, ← γ.length_eq_domainLen, ← hγ0, Icc_self, image_singleton]
    have hdist : ∫ x, infDist x σ.curveImage ^ p ∂μ = ∫ x, infDist x γ.curveImage ^ p ∂μ := by
      refine integral_congr_ae ?_; filter_upwards [μ.support_mem_ae] with x hx
      have hinf_eq : infDist x σ.curveImage = infDist x γ.curveImage := by
        rw [hγi]
        exact le_antisymm
          (infDist_le_infDist_of_subset (singleton_subset_iff.2 (by
            rw [← ht0, ← hpt0, ArcLengthCurve.curveImage_def]
            exact ⟨0, left_mem_Icc.2 σ.domainLen_nonneg, rfl⟩)) (singleton_nonempty _))
          (by simpa [S_out, ← hγ0, ht0, ht1] using (hknot x hx).trans (min_le_right _ _))
      rw [hinf_eq]
    have hineq := hmin σ
    rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hγH2, curvPenalizedEnergy_of_memH2 _ _ _ _ hσH2,
      EReal.coe_le_coe_iff, avgDistCurveEnergy_def, avgDistCurveEnergy_def, hdist,
      ArcLengthCurve.curvatureSqIntegral_def, ← hγ0] at hineq
    simp [ht0, ht1] at hineq ⊢; linarith
  have hσL : 0 < σ.length := by
    by_contra hle; have h1 := γ.norm_derivWithin_Icc_of_memH2 hγL hγH2 ⟨ht₀, ht₀₁.trans ht₁⟩
    have h0 : derivWithin σ {0} 0 = 0 := by
      classical rw [derivWithin, fderivWithin_def,
        ite_eq_left_iff.mpr fun h ↦ (h HasFDerivWithinAt.singleton).elim]; rfl
    rw [← htan0, le_antisymm (le_of_not_gt hle) σ.length_nonneg, Icc_self, h0, norm_zero] at h1
    exact zero_ne_one h1
  set b₁ : ℝ := t₀; set b₂ : ℝ := t₀ + σ.length; set L : ℝ := b₂ + (γ.length - t₁)
  have hLpos : 0 < L := by linarith
  have hproj : ∀ r ∈ Icc 0 L, (projIcc 0 L hLpos.le r : ℝ) = r := fun r hr ↦ by
    simp [projIcc_of_mem hLpos.le hr]
  let T : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    if s ≤ b₁ then γ.tangentMap hγL hγH2 (projIcc 0 γ.length hγL.le s)
    else if s ≤ b₂ then σ.tangentMap hσL hσH2 (projIcc 0 σ.length hσL.le (s + -b₁))
    else γ.tangentMap hγL hγH2 (projIcc 0 γ.length hγL.le (s + (t₁ - b₂)))
  let K : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ if s < b₁ then γ.curvatureVec s
    else if s < b₂ then σ.curvatureVec (s + -b₁) else γ.curvatureVec (s + (t₁ - b₂))
  have hT_norm : ∀ s, ‖T s‖ = 1 := fun s ↦ by dsimp only [T]; split_ifs <;> simp
  have hT_cont : Continuous T :=
    Continuous.if_le ((γ.tangentMap hγL hγH2).continuous.comp continuous_projIcc)
      (Continuous.if_le ((σ.tangentMap hσL hσH2).continuous.comp
          (continuous_projIcc.comp (continuous_id.add continuous_const)))
        ((γ.tangentMap hγL hγH2).continuous.comp
          (continuous_projIcc.comp (continuous_id.add continuous_const)))
        continuous_id continuous_const fun s (hs : s = b₂) ↦ by
          rw [hs, show b₂ + -b₁ = σ.length by ring, show b₂ + (t₁ - b₂) = t₁ by ring,
            projIcc_of_mem hσL.le (right_mem_Icc.2 hσL.le),
            projIcc_of_mem hγL.le ⟨ht₀.trans ht₀₁, ht₁⟩,
            ← σ.derivWithin_Icc_of_memH2 hσL hσH2 (right_mem_Icc.2 hσL.le), htan1,
            γ.derivWithin_Icc_of_memH2 hγL hγH2 ⟨ht₀.trans ht₀₁, ht₁⟩])
      continuous_id continuous_const fun s (hs : s = b₁) ↦ by
        rw [hs, ite_eq_left_iff.mpr fun h ↦ (h (by linarith : b₁ ≤ b₂)).elim, add_neg_cancel,
          projIcc_of_mem hγL.le ⟨ht₀, ht₀₁.trans ht₁⟩,
          projIcc_of_mem hσL.le (left_mem_Icc.2 hσL.le),
          ← γ.derivWithin_Icc_of_memH2 hγL hγH2 ⟨ht₀, ht₀₁.trans ht₁⟩, ← htan0,
          σ.derivWithin_Icc_of_memH2 hσL hσH2 (left_mem_Icc.2 hσL.le)]
  let η : ArcLengthCurve d := {
    domainLen := L, domainLen_nonneg := hLpos.le
    toFun := fun s ↦ γ 0 + ∫ r in (0 : ℝ)..(projIcc 0 L hLpos.le s : ℝ), T r
    eq_projIcc := fun s ↦ by rw [hproj _ (projIcc 0 L hLpos.le s).2]
    lipschitzOn := ⟨1, fun r hr s hs ↦ by
      simp only [hproj r hr, hproj s hs, edist_dist, dist_eq_norm, one_mul, ENNReal.coe_one,
        add_sub_add_left_eq_sub]; apply ENNReal.ofReal_le_ofReal
      rw [intervalIntegral.integral_interval_sub_left
        (hT_cont.intervalIntegrable 0 r) (hT_cont.intervalIntegrable 0 s)]
      exact intervalIntegral.norm_integral_le_abs_integral_norm.trans_eq
        (by simp [hT_norm, Real.norm_eq_abs])⟩
    unit_speed := (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs ↦ by
      have heq : (fun r ↦ γ 0 + ∫ u in (0 : ℝ)..(projIcc 0 L hLpos.le r : ℝ), T u) =ᶠ[𝓝 s]
          fun r ↦ γ 0 + ∫ u in (0 : ℝ)..r, T u := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr; rw [hproj r (Ioo_subset_Icc_self hr)]
      have hd : HasDerivAt (fun r ↦ γ 0 + ∫ u in (0 : ℝ)..r, T u) (T s) s := by
        simpa using (intervalIntegral.integral_hasDerivAt_right (hT_cont.intervalIntegrable 0 s)
          (hT_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hT_cont.continuousAt).const_add (γ 0)
      rw [heq.deriv_eq, hd.deriv, hT_norm s]) }
  have hηlen : η.length = L := η.length_eq_domainLen; have hηL : 0 < η.length := hηlen ▸ hLpos
  have hcongr_seg : ∀ {f g : ℝ → EuclideanSpace ℝ (Fin d)} {c₀ c₁ x : ℝ}, x ∈ Icc c₀ c₁ →
      (∀ r ∈ Ioo c₀ c₁, f r = g r) → ∫ r in c₀..x, f r = ∫ r in c₀..x, g r :=
    fun {_ _ _ c₁ _} hx hfg ↦ intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_iff.2 (show volume {r : ℝ | ¬r ≠ c₁} = 0 by simp)] with r hr hrmem
      rw [uIoc_of_le hx.1] at hrmem; exact hfg r ⟨hrmem.1, lt_of_le_of_ne (hrmem.2.trans hx.2) hr⟩)
  have hstep_η : ∀ {φ : ArcLengthCurve d} (hφL : 0 < φ.length) (hφH2 : φ.MemH2) {c₀ c₁ sh : ℝ},
      0 ≤ c₀ → c₁ ≤ L → 0 ≤ c₀ + sh → c₁ + sh ≤ φ.length →
      (∀ r ∈ Ioo c₀ c₁, T r = φ.tangentMap hφL hφH2 (projIcc 0 φ.length hφL.le (r + sh))) →
      η c₀ = φ (c₀ + sh) → ∀ s ∈ Icc c₀ c₁, η s = φ (s + sh) :=
    fun {φ} hφL hφH2 {c₀ _ sh} hc hd hcs _ hTeq hηc s hs ↦ by
      change γ 0 + ∫ r in (0 : ℝ)..(projIcc 0 L hLpos.le s : ℝ), T r = φ (s + sh)
      have hηc' : γ 0 + ∫ r in (0 : ℝ)..c₀, T r = φ (c₀ + sh) := by
        simpa [η, hproj c₀ ⟨hc, hs.1.trans (hs.2.trans hd)⟩] using hηc
      rw [hproj s ⟨hc.trans hs.1, hs.2.trans hd⟩,
        ← intervalIntegral.integral_add_adjacent_intervals (hT_cont.intervalIntegrable 0 c₀)
          (hT_cont.intervalIntegrable c₀ s), ← add_assoc, hηc', hcongr_seg hs hTeq,
        intervalIntegral.integral_comp_add_right
          (fun u ↦ φ.tangentMap hφL hφH2 (projIcc 0 φ.length hφL.le u)) sh,
        ← φ.sub_eq_intervalIntegral_tangentMap hφL hφH2 ⟨hcs, by linarith [hs.1, hs.2]⟩
          ⟨by linarith [hs.1], by linarith [hs.2]⟩, add_sub_cancel]
  have hη1 : ∀ s ∈ Icc 0 b₁, η s = γ (s + 0) :=
    hstep_η hγL hγH2 le_rfl (by linarith) (by norm_num) (by linarith)
      (fun r hr ↦ by simp [T, hr.2.le])
      (by change γ 0 + ∫ r in (0 : ℝ)..(projIcc 0 L hLpos.le 0 : ℝ), T r = γ (0 + 0)
          rw [hproj 0 (left_mem_Icc.2 hLpos.le)]; simp)
  have hη2 : ∀ s ∈ Icc b₁ b₂, η s = σ (s + -b₁) :=
    hstep_η hσL hσH2 ht₀ (by linarith) (by linarith) (by linarith)
      (fun r hr ↦ by simp [T, not_le.2 hr.1, hr.2.le])
      (by rw [hη1 b₁ (right_mem_Icc.2 ht₀), add_zero, add_neg_cancel, hpt0])
  have hη3 : ∀ s ∈ Icc b₂ L, η s = γ (s + (t₁ - b₂)) :=
    hstep_η hγL hγH2 (by linarith) le_rfl (by linarith) (by linarith)
      (fun r hr ↦ by simp [T, not_le.2 (by linarith [hr.1] : b₁ < r), not_le.2 hr.1])
      (by rw [hη2 b₂ (right_mem_Icc.2 (by linarith)), show b₂ + -b₁ = σ.length by ring,
            show b₂ + (t₁ - b₂) = t₁ by ring, hpt1])
  have hK_seg : ∀ {φ : ArcLengthCurve d}, φ.MemH2 → ∀ (c₀ c₁ sh : ℝ), 0 ≤ c₀ + sh →
      c₁ + sh ≤ φ.length → (∀ r ∈ Ioo c₀ c₁, K r = φ.curvatureVec (r + sh)) →
      MemLp K 2 (volume.restrict (Ioo c₀ c₁)) := fun {φ} hφH2 c₀ c₁ sh hcs hds hKeq ↦ by
    have hpre : (· + sh) ⁻¹' Ioo (c₀ + sh) (c₁ + sh) = Ioo c₀ c₁ := by
      ext s; simp [mem_Ioo]
    have hmp : MeasurePreserving (· + sh)
        (volume.restrict (Ioo c₀ c₁)) (volume.restrict (Ioo (c₀ + sh) (c₁ + sh))) := by
      simpa [hpre] using (measurePreserving_add_right volume sh).restrict_preimage
        (s := Ioo (c₀ + sh) (c₁ + sh)) measurableSet_Ioo
    have h2m := (memLp_two_iff_integrable_sq_norm
      ((φ.integrableOn_curvatureVec_Icc hφH2).mono_set Ioo_subset_Icc_self).aestronglyMeasurable).2
      (φ.integrableOn_curvatureVec_sq hφH2)
    exact ((h2m.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hcs hds)
      le_rfl)).comp_measurePreserving hmp).ae_eq ((ae_restrict_iff' measurableSet_Ioo).2
        (Filter.Eventually.of_forall fun r hr ↦ (hKeq r hr).symm))
  have hK_memLp : MemLp K 2 (volume.restrict (Ioo 0 L)) := by
    have hae_sp : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
        (Ioo 0 b : Set ℝ) =ᵐ[volume] Ioo 0 a ∪ Ioo a b := fun {a b} ha hab ↦ by
      rw [Set.Ioo_union_Ioo_eq_Ioo_sdiff_singleton ha hab]
      exact (sdiff_ae_eq_self.2 (by simp [measure_inter_null_of_null_right])).symm
    have hmu : ∀ {s t : Set ℝ}, MemLp K 2 (volume.restrict s) → MemLp K 2 (volume.restrict t) →
        MemLp K 2 (volume.restrict (s ∪ t)) := fun hs ht ↦
      (memLp_two_iff_integrable_sq_norm
        (aestronglyMeasurable_union_iff.2 ⟨hs.aestronglyMeasurable, ht.aestronglyMeasurable⟩)).2
        (IntegrableOn.union ((memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).1 hs)
          ((memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).1 ht))
    rw [Measure.restrict_congr_set (hae_sp (by linarith : 0 ≤ b₂) (by linarith : b₂ ≤ L))]
    refine hmu ?_ (hK_seg hγH2 b₂ L (t₁ - b₂) (by linarith) (by linarith)
      fun s hs ↦ by simp [K, not_lt.2 (by linarith [hs.1] : b₁ ≤ s), not_lt.2 hs.1.le])
    rw [Measure.restrict_congr_set (hae_sp ht₀ (by linarith : b₁ ≤ b₂))]
    exact hmu (hK_seg hγH2 0 b₁ 0 (by norm_num) (by linarith) fun s hs ↦ by simp [K, hs.2])
      (hK_seg hσH2 b₁ b₂ (-b₁) (by linarith) (by linarith)
        fun s hs ↦ by simp [K, not_lt.2 hs.1.le, hs.2])
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hK_int : IntegrableOn K (Ioo 0 L) volume := hK_memLp.integrable one_le_two
  have hT_int : ∀ s ∈ Ioo 0 L, T s = T 0 + ∫ r in (0 : ℝ)..s, K r := fun s hs ↦ by
    have hKii : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → IntervalIntegrable K volume x y :=
      fun x y hx hxy hy ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hxy).2
        (hK_int.mono_set (Ioo_subset_Ioo hx hy))
    have hstep_K : ∀ {φ : ArcLengthCurve d} (hφL : 0 < φ.length), φ.MemH2 → ∀ (c₀ c₁ sh : ℝ),
        c₀ ≤ c₁ → 0 ≤ c₀ + sh → c₁ + sh ≤ φ.length →
        (∀ r ∈ Ioo c₀ c₁, K r = φ.curvatureVec (r + sh)) → ∀ x ∈ Icc c₀ c₁, ∫ r in c₀..x, K r =
          derivWithin φ (Icc 0 φ.length) (x + sh) - derivWithin φ (Icc 0 φ.length) (c₀ + sh) :=
      fun {φ} hφL hφH2 c₀ _ sh _ hcs _ hKeq x hx ↦ by
        rw [hcongr_seg hx hKeq, intervalIntegral.integral_comp_add_right φ.curvatureVec sh,
          ← φ.derivWithin_sub_eq_intervalIntegral_curvatureVec hφL hφH2
            ⟨hcs, by linarith⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    have hT0 : T 0 = derivWithin γ (Icc 0 γ.length) 0 := by
      rw [γ.derivWithin_Icc_of_memH2 hγL hγH2 (left_mem_Icc.2 hγL.le)]; simp [T, ht₀]
    have hseg1 := hstep_K hγL hγH2 0 b₁ 0 ht₀ (by norm_num) (by linarith)
      fun r hr ↦ by simp [K, hr.2]
    have hseg2 := hstep_K hσL hσH2 b₁ b₂ (-b₁) (by linarith) (by linarith) (by linarith)
      fun r hr ↦ by simp [K, not_lt.2 hr.1.le, hr.2]
    have hseg3 := hstep_K hγL hγH2 b₂ L (t₁ - b₂) (by linarith) (by linarith) (by linarith)
      fun r hr ↦ by simp [K, not_lt.2 (by linarith [hr.1] : b₁ ≤ r), not_lt.2 hr.1.le]
    by_cases h1 : s ≤ b₁
    · have hsγ : s ∈ Icc 0 γ.length := ⟨hs.1.le, h1.trans (ht₀₁.trans ht₁)⟩
      rw [hT0, hseg1 s ⟨hs.1.le, h1⟩, add_zero, add_zero, add_sub_cancel,
        γ.derivWithin_Icc_of_memH2 hγL hγH2 hsγ]; simp [T, h1, projIcc_of_mem hγL.le hsγ]
    · by_cases h2 : s ≤ b₂
      · have hsσ : s + -b₁ ∈ Icc 0 σ.length := ⟨by linarith, by linarith⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (hKii 0 b₁ le_rfl ht₀ (by linarith)) (hKii b₁ s ht₀ (le_of_not_ge h1) hs.2.le),
          hT0, hseg1 b₁ (right_mem_Icc.2 ht₀), hseg2 s ⟨le_of_not_ge h1, h2⟩, add_zero, add_zero,
          add_neg_cancel, htan0, show T s = derivWithin σ (Icc 0 σ.length) (s + -b₁) by
            simp [T, h1, h2, projIcc_of_mem hσL.le hsσ,
              σ.derivWithin_Icc_of_memH2 hσL hσH2 hsσ]]; abel
      · have hsγ : s + (t₁ - b₂) ∈ Icc 0 γ.length := ⟨by linarith, by linarith [hs.2]⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (hKii 0 b₂ le_rfl (by linarith) (by linarith))
            (hKii b₂ s (by linarith) (le_of_not_ge h2) hs.2.le),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hKii 0 b₁ le_rfl ht₀ (by linarith)) (hKii b₁ b₂ ht₀ (by linarith) (by linarith)),
          hT0, hseg1 b₁ (right_mem_Icc.2 ht₀), hseg2 b₂ (right_mem_Icc.2 (by linarith)),
          hseg3 s ⟨le_of_not_ge h2, hs.2.le⟩, add_zero, add_zero, add_neg_cancel,
          show b₂ + -b₁ = σ.length by ring, show b₂ + (t₁ - b₂) = t₁ by ring, htan0, htan1,
          show T s = derivWithin γ (Icc 0 γ.length) (s + (t₁ - b₂)) by
            simp [T, h1, h2, projIcc_of_mem hγL.le hsγ,
              γ.derivWithin_Icc_of_memH2 hγL hγH2 hsγ]]; abel
  have hηH2 : η.MemH2 := by
    rw [ArcLengthCurve.memH2_def, hηlen]; intro _ i
    have hmc : ∀ {f : ℝ → ℝ}, Continuous f → MemLp f 2 (volume.restrict (Ioo 0 L)) := fun h ↦
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).2
        ((h.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    have hmem0 := hmc ((EuclideanSpace.proj i).continuous.comp η.continuous)
    have hmem1 := hmc ((EuclideanSpace.proj i).continuous.comp hT_cont)
    have hm2 := (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
      hK_memLp.aestronglyMeasurable
    have hmem2 : MemLp (fun t ↦ K t i) 2 (volume.restrict (Ioo 0 L)) :=
      (memLp_two_iff_integrable_sq_norm hm2).2
        (((memLp_two_iff_integrable_sq_norm hK_memLp.aestronglyMeasurable).1 hK_memLp).mono'
          (hm2.norm.pow 2) (Filter.Eventually.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (K t) i) 2))
    have hweak : ∀ {F G : ℝ → EuclideanSpace ℝ (Fin d)}, IntegrableOn G (Ioo 0 L) volume →
        IntegrableOn (fun s ↦ G s i) (Ioo 0 L) volume →
        (∀ s ∈ Ioo 0 L, F s = F 0 + ∫ r in (0 : ℝ)..s, G r) → HasWeakLineDerivOn volume
          ⟨Ioo 0 L, isOpen_Ioo⟩ (fun s ↦ F s i) (fun s ↦ G s i) 1 := fun {F G} hG hGi hFG ↦
      (((hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo 0 L, isOpen_Ioo⟩)
        (v := (1 : ℝ)) (F 0 i)).add (hasWeakLineDerivOn_intervalIntegral_left hGi)).congr_ae
        ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs ↦ by
          dsimp only [Pi.add_apply]; rw [hFG s hs, PiLp.add_apply]
          exact congrArg (_ + ·) ((EuclideanSpace.proj i).intervalIntegral_comp_comm
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).2
              (hG.mono_set (Ioo_subset_Ioo le_rfl hs.2.le))))))).congr_ae_deriv
        (EventuallyEq.of_eq (zero_add _))
    have hf : ∀ s ∈ Ioo 0 L, η s = η 0 + ∫ r in (0 : ℝ)..s, T r := fun s hs ↦ by
      change γ 0 + ∫ r in (0 : ℝ)..(projIcc 0 L hLpos.le s : ℝ), T r =
        (γ 0 + ∫ r in (0 : ℝ)..(projIcc 0 L hLpos.le 0 : ℝ), T r) + _
      rw [hproj s (Ioo_subset_Icc_self hs), hproj 0 (left_mem_Icc.2 hLpos.le)]; simp
    obtain ⟨w, hw, _, _⟩ := Wkp.exists_two_of_hasWeakLineDerivOn hmem0 hmem1 hmem2
      (hweak (hT_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hmem1.integrable one_le_two) hf) (hweak hK_int (hmem2.integrable one_le_two) hT_int)
    exact ⟨w, hw⟩
  have himg_orig : γ.curveImage = S_out ∪ γ '' Icc t₀ t₁ := by
    rw [ArcLengthCurve.curveImage_def, ← γ.length_eq_domainLen]; dsimp only [S_out]
    rw [← image_union]; congr 1; ext s; simp only [mem_Icc, mem_union, Set.mem_sdiff, mem_Ioo]
    exact ⟨fun hs ↦ if h : t₀ < s ∧ s < t₁ then Or.inr ⟨h.1.le, h.2.le⟩ else Or.inl ⟨hs, h⟩,
      fun h ↦ h.elim And.left fun ⟨h1, h2⟩ ↦ ⟨ht₀.trans h1, h2.trans ht₁⟩⟩
  have himg_new : η.curveImage = S_out ∪ σ.curveImage := by
    rw [ArcLengthCurve.curveImage_def, ArcLengthCurve.curveImage_def, ← η.length_eq_domainLen,
      ← σ.length_eq_domainLen, hηlen]
    ext y; simp only [S_out, mem_image, mem_union, Set.mem_sdiff, mem_Icc, mem_Ioo]
    refine ⟨fun ⟨s, hs, hy⟩ ↦ ?_, ?_⟩
    · subst hy; by_cases h1 : s ≤ b₁
      · exact Or.inl ⟨s, ⟨⟨hs.1, h1.trans (ht₀₁.trans ht₁)⟩, fun hc ↦ h1.not_gt hc.1⟩,
          by simpa using (hη1 s ⟨hs.1, h1⟩).symm⟩
      · by_cases h2 : s ≤ b₂
        · exact Or.inr ⟨s + -b₁, ⟨by linarith, by linarith⟩, (hη2 s ⟨le_of_not_ge h1, h2⟩).symm⟩
        · exact Or.inl ⟨s + (t₁ - b₂), ⟨⟨by linarith, by linarith [hs.2]⟩,
            fun hc ↦ (by linarith [hc.2] : False)⟩, (hη3 s ⟨le_of_not_ge h2, hs.2⟩).symm⟩
    · rintro (⟨s, ⟨hs, hnot⟩, rfl⟩ | ⟨s, hs, rfl⟩)
      · by_cases h1 : s ≤ b₁
        · exact ⟨s, ⟨hs.1, by linarith⟩, by simpa using hη1 s ⟨hs.1, h1⟩⟩
        · have hs1 : t₁ ≤ s := not_lt.1 fun hlt ↦ hnot ⟨lt_of_not_ge h1, hlt⟩
          exact ⟨s - (t₁ - b₂), ⟨by linarith, by linarith [hs.2]⟩, by
            rw [hη3 (s - (t₁ - b₂)) ⟨by linarith, by linarith [hs.2]⟩, sub_add_cancel]⟩
      · exact ⟨s + b₁, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
          rw [hη2 (s + b₁) ⟨by linarith [hs.1], by linarith [hs.2]⟩, add_neg_cancel_right]⟩
  have hdist_eq : ∫ x, infDist x η.curveImage ^ p ∂μ = ∫ x, infDist x γ.curveImage ^ p ∂μ := by
    refine integral_congr_ae ?_; filter_upwards [μ.support_mem_ae] with x hx
    rw [himg_new, himg_orig, hinf x σ.curveImage_nonempty ((hknot x hx).trans (min_le_right _ _)),
      hinf x (show (γ '' Icc t₀ t₁).Nonempty from ⟨γ t₀, t₀, left_mem_Icc.2 ht₀₁, rfl⟩)
        ((hknot x hx).trans (min_le_left _ _))]
  have hcurv_seg : ∀ {φ : ArcLengthCurve d} (hφL : 0 < φ.length), φ.MemH2 →
      ∀ {c₀ c₁ sh : ℝ}, 0 ≤ c₀ → c₀ ≤ c₁ → c₁ ≤ L → 0 ≤ c₀ + sh → c₁ + sh ≤ φ.length →
      (∀ r ∈ Icc c₀ c₁, η r = φ (r + sh)) → ∫ s in Ioo c₀ c₁, ‖η.curvatureVec s‖ ^ 2 =
        ∫ s in Ioo (c₀ + sh) (c₁ + sh), ‖φ.curvatureVec s‖ ^ 2 :=
    fun {φ} hφL hφH2 {c₀ c₁ sh} hc hcd hd hcs _ heq ↦ by
      have hpoint : EqOn (fun s ↦ ‖η.curvatureVec s‖ ^ 2)
          (fun s ↦ ‖φ.curvatureVec (s + sh)‖ ^ 2) (Ioo c₀ c₁) := fun s hs ↦ by
        dsimp only
        have hsη : s ∈ Ioo 0 η.length := by rw [hηlen]; exact ⟨hc.trans_lt hs.1, hs.2.trans_le hd⟩
        have hsφ : s + sh ∈ Ioo 0 φ.length := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hev : (η : ℝ → EuclideanSpace ℝ (Fin d)) =ᶠ[𝓝 s] fun r ↦ φ (r + sh) := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr; exact heq r (Ioo_subset_Icc_self hr)
        have h1 : deriv (fun r ↦ φ (r + sh)) =ᶠ[𝓝 s] fun r ↦ deriv φ (r + sh) :=
          Filter.Eventually.of_forall fun r ↦ deriv_comp_add_const φ sh r
        rw [η.curvatureVec_eq_deriv_deriv hηL hηH2 hsη,
          φ.curvatureVec_eq_deriv_deriv hφL hφH2 hsφ, hev.deriv.deriv_eq, h1.deriv_eq,
          deriv_comp_add_const (deriv φ) sh s]
      rw [setIntegral_congr_fun measurableSet_Ioo hpoint,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hcd,
        intervalIntegral.integral_comp_add_right (fun u ↦ ‖φ.curvatureVec u‖ ^ 2) sh,
        intervalIntegral.integral_of_le (by linarith),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hcurv_new : η.curvatureSqIntegral =
      (∫ s in Ioo 0 t₀, ‖γ.curvatureVec s‖ ^ 2) + σ.curvatureSqIntegral +
        (∫ s in Ioo t₁ γ.length, ‖γ.curvatureVec s‖ ^ 2) := by
    rw [ArcLengthCurve.curvatureSqIntegral_def, ArcLengthCurve.curvatureSqIntegral_def, hηlen,
      setIntegral_Ioo_split_two ht₀ (by linarith : b₁ ≤ b₂) (by linarith : b₂ ≤ L)
        (by rw [← hηlen]; exact η.integrableOn_curvatureVec_sq hηH2),
      hcurv_seg hγL hγH2 le_rfl ht₀ (by linarith) (by norm_num) (by linarith) hη1,
      hcurv_seg hσL hσH2 ht₀ (by linarith) (by linarith) (by linarith) (by linarith) hη2,
      hcurv_seg hγL hγH2 (by linarith) (by linarith) le_rfl (by linarith) (by linarith) hη3,
      zero_add, add_zero, add_neg_cancel, show b₂ + -b₁ = σ.length by ring,
      show b₂ + (t₁ - b₂) = t₁ by ring, show L + (t₁ - b₂) = γ.length by ring]
  have hcurv_orig := (ArcLengthCurve.curvatureSqIntegral_def γ).trans
    (setIntegral_Ioo_split_two ht₀ ht₀₁ ht₁ (γ.integrableOn_curvatureVec_sq hγH2))
  have hineq := hmin η
  rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hγH2, curvPenalizedEnergy_of_memH2 _ _ _ _ hηH2,
    EReal.coe_le_coe_iff, avgDistCurveEnergy_def, avgDistCurveEnergy_def, hdist_eq, hηlen,
    hcurv_new, hcurv_orig] at hineq; linarith

/-! ### Section 3: Euler–Lagrange equation, planar Frenet–Serret frame, and elastica ODE -/

/-- Stationarity against `C²` perturbations supported in `(t₀, t₁)` implies the vector
Euler–Lagrange equation pointwise on `(t₀, t₁)`. -/
theorem eulerLagrange_of_stationary {d : ℕ} {L t₀ t₁ lam eps : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ ≤ L) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 4 γ) (hunit : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1)
    (hstat : ∀ φ : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ 2 φ →
      Function.support φ ⊆ Ioo t₀ t₁ → HasDerivAt (fun h : ℝ ↦
        lam * lengthAction L (fun s ↦ γ s + h • φ s) +
          eps * geometricCurvatureAction L (fun s ↦ γ s + h • φ s)) 0 0) :
    ∀ s ∈ Ioo t₀ t₁, eps • ((3 : ℝ) • deriv (fun u ↦ ‖deriv (deriv γ) u‖ ^ 2 • deriv γ u) s +
        (2 : ℝ) • iteratedDeriv 4 γ s) - lam • deriv (deriv γ) s = 0 := by
  have hL : 0 < L := lt_of_le_of_lt ht₀ (ht₀₁.trans_le ht₁)
  let E : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    eps • ((3 : ℝ) • deriv (fun u ↦ ‖deriv (deriv γ) u‖ ^ 2 • deriv γ u) s +
        (2 : ℝ) • iteratedDeriv 4 γ s) - lam • deriv (deriv γ) s
  obtain ⟨hu_c1, h4c⟩ := contDiff_norm_sq_deriv_deriv_smul_deriv hγ
  have hcu' := hu_c1.continuous_deriv le_rfl
  have hc2 := ((hγ.deriv' (n := 3)).deriv' (n := 2)).continuous
  have hE_cont : Continuous E := by dsimp only [E]; fun_prop
  intro s₀ hs₀; by_contra hne; have hpos : 0 < ‖E s₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.1
    (((hE_cont.inner continuous_const).continuousAt).preimage_mem_nhds
      (Ioi_mem_nhds (by
        rw [real_inner_self_eq_norm_sq]; linarith : ‖E s₀‖ ^ 2 / 2 < ⟪E s₀, E s₀⟫_ℝ)))
  set r : ℝ := min r₁ (min (s₀ - t₀) (t₁ - s₀))
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min (sub_pos.2 hs₀.1) (sub_pos.2 hs₀.2))
  have hr_left : r ≤ s₀ - t₀ := (min_le_right r₁ _).trans (min_le_left _ _)
  have hr_right : r ≤ t₁ - s₀ := (min_le_right r₁ _).trans (min_le_right _ _)
  let b : ContDiffBump s₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ b s • E s₀
  have hφ : ContDiff ℝ 2 φ := (b.contDiff (n := 2)).smul contDiff_const
  have hsupp : Function.support φ ⊆ Ioo t₀ t₁ := fun s hs ↦ by
    have hbs : s ∈ Function.support b := fun h0 ↦ hs (by simp [φ, h0])
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hbs
    have hbs1 : s - s₀ < r / 2 := hbs.1
    have hbs2 : s₀ - s < r / 2 := hbs.2
    exact ⟨by linarith, by linarith⟩
  have hφ_out : ∀ s, s ∉ closedBall s₀ (r / 2) → φ s = 0 ∧ deriv φ s = 0 := fun s hs ↦ by
    have hev : φ =ᶠ[𝓝 s] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hs] with u hu
      exact Function.notMem_support.1 fun h ↦ hu (ball_subset_closedBall (b.support_eq ▸
        fun h0 ↦ h (by simp [φ, h0])))
    exact ⟨hev.eq_of_nhds, by simp [hev.deriv_eq]⟩
  obtain ⟨hφ0, hdφ0⟩ := hφ_out 0 fun h ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff] at h
    linarith
  obtain ⟨hφL, hdφL⟩ := hφ_out L fun h ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff] at h
    linarith
  have hd_curv :=
    (hasDerivAt_geometricCurvatureAction hL (hγ.of_le (by norm_num)) hφ hunit).const_mul eps
  rw [firstVariation_geometricCurvatureAction_ibp hγ hφ hφ0 hφL hdφ0 hdφL] at hd_curv
  have hsum := ((hasDerivAt_lengthAction_ibp hL.le lam (hγ.of_le (by norm_num))
    (hφ.of_le (by norm_num)) hunit hφ0 hφL).add hd_curv).unique (hstat φ hφ hsupp)
  have hcφ := hφ.continuous
  have hzero : ∫ s in (0 : ℝ)..L, ⟪E s, φ s⟫_ℝ = 0 := by
    simp_rw [show ∀ s, ⟪E s, φ s⟫_ℝ =
        ⟪eps • ((3 : ℝ) • deriv (fun u ↦ ‖deriv (deriv γ) u‖ ^ 2 • deriv γ u) s +
          (2 : ℝ) • iteratedDeriv 4 γ s), φ s⟫_ℝ - ⟪lam • deriv (deriv γ) s, φ s⟫_ℝ
      from fun s ↦ inner_sub_left _ _ _]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 L)
      (Continuous.intervalIntegrable (by fun_prop) 0 L),
      intervalIntegral_inner_smul_left, intervalIntegral_inner_smul_left]; linarith
  have hlt_int : ∫ _s in (s₀ - r / 4)..(s₀ + r / 4), (‖E s₀‖ ^ 2 / 2) ≤
      ∫ s in (s₀ - r / 4)..(s₀ + r / 4), ⟪E s, φ s⟫_ℝ :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hE_cont.inner hcφ).intervalIntegrable _ _) fun s hs ↦ by
        have hcb : s ∈ closedBall s₀ (r / 4) := by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]
          exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simpa only [φ, b.one_of_mem_closedBall hcb, one_smul] using
          (hr₁ (Metric.ball_subset_ball (min_le_left r₁ _)
            (Metric.closedBall_subset_ball (by linarith : r / 4 < r) hcb))).le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlt_int
  have hle_tot : ∫ s in (s₀ - r / 4)..(s₀ + r / 4), ⟪E s, φ s⟫_ℝ ≤
      ∫ s in (0 : ℝ)..L, ⟪E s, φ s⟫_ℝ := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hL.le]
    refine setIntegral_mono_set
      ((hE_cont.inner hcφ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun s ↦ ?_)
      (Filter.Eventually.of_forall (Ioc_subset_Ioc (by linarith) (by linarith)))
    change 0 ≤ ⟪E s, b s • E s₀⟫_ℝ; rw [inner_smul_right]
    by_cases hs : s ∈ ball s₀ (r / 2)
    · have hlt : ‖E s₀‖ ^ 2 / 2 < ⟪E s, E s₀⟫_ℝ :=
        hr₁ (Metric.ball_subset_ball ((half_lt_self hr_pos).le.trans (min_le_left r₁ _)) hs)
      exact mul_nonneg b.nonneg (by linarith)
    · rw [b.zero_of_le_dist (not_lt.1 (mt mem_ball.2 hs)), zero_mul]
  nlinarith [mul_pos hr_pos hpos]

/-- Quarter-turn counterclockwise normal rotation `n(v) = (-v₁, v₀)` in `ℝ²`. -/
def planarNormal (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]

theorem planarNormal_def (v : EuclideanSpace ℝ (Fin 2)) :
    planarNormal v = WithLp.toLp 2 ![-v 1, v 0] := by rfl

@[simp] theorem planarNormal_zero_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarNormal v 0 = -v 1 := by rfl

@[simp] theorem planarNormal_one_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarNormal v 1 = v 0 := by rfl

@[simp] theorem planarNormal_planarNormal (v : EuclideanSpace ℝ (Fin 2)) :
    planarNormal (planarNormal v) = -v := by ext i; fin_cases i <;> simp

@[simp] theorem planarNormal_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarNormal (c • v) = c • planarNormal v := by ext i; fin_cases i <;> simp

@[simp] theorem inner_self_planarNormal (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, planarNormal v⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

@[simp] theorem norm_planarNormal (v : EuclideanSpace ℝ (Fin 2)) : ‖planarNormal v‖ = ‖v‖ := by
  have hsq : ‖planarNormal v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (planarNormal v), norm_nonneg v]

private noncomputable def planarNormalCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap {
    toFun := planarNormal
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
    map_smul' := fun c x ↦ by simp }

/-- Signed curvature `κ(s) := ⟪γ''(s), n(γ'(s))⟫` of a planar curve `γ : ℝ → ℝ²`. -/
noncomputable def signedCurvature (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  ⟪deriv (deriv γ) s, planarNormal (deriv γ s)⟫_ℝ

theorem signedCurvature_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    signedCurvature γ s = ⟪deriv (deriv γ) s, planarNormal (deriv γ s)⟫_ℝ := by rfl

/-- Planar Frenet–Serret identities for a `C⁴` unit-speed curve `γ : ℝ → ℝ²` on `(t₀, t₁)`. -/
theorem planar_frenetSerret {t₀ t₁ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ 4 γ) (hunit : ∀ s ∈ Ioo t₀ t₁, ‖deriv γ s‖ = 1)
    {s : ℝ} (hs : s ∈ Ioo t₀ t₁) :
    deriv (deriv γ) s = signedCurvature γ s • planarNormal (deriv γ s) ∧
      ‖deriv (deriv γ) s‖ ^ 2 = signedCurvature γ s ^ 2 ∧
      iteratedDeriv 3 γ s = deriv (signedCurvature γ) s • planarNormal (deriv γ s) -
        signedCurvature γ s ^ 2 • deriv γ s ∧
      iteratedDeriv 4 γ s = (deriv (deriv (signedCurvature γ)) s - signedCurvature γ s ^ 3) •
        planarNormal (deriv γ s) -
          (3 * signedCurvature γ s * deriv (signedCurvature γ) s) • deriv γ s := by
  have hγ1 := hγ.deriv' (n := 3); have hγ2 := hγ1.deriv' (n := 2)
  have hκ_c2 : ContDiff ℝ 2 (signedCurvature γ) :=
    ContDiff.inner ℝ hγ2 ((planarNormalCLM.contDiff.comp hγ1).of_le (by norm_num))
  have hfs1 : ∀ r ∈ Ioo t₀ t₁,
      deriv (deriv γ) r = signedCurvature γ r • planarNormal (deriv γ r) := fun r hr ↦ by
    have hconst : (fun u ↦ ‖deriv γ u‖ ^ 2) =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu; rw [hunit u hu, one_pow]
    have horth : ⟪deriv γ r, deriv (deriv γ) r⟫_ℝ = 0 := by
      linarith [(hasDerivAt_norm_sq_vec ((hγ1.differentiable (by norm_num) r).hasDerivAt)).unique
        ((hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hconst)]
    have htsq : deriv γ r 0 ^ 2 + deriv γ r 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (hunit r hr)
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    rw [PiLp.inner_apply, Fin.sum_univ_two] at horth
    simp only [RCLike.inner_apply, conj_trivial] at horth
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, signedCurvature_def, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        planarNormal_zero_apply, planarNormal_one_apply]
    · linear_combination -deriv (deriv γ) r 0 * htsq + deriv γ r 0 * horth
    · linear_combination -deriv (deriv γ) r 1 * htsq + deriv γ r 1 * horth
  have hn_deriv : ∀ r ∈ Ioo t₀ t₁,
      HasDerivAt (fun u ↦ planarNormal (deriv γ u)) (-(signedCurvature γ r) • deriv γ r) r :=
    fun r hr ↦ by
      have hd := planarNormalCLM.hasFDerivAt.comp_hasDerivAt r
        ((hγ1.differentiable (by norm_num) r).hasDerivAt)
      rwa [show (planarNormalCLM : _ → _) = planarNormal from rfl, hfs1 r hr, planarNormal_smul,
        planarNormal_planarNormal, smul_neg, ← neg_smul] at hd
  have hfs3 : ∀ r ∈ Ioo t₀ t₁, iteratedDeriv 3 γ r =
      deriv (signedCurvature γ) r • planarNormal (deriv γ r) -
        signedCurvature γ r ^ 2 • deriv γ r := fun r hr ↦ by
    have heq : deriv (deriv γ) =ᶠ[𝓝 r] fun u ↦ signedCurvature γ u • planarNormal (deriv γ u) :=
      by filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu; exact hfs1 u hu
    have hd : HasDerivAt (fun u ↦ signedCurvature γ u • planarNormal (deriv γ u)) _ r :=
      ((hκ_c2.differentiable (by norm_num) r).hasDerivAt).smul (hn_deriv r hr)
    rw [show iteratedDeriv 3 γ r = deriv (deriv (deriv γ)) r by simp [iteratedDeriv_succ],
      heq.deriv_eq, hd.deriv]; module
  have heq4 : iteratedDeriv 3 γ =ᶠ[𝓝 s] fun u ↦ deriv (signedCurvature γ) u •
      planarNormal (deriv γ u) - signedCurvature γ u ^ 2 • deriv γ u := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu; exact hfs3 u hu
  have hd_κ2 : HasDerivAt (fun u ↦ signedCurvature γ u ^ 2)
      (2 * signedCurvature γ s * deriv (signedCurvature γ) s) s :=
    (((hκ_c2.differentiable (by norm_num) s).hasDerivAt).fun_pow 2).congr_deriv (by norm_num)
  have hsub : HasDerivAt (fun u ↦ deriv (signedCurvature γ) u • planarNormal (deriv γ u) -
      signedCurvature γ u ^ 2 • deriv γ u) _ s :=
    (((hκ_c2.differentiable_deriv_two s).hasDerivAt).smul (hn_deriv s hs)).sub
      (hd_κ2.smul ((hγ1.differentiable (by norm_num) s).hasDerivAt))
  refine ⟨hfs1 s hs, ?_, hfs3 s hs, ?_⟩
  · rw [hfs1 s hs, norm_smul, Real.norm_eq_abs, norm_planarNormal, hunit s hs, mul_one, sq_abs]
  · rw [show iteratedDeriv 4 γ s = deriv (iteratedDeriv 3 γ) s by simp [iteratedDeriv_succ],
      heq4.deriv_eq, hsub.deriv, hfs1 s hs]; module

/-- Reduction of the planar vector Euler–Lagrange expression along `planarNormal (deriv γ s)`. -/
theorem planar_eulerLagrange_eq_smul_normal {t₀ t₁ lam eps : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ 4 γ)
    (hunit : ∀ s ∈ Ioo t₀ t₁, ‖deriv γ s‖ = 1) {s : ℝ} (hs : s ∈ Ioo t₀ t₁) :
    eps • ((3 : ℝ) • deriv (fun u ↦ ‖deriv (deriv γ) u‖ ^ 2 • deriv γ u) s +
        (2 : ℝ) • iteratedDeriv 4 γ s) - lam • deriv (deriv γ) s =
      (2 * eps * deriv (deriv (signedCurvature γ)) s +
        eps * signedCurvature γ s ^ 3 - lam * signedCurvature γ s) •
        planarNormal (deriv γ s) := by
  obtain ⟨h2, h2sq, h3, h4⟩ := planar_frenetSerret hγ hunit hs
  rw [deriv_norm_sq_deriv_deriv_smul_deriv (hγ.of_le (by norm_num)) s, h2sq, h2, h3, h4]
  have hnn : ‖planarNormal (deriv γ s)‖ = 1 := by rw [norm_planarNormal, hunit s hs]
  rw [inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, hnn, real_inner_comm (deriv γ s), inner_self_planarNormal]
  simp only [conj_trivial, one_pow, mul_one, mul_zero, sub_zero]; module

/-- Planar elastica ODE equivalence: `2 ε κ''(s) + ε κ(s)³ - λ κ(s) = 0`. -/
theorem planar_elastica_ode {t₀ t₁ lam eps : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ 4 γ) (hunit : ∀ s ∈ Ioo t₀ t₁, ‖deriv γ s‖ = 1)
    {s : ℝ} (hs : s ∈ Ioo t₀ t₁) :
    (eps • ((3 : ℝ) • deriv (fun u ↦ ‖deriv (deriv γ) u‖ ^ 2 • deriv γ u) s +
        (2 : ℝ) • iteratedDeriv 4 γ s) - lam • deriv (deriv γ) s = 0) ↔
      2 * eps * deriv (deriv (signedCurvature γ)) s +
        eps * signedCurvature γ s ^ 3 - lam * signedCurvature γ s = 0 := by
  rw [planar_eulerLagrange_eq_smul_normal hγ hunit hs, smul_eq_zero]
  exact or_iff_left fun h0 ↦
    zero_ne_one (by rw [← hunit s hs, ← norm_planarNormal, h0, norm_zero])

/-! ### Counterexamples for length-variation and planar-ODE discrepancies -/

private noncomputable abbrev unitCircleCurve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos s, Real.sin s]

private theorem contDiff_unitCircleCurve {n : ℕ∞} : ContDiff ℝ n unitCircleCurve := by
  rw [show unitCircleCurve = fun s ↦ Real.cos s • EuclideanSpace.single 0 (1 : ℝ) +
      Real.sin s • EuclideanSpace.single 1 (1 : ℝ) by funext s; ext i; fin_cases i <;> simp]
  exact ((Real.contDiff_cos.of_le le_top).smul contDiff_const).add
    ((Real.contDiff_sin.of_le le_top).smul contDiff_const)

private theorem deriv_unitCircleCurve (s : ℝ) :
    deriv unitCircleCurve s = WithLp.toLp 2 ![-Real.sin s, Real.cos s] :=
  (hasDerivAt_fin2 (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s)).deriv

private theorem norm_deriv_unitCircleCurve (s : ℝ) : ‖deriv unitCircleCurve s‖ = 1 := by
  have hsq : ‖deriv unitCircleCurve s‖ ^ 2 = 1 := by
    rw [deriv_unitCircleCurve, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (deriv unitCircleCurve s)]

private theorem deriv_deriv_unitCircleCurve (s : ℝ) :
    deriv (deriv unitCircleCurve) s = -unitCircleCurve s :=
  (hasDerivAt_fin2 (by simpa [deriv_unitCircleCurve] using (Real.hasDerivAt_sin s).fun_neg)
    (by simpa [deriv_unitCircleCurve] using Real.hasDerivAt_cos s)).deriv

private theorem signedCurvature_unitCircleCurve (s : ℝ) :
    signedCurvature unitCircleCurve s = 1 := by
  rw [signedCurvature_def, deriv_deriv_unitCircleCurve, deriv_unitCircleCurve, PiLp.inner_apply,
    Fin.sum_univ_two]; simpa [sq] using Real.cos_sq_add_sin_sq s

/-- Counterexample to the source length-variation formula `(λ / 2) ∫ ⟪γ'', φ⟫ ds` on `[0, π]`. -/
theorem unitCircleLengthVariation_ne_paperFormula :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Real.sin s ^ 3 • γ s
    ContDiff ℝ 2 γ ∧ ContDiff ℝ 2 φ ∧ (∀ s ∈ Icc (0 : ℝ) Real.pi, ‖deriv γ s‖ = 1) ∧
      φ 0 = 0 ∧ φ Real.pi = 0 ∧ deriv φ 0 = 0 ∧ deriv φ Real.pi = 0 ∧
      HasDerivAt (fun h : ℝ ↦ 1 * lengthAction Real.pi (fun s ↦ γ s + h • φ s)) (4 / 3) 0 ∧
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..Real.pi, ⟪deriv (deriv γ) s, φ s⟫_ℝ = -(2 / 3) ∧
      (4 / 3 : ℝ) ≠ -(2 / 3) := by
  dsimp only; have hγ : ContDiff ℝ 2 unitCircleCurve := contDiff_unitCircleCurve
  have hφ : ContDiff ℝ 2 (fun s ↦ Real.sin s ^ 3 • unitCircleCurve s) :=
    ((Real.contDiff_sin.of_le le_top).pow 3).smul hγ
  have hdφ : ∀ s, deriv (fun r ↦ Real.sin r ^ 3 • unitCircleCurve r) s =
      Real.sin s ^ 3 • deriv unitCircleCurve s +
        (3 * Real.sin s ^ 2 * Real.cos s) • unitCircleCurve s := fun s ↦
    ((((Real.hasDerivAt_sin s).fun_pow 3).congr_deriv (by norm_num)).smul
      ((hγ.differentiable (by norm_num) s).hasDerivAt)).deriv
  have hsin3 : ∫ s in (0 : ℝ)..Real.pi, Real.sin s ^ 3 = 4 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ -Real.cos r + Real.cos r ^ 3 / 3) (f' := fun s ↦ Real.sin s ^ 3)
      (fun s _ ↦ ((Real.hasDerivAt_cos s).fun_neg.add
        (((Real.hasDerivAt_cos s).fun_pow 3).div_const 3)).congr_deriv
        (by norm_num; linear_combination -Real.sin s * Real.sin_sq_add_cos_sq s))
      ((Real.continuous_sin.pow 3).intervalIntegrable 0 Real.pi)]; simp; norm_num
  have hint_in : ∫ s in (0 : ℝ)..Real.pi,
      ⟪deriv (deriv unitCircleCurve) s, Real.sin s ^ 3 • unitCircleCurve s⟫_ℝ = -(4 / 3) := by
    have hc : ∀ s, ⟪deriv (deriv unitCircleCurve) s, Real.sin s ^ 3 • unitCircleCurve s⟫_ℝ =
        -(Real.sin s ^ 3) := fun s ↦ by
      rw [deriv_deriv_unitCircleCurve, inner_neg_left, inner_smul_right,
        real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    simp_rw [hc]; rw [intervalIntegral.integral_neg, hsin3]
  have hvar := hasDerivAt_lengthAction_ibp Real.pi_pos.le 1 hγ (hφ.of_le (by norm_num))
    (fun s _ ↦ norm_deriv_unitCircleCurve s) (by simp) (by simp)
  rw [hint_in] at hvar
  exact ⟨hγ, hφ, fun s _ ↦ norm_deriv_unitCircleCurve s, by simp, by simp,
    by rw [hdφ 0]; simp, by rw [hdφ Real.pi]; simp,
    hvar.congr_deriv (by norm_num), by rw [hint_in]; norm_num, by norm_num⟩

/-- Counterexample to the source planar elastica ODE `(λ / 2) κ + 2 ε (κ'' - κ³) = 0` on `S¹`. -/
theorem equilibriumCircle_refutes_paperElasticaODE :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
    ContDiff ℝ 4 γ ∧ (∀ s, ‖deriv γ s‖ = 1) ∧ (∀ s, signedCurvature γ s = 1) ∧
      (∀ φ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ 2 φ → φ 0 = φ (2 * Real.pi) →
        deriv φ 0 = deriv φ (2 * Real.pi) → HasDerivAt (fun h : ℝ ↦
          1 * lengthAction (2 * Real.pi) (fun s ↦ γ s + h • φ s) +
            1 * geometricCurvatureAction (2 * Real.pi) (fun s ↦ γ s + h • φ s)) 0 0) ∧
      (∀ s, 2 * (1 : ℝ) * deriv (deriv (signedCurvature γ)) s +
          1 * signedCurvature γ s ^ 3 - 1 * signedCurvature γ s = 0) ∧
      (∀ s, (1 / 2 : ℝ) * signedCurvature γ s +
          2 * (1 : ℝ) * (deriv (deriv (signedCurvature γ)) s - signedCurvature γ s ^ 3) =
            -(3 / 2) ∧ -(3 / 2 : ℝ) ≠ 0) := by
  dsimp only; have hγ4 : ContDiff ℝ 4 unitCircleCurve := contDiff_unitCircleCurve
  have hdκ : deriv (signedCurvature unitCircleCurve) = fun _ ↦ (0 : ℝ) := by
    rw [funext signedCurvature_unitCircleCurve]; funext s; simp
  have hddκ : deriv (deriv (signedCurvature unitCircleCurve)) = fun _ ↦ (0 : ℝ) := by
    rw [hdκ]; funext s; simp
  refine ⟨hγ4, norm_deriv_unitCircleCurve, signedCurvature_unitCircleCurve, ?_,
    fun s ↦ by rw [hddκ, signedCurvature_unitCircleCurve]; norm_num,
    fun s ↦ by rw [hddκ, signedCurvature_unitCircleCurve]; norm_num⟩
  intro φ hφ hφp hdφp; have hL : 0 < 2 * Real.pi := by positivity
  have hd_len := hasDerivAt_lengthAction hL.le 1 (hγ4.of_le (by norm_num))
    (hφ.of_le (by norm_num)) (fun s _ ↦ norm_deriv_unitCircleCurve s)
  have hd_curv := (hasDerivAt_geometricCurvatureAction hL (hγ4.of_le (by norm_num)) hφ
    (fun s _ ↦ norm_deriv_unitCircleCurve s)).const_mul (1 : ℝ)
  have hibp_len := intervalIntegral_inner_deriv_eq_sub (a := 0) (b := 2 * Real.pi)
    ((hγ4.of_le (by norm_num)).deriv' (n := 1)) (hφ.of_le (by norm_num))
  have hibp_curv := firstVariation_geometricCurvatureAction_ibp_with_boundary
    (L := 2 * Real.pi) hγ4 hφ
  have hper1 : deriv unitCircleCurve (2 * Real.pi) = deriv unitCircleCurve 0 := by
    simp [deriv_unitCircleCurve]
  have hper2 : deriv (deriv unitCircleCurve) (2 * Real.pi) = deriv (deriv unitCircleCurve) 0 := by
    simp [deriv_deriv_unitCircleCurve]
  have h3 : ∀ s, iteratedDeriv 3 unitCircleCurve s = -deriv unitCircleCurve s := fun s ↦ by
    rw [show iteratedDeriv 3 unitCircleCurve s = deriv (deriv (deriv unitCircleCurve)) s by
      simp [iteratedDeriv_succ], funext deriv_deriv_unitCircleCurve,
      ((hγ4.differentiable (by norm_num) s).hasDerivAt.fun_neg).deriv]
  have h4 : ∀ s, iteratedDeriv 4 unitCircleCurve s = unitCircleCurve s := fun s ↦ by
    rw [show iteratedDeriv 4 unitCircleCurve s = deriv (iteratedDeriv 3 unitCircleCurve) s by
      simp [iteratedDeriv_succ], funext h3,
      (((hγ4.of_le (by norm_num)).deriv' (n := 1)).differentiable
        (by norm_num) s).hasDerivAt.fun_neg.deriv,
      deriv_deriv_unitCircleCurve, neg_neg]
  rw [hper1, ← hφp, sub_self, zero_sub] at hibp_len
  rw [hper1, hper2, h3, h3, hper1, ← hφp, ← hdφp] at hibp_curv
  simp only [sub_self, mul_zero, add_zero] at hibp_curv
  have hEL : ∀ s, (3 : ℝ) • deriv (fun u ↦ ‖deriv (deriv unitCircleCurve) u‖ ^ 2 •
        deriv unitCircleCurve u) s + (2 : ℝ) • iteratedDeriv 4 unitCircleCurve s =
      deriv (deriv unitCircleCurve) s := fun s ↦ by
    rw [deriv_norm_sq_deriv_deriv_smul_deriv (hγ4.of_le (by norm_num)) s, h3, h4,
      deriv_deriv_unitCircleCurve, norm_neg]
    have h1 : ‖unitCircleCurve s‖ = 1 := by
      rw [← norm_neg (unitCircleCurve s), ← deriv_deriv_unitCircleCurve s]
      have hsq : ‖deriv (deriv unitCircleCurve) s‖ ^ 2 = 1 := by
        rw [deriv_deriv_unitCircleCurve, norm_neg, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (deriv (deriv unitCircleCurve) s)]
    rw [h1, one_pow, one_smul, inner_neg_left, inner_neg_right, neg_neg,
      show ⟪unitCircleCurve s, deriv unitCircleCurve s⟫_ℝ = 0 by
        rw [deriv_unitCircleCurve, PiLp.inner_apply, Fin.sum_univ_two]; simp; ring]
    simp only [mul_zero, zero_smul, zero_add]; module
  refine (hd_len.add hd_curv).congr_deriv ?_
  rw [hibp_len, hibp_curv, one_mul, one_mul]; simp_rw [hEL]; ring

end Papers.arxiv_2012_14532
