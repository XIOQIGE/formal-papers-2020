module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_09260.EqualHovering
public import Papers.arxiv_2004_09260.FourierModes

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Circle Fourier Coefficients and Wirtinger Calculus (`arXiv:2004.09260v3`)

This module develops the circle Fourier and Wirtinger calculus infrastructure for Section 4.3
(Proposition 4.13 and Theorem D, `wobbly28.tex`, lines 633–662) of Antoine Gournay, *Balancing
non-rectangular tables* (`arXiv:2004.09260v3`):

1. `sweptRegion` and `circleFourierCoeff`, Fourier uniqueness on the circle, and the identity
   relating `F_0^v` to `m(k) * G_k[g](v)`.
2. Complex Wirtinger operators `dW` (`∂`) and `dBarW` (`∂̄`), commutation on smooth functions,
   differentiation under the integral sign, and Equation (4.6) (`circleFourierCoeff_rec`).

## Main declarations

* `Papers.arxiv_2004_09260.sweptRegion`
* `Papers.arxiv_2004_09260.circleFourierCoeff`
* `Papers.arxiv_2004_09260.dW`
* `Papers.arxiv_2004_09260.dBarW`
* `Papers.arxiv_2004_09260.circleFourierCoeff_rec` (Equation (4.6))
-/

public section

namespace Papers.arxiv_2004_09260

open Filter MeasureTheory Topology

/-! ### 1. Swept Region, Circle Fourier Coefficients, and Converse -/

/-- The region `{v + w | v ∈ U, ‖w‖ = r}` swept by the feet of a table of radius `r` when its
vertical rotation axis passes through points of `U` (`§4.3`, line 636). -/
@[expose]
def sweptRegion (U : Set ℂ) (r : ℝ) : Set ℂ :=
  {x : ℂ | ∃ v ∈ U, ∃ w : ℂ, ‖w‖ = r ∧ x = v + w}

/-- The `k`-th Fourier coefficient of `f` on the circle of radius `r` centred at `v`
(`§4.3`, line 650). -/
@[expose]
noncomputable def circleFourierCoeff (r : ℝ) (f : ℂ → ℂ) (k : ℤ) (v : ℂ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..2 * Real.pi, f (v + (r : ℂ) * rot φ) * rot (-(k * φ))

theorem isOpen_sweptRegion {U : Set ℂ} (hU : IsOpen U) (r : ℝ) :
    IsOpen (sweptRegion U r) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨v, hv, w, hw, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU v hv
  refine ⟨ε, hε, fun y hy ↦ ⟨v + (y - (v + w)), hball ?_, w, hw, by ring⟩⟩
  rw [Metric.mem_ball, Complex.dist_eq] at hy ⊢
  have heq : v + (y - (v + w)) - v = y - (v + w) := by ring
  rwa [heq]

theorem isCompact_sweptRegion_closedBall (v₀ : ℂ) (R r : ℝ) :
    IsCompact (sweptRegion (Metric.closedBall v₀ R) r) := by
  have heq : sweptRegion (Metric.closedBall v₀ R) r =
      (fun p : ℂ × ℂ ↦ p.1 + p.2) '' (Metric.closedBall v₀ R ×ˢ Metric.sphere 0 r) := by
    ext x
    constructor
    · rintro ⟨v, hv, w, hw, rfl⟩
      exact ⟨(v, w), ⟨hv, by simpa [Metric.mem_sphere, dist_zero_right] using hw⟩, rfl⟩
    · rintro ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
      exact ⟨v, hv, w, by simpa [Metric.mem_sphere, dist_zero_right] using hw, rfl⟩
  rw [heq]
  exact ((isCompact_closedBall v₀ R).prod (isCompact_sphere (0 : ℂ) r)).image
    (continuous_fst.add continuous_snd)

theorem contDiff_rot_top : ContDiff ℝ (⊤ : ℕ∞) rot := by
  have heq : rot = fun θ : ℝ ↦
      ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    funext θ; rw [rot_eq, Complex.exp_mul_I]; simp
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).add
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const)

theorem rot_continuous : Continuous rot := contDiff_rot_top.continuous

theorem rot_int_two_pi (k : ℤ) : rot ((k : ℝ) * (2 * Real.pi)) = 1 := by
  rw [rot_eq, show (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

theorem rot_neg_mul_periodic (k : ℤ) :
    Function.Periodic (fun φ : ℝ ↦ rot (-(k * φ))) (2 * Real.pi) := by
  intro φ
  dsimp only
  rw [show -(k * (φ + 2 * Real.pi)) = -(k * φ) + ((-k : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast; ring, rot_add, rot_int_two_pi, mul_one]

/-- Fourier uniqueness for continuous `2π`-periodic functions on `ℝ`. -/
theorem eq_zero_of_fourier_eq_zero {h : ℝ → ℂ} (hcont : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi))
    (hzero : ∀ k : ℤ, ∫ φ in (0 : ℝ)..2 * Real.pi, h φ * rot (-(k * φ)) = 0) :
    ∀ φ : ℝ, h φ = 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨Function.Periodic.lift hper, hcont.quotient_lift _⟩
  have hcoeff : ∀ k : ℤ, fourierCoeff F k = 0 := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add]
    have hint : ∫ φ in (0 : ℝ)..2 * Real.pi,
        (@fourier (2 * Real.pi) (-k) (φ : AddCircle (2 * Real.pi)) : ℂ) •
          F (φ : AddCircle (2 * Real.pi)) =
        ∫ φ in (0 : ℝ)..2 * Real.pi, h φ * rot (-(k * φ)) := by
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      have hfour : (@fourier (2 * Real.pi) (-k) (φ : AddCircle (2 * Real.pi)) : ℂ) =
          rot (-(k * φ)) := by
        rw [fourier_coe_apply, rot_eq]
        congr 1
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        push_cast; field_simp [h2pi]
      have hF : F (φ : AddCircle (2 * Real.pi)) = h φ := by
        change Function.Periodic.lift hper (φ : AddCircle (2 * Real.pi)) = h φ
        rw [Function.Periodic.lift_coe]
      rw [smul_eq_mul, hfour, hF, mul_comm]
    rw [hint, hzero k, smul_zero]
  have hsum : Summable (fourierCoeff F) := by
    rw [show fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) = 0 from funext hcoeff]
    exact summable_zero
  have hF := hasSum_fourier_series_of_summable hsum
  have hF0 : HasSum (fun k : ℤ ↦ fourierCoeff F k • @fourier (2 * Real.pi) k) (0 : C(_, ℂ)) := by
    have hfun : (fun k : ℤ ↦ fourierCoeff F k • @fourier (2 * Real.pi) k) = 0 := by
      funext k; simp [hcoeff k]
    rw [hfun]; exact hasSum_zero
  have hFeq : F = 0 := hF.unique hF0
  intro φ
  have := congrArg (fun G : C(AddCircle (2 * Real.pi), ℂ) ↦ G (φ : AddCircle (2 * Real.pi))) hFeq
  change Function.Periodic.lift hper (φ : AddCircle (2 * Real.pi)) = 0 at this
  rwa [Function.Periodic.lift_coe] at this

theorem circleFourierCoeff_neg_real (r : ℝ) (g : ℂ → ℝ) (k : ℤ) (v : ℂ)
    (hint : IntervalIntegrable (fun φ : ℝ ↦ (g (v + (r : ℂ) * rot φ) : ℂ) * rot (-(k * φ)))
      volume 0 (2 * Real.pi)) :
    circleFourierCoeff r (fun x ↦ (g x : ℂ)) (-k) v =
      star (circleFourierCoeff r (fun x ↦ (g x : ℂ)) k v) := by
  rw [circleFourierCoeff, circleFourierCoeff, star_smul, star_trivial]
  congr 1
  have hstar : star (∫ φ in (0 : ℝ)..2 * Real.pi,
      (g (v + (r : ℂ) * rot φ) : ℂ) * rot (-(k * φ))) =
      ∫ φ in (0 : ℝ)..2 * Real.pi,
        star ((g (v + (r : ℂ) * rot φ) : ℂ) * rot (-(k * φ))) := by
    change (Complex.conjCLE : ℂ →L[ℝ] ℂ) _ = _
    exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint).symm
  rw [hstar]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← rot_neg]
  congr 2; push_cast; ring

/-- Converse direction: a paraboloid `a + ⟨b, x⟩ + c ‖x‖²` on `sweptRegion U T.radius` satisfies
`F_0^v ≡ 0` for every `v ∈ U`. -/
theorem idealWobble_shifted_eq_zero_of_paraboloid (T : RigidTable) {U : Set ℂ} {g : ℂ → ℝ}
    {a c : ℝ} {b : ℂ}
    (hpar : ∀ x ∈ sweptRegion U T.radius, g x = a + inner ℝ b x + c * ‖x‖ ^ 2) :
    ∀ v ∈ U, ∀ θ : ℝ, T.idealWobble (fun x ↦ g (v + x)) θ = 0 := by
  intro v hv θ
  rw [RigidTable.idealWobble_apply]
  have hval : ∀ E : TableLeg, g (v + rot θ * T.foot E) =
      (a + inner ℝ b v + c * (‖v‖ ^ 2 + T.radius ^ 2)) +
        inner ℝ (b + (2 * c) • v) (rot θ * T.foot E) := by
    intro E
    have hnorm : ‖rot θ * T.foot E‖ = T.radius := by rw [norm_rot_mul, T.norm_foot]
    have hmem : v + rot θ * T.foot E ∈ sweptRegion U T.radius := ⟨v, hv, _, hnorm, rfl⟩
    rw [hpar _ hmem, norm_add_sq_real, hnorm, inner_add_right, inner_add_left,
      real_inner_smul_left]
    ring
  have hsum_v : ∑ E : TableLeg, T.cWeight E • (rot θ * T.foot E) = 0 := by
    have h1 : ∑ E : TableLeg, T.cWeight E • (rot θ * T.foot E) =
        ((T.radius : ℂ) * rot θ) * ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      rw [T.foot_eq_radius_smul_unitFoot E, Complex.real_smul, Complex.real_smul]; ring
    rw [h1, T.sum_cWeight_mul_unitFoot, mul_zero]
  simp_rw [hval, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, T.sum_cWeight, zero_mul,
    zero_add]
  have hlin : ∑ E : TableLeg, T.cWeight E * inner ℝ (b + (2 * c) • v) (rot θ * T.foot E) =
      inner ℝ (b + (2 * c) • v) (∑ E : TableLeg, T.cWeight E • (rot θ * T.foot E)) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun E _ ↦ (real_inner_smul_right _ _ _).symm
  rw [hlin, hsum_v, inner_zero_right]

/-- If `F_0^v ≡ 0` at `v ∈ U`, then `G_k[g](v) = 0` for every non-degenerate mode `k`
(`m(k) ≠ 0`). -/
theorem circleFourierCoeff_eq_zero_of_idealWobble_zero (T : RigidTable) {U : Set ℂ}
    {g : ℂ → ℝ} (hg : ContinuousOn g (sweptRegion U T.radius)) {v : ℂ} (hv : v ∈ U)
    (hF0 : ∀ θ : ℝ, T.idealWobble (fun x ↦ g (v + x)) θ = 0)
    {k : ℤ} (hmk : T.modeMultiplier k ≠ 0) :
    circleFourierCoeff T.radius (fun x ↦ (g x : ℂ)) k v = 0 := by
  have hF_int : ∫ θ in (0 : ℝ)..2 * Real.pi,
      (T.idealWobble (fun x ↦ g (v + x)) θ : ℂ) * rot (-(k * θ)) = 0 := by
    simp [hF0]
  have hper : Function.Periodic
      (fun φ : ℝ ↦ (g (v + (T.radius : ℂ) * rot φ) : ℂ) * rot (-(k * φ))) (2 * Real.pi) := by
    intro φ; dsimp only
    have h2 := rot_neg_mul_periodic k φ
    dsimp only at h2
    rw [rot_add_two_pi, h2]
  have hshift_E : ∀ E : TableLeg,
      ∫ θ in (0 : ℝ)..2 * Real.pi, (g (v + rot θ * T.foot E) : ℂ) * rot (-(k * θ)) =
        T.unitFoot E ^ k *
          ∫ φ in (0 : ℝ)..2 * Real.pi, (g (v + (T.radius : ℂ) * rot φ) : ℂ) * rot (-(k * φ)) := by
    intro E
    set α := Complex.arg (T.unitFoot E)
    have hu_eq : T.unitFoot E = rot α := by
      have h := Complex.norm_mul_exp_arg_mul_I (T.unitFoot E)
      rw [T.norm_unitFoot E, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hfoot_eq : T.foot E = (T.radius : ℂ) * rot α := by
      rw [T.foot_eq_radius_smul_unitFoot E, Complex.real_smul, hu_eq]
    have hpow : rot α ^ k = rot (k * α) := by
      rw [rot_eq, rot_eq, ← Complex.exp_int_mul]; congr 1; push_cast; ring
    rw [hu_eq, hpow]
    calc
      ∫ θ in (0 : ℝ)..2 * Real.pi, (g (v + rot θ * T.foot E) : ℂ) * rot (-(k * θ))
        = ∫ θ in (0 : ℝ)..2 * Real.pi, rot (k * α) *
            ((g (v + (T.radius : ℂ) * rot (θ + α)) : ℂ) * rot (-(k * (θ + α)))) := by
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            have hpt : v + rot θ * T.foot E = v + (T.radius : ℂ) * rot (θ + α) := by
              rw [hfoot_eq, rot_add]; ring
            have hr1 : rot (k * α) * rot (-(k * (θ + α))) = rot (-(k * θ)) := by
              rw [← rot_add]; congr 1; ring
            rw [hpt]
            linear_combination (g (v + (T.radius : ℂ) * rot (θ + α)) : ℂ) * hr1.symm
      _ = rot (k * α) * ∫ θ in (0 : ℝ)..2 * Real.pi,
            (g (v + (T.radius : ℂ) * rot (θ + α)) : ℂ) * rot (-(k * (θ + α))) :=
            intervalIntegral.integral_const_mul _ _
      _ = rot (k * α) * ∫ φ in (0 + α)..(2 * Real.pi + α),
            (g (v + (T.radius : ℂ) * rot φ) : ℂ) * rot (-(k * φ)) := by
            congr 1
            exact intervalIntegral.integral_comp_add_right
              (fun φ : ℝ ↦ (g (v + (T.radius : ℂ) * rot φ) : ℂ) * rot (-(k * φ))) α
      _ = rot (k * α) * ∫ φ in (0 : ℝ)..2 * Real.pi,
            (g (v + (T.radius : ℂ) * rot φ) : ℂ) * rot (-(k * φ)) := by
            congr 1
            rw [zero_add, add_comm (2 * Real.pi) α]
            simpa using hper.intervalIntegral_add_eq α 0
  have hcont_E : ∀ E : TableLeg, Continuous (fun θ : ℝ ↦
      (T.cWeight E : ℂ) * ((g (v + rot θ * T.foot E) : ℂ) * rot (-(k * θ)))) := by
    intro E
    have hmap : Continuous (fun θ : ℝ ↦ v + rot θ * T.foot E) :=
      continuous_const.add (rot_continuous.mul continuous_const)
    have hmem : ∀ θ : ℝ, v + rot θ * T.foot E ∈ sweptRegion U T.radius := fun θ ↦
      ⟨v, hv, rot θ * T.foot E, by rw [norm_rot_mul, T.norm_foot], rfl⟩
    have hg_c : Continuous (fun θ : ℝ ↦ g (v + rot θ * T.foot E)) :=
      hg.comp_continuous hmap hmem
    have hk_c : Continuous (fun θ : ℝ ↦ rot (-(k * θ))) :=
      rot_continuous.comp (continuous_const.mul continuous_id).neg
    exact continuous_const.mul ((Complex.continuous_ofReal.comp hg_c).mul hk_c)
  let termE : TableLeg → ℝ → ℂ := fun E θ ↦
    (T.cWeight E : ℂ) * ((g (v + rot θ * T.foot E) : ℂ) * rot (-(k * θ)))
  have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
  have hrew : (fun θ : ℝ ↦ (T.idealWobble (fun x ↦ g (v + x)) θ : ℂ) * rot (-(k * θ))) =
      fun θ ↦ termE .A θ + (termE .B θ + (termE .C θ + termE .D θ)) := by
    funext θ
    simp only [RigidTable.idealWobble_apply, huniv, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true, Finset.sum_singleton, termE]
    push_cast; ring
  have hi : ∀ E : TableLeg, IntervalIntegrable (termE E) volume 0 (2 * Real.pi) :=
    fun E ↦ (hcont_E E).intervalIntegrable _ _
  have hsum4 : ∫ θ in (0 : ℝ)..2 * Real.pi,
      (termE .A θ + (termE .B θ + (termE .C θ + termE .D θ))) =
      ∑ E : TableLeg, ∫ θ in (0 : ℝ)..2 * Real.pi, termE E θ := by
    rw [intervalIntegral.integral_add (hi .A) ((hi .B).add ((hi .C).add (hi .D))),
      intervalIntegral.integral_add (hi .B) ((hi .C).add (hi .D)),
      intervalIntegral.integral_add (hi .C) (hi .D), huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_singleton]
  rw [hrew, hsum4] at hF_int
  simp_rw [termE, intervalIntegral.integral_const_mul, hshift_E, ← mul_assoc, ← Finset.sum_mul,
    T.sum_cWeight_mul_unitFoot_zpow] at hF_int
  have hint0 : ∫ φ in (0 : ℝ)..2 * Real.pi,
      (g (v + (T.radius : ℂ) * rot φ) : ℂ) * rot (-(k * φ)) = 0 :=
    (mul_eq_zero.mp hF_int).resolve_left (neg_ne_zero.mpr hmk)
  rw [circleFourierCoeff, hint0, smul_zero]

/-! ### 2. Wirtinger Operators and Recurrence (4.6) on Globally Smooth Functions -/

/-- Complex Wirtinger derivative `∂ f = (1/2)(∂_x f - i ∂_y f)`. -/
@[expose]
noncomputable def dW (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I)

/-- Complex conjugate Wirtinger derivative `∂̄ f = (1/2)(∂_x f + i ∂_y f)`. -/
@[expose]
noncomputable def dBarW (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)

theorem contDiff_fderiv_apply {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (w : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ fderiv ℝ f z w) :=
  (ContinuousLinearMap.apply ℝ ℂ w).contDiff.comp (hf.fderiv_right (by simp))

theorem contDiff_dW {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (dW f) :=
  contDiff_const.mul ((contDiff_fderiv_apply hf 1).sub
    (contDiff_const.mul (contDiff_fderiv_apply hf Complex.I)))

theorem contDiff_dBarW {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (dBarW f) :=
  contDiff_const.mul ((contDiff_fderiv_apply hf 1).add
    (contDiff_const.mul (contDiff_fderiv_apply hf Complex.I)))

theorem fderiv_apply_eq_dW_dBarW (f : ℂ → ℂ) (z u : ℂ) :
    fderiv ℝ f z u = u * dW f z + star u * dBarW f z := by
  have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, dW, dBarW]
  have h1 : (u.re : ℂ) = (1 / 2 : ℂ) * (u + star u) := by
    apply Complex.ext <;> simp; ring
  have h2 : (u.im : ℂ) = -(1 / 2 : ℂ) * Complex.I * (u - star u) := by
    apply Complex.ext <;> simp; ring
  rw [h1, h2]
  ring

theorem fderiv_fderiv_apply_eq {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (v w z : ℂ) :
    fderiv ℝ (fun x ↦ fderiv ℝ f x w) z v = fderiv ℝ (fderiv ℝ f) z v w := by
  have h1 : HasFDerivAt (fun x ↦ fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero z).hasFDerivAt
  have h2 := ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp z h1).fderiv
  exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) h2

theorem dW_dBarW_comm {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    dW (dBarW f) z = dBarW (dW f) z := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ f x 1) := contDiff_fderiv_apply hf 1
  have hI : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ f x Complex.I) :=
    contDiff_fderiv_apply hf Complex.I
  have hd_bar : ∀ w : ℂ, fderiv ℝ (dBarW f) z w =
      (1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) z w 1 +
        Complex.I * fderiv ℝ (fderiv ℝ f) z w Complex.I) := by
    intro w
    have h1d := (h1.differentiable (by simp) z).hasFDerivAt
    have hId := (hI.differentiable (by simp) z).hasFDerivAt
    have ha : HasFDerivAt (dBarW f)
        ((1 / 2 : ℂ) • (fderiv ℝ (fun x ↦ fderiv ℝ f x 1) z +
          Complex.I • fderiv ℝ (fun x ↦ fderiv ℝ f x Complex.I) z)) z := by
      convert (h1d.add (hId.const_smul Complex.I)).const_smul (1 / 2 : ℂ) using 1
      funext x; simp [dBarW, smul_eq_mul]
    have hval := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) ha.fderiv
    simp only [smul_apply, add_apply, smul_eq_mul, fderiv_fderiv_apply_eq hf] at hval
    exact hval
  have hd_w : ∀ w : ℂ, fderiv ℝ (dW f) z w =
      (1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) z w 1 -
        Complex.I * fderiv ℝ (fderiv ℝ f) z w Complex.I) := by
    intro w
    have h1d := (h1.differentiable (by simp) z).hasFDerivAt
    have hId := (hI.differentiable (by simp) z).hasFDerivAt
    have ha : HasFDerivAt (dW f)
        ((1 / 2 : ℂ) • (fderiv ℝ (fun x ↦ fderiv ℝ f x 1) z -
          Complex.I • fderiv ℝ (fun x ↦ fderiv ℝ f x Complex.I) z)) z := by
      convert (h1d.sub (hId.const_smul Complex.I)).const_smul (1 / 2 : ℂ) using 1
      funext x; simp [dW, smul_eq_mul]
    have hval := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) ha.fderiv
    simp only [smul_apply, sub_apply, smul_eq_mul, fderiv_fderiv_apply_eq hf] at hval
    exact hval
  have hsym : fderiv ℝ (fderiv ℝ f) z 1 Complex.I = fderiv ℝ (fderiv ℝ f) z Complex.I 1 :=
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  rw [dW, dBarW, hd_bar 1, hd_bar Complex.I, hd_w 1, hd_w Complex.I, hsym]
  ring

theorem dBarW_conj_of_real_valued {f : ℂ → ℂ} (hreal : ∀ z, (f z).im = 0) (z : ℂ) :
    dBarW f z = star (dW f z) := by
  have hfd_real : ∀ w : ℂ, (fderiv ℝ f z w).im = 0 := by
    intro w
    by_cases hdiff : DifferentiableAt ℝ f z
    · have him0 : (fun x : ℂ ↦ (f x).im) = fun _ ↦ (0 : ℝ) := funext hreal
      have h1 : HasFDerivAt (fun x : ℂ ↦ (f x).im) (Complex.imCLM.comp (fderiv ℝ f z)) z :=
        Complex.imCLM.hasFDerivAt.comp z hdiff.hasFDerivAt
      have h2 := h1.fderiv
      rw [him0, (hasFDerivAt_const (0 : ℝ) z).fderiv] at h2
      have := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L w) h2
      simpa using this.symm
    · simp [fderiv_zero_of_not_differentiableAt hdiff]
  have hstar_eq : ∀ c : ℂ, c.im = 0 → star c = c := fun c hc ↦ by
    apply Complex.ext <;> simp [hc]
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  rw [dW, dBarW, star_mul', star_sub, star_mul', Complex.star_def, hhalf, Complex.conj_I,
    ← Complex.star_def, hstar_eq _ (hfd_real 1), hstar_eq _ (hfd_real Complex.I)]
  ring

theorem fderiv_eq_zero_of_dW_dBarW {f : ℂ → ℂ} {z : ℂ}
    (h1 : dW f z = 0) (h2 : dBarW f z = 0) :
    fderiv ℝ f z = 0 := by
  ext u
  rw [fderiv_apply_eq_dW_dBarW, h1, h2]
  simp

theorem is_const_on_ball_of_dW_dBarW {f : ℂ → ℂ} {v₀ : ℂ} {R : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h1 : ∀ v ∈ Metric.ball v₀ R, dW f v = 0)
    (h2 : ∀ v ∈ Metric.ball v₀ R, dBarW f v = 0) :
    ∃ C : ℂ, ∀ v ∈ Metric.ball v₀ R, f v = C := by
  by_cases hR : R ≤ 0
  · refine ⟨0, fun v hv ↦ ?_⟩
    rw [Metric.mem_ball] at hv
    linarith [dist_nonneg (x := v) (y := v₀)]
  · push Not at hR
    refine ⟨f v₀, fun v hv ↦ ?_⟩
    refine (convex_ball v₀ R).is_const_of_fderivWithin_eq_zero
      (fun x _ ↦ (hf.differentiable (by simp) x).differentiableWithinAt)
      (fun x hx ↦ ?_) hv (Metric.mem_ball_self hR)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hx,
      fderiv_eq_zero_of_dW_dBarW (h1 x hx) (h2 x hx)]

/-- Differentiation under the integral sign for `circleFourierCoeff`: for globally smooth `f`,
`fderiv ℝ (G_k[f]) v w = G_k[fun z ↦ fderiv ℝ f z w] v`. -/
theorem fderiv_circleFourierCoeff (r : ℝ) {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : ℤ) (v w : ℂ) :
    fderiv ℝ (circleFourierCoeff r f k) v w =
      circleFourierCoeff r (fun z ↦ fderiv ℝ f z w) k v := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let F : ℝ → ℝ → ℂ := fun t φ ↦ f ((v + t • w) + (r : ℂ) * rot φ) * rot (-(k * φ))
  let F' : ℝ → ℝ → ℂ := fun t φ ↦
    fderiv ℝ f ((v + t • w) + (r : ℂ) * rot φ) w * rot (-(k * φ))
  have hcd_F' : Continuous (Function.uncurry F') := by
    have harg : Continuous (fun p : ℝ × ℝ ↦ (v + p.1 • w) + (r : ℂ) * rot p.2) :=
      (continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_const.mul (rot_continuous.comp continuous_snd))
    have hfd_c : Continuous (fun z : ℂ ↦ fderiv ℝ f z w) :=
      (contDiff_fderiv_apply hf w).continuous
    have hrot_k : Continuous (fun p : ℝ × ℝ ↦ rot (-(k * p.2))) :=
      rot_continuous.comp (continuous_const.mul continuous_snd).neg
    exact (hfd_c.comp harg).mul hrot_k
  have hcomp_Icc : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (isCompact_closedBall 0 1).prod isCompact_Icc
  obtain ⟨pmax, _, hmax⟩ := hcomp_Icc.exists_isMaxOn
    ⟨(0, 0), ⟨Metric.mem_closedBall_self zero_le_one, ⟨le_rfl, h2pi⟩⟩⟩
    hcd_F'.norm.continuousOn
  set M := ‖F' pmax.1 pmax.2‖
  have hmeas_F : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F t) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    refine Eventually.of_forall fun t ↦ Continuous.aestronglyMeasurable ?_
    have harg : Continuous (fun φ : ℝ ↦ (v + t • w) + (r : ℂ) * rot φ) :=
      continuous_const.add (continuous_const.mul rot_continuous)
    exact (hf.continuous.comp harg).mul
      (rot_continuous.comp (continuous_const.mul continuous_id).neg)
  have hint_F0 : Integrable (F 0) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    have hc : Continuous (F 0) := by
      have harg : Continuous (fun φ : ℝ ↦ (v + (0 : ℝ) • w) + (r : ℂ) * rot φ) :=
        continuous_const.add (continuous_const.mul rot_continuous)
      exact (hf.continuous.comp harg).mul
        (rot_continuous.comp (continuous_const.mul continuous_id).neg)
    exact hc.integrableOn_Ioc
  have hmeas_F'0 : AEStronglyMeasurable (F' 0) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (hcd_F'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ φ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t φ‖ ≤ M := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun φ hφ t ht ↦ ?_
    exact hmax (show (t, φ) ∈ Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) from
      ⟨Metric.ball_subset_closedBall ht, ⟨hφ.1.le, hφ.2⟩⟩)
  have hdiff : ∀ᵐ φ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun s ↦ F s φ) (F' t φ) t := by
    refine Eventually.of_forall fun φ t _ ↦ ?_
    have hline : HasDerivAt (fun s : ℝ ↦ (v + s • w) + (r : ℂ) * rot φ) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add v |>.add_const ((r : ℂ) * rot φ)
    have h1 := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (l := f) t hline)
    exact h1.mul_const (rot (-(k * φ)))
  have hvol_lt : volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 one_pos)
    hmeas_F hint_F0 hmeas_F'0 hbound (integrableOn_const hvol_lt) hdiff).2
  have hcd_G : ContDiff ℝ (⊤ : ℕ∞) (circleFourierCoeff r f k) := by
    have hrew : circleFourierCoeff r f k = fun x : ℂ ↦
        (2 * Real.pi)⁻¹ • ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          f (x + (r : ℂ) * rot φ) * rot (-(k * φ)) := by
      funext x; rw [circleFourierCoeff, intervalIntegral.integral_of_le h2pi]
    rw [hrew]
    have hunc : ContDiff ℝ (⊤ : ℕ∞)
        (Function.uncurry fun (x : ℂ) (φ : ℝ) ↦ f (x + (r : ℂ) * rot φ) * rot (-(k * φ))) := by
      have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ ↦ p.1 + (r : ℂ) * rot p.2) :=
        contDiff_fst.add (contDiff_const.mul (contDiff_rot_top.comp contDiff_snd))
      have hrot_k : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ ↦ rot (-(k * p.2))) :=
        contDiff_rot_top.comp (contDiff_const.mul contDiff_snd).neg
      exact (hf.comp harg).mul hrot_k
    exact (hunc.parametric_integral (k := Set.Icc 0 (2 * Real.pi)) (s₀ := Set.Ioc 0 (2 * Real.pi))
      isCompact_Icc Set.Ioc_subset_Icc_self hvol_lt).const_smul (2 * Real.pi)⁻¹
  have hG_deriv : HasDerivAt (fun t : ℝ ↦ circleFourierCoeff r f k (v + t • w))
      (fderiv ℝ (circleFourierCoeff r f k) v w) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ v + s • w) w (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have hfd : HasFDerivAt (circleFourierCoeff r f k)
        (fderiv ℝ (circleFourierCoeff r f k) v) (v + (0 : ℝ) • w) := by
      simpa using (hcd_G.differentiable (by simp) v).hasFDerivAt
    exact hfd.comp_hasDerivAt (l := circleFourierCoeff r f k) (0 : ℝ) hline
  have hG_deriv2 : HasDerivAt (fun t : ℝ ↦ circleFourierCoeff r f k (v + t • w))
      (circleFourierCoeff r (fun z ↦ fderiv ℝ f z w) k v) 0 := by
    have hrew : (fun t : ℝ ↦ circleFourierCoeff r f k (v + t • w)) =
        fun t : ℝ ↦ (2 * Real.pi)⁻¹ • ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), F t φ := by
      funext t; rw [circleFourierCoeff, intervalIntegral.integral_of_le h2pi]
    rw [hrew]
    have hval : circleFourierCoeff r (fun z ↦ fderiv ℝ f z w) k v =
        (2 * Real.pi)⁻¹ • ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), F' 0 φ := by
      rw [circleFourierCoeff, intervalIntegral.integral_of_le h2pi]
      simp [F']
    rw [hval]
    exact hderiv_int.const_smul (2 * Real.pi)⁻¹
  exact hG_deriv.unique hG_deriv2

theorem dW_circleFourierCoeff (r : ℝ) {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : ℤ) (v : ℂ) :
    dW (circleFourierCoeff r f k) v = circleFourierCoeff r (dW f) k v := by
  rw [dW, fderiv_circleFourierCoeff r hf k v 1, fderiv_circleFourierCoeff r hf k v Complex.I]
  simp only [circleFourierCoeff, dW]
  have hc1 : Continuous (fun φ : ℝ ↦ fderiv ℝ f (v + (r : ℂ) * rot φ) 1 * rot (-(k * φ))) :=
    ((contDiff_fderiv_apply hf 1).continuous.comp
      (continuous_const.add (continuous_const.mul rot_continuous))).mul
      (rot_continuous.comp (continuous_const.mul continuous_id).neg)
  have hcI : Continuous (fun φ : ℝ ↦ fderiv ℝ f (v + (r : ℂ) * rot φ) Complex.I * rot (-(k * φ))) :=
    ((contDiff_fderiv_apply hf Complex.I).continuous.comp
      (continuous_const.add (continuous_const.mul rot_continuous))).mul
      (rot_continuous.comp (continuous_const.mul continuous_id).neg)
  have h1 : ∫ φ in (0 : ℝ)..2 * Real.pi,
      (1 / 2 : ℂ) * (fderiv ℝ f (v + (r : ℂ) * rot φ) 1 -
        Complex.I * fderiv ℝ f (v + (r : ℂ) * rot φ) Complex.I) * rot (-(k * φ)) =
      (1 / 2 : ℂ) * ((∫ φ in (0 : ℝ)..2 * Real.pi,
          fderiv ℝ f (v + (r : ℂ) * rot φ) 1 * rot (-(k * φ))) -
        Complex.I * ∫ φ in (0 : ℝ)..2 * Real.pi,
          fderiv ℝ f (v + (r : ℂ) * rot φ) Complex.I * rot (-(k * φ))) := by
    have hsub := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
      (f := fun φ ↦ fderiv ℝ f (v + (r : ℂ) * rot φ) 1 * rot (-(k * φ)))
      (g := fun φ ↦ Complex.I * (fderiv ℝ f (v + (r : ℂ) * rot φ) Complex.I * rot (-(k * φ))))
      (hc1.intervalIntegrable _ _) ((continuous_const.mul hcI).intervalIntegrable _ _)
    rw [← intervalIntegral.integral_const_mul, ← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ by ring
  rw [h1, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  ring

theorem dBarW_circleFourierCoeff (r : ℝ) {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : ℤ) (v : ℂ) :
    dBarW (circleFourierCoeff r f k) v = circleFourierCoeff r (dBarW f) k v := by
  rw [dBarW, fderiv_circleFourierCoeff r hf k v 1, fderiv_circleFourierCoeff r hf k v Complex.I]
  simp only [circleFourierCoeff, dBarW]
  have hc1 : Continuous (fun φ : ℝ ↦ fderiv ℝ f (v + (r : ℂ) * rot φ) 1 * rot (-(k * φ))) :=
    ((contDiff_fderiv_apply hf 1).continuous.comp
      (continuous_const.add (continuous_const.mul rot_continuous))).mul
      (rot_continuous.comp (continuous_const.mul continuous_id).neg)
  have hcI : Continuous (fun φ : ℝ ↦ fderiv ℝ f (v + (r : ℂ) * rot φ) Complex.I * rot (-(k * φ))) :=
    ((contDiff_fderiv_apply hf Complex.I).continuous.comp
      (continuous_const.add (continuous_const.mul rot_continuous))).mul
      (rot_continuous.comp (continuous_const.mul continuous_id).neg)
  have h1 : ∫ φ in (0 : ℝ)..2 * Real.pi,
      (1 / 2 : ℂ) * (fderiv ℝ f (v + (r : ℂ) * rot φ) 1 +
        Complex.I * fderiv ℝ f (v + (r : ℂ) * rot φ) Complex.I) * rot (-(k * φ)) =
      (1 / 2 : ℂ) * ((∫ φ in (0 : ℝ)..2 * Real.pi,
          fderiv ℝ f (v + (r : ℂ) * rot φ) 1 * rot (-(k * φ))) +
        Complex.I * ∫ φ in (0 : ℝ)..2 * Real.pi,
          fderiv ℝ f (v + (r : ℂ) * rot φ) Complex.I * rot (-(k * φ))) := by
    have hadd := intervalIntegral.integral_add (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
      (f := fun φ ↦ fderiv ℝ f (v + (r : ℂ) * rot φ) 1 * rot (-(k * φ)))
      (g := fun φ ↦ Complex.I * (fderiv ℝ f (v + (r : ℂ) * rot φ) Complex.I * rot (-(k * φ))))
      (hc1.intervalIntegrable _ _) ((continuous_const.mul hcI).intervalIntegrable _ _)
    rw [← intervalIntegral.integral_const_mul, ← hadd, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ by ring
  rw [h1, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  ring

theorem contDiff_circleFourierCoeff (r : ℝ) {f : ℂ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (circleFourierCoeff r f k) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hrew : circleFourierCoeff r f k = fun x : ℂ ↦
      (2 * Real.pi)⁻¹ • ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        f (x + (r : ℂ) * rot φ) * rot (-(k * φ)) := by
    funext x; rw [circleFourierCoeff, intervalIntegral.integral_of_le h2pi]
  rw [hrew]
  have hvol_lt : volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hunc : ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (x : ℂ) (φ : ℝ) ↦ f (x + (r : ℂ) * rot φ) * rot (-(k * φ))) := by
    have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ ↦ p.1 + (r : ℂ) * rot p.2) :=
      contDiff_fst.add (contDiff_const.mul (contDiff_rot_top.comp contDiff_snd))
    have hrot_k : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ ↦ rot (-(k * p.2))) :=
      contDiff_rot_top.comp (contDiff_const.mul contDiff_snd).neg
    exact (hf.comp harg).mul hrot_k
  exact (hunc.parametric_integral (k := Set.Icc 0 (2 * Real.pi)) (s₀ := Set.Ioc 0 (2 * Real.pi))
    isCompact_Icc Set.Ioc_subset_Icc_self hvol_lt).const_smul (2 * Real.pi)⁻¹

/-- **Equation (4.6)** (`wobbly28.tex`, line 660): for any smooth `f : ℂ → ℂ`,
`k * G_k[f](v) = r * (G_{k-1}[∂ f](v) - G_{k+1}[∂̄ f](v))`. -/
theorem circleFourierCoeff_rec (r : ℝ) {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : ℤ) (v : ℂ) :
    (k : ℂ) * circleFourierCoeff r f k v =
      (r : ℂ) * (circleFourierCoeff r (dW f) (k - 1) v -
        circleFourierCoeff r (dBarW f) (k + 1) v) := by
  have hrot_d : ∀ (m : ℤ) (φ : ℝ),
      HasDerivAt (fun t : ℝ ↦ rot ((m : ℝ) * t)) (((m : ℂ) * Complex.I) * rot ((m : ℝ) * φ)) φ := by
    intro m φ
    have h1 : HasDerivAt (fun t : ℝ ↦ (((m : ℝ) * t : ℝ) : ℂ) * Complex.I)
        ((m : ℂ) * Complex.I) φ := by
      have heq : (fun t : ℝ ↦ (((m : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          fun t : ℝ ↦ (t : ℂ) * ((m : ℂ) * Complex.I) := by funext t; push_cast; ring
      rw [heq]
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const ((m : ℂ) * Complex.I)
    simpa [rot_eq, mul_comm] using h1.cexp
  have hrot1 : ∀ φ : ℝ, HasDerivAt rot (Complex.I * rot φ) φ := fun φ ↦ by
    simpa using hrot_d 1 φ
  have hprod_d : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ f (v + (r : ℂ) * rot t) * rot (-(k * t)))
        (Complex.I * (r : ℂ) * dW f (v + (r : ℂ) * rot φ) * rot (-(((k - 1 : ℤ) : ℝ) * φ)) -
          Complex.I * (r : ℂ) * dBarW f (v + (r : ℂ) * rot φ) * rot (-(((k + 1 : ℤ) : ℝ) * φ)) -
          Complex.I * (k : ℂ) * (f (v + (r : ℂ) * rot φ) * rot (-(k * φ)))) φ := by
    intro φ _
    have hpath : HasDerivAt (fun t : ℝ ↦ v + (r : ℂ) * rot t)
        ((r : ℂ) * (Complex.I * rot φ)) φ :=
      ((hrot1 φ).const_mul (r : ℂ)).const_add v
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (v + (r : ℂ) * rot t))
        (fderiv ℝ f (v + (r : ℂ) * rot φ) ((r : ℂ) * (Complex.I * rot φ))) φ :=
      (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (l := f) φ hpath
    have hrot_k : HasDerivAt (fun t : ℝ ↦ rot (-(k * t)))
        ((-(k : ℂ) * Complex.I) * rot (-(k * φ))) φ := by
      have heq : (fun t : ℝ ↦ rot (-(k * t))) = fun t : ℝ ↦ rot (((-k : ℤ) : ℝ) * t) := by
        funext t; congr 1; push_cast; ring
      rw [heq]
      simpa [show (-(k : ℤ) : ℝ) * φ = -(k * φ) by ring] using hrot_d (-k) φ
    have hmul := hcomp.mul hrot_k
    convert hmul using 1
    rw [fderiv_apply_eq_dW_dBarW]
    have hstar : star ((r : ℂ) * (Complex.I * rot φ)) = -(r : ℂ) * Complex.I * rot (-φ) := by
      rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.star_def, ← rot_neg]
      ring
    have hm1 : rot φ * rot (-(k * φ)) = rot (-(((k - 1 : ℤ) : ℝ) * φ)) := by
      rw [← rot_add]; congr 1; push_cast; ring
    have hp1 : rot (-φ) * rot (-(k * φ)) = rot (-(((k + 1 : ℤ) : ℝ) * φ)) := by
      rw [← rot_add]; congr 1; push_cast; ring
    rw [hstar]
    linear_combination
      (Complex.I * (r : ℂ) * dW f (v + (r : ℂ) * rot φ)) * hm1.symm -
      (Complex.I * (r : ℂ) * dBarW f (v + (r : ℂ) * rot φ)) * hp1.symm
  have hcA : Continuous (fun φ : ℝ ↦
      dW f (v + (r : ℂ) * rot φ) * rot (-(((k - 1 : ℤ) : ℝ) * φ))) :=
    ((contDiff_dW hf).continuous.comp
      (continuous_const.add (continuous_const.mul rot_continuous))).mul
      (rot_continuous.comp (continuous_const.mul continuous_id).neg)
  have hcB : Continuous (fun φ : ℝ ↦
      dBarW f (v + (r : ℂ) * rot φ) * rot (-(((k + 1 : ℤ) : ℝ) * φ))) :=
    ((contDiff_dBarW hf).continuous.comp
      (continuous_const.add (continuous_const.mul rot_continuous))).mul
      (rot_continuous.comp (continuous_const.mul continuous_id).neg)
  have hcC : Continuous (fun φ : ℝ ↦ f (v + (r : ℂ) * rot φ) * rot (-(k * φ))) :=
    (hf.continuous.comp (continuous_const.add (continuous_const.mul rot_continuous))).mul
      (rot_continuous.comp (continuous_const.mul continuous_id).neg)
  have hcont_tot : Continuous (fun φ : ℝ ↦
      Complex.I * (r : ℂ) * dW f (v + (r : ℂ) * rot φ) * rot (-(((k - 1 : ℤ) : ℝ) * φ)) -
        Complex.I * (r : ℂ) * dBarW f (v + (r : ℂ) * rot φ) * rot (-(((k + 1 : ℤ) : ℝ) * φ)) -
        Complex.I * (k : ℂ) * (f (v + (r : ℂ) * rot φ) * rot (-(k * φ)))) := by
    have h1 : Continuous (fun φ : ℝ ↦
        (Complex.I * (r : ℂ)) * (dW f (v + (r : ℂ) * rot φ) * rot (-(((k - 1 : ℤ) : ℝ) * φ)))) :=
      continuous_const.mul hcA
    have h2 : Continuous (fun φ : ℝ ↦
        (Complex.I * (r : ℂ)) * (dBarW f (v + (r : ℂ) * rot φ) * rot (-(((k + 1 : ℤ) : ℝ) * φ)))) :=
      continuous_const.mul hcB
    have h3 : Continuous (fun φ : ℝ ↦
        (Complex.I * (k : ℂ)) * (f (v + (r : ℂ) * rot φ) * rot (-(k * φ)))) :=
      continuous_const.mul hcC
    have h123 : Continuous (fun φ : ℝ ↦
        (Complex.I * (r : ℂ)) * (dW f (v + (r : ℂ) * rot φ) * rot (-(((k - 1 : ℤ) : ℝ) * φ))) -
          (Complex.I * (r : ℂ)) * (dBarW f (v + (r : ℂ) * rot φ) * rot (-(((k + 1 : ℤ) : ℝ) * φ))) -
          (Complex.I * (k : ℂ)) * (f (v + (r : ℂ) * rot φ) * rot (-(k * φ)))) :=
      (h1.sub h2).sub h3
    refine h123.congr fun φ ↦ by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_d
    (hcont_tot.intervalIntegrable _ _)
  have hbdry : f (v + (r : ℂ) * rot (2 * Real.pi)) * rot (-(k * (2 * Real.pi))) -
      f (v + (r : ℂ) * rot 0) * rot (-(k * 0)) = 0 := by
    have h2pi_rot : rot (2 * Real.pi) = 1 := by
      have := rot_add_two_pi 0; simpa using this
    have hk2pi : rot (-(k * (2 * Real.pi))) = 1 := by
      rw [show -(k * (2 * Real.pi)) = ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
      exact rot_int_two_pi (-k)
    rw [h2pi_rot, hk2pi, rot_zero, mul_zero, neg_zero, rot_zero, sub_self]
  rw [hbdry] at hftc
  have hsplit : ∫ φ in (0 : ℝ)..2 * Real.pi,
      (Complex.I * (r : ℂ) * dW f (v + (r : ℂ) * rot φ) * rot (-(((k - 1 : ℤ) : ℝ) * φ)) -
        Complex.I * (r : ℂ) * dBarW f (v + (r : ℂ) * rot φ) * rot (-(((k + 1 : ℤ) : ℝ) * φ)) -
        Complex.I * (k : ℂ) * (f (v + (r : ℂ) * rot φ) * rot (-(k * φ)))) =
      (Complex.I * (r : ℂ)) * (∫ φ in (0 : ℝ)..2 * Real.pi,
          dW f (v + (r : ℂ) * rot φ) * rot (-(((k - 1 : ℤ) : ℝ) * φ))) -
        (Complex.I * (r : ℂ)) * (∫ φ in (0 : ℝ)..2 * Real.pi,
          dBarW f (v + (r : ℂ) * rot φ) * rot (-(((k + 1 : ℤ) : ℝ) * φ))) -
        (Complex.I * (k : ℂ)) * (∫ φ in (0 : ℝ)..2 * Real.pi,
          f (v + (r : ℂ) * rot φ) * rot (-(k * φ))) := by
    have h12 : ∀ φ : ℝ,
        Complex.I * (r : ℂ) * dW f (v + (r : ℂ) * rot φ) * rot (-(((k - 1 : ℤ) : ℝ) * φ)) -
          Complex.I * (r : ℂ) * dBarW f (v + (r : ℂ) * rot φ) * rot (-(((k + 1 : ℤ) : ℝ) * φ)) -
          Complex.I * (k : ℂ) * (f (v + (r : ℂ) * rot φ) * rot (-(k * φ))) =
        (Complex.I * (r : ℂ)) * (dW f (v + (r : ℂ) * rot φ) * rot (-(((k - 1 : ℤ) : ℝ) * φ))) -
          (Complex.I * (r : ℂ)) * (dBarW f (v + (r : ℂ) * rot φ) * rot (-(((k + 1 : ℤ) : ℝ) * φ))) -
          (Complex.I * (k : ℂ)) * (f (v + (r : ℂ) * rot φ) * rot (-(k * φ))) := fun φ ↦ by ring
    simp_rw [h12]
    have hs1 := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
      (f := fun φ ↦
        (Complex.I * (r : ℂ)) * (dW f (v + (r : ℂ) * rot φ) * rot (-(((k - 1 : ℤ) : ℝ) * φ))) -
        (Complex.I * (r : ℂ)) * (dBarW f (v + (r : ℂ) * rot φ) * rot (-(((k + 1 : ℤ) : ℝ) * φ))))
      (g := fun φ ↦ (Complex.I * (k : ℂ)) * (f (v + (r : ℂ) * rot φ) * rot (-(k * φ))))
      (((continuous_const.mul hcA).sub (continuous_const.mul hcB)).intervalIntegrable _ _)
      ((continuous_const.mul hcC).intervalIntegrable _ _)
    have hs2 := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
      (f := fun φ ↦
        (Complex.I * (r : ℂ)) * (dW f (v + (r : ℂ) * rot φ) * rot (-(((k - 1 : ℤ) : ℝ) * φ))))
      (g := fun φ ↦
        (Complex.I * (r : ℂ)) * (dBarW f (v + (r : ℂ) * rot φ) * rot (-(((k + 1 : ℤ) : ℝ) * φ))))
      ((continuous_const.mul hcA).intervalIntegrable _ _)
      ((continuous_const.mul hcB).intervalIntegrable _ _)
    rw [hs1, hs2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hsplit] at hftc
  have hI_mul : Complex.I * ((k : ℂ) * circleFourierCoeff r f k v -
      (r : ℂ) * (circleFourierCoeff r (dW f) (k - 1) v -
        circleFourierCoeff r (dBarW f) (k + 1) v)) = 0 := by
    simp only [circleFourierCoeff, Complex.real_smul]
    linear_combination -(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * hftc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hI_mul).resolve_left Complex.I_ne_zero)

theorem circleFourierCoeff_eq (r : ℝ) (f : ℂ → ℂ) (k : ℤ) (v : ℂ) :
    circleFourierCoeff r f k v =
      (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..2 * Real.pi, f (v + (r : ℂ) * rot φ) * rot (-(k * φ)) :=
  rfl

theorem dW_eq (f : ℂ → ℂ) (z : ℂ) :
    dW f z = (1 / 2 : ℂ) * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) := rfl

theorem dBarW_eq (f : ℂ → ℂ) (z : ℂ) :
    dBarW f z = (1 / 2 : ℂ) * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) := rfl

end Papers.arxiv_2004_09260
