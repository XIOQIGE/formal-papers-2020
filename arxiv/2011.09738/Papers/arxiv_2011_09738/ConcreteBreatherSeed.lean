module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Localised time-periodic
   solutions of discrete nonlinear Klein-Gordon systems with convex on-site potentials",
   arXiv:2011.09738 (v1), https://arxiv.org/abs/2011.09738v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09738.BreatherExistence
public import Papers.arxiv_2011_09738.ConcreteSeedOrbit

/-!
# Concrete Non-Vacuous Breather Seed and Hill Green's Operator

This module constructs the explicit fundamental system `concreteHillSol1`, `concreteHillSol2`
for the linearized Hill equation `y'' + concretePotential''(concreteOrbit t) * y = 0` with
constant Wronskian `256 / 25`, builds the explicit bounded variation-of-parameters inverse
`concreteHillGreen` on `SymmetricHalfPeriodScalar concreteOmega`, and instantiates
`exists_nontrivial_breather_weak_coupling` to obtain `breather_seed_nonvacuous` under standard
Lean axioms.

All declarations live strictly inside `namespace Papers.arxiv_2011_09738`.
-/

namespace Papers.arxiv_2011_09738

open Real Filter Topology
open scoped ContDiff BoundedContinuousFunction

noncomputable section

public section

/-! ### 1. Homogeneous Hill Solutions and Constant Wronskian -/

private def hillDenom (θ : ℝ) : ℝ := 8 - 3 * (Real.cos θ) ^ 2

private def hillG (θ : ℝ) : ℝ :=
  (2421 / 8 : ℝ) * θ - (81 / 2 : ℝ) * Real.sin (2 * θ) + (27 / 32 : ℝ) * Real.sin (4 * θ)

private def hillNum2 (θ : ℝ) : ℝ := 5 * Real.cos θ - (Real.sin θ / 25) * hillG θ

private def hillSol2Angle (θ : ℝ) : ℝ := hillNum2 θ / hillDenom θ

private def hillGDeriv (θ : ℝ) : ℝ :=
  2421 / 8 - 81 * Real.cos (2 * θ) + (27 / 8 : ℝ) * Real.cos (4 * θ)

private def hillNum2Deriv (θ : ℝ) : ℝ :=
  -5 * Real.sin θ - (Real.cos θ / 25) * hillG θ - (Real.sin θ / 25) * hillGDeriv θ

private def hillDenomDeriv (θ : ℝ) : ℝ := 6 * Real.cos θ * Real.sin θ

private lemma five_le_hillDenom (θ : ℝ) : 5 ≤ hillDenom θ := by
  have hcos := Real.cos_sq_le_one θ; simp only [hillDenom]; linarith

private lemma hillDenom_ne (θ : ℝ) : hillDenom θ ≠ 0 := by linarith [five_le_hillDenom θ]

private lemma one_div_concreteP_cos (θ : ℝ) : 1 / concreteP (Real.cos θ) = 16 / hillDenom θ := by
  have hden := hillDenom_ne θ
  rw [show concreteP (Real.cos θ) = hillDenom θ / 16 by
    simp only [concreteP_apply, hillDenom]; ring]
  field_simp [hden]

/-- First homogeneous Hill solution `y_1(t) = x_0'(t)` along `concreteOrbit`. -/
def concreteHillSol1 (t : ℝ) : ℝ := deriv concreteOrbit t

lemma concreteHillSol1_def : concreteHillSol1 = deriv concreteOrbit := by
  unfold concreteHillSol1; rfl

lemma concreteHillSol1_apply (t : ℝ) : concreteHillSol1 t = deriv concreteOrbit t := by
  unfold concreteHillSol1; rfl

lemma concreteHillSol1_eq (t : ℝ) :
    concreteHillSol1 t =
      -16 * Real.sin (concreteTheta t) / (8 - 3 * (Real.cos (concreteTheta t)) ^ 2) := by
  rw [concreteHillSol1_apply, deriv_concreteOrbit, concreteOrbit_apply, concreteP_apply]
  have hden : 8 - 3 * (Real.cos (concreteTheta t)) ^ 2 ≠ 0 := hillDenom_ne (concreteTheta t)
  rw [show 1 / 2 - (3 / 16 : ℝ) * (Real.cos (concreteTheta t)) ^ 2 =
      (8 - 3 * (Real.cos (concreteTheta t)) ^ 2) / 16 by ring]
  field_simp [hden]

lemma concreteHillSol1_odd (t : ℝ) : concreteHillSol1 (-t) = -concreteHillSol1 t := by
  simp only [concreteHillSol1_eq, concreteTheta_neg, Real.sin_neg, Real.cos_neg]; ring

@[simp]
lemma concreteHillSol1_zero : concreteHillSol1 0 = 0 := by
  simp only [concreteHillSol1_eq, concreteTheta_zero, Real.sin_zero]; norm_num

lemma concreteHillSol1_quarter :
    concreteHillSol1 (Real.pi / (2 * concreteOmega)) = -2 := by
  simp only [concreteHillSol1_eq, concreteTheta_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi_div_two]
  norm_num

theorem concreteHillSol1_contDiff2 : ContDiff ℝ 2 concreteHillSol1 := by
  rw [concreteHillSol1_def]; exact ContDiff.deriv' (n := 2) concreteOrbit_contDiff3

theorem concreteHillSol1_ode (t : ℝ) :
    deriv (deriv concreteHillSol1) t +
      deriv (deriv concretePotential) (concreteOrbit t) * concreteHillSol1 t = 0 := by
  let lhs := fun s : ℝ => deriv concreteHillSol1 s + deriv concretePotential (concreteOrbit s)
  have hzero : lhs = fun _ => 0 := funext fun s => by
    dsimp only [lhs]; rw [concreteHillSol1_def]; exact concreteOrbit_ode s
  have hd_const : HasDerivAt lhs 0 t := by rw [hzero]; exact hasDerivAt_const t (0 : ℝ)
  have hdd1 := (ContDiff.deriv' (n := 1) concreteHillSol1_contDiff2).differentiable (by norm_num)
  have hV' := (ContDiff.deriv' (n := 2) concretePotential_contDiff3).differentiable (by norm_num)
  have hx0 := concreteOrbit_contDiff2.differentiable (by norm_num)
  have hd_sum : HasDerivAt lhs (deriv (deriv concreteHillSol1) t +
      deriv (deriv concretePotential) (concreteOrbit t) * concreteHillSol1 t) t := by
    refine hdd1.differentiableAt.hasDerivAt.add ?_
    rw [concreteHillSol1_apply]
    exact hV'.differentiableAt.hasDerivAt.comp t hx0.differentiableAt.hasDerivAt
  exact hd_sum.unique hd_const

/-- Second linearly independent homogeneous Hill solution `y_2(t)` along `concreteOrbit`
obtained by reduction of order from `y_1`. -/
def concreteHillSol2 (t : ℝ) : ℝ :=
  (5 * Real.cos (concreteTheta t) -
    (Real.sin (concreteTheta t) / 25) *
      ((2421 / 8 : ℝ) * concreteTheta t - (81 / 2 : ℝ) * Real.sin (2 * concreteTheta t) +
        (27 / 32 : ℝ) * Real.sin (4 * concreteTheta t))) /
    (8 - 3 * (Real.cos (concreteTheta t)) ^ 2)

lemma concreteHillSol2_def :
    concreteHillSol2 = fun t : ℝ =>
      (5 * Real.cos (concreteTheta t) -
        (Real.sin (concreteTheta t) / 25) *
          ((2421 / 8 : ℝ) * concreteTheta t - (81 / 2 : ℝ) * Real.sin (2 * concreteTheta t) +
            (27 / 32 : ℝ) * Real.sin (4 * concreteTheta t))) /
        (8 - 3 * (Real.cos (concreteTheta t)) ^ 2) := by
  unfold concreteHillSol2; rfl

lemma concreteHillSol2_apply (t : ℝ) :
    concreteHillSol2 t =
      (5 * Real.cos (concreteTheta t) -
        (Real.sin (concreteTheta t) / 25) *
          ((2421 / 8 : ℝ) * concreteTheta t - (81 / 2 : ℝ) * Real.sin (2 * concreteTheta t) +
            (27 / 32 : ℝ) * Real.sin (4 * concreteTheta t))) /
        (8 - 3 * (Real.cos (concreteTheta t)) ^ 2) := by
  unfold concreteHillSol2; rfl

private lemma concreteHillSol2_eq_angle (t : ℝ) :
    concreteHillSol2 t = hillSol2Angle (concreteTheta t) := by rw [concreteHillSol2_apply]; rfl

lemma concreteHillSol2_even (t : ℝ) : concreteHillSol2 (-t) = concreteHillSol2 t := by
  simp only [concreteHillSol2_apply, concreteTheta_neg, Real.cos_neg, Real.sin_neg, mul_neg]; ring

@[simp]
lemma concreteHillSol2_zero : concreteHillSol2 0 = 1 := by
  simp only [concreteHillSol2_apply, concreteTheta_zero, Real.cos_zero, Real.sin_zero, mul_zero]
  norm_num

lemma concreteHillSol2_quarter :
    concreteHillSol2 (Real.pi / (2 * concreteOmega)) = -2421 * Real.pi / 3200 := by
  simp only [concreteHillSol2_apply, concreteTheta_pi_div_two, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, show 4 * (Real.pi / 2) = 2 * Real.pi by ring,
    Real.sin_pi, Real.sin_two_pi]
  norm_num; ring

private lemma contDiff_hillSol2Angle : ContDiff ℝ 3 hillSol2Angle := by
  have hG : ContDiff ℝ 3 hillG := by
    unfold hillG
    exact ((contDiff_const.mul contDiff_id).sub
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hNum : ContDiff ℝ 3 hillNum2 := by
    unfold hillNum2
    exact (contDiff_const.mul Real.contDiff_cos).sub ((Real.contDiff_sin.div_const 25).mul hG)
  have hDen : ContDiff ℝ 3 hillDenom := by
    unfold hillDenom; exact contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.pow 2))
  exact hNum.div hDen hillDenom_ne

theorem concreteHillSol2_contDiff2 : ContDiff ℝ 2 concreteHillSol2 := by
  rw [show concreteHillSol2 = hillSol2Angle ∘ concreteTheta from funext concreteHillSol2_eq_angle]
  exact (contDiff_hillSol2Angle.comp concreteTheta_contDiff3).of_le (by norm_num)

private lemma hasDerivAt_hillG (θ : ℝ) : HasDerivAt hillG (hillGDeriv θ) θ := by
  unfold hillG hillGDeriv
  have h1 : HasDerivAt (fun x : ℝ => (2421 / 8 : ℝ) * x) (2421 / 8) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2421 / 8 : ℝ)
  have h2l : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => (81 / 2 : ℝ) * Real.sin (2 * x)) (81 * Real.cos (2 * θ)) θ :=
    (((Real.hasDerivAt_sin (2 * θ)).comp θ h2l).const_mul (81 / 2 : ℝ)).congr_deriv (by ring)
  have h3l : HasDerivAt (fun x : ℝ => (4 : ℝ) * x) 4 θ := by
    simpa using (hasDerivAt_id θ).const_mul (4 : ℝ)
  have h3 : HasDerivAt (fun x : ℝ => (27 / 32 : ℝ) * Real.sin (4 * x))
      ((27 / 8 : ℝ) * Real.cos (4 * θ)) θ :=
    (((Real.hasDerivAt_sin (4 * θ)).comp θ h3l).const_mul (27 / 32 : ℝ)).congr_deriv (by ring)
  exact (h1.sub h2).add h3

private lemma hasDerivAt_hillNum2 (θ : ℝ) : HasDerivAt hillNum2 (hillNum2Deriv θ) θ := by
  unfold hillNum2 hillNum2Deriv
  have h1 : HasDerivAt (fun x : ℝ => 5 * Real.cos x) (-5 * Real.sin θ) θ :=
    ((Real.hasDerivAt_cos θ).const_mul 5).congr_deriv (by ring)
  have hs := (Real.hasDerivAt_sin θ).div_const 25
  exact (h1.sub (hs.mul (hasDerivAt_hillG θ))).congr_deriv (by ring)

private lemma hasDerivAt_hillDenom (θ : ℝ) : HasDerivAt hillDenom (hillDenomDeriv θ) θ := by
  unfold hillDenom hillDenomDeriv
  have hcos2 : HasDerivAt (fun x : ℝ => (Real.cos x) ^ 2) (2 * Real.cos θ * (-Real.sin θ)) θ := by
    simpa using (Real.hasDerivAt_cos θ).fun_pow 2
  exact ((hasDerivAt_const θ (8 : ℝ)).sub (hcos2.const_mul 3)).congr_deriv (by ring)

private lemma hasDerivAt_concreteHillSol2 (t : ℝ) :
    HasDerivAt concreteHillSol2
      (((hillNum2Deriv (concreteTheta t) * hillDenom (concreteTheta t) -
          hillNum2 (concreteTheta t) * hillDenomDeriv (concreteTheta t)) /
          (hillDenom (concreteTheta t)) ^ 2) * (16 / hillDenom (concreteTheta t))) t := by
  set θ := concreteTheta t
  have hangle := (hasDerivAt_hillNum2 θ).div (hasDerivAt_hillDenom θ) (hillDenom_ne θ)
  have htheta : HasDerivAt concreteTheta (16 / hillDenom θ) t := by
    rw [← one_div_concreteP_cos θ]; exact hasDerivAt_concreteTheta t
  rw [show concreteHillSol2 = hillSol2Angle ∘ concreteTheta from funext concreteHillSol2_eq_angle]
  exact hangle.comp t htheta

private lemma trig_hill_identity (θ : ℝ) :
    125 + (Real.sin θ) ^ 2 * hillGDeriv θ = (hillDenom θ) ^ 3 := by
  simp only [hillGDeriv, hillDenom]
  have hcos4 : Real.cos (4 * θ) = Real.cos (2 * (2 * θ)) := by ring_nf
  rw [hcos4, Real.cos_two_mul (2 * θ), Real.cos_two_mul θ, Real.sin_sq]; ring

/-- Constant Wronskian of the fundamental pair `(concreteHillSol1, concreteHillSol2)`:
`y_1(t) y_2'(t) - y_1'(t) y_2(t) = 256 / 25`. -/
theorem concreteHillWronskian (t : ℝ) :
    concreteHillSol1 t * deriv concreteHillSol2 t -
      deriv concreteHillSol1 t * concreteHillSol2 t = 256 / 25 := by
  set θ := concreteTheta t; set d := hillDenom θ
  have hd : d ≠ 0 := hillDenom_ne θ
  have hy1 : concreteHillSol1 t = -16 * Real.sin θ / d := by
    simpa [d, hillDenom] using concreteHillSol1_eq t
  have hy1' : deriv concreteHillSol1 t =
      -((Real.cos θ + (3 / 2 : ℝ) * (Real.cos θ) ^ 3) / (d / 8) ^ 3) := by
    rw [concreteHillSol1_def, second_deriv_concreteOrbit t, concreteOrbit_apply]
    rw [show 1 - (3 / 8 : ℝ) * (Real.cos θ) ^ 2 = d / 8 by simp only [d, hillDenom]; ring]
  have hy2 : concreteHillSol2 t = hillNum2 θ / d := by rw [concreteHillSol2_eq_angle]; rfl
  have hy2' : deriv concreteHillSol2 t =
      ((hillNum2Deriv θ * d - hillNum2 θ * hillDenomDeriv θ) / d ^ 2) * (16 / d) :=
    (hasDerivAt_concreteHillSol2 t).deriv
  rw [hy1, hy1', hy2, hy2']
  have hid := trig_hill_identity θ; have hd_eq : d = 8 - 3 * (Real.cos θ) ^ 2 := rfl
  field_simp [hd]; simp only [hillNum2Deriv, hillNum2, hillDenomDeriv]
  have h1 : 256 * Real.sin θ * (6 * Real.cos θ * Real.sin θ) +
      (512 * Real.cos θ + 768 * Real.cos θ ^ 3) = 256 * Real.cos θ * d := by
    rw [show 256 * Real.sin θ * (6 * Real.cos θ * Real.sin θ) =
        1536 * Real.cos θ * (Real.sin θ) ^ 2 by ring, Real.sin_sq, hd_eq]; ring
  have h2 : -256 * Real.sin θ * (-5 * Real.sin θ - Real.cos θ / 25 * hillG θ -
      Real.sin θ / 25 * hillGDeriv θ) * d +
    (256 * Real.sin θ * (6 * Real.cos θ * Real.sin θ) +
      (512 * Real.cos θ + 768 * Real.cos θ ^ 3)) *
      (5 * Real.cos θ - Real.sin θ / 25 * hillG θ) = (256 / 25 : ℝ) * d ^ 4 := by
    rw [h1]
    have h3 : -256 * Real.sin θ * (-5 * Real.sin θ - Real.cos θ / 25 * hillG θ -
        Real.sin θ / 25 * hillGDeriv θ) * d +
      256 * Real.cos θ * d * (5 * Real.cos θ - Real.sin θ / 25 * hillG θ) =
      (256 / 25 : ℝ) * d * (125 * ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) +
        (Real.sin θ) ^ 2 * hillGDeriv θ) := by ring
    rw [h3, Real.sin_sq_add_cos_sq, mul_one, hid]; ring
  linarith [h2]

theorem concreteHillSol2_ode (t : ℝ) :
    deriv (deriv concreteHillSol2) t +
      deriv (deriv concretePotential) (concreteOrbit t) * concreteHillSol2 t = 0 := by
  let W : ℝ → ℝ := fun s =>
    concreteHillSol1 s * deriv concreteHillSol2 s - deriv concreteHillSol1 s * concreteHillSol2 s
  have hW_const : ∀ s : ℝ, HasDerivAt W 0 s := fun s => by
    rw [show W = fun _ => 256 / 25 from funext concreteHillWronskian]
    exact hasDerivAt_const s (256 / 25 : ℝ)
  have hW_deriv : ∀ s : ℝ,
      HasDerivAt W (concreteHillSol1 s * deriv (deriv concreteHillSol2) s -
        deriv (deriv concreteHillSol1) s * concreteHillSol2 s) s := fun s => by
    have h1 := (concreteHillSol1_contDiff2.differentiable (by norm_num)).differentiableAt
      |>.hasDerivAt (x := s)
    have h1' := ((ContDiff.deriv' (n := 1) concreteHillSol1_contDiff2).differentiable
      (by norm_num)).differentiableAt.hasDerivAt (x := s)
    have h2 := (concreteHillSol2_contDiff2.differentiable (by norm_num)).differentiableAt
      |>.hasDerivAt (x := s)
    have h2' := ((ContDiff.deriv' (n := 1) concreteHillSol2_contDiff2).differentiable
      (by norm_num)).differentiableAt.hasDerivAt (x := s)
    exact ((h1.mul h2').sub (h1'.mul h2)).congr_deriv (by ring)
  let res : ℝ → ℝ := fun s =>
    deriv (deriv concreteHillSol2) s +
      deriv (deriv concretePotential) (concreteOrbit s) * concreteHillSol2 s
  have hprod_zero : ∀ s : ℝ, concreteHillSol1 s * res s = 0 := fun s => by
    have hdiff := (hW_deriv s).unique (hW_const s); have hode1 := concreteHillSol1_ode s
    dsimp only [res]; linear_combination hdiff + concreteHillSol2 s * hode1
  have hres_cont : Continuous res :=
    (ContDiff.deriv' (n := 0)
      (ContDiff.deriv' (n := 1) concreteHillSol2_contDiff2)).continuous.add
      ((((ContDiff.deriv' (n := 0) (ContDiff.deriv' (n := 1)
        (concretePotential_contDiff3.of_le (by norm_num)))).continuous).comp
        concreteOrbit_contDiff2.continuous).mul concreteHillSol2_contDiff2.continuous)
  by_cases hsin : Real.sin (concreteTheta t) = 0
  · have hcos_ne : Real.cos (concreteTheta t) ≠ 0 := by
      intro hc; have h1 := Real.sin_sq_add_cos_sq (concreteTheta t)
      rw [hsin, hc] at h1; norm_num at h1
    let seq : ℕ → ℝ := fun n => concreteTimeMap (concreteTheta t + 1 / ((n : ℝ) + 1))
    have hseq_zero : ∀ n : ℕ, res (seq n) = 0 := fun n => by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : 1 / ((n : ℝ) + 1) < Real.pi := by
        have hle : (1 / ((n : ℝ) + 1) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith [Real.pi_gt_three]
      have hsin_s : Real.sin (concreteTheta (seq n)) ≠ 0 := by
        rw [concreteTheta_concreteTimeMap, Real.sin_add, hsin, zero_mul, zero_add]
        exact mul_ne_zero hcos_ne (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
      have hy1_ne : concreteHillSol1 (seq n) ≠ 0 := by
        rw [concreteHillSol1_eq]
        exact div_ne_zero (mul_ne_zero (by norm_num) hsin_s) (hillDenom_ne _)
      exact (mul_eq_zero.mp (hprod_zero (seq n))).resolve_left hy1_ne
    have ht_cont : Continuous concreteTimeMap := by rw [concreteTimeMap_def]; fun_prop
    have hlim_arg : Tendsto (fun n : ℕ => concreteTheta t + (1 : ℝ) / ((n : ℝ) + 1)) atTop
        (𝓝 (concreteTheta t)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
    have hlim_seq : Tendsto seq atTop (𝓝 t) := by
      have h1 : Tendsto (fun n : ℕ => concreteTimeMap (concreteTheta t + 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (concreteTimeMap (concreteTheta t))) :=
        (ht_cont.continuousAt.tendsto).comp hlim_arg
      simpa [seq, concreteTimeMap_concreteTheta] using h1
    have hlim_0 : Tendsto (fun n : ℕ => res (seq n)) atTop (𝓝 (0 : ℝ)) := by
      simp only [hseq_zero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ((hres_cont.continuousAt.tendsto).comp hlim_seq) hlim_0
  · have hy1_ne : concreteHillSol1 t ≠ 0 := by
      rw [concreteHillSol1_eq]
      exact div_ne_zero (mul_ne_zero (by norm_num) hsin) (hillDenom_ne _)
    exact (mul_eq_zero.mp (hprod_zero t)).resolve_left hy1_ne

/-! ### 2. Explicit Two-Sided Hill Green's Operator `G_0` -/

/-- Explicit two-sided Green's function for `y'' + concretePotential''(concreteOrbit t) y = f`
on time-even half-period anti-symmetric inputs `f : SymmetricHalfPeriodScalar concreteOmega`. -/
def concreteHillGreenFun (f : SymmetricHalfPeriodScalar concreteOmega) (t : ℝ) : ℝ :=
  let t₀ : ℝ := Real.pi / (2 * concreteOmega)
  (25 / 256 : ℝ) *
    (concreteHillSol2 t * (∫ s in t₀..t, concreteHillSol1 s * (f : ℝ →ᵇ ℝ) s) -
      concreteHillSol1 t * (∫ s in (0 : ℝ)..t, concreteHillSol2 s * (f : ℝ →ᵇ ℝ) s) +
      (concreteHillSol1 t₀ / concreteHillSol2 t₀) * concreteHillSol2 t *
        (∫ s in (0 : ℝ)..t₀, concreteHillSol2 s * (f : ℝ →ᵇ ℝ) s))

lemma concreteHillGreenFun_def (f : SymmetricHalfPeriodScalar concreteOmega) :
    concreteHillGreenFun f = fun t : ℝ =>
      let t₀ : ℝ := Real.pi / (2 * concreteOmega)
      (25 / 256 : ℝ) *
        (concreteHillSol2 t * (∫ s in t₀..t, concreteHillSol1 s * (f : ℝ →ᵇ ℝ) s) -
          concreteHillSol1 t * (∫ s in (0 : ℝ)..t, concreteHillSol2 s * (f : ℝ →ᵇ ℝ) s) +
          (concreteHillSol1 t₀ / concreteHillSol2 t₀) * concreteHillSol2 t *
            (∫ s in (0 : ℝ)..t₀, concreteHillSol2 s * (f : ℝ →ᵇ ℝ) s)) := by
  unfold concreteHillGreenFun; rfl

lemma concreteHillGreenFun_apply (f : SymmetricHalfPeriodScalar concreteOmega) (t : ℝ) :
    concreteHillGreenFun f t =
      let t₀ : ℝ := Real.pi / (2 * concreteOmega)
      (25 / 256 : ℝ) *
        (concreteHillSol2 t * (∫ s in t₀..t, concreteHillSol1 s * (f : ℝ →ᵇ ℝ) s) -
          concreteHillSol1 t * (∫ s in (0 : ℝ)..t, concreteHillSol2 s * (f : ℝ →ᵇ ℝ) s) +
          (concreteHillSol1 t₀ / concreteHillSol2 t₀) * concreteHillSol2 t *
            (∫ s in (0 : ℝ)..t₀, concreteHillSol2 s * (f : ℝ →ᵇ ℝ) s)) := by
  unfold concreteHillGreenFun; rfl

private lemma concreteHillGreenFun_contDiff2_and_ode
    (f : SymmetricHalfPeriodScalar concreteOmega) :
    ContDiff ℝ 2 (concreteHillGreenFun f) ∧
      ∀ t : ℝ, deriv (deriv (concreteHillGreenFun f)) t +
        deriv (deriv concretePotential) (concreteOrbit t) * concreteHillGreenFun f t =
          (f : ℝ →ᵇ ℝ) t := by
  set t₀ : ℝ := Real.pi / (2 * concreteOmega)
  let h₁ : ℝ → ℝ := fun s => concreteHillSol1 s * (f : ℝ →ᵇ ℝ) s
  let h₂ : ℝ → ℝ := fun s => concreteHillSol2 s * (f : ℝ →ᵇ ℝ) s
  have hc1 : Continuous h₁ := concreteHillSol1_contDiff2.continuous.mul (f : ℝ →ᵇ ℝ).continuous
  have hc2 : Continuous h₂ := concreteHillSol2_contDiff2.continuous.mul (f : ℝ →ᵇ ℝ).continuous
  let A : ℝ → ℝ := fun t => ∫ s in t₀..t, h₁ s
  let B : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h₂ s
  let C : ℝ := (concreteHillSol1 t₀ / concreteHillSol2 t₀) * (∫ s in (0 : ℝ)..t₀, h₂ s)
  have hA : ∀ t : ℝ, HasDerivAt A (h₁ t) t := fun t => intervalIntegral.integral_hasDerivAt_right
    (hc1.intervalIntegrable t₀ t) (hc1.stronglyMeasurableAtFilter _ _) hc1.continuousAt
  have hB : ∀ t : ℝ, HasDerivAt B (h₂ t) t := fun t => intervalIntegral.integral_hasDerivAt_right
    (hc2.intervalIntegrable 0 t) (hc2.stronglyMeasurableAtFilter _ _) hc2.continuousAt
  let dy : ℝ → ℝ := fun t => (25 / 256 : ℝ) * (deriv concreteHillSol2 t * A t -
    deriv concreteHillSol1 t * B t + C * deriv concreteHillSol2 t)
  have hdy1 : ∀ t : ℝ, HasDerivAt (concreteHillGreenFun f) (dy t) t := fun t => by
    have hy1 := (concreteHillSol1_contDiff2.differentiable
      (by norm_num)).differentiableAt.hasDerivAt (x := t)
    have hy2 := (concreteHillSol2_contDiff2.differentiable
      (by norm_num)).differentiableAt.hasDerivAt (x := t)
    have hfun : (fun x : ℝ => (25 / 256 : ℝ) *
        (concreteHillSol2 x * A x - concreteHillSol1 x * B x + C * concreteHillSol2 x)) =
        concreteHillGreenFun f := funext fun x => by
      rw [concreteHillGreenFun_apply]; dsimp only [A, B, C, h₁, h₂, t₀]; ring
    have hraw : HasDerivAt (fun x : ℝ => (25 / 256 : ℝ) *
        (concreteHillSol2 x * A x - concreteHillSol1 x * B x + C * concreteHillSol2 x))
        ((25 / 256 : ℝ) * ((deriv concreteHillSol2 t * A t + concreteHillSol2 t * h₁ t) -
          (deriv concreteHillSol1 t * B t + concreteHillSol1 t * h₂ t) +
          C * deriv concreteHillSol2 t)) t :=
      (((hy2.mul (hA t)).sub (hy1.mul (hB t))).add (hy2.const_mul C)).const_mul (25 / 256 : ℝ)
    rw [hfun] at hraw; exact hraw.congr_deriv (by simp only [dy, h₁, h₂]; ring)
  have hdy2 : ∀ t : ℝ, HasDerivAt dy (-deriv (deriv concretePotential) (concreteOrbit t) *
      concreteHillGreenFun f t + (f : ℝ →ᵇ ℝ) t) t := fun t => by
    have hy1' := ((ContDiff.deriv' (n := 1) concreteHillSol1_contDiff2).differentiable
      (by norm_num)).differentiableAt.hasDerivAt (x := t)
    have hy2' := ((ContDiff.deriv' (n := 1) concreteHillSol2_contDiff2).differentiable
      (by norm_num)).differentiableAt.hasDerivAt (x := t)
    have hraw : HasDerivAt dy ((25 / 256 : ℝ) *
        ((deriv (deriv concreteHillSol2) t * A t + deriv concreteHillSol2 t * h₁ t) -
          (deriv (deriv concreteHillSol1) t * B t + deriv concreteHillSol1 t * h₂ t) +
          C * deriv (deriv concreteHillSol2) t)) t :=
      (((hy2'.mul (hA t)).sub (hy1'.mul (hB t))).add (hy2'.const_mul C)).const_mul (25 / 256 : ℝ)
    refine hraw.congr_deriv ?_
    have hode1 := concreteHillSol1_ode t; have hode2 := concreteHillSol2_ode t
    have hW := concreteHillWronskian t
    rw [concreteHillGreenFun_apply]; dsimp only [h₁, h₂, A, B, C, t₀] at hode1 hode2 hW ⊢
    linear_combination (25 / 256 : ℝ) * A t * hode2 - (25 / 256 : ℝ) * B t * hode1 +
      (25 / 256 : ℝ) * C * hode2 + (25 / 256 : ℝ) * (f : ℝ →ᵇ ℝ) t * hW
  have hd1_eq : deriv (concreteHillGreenFun f) = dy := funext fun t => (hdy1 t).deriv
  have hd2_eq : deriv dy = fun t => -deriv (deriv concretePotential) (concreteOrbit t) *
      concreteHillGreenFun f t + (f : ℝ →ᵇ ℝ) t := funext fun t => (hdy2 t).deriv
  have hdiff1 : Differentiable ℝ (concreteHillGreenFun f) := fun t => (hdy1 t).differentiableAt
  have hV2 := (ContDiff.deriv' (n := 0) (ContDiff.deriv' (n := 1)
    (concretePotential_contDiff3.of_le (by norm_num)))).continuous
  have hcd_dy : ContDiff ℝ 1 dy := contDiff_one_iff_deriv.mpr ⟨fun t => (hdy2 t).differentiableAt,
    by rw [hd2_eq]; exact (((hV2.comp concreteOrbit_contDiff2.continuous).neg).mul
      hdiff1.continuous).add (f : ℝ →ᵇ ℝ).continuous⟩
  have hcd2 : ContDiff ℝ 2 (concreteHillGreenFun f) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨hdiff1, fun h => by simp at h, hd1_eq ▸ hcd_dy⟩
  exact ⟨hcd2, fun t => by rw [hd1_eq, hd2_eq]; ring⟩

theorem concreteHillGreenFun_contDiff2 (f : SymmetricHalfPeriodScalar concreteOmega) :
    ContDiff ℝ 2 (concreteHillGreenFun f) := (concreteHillGreenFun_contDiff2_and_ode f).1

theorem concreteHillGreenFun_ode (f : SymmetricHalfPeriodScalar concreteOmega) (t : ℝ) :
    deriv (deriv (concreteHillGreenFun f)) t +
      deriv (deriv concretePotential) (concreteOrbit t) * concreteHillGreenFun f t =
        (f : ℝ →ᵇ ℝ) t := (concreteHillGreenFun_contDiff2_and_ode f).2 t

private lemma integral_odd_symm {h : ℝ → ℝ} (hc : Continuous h) (hodd : ∀ s : ℝ, h (-s) = -h s)
    (a t : ℝ) : ∫ s in a..(-t), h s = ∫ s in a..t, h s := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable a t) (hc.intervalIntegrable t (-t))
  have hsym : ∫ s in t..(-t), h s = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg h (a := t) (b := -t)
    simp only [neg_neg] at hcomp
    have hneg : ∫ s in t..(-t), h (-s) = -∫ s in t..(-t), h s := by
      simp_rw [hodd]; exact intervalIntegral.integral_neg
    linarith
  linarith

private lemma integral_even_zero {h : ℝ → ℝ} (heven : ∀ s : ℝ, h (-s) = h s) (t : ℝ) :
    ∫ s in (0 : ℝ)..(-t), h s = -∫ s in (0 : ℝ)..t, h s := by
  have hcomp := intervalIntegral.integral_comp_neg h (a := 0) (b := t)
  simp only [neg_zero] at hcomp
  have heq := intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := 0) (b := t)
    fun s _ => heven s
  rw [heq, intervalIntegral.integral_symm (0 : ℝ) (-t)] at hcomp; linarith

lemma concreteHillGreenFun_even (f : SymmetricHalfPeriodScalar concreteOmega) (t : ℝ) :
    concreteHillGreenFun f (-t) = concreteHillGreenFun f t := by
  have h1_odd : ∀ s : ℝ, concreteHillSol1 (-s) * (f : ℝ →ᵇ ℝ) (-s) =
      -(concreteHillSol1 s * (f : ℝ →ᵇ ℝ) s) := fun s => by
    rw [concreteHillSol1_odd, f.even]; ring
  have h2_even : ∀ s : ℝ, concreteHillSol2 (-s) * (f : ℝ →ᵇ ℝ) (-s) =
      concreteHillSol2 s * (f : ℝ →ᵇ ℝ) s := fun s => by rw [concreteHillSol2_even, f.even]
  have hi1 := integral_odd_symm (h := fun s => concreteHillSol1 s * (f : ℝ →ᵇ ℝ) s)
    (concreteHillSol1_contDiff2.continuous.mul (f : ℝ →ᵇ ℝ).continuous) h1_odd
    (Real.pi / (2 * concreteOmega)) t
  have hi2 := integral_even_zero (h := fun s => concreteHillSol2 s * (f : ℝ →ᵇ ℝ) s) h2_even t
  rw [concreteHillGreenFun_apply, concreteHillGreenFun_apply]; dsimp only
  rw [concreteHillSol2_even, concreteHillSol1_odd, hi1, hi2]; ring

lemma concreteHillGreenFun_at_quarter (f : SymmetricHalfPeriodScalar concreteOmega) :
    concreteHillGreenFun f (Real.pi / (2 * concreteOmega)) = 0 := by
  have hy2_ne : concreteHillSol2 (Real.pi / (2 * concreteOmega)) ≠ 0 := by
    rw [concreteHillSol2_quarter]
    exact div_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') (by norm_num)
  rw [concreteHillGreenFun_apply]; dsimp only
  rw [intervalIntegral.integral_same]; field_simp [hy2_ne]; ring

private lemma deriv_neg_of_even {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (heven : ∀ x : ℝ, g (-x) = g x) (x : ℝ) : deriv g (-x) = -deriv g x := by
  have h1 := (hg.differentiableAt.hasDerivAt (x := -x)).comp x (hasDerivAt_neg x)
  have h2 : HasDerivAt (g ∘ Neg.neg) (deriv g x) x := by
    rw [show g ∘ Neg.neg = g from funext heven]; exact hg.differentiableAt.hasDerivAt
  linarith [h1.unique h2]

private lemma deriv_add_const {g : ℝ → ℝ} (hg : Differentiable ℝ g) (τ s : ℝ) :
    deriv (fun u : ℝ => g (u + τ)) s = deriv g (s + τ) := by
  have hadd : HasDerivAt (fun x : ℝ => x + τ) 1 s := by
    simpa using (hasDerivAt_id s).add_const τ
  simpa [Function.comp_def] using
    ((hg.differentiableAt.hasDerivAt (x := s + τ)).comp s hadd).deriv

private lemma second_deriv_concretePotential_even (x : ℝ) :
    deriv (deriv concretePotential) (-x) = deriv (deriv concretePotential) x := by
  have hV1 := concretePotential_contDiff3.differentiable (by norm_num)
  have hV2 := (ContDiff.deriv' (n := 2) concretePotential_contDiff3).differentiable (by norm_num)
  have hodd := deriv_neg_of_even hV1 concretePotential_even
  have h1 := (hV2.differentiableAt.hasDerivAt (x := -x)).comp x (hasDerivAt_neg x)
  have h2 : HasDerivAt (deriv concretePotential ∘ Neg.neg)
      (-deriv (deriv concretePotential) x) x := by
    rw [show deriv concretePotential ∘ Neg.neg = fun y => -deriv concretePotential y from
      funext hodd]
    exact hV2.differentiableAt.hasDerivAt.neg
  linarith [h1.unique h2]

private lemma hill_wronskian_zero_of_ode {y h : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (hh : ContDiff ℝ 2 h)
    (hy_ode : ∀ s : ℝ,
      deriv (deriv y) s + deriv (deriv concretePotential) (concreteOrbit s) * y s = 0)
    (hh_ode : ∀ s : ℝ,
      deriv (deriv h) s + deriv (deriv concretePotential) (concreteOrbit s) * h s = 0)
    {t₀ : ℝ} (hh0 : h t₀ = 0) (hh'0 : deriv h t₀ = 0) (t : ℝ) :
    y t * deriv h t - deriv y t * h t = 0 := by
  let W : ℝ → ℝ := fun s => y s * deriv h s - deriv y s * h s
  have hW_diff : Differentiable ℝ W :=
    ((hy.differentiable (by norm_num)).mul
      ((ContDiff.deriv' (n := 1) hh).differentiable (by norm_num))).sub
      (((ContDiff.deriv' (n := 1) hy).differentiable (by norm_num)).mul
        (hh.differentiable (by norm_num)))
  have hW_d : ∀ u : ℝ, deriv W u = 0 := fun u => by
    have ha := (hy.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := u)
    have ha' := ((ContDiff.deriv' (n := 1) hy).differentiable
      (by norm_num)).differentiableAt.hasDerivAt (x := u)
    have hb := (hh.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := u)
    have hb' := ((ContDiff.deriv' (n := 1) hh).differentiable
      (by norm_num)).differentiableAt.hasDerivAt (x := u)
    have hd : HasDerivAt W (deriv y u * deriv h u + y u * deriv (deriv h) u -
        (deriv (deriv y) u * h u + deriv y u * deriv h u)) u := (ha.mul hb').sub (ha'.mul hb)
    rw [hd.deriv]; linear_combination y u * hh_ode u - h u * hy_ode u
  have hconst := is_const_of_deriv_eq_zero hW_diff hW_d t t₀
  have hinit : W t₀ = 0 := by simp [W, hh0, hh'0]
  linarith

lemma concreteHillGreenFun_antiperiod (f : SymmetricHalfPeriodScalar concreteOmega) (t : ℝ) :
    concreteHillGreenFun f (t + Real.pi / concreteOmega) = -concreteHillGreenFun f t := by
  set τ : ℝ := Real.pi / concreteOmega; set t₀ : ℝ := Real.pi / (2 * concreteOmega)
  let g : ℝ → ℝ := concreteHillGreenFun f; let h : ℝ → ℝ := fun s => g (s + τ) + g s
  have hg_c2 : ContDiff ℝ 2 g := concreteHillGreenFun_contDiff2 f
  have hh_c2 : ContDiff ℝ 2 h := (hg_c2.comp (contDiff_id.add contDiff_const)).add hg_c2
  have hg_diff := hg_c2.differentiable (by norm_num)
  have hg'_diff := (ContDiff.deriv' (n := 1) hg_c2).differentiable (by norm_num)
  have hh_deriv1 : ∀ s : ℝ, deriv h s = deriv g (s + τ) + deriv g s := fun s => by
    have hd : HasDerivAt h (deriv (fun u => g (u + τ)) s + deriv g s) s :=
      (((hg_c2.comp (contDiff_id.add contDiff_const)).differentiable
        (by norm_num)).differentiableAt.hasDerivAt (x := s)).add
        (hg_diff.differentiableAt.hasDerivAt (x := s))
    rw [hd.deriv, deriv_add_const hg_diff]
  have hh_deriv2 : ∀ s : ℝ, deriv (deriv h) s = deriv (deriv g) (s + τ) + deriv (deriv g) s :=
    fun s => by
      rw [show deriv h = fun u => deriv g (u + τ) + deriv g u from funext hh_deriv1]
      have hd : HasDerivAt (fun u => deriv g (u + τ) + deriv g u)
          (deriv (fun u => deriv g (u + τ)) s + deriv (deriv g) s) s :=
        ((hg'_diff.comp (differentiable_id.add_const τ)).differentiableAt.hasDerivAt
          (x := s)).add (hg'_diff.differentiableAt.hasDerivAt (x := s))
      rw [hd.deriv, deriv_add_const hg'_diff]
  have hh_ode : ∀ s : ℝ,
      deriv (deriv h) s + deriv (deriv concretePotential) (concreteOrbit s) * h s = 0 :=
    fun s => by
      have h1 := concreteHillGreenFun_ode f (s + τ); have h2 := concreteHillGreenFun_ode f s
      have hV : deriv (deriv concretePotential) (concreteOrbit (s + τ)) =
          deriv (deriv concretePotential) (concreteOrbit s) := by
        rw [show s + τ = s + Real.pi / concreteOmega from rfl, concreteOrbit_antiperiod,
          second_deriv_concretePotential_even]
      have hf : (f : ℝ →ᵇ ℝ) (s + τ) = -(f : ℝ →ᵇ ℝ) s := f.antiperiod s
      rw [hh_deriv2 s]; dsimp only [h, g]; rw [hV, hf] at h1; linarith
  have ht0_add : -t₀ + τ = t₀ := by simp only [t₀, τ]; ring
  have hh_val0 : h (-t₀) = 0 := by
    dsimp only [h, g]
    rw [ht0_add, concreteHillGreenFun_even, concreteHillGreenFun_at_quarter]; ring
  have hh_deriv0 : deriv h (-t₀) = 0 := by
    rw [hh_deriv1, ht0_add, deriv_neg_of_even hg_diff (concreteHillGreenFun_even f) t₀]; ring
  have hw1 := hill_wronskian_zero_of_ode concreteHillSol1_contDiff2 hh_c2
    concreteHillSol1_ode hh_ode hh_val0 hh_deriv0 t
  have hw2 := hill_wronskian_zero_of_ode concreteHillSol2_contDiff2 hh_c2
    concreteHillSol2_ode hh_ode hh_val0 hh_deriv0 t
  have hcomb : (256 / 25 : ℝ) * h t = 0 := by
    have hW := concreteHillWronskian t
    linear_combination -h t * hW + concreteHillSol2 t * hw1 - concreteHillSol1 t * hw2
  have hh_t : h t = 0 := (mul_eq_zero.mp hcomb).resolve_left (by norm_num)
  dsimp only [h, g] at hh_t; linarith

private lemma concreteTheta_mem_Icc {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (Real.pi / concreteOmega)) :
    concreteTheta s ∈ Set.Icc (0 : ℝ) Real.pi := by
  have htz : concreteTimeMap 0 = 0 := by simp [concreteTimeMap_apply]
  have htpi : concreteTimeMap Real.pi = Real.pi / concreteOmega := by
    simpa [htz] using concreteTimeMap_add_pi 0
  refine ⟨by_contra fun h => ?_, by_contra fun h => ?_⟩
  · have hm := strictMono_concreteTimeMap (not_le.mp h)
    rw [concreteTimeMap_concreteTheta, htz] at hm; linarith [hs.1]
  · have hm := strictMono_concreteTimeMap (not_le.mp h)
    rw [concreteTimeMap_concreteTheta, htpi] at hm; linarith [hs.2]

private lemma abs_concreteHillSol1_le (s : ℝ) : |concreteHillSol1 s| ≤ 4 := by
  rw [concreteHillSol1_eq, abs_div]
  have hden5 : 5 ≤ 8 - 3 * (Real.cos (concreteTheta s)) ^ 2 :=
    five_le_hillDenom (concreteTheta s)
  have hnum : |-16 * Real.sin (concreteTheta s)| ≤ 16 := by
    rw [abs_mul]; norm_num; linarith [Real.abs_sin_le_one (concreteTheta s)]
  rw [abs_of_nonneg (by linarith : 0 ≤ 8 - 3 * (Real.cos (concreteTheta s)) ^ 2)]
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden5).trans (by norm_num)

private lemma abs_concreteHillSol2_le {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (Real.pi / concreteOmega)) : |concreteHillSol2 s| ≤ 17 := by
  set θ := concreteTheta s
  have hθ := concreteTheta_mem_Icc hs
  have hθ_abs : |θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hG_le : |hillG θ| ≤ 2000 := by
    have h1 : |(2421 / 8 : ℝ) * θ| ≤ (2421 / 8 : ℝ) * Real.pi := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left hθ_abs (by norm_num)
    have h2 : |(81 / 2 : ℝ) * Real.sin (2 * θ)| ≤ 81 / 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [Real.abs_sin_le_one (2 * θ)]
    have h3 : |(27 / 32 : ℝ) * Real.sin (4 * θ)| ≤ 27 / 32 := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [Real.abs_sin_le_one (4 * θ)]
    have ht1 := abs_add_le ((2421 / 8 : ℝ) * θ - (81 / 2 : ℝ) * Real.sin (2 * θ))
      ((27 / 32 : ℝ) * Real.sin (4 * θ))
    have ht2 := abs_sub ((2421 / 8 : ℝ) * θ) ((81 / 2 : ℝ) * Real.sin (2 * θ))
    simp only [hillG]; linarith [Real.pi_lt_four]
  rw [concreteHillSol2_eq_angle]; simp only [hillSol2Angle, hillNum2]; rw [abs_div]
  have hden5 := five_le_hillDenom θ
  have hc : |5 * Real.cos θ| ≤ 5 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [Real.abs_cos_le_one θ]
  have hsG : |(Real.sin θ / 25) * hillG θ| ≤ 80 := by
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 25)]
    have hsin1 : |Real.sin θ| / 25 ≤ 1 / 25 := by linarith [Real.abs_sin_le_one θ]
    calc (|Real.sin θ| / 25) * |hillG θ|
        ≤ (1 / 25 : ℝ) * 2000 := mul_le_mul hsin1 hG_le (abs_nonneg _) (by norm_num)
      _ = 80 := by norm_num
  have hnum : |5 * Real.cos θ - (Real.sin θ / 25) * hillG θ| ≤ 85 := by
    linarith [abs_sub (5 * Real.cos θ) ((Real.sin θ / 25) * hillG θ)]
  rw [abs_of_nonneg (by linarith : 0 ≤ hillDenom θ)]
  exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden5).trans (by norm_num)

private lemma concreteHillGreenFun_abs_le_on_Icc
    (f : SymmetricHalfPeriodScalar concreteOmega) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / concreteOmega)) :
    |concreteHillGreenFun f t| ≤ 100 * ‖f‖ := by
  set τ : ℝ := Real.pi / concreteOmega; set t₀ : ℝ := Real.pi / (2 * concreteOmega)
  have hτ_pos : 0 < τ := div_pos Real.pi_pos (by linarith [concreteOmega_gt_one])
  have hτ_le2 : τ ≤ 2 := by simp only [τ, concreteOmega_def]; linarith [Real.pi_lt_four]
  have ht0_mem : t₀ ∈ Set.Icc (0 : ℝ) τ := by
    rw [show t₀ = τ / 2 by simp only [t₀, τ]; ring]; exact ⟨by linarith, by linarith⟩
  let I₁ := ∫ s in t₀..t, concreteHillSol1 s * (f : ℝ →ᵇ ℝ) s
  let I₂ (b : ℝ) := ∫ s in (0 : ℝ)..b, concreteHillSol2 s * (f : ℝ →ᵇ ℝ) s
  have hI1 : |I₁| ≤ 8 * ‖f‖ := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * ‖f‖)
      (a := t₀) (b := t) (f := fun s => concreteHillSol1 s * (f : ℝ →ᵇ ℝ) s) fun s _ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_concreteHillSol1_le s) (f.abs_le_norm s)
          (abs_nonneg _) (by norm_num)
    have hdiff : |t - t₀| ≤ 2 := abs_le.mpr
      ⟨by linarith [ht.1, ht0_mem.2, hτ_le2], by linarith [ht.2, ht0_mem.1, hτ_le2]⟩
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans ((mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring))
  have hI2 : ∀ b ∈ Set.Icc (0 : ℝ) τ, |I₂ b| ≤ 34 * ‖f‖ := fun b hb => by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 17 * ‖f‖)
      (a := (0 : ℝ)) (b := b) (f := fun s => concreteHillSol2 s * (f : ℝ →ᵇ ℝ) s) fun s hs => by
        have hs_mem : s ∈ Set.Icc (0 : ℝ) τ := by
          rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1.le, h2.trans hb.2⟩
          · exfalso; linarith [hb.1]
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_concreteHillSol2_le hs_mem) (f.abs_le_norm s)
          (abs_nonneg _) (by norm_num)
    have hdiff : |b - 0| ≤ 2 := by rw [sub_zero, abs_of_nonneg hb.1]; exact hb.2.trans hτ_le2
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans ((mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring))
  have hratio : |concreteHillSol1 t₀ / concreteHillSol2 t₀| ≤ 1 := by
    rw [concreteHillSol1_quarter, concreteHillSol2_quarter, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show |-2421 * Real.pi / 3200| = 2421 * Real.pi / 3200 by
        rw [abs_of_nonpos (by linarith [Real.pi_pos])]; ring]
    exact div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)
  have hy1_t := abs_concreteHillSol1_le t; have hy2_t := abs_concreteHillSol2_le ht
  have ht1 : |concreteHillSol2 t * I₁| ≤ 136 * ‖f‖ := by
    rw [abs_mul]; exact (mul_le_mul hy2_t hI1 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht2 : |concreteHillSol1 t * I₂ t| ≤ 136 * ‖f‖ := by
    rw [abs_mul]
    exact (mul_le_mul hy1_t (hI2 t ht) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht3 : |(concreteHillSol1 t₀ / concreteHillSol2 t₀) * concreteHillSol2 t * I₂ t₀| ≤
      578 * ‖f‖ := by
    rw [abs_mul, abs_mul]
    have hcoef : |concreteHillSol1 t₀ / concreteHillSol2 t₀| * |concreteHillSol2 t| ≤ 17 := by
      simpa using mul_le_mul hratio hy2_t (abs_nonneg _) (by norm_num)
    exact (mul_le_mul hcoef (hI2 t₀ ht0_mem) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [concreteHillGreenFun_apply]; dsimp only
  change |(25 / 256 : ℝ) * (concreteHillSol2 t * I₁ - concreteHillSol1 t * I₂ t +
    (concreteHillSol1 t₀ / concreteHillSol2 t₀) * concreteHillSol2 t * I₂ t₀)| ≤ 100 * ‖f‖
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 256)]
  have htri1 := abs_add_le (concreteHillSol2 t * I₁ - concreteHillSol1 t * I₂ t)
    ((concreteHillSol1 t₀ / concreteHillSol2 t₀) * concreteHillSol2 t * I₂ t₀)
  have htri2 := abs_sub (concreteHillSol2 t * I₁) (concreteHillSol1 t * I₂ t)
  have hfn : 0 ≤ ‖f‖ := norm_nonneg f; linarith

private lemma abs_concreteHillGreenFun_add_int (f : SymmetricHalfPeriodScalar concreteOmega)
    (m : ℤ) (s : ℝ) :
    |concreteHillGreenFun f (s + (m : ℝ) * (Real.pi / concreteOmega))| =
      |concreteHillGreenFun f s| := by
  set τ : ℝ := Real.pi / concreteOmega
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show s + (((k : ℤ) + 1 : ℤ) : ℝ) * τ = (s + ((k : ℤ) : ℝ) * τ) + τ by push_cast; ring,
      concreteHillGreenFun_antiperiod, abs_neg, ih]
  | pred k ih =>
    have h2 := concreteHillGreenFun_antiperiod f (s + ((-k - 1 : ℤ) : ℝ) * τ)
    rw [show (s + ((-k - 1 : ℤ) : ℝ) * τ) + τ = s + ((-k : ℤ) : ℝ) * τ by
      push_cast; ring] at h2
    have h3 : |concreteHillGreenFun f (s + ((-k : ℤ) : ℝ) * τ)| =
        |-concreteHillGreenFun f (s + ((-k - 1 : ℤ) : ℝ) * τ)| := congrArg abs h2
    rw [abs_neg, ih] at h3; exact h3.symm

lemma concreteHillGreenFun_abs_le (f : SymmetricHalfPeriodScalar concreteOmega) (t : ℝ) :
    |concreteHillGreenFun f t| ≤ 100 * ‖f‖ := by
  set τ : ℝ := Real.pi / concreteOmega
  have hτ_pos : 0 < τ := div_pos Real.pi_pos (by linarith [concreteOmega_gt_one])
  let m : ℤ := ⌊t / τ⌋; let s : ℝ := t - (m : ℝ) * τ
  have hs_lo : 0 ≤ s := by
    have := (le_div_iff₀ hτ_pos).mp (Int.floor_le (t / τ)); dsimp [s]; linarith
  have hs_hi : s ≤ τ := by
    have := (div_lt_iff₀ hτ_pos).mp (Int.lt_floor_add_one (t / τ)); dsimp [s]; linarith
  rw [show t = s + (m : ℝ) * τ by dsimp [s]; ring, abs_concreteHillGreenFun_add_int]
  exact concreteHillGreenFun_abs_le_on_Icc f ⟨hs_lo, hs_hi⟩

lemma exists_concreteHillGreenFun_bound :
    ∃ C_0 > 0, ∀ (f : SymmetricHalfPeriodScalar concreteOmega) (t : ℝ),
      |concreteHillGreenFun f t| ≤ C_0 * ‖f‖ := ⟨100, by norm_num, concreteHillGreenFun_abs_le⟩

private lemma hill_integral_add {u : ℝ → ℝ} (hu : Continuous u) (a b : ℝ)
    (f g : SymmetricHalfPeriodScalar concreteOmega) :
    (∫ s in a..b, u s * ((f + g : SymmetricHalfPeriodScalar concreteOmega) : ℝ →ᵇ ℝ) s) =
      (∫ s in a..b, u s * (f : ℝ →ᵇ ℝ) s) + (∫ s in a..b, u s * (g : ℝ →ᵇ ℝ) s) := by
  have hadd : ∀ s : ℝ, u s * ((f + g : SymmetricHalfPeriodScalar concreteOmega) : ℝ →ᵇ ℝ) s =
      u s * (f : ℝ →ᵇ ℝ) s + u s * (g : ℝ →ᵇ ℝ) s := fun s => by
    change u s * ((f : ℝ →ᵇ ℝ) s + (g : ℝ →ᵇ ℝ) s) = _; ring
  simp_rw [hadd]
  exact intervalIntegral.integral_add ((hu.mul (f : ℝ →ᵇ ℝ).continuous).intervalIntegrable a b)
    ((hu.mul (g : ℝ →ᵇ ℝ).continuous).intervalIntegrable a b)

private lemma hill_integral_smul (u : ℝ → ℝ) (a b c : ℝ)
    (f : SymmetricHalfPeriodScalar concreteOmega) :
    (∫ s in a..b, u s * ((c • f : SymmetricHalfPeriodScalar concreteOmega) : ℝ →ᵇ ℝ) s) =
      c * (∫ s in a..b, u s * (f : ℝ →ᵇ ℝ) s) := by
  have hsm : ∀ s : ℝ, u s * ((c • f : SymmetricHalfPeriodScalar concreteOmega) : ℝ →ᵇ ℝ) s =
      c * (u s * (f : ℝ →ᵇ ℝ) s) := fun s => by
    change u s * (c * (f : ℝ →ᵇ ℝ) s) = _; ring
  simp_rw [hsm]; exact intervalIntegral.integral_const_mul c _

/-- Explicit bounded linear Hill inverse `G_0` on `SymmetricHalfPeriodScalar concreteOmega`
solving `y'' + concretePotential''(concreteOrbit t) * y = f`. -/
def concreteHillGreen :
    SymmetricHalfPeriodScalar concreteOmega →ₗ[ℝ] SymmetricHalfPeriodScalar concreteOmega where
  toFun f :=
    ⟨{ toFun := concreteHillGreenFun f
       continuous_toFun := (concreteHillGreenFun_contDiff2 f).continuous
       map_bounded' := ⟨2 * (100 * ‖f‖), fun t₁ t₂ => by
         rw [Real.dist_eq]
         calc |concreteHillGreenFun f t₁ - concreteHillGreenFun f t₂|
             ≤ |concreteHillGreenFun f t₁| + |concreteHillGreenFun f t₂| := abs_sub _ _
           _ ≤ 100 * ‖f‖ + 100 * ‖f‖ :=
               add_le_add (concreteHillGreenFun_abs_le f t₁) (concreteHillGreenFun_abs_le f t₂)
           _ = 2 * (100 * ‖f‖) := by ring⟩ },
     mem_symmetricHalfPeriodScalarSubmodule.mpr
       ⟨concreteHillGreenFun_even f, concreteHillGreenFun_antiperiod f⟩⟩
  map_add' f g := by
    ext t
    change concreteHillGreenFun (f + g) t = concreteHillGreenFun f t + concreteHillGreenFun g t
    set t₀ : ℝ := Real.pi / (2 * concreteOmega)
    have hc1 := concreteHillSol1_contDiff2.continuous
    have hc2 := concreteHillSol2_contDiff2.continuous
    rw [concreteHillGreenFun_apply, concreteHillGreenFun_apply, concreteHillGreenFun_apply]
    dsimp only
    rw [hill_integral_add hc1 t₀ t f g, hill_integral_add hc2 0 t f g,
      hill_integral_add hc2 0 t₀ f g]; ring
  map_smul' c f := by
    ext t; change concreteHillGreenFun (c • f) t = c * concreteHillGreenFun f t
    set t₀ : ℝ := Real.pi / (2 * concreteOmega)
    rw [concreteHillGreenFun_apply, concreteHillGreenFun_apply]; dsimp only
    rw [hill_integral_smul concreteHillSol1 t₀ t c f, hill_integral_smul concreteHillSol2 0 t c f,
      hill_integral_smul concreteHillSol2 0 t₀ c f]; ring

@[simp]
lemma concreteHillGreen_apply (f : SymmetricHalfPeriodScalar concreteOmega) (t : ℝ) :
    (concreteHillGreen f : ℝ →ᵇ ℝ) t = concreteHillGreenFun f t := by
  unfold concreteHillGreen; rfl

lemma concreteHillGreen_bound (f : SymmetricHalfPeriodScalar concreteOmega) :
    ‖concreteHillGreen f‖ ≤ 100 * ‖f‖ := by
  change ‖(concreteHillGreen f : ℝ →ᵇ ℝ)‖ ≤ 100 * ‖f‖
  rw [BoundedContinuousFunction.norm_le (mul_nonneg (by norm_num) (norm_nonneg f))]
  intro t; rw [Real.norm_eq_abs, concreteHillGreen_apply]; exact concreteHillGreenFun_abs_le f t

lemma concreteHillGreen_ode (f : SymmetricHalfPeriodScalar concreteOmega) :
    ContDiff ℝ 2 (concreteHillGreen f : ℝ →ᵇ ℝ) ∧
      ∀ t : ℝ, deriv (deriv (concreteHillGreen f : ℝ →ᵇ ℝ)) t +
        deriv (deriv concretePotential) (concreteOrbit t) * (concreteHillGreen f : ℝ →ᵇ ℝ) t =
          (f : ℝ →ᵇ ℝ) t := by
  rw [show ((concreteHillGreen f : ℝ →ᵇ ℝ) : ℝ → ℝ) = concreteHillGreenFun f from
    funext (concreteHillGreen_apply f)]
  exact ⟨concreteHillGreenFun_contDiff2 f, concreteHillGreenFun_ode f⟩

/-! ### 3. Concrete Non-Vacuous Breather Continuation Theorem -/

/-- **Non-vacuous instantiation of weak-coupling breather existence**:
For the explicit `C^3` convex potential `concretePotential` (satisfying Condition **A** with
`1 ≤ V''(x) ≤ 61`), frequency `concreteOmega = 32 / 13 > 1`, exact periodic seed orbit
`concreteOrbit`, and explicit bounded linearized Hill inverse `concreteHillGreen`, there exists
`κ₀ > 0` such that for all `|κ| ≤ κ₀`, the infinite discrete nonlinear Klein-Gordon lattice
admits a nonzero `C^3` classical `(2π / concreteOmega)`-periodic breather in `H^2([0, T]; ℓ^2)`
with zero time average. -/
theorem breather_seed_nonvacuous :
    ∃ κ₀ > 0, ∀ κ : ℝ, |κ| ≤ κ₀ →
      ∃ q : ℤ → ℝ → ℝ,
        (∃ n : ℤ, ∃ t : ℝ, q n t ≠ 0) ∧
        (∀ n : ℤ, ContDiff ℝ 3 (q n)) ∧
        IsClassicalLatticeSolution concretePotential κ q ∧
        IsZeroMeanPeriodicH2State (2 * Real.pi / concreteOmega) q :=
  exists_nontrivial_breather_weak_coupling
    concretePotential_condA concretePotential_contDiff3 concreteOmega_gt_one
    concreteOrbit_contDiff2 concreteOrbit_even concreteOrbit_antiperiod concreteOrbit_ne
    concreteOrbit_ode (by norm_num : (0 : ℝ) < 100) concreteHillGreen
    concreteHillGreen_bound concreteHillGreen_ode

end

end

end Papers.arxiv_2011_09738
