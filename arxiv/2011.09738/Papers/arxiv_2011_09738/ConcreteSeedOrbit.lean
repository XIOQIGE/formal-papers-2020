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

public import Papers.arxiv_2011_09738.Potential
public import Papers.arxiv_2011_09738.AntiIntegrablePaths
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Concrete `C^3` Convex Potential and Exact Periodic Seed Orbit

This module constructs the explicit smooth even on-site potential `concretePotential` satisfying
Condition **A** (`PotentialConditionAWith concretePotential 1 61`), the concrete frequency
`concreteOmega = 32 / 13 > 1`, the monotone time-angle map `concreteTimeMap` and its global
`C^3` inverse `concreteTheta`, and the nonzero time-even half-period anti-symmetric `C^3`
periodic seed orbit `concreteOrbit t = Real.cos (concreteTheta t)` solving the anti-integrable
oscillator ODE `x'' + concretePotential'(x) = 0`.

All declarations live strictly inside `namespace Papers.arxiv_2011_09738`.
-/

namespace Papers.arxiv_2011_09738

open Real Filter Topology
open scoped ContDiff

noncomputable section

public section

/-! ### 1. Concrete `C^3` Glued Even Potential -/

/-- Inner quartic-rational potential `V_0(x)` on `|x| ≤ 1` yielding an explicit action-angle
seed orbit `x_0(t) = cos(θ(t))`. -/
def concreteV0 (x : ℝ) : ℝ :=
  2 * (1 - (1 - x ^ 2) / (1 - (3 / 8 : ℝ) * x ^ 2) ^ 2)

lemma concreteV0_def :
    concreteV0 = fun x : ℝ => 2 * (1 - (1 - x ^ 2) / (1 - (3 / 8 : ℝ) * x ^ 2) ^ 2) := by
  unfold concreteV0; rfl

lemma concreteV0_apply (x : ℝ) :
    concreteV0 x = 2 * (1 - (1 - x ^ 2) / (1 - (3 / 8 : ℝ) * x ^ 2) ^ 2) := by
  unfold concreteV0; rfl

private def concreteV0Deriv (x : ℝ) : ℝ :=
  (x + (3 / 2 : ℝ) * x ^ 3) / (1 - (3 / 8 : ℝ) * x ^ 2) ^ 3

private def concreteV0SecondDeriv (x : ℝ) : ℝ :=
  (1 + (51 / 8 : ℝ) * x ^ 2 + (27 / 16 : ℝ) * x ^ 4) / (1 - (3 / 8 : ℝ) * x ^ 2) ^ 4

private def concreteV0ThirdDeriv (x : ℝ) : ℝ :=
  ((63 / 4 : ℝ) * x + (675 / 32 : ℝ) * x ^ 3 + (81 / 32 : ℝ) * x ^ 5) /
    (1 - (3 / 8 : ℝ) * x ^ 2) ^ 5

private lemma denomV0_pos_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2)) :
    0 < 1 - (3 / 8 : ℝ) * x ^ 2 := by
  have : x ^ 2 < 9 / 4 := by nlinarith [hx.1, hx.2]
  linarith

private lemma denomV0_ne_of_Icc {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    1 - (3 / 8 : ℝ) * y ^ 2 ≠ 0 := by
  have : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  linarith

private lemma mem_Ioo_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    x ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_denomV0 (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - (3 / 8 : ℝ) * y ^ 2) (-(3 / 4 : ℝ) * x) x :=
  ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).const_mul (3 / 8 : ℝ))).congr_deriv
    (by simp; ring)

private lemma hasDerivAt_concreteV0 {x : ℝ} (hx : 1 - (3 / 8 : ℝ) * x ^ 2 ≠ 0) :
    HasDerivAt concreteV0 (concreteV0Deriv x) x := by
  rw [concreteV0_def]
  have hnum : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by simp)
  refine (((hasDerivAt_const x (1 : ℝ)).fun_sub
    (hnum.fun_div ((hasDerivAt_denomV0 x).fun_pow 2) (pow_ne_zero 2 hx))).const_mul 2).congr_deriv
    ?_
  set d : ℝ := 1 - (3 / 8 : ℝ) * x ^ 2
  have hd : d ≠ 0 := hx
  simp only [concreteV0Deriv, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change 2 * (0 - (-2 * x * d ^ 2 - (1 - x ^ 2) * (2 * d * (-(3 / 4) * x))) / (d ^ 2) ^ 2) =
    (x + 3 / 2 * x ^ 3) / d ^ 3
  field_simp [hd]; ring

private lemma hasDerivAt_concreteV0Deriv {x : ℝ} (hx : 1 - (3 / 8 : ℝ) * x ^ 2 ≠ 0) :
    HasDerivAt concreteV0Deriv (concreteV0SecondDeriv x) x := by
  have hnum : HasDerivAt (fun y : ℝ => y + (3 / 2 : ℝ) * y ^ 3) (1 + (9 / 2 : ℝ) * x ^ 2) x :=
    ((hasDerivAt_id x).fun_add ((hasDerivAt_pow 3 x).const_mul (3 / 2 : ℝ))).congr_deriv
      (by simp; ring)
  refine (hnum.fun_div ((hasDerivAt_denomV0 x).fun_pow 3) (pow_ne_zero 3 hx)).congr_deriv ?_
  simp only [concreteV0SecondDeriv, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hx]; ring

private lemma hasDerivAt_concreteV0SecondDeriv {x : ℝ} (hx : 1 - (3 / 8 : ℝ) * x ^ 2 ≠ 0) :
    HasDerivAt concreteV0SecondDeriv (concreteV0ThirdDeriv x) x := by
  have h1 := (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_pow 2 x).const_mul (51 / 8 : ℝ))
  have hnum : HasDerivAt (fun y : ℝ => 1 + (51 / 8 : ℝ) * y ^ 2 + (27 / 16 : ℝ) * y ^ 4)
      ((51 / 4 : ℝ) * x + (27 / 4 : ℝ) * x ^ 3) x :=
    (h1.fun_add ((hasDerivAt_pow 4 x).const_mul (27 / 16 : ℝ))).congr_deriv (by simp; ring)
  refine (hnum.fun_div ((hasDerivAt_denomV0 x).fun_pow 4) (pow_ne_zero 4 hx)).congr_deriv ?_
  simp only [concreteV0ThirdDeriv, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hx]; ring

lemma concreteV0_even (x : ℝ) : concreteV0 (-x) = concreteV0 x := by simp [concreteV0_apply]
@[simp] lemma concreteV0_zero : concreteV0 0 = 0 := by norm_num [concreteV0_apply]
@[simp] lemma concreteV0_one : concreteV0 1 = 2 := by norm_num [concreteV0_apply]

private lemma deriv_concreteV0_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2)) :
    deriv concreteV0 x = concreteV0Deriv x :=
  (hasDerivAt_concreteV0 (denomV0_pos_of_Ioo hx).ne').deriv

private lemma second_deriv_concreteV0_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2)) :
    deriv (deriv concreteV0) x = concreteV0SecondDeriv x := by
  have hev : deriv concreteV0 =ᶠ[𝓝 x] concreteV0Deriv :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy => deriv_concreteV0_of_Ioo hy
  exact ((hasDerivAt_concreteV0Deriv (denomV0_pos_of_Ioo hx).ne').congr_of_eventuallyEq
    hev).deriv

private lemma third_deriv_concreteV0_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2)) :
    deriv (deriv (deriv concreteV0)) x = concreteV0ThirdDeriv x := by
  have hev : deriv (deriv concreteV0) =ᶠ[𝓝 x] concreteV0SecondDeriv :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun y hy => second_deriv_concreteV0_of_Ioo hy
  exact ((hasDerivAt_concreteV0SecondDeriv (denomV0_pos_of_Ioo hx).ne').congr_of_eventuallyEq
    hev).deriv

lemma deriv_concreteV0_eq {x : ℝ} (hx : |x| ≤ 1) :
    deriv concreteV0 x = (x + (3 / 2 : ℝ) * x ^ 3) / (1 - (3 / 8 : ℝ) * x ^ 2) ^ 3 :=
  deriv_concreteV0_of_Ioo (mem_Ioo_of_abs_le_one hx)

lemma deriv_concreteV0_zero : deriv concreteV0 0 = 0 := by
  rw [deriv_concreteV0_eq (by norm_num)]; norm_num

lemma deriv_concreteV0_one : deriv concreteV0 1 = 256 / 25 := by
  rw [deriv_concreteV0_eq (by norm_num)]; norm_num

lemma second_deriv_concreteV0_zero : deriv (deriv concreteV0) 0 = 1 := by
  rw [second_deriv_concreteV0_of_Ioo ⟨by norm_num, by norm_num⟩]; norm_num [concreteV0SecondDeriv]

lemma second_deriv_concreteV0_one : deriv (deriv concreteV0) 1 = 7424 / 125 := by
  rw [second_deriv_concreteV0_of_Ioo ⟨by norm_num, by norm_num⟩]; norm_num [concreteV0SecondDeriv]

lemma third_deriv_concreteV0_one : deriv (deriv (deriv concreteV0)) 1 = 258048 / 625 := by
  rw [third_deriv_concreteV0_of_Ioo ⟨by norm_num, by norm_num⟩]; norm_num [concreteV0ThirdDeriv]

private lemma concreteV0SecondDeriv_bounds {x : ℝ} (hx : |x| ≤ 1) :
    1 ≤ concreteV0SecondDeriv x ∧ concreteV0SecondDeriv x ≤ 60 := by
  simp only [concreteV0SecondDeriv]
  have hx2 : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := ⟨sq_nonneg x, by nlinarith [abs_le.mp hx]⟩
  have hx4 : 0 ≤ x ^ 4 ∧ x ^ 4 ≤ 1 := ⟨by positivity, by nlinarith [hx2.1, hx2.2]⟩
  have hd2 : (25 / 64 : ℝ) ≤ (1 - 3 / 8 * x ^ 2) ^ 2 ∧ (1 - 3 / 8 * x ^ 2) ^ 2 ≤ 1 :=
    ⟨by nlinarith, by nlinarith⟩
  have hd4 : (625 / 4096 : ℝ) ≤ (1 - 3 / 8 * x ^ 2) ^ 4 ∧ (1 - 3 / 8 * x ^ 2) ^ 4 ≤ 1 :=
    ⟨by nlinarith, by nlinarith⟩
  exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
    (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

lemma second_deriv_concreteV0_bounds {x : ℝ} (hx : |x| ≤ 1) :
    1 ≤ deriv (deriv concreteV0) x ∧ deriv (deriv concreteV0) x ≤ 60 := by
  rw [second_deriv_concreteV0_of_Ioo (mem_Ioo_of_abs_le_one hx)]
  exact concreteV0SecondDeriv_bounds hx

/-- Outer `C^3` cap auxiliary profile `ψ(u)` (`u ≥ 0`, parameter `M = 1000`), matching
`ψ(0) = ψ'(0) = ψ''(0) = 0`, `ψ'''(0) = 1`, and `ψ''(u) = u / (1 + 1000 u)^4 ∈ [0, 1 / 1000]`. -/
def concretePsi (u : ℝ) : ℝ :=
  (1 / (6 * 1000 ^ 3)) * (3 / (1 + 1000 * u) - 1 / (1 + 1000 * u) ^ 2 - 2 + 1000 * u)

lemma concretePsi_def : concretePsi = fun u : ℝ =>
    (1 / (6 * 1000 ^ 3)) * (3 / (1 + 1000 * u) - 1 / (1 + 1000 * u) ^ 2 - 2 + 1000 * u) := by
  unfold concretePsi; rfl

lemma concretePsi_apply (u : ℝ) : concretePsi u =
    (1 / (6 * 1000 ^ 3)) * (3 / (1 + 1000 * u) - 1 / (1 + 1000 * u) ^ 2 - 2 + 1000 * u) := by
  unfold concretePsi; rfl

private lemma concretePsi_eq_cube {u : ℝ} (hu : 1 + 1000 * u ≠ 0) :
    concretePsi u = u ^ 3 / (6 * (1 + 1000 * u) ^ 2) := by
  simp only [concretePsi_apply]; field_simp [hu]; ring

private def concretePsiDeriv (u : ℝ) : ℝ :=
  u ^ 2 * (3 + 1000 * u) / (6 * (1 + 1000 * u) ^ 3)

private def concretePsiSecondDeriv (u : ℝ) : ℝ := u / (1 + 1000 * u) ^ 4
private def concretePsiThirdDeriv (u : ℝ) : ℝ := (1 - 3000 * u) / (1 + 1000 * u) ^ 5

private lemma denomPsi_pos_of_Ioi {u : ℝ} (hu : u ∈ Set.Ioi (-1 / 1000 : ℝ)) :
    0 < 1 + 1000 * u := by have h : -1 / 1000 < u := hu; linarith

private lemma hasDerivAt_denomPsi (u : ℝ) : HasDerivAt (fun s : ℝ => 1 + 1000 * s) 1000 u :=
  ((hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id u).const_mul (1000 : ℝ))).congr_deriv
    (by ring)

private lemma hasDerivAt_concretePsi_of_Ioi {u : ℝ} (hu : u ∈ Set.Ioi (-1 / 1000 : ℝ)) :
    HasDerivAt concretePsi (concretePsiDeriv u) u := by
  have hpos := (denomPsi_pos_of_Ioi hu).ne'
  have hden := ((hasDerivAt_denomPsi u).fun_pow 2).const_mul 6
  have hq : HasDerivAt (fun s : ℝ => s ^ 3 / (6 * (1 + 1000 * s) ^ 2)) (concretePsiDeriv u) u := by
    refine ((hasDerivAt_pow 3 u).fun_div hden
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpos))).congr_deriv ?_
    simp only [concretePsiDeriv, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hpos]; ring
  exact hq.congr_of_eventuallyEq <|
    Filter.mem_of_superset (Ioi_mem_nhds hu) fun s hs =>
      concretePsi_eq_cube (denomPsi_pos_of_Ioi hs).ne'

private lemma hasDerivAt_concretePsiDeriv {u : ℝ} (hu : 1 + 1000 * u ≠ 0) :
    HasDerivAt concretePsiDeriv (concretePsiSecondDeriv u) u := by
  have hl : HasDerivAt (fun s : ℝ => 3 + 1000 * s) 1000 u :=
    ((hasDerivAt_const u (3 : ℝ)).fun_add ((hasDerivAt_id u).const_mul (1000 : ℝ))).congr_deriv
      (by ring)
  refine (((hasDerivAt_pow 2 u).fun_mul hl).fun_div
    (((hasDerivAt_denomPsi u).fun_pow 3).const_mul 6)
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu))).congr_deriv ?_
  simp only [concretePsiSecondDeriv, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hu]; ring

private lemma hasDerivAt_concretePsiSecondDeriv {u : ℝ} (hu : 1 + 1000 * u ≠ 0) :
    HasDerivAt concretePsiSecondDeriv (concretePsiThirdDeriv u) u := by
  refine ((hasDerivAt_id u).fun_div ((hasDerivAt_denomPsi u).fun_pow 4)
    (pow_ne_zero 4 hu)).congr_deriv ?_
  simp only [concretePsiThirdDeriv, id_eq, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hu]; ring

lemma second_deriv_concretePsi {u : ℝ} (hu : 0 ≤ u) :
    deriv (deriv concretePsi) u = u / (1 + 1000 * u) ^ 4 := by
  have hu_mem : u ∈ Set.Ioi (-1 / 1000 : ℝ) := by change -1 / 1000 < u; linarith
  have hev : deriv concretePsi =ᶠ[𝓝 u] concretePsiDeriv :=
    Filter.mem_of_superset (Ioi_mem_nhds hu_mem) fun s hs =>
      (hasDerivAt_concretePsi_of_Ioi hs).deriv
  exact ((hasDerivAt_concretePsiDeriv (denomPsi_pos_of_Ioi hu_mem).ne').congr_of_eventuallyEq
    hev).deriv

private lemma concretePsiSecondDeriv_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ concretePsiSecondDeriv u ∧ concretePsiSecondDeriv u ≤ 1 / 1000 := by
  simp only [concretePsiSecondDeriv]
  have hd1 : 1 ≤ 1 + 1000 * u := by linarith
  have hd2 : 1 + 1000 * u ≤ (1 + 1000 * u) ^ 2 := by nlinarith
  have hd4 : 1 + 1000 * u ≤ (1 + 1000 * u) ^ 4 := by nlinarith
  exact ⟨div_nonneg hu (by positivity),
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)⟩

lemma second_deriv_concretePsi_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ deriv (deriv concretePsi) u ∧ deriv (deriv concretePsi) u ≤ 1 / 1000 := by
  rw [second_deriv_concretePsi hu]; exact concretePsiSecondDeriv_bounds hu

/-- Outer `C^3` cap potential `V_1(u)` (`u ≥ 0`), matching `V_0` up to 3rd derivative at
`x = ±1` while keeping `V_1''(u) ∈ [59, 61]` for all `u ≥ 0`. -/
def concreteV1 (u : ℝ) : ℝ :=
  2 + (256 / 25 : ℝ) * u + (1 / 2 : ℝ) * (7424 / 125 : ℝ) * u ^ 2 +
    (258048 / 625 : ℝ) * concretePsi u

lemma concreteV1_def :
    concreteV1 = fun u : ℝ =>
      2 + (256 / 25 : ℝ) * u + (1 / 2 : ℝ) * (7424 / 125 : ℝ) * u ^ 2 +
        (258048 / 625 : ℝ) * concretePsi u := by
  unfold concreteV1; rfl

lemma concreteV1_apply (u : ℝ) :
    concreteV1 u = 2 + (256 / 25 : ℝ) * u + (1 / 2 : ℝ) * (7424 / 125 : ℝ) * u ^ 2 +
      (258048 / 625 : ℝ) * concretePsi u := by
  unfold concreteV1; rfl

private def concreteV1Deriv (u : ℝ) : ℝ :=
  (256 / 25 : ℝ) + (7424 / 125 : ℝ) * u + (258048 / 625 : ℝ) * concretePsiDeriv u

private def concreteV1SecondDeriv (u : ℝ) : ℝ :=
  (7424 / 125 : ℝ) + (258048 / 625 : ℝ) * concretePsiSecondDeriv u

private def concreteV1ThirdDeriv (u : ℝ) : ℝ := (258048 / 625 : ℝ) * concretePsiThirdDeriv u

private lemma hasDerivAt_concreteV1_of_Ioi {u : ℝ} (hu : u ∈ Set.Ioi (-1 / 1000 : ℝ)) :
    HasDerivAt concreteV1 (concreteV1Deriv u) u := by
  rw [concreteV1_def]
  have h1 := (hasDerivAt_const u (2 : ℝ)).fun_add ((hasDerivAt_id u).const_mul (256 / 25 : ℝ))
  have h2 := h1.fun_add ((hasDerivAt_pow 2 u).const_mul ((1 / 2 : ℝ) * (7424 / 125 : ℝ)))
  refine (h2.fun_add ((hasDerivAt_concretePsi_of_Ioi hu).const_mul (258048 / 625 : ℝ))).congr_deriv
    ?_
  simp [concreteV1Deriv]; ring

private lemma hasDerivAt_concreteV1Deriv {u : ℝ} (hu : 1 + 1000 * u ≠ 0) :
    HasDerivAt concreteV1Deriv (concreteV1SecondDeriv u) u := by
  have hp := (hasDerivAt_const u (256 / 25 : ℝ)).fun_add
    ((hasDerivAt_id u).const_mul (7424 / 125 : ℝ))
  refine (hp.fun_add ((hasDerivAt_concretePsiDeriv hu).const_mul (258048 / 625 : ℝ))).congr_deriv
    ?_
  simp [concreteV1SecondDeriv]

private lemma hasDerivAt_concreteV1SecondDeriv {u : ℝ} (hu : 1 + 1000 * u ≠ 0) :
    HasDerivAt concreteV1SecondDeriv (concreteV1ThirdDeriv u) u :=
  ((hasDerivAt_const u (7424 / 125 : ℝ)).fun_add
    ((hasDerivAt_concretePsiSecondDeriv hu).const_mul (258048 / 625 : ℝ))).congr_deriv
    (by simp [concreteV1ThirdDeriv])

@[simp] lemma concreteV1_zero : concreteV1 0 = 2 := by
  norm_num [concreteV1_apply, concretePsi_apply]

private lemma second_deriv_concreteV1_of_Ioi {u : ℝ} (hu : u ∈ Set.Ioi (-1 / 1000 : ℝ)) :
    deriv (deriv concreteV1) u = concreteV1SecondDeriv u := by
  have hev : deriv concreteV1 =ᶠ[𝓝 u] concreteV1Deriv :=
    Filter.mem_of_superset (Ioi_mem_nhds hu) fun s hs => (hasDerivAt_concreteV1_of_Ioi hs).deriv
  exact ((hasDerivAt_concreteV1Deriv (denomPsi_pos_of_Ioi hu).ne').congr_of_eventuallyEq
    hev).deriv

lemma deriv_concreteV1_zero : deriv concreteV1 0 = 256 / 25 := by
  rw [(hasDerivAt_concreteV1_of_Ioi (by norm_num)).deriv]
  norm_num [concreteV1Deriv, concretePsiDeriv]

lemma second_deriv_concreteV1_zero : deriv (deriv concreteV1) 0 = 7424 / 125 := by
  rw [second_deriv_concreteV1_of_Ioi (by norm_num)]
  norm_num [concreteV1SecondDeriv, concretePsiSecondDeriv]

lemma third_deriv_concreteV1_zero : deriv (deriv (deriv concreteV1)) 0 = 258048 / 625 := by
  have hev : deriv (deriv concreteV1) =ᶠ[𝓝 (0 : ℝ)] concreteV1SecondDeriv :=
    Filter.mem_of_superset (Ioi_mem_nhds (by norm_num)) fun s hs =>
      second_deriv_concreteV1_of_Ioi hs
  rw [((hasDerivAt_concreteV1SecondDeriv (by norm_num)).congr_of_eventuallyEq hev).deriv]
  norm_num [concreteV1ThirdDeriv, concretePsiThirdDeriv]

private lemma concreteV1SecondDeriv_bounds {u : ℝ} (hu : 0 ≤ u) :
    59 ≤ concreteV1SecondDeriv u ∧ concreteV1SecondDeriv u ≤ 61 := by
  have hpsi := concretePsiSecondDeriv_bounds hu
  simp only [concreteV1SecondDeriv]; constructor <;> linarith

lemma second_deriv_concreteV1_bounds {u : ℝ} (hu : 0 ≤ u) :
    59 ≤ deriv (deriv concreteV1) u ∧ deriv (deriv concreteV1) u ≤ 61 := by
  rw [second_deriv_concreteV1_of_Ioi (show -1 / 1000 < u by linarith)]
  exact concreteV1SecondDeriv_bounds hu

/-- Concrete `C^3` even potential `V : ℝ → ℝ` gluing `concreteV0` on `|x| ≤ 1` to `concreteV1`
for `|x| > 1` (`1 ≤ V''(x) ≤ 61`). -/
def concretePotential (x : ℝ) : ℝ :=
  if x < -1 then concreteV1 (-x - 1)
  else if x ≤ 1 then concreteV0 x
  else concreteV1 (x - 1)

lemma concretePotential_def :
    concretePotential = fun x : ℝ =>
      if x < -1 then concreteV1 (-x - 1)
      else if x ≤ 1 then concreteV0 x
      else concreteV1 (x - 1) := by
  unfold concretePotential; rfl

lemma concretePotential_eq_V0 {x : ℝ} (hx : |x| ≤ 1) : concretePotential x = concreteV0 x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [concretePotential_def]; dsimp only
  split_ifs <;> linarith

lemma concretePotential_even (x : ℝ) : concretePotential (-x) = concretePotential x := by
  rw [concretePotential_def]; dsimp only
  split_ifs <;> first | linarith | exact concreteV0_even x | (congr 1; ring)

private def piece3 (gNeg gMid gPos : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < -1 then gNeg x else if x ≤ 1 then gMid x else gPos x

private lemma iic_union_icc : (Set.Iic (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1) = Set.Iic 1 := by
  ext y; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
  exact ⟨fun h => h.elim (fun h => by linarith) (fun h => h.2),
    fun h => (le_or_gt y (-1)).elim Or.inl fun hgt => Or.inr ⟨hgt.le, h⟩⟩

private lemma icc_union_ici : (Set.Icc (-1 : ℝ) 1 ∪ Set.Ici (1 : ℝ)) = Set.Ici (-1) := by
  ext y; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
  exact ⟨fun h => h.elim (fun h => h.1) (fun h => by linarith),
    fun h => (le_or_gt y 1).elim (fun hle => Or.inl ⟨h, hle⟩) fun hgt => Or.inr hgt.le⟩

private lemma piece3_eqOn_Iic {gNeg gMid gPos : ℝ → ℝ} (h : gNeg (-1) = gMid (-1)) :
    Set.EqOn (piece3 gNeg gMid gPos) gNeg (Set.Iic (-1)) := fun y hy => by
  rcases eq_or_lt_of_le (show y ≤ -1 from hy) with rfl | hlt
  · simp [piece3, h]
  · simp [piece3, hlt]

private lemma piece3_eqOn_Icc (gNeg gMid gPos : ℝ → ℝ) :
    Set.EqOn (piece3 gNeg gMid gPos) gMid (Set.Icc (-1) 1) := fun y hy => by
  simp [piece3, not_lt.mpr hy.1, hy.2]

private lemma piece3_eqOn_Ici {gNeg gMid gPos : ℝ → ℝ} (h : gMid 1 = gPos 1) :
    Set.EqOn (piece3 gNeg gMid gPos) gPos (Set.Ici 1) := fun y hy => by
  rcases eq_or_lt_of_le (show 1 ≤ y from hy) with rfl | hgt
  · simp only [piece3, h]; norm_num
  · simp [piece3, show ¬ (y < -1) by linarith, not_le.mpr hgt]

private lemma hasDerivAt_piece3 {gNeg gMid gPos gNeg' gMid' gPos' : ℝ → ℝ}
    (hval_neg : gNeg (-1) = gMid (-1)) (hval_pos : gMid 1 = gPos 1)
    (hd_neg : gNeg' (-1) = gMid' (-1)) (hd_pos : gMid' 1 = gPos' 1)
    (hgNeg : ∀ x ≤ (-1 : ℝ), HasDerivAt gNeg (gNeg' x) x)
    (hgMid : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt gMid (gMid' x) x)
    (hgPos : ∀ x ≥ (1 : ℝ), HasDerivAt gPos (gPos' x) x) (x : ℝ) :
    HasDerivAt (piece3 gNeg gMid gPos) (piece3 gNeg' gMid' gPos' x) x := by
  rcases lt_trichotomy x (-1) with hx_lt | rfl | hx_gt
  · have hev : piece3 gNeg gMid gPos =ᶠ[𝓝 x] gNeg :=
      Filter.mem_of_superset (Iio_mem_nhds hx_lt) fun y hy => by simp [piece3, show y < -1 from hy]
    simpa [piece3, hx_lt] using (hgNeg x hx_lt.le).congr_of_eventuallyEq hev
  · have hval : piece3 gNeg gMid gPos (-1) = gMid (-1) := by simp [piece3]
    have hL : HasDerivWithinAt (piece3 gNeg gMid gPos) (gMid' (-1)) (Set.Iic (-1)) (-1) :=
      ((hd_neg ▸ hgNeg (-1) le_rfl).hasDerivWithinAt (s := Set.Iic (-1))).congr
        (piece3_eqOn_Iic hval_neg) (by rw [hval, hval_neg])
    have hR : HasDerivWithinAt (piece3 gNeg gMid gPos) (gMid' (-1)) (Set.Icc (-1) 1) (-1) :=
      (hgMid (-1) ⟨le_rfl, by norm_num⟩).hasDerivWithinAt.congr
        (piece3_eqOn_Icc gNeg gMid gPos) hval
    have hU := hL.union hR
    rw [iic_union_icc] at hU
    simpa [piece3] using hU.hasDerivAt (Iic_mem_nhds (by norm_num))
  · rcases lt_trichotomy x 1 with hx_mid | rfl | hx_hi
    · have hev : piece3 gNeg gMid gPos =ᶠ[𝓝 x] gMid :=
        Filter.mem_of_superset (Ioo_mem_nhds hx_gt hx_mid) fun y hy => by
          simp [piece3, not_lt.mpr hy.1.le, hy.2.le]
      simpa [piece3, not_lt.mpr hx_gt.le, hx_mid.le] using
        (hgMid x ⟨hx_gt.le, hx_mid.le⟩).congr_of_eventuallyEq hev
    · have hval : piece3 gNeg gMid gPos 1 = gMid 1 := by simp only [piece3]; norm_num
      have hval' : piece3 gNeg' gMid' gPos' 1 = gMid' 1 := by simp only [piece3]; norm_num
      have hL : HasDerivWithinAt (piece3 gNeg gMid gPos) (gMid' 1) (Set.Icc (-1) 1) 1 :=
        (hgMid 1 ⟨by norm_num, le_rfl⟩).hasDerivWithinAt.congr
          (piece3_eqOn_Icc gNeg gMid gPos) hval
      have hR : HasDerivWithinAt (piece3 gNeg gMid gPos) (gMid' 1) (Set.Ici 1) 1 :=
        ((hd_pos ▸ hgPos 1 le_rfl).hasDerivWithinAt (s := Set.Ici 1)).congr
          (piece3_eqOn_Ici hval_pos) (by rw [hval, hval_pos])
      have hU := hL.union hR
      rw [icc_union_ici] at hU; rw [hval']
      exact hU.hasDerivAt (Ici_mem_nhds (by norm_num))
    · have hev : piece3 gNeg gMid gPos =ᶠ[𝓝 x] gPos :=
        Filter.mem_of_superset (Ioi_mem_nhds hx_hi) fun y hy => by
          have hy' : 1 < y := hy
          simp [piece3, show ¬ (y < -1) by linarith, show ¬ (y ≤ 1) by linarith]
      simpa [piece3, show ¬ (x < -1) by linarith, show ¬ (x ≤ 1) by linarith] using
        (hgPos x hx_hi.le).congr_of_eventuallyEq hev

private lemma continuous_piece3 {gNeg gMid gPos : ℝ → ℝ}
    (hval_neg : gNeg (-1) = gMid (-1)) (hval_pos : gMid 1 = gPos 1)
    (hcNeg : ContinuousOn gNeg (Set.Iic (-1))) (hcMid : ContinuousOn gMid (Set.Icc (-1) 1))
    (hcPos : ContinuousOn gPos (Set.Ici 1)) : Continuous (piece3 gNeg gMid gPos) := by
  have hu : (Set.Iic (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1) ∪ Set.Ici 1 = Set.univ := by
    rw [iic_union_icc]; ext y; simp
  rw [← continuousOn_univ, ← hu]
  exact ((hcNeg.congr (piece3_eqOn_Iic hval_neg)).union_of_isClosed
    (hcMid.congr (piece3_eqOn_Icc gNeg gMid gPos)) isClosed_Iic isClosed_Icc).union_of_isClosed
    (hcPos.congr (piece3_eqOn_Ici hval_pos)) (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private def concretePotDeriv : ℝ → ℝ :=
  piece3 (fun x => -concreteV1Deriv (-x - 1)) concreteV0Deriv (fun x => concreteV1Deriv (x - 1))

private def concretePotSecondDeriv : ℝ → ℝ :=
  piece3 (fun x => concreteV1SecondDeriv (-x - 1)) concreteV0SecondDeriv
    (fun x => concreteV1SecondDeriv (x - 1))

private def concretePotThirdDeriv : ℝ → ℝ :=
  piece3 (fun x => -concreteV1ThirdDeriv (-x - 1)) concreteV0ThirdDeriv
    (fun x => concreteV1ThirdDeriv (x - 1))

private lemma hasDerivAt_neg_sub_one (x : ℝ) : HasDerivAt (fun y : ℝ => -y - 1) (-1) x :=
  ((hasDerivAt_neg x).fun_sub (hasDerivAt_const x (1 : ℝ))).congr_deriv (by ring)

private lemma hasDerivAt_sub_one (x : ℝ) : HasDerivAt (fun y : ℝ => y - 1) 1 x :=
  ((hasDerivAt_id x).fun_sub (hasDerivAt_const x (1 : ℝ))).congr_deriv (by ring)

private lemma hasDerivAt_concretePotential (x : ℝ) :
    HasDerivAt concretePotential (concretePotDeriv x) x := by
  have heq : concretePotential =
      piece3 (fun y => concreteV1 (-y - 1)) concreteV0 (fun y => concreteV1 (y - 1)) := by
    funext y; simp only [concretePotential_def, piece3]
  rw [heq]; dsimp only [concretePotDeriv]
  exact hasDerivAt_piece3 (gNeg' := fun y => -concreteV1Deriv (-y - 1))
    (gPos' := fun y => concreteV1Deriv (y - 1))
    (by norm_num [concreteV1_zero, concreteV0_apply])
    (by norm_num [concreteV1_zero, concreteV0_apply])
    (by norm_num [concreteV1Deriv, concretePsiDeriv, concreteV0Deriv])
    (by norm_num [concreteV1Deriv, concretePsiDeriv, concreteV0Deriv])
    (fun y hy => ((hasDerivAt_concreteV1_of_Ioi (show -1 / 1000 < -y - 1 by linarith)).comp y
      (hasDerivAt_neg_sub_one y)).congr_deriv (by ring))
    (fun y hy => hasDerivAt_concreteV0 (denomV0_ne_of_Icc hy))
    (fun y hy => ((hasDerivAt_concreteV1_of_Ioi (show -1 / 1000 < y - 1 by linarith)).comp y
      (hasDerivAt_sub_one y)).congr_deriv (by ring)) x

private lemma hasDerivAt_concretePotDeriv (x : ℝ) :
    HasDerivAt concretePotDeriv (concretePotSecondDeriv x) x := by
  dsimp only [concretePotDeriv, concretePotSecondDeriv]
  exact hasDerivAt_piece3
    (by norm_num [concreteV1Deriv, concretePsiDeriv, concreteV0Deriv])
    (by norm_num [concreteV1Deriv, concretePsiDeriv, concreteV0Deriv])
    (by norm_num [concreteV1SecondDeriv, concretePsiSecondDeriv, concreteV0SecondDeriv])
    (by norm_num [concreteV1SecondDeriv, concretePsiSecondDeriv, concreteV0SecondDeriv])
    (fun y hy => (((hasDerivAt_concreteV1Deriv (by linarith)).comp y
      (hasDerivAt_neg_sub_one y)).fun_neg).congr_deriv (by ring))
    (fun y hy => hasDerivAt_concreteV0Deriv (denomV0_ne_of_Icc hy))
    (fun y hy => ((hasDerivAt_concreteV1Deriv (by linarith)).comp y
      (hasDerivAt_sub_one y)).congr_deriv (by ring)) x

private lemma hasDerivAt_concretePotSecondDeriv (x : ℝ) :
    HasDerivAt concretePotSecondDeriv (concretePotThirdDeriv x) x := by
  dsimp only [concretePotSecondDeriv, concretePotThirdDeriv]
  exact hasDerivAt_piece3
    (by norm_num [concreteV1SecondDeriv, concretePsiSecondDeriv, concreteV0SecondDeriv])
    (by norm_num [concreteV1SecondDeriv, concretePsiSecondDeriv, concreteV0SecondDeriv])
    (by norm_num [concreteV1ThirdDeriv, concretePsiThirdDeriv, concreteV0ThirdDeriv])
    (by norm_num [concreteV1ThirdDeriv, concretePsiThirdDeriv, concreteV0ThirdDeriv])
    (fun y hy => ((hasDerivAt_concreteV1SecondDeriv (by linarith)).comp y
      (hasDerivAt_neg_sub_one y)).congr_deriv (by ring))
    (fun y hy => hasDerivAt_concreteV0SecondDeriv (denomV0_ne_of_Icc hy))
    (fun y hy => ((hasDerivAt_concreteV1SecondDeriv (by linarith)).comp y
      (hasDerivAt_sub_one y)).congr_deriv (by ring)) x

private lemma continuous_concretePotThirdDeriv : Continuous concretePotThirdDeriv := by
  dsimp only [concretePotThirdDeriv]
  refine continuous_piece3
    (by norm_num [concreteV1ThirdDeriv, concretePsiThirdDeriv, concreteV0ThirdDeriv])
    (by norm_num [concreteV1ThirdDeriv, concretePsiThirdDeriv, concreteV0ThirdDeriv]) ?_ ?_ ?_
  · simp only [concreteV1ThirdDeriv, concretePsiThirdDeriv]
    exact ContinuousOn.neg (ContinuousOn.mul continuousOn_const
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy =>
        pow_ne_zero 5 (by linarith [show y ≤ -1 from hy])))
  · unfold concreteV0ThirdDeriv
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy =>
      pow_ne_zero 5 (denomV0_ne_of_Icc hy)
  · simp only [concreteV1ThirdDeriv, concretePsiThirdDeriv]
    exact ContinuousOn.mul continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun y hy => pow_ne_zero 5 (by linarith [show 1 ≤ y from hy]))

theorem concretePotential_contDiff3 : ContDiff ℝ 3 concretePotential := by
  have hd0 : deriv concretePotential = concretePotDeriv :=
    funext fun x => (hasDerivAt_concretePotential x).deriv
  have hd1 : deriv concretePotDeriv = concretePotSecondDeriv :=
    funext fun x => (hasDerivAt_concretePotDeriv x).deriv
  have hd2 : deriv concretePotSecondDeriv = concretePotThirdDeriv :=
    funext fun x => (hasDerivAt_concretePotSecondDeriv x).deriv
  have hc2 : ContDiff ℝ 1 concretePotSecondDeriv := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hasDerivAt_concretePotSecondDeriv x).differentiableAt,
      hd2 ▸ continuous_concretePotThirdDeriv⟩
  have hc1 : ContDiff ℝ 2 concretePotDeriv := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x => (hasDerivAt_concretePotDeriv x).differentiableAt,
      fun h => by simp at h, hd1 ▸ hc2⟩
  rw [show (3 : ℕ∞ω) = 2 + 1 by rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x => (hasDerivAt_concretePotential x).differentiableAt,
    fun h => by simp at h, hd0 ▸ hc1⟩

lemma concretePotential_deriv_eq_V0 {x : ℝ} (hx : |x| ≤ 1) :
    deriv concretePotential x = deriv concreteV0 x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [(hasDerivAt_concretePotential x).deriv, deriv_concreteV0_eq hx]
  simp only [concretePotDeriv, piece3, not_lt.mpr h1, h2, ↓reduceIte, concreteV0Deriv]

lemma concretePotential_condA : PotentialConditionAWith concretePotential 1 61 := by
  have hd0 : deriv concretePotential = concretePotDeriv :=
    funext fun y => (hasDerivAt_concretePotential y).deriv
  rw [potentialConditionAWith_iff]
  refine ⟨by norm_num, by norm_num, concretePotential_even, ?_,
    concretePotential_contDiff3.of_le (by norm_num), ?_, ?_, ?_, ?_⟩
  · intro x
    have hV1_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ concreteV1 u := fun u hu => by
      rw [concreteV1_apply, concretePsi_eq_cube (by linarith)]; positivity
    rw [concretePotential_def]; dsimp only
    split_ifs with hlt hle
    · exact hV1_nn _ (by linarith)
    · have hd : (1 - (3 / 8 : ℝ) * x ^ 2) ^ 2 ≠ 0 := by nlinarith [not_lt.mp hlt, hle]
      rw [show concreteV0 x = ((1 / 2 : ℝ) * x ^ 2 + (9 / 32 : ℝ) * x ^ 4) /
          (1 - (3 / 8 : ℝ) * x ^ 2) ^ 2 by rw [concreteV0_apply, one_sub_div hd]; ring]
      positivity
    · exact hV1_nn _ (by linarith)
  · intro x
    rw [hd0, (hasDerivAt_concretePotDeriv x).deriv]
    simp only [concretePotSecondDeriv, piece3]
    split_ifs with hlt hle
    · have hb := concreteV1SecondDeriv_bounds (by linarith : 0 ≤ -x - 1); exact ⟨by linarith, hb.2⟩
    · have hb := concreteV0SecondDeriv_bounds (abs_le.mpr ⟨not_lt.mp hlt, hle⟩)
      exact ⟨hb.1, by linarith⟩
    · have hb := concreteV1SecondDeriv_bounds (by linarith : 0 ≤ x - 1); exact ⟨by linarith, hb.2⟩
  · rw [concretePotential_eq_V0 (by norm_num), concreteV0_zero]
  · rw [concretePotential_deriv_eq_V0 (by norm_num), deriv_concreteV0_zero]
  · rw [hd0, (hasDerivAt_concretePotDeriv 0).deriv]
    norm_num [concretePotSecondDeriv, piece3, concreteV0SecondDeriv]

/-! ### 2. Concrete Frequency, Time-Angle Map, and Global `C^3` Inverse -/

/-- Concrete resonant-avoiding breather frequency `Ω = 32 / 13 > 1`. -/
def concreteOmega : ℝ := 32 / 13

lemma concreteOmega_def : concreteOmega = (32 / 13 : ℝ) := by unfold concreteOmega; rfl
lemma concreteOmega_gt_one : 1 < concreteOmega := by rw [concreteOmega_def]; norm_num

/-- Concrete angular-speed reciprocal `P(x) = 1 / 2 - (3 / 16) * x ^ 2`. -/
def concreteP (x : ℝ) : ℝ := 1 / 2 - (3 / 16 : ℝ) * x ^ 2

lemma concreteP_def : concreteP = fun x : ℝ => 1 / 2 - (3 / 16 : ℝ) * x ^ 2 := by
  unfold concreteP; rfl

lemma concreteP_apply (x : ℝ) : concreteP x = 1 / 2 - (3 / 16 : ℝ) * x ^ 2 := by
  unfold concreteP; rfl

lemma concreteP_cos_bounds (θ : ℝ) :
    5 / 16 ≤ concreteP (Real.cos θ) ∧ concreteP (Real.cos θ) ≤ 1 / 2 := by
  have h1 := sq_nonneg (Real.cos θ); have h2 := Real.cos_sq_le_one θ
  simp only [concreteP_apply]; exact ⟨by linarith, by linarith⟩

/-- Monotone time-angle map `t(θ) = (13 / 32) * θ - (3 / 64) * sin(2 * θ)`. -/
def concreteTimeMap (θ : ℝ) : ℝ := (13 / 32 : ℝ) * θ - (3 / 64 : ℝ) * Real.sin (2 * θ)

lemma concreteTimeMap_def :
    concreteTimeMap = fun θ : ℝ => (13 / 32 : ℝ) * θ - (3 / 64 : ℝ) * Real.sin (2 * θ) := by
  unfold concreteTimeMap; rfl

lemma concreteTimeMap_apply (θ : ℝ) :
    concreteTimeMap θ = (13 / 32 : ℝ) * θ - (3 / 64 : ℝ) * Real.sin (2 * θ) := by
  unfold concreteTimeMap; rfl

lemma hasDerivAt_concreteTimeMap (θ : ℝ) :
    HasDerivAt concreteTimeMap (concreteP (Real.cos θ)) θ := by
  rw [concreteTimeMap_def]
  have hs : HasDerivAt (fun s : ℝ => 2 * s) 2 θ :=
    ((hasDerivAt_id θ).const_mul (2 : ℝ)).congr_deriv (by ring)
  refine (((hasDerivAt_id θ).const_mul (13 / 32 : ℝ)).fun_sub
    (((Real.hasDerivAt_sin (2 * θ)).comp θ hs).const_mul (3 / 64 : ℝ))).congr_deriv ?_
  simp only [concreteP_apply, Real.cos_two_mul]; ring

lemma strictMono_concreteTimeMap : StrictMono concreteTimeMap :=
  strictMono_of_deriv_pos fun θ => by
    rw [(hasDerivAt_concreteTimeMap θ).deriv]; linarith [(concreteP_cos_bounds θ).1]

lemma surjective_concreteTimeMap : Function.Surjective concreteTimeMap := fun t => by
  let M : ℝ := (32 / 13 : ℝ) * (|t| + 1)
  have hM : 0 ≤ M := by positivity
  have hlo : concreteTimeMap (-M) ≤ t := by
    have := Real.neg_one_le_sin (2 * (-M)); have := neg_abs_le t
    simp only [concreteTimeMap_apply, M]; linarith
  have hhi : t ≤ concreteTimeMap M := by
    have := Real.sin_le_one (2 * M); have := le_abs_self t
    simp only [concreteTimeMap_apply, M]; linarith
  have hc : ContinuousOn concreteTimeMap (Set.Icc (-M) M) :=
    (by rw [concreteTimeMap_def]; fun_prop : Continuous concreteTimeMap).continuousOn
  exact let ⟨θ, _, hθ⟩ := intermediate_value_Icc (by linarith) hc ⟨hlo, hhi⟩; ⟨θ, hθ⟩

lemma concreteTimeMap_neg (θ : ℝ) : concreteTimeMap (-θ) = -concreteTimeMap θ := by
  simp only [concreteTimeMap_apply, mul_neg, Real.sin_neg]; ring

lemma concreteTimeMap_add_pi (θ : ℝ) :
    concreteTimeMap (θ + Real.pi) = concreteTimeMap θ + Real.pi / concreteOmega := by
  have hsin : Real.sin (2 * (θ + Real.pi)) = Real.sin (2 * θ) := by
    rw [show 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi by ring]; exact Real.sin_add_two_pi (2 * θ)
  simp only [concreteTimeMap_apply, concreteOmega_def, hsin]; ring

lemma concreteTimeMap_pi_div_two :
    concreteTimeMap (Real.pi / 2) = Real.pi / (2 * concreteOmega) := by
  simp [concreteTimeMap_apply, concreteOmega_def, show 2 * (Real.pi / 2) = Real.pi by ring]
  ring

/-- Global inverse angle `θ(t)` of `concreteTimeMap`. -/
def concreteTheta : ℝ → ℝ := Function.surjInv surjective_concreteTimeMap

@[simp] lemma concreteTimeMap_concreteTheta (t : ℝ) :
    concreteTimeMap (concreteTheta t) = t := Function.surjInv_eq surjective_concreteTimeMap t
@[simp] lemma concreteTheta_concreteTimeMap (θ : ℝ) :
    concreteTheta (concreteTimeMap θ) = θ :=
  strictMono_concreteTimeMap.injective (concreteTimeMap_concreteTheta (concreteTimeMap θ))
@[simp] lemma concreteTheta_zero : concreteTheta 0 = 0 := by
  have h0 : concreteTimeMap 0 = 0 := by simp [concreteTimeMap_apply]
  simpa [h0] using concreteTheta_concreteTimeMap 0
lemma concreteTheta_pi_div_two :
    concreteTheta (Real.pi / (2 * concreteOmega)) = Real.pi / 2 := by
  rw [← concreteTimeMap_pi_div_two, concreteTheta_concreteTimeMap]
lemma concreteTheta_neg (t : ℝ) : concreteTheta (-t) = -concreteTheta t := by
  apply strictMono_concreteTimeMap.injective
  rw [concreteTimeMap_concreteTheta, concreteTimeMap_neg, concreteTimeMap_concreteTheta]
lemma concreteTheta_add_half_period (t : ℝ) :
    concreteTheta (t + Real.pi / concreteOmega) = concreteTheta t + Real.pi := by
  apply strictMono_concreteTimeMap.injective
  rw [concreteTimeMap_concreteTheta, concreteTimeMap_add_pi, concreteTimeMap_concreteTheta]

private lemma strictMono_concreteTheta : StrictMono concreteTheta := fun t₁ t₂ ht => by
  by_contra hle
  have hm := strictMono_concreteTimeMap.monotone (not_lt.mp hle)
  rw [concreteTimeMap_concreteTheta, concreteTimeMap_concreteTheta] at hm; linarith

lemma continuous_concreteTheta : Continuous concreteTheta := by
  rw [Metric.continuous_iff]; intro t ε hε
  set θ := concreteTheta t
  have hlt1 : concreteTimeMap (θ - ε) < t := by
    rw [← concreteTimeMap_concreteTheta t]; exact strictMono_concreteTimeMap (by linarith)
  have hlt2 : t < concreteTimeMap (θ + ε) := by
    rw [← concreteTimeMap_concreteTheta t]; exact strictMono_concreteTimeMap (by linarith)
  refine ⟨min (t - concreteTimeMap (θ - ε)) (concreteTimeMap (θ + ε) - t),
    lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have h1 := abs_lt.mp (lt_of_lt_of_le hs (min_le_left _ _))
  have h2 := abs_lt.mp (lt_of_lt_of_le hs (min_le_right _ _))
  have hθ1 := strictMono_concreteTheta (by linarith : concreteTimeMap (θ - ε) < s)
  have hθ2 := strictMono_concreteTheta (by linarith : s < concreteTimeMap (θ + ε))
  rw [concreteTheta_concreteTimeMap] at hθ1 hθ2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma hasDerivAt_concreteTheta (t : ℝ) :
    HasDerivAt concreteTheta (1 / concreteP (Real.cos (concreteTheta t))) t := by
  have hne : concreteP (Real.cos (concreteTheta t)) ≠ 0 := by
    linarith [(concreteP_cos_bounds (concreteTheta t)).1]
  simpa [one_div] using HasDerivAt.of_local_left_inverse
    continuous_concreteTheta.continuousAt (hasDerivAt_concreteTimeMap (concreteTheta t)) hne
    (Filter.Eventually.of_forall concreteTimeMap_concreteTheta)

private lemma concreteTheta_contDiff_nat : ∀ n : ℕ, ContDiff ℝ n concreteTheta
  | 0 => contDiff_zero.mpr continuous_concreteTheta
  | n + 1 => by
    have ih := concreteTheta_contDiff_nat n
    have hg : ContDiff ℝ (n : ℕ∞ω) (fun θ : ℝ => 1 / concreteP (Real.cos θ)) := by
      simp only [concreteP_def]
      refine contDiff_const.div
        (contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.pow 2))) fun θ => ?_
      have h := (concreteP_cos_bounds θ).1; simp only [concreteP_apply] at h; linarith
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    exact ⟨fun t => (hasDerivAt_concreteTheta t).differentiableAt, fun h => by simp at h,
      (show deriv concreteTheta = fun t => 1 / concreteP (Real.cos (concreteTheta t)) from
        funext fun t => (hasDerivAt_concreteTheta t).deriv) ▸ hg.comp ih⟩

theorem concreteTheta_contDiff3 : ContDiff ℝ 3 concreteTheta := concreteTheta_contDiff_nat 3

/-! ### 3. Exact `C^3` Periodic Seed Orbit -/

/-- Exact anti-integrable periodic seed orbit `x_0(t) = cos(θ(t))`. -/
def concreteOrbit (t : ℝ) : ℝ := Real.cos (concreteTheta t)

lemma concreteOrbit_def : concreteOrbit = fun t : ℝ => Real.cos (concreteTheta t) := by
  unfold concreteOrbit; rfl
lemma concreteOrbit_apply (t : ℝ) : concreteOrbit t = Real.cos (concreteTheta t) := by
  unfold concreteOrbit; rfl

theorem concreteOrbit_contDiff3 : ContDiff ℝ 3 concreteOrbit := by
  rw [concreteOrbit_def]; exact Real.contDiff_cos.comp concreteTheta_contDiff3
theorem concreteOrbit_contDiff2 : ContDiff ℝ 2 concreteOrbit :=
  concreteOrbit_contDiff3.of_le (by norm_num)

lemma concreteOrbit_even (t : ℝ) : concreteOrbit (-t) = concreteOrbit t := by
  simp only [concreteOrbit_apply, concreteTheta_neg, Real.cos_neg]
lemma concreteOrbit_antiperiod (t : ℝ) :
    concreteOrbit (t + Real.pi / concreteOmega) = -concreteOrbit t := by
  simp only [concreteOrbit_apply, concreteTheta_add_half_period, Real.cos_add_pi]
@[simp] lemma concreteOrbit_zero : concreteOrbit 0 = 1 := by
  simp only [concreteOrbit_apply, concreteTheta_zero, Real.cos_zero]
lemma concreteOrbit_abs_le_one (t : ℝ) : |concreteOrbit t| ≤ 1 := Real.abs_cos_le_one _
lemma concreteOrbit_ne : ∃ t : ℝ, concreteOrbit t ≠ 0 := ⟨0, by simp [concreteOrbit_zero]⟩

lemma deriv_concreteOrbit (t : ℝ) :
    deriv concreteOrbit t = -Real.sin (concreteTheta t) / concreteP (concreteOrbit t) := by
  have hd : HasDerivAt concreteOrbit
      (-Real.sin (concreteTheta t) * (1 / concreteP (Real.cos (concreteTheta t)))) t := by
    simpa [concreteOrbit_def, Function.comp_def] using
      (Real.hasDerivAt_cos (concreteTheta t)).comp t (hasDerivAt_concreteTheta t)
  rw [hd.deriv, concreteOrbit_apply]; ring

lemma second_deriv_concreteOrbit (t : ℝ) :
    deriv (deriv concreteOrbit) t =
      -((concreteOrbit t + (3 / 2 : ℝ) * (concreteOrbit t) ^ 3) /
        (1 - (3 / 8 : ℝ) * (concreteOrbit t) ^ 2) ^ 3) := by
  have hfn : deriv concreteOrbit =
      fun s => -Real.sin (concreteTheta s) / concreteP (Real.cos (concreteTheta s)) :=
    funext fun s => by rw [deriv_concreteOrbit, concreteOrbit_apply]
  set θ := concreteTheta t
  have hP_pos : 0 < concreteP (Real.cos θ) := by linarith [(concreteP_cos_bounds θ).1]
  have hP_deriv : HasDerivAt (fun α : ℝ => concreteP (Real.cos α))
      ((3 / 8 : ℝ) * Real.cos θ * Real.sin θ) θ := by
    rw [concreteP_def]
    refine ((hasDerivAt_const θ (1 / 2 : ℝ)).fun_sub
      (((Real.hasDerivAt_cos θ).fun_pow 2).const_mul (3 / 16 : ℝ))).congr_deriv ?_
    simp; ring
  have hf := ((Real.hasDerivAt_sin θ).fun_neg.fun_div hP_deriv hP_pos.ne').comp t
    (hasDerivAt_concreteTheta t)
  have hderiv_eq : deriv (fun s => -Real.sin (concreteTheta s) /
      concreteP (Real.cos (concreteTheta s))) t =
      ((-Real.cos θ * concreteP (Real.cos θ) -
        -Real.sin θ * (3 / 8 * Real.cos θ * Real.sin θ)) /
        concreteP (Real.cos θ) ^ 2) * (1 / concreteP (Real.cos θ)) := by
    simpa [Function.comp_def] using hf.deriv
  rw [hfn, hderiv_eq, concreteOrbit_apply, show concreteTheta t = θ from rfl]
  set d : ℝ := 1 - (3 / 8 : ℝ) * Real.cos θ ^ 2
  have hd : d ≠ 0 := by have := Real.cos_sq_le_one θ; dsimp only [d]; linarith
  rw [show concreteP (Real.cos θ) = d / 2 by simp only [concreteP_apply, d]; ring]
  field_simp [hd]; rw [Real.sin_sq]; ring

theorem concreteOrbit_ode (t : ℝ) :
    deriv (deriv concreteOrbit) t + deriv concretePotential (concreteOrbit t) = 0 := by
  rw [second_deriv_concreteOrbit t, concretePotential_deriv_eq_V0 (concreteOrbit_abs_le_one t),
    deriv_concreteV0_eq (concreteOrbit_abs_le_one t)]
  ring

end

end

end Papers.arxiv_2011_09738
