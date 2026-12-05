module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Application of adapted-bubbles
   to the Helmholtz equation with large wave numbers in 2d", arXiv:2011.11021,
   https://arxiv.org/abs/2011.11021, DOI: https://doi.org/10.4208/nmtma.OA-2022-0083. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# 1D Helmholtz Operators, Meshes, and Residual-Free Bubble Static Condensation

This module formalizes the one-dimensional Helmholtz differential operator, element and
unit-interval bilinear forms, strict 1D meshes, piecewise-affine finite element spaces,
element-supported bubble spaces, direct-sum uniqueness, gradient orthogonality, and static
condensation under standard Lean axioms.

## Main declarations

* `helmholtzOp1D`, `helmholtzElemForm1D`, `helmholtzBilin1D`, `l2InnerElem1D`, `l2Inner1D`:
  the 1D Helmholtz differential operator $\mathcal{L}u = -u'' - c^2 u$, element and unit-interval
  bilinear forms, and $L^2$ inner products, together with integration by parts
  `helmholtzElemForm1D_eq_l2InnerElem1D_of_zero_bc`, weak variational identity
  `helmholtzBilin1D_eq_l2Inner1D_of_bvp`, and exact homogeneous Dirichlet solution
  `exactDirichletHom1D`.
* `Mesh1D`, `uniformMesh1D`, `IsPiecewiseAffine1D`, `IsMeshBubble1D`, `nodalInterp1D`:
  arbitrary-size strict 1D meshes on $[0, 1]$, piecewise-affine finite element functions $V_L$,
  element-supported bubble functions $V_B$, direct-sum uniqueness
  `eq_zero_on_of_isPiecewiseAffine1D_of_isMeshBubble1D`, canonical decomposition, element gradient
  orthogonality, and static condensation.
* `localShape1D`, `localShape1D_elem_integrals`: local affine nodal basis functions $\psi_0$,
  $\psi_1$ on $[a, b]$ and their element stiffness and mass integrals.

## Source correspondence

* Section 2 (Eqs. (1)–(4)):
  1D Helmholtz Dirichlet problem, variational formulation, $V_h = V_L \oplus V_B$ decomposition,
  residual-free bubble BVP, and static condensation.
-/

public section

namespace Papers.arxiv_2011_11021

/-! ### 1D Helmholtz differential operator and variational forms -/

/-- The 1D Helmholtz differential operator $\mathcal{L}u(x) = -u''(x) - c^2 u(x)$ with constant
wave number $c$. -/
noncomputable def helmholtzOp1D (c : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -iteratedDeriv 2 u x - c ^ 2 * u x

theorem helmholtzOp1D_def (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    helmholtzOp1D c u x = -iteratedDeriv 2 u x - c ^ 2 * u x := by
  rfl

@[simp, grind =]
theorem helmholtzOp1D_apply (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    helmholtzOp1D c u x = -deriv (deriv u) x - c ^ 2 * u x := by
  rw [helmholtzOp1D_def, iteratedDeriv_succ, iteratedDeriv_one]

theorem helmholtzOp1D_add (c : ℝ) {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : ℝ) :
    helmholtzOp1D c (u + v) x = helmholtzOp1D c u x + helmholtzOp1D c v x := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by decide)
  have hv1 : Differentiable ℝ v := hv.differentiable (by decide)
  have hu' : ContDiff ℝ ((1 : ℕ) + 1) u := hu
  have hv' : ContDiff ℝ ((1 : ℕ) + 1) v := hv
  have hu2 : Differentiable ℝ (deriv u) :=
    (contDiff_succ_iff_deriv.mp hu').2.2.differentiable (by decide)
  have hv2 : Differentiable ℝ (deriv v) :=
    (contDiff_succ_iff_deriv.mp hv').2.2.differentiable (by decide)
  have hd1 : deriv (u + v) = deriv u + deriv v := by
    ext y
    exact deriv_add (hu1 y) (hv1 y)
  simp only [helmholtzOp1D_apply, Pi.add_apply, hd1]
  rw [show deriv (deriv u + deriv v) x = deriv (deriv u) x + deriv (deriv v) x from
    deriv_add (hu2 x) (hv2 x)]
  ring

theorem helmholtzOp1D_smul (c α : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    helmholtzOp1D c (fun y ↦ α * u y) x = α * helmholtzOp1D c u x := by
  simp only [helmholtzOp1D_apply]
  have hd1 : deriv (fun y ↦ α * u y) = fun y ↦ α * deriv u y := by
    ext y
    exact deriv_const_mul_field α
  rw [hd1, deriv_const_mul_field α]
  ring

theorem helmholtzOp1D_sub (c : ℝ) {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : ℝ) :
    helmholtzOp1D c (u - v) x = helmholtzOp1D c u x - helmholtzOp1D c v x := by
  have hsub : u - v = u + fun y ↦ (-1 : ℝ) * v y := by
    ext y
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hsub, helmholtzOp1D_add c hu (contDiff_const.mul hv) x, helmholtzOp1D_smul]
  ring

@[grind =]
theorem helmholtzOp1D_zero (c : ℝ) (x : ℝ) :
    helmholtzOp1D c (fun _ ↦ 0) x = 0 := by
  simp [helmholtzOp1D_apply]

theorem helmholtzOp1D_affine (c α β x : ℝ) :
    helmholtzOp1D c (fun y ↦ α + β * y) x = -c ^ 2 * (α + β * x) := by
  simp only [helmholtzOp1D_apply]
  have hd1 : deriv (fun y ↦ α + β * y) = fun _ ↦ β := by
    ext y
    have h : HasDerivAt (fun z ↦ α + β * z) β y := by
      simpa using (hasDerivAt_id y).const_mul β |>.const_add α
    exact h.deriv
  rw [hd1, deriv_const]
  ring

/-- Element-level 1D Helmholtz bilinear form on $[a, b]$:
$a_{[a,b]}(u, v) = \int_a^b u'(x) v'(x)\,dx - c^2 \int_a^b u(x) v(x)\,dx$. -/
noncomputable def helmholtzElemForm1D (c a b : ℝ) (u v : ℝ → ℝ) : ℝ :=
  (∫ x in a..b, deriv u x * deriv v x) - c ^ 2 * (∫ x in a..b, u x * v x)

theorem helmholtzElemForm1D_def (c a b : ℝ) (u v : ℝ → ℝ) :
    helmholtzElemForm1D c a b u v =
      (∫ x in a..b, deriv u x * deriv v x) - c ^ 2 * (∫ x in a..b, u x * v x) := by
  rfl

@[simp, grind =]
theorem helmholtzElemForm1D_apply (c a b : ℝ) (u v : ℝ → ℝ) :
    helmholtzElemForm1D c a b u v =
      (∫ x in a..b, deriv u x * deriv v x) - c ^ 2 * (∫ x in a..b, u x * v x) := by
  rfl

theorem helmholtzElemForm1D_comm (c a b : ℝ) (u v : ℝ → ℝ) :
    helmholtzElemForm1D c a b u v = helmholtzElemForm1D c a b v u := by
  simp only [helmholtzElemForm1D_def, mul_comm (deriv u _) (deriv v _), mul_comm (u _) (v _)]

/-- Global 1D Helmholtz bilinear form on the unit interval $I = [0, 1]$. -/
noncomputable def helmholtzBilin1D (c : ℝ) (u v : ℝ → ℝ) : ℝ :=
  helmholtzElemForm1D c 0 1 u v

theorem helmholtzBilin1D_def (c : ℝ) (u v : ℝ → ℝ) :
    helmholtzBilin1D c u v = helmholtzElemForm1D c 0 1 u v := by
  rfl

@[simp, grind =]
theorem helmholtzBilin1D_apply (c : ℝ) (u v : ℝ → ℝ) :
    helmholtzBilin1D c u v = helmholtzElemForm1D c 0 1 u v := by
  rfl

theorem helmholtzBilin1D_comm (c : ℝ) (u v : ℝ → ℝ) :
    helmholtzBilin1D c u v = helmholtzBilin1D c v u :=
  helmholtzElemForm1D_comm c 0 1 u v

/-- Element-level $L^2$ inner product $(f, v)_{[a,b]} = \int_a^b f(x) v(x)\,dx$. -/
noncomputable def l2InnerElem1D (a b : ℝ) (f v : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, f x * v x

theorem l2InnerElem1D_def (a b : ℝ) (f v : ℝ → ℝ) :
    l2InnerElem1D a b f v = ∫ x in a..b, f x * v x := by
  rfl

@[simp, grind =]
theorem l2InnerElem1D_apply (a b : ℝ) (f v : ℝ → ℝ) :
    l2InnerElem1D a b f v = ∫ x in a..b, f x * v x := by
  rfl

theorem l2InnerElem1D_comm (a b : ℝ) (f v : ℝ → ℝ) :
    l2InnerElem1D a b f v = l2InnerElem1D a b v f := by
  simp only [l2InnerElem1D_def, mul_comm]

theorem l2InnerElem1D_smul_left (a b α : ℝ) (f v : ℝ → ℝ) :
    l2InnerElem1D a b (fun x ↦ α * f x) v = α * l2InnerElem1D a b f v := by
  simp only [l2InnerElem1D_def, mul_assoc, intervalIntegral.integral_const_mul]

theorem l2InnerElem1D_smul_right (a b α : ℝ) (f v : ℝ → ℝ) :
    l2InnerElem1D a b f (fun x ↦ α * v x) = α * l2InnerElem1D a b f v := by
  rw [l2InnerElem1D_comm, l2InnerElem1D_smul_left, l2InnerElem1D_comm]

theorem l2InnerElem1D_add_left {a b : ℝ} {f g v : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ f x * v x) MeasureTheory.volume a b)
    (hg : IntervalIntegrable (fun x ↦ g x * v x) MeasureTheory.volume a b) :
    l2InnerElem1D a b (f + g) v = l2InnerElem1D a b f v + l2InnerElem1D a b g v := by
  simp only [l2InnerElem1D_def, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add hf hg

theorem l2InnerElem1D_add_right {a b : ℝ} {f v w : ℝ → ℝ}
    (hv : IntervalIntegrable (fun x ↦ f x * v x) MeasureTheory.volume a b)
    (hw : IntervalIntegrable (fun x ↦ f x * w x) MeasureTheory.volume a b) :
    l2InnerElem1D a b f (v + w) = l2InnerElem1D a b f v + l2InnerElem1D a b f w := by
  simp only [l2InnerElem1D_def, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add hv hw

@[grind =]
theorem l2InnerElem1D_zero_left (a b : ℝ) (v : ℝ → ℝ) :
    l2InnerElem1D a b (fun _ ↦ 0) v = 0 := by
  simp

@[grind =]
theorem l2InnerElem1D_zero_right (a b : ℝ) (f : ℝ → ℝ) :
    l2InnerElem1D a b f (fun _ ↦ 0) = 0 := by
  simp

/-- Global $L^2$ inner product $(f, v) = \int_0^1 f(x) v(x)\,dx$ on the unit interval. -/
noncomputable def l2Inner1D (f v : ℝ → ℝ) : ℝ :=
  l2InnerElem1D 0 1 f v

theorem l2Inner1D_def (f v : ℝ → ℝ) :
    l2Inner1D f v = l2InnerElem1D 0 1 f v := by
  rfl

@[simp, grind =]
theorem l2Inner1D_apply (f v : ℝ → ℝ) :
    l2Inner1D f v = l2InnerElem1D 0 1 f v := by
  rfl

theorem helmholtzElemForm1D_smul_left (c a b α : ℝ) (u v : ℝ → ℝ) :
    helmholtzElemForm1D c a b (fun x ↦ α * u x) v = α * helmholtzElemForm1D c a b u v := by
  simp only [helmholtzElemForm1D_def]
  have hd : deriv (fun x ↦ α * u x) = fun x ↦ α * deriv u x := by
    ext x
    exact deriv_const_mul_field α
  simp only [hd, mul_assoc, intervalIntegral.integral_const_mul]
  ring

theorem helmholtzElemForm1D_smul_right (c a b α : ℝ) (u v : ℝ → ℝ) :
    helmholtzElemForm1D c a b u (fun x ↦ α * v x) = α * helmholtzElemForm1D c a b u v := by
  rw [helmholtzElemForm1D_comm, helmholtzElemForm1D_smul_left, helmholtzElemForm1D_comm]

theorem helmholtzElemForm1D_add_left (c a b : ℝ) {u₁ u₂ v : ℝ → ℝ}
    (hu₁ : Differentiable ℝ u₁) (hu₂ : Differentiable ℝ u₂)
    (hdu₁ : IntervalIntegrable (fun x ↦ deriv u₁ x * deriv v x) MeasureTheory.volume a b)
    (hdu₂ : IntervalIntegrable (fun x ↦ deriv u₂ x * deriv v x) MeasureTheory.volume a b)
    (hu₁v : IntervalIntegrable (fun x ↦ u₁ x * v x) MeasureTheory.volume a b)
    (hu₂v : IntervalIntegrable (fun x ↦ u₂ x * v x) MeasureTheory.volume a b) :
    helmholtzElemForm1D c a b (u₁ + u₂) v =
      helmholtzElemForm1D c a b u₁ v + helmholtzElemForm1D c a b u₂ v := by
  have hd : deriv (u₁ + u₂) = deriv u₁ + deriv u₂ := by
    ext x
    exact deriv_add (hu₁ x) (hu₂ x)
  simp only [helmholtzElemForm1D_def, hd, Pi.add_apply, add_mul]
  rw [intervalIntegral.integral_add hdu₁ hdu₂, intervalIntegral.integral_add hu₁v hu₂v]
  ring

theorem helmholtzElemForm1D_add_left_of_contDiff (c a b : ℝ) {u₁ u₂ v : ℝ → ℝ}
    (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) (hv : ContDiff ℝ 1 v) :
    helmholtzElemForm1D c a b (u₁ + u₂) v =
      helmholtzElemForm1D c a b u₁ v + helmholtzElemForm1D c a b u₂ v := by
  have hdu₁ : Continuous (deriv u₁) := (contDiff_one_iff_deriv.mp hu₁).2
  have hdu₂ : Continuous (deriv u₂) := (contDiff_one_iff_deriv.mp hu₂).2
  have hdv : Continuous (deriv v) := (contDiff_one_iff_deriv.mp hv).2
  exact helmholtzElemForm1D_add_left c a b
    (contDiff_one_iff_deriv.mp hu₁).1 (contDiff_one_iff_deriv.mp hu₂).1
    ((hdu₁.mul hdv).intervalIntegrable a b) ((hdu₂.mul hdv).intervalIntegrable a b)
    ((hu₁.continuous.mul hv.continuous).intervalIntegrable a b)
    ((hu₂.continuous.mul hv.continuous).intervalIntegrable a b)

theorem helmholtzElemForm1D_add_right_of_contDiff (c a b : ℝ) {u v₁ v₂ : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv₁ : ContDiff ℝ 1 v₁) (hv₂ : ContDiff ℝ 1 v₂) :
    helmholtzElemForm1D c a b u (v₁ + v₂) =
      helmholtzElemForm1D c a b u v₁ + helmholtzElemForm1D c a b u v₂ := by
  rw [helmholtzElemForm1D_comm, helmholtzElemForm1D_add_left_of_contDiff c a b hv₁ hv₂ hu,
    helmholtzElemForm1D_comm c a b v₁ u, helmholtzElemForm1D_comm c a b v₂ u]

/-- Integration by parts for the 1D Helmholtz bilinear form against a test function vanishing at
the interval endpoints. -/
theorem helmholtzElemForm1D_eq_l2InnerElem1D_of_zero_bc (c a b : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) (hva : v a = 0) (hvb : v b = 0) :
    helmholtzElemForm1D c a b u v = l2InnerElem1D a b (helmholtzOp1D c u) v := by
  have hu' : ContDiff ℝ ((1 : ℕ) + 1) u := hu
  have hu1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu').2.2
  have hdu_diff : Differentiable ℝ (deriv u) := (contDiff_one_iff_deriv.mp hu1).1
  have hdu2_cont : Continuous (deriv (deriv u)) := (contDiff_one_iff_deriv.mp hu1).2
  have hv_diff : Differentiable ℝ v := (contDiff_one_iff_deriv.mp hv).1
  have hdv_cont : Continuous (deriv v) := (contDiff_one_iff_deriv.mp hv).2
  have hibp : ∫ x in a..b, deriv u x * deriv v x =
      deriv u b * v b - deriv u a * v a - ∫ x in a..b, deriv (deriv u) x * v x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ (hdu_diff x).hasDerivAt) (fun x _ ↦ (hv_diff x).hasDerivAt)
      (hdu2_cont.intervalIntegrable a b) (hdv_cont.intervalIntegrable a b)
  rw [helmholtzElemForm1D_def, hibp, hva, hvb, l2InnerElem1D_def]
  have hint1 : IntervalIntegrable (fun x ↦ -deriv (deriv u) x * v x) MeasureTheory.volume a b :=
    (hdu2_cont.neg.mul hv.continuous).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x ↦ c ^ 2 * (u x * v x)) MeasureTheory.volume a b :=
    (continuous_const.mul (hu.continuous.mul hv.continuous)).intervalIntegrable a b
  have hrew : (fun x ↦ helmholtzOp1D c u x * v x) =
      fun x ↦ -deriv (deriv u) x * v x - c ^ 2 * (u x * v x) := by
    ext x
    simp only [helmholtzOp1D_apply]
    ring
  rw [hrew, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
  have hneg : ∫ x in a..b, -deriv (deriv u) x * v x = -∫ x in a..b, deriv (deriv u) x * v x := by
    simp_rw [neg_mul]
    exact intervalIntegral.integral_neg
  rw [hneg]
  ring

/-- Weak variational formulation of the 1D Helmholtz boundary value problem on $[0, 1]$: if a $C^2$
function $u$ satisfies $\mathcal{L}u = f$ on $[0, 1]$ together with the Dirichlet conditions
$u(0) = 0$ and $u(1) = 1$, then $a(u, v) = (f, v)$ for every $C^1$ test function $v$ with
$v(0) = v(1) = 0$. -/
theorem helmholtzBilin1D_eq_l2Inner1D_of_bvp {c : ℝ} {u f : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0) (hu1 : u 1 = 1)
    (hpde : ∀ x ∈ Set.Icc (0 : ℝ) 1, helmholtzOp1D c u x = f x) :
    u 0 = 0 ∧ u 1 = 1 ∧
      ∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 → v 1 = 0 →
        helmholtzBilin1D c u v = l2Inner1D f v := by
  refine ⟨hu0, hu1, fun v hv hv0 hv1 ↦ ?_⟩
  rw [helmholtzBilin1D_def, helmholtzElemForm1D_eq_l2InnerElem1D_of_zero_bc c 0 1 hu hv hv0 hv1,
    l2Inner1D_def, l2InnerElem1D_def, l2InnerElem1D_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  rw [hpde x hx]

/-- Exact solution $u(x) = \sin(c x) / \sin c$ of the homogeneous 1D Helmholtz Dirichlet problem
$-u'' - c^2 u = 0$ on $[0, 1]$ with $u(0) = 0$ and $u(1) = 1$ for $\sin c \neq 0$. -/
noncomputable def exactDirichletHom1D (c x : ℝ) : ℝ :=
  Real.sin (c * x) / Real.sin c

theorem exactDirichletHom1D_def (c x : ℝ) :
    exactDirichletHom1D c x = Real.sin (c * x) / Real.sin c := by
  rfl

@[simp, grind =]
theorem exactDirichletHom1D_apply (c x : ℝ) :
    exactDirichletHom1D c x = Real.sin (c * x) / Real.sin c := by
  rfl

theorem contDiff_exactDirichletHom1D (c : ℝ) :
    ContDiff ℝ ⊤ (exactDirichletHom1D c) := by
  change ContDiff ℝ ⊤ (fun x ↦ Real.sin (c * x) / Real.sin c)
  exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const (Real.sin c)

theorem exactDirichletHom1D_zero (c : ℝ) :
    exactDirichletHom1D c 0 = 0 := by
  simp

theorem exactDirichletHom1D_one {c : ℝ} (hc : Real.sin c ≠ 0) :
    exactDirichletHom1D c 1 = 1 := by
  simp [div_self hc]

theorem deriv_exactDirichletHom1D (c x : ℝ) :
    deriv (exactDirichletHom1D c) x = c * Real.cos (c * x) / Real.sin c := by
  have h1 : HasDerivAt (fun y ↦ Real.sin (c * y) / Real.sin c)
      (c * Real.cos (c * x) / Real.sin c) x := by
    have hcx : HasDerivAt (fun y ↦ c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hsin : HasDerivAt (fun y ↦ Real.sin (c * y)) (Real.cos (c * x) * c) x :=
      (Real.hasDerivAt_sin (c * x)).comp x hcx
    simpa [mul_comm] using hsin.div_const (Real.sin c)
  exact h1.deriv

theorem helmholtzOp1D_exactDirichletHom1D (c x : ℝ) :
    helmholtzOp1D c (exactDirichletHom1D c) x = 0 := by
  rw [helmholtzOp1D_apply]
  have hd1 : deriv (exactDirichletHom1D c) = fun y ↦ c * Real.cos (c * y) / Real.sin c := by
    ext y
    exact deriv_exactDirichletHom1D c y
  have hd2 : HasDerivAt (fun y ↦ c * Real.cos (c * y) / Real.sin c)
      (-(c ^ 2 * Real.sin (c * x)) / Real.sin c) x := by
    have hcx : HasDerivAt (fun y ↦ c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hcos : HasDerivAt (fun y ↦ Real.cos (c * y)) (-Real.sin (c * x) * c) x :=
      (Real.hasDerivAt_cos (c * x)).comp x hcx
    have hmul : HasDerivAt (fun y ↦ c * Real.cos (c * y)) (c * (-Real.sin (c * x) * c)) x :=
      hcos.const_mul c
    convert hmul.div_const (Real.sin c) using 1
    ring
  rw [hd1, hd2.deriv, exactDirichletHom1D_def]
  ring

theorem exactDirichletHom1D_solves_bvp {c : ℝ} (hc : Real.sin c ≠ 0) :
    exactDirichletHom1D c 0 = 0 ∧ exactDirichletHom1D c 1 = 1 ∧
      ∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 → v 1 = 0 →
        helmholtzBilin1D c (exactDirichletHom1D c) v = 0 := by
  have h := helmholtzBilin1D_eq_l2Inner1D_of_bvp
    ((contDiff_exactDirichletHom1D c).of_le le_top)
    (exactDirichletHom1D_zero c) (exactDirichletHom1D_one hc)
    (fun x _ ↦ helmholtzOp1D_exactDirichletHom1D c x)
  refine ⟨h.1, h.2.1, fun v hv hv0 hv1 ↦ ?_⟩
  simpa using h.2.2 v hv hv0 hv1

/-! ### RFB space decomposition $V_h = V_L \oplus V_B$, gradient orthogonality, and condensation -/

/-- A strict partition $0 = x_0 < x_1 < \dots < x_{n+1} = 1$ of the unit interval $[0, 1]$ into
$n + 1$ elements $[x_k, x_{k+1}]$. -/
@[ext]
structure Mesh1D (n : ℕ) where
  /-- Nodal coordinates $x_0, \dots, x_{n+1}$ in $[0, 1]$. -/
  node : Fin (n + 2) → ℝ
  /-- Left boundary node lies at $0$. -/
  node_zero : node 0 = 0
  /-- Right boundary node lies at $1$. -/
  node_last : node (Fin.last (n + 1)) = 1
  /-- Nodes are strictly increasing. -/
  strictMono : StrictMono node

namespace Mesh1D

theorem elem_lt {n : ℕ} (M : Mesh1D n) (k : Fin (n + 1)) :
    M.node k.castSucc < M.node k.succ :=
  M.strictMono k.castSucc_lt_succ

theorem elem_le {n : ℕ} (M : Mesh1D n) (k : Fin (n + 1)) :
    M.node k.castSucc ≤ M.node k.succ :=
  (M.elem_lt k).le

theorem elem_ne {n : ℕ} (M : Mesh1D n) (k : Fin (n + 1)) :
    M.node k.castSucc ≠ M.node k.succ :=
  (M.elem_lt k).ne

theorem elem_sub_pos {n : ℕ} (M : Mesh1D n) (k : Fin (n + 1)) :
    0 < M.node k.succ - M.node k.castSucc :=
  sub_pos.mpr (M.elem_lt k)

theorem node_mem_Icc {n : ℕ} (M : Mesh1D n) (k : Fin (n + 2)) :
    M.node k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← M.node_zero]
    exact M.strictMono.monotone (Fin.zero_le k)
  · rw [← M.node_last]
    exact M.strictMono.monotone (Fin.le_last k)

theorem exists_elem_of_mem_Icc {n : ℕ} (M : Mesh1D n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : Fin (n + 1), x ∈ Set.Icc (M.node k.castSucc) (M.node k.succ) := by
  have hex : ∃ k : Fin (n + 1), x ≤ M.node k.succ := by
    refine ⟨Fin.last n, ?_⟩
    have hl : (Fin.last n).succ = Fin.last (n + 1) := by
      ext
      simp
    rw [hl, M.node_last]
    exact hx.2
  let k := Fin.find (fun j : Fin (n + 1) ↦ x ≤ M.node j.succ) hex
  refine ⟨k, ?_, Fin.find_spec hex⟩
  by_cases hk0 : k = 0
  · rw [hk0]
    have hz : (0 : Fin (n + 1)).castSucc = 0 := rfl
    rw [hz, M.node_zero]
    exact hx.1
  · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
    let j : Fin (n + 1) := ⟨k.1 - 1, by omega⟩
    have hjk : j < k := by
      rw [Fin.lt_def]
      exact Nat.sub_lt hkpos zero_lt_one
    have hnot : ¬ x ≤ M.node j.succ := Fin.find_min hex hjk
    have hcs : k.castSucc = j.succ := by
      ext
      simp only [Fin.val_castSucc, Fin.val_succ, j]
      omega
    rw [hcs]
    exact le_of_not_ge hnot

end Mesh1D

/-- Uniform 1D mesh on $[0, 1]$ with $n + 1$ elements of equal width $1 / (n + 1)$. -/
noncomputable def uniformMesh1D (n : ℕ) : Mesh1D n where
  node k := (k : ℝ) / ((n : ℝ) + 1)
  node_zero := by simp
  node_last := by
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp [Fin.last, div_self hpos]
  strictMono := by
    intro i j hij
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hpos

theorem uniformMesh1D_def (n : ℕ) (k : Fin (n + 2)) :
    (uniformMesh1D n).node k = (k : ℝ) / ((n : ℝ) + 1) := by
  rfl

@[simp, grind =]
theorem uniformMesh1D_node (n : ℕ) (k : Fin (n + 2)) :
    (uniformMesh1D n).node k = (k : ℝ) / ((n : ℝ) + 1) := by
  rfl

theorem uniformMesh1D_elem_length (n : ℕ) (k : Fin (n + 1)) :
    (uniformMesh1D n).node k.succ - (uniformMesh1D n).node k.castSucc =
      1 / ((n : ℝ) + 1) := by
  simp only [uniformMesh1D_node, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Continuous piecewise-affine functions $V_L$ on a mesh $M$ of $[0, 1]$. -/
def IsPiecewiseAffine1D {n : ℕ} (M : Mesh1D n) (v : ℝ → ℝ) : Prop :=
  ContinuousOn v (Set.Icc 0 1) ∧
    ∀ k : Fin (n + 1), ∃ α β : ℝ,
      ∀ x ∈ Set.Icc (M.node k.castSucc) (M.node k.succ), v x = α + β * x

theorem isPiecewiseAffine1D_def {n : ℕ} (M : Mesh1D n) (v : ℝ → ℝ) :
    IsPiecewiseAffine1D M v ↔
      ContinuousOn v (Set.Icc 0 1) ∧
        ∀ k : Fin (n + 1), ∃ α β : ℝ,
          ∀ x ∈ Set.Icc (M.node k.castSucc) (M.node k.succ), v x = α + β * x := by
  rfl

@[simp, grind =]
theorem isPiecewiseAffine1D_iff {n : ℕ} (M : Mesh1D n) (v : ℝ → ℝ) :
    IsPiecewiseAffine1D M v ↔
      ContinuousOn v (Set.Icc 0 1) ∧
        ∀ k : Fin (n + 1), ∃ α β : ℝ,
          ∀ x ∈ Set.Icc (M.node k.castSucc) (M.node k.succ), v x = α + β * x := by
  rfl

/-- Mesh bubble condition $V_B$: vanishing at every mesh node $x_0, \dots, x_{n+1}$. -/
def IsMeshBubble1D {n : ℕ} (M : Mesh1D n) (v : ℝ → ℝ) : Prop :=
  ∀ k : Fin (n + 2), v (M.node k) = 0

theorem isMeshBubble1D_def {n : ℕ} (M : Mesh1D n) (v : ℝ → ℝ) :
    IsMeshBubble1D M v ↔ ∀ k : Fin (n + 2), v (M.node k) = 0 := by
  rfl

@[simp, grind =]
theorem isMeshBubble1D_iff {n : ℕ} (M : Mesh1D n) (v : ℝ → ℝ) :
    IsMeshBubble1D M v ↔ ∀ k : Fin (n + 2), v (M.node k) = 0 := by
  rfl

/-- Direct-sum uniqueness $V_L \cap V_B = \{0\}$ on $[0, 1]$: any continuous piecewise-affine
function that vanishes at all mesh nodes vanishes identically on $[0, 1]$. -/
theorem eq_zero_on_of_isPiecewiseAffine1D_of_isMeshBubble1D {n : ℕ} {M : Mesh1D n} {v : ℝ → ℝ}
    (hL : IsPiecewiseAffine1D M v) (hB : IsMeshBubble1D M v) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = 0 := by
  rw [isPiecewiseAffine1D_def] at hL
  rw [isMeshBubble1D_def] at hB
  intro x hx
  obtain ⟨k, hxk⟩ := M.exists_elem_of_mem_Icc hx
  obtain ⟨α, β, hαβ⟩ := hL.2 k
  have ha : α + β * M.node k.castSucc = 0 := by
    rw [← hαβ (M.node k.castSucc) ⟨le_rfl, M.elem_le k⟩, hB k.castSucc]
  have hb : α + β * M.node k.succ = 0 := by
    rw [← hαβ (M.node k.succ) ⟨M.elem_le k, le_rfl⟩, hB k.succ]
  have hdiff : β * (M.node k.succ - M.node k.castSucc) = 0 := by linarith
  have hβ : β = 0 :=
    (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (M.elem_ne k).symm)
  have hα : α = 0 := by
    rw [hβ, zero_mul, add_zero] at ha
    exact ha
  rw [hαβ x hxk, hα, hβ]
  ring

/-- Global continuous piecewise-affine hat basis function associated with node $j$ of mesh $M$:
takes value $1$ at $x_j$ and $0$ at every other mesh node, varying linearly on each element. -/
noncomputable def nodalHat1D {n : ℕ} (M : Mesh1D n) (j : Fin (n + 2)) (x : ℝ) : ℝ :=
  (if h0 : (0 : ℕ) < j.1 then
      max 0 (min 1 ((x - M.node ⟨j.1 - 1, by omega⟩) /
        (M.node j - M.node ⟨j.1 - 1, by omega⟩)))
    else 1) *
  (if h1 : j.1 < n + 1 then
      max 0 (min 1 ((M.node ⟨j.1 + 1, by omega⟩ - x) /
        (M.node ⟨j.1 + 1, by omega⟩ - M.node j)))
    else 1)

theorem nodalHat1D_def {n : ℕ} (M : Mesh1D n) (j : Fin (n + 2)) (x : ℝ) :
    nodalHat1D M j x =
      (if h0 : (0 : ℕ) < j.1 then
          max 0 (min 1 ((x - M.node ⟨j.1 - 1, by omega⟩) /
            (M.node j - M.node ⟨j.1 - 1, by omega⟩)))
        else 1) *
      (if h1 : j.1 < n + 1 then
          max 0 (min 1 ((M.node ⟨j.1 + 1, by omega⟩ - x) /
            (M.node ⟨j.1 + 1, by omega⟩ - M.node j)))
        else 1) := by
  rfl

theorem continuous_nodalHat1D {n : ℕ} (M : Mesh1D n) (j : Fin (n + 2)) :
    Continuous (nodalHat1D M j) := by
  change Continuous (fun x ↦
    (if h0 : (0 : ℕ) < j.1 then
        max 0 (min 1 ((x - M.node ⟨j.1 - 1, by omega⟩) /
          (M.node j - M.node ⟨j.1 - 1, by omega⟩)))
      else 1) *
    (if h1 : j.1 < n + 1 then
        max 0 (min 1 ((M.node ⟨j.1 + 1, by omega⟩ - x) /
          (M.node ⟨j.1 + 1, by omega⟩ - M.node j)))
      else 1))
  refine Continuous.mul ?_ ?_
  · by_cases h0 : (0 : ℕ) < j.1
    · simp only [h0, ↓reduceDIte]
      exact continuous_const.max
        (continuous_const.min ((continuous_id.sub continuous_const).div_const _))
    · simp only [h0, ↓reduceDIte]
      exact continuous_const
  · by_cases h1 : j.1 < n + 1
    · simp only [h1, ↓reduceDIte]
      exact continuous_const.max
        (continuous_const.min ((continuous_const.sub continuous_id).div_const _))
    · simp only [h1, ↓reduceDIte]
      exact continuous_const

@[simp, grind =]
theorem nodalHat1D_node {n : ℕ} (M : Mesh1D n) (j i : Fin (n + 2)) :
    nodalHat1D M j (M.node i) = if i = j then 1 else 0 := by
  rw [nodalHat1D_def]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hL : (if h0 : (0 : ℕ) < i.1 then
        max 0 (min 1 ((M.node i - M.node ⟨i.1 - 1, by omega⟩) /
          (M.node i - M.node ⟨i.1 - 1, by omega⟩)))
      else (1 : ℝ)) = 1 := by
      split_ifs with h0
      · have hlt : (⟨i.1 - 1, by omega⟩ : Fin (n + 2)) < i := by
          rw [Fin.lt_def]
          exact Nat.sub_lt h0 zero_lt_one
        have hne : M.node i - M.node ⟨i.1 - 1, by omega⟩ ≠ 0 :=
          sub_ne_zero.mpr (M.strictMono hlt).ne'
        rw [div_self hne, min_self, max_eq_right zero_le_one]
      · rfl
    have hR : (if h1 : i.1 < n + 1 then
        max 0 (min 1 ((M.node ⟨i.1 + 1, by omega⟩ - M.node i) /
          (M.node ⟨i.1 + 1, by omega⟩ - M.node i)))
      else (1 : ℝ)) = 1 := by
      split_ifs with h1
      · have hlt : i < (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) := by
          rw [Fin.lt_def]
          exact Nat.lt_succ_self i.1
        have hne : M.node ⟨i.1 + 1, by omega⟩ - M.node i ≠ 0 :=
          sub_ne_zero.mpr (M.strictMono hlt).ne'
        rw [div_self hne, min_self, max_eq_right zero_le_one]
      · rfl
    rw [hL, hR, mul_one]
  · simp only [hij, ↓reduceIte]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have h0 : (0 : ℕ) < j.1 := Nat.zero_lt_of_lt hlt
      have hle : i ≤ (⟨j.1 - 1, by omega⟩ : Fin (n + 2)) := by
        rw [Fin.le_def]
        exact Nat.le_sub_one_of_lt hlt
      have hlt_j : (⟨j.1 - 1, by omega⟩ : Fin (n + 2)) < j := by
        rw [Fin.lt_def]
        exact Nat.sub_lt h0 zero_lt_one
      have hpos : 0 < M.node j - M.node ⟨j.1 - 1, by omega⟩ :=
        sub_pos.mpr (M.strictMono hlt_j)
      have hdiv : (M.node i - M.node ⟨j.1 - 1, by omega⟩) /
          (M.node j - M.node ⟨j.1 - 1, by omega⟩) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (M.strictMono.monotone hle)) hpos.le
      simp only [h0, ↓reduceDIte, max_eq_left (min_le_of_right_le hdiv), zero_mul]
    · have hi_lt : i.1 < n + 2 := i.2
      have h1 : j.1 < n + 1 := by omega
      have hge : (⟨j.1 + 1, by omega⟩ : Fin (n + 2)) ≤ i := by
        rw [Fin.le_def]
        exact hgt
      have hlt_j : j < (⟨j.1 + 1, by omega⟩ : Fin (n + 2)) := by
        rw [Fin.lt_def]
        exact Nat.lt_succ_self j.1
      have hpos : 0 < M.node ⟨j.1 + 1, by omega⟩ - M.node j :=
        sub_pos.mpr (M.strictMono hlt_j)
      have hdiv : (M.node ⟨j.1 + 1, by omega⟩ - M.node i) /
          (M.node ⟨j.1 + 1, by omega⟩ - M.node j) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (M.strictMono.monotone hge)) hpos.le
      simp only [h1, ↓reduceDIte, max_eq_left (min_le_of_right_le hdiv), mul_zero]

theorem nodalHat1D_elem_formula {n : ℕ} (M : Mesh1D n) (j : Fin (n + 2))
    (k : Fin (n + 1)) {x : ℝ} (hx : x ∈ Set.Icc (M.node k.castSucc) (M.node k.succ)) :
    nodalHat1D M j x =
      if j = k.castSucc then
        (M.node k.succ - x) / (M.node k.succ - M.node k.castSucc)
      else if j = k.succ then
        (x - M.node k.castSucc) / (M.node k.succ - M.node k.castSucc)
      else 0 := by
  rw [nodalHat1D_def]
  have hlen_pos : 0 < M.node k.succ - M.node k.castSucc := M.elem_sub_pos k
  have hk_lt : k.1 < n + 1 := k.2
  have hj_lt : j.1 < n + 2 := j.2
  by_cases hjc : j = k.castSucc
  · subst hjc
    simp only [↓reduceIte]
    have h1 : (k.castSucc).1 < n + 1 := by
      rw [Fin.val_castSucc]
      exact hk_lt
    have hL : (if h0 : (0 : ℕ) < (k.castSucc).1 then
        max 0 (min 1 ((x - M.node ⟨(k.castSucc).1 - 1, by omega⟩) /
          (M.node k.castSucc - M.node ⟨(k.castSucc).1 - 1, by omega⟩)))
      else (1 : ℝ)) = 1 := by
      split_ifs with h0
      · have hlt_m : (⟨(k.castSucc).1 - 1, by omega⟩ : Fin (n + 2)) < k.castSucc := by
          rw [Fin.lt_def]
          exact Nat.sub_lt h0 zero_lt_one
        have hm_pos : 0 < M.node k.castSucc - M.node ⟨(k.castSucc).1 - 1, by omega⟩ :=
          sub_pos.mpr (M.strictMono hlt_m)
        have hge1 : 1 ≤ (x - M.node ⟨(k.castSucc).1 - 1, by omega⟩) /
            (M.node k.castSucc - M.node ⟨(k.castSucc).1 - 1, by omega⟩) := by
          rw [le_div_iff₀ hm_pos, one_mul]
          linarith [hx.1]
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      · rfl
    have hsucc_eq : (⟨(k.castSucc).1 + 1, by omega⟩ : Fin (n + 2)) = k.succ := by
      ext
      simp [Fin.val_castSucc, Fin.val_succ]
    have h0le : 0 ≤ (M.node k.succ - x) / (M.node k.succ - M.node k.castSucc) :=
      div_nonneg (sub_nonneg.mpr hx.2) hlen_pos.le
    have hle1 : (M.node k.succ - x) / (M.node k.succ - M.node k.castSucc) ≤ 1 := by
      rw [div_le_one hlen_pos]
      linarith [hx.1]
    simp only [hL, one_mul, h1, ↓reduceDIte, hsucc_eq, min_eq_right hle1, max_eq_right h0le]
  · by_cases hjs : j = k.succ
    · subst hjs
      simp only [hjc, ↓reduceIte]
      have h0 : (0 : ℕ) < (k.succ).1 := by
        rw [Fin.val_succ]
        exact Nat.succ_pos k.1
      have hcast_eq : (⟨(k.succ).1 - 1, by omega⟩ : Fin (n + 2)) = k.castSucc := by
        ext
        simp [Fin.val_succ, Fin.val_castSucc]
      have h0le : 0 ≤ (x - M.node k.castSucc) / (M.node k.succ - M.node k.castSucc) :=
        div_nonneg (sub_nonneg.mpr hx.1) hlen_pos.le
      have hle1 : (x - M.node k.castSucc) / (M.node k.succ - M.node k.castSucc) ≤ 1 := by
        rw [div_le_one hlen_pos]
        linarith [hx.2]
      have hR : (if h1 : (k.succ).1 < n + 1 then
          max 0 (min 1 ((M.node ⟨(k.succ).1 + 1, by omega⟩ - x) /
            (M.node ⟨(k.succ).1 + 1, by omega⟩ - M.node k.succ)))
        else (1 : ℝ)) = 1 := by
        split_ifs with h1
        · have hlt_m : k.succ < (⟨(k.succ).1 + 1, by omega⟩ : Fin (n + 2)) := by
            rw [Fin.lt_def]
            exact Nat.lt_succ_self (k.succ).1
          have hm_pos : 0 < M.node ⟨(k.succ).1 + 1, by omega⟩ - M.node k.succ :=
            sub_pos.mpr (M.strictMono hlt_m)
          have hge1 : 1 ≤ (M.node ⟨(k.succ).1 + 1, by omega⟩ - x) /
              (M.node ⟨(k.succ).1 + 1, by omega⟩ - M.node k.succ) := by
            rw [le_div_iff₀ hm_pos, one_mul]
            linarith [hx.2]
          rw [min_eq_left hge1, max_eq_right zero_le_one]
        · rfl
      simp only [h0, ↓reduceDIte, hcast_eq, min_eq_right hle1, max_eq_right h0le, hR, mul_one]
    · simp only [hjc, hjs, ↓reduceIte]
      have hvc : j.1 ≠ k.1 := fun h ↦ hjc (Fin.ext (by simpa [Fin.val_castSucc] using h))
      have hvs : j.1 ≠ k.1 + 1 := fun h ↦ hjs (Fin.ext (by simpa [Fin.val_succ] using h))
      rcases lt_or_gt_of_ne hvc with hjlt | hjgt
      · have h1 : j.1 < n + 1 := Nat.lt_trans hjlt hk_lt
        have hle : (⟨j.1 + 1, by omega⟩ : Fin (n + 2)) ≤ k.castSucc := by
          rw [Fin.le_def, Fin.val_castSucc]
          exact hjlt
        have hlt_j : j < (⟨j.1 + 1, by omega⟩ : Fin (n + 2)) := by
          rw [Fin.lt_def]
          exact Nat.lt_succ_self j.1
        have hpos : 0 < M.node ⟨j.1 + 1, by omega⟩ - M.node j :=
          sub_pos.mpr (M.strictMono hlt_j)
        have hnode_le : M.node ⟨j.1 + 1, by omega⟩ ≤ M.node k.castSucc :=
          M.strictMono.monotone hle
        have hdiv : (M.node ⟨j.1 + 1, by omega⟩ - x) /
            (M.node ⟨j.1 + 1, by omega⟩ - M.node j) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) hpos.le
        simp only [h1, ↓reduceDIte, max_eq_left (min_le_of_right_le hdiv), mul_zero]
      · have hgt1 : k.1 + 1 < j.1 := by omega
        have h0 : (0 : ℕ) < j.1 := by omega
        have hge : k.succ ≤ (⟨j.1 - 1, by omega⟩ : Fin (n + 2)) := by
          rw [Fin.le_def, Fin.val_succ]
          exact Nat.le_sub_one_of_lt hgt1
        have hlt_j : (⟨j.1 - 1, by omega⟩ : Fin (n + 2)) < j := by
          rw [Fin.lt_def]
          exact Nat.sub_lt h0 zero_lt_one
        have hpos : 0 < M.node j - M.node ⟨j.1 - 1, by omega⟩ :=
          sub_pos.mpr (M.strictMono hlt_j)
        have hnode_ge : M.node k.succ ≤ M.node ⟨j.1 - 1, by omega⟩ :=
          M.strictMono.monotone hge
        have hdiv : (x - M.node ⟨j.1 - 1, by omega⟩) /
            (M.node j - M.node ⟨j.1 - 1, by omega⟩) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hpos.le
        simp only [h0, ↓reduceDIte, max_eq_left (min_le_of_right_le hdiv), zero_mul]

theorem isPiecewiseAffine1D_nodalHat1D {n : ℕ} (M : Mesh1D n) (j : Fin (n + 2)) :
    IsPiecewiseAffine1D M (nodalHat1D M j) := by
  rw [isPiecewiseAffine1D_def]
  refine ⟨(continuous_nodalHat1D M j).continuousOn, fun k ↦ ?_⟩
  by_cases hjc : j = k.castSucc
  · refine ⟨M.node k.succ / (M.node k.succ - M.node k.castSucc),
      -1 / (M.node k.succ - M.node k.castSucc), fun x hx ↦ ?_⟩
    rw [nodalHat1D_elem_formula M j k hx]
    simp only [hjc, ↓reduceIte]
    ring
  · by_cases hjs : j = k.succ
    · subst hjs
      refine ⟨-M.node k.castSucc / (M.node k.succ - M.node k.castSucc),
        1 / (M.node k.succ - M.node k.castSucc), fun x hx ↦ ?_⟩
      rw [nodalHat1D_elem_formula M k.succ k hx]
      simp only [hjc, ↓reduceIte]
      ring
    · refine ⟨0, 0, fun x hx ↦ ?_⟩
      rw [nodalHat1D_elem_formula M j k hx]
      simp only [hjc, hjs, ↓reduceIte]
      ring

/-- Nodal piecewise-affine interpolant $\Pi_L u \in V_L$ of a function $u : \mathbb{R} \to
\mathbb{R}$ on mesh $M$. -/
noncomputable def nodalInterp1D {n : ℕ} (M : Mesh1D n) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (n + 2), u (M.node j) * nodalHat1D M j x

theorem nodalInterp1D_def {n : ℕ} (M : Mesh1D n) (u : ℝ → ℝ) (x : ℝ) :
    nodalInterp1D M u x = ∑ j : Fin (n + 2), u (M.node j) * nodalHat1D M j x := by
  rfl

@[simp, grind =]
theorem nodalInterp1D_node {n : ℕ} (M : Mesh1D n) (u : ℝ → ℝ) (i : Fin (n + 2)) :
    nodalInterp1D M u (M.node i) = u (M.node i) := by
  simp [nodalInterp1D_def]

theorem nodalInterp1D_elem_eq {n : ℕ} (M : Mesh1D n) (u : ℝ → ℝ) (k : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (M.node k.castSucc) (M.node k.succ)) :
    nodalInterp1D M u x =
      u (M.node k.castSucc) * ((M.node k.succ - x) / (M.node k.succ - M.node k.castSucc)) +
        u (M.node k.succ) * ((x - M.node k.castSucc) / (M.node k.succ - M.node k.castSucc)) := by
  rw [nodalInterp1D_def]
  have hne : k.castSucc ≠ k.succ := (k.castSucc_lt_succ).ne
  have hsum : ∑ j : Fin (n + 2), u (M.node j) * nodalHat1D M j x =
      ∑ j : Fin (n + 2),
        ((if j = k.castSucc then
            u (M.node k.castSucc) * ((M.node k.succ - x) / (M.node k.succ - M.node k.castSucc))
          else 0) +
        (if j = k.succ then
            u (M.node k.succ) * ((x - M.node k.castSucc) / (M.node k.succ - M.node k.castSucc))
          else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nodalHat1D_elem_formula M j k hx]
    by_cases h1 : j = k.castSucc
    · subst h1
      simp [hne]
    · by_cases h2 : j = k.succ
      · subst h2
        simp [hne.symm]
      · simp [h1, h2]
  rw [hsum, Finset.sum_add_distrib]
  simp

theorem isPiecewiseAffine1D_nodalInterp1D {n : ℕ} (M : Mesh1D n) (u : ℝ → ℝ) :
    IsPiecewiseAffine1D M (nodalInterp1D M u) := by
  rw [isPiecewiseAffine1D_def]
  refine ⟨?_, fun k ↦ ?_⟩
  · have hcont : ∀ s : Finset (Fin (n + 2)),
        Continuous (fun x ↦ ∑ j ∈ s, u (M.node j) * nodalHat1D M j x) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuous_const
      | insert j s hjs ih =>
        have hstep : (fun x ↦ ∑ i ∈ insert j s, u (M.node i) * nodalHat1D M i x) =
            fun x ↦ u (M.node j) * nodalHat1D M j x +
              ∑ i ∈ s, u (M.node i) * nodalHat1D M i x := by
          ext x
          exact Finset.sum_insert hjs
        rw [hstep]
        exact (continuous_const.mul (continuous_nodalHat1D M j)).add ih
    change ContinuousOn (fun x ↦ ∑ j ∈ Finset.univ, u (M.node j) * nodalHat1D M j x) (Set.Icc 0 1)
    exact (hcont Finset.univ).continuousOn
  · refine ⟨(u (M.node k.castSucc) * M.node k.succ - u (M.node k.succ) * M.node k.castSucc) /
        (M.node k.succ - M.node k.castSucc),
      (u (M.node k.succ) - u (M.node k.castSucc)) / (M.node k.succ - M.node k.castSucc),
      fun x hx ↦ ?_⟩
    rw [nodalInterp1D_elem_eq M u k hx]
    ring

theorem isMeshBubble1D_sub_nodalInterp1D {n : ℕ} (M : Mesh1D n) (u : ℝ → ℝ) :
    IsMeshBubble1D M (fun x ↦ u x - nodalInterp1D M u x) := by
  intro k
  simp

/-- Canonical RFB space decomposition $u = u_L + u_B$ on $[0, 1]$ with $u_L = \Pi_L u \in V_L$ and
$u_B = u - \Pi_L u \in V_B$, together with uniqueness on $[0, 1]$. -/
theorem rfb_space_decomposition {n : ℕ} (M : Mesh1D n) (u : ℝ → ℝ) :
    IsPiecewiseAffine1D M (nodalInterp1D M u) ∧
      IsMeshBubble1D M (fun x ↦ u x - nodalInterp1D M u x) ∧
      (∀ x : ℝ, u x = nodalInterp1D M u x + (u x - nodalInterp1D M u x)) ∧
      (∀ uL uB : ℝ → ℝ, IsPiecewiseAffine1D M uL → IsMeshBubble1D M uB →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, u x = uL x + uB x) →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          uL x = nodalInterp1D M u x ∧ uB x = u x - nodalInterp1D M u x) := by
  refine ⟨isPiecewiseAffine1D_nodalInterp1D M u, isMeshBubble1D_sub_nodalInterp1D M u,
    fun x ↦ by ring, fun uL uB huL huB hsum x hx ↦ ?_⟩
  have hdiffL : IsPiecewiseAffine1D M (fun y ↦ uL y - nodalInterp1D M u y) := by
    rw [isPiecewiseAffine1D_def] at huL ⊢
    have hI := isPiecewiseAffine1D_nodalInterp1D M u
    rw [isPiecewiseAffine1D_def] at hI
    refine ⟨huL.1.sub hI.1, fun k ↦ ?_⟩
    obtain ⟨α₁, β₁, h₁⟩ := huL.2 k
    obtain ⟨α₂, β₂, h₂⟩ := hI.2 k
    refine ⟨α₁ - α₂, β₁ - β₂, fun y hy ↦ ?_⟩
    rw [h₁ y hy, h₂ y hy]
    ring
  have hdiffB : IsMeshBubble1D M (fun y ↦ uL y - nodalInterp1D M u y) := by
    intro k
    have hk := hsum (M.node k) (M.node_mem_Icc k)
    have hBk : uB (M.node k) = 0 := huB k
    simp only [nodalInterp1D_node]
    linarith
  have hz := eq_zero_on_of_isPiecewiseAffine1D_of_isMeshBubble1D hdiffL hdiffB x hx
  have huLx : uL x = nodalInterp1D M u x := sub_eq_zero.mp hz
  refine ⟨huLx, ?_⟩
  linarith [hsum x hx]

/-- Fundamental theorem of calculus on $[a, b]$ for continuous functions that are differentiable
outside a finite breakpoint set $s$. -/
theorem integral_deriv_eq_sub_of_finite_exceptions {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℝ}
    {s : Set ℝ} (hs : s.Finite) (hcont : ContinuousOn u (Set.Icc a b))
    (hdiff : ∀ x ∈ Set.Ioo a b \ s, HasDerivAt u (deriv u x) x)
    (hint : IntervalIntegrable (deriv u) MeasureTheory.volume a b) :
    ∫ x in a..b, deriv u x = u b - u a := by
  classical
  let A : Finset ℝ := hs.toFinset.filter (fun c ↦ c ∈ Set.Ioo a b)
  suffices hgen : ∀ (k : ℕ) (a' b' : ℝ) (F : Finset ℝ),
      F.card = k → a' ≤ b' → (∀ c ∈ F, c ∈ Set.Ioo a' b') →
      ContinuousOn u (Set.Icc a' b') →
      (∀ x ∈ Set.Ioo a' b', x ∉ F → HasDerivAt u (deriv u x) x) →
      IntervalIntegrable (deriv u) MeasureTheory.volume a' b' →
      ∫ x in a'..b', deriv u x = u b' - u a' by
    refine hgen A.card a b A rfl hab (fun c hc ↦ (Finset.mem_filter.mp hc).2) hcont ?_ hint
    intro x hx hxA
    apply hdiff
    refine ⟨hx, fun hxs ↦ hxA ?_⟩
    exact Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hxs, hx⟩
  intro k
  induction k with
  | zero =>
    intro a' b' F hcard hab' _ hcont' hdiff' hint'
    have hF : F = ∅ := Finset.card_eq_zero.mp hcard
    subst hF
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab' hcont'
      (fun x hx ↦ hdiff' x hx (Finset.notMem_empty x)) hint'
  | succ k ih =>
    intro a' b' F hcard hab' hFsub hcont' hdiff' hint'
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    let c := F.min' hFne
    have hcF : c ∈ F := Finset.min'_mem F hFne
    have hcIoo : c ∈ Set.Ioo a' b' := hFsub c hcF
    have hF_erase_card : (F.erase c).card = k := by
      rw [Finset.card_erase_of_mem hcF, hcard]
      omega
    have hleft_empty : ∀ x ∈ Set.Ioo a' c, x ∉ F := by
      intro x hx hxF
      have hle : c ≤ x := Finset.min'_le F x hxF
      linarith [hx.2]
    have hsub_ac : Set.uIcc a' c ⊆ Set.uIcc a' b' := by
      rw [Set.uIcc_of_le hcIoo.1.le, Set.uIcc_of_le hab']
      exact Set.Icc_subset_Icc_right hcIoo.2.le
    have hsub_cb : Set.uIcc c b' ⊆ Set.uIcc a' b' := by
      rw [Set.uIcc_of_le hcIoo.2.le, Set.uIcc_of_le hab']
      exact Set.Icc_subset_Icc_left hcIoo.1.le
    have hint_ac : IntervalIntegrable (deriv u) MeasureTheory.volume a' c :=
      hint'.mono_set hsub_ac
    have hint_cb : IntervalIntegrable (deriv u) MeasureTheory.volume c b' :=
      hint'.mono_set hsub_cb
    have h_ac : ∫ x in a'..c, deriv u x = u c - u a' :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcIoo.1.le
        (hcont'.mono (Set.Icc_subset_Icc_right hcIoo.2.le))
        (fun x hx ↦ hdiff' x ⟨hx.1, hx.2.trans hcIoo.2⟩ (hleft_empty x hx)) hint_ac
    have h_cb : ∫ x in c..b', deriv u x = u b' - u c := by
      refine ih c b' (F.erase c) hF_erase_card hcIoo.2.le ?_
        (hcont'.mono (Set.Icc_subset_Icc_left hcIoo.1.le)) ?_ hint_cb
      · intro d hd
        have hdF : d ∈ F := Finset.mem_of_mem_erase hd
        have hdne : d ≠ c := Finset.ne_of_mem_erase hd
        have hcle : c ≤ d := Finset.min'_le F d hdF
        exact ⟨lt_of_le_of_ne hcle hdne.symm, (hFsub d hdF).2⟩
      · intro x hx hxerase
        refine hdiff' x ⟨hcIoo.1.trans hx.1, hx.2⟩ fun hxF ↦ hxerase ?_
        exact Finset.mem_erase.mpr ⟨hx.1.ne', hxF⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cb, h_ac, h_cb]
    ring

/-- Element gradient orthogonality for piecewise-differentiable bubbles: if $u_B$ is continuous on
$[a, b]$, differentiable outside a finite set $s$ with integrable derivative, and vanishes at $a$
and $b$, then $\int_a^b u_B'(x) v_L'(x)\,dx = 0$ for every function $v_L$ that is affine on
$(a, b)$, whence $a_{[a,b]}(u_B, v_L) = -c^2 (u_B, v_L)_{[a,b]}$. -/
theorem helmholtzElemForm1D_bubble_piecewise {c a b α β : ℝ} (hab : a ≤ b)
    {uB vL : ℝ → ℝ} {s : Set ℝ} (hs : s.Finite)
    (huB_cont : ContinuousOn uB (Set.Icc a b))
    (huB_diff : ∀ x ∈ Set.Ioo a b \ s, HasDerivAt uB (deriv uB x) x)
    (huB_int : IntervalIntegrable (deriv uB) MeasureTheory.volume a b)
    (huBa : uB a = 0) (huBb : uB b = 0)
    (hvL_aff : ∀ x ∈ Set.Ioo a b, vL x = α + β * x) :
    (∫ x in a..b, deriv uB x * deriv vL x = 0) ∧
      helmholtzElemForm1D c a b uB vL = -c ^ 2 * l2InnerElem1D a b uB vL := by
  have hgrad : ∫ x in a..b, deriv uB x * deriv vL x = 0 := by
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · have hcongr : ∫ x in a..b, deriv uB x * deriv vL x =
          ∫ x in a..b, β * deriv uB x := by
        refine intervalIntegral.integral_congr_Ioo_of_le hab fun x hx ↦ ?_
        have hloc : vL =ᶠ[nhds x] fun y ↦ α + β * y :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo a b, Ioo_mem_nhds hx.1 hx.2, hvL_aff⟩
        have hdvL : deriv vL x = β := by
          rw [hloc.deriv_eq]
          have h : HasDerivAt (fun y ↦ α + β * y) β x := by
            simpa using (hasDerivAt_id x).const_mul β |>.const_add α
          exact h.deriv
        rw [hdvL, mul_comm]
      rw [hcongr, intervalIntegral.integral_const_mul,
        integral_deriv_eq_sub_of_finite_exceptions hab hs huB_cont huB_diff huB_int,
        huBa, huBb]
      ring
  refine ⟨hgrad, ?_⟩
  rw [helmholtzElemForm1D_def, hgrad, l2InnerElem1D_def]
  ring

/-- Element gradient orthogonality for $C^1$ bubbles against an affine function $x \mapsto \alpha +
\beta x$ on $[a, b]$. -/
theorem helmholtzElemForm1D_bubble_contDiff (c a b α β : ℝ) {uB : ℝ → ℝ}
    (huB : ContDiff ℝ 1 uB) (huBa : uB a = 0) (huBb : uB b = 0) :
    (∫ x in a..b, deriv uB x * deriv (fun y ↦ α + β * y) x = 0) ∧
      helmholtzElemForm1D c a b uB (fun y ↦ α + β * y) =
        -c ^ 2 * l2InnerElem1D a b uB (fun y ↦ α + β * y) := by
  have hd : deriv (fun y ↦ α + β * y) = fun _ ↦ β := by
    ext y
    have h : HasDerivAt (fun z ↦ α + β * z) β y := by
      simpa using (hasDerivAt_id y).const_mul β |>.const_add α
    exact h.deriv
  have huB_diff : Differentiable ℝ uB := (contDiff_one_iff_deriv.mp huB).1
  have hduB_cont : Continuous (deriv uB) := (contDiff_one_iff_deriv.mp huB).2
  have hgrad : ∫ x in a..b, deriv uB x * deriv (fun y ↦ α + β * y) x = 0 := by
    simp only [hd, mul_comm _ β, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ (huB_diff x))
      (hduB_cont.intervalIntegrable a b), huBa, huBb]
    ring
  refine ⟨hgrad, ?_⟩
  rw [helmholtzElemForm1D_def, hgrad, l2InnerElem1D_def]
  ring

private theorem sum_elem_integral_eq_unit {n : ℕ} (M : Mesh1D n) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 1) :
    ∑ k : Fin (n + 1), (∫ x in M.node k.castSucc..M.node k.succ, g x) =
      ∫ x in (0 : ℝ)..1, g x := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < n + 2 then M.node ⟨k, hk⟩ else 1
  have hcongr : ∑ k : Fin (n + 1), (∫ x in M.node k.castSucc..M.node k.succ, g x) =
      ∑ k : Fin (n + 1), (∫ x in f k.1..f (k.1 + 1), g x) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h0 : k.1 < n + 2 := by omega
    have h1 : k.1 + 1 < n + 2 := by omega
    simp only [f, h0, h1, ↓reduceDIte]
    rfl
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in f k..f (k + 1), g x),
    intervalIntegral.sum_integral_adjacent_intervals]
  · have hz : f 0 = 0 := by
      simp only [f, Nat.zero_lt_succ, ↓reduceDIte]
      exact M.node_zero
    have hl : f (n + 1) = 1 := by
      have hlt : n + 1 < n + 2 := by omega
      simp only [f, hlt, ↓reduceDIte]
      exact M.node_last
    rw [hz, hl]
  · intro k hk
    have h0 : k < n + 2 := by omega
    have h1 : k + 1 < n + 2 := by omega
    simp only [f, h0, h1, ↓reduceDIte]
    have hsub : Set.uIcc (M.node ⟨k, h0⟩) (M.node ⟨k + 1, h1⟩) ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.uIcc_subset_Icc (M.node_mem_Icc ⟨k, h0⟩) (M.node_mem_Icc ⟨k + 1, h1⟩)
    exact hg.mono_set hsub

/-- Additivity of the global $L^2$ inner product over the elements of a 1D mesh. -/
theorem l2Inner1D_eq_sum_elem {n : ℕ} (M : Mesh1D n) {f v : ℝ → ℝ}
    (hint : IntervalIntegrable (fun x ↦ f x * v x) MeasureTheory.volume 0 1) :
    l2Inner1D f v = ∑ k : Fin (n + 1), l2InnerElem1D (M.node k.castSucc) (M.node k.succ) f v := by
  simp only [l2Inner1D_def, l2InnerElem1D_def]
  exact (sum_elem_integral_eq_unit M hint).symm

/-- Additivity of the global 1D Helmholtz bilinear form over the elements of a 1D mesh. -/
theorem helmholtzBilin1D_eq_sum_elem {n : ℕ} (M : Mesh1D n) (c : ℝ) {u v : ℝ → ℝ}
    (hduv : IntervalIntegrable (fun x ↦ deriv u x * deriv v x) MeasureTheory.volume 0 1)
    (huv : IntervalIntegrable (fun x ↦ u x * v x) MeasureTheory.volume 0 1) :
    helmholtzBilin1D c u v =
      ∑ k : Fin (n + 1), helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ) u v := by
  simp only [helmholtzBilin1D_def, helmholtzElemForm1D_def, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [sum_elem_integral_eq_unit M hduv, sum_elem_integral_eq_unit M huv]

/-- Static condensation additivity $a(u_L + u_B, v_L) = a(u_L, v_L) + a(u_B, v_L)$ for functions
differentiable outside a finite set of mesh/breakpoint nodes. -/
theorem helmholtzElemForm1D_add_left_of_finite_exceptions (c : ℝ) {a b : ℝ} (hab : a ≤ b)
    {uL uB vL : ℝ → ℝ} {s : Set ℝ} (hs : s.Finite)
    (huL_diff : ∀ x ∈ Set.Ioo a b \ s, DifferentiableAt ℝ uL x)
    (huB_diff : ∀ x ∈ Set.Ioo a b \ s, DifferentiableAt ℝ uB x)
    (hduL : IntervalIntegrable (fun x ↦ deriv uL x * deriv vL x) MeasureTheory.volume a b)
    (hduB : IntervalIntegrable (fun x ↦ deriv uB x * deriv vL x) MeasureTheory.volume a b)
    (huL : IntervalIntegrable (fun x ↦ uL x * vL x) MeasureTheory.volume a b)
    (huB : IntervalIntegrable (fun x ↦ uB x * vL x) MeasureTheory.volume a b) :
    helmholtzElemForm1D c a b (uL + uB) vL =
      helmholtzElemForm1D c a b uL vL + helmholtzElemForm1D c a b uB vL := by
  simp only [helmholtzElemForm1D_def, Pi.add_apply, add_mul]
  have hgrad : ∫ x in a..b, deriv (uL + uB) x * deriv vL x =
      (∫ x in a..b, deriv uL x * deriv vL x) + ∫ x in a..b, deriv uB x * deriv vL x := by
    rw [← intervalIntegral.integral_add hduL hduB]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(hs.union (Set.finite_singleton b)).countable.ae_notMem MeasureTheory.volume]
      with x hx hmem
    rw [Set.uIoc_of_le hab] at hmem
    have hxIoo : x ∈ Set.Ioo a b \ s := by
      refine ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 ?_⟩, fun hxs ↦ hx (Or.inl hxs)⟩
      intro hxb
      exact hx (Or.inr hxb)
    rw [deriv_add (huL_diff x hxIoo) (huB_diff x hxIoo), add_mul]
  rw [hgrad, intervalIntegral.integral_add huL huB]
  ring

/-- Global static condensation identity $a(u_L + u_B, v_L) = a(u_L, v_L) + a(u_B, v_L)$ on $[0, 1]$
for functions differentiable outside a finite set of breakpoints. -/
theorem helmholtzBilin1D_add_left_of_finite_exceptions (c : ℝ) {uL uB vL : ℝ → ℝ}
    {s : Set ℝ} (hs : s.Finite)
    (huL_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1 \ s, DifferentiableAt ℝ uL x)
    (huB_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1 \ s, DifferentiableAt ℝ uB x)
    (hduL : IntervalIntegrable (fun x ↦ deriv uL x * deriv vL x) MeasureTheory.volume 0 1)
    (hduB : IntervalIntegrable (fun x ↦ deriv uB x * deriv vL x) MeasureTheory.volume 0 1)
    (huL : IntervalIntegrable (fun x ↦ uL x * vL x) MeasureTheory.volume 0 1)
    (huB : IntervalIntegrable (fun x ↦ uB x * vL x) MeasureTheory.volume 0 1) :
    helmholtzBilin1D c (uL + uB) vL =
      helmholtzBilin1D c uL vL + helmholtzBilin1D c uB vL :=
  helmholtzElemForm1D_add_left_of_finite_exceptions c zero_le_one hs
    huL_diff huB_diff hduL hduB huL huB

/-- Global static condensation reduction: for any mesh bubble $u_B \in V_B$ that is continuous on
$[0, 1]$ and piecewise differentiable outside a finite set $s$, and any piecewise-affine test
function $v_L \in V_L$, the bubble-to-linear coupling reduces purely to the $L^2$ mass term
$a(u_B, v_L) = -c^2 (u_B, v_L)$. -/
theorem helmholtzBilin1D_bubble_piecewise {n : ℕ} (M : Mesh1D n) (c : ℝ) {uB vL : ℝ → ℝ}
    {s : Set ℝ} (hs : s.Finite)
    (huB_cont : ContinuousOn uB (Set.Icc 0 1))
    (huB_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1 \ s, HasDerivAt uB (deriv uB x) x)
    (huB_int : IntervalIntegrable (deriv uB) MeasureTheory.volume 0 1)
    (huB_bubble : IsMeshBubble1D M uB)
    (hvL : IsPiecewiseAffine1D M vL)
    (hduBvL : IntervalIntegrable (fun x ↦ deriv uB x * deriv vL x) MeasureTheory.volume 0 1) :
    helmholtzBilin1D c uB vL = -c ^ 2 * l2Inner1D uB vL := by
  have hvL' := hvL
  rw [isPiecewiseAffine1D_def] at hvL'
  have huBvL_int : IntervalIntegrable (fun x ↦ uB x * vL x) MeasureTheory.volume 0 1 :=
    (huB_cont.mul hvL'.1).intervalIntegrable_of_Icc zero_le_one
  rw [helmholtzBilin1D_eq_sum_elem M c hduBvL huBvL_int, l2Inner1D_eq_sum_elem M huBvL_int,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨α, β, hαβ⟩ := hvL'.2 k
  have hsubIcc : Set.Icc (M.node k.castSucc) (M.node k.succ) ⊆ Set.Icc 0 1 :=
    Set.Icc_subset_Icc (M.node_mem_Icc k.castSucc).1 (M.node_mem_Icc k.succ).2
  have hsub_uIcc : Set.uIcc (M.node k.castSucc) (M.node k.succ) ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le (M.elem_le k), Set.uIcc_of_le zero_le_one]
    exact hsubIcc
  exact (helmholtzElemForm1D_bubble_piecewise (M.elem_le k) hs (huB_cont.mono hsubIcc)
    (fun x hx ↦ huB_diff x ⟨Set.Ioo_subset_Ioo (M.node_mem_Icc k.castSucc).1
      (M.node_mem_Icc k.succ).2 hx.1, hx.2⟩)
    (huB_int.mono_set hsub_uIcc) (huB_bubble k.castSucc) (huB_bubble k.succ)
    (fun x hx ↦ hαβ x (Set.Ioo_subset_Icc_self hx))).2

/-! ### Two-level basis bubbles, repaired matrix system, Erratum 1, exactness, and wave shapes -/

/-- Local affine nodal basis functions $\psi_0, \psi_1$ on an element $[a, b]$:
$\psi_0(x) = (b - x)/(b - a)$ and $\psi_1(x) = (x - a)/(b - a)$. -/
noncomputable def localShape1D (a b : ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  Fin.cases ((b - x) / (b - a)) (fun _ ↦ (x - a) / (b - a)) i

theorem localShape1D_def (a b : ℝ) (i : Fin 2) (x : ℝ) :
    localShape1D a b i x = Fin.cases ((b - x) / (b - a)) (fun _ ↦ (x - a) / (b - a)) i := by
  rfl

@[simp, grind =]
theorem localShape1D_zero (a b x : ℝ) :
    localShape1D a b 0 x = (b - x) / (b - a) := by
  rfl

@[simp, grind =]
theorem localShape1D_one (a b x : ℝ) :
    localShape1D a b 1 x = (x - a) / (b - a) := by
  rfl

theorem contDiff_localShape1D (a b : ℝ) (i : Fin 2) :
    ContDiff ℝ ⊤ (localShape1D a b i) := by
  fin_cases i
  · change ContDiff ℝ ⊤ (fun x ↦ (b - x) / (b - a))
    exact (contDiff_const.sub contDiff_id).div_const (b - a)
  · change ContDiff ℝ ⊤ (fun x ↦ (x - a) / (b - a))
    exact (contDiff_id.sub contDiff_const).div_const (b - a)

theorem localShape1D_endpoints {a b : ℝ} (hab : a ≠ b) :
    localShape1D a b 0 a = 1 ∧ localShape1D a b 0 b = 0 ∧
      localShape1D a b 1 a = 0 ∧ localShape1D a b 1 b = 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp [div_self hba]

theorem localShape1D_partition_of_unity {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    localShape1D a b 0 x + localShape1D a b 1 x = 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [localShape1D_zero, localShape1D_one]
  field_simp
  ring

theorem deriv_localShape1D_zero (a b x : ℝ) :
    deriv (localShape1D a b 0) x = -1 / (b - a) := by
  have h : HasDerivAt (fun y ↦ (b - y) / (b - a)) (-1 / (b - a)) x := by
    simpa [neg_div] using ((hasDerivAt_id x).const_sub b).div_const (b - a)
  exact h.deriv

theorem deriv_localShape1D_one (a b x : ℝ) :
    deriv (localShape1D a b 1) x = 1 / (b - a) := by
  have h : HasDerivAt (fun y ↦ (y - a) / (b - a)) (1 / (b - a)) x := by
    simpa using ((hasDerivAt_id x).sub_const a).div_const (b - a)
  exact h.deriv

theorem helmholtzOp1D_localShape1D (c a b : ℝ) (i : Fin 2) (x : ℝ) :
    helmholtzOp1D c (localShape1D a b i) x = -c ^ 2 * localShape1D a b i x := by
  fin_cases i
  · have haff : localShape1D a b 0 = fun y ↦ b / (b - a) + (-1 / (b - a)) * y := by
      ext y; simp only [localShape1D_zero]; ring
    change helmholtzOp1D c (localShape1D a b 0) x = -c ^ 2 * localShape1D a b 0 x
    rw [haff, helmholtzOp1D_affine]
  · have haff : localShape1D a b 1 = fun y ↦ -a / (b - a) + (1 / (b - a)) * y := by
      ext y; simp only [localShape1D_one]; ring
    change helmholtzOp1D c (localShape1D a b 1) x = -c ^ 2 * localShape1D a b 1 x
    rw [haff, helmholtzOp1D_affine]

/-- Exact element stiffness and mass integrals for the local affine basis functions $\psi_0,
\psi_1$ on $[a, b]$ with $a \neq b$. -/
theorem localShape1D_elem_integrals {a b : ℝ} (hab : a ≠ b) (i j : Fin 2) :
    (∫ x in a..b, deriv (localShape1D a b i) x * deriv (localShape1D a b j) x =
      (if i = j then 1 else -1) / (b - a)) ∧
    (∫ x in a..b, localShape1D a b i x * localShape1D a b j x =
      (if i = j then 2 else 1) * (b - a) / 6) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hderiv_const : ∀ k : Fin 2,
      deriv (localShape1D a b k) = fun _ ↦ (if k = 0 then -1 else 1) / (b - a) := by
    intro k
    ext x
    fin_cases k
    · simp [deriv_localShape1D_zero]
    · simp [deriv_localShape1D_one]
  refine ⟨?_, ?_⟩
  · rw [hderiv_const i, hderiv_const j]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · fin_cases i <;> fin_cases j
    · change ∫ x in a..b, localShape1D a b 0 x * localShape1D a b 0 x =
        (if (0 : Fin 2) = 0 then 2 else 1) * (b - a) / 6
      simp only [localShape1D_zero, ↓reduceIte]
      have hcont : Continuous (fun x ↦ (b - x) / (b - a) * ((b - x) / (b - a))) :=
        ((continuous_const.sub continuous_id).div_const _).mul
          ((continuous_const.sub continuous_id).div_const _)
      have hftc : ∫ x in a..b, (b - x) / (b - a) * ((b - x) / (b - a)) =
          (fun x ↦ -((b - x) * (b - x) * (b - x) / (3 * (b - a) ^ 2))) b -
            (fun x ↦ -((b - x) * (b - x) * (b - x) / (3 * (b - a) ^ 2))) a := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ -((b - x) * (b - x) * (b - x) / (3 * (b - a) ^ 2)))
          (f' := fun x ↦ (b - x) / (b - a) * ((b - x) / (b - a))) (fun x _ ↦ ?_)
          (hcont.intervalIntegrable a b)
        have hlin : HasDerivAt (fun y ↦ b - y) (-1) x := (hasDerivAt_id x).const_sub b
        have hpow := ((hlin.mul hlin).mul hlin).div_const (3 * (b - a) ^ 2) |>.neg
        convert hpow using 1
        dsimp only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply]
        field_simp
        ring
      rw [hftc]
      field_simp
      ring
    · change ∫ x in a..b, localShape1D a b 0 x * localShape1D a b 1 x =
        (if (0 : Fin 2) = 1 then 2 else 1) * (b - a) / 6
      simp only [localShape1D_zero, localShape1D_one]
      have hcont : Continuous (fun x ↦ (b - x) / (b - a) * ((x - a) / (b - a))) :=
        ((continuous_const.sub continuous_id).div_const _).mul
          ((continuous_id.sub continuous_const).div_const _)
      have hftc : ∫ x in a..b, (b - x) / (b - a) * ((x - a) / (b - a)) =
          (fun x ↦ ((x - a) * (x - a) * (3 * b - a - 2 * x)) / (6 * (b - a) ^ 2)) b -
            (fun x ↦ ((x - a) * (x - a) * (3 * b - a - 2 * x)) / (6 * (b - a) ^ 2)) a := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ ((x - a) * (x - a) * (3 * b - a - 2 * x)) / (6 * (b - a) ^ 2))
          (f' := fun x ↦ (b - x) / (b - a) * ((x - a) / (b - a))) (fun x _ ↦ ?_)
          (hcont.intervalIntegrable a b)
        have hlin : HasDerivAt (fun y ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
        have h1 := hlin.mul hlin
        have h2 : HasDerivAt (fun y ↦ 3 * b - a - 2 * y) (0 - 2 * 1) x :=
          (hasDerivAt_const x (3 * b - a)).sub ((hasDerivAt_id x).const_mul 2)
        convert (h1.mul h2).div_const (6 * (b - a) ^ 2) using 1
        dsimp only [Pi.mul_apply, Pi.div_apply]
        field_simp
        ring
      rw [hftc]
      split_ifs with h
      · exact absurd h (by decide)
      · field_simp
        ring
    · change ∫ x in a..b, localShape1D a b 1 x * localShape1D a b 0 x =
        (if (1 : Fin 2) = 0 then 2 else 1) * (b - a) / 6
      simp only [localShape1D_zero, localShape1D_one]
      have hcont : Continuous (fun x ↦ (x - a) / (b - a) * ((b - x) / (b - a))) :=
        ((continuous_id.sub continuous_const).div_const _).mul
          ((continuous_const.sub continuous_id).div_const _)
      have hftc : ∫ x in a..b, (x - a) / (b - a) * ((b - x) / (b - a)) =
          (fun x ↦ ((x - a) * (x - a) * (3 * b - a - 2 * x)) / (6 * (b - a) ^ 2)) b -
            (fun x ↦ ((x - a) * (x - a) * (3 * b - a - 2 * x)) / (6 * (b - a) ^ 2)) a := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ ((x - a) * (x - a) * (3 * b - a - 2 * x)) / (6 * (b - a) ^ 2))
          (f' := fun x ↦ (x - a) / (b - a) * ((b - x) / (b - a))) (fun x _ ↦ ?_)
          (hcont.intervalIntegrable a b)
        have hlin : HasDerivAt (fun y ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
        have h1 := hlin.mul hlin
        have h2 : HasDerivAt (fun y ↦ 3 * b - a - 2 * y) (0 - 2 * 1) x :=
          (hasDerivAt_const x (3 * b - a)).sub ((hasDerivAt_id x).const_mul 2)
        convert (h1.mul h2).div_const (6 * (b - a) ^ 2) using 1
        dsimp only [Pi.mul_apply, Pi.div_apply]
        field_simp
        ring
      change ∫ x in a..b, (x - a) / (b - a) * ((b - x) / (b - a)) = _
      rw [hftc]
      split_ifs with h
      · exact absurd h (by decide)
      · field_simp
        ring
    · change ∫ x in a..b, localShape1D a b 1 x * localShape1D a b 1 x =
        (if (1 : Fin 2) = 1 then 2 else 1) * (b - a) / 6
      simp only [localShape1D_one, ↓reduceIte]
      have hcont : Continuous (fun x ↦ (x - a) / (b - a) * ((x - a) / (b - a))) :=
        ((continuous_id.sub continuous_const).div_const _).mul
          ((continuous_id.sub continuous_const).div_const _)
      have hftc : ∫ x in a..b, (x - a) / (b - a) * ((x - a) / (b - a)) =
          (fun x ↦ (x - a) * (x - a) * (x - a) / (3 * (b - a) ^ 2)) b -
            (fun x ↦ (x - a) * (x - a) * (x - a) / (3 * (b - a) ^ 2)) a := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ (x - a) * (x - a) * (x - a) / (3 * (b - a) ^ 2))
          (f' := fun x ↦ (x - a) / (b - a) * ((x - a) / (b - a))) (fun x _ ↦ ?_)
          (hcont.intervalIntegrable a b)
        have hlin : HasDerivAt (fun y ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
        have hpow := ((hlin.mul hlin).mul hlin).div_const (3 * (b - a) ^ 2)
        convert hpow using 1
        dsimp only [Pi.mul_apply, Pi.div_apply]
        field_simp
        ring
      change ∫ x in a..b, (x - a) / (b - a) * ((x - a) / (b - a)) = _
      rw [hftc]
      field_simp
      ring

end Papers.arxiv_2011_11021
