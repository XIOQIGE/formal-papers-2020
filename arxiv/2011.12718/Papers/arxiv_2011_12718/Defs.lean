module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import PaperLib.NumericalAnalysis.AnisotropicLagrange.Domain

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Problem Setup, Characteristic Roots, and Layer Decomposition (`arXiv:2011.12718v1`, §§1–2)

Formalizes the continuous two-parameter singularly perturbed convection-diffusion-reaction boundary
value problem on the unit square `(0, 1)²` (`\eqref{eq:I-condition-1}`–`\eqref{eq:I-condition-4}`),
characteristic roots `μ₀` and `μ₁` with scaling inequalities (`\eqref{cos:conclusions-1}`–
`\eqref{cos:conclusions-2}`, `\eqref{eq:mu01-assume}`–`\eqref{eq:varepsilon12-condition}`), and
the nine-component regular/layer decomposition of Assumption 1 (`\label{eq:priori estimates of u}`).

## Main declarations
- `Papers.«arxiv-2011.12718».IsDirichletBC`, `Papers.«arxiv-2011.12718».IsZeroAtCorners`
- `Papers.«arxiv-2011.12718».TwoParamCoeffs`, `Papers.«arxiv-2011.12718».TwoParamCoeffs.pdeOp`,
  `Papers.«arxiv-2011.12718».TwoParamCoeffs.IsPDEOnOpen`,
  `Papers.«arxiv-2011.12718».TwoParamCoeffs.IsClassicalSolution`,
  `Papers.«arxiv-2011.12718».TwoParamCoeffs.IsCoerciveCoeffs`,
  `Papers.«arxiv-2011.12718».coercivityConst`,
  `Papers.«arxiv-2011.12718».supNormUnit1D`, `Papers.«arxiv-2011.12718».TwoParamCoeffs.maxB`
- `Papers.«arxiv-2011.12718».TwoParamCoeffs.charPoly`,
  `Papers.«arxiv-2011.12718».TwoParamCoeffs.charRoot0`,
  `Papers.«arxiv-2011.12718».TwoParamCoeffs.charRoot1`,
  `Papers.«arxiv-2011.12718».mu0`, `Papers.«arxiv-2011.12718».mu1`,
  `Papers.«arxiv-2011.12718».max_inv_mu0_eps1_mu1_le`,
  `Papers.«arxiv-2011.12718».eps2_mul_mu0_le`,
  `Papers.«arxiv-2011.12718».eps2_mul_rpow_eps1_mu1_le`,
  `Papers.«arxiv-2011.12718».eps1_and_eps2_le_of_inv_mu0_le`
- `Papers.«arxiv-2011.12718».reflectX`, `Papers.«arxiv-2011.12718».reflectY`,
  `Papers.«arxiv-2011.12718».NineTermDecomp`, `Papers.«arxiv-2011.12718».IsSmoothBounded`,
  `Papers.«arxiv-2011.12718».IsExpLeftBounded`, `Papers.«arxiv-2011.12718».IsExpRightBounded`,
  `Papers.«arxiv-2011.12718».IsParabolicBottomBounded`,
  `Papers.«arxiv-2011.12718».IsParabolicTopBounded`,
  `Papers.«arxiv-2011.12718».IsCorner31Bounded`, `Papers.«arxiv-2011.12718».IsCorner32Bounded`,
  `Papers.«arxiv-2011.12718».IsCorner33Bounded`, `Papers.«arxiv-2011.12718».IsCorner34Bounded`,
  `Papers.«arxiv-2011.12718».IsAssumption1Regime`,
  `Papers.«arxiv-2011.12718».NineTermDecomp.HasComponentBounds`,
  `Papers.«arxiv-2011.12718».NineTermDecomp.IsAssumption1`

## Source correspondence
- `V6-11-20.tex`: Section 1 (`\eqref{eq:I-condition-1}`–
  `\eqref{eq:I-condition-4}`) and Section 2 (`\eqref{cos:conclusions-1}`–
  `\eqref{cos:conclusions-2}`, `\eqref{eq:mu01-assume}`–`\eqref{eq:varepsilon12-condition}`,
  Assumption 1 `\label{eq:priori estimates of u}`).

## Formalization notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange Set

/-! ### 1. Boundary Conditions, Corner Compatibility, and Two-Parameter Elliptic PDE -/

section BoundaryAndPDE

/-- Homogeneous Dirichlet boundary condition `u = 0` on `unitSquareBoundary`. -/
def IsDirichletBC (u : ℝ × ℝ → ℝ) : Prop := ∀ p ∈ unitSquareBoundary, u p = 0

@[simp] theorem isDirichletBC_iff {u : ℝ × ℝ → ℝ} :
    IsDirichletBC u ↔ ∀ p ∈ unitSquareBoundary, u p = 0 := Iff.rfl

/-- Characterization of `IsDirichletBC` across the four closed edges of `[0, 1]²`. -/
theorem isDirichletBC_iff_sides {u : ℝ × ℝ → ℝ} :
    IsDirichletBC u ↔
      (∀ y ∈ Set.Icc (0 : ℝ) 1, u (0, y) = 0) ∧ (∀ y ∈ Set.Icc (0 : ℝ) 1, u (1, y) = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, u (x, 0) = 0) ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, u (x, 1) = 0) := by
  constructor
  · intro h
    exact ⟨fun y hy ↦ h _ (mk_zero_left_mem_unitSquareBoundary hy.1 hy.2),
      fun y hy ↦ h _ (mk_one_left_mem_unitSquareBoundary hy.1 hy.2),
      fun x hx ↦ h _ (mk_zero_right_mem_unitSquareBoundary hx.1 hx.2),
      fun x hx ↦ h _ (mk_one_right_mem_unitSquareBoundary hx.1 hx.2)⟩
  · rintro ⟨hl, hr, hb, ht⟩ ⟨x, y⟩ hp
    rw [mem_unitSquareBoundary_iff_sides] at hp
    rcases hp with ⟨⟨hx0, hx1, hy0, hy1⟩, rfl | rfl | rfl | rfl⟩
    exacts [hl y ⟨hy0, hy1⟩, hr y ⟨hy0, hy1⟩, hb x ⟨hx0, hx1⟩, ht x ⟨hx0, hx1⟩]

theorem IsDirichletBC.zero_left {u : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : u (0, y) = 0 := hu _ (mk_zero_left_mem_unitSquareBoundary hy0 hy1)
theorem IsDirichletBC.one_left {u : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : u (1, y) = 0 := hu _ (mk_one_left_mem_unitSquareBoundary hy0 hy1)
theorem IsDirichletBC.zero_right {u : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : u (x, 0) = 0 :=
  hu _ (mk_zero_right_mem_unitSquareBoundary hx0 hx1)
theorem IsDirichletBC.one_right {u : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : u (x, 1) = 0 := hu _ (mk_one_right_mem_unitSquareBoundary hx0 hx1)
theorem isDirichletBC_zero : IsDirichletBC 0 := fun _ _ ↦ rfl
theorem IsDirichletBC.add {u v : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) (hv : IsDirichletBC v) :
    IsDirichletBC (u + v) := fun p hp ↦ by simp [hu p hp, hv p hp]
theorem IsDirichletBC.sub {u v : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) (hv : IsDirichletBC v) :
    IsDirichletBC (u - v) := fun p hp ↦ by simp [hu p hp, hv p hp]
theorem IsDirichletBC.neg {u : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) :
    IsDirichletBC (-u) := fun p hp ↦ by simp [hu p hp]
theorem IsDirichletBC.smul (c : ℝ) {u : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) :
    IsDirichletBC (fun p ↦ c * u p) := fun p hp ↦ by simp [hu p hp]
theorem IsDirichletBC.mul_left (w : ℝ × ℝ → ℝ) {u : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) :
    IsDirichletBC (fun p ↦ w p * u p) := fun p hp ↦ by simp [hu p hp]
theorem IsDirichletBC.mul_right {u : ℝ × ℝ → ℝ} (w : ℝ × ℝ → ℝ) (hu : IsDirichletBC u) :
    IsDirichletBC (fun p ↦ u p * w p) := fun p hp ↦ by simp [hu p hp]
theorem IsDirichletBC.comp_swap {u : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) :
    IsDirichletBC (u ∘ Prod.swap) := by
  rw [isDirichletBC_iff_sides] at hu ⊢; exact ⟨hu.2.2.1, hu.2.2.2, hu.1, hu.2.1⟩
theorem IsDirichletBC.comp_reflectX {u : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) :
    IsDirichletBC (fun p : ℝ × ℝ ↦ u (1 - p.1, p.2)) := by
  rw [isDirichletBC_iff_sides] at hu ⊢
  exact ⟨fun y hy ↦ by simpa using hu.2.1 y hy, fun y hy ↦ by simpa using hu.1 y hy,
    fun x hx ↦ hu.2.2.1 (1 - x) ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩,
    fun x hx ↦ hu.2.2.2 (1 - x) ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩⟩
theorem IsDirichletBC.comp_reflectY {u : ℝ × ℝ → ℝ} (hu : IsDirichletBC u) :
    IsDirichletBC (fun p : ℝ × ℝ ↦ u (p.1, 1 - p.2)) := by
  rw [isDirichletBC_iff_sides] at hu ⊢
  exact ⟨fun y hy ↦ hu.1 (1 - y) ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩,
    fun y hy ↦ hu.2.1 (1 - y) ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩,
    fun x hx ↦ by simpa using hu.2.2.2 x hx, fun x hx ↦ by simpa using hu.2.2.1 x hx⟩
/-- Positive boundary-condition witness: `x(1 - x)y(1 - y)` vanishes on `unitSquareBoundary`. -/
theorem isDirichletBC_bubble :
    IsDirichletBC (fun p : ℝ × ℝ ↦ p.1 * (1 - p.1) * (p.2 * (1 - p.2))) := by
  rw [isDirichletBC_iff_sides]
  refine ⟨fun y _ ↦ ?_, fun y _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_⟩ <;> simp
/-- Negative boundary-condition witness: the constant function `1` fails `IsDirichletBC`. -/
theorem not_isDirichletBC_const_one : ¬IsDirichletBC (fun _ : ℝ × ℝ ↦ (1 : ℝ)) := fun h ↦ by
  have h0 := h _ origin_mem_unitSquareBoundary; norm_num at h0
/-- Corner compatibility condition `f(0, 0) = f(0, 1) = f(1, 1) = f(1, 0) = 0`. -/
def IsZeroAtCorners (f : ℝ × ℝ → ℝ) : Prop :=
  f (0, 0) = 0 ∧ f (0, 1) = 0 ∧ f (1, 1) = 0 ∧ f (1, 0) = 0
@[simp] theorem isZeroAtCorners_iff {f : ℝ × ℝ → ℝ} :
    IsZeroAtCorners f ↔ f (0, 0) = 0 ∧ f (0, 1) = 0 ∧ f (1, 1) = 0 ∧ f (1, 0) = 0 := Iff.rfl

/-- Convection and reaction coefficient functions `b(x)` and `c(x)` for
  `-ε₁ Δu + ε₂ b(x) u_x + c(x) u = f`. -/
@[ext]
structure TwoParamCoeffs where
  /-- Convection coefficient `b : ℝ → ℝ` in `ε₂ b(x) ∂_x u`. -/ b : ℝ → ℝ
  /-- Reaction coefficient `c : ℝ → ℝ` in `c(x) u`. -/ c : ℝ → ℝ
/-- Two-parameter elliptic operator `L u = -ε₁ Δu + ε₂ b(x) ∂_x u + c(x) u`. -/
def TwoParamCoeffs.pdeOp (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -ε₁ * laplacian2D u p + ε₂ * M.b p.1 * partialDerivX u p + M.c p.1 * u p
theorem TwoParamCoeffs.pdeOp_def (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    M.pdeOp ε₁ ε₂ u p =
      -ε₁ * laplacian2D u p + ε₂ * M.b p.1 * partialDerivX u p + M.c p.1 * u p := rfl
@[simp] theorem TwoParamCoeffs.pdeOp_zero (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ) (p : ℝ × ℝ) :
    M.pdeOp ε₁ ε₂ 0 p = 0 := by simp [TwoParamCoeffs.pdeOp_def]
/-- Pointwise satisfaction of `L u = f` on `unitSquareOpen`. -/
def TwoParamCoeffs.IsPDEOnOpen (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ) (f u : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ unitSquareOpen, M.pdeOp ε₁ ε₂ u p = f p
/-- Classical boundary-value solution `L u = f` on `(0, 1)²` and `u = 0` on `∂(0, 1)²`. -/
def TwoParamCoeffs.IsClassicalSolution (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ) (f u : ℝ × ℝ → ℝ) :
    Prop := M.IsPDEOnOpen ε₁ ε₂ f u ∧ IsDirichletBC u
theorem TwoParamCoeffs.isClassicalSolution_of_f_eq_pdeOp (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ)
    {u : ℝ × ℝ → ℝ} (hbc : IsDirichletBC u) :
    M.IsClassicalSolution ε₁ ε₂ (M.pdeOp ε₁ ε₂ u) u := ⟨fun _ _ ↦ rfl, hbc⟩
/-- Positive classical-solution witness: the bubble `x(1 - x)y(1 - y)` solves `L u = L(bubble)`
  with homogeneous Dirichlet boundary values. -/
theorem TwoParamCoeffs.bubble_isClassicalSolution (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ) :
    let u : ℝ × ℝ → ℝ := fun p ↦ p.1 * (1 - p.1) * (p.2 * (1 - p.2))
    M.IsClassicalSolution ε₁ ε₂ (M.pdeOp ε₁ ε₂ u) u :=
  M.isClassicalSolution_of_f_eq_pdeOp ε₁ ε₂ isDirichletBC_bubble
/-- Negative classical-solution witness: constant `1` is never a classical solution. -/
theorem TwoParamCoeffs.const_one_not_isClassicalSolution (M : TwoParamCoeffs) (ε₁ ε₂ : ℝ)
    (f : ℝ × ℝ → ℝ) : ¬M.IsClassicalSolution ε₁ ε₂ f (fun _ ↦ 1) :=
  fun h ↦ not_isDirichletBC_const_one h.2
/-- Coercivity conditions on `[0, 1]`: `b(x) ≥ λ > 0`, `c(x) ≥ β > 0`, and
  `c(x) - (1/2) ε₂ b'(x) ≥ γ > 0`. -/
def TwoParamCoeffs.IsCoerciveCoeffs (M : TwoParamCoeffs) (lam beta gamma ε₂ : ℝ) : Prop :=
  0 < lam ∧ 0 < beta ∧ 0 < gamma ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      lam ≤ M.b x ∧ beta ≤ M.c x ∧ gamma ≤ M.c x - (1 / 2 : ℝ) * ε₂ * deriv M.b x
@[simp] theorem TwoParamCoeffs.isCoerciveCoeffs_iff {M : TwoParamCoeffs}
    {lam beta gamma ε₂ : ℝ} :
    M.IsCoerciveCoeffs lam beta gamma ε₂ ↔
      0 < lam ∧ 0 < beta ∧ 0 < gamma ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          lam ≤ M.b x ∧ beta ≤ M.c x ∧ gamma ≤ M.c x - (1 / 2 : ℝ) * ε₂ * deriv M.b x := Iff.rfl
theorem TwoParamCoeffs.IsCoerciveCoeffs.lam_pos {M : TwoParamCoeffs} {lam beta gamma ε₂ : ℝ}
    (h : M.IsCoerciveCoeffs lam beta gamma ε₂) : 0 < lam := h.1
theorem TwoParamCoeffs.IsCoerciveCoeffs.beta_pos {M : TwoParamCoeffs} {lam beta gamma ε₂ : ℝ}
    (h : M.IsCoerciveCoeffs lam beta gamma ε₂) : 0 < beta := h.2.1
theorem TwoParamCoeffs.IsCoerciveCoeffs.gamma_pos {M : TwoParamCoeffs} {lam beta gamma ε₂ : ℝ}
    (h : M.IsCoerciveCoeffs lam beta gamma ε₂) : 0 < gamma := h.2.2.1
theorem TwoParamCoeffs.IsCoerciveCoeffs.lam_le_b {M : TwoParamCoeffs} {lam beta gamma ε₂ : ℝ}
    (h : M.IsCoerciveCoeffs lam beta gamma ε₂) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    lam ≤ M.b x := (h.2.2.2 x hx).1
theorem TwoParamCoeffs.IsCoerciveCoeffs.beta_le_c {M : TwoParamCoeffs} {lam beta gamma ε₂ : ℝ}
    (h : M.IsCoerciveCoeffs lam beta gamma ε₂) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    beta ≤ M.c x := (h.2.2.2 x hx).2.1
theorem TwoParamCoeffs.IsCoerciveCoeffs.gamma_le_skew {M : TwoParamCoeffs}
    {lam beta gamma ε₂ : ℝ} (h : M.IsCoerciveCoeffs lam beta gamma ε₂)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    gamma ≤ M.c x - (1 / 2 : ℝ) * ε₂ * deriv M.b x := (h.2.2.2 x hx).2.2
/-- Energy-norm coercivity constant `min 1 γ`. -/
def coercivityConst (gamma : ℝ) : ℝ := min 1 gamma
theorem coercivityConst_pos {gamma : ℝ} (hgamma : 0 < gamma) : 0 < coercivityConst gamma :=
  lt_min zero_lt_one hgamma
/-- Constant positive coefficients `(b = 1, c = 1)` satisfy `IsCoerciveCoeffs 1 1 1 ε₂`. -/
theorem const_one_isCoerciveCoeffs (ε₂ : ℝ) :
    ({ b := fun _ ↦ (1 : ℝ), c := fun _ ↦ (1 : ℝ) } : TwoParamCoeffs).IsCoerciveCoeffs
      1 1 1 ε₂ := ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun _ _ ↦ by simp⟩
/-- Uniform supremum norm `‖g‖_∞ = sup_{x ∈ [0, 1]} |g(x)|` on the unit interval. -/
def supNormUnit1D (g : ℝ → ℝ) : ℝ := sSup ((fun x ↦ |g x|) '' Set.Icc (0 : ℝ) 1)
/-- Maximum convection coefficient `b_* = sup_{x ∈ [0, 1]} b(x)` on `[0, 1]`. -/
def TwoParamCoeffs.maxB (M : TwoParamCoeffs) : ℝ := sSup (M.b '' Set.Icc (0 : ℝ) 1)
theorem TwoParamCoeffs.le_maxB {M : TwoParamCoeffs} (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : M.b x ≤ M.maxB :=
  le_csSup (isCompact_Icc.image_of_continuousOn hb).bddAbove ⟨x, hx, rfl⟩
theorem TwoParamCoeffs.maxB_le_of_forall_le {M : TwoParamCoeffs} {U : ℝ}
    (hU : ∀ x ∈ Set.Icc (0 : ℝ) 1, M.b x ≤ U) : M.maxB ≤ U :=
  csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image M.b) (by rintro _ ⟨x, hx, rfl⟩; exact hU x hx)
theorem TwoParamCoeffs.lam_le_maxB {M : TwoParamCoeffs} {lam beta gamma ε₂ : ℝ}
    (hco : M.IsCoerciveCoeffs lam beta gamma ε₂) (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1)) :
    lam ≤ M.maxB :=
  (hco.lam_le_b ⟨le_rfl, zero_le_one⟩).trans (M.le_maxB hb ⟨le_rfl, zero_le_one⟩)
theorem abs_le_supNormUnit1D {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |g x| ≤ supNormUnit1D g :=
  le_csSup (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove ⟨x, hx, rfl⟩
theorem beta_le_supNormUnit1D_c {M : TwoParamCoeffs} {lam beta gamma ε₂ : ℝ}
    (hco : M.IsCoerciveCoeffs lam beta gamma ε₂) (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) :
    beta ≤ supNormUnit1D M.c :=
  (hco.beta_le_c ⟨le_rfl, zero_le_one⟩).trans
    ((le_abs_self _).trans (abs_le_supNormUnit1D hc ⟨le_rfl, zero_le_one⟩))

end BoundaryAndPDE

/-! ### 2. Characteristic Roots and Scaling Inequalities -/

section CharRoots

/-- Characteristic polynomial `-ε₁ g² + ε₂ b(x) g + c(x)` of the 1D convection-reaction
  principal part. -/
def TwoParamCoeffs.charPoly (M : TwoParamCoeffs) (ε₁ ε₂ x g : ℝ) : ℝ :=
  -ε₁ * g ^ 2 + ε₂ * M.b x * g + M.c x

/-- Negative characteristic root `g₀(x) < 0` solving `charPoly ε₁ ε₂ x g₀ = 0`. -/
def TwoParamCoeffs.charRoot0 (M : TwoParamCoeffs) (ε₁ ε₂ x : ℝ) : ℝ :=
  (ε₂ * M.b x - Real.sqrt ((ε₂ * M.b x) ^ 2 + 4 * ε₁ * M.c x)) / (2 * ε₁)

/-- Positive characteristic root `g₁(x) > 0` solving `charPoly ε₁ ε₂ x g₁ = 0`. -/
def TwoParamCoeffs.charRoot1 (M : TwoParamCoeffs) (ε₁ ε₂ x : ℝ) : ℝ :=
  (ε₂ * M.b x + Real.sqrt ((ε₂ * M.b x) ^ 2 + 4 * ε₁ * M.c x)) / (2 * ε₁)

private lemma charPoly_root_aux (eps a c s : ℝ) (heps : eps ≠ 0) (hs : s ^ 2 = a ^ 2 + 4 * eps * c)
    (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    -eps * ((a + sgn * s) / (2 * eps)) ^ 2 + a * ((a + sgn * s) / (2 * eps)) + c = 0 := by
  calc
    -eps * ((a + sgn * s) / (2 * eps)) ^ 2 + a * ((a + sgn * s) / (2 * eps)) + c
        = (a ^ 2 + 4 * eps * c - sgn ^ 2 * s ^ 2) / (4 * eps) := by
      field_simp [heps]
      ring
    _ = 0 := by rw [hsgn, hs]; ring

theorem TwoParamCoeffs.charPoly_charRoot0 (M : TwoParamCoeffs) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (ε₂ x : ℝ) (hc : 0 ≤ M.c x) : M.charPoly ε₁ ε₂ x (M.charRoot0 ε₁ ε₂ x) = 0 := by
  have hsq : Real.sqrt ((ε₂ * M.b x) ^ 2 + 4 * ε₁ * M.c x) ^ 2 =
      (ε₂ * M.b x) ^ 2 + 4 * ε₁ * M.c x := Real.sq_sqrt (by positivity)
  simpa [TwoParamCoeffs.charPoly, TwoParamCoeffs.charRoot0, sub_eq_add_neg, neg_one_mul] using
    charPoly_root_aux ε₁ (ε₂ * M.b x) (M.c x) _ hε₁.ne' hsq (-1) (by norm_num)
theorem TwoParamCoeffs.charPoly_charRoot1 (M : TwoParamCoeffs) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (ε₂ x : ℝ) (hc : 0 ≤ M.c x) : M.charPoly ε₁ ε₂ x (M.charRoot1 ε₁ ε₂ x) = 0 := by
  have hsq : Real.sqrt ((ε₂ * M.b x) ^ 2 + 4 * ε₁ * M.c x) ^ 2 =
      (ε₂ * M.b x) ^ 2 + 4 * ε₁ * M.c x := Real.sq_sqrt (by positivity)
  simpa [TwoParamCoeffs.charPoly, TwoParamCoeffs.charRoot1] using
    charPoly_root_aux ε₁ (ε₂ * M.b x) (M.c x) _ hε₁.ne' hsq 1 (by norm_num)
private lemma abs_lt_sqrt_sq_add {a r : ℝ} (hr : 0 < r) : |a| < Real.sqrt (a ^ 2 + r) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ hr)
theorem TwoParamCoeffs.charRoot0_neg (M : TwoParamCoeffs) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (ε₂ x : ℝ) (hc : 0 < M.c x) : M.charRoot0 ε₁ ε₂ x < 0 := by
  unfold TwoParamCoeffs.charRoot0
  have hlt := abs_lt_sqrt_sq_add (a := ε₂ * M.b x) (by positivity : 0 < 4 * ε₁ * M.c x)
  exact div_neg_of_neg_of_pos (by linarith [le_abs_self (ε₂ * M.b x)]) (by positivity)
theorem TwoParamCoeffs.charRoot1_pos (M : TwoParamCoeffs) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (ε₂ x : ℝ) (hc : 0 < M.c x) : 0 < M.charRoot1 ε₁ ε₂ x := by
  unfold TwoParamCoeffs.charRoot1
  have hlt := abs_lt_sqrt_sq_add (a := ε₂ * M.b x) (by positivity : 0 < 4 * ε₁ * M.c x)
  exact div_pos (by linarith [neg_abs_le (ε₂ * M.b x)]) (by positivity)

/-- Exponential layer decay parameter `μ₀ = (-ε₂ b_* + √(ε₂² b_*² + 4 ε₁ β)) / (2 ε₁)`. -/
def mu0 (bStar beta ε₁ ε₂ : ℝ) : ℝ :=
  (-ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta)) / (2 * ε₁)
/-- Exponential layer decay parameter `μ₁ = (ε₂ λ + √(ε₂² λ² + 4 ε₁ β)) / (2 ε₁)`. -/
def mu1 (lam beta ε₁ ε₂ : ℝ) : ℝ :=
  (ε₂ * lam + Real.sqrt ((ε₂ * lam) ^ 2 + 4 * ε₁ * beta)) / (2 * ε₁)
theorem mu0_def (bStar beta ε₁ ε₂ : ℝ) :
    mu0 bStar beta ε₁ ε₂ =
      (-ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta)) / (2 * ε₁) := rfl
theorem mu1_def (lam beta ε₁ ε₂ : ℝ) :
    mu1 lam beta ε₁ ε₂ =
      (ε₂ * lam + Real.sqrt ((ε₂ * lam) ^ 2 + 4 * ε₁ * beta)) / (2 * ε₁) := rfl
/-- Rationalized form of `mu0` avoiding catastrophic cancellation for small `ε₁`. -/
theorem mu0_eq_div {bStar beta ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hbeta : 0 < beta) :
    mu0 bStar beta ε₁ ε₂ =
      2 * beta / (ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta)) := by
  have hden : 0 < ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta) := by
    linarith [neg_abs_le (ε₂ * bStar), abs_lt_sqrt_sq_add (a := ε₂ * bStar)
      (by positivity : 0 < 4 * ε₁ * beta)]
  have hsq : Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta) ^ 2 =
      (ε₂ * bStar) ^ 2 + 4 * ε₁ * beta := Real.sq_sqrt (by positivity)
  unfold mu0; rw [div_eq_div_iff (by positivity) hden.ne']
  calc (-ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta)) *
        (ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta))
      = Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta) ^ 2 - (ε₂ * bStar) ^ 2 := by ring
    _ = 2 * beta * (2 * ε₁) := by rw [hsq]; ring
theorem inv_mu0_eq {bStar beta ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hbeta : 0 < beta) :
    (mu0 bStar beta ε₁ ε₂)⁻¹ =
      (ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta)) / (2 * beta) := by
  rw [mu0_eq_div hε₁ hbeta, inv_div]
theorem mu0_pos {bStar beta ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hbeta : 0 < beta) :
    0 < mu0 bStar beta ε₁ ε₂ := by
  rw [mu0_eq_div hε₁ hbeta]
  have hlt := abs_lt_sqrt_sq_add (a := ε₂ * bStar) (by positivity : 0 < 4 * ε₁ * beta)
  exact div_pos (by positivity) (by linarith [neg_abs_le (ε₂ * bStar)])
theorem mu1_pos {lam beta ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hbeta : 0 < beta) :
    0 < mu1 lam beta ε₁ ε₂ := by
  unfold mu1
  have hlt := abs_lt_sqrt_sq_add (a := ε₂ * lam) (by positivity : 0 < 4 * ε₁ * beta)
  exact div_pos (by linarith [neg_abs_le (ε₂ * lam)]) (by positivity)
private lemma neg_add_sqrt_sq_add_antitone {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b) :
    -b + Real.sqrt (b ^ 2 + r) ≤ -a + Real.sqrt (a ^ 2 + r) := by
  have ha : 0 < a + Real.sqrt (a ^ 2 + r) := by
    linarith [neg_abs_le a, abs_lt_sqrt_sq_add (a := a) hr]
  have hb : 0 < b + Real.sqrt (b ^ 2 + r) := by
    linarith [neg_abs_le b, abs_lt_sqrt_sq_add (a := b) hr]
  have hadd : a + Real.sqrt (a ^ 2 + r) ≤ b + Real.sqrt (b ^ 2 + r) := by
    by_cases hsign : a + b ≤ 0
    · nlinarith [Real.sqrt_nonneg (a ^ 2 + r), Real.sqrt_nonneg (b ^ 2 + r),
        Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + r), Real.sq_sqrt (by positivity : 0 ≤ b ^ 2 + r)]
    · have hab_pos : 0 < a + b := lt_of_not_ge hsign
      linarith [Real.sqrt_le_sqrt (by nlinarith : a ^ 2 + r ≤ b ^ 2 + r)]
  have hmul : (-b + Real.sqrt (b ^ 2 + r)) * (b + Real.sqrt (b ^ 2 + r)) = r := by
    have hs := Real.sq_sqrt (by positivity : 0 ≤ b ^ 2 + r); nlinarith
  have hmul_a : (-a + Real.sqrt (a ^ 2 + r)) * (a + Real.sqrt (a ^ 2 + r)) = r := by
    have hs := Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + r); nlinarith
  rw [eq_div_of_mul_eq hb.ne' hmul, eq_div_of_mul_eq ha.ne' hmul_a]
  exact div_le_div_of_nonneg_left hr.le ha hadd
/-- Comparison `μ₀ ≤ -g₀(x)` on `[0, 1]` under coercivity and `b ∈ C([0, 1])`. -/
theorem mu0_le_neg_charRoot0 {M : TwoParamCoeffs} {lam beta gamma ε₁ ε₂ x : ℝ}
    (hco : M.IsCoerciveCoeffs lam beta gamma ε₂) (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mu0 M.maxB beta ε₁ ε₂ ≤ -M.charRoot0 ε₁ ε₂ x := by
  have hbx : M.b x ≤ M.maxB := M.le_maxB hb hx
  have hcx : beta ≤ M.c x := hco.beta_le_c hx
  have hbeta : 0 < beta := hco.beta_pos
  have h1 :
      -ε₂ * M.maxB + Real.sqrt ((ε₂ * M.maxB) ^ 2 + 4 * ε₁ * beta) ≤
        -ε₂ * M.b x + Real.sqrt ((ε₂ * M.b x) ^ 2 + 4 * ε₁ * beta) := by
    simpa [neg_mul] using neg_add_sqrt_sq_add_antitone (by positivity : 0 < 4 * ε₁ * beta)
      (mul_le_mul_of_nonneg_left hbx hε₂)
  have h2 :
      -ε₂ * M.b x + Real.sqrt ((ε₂ * M.b x) ^ 2 + 4 * ε₁ * beta) ≤
        -ε₂ * M.b x + Real.sqrt ((ε₂ * M.b x) ^ 2 + 4 * ε₁ * M.c x) := by gcongr
  unfold mu0 TwoParamCoeffs.charRoot0; rw [← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
/-- Comparison `μ₁ ≤ g₁(x)` on `[0, 1]` under coercivity. -/
theorem mu1_le_charRoot1 {M : TwoParamCoeffs} {lam beta gamma ε₁ ε₂ x : ℝ}
    (hco : M.IsCoerciveCoeffs lam beta gamma ε₂) (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : mu1 lam beta ε₁ ε₂ ≤ M.charRoot1 ε₁ ε₂ x := by
  have hlam0 : 0 ≤ lam := hco.lam_pos.le
  have hbx : lam ≤ M.b x := hco.lam_le_b hx
  have hcx : beta ≤ M.c x := hco.beta_le_c hx
  unfold mu1 TwoParamCoeffs.charRoot1; gcongr
/-- Ordering `μ₀ ≤ μ₁` when `0 < ε₁`, `0 ≤ ε₂`, `0 < λ ≤ b_*`, and `0 < β`. -/
theorem mu0_le_mu1 {bStar lam beta ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    (hlam : 0 < lam) (hlb : lam ≤ bStar) (hbeta : 0 < beta) :
    mu0 bStar beta ε₁ ε₂ ≤ mu1 lam beta ε₁ ε₂ := by
  have h1 : -ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta) ≤
      Real.sqrt (4 * ε₁ * beta) := by
    simpa using neg_add_sqrt_sq_add_antitone (by positivity : 0 < 4 * ε₁ * beta)
      (mul_nonneg hε₂ (hlam.le.trans hlb))
  have h2 :
      Real.sqrt (4 * ε₁ * beta) ≤ ε₂ * lam + Real.sqrt ((ε₂ * lam) ^ 2 + 4 * ε₁ * beta) := by
    have hsq : 4 * ε₁ * beta ≤ (ε₂ * lam) ^ 2 + 4 * ε₁ * beta := le_add_of_nonneg_left (sq_nonneg _)
    linarith [Real.sqrt_le_sqrt hsq, mul_nonneg hε₂ hlam.le]
  unfold mu0 mu1; exact div_le_div_of_nonneg_right (h1.trans h2) (by positivity)
private lemma sqrt_sq_add_four_le {t eps beta : ℝ} (ht : 0 ≤ t) (heps : 0 ≤ eps)
    (hbeta : 0 ≤ beta) :
    Real.sqrt (t ^ 2 + 4 * eps * beta) ≤ t + 2 * Real.sqrt eps * Real.sqrt beta := by
  have heq : t ^ 2 + 4 * eps * beta = t ^ 2 + (2 * Real.sqrt eps * Real.sqrt beta) ^ 2 := by
    calc t ^ 2 + 4 * eps * beta
        = t ^ 2 + 4 * (Real.sqrt eps) ^ 2 * (Real.sqrt beta) ^ 2 := by
          rw [Real.sq_sqrt heps, Real.sq_sqrt hbeta]
      _ = t ^ 2 + (2 * Real.sqrt eps * Real.sqrt beta) ^ 2 := by ring
  have hcross : 0 ≤ 4 * t * Real.sqrt eps * Real.sqrt beta := by positivity
  have hle : t ^ 2 + (2 * Real.sqrt eps * Real.sqrt beta) ^ 2 ≤
      (t + 2 * Real.sqrt eps * Real.sqrt beta) ^ 2 := by
    linarith [show (t + 2 * Real.sqrt eps * Real.sqrt beta) ^ 2 =
      t ^ 2 + (2 * Real.sqrt eps * Real.sqrt beta) ^ 2 + 4 * t * Real.sqrt eps * Real.sqrt beta
      by ring]
  rw [heq, ← Real.sqrt_sq (by positivity : 0 ≤ t + 2 * Real.sqrt eps * Real.sqrt beta)]
  exact Real.sqrt_le_sqrt hle
private lemma mul_le_sqrt_sq_add_four (t r : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    t ≤ Real.sqrt (t ^ 2 + r) :=
  (Real.sqrt_sq ht).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right hr))
private lemma mu_upper_bound {t eps beta : ℝ} (ht : 0 ≤ t) (heps : 0 < eps) (hbeta : 0 < beta) :
    (t + Real.sqrt (t ^ 2 + 4 * eps * beta)) / 2 ≤ t + Real.sqrt eps * Real.sqrt beta := by
  have hrad := sqrt_sq_add_four_le ht heps.le hbeta.le
  exact (div_le_div_of_nonneg_right (by linarith :
    t + Real.sqrt (t ^ 2 + 4 * eps * beta) ≤ 2 * (t + Real.sqrt eps * Real.sqrt beta))
    (by positivity : 0 ≤ (2 : ℝ))).trans_eq (by ring)

/-- Quantitative bound `\eqref{cos:conclusions-1}`:
  `max μ₀⁻¹ (ε₁ μ₁) ≤ (max (b_* / β) λ + max (√β)⁻¹ (√β)) * (ε₂ + √ε₁)`. -/
theorem max_inv_mu0_eps1_mu1_le {bStar lam beta ε₁ ε₂ : ℝ}
    (hb : 0 < bStar) (hlam : 0 < lam) (hbeta : 0 < beta) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    max (mu0 bStar beta ε₁ ε₂)⁻¹ (ε₁ * mu1 lam beta ε₁ ε₂) ≤
      (max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta)) * (ε₂ + Real.sqrt ε₁) := by
  have hsb : 0 < Real.sqrt beta := Real.sqrt_pos.mpr hbeta
  have h0 := mu_upper_bound (t := ε₂ * bStar) (by positivity) hε₁ hbeta
  have hmu0 : (mu0 bStar beta ε₁ ε₂)⁻¹ ≤
      (bStar / beta) * ε₂ + (Real.sqrt beta)⁻¹ * Real.sqrt ε₁ := by
    rw [inv_mu0_eq hε₁ hbeta, show (ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta)) /
      (2 * beta) = ((ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta)) / 2) / beta by
        ring]
    refine (div_le_div_of_nonneg_right h0 hbeta.le).trans_eq ?_
    have hsq : Real.sqrt beta * Real.sqrt beta = beta := Real.mul_self_sqrt hbeta.le
    calc (ε₂ * bStar + Real.sqrt ε₁ * Real.sqrt beta) / beta
        = (bStar / beta) * ε₂ + Real.sqrt ε₁ * Real.sqrt beta / beta := by field_simp [hbeta.ne']
      _ = (bStar / beta) * ε₂ + (Real.sqrt beta)⁻¹ * Real.sqrt ε₁ := by
        have hterm : Real.sqrt ε₁ * Real.sqrt beta / beta = (Real.sqrt beta)⁻¹ * Real.sqrt ε₁ := by
          calc Real.sqrt ε₁ * Real.sqrt beta / beta
              = Real.sqrt ε₁ * Real.sqrt beta / (Real.sqrt beta * Real.sqrt beta) := by rw [hsq]
            _ = (Real.sqrt beta)⁻¹ * Real.sqrt ε₁ := by field_simp [hsb.ne']
        rw [hterm]
  have h1 := mu_upper_bound (t := ε₂ * lam) (by positivity) hε₁ hbeta
  have hmu1 : ε₁ * mu1 lam beta ε₁ ε₂ ≤ lam * ε₂ + Real.sqrt beta * Real.sqrt ε₁ := by
    unfold mu1
    rw [show ε₁ * ((ε₂ * lam + Real.sqrt ((ε₂ * lam) ^ 2 + 4 * ε₁ * beta)) / (2 * ε₁)) =
      (ε₂ * lam + Real.sqrt ((ε₂ * lam) ^ 2 + 4 * ε₁ * beta)) / 2 by field_simp [hε₁.ne']]
    linarith
  set A := max (bStar / beta) lam; set B := max (Real.sqrt beta)⁻¹ (Real.sqrt beta)
  have hA0 : 0 ≤ A := le_trans (div_nonneg hb.le hbeta.le) (le_max_left _ _)
  have hB0 : 0 ≤ B := le_trans (Real.sqrt_nonneg beta) (le_max_right _ _)
  refine max_le ?_ ?_
  · have h : (bStar / beta) * ε₂ + (Real.sqrt beta)⁻¹ * Real.sqrt ε₁ ≤ A * ε₂ + B * Real.sqrt ε₁ :=
      by gcongr; exacts [le_max_left _ _, le_max_left _ _]
    exact hmu0.trans (h.trans (by nlinarith [hA0, hB0, hε₂.le, Real.sqrt_nonneg ε₁]))
  · have h : lam * ε₂ + Real.sqrt beta * Real.sqrt ε₁ ≤ A * ε₂ + B * Real.sqrt ε₁ :=
      by gcongr; exacts [le_max_right _ _, le_max_right _ _]
    exact hmu1.trans (h.trans (by nlinarith [hA0, hB0, hε₂.le, Real.sqrt_nonneg ε₁]))

/-- Existential form of `\eqref{cos:conclusions-1}` with a positive constant independent of
  `ε₁, ε₂`. -/
theorem exists_const_cos_conclusions_1 {bStar lam beta : ℝ}
    (hb : 0 < bStar) (hlam : 0 < lam) (hbeta : 0 < beta) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → 0 < ε₂ →
      max (mu0 bStar beta ε₁ ε₂)⁻¹ (ε₁ * mu1 lam beta ε₁ ε₂) ≤ C * (ε₂ + Real.sqrt ε₁) := by
  refine ⟨max (bStar / beta) lam + max (Real.sqrt beta)⁻¹ (Real.sqrt beta), ?_,
    fun hε₁ hε₂ ↦ max_inv_mu0_eps1_mu1_le hb hlam hbeta hε₁ hε₂⟩
  linarith [lt_of_lt_of_le (div_pos hb hbeta) (le_max_left (bStar / beta) lam),
    lt_of_lt_of_le (Real.sqrt_pos.mpr hbeta) (le_max_right (Real.sqrt beta)⁻¹ (Real.sqrt beta))]

/-- First part of `\eqref{cos:conclusions-2}`: `ε₂ μ₀ ≤ λ⁻¹ ‖c‖_∞`. -/
theorem eps2_mul_mu0_le {M : TwoParamCoeffs} {lam beta gamma ε₁ ε₂ : ℝ}
    (hco : M.IsCoerciveCoeffs lam beta gamma ε₂) (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ε₂ * mu0 M.maxB beta ε₁ ε₂ ≤ lam⁻¹ * supNormUnit1D M.c := by
  have hlam : 0 < lam := hco.lam_pos; have hbeta : 0 < beta := hco.beta_pos
  have hlb : lam ≤ M.maxB := M.lam_le_maxB hco hb
  have hbpos : 0 < M.maxB := hlam.trans_le hlb
  have hsqrt :=
    mul_le_sqrt_sq_add_four (ε₂ * M.maxB) (4 * ε₁ * beta) (by positivity) (by positivity)
  have hle1 : ε₂ * mu0 M.maxB beta ε₁ ε₂ ≤ (2 * ε₂ * beta) / (2 * ε₂ * M.maxB) := by
    rw [mu0_eq_div hε₁ hbeta,
      show ε₂ * (2 * beta / (ε₂ * M.maxB + Real.sqrt ((ε₂ * M.maxB) ^ 2 + 4 * ε₁ * beta))) =
        (2 * ε₂ * beta) / (ε₂ * M.maxB + Real.sqrt ((ε₂ * M.maxB) ^ 2 + 4 * ε₁ * beta)) by ring,
      show 2 * ε₂ * M.maxB = 2 * (ε₂ * M.maxB) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hle2 : (2 * ε₂ * beta) / (2 * ε₂ * M.maxB) = beta / M.maxB := by
    field_simp [hε₂.ne', hbpos.ne']
  have hle3 : beta / M.maxB ≤ lam⁻¹ * supNormUnit1D M.c := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul (inv_anti₀ hlam hlb) (beta_le_supNormUnit1D_c hco hc) hbeta.le
      (inv_nonneg.mpr hlam.le)
  exact hle1.trans (hle2.le.trans hle3)

/-- Second part of `\eqref{cos:conclusions-2}`:
  `ε₂ (ε₁ μ₁)^(-1/2) ≤ λ^(-1/2) ε₂^(1/2)`. -/
theorem eps2_mul_rpow_eps1_mu1_le {lam beta ε₁ ε₂ : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ε₂ * (ε₁ * mu1 lam beta ε₁ ε₂) ^ (-(1 / 2 : ℝ)) ≤
      lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) := by
  have hle_prod : ε₂ * lam ≤ ε₁ * mu1 lam beta ε₁ ε₂ := by
    unfold mu1
    rw [show ε₁ * ((ε₂ * lam + Real.sqrt ((ε₂ * lam) ^ 2 + 4 * ε₁ * beta)) / (2 * ε₁)) =
      (ε₂ * lam + Real.sqrt ((ε₂ * lam) ^ 2 + 4 * ε₁ * beta)) / 2 by field_simp [hε₁.ne']]
    linarith [mul_le_sqrt_sq_add_four (ε₂ * lam) (4 * ε₁ * beta) (by positivity) (by positivity)]
  have hrpow :
      (ε₁ * mu1 lam beta ε₁ ε₂) ^ (-(1 / 2 : ℝ)) ≤ (ε₂ * lam) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (mul_pos hε₁ (mu1_pos hε₁ hbeta)).le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hle_prod (by norm_num))
  have hmul : ε₂ * (ε₂ * lam) ^ (-(1 / 2 : ℝ)) = lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow hε₂.le hlam.le]
    have hε2_eq : ε₂ * ε₂ ^ (-(1 / 2 : ℝ)) = ε₂ ^ (1 / 2 : ℝ) := by
      calc ε₂ * ε₂ ^ (-(1 / 2 : ℝ)) = ε₂ ^ (1 : ℝ) * ε₂ ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = ε₂ ^ (1 + -(1 / 2 : ℝ)) := (Real.rpow_add hε₂ _ _).symm
        _ = ε₂ ^ (1 / 2 : ℝ) := by norm_num
    calc ε₂ * (ε₂ ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 / 2 : ℝ)))
        = (ε₂ * ε₂ ^ (-(1 / 2 : ℝ))) * lam ^ (-(1 / 2 : ℝ)) := by ring
      _ = lam ^ (-(1 / 2 : ℝ)) * ε₂ ^ (1 / 2 : ℝ) := by rw [hε2_eq, mul_comm]
  exact (mul_le_mul_of_nonneg_left hrpow hε₂.le).trans_eq hmul

/-- Existential form of `\eqref{cos:conclusions-2}` with positive constants independent of
  `ε₁, ε₂`. -/
theorem exists_const_cos_conclusions_2 {M : TwoParamCoeffs} {lam beta gamma ε₂ : ℝ}
    (hco : M.IsCoerciveCoeffs lam beta gamma ε₂) (hb : ContinuousOn M.b (Set.Icc (0 : ℝ) 1))
    (hc : ContinuousOn M.c (Set.Icc (0 : ℝ) 1)) (hε₂ : 0 < ε₂) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {ε₁ : ℝ}, 0 < ε₁ →
      ε₂ * mu0 M.maxB beta ε₁ ε₂ ≤ C₁ ∧
        ε₂ * (ε₁ * mu1 lam beta ε₁ ε₂) ^ (-(1 / 2 : ℝ)) ≤ C₂ * ε₂ ^ (1 / 2 : ℝ) :=
  ⟨lam⁻¹ * supNormUnit1D M.c,
    mul_pos (inv_pos.mpr hco.lam_pos) (hco.beta_pos.trans_le (beta_le_supNormUnit1D_c hco hc)),
    lam ^ (-(1 / 2 : ℝ)), Real.rpow_pos_of_pos hco.lam_pos _,
    fun hε₁ ↦ ⟨eps2_mul_mu0_le hco hb hc hε₁ hε₂,
      eps2_mul_rpow_eps1_mu1_le hco.lam_pos hco.beta_pos hε₁ hε₂⟩⟩

/-- Implication `\eqref{eq:mu01-assume}` `⟹` `\eqref{eq:varepsilon12-condition}`:
  from `μ₀⁻¹ ≤ N⁻¹` follow `ε₁ ≤ β N⁻²` and `ε₂ ≤ (β / b_*) N⁻¹`. -/
theorem eps1_and_eps2_le_of_inv_mu0_le {bStar beta ε₁ ε₂ : ℝ} {N : ℕ}
    (hb : 0 < bStar) (hbeta : 0 < beta) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hN : 0 < N)
    (hmu : (mu0 bStar beta ε₁ ε₂)⁻¹ ≤ (N : ℝ)⁻¹) :
    ε₁ ≤ beta * (N : ℝ) ^ (-2 : ℤ) ∧ ε₂ ≤ (beta / bStar) * (N : ℝ) ^ (-1 : ℤ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [inv_mu0_eq hε₁ hbeta] at hmu
  have hsum : ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta) ≤ 2 * beta / N := by
    have hmul := mul_le_mul_of_nonneg_right hmu (by positivity : 0 ≤ 2 * beta)
    rwa [show (ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta)) / (2 * beta) * (2 * beta)
      = ε₂ * bStar + Real.sqrt ((ε₂ * bStar) ^ 2 + 4 * ε₁ * beta) by field_simp [hbeta.ne'],
      show (N : ℝ)⁻¹ * (2 * beta) = 2 * beta / N by ring] at hmul
  have hsqrt := mul_le_sqrt_sq_add_four (ε₂ * bStar) (4 * ε₁ * beta) (by positivity) (by positivity)
  have heps2 : ε₂ ≤ (beta / bStar) * (N : ℝ) ^ (-1 : ℤ) := by
    have hid : 2 * beta / (N : ℝ) = 2 * (beta / N) := by ring
    have h3 : ε₂ * bStar ≤ beta / N := by linarith
    rw [zpow_neg_one]
    calc ε₂ = (ε₂ * bStar) / bStar := by field_simp [hb.ne']
      _ ≤ (beta / N) / bStar := div_le_div_of_nonneg_right h3 hb.le
      _ = (beta / bStar) * (N : ℝ)⁻¹ := by ring
  have hsq_le : (ε₂ * bStar) ^ 2 + 4 * ε₁ * beta ≤ (2 * beta / N - ε₂ * bStar) ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (ε₂ * bStar) ^ 2 + 4 * ε₁ * beta)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  have heps1 : ε₁ ≤ beta * (N : ℝ) ^ (-2 : ℤ) := by
    have hexp : (2 * beta / N - ε₂ * bStar) ^ 2 =
        (ε₂ * bStar) ^ 2 + 4 * beta ^ 2 / (N : ℝ) ^ 2 - 4 * beta * (ε₂ * bStar) / N := by ring
    have hpos : 0 ≤ 4 * beta * (ε₂ * bStar) / N := by positivity
    have hdrop : 4 * ε₁ * beta ≤ 4 * beta ^ 2 / (N : ℝ) ^ 2 := by linarith [hsq_le, hexp, hpos]
    have hmul : (4 * beta) * ε₁ ≤ (4 * beta) * (beta / (N : ℝ) ^ 2) := by
      linarith [hdrop, show (4 * beta) * ε₁ = 4 * ε₁ * beta by ring,
        show (4 * beta) * (beta / (N : ℝ) ^ 2) = 4 * beta ^ 2 / (N : ℝ) ^ 2 by ring]
    have hdiv : ε₁ ≤ beta / (N : ℝ) ^ 2 := le_of_mul_le_mul_left hmul (by positivity)
    calc ε₁ ≤ beta / (N : ℝ) ^ 2 := hdiv
      _ = beta * ((N : ℝ) ^ (2 : ℤ))⁻¹ := by rw [div_eq_mul_inv]; norm_cast
      _ = beta * (N : ℝ) ^ (-2 : ℤ) := by rw [zpow_neg]
  exact ⟨heps1, heps2⟩
end CharRoots

/-! ### 3. Reflections and Nine-Component Layer Decomposition (Assumption 1) -/

section LayerDecomp

/-- Horizontal reflection `(x, y) ↦ (1 - x, y)` on `ℝ × ℝ`. -/
def reflectX (p : ℝ × ℝ) : ℝ × ℝ := (1 - p.1, p.2)

/-- Vertical reflection `(x, y) ↦ (x, 1 - y)` on `ℝ × ℝ`. -/
def reflectY (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 1 - p.2)

theorem reflectX_def (p : ℝ × ℝ) : reflectX p = (1 - p.1, p.2) := rfl
theorem reflectY_def (p : ℝ × ℝ) : reflectY p = (p.1, 1 - p.2) := rfl
@[simp] theorem reflectX_fst (p : ℝ × ℝ) : (reflectX p).1 = 1 - p.1 := rfl
@[simp] theorem reflectX_snd (p : ℝ × ℝ) : (reflectX p).2 = p.2 := rfl
@[simp] theorem reflectY_fst (p : ℝ × ℝ) : (reflectY p).1 = p.1 := rfl
@[simp] theorem reflectY_snd (p : ℝ × ℝ) : (reflectY p).2 = 1 - p.2 := rfl
@[simp] theorem reflectX_reflectX (p : ℝ × ℝ) : reflectX (reflectX p) = p := by
  ext <;> simp [reflectX_def]
@[simp] theorem reflectY_reflectY (p : ℝ × ℝ) : reflectY (reflectY p) = p := by
  ext <;> simp [reflectY_def]

private lemma reflect_mem_closed {p : ℝ × ℝ} {f : ℝ × ℝ → ℝ × ℝ}
    (h1 : (f p).1 = p.1 ∨ (f p).1 = 1 - p.1) (h2 : (f p).2 = p.2 ∨ (f p).2 = 1 - p.2)
    (hp : p ∈ unitSquareClosed) : f p ∈ unitSquareClosed := by
  rw [mem_unitSquareClosed_iff] at hp ⊢
  rcases h1 with hx | hx <;> rcases h2 with hy | hy <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma reflect_mem_open {p : ℝ × ℝ} {f : ℝ × ℝ → ℝ × ℝ}
    (h1 : (f p).1 = p.1 ∨ (f p).1 = 1 - p.1) (h2 : (f p).2 = p.2 ∨ (f p).2 = 1 - p.2)
    (hp : p ∈ unitSquareOpen) : f p ∈ unitSquareOpen := by
  rw [mem_unitSquareOpen_iff] at hp ⊢
  rcases h1 with hx | hx <;> rcases h2 with hy | hy <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem reflectX_mem_unitSquareClosed_iff {p : ℝ × ℝ} :
    reflectX p ∈ unitSquareClosed ↔ p ∈ unitSquareClosed :=
  ⟨fun h ↦ reflectX_reflectX p ▸ reflect_mem_closed (Or.inr rfl) (Or.inl rfl) h,
    reflect_mem_closed (Or.inr rfl) (Or.inl rfl)⟩
theorem reflectY_mem_unitSquareClosed_iff {p : ℝ × ℝ} :
    reflectY p ∈ unitSquareClosed ↔ p ∈ unitSquareClosed :=
  ⟨fun h ↦ reflectY_reflectY p ▸ reflect_mem_closed (Or.inl rfl) (Or.inr rfl) h,
    reflect_mem_closed (Or.inl rfl) (Or.inr rfl)⟩
theorem reflectX_mem_unitSquareOpen_iff {p : ℝ × ℝ} :
    reflectX p ∈ unitSquareOpen ↔ p ∈ unitSquareOpen :=
  ⟨fun h ↦ reflectX_reflectX p ▸ reflect_mem_open (Or.inr rfl) (Or.inl rfl) h,
    reflect_mem_open (Or.inr rfl) (Or.inl rfl)⟩
theorem reflectY_mem_unitSquareOpen_iff {p : ℝ × ℝ} :
    reflectY p ∈ unitSquareOpen ↔ p ∈ unitSquareOpen :=
  ⟨fun h ↦ reflectY_reflectY p ▸ reflect_mem_open (Or.inl rfl) (Or.inr rfl) h,
    reflect_mem_open (Or.inl rfl) (Or.inr rfl)⟩
theorem reflectX_mem_unitSquareBoundary_iff {p : ℝ × ℝ} :
    reflectX p ∈ unitSquareBoundary ↔ p ∈ unitSquareBoundary := by
  rw [mem_unitSquareBoundary_iff, mem_unitSquareBoundary_iff,
    reflectX_mem_unitSquareClosed_iff, reflectX_mem_unitSquareOpen_iff]
theorem reflectY_mem_unitSquareBoundary_iff {p : ℝ × ℝ} :
    reflectY p ∈ unitSquareBoundary ↔ p ∈ unitSquareBoundary := by
  rw [mem_unitSquareBoundary_iff, mem_unitSquareBoundary_iff,
    reflectY_mem_unitSquareClosed_iff, reflectY_mem_unitSquareOpen_iff]

theorem iteratedPartialDeriv_comp_reflectX (i j : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedPartialDeriv i j (u ∘ reflectX) p =
      (-1 : ℝ) ^ i * iteratedPartialDeriv i j u (reflectX p) := by
  rw [iteratedPartialDeriv_def, iteratedPartialDeriv_def]
  have hinner : (fun s ↦ iteratedDeriv j (fun t ↦ (u ∘ reflectX) (s, t)) p.2) =
      fun s ↦ (fun x ↦ iteratedDeriv j (fun t ↦ u (x, t)) p.2) (1 - s) := rfl
  rw [hinner]
  simpa [smul_eq_mul, reflectX_def] using congrFun
    (iteratedDeriv_comp_const_sub i (fun x ↦ iteratedDeriv j (fun t ↦ u (x, t)) p.2) 1) p.1

theorem iteratedPartialDeriv_comp_reflectY (i j : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedPartialDeriv i j (u ∘ reflectY) p =
      (-1 : ℝ) ^ j * iteratedPartialDeriv i j u (reflectY p) := by
  rw [iteratedPartialDeriv_def, iteratedPartialDeriv_def]
  have hinner : (fun s ↦ iteratedDeriv j (fun t ↦ (u ∘ reflectY) (s, t)) p.2) =
      fun s ↦ (-1 : ℝ) ^ j * iteratedDeriv j (fun t ↦ u (s, t)) (1 - p.2) := by
    ext s
    have h0 := congrFun (iteratedDeriv_comp_const_sub j (fun t ↦ u (s, t)) 1) p.2
    simpa [smul_eq_mul, reflectY_def] using h0
  rw [hinner, iteratedDeriv_const_mul_field, reflectY_def]

@[simp] theorem abs_iteratedPartialDeriv_comp_reflectX (i j : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    |iteratedPartialDeriv i j (u ∘ reflectX) p| = |iteratedPartialDeriv i j u (reflectX p)| := by
  rw [iteratedPartialDeriv_comp_reflectX, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
@[simp] theorem abs_iteratedPartialDeriv_comp_reflectY (i j : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    |iteratedPartialDeriv i j (u ∘ reflectY) p| = |iteratedPartialDeriv i j u (reflectY p)| := by
  rw [iteratedPartialDeriv_comp_reflectY, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Nine-component layer decomposition
  `u = S + E₁₀ + E₁₁ + E₂₀ + E₂₁ + E₃₁ + E₃₂ + E₃₃ + E₃₄`. -/
@[ext]
structure NineTermDecomp where
  /-- Regular smooth part `S`. -/ S : ℝ × ℝ → ℝ
  /-- Exponential boundary layer `E₁₀` near `x = 0`. -/ E10 : ℝ × ℝ → ℝ
  /-- Exponential boundary layer `E₁₁` near `x = 1`. -/ E11 : ℝ × ℝ → ℝ
  /-- Parabolic boundary layer `E₂₀` near `y = 0`. -/ E20 : ℝ × ℝ → ℝ
  /-- Parabolic boundary layer `E₂₁` near `y = 1`. -/ E21 : ℝ × ℝ → ℝ
  /-- Corner layer `E₃₁` near `(0, 0)`. -/ E31 : ℝ × ℝ → ℝ
  /-- Corner layer `E₃₂` near `(1, 0)`. -/ E32 : ℝ × ℝ → ℝ
  /-- Corner layer `E₃₃` near `(1, 1)`. -/ E33 : ℝ × ℝ → ℝ
  /-- Corner layer `E₃₄` near `(0, 1)`. -/ E34 : ℝ × ℝ → ℝ

/-- Zero nine-term decomposition. -/
def NineTermDecomp.zero : NineTermDecomp := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- Sum of all nine decomposition components evaluated at `p`. -/
def NineTermDecomp.total (d : NineTermDecomp) (p : ℝ × ℝ) : ℝ :=
  d.S p + d.E10 p + d.E11 p + d.E20 p + d.E21 p + d.E31 p + d.E32 p + d.E33 p + d.E34 p
theorem NineTermDecomp.total_def (d : NineTermDecomp) (p : ℝ × ℝ) :
    d.total p =
      d.S p + d.E10 p + d.E11 p + d.E20 p + d.E21 p + d.E31 p + d.E32 p + d.E33 p + d.E34 p := rfl
@[simp] theorem NineTermDecomp.total_zero (p : ℝ × ℝ) : NineTermDecomp.zero.total p = 0 := by
  simp [NineTermDecomp.total_def, NineTermDecomp.zero]
/-- Pointwise agreement `u = d.total` on `unitSquareClosed`. -/
def NineTermDecomp.DecomposesOnClosed (d : NineTermDecomp) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ unitSquareClosed, u p = d.total p
@[simp] theorem NineTermDecomp.decomposesOnClosed_iff {d : NineTermDecomp} {u : ℝ × ℝ → ℝ} :
    d.DecomposesOnClosed u ↔ ∀ p ∈ unitSquareClosed, u p = d.total p := Iff.rfl
/-- Smoothness predicate requiring every component of `d` to belong to `C^{k + 1}(ℝ²)`. -/
def NineTermDecomp.SmoothComponents (d : NineTermDecomp) (k : ℕ) : Prop :=
  ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) d.S ∧ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) d.E10 ∧
    ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) d.E11 ∧ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) d.E20 ∧
    ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) d.E21 ∧ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) d.E31 ∧
    ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) d.E32 ∧ ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) d.E33 ∧
    ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) d.E34
theorem NineTermDecomp.smoothComponents_zero (k : ℕ) : NineTermDecomp.zero.SmoothComponents k :=
  ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const,
    contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩

/-- Derivative bound for `S`: `|∂_x^i ∂_y^j S| ≤ C` on `[0, 1]²` for `i + j ≤ k + 1`. -/
def IsSmoothBounded (S : ℝ × ℝ → ℝ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 → |iteratedPartialDeriv i j S p| ≤ C
/-- Derivative bound for `E₁₀`: `|∂_x^i ∂_y^j E₁₀(x, y)| ≤ C μ₀^i exp(-p μ₀ x)`. -/
def IsExpLeftBounded (E10 : ℝ × ℝ → ℝ) (k : ℕ) (pParam mu0Val C : ℝ) : Prop :=
  ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
    |iteratedPartialDeriv i j E10 p| ≤ C * mu0Val ^ i * Real.exp (-pParam * mu0Val * p.1)
/-- Derivative bound for `E₁₁`: `|∂_x^i ∂_y^j E₁₁(x, y)| ≤ C μ₁^i exp(-p μ₁ (1 - x))`. -/
def IsExpRightBounded (E11 : ℝ × ℝ → ℝ) (k : ℕ) (pParam mu1Val C : ℝ) : Prop :=
  ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
    |iteratedPartialDeriv i j E11 p| ≤ C * mu1Val ^ i * Real.exp (-pParam * mu1Val * (1 - p.1))
/-- Derivative bound for `E₂₀`: `|∂_x^i ∂_y^j E₂₀(x, y)| ≤ C ε₁^(-j/2) exp(-δ y / √ε₁)`. -/
def IsParabolicBottomBounded (E20 : ℝ × ℝ → ℝ) (k : ℕ) (ε₁ delta C : ℝ) : Prop :=
  ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
    |iteratedPartialDeriv i j E20 p| ≤
      C * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * p.2 / Real.sqrt ε₁)
/-- Derivative bound for `E₂₁`: `|∂_x^i ∂_y^j E₂₁(x, y)| ≤ C ε₁^(-j/2) exp(-δ (1 - y) / √ε₁)`. -/
def IsParabolicTopBounded (E21 : ℝ × ℝ → ℝ) (k : ℕ) (ε₁ delta C : ℝ) : Prop :=
  ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
    |iteratedPartialDeriv i j E21 p| ≤
      C * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * (1 - p.2) / Real.sqrt ε₁)
/-- Derivative bound for the corner layer `E₃₁` near `(0, 0)`. -/
def IsCorner31Bounded (E31 : ℝ × ℝ → ℝ) (k : ℕ) (pParam mu0Val ε₁ delta C : ℝ) : Prop :=
  ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
    |iteratedPartialDeriv i j E31 p| ≤ C * ε₁ ^ (-(j : ℝ) / 2) * mu0Val ^ i *
      Real.exp (-pParam * mu0Val * p.1) * Real.exp (-delta * p.2 / Real.sqrt ε₁)
/-- Derivative bound for the corner layer `E₃₂` near `(1, 0)`. -/
def IsCorner32Bounded (E32 : ℝ × ℝ → ℝ) (k : ℕ) (pParam mu1Val ε₁ delta C : ℝ) : Prop :=
  ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
    |iteratedPartialDeriv i j E32 p| ≤ C * ε₁ ^ (-(j : ℝ) / 2) * mu1Val ^ i *
      Real.exp (-pParam * mu1Val * (1 - p.1)) * Real.exp (-delta * p.2 / Real.sqrt ε₁)
/-- Derivative bound for the corner layer `E₃₃` near `(1, 1)`. -/
def IsCorner33Bounded (E33 : ℝ × ℝ → ℝ) (k : ℕ) (pParam mu1Val ε₁ delta C : ℝ) : Prop :=
  ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
    |iteratedPartialDeriv i j E33 p| ≤ C * ε₁ ^ (-(j : ℝ) / 2) * mu1Val ^ i *
      Real.exp (-pParam * mu1Val * (1 - p.1)) * Real.exp (-delta * (1 - p.2) / Real.sqrt ε₁)
/-- Derivative bound for the corner layer `E₃₄` near `(0, 1)`. -/
def IsCorner34Bounded (E34 : ℝ × ℝ → ℝ) (k : ℕ) (pParam mu0Val ε₁ delta C : ℝ) : Prop :=
  ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
    |iteratedPartialDeriv i j E34 p| ≤ C * ε₁ ^ (-(j : ℝ) / 2) * mu0Val ^ i *
      Real.exp (-pParam * mu0Val * p.1) * Real.exp (-delta * (1 - p.2) / Real.sqrt ε₁)

@[simp] theorem isSmoothBounded_iff {S : ℝ × ℝ → ℝ} {k : ℕ} {C : ℝ} :
    IsSmoothBounded S k C ↔
      ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 → |iteratedPartialDeriv i j S p| ≤ C :=
  Iff.rfl
@[simp] theorem isExpLeftBounded_iff {E10 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu0Val C : ℝ} :
    IsExpLeftBounded E10 k pParam mu0Val C ↔
      ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
        |iteratedPartialDeriv i j E10 p| ≤ C * mu0Val ^ i * Real.exp (-pParam * mu0Val * p.1) :=
  Iff.rfl
@[simp] theorem isExpRightBounded_iff {E11 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu1Val C : ℝ} :
    IsExpRightBounded E11 k pParam mu1Val C ↔ ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
      |iteratedPartialDeriv i j E11 p| ≤ C * mu1Val ^ i * Real.exp (-pParam * mu1Val * (1 - p.1)) :=
  Iff.rfl
@[simp] theorem isParabolicBottomBounded_iff {E20 : ℝ × ℝ → ℝ} {k : ℕ} {ε₁ delta C : ℝ} :
    IsParabolicBottomBounded E20 k ε₁ delta C ↔
      ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 → |iteratedPartialDeriv i j E20 p| ≤
        C * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * p.2 / Real.sqrt ε₁) := Iff.rfl
@[simp] theorem isParabolicTopBounded_iff {E21 : ℝ × ℝ → ℝ} {k : ℕ} {ε₁ delta C : ℝ} :
    IsParabolicTopBounded E21 k ε₁ delta C ↔
      ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 → |iteratedPartialDeriv i j E21 p| ≤
        C * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * (1 - p.2) / Real.sqrt ε₁) := Iff.rfl
@[simp] theorem isCorner31Bounded_iff {E31 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu0Val ε₁ delta C : ℝ} :
    IsCorner31Bounded E31 k pParam mu0Val ε₁ delta C ↔
      ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 → |iteratedPartialDeriv i j E31 p| ≤
        C * ε₁ ^ (-(j : ℝ) / 2) * mu0Val ^ i * Real.exp (-pParam * mu0Val * p.1) *
          Real.exp (-delta * p.2 / Real.sqrt ε₁) := Iff.rfl
@[simp] theorem isCorner32Bounded_iff {E32 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu1Val ε₁ delta C : ℝ} :
    IsCorner32Bounded E32 k pParam mu1Val ε₁ delta C ↔
      ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 → |iteratedPartialDeriv i j E32 p| ≤
        C * ε₁ ^ (-(j : ℝ) / 2) * mu1Val ^ i * Real.exp (-pParam * mu1Val * (1 - p.1)) *
          Real.exp (-delta * p.2 / Real.sqrt ε₁) := Iff.rfl
@[simp] theorem isCorner33Bounded_iff {E33 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu1Val ε₁ delta C : ℝ} :
    IsCorner33Bounded E33 k pParam mu1Val ε₁ delta C ↔
      ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 → |iteratedPartialDeriv i j E33 p| ≤
        C * ε₁ ^ (-(j : ℝ) / 2) * mu1Val ^ i * Real.exp (-pParam * mu1Val * (1 - p.1)) *
          Real.exp (-delta * (1 - p.2) / Real.sqrt ε₁) := Iff.rfl
@[simp] theorem isCorner34Bounded_iff {E34 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu0Val ε₁ delta C : ℝ} :
    IsCorner34Bounded E34 k pParam mu0Val ε₁ delta C ↔
      ∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 → |iteratedPartialDeriv i j E34 p| ≤
        C * ε₁ ^ (-(j : ℝ) / 2) * mu0Val ^ i * Real.exp (-pParam * mu0Val * p.1) *
          Real.exp (-delta * (1 - p.2) / Real.sqrt ε₁) := Iff.rfl

section BoundAPI

private lemma mem00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquareClosed :=
  mem_unitSquareClosed_iff.mpr ⟨le_rfl, zero_le_one, le_rfl, zero_le_one⟩
private lemma mem10 : ((1 : ℝ), (0 : ℝ)) ∈ unitSquareClosed :=
  mem_unitSquareClosed_iff.mpr ⟨zero_le_one, le_rfl, le_rfl, zero_le_one⟩
private lemma mem01 : ((0 : ℝ), (1 : ℝ)) ∈ unitSquareClosed :=
  mem_unitSquareClosed_iff.mpr ⟨le_rfl, zero_le_one, zero_le_one, le_rfl⟩
private lemma mem11 : ((1 : ℝ), (1 : ℝ)) ∈ unitSquareClosed :=
  mem_unitSquareClosed_iff.mpr ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩
private lemma nonneg_of_bound_at {a C M : ℝ} (h : |a| ≤ C * M) (hM : M = 1) : 0 ≤ C := by
  rw [hM, mul_one] at h; exact (abs_nonneg _).trans h
private lemma mono_parabolic {a C₁ C₂ r e : ℝ} (h : a ≤ C₁ * r * e) (hC : C₁ ≤ C₂) (hr : 0 ≤ r)
    (he : 0 ≤ e) : a ≤ C₂ * r * e :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hr) he)
private lemma mono_corner {a C₁ C₂ r m e₁ e₂ : ℝ} (h : a ≤ C₁ * r * m * e₁ * e₂)
    (hC : C₁ ≤ C₂) (hr : 0 ≤ r) (hm : 0 ≤ m) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) :
    a ≤ C₂ * r * m * e₁ * e₂ :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hr) hm) he₁) he₂)

theorem IsSmoothBounded.nonneg {S : ℝ × ℝ → ℝ} {k : ℕ} {C : ℝ} (h : IsSmoothBounded S k C) :
    0 ≤ C := (abs_nonneg _).trans (h (0, 0) mem00 0 0 (Nat.zero_le _))
theorem IsExpLeftBounded.nonneg {E10 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu0Val C : ℝ}
    (h : IsExpLeftBounded E10 k pParam mu0Val C) : 0 ≤ C :=
  nonneg_of_bound_at (by simpa only [mul_assoc] using h (0, 0) mem00 0 0 (Nat.zero_le _)) (by simp)
theorem IsExpRightBounded.nonneg {E11 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu1Val C : ℝ}
    (h : IsExpRightBounded E11 k pParam mu1Val C) : 0 ≤ C :=
  nonneg_of_bound_at (by simpa only [mul_assoc] using h (1, 0) mem10 0 0 (Nat.zero_le _)) (by simp)
theorem IsParabolicBottomBounded.nonneg {E20 : ℝ × ℝ → ℝ} {k : ℕ} {ε₁ delta C : ℝ}
    (h : IsParabolicBottomBounded E20 k ε₁ delta C) : 0 ≤ C :=
  nonneg_of_bound_at (by simpa only [mul_assoc] using h (0, 0) mem00 0 0 (Nat.zero_le _)) (by simp)
theorem IsParabolicTopBounded.nonneg {E21 : ℝ × ℝ → ℝ} {k : ℕ} {ε₁ delta C : ℝ}
    (h : IsParabolicTopBounded E21 k ε₁ delta C) : 0 ≤ C :=
  nonneg_of_bound_at (by simpa only [mul_assoc] using h (0, 1) mem01 0 0 (Nat.zero_le _)) (by simp)
theorem IsCorner31Bounded.nonneg {E31 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu0Val ε₁ delta C : ℝ}
    (h : IsCorner31Bounded E31 k pParam mu0Val ε₁ delta C) : 0 ≤ C :=
  nonneg_of_bound_at (by simpa only [mul_assoc] using h (0, 0) mem00 0 0 (Nat.zero_le _)) (by simp)
theorem IsCorner32Bounded.nonneg {E32 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu1Val ε₁ delta C : ℝ}
    (h : IsCorner32Bounded E32 k pParam mu1Val ε₁ delta C) : 0 ≤ C :=
  nonneg_of_bound_at (by simpa only [mul_assoc] using h (1, 0) mem10 0 0 (Nat.zero_le _)) (by simp)
theorem IsCorner33Bounded.nonneg {E33 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu1Val ε₁ delta C : ℝ}
    (h : IsCorner33Bounded E33 k pParam mu1Val ε₁ delta C) : 0 ≤ C :=
  nonneg_of_bound_at (by simpa only [mul_assoc] using h (1, 1) mem11 0 0 (Nat.zero_le _)) (by simp)
theorem IsCorner34Bounded.nonneg {E34 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu0Val ε₁ delta C : ℝ}
    (h : IsCorner34Bounded E34 k pParam mu0Val ε₁ delta C) : 0 ≤ C :=
  nonneg_of_bound_at (by simpa only [mul_assoc] using h (0, 1) mem01 0 0 (Nat.zero_le _)) (by simp)

theorem IsSmoothBounded.mono_const {S : ℝ × ℝ → ℝ} {k : ℕ} {C₁ C₂ : ℝ}
    (h : IsSmoothBounded S k C₁) (hC : C₁ ≤ C₂) : IsSmoothBounded S k C₂ :=
  fun p hp i j hij ↦ (h p hp i j hij).trans hC
theorem IsExpLeftBounded.mono_const {E10 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu0Val C₁ C₂ : ℝ}
    (h : IsExpLeftBounded E10 k pParam mu0Val C₁) (hmu : 0 ≤ mu0Val) (hC : C₁ ≤ C₂) :
    IsExpLeftBounded E10 k pParam mu0Val C₂ :=
  fun p hp i j hij ↦ (h p hp i j hij).trans (by gcongr)
theorem IsExpRightBounded.mono_const {E11 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu1Val C₁ C₂ : ℝ}
    (h : IsExpRightBounded E11 k pParam mu1Val C₁) (hmu : 0 ≤ mu1Val) (hC : C₁ ≤ C₂) :
    IsExpRightBounded E11 k pParam mu1Val C₂ :=
  fun p hp i j hij ↦ (h p hp i j hij).trans (by gcongr)
theorem IsParabolicBottomBounded.mono_const {E20 : ℝ × ℝ → ℝ} {k : ℕ} {ε₁ delta C₁ C₂ : ℝ}
    (h : IsParabolicBottomBounded E20 k ε₁ delta C₁) (hε₁ : 0 ≤ ε₁) (hC : C₁ ≤ C₂) :
    IsParabolicBottomBounded E20 k ε₁ delta C₂ := fun p hp i j hij ↦
  mono_parabolic (h p hp i j hij) hC (Real.rpow_nonneg hε₁ _) (Real.exp_pos _).le
theorem IsParabolicTopBounded.mono_const {E21 : ℝ × ℝ → ℝ} {k : ℕ} {ε₁ delta C₁ C₂ : ℝ}
    (h : IsParabolicTopBounded E21 k ε₁ delta C₁) (hε₁ : 0 ≤ ε₁) (hC : C₁ ≤ C₂) :
    IsParabolicTopBounded E21 k ε₁ delta C₂ := fun p hp i j hij ↦
  mono_parabolic (h p hp i j hij) hC (Real.rpow_nonneg hε₁ _) (Real.exp_pos _).le
theorem IsCorner31Bounded.mono_const {E31 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu0Val ε₁ delta C₁ C₂ : ℝ}
    (h : IsCorner31Bounded E31 k pParam mu0Val ε₁ delta C₁) (hmu : 0 ≤ mu0Val) (hε₁ : 0 ≤ ε₁)
    (hC : C₁ ≤ C₂) : IsCorner31Bounded E31 k pParam mu0Val ε₁ delta C₂ := fun p hp i j hij ↦
  mono_corner (h p hp i j hij) hC (Real.rpow_nonneg hε₁ _) (pow_nonneg hmu _)
    (Real.exp_pos _).le (Real.exp_pos _).le
theorem IsCorner32Bounded.mono_const {E32 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu1Val ε₁ delta C₁ C₂ : ℝ}
    (h : IsCorner32Bounded E32 k pParam mu1Val ε₁ delta C₁) (hmu : 0 ≤ mu1Val) (hε₁ : 0 ≤ ε₁)
    (hC : C₁ ≤ C₂) : IsCorner32Bounded E32 k pParam mu1Val ε₁ delta C₂ := fun p hp i j hij ↦
  mono_corner (h p hp i j hij) hC (Real.rpow_nonneg hε₁ _) (pow_nonneg hmu _)
    (Real.exp_pos _).le (Real.exp_pos _).le
theorem IsCorner33Bounded.mono_const {E33 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu1Val ε₁ delta C₁ C₂ : ℝ}
    (h : IsCorner33Bounded E33 k pParam mu1Val ε₁ delta C₁) (hmu : 0 ≤ mu1Val) (hε₁ : 0 ≤ ε₁)
    (hC : C₁ ≤ C₂) : IsCorner33Bounded E33 k pParam mu1Val ε₁ delta C₂ := fun p hp i j hij ↦
  mono_corner (h p hp i j hij) hC (Real.rpow_nonneg hε₁ _) (pow_nonneg hmu _)
    (Real.exp_pos _).le (Real.exp_pos _).le
theorem IsCorner34Bounded.mono_const {E34 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu0Val ε₁ delta C₁ C₂ : ℝ}
    (h : IsCorner34Bounded E34 k pParam mu0Val ε₁ delta C₁) (hmu : 0 ≤ mu0Val) (hε₁ : 0 ≤ ε₁)
    (hC : C₁ ≤ C₂) : IsCorner34Bounded E34 k pParam mu0Val ε₁ delta C₂ := fun p hp i j hij ↦
  mono_corner (h p hp i j hij) hC (Real.rpow_nonneg hε₁ _) (pow_nonneg hmu _)
    (Real.exp_pos _).le (Real.exp_pos _).le

private lemma reflectX_bound_aux {E : ℝ × ℝ → ℝ} {k : ℕ} {B : ℝ → ℝ → ℕ → ℕ → ℝ} :
    (∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
      |iteratedPartialDeriv i j E p| ≤ B (1 - p.1) p.2 i j) ↔
      (∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
        |iteratedPartialDeriv i j (E ∘ reflectX) p| ≤ B p.1 p.2 i j) :=
  ⟨fun h p hp i j hij ↦ by
    rw [abs_iteratedPartialDeriv_comp_reflectX]
    simpa [reflectX_fst, reflectX_snd] using
      h (reflectX p) (reflectX_mem_unitSquareClosed_iff.mpr hp) i j hij,
  fun h p hp i j hij ↦ by
    have h0 := h (reflectX p) (reflectX_mem_unitSquareClosed_iff.mpr hp) i j hij
    rw [abs_iteratedPartialDeriv_comp_reflectX, reflectX_reflectX] at h0
    simpa [reflectX_fst, reflectX_snd] using h0⟩
private lemma reflectY_bound_aux {E : ℝ × ℝ → ℝ} {k : ℕ} {B : ℝ → ℝ → ℕ → ℕ → ℝ} :
    (∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
      |iteratedPartialDeriv i j E p| ≤ B p.1 (1 - p.2) i j) ↔
      (∀ p ∈ unitSquareClosed, ∀ i j : ℕ, i + j ≤ k + 1 →
        |iteratedPartialDeriv i j (E ∘ reflectY) p| ≤ B p.1 p.2 i j) :=
  ⟨fun h p hp i j hij ↦ by
    rw [abs_iteratedPartialDeriv_comp_reflectY]
    simpa [reflectY_fst, reflectY_snd] using
      h (reflectY p) (reflectY_mem_unitSquareClosed_iff.mpr hp) i j hij,
  fun h p hp i j hij ↦ by
    have h0 := h (reflectY p) (reflectY_mem_unitSquareClosed_iff.mpr hp) i j hij
    rw [abs_iteratedPartialDeriv_comp_reflectY, reflectY_reflectY] at h0
    simpa [reflectY_fst, reflectY_snd] using h0⟩
theorem isExpRightBounded_iff_comp_reflectX {E11 : ℝ × ℝ → ℝ} {k : ℕ} {pParam mu1Val C : ℝ} :
    IsExpRightBounded E11 k pParam mu1Val C ↔ IsExpLeftBounded (E11 ∘ reflectX) k pParam mu1Val C :=
  reflectX_bound_aux (B := fun t _ i _ ↦ C * mu1Val ^ i * Real.exp (-pParam * mu1Val * t))
theorem isParabolicTopBounded_iff_comp_reflectY {E21 : ℝ × ℝ → ℝ} {k : ℕ} {ε₁ delta C : ℝ} :
    IsParabolicTopBounded E21 k ε₁ delta C ↔
      IsParabolicBottomBounded (E21 ∘ reflectY) k ε₁ delta C :=
  reflectY_bound_aux (B := fun _ t _ j ↦
    C * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * t / Real.sqrt ε₁))
theorem isCorner32Bounded_iff_comp_reflectX {E32 : ℝ × ℝ → ℝ} {k : ℕ}
    {pParam mu1Val ε₁ delta C : ℝ} : IsCorner32Bounded E32 k pParam mu1Val ε₁ delta C ↔
      IsCorner31Bounded (E32 ∘ reflectX) k pParam mu1Val ε₁ delta C :=
  reflectX_bound_aux (B := fun x y i j ↦
    C * ε₁ ^ (-(j : ℝ) / 2) * mu1Val ^ i * Real.exp (-pParam * mu1Val * x) *
      Real.exp (-delta * y / Real.sqrt ε₁))
theorem isCorner34Bounded_iff_comp_reflectY {E34 : ℝ × ℝ → ℝ} {k : ℕ}
    {pParam mu0Val ε₁ delta C : ℝ} : IsCorner34Bounded E34 k pParam mu0Val ε₁ delta C ↔
      IsCorner31Bounded (E34 ∘ reflectY) k pParam mu0Val ε₁ delta C :=
  reflectY_bound_aux (B := fun x y i j ↦
    C * ε₁ ^ (-(j : ℝ) / 2) * mu0Val ^ i * Real.exp (-pParam * mu0Val * x) *
      Real.exp (-delta * y / Real.sqrt ε₁))
theorem isCorner33Bounded_iff_comp_reflectY {E33 : ℝ × ℝ → ℝ} {k : ℕ}
    {pParam mu1Val ε₁ delta C : ℝ} : IsCorner33Bounded E33 k pParam mu1Val ε₁ delta C ↔
      IsCorner32Bounded (E33 ∘ reflectY) k pParam mu1Val ε₁ delta C :=
  reflectY_bound_aux (B := fun x y i j ↦
    C * ε₁ ^ (-(j : ℝ) / 2) * mu1Val ^ i * Real.exp (-pParam * mu1Val * (1 - x)) *
      Real.exp (-delta * y / Real.sqrt ε₁))
theorem isCorner33Bounded_iff_comp_reflectY_reflectX {E33 : ℝ × ℝ → ℝ} {k : ℕ}
    {pParam mu1Val ε₁ delta C : ℝ} : IsCorner33Bounded E33 k pParam mu1Val ε₁ delta C ↔
      IsCorner31Bounded ((E33 ∘ reflectY) ∘ reflectX) k pParam mu1Val ε₁ delta C :=
  isCorner33Bounded_iff_comp_reflectY.trans isCorner32Bounded_iff_comp_reflectX

private lemma sepProd_bound_aux {f g : ℝ → ℝ} {k : ℕ} {a b : ℝ → ℕ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ, i ≤ k + 1 → |iteratedDeriv i f x| ≤ a x i)
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ k + 1 → |iteratedDeriv j g y| ≤ b y j)
    {p : ℝ × ℝ} (hp : p ∈ unitSquareClosed) {i j : ℕ} (hij : i + j ≤ k + 1) :
    |iteratedPartialDeriv i j (fun q ↦ f q.1 * g q.2) p| ≤ a p.1 i * b p.2 j := by
  rw [mem_unitSquareClosed_iff] at hp; rw [iteratedPartialDeriv_sepProd, abs_mul]
  have hfb := hf p.1 ⟨hp.1, hp.2.1⟩ i (by omega)
  exact mul_le_mul hfb (hg p.2 ⟨hp.2.2.1, hp.2.2.2⟩ j (by omega)) (abs_nonneg _)
    ((abs_nonneg _).trans hfb)
theorem isSmoothBounded_sepProd {f g : ℝ → ℝ} {k : ℕ} {Cf Cg : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ, i ≤ k + 1 → |iteratedDeriv i f x| ≤ Cf)
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ k + 1 → |iteratedDeriv j g y| ≤ Cg) :
    IsSmoothBounded (fun q ↦ f q.1 * g q.2) k (Cf * Cg) :=
  fun _ hp _ _ hij ↦ sepProd_bound_aux hf hg hp hij
theorem isExpLeftBounded_sepProd {f g : ℝ → ℝ} {k : ℕ} {pParam mu0Val Cf Cg : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ, i ≤ k + 1 →
      |iteratedDeriv i f x| ≤ Cf * mu0Val ^ i * Real.exp (-pParam * mu0Val * x))
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ k + 1 → |iteratedDeriv j g y| ≤ Cg) :
    IsExpLeftBounded (fun q ↦ f q.1 * g q.2) k pParam mu0Val (Cf * Cg) :=
  fun _ hp _ _ hij ↦ (sepProd_bound_aux hf hg hp hij).trans_eq (by ring)
theorem isExpRightBounded_sepProd {f g : ℝ → ℝ} {k : ℕ} {pParam mu1Val Cf Cg : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ, i ≤ k + 1 →
      |iteratedDeriv i f x| ≤ Cf * mu1Val ^ i * Real.exp (-pParam * mu1Val * (1 - x)))
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ k + 1 → |iteratedDeriv j g y| ≤ Cg) :
    IsExpRightBounded (fun q ↦ f q.1 * g q.2) k pParam mu1Val (Cf * Cg) :=
  fun _ hp _ _ hij ↦ (sepProd_bound_aux hf hg hp hij).trans_eq (by ring)
theorem isParabolicBottomBounded_sepProd {f g : ℝ → ℝ} {k : ℕ} {ε₁ delta Cf Cg : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ, i ≤ k + 1 → |iteratedDeriv i f x| ≤ Cf)
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ k + 1 →
      |iteratedDeriv j g y| ≤ Cg * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * y / Real.sqrt ε₁)) :
    IsParabolicBottomBounded (fun q ↦ f q.1 * g q.2) k ε₁ delta (Cf * Cg) :=
  fun _ hp _ _ hij ↦ (sepProd_bound_aux hf hg hp hij).trans_eq (by ring)
theorem isParabolicTopBounded_sepProd {f g : ℝ → ℝ} {k : ℕ} {ε₁ delta Cf Cg : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ, i ≤ k + 1 → |iteratedDeriv i f x| ≤ Cf)
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ k + 1 → |iteratedDeriv j g y| ≤
      Cg * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * (1 - y) / Real.sqrt ε₁)) :
    IsParabolicTopBounded (fun q ↦ f q.1 * g q.2) k ε₁ delta (Cf * Cg) :=
  fun _ hp _ _ hij ↦ (sepProd_bound_aux hf hg hp hij).trans_eq (by ring)
theorem isCorner31Bounded_sepProd {f g : ℝ → ℝ} {k : ℕ} {pParam mu0Val ε₁ delta Cf Cg : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ, i ≤ k + 1 →
      |iteratedDeriv i f x| ≤ Cf * mu0Val ^ i * Real.exp (-pParam * mu0Val * x))
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ k + 1 →
      |iteratedDeriv j g y| ≤ Cg * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * y / Real.sqrt ε₁)) :
    IsCorner31Bounded (fun q ↦ f q.1 * g q.2) k pParam mu0Val ε₁ delta (Cf * Cg) :=
  fun _ hp _ _ hij ↦ (sepProd_bound_aux hf hg hp hij).trans_eq (by ring)
theorem isCorner32Bounded_sepProd {f g : ℝ → ℝ} {k : ℕ} {pParam mu1Val ε₁ delta Cf Cg : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ, i ≤ k + 1 →
      |iteratedDeriv i f x| ≤ Cf * mu1Val ^ i * Real.exp (-pParam * mu1Val * (1 - x)))
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ k + 1 →
      |iteratedDeriv j g y| ≤ Cg * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * y / Real.sqrt ε₁)) :
    IsCorner32Bounded (fun q ↦ f q.1 * g q.2) k pParam mu1Val ε₁ delta (Cf * Cg) :=
  fun _ hp _ _ hij ↦ (sepProd_bound_aux hf hg hp hij).trans_eq (by ring)
theorem isCorner33Bounded_sepProd {f g : ℝ → ℝ} {k : ℕ} {pParam mu1Val ε₁ delta Cf Cg : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ, i ≤ k + 1 →
      |iteratedDeriv i f x| ≤ Cf * mu1Val ^ i * Real.exp (-pParam * mu1Val * (1 - x)))
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ k + 1 → |iteratedDeriv j g y| ≤
      Cg * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * (1 - y) / Real.sqrt ε₁)) :
    IsCorner33Bounded (fun q ↦ f q.1 * g q.2) k pParam mu1Val ε₁ delta (Cf * Cg) :=
  fun _ hp _ _ hij ↦ (sepProd_bound_aux hf hg hp hij).trans_eq (by ring)
theorem isCorner34Bounded_sepProd {f g : ℝ → ℝ} {k : ℕ} {pParam mu0Val ε₁ delta Cf Cg : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ, i ≤ k + 1 →
      |iteratedDeriv i f x| ≤ Cf * mu0Val ^ i * Real.exp (-pParam * mu0Val * x))
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ k + 1 → |iteratedDeriv j g y| ≤
      Cg * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * (1 - y) / Real.sqrt ε₁)) :
    IsCorner34Bounded (fun q ↦ f q.1 * g q.2) k pParam mu0Val ε₁ delta (Cf * Cg) :=
  fun _ hp _ _ hij ↦ (sepProd_bound_aux hf hg hp hij).trans_eq (by ring)

end BoundAPI

/-- Combined nine-component derivative bounds for a `NineTermDecomp` with uniform constant `C`. -/
def NineTermDecomp.HasComponentBounds (d : NineTermDecomp) (k : ℕ)
    (pParam mu0Val mu1Val ε₁ delta C : ℝ) : Prop :=
  IsSmoothBounded d.S k C ∧ IsExpLeftBounded d.E10 k pParam mu0Val C ∧
    IsExpRightBounded d.E11 k pParam mu1Val C ∧ IsParabolicBottomBounded d.E20 k ε₁ delta C ∧
    IsParabolicTopBounded d.E21 k ε₁ delta C ∧ IsCorner31Bounded d.E31 k pParam mu0Val ε₁ delta C ∧
    IsCorner32Bounded d.E32 k pParam mu1Val ε₁ delta C ∧
    IsCorner33Bounded d.E33 k pParam mu1Val ε₁ delta C ∧
    IsCorner34Bounded d.E34 k pParam mu0Val ε₁ delta C
@[simp] theorem NineTermDecomp.hasComponentBounds_iff {d : NineTermDecomp} {k : ℕ}
    {pParam mu0Val mu1Val ε₁ delta C : ℝ} :
    d.HasComponentBounds k pParam mu0Val mu1Val ε₁ delta C ↔
      IsSmoothBounded d.S k C ∧ IsExpLeftBounded d.E10 k pParam mu0Val C ∧
      IsExpRightBounded d.E11 k pParam mu1Val C ∧ IsParabolicBottomBounded d.E20 k ε₁ delta C ∧
      IsParabolicTopBounded d.E21 k ε₁ delta C ∧
      IsCorner31Bounded d.E31 k pParam mu0Val ε₁ delta C ∧
      IsCorner32Bounded d.E32 k pParam mu1Val ε₁ delta C ∧
      IsCorner33Bounded d.E33 k pParam mu1Val ε₁ delta C ∧
      IsCorner34Bounded d.E34 k pParam mu0Val ε₁ delta C := Iff.rfl
theorem NineTermDecomp.HasComponentBounds.nonneg {d : NineTermDecomp} {k : ℕ}
    {pParam mu0Val mu1Val ε₁ delta C : ℝ}
    (h : d.HasComponentBounds k pParam mu0Val mu1Val ε₁ delta C) : 0 ≤ C := h.1.nonneg

/-- Parameter hypotheses of Assumption 1: `p ∈ (0, 1)`, `k₀ ∈ (0, 1/2)`, `0 < δ`,
  `2 ‖b'‖_∞ ε₂ ≤ k₀ (1 - p) β`, and `δ² ≤ (1 - p) β / 2`. -/
def IsAssumption1Regime (M : TwoParamCoeffs) (pParam k0 beta delta ε₂ : ℝ) : Prop :=
  0 < pParam ∧ pParam < 1 ∧ 0 < k0 ∧ k0 < (1 / 2 : ℝ) ∧ 0 < delta ∧
    2 * supNormUnit1D (deriv M.b) * ε₂ ≤ k0 * (1 - pParam) * beta ∧
    delta ^ 2 ≤ (1 - pParam) * beta / 2
@[simp] theorem isAssumption1Regime_iff {M : TwoParamCoeffs} {pParam k0 beta delta ε₂ : ℝ} :
    IsAssumption1Regime M pParam k0 beta delta ε₂ ↔
      0 < pParam ∧ pParam < 1 ∧ 0 < k0 ∧ k0 < (1 / 2 : ℝ) ∧ 0 < delta ∧
        2 * supNormUnit1D (deriv M.b) * ε₂ ≤ k0 * (1 - pParam) * beta ∧
        delta ^ 2 ≤ (1 - pParam) * beta / 2 := Iff.rfl
/-- Complete Assumption 1 predicate bundling `u = d.total` on `[0, 1]²`, `C^{k+1}` component
  regularity, and the nine exponential/parabolic/corner derivative estimates with parameters
  `μ₀ = mu0 M.maxB β ε₁ ε₂` and `μ₁ = mu1 λ β ε₁ ε₂`. -/
def NineTermDecomp.IsAssumption1 (d : NineTermDecomp) (M : TwoParamCoeffs) (u : ℝ × ℝ → ℝ)
    (k : ℕ) (pParam lam beta ε₁ ε₂ delta C : ℝ) : Prop :=
  d.DecomposesOnClosed u ∧ d.SmoothComponents k ∧
    d.HasComponentBounds k pParam (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ delta C
@[simp] theorem NineTermDecomp.isAssumption1_iff {d : NineTermDecomp} {M : TwoParamCoeffs}
    {u : ℝ × ℝ → ℝ} {k : ℕ} {pParam lam beta ε₁ ε₂ delta C : ℝ} :
    d.IsAssumption1 M u k pParam lam beta ε₁ ε₂ delta C ↔
      d.DecomposesOnClosed u ∧ d.SmoothComponents k ∧
        d.HasComponentBounds k pParam (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ delta C :=
  Iff.rfl

/-- Positive witness for `IsAssumption1Regime` and `NineTermDecomp.zero.IsAssumption1` for
  constant positive coefficients. -/
theorem zero_decomp_isAssumption1_witness (k : ℕ) :
    let M : TwoParamCoeffs := ⟨fun _ ↦ 1, fun _ ↦ 1⟩
    IsAssumption1Regime M (1 / 2) (1 / 4) 1 (1 / 2) 1 ∧
      NineTermDecomp.zero.IsAssumption1 M 0 k (1 / 2) 1 1 (1 / 4) 1 (1 / 2) 0 := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩, ?_⟩
  · have hdb : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by ext x; simp
    have hsup : supNormUnit1D (deriv (fun _ : ℝ ↦ (1 : ℝ))) = 0 := by
      rw [hdb, supNormUnit1D]; simp [(Set.nonempty_Icc.mpr zero_le_one).image_const]
    rw [hsup]; norm_num
  · refine ⟨fun p _ ↦ (NineTermDecomp.total_zero p).symm,
      NineTermDecomp.smoothComponents_zero k, ?_⟩
    have hcon : ∀ (m : ℕ) (t : ℝ), iteratedDeriv m (fun _ : ℝ ↦ (0 : ℝ)) t = 0 := fun m ↦ by
      induction m with
      | zero => intro t; simp
      | succ m ihm => intro t; rw [iteratedDeriv_succ, funext ihm]; simp
    have hzero_deriv : ∀ i j : ℕ, ∀ p : ℝ × ℝ, iteratedPartialDeriv i j 0 p = 0 := fun i j p ↦ by
      rw [iteratedPartialDeriv_def,
        show (fun s : ℝ ↦ iteratedDeriv j (fun t : ℝ ↦ (0 : ℝ × ℝ → ℝ) (s, t)) p.2) = fun _ ↦ 0
          from funext fun _ ↦ hcon j p.2]
      exact hcon i p.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro p hp i j hij <;>
      simp [NineTermDecomp.zero, hzero_deriv]

end LayerDecomp

end Papers.arxiv_2011_12718
end
