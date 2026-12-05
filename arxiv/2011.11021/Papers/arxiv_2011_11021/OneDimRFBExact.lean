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
public import Papers.arxiv_2011_11021.OneDimRFB

/-!
# Two-Level 1D Basis Bubbles, Exactness, and Sub-Problem Wave Shapes

This module continues the one-dimensional residual-free bubbles (RFB) formalization on top of
`Papers.arxiv_2011_11021.OneDimRFB`, establishing two-level basis and source bubble
superposition, the repaired condensed matrix equation and concrete counterexample to the omitted
source-bubble term, all-wavenumber 1D RFB exactness, and sub-problem wave shapes in the
half-wave and single-wave regimes under standard Lean axioms.

## Main declarations

* `exactBasisBubble1D`, `exactBasisBubble1D_solves_bvp`, `two_level_bubble_superposition`,
  `elem_condensed_form_expansion`, `repaired_elem_matrix_iff`, `repaired_global_matrix_iff`:
  exact element basis bubbles $\varphi_0, \varphi_1$, two-level linear superposition, and the
  repaired element and global condensed matrix equations.
* `erratum1_matrix_rhs_counterexample`: genuine concrete counterexample on `uniformMesh1D 1` with
  $c = 1$ and $f \equiv 1$ proving that omitting the source-bubble contribution
  $\sum_K c^2 (\varphi_f, \psi_j)_K$ makes the displayed inhomogeneous condensed equation false.
* `helmholtz_hom_ode_solution`, `exact_rfb_bubble_decomposition_hom`,
  `exact_rfb_condensed_stencil_hom`: 1D RFB exactness showing that exact residual-free bubbles
  reconstruct every $C^2$ homogeneous Helmholtz solution identically on every element and satisfy
  the condensed nodal system with zero truncation error at all wave numbers.
* `submesh_wavenumber_lt`, `exactBasisBubble1D_pos_of_lt_pi`,
  `exactBasisBubble1D_iteratedDeriv_two_neg_of_lt_pi`, `exactBasisBubble1D_sum_symm`,
  `exactBasisBubble1D_sum_lt_midpoint_of_lt_pi`, `exactBasisBubble1D_single_wave_regime`:
  sub-mesh wave-number reduction $c h_e < c h$, strict concavity and positivity in $0 < c h < \pi$,
  midpoint symmetry and unique peak of $\varphi_0 + \varphi_1$, and single interior inflection
  point in $\pi < c h < 2\pi$.

## Source correspondence

* Section 3 (Eqs. (5)–(9), Section 3.1 on pollution analysis of sub-problems, and exactness
  remark in Section 3.3): two-level basis/source bubble splitting, repaired condensed matrix
  right-hand side, half-wave and single-wave sub-problem regimes, and 1D RFB exactness.

## Formalization notes

* In Section 3, Eq. (9), substituting $u_B = \sum_i d_i^K \varphi_i + \varphi_f$ into
  $a(u_L, \psi_j) + a(u_B, \psi_j) = (f, \psi_j)$ yields an additional right-hand side term
  $+\sum_K c^2 (\varphi_f, \psi_j)_K$ from $a(\varphi_f, \psi_j) = -c^2 (\varphi_f, \psi_j)_K$
  whenever $f \neq 0$; see `repaired_global_matrix_iff` and
  `erratum1_matrix_rhs_counterexample`.
-/

public section

namespace Papers.arxiv_2011_11021

/-- Exact residual-free basis bubbles $\varphi_0, \varphi_1$ on an element $[a, b]$ solving
$-\varphi_i'' - c^2 \varphi_i = c^2 \psi_i$ with $\varphi_i(a) = \varphi_i(b) = 0$. -/
noncomputable def exactBasisBubble1D (c a b : ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  Fin.cases
    (Real.sin (c * (b - x)) / Real.sin (c * (b - a)) - (b - x) / (b - a))
    (fun _ ↦ Real.sin (c * (x - a)) / Real.sin (c * (b - a)) - (x - a) / (b - a)) i

theorem exactBasisBubble1D_def (c a b : ℝ) (i : Fin 2) (x : ℝ) :
    exactBasisBubble1D c a b i x =
      Fin.cases
        (Real.sin (c * (b - x)) / Real.sin (c * (b - a)) - (b - x) / (b - a))
        (fun _ ↦ Real.sin (c * (x - a)) / Real.sin (c * (b - a)) - (x - a) / (b - a)) i := by
  rfl

@[simp, grind =]
theorem exactBasisBubble1D_zero (c a b x : ℝ) :
    exactBasisBubble1D c a b 0 x =
      Real.sin (c * (b - x)) / Real.sin (c * (b - a)) - (b - x) / (b - a) := by
  rfl

@[simp, grind =]
theorem exactBasisBubble1D_one (c a b x : ℝ) :
    exactBasisBubble1D c a b 1 x =
      Real.sin (c * (x - a)) / Real.sin (c * (b - a)) - (x - a) / (b - a) := by
  rfl

theorem contDiff_exactBasisBubble1D (c a b : ℝ) (i : Fin 2) :
    ContDiff ℝ ⊤ (exactBasisBubble1D c a b i) := by
  fin_cases i
  · change ContDiff ℝ ⊤
      (fun x ↦ Real.sin (c * (b - x)) / Real.sin (c * (b - a)) - (b - x) / (b - a))
    exact ((Real.contDiff_sin.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).div_const _).sub
      ((contDiff_const.sub contDiff_id).div_const _)
  · change ContDiff ℝ ⊤
      (fun x ↦ Real.sin (c * (x - a)) / Real.sin (c * (b - a)) - (x - a) / (b - a))
    exact ((Real.contDiff_sin.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _).sub
      ((contDiff_id.sub contDiff_const).div_const _)

theorem iteratedDeriv_two_exactBasisBubble1D_zero (c a b x : ℝ) :
    iteratedDeriv 2 (exactBasisBubble1D c a b 0) x =
      -(c ^ 2 * Real.sin (c * (b - x)) / Real.sin (c * (b - a))) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (exactBasisBubble1D c a b 0) =
      fun y ↦ -c * Real.cos (c * (b - y)) / Real.sin (c * (b - a)) - (-1 / (b - a)) := by
    ext y
    have h1 : HasDerivAt (fun z ↦ Real.sin (c * (b - z)) / Real.sin (c * (b - a)))
        (Real.cos (c * (b - y)) * (-c) / Real.sin (c * (b - a))) y := by
      have hlin : HasDerivAt (fun z ↦ c * (b - z)) (-c) y := by
        simpa using ((hasDerivAt_id y).const_sub b).const_mul c
      exact ((Real.hasDerivAt_sin (c * (b - y))).comp y hlin).div_const (Real.sin (c * (b - a)))
    have h1' : HasDerivAt (fun z ↦ Real.sin (c * (b - z)) / Real.sin (c * (b - a)))
        (-c * Real.cos (c * (b - y)) / Real.sin (c * (b - a))) y := by
      convert h1 using 1
      ring
    have h2 : HasDerivAt (fun z ↦ (b - z) / (b - a)) (-1 / (b - a)) y := by
      simpa [neg_div] using ((hasDerivAt_id y).const_sub b).div_const (b - a)
    exact (h1'.sub h2).deriv
  have hd2 : HasDerivAt
      (fun y ↦ -c * Real.cos (c * (b - y)) / Real.sin (c * (b - a)) - (-1 / (b - a)))
      (-(c ^ 2 * Real.sin (c * (b - x)) / Real.sin (c * (b - a)))) x := by
    have hlin : HasDerivAt (fun z ↦ c * (b - z)) (-c) x := by
      simpa using ((hasDerivAt_id x).const_sub b).const_mul c
    have hcos : HasDerivAt (fun z ↦ -c * Real.cos (c * (b - z)))
        (-c * (-Real.sin (c * (b - x)) * (-c))) x :=
      ((Real.hasDerivAt_cos (c * (b - x))).comp x hlin).const_mul (-c)
    convert (hcos.div_const (Real.sin (c * (b - a)))).sub_const (-1 / (b - a)) using 1
    ring
  rw [hd1, hd2.deriv]

theorem iteratedDeriv_two_exactBasisBubble1D_one (c a b x : ℝ) :
    iteratedDeriv 2 (exactBasisBubble1D c a b 1) x =
      -(c ^ 2 * Real.sin (c * (x - a)) / Real.sin (c * (b - a))) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (exactBasisBubble1D c a b 1) =
      fun y ↦ c * Real.cos (c * (y - a)) / Real.sin (c * (b - a)) - 1 / (b - a) := by
    ext y
    have h1 : HasDerivAt (fun z ↦ Real.sin (c * (z - a)) / Real.sin (c * (b - a)))
        (Real.cos (c * (y - a)) * c / Real.sin (c * (b - a))) y := by
      have hlin : HasDerivAt (fun z ↦ c * (z - a)) c y := by
        simpa using ((hasDerivAt_id y).sub_const a).const_mul c
      exact ((Real.hasDerivAt_sin (c * (y - a))).comp y hlin).div_const (Real.sin (c * (b - a)))
    have h1' : HasDerivAt (fun z ↦ Real.sin (c * (z - a)) / Real.sin (c * (b - a)))
        (c * Real.cos (c * (y - a)) / Real.sin (c * (b - a))) y := by
      convert h1 using 1
      ring
    have h2 : HasDerivAt (fun z ↦ (z - a) / (b - a)) (1 / (b - a)) y := by
      simpa using ((hasDerivAt_id y).sub_const a).div_const (b - a)
    exact (h1'.sub h2).deriv
  have hd2 : HasDerivAt
      (fun y ↦ c * Real.cos (c * (y - a)) / Real.sin (c * (b - a)) - 1 / (b - a))
      (-(c ^ 2 * Real.sin (c * (x - a)) / Real.sin (c * (b - a)))) x := by
    have hlin : HasDerivAt (fun z ↦ c * (z - a)) c x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul c
    have hcos := (((Real.hasDerivAt_cos (c * (x - a))).comp x hlin).const_mul c).div_const
      (Real.sin (c * (b - a))) |>.sub_const (1 / (b - a))
    have hval : deriv (fun y ↦
          c * Real.cos (c * (y - a)) / Real.sin (c * (b - a)) - 1 / (b - a)) x =
        c * (-Real.sin (c * (x - a)) * c) / Real.sin (c * (b - a)) := by
      simpa using hcos.deriv
    have hd2' : HasDerivAt
        (fun y ↦ c * Real.cos (c * (y - a)) / Real.sin (c * (b - a)) - 1 / (b - a))
        (c * (-Real.sin (c * (x - a)) * c) / Real.sin (c * (b - a))) x := by
      have hdf : DifferentiableAt ℝ
          (fun y ↦ c * Real.cos (c * (y - a)) / Real.sin (c * (b - a)) - 1 / (b - a)) x :=
        hcos.differentiableAt
      rw [← hval]
      exact hdf.hasDerivAt
    convert hd2' using 1
    ring
  rw [hd1, hd2.deriv]

/-- The exact basis bubbles $\varphi_0, \varphi_1$ solve the homogeneous-Dirichlet basis bubble
boundary value problem $-\varphi_i'' - c^2 \varphi_i = c^2 \psi_i$ on $[a, b]$. -/
theorem exactBasisBubble1D_solves_bvp {c a b : ℝ} (hab : a ≠ b)
    (hsin : Real.sin (c * (b - a)) ≠ 0) (i : Fin 2) :
    exactBasisBubble1D c a b i a = 0 ∧
      exactBasisBubble1D c a b i b = 0 ∧
      ∀ x : ℝ, helmholtzOp1D c (exactBasisBubble1D c a b i) x =
        c ^ 2 * localShape1D a b i x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  fin_cases i
  · refine ⟨?_, ?_, fun x ↦ ?_⟩
    · simp [div_self hsin, div_self hba]
    · simp
    · change helmholtzOp1D c (exactBasisBubble1D c a b 0) x = c ^ 2 * localShape1D a b 0 x
      rw [helmholtzOp1D_def, iteratedDeriv_two_exactBasisBubble1D_zero]
      simp only [exactBasisBubble1D_zero, localShape1D_zero]
      ring
  · refine ⟨?_, ?_, fun x ↦ ?_⟩
    · simp
    · simp [div_self hsin, div_self hba]
    · change helmholtzOp1D c (exactBasisBubble1D c a b 1) x = c ^ 2 * localShape1D a b 1 x
      rw [helmholtzOp1D_def, iteratedDeriv_two_exactBasisBubble1D_one]
      simp only [exactBasisBubble1D_one, localShape1D_one]
      ring

/-- Two-level linear superposition on $[a, b]$: if $\varphi_0, \varphi_1$ solve the basis bubble
equations $\mathcal{L}\varphi_i = c^2 \psi_i$ with zero boundary values and $\varphi_f$ solves the
source bubble equation $\mathcal{L}\varphi_f = f$ with zero boundary values, then for
$u_L = d_0 \psi_0 + d_1 \psi_1$, the combination $u_B = d_0 \varphi_0 + d_1 \varphi_1 + \varphi_f$
strongly solves $\mathcal{L}u_B = -\mathcal{L}u_L + f$ with $u_B(a) = u_B(b) = 0$. -/
theorem two_level_bubble_superposition {c a b : ℝ} (d : Fin 2 → ℝ) {φ : Fin 2 → ℝ → ℝ}
    {φf f : ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ 2 (φ i)) (hφf : ContDiff ℝ 2 φf)
    (hφ_pde : ∀ i, ∀ x ∈ Set.Icc a b, helmholtzOp1D c (φ i) x = c ^ 2 * localShape1D a b i x)
    (hφ_bc : ∀ i, φ i a = 0 ∧ φ i b = 0)
    (hφf_pde : ∀ x ∈ Set.Icc a b, helmholtzOp1D c φf x = f x)
    (hφf_bc : φf a = 0 ∧ φf b = 0) :
    let uL := fun x ↦ ∑ i : Fin 2, d i * localShape1D a b i x
    let uB := fun x ↦ (∑ i : Fin 2, d i * φ i x) + φf x
    uB a = 0 ∧ uB b = 0 ∧
      ∀ x ∈ Set.Icc a b, helmholtzOp1D c uB x = -helmholtzOp1D c uL x + f x := by
  dsimp only
  refine ⟨?_, ?_, fun x hx ↦ ?_⟩
  · simp [Fin.sum_univ_two, (hφ_bc 0).1, (hφ_bc 1).1, hφf_bc.1]
  · simp [Fin.sum_univ_two, (hφ_bc 0).2, (hφ_bc 1).2, hφf_bc.2]
  · have hc0 : ContDiff ℝ 2 (fun y ↦ d 0 * φ 0 y) := contDiff_const.mul (hφ 0)
    have hc1 : ContDiff ℝ 2 (fun y ↦ d 1 * φ 1 y) := contDiff_const.mul (hφ 1)
    have hls0 : ContDiff ℝ 2 (fun y ↦ d 0 * localShape1D a b 0 y) :=
      contDiff_const.mul ((contDiff_localShape1D a b 0).of_le le_top)
    have hls1 : ContDiff ℝ 2 (fun y ↦ d 1 * localShape1D a b 1 y) :=
      contDiff_const.mul ((contDiff_localShape1D a b 1).of_le le_top)
    have ha1 := helmholtzOp1D_add c (hc0.add hc1) hφf x
    have ha2 := helmholtzOp1D_add c hc0 hc1 x
    have ha3 := helmholtzOp1D_add c hls0 hls1 x
    have huB_eq : (fun z ↦ (∑ i : Fin 2, d i * φ i z) + φf z) =
        fun z ↦ (d 0 * φ 0 z + d 1 * φ 1 z) + φf z := by
      ext z; simp [Fin.sum_univ_two]
    have huL_eq : (fun z ↦ ∑ i : Fin 2, d i * localShape1D a b i z) =
        fun z ↦ d 0 * localShape1D a b 0 z + d 1 * localShape1D a b 1 z := by
      ext z; simp [Fin.sum_univ_two]
    have ha1' : helmholtzOp1D c (fun z ↦ (d 0 * φ 0 z + d 1 * φ 1 z) + φf z) x =
        helmholtzOp1D c (fun z ↦ d 0 * φ 0 z + d 1 * φ 1 z) x + helmholtzOp1D c φf x := ha1
    have ha2' : helmholtzOp1D c (fun z ↦ d 0 * φ 0 z + d 1 * φ 1 z) x =
        helmholtzOp1D c (fun z ↦ d 0 * φ 0 z) x + helmholtzOp1D c (fun z ↦ d 1 * φ 1 z) x := ha2
    have ha3' : helmholtzOp1D c
          (fun z ↦ d 0 * localShape1D a b 0 z + d 1 * localShape1D a b 1 z) x =
        helmholtzOp1D c (fun z ↦ d 0 * localShape1D a b 0 z) x +
          helmholtzOp1D c (fun z ↦ d 1 * localShape1D a b 1 z) x := ha3
    rw [huB_eq, huL_eq, ha1', ha2', ha3', helmholtzOp1D_smul, helmholtzOp1D_smul,
      hφ_pde 0 x hx, hφ_pde 1 x hx, hφf_pde x hx, helmholtzOp1D_smul, helmholtzOp1D_smul,
      helmholtzOp1D_localShape1D, helmholtzOp1D_localShape1D]
    ring

/-- Element-level condensed variational expansion: for $u_L = \sum_i d_i \psi_i$ and
$u_B = \sum_i d_i \varphi_i + \varphi_f$ with $C^1$ bubbles vanishing at $a, b$ and an affine test
function $\psi(x) = \alpha + \beta x$, the condensed sum $a_{[a,b]}(u_L, \psi) +
a_{[a,b]}(u_B, \psi)$ equals the element matrix left-hand side minus $c^2 (\varphi_f, \psi)$. -/
theorem elem_condensed_form_expansion (c a b α β : ℝ) (d : Fin 2 → ℝ) {φ : Fin 2 → ℝ → ℝ}
    {φf : ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hφf : ContDiff ℝ 1 φf)
    (hφ_bc : ∀ i, φ i a = 0 ∧ φ i b = 0) (hφf_bc : φf a = 0 ∧ φf b = 0) :
    let ψ := fun x ↦ α + β * x
    let uL := fun x ↦ ∑ i : Fin 2, d i * localShape1D a b i x
    let uB := fun x ↦ (∑ i : Fin 2, d i * φ i x) + φf x
    helmholtzElemForm1D c a b uL ψ + helmholtzElemForm1D c a b uB ψ =
      (∑ i : Fin 2, d i *
        (l2InnerElem1D a b (deriv (localShape1D a b i)) (deriv ψ) -
          c ^ 2 * l2InnerElem1D a b (localShape1D a b i) ψ -
          c ^ 2 * l2InnerElem1D a b (φ i) ψ)) -
        c ^ 2 * l2InnerElem1D a b φf ψ := by
  intro ψ uL uB
  have hψ : ContDiff ℝ 1 ψ := contDiff_const.add (contDiff_const.mul contDiff_id)
  have huL_eq : uL = (fun x ↦ d 0 * localShape1D a b 0 x) +
      fun x ↦ d 1 * localShape1D a b 1 x := by
    ext x; simp [uL, Fin.sum_univ_two]
  have huB_eq : uB = ((fun x ↦ d 0 * φ 0 x) + fun x ↦ d 1 * φ 1 x) + φf := by
    ext x; simp [uB, Fin.sum_univ_two]
  have hls0 : ContDiff ℝ 1 (fun x ↦ d 0 * localShape1D a b 0 x) :=
    contDiff_const.mul ((contDiff_localShape1D a b 0).of_le le_top)
  have hls1 : ContDiff ℝ 1 (fun x ↦ d 1 * localShape1D a b 1 x) :=
    contDiff_const.mul ((contDiff_localShape1D a b 1).of_le le_top)
  have hcφ0 : ContDiff ℝ 1 (fun x ↦ d 0 * φ 0 x) := contDiff_const.mul (hφ 0)
  have hcφ1 : ContDiff ℝ 1 (fun x ↦ d 1 * φ 1 x) := contDiff_const.mul (hφ 1)
  have h1 := helmholtzElemForm1D_add_left_of_contDiff c a b (hcφ0.add hcφ1) hφf hψ
  have h2 := helmholtzElemForm1D_add_left_of_contDiff c a b hcφ0 hcφ1 hψ
  have h3 := helmholtzElemForm1D_add_left_of_contDiff c a b hls0 hls1 hψ
  have huB_eq' : uB = ((fun x ↦ d 0 * φ 0 x) + fun x ↦ d 1 * φ 1 x) + φf := huB_eq
  rw [huB_eq']
  have h1' : helmholtzElemForm1D c a b (((fun x ↦ d 0 * φ 0 x) + fun x ↦ d 1 * φ 1 x) + φf) ψ =
      helmholtzElemForm1D c a b ((fun x ↦ d 0 * φ 0 x) + fun x ↦ d 1 * φ 1 x) ψ +
        helmholtzElemForm1D c a b φf ψ := h1
  rw [h1', h2, helmholtzElemForm1D_smul_left, helmholtzElemForm1D_smul_left,
    huL_eq, h3, helmholtzElemForm1D_smul_left, helmholtzElemForm1D_smul_left,
    (helmholtzElemForm1D_bubble_contDiff c a b α β (hφ 0) (hφ_bc 0).1 (hφ_bc 0).2).2,
    (helmholtzElemForm1D_bubble_contDiff c a b α β (hφ 1) (hφ_bc 1).1 (hφ_bc 1).2).2,
    (helmholtzElemForm1D_bubble_contDiff c a b α β hφf hφf_bc.1 hφf_bc.2).2]
  simp only [Fin.sum_univ_two, helmholtzElemForm1D_def, l2InnerElem1D_def]
  ring

/-- Repaired element-level condensed matrix equation: $a_{[a,b]}(u_L, \psi) + a_{[a,b]}(u_B, \psi)
= (f, \psi)_{[a,b]}$ is equivalent to moving the $-c^2 (\varphi_f, \psi)_{[a,b]}$ source-bubble
contribution to the right-hand side as $(f, \psi)_{[a,b]} + c^2 (\varphi_f, \psi)_{[a,b]}$. -/
theorem repaired_elem_matrix_iff (c a b α β : ℝ) (d : Fin 2 → ℝ) {φ : Fin 2 → ℝ → ℝ}
    {φf f : ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hφf : ContDiff ℝ 1 φf)
    (hφ_bc : ∀ i, φ i a = 0 ∧ φ i b = 0) (hφf_bc : φf a = 0 ∧ φf b = 0) :
    let ψ := fun x ↦ α + β * x
    let uL := fun x ↦ ∑ i : Fin 2, d i * localShape1D a b i x
    let uB := fun x ↦ (∑ i : Fin 2, d i * φ i x) + φf x
    (helmholtzElemForm1D c a b uL ψ + helmholtzElemForm1D c a b uB ψ =
        l2InnerElem1D a b f ψ) ↔
      (∑ i : Fin 2, d i *
        (l2InnerElem1D a b (deriv (localShape1D a b i)) (deriv ψ) -
          c ^ 2 * l2InnerElem1D a b (localShape1D a b i) ψ -
          c ^ 2 * l2InnerElem1D a b (φ i) ψ) =
        l2InnerElem1D a b f ψ + c ^ 2 * l2InnerElem1D a b φf ψ) := by
  dsimp only
  rw [elem_condensed_form_expansion c a b α β d hφ hφf hφ_bc hφf_bc]
  constructor <;> intro h <;> linarith

/-- Repaired global condensed matrix equation summed over all elements $K_k = [x_k, x_{k+1}]$ of a
1D mesh $M$: the global condensed equation holds if and only if the element matrix sum equals
$(f, \psi_j) + \sum_k c^2 (\varphi_{f,k}, \psi_j)_{K_k}$ (reducing to $(f, \psi_j)$ when
$\varphi_{f,k} \equiv 0$). -/
theorem repaired_global_matrix_iff {n : ℕ} (M : Mesh1D n) (c : ℝ)
    (d : Fin (n + 1) → Fin 2 → ℝ) (φ : Fin (n + 1) → Fin 2 → ℝ → ℝ)
    (φf : Fin (n + 1) → ℝ → ℝ) (f ψ : ℝ → ℝ)
    (hφ : ∀ k i, ContDiff ℝ 1 (φ k i)) (hφf : ∀ k, ContDiff ℝ 1 (φf k))
    (hφ_bc : ∀ k i, φ k i (M.node k.castSucc) = 0 ∧ φ k i (M.node k.succ) = 0)
    (hφf_bc : ∀ k, φf k (M.node k.castSucc) = 0 ∧ φf k (M.node k.succ) = 0)
    (hψ : IsPiecewiseAffine1D M ψ) :
    (∑ k : Fin (n + 1),
        (helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
            (fun x ↦ ∑ i : Fin 2, d k i * localShape1D (M.node k.castSucc) (M.node k.succ) i x) ψ +
          helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
            (fun x ↦ (∑ i : Fin 2, d k i * φ k i x) + φf k x) ψ) =
        l2Inner1D f ψ) ↔
      (∑ k : Fin (n + 1), ∑ i : Fin 2, d k i *
          (l2InnerElem1D (M.node k.castSucc) (M.node k.succ)
              (deriv (localShape1D (M.node k.castSucc) (M.node k.succ) i)) (deriv ψ) -
            c ^ 2 * l2InnerElem1D (M.node k.castSucc) (M.node k.succ)
              (localShape1D (M.node k.castSucc) (M.node k.succ) i) ψ -
            c ^ 2 * l2InnerElem1D (M.node k.castSucc) (M.node k.succ) (φ k i) ψ) =
        l2Inner1D f ψ +
          ∑ k : Fin (n + 1), c ^ 2 *
            l2InnerElem1D (M.node k.castSucc) (M.node k.succ) (φf k) ψ) := by
  have hψ' := hψ
  rw [isPiecewiseAffine1D_def] at hψ'
  have helem : ∀ k : Fin (n + 1),
      helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
          (fun x ↦ ∑ i : Fin 2, d k i * localShape1D (M.node k.castSucc) (M.node k.succ) i x) ψ +
        helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
          (fun x ↦ (∑ i : Fin 2, d k i * φ k i x) + φf k x) ψ =
      (∑ i : Fin 2, d k i *
          (l2InnerElem1D (M.node k.castSucc) (M.node k.succ)
              (deriv (localShape1D (M.node k.castSucc) (M.node k.succ) i)) (deriv ψ) -
            c ^ 2 * l2InnerElem1D (M.node k.castSucc) (M.node k.succ)
              (localShape1D (M.node k.castSucc) (M.node k.succ) i) ψ -
            c ^ 2 * l2InnerElem1D (M.node k.castSucc) (M.node k.succ) (φ k i) ψ)) -
        c ^ 2 * l2InnerElem1D (M.node k.castSucc) (M.node k.succ) (φf k) ψ := by
    intro k
    obtain ⟨α, β, hαβ⟩ := hψ'.2 k
    let ψaff := fun x ↦ α + β * x
    have hderiv_congr : ∀ g : ℝ → ℝ,
        ∫ x in M.node k.castSucc..M.node k.succ, deriv g x * deriv ψ x =
          ∫ x in M.node k.castSucc..M.node k.succ, deriv g x * deriv ψaff x := by
      intro g
      refine intervalIntegral.integral_congr_Ioo_of_le (M.elem_le k) fun x hx ↦ ?_
      have hloc : ψ =ᶠ[nhds x] ψaff :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Set.Ioo (M.node k.castSucc) (M.node k.succ), Ioo_mem_nhds hx.1 hx.2,
            fun y hy ↦ hαβ y (Set.Ioo_subset_Icc_self hy)⟩
      rw [hloc.deriv_eq]
    have hval_congr : ∀ g : ℝ → ℝ,
        ∫ x in M.node k.castSucc..M.node k.succ, g x * ψ x =
          ∫ x in M.node k.castSucc..M.node k.succ, g x * ψaff x := by
      intro g
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (M.elem_le k)] at hx
      rw [hαβ x hx]
    have hform_congr : ∀ g : ℝ → ℝ,
        helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ) g ψ =
          helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ) g ψaff := by
      intro g
      simp only [helmholtzElemForm1D_def, hderiv_congr g, hval_congr g]
    have hexp := elem_condensed_form_expansion c (M.node k.castSucc) (M.node k.succ) α β (d k)
      (hφ k) (hφf k) (hφ_bc k) (hφf_bc k)
    dsimp only at hexp
    rw [hform_congr, hform_congr, hexp]
    have hd0 := hderiv_congr (localShape1D (M.node k.castSucc) (M.node k.succ) 0)
    have hd1 := hderiv_congr (localShape1D (M.node k.castSucc) (M.node k.succ) 1)
    have hv0 := hval_congr (localShape1D (M.node k.castSucc) (M.node k.succ) 0)
    have hv1 := hval_congr (localShape1D (M.node k.castSucc) (M.node k.succ) 1)
    have hφ0 := hval_congr (φ k 0)
    have hφ1 := hval_congr (φ k 1)
    have hφf_v := hval_congr (φf k)
    simp only [Fin.sum_univ_two, l2InnerElem1D_def] at hd0 hd1 hv0 hv1 hφ0 hφ1 hφf_v ⊢
    rw [hd0, hd1, hv0, hv1, hφ0, hφ1, hφf_v]
  simp_rw [helem, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

/-- Counterexample for Erratum 1 on the concrete 2-element uniform mesh $0 < 1/2 < 1$ with wave
number $c = 1$ and constant source $f(x) = 1$: the smooth exact solution $u$, its piecewise-linear
nodal interpolant $u_L$, exact basis bubbles $\varphi_{k,i}$, and exact source bubbles
$\varphi_{f,k}$ satisfy every standing assumption of the paper (the BVP, bubble equations, and
condensed variational equation), yet the unaugmented matrix equation omitting $+\sum_k c^2
(\varphi_{f,k}, \psi_1)_{K_k}$ is strictly false. -/
theorem erratum1_matrix_rhs_counterexample :
    let M : Mesh1D 1 := uniformMesh1D 1
    let c : ℝ := 1
    let f : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ := fun x ↦
      -1 + Real.cos x + ((2 - Real.cos 1) / Real.sin 1) * Real.sin x
    let ψ₁ : ℝ → ℝ := nodalHat1D M 1
    let d : Fin 2 → Fin 2 → ℝ := fun k i ↦
      Fin.cases (u (M.node k.castSucc)) (fun _ ↦ u (M.node k.succ)) i
    let φ : Fin 2 → Fin 2 → ℝ → ℝ := fun k i ↦
      exactBasisBubble1D c (M.node k.castSucc) (M.node k.succ) i
    let φf : Fin 2 → ℝ → ℝ := fun k x ↦
      Real.cos (x - (M.node k.castSucc + M.node k.succ) / 2) /
        Real.cos ((M.node k.succ - M.node k.castSucc) / 2) - 1
    (ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 1 ∧ ∀ x : ℝ, helmholtzOp1D c u x = f x) ∧
    (∀ k : Fin 2, ∀ i : Fin 2,
      φ k i (M.node k.castSucc) = 0 ∧ φ k i (M.node k.succ) = 0 ∧
        ∀ x : ℝ, helmholtzOp1D c (φ k i) x =
          c ^ 2 * localShape1D (M.node k.castSucc) (M.node k.succ) i x) ∧
    (∀ k : Fin 2,
      φf k (M.node k.castSucc) = 0 ∧ φf k (M.node k.succ) = 0 ∧
        ∀ x : ℝ, helmholtzOp1D c (φf k) x = f x) ∧
    (∑ k : Fin 2,
        (helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
            (fun x ↦ ∑ i : Fin 2, d k i * localShape1D (M.node k.castSucc) (M.node k.succ) i x)
            ψ₁ +
          helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
            (fun x ↦ (∑ i : Fin 2, d k i * φ k i x) + φf k x) ψ₁) =
        l2Inner1D f ψ₁) ∧
    (∑ k : Fin 2, ∑ i : Fin 2, d k i *
        (l2InnerElem1D (M.node k.castSucc) (M.node k.succ)
            (deriv (localShape1D (M.node k.castSucc) (M.node k.succ) i)) (deriv ψ₁) -
          c ^ 2 * l2InnerElem1D (M.node k.castSucc) (M.node k.succ)
            (localShape1D (M.node k.castSucc) (M.node k.succ) i) ψ₁ -
          c ^ 2 * l2InnerElem1D (M.node k.castSucc) (M.node k.succ) (φ k i) ψ₁) ≠
      l2Inner1D f ψ₁) := by
  intro M c f u ψ₁ d φ φf
  have h1_lt_pi : (1 : ℝ) < Real.pi := lt_of_lt_of_le one_lt_two Real.two_le_pi
  have hsin1_ne : Real.sin 1 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi zero_lt_one h1_lt_pi).ne'
  have hlen : ∀ k : Fin 2, M.node k.succ - M.node k.castSucc = 1 / 2 := by
    intro k
    have hl := uniformMesh1D_elem_length 1 k
    change (uniformMesh1D 1).node k.succ - (uniformMesh1D 1).node k.castSucc = 1 / 2
    rw [hl]
    norm_num
  have hsin_half_ne : ∀ k : Fin 2, Real.sin (c * (M.node k.succ - M.node k.castSucc)) ≠ 0 := by
    intro k
    rw [hlen k]
    have hpos : (0 : ℝ) < 1 * (1 / 2) := by norm_num
    have hlt : (1 : ℝ) * (1 / 2) < Real.pi := by linarith
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  have hcos_quar_pos : 0 < Real.cos (1 / 4 : ℝ) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.two_le_pi]
  have hcos_quar_ne : Real.cos (1 / 4 : ℝ) ≠ 0 := hcos_quar_pos.ne'
  have hu_smooth : ContDiff ℝ ⊤ u := by
    change ContDiff ℝ ⊤
      (fun x ↦ -1 + Real.cos x + ((2 - Real.cos 1) / Real.sin 1) * Real.sin x)
    exact (contDiff_const.add Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin)
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u 1 = 1 := by
    simp only [u]
    field_simp
    ring
  have hu_pde : ∀ x : ℝ, helmholtzOp1D c u x = f x := by
    intro x
    rw [helmholtzOp1D_apply]
    have hd1 : deriv u = fun y ↦ -Real.sin y + ((2 - Real.cos 1) / Real.sin 1) * Real.cos y := by
      ext y
      have h1 : HasDerivAt (fun z ↦ (-1 : ℝ) + Real.cos z) (0 + -Real.sin y) y :=
        (hasDerivAt_const y (-1 : ℝ)).add (Real.hasDerivAt_cos y)
      have h2 : HasDerivAt (fun z ↦ ((2 - Real.cos 1) / Real.sin 1) * Real.sin z)
          (((2 - Real.cos 1) / Real.sin 1) * Real.cos y) y :=
        (Real.hasDerivAt_sin y).const_mul ((2 - Real.cos 1) / Real.sin 1)
      convert (h1.add h2).deriv using 1
      ring
    have hd2 : HasDerivAt
        (fun y ↦ -Real.sin y + ((2 - Real.cos 1) / Real.sin 1) * Real.cos y)
        (-Real.cos x + ((2 - Real.cos 1) / Real.sin 1) * (-Real.sin x)) x :=
      (Real.hasDerivAt_sin x).neg.add
        ((Real.hasDerivAt_cos x).const_mul ((2 - Real.cos 1) / Real.sin 1))
    rw [hd1, hd2.deriv]
    simp only [u, c, f]
    ring
  have hφ_bvp : ∀ k : Fin 2, ∀ i : Fin 2,
      φ k i (M.node k.castSucc) = 0 ∧ φ k i (M.node k.succ) = 0 ∧
        ∀ x : ℝ, helmholtzOp1D c (φ k i) x =
          c ^ 2 * localShape1D (M.node k.castSucc) (M.node k.succ) i x :=
    fun k i ↦ exactBasisBubble1D_solves_bvp (M.elem_ne k) (hsin_half_ne k) i
  have hφf_smooth : ∀ k : Fin 2, ContDiff ℝ ⊤ (φf k) := by
    intro k
    change ContDiff ℝ ⊤ (fun x ↦
      Real.cos (x - (M.node k.castSucc + M.node k.succ) / 2) /
        Real.cos ((M.node k.succ - M.node k.castSucc) / 2) - 1)
    exact ((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).div_const _).sub
      contDiff_const
  have hφf_bvp : ∀ k : Fin 2,
      φf k (M.node k.castSucc) = 0 ∧ φf k (M.node k.succ) = 0 ∧
        ∀ x : ℝ, helmholtzOp1D c (φf k) x = f x := by
    intro k
    have hquar : (M.node k.succ - M.node k.castSucc) / 2 = 1 / 4 := by
      rw [hlen k]; norm_num
    refine ⟨?_, ?_, fun x ↦ ?_⟩
    · simp only [φf]
      have harg : M.node k.castSucc - (M.node k.castSucc + M.node k.succ) / 2 =
          -((M.node k.succ - M.node k.castSucc) / 2) := by ring
      rw [harg, Real.cos_neg, hquar, div_self hcos_quar_ne, sub_self]
    · simp only [φf]
      have harg : M.node k.succ - (M.node k.castSucc + M.node k.succ) / 2 =
          (M.node k.succ - M.node k.castSucc) / 2 := by ring
      rw [harg, hquar, div_self hcos_quar_ne, sub_self]
    · rw [helmholtzOp1D_apply]
      let mid := (M.node k.castSucc + M.node k.succ) / 2
      let den := Real.cos ((M.node k.succ - M.node k.castSucc) / 2)
      have hd1 : deriv (φf k) = fun y ↦ -Real.sin (y - mid) / den := by
        ext y
        have hsub : HasDerivAt (fun z ↦ z - mid) 1 y := (hasDerivAt_id y).sub_const mid
        have hcos := (Real.hasDerivAt_cos (y - mid)).comp y hsub
        have hdiv := (hcos.div_const den).sub_const 1
        have hder : deriv (fun z ↦ Real.cos (z - mid) / den - 1) y =
            -Real.sin (y - mid) * 1 / den := hdiv.deriv
        rw [hder]
        ring
      have hd2 : HasDerivAt (fun y ↦ -Real.sin (y - mid) / den) (-Real.cos (x - mid) / den) x := by
        have hsub : HasDerivAt (fun z ↦ z - mid) 1 x := (hasDerivAt_id x).sub_const mid
        have hsin := ((Real.hasDerivAt_sin (x - mid)).comp x hsub).neg.div_const den
        have hdf : DifferentiableAt ℝ (fun y ↦ -Real.sin (y - mid) / den) x :=
          hsin.differentiableAt
        have hval : deriv (fun y ↦ -Real.sin (y - mid) / den) x =
            -(Real.cos (x - mid) * 1) / den := hsin.deriv
        have hd2' := hdf.hasDerivAt
        rw [hval] at hd2'
        convert hd2' using 1
        ring
      rw [hd1, hd2.deriv]
      simp only [φf, mid, den, c, f]
      ring
  have h_ode_unique : ∀ (a b : ℝ) (w : ℝ → ℝ), a < b → b - a = 1 / 2 →
      ContDiff ℝ 2 w → (∀ x : ℝ, helmholtzOp1D 1 w x = 0) → w a = 0 → w b = 0 →
      ∀ x : ℝ, w x = 0 := by
    intro a b w _ hba hw hpde hwa hwb
    have hw' : ContDiff ℝ ((1 : ℕ) + 1) w := hw
    have hw1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hw').2.2
    have hdw_diff : Differentiable ℝ (deriv w) := (contDiff_one_iff_deriv.mp hw1).1
    have hw_diff : Differentiable ℝ w := hw.differentiable (by decide)
    have hddw : ∀ y : ℝ, deriv (deriv w) y = -w y := by
      intro y
      have hy := hpde y
      rw [helmholtzOp1D_apply] at hy
      linarith
    let A := deriv w a
    let g : ℝ → ℝ := fun y ↦ w y - A * Real.sin (y - a)
    have hg_diff : Differentiable ℝ g :=
      hw_diff.sub (differentiable_const _ |>.mul
        (Real.differentiable_sin.comp (differentiable_id.sub (differentiable_const a))))
    have hdg : deriv g = fun y ↦ deriv w y - A * Real.cos (y - a) := by
      ext y
      have h : HasDerivAt g (deriv w y - A * Real.cos (y - a)) y := by
        have hsin : HasDerivAt (fun z ↦ A * Real.sin (z - a)) (A * Real.cos (y - a)) y := by
          simpa using ((Real.hasDerivAt_sin (y - a)).comp y
            ((hasDerivAt_id y).sub_const a)).const_mul A
        exact (hw_diff y).hasDerivAt.sub hsin
      exact h.deriv
    have hdg_diff : Differentiable ℝ (deriv g) := by
      rw [hdg]
      exact hdw_diff.sub (differentiable_const _ |>.mul
        (Real.differentiable_cos.comp (differentiable_id.sub (differentiable_const a))))
    have hddg : ∀ y : ℝ, deriv (deriv g) y = -g y := by
      intro y
      have h2 : HasDerivAt (deriv g) (deriv (deriv w) y - A * (-Real.sin (y - a))) y := by
        rw [hdg]
        have hcos : HasDerivAt (fun z ↦ A * Real.cos (z - a)) (A * (-Real.sin (y - a))) y := by
          simpa using ((Real.hasDerivAt_cos (y - a)).comp y
            ((hasDerivAt_id y).sub_const a)).const_mul A
        exact (hdw_diff y).hasDerivAt.sub hcos
      rw [h2.deriv, hddw y]
      simp only [g]
      ring
    let E : ℝ → ℝ := fun y ↦ g y * g y + deriv g y * deriv g y
    have hE_diff : Differentiable ℝ E :=
      (hg_diff.mul hg_diff).add (hdg_diff.mul hdg_diff)
    have hdE : ∀ y : ℝ, deriv E y = 0 := by
      intro y
      have h1 : HasDerivAt (fun z ↦ g z * g z) (deriv g y * g y + g y * deriv g y) y :=
        (hg_diff y).hasDerivAt.mul (hg_diff y).hasDerivAt
      have h2 : HasDerivAt (fun z ↦ deriv g z * deriv g z)
          (deriv (deriv g) y * deriv g y + deriv g y * deriv (deriv g) y) y :=
        (hdg_diff y).hasDerivAt.mul (hdg_diff y).hasDerivAt
      have hsum : HasDerivAt E
          ((deriv g y * g y + g y * deriv g y) +
            (deriv (deriv g) y * deriv g y + deriv g y * deriv (deriv g) y)) y :=
        h1.add h2
      rw [hsum.deriv, hddg y]
      ring
    have hEa : E a = 0 := by
      simp [E, g, hdg, hwa, A]
    have hE_zero : ∀ y : ℝ, E y = 0 := fun y ↦ by
      rw [is_const_of_deriv_eq_zero hE_diff hdE y a, hEa]
    have hg_zero : ∀ y : ℝ, g y = 0 := fun y ↦ by
      have hy := hE_zero y
      have h1 : 0 ≤ g y * g y := mul_self_nonneg _
      have h2 : 0 ≤ deriv g y * deriv g y := mul_self_nonneg _
      nlinarith
    have hgb : g b = 0 := hg_zero b
    simp only [g, hwb, zero_sub, neg_eq_zero, hba] at hgb
    have hsin_half_pos : 0 < Real.sin (1 / 2 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    have hA : A = 0 := (mul_eq_zero.mp hgb).resolve_right hsin_half_pos.ne'
    intro x
    have hx := hg_zero x
    simp only [g, hA, zero_mul, sub_zero] at hx
    exact hx
  have helem_recon : ∀ k : Fin 2, ∀ x : ℝ,
      (∑ i : Fin 2, d k i * localShape1D (M.node k.castSucc) (M.node k.succ) i x) +
        ((∑ i : Fin 2, d k i * φ k i x) + φf k x) = u x := by
    intro k
    let a := M.node k.castSucc
    let b := M.node k.succ
    let uL := fun x ↦ ∑ i : Fin 2, d k i * localShape1D a b i x
    let uB := fun x ↦ (∑ i : Fin 2, d k i * φ k i x) + φf k x
    have huL_smooth : ContDiff ℝ 2 uL := by
      have h : uL = (fun x ↦ d k 0 * localShape1D a b 0 x) +
          fun x ↦ d k 1 * localShape1D a b 1 x := by ext x; simp [uL, Fin.sum_univ_two]
      rw [h]
      exact (contDiff_const.mul ((contDiff_localShape1D a b 0).of_le le_top)).add
        (contDiff_const.mul ((contDiff_localShape1D a b 1).of_le le_top))
    have huB_smooth : ContDiff ℝ 2 uB := by
      have h : uB = ((fun x ↦ d k 0 * φ k 0 x) + fun x ↦ d k 1 * φ k 1 x) + φf k := by
        ext x; simp [uB, Fin.sum_univ_two]
      rw [h]
      exact ((contDiff_const.mul ((contDiff_exactBasisBubble1D c a b 0).of_le le_top)).add
        (contDiff_const.mul ((contDiff_exactBasisBubble1D c a b 1).of_le le_top))).add
        ((hφf_smooth k).of_le le_top)
    let w := fun x ↦ (uL x + uB x) - u x
    have hw_smooth : ContDiff ℝ 2 w := (huL_smooth.add huB_smooth).sub (hu_smooth.of_le le_top)
    have hsup := two_level_bubble_superposition (d k)
      (fun i ↦ (contDiff_exactBasisBubble1D c a b i).of_le le_top)
      ((hφf_smooth k).of_le le_top)
      (fun i x _ ↦ (hφ_bvp k i).2.2 x)
      (fun i ↦ ⟨(hφ_bvp k i).1, (hφ_bvp k i).2.1⟩)
      (fun x _ ↦ (hφf_bvp k).2.2 x)
      ⟨(hφf_bvp k).1, (hφf_bvp k).2.1⟩
    have hw_pde : ∀ x : ℝ, helmholtzOp1D 1 w x = 0 := by
      intro x
      have hls0 : ContDiff ℝ 2 (fun y ↦ d k 0 * localShape1D a b 0 y) :=
        contDiff_const.mul ((contDiff_localShape1D a b 0).of_le le_top)
      have hls1 : ContDiff ℝ 2 (fun y ↦ d k 1 * localShape1D a b 1 y) :=
        contDiff_const.mul ((contDiff_localShape1D a b 1).of_le le_top)
      have hbb0 : ContDiff ℝ 2 (fun y ↦ d k 0 * φ k 0 y) :=
        contDiff_const.mul ((contDiff_exactBasisBubble1D c a b 0).of_le le_top)
      have hbb1 : ContDiff ℝ 2 (fun y ↦ d k 1 * φ k 1 y) :=
        contDiff_const.mul ((contDiff_exactBasisBubble1D c a b 1).of_le le_top)
      have h0 := helmholtzOp1D_sub c ((hls0.add hls1).add ((hbb0.add hbb1).add
        ((hφf_smooth k).of_le le_top))) (hu_smooth.of_le le_top) x
      have h1 := helmholtzOp1D_add c (hls0.add hls1) ((hbb0.add hbb1).add
        ((hφf_smooth k).of_le le_top)) x
      have h2 := helmholtzOp1D_add c hls0 hls1 x
      have h3 := helmholtzOp1D_add c (hbb0.add hbb1) ((hφf_smooth k).of_le le_top) x
      have h4 := helmholtzOp1D_add c hbb0 hbb1 x
      have hw_eq : w = (fun y ↦ d k 0 * localShape1D a b 0 y + d k 1 * localShape1D a b 1 y +
          (d k 0 * φ k 0 y + d k 1 * φ k 1 y + φf k y)) - u := by
        ext y; simp [w, uL, uB, Fin.sum_univ_two]
      have h1' : helmholtzOp1D c (fun x ↦
            d k 0 * localShape1D a b 0 x + d k 1 * localShape1D a b 1 x +
              (d k 0 * φ k 0 x + d k 1 * φ k 1 x + φf k x)) x =
          helmholtzOp1D c (fun x ↦ d k 0 * localShape1D a b 0 x +
            d k 1 * localShape1D a b 1 x) x +
          helmholtzOp1D c (fun x ↦ d k 0 * φ k 0 x + d k 1 * φ k 1 x + φf k x) x := h1
      have h2' : helmholtzOp1D c (fun x ↦
            d k 0 * localShape1D a b 0 x + d k 1 * localShape1D a b 1 x) x =
          helmholtzOp1D c (fun y ↦ d k 0 * localShape1D a b 0 y) x +
            helmholtzOp1D c (fun y ↦ d k 1 * localShape1D a b 1 y) x := h2
      have h3' : helmholtzOp1D c (fun x ↦ d k 0 * φ k 0 x + d k 1 * φ k 1 x + φf k x) x =
          helmholtzOp1D c (fun x ↦ d k 0 * φ k 0 x + d k 1 * φ k 1 x) x +
            helmholtzOp1D c (φf k) x := h3
      have h4' : helmholtzOp1D c (fun x ↦ d k 0 * φ k 0 x + d k 1 * φ k 1 x) x =
          helmholtzOp1D c (fun y ↦ d k 0 * φ k 0 y) x +
            helmholtzOp1D c (fun y ↦ d k 1 * φ k 1 y) x := h4
      change helmholtzOp1D c w x = 0
      rw [hw_eq, h0, h1', h2', h3', h4', helmholtzOp1D_smul, helmholtzOp1D_smul,
        helmholtzOp1D_localShape1D, helmholtzOp1D_localShape1D,
        helmholtzOp1D_smul, helmholtzOp1D_smul, (hφ_bvp k 0).2.2 x, (hφ_bvp k 1).2.2 x,
        (hφf_bvp k).2.2 x, hu_pde x]
      ring
    have hls_ep := localShape1D_endpoints (M.elem_ne k)
    have hwa : w a = 0 := by
      simp only [w, uL, Fin.sum_univ_two, d]
      rw [hls_ep.1, hls_ep.2.2.1]
      have hB : uB a = 0 := hsup.1
      rw [hB]
      change u (M.node k.castSucc) * 1 + u (M.node k.succ) * 0 + 0 - u (M.node k.castSucc) = 0
      ring
    have hwb : w b = 0 := by
      simp only [w, uL, Fin.sum_univ_two, d]
      rw [hls_ep.2.1, hls_ep.2.2.2]
      have hB : uB b = 0 := hsup.2.1
      rw [hB]
      change u (M.node k.castSucc) * 0 + u (M.node k.succ) * 1 + 0 - u (M.node k.succ) = 0
      ring
    intro x
    have hwx := h_ode_unique a b w (M.elem_lt k) (hlen k) hw_smooth hw_pde hwa hwb x
    linarith
  have hψ₁_aff : IsPiecewiseAffine1D M ψ₁ := isPiecewiseAffine1D_nodalHat1D M 1
  have hψ₁_cont : Continuous ψ₁ := continuous_nodalHat1D M 1
  have hψ₁_0 : ψ₁ 0 = 0 := by
    change nodalHat1D M 1 0 = 0
    conv_lhs => rw [← M.node_zero, nodalHat1D_node]
    simp
  have hψ₁_1 : ψ₁ 1 = 0 := by
    change nodalHat1D M 1 1 = 0
    conv_lhs => rw [← M.node_last, nodalHat1D_node]
    simp
  have hvar_holds : ∑ k : Fin 2,
      (helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
          (fun x ↦ ∑ i : Fin 2, d k i * localShape1D (M.node k.castSucc) (M.node k.succ) i x) ψ₁ +
        helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
          (fun x ↦ (∑ i : Fin 2, d k i * φ k i x) + φf k x) ψ₁) =
      l2Inner1D f ψ₁ := by
    have hψ_elem : ∀ k : Fin 2, ∃ α β : ℝ,
        ∀ x ∈ Set.Icc (M.node k.castSucc) (M.node k.succ), ψ₁ x = α + β * x :=
      (isPiecewiseAffine1D_def M ψ₁ |>.mp hψ₁_aff).2
    have hsum_u : ∑ k : Fin 2,
        (helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
            (fun x ↦ ∑ i : Fin 2, d k i * localShape1D (M.node k.castSucc) (M.node k.succ) i x)
            ψ₁ +
          helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
            (fun x ↦ (∑ i : Fin 2, d k i * φ k i x) + φf k x) ψ₁) =
        ∑ k : Fin 2, helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ) u ψ₁ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      obtain ⟨α, β, hαβ⟩ := hψ_elem k
      let ψaff := fun x ↦ α + β * x
      have hcongr : ∀ g : ℝ → ℝ,
          helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ) g ψ₁ =
            helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ) g ψaff := by
        intro g
        simp only [helmholtzElemForm1D_def]
        congr 1
        · refine intervalIntegral.integral_congr_Ioo_of_le (M.elem_le k) fun x hx ↦ ?_
          have hloc : ψ₁ =ᶠ[nhds x] ψaff :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨Set.Ioo (M.node k.castSucc) (M.node k.succ), Ioo_mem_nhds hx.1 hx.2,
                fun y hy ↦ hαβ y (Set.Ioo_subset_Icc_self hy)⟩
          rw [hloc.deriv_eq]
        · congr 1
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le (M.elem_le k)] at hx
          rw [hαβ x hx]
      let uLk := fun x ↦ ∑ i : Fin 2, d k i * localShape1D (M.node k.castSucc) (M.node k.succ) i x
      let uBk := fun x ↦ (∑ i : Fin 2, d k i * φ k i x) + φf k x
      have huLk_c1 : ContDiff ℝ 1 uLk := by
        have h : uLk = (fun x ↦ d k 0 * localShape1D (M.node k.castSucc) (M.node k.succ) 0 x) +
            fun x ↦ d k 1 * localShape1D (M.node k.castSucc) (M.node k.succ) 1 x := by
          ext x; simp [uLk, Fin.sum_univ_two]
        rw [h]
        exact (contDiff_const.mul ((contDiff_localShape1D _ _ 0).of_le le_top)).add
          (contDiff_const.mul ((contDiff_localShape1D _ _ 1).of_le le_top))
      have huBk_c1 : ContDiff ℝ 1 uBk := by
        have h : uBk = ((fun x ↦ d k 0 * φ k 0 x) + fun x ↦ d k 1 * φ k 1 x) + φf k := by
          ext x; simp [uBk, Fin.sum_univ_two]
        rw [h]
        exact ((contDiff_const.mul ((contDiff_exactBasisBubble1D _ _ _ 0).of_le le_top)).add
          (contDiff_const.mul ((contDiff_exactBasisBubble1D _ _ _ 1).of_le le_top))).add
          ((hφf_smooth k).of_le le_top)
      have hψaff_c1 : ContDiff ℝ 1 ψaff := contDiff_const.add (contDiff_const.mul contDiff_id)
      rw [hcongr uLk, hcongr uBk, hcongr u,
        ← helmholtzElemForm1D_add_left_of_contDiff c _ _ huLk_c1 huBk_c1 hψaff_c1]
      have heq : uLk + uBk = u := by ext x; exact helem_recon k x
      rw [heq]
    rw [hsum_u, l2Inner1D_eq_sum_elem M
      ((continuous_const.mul hψ₁_cont).intervalIntegrable 0 1)]
    have hibp_elem : ∀ k : Fin 2,
        helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ) u ψ₁ =
          (deriv u (M.node k.succ) * ψ₁ (M.node k.succ) -
            deriv u (M.node k.castSucc) * ψ₁ (M.node k.castSucc)) +
          l2InnerElem1D (M.node k.castSucc) (M.node k.succ) f ψ₁ := by
      intro k
      obtain ⟨α, β, hαβ⟩ := hψ_elem k
      let ψaff := fun x ↦ α + β * x
      have hu' : ContDiff ℝ ((1 : ℕ) + 1) u := hu_smooth.of_le le_top
      have hu1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu').2.2
      have hdu_diff : Differentiable ℝ (deriv u) := (contDiff_one_iff_deriv.mp hu1).1
      have hdu2_cont : Continuous (deriv (deriv u)) := (contDiff_one_iff_deriv.mp hu1).2
      have hψaff_diff : Differentiable ℝ ψaff :=
        differentiable_const _ |>.add (differentiable_const _ |>.mul differentiable_id)
      have hdψaff_cont : Continuous (deriv ψaff) := by
        have hd : deriv ψaff = fun _ ↦ β := by
          ext x
          have h : HasDerivAt (fun y ↦ α + β * y) β x := by
            simpa using ((hasDerivAt_id x).const_mul β).const_add α
          exact h.deriv
        rw [hd]
        exact continuous_const
      have hgrad_congr : ∫ x in M.node k.castSucc..M.node k.succ, deriv u x * deriv ψ₁ x =
          ∫ x in M.node k.castSucc..M.node k.succ, deriv u x * deriv ψaff x := by
        refine intervalIntegral.integral_congr_Ioo_of_le (M.elem_le k) fun x hx ↦ ?_
        have hloc : ψ₁ =ᶠ[nhds x] ψaff :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Set.Ioo (M.node k.castSucc) (M.node k.succ), Ioo_mem_nhds hx.1 hx.2,
              fun y hy ↦ hαβ y (Set.Ioo_subset_Icc_self hy)⟩
        rw [hloc.deriv_eq]
      have hval_congr : ∀ g : ℝ → ℝ,
          ∫ x in M.node k.castSucc..M.node k.succ, g x * ψ₁ x =
            ∫ x in M.node k.castSucc..M.node k.succ, g x * ψaff x := by
        intro g
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (M.elem_le k)] at hx
        rw [hαβ x hx]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ ↦ (hdu_diff x).hasDerivAt) (fun x _ ↦ (hψaff_diff x).hasDerivAt)
        (hdu2_cont.intervalIntegrable (M.node k.castSucc) (M.node k.succ))
        (hdψaff_cont.intervalIntegrable (M.node k.castSucc) (M.node k.succ))
      rw [helmholtzElemForm1D_def, hgrad_congr, hibp, hval_congr u, l2InnerElem1D_def,
        hval_congr f]
      have ha_eq : ψaff (M.node k.castSucc) = ψ₁ (M.node k.castSucc) :=
        (hαβ _ ⟨le_rfl, M.elem_le k⟩).symm
      have hb_eq : ψaff (M.node k.succ) = ψ₁ (M.node k.succ) :=
        (hαβ _ ⟨M.elem_le k, le_rfl⟩).symm
      rw [ha_eq, hb_eq]
      have hint1 : IntervalIntegrable (fun x ↦ -deriv (deriv u) x * ψaff x) MeasureTheory.volume
          (M.node k.castSucc) (M.node k.succ) :=
        (hdu2_cont.neg.mul hψaff_diff.continuous).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun x ↦ c ^ 2 * (u x * ψaff x)) MeasureTheory.volume
          (M.node k.castSucc) (M.node k.succ) :=
        (continuous_const.mul (hu_smooth.continuous.mul hψaff_diff.continuous)).intervalIntegrable
          _ _
      have hrew : (fun x ↦ f x * ψaff x) =
          fun x ↦ -deriv (deriv u) x * ψaff x - c ^ 2 * (u x * ψaff x) := by
        ext x
        rw [← hu_pde x, helmholtzOp1D_apply]
        ring
      rw [hrew, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
      have hneg : ∫ x in M.node k.castSucc..M.node k.succ, -deriv (deriv u) x * ψaff x =
          -∫ x in M.node k.castSucc..M.node k.succ, deriv (deriv u) x * ψaff x := by
        simp_rw [neg_mul]
        exact intervalIntegral.integral_neg
      rw [hneg]
      ring
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hibp_elem 0, hibp_elem 1]
    have h0c : (0 : Fin 2).castSucc = 0 := rfl
    have h0s : (0 : Fin 2).succ = 1 := rfl
    have h1c : (1 : Fin 2).castSucc = 1 := rfl
    have h1s : (1 : Fin 2).succ = 2 := rfl
    rw [h0c, h0s, h1c, h1s]
    have hp0 : ψ₁ (M.node 0) = 0 := by simp [ψ₁]
    have hp2 : ψ₁ (M.node 2) = 0 := by simp [ψ₁]
    rw [hp0, hp2]
    ring
  have hpos_rhs_extra : 0 < ∑ k : Fin 2, c ^ 2 *
      l2InnerElem1D (M.node k.castSucc) (M.node k.succ) (φf k) ψ₁ := by
    have helem_pos : ∀ k : Fin 2,
        0 < l2InnerElem1D (M.node k.castSucc) (M.node k.succ) (φf k) ψ₁ := by
      intro k
      rw [l2InnerElem1D_def]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (((hφf_smooth k).continuous.mul hψ₁_cont).intervalIntegrable _ _) (fun x hx ↦ ?_)
        (M.elem_lt k)
      have hφf_pos : 0 < φf k x := by
        simp only [φf]
        have hquar : (M.node k.succ - M.node k.castSucc) / 2 = 1 / 4 := by
          rw [hlen k]; norm_num
        rw [hquar, sub_pos, one_lt_div hcos_quar_pos]
        have habs : |x - (M.node k.castSucc + M.node k.succ) / 2| < 1 / 4 := by
          rw [abs_lt]
          have hl := hlen k
          constructor <;> linarith [hx.1, hx.2]
        rw [← Real.cos_abs (x - (M.node k.castSucc + M.node k.succ) / 2)]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [Real.two_le_pi]) habs
      have hψ₁_pos : 0 < ψ₁ x := by
        change 0 < nodalHat1D M 1 x
        rw [nodalHat1D_elem_formula M 1 k (Set.Ioo_subset_Icc_self hx)]
        fin_cases k
        · split_ifs with h1 h2
          · exfalso; exact absurd h1 (by decide)
          · exact div_pos (sub_pos.mpr hx.1) (M.elem_sub_pos 0)
          · exfalso; exact absurd rfl h2
        · split_ifs with h1 h2
          · exact div_pos (sub_pos.mpr hx.2) (M.elem_sub_pos 1)
          · exfalso; exact absurd rfl h1
          · exfalso; exact absurd rfl h1
      exact mul_pos hφf_pos hψ₁_pos
    rw [Fin.sum_univ_two]
    have hc2 : c ^ 2 = 1 := by norm_num [c]
    rw [hc2, one_mul, one_mul]
    exact add_pos (helem_pos 0) (helem_pos 1)
  have hrep := (repaired_global_matrix_iff M c d φ φf f ψ₁
    (fun k i ↦ (contDiff_exactBasisBubble1D _ _ _ i).of_le le_top)
    (fun k ↦ (hφf_smooth k).of_le le_top)
    (fun k i ↦ ⟨(hφ_bvp k i).1, (hφ_bvp k i).2.1⟩)
    (fun k ↦ ⟨(hφf_bvp k).1, (hφf_bvp k).2.1⟩)
    hψ₁_aff).mp hvar_holds
  refine ⟨⟨hu_smooth.of_le le_top, hu0, hu1, hu_pde⟩, hφ_bvp, hφf_bvp, hvar_holds, ?_⟩
  intro hfalse
  linarith

/-- Explicit cosine-sine representation of every $C^2$ solution of the 1D homogeneous Helmholtz
equation $-w'' - c^2 w = 0$ with $c \neq 0$:
$w(x) = w(a) \cos(c(x - a)) + (w'(a) / c) \sin(c(x - a))$. -/
theorem helmholtz_hom_ode_solution {c : ℝ} (hc : c ≠ 0) (a : ℝ) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 2 w) (hpde : ∀ x : ℝ, helmholtzOp1D c w x = 0) (x : ℝ) :
    w x = w a * Real.cos (c * (x - a)) + (deriv w a / c) * Real.sin (c * (x - a)) := by
  have hw' : ContDiff ℝ ((1 : ℕ) + 1) w := hw
  have hw1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hw').2.2
  have hdw_diff : Differentiable ℝ (deriv w) := (contDiff_one_iff_deriv.mp hw1).1
  have hw_diff : Differentiable ℝ w := hw.differentiable (by decide)
  have hddw : ∀ y : ℝ, deriv (deriv w) y = -c ^ 2 * w y := by
    intro y
    have hy := hpde y
    rw [helmholtzOp1D_apply] at hy
    linarith
  let A := w a
  let B := deriv w a / c
  let g : ℝ → ℝ := fun y ↦ w y - (A * Real.cos (c * (y - a)) + B * Real.sin (c * (y - a)))
  have harg_diff : Differentiable ℝ (fun y ↦ c * (y - a)) :=
    differentiable_const c |>.mul (differentiable_id.sub (differentiable_const a))
  have hg_diff : Differentiable ℝ g :=
    hw_diff.sub (((differentiable_const A).mul (Real.differentiable_cos.comp harg_diff)).add
      ((differentiable_const B).mul (Real.differentiable_sin.comp harg_diff)))
  have hdg : deriv g = fun y ↦
      deriv w y - (-A * c * Real.sin (c * (y - a)) + B * c * Real.cos (c * (y - a))) := by
    ext y
    have hlin : HasDerivAt (fun z ↦ c * (z - a)) c y := by
      simpa using ((hasDerivAt_id y).sub_const a).const_mul c
    have hcos := ((Real.hasDerivAt_cos (c * (y - a))).comp y hlin).const_mul A
    have hsin := ((Real.hasDerivAt_sin (c * (y - a))).comp y hlin).const_mul B
    have hsub : HasDerivAt (fun z ↦ w z - (A * Real.cos (c * (z - a)) +
          B * Real.sin (c * (z - a))))
        (deriv w y - (A * (-Real.sin (c * (y - a)) * c) + B * (Real.cos (c * (y - a)) * c)))
        y :=
      (hw_diff y).hasDerivAt.sub (hcos.add hsin)
    rw [show deriv g y = deriv (fun z ↦ w z - (A * Real.cos (c * (z - a)) +
        B * Real.sin (c * (z - a)))) y from rfl, hsub.deriv]
    ring
  have hdg_diff : Differentiable ℝ (deriv g) := by
    rw [hdg]
    exact hdw_diff.sub (((differentiable_const (-A * c)).mul
      (Real.differentiable_sin.comp harg_diff)).add
      ((differentiable_const (B * c)).mul (Real.differentiable_cos.comp harg_diff)))
  have hddg : ∀ y : ℝ, deriv (deriv g) y = -c ^ 2 * g y := by
    intro y
    have hlin : HasDerivAt (fun z ↦ c * (z - a)) c y := by
      simpa using ((hasDerivAt_id y).sub_const a).const_mul c
    have hsin : HasDerivAt (fun z ↦ -A * c * Real.sin (c * (z - a)))
        (-A * c * (Real.cos (c * (y - a)) * c)) y :=
      ((Real.hasDerivAt_sin (c * (y - a))).comp y hlin).const_mul (-A * c)
    have hcos : HasDerivAt (fun z ↦ B * c * Real.cos (c * (z - a)))
        (B * c * (-Real.sin (c * (y - a)) * c)) y :=
      ((Real.hasDerivAt_cos (c * (y - a))).comp y hlin).const_mul (B * c)
    have h2 : HasDerivAt (deriv g)
        (deriv (deriv w) y -
          (-A * c * (Real.cos (c * (y - a)) * c) + B * c * (-Real.sin (c * (y - a)) * c))) y := by
      rw [hdg]
      exact (hdw_diff y).hasDerivAt.sub (hsin.add hcos)
    rw [h2.deriv, hddw y]
    simp only [g]
    ring
  let E : ℝ → ℝ := fun y ↦ c ^ 2 * (g y * g y) + deriv g y * deriv g y
  have hE_diff : Differentiable ℝ E :=
    ((differentiable_const (c ^ 2)).mul (hg_diff.mul hg_diff)).add (hdg_diff.mul hdg_diff)
  have hdE : ∀ y : ℝ, deriv E y = 0 := by
    intro y
    have h1 : HasDerivAt (fun z ↦ c ^ 2 * (g z * g z))
        (c ^ 2 * (deriv g y * g y + g y * deriv g y)) y :=
      ((hg_diff y).hasDerivAt.mul (hg_diff y).hasDerivAt).const_mul (c ^ 2)
    have h2 : HasDerivAt (fun z ↦ deriv g z * deriv g z)
        (deriv (deriv g) y * deriv g y + deriv g y * deriv (deriv g) y) y :=
      (hdg_diff y).hasDerivAt.mul (hdg_diff y).hasDerivAt
    have hsum : HasDerivAt E
        (c ^ 2 * (deriv g y * g y + g y * deriv g y) +
          (deriv (deriv g) y * deriv g y + deriv g y * deriv (deriv g) y)) y :=
      h1.add h2
    rw [hsum.deriv, hddg y]
    ring
  have hEa : E a = 0 := by
    simp only [E, g, hdg, sub_self, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero, A, B,
      div_mul_cancel₀ _ hc]
    ring
  have hEx : E x = 0 := by
    rw [is_const_of_deriv_eq_zero hE_diff hdE x a, hEa]
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hg2_zero : g x * g x = 0 := by
    have h1 : 0 ≤ c ^ 2 * (g x * g x) := mul_nonneg hc2_pos.le (mul_self_nonneg _)
    have h2 : 0 ≤ deriv g x * deriv g x := mul_self_nonneg _
    have hmul : c ^ 2 * (g x * g x) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hc2_pos.ne'
  have hgx : g x = 0 := mul_self_eq_zero.mp hg2_zero
  simp only [g, A, B] at hgx
  linarith

/-- One-dimensional RFB exactness for homogeneous Helmholtz solutions: on any non-resonant element
$[a, b]$ ($\sin(c(b - a)) \neq 0$, $a \neq b$), every $C^2$ solution $u$ of $\mathcal{L}u = 0$
equals the exact sum of its affine nodal interpolant and its residual-free basis bubble combination
$u(a) \varphi_0 + u(b) \varphi_1$. -/
theorem exact_rfb_bubble_decomposition_hom {c a b : ℝ} (hab : a ≠ b)
    (hsin : Real.sin (c * (b - a)) ≠ 0) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x : ℝ, helmholtzOp1D c u x = 0) (x : ℝ) :
    u x = (u a * localShape1D a b 0 x + u b * localShape1D a b 1 x) +
      (u a * exactBasisBubble1D c a b 0 x + u b * exactBasisBubble1D c a b 1 x) := by
  have hc : c ≠ 0 := by
    intro hc0
    apply hsin
    simp [hc0]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let w : ℝ → ℝ := fun y ↦ u y -
    ((u a * localShape1D a b 0 y + u b * localShape1D a b 1 y) +
      (u a * exactBasisBubble1D c a b 0 y + u b * exactBasisBubble1D c a b 1 y))
  have hls : ∀ i, ContDiff ℝ 2 (localShape1D a b i) :=
    fun i ↦ (contDiff_localShape1D a b i).of_le le_top
  have hbb : ∀ i, ContDiff ℝ 2 (exactBasisBubble1D c a b i) :=
    fun i ↦ (contDiff_exactBasisBubble1D c a b i).of_le le_top
  have hw : ContDiff ℝ 2 w :=
    hu.sub (((contDiff_const.mul (hls 0)).add (contDiff_const.mul (hls 1))).add
      ((contDiff_const.mul (hbb 0)).add (contDiff_const.mul (hbb 1))))
  have hbb_sol := fun i ↦ exactBasisBubble1D_solves_bvp hab hsin i
  have hw_pde : ∀ y : ℝ, helmholtzOp1D c w y = 0 := by
    intro y
    have hls0 : ContDiff ℝ 2 (fun z ↦ u a * localShape1D a b 0 z) := contDiff_const.mul (hls 0)
    have hls1 : ContDiff ℝ 2 (fun z ↦ u b * localShape1D a b 1 z) := contDiff_const.mul (hls 1)
    have hbb0 : ContDiff ℝ 2 (fun z ↦ u a * exactBasisBubble1D c a b 0 z) :=
      contDiff_const.mul (hbb 0)
    have hbb1 : ContDiff ℝ 2 (fun z ↦ u b * exactBasisBubble1D c a b 1 z) :=
      contDiff_const.mul (hbb 1)
    have h0 := helmholtzOp1D_sub c hu ((hls0.add hls1).add (hbb0.add hbb1)) y
    have h1 := helmholtzOp1D_add c (hls0.add hls1) (hbb0.add hbb1) y
    have h2 := helmholtzOp1D_add c hls0 hls1 y
    have h3 := helmholtzOp1D_add c hbb0 hbb1 y
    have hsum_op : helmholtzOp1D c w y = 0 := by
      change helmholtzOp1D c
        (u - fun z ↦
          (u a * localShape1D a b 0 z + u b * localShape1D a b 1 z) +
            (u a * exactBasisBubble1D c a b 0 z + u b * exactBasisBubble1D c a b 1 z)) y = 0
      have h1' : helmholtzOp1D c (fun z ↦
            (u a * localShape1D a b 0 z + u b * localShape1D a b 1 z) +
              (u a * exactBasisBubble1D c a b 0 z + u b * exactBasisBubble1D c a b 1 z)) y =
          helmholtzOp1D c (fun z ↦ u a * localShape1D a b 0 z + u b * localShape1D a b 1 z) y +
            helmholtzOp1D c
              (fun z ↦ u a * exactBasisBubble1D c a b 0 z + u b * exactBasisBubble1D c a b 1 z) y :=
        h1
      have h2' : helmholtzOp1D c
            (fun z ↦ u a * localShape1D a b 0 z + u b * localShape1D a b 1 z) y =
          helmholtzOp1D c (fun z ↦ u a * localShape1D a b 0 z) y +
            helmholtzOp1D c (fun z ↦ u b * localShape1D a b 1 z) y := h2
      have h3' : helmholtzOp1D c
            (fun z ↦ u a * exactBasisBubble1D c a b 0 z + u b * exactBasisBubble1D c a b 1 z) y =
          helmholtzOp1D c (fun z ↦ u a * exactBasisBubble1D c a b 0 z) y +
            helmholtzOp1D c (fun z ↦ u b * exactBasisBubble1D c a b 1 z) y := h3
      rw [h0, h1', h2', h3', helmholtzOp1D_smul, helmholtzOp1D_smul, helmholtzOp1D_smul,
        helmholtzOp1D_smul, helmholtzOp1D_localShape1D, helmholtzOp1D_localShape1D,
        (hbb_sol 0).2.2 y, (hbb_sol 1).2.2 y, hpde y]
      ring
    exact hsum_op
  have hls_ep := localShape1D_endpoints hab
  have hwa : w a = 0 := by
    dsimp only [w]
    rw [hls_ep.1, hls_ep.2.2.1, (hbb_sol 0).1, (hbb_sol 1).1]
    ring
  have hwb : w b = 0 := by
    dsimp only [w]
    rw [hls_ep.2.1, hls_ep.2.2.2, (hbb_sol 0).2.1, (hbb_sol 1).2.1]
    ring
  have hrep_b := helmholtz_hom_ode_solution hc a hw hw_pde b
  rw [hwa, hwb, zero_mul, zero_add] at hrep_b
  have hderiv_a : deriv w a / c = 0 := (mul_eq_zero.mp hrep_b.symm).resolve_right hsin
  have hrep_x := helmholtz_hom_ode_solution hc a hw hw_pde x
  rw [hwa, hderiv_a, zero_mul, zero_mul, add_zero] at hrep_x
  dsimp only [w] at hrep_x
  linarith

/-- Pollution-free exactness of the 1D condensed RFB nodal system: on any strict mesh $M$ whose
elements are non-resonant ($\sin(c(x_{k+1} - x_k)) \neq 0$), the exact nodal values $d_k =
u(x_k)$ of every $C^2$ homogeneous Helmholtz solution $u$ (including $\sin(cx)$ and $\cos(cx)$)
satisfy the condensed RFB variational equation identically against every interior hat function
$\psi_j$ ($0 < j < n + 1$), making the nodal truncation error identically zero at all wave
numbers. -/
theorem exact_rfb_condensed_stencil_hom {n : ℕ} (M : Mesh1D n) {c : ℝ}
    (hsin : ∀ k : Fin (n + 1), Real.sin (c * (M.node k.succ - M.node k.castSucc)) ≠ 0)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hpde : ∀ x : ℝ, helmholtzOp1D c u x = 0)
    (j : Fin (n + 2)) (hj0 : j ≠ 0) (hjl : j ≠ Fin.last (n + 1)) :
    ∑ k : Fin (n + 1), ∑ i : Fin 2,
      (Fin.cases (u (M.node k.castSucc)) (fun _ ↦ u (M.node k.succ)) i) *
        (l2InnerElem1D (M.node k.castSucc) (M.node k.succ)
            (deriv (localShape1D (M.node k.castSucc) (M.node k.succ) i))
            (deriv (nodalHat1D M j)) -
          c ^ 2 * l2InnerElem1D (M.node k.castSucc) (M.node k.succ)
            (localShape1D (M.node k.castSucc) (M.node k.succ) i) (nodalHat1D M j) -
          c ^ 2 * l2InnerElem1D (M.node k.castSucc) (M.node k.succ)
            (exactBasisBubble1D c (M.node k.castSucc) (M.node k.succ) i) (nodalHat1D M j)) =
      0 := by
  let ψ := nodalHat1D M j
  let d : Fin (n + 1) → Fin 2 → ℝ := fun k i ↦
    Fin.cases (u (M.node k.castSucc)) (fun _ ↦ u (M.node k.succ)) i
  let φ : Fin (n + 1) → Fin 2 → ℝ → ℝ := fun k i ↦
    exactBasisBubble1D c (M.node k.castSucc) (M.node k.succ) i
  have hψ_aff : IsPiecewiseAffine1D M ψ := isPiecewiseAffine1D_nodalHat1D M j
  have hψ_cont : Continuous ψ := continuous_nodalHat1D M j
  have hrep := repaired_global_matrix_iff M c d φ (fun _ _ ↦ 0) (fun _ ↦ 0) ψ
    (fun k i ↦ (contDiff_exactBasisBubble1D _ _ _ i).of_le le_top)
    (fun _ ↦ contDiff_const)
    (fun k i ↦ ⟨(exactBasisBubble1D_solves_bvp (M.elem_ne k) (hsin k) i).1,
      (exactBasisBubble1D_solves_bvp (M.elem_ne k) (hsin k) i).2.1⟩)
    (fun _ ↦ ⟨rfl, rfl⟩)
    hψ_aff
  have hrhs_zero : l2Inner1D (fun _ ↦ 0) ψ +
      ∑ k : Fin (n + 1), c ^ 2 *
        l2InnerElem1D (M.node k.castSucc) (M.node k.succ) (fun _ ↦ 0) ψ = 0 := by
    simp
  rw [hrhs_zero] at hrep
  refine hrep.mp ?_
  have hψ_elem : ∀ k : Fin (n + 1), ∃ α β : ℝ,
      ∀ x ∈ Set.Icc (M.node k.castSucc) (M.node k.succ), ψ x = α + β * x :=
    (isPiecewiseAffine1D_def M ψ |>.mp hψ_aff).2
  have hsum_u : ∑ k : Fin (n + 1),
      (helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
          (fun x ↦ ∑ i : Fin 2, d k i * localShape1D (M.node k.castSucc) (M.node k.succ) i x) ψ +
        helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ)
          (fun x ↦ (∑ i : Fin 2, d k i * φ k i x) + (0 : ℝ)) ψ) =
      ∑ k : Fin (n + 1),
        (deriv u (M.node k.succ) * ψ (M.node k.succ) -
          deriv u (M.node k.castSucc) * ψ (M.node k.castSucc)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨α, β, hαβ⟩ := hψ_elem k
    let ψaff := fun x ↦ α + β * x
    have hcongr : ∀ g : ℝ → ℝ,
        helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ) g ψ =
          helmholtzElemForm1D c (M.node k.castSucc) (M.node k.succ) g ψaff := by
      intro g
      simp only [helmholtzElemForm1D_def]
      congr 1
      · refine intervalIntegral.integral_congr_Ioo_of_le (M.elem_le k) fun x hx ↦ ?_
        have hloc : ψ =ᶠ[nhds x] ψaff :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Set.Ioo (M.node k.castSucc) (M.node k.succ), Ioo_mem_nhds hx.1 hx.2,
              fun y hy ↦ hαβ y (Set.Ioo_subset_Icc_self hy)⟩
        rw [hloc.deriv_eq]
      · congr 1
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (M.elem_le k)] at hx
        rw [hαβ x hx]
    let uLk := fun x ↦
      ∑ i : Fin 2, d k i * localShape1D (M.node k.castSucc) (M.node k.succ) i x
    let uBk := fun x ↦ (∑ i : Fin 2, d k i * φ k i x) + (0 : ℝ)
    have huLk_c1 : ContDiff ℝ 1 uLk := by
      have h : uLk = (fun x ↦ d k 0 * localShape1D (M.node k.castSucc) (M.node k.succ) 0 x) +
          fun x ↦ d k 1 * localShape1D (M.node k.castSucc) (M.node k.succ) 1 x := by
        ext x; simp [uLk, Fin.sum_univ_two]
      rw [h]
      exact (contDiff_const.mul ((contDiff_localShape1D _ _ 0).of_le le_top)).add
        (contDiff_const.mul ((contDiff_localShape1D _ _ 1).of_le le_top))
    have huBk_c1 : ContDiff ℝ 1 uBk := by
      have h : uBk = (fun x ↦ d k 0 * φ k 0 x) + fun x ↦ d k 1 * φ k 1 x := by
        ext x; simp [uBk, Fin.sum_univ_two]
      rw [h]
      exact (contDiff_const.mul ((contDiff_exactBasisBubble1D _ _ _ 0).of_le le_top)).add
        (contDiff_const.mul ((contDiff_exactBasisBubble1D _ _ _ 1).of_le le_top))
    have hψaff_c1 : ContDiff ℝ 1 ψaff := contDiff_const.add (contDiff_const.mul contDiff_id)
    have heq_u : uLk + uBk = u := by
      ext x
      have hx := exact_rfb_bubble_decomposition_hom (M.elem_ne k) (hsin k) hu hpde x
      change uLk x + uBk x = u x
      simp only [uLk, uBk, d, φ, Fin.sum_univ_two, add_zero]
      change (u (M.node k.castSucc) * localShape1D (M.node k.castSucc) (M.node k.succ) 0 x +
        u (M.node k.succ) * localShape1D (M.node k.castSucc) (M.node k.succ) 1 x) +
        (u (M.node k.castSucc) *
            exactBasisBubble1D c (M.node k.castSucc) (M.node k.succ) 0 x +
          u (M.node k.succ) *
            exactBasisBubble1D c (M.node k.castSucc) (M.node k.succ) 1 x) = u x
      exact hx.symm
    rw [hcongr uLk, hcongr uBk,
      ← helmholtzElemForm1D_add_left_of_contDiff c _ _ huLk_c1 huBk_c1 hψaff_c1, heq_u]
    have hu' : ContDiff ℝ ((1 : ℕ) + 1) u := hu
    have hu1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu').2.2
    have hdu_diff : Differentiable ℝ (deriv u) := (contDiff_one_iff_deriv.mp hu1).1
    have hdu2_cont : Continuous (deriv (deriv u)) := (contDiff_one_iff_deriv.mp hu1).2
    have hψaff_diff : Differentiable ℝ ψaff :=
      differentiable_const _ |>.add (differentiable_const _ |>.mul differentiable_id)
    have hdψaff_cont : Continuous (deriv ψaff) :=
      (contDiff_one_iff_deriv.mp hψaff_c1).2
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ (hdu_diff x).hasDerivAt) (fun x _ ↦ (hψaff_diff x).hasDerivAt)
      (hdu2_cont.intervalIntegrable (M.node k.castSucc) (M.node k.succ))
      (hdψaff_cont.intervalIntegrable (M.node k.castSucc) (M.node k.succ))
    have hddu_eq : ∫ x in M.node k.castSucc..M.node k.succ, deriv (deriv u) x * ψaff x =
        -c ^ 2 * ∫ x in M.node k.castSucc..M.node k.succ, u x * ψaff x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hx := hpde x
      rw [helmholtzOp1D_apply] at hx
      have hdd : deriv (deriv u) x = -c ^ 2 * u x := by linarith
      rw [hdd]
      ring
    rw [helmholtzElemForm1D_def, hibp, hddu_eq,
      hαβ _ ⟨le_rfl, M.elem_le k⟩, hαβ _ ⟨M.elem_le k, le_rfl⟩]
    ring
  rw [hsum_u]
  let F : Fin (n + 2) → ℝ := fun m ↦ deriv u (M.node m) * ψ (M.node m)
  have htel : ∀ m : ℕ, ∀ G : ℕ → ℝ,
      ∑ k ∈ Finset.range (m + 1), (G (k + 1) - G k) = G (m + 1) - G 0 := by
    intro m G
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  let G : ℕ → ℝ := fun m ↦ if hm : m < n + 2 then F ⟨m, hm⟩ else 0
  have hconv : ∑ k : Fin (n + 1),
      (deriv u (M.node k.succ) * ψ (M.node k.succ) -
        deriv u (M.node k.castSucc) * ψ (M.node k.castSucc)) =
      ∑ k : Fin (n + 1), (G (k.1 + 1) - G k.1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h0 : k.1 < n + 2 := by omega
    have h1 : k.1 + 1 < n + 2 := by omega
    simp only [G, h0, h1, ↓reduceDIte, F]
    rfl
  rw [hconv, Fin.sum_univ_eq_sum_range (fun k ↦ G (k + 1) - G k), htel n G]
  have hG0 : G 0 = F 0 := by simp [G]
  have hGl : G (n + 1) = F (Fin.last (n + 1)) := by
    have hlt : n + 1 < n + 2 := by omega
    simp [G, hlt, Fin.last]
  rw [hG0, hGl]
  have hp0 : ψ (M.node 0) = 0 := by simp [ψ, hj0.symm]
  have hpl : ψ (M.node (Fin.last (n + 1))) = 0 := by simp [ψ, hjl.symm]
  simp [F, hp0, hpl]

/-- Sub-mesh wave-number reduction: subdividing an element of size $h > 0$ into $m \ge 2$
sub-elements strictly reduces the non-dimensional wave number $c (h / m) < c h$ (and reproduces
the benchmark ratios $(0.6)/2 < 0.6$ for 3 sub-nodes and $3/10 = 0.3$ for 11 sub-nodes). -/
theorem submesh_wavenumber_lt {c h : ℝ} {m : ℕ} (hc : 0 < c) (hh : 0 < h) (hm : 2 ≤ m) :
    c * (h / (m : ℝ)) < c * h ∧ (0.6 : ℝ) / 2 < 0.6 ∧ (3 : ℝ) / 10 = 0.3 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hm)
  exact mul_lt_mul_of_pos_left (div_lt_self hh hm1) hc

/-- Half-wave regime ($0 < c(b - a) < \pi$): both basis bubbles $\varphi_0, \varphi_1$ have
strictly negative second derivative throughout $(a, b)$. -/
theorem exactBasisBubble1D_iteratedDeriv_two_neg_of_lt_pi {c a b : ℝ} (hab : a < b) (hc : 0 < c)
    (hpi : c * (b - a) < Real.pi) (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    iteratedDeriv 2 (exactBasisBubble1D c a b i) x < 0 := by
  have hsin_den : 0 < Real.sin (c * (b - a)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hc (sub_pos.mpr hab)) hpi
  fin_cases i
  · change iteratedDeriv 2 (exactBasisBubble1D c a b 0) x < 0
    rw [iteratedDeriv_two_exactBasisBubble1D_zero, neg_lt_zero]
    have harg_pos : 0 < c * (b - x) := mul_pos hc (sub_pos.mpr hx.2)
    have harg_lt : c * (b - x) < Real.pi :=
      lt_trans (mul_lt_mul_of_pos_left (by linarith [hx.1]) hc) hpi
    exact div_pos (mul_pos (sq_pos_of_pos hc) (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt))
      hsin_den
  · change iteratedDeriv 2 (exactBasisBubble1D c a b 1) x < 0
    rw [iteratedDeriv_two_exactBasisBubble1D_one, neg_lt_zero]
    have harg_pos : 0 < c * (x - a) := mul_pos hc (sub_pos.mpr hx.1)
    have harg_lt : c * (x - a) < Real.pi :=
      lt_trans (mul_lt_mul_of_pos_left (by linarith [hx.2]) hc) hpi
    exact div_pos (mul_pos (sq_pos_of_pos hc) (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt))
      hsin_den

/-- Half-wave regime ($0 < c(b - a) < \pi$): both basis bubbles $\varphi_0, \varphi_1$ are
strictly concave on $[a, b]$ and strictly positive at every interior point $x \in (a, b)$ (forming
a single positive half-wave without interior zeros). -/
theorem exactBasisBubble1D_pos_of_lt_pi {c a b : ℝ} (hab : a < b) (hc : 0 < c)
    (hpi : c * (b - a) < Real.pi) (i : Fin 2) :
    StrictConcaveOn ℝ (Set.Icc a b) (exactBasisBubble1D c a b i) ∧
      ∀ x ∈ Set.Ioo a b, 0 < exactBasisBubble1D c a b i x := by
  have hsin_ne : Real.sin (c * (b - a)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos hc (sub_pos.mpr hab)) hpi).ne'
  have hsconc : StrictConcaveOn ℝ (Set.Icc a b) (exactBasisBubble1D c a b i) := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc a b)
      (contDiff_exactBasisBubble1D c a b i).continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [← iteratedDeriv_eq_iterate]
    exact exactBasisBubble1D_iteratedDeriv_two_neg_of_lt_pi hab hc hpi i hx
  refine ⟨hsconc, fun x hx ↦ ?_⟩
  have hbvp := exactBasisBubble1D_solves_bvp hab.ne hsin_ne i
  let θ := (b - x) / (b - a)
  let η := (x - a) / (b - a)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hθ : 0 < θ := div_pos (sub_pos.mpr hx.2) hba_pos
  have hη : 0 < η := div_pos (sub_pos.mpr hx.1) hba_pos
  have hsum : θ + η = 1 := by
    simp only [θ, η]
    field_simp
    ring
  have hcomb : θ • a + η • b = x := by
    simp only [θ, η, smul_eq_mul]
    field_simp
    ring
  have hineq := hsconc.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.ne hθ hη hsum
  rw [hcomb, hbvp.1, hbvp.2.1, smul_zero, smul_zero, add_zero] at hineq
  exact hineq

/-- Reflection symmetry of the basis bubbles across the element midpoint $(a + b)/2$:
$\varphi_0(a + b - x) = \varphi_1(x)$ and the sum $\varphi_0 + \varphi_1$ is symmetric about
$(a + b)/2$. -/
theorem exactBasisBubble1D_sum_symm (c a b x : ℝ) :
    exactBasisBubble1D c a b 0 (a + b - x) = exactBasisBubble1D c a b 1 x ∧
      (exactBasisBubble1D c a b 0 (a + b - x) + exactBasisBubble1D c a b 1 (a + b - x)) =
        exactBasisBubble1D c a b 0 x + exactBasisBubble1D c a b 1 x := by
  have h01 : exactBasisBubble1D c a b 0 (a + b - x) = exactBasisBubble1D c a b 1 x := by
    simp only [exactBasisBubble1D_zero, exactBasisBubble1D_one]
    have harg : b - (a + b - x) = x - a := by ring
    rw [harg]
  have h10 : exactBasisBubble1D c a b 1 (a + b - x) = exactBasisBubble1D c a b 0 x := by
    simp only [exactBasisBubble1D_zero, exactBasisBubble1D_one]
    have harg : a + b - x - a = b - x := by ring
    rw [harg]
  exact ⟨h01, by rw [h01, h10, add_comm]⟩

/-- Unique midpoint peak of the combined bubble $\varphi_0 + \varphi_1$ in the half-wave regime
$0 < c(b - a) < \pi$: for every $x \in [a, b]$ with $x \neq (a + b)/2$, $(\varphi_0 +
\varphi_1)(x) < (\varphi_0 + \varphi_1)((a + b)/2)$. -/
theorem exactBasisBubble1D_sum_lt_midpoint_of_lt_pi {c a b : ℝ} (hab : a < b) (hc : 0 < c)
    (hpi : c * (b - a) < Real.pi) {x : ℝ} (hx : x ∈ Set.Icc a b) (hne : x ≠ (a + b) / 2) :
    exactBasisBubble1D c a b 0 x + exactBasisBubble1D c a b 1 x <
      exactBasisBubble1D c a b 0 ((a + b) / 2) + exactBasisBubble1D c a b 1 ((a + b) / 2) := by
  let S := fun y ↦ exactBasisBubble1D c a b 0 y + exactBasisBubble1D c a b 1 y
  have hs0 := (exactBasisBubble1D_pos_of_lt_pi hab hc hpi 0).1
  have hs1 := (exactBasisBubble1D_pos_of_lt_pi hab hc hpi 1).1
  have hsS : StrictConcaveOn ℝ (Set.Icc a b) S := by
    refine ⟨convex_Icc a b, fun u hu v hv huv p q hp hq hpq ↦ ?_⟩
    have h0 := hs0.2 hu hv huv hp hq hpq
    have h1 := hs1.2 hu hv huv hp hq hpq
    simp only [S, smul_eq_mul] at h0 h1 ⊢
    linarith
  have hx' : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hne' : x ≠ a + b - x := by
    intro heq
    apply hne
    linarith
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (a + b - x) = (a + b) / 2 := by
    simp only [smul_eq_mul]
    ring
  have hineq := hsS.2 hx hx' hne' (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  rw [hmid] at hineq
  have hsymm : S (a + b - x) = S x := (exactBasisBubble1D_sum_symm c a b x).2
  rw [hsymm] at hineq
  simp only [S, smul_eq_mul] at hineq
  change S x < S ((a + b) / 2)
  linarith

/-- Single-wave regime ($\pi < c(b - a) < 2\pi$): the basis bubble $\varphi_1$ has a unique
interior inflection point at $x_* = a + \pi / c \in (a, b)$, with $\varphi_1'' > 0$ on $(a, x_*)$
and $\varphi_1'' < 0$ on $(x_*, b)$. -/
theorem exactBasisBubble1D_single_wave_regime {c a b : ℝ} (hc : 0 < c)
    (hpi_lt : Real.pi < c * (b - a)) (hlt_two_pi : c * (b - a) < 2 * Real.pi) :
    a + Real.pi / c ∈ Set.Ioo a b ∧
      iteratedDeriv 2 (exactBasisBubble1D c a b 1) (a + Real.pi / c) = 0 ∧
      (∀ x ∈ Set.Ioo a (a + Real.pi / c),
        0 < iteratedDeriv 2 (exactBasisBubble1D c a b 1) x) ∧
      (∀ x ∈ Set.Ioo (a + Real.pi / c) b,
        iteratedDeriv 2 (exactBasisBubble1D c a b 1) x < 0) ∧
      (∀ x ∈ Set.Ioo a b,
        iteratedDeriv 2 (exactBasisBubble1D c a b 1) x = 0 ↔ x = a + Real.pi / c) := by
  have hdiv_pos : 0 < Real.pi / c := div_pos Real.pi_pos hc
  have hdiv_lt : Real.pi / c < b - a := by
    rw [div_lt_iff₀ hc]
    linarith
  have hmem : a + Real.pi / c ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hsin_den_neg : Real.sin (c * (b - a)) < 0 := by
    have hsub : c * (b - a) - 2 * Real.pi < 0 := by linarith
    have hgt : -Real.pi < c * (b - a) - 2 * Real.pi := by linarith
    have h := Real.sin_neg_of_neg_of_neg_pi_lt hsub hgt
    rwa [Real.sin_sub_two_pi] at h
  have hzero : iteratedDeriv 2 (exactBasisBubble1D c a b 1) (a + Real.pi / c) = 0 := by
    rw [iteratedDeriv_two_exactBasisBubble1D_one]
    have harg : c * (a + Real.pi / c - a) = Real.pi := by
      field_simp
      ring
    rw [harg, Real.sin_pi]
    simp
  have hleft : ∀ x ∈ Set.Ioo a (a + Real.pi / c),
      0 < iteratedDeriv 2 (exactBasisBubble1D c a b 1) x := by
    intro x hx
    rw [iteratedDeriv_two_exactBasisBubble1D_one, Left.neg_pos_iff]
    have harg_pos : 0 < c * (x - a) := mul_pos hc (sub_pos.mpr hx.1)
    have harg_lt : c * (x - a) < Real.pi := by
      have hlt : x - a < Real.pi / c := by linarith [hx.2]
      rw [mul_comm]
      exact (lt_div_iff₀ hc).mp hlt
    exact div_neg_of_pos_of_neg
      (mul_pos (sq_pos_of_pos hc) (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt))
      hsin_den_neg
  have hright : ∀ x ∈ Set.Ioo (a + Real.pi / c) b,
      iteratedDeriv 2 (exactBasisBubble1D c a b 1) x < 0 := by
    intro x hx
    rw [iteratedDeriv_two_exactBasisBubble1D_one, neg_lt_zero]
    have hgt_pi : Real.pi < c * (x - a) := by
      have hgt : Real.pi / c < x - a := by linarith [hx.1]
      rw [mul_comm]
      exact (div_lt_iff₀ hc).mp hgt
    have hlt_2pi : c * (x - a) < 2 * Real.pi :=
      lt_trans (mul_lt_mul_of_pos_left (by linarith [hx.2]) hc) hlt_two_pi
    have hsin_num_neg : Real.sin (c * (x - a)) < 0 := by
      have h1 : c * (x - a) - 2 * Real.pi < 0 := by linarith
      have h2 : -Real.pi < c * (x - a) - 2 * Real.pi := by linarith
      have h := Real.sin_neg_of_neg_of_neg_pi_lt h1 h2
      rwa [Real.sin_sub_two_pi] at h
    exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (sq_pos_of_pos hc) hsin_num_neg)
      hsin_den_neg
  refine ⟨hmem, hzero, hleft, hright, fun x hx ↦ ⟨fun hz ↦ ?_, fun hxeq ↦ hxeq ▸ hzero⟩⟩
  rcases lt_trichotomy x (a + Real.pi / c) with hlt | heq | hgt
  · exfalso; exact (hleft x ⟨hx.1, hlt⟩).ne' hz
  · exact heq
  · exfalso; exact (hright x ⟨hgt, hx.2⟩).ne hz

end Papers.arxiv_2011_11021
