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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2011_11021.PlanarTriangles
public import Papers.arxiv_2011_11021.TwoDimTriangleRFB

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Bivariate Taylor Expansion of the 2D 7-Point Hexagonal Stencil

This module formalizes the bivariate Taylor truncation error expansion of the 7-point hexagonal
stencil operator `hexStencil2D` from Adem Kaya, *Application of adapted-bubbles to the Helmholtz
equation with large wave numbers in 2d* (`arXiv:2011.11021v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_11021.hexTaylorLead2D`, `hexTaylorReduced2D`,
  `hexTaylorLead2D_eq_reduced_add_helmholtzOp2D`, `hexTaylorLead2D_eq_reduced_of_helmholtz`:
  leading bivariate Taylor differential polynomial of `hexStencil2D` and its exact reduction along
  solutions of $-\Delta u - c^2 u = 0$.
- `Papers.arxiv_2011_11021.hexStencil2D_sub_hexTaylorLead2D_isBigO`,
  `hexStencil2D_sub_hexTaylorReduced2D_isBigO_of_helmholtz`: rigorous $O(h^5)$ bivariate Taylor
  remainder bounds as $h \to 0$ ($h \neq 0$) for arbitrary $C^7$ functions via 1D integral Taylor
  remainders on antipodal hexagonal rays and symmetry of mixed partial derivatives.

## Source correspondence

- Hexagonal stencil bivariate Taylor expansions: Section 4, Eqs. (23)–(24) (lines 626–654).
- Companion plane-wave truncation analysis, pollution coefficients $C_1$ and $C_2$, pseudo-adaptive
  bubbles, and fourth-order scheme reside in `Papers.arxiv_2011_11021.TwoDimPollution`.
-/

public section

open scoped Topology
open Filter MeasureTheory

namespace Papers.arxiv_2011_11021

/-! ### 1. Bivariate Taylor Expansion of the 7-Point Hexagonal Stencil -/

/-- Leading bivariate Taylor differential polynomial of `hexStencil2D c h α₂ u z` up to
fourth-order mesh terms (including the $h^4$ sixth-derivative terms before Helmholtz
reduction). -/
noncomputable def hexTaylorLead2D (c h α₂ : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  -(189 * h ^ 4 * partialDeriv2D 0 6 u z + 945 * h ^ 4 * partialDeriv2D 2 4 u z +
      315 * h ^ 4 * partialDeriv2D 4 2 u z + 231 * h ^ 4 * partialDeriv2D 6 0 u z +
      7560 * h ^ 2 * partialDeriv2D 0 4 u z + 15120 * h ^ 2 * partialDeriv2D 2 2 u z +
      7560 * h ^ 2 * partialDeriv2D 4 0 u z + 120960 * partialDeriv2D 0 2 u z +
      120960 * partialDeriv2D 2 0 u z) / (80640 * Real.sqrt 3) -
    c ^ 2 * (h ^ 2 * (7560 * h ^ 2 * partialDeriv2D 0 4 u z +
        15120 * h ^ 2 * partialDeriv2D 2 2 u z + 7560 * h ^ 2 * partialDeriv2D 4 0 u z +
        120960 * partialDeriv2D 0 2 u z + 120960 * partialDeriv2D 2 0 u z) +
        967680 * u z) / (645120 * Real.sqrt 3) -
    α₂ * c ^ 2 * (h ^ 2 * (7560 * h ^ 2 * partialDeriv2D 0 4 u z +
        15120 * h ^ 2 * partialDeriv2D 2 2 u z + 7560 * h ^ 2 * partialDeriv2D 4 0 u z +
        120960 * partialDeriv2D 0 2 u z + 120960 * partialDeriv2D 2 0 u z) +
        725760 * u z) / (483840 * Real.sqrt 3)

theorem hexTaylorLead2D_def (c h α₂ : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    hexTaylorLead2D c h α₂ u z =
      -(189 * h ^ 4 * partialDeriv2D 0 6 u z + 945 * h ^ 4 * partialDeriv2D 2 4 u z +
          315 * h ^ 4 * partialDeriv2D 4 2 u z + 231 * h ^ 4 * partialDeriv2D 6 0 u z +
          7560 * h ^ 2 * partialDeriv2D 0 4 u z + 15120 * h ^ 2 * partialDeriv2D 2 2 u z +
          7560 * h ^ 2 * partialDeriv2D 4 0 u z + 120960 * partialDeriv2D 0 2 u z +
          120960 * partialDeriv2D 2 0 u z) / (80640 * Real.sqrt 3) -
        c ^ 2 * (h ^ 2 * (7560 * h ^ 2 * partialDeriv2D 0 4 u z +
            15120 * h ^ 2 * partialDeriv2D 2 2 u z + 7560 * h ^ 2 * partialDeriv2D 4 0 u z +
            120960 * partialDeriv2D 0 2 u z + 120960 * partialDeriv2D 2 0 u z) +
            967680 * u z) / (645120 * Real.sqrt 3) -
        α₂ * c ^ 2 * (h ^ 2 * (7560 * h ^ 2 * partialDeriv2D 0 4 u z +
            15120 * h ^ 2 * partialDeriv2D 2 2 u z + 7560 * h ^ 2 * partialDeriv2D 4 0 u z +
            120960 * partialDeriv2D 0 2 u z + 120960 * partialDeriv2D 2 0 u z) +
            725760 * u z) / (483840 * Real.sqrt 3) := by rfl

/-- Reduced bivariate Taylor truncation differential polynomial obtained after eliminating
$-\Delta u - c^2 u = 0$ from `hexTaylorLead2D`. -/
noncomputable def hexTaylorReduced2D (c h α₂ : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  -(189 * h ^ 4 * partialDeriv2D 0 6 u z + 945 * h ^ 4 * partialDeriv2D 2 4 u z +
      315 * h ^ 4 * partialDeriv2D 4 2 u z + 231 * h ^ 4 * partialDeriv2D 6 0 u z +
      7560 * h ^ 2 * partialDeriv2D 0 4 u z + 15120 * h ^ 2 * partialDeriv2D 2 2 u z +
      7560 * h ^ 2 * partialDeriv2D 4 0 u z) / (80640 * Real.sqrt 3) -
    c ^ 2 * (h ^ 2 * (7560 * h ^ 2 * partialDeriv2D 0 4 u z +
        15120 * h ^ 2 * partialDeriv2D 2 2 u z + 7560 * h ^ 2 * partialDeriv2D 4 0 u z +
        120960 * partialDeriv2D 0 2 u z + 120960 * partialDeriv2D 2 0 u z)) /
      (645120 * Real.sqrt 3) -
    α₂ * c ^ 2 * (h ^ 2 * (7560 * h ^ 2 * partialDeriv2D 0 4 u z +
        15120 * h ^ 2 * partialDeriv2D 2 2 u z + 7560 * h ^ 2 * partialDeriv2D 4 0 u z +
        120960 * partialDeriv2D 0 2 u z + 120960 * partialDeriv2D 2 0 u z) +
        725760 * u z) / (483840 * Real.sqrt 3)

theorem hexTaylorReduced2D_def (c h α₂ : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    hexTaylorReduced2D c h α₂ u z =
      -(189 * h ^ 4 * partialDeriv2D 0 6 u z + 945 * h ^ 4 * partialDeriv2D 2 4 u z +
          315 * h ^ 4 * partialDeriv2D 4 2 u z + 231 * h ^ 4 * partialDeriv2D 6 0 u z +
          7560 * h ^ 2 * partialDeriv2D 0 4 u z + 15120 * h ^ 2 * partialDeriv2D 2 2 u z +
          7560 * h ^ 2 * partialDeriv2D 4 0 u z) / (80640 * Real.sqrt 3) -
        c ^ 2 * (h ^ 2 * (7560 * h ^ 2 * partialDeriv2D 0 4 u z +
            15120 * h ^ 2 * partialDeriv2D 2 2 u z + 7560 * h ^ 2 * partialDeriv2D 4 0 u z +
            120960 * partialDeriv2D 0 2 u z + 120960 * partialDeriv2D 2 0 u z)) /
          (645120 * Real.sqrt 3) -
        α₂ * c ^ 2 * (h ^ 2 * (7560 * h ^ 2 * partialDeriv2D 0 4 u z +
            15120 * h ^ 2 * partialDeriv2D 2 2 u z + 7560 * h ^ 2 * partialDeriv2D 4 0 u z +
            120960 * partialDeriv2D 0 2 u z + 120960 * partialDeriv2D 2 0 u z) +
            725760 * u z) / (483840 * Real.sqrt 3) := by rfl

/-- Exact Helmholtz decomposition separating `hexTaylorLead2D` into `hexTaylorReduced2D` plus
$(\sqrt{3}/2) (-\Delta u - c^2 u)$. -/
theorem hexTaylorLead2D_eq_reduced_add_helmholtzOp2D (c h α₂ : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    hexTaylorLead2D c h α₂ u z =
      hexTaylorReduced2D c h α₂ u z + (Real.sqrt 3 / 2) * helmholtzOp2D c u z := by
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hexTaylorLead2D_def, hexTaylorReduced2D_def, helmholtzOp2D_def, laplacian2D_def]
  field_simp [hrt3]
  ring_nf
  simp only [hsq3]
  ring

/-- Whenever $-\Delta u(z) - c^2 u(z) = 0$, the leading Taylor polynomial `hexTaylorLead2D`
reduces identically to `hexTaylorReduced2D`. -/
theorem hexTaylorLead2D_eq_reduced_of_helmholtz {c : ℝ} (h α₂ : ℝ) {u : ℝ × ℝ → ℝ}
    {z : ℝ × ℝ} (hu : helmholtzOp2D c u z = 0) :
    hexTaylorLead2D c h α₂ u z = hexTaylorReduced2D c h α₂ u z := by
  rw [hexTaylorLead2D_eq_reduced_add_helmholtzOp2D, hu, mul_zero, add_zero]

/-! ### 2. Mixed Partial Symmetry and 1D Ray Taylor Expansion -/

private theorem hasDerivAt_fst_slice {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ u (x', y)) (fderiv ℝ u (x, y) (1, 0)) x := by
  have hcomp : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (hu (x, y)).hasFDerivAt.comp_hasDerivAt x hcomp

private theorem hasDerivAt_snd_slice {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ u (x, y')) (fderiv ℝ u (x, y) (0, 1)) y := by
  have hcomp : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (hu (x, y)).hasFDerivAt.comp_hasDerivAt y hcomp

private theorem contDiff_partialDeriv2D {p q n : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((n + p + q : ℕ) : WithTop ℕ∞) u) :
    ContDiff ℝ (n : WithTop ℕ∞) (partialDeriv2D p q u) := by
  induction p generalizing q n with
  | zero =>
      induction q generalizing n with
      | zero =>
          have hfn : partialDeriv2D 0 0 u = u := by
            ext z; exact partialDeriv2D_zero_zero u z
          rwa [hfn]
      | succ q ihq =>
          have hsub : ContDiff ℝ ((n + 1 + 0 + q : ℕ) : WithTop ℕ∞) u := by
            convert hu using 2; ring
          have hy : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (partialDeriv2D 0 q u) := ihq hsub
          have hfun : partialDeriv2D 0 (q + 1) u =
              fun z : ℝ × ℝ ↦ fderiv ℝ (partialDeriv2D 0 q u) z (0, 1) := by
            ext z
            rw [partialDeriv2D_zero_succ]
            exact (hasDerivAt_snd_slice (hy.differentiable (by simp)) z.1 z.2).deriv
          rw [hfun]
          have hfd := hy.fderiv_right (m := n) (by norm_cast)
          exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp hfd
  | succ p ihp =>
      have hsub : ContDiff ℝ (((n + 1) + p + q : ℕ) : WithTop ℕ∞) u := by
        convert hu using 2; ring
      have hx : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (partialDeriv2D p q u) := ihp hsub
      have hfun : partialDeriv2D (p + 1) q u =
          fun z : ℝ × ℝ ↦ fderiv ℝ (partialDeriv2D p q u) z (1, 0) := by
        ext z
        rw [partialDeriv2D_succ_left]
        exact (hasDerivAt_fst_slice (hx.differentiable (by simp)) z.1 z.2).deriv
      rw [hfun]
      have hfd := hx.fderiv_right (m := n) (by norm_cast)
      exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp hfd

private theorem partialDeriv2D_eq_fderiv_fst {p q : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((1 + p + q : ℕ) : WithTop ℕ∞) u) (z : ℝ × ℝ) :
    partialDeriv2D (p + 1) q u z = fderiv ℝ (partialDeriv2D p q u) z (1, 0) := by
  have hx : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (partialDeriv2D p q u) := contDiff_partialDeriv2D hu
  rw [partialDeriv2D_succ_left]
  exact (hasDerivAt_fst_slice (hx.differentiable one_ne_zero) z.1 z.2).deriv

private theorem partialDeriv2D_zero_succ_eq_fderiv_snd {q : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((1 + 0 + q : ℕ) : WithTop ℕ∞) u) (z : ℝ × ℝ) :
    partialDeriv2D 0 (q + 1) u z = fderiv ℝ (partialDeriv2D 0 q u) z (0, 1) := by
  have hy : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (partialDeriv2D 0 q u) := contDiff_partialDeriv2D hu
  rw [partialDeriv2D_zero_succ]
  exact (hasDerivAt_snd_slice (hy.differentiable one_ne_zero) z.1 z.2).deriv

private theorem partialDeriv2D_succ_right {p q : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((p + q + 2 : ℕ) : WithTop ℕ∞) u) (z : ℝ × ℝ) :
    fderiv ℝ (partialDeriv2D p q u) z (0, 1) = partialDeriv2D p (q + 1) u z := by
  induction p generalizing z with
  | zero =>
      exact (partialDeriv2D_zero_succ_eq_fderiv_snd
        (hu.of_le (by norm_cast; omega)) z).symm
  | succ p ihp =>
      have hpq : ContDiff ℝ ((1 + p + q : ℕ) : WithTop ℕ∞) u :=
        hu.of_le (by norm_cast; omega)
      have hpq1 : ContDiff ℝ ((2 + p + q : ℕ) : WithTop ℕ∞) u :=
        hu.of_le (by norm_cast; omega)
      have hvw : ContDiff ℝ 2 (partialDeriv2D p q u) := contDiff_partialDeriv2D hpq1
      have hsym := (hvw.contDiffAt (x := z).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
      have hfd_cont : ContDiff ℝ 1 (fderiv ℝ (partialDeriv2D p q u)) := by
        simpa [one_add_one_eq_two] using hvw.fderiv_right (m := 1) le_rfl
      have hdiff_fd : Differentiable ℝ (fderiv ℝ (partialDeriv2D p q u)) :=
        hfd_cont.differentiable one_ne_zero
      have hL : fderiv ℝ (partialDeriv2D (p + 1) q u) z (0, 1) =
          fderiv ℝ (fderiv ℝ (partialDeriv2D p q u)) z (0, 1) (1, 0) := by
        have hu' : ContDiff ℝ 1 (partialDeriv2D (p + 1) q u) :=
          contDiff_partialDeriv2D (hu.of_le (by norm_cast; omega))
        rw [← (hasDerivAt_snd_slice (hu'.differentiable one_ne_zero) z.1 z.2).deriv]
        have hcomp : HasDerivAt (fun y : ℝ ↦ (z.1, y)) (0, 1) z.2 :=
          (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
        have hA := (hdiff_fd z).hasFDerivAt.comp_hasDerivAt z.2 hcomp
        have hB := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasDerivAt z.2 hA
        have hB' : HasDerivAt (fun y : ℝ ↦ partialDeriv2D (p + 1) q u (z.1, y))
            (((fderiv ℝ (fderiv ℝ (partialDeriv2D p q u)) z) (0, 1)) (1, 0)) z.2 := by
          refine hB.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
          exact partialDeriv2D_eq_fderiv_fst hpq (z.1, y)
        exact hB'.deriv
      have hR : fderiv ℝ (partialDeriv2D p (q + 1) u) z (1, 0) =
          fderiv ℝ (fderiv ℝ (partialDeriv2D p q u)) z (1, 0) (0, 1) := by
        have hu'' : ContDiff ℝ 1 (partialDeriv2D p (q + 1) u) :=
          contDiff_partialDeriv2D (hu.of_le (by norm_cast; omega))
        rw [← (hasDerivAt_fst_slice (hu''.differentiable one_ne_zero) z.1 z.2).deriv]
        have hcomp : HasDerivAt (fun x : ℝ ↦ (x, z.2)) (1, 0) z.1 :=
          (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
        have hA := (hdiff_fd z).hasFDerivAt.comp_hasDerivAt z.1 hcomp
        have hB := (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt z.1 hA
        have hB' : HasDerivAt (fun x : ℝ ↦ partialDeriv2D p (q + 1) u (x, z.2))
            (((fderiv ℝ (fderiv ℝ (partialDeriv2D p q u)) z) (1, 0)) (0, 1)) z.1 := by
          refine hB.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
          exact (ihp (hu.of_le (by norm_cast; omega)) (x, z.2)).symm
        exact hB'.deriv
      have hC : partialDeriv2D (p + 1) (q + 1) u z =
          fderiv ℝ (partialDeriv2D p (q + 1) u) z (1, 0) :=
        partialDeriv2D_eq_fderiv_fst (hu.of_le (by norm_cast; omega)) z
      rw [hL, ← hsym, ← hR, ← hC]

private theorem hasDerivAt_ray_partialDeriv2D {p q : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((p + q + 2 : ℕ) : WithTop ℕ∞) u)
    (z : ℝ × ℝ) (dx dy t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ partialDeriv2D p q u (z.1 + s * dx, z.2 + s * dy))
      (dx * partialDeriv2D (p + 1) q u (z.1 + t * dx, z.2 + t * dy) +
        dy * partialDeriv2D p (q + 1) u (z.1 + t * dx, z.2 + t * dy)) t := by
  have hpq : ContDiff ℝ 2 (partialDeriv2D p q u) :=
    contDiff_partialDeriv2D (hu.of_le (by norm_cast; omega))
  let w : ℝ × ℝ := (z.1 + t * dx, z.2 + t * dy)
  have hline : HasDerivAt (fun s : ℝ ↦ (z.1 + s * dx, z.2 + s * dy)) (dx, dy) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ z.1 + s * dx) dx t := by
      simpa using ((hasDerivAt_id t).mul_const dx).const_add z.1
    have h2 : HasDerivAt (fun s : ℝ ↦ z.2 + s * dy) dy t := by
      simpa using ((hasDerivAt_id t).mul_const dy).const_add z.2
    exact h1.prodMk h2
  have hfd := (hpq.differentiable (by decide) w).hasFDerivAt.comp_hasDerivAt t hline
  have hvec : (dx, dy) = dx • (1, 0) + dy • (0, 1) := by ext <;> simp
  have hval : fderiv ℝ (partialDeriv2D p q u) w (dx, dy) =
      dx * partialDeriv2D (p + 1) q u w + dy * partialDeriv2D p (q + 1) u w := by
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← partialDeriv2D_eq_fderiv_fst (hu.of_le (by norm_cast; omega)) w,
      partialDeriv2D_succ_right hu w]
  exact hval ▸ hfd

private noncomputable def dirJet (k : ℕ) (u : ℝ × ℝ → ℝ) (dx dy : ℝ) (w : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℝ) * dx ^ (k - j) * dy ^ j * partialDeriv2D (k - j) j u w

private theorem hasDerivAt_ray_dirJet {k : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) u)
    (z : ℝ × ℝ) (dx dy t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ dirJet k u dx dy (z.1 + s * dx, z.2 + s * dy))
      (dirJet (k + 1) u dx dy (z.1 + t * dx, z.2 + t * dy)) t := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt (fun s : ℝ ↦ (Nat.choose k j : ℝ) * dx ^ (k - j) * dy ^ j *
          partialDeriv2D (k - j) j u (z.1 + s * dx, z.2 + s * dy))
        ((Nat.choose k j : ℝ) * dx ^ (k - j) * dy ^ j *
          (dx * partialDeriv2D (k - j + 1) j u (z.1 + t * dx, z.2 + t * dy) +
            dy * partialDeriv2D (k - j) (j + 1) u (z.1 + t * dx, z.2 + t * dy))) t := by
    intro j hj
    have hjle : k - j + j ≤ k := by rw [Finset.mem_range] at hj; omega
    have hu' : ContDiff ℝ (((k - j) + j + 2 : ℕ) : WithTop ℕ∞) u :=
      hu.of_le (by norm_cast; omega)
    exact (hasDerivAt_ray_partialDeriv2D hu' z dx dy t).const_mul _
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  let w : ℝ × ℝ := (z.1 + t * dx, z.2 + t * dy)
  have hsplit : (∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * dx ^ (k - j) * dy ^ j *
        (dx * partialDeriv2D (k - j + 1) j u w + dy * partialDeriv2D (k - j) (j + 1) u w)) =
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * dx ^ (k + 1 - j) * dy ^ j *
          partialDeriv2D (k + 1 - j) j u w) +
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * dx ^ (k - j) * dy ^ (j + 1) *
          partialDeriv2D (k - j) (j + 1) u w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub : k + 1 - j = k - j + 1 := by omega
    rw [hsub, pow_succ]; ring
  rw [hsplit, dirJet]
  have hL : (∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * dx ^ (k + 1 - j) * dy ^ j * partialDeriv2D (k + 1 - j) j u w) =
      (dx ^ (k + 1) * partialDeriv2D (k + 1) 0 u w) +
      ∑ j ∈ Finset.range k,
        (Nat.choose k (j + 1) : ℝ) * dx ^ (k - j) * dy ^ (j + 1) *
          partialDeriv2D (k - j) (j + 1) u w := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : k + 1 - (j + 1) = k - j := by omega
    rw [h1]
  have hR : (∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * dx ^ (k - j) * dy ^ (j + 1) * partialDeriv2D (k - j) (j + 1) u w) =
      (∑ j ∈ Finset.range k,
        (Nat.choose k j : ℝ) * dx ^ (k - j) * dy ^ (j + 1) *
          partialDeriv2D (k - j) (j + 1) u w) +
      (dy ^ (k + 1) * partialDeriv2D 0 (k + 1) u w) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  have hT : (∑ j ∈ Finset.range (k + 2),
      (Nat.choose (k + 1) j : ℝ) * dx ^ (k + 1 - j) * dy ^ j *
        partialDeriv2D (k + 1 - j) j u w) =
      (dx ^ (k + 1) * partialDeriv2D (k + 1) 0 u w) +
      (∑ j ∈ Finset.range k,
        (Nat.choose (k + 1) (j + 1) : ℝ) * dx ^ (k - j) * dy ^ (j + 1) *
          partialDeriv2D (k - j) (j + 1) u w) +
      (dy ^ (k + 1) * partialDeriv2D 0 (k + 1) u w) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_zero_right, Nat.sub_zero]
    rw [add_comm _ (dx ^ (k + 1) * partialDeriv2D (k + 1) 0 u w)]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : k + 1 - (j + 1) = k - j := by omega
    rw [h1]
  rw [hL, hR, hT]
  have hmid : (∑ j ∈ Finset.range k,
      (Nat.choose k (j + 1) : ℝ) * dx ^ (k - j) * dy ^ (j + 1) *
        partialDeriv2D (k - j) (j + 1) u w) +
      (∑ j ∈ Finset.range k,
        (Nat.choose k j : ℝ) * dx ^ (k - j) * dy ^ (j + 1) *
          partialDeriv2D (k - j) (j + 1) u w) =
      ∑ j ∈ Finset.range k,
        (Nat.choose (k + 1) (j + 1) : ℝ) * dx ^ (k - j) * dy ^ (j + 1) *
          partialDeriv2D (k - j) (j + 1) u w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  linear_combination hmid

private theorem iteratedDeriv_ray_eq_dirJet {k : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u)
    (z : ℝ × ℝ) (dx dy t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ u (z.1 + s * dx, z.2 + s * dy)) t =
      dirJet k u dx dy (z.1 + t * dx, z.2 + t * dy) := by
  induction k generalizing t with
  | zero =>
      simp [dirJet]
  | succ k ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun s : ℝ ↦ u (z.1 + s * dx, z.2 + s * dy)) =
          fun s : ℝ ↦ dirJet k u dx dy (z.1 + s * dx, z.2 + s * dy) := by
        ext s; exact ih (hu.of_le (by norm_cast; omega)) s
      rw [hfun]
      exact (hasDerivAt_ray_dirJet hu z dx dy t).deriv

private theorem ray_symm_taylor_isBigO {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (z : ℝ × ℝ) (dx dy : ℝ) :
    (fun h : ℝ ↦ (u (z.1 + h * dx, z.2 + h * dy) + u (z.1 - h * dx, z.2 - h * dy)) -
        (2 * u z + h ^ 2 * dirJet 2 u dx dy z +
          (h ^ 4 / 12) * dirJet 4 u dx dy z +
          (h ^ 6 / 360) * dirJet 6 u dx dy z)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 7) := by
  let g : ℝ → ℝ := fun s ↦ u (z.1 + s * dx, z.2 + s * dy) + u (z.1 - s * dx, z.2 - s * dy)
  have hg_even : ∀ s : ℝ, g (-s) = g s := fun s ↦ by
    dsimp [g]; ring_nf
  have hg_cont : ContDiff ℝ 7 g := by
    have h1 : ContDiff ℝ 7 (fun s : ℝ ↦ (z.1 + s * dx, z.2 + s * dy)) := by fun_prop
    have h2 : ContDiff ℝ 7 (fun s : ℝ ↦ (z.1 - s * dx, z.2 - s * dy)) := by fun_prop
    exact (hu.comp h1).add (hu.comp h2)
  have hneg : ∀ s : ℝ, u (z.1 - s * dx, z.2 - s * dy) = u (z.1 + s * (-dx), z.2 + s * (-dy)) := by
    intro s; ring_nf
  have hg_deriv : ∀ k : ℕ, k ≤ 6 →
      iteratedDeriv k g 0 =
        dirJet k u dx dy z + (-1 : ℝ) ^ k * dirJet k u dx dy z := fun k hk ↦ by
    have hu1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u := hu.of_le (by norm_cast; omega)
    have hf1 : ContDiff ℝ (k : WithTop ℕ∞) (fun s : ℝ ↦ u (z.1 + s * dx, z.2 + s * dy)) :=
      (hu.comp (by fun_prop : ContDiff ℝ 7 fun s : ℝ ↦ (z.1 + s * dx, z.2 + s * dy))).of_le
        (by norm_cast; omega)
    have hf2 : ContDiff ℝ (k : WithTop ℕ∞) (fun s : ℝ ↦ u (z.1 + s * (-dx), z.2 + s * (-dy))) :=
      (hu.comp (by fun_prop : ContDiff ℝ 7 fun s : ℝ ↦ (z.1 + s * (-dx), z.2 + s * (-dy)))).of_le
        (by norm_cast; omega)
    have hg_eq : g = (fun s : ℝ ↦ u (z.1 + s * dx, z.2 + s * dy)) +
        (fun s : ℝ ↦ u (z.1 + s * (-dx), z.2 + s * (-dy))) := by
      ext s; simp [g, hneg s]
    rw [hg_eq, iteratedDeriv_add hf1.contDiffAt hf2.contDiffAt]
    rw [iteratedDeriv_ray_eq_dirJet hu1 z dx dy 0, iteratedDeriv_ray_eq_dirJet hu1 z (-dx) (-dy) 0]
    simp only [zero_mul, add_zero]
    congr 1
    simp only [dirJet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hpow : (-dx) ^ (k - j) * (-dy) ^ j = (-1 : ℝ) ^ k * (dx ^ (k - j) * dy ^ j) := by
      rw [neg_eq_neg_one_mul dx, neg_eq_neg_one_mul dy, mul_pow, mul_pow]
      calc ((-1 : ℝ) ^ (k - j) * dx ^ (k - j)) * ((-1 : ℝ) ^ j * dy ^ j)
          = ((-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ j) * (dx ^ (k - j) * dy ^ j) := by ring
        _ = (-1 : ℝ) ^ ((k - j) + j) * (dx ^ (k - j) * dy ^ j) := by rw [← pow_add]
        _ = (-1 : ℝ) ^ k * (dx ^ (k - j) * dy ^ j) := by
            congr 2; omega
    calc (Nat.choose k j : ℝ) * (-dx) ^ (k - j) * (-dy) ^ j * partialDeriv2D (k - j) j u z
        = (Nat.choose k j : ℝ) * ((-dx) ^ (k - j) * (-dy) ^ j) *
            partialDeriv2D (k - j) j u z := by ring
      _ = (Nat.choose k j : ℝ) * ((-1 : ℝ) ^ k * (dx ^ (k - j) * dy ^ j)) *
            partialDeriv2D (k - j) j u z := by rw [hpow]
      _ = (-1 : ℝ) ^ k * ((Nat.choose k j : ℝ) * dx ^ (k - j) * dy ^ j *
            partialDeriv2D (k - j) j u z) := by ring
  have hg0 : iteratedDeriv 0 g 0 = 2 * u z := by
    rw [hg_deriv 0 (by omega)]; simp only [dirJet, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, one_mul, tsub_zero, pow_zero, mul_one,
      partialDeriv2D_zero_zero, pow_zero]; ring
  have hg1 : iteratedDeriv 1 g 0 = 0 := by
    rw [hg_deriv 1 (by omega)]; ring
  have hg2 : iteratedDeriv 2 g 0 = 2 * dirJet 2 u dx dy z := by
    rw [hg_deriv 2 (by omega)]; ring
  have hg3 : iteratedDeriv 3 g 0 = 0 := by
    rw [hg_deriv 3 (by omega)]; ring
  have hg4 : iteratedDeriv 4 g 0 = 2 * dirJet 4 u dx dy z := by
    rw [hg_deriv 4 (by omega)]; ring
  have hg5 : iteratedDeriv 5 g 0 = 0 := by
    rw [hg_deriv 5 (by omega)]; ring
  have hg6 : iteratedDeriv 6 g 0 = 2 * dirJet 6 u dx dy z := by
    rw [hg_deriv 6 (by omega)]; ring
  have hcont7 : Continuous (iteratedDeriv 7 g) := hg_cont.continuous_iteratedDeriv 7 le_rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖iteratedDeriv 7 g t‖ ≤ M := by
    obtain ⟨t₀, _, ht₀⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).exists_isMaxOn
      ⟨(0 : ℝ), by norm_num⟩ hcont7.norm.continuousOn
    exact ⟨‖iteratedDeriv 7 g t₀‖, fun t ht ↦ ht₀ ht⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  have hpoly : ∀ h : ℝ, h ≠ 0 → taylorWithinEval g 6 (Set.uIcc 0 h) 0 h =
      2 * u z + h ^ 2 * dirJet 2 u dx dy z +
        (h ^ 4 / 12) * dirJet 4 u dx dy z +
        (h ^ 6 / 360) * dirJet 6 u dx dy z := fun h hh0 ↦ by
    have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) h) := uniqueDiffOn_uIcc (Ne.symm hh0)
    have heq : ∀ k : ℕ, k ≤ 6 →
        iteratedDerivWithin k g (Set.uIcc 0 h) 0 = iteratedDeriv k g 0 := fun k hk ↦ by
      refine iteratedDerivWithin_eq_iteratedDeriv hu ?_ Set.left_mem_uIcc
      exact (hg_cont.contDiffAt (x := 0)).of_le (by norm_cast; omega)
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      sub_zero, smul_eq_mul]
    rw [heq 0 (by omega), heq 1 (by omega), heq 2 (by omega), heq 3 (by omega),
      heq 4 (by omega), heq 5 (by omega), heq 6 (by omega)]
    rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6]
    norm_num [Nat.factorial]
    ring
  rw [Asymptotics.isBigO_iff]
  refine ⟨M / 720, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  by_cases hh0 : h = 0
  · subst hh0
    simp only [zero_mul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero, norm_zero]
    rw [show u z + u z - 2 * u z = 0 from by ring, norm_zero]
  · have htay := taylor_integral_remainder (f := g) (x := h) (x₀ := 0) (n := 6)
      (hg_cont.contDiffOn (s := Set.uIcc 0 h))
    rw [hpoly h hh0] at htay
    have hrem : g h - (2 * u z + h ^ 2 * dirJet 2 u dx dy z +
        (h ^ 4 / 12) * dirJet 4 u dx dy z + (h ^ 6 / 360) * dirJet 6 u dx dy z) =
        ∫ t in (0 : ℝ)..h, ((h - t) ^ 6 / 720) * iteratedDeriv 7 g t := by
      rw [htay]
      refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
      have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) h) := uniqueDiffOn_uIcc (Ne.symm hh0)
      have h7 : iteratedDerivWithin 7 g (Set.uIcc 0 h) t = iteratedDeriv 7 g t :=
        iteratedDerivWithin_eq_iteratedDeriv hu hg_cont.contDiffAt (Set.Ioo_subset_Icc_self ht)
      rw [smul_eq_mul, h7]
      norm_num [Nat.factorial]
    have hg_eq : u (z.1 + h * dx, z.2 + h * dy) + u (z.1 - h * dx, z.2 - h * dy) = g h := rfl
    rw [hg_eq, hrem]
    have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) h,
        ‖((h - t) ^ 6 / 720) * iteratedDeriv 7 g t‖ ≤ (|h| ^ 6 / 720) * M := by
      intro t ht
      have ht_uIcc : t ∈ Set.uIcc (0 : ℝ) h := Set.uIoc_subset_uIcc ht
      have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := by
        rcases Set.mem_uIcc.mp ht_uIcc with ⟨ht0, hth⟩ | ⟨hth, ht0⟩
        · exact ⟨by linarith, hth.trans (abs_lt.mp hh).2.le⟩
        · exact ⟨(abs_lt.mp hh).1.le.trans hth, by linarith⟩
      have hht : |h - t| ≤ |h| := by
        rcases Set.mem_uIcc.mp ht_uIcc with ⟨ht0, hth⟩ | ⟨hth, ht0⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr hth), abs_of_nonneg (ht0.trans hth)]; linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr hth), abs_of_nonpos (hth.trans ht0)]; linarith
      rw [norm_mul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 720)]
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hht 6)
        (by norm_num)) (hM t ht_Icc) (norm_nonneg _) (by positivity)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    refine hint.trans_eq ?_
    rw [Real.norm_eq_abs, abs_pow, sub_zero]
    ring

private theorem dirJet_two_eq (u : ℝ × ℝ → ℝ) (dx dy : ℝ) (z : ℝ × ℝ) :
    dirJet 2 u dx dy z =
      dx ^ 2 * partialDeriv2D 2 0 u z + 2 * dx * dy * partialDeriv2D 1 1 u z +
        dy ^ 2 * partialDeriv2D 0 2 u z := by
  simp only [dirJet, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num

private theorem dirJet_four_eq (u : ℝ × ℝ → ℝ) (dx dy : ℝ) (z : ℝ × ℝ) :
    dirJet 4 u dx dy z =
      dx ^ 4 * partialDeriv2D 4 0 u z + 4 * dx ^ 3 * dy * partialDeriv2D 3 1 u z +
        6 * dx ^ 2 * dy ^ 2 * partialDeriv2D 2 2 u z +
        4 * dx * dy ^ 3 * partialDeriv2D 1 3 u z + dy ^ 4 * partialDeriv2D 0 4 u z := by
  simp only [dirJet, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h40 : (Nat.choose 4 0 : ℝ) = 1 := by simp [Nat.choose]
  have h41 : (Nat.choose 4 1 : ℝ) = 4 := by simp [Nat.choose]
  have h42 : (Nat.choose 4 2 : ℝ) = 6 := by simp [Nat.choose]
  have h43 : (Nat.choose 4 3 : ℝ) = 4 := by simp [Nat.choose]
  have h44 : (Nat.choose 4 4 : ℝ) = 1 := by simp [Nat.choose]
  rw [h40, h41, h42, h43, h44]
  ring

private theorem dirJet_six_eq (u : ℝ × ℝ → ℝ) (dx dy : ℝ) (z : ℝ × ℝ) :
    dirJet 6 u dx dy z =
      dx ^ 6 * partialDeriv2D 6 0 u z + 6 * dx ^ 5 * dy * partialDeriv2D 5 1 u z +
        15 * dx ^ 4 * dy ^ 2 * partialDeriv2D 4 2 u z +
        20 * dx ^ 3 * dy ^ 3 * partialDeriv2D 3 3 u z +
        15 * dx ^ 2 * dy ^ 4 * partialDeriv2D 2 4 u z +
        6 * dx * dy ^ 5 * partialDeriv2D 1 5 u z + dy ^ 6 * partialDeriv2D 0 6 u z := by
  simp only [dirJet, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h60 : (Nat.choose 6 0 : ℝ) = 1 := by simp [Nat.choose]
  have h61 : (Nat.choose 6 1 : ℝ) = 6 := by simp [Nat.choose]
  have h62 : (Nat.choose 6 2 : ℝ) = 15 := by simp [Nat.choose]
  have h63 : (Nat.choose 6 3 : ℝ) = 20 := by simp [Nat.choose]
  have h64 : (Nat.choose 6 4 : ℝ) = 15 := by simp [Nat.choose]
  have h65 : (Nat.choose 6 5 : ℝ) = 6 := by simp [Nat.choose]
  have h66 : (Nat.choose 6 6 : ℝ) = 1 := by simp [Nat.choose]
  rw [h60, h61, h62, h63, h64, h65, h66]
  ring

private theorem hex_pair_sum_taylor_isBigO {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u) (z : ℝ × ℝ) :
    (fun h : ℝ ↦ (∑ m : Fin 6, u (hexNeighbor z h m)) -
        (6 * u z +
          (3 / 2) * h ^ 2 * (partialDeriv2D 2 0 u z + partialDeriv2D 0 2 u z) +
          (3 / 32) * h ^ 4 * (partialDeriv2D 4 0 u z + 2 * partialDeriv2D 2 2 u z +
            partialDeriv2D 0 4 u z) +
          (h ^ 6 / 3840) * (11 * partialDeriv2D 6 0 u z + 15 * partialDeriv2D 4 2 u z +
            45 * partialDeriv2D 2 4 u z + 9 * partialDeriv2D 0 6 u z))) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 7) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq3]; norm_num
  have h6 : Real.sqrt 3 ^ 6 = 27 := by
    calc Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 := by ring
      _ = 27 := by rw [hsq3]; norm_num
  have h1 := ray_symm_taylor_isBigO hu z 1 0
  have h2 := ray_symm_taylor_isBigO hu z (1 / 2) (Real.sqrt 3 / 2)
  have h3 := ray_symm_taylor_isBigO hu z (1 / 2) (-Real.sqrt 3 / 2)
  have hsum : (fun h : ℝ ↦
      ((u (z.1 + h * 1, z.2 + h * 0) + u (z.1 - h * 1, z.2 - h * 0)) -
        (2 * u z + h ^ 2 * dirJet 2 u 1 0 z +
          (h ^ 4 / 12) * dirJet 4 u 1 0 z +
          (h ^ 6 / 360) * dirJet 6 u 1 0 z)) +
      ((u (z.1 + h * (1 / 2), z.2 + h * (Real.sqrt 3 / 2)) +
          u (z.1 - h * (1 / 2), z.2 - h * (Real.sqrt 3 / 2))) -
        (2 * u z + h ^ 2 * dirJet 2 u (1 / 2) (Real.sqrt 3 / 2) z +
          (h ^ 4 / 12) * dirJet 4 u (1 / 2) (Real.sqrt 3 / 2) z +
          (h ^ 6 / 360) * dirJet 6 u (1 / 2) (Real.sqrt 3 / 2) z)) +
      ((u (z.1 + h * (1 / 2), z.2 + h * (-Real.sqrt 3 / 2)) +
          u (z.1 - h * (1 / 2), z.2 - h * (-Real.sqrt 3 / 2))) -
        (2 * u z + h ^ 2 * dirJet 2 u (1 / 2) (-Real.sqrt 3 / 2) z +
          (h ^ 4 / 12) * dirJet 4 u (1 / 2) (-Real.sqrt 3 / 2) z +
          (h ^ 6 / 360) * dirJet 6 u (1 / 2) (-Real.sqrt 3 / 2) z))) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 7) := (h1.add h2).add h3
  refine hsum.congr_left fun h ↦ ?_
  rw [Fin.sum_univ_six]
  simp only [dirJet_two_eq, dirJet_four_eq, dirJet_six_eq]
  have hn0 : hexNeighbor z h 0 = (z.1 - h * 1, z.2 - h * 0) := by
    ext <;> simp [hexNeighbor_def]; ring
  have hn1 : hexNeighbor z h 1 = (z.1 - h * (1 / 2), z.2 - h * (-Real.sqrt 3 / 2)) := by
    ext <;> simp [hexNeighbor_def] <;> ring
  have hn2 : hexNeighbor z h 2 = (z.1 + h * (1 / 2), z.2 + h * (Real.sqrt 3 / 2)) := by
    ext <;> simp [hexNeighbor_def] <;> ring
  have hn3 : hexNeighbor z h 3 = (z.1 + h * 1, z.2 + h * 0) := by
    ext <;> simp [hexNeighbor_def]
  have hn4 : hexNeighbor z h 4 = (z.1 + h * (1 / 2), z.2 + h * (-Real.sqrt 3 / 2)) := by
    ext <;> simp [hexNeighbor_def] <;> ring
  have hn5 : hexNeighbor z h 5 = (z.1 - h * (1 / 2), z.2 - h * (Real.sqrt 3 / 2)) := by
    ext <;> simp [hexNeighbor_def] <;> ring
  rw [hn0, hn1, hn2, hn3, hn4, hn5]
  ring_nf
  simp only [hsq3, h4, h6]
  ring

/-- Rigorous bivariate Taylor expansion of the 7-point hexagonal stencil: for any $C^7$ function
$u : \mathbb{R}^2 \to \mathbb{R}$ and fixed $c, \alpha_2, z$, the difference
`hexStencil2D c h α₂ u z - hexTaylorLead2D c h α₂ u z` is $O(h^5)$ as $h \to 0$ ($h \neq 0$). -/
theorem hexStencil2D_sub_hexTaylorLead2D_isBigO {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (c α₂ : ℝ) (z : ℝ × ℝ) :
    (fun h : ℝ ↦ hexStencil2D c h α₂ u z - hexTaylorLead2D c h α₂ u z) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ 5) := by
  let P : ℝ → ℝ := fun h ↦
    6 * u z +
      (3 / 2) * h ^ 2 * (partialDeriv2D 2 0 u z + partialDeriv2D 0 2 u z) +
      (3 / 32) * h ^ 4 * (partialDeriv2D 4 0 u z + 2 * partialDeriv2D 2 2 u z +
        partialDeriv2D 0 4 u z) +
      (h ^ 6 / 3840) * (11 * partialDeriv2D 6 0 u z + 15 * partialDeriv2D 4 2 u z +
        45 * partialDeriv2D 2 4 u z + 9 * partialDeriv2D 0 6 u z)
  let E : ℝ → ℝ := fun h ↦ (∑ m : Fin 6, u (hexNeighbor z h m)) - P h
  have hE : E =O[𝓝 0] (fun h : ℝ ↦ h ^ 7) := hex_pair_sum_taylor_isBigO hu z
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : (fun h : ℝ ↦ -E h / (Real.sqrt 3 * h ^ 2)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
    rw [Asymptotics.isBigO_iff] at hE ⊢
    rcases hE with ⟨C, hC⟩
    refine ⟨|C| / Real.sqrt 3, ?_⟩
    filter_upwards [hC] with h hh
    by_cases hh0 : h = 0
    · subst hh0
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, div_zero, norm_zero,
        zero_pow (by decide : 5 ≠ 0)]
      rfl
    · simp only [Real.norm_eq_abs, abs_pow] at hh ⊢
      have habs : |-E h / (Real.sqrt 3 * h ^ 2)| = |E h| / (Real.sqrt 3 * |h| ^ 2) := by
        rw [abs_div, abs_neg, abs_mul, abs_of_pos hrt3, abs_pow]
      rw [habs, div_le_iff₀ (mul_pos hrt3 (pow_pos (abs_pos.mpr hh0) 2))]
      have h1 : |E h| ≤ |C| * |h| ^ 7 :=
        hh.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (abs_nonneg _) 7))
      calc |E h| ≤ |C| * |h| ^ 7 := h1
        _ = |C| / Real.sqrt 3 * |h| ^ 5 * (Real.sqrt 3 * |h| ^ 2) := by
            field_simp [hrt3.ne']
  have hmass : (fun h : ℝ ↦ (-(c ^ 2 / (8 * Real.sqrt 3)) -
      α₂ * c ^ 2 / (6 * Real.sqrt 3)) * E h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
    have hE5 : E =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
      refine hE.trans ?_
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
      have hsq : |h| ^ 2 ≤ 1 := by nlinarith [abs_nonneg h]
      calc |h| ^ 7 = |h| ^ 2 * |h| ^ 5 := by ring
        _ ≤ 1 * |h| ^ 5 := mul_le_mul_of_nonneg_right hsq (pow_nonneg (abs_nonneg _) 5)
        _ = |h| ^ 5 := one_mul _
    exact hE5.const_mul_left _
  have htail : (fun h : ℝ ↦ (-(c ^ 2 / (8 * Real.sqrt 3)) -
      α₂ * c ^ 2 / (6 * Real.sqrt 3)) * (P h - 6 * u z -
        (3 / 2) * h ^ 2 * (partialDeriv2D 2 0 u z + partialDeriv2D 0 2 u z) -
        (3 / 32) * h ^ 4 * (partialDeriv2D 4 0 u z + 2 * partialDeriv2D 2 2 u z +
          partialDeriv2D 0 4 u z))) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
    let K : ℝ := (-(c ^ 2 / (8 * Real.sqrt 3)) - α₂ * c ^ 2 / (6 * Real.sqrt 3)) *
      (11 * partialDeriv2D 6 0 u z + 15 * partialDeriv2D 4 2 u z +
        45 * partialDeriv2D 2 4 u z + 9 * partialDeriv2D 0 6 u z) / 3840
    rw [Asymptotics.isBigO_iff]
    refine ⟨|K|, ?_⟩
    have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [hball] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hK : (-(c ^ 2 / (8 * Real.sqrt 3)) - α₂ * c ^ 2 / (6 * Real.sqrt 3)) *
        (P h - 6 * u z -
          (3 / 2) * h ^ 2 * (partialDeriv2D 2 0 u z + partialDeriv2D 0 2 u z) -
          (3 / 32) * h ^ 4 * (partialDeriv2D 4 0 u z + 2 * partialDeriv2D 2 2 u z +
            partialDeriv2D 0 4 u z)) = K * h ^ 6 := by
      dsimp [P, K]; ring
    rw [hK, abs_mul, abs_pow, abs_pow]
    have hpow6 : |h| ^ 6 ≤ |h| ^ 5 := by
      calc |h| ^ 6 = |h| * |h| ^ 5 := by ring
        _ ≤ 1 * |h| ^ 5 := mul_le_mul_of_nonneg_right hh.le (pow_nonneg (abs_nonneg _) 5)
        _ = |h| ^ 5 := one_mul _
    exact mul_le_mul_of_nonneg_left hpow6 (abs_nonneg K)
  have htot := ((hdiv.mono nhdsWithin_le_nhds).add (hmass.mono nhdsWithin_le_nhds)).add htail
  refine htot.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h (hh0 : h ≠ 0)
  have hP_val : P h =
      6 * u z +
        (3 / 2) * h ^ 2 * (partialDeriv2D 2 0 u z + partialDeriv2D 0 2 u z) +
        (3 / 32) * h ^ 4 * (partialDeriv2D 4 0 u z + 2 * partialDeriv2D 2 2 u z +
          partialDeriv2D 0 4 u z) +
        (h ^ 6 / 3840) * (11 * partialDeriv2D 6 0 u z + 15 * partialDeriv2D 4 2 u z +
          45 * partialDeriv2D 2 4 u z + 9 * partialDeriv2D 0 6 u z) := rfl
  have hsum_eq : ∑ m : Fin 6, u (hexNeighbor z h m) = P h + E h := by
    dsimp [E]; ring
  rw [hexStencil2D_def, hexStencilDiscrete_def, hexTaylorLead2D_def, hsum_eq, hP_val]
  field_simp [hh0, hrt3.ne']
  ring

/-- Reduced bivariate Taylor remainder for any $C^7$ solution of the homogeneous Helmholtz equation
$-\Delta u(z) - c^2 u(z) = 0$ as $h \to 0$ ($h \neq 0$). -/
theorem hexStencil2D_sub_hexTaylorReduced2D_isBigO_of_helmholtz {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 7 u) {c : ℝ} (α₂ : ℝ) {z : ℝ × ℝ} (hhelm : helmholtzOp2D c u z = 0) :
    (fun h : ℝ ↦ hexStencil2D c h α₂ u z - hexTaylorReduced2D c h α₂ u z) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ 5) := by
  simpa [hexTaylorLead2D_eq_reduced_of_helmholtz _ _ hhelm] using
    hexStencil2D_sub_hexTaylorLead2D_isBigO hu c α₂ z

end Papers.arxiv_2011_11021
