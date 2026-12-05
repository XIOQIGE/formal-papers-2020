/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Non-uniqueness for the ab
   family of equations in periodic case", arXiv:2003.09250v1, https://arxiv.org/abs/2003.09250v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_09250.PeakonSystem
public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Well-Posedness, First Integrals, and Collision Limits for the `(q, h, w, z)` System

Establishes the smooth autonomous ODE realization on `EuclideanSpace ℝ (Fin 4)` of the periodic
`(q, h, w, z)` system Eq. (6) away from `2πℤ`, local existence, uniqueness, smooth
regularity, maximal forward existence, the exact first integrals for `z(t)`, `h(t)²`, and `w(t)²`
(including the `a = 1 / 3` exponential specialization), uniform `(h, w, z)` bounds, the
exit-through-`q` dichotomy, reconstruction of `(q₁, q₂, p₁, p₂)`, and finite-time collision
convergence as `t → T⁻` for *Non-uniqueness for the ab-family of equations in Periodic case* by
Rajan Puri (`arXiv:2003.09250v1`).

## Main declarations

* `Papers.arxiv_2003_09250.qhwzVec`, `Papers.arxiv_2003_09250.qhwzVecField`,
  `Papers.arxiv_2003_09250.contDiff_qhwzVecField`,
  `Papers.arxiv_2003_09250.locallyLipschitzOn_qhwzVecField`: smooth vector field on `ℝ⁴`.
* `Papers.arxiv_2003_09250.isQHWZSol_of_isForwardODESolIco`,
  `Papers.arxiv_2003_09250.isForwardODESolIco_of_isQHWZSol`,
  `Papers.arxiv_2003_09250.isQHWZSol_eqOn`,
  `Papers.arxiv_2003_09250.exists_maximal_isQHWZSol`: equivalence with `ODE.IsForwardODESolIco`,
  uniqueness on `[0, T)`, and maximal forward dichotomy on open `q`-slabs.
* `Papers.arxiv_2003_09250.qhwzZRatio`, `Papers.arxiv_2003_09250.qhwzAuxG`,
  `Papers.arxiv_2003_09250.qhwzG1`, `Papers.arxiv_2003_09250.qhwzG2`,
  `Papers.arxiv_2003_09250.qhwz_z_eq`, `Papers.arxiv_2003_09250.qhwz_h_sq_eq`,
  `Papers.arxiv_2003_09250.qhwz_w_sq_eq`,
  `Papers.arxiv_2003_09250.qhwz_uniform_bounds_of_mem_Icc`,
  `Papers.arxiv_2003_09250.exists_global_or_q_exit_isQHWZSol`: Proposition 2.2 first integrals,
  uniform `(h, w, z)` bounds, and exit-through-`q` dichotomy.
* `Papers.arxiv_2003_09250.qhwzP1`, `Papers.arxiv_2003_09250.qhwzP2`,
  `Papers.arxiv_2003_09250.qhwzQ1`, `Papers.arxiv_2003_09250.qhwzQ2`,
  `Papers.arxiv_2003_09250.exists_isTwoPeakonODESol_of_isQHWZSol`,
  `Papers.arxiv_2003_09250.qhwz_collision_limits`: reconstruction and collision convergence.

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`):
  * Section 2 Proposition 2.2 (lines 209–288): `contDiff_qhwzVecField`, `exists_smooth_isQHWZSol`,
    `isQHWZSol_eqOn`, `qhwzZRatio`, `qhwz_z_eq`, `qhwzG1`, `qhwzG2`, `qhwz_h_sq_eq`, `qhwz_w_sq_eq`,
    `qhwz_uniform_bounds_of_mem_Icc`, `exists_global_or_q_exit_isQHWZSol`.
  * Section 2 reconstruction and collision bound (lines 289–292, 425–433):
    `exists_isTwoPeakonODESol_of_isQHWZSol`, `qhwz_time_le_div_of_deriv_le_neg`,
    `qhwz_collision_limits`.

## Formalization notes

* In Eq. (11) (line 242), the exponent `(2 - b) / (2 * (1 - 3a))` has zero denominator when
  `a = 1 / 3`; `qhwzZRatio` supplies the exact smooth exponential formula at `a = 1 / 3`.
* In Proposition 2.2 (lines 208–211), `L_a(q)` is nonzero on all of `[0, 2π)` when `a ∈ (0, 1)`,
  whereas for `a < 0` or `a ≥ 1` it vanishes in `(0, π]`; uniform `(h, w, z)` bounds hold on every
  compact `[q_min, q_max] ⊆ [0, 2π)` on which `L_a ≠ 0`
  (see `## Formalization Notes` in `README.md`).
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open Filter Set
open scoped ContDiff Real Topology

/-! ## 1. Smooth `(q, h, w, z)` Vector Field on `EuclideanSpace ℝ (Fin 4)` -/

/-- Packing of the four scalar coordinates `(q, h, w, z)` into `EuclideanSpace ℝ (Fin 4)`. -/
def qhwzVec (q h w z : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![q, h, w, z]

theorem qhwzVec_def (q h w z : ℝ) : qhwzVec q h w z = WithLp.toLp 2 ![q, h, w, z] := (rfl)
@[simp] theorem qhwzVec_zero (q h w z : ℝ) : qhwzVec q h w z 0 = q := (rfl)
@[simp] theorem qhwzVec_one (q h w z : ℝ) : qhwzVec q h w z 1 = h := (rfl)
@[simp] theorem qhwzVec_two (q h w z : ℝ) : qhwzVec q h w z 2 = w := (rfl)
@[simp] theorem qhwzVec_three (q h w z : ℝ) : qhwzVec q h w z 3 = z := (rfl)

/-- Smooth autonomous vector field on `EuclideanSpace ℝ (Fin 4)` representing the `(q, h, w, z)`
ODE system on the fundamental period `[0, 2π)`. -/
def qhwzVecField (a b : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  qhwzVec
    (v 1 * v 2 * abKernelFactorSmooth a (v 0))
    ((2 - b) * v 2 * v 3 * Real.sinh (v 0 - Real.pi) *
      (Real.cosh Real.pi + Real.cosh (v 0 - Real.pi)))
    ((2 - b) * v 1 * v 3 * Real.sinh (v 0 - Real.pi) *
      (Real.cosh Real.pi - Real.cosh (v 0 - Real.pi)))
    (-(2 - b) * v 1 * v 2 * v 3 * Real.sinh (v 0 - Real.pi) * Real.cosh (v 0 - Real.pi))

theorem qhwzVecField_def (a b : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    qhwzVecField a b v =
      qhwzVec
        (v 1 * v 2 * abKernelFactorSmooth a (v 0))
        ((2 - b) * v 2 * v 3 * Real.sinh (v 0 - Real.pi) *
          (Real.cosh Real.pi + Real.cosh (v 0 - Real.pi)))
        ((2 - b) * v 1 * v 3 * Real.sinh (v 0 - Real.pi) *
          (Real.cosh Real.pi - Real.cosh (v 0 - Real.pi)))
        (-(2 - b) * v 1 * v 2 * v 3 * Real.sinh (v 0 - Real.pi) * Real.cosh (v 0 - Real.pi)) :=
  (rfl)

@[simp] theorem qhwzVecField_zero (a b : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    qhwzVecField a b v 0 = v 1 * v 2 * abKernelFactorSmooth a (v 0) := (rfl)
@[simp] theorem qhwzVecField_one (a b : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    qhwzVecField a b v 1 = (2 - b) * v 2 * v 3 * Real.sinh (v 0 - Real.pi) *
      (Real.cosh Real.pi + Real.cosh (v 0 - Real.pi)) := (rfl)
@[simp] theorem qhwzVecField_two (a b : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    qhwzVecField a b v 2 = (2 - b) * v 1 * v 3 * Real.sinh (v 0 - Real.pi) *
      (Real.cosh Real.pi - Real.cosh (v 0 - Real.pi)) := (rfl)
@[simp] theorem qhwzVecField_three (a b : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    qhwzVecField a b v 3 =
      -(2 - b) * v 1 * v 2 * v 3 * Real.sinh (v 0 - Real.pi) * Real.cosh (v 0 - Real.pi) := (rfl)

/-- Smoothness of `abKernelFactorSmooth a` on `ℝ`. -/
theorem contDiff_abKernelFactorSmooth (a : ℝ) : ContDiff ℝ ∞ (abKernelFactorSmooth a) := by
  rw [funext (abKernelFactorSmooth_def a)]; fun_prop

/-- Smoothness (`C^∞`) of the `(q, h, w, z)` vector field on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_qhwzVecField (a b : ℝ) : ContDiff ℝ ∞ (qhwzVecField a b) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)
  rw [show qhwzVecField a b = fun v ↦ e.symm (fun i ↦ qhwzVecField a b v i) by ext v i; rfl]
  refine e.symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hp : ∀ j : Fin 4, ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) ↦ (v j : ℝ)) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
  have hL := (contDiff_abKernelFactorSmooth a).comp h0
  fin_cases i
  · change ContDiff ℝ ∞ (fun v ↦ qhwzVecField a b v 0); simp only [qhwzVecField_zero]
    exact (h1.mul h2).mul hL
  · change ContDiff ℝ ∞ (fun v ↦ qhwzVecField a b v 1); simp only [qhwzVecField_one]; fun_prop
  · change ContDiff ℝ ∞ (fun v ↦ qhwzVecField a b v 2); simp only [qhwzVecField_two]; fun_prop
  · change ContDiff ℝ ∞ (fun v ↦ qhwzVecField a b v 3); simp only [qhwzVecField_three]; fun_prop

/-- Global local Lipschitz regularity of `qhwzVecField a b` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem locallyLipschitzOn_qhwzVecField (a b : ℝ) :
    LocallyLipschitzOn Set.univ (qhwzVecField a b) :=
  ContDiffOn.locallyLipschitzOn convex_univ
    ((contDiff_qhwzVecField a b).contDiffOn.of_le (by simp))

/-- Open slab `{v | v 0 ∈ (q_lo, q_hi)}` in `EuclideanSpace ℝ (Fin 4)` constraining `q = v 0`. -/
def qhwzSlab (q_lo q_hi : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) := {v | v 0 ∈ Set.Ioo q_lo q_hi}

theorem qhwzSlab_def (q_lo q_hi : ℝ) : qhwzSlab q_lo q_hi = {v | v 0 ∈ Set.Ioo q_lo q_hi} := (rfl)

@[simp] theorem mem_qhwzSlab_iff {q_lo q_hi : ℝ} {v : EuclideanSpace ℝ (Fin 4)} :
    v ∈ qhwzSlab q_lo q_hi ↔ v 0 ∈ Set.Ioo q_lo q_hi := Iff.rfl

theorem isOpen_qhwzSlab (q_lo q_hi : ℝ) : IsOpen (qhwzSlab q_lo q_hi) :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous

/-- Restriction of an `IsQHWZSol` trajectory from `[0, T)` to `[0, T')` for `0 < T' ≤ T`. -/
theorem IsQHWZSol.restrict {a b μ h₀ w₀ z₀ T T' : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z) (hT'0 : 0 < T') (hT'T : T' ≤ T) :
    IsQHWZSol a b μ h₀ w₀ z₀ T' q h w z := by
  rw [isQHWZSol_iff] at hsol ⊢
  obtain ⟨_, hq0, hh0, hw0, hz0, hd⟩ := hsol
  have hsub : Set.Ico 0 T' ⊆ Set.Ico 0 T := Set.Ico_subset_Ico_right hT'T
  refine ⟨hT'0, hq0, hh0, hw0, hz0, fun t ht ↦ ?_⟩
  obtain ⟨hdq, hdh, hdw, hdz⟩ := hd t (hsub ht)
  exact ⟨hdq.mono hsub, hdh.mono hsub, hdw.mono hsub, hdz.mono hsub⟩

private lemma hasDerivWithinAt_coord {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    {d : EuclideanSpace ℝ (Fin 4)} {s : Set ℝ} {t : ℝ} (i : Fin 4)
    (hx : HasDerivWithinAt x d s t) : HasDerivWithinAt (fun u ↦ x u i) (d i) s t :=
  ((ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).toContinuousLinearMap).hasFDerivAt
    |>.comp_hasDerivWithinAt t hx

private lemma hasDerivWithinAt_qhwzVec {q h w z : ℝ → ℝ} {dq dh dw dz : ℝ} {s : Set ℝ} {t : ℝ}
    (hq : HasDerivWithinAt q dq s t) (hh : HasDerivWithinAt h dh s t)
    (hw : HasDerivWithinAt w dw s t) (hz : HasDerivWithinAt z dz s t) :
    HasDerivWithinAt (fun u ↦ qhwzVec (q u) (h u) (w u) (z u))
      (qhwzVec dq dh dw dz) s t := by
  have hlin : ∀ a b c d : ℝ, qhwzVec a b c d =
      a • qhwzVec 1 0 0 0 + b • qhwzVec 0 1 0 0 +
        c • qhwzVec 0 0 1 0 + d • qhwzVec 0 0 0 1 := fun a b c d ↦ by
    ext i; fin_cases i
    · change qhwzVec a b c d 0 = (_ : EuclideanSpace ℝ (Fin 4)) 0; simp
    · change qhwzVec a b c d 1 = (_ : EuclideanSpace ℝ (Fin 4)) 1; simp
    · change qhwzVec a b c d 2 = (_ : EuclideanSpace ℝ (Fin 4)) 2; simp
    · change qhwzVec a b c d 3 = (_ : EuclideanSpace ℝ (Fin 4)) 3; simp
  have hsum := (((hq.smul_const (qhwzVec 1 0 0 0)).add (hh.smul_const (qhwzVec 0 1 0 0))).add
    (hw.smul_const (qhwzVec 0 0 1 0))).add (hz.smul_const (qhwzVec 0 0 0 1))
  exact (hsum.congr (fun u _ ↦ hlin (q u) (h u) (w u) (z u))
    (hlin (q t) (h t) (w t) (z t))).congr_deriv (hlin dq dh dw dz).symm

private lemma smooth_kernels_eq_of_mem_Ico {a q : ℝ} (hq : q ∈ Set.Ico 0 (2 * Real.pi)) :
    abKernelFactorSmooth a q = abKernelFactor a q ∧
      Real.cosh (q - Real.pi) = peakonKernel q ∧
      Real.sinh (q - Real.pi) = peakonDerivKernel q :=
  ⟨(abKernelFactor_eq_smooth hq.1 hq.2).symm,
    by rw [peakonKernel_def, periodicWrap_eq_self hq.1 hq.2],
    by rw [peakonDerivKernel_def, periodicWrap_eq_self hq.1 hq.2]⟩

/-- Any forward solution of `qhwzVecField a b` on `[0, T)` with `x t 0 ∈ [0, 2π)` yields a
solution of `IsQHWZSol`. -/
theorem isQHWZSol_of_isForwardODESolIco {a b T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 4))}
    {x₀ : EuclideanSpace ℝ (Fin 4)} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ODE.IsForwardODESolIco (qhwzVecField a b) Ω x₀ T x)
    (hq : ∀ t ∈ Set.Ico 0 T, x t 0 ∈ Set.Ico 0 (2 * Real.pi)) :
    IsQHWZSol a b (x₀ 0) (x₀ 1) (x₀ 2) (x₀ 3) T
      (fun t ↦ x t 0) (fun t ↦ x t 1) (fun t ↦ x t 2) (fun t ↦ x t 3) := by
  rw [isQHWZSol_iff]
  have h0 := hx.apply_zero
  refine ⟨hx.pos, congrArg (· 0) h0, congrArg (· 1) h0, congrArg (· 2) h0,
    congrArg (· 3) h0, fun t ht ↦ ?_⟩
  have hdt := hx.hasDerivWithinAt ht
  obtain ⟨hL, hc, hs⟩ := smooth_kernels_eq_of_mem_Ico (a := a) (hq t ht)
  exact ⟨(hasDerivWithinAt_coord 0 hdt).congr_deriv (by simp [hL]),
    (hasDerivWithinAt_coord 1 hdt).congr_deriv (by simp [hc, hs]),
    (hasDerivWithinAt_coord 2 hdt).congr_deriv (by simp [hc, hs]),
    (hasDerivWithinAt_coord 3 hdt).congr_deriv (by simp [hc, hs])⟩

/-- Any global forward solution of `qhwzVecField a b` on `[0, ∞)` with `x t 0 ∈ [0, 2π)` restricts
to `IsQHWZSol` on `[0, T)` for every `T > 0`. -/
theorem isQHWZSol_of_isGlobalForwardODESol {a b T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 4))}
    {x₀ : EuclideanSpace ℝ (Fin 4)} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ODE.IsGlobalForwardODESol (qhwzVecField a b) Ω x₀ x)
    (hq : ∀ t ∈ Set.Ici 0, x t 0 ∈ Set.Ico 0 (2 * Real.pi)) (hT : 0 < T) :
    IsQHWZSol a b (x₀ 0) (x₀ 1) (x₀ 2) (x₀ 3) T
      (fun t ↦ x t 0) (fun t ↦ x t 1) (fun t ↦ x t 2) (fun t ↦ x t 3) :=
  isQHWZSol_of_isForwardODESolIco (hx.restrict_Ico hT) fun t ht ↦ hq t ht.1

/-- Conversely, any `IsQHWZSol` trajectory with `q t ∈ [0, 2π)` and packed trajectory inside `Ω`
is a forward ODE solution of `qhwzVecField a b` on `[0, T)`. -/
theorem isForwardODESolIco_of_isQHWZSol {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi))
    (hΩ : ∀ t ∈ Set.Ico 0 T, qhwzVec (q t) (h t) (w t) (z t) ∈ Ω) :
    ODE.IsForwardODESolIco (qhwzVecField a b) Ω (qhwzVec μ h₀ w₀ z₀) T
      (fun t ↦ qhwzVec (q t) (h t) (w t) (z t)) := by
  obtain ⟨hT, hq0, hh0, hw0, hz0, hd⟩ := isQHWZSol_iff.mp hsol
  refine ⟨hT, by dsimp; rw [hq0, hh0, hw0, hz0], hΩ, fun t ht ↦ ?_⟩
  obtain ⟨hdq, hdh, hdw, hdz⟩ := hd t ht
  obtain ⟨hL, hc, hs⟩ := smooth_kernels_eq_of_mem_Ico (a := a) (hq t ht)
  refine (hasDerivWithinAt_qhwzVec hdq hdh hdw hdz).congr_deriv ?_
  ext i; fin_cases i
  · change qhwzVec _ _ _ _ 0 = qhwzVecField a b (qhwzVec (q t) (h t) (w t) (z t)) 0; simp [hL]
  · change qhwzVec _ _ _ _ 1 = qhwzVecField a b (qhwzVec (q t) (h t) (w t) (z t)) 1; simp [hc, hs]
  · change qhwzVec _ _ _ _ 2 = qhwzVecField a b (qhwzVec (q t) (h t) (w t) (z t)) 2; simp [hc, hs]
  · change qhwzVec _ _ _ _ 3 = qhwzVecField a b (qhwzVec (q t) (h t) (w t) (z t)) 3; simp [hc, hs]

/-- Uniqueness of `IsQHWZSol` on `[0, T)` whenever both trajectories remain in `[0, 2π)`. -/
theorem isQHWZSol_eqOn {a b μ h₀ w₀ z₀ T : ℝ} {q₁ h₁ w₁ z₁ q₂ h₂ w₂ z₂ : ℝ → ℝ}
    (hs₁ : IsQHWZSol a b μ h₀ w₀ z₀ T q₁ h₁ w₁ z₁)
    (hs₂ : IsQHWZSol a b μ h₀ w₀ z₀ T q₂ h₂ w₂ z₂)
    (hq₁ : ∀ t ∈ Set.Ico 0 T, q₁ t ∈ Set.Ico 0 (2 * Real.pi))
    (hq₂ : ∀ t ∈ Set.Ico 0 T, q₂ t ∈ Set.Ico 0 (2 * Real.pi)) :
    Set.EqOn q₁ q₂ (Set.Ico 0 T) ∧ Set.EqOn h₁ h₂ (Set.Ico 0 T) ∧
      Set.EqOn w₁ w₂ (Set.Ico 0 T) ∧ Set.EqOn z₁ z₂ (Set.Ico 0 T) := by
  have hf₁ := isForwardODESolIco_of_isQHWZSol (Ω := Set.univ) hs₁ hq₁ fun _ _ ↦ trivial
  have hf₂ := isForwardODESolIco_of_isQHWZSol (Ω := Set.univ) hs₂ hq₂ fun _ _ ↦ trivial
  have heq := ODE.eqOn_Ico_of_locallyLipschitzOn (locallyLipschitzOn_qhwzVecField a b) hf₁ hf₂
  exact ⟨fun t ht ↦ by simpa using congrArg (· 0) (heq ht),
    fun t ht ↦ by simpa using congrArg (· 1) (heq ht),
    fun t ht ↦ by simpa using congrArg (· 2) (heq ht),
    fun t ht ↦ by simpa using congrArg (· 3) (heq ht)⟩

/-- Smoothness (`ContDiffOn ℝ ∞`) on `[0, T)` of every forward trajectory of `qhwzVecField a b`. -/
theorem contDiffOn_of_isForwardODESolIco_qhwzVecField {a b T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ODE.IsForwardODESolIco (qhwzVecField a b) Ω x₀ T x) :
    ContDiffOn ℝ ∞ x (Set.Ico 0 T) := by
  have hud : UniqueDiffOn ℝ (Set.Ico 0 T) := uniqueDiffOn_Ico 0 T
  have hdiff : DifferentiableOn ℝ x (Set.Ico 0 T) :=
    fun t ht ↦ (hx.hasDerivWithinAt ht).differentiableWithinAt
  have hder : Set.EqOn (derivWithin x (Set.Ico 0 T)) (fun t ↦ qhwzVecField a b (x t))
      (Set.Ico 0 T) := fun t ht ↦ (hx.hasDerivWithinAt ht).derivWithin (hud t ht)
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hx.continuousOn
  | succ n ih =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by rfl,
        contDiffOn_succ_iff_derivWithin hud]
      exact ⟨hdiff, by simp,
        (((contDiff_qhwzVecField a b).of_le (by simp)).comp_contDiffOn ih).congr hder⟩

/-- Smoothness (`ContDiffOn ℝ ∞`) of all four components `(q, h, w, z)` of any `IsQHWZSol`
remaining in `[0, 2π)`. -/
theorem contDiffOn_of_isQHWZSol {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi)) :
    ContDiffOn ℝ ∞ q (Set.Ico 0 T) ∧ ContDiffOn ℝ ∞ h (Set.Ico 0 T) ∧
      ContDiffOn ℝ ∞ w (Set.Ico 0 T) ∧ ContDiffOn ℝ ∞ z (Set.Ico 0 T) := by
  have hcd := contDiffOn_of_isForwardODESolIco_qhwzVecField
    (isForwardODESolIco_of_isQHWZSol (Ω := Set.univ) hsol hq fun _ _ ↦ trivial)
  have hp : ∀ j : Fin 4,
      ContDiffOn ℝ ∞ (fun t ↦ qhwzVec (q t) (h t) (w t) (z t) j) (Set.Ico 0 T) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hcd
  exact ⟨by simpa using hp 0, by simpa using hp 1, by simpa using hp 2, by simpa using hp 3⟩

/-- Maximal forward existence dichotomy for `IsQHWZSol` on any open interval
`(q_lo, q_hi) ⊆ [0, 2π)` containing `μ` (in particular for `-1 < 0 ≤ q_lo < μ < q_hi ≤ 2π`). -/
theorem exists_maximal_isQHWZSol (a b h₀ w₀ z₀ : ℝ) {q_lo μ q_hi : ℝ}
    (hq_lo0 : 0 ≤ q_lo) (hlo : q_lo < μ) (hhi : μ < q_hi) (hq_hi2 : q_hi ≤ 2 * Real.pi) :
    (∃ q h w z : ℝ → ℝ,
      (∀ T > 0, IsQHWZSol a b μ h₀ w₀ z₀ T q h w z) ∧
      (∀ t ∈ Set.Ici 0, q t ∈ Set.Ioo q_lo q_hi) ∧
      ∀ (T : ℝ) (q' h' w' z' : ℝ → ℝ),
        IsQHWZSol a b μ h₀ w₀ z₀ T q' h' w' z' →
        (∀ t ∈ Set.Ico 0 T, q' t ∈ Set.Ico 0 (2 * Real.pi)) →
        Set.EqOn q' q (Set.Ico 0 T) ∧ Set.EqOn h' h (Set.Ico 0 T) ∧
          Set.EqOn w' w (Set.Ico 0 T) ∧ Set.EqOn z' z (Set.Ico 0 T)) ∨
    (∃ T_max > (0 : ℝ), ∃ q h w z : ℝ → ℝ,
      IsQHWZSol a b μ h₀ w₀ z₀ T_max q h w z ∧
      (∀ t ∈ Set.Ico 0 T_max, q t ∈ Set.Ioo q_lo q_hi) ∧
      (∀ q' h' w' z' : ℝ → ℝ,
        IsQHWZSol a b μ h₀ w₀ z₀ T_max q' h' w' z' →
        (∀ t ∈ Set.Ico 0 T_max, q' t ∈ Set.Ico 0 (2 * Real.pi)) →
        Set.EqOn q' q (Set.Ico 0 T_max) ∧ Set.EqOn h' h (Set.Ico 0 T_max) ∧
          Set.EqOn w' w (Set.Ico 0 T_max) ∧ Set.EqOn z' z (Set.Ico 0 T_max)) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → K ⊆ qhwzSlab q_lo q_hi →
        ∃ t₀ ∈ Set.Ico 0 T_max, ∀ t ∈ Set.Ico t₀ T_max,
          qhwzVec (q t) (h t) (w t) (z t) ∉ K) := by
  have hsub : Set.Ioo q_lo q_hi ⊆ Set.Ico 0 (2 * Real.pi) :=
    fun _ hr ↦ ⟨hq_lo0.trans hr.1.le, hr.2.trans_le hq_hi2⟩
  rcases ODE.exists_globalForwardODESol_or_compact_exit (v := qhwzVecField a b)
      (x₀ := qhwzVec μ h₀ w₀ z₀) (isOpen_qhwzSlab q_lo q_hi)
      ((locallyLipschitzOn_qhwzVecField a b).mono (Set.subset_univ _)) (by simp [hlo, hhi]) with
    ⟨x, hx, _⟩ | ⟨T_max, hT_pos, x, _, hx, _, hexit⟩
  · left
    have hsol : ∀ T > 0, IsQHWZSol a b μ h₀ w₀ z₀ T
        (fun t ↦ x t 0) (fun t ↦ x t 1) (fun t ↦ x t 2) (fun t ↦ x t 3) := fun T hT ↦ by
      simpa using isQHWZSol_of_isGlobalForwardODESol hx
        (fun t ht ↦ hsub (hx.mem_domain ht)) hT
    refine ⟨fun t ↦ x t 0, fun t ↦ x t 1, fun t ↦ x t 2, fun t ↦ x t 3, hsol,
      fun t ht ↦ hx.mem_domain ht, fun T q' h' w' z' hs' hq' ↦ ?_⟩
    exact isQHWZSol_eqOn hs' (hsol T (isQHWZSol_iff.mp hs').1) hq'
      fun t ht ↦ hsub (hx.mem_domain ht.1)
  · right
    have hsol : IsQHWZSol a b μ h₀ w₀ z₀ T_max
        (fun t ↦ x t 0) (fun t ↦ x t 1) (fun t ↦ x t 2) (fun t ↦ x t 3) := by
      simpa using isQHWZSol_of_isForwardODESolIco hx fun t ht ↦ hsub (hx.mem_domain ht)
    refine ⟨T_max, hT_pos, fun t ↦ x t 0, fun t ↦ x t 1, fun t ↦ x t 2, fun t ↦ x t 3,
      hsol, fun t ht ↦ hx.mem_domain ht,
      fun q' h' w' z' hs' hq' ↦ isQHWZSol_eqOn hs' hsol hq' fun t ht ↦ hsub (hx.mem_domain ht),
      fun K hK hKΩ ↦ ?_⟩
    obtain ⟨t₀, ht₀, hout⟩ := hexit K hK hKΩ
    refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
    rw [show qhwzVec (x t 0) (x t 1) (x t 2) (x t 3) = x t by ext i; fin_cases i <;> rfl]
    exact hout t ht

/-- Local existence and smoothness of a solution to `IsQHWZSol` on some positive interval `[0, T)`
for any initial separation `μ ∈ (0, 2π)` and initial data `(h₀, w₀, z₀)`. -/
theorem exists_smooth_isQHWZSol (a b : ℝ) {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2 * Real.pi)
    (h₀ w₀ z₀ : ℝ) :
    ∃ T > (0 : ℝ), ∃ q h w z : ℝ → ℝ,
      IsQHWZSol a b μ h₀ w₀ z₀ T q h w z ∧
      (∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ioo 0 (2 * Real.pi)) ∧
      ContDiffOn ℝ ∞ q (Set.Ico 0 T) ∧ ContDiffOn ℝ ∞ h (Set.Ico 0 T) ∧
      ContDiffOn ℝ ∞ w (Set.Ico 0 T) ∧ ContDiffOn ℝ ∞ z (Set.Ico 0 T) := by
  rcases exists_maximal_isQHWZSol a b h₀ w₀ z₀ le_rfl hμ0 hμ2 le_rfl with
    ⟨q, h, w, z, hsol, hq, _⟩ | ⟨T_max, hT, q, h, w, z, hsol, hq, _, _⟩
  · have hs1 := hsol 1 zero_lt_one
    obtain ⟨cq, ch, cw, cz⟩ := contDiffOn_of_isQHWZSol hs1
      fun t ht ↦ ⟨(hq t ht.1).1.le, (hq t ht.1).2⟩
    exact ⟨1, zero_lt_one, q, h, w, z, hs1, fun t ht ↦ hq t ht.1, cq, ch, cw, cz⟩
  · obtain ⟨cq, ch, cw, cz⟩ := contDiffOn_of_isQHWZSol hsol
      fun t ht ↦ ⟨(hq t ht).1.le, (hq t ht).2⟩
    exact ⟨T_max, hT, q, h, w, z, hsol, hq, cq, ch, cw, cz⟩

/-! ## 2. Exact First Integrals, Uniform Bounds, and Exit-Through-`q` Dichotomy -/

private lemma eq_of_hasDerivWithinAt_zero_Ico {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hd : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt f 0 (Set.Ico 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) : f t = f 0 := by
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ ↦ (0 : ℝ))
    (C := 0) hd (fun _ _ ↦ by simp) (convex_Ico 0 T) ⟨le_rfl, hT⟩ ht
  rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hle
  exact hle

/-- First-integral ratio factor relating `z(t)` to `z₀` as a function of `q(t)`:
`(L_a(q) / L_a(μ))^((2 - b) / (2(1 - 3a)))` for `a ≠ 1 / 3`, and its smooth exponential limit
`exp(-(3(2 - b) / (4 sinh² π)) (sinh²(q - π) - sinh²(μ - π)))` at `a = 1 / 3`. -/
def qhwzZRatio (a b μ q : ℝ) : ℝ :=
  if a = 1 / 3 then
    Real.exp (-(3 * (2 - b) / (4 * Real.sinh Real.pi ^ 2)) *
      (Real.sinh (q - Real.pi) ^ 2 - Real.sinh (μ - Real.pi) ^ 2))
  else
    (abKernelFactorSmooth a q / abKernelFactorSmooth a μ) ^ ((2 - b) / (2 * (1 - 3 * a)))

theorem qhwzZRatio_def (a b μ q : ℝ) :
    qhwzZRatio a b μ q =
      if a = 1 / 3 then
        Real.exp (-(3 * (2 - b) / (4 * Real.sinh Real.pi ^ 2)) *
          (Real.sinh (q - Real.pi) ^ 2 - Real.sinh (μ - Real.pi) ^ 2))
      else
        (abKernelFactorSmooth a q / abKernelFactorSmooth a μ) ^
          ((2 - b) / (2 * (1 - 3 * a))) :=
  (rfl)

theorem qhwzZRatio_one_third (b μ q : ℝ) :
    qhwzZRatio (1 / 3) b μ q =
      Real.exp (-(3 * (2 - b) / (4 * Real.sinh Real.pi ^ 2)) *
        (Real.sinh (q - Real.pi) ^ 2 - Real.sinh (μ - Real.pi) ^ 2)) := by
  rw [qhwzZRatio_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

@[simp] theorem qhwzZRatio_inv_three (b μ q : ℝ) :
    qhwzZRatio (3 : ℝ)⁻¹ b μ q =
      Real.exp (-(3 * (2 - b) / (4 * Real.sinh Real.pi ^ 2)) *
        (Real.sinh (q - Real.pi) ^ 2 - Real.sinh (μ - Real.pi) ^ 2)) := by
  simpa only [one_div] using qhwzZRatio_one_third b μ q

theorem qhwzZRatio_of_ne_one_third {a : ℝ} (ha : a ≠ 1 / 3) (b μ q : ℝ) :
    qhwzZRatio a b μ q =
      (abKernelFactorSmooth a q / abKernelFactorSmooth a μ) ^ ((2 - b) / (2 * (1 - 3 * a))) := by
  rw [qhwzZRatio_def, ite_eq_right_iff.mpr fun h ↦ (ha h).elim]

@[simp] theorem qhwzZRatio_self (a b : ℝ) {μ : ℝ} (hμ : abKernelFactorSmooth a μ ≠ 0) :
    qhwzZRatio a b μ μ = 1 := by
  rw [qhwzZRatio_def]; split_ifs
  · simp
  · rw [div_self hμ, Real.one_rpow]

theorem qhwzZRatio_pos (a b : ℝ) {μ q : ℝ}
    (hpos : 0 < abKernelFactorSmooth a q / abKernelFactorSmooth a μ) :
    0 < qhwzZRatio a b μ q := by
  rw [qhwzZRatio_def]; split_ifs
  · exact Real.exp_pos _
  · exact Real.rpow_pos_of_pos hpos _

private lemma hasDerivAt_abKernelFactorSmooth (a q : ℝ) :
    HasDerivAt (abKernelFactorSmooth a)
      ((3 * a - 1) * (2 * Real.sinh (q - Real.pi) * Real.cosh (q - Real.pi))) q := by
  rw [funext (abKernelFactorSmooth_def a)]
  have hs : HasDerivAt (fun r ↦ Real.sinh (r - Real.pi)) (Real.cosh (q - Real.pi)) q := by
    simpa using ((hasDerivAt_id q).sub_const Real.pi).sinh
  exact ((hs.pow 2).const_mul (3 * a - 1) |>.const_add _).congr_deriv (by ring)

/-- Unified derivative formula for `qhwzZRatio a b μ` across both `a ≠ 1 / 3` and `a = 1 / 3`. -/
theorem hasDerivAt_qhwzZRatio (a b : ℝ) {μ q : ℝ}
    (hpos : 0 < abKernelFactorSmooth a q / abKernelFactorSmooth a μ) :
    HasDerivAt (qhwzZRatio a b μ)
      (-(2 - b) * Real.sinh (q - Real.pi) * Real.cosh (q - Real.pi) /
        abKernelFactorSmooth a q * qhwzZRatio a b μ q) q := by
  have hq_ne : abKernelFactorSmooth a q ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hμ_ne : abKernelFactorSmooth a μ ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  by_cases ha : a = 1 / 3
  · subst ha
    rw [funext (qhwzZRatio_one_third b μ)]
    have hs : HasDerivAt (fun r ↦ Real.sinh (r - Real.pi)) (Real.cosh (q - Real.pi)) q := by
      simpa using ((hasDerivAt_id q).sub_const Real.pi).sinh
    have hsq : HasDerivAt (fun r ↦ Real.sinh (r - Real.pi) ^ 2 - Real.sinh (μ - Real.pi) ^ 2)
        (2 * Real.sinh (q - Real.pi) * Real.cosh (q - Real.pi)) q :=
      ((hs.pow 2).sub_const _).congr_deriv (by ring)
    have hexp := (hsq.const_mul (-(3 * (2 - b) / (4 * Real.sinh Real.pi ^ 2)))).exp
    have hsinh_ne : Real.sinh Real.pi ≠ 0 := (Real.sinh_pos_iff.mpr Real.pi_pos).ne'
    refine hexp.congr_deriv ?_
    dsimp only; rw [abKernelFactorSmooth_one_third]; field_simp [hsinh_ne]; ring
  · have h13a : 1 - 3 * a ≠ 0 := fun h0 ↦ ha (by linarith)
    let p : ℝ := (2 - b) / (2 * (1 - 3 * a))
    rw [show qhwzZRatio a b μ = fun r ↦ (abKernelFactorSmooth a r / abKernelFactorSmooth a μ) ^ p
      from funext (qhwzZRatio_of_ne_one_third ha b μ)]
    have hdu := (hasDerivAt_abKernelFactorSmooth a q).div_const (abKernelFactorSmooth a μ)
    have hdr := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos.ne')).comp q hdu
    refine hdr.congr_deriv ?_
    dsimp only; rw [Real.rpow_sub_one hpos.ne' p]; dsimp [p]
    field_simp [hq_ne, hμ_ne, h13a]; ring

private lemma pos_of_continuousOn_uIcc_ne_zero (g : ℝ → ℝ) {u v : ℝ}
    (hg : ContinuousOn g (Set.uIcc u v)) (hu : 0 < g u)
    (hne : ∀ s ∈ Set.uIcc u v, g s ≠ 0) : 0 < g v := by
  by_contra hle
  have hlt : g v < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne v Set.right_mem_uIcc)
  obtain ⟨s, hs, hgs⟩ := intermediate_value_uIcc hg (Set.Icc_subset_uIcc' ⟨hlt.le, hu.le⟩)
  exact hne s hs hgs

private lemma ratio_pos_on_Icc {a μ q q_min q_max : ℝ}
    (hμJ : μ ∈ Set.Icc q_min q_max) (hqJ : q ∈ Set.Icc q_min q_max)
    (hL : ∀ r ∈ Set.Icc q_min q_max, abKernelFactorSmooth a r ≠ 0) :
    0 < abKernelFactorSmooth a q / abKernelFactorSmooth a μ := by
  have hμ0 : abKernelFactorSmooth a μ ≠ 0 := hL μ hμJ
  have hsub : Set.uIcc μ q ⊆ Set.Icc q_min q_max := Set.uIcc_subset_Icc hμJ hqJ
  have hf_cont : Continuous fun r ↦ abKernelFactorSmooth a r / abKernelFactorSmooth a μ :=
    (contDiff_abKernelFactorSmooth a).continuous.div_const _
  exact pos_of_continuousOn_uIcc_ne_zero
    (fun r ↦ abKernelFactorSmooth a r / abKernelFactorSmooth a μ) hf_cont.continuousOn
    (by rw [div_self hμ0]; exact one_pos)
    (fun r hr ↦ div_ne_zero (hL r (hsub hr)) hμ0)

private lemma ratio_pos_along_trajectory {a T μ : ℝ} {q : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Set.Ico 0 T)) (hq0 : q 0 = μ)
    (hL : ∀ t ∈ Set.Ico 0 T, abKernelFactorSmooth a (q t) ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    0 < abKernelFactorSmooth a (q t) / abKernelFactorSmooth a μ := by
  have hμ0 : abKernelFactorSmooth a μ ≠ 0 := hq0 ▸ hL 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hsub : Set.uIcc 0 t ⊆ Set.Ico 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hg_cont : ContinuousOn (fun s ↦ abKernelFactorSmooth a (q s) / abKernelFactorSmooth a μ)
      (Set.uIcc 0 t) :=
    ((contDiff_abKernelFactorSmooth a).continuous.div_const _).comp_continuousOn
      (hq_cont.mono hsub)
  exact pos_of_continuousOn_uIcc_ne_zero
    (fun s ↦ abKernelFactorSmooth a (q s) / abKernelFactorSmooth a μ) hg_cont
    (by rw [hq0, div_self hμ0]; exact one_pos)
    (fun s hs ↦ div_ne_zero (hL s (hsub hs)) hμ0)

/-- Exact first integral `z(t) = z₀ * qhwzZRatio a b μ (q t)` on `[0, T)` whenever `q t ∈ [0, 2π)`
and `abKernelFactorSmooth a (q t) ≠ 0`. -/
theorem qhwz_z_eq {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi))
    (hL : ∀ t ∈ Set.Ico 0 T, abKernelFactorSmooth a (q t) ≠ 0) :
    ∀ t ∈ Set.Ico 0 T, z t = z₀ * qhwzZRatio a b μ (q t) := by
  obtain ⟨hT, hq0, _, _, hz0, hd⟩ := isQHWZSol_iff.mp hsol
  have hq_cont : ContinuousOn q (Set.Ico 0 T) := fun s hs ↦ (hd s hs).1.continuousWithinAt
  have hμ_ne : abKernelFactorSmooth a μ ≠ 0 := hq0 ▸ hL 0 ⟨le_rfl, hT⟩
  let F : ℝ → ℝ := fun s ↦ z s * (qhwzZRatio a b μ (q s))⁻¹
  have hdF : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt F 0 (Set.Ico 0 T) s := fun s hs ↦ by
    obtain ⟨hdq, _, _, hdz⟩ := hd s hs
    obtain ⟨hLs, hcs, hss⟩ := smooth_kernels_eq_of_mem_Ico (a := a) (hq s hs)
    have hpos := ratio_pos_along_trajectory hq_cont hq0 hL hs
    have hR_ne : qhwzZRatio a b μ (q s) ≠ 0 := (qhwzZRatio_pos a b hpos).ne'
    have hLs_ne : abKernelFactorSmooth a (q s) ≠ 0 := hL s hs
    have hdR_inv := ((hasDerivAt_qhwzZRatio a b hpos).comp_hasDerivWithinAt s hdq).inv hR_ne
    refine (hdz.mul hdR_inv).congr_deriv ?_
    dsimp only [Function.comp_def, Pi.inv_apply]
    rw [← hLs, ← hcs, ← hss]; field_simp [hR_ne, hLs_ne]; ring
  intro t ht
  have heq := eq_of_hasDerivWithinAt_zero_Ico hT hdF ht
  have hRt_ne : qhwzZRatio a b μ (q t) ≠ 0 :=
    (qhwzZRatio_pos a b (ratio_pos_along_trajectory hq_cont hq0 hL ht)).ne'
  dsimp [F] at heq
  rw [hz0, hq0, qhwzZRatio_self a b hμ_ne, inv_one, mul_one] at heq
  calc z t = z t * (qhwzZRatio a b μ (q t))⁻¹ * qhwzZRatio a b μ (q t) := by field_simp [hRt_ne]
    _ = z₀ * qhwzZRatio a b μ (q t) := by rw [heq]

/-- Auxiliary integrand factor `g(q)` from the first-integral reduction for `h²` and `w²`. -/
def qhwzAuxG (a b μ z₀ q : ℝ) : ℝ :=
  z₀ * qhwzZRatio a b μ q * ((2 - b) * Real.sinh (q - Real.pi) / abKernelFactorSmooth a q)

theorem qhwzAuxG_def (a b μ z₀ q : ℝ) :
    qhwzAuxG a b μ z₀ q =
      z₀ * qhwzZRatio a b μ q *
        ((2 - b) * Real.sinh (q - Real.pi) / abKernelFactorSmooth a q) := (rfl)

/-- First-integral potential `G₁(q) = ∫ r in μ..q, (cosh π + cosh(r - π)) g(r)` for `h(t)²`. -/
def qhwzG1 (a b μ z₀ q : ℝ) : ℝ :=
  ∫ r in μ..q, (Real.cosh Real.pi + Real.cosh (r - Real.pi)) * qhwzAuxG a b μ z₀ r

theorem qhwzG1_def (a b μ z₀ q : ℝ) :
    qhwzG1 a b μ z₀ q =
      ∫ r in μ..q, (Real.cosh Real.pi + Real.cosh (r - Real.pi)) * qhwzAuxG a b μ z₀ r := (rfl)

@[simp] theorem qhwzG1_self (a b μ z₀ : ℝ) : qhwzG1 a b μ z₀ μ = 0 := by
  rw [qhwzG1_def, intervalIntegral.integral_same]

/-- First-integral potential `G₂(q) = ∫ r in μ..q, (cosh π - cosh(r - π)) g(r)` for `w(t)²`. -/
def qhwzG2 (a b μ z₀ q : ℝ) : ℝ :=
  ∫ r in μ..q, (Real.cosh Real.pi - Real.cosh (r - Real.pi)) * qhwzAuxG a b μ z₀ r

theorem qhwzG2_def (a b μ z₀ q : ℝ) :
    qhwzG2 a b μ z₀ q =
      ∫ r in μ..q, (Real.cosh Real.pi - Real.cosh (r - Real.pi)) * qhwzAuxG a b μ z₀ r := (rfl)

@[simp] theorem qhwzG2_self (a b μ z₀ : ℝ) : qhwzG2 a b μ z₀ μ = 0 := by
  rw [qhwzG2_def, intervalIntegral.integral_same]

private lemma continuousAt_qhwzAuxG (a b : ℝ) {μ r : ℝ} (z₀ : ℝ)
    (hpos : 0 < abKernelFactorSmooth a r / abKernelFactorSmooth a μ) :
    ContinuousAt (qhwzAuxG a b μ z₀) r := by
  have hr_ne : abKernelFactorSmooth a r ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  rw [funext (qhwzAuxG_def a b μ z₀)]
  have hcs : ContinuousAt (fun u ↦ (2 - b) * Real.sinh (u - Real.pi)) r := by fun_prop
  exact (continuousAt_const.mul (hasDerivAt_qhwzZRatio a b hpos).continuousAt).mul
    (hcs.div (contDiff_abKernelFactorSmooth a).continuous.continuousAt hr_ne)

private lemma hasDerivAt_integral_auxG (a b μ z₀ : ℝ) (sgn : ℝ) {q : ℝ}
    (huIcc : ∀ r ∈ Set.uIcc μ q, 0 < abKernelFactorSmooth a r / abKernelFactorSmooth a μ) :
    HasDerivAt
      (fun u ↦ ∫ r in μ..u,
        (Real.cosh Real.pi + sgn * Real.cosh (r - Real.pi)) * qhwzAuxG a b μ z₀ r)
      ((Real.cosh Real.pi + sgn * Real.cosh (q - Real.pi)) * qhwzAuxG a b μ z₀ q) q := by
  let f : ℝ → ℝ := fun r ↦
    (Real.cosh Real.pi + sgn * Real.cosh (r - Real.pi)) * qhwzAuxG a b μ z₀ r
  let U : Set ℝ := {r | 0 < abKernelFactorSmooth a r / abKernelFactorSmooth a μ}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    ((contDiff_abKernelFactorSmooth a).continuous.div_const _)
  have hf_at : ∀ r ∈ U, ContinuousAt f r := fun r hr ↦ by
    have hc1 : ContinuousAt (fun u ↦ Real.cosh Real.pi + sgn * Real.cosh (u - Real.pi)) r := by
      fun_prop
    exact hc1.mul (continuousAt_qhwzAuxG a b z₀ hr)
  have hf_uIcc : ContinuousOn f (Set.uIcc μ q) :=
    fun r hr ↦ (hf_at r (huIcc r hr)).continuousWithinAt
  have hq_pos : q ∈ U := huIcc q Set.right_mem_uIcc
  exact intervalIntegral.integral_hasDerivAt_right hf_uIcc.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter hU_open hf_at q hq_pos) (hf_at q hq_pos)

private lemma uIcc_ratio_pos_along_trajectory {a T μ : ℝ} {q : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Set.Ico 0 T)) (hq0 : q 0 = μ)
    (hL : ∀ t ∈ Set.Ico 0 T, abKernelFactorSmooth a (q t) ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ∀ r ∈ Set.uIcc μ (q t), 0 < abKernelFactorSmooth a r / abKernelFactorSmooth a μ := by
  have hsub : Set.uIcc 0 t ⊆ Set.Ico 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have huIcc_sub : Set.uIcc μ (q t) ⊆ q '' Set.uIcc 0 t :=
    hq0 ▸ intermediate_value_uIcc (hq_cont.mono hsub)
  intro r hr
  obtain ⟨s, hs, rfl⟩ := huIcc_sub hr
  exact ratio_pos_along_trajectory hq_cont hq0 hL (hsub hs)

private lemma qhwz_sq_integral_eq {a b μ z₀ u₀ T sgn : ℝ} {q u v z : ℝ → ℝ}
    (hT : 0 < T) (hq0 : q 0 = μ) (hu0 : u 0 = u₀)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi))
    (hL : ∀ t ∈ Set.Ico 0 T, abKernelFactorSmooth a (q t) ≠ 0)
    (hz_eq : ∀ t ∈ Set.Ico 0 T, z t = z₀ * qhwzZRatio a b μ (q t))
    (hdq : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt q (u t * v t * abKernelFactor a (q t))
      (Set.Ico 0 T) t)
    (hdu : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt u
      ((2 - b) * v t * z t * peakonDerivKernel (q t) *
        (Real.cosh Real.pi + sgn * peakonKernel (q t))) (Set.Ico 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    u t ^ 2 = u₀ ^ 2 + 2 * ∫ r in μ..q t,
      (Real.cosh Real.pi + sgn * Real.cosh (r - Real.pi)) * qhwzAuxG a b μ z₀ r := by
  have hq_cont : ContinuousOn q (Set.Ico 0 T) := fun s hs ↦ (hdq s hs).continuousWithinAt
  let G : ℝ → ℝ := fun x ↦
    ∫ r in μ..x, (Real.cosh Real.pi + sgn * Real.cosh (r - Real.pi)) * qhwzAuxG a b μ z₀ r
  let F : ℝ → ℝ := fun s ↦ u s ^ 2 - 2 * G (q s)
  have hdF : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt F 0 (Set.Ico 0 T) s := fun s hs ↦ by
    obtain ⟨hLs, hcs, hss⟩ := smooth_kernels_eq_of_mem_Ico (a := a) (hq s hs)
    have hLs_ne : abKernelFactorSmooth a (q s) ≠ 0 := hL s hs
    have hdG := hasDerivAt_integral_auxG a b μ z₀ sgn
      (uIcc_ratio_pos_along_trajectory hq_cont hq0 hL hs)
    refine (((hdu s hs).pow 2).sub ((hdG.comp_hasDerivWithinAt s (hdq s hs)).const_mul 2)
      |>.congr_deriv ?_)
    rw [hz_eq s hs, qhwzAuxG_def, ← hLs, ← hcs, ← hss]; field_simp [hLs_ne]; ring
  have heq := eq_of_hasDerivWithinAt_zero_Ico hT hdF ht
  dsimp [F, G] at heq
  rw [hu0, hq0, intervalIntegral.integral_same, mul_zero, sub_zero] at heq
  linarith

/-- Exact first integral `h(t)² = h₀² + 2 G₁(q(t))` on `[0, T)` whenever `q t ∈ [0, 2π)` and
`abKernelFactorSmooth a (q t) ≠ 0`. -/
theorem qhwz_h_sq_eq {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi))
    (hL : ∀ t ∈ Set.Ico 0 T, abKernelFactorSmooth a (q t) ≠ 0) :
    ∀ t ∈ Set.Ico 0 T, h t ^ 2 = h₀ ^ 2 + 2 * qhwzG1 a b μ z₀ (q t) := fun t ht ↦ by
  obtain ⟨hT, hq0, hh0, _, _, hd⟩ := isQHWZSol_iff.mp hsol
  rw [qhwzG1_def]
  simpa only [one_mul] using qhwz_sq_integral_eq (sgn := 1) hT hq0 hh0 hq hL
    (qhwz_z_eq hsol hq hL) (fun s hs ↦ (hd s hs).1)
    (fun s hs ↦ by simpa only [one_mul] using (hd s hs).2.1) ht

/-- Exact first integral `w(t)² = w₀² + 2 G₂(q(t))` on `[0, T)` whenever `q t ∈ [0, 2π)` and
`abKernelFactorSmooth a (q t) ≠ 0`. -/
theorem qhwz_w_sq_eq {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi))
    (hL : ∀ t ∈ Set.Ico 0 T, abKernelFactorSmooth a (q t) ≠ 0) :
    ∀ t ∈ Set.Ico 0 T, w t ^ 2 = w₀ ^ 2 + 2 * qhwzG2 a b μ z₀ (q t) := fun t ht ↦ by
  obtain ⟨hT, hq0, _, hw0, _, hd⟩ := isQHWZSol_iff.mp hsol
  rw [qhwzG2_def]
  simpa only [neg_one_mul, ← sub_eq_add_neg] using qhwz_sq_integral_eq (sgn := -1)
    hT hq0 hw0 hq hL (qhwz_z_eq hsol hq hL) (fun s hs ↦ (hd s hs).1.congr_deriv (by ring))
    (fun s hs ↦ by simpa only [neg_one_mul, ← sub_eq_add_neg] using (hd s hs).2.2.1) ht

private lemma exists_horizon_independent_qhwz_bounds (a b μ h₀ w₀ z₀ : ℝ) {q_min q_max : ℝ}
    (hμ_mem : μ ∈ Set.Icc q_min q_max)
    (hL : ∀ r ∈ Set.Icc q_min q_max, abKernelFactorSmooth a r ≠ 0) :
    ∃ M_h ≥ (0 : ℝ), ∃ M_w ≥ (0 : ℝ), ∃ M_z ≥ (0 : ℝ),
      ∀ r ∈ Set.Icc q_min q_max,
        Real.sqrt (max 0 (h₀ ^ 2 + 2 * qhwzG1 a b μ z₀ r)) ≤ M_h ∧
        Real.sqrt (max 0 (w₀ ^ 2 + 2 * qhwzG2 a b μ z₀ r)) ≤ M_w ∧
        |z₀ * qhwzZRatio a b μ r| ≤ M_z := by
  let J := Set.Icc q_min q_max
  have hpos_J : ∀ r ∈ J, 0 < abKernelFactorSmooth a r / abKernelFactorSmooth a μ :=
    fun r hr ↦ ratio_pos_on_Icc hμ_mem hr hL
  have hcZ : ContinuousOn (fun r ↦ |z₀ * qhwzZRatio a b μ r|) J := fun r hr ↦
    (continuousAt_const.mul (hasDerivAt_qhwzZRatio a b (hpos_J r hr)).continuousAt).abs
      |>.continuousWithinAt
  have hcG (sgn : ℝ) : ContinuousOn (fun u ↦ ∫ r in μ..u,
      (Real.cosh Real.pi + sgn * Real.cosh (r - Real.pi)) * qhwzAuxG a b μ z₀ r) J :=
    fun q hq ↦ (hasDerivAt_integral_auxG a b μ z₀ sgn
      (fun r hr ↦ hpos_J r (Set.uIcc_subset_Icc hμ_mem hq hr))).continuousAt.continuousWithinAt
  have hcG1 : ContinuousOn (qhwzG1 a b μ z₀) J :=
    (hcG 1).congr fun u _ ↦ by simp [qhwzG1_def]
  have hcG2 : ContinuousOn (qhwzG2 a b μ z₀) J :=
    (hcG (-1)).congr fun u _ ↦ by simp [qhwzG2_def, sub_eq_add_neg]
  have hcSqrt {g : ℝ → ℝ} (u₀ : ℝ) (hg : ContinuousOn g J) :
      ContinuousOn (fun r ↦ Real.sqrt (max 0 (u₀ ^ 2 + 2 * g r))) J :=
    Real.continuous_sqrt.comp_continuousOn <| (continuous_const.max continuous_id).comp_continuousOn
      (continuousOn_const.add (continuousOn_const.mul hg))
  obtain ⟨rh, _, hrh⟩ := isCompact_Icc.exists_isMaxOn ⟨μ, hμ_mem⟩ (hcSqrt h₀ hcG1)
  obtain ⟨rw', _, hrw⟩ := isCompact_Icc.exists_isMaxOn ⟨μ, hμ_mem⟩ (hcSqrt w₀ hcG2)
  obtain ⟨rz, _, hrz⟩ := isCompact_Icc.exists_isMaxOn ⟨μ, hμ_mem⟩ hcZ
  exact ⟨_, Real.sqrt_nonneg _, _, Real.sqrt_nonneg _, _, abs_nonneg _,
    fun r hr ↦ ⟨hrh hr, hrw hr, hrz hr⟩⟩

/-- Uniform `(h, w, z)` bounds on `[0, T)` whenever `q(t)` remains in `[0, 2π)` and inside a
compact interval `[q_min, q_max]` on which `abKernelFactorSmooth a` has no zeros. -/
theorem qhwz_uniform_bounds_of_mem_Icc {a b μ h₀ w₀ z₀ T q_min q_max : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hq_ico : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi))
    (hq_icc : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Icc q_min q_max)
    (hL : ∀ r ∈ Set.Icc q_min q_max, abKernelFactorSmooth a r ≠ 0) :
    ∃ M_h ≥ (0 : ℝ), ∃ M_w ≥ (0 : ℝ), ∃ M_z ≥ (0 : ℝ),
      ∀ t ∈ Set.Ico 0 T, |h t| ≤ M_h ∧ |w t| ≤ M_w ∧ |z t| ≤ M_z := by
  have hsol' := isQHWZSol_iff.mp hsol
  have hμ_mem : μ ∈ Set.Icc q_min q_max := hsol'.2.1 ▸ hq_icc 0 ⟨le_rfl, hsol'.1⟩
  have hL_traj : ∀ t ∈ Set.Ico 0 T, abKernelFactorSmooth a (q t) ≠ 0 :=
    fun t ht ↦ hL (q t) (hq_icc t ht)
  obtain ⟨M_h, hMh, M_w, hMw, M_z, hMz, hbds⟩ :=
    exists_horizon_independent_qhwz_bounds a b μ h₀ w₀ z₀ hμ_mem hL
  refine ⟨M_h, hMh, M_w, hMw, M_z, hMz, fun t ht ↦ ?_⟩
  obtain ⟨hbh, hbw, hbz⟩ := hbds (q t) (hq_icc t ht)
  refine ⟨?_, ?_, (qhwz_z_eq hsol hq_ico hL_traj t ht) ▸ hbz⟩
  · rw [← Real.sqrt_sq_eq_abs, ← max_eq_right (sq_nonneg (h t)),
      qhwz_h_sq_eq hsol hq_ico hL_traj t ht]
    exact hbh
  · rw [← Real.sqrt_sq_eq_abs, ← max_eq_right (sq_nonneg (w t)),
      qhwz_w_sq_eq hsol hq_ico hL_traj t ht]
    exact hbw

/-- Strict positivity of `abKernelFactorSmooth a` across the entire period `[0, 2π]` when
`a ∈ (0, 1)`. -/
theorem abKernelFactorSmooth_pos_of_a_mem_Ioo {a q : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Icc 0 (2 * Real.pi)) : 0 < abKernelFactorSmooth a q := by
  have hsinh_le : Real.sinh (q - Real.pi) ^ 2 ≤ Real.sinh Real.pi ^ 2 := by
    rcases le_total (q - Real.pi) 0 with hle | hge
    · have h1 : -(q - Real.pi) ≤ Real.pi := by linarith [hq.1]
      rw [show q - Real.pi = -(-(q - Real.pi)) by ring, Real.sinh_neg, neg_sq]
      exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by linarith))
        (Real.sinh_le_sinh.mpr h1) 2
    · have h1 : q - Real.pi ≤ Real.pi := by linarith [hq.2]
      exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hge)
        (Real.sinh_le_sinh.mpr h1) 2
  have hdecomp : abKernelFactorSmooth a q =
      (1 - a) * (Real.sinh Real.pi ^ 2 - Real.sinh (q - Real.pi) ^ 2) +
        2 * a * Real.sinh (q - Real.pi) ^ 2 := by
    rw [abKernelFactorSmooth_def]; ring
  let m := min (1 - a) (2 * a)
  have hm_pos : 0 < m := lt_min (sub_pos.mpr ha.2) (by linarith [ha.1])
  have h1 : m * (Real.sinh Real.pi ^ 2 - Real.sinh (q - Real.pi) ^ 2) ≤
      (1 - a) * (Real.sinh Real.pi ^ 2 - Real.sinh (q - Real.pi) ^ 2) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hsinh_le)
  have h2 : m * Real.sinh (q - Real.pi) ^ 2 ≤ 2 * a * Real.sinh (q - Real.pi) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hs_pos : 0 < Real.sinh Real.pi ^ 2 := sq_pos_of_pos (Real.sinh_pos_iff.mpr Real.pi_pos)
  calc 0 < m * Real.sinh Real.pi ^ 2 := mul_pos hm_pos hs_pos
    _ = m * (Real.sinh Real.pi ^ 2 - Real.sinh (q - Real.pi) ^ 2) +
          m * Real.sinh (q - Real.pi) ^ 2 := by ring
    _ ≤ abKernelFactorSmooth a q := by rw [hdecomp]; linarith

/-- Global uniform `(h, w, z)` bounds across all of `q(t) ∈ [0, 2π)` when `a ∈ (0, 1)`. -/
theorem qhwz_uniform_bounds_of_a_mem_Ioo {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi)) :
    ∃ M_h ≥ (0 : ℝ), ∃ M_w ≥ (0 : ℝ), ∃ M_z ≥ (0 : ℝ),
      ∀ t ∈ Set.Ico 0 T, |h t| ≤ M_h ∧ |w t| ≤ M_w ∧ |z t| ≤ M_z :=
  qhwz_uniform_bounds_of_mem_Icc hsol hq
    (fun t ht ↦ ⟨(hq t ht).1, (hq t ht).2.le⟩)
    (fun _ hr ↦ (abKernelFactorSmooth_pos_of_a_mem_Ioo ha hr).ne')

/-- **Exit-through-`q` dichotomy**: if `0 < μ < q_hi ≤ 2π` and `abKernelFactorSmooth a` has no
zeros on `[0, q_hi]`, then either a unique global `IsQHWZSol` exists on `[0, ∞)` with
`q(t) ∈ (0, q_hi)`, or there is a finite maximal time `T_max > 0` carrying a unique `IsQHWZSol`
on `[0, T_max)` with `q(t) ∈ (0, q_hi)` such that `q(t)` eventually permanently exits every
compact subinterval `[q_min, q_max] ⊆ (0, q_hi)` (in particular `[δ, q_hi - δ]`). -/
theorem exists_global_or_q_exit_isQHWZSol (a b h₀ w₀ z₀ : ℝ) {μ q_hi : ℝ}
    (hμ0 : 0 < μ) (hhi : μ < q_hi) (hq_hi2 : q_hi ≤ 2 * Real.pi)
    (hL : ∀ r ∈ Set.Icc 0 q_hi, abKernelFactorSmooth a r ≠ 0) :
    (∃ q h w z : ℝ → ℝ,
      (∀ T > 0, IsQHWZSol a b μ h₀ w₀ z₀ T q h w z) ∧
      (∀ t ∈ Set.Ici 0, q t ∈ Set.Ioo 0 q_hi) ∧
      ∀ (T : ℝ) (q' h' w' z' : ℝ → ℝ),
        IsQHWZSol a b μ h₀ w₀ z₀ T q' h' w' z' →
        (∀ t ∈ Set.Ico 0 T, q' t ∈ Set.Ico 0 (2 * Real.pi)) →
        Set.EqOn q' q (Set.Ico 0 T) ∧ Set.EqOn h' h (Set.Ico 0 T) ∧
          Set.EqOn w' w (Set.Ico 0 T) ∧ Set.EqOn z' z (Set.Ico 0 T)) ∨
    (∃ T_max > (0 : ℝ), ∃ q h w z : ℝ → ℝ,
      IsQHWZSol a b μ h₀ w₀ z₀ T_max q h w z ∧
      (∀ t ∈ Set.Ico 0 T_max, q t ∈ Set.Ioo 0 q_hi) ∧
      (∀ q' h' w' z' : ℝ → ℝ,
        IsQHWZSol a b μ h₀ w₀ z₀ T_max q' h' w' z' →
        (∀ t ∈ Set.Ico 0 T_max, q' t ∈ Set.Ico 0 (2 * Real.pi)) →
        Set.EqOn q' q (Set.Ico 0 T_max) ∧ Set.EqOn h' h (Set.Ico 0 T_max) ∧
          Set.EqOn w' w (Set.Ico 0 T_max) ∧ Set.EqOn z' z (Set.Ico 0 T_max)) ∧
      ∀ q_min q_max : ℝ, Set.Icc q_min q_max ⊆ Set.Ioo 0 q_hi →
        ∃ t₀ ∈ Set.Ico 0 T_max, ∀ t ∈ Set.Ico t₀ T_max, q t ∉ Set.Icc q_min q_max) := by
  rcases exists_maximal_isQHWZSol a b h₀ w₀ z₀ le_rfl hμ0 hhi hq_hi2 with
    hglob | ⟨T_max, hT_pos, q, h, w, z, hsol, hq, huniq, hexit⟩
  · exact Or.inl hglob
  · right
    have hq_ico : ∀ t ∈ Set.Ico 0 T_max, q t ∈ Set.Ico 0 (2 * Real.pi) :=
      fun t ht ↦ ⟨(hq t ht).1.le, (hq t ht).2.trans_le hq_hi2⟩
    have hq_icc : ∀ t ∈ Set.Ico 0 T_max, q t ∈ Set.Icc 0 q_hi :=
      fun t ht ↦ ⟨(hq t ht).1.le, (hq t ht).2.le⟩
    obtain ⟨M_h, _, M_w, _, M_z, _, hbds⟩ :=
      qhwz_uniform_bounds_of_mem_Icc hsol hq_ico hq_icc hL
    refine ⟨T_max, hT_pos, q, h, w, z, hsol, hq, huniq, fun q_min q_max hsub ↦ ?_⟩
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)
    let B : Fin 4 → Set ℝ :=
      ![Set.Icc q_min q_max, Set.Icc (-M_h) M_h, Set.Icc (-M_w) M_w, Set.Icc (-M_z) M_z]
    let K : Set (EuclideanSpace ℝ (Fin 4)) := e.symm '' Set.pi Set.univ B
    have hK_comp : IsCompact K := by
      refine (isCompact_univ_pi fun i ↦ ?_).image e.symm.continuous
      fin_cases i <;> exact isCompact_Icc
    have hK_sub : K ⊆ qhwzSlab 0 q_hi := by
      rintro _ ⟨v, hv, rfl⟩
      exact hsub (hv 0 trivial)
    obtain ⟨t₀, ht₀, hout⟩ := hexit K hK_comp hK_sub
    refine ⟨t₀, ht₀, fun t ht hqt_mem ↦ hout t ht ?_⟩
    obtain ⟨hbh, hbw, hbz⟩ := hbds t ⟨ht₀.1.trans ht.1, ht.2⟩
    refine ⟨![q t, h t, w t, z t], ?_, by ext i; fin_cases i <;> rfl⟩
    intro i _
    fin_cases i
    · exact hqt_mem
    · exact abs_le.mp hbh
    · exact abs_le.mp hbw
    · exact abs_le.mp hbz

/-! ## 3. Reconstruction of `(q₁, q₂, p₁, p₂)` and Finite-Time Collision Limits -/

/-- Reconstructed first peakon amplitude `p₁(t) = (w(t) - h(t)) / 2`. -/
def qhwzP1 (h w : ℝ → ℝ) (t : ℝ) : ℝ := (w t - h t) / 2

theorem qhwzP1_def (h w : ℝ → ℝ) : qhwzP1 h w = fun t ↦ (w t - h t) / 2 := (rfl)
@[simp] theorem qhwzP1_apply (h w : ℝ → ℝ) (t : ℝ) : qhwzP1 h w t = (w t - h t) / 2 := (rfl)

/-- Reconstructed second peakon amplitude `p₂(t) = (w(t) + h(t)) / 2`. -/
def qhwzP2 (h w : ℝ → ℝ) (t : ℝ) : ℝ := (w t + h t) / 2

theorem qhwzP2_def (h w : ℝ → ℝ) : qhwzP2 h w = fun t ↦ (w t + h t) / 2 := (rfl)
@[simp] theorem qhwzP2_apply (h w : ℝ → ℝ) (t : ℝ) : qhwzP2 h w t = (w t + h t) / 2 := (rfl)

/-- Reconstructed first peakon position `q₁(t)` by integrating `twoPeakonQ1RHS` from `0` to `t`. -/
def qhwzQ1 (a q₁₀ : ℝ) (q h w : ℝ → ℝ) (t : ℝ) : ℝ :=
  q₁₀ + ∫ s in (0 : ℝ)..t, twoPeakonQ1RHS a 0 (q s) (qhwzP1 h w s) (qhwzP2 h w s)

theorem qhwzQ1_def (a q₁₀ : ℝ) (q h w : ℝ → ℝ) (t : ℝ) :
    qhwzQ1 a q₁₀ q h w t =
      q₁₀ + ∫ s in (0 : ℝ)..t, twoPeakonQ1RHS a 0 (q s) (qhwzP1 h w s) (qhwzP2 h w s) := (rfl)

@[simp] theorem qhwzQ1_zero (a q₁₀ : ℝ) (q h w : ℝ → ℝ) : qhwzQ1 a q₁₀ q h w 0 = q₁₀ := by
  rw [qhwzQ1_def, intervalIntegral.integral_same, add_zero]

/-- Reconstructed second peakon position `q₂(t)` by integrating `twoPeakonQ2RHS` from `0` to `t`. -/
def qhwzQ2 (a q₂₀ : ℝ) (q h w : ℝ → ℝ) (t : ℝ) : ℝ :=
  q₂₀ + ∫ s in (0 : ℝ)..t, twoPeakonQ2RHS a 0 (q s) (qhwzP1 h w s) (qhwzP2 h w s)

theorem qhwzQ2_def (a q₂₀ : ℝ) (q h w : ℝ → ℝ) (t : ℝ) :
    qhwzQ2 a q₂₀ q h w t =
      q₂₀ + ∫ s in (0 : ℝ)..t, twoPeakonQ2RHS a 0 (q s) (qhwzP1 h w s) (qhwzP2 h w s) := (rfl)

@[simp] theorem qhwzQ2_zero (a q₂₀ : ℝ) (q h w : ℝ → ℝ) : qhwzQ2 a q₂₀ q h w 0 = q₂₀ := by
  rw [qhwzQ2_def, intervalIntegral.integral_same, add_zero]

/-- Product conservation `(w(t) - h(t)) / 2 * ((w(t) + h(t)) / 2) = z(t)` along `IsQHWZSol`
whenever `h₀ = p₂₀ - p₁₀`, `w₀ = p₁₀ + p₂₀`, and `z₀ = p₁₀ * p₂₀`. -/
theorem qhwzP1_mul_qhwzP2 {a b μ h₀ w₀ z₀ T p₁₀ p₂₀ : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hh₀ : p₂₀ - p₁₀ = h₀) (hw₀ : p₁₀ + p₂₀ = w₀) (hz₀ : p₁₀ * p₂₀ = z₀) :
    ∀ t ∈ Set.Ico 0 T, qhwzP1 h w t * qhwzP2 h w t = z t := by
  obtain ⟨hT, _, hh0, hw0, hz0, hd⟩ := isQHWZSol_iff.mp hsol
  let F : ℝ → ℝ := fun s ↦ (w s ^ 2 - h s ^ 2) / 4 - z s
  have hdF : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt F 0 (Set.Ico 0 T) s := fun s hs ↦ by
    obtain ⟨_, hdh, hdw, hdz⟩ := hd s hs
    exact ((((hdw.pow 2).sub (hdh.pow 2)).div_const 4).sub hdz).congr_deriv (by ring)
  intro t ht
  have heq := eq_of_hasDerivWithinAt_zero_Ico hT hdF ht
  dsimp [F] at heq
  rw [hw0, hh0, hz0, ← hw₀, ← hh₀, ← hz₀] at heq
  rw [qhwzP1_apply, qhwzP2_apply]; linarith

private lemma hasDerivWithinAt_integral_Ico {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Set.Ico 0 T)) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) (Set.Ico 0 T) t := by
  let g : ℝ → ℝ := fun s ↦ if 0 ≤ s then f s else f 0
  have hg_at : ∀ s ∈ Set.Iio T, ContinuousAt g s := fun s hs ↦ by
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · have hev : g =ᶠ[𝓝 s] fun _ ↦ f 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu ↦
          ite_eq_right_iff.mpr fun h0 ↦ (not_le.mpr hu h0).elim
      exact continuousAt_const.congr_of_eventuallyEq hev
    · rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
      refine ContinuousWithinAt.union ?_ ?_
      · refine (continuousWithinAt_const (b := f 0)).congr (fun u hu ↦ ?_) (by simp [g])
        rcases hu.eq_or_lt with rfl | hlt
        · simp [g]
        · exact ite_eq_right_iff.mpr fun h0 ↦ (not_le.mpr hlt h0).elim
      · have hmem : Set.Ico 0 T ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
          inter_mem_nhdsWithin _ (Iio_mem_nhds hT)
        exact ((hf 0 ⟨le_rfl, hT⟩).mono_of_mem_nhdsWithin hmem).congr
          (fun u (hu : 0 ≤ u) ↦ ite_eq_left_iff.mpr fun h ↦ (h hu).elim) (by simp [g])
    · have hev : g =ᶠ[𝓝 s] f :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u (hu : 0 < u) ↦
          ite_eq_left_iff.mpr fun h0 ↦ (h0 hu.le).elim
      exact ((hf s ⟨hgt.le, hs⟩).continuousAt (Ico_mem_nhds hgt hs)).congr_of_eventuallyEq hev
  have hg_uIcc : ContinuousOn g (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht.1]
    exact fun s hs ↦ (hg_at s (hs.2.trans_lt ht.2)).continuousWithinAt
  have hdg := intervalIntegral.integral_hasDerivAt_right hg_uIcc.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Iio hg_at t ht.2) (hg_at t ht.2)
  have hint_eq : ∀ u ∈ Set.Ico 0 T, (∫ s in (0 : ℝ)..u, f s) = ∫ s in (0 : ℝ)..u, g s :=
    fun u hu ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hu.1] at hs
      exact (ite_eq_left_iff.mpr fun h0 ↦ (h0 hs.1).elim).symm
  have hgt : g t = f t := ite_eq_left_iff.mpr fun h0 ↦ (h0 ht.1).elim
  exact (hgt ▸ hdg.hasDerivWithinAt).congr hint_eq (hint_eq t ht)

private lemma ne_two_pi_mul_int_of_mem_Ioo {q : ℝ} (hq : q ∈ Set.Ioo 0 (2 * Real.pi)) (k : ℤ) :
    q ≠ 2 * Real.pi * k := by
  intro hk
  rcases le_or_gt k 0 with hk0 | hk0
  · linarith [hq.1, mul_nonpos_of_nonneg_of_nonpos two_pi_pos.le (Int.cast_nonpos.mpr hk0)]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    linarith [hq.2, le_mul_of_one_le_right two_pi_pos.le hk1]

private lemma continuousOn_twoPeakonQRHS_of_isQHWZSol {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi)) :
    ContinuousOn (fun s ↦ twoPeakonQ1RHS a 0 (q s) (qhwzP1 h w s) (qhwzP2 h w s)) (Set.Ico 0 T) ∧
    ContinuousOn (fun s ↦ twoPeakonQ2RHS a 0 (q s) (qhwzP1 h w s) (qhwzP2 h w s))
      (Set.Ico 0 T) := by
  obtain ⟨cq, ch, cw, _⟩ := contDiffOn_of_isQHWZSol hsol hq
  have htriple : ContinuousOn (fun s ↦ (q s, qhwzP1 h w s, qhwzP2 h w s)) (Set.Ico 0 T) :=
    cq.continuousOn.prodMk (((cw.continuousOn.sub ch.continuousOn).div_const 2).prodMk
      ((cw.continuousOn.add ch.continuousOn).div_const 2))
  have hkern : ∀ s ∈ Set.Ico 0 T,
      peakonKernel (0 - q s) = Real.cosh (q s - Real.pi) ∧
      peakonDerivKernel (0 - q s) ^ 2 = Real.sinh (q s - Real.pi) ^ 2 ∧
      peakonKernel (q s - 0) = Real.cosh (q s - Real.pi) ∧
      peakonDerivKernel (q s - 0) ^ 2 = Real.sinh (q s - Real.pi) ^ 2 := fun s hs ↦ by
    obtain ⟨_, hc, hs'⟩ := smooth_kernels_eq_of_mem_Ico (a := a) (hq s hs)
    have h1 : peakonKernel (0 - q s) = Real.cosh (q s - Real.pi) := by
      rw [zero_sub, peakonKernel_neg, ← hc]
    have h2 : peakonDerivKernel (0 - q s) ^ 2 = Real.sinh (q s - Real.pi) ^ 2 := by
      rcases (hq s hs).1.eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [zero_sub, peakonDerivKernel_neg (ne_two_pi_mul_int_of_mem_Ioo ⟨hpos, (hq s hs).2⟩),
          neg_sq, ← hs']
    exact ⟨h1, h2, by simpa using hc.symm, by rw [sub_zero, ← hs']⟩
  have hc1 : Continuous fun u : ℝ × ℝ × ℝ ↦
      u.2.1 ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) +
        2 * u.2.1 * u.2.2 * Real.cosh Real.pi * Real.cosh (u.1 - Real.pi) +
        u.2.2 ^ 2 * (1 + (1 - 3 * a) * Real.sinh (u.1 - Real.pi) ^ 2) := by fun_prop
  have hc2 : Continuous fun u : ℝ × ℝ × ℝ ↦
      u.2.2 ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) +
        2 * u.2.1 * u.2.2 * Real.cosh Real.pi * Real.cosh (u.1 - Real.pi) +
        u.2.1 ^ 2 * (1 + (1 - 3 * a) * Real.sinh (u.1 - Real.pi) ^ 2) := by fun_prop
  refine ⟨(hc1.comp_continuousOn htriple).congr fun s hs ↦ ?_,
    (hc2.comp_continuousOn htriple).congr fun s hs ↦ ?_⟩
  · obtain ⟨hk1, hk2, _, _⟩ := hkern s hs
    rw [twoPeakonQ1RHS_def, hk1, hk2]; rfl
  · obtain ⟨_, _, hk3, hk4⟩ := hkern s hs
    rw [twoPeakonQ2RHS_def, hk3, hk4]; rfl

private lemma hasDerivWithinAt_qhwzQ12 {a b μ h₀ w₀ z₀ T : ℝ} (q₁₀ q₂₀ : ℝ) {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi)) {s : ℝ} (hs : s ∈ Set.Ico 0 T) :
    HasDerivWithinAt (qhwzQ1 a q₁₀ q h w)
      (twoPeakonQ1RHS a 0 (q s) (qhwzP1 h w s) (qhwzP2 h w s)) (Set.Ico 0 T) s ∧
    HasDerivWithinAt (qhwzQ2 a q₂₀ q h w)
      (twoPeakonQ2RHS a 0 (q s) (qhwzP1 h w s) (qhwzP2 h w s)) (Set.Ico 0 T) s := by
  obtain ⟨hc1, hc2⟩ := continuousOn_twoPeakonQRHS_of_isQHWZSol hsol hq
  have hT := (isQHWZSol_iff.mp hsol).1
  refine ⟨?_, ?_⟩
  · rw [funext (qhwzQ1_def a q₁₀ q h w)]
    exact (hasDerivWithinAt_integral_Ico hT hc1 hs).const_add q₁₀
  · rw [funext (qhwzQ2_def a q₂₀ q h w)]
    exact (hasDerivWithinAt_integral_Ico hT hc2 hs).const_add q₂₀

/-- Separation recovery `qhwzQ2(t) - qhwzQ1(t) = q(t)` on `[0, T)` along `IsQHWZSol`. -/
theorem qhwzQ2_sub_qhwzQ1 {a b μ h₀ w₀ z₀ T q₁₀ q₂₀ : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z) (hμ : q₂₀ - q₁₀ = μ)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi)) :
    ∀ t ∈ Set.Ico 0 T, qhwzQ2 a q₂₀ q h w t - qhwzQ1 a q₁₀ q h w t = q t := by
  obtain ⟨hT, hq0, _, _, _, hd⟩ := isQHWZSol_iff.mp hsol
  let F : ℝ → ℝ := fun s ↦ qhwzQ2 a q₂₀ q h w s - qhwzQ1 a q₁₀ q h w s - q s
  have hdF : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt F 0 (Set.Ico 0 T) s := fun s hs ↦ by
    obtain ⟨hd1, hd2⟩ := hasDerivWithinAt_qhwzQ12 q₁₀ q₂₀ hsol hq hs
    refine ((hd2.sub hd1).sub (hd s hs).1).congr_deriv ?_
    rw [twoPeakon_q_deriv, sub_zero, qhwzP1_apply, qhwzP2_apply]; ring
  intro t ht
  have heq := eq_of_hasDerivWithinAt_zero_Ico hT hdF ht
  dsimp [F] at heq
  rw [qhwzQ2_zero, qhwzQ1_zero, hμ, hq0, sub_self] at heq; linarith

private lemma hasDerivWithinAt_reconstructed_Ico {a b μ h₀ w₀ z₀ T q₁₀ q₂₀ p₁₀ p₂₀ : ℝ}
    {q h w z : ℝ → ℝ} (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hμ : q₂₀ - q₁₀ = μ) (hh₀ : p₂₀ - p₁₀ = h₀) (hw₀ : p₁₀ + p₂₀ = w₀)
    (hz₀ : p₁₀ * p₂₀ = z₀) (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ioo 0 (2 * Real.pi)) :
    let q₁ := qhwzQ1 a q₁₀ q h w
    let q₂ := qhwzQ2 a q₂₀ q h w
    let p₁ := qhwzP1 h w
    let p₂ := qhwzP2 h w
    ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt q₁ (twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) (Set.Ico 0 T) t ∧
      HasDerivWithinAt q₂ (twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) (Set.Ico 0 T) t ∧
      HasDerivWithinAt p₁ (twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) (Set.Ico 0 T) t ∧
      HasDerivWithinAt p₂ (twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) (Set.Ico 0 T) t := by
  have hq_ico : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi) :=
    fun t ht ↦ ⟨(hq t ht).1.le, (hq t ht).2⟩
  have hq_diff := qhwzQ2_sub_qhwzQ1 hsol hμ hq_ico
  have hp_mul := qhwzP1_mul_qhwzP2 hsol hh₀ hw₀ hz₀
  obtain ⟨_, _, _, _, _, hd⟩ := isQHWZSol_iff.mp hsol
  dsimp only
  intro t ht
  obtain ⟨_, hdh, hdw, _⟩ := hd t ht
  obtain ⟨hd1, hd2⟩ := hasDerivWithinAt_qhwzQ12 q₁₀ q₂₀ hsol hq_ico ht
  have hsub_eq : qhwzQ2 a q₂₀ q h w t - qhwzQ1 a q₁₀ q h w t = q t := hq_diff t ht
  have hsub_neg : qhwzQ1 a q₁₀ q h w t - qhwzQ2 a q₂₀ q h w t = 0 - q t := by linarith
  have hne : ∀ k : ℤ, qhwzQ2 a q₂₀ q h w t - qhwzQ1 a q₁₀ q h w t ≠ 2 * Real.pi * k := by
    rw [hsub_eq]; exact ne_two_pi_mul_int_of_mem_Ioo (hq t ht)
  have hdh_id := twoPeakon_h_deriv b hne (qhwzP1 h w t) (qhwzP2 h w t)
  have hdw_id := twoPeakon_w_deriv b hne (qhwzP1 h w t) (qhwzP2 h w t)
  have hp_sum : qhwzP1 h w t + qhwzP2 h w t = w t := by rw [qhwzP1_apply, qhwzP2_apply]; ring
  have hp_diff : qhwzP2 h w t - qhwzP1 h w t = h t := by rw [qhwzP1_apply, qhwzP2_apply]; ring
  rw [hp_sum, hp_mul t ht, hsub_eq] at hdh_id
  rw [hp_diff, hp_mul t ht, hsub_eq] at hdw_id
  exact ⟨hd1.congr_deriv (by rw [twoPeakonQ1RHS_def, twoPeakonQ1RHS_def, hsub_neg]),
    hd2.congr_deriv (by rw [twoPeakonQ2RHS_def, twoPeakonQ2RHS_def, hsub_eq, sub_zero]),
    ((hdw.sub hdh).div_const 2).congr_deriv (by linarith),
    ((hdw.add hdh).div_const 2).congr_deriv (by linarith)⟩

/-- On the open horizon `(0, T)`, the reconstructed functions `(qhwzQ1, qhwzQ2, qhwzP1, qhwzP2)`
directly satisfy `IsTwoPeakonODESol`. -/
theorem isTwoPeakonODESol_Ioo_of_isQHWZSol {a b μ h₀ w₀ z₀ T q₁₀ q₂₀ p₁₀ p₂₀ : ℝ}
    {q h w z : ℝ → ℝ} (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hμ : q₂₀ - q₁₀ = μ) (hh₀ : p₂₀ - p₁₀ = h₀) (hw₀ : p₁₀ + p₂₀ = w₀)
    (hz₀ : p₁₀ * p₂₀ = z₀) (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ioo 0 (2 * Real.pi)) :
    IsTwoPeakonODESol a b (Set.Ioo 0 T)
      (qhwzQ1 a q₁₀ q h w) (qhwzQ2 a q₂₀ q h w) (qhwzP1 h w) (qhwzP2 h w) := by
  have hd := hasDerivWithinAt_reconstructed_Ico hsol hμ hh₀ hw₀ hz₀ hq
  rw [isTwoPeakonODESol_iff]
  intro t ht
  have hmem : Set.Ico 0 T ∈ 𝓝 t := Ico_mem_nhds ht.1 ht.2
  obtain ⟨h1, h2, h3, h4⟩ := hd t ⟨ht.1.le, ht.2⟩
  exact ⟨h1.hasDerivAt hmem, h2.hasDerivAt hmem, h3.hasDerivAt hmem, h4.hasDerivAt hmem⟩

private def extendC1Left (f : ℝ → ℝ) (d₀ : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then f t else f 0 + d₀ * t

private lemma extendC1Left_of_nonneg (f : ℝ → ℝ) (d₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    extendC1Left f d₀ t = f t :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

private lemma hasDerivAt_extendC1Left {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) {f' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt f (f' t) (Set.Ico 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivAt (extendC1Left f (f' 0)) (f' t) t := by
  rcases ht.1.eq_or_lt with rfl | hpos
  · rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · have hlin : HasDerivWithinAt (fun u : ℝ ↦ f 0 + f' 0 * u) (f' 0) (Set.Iic 0) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (f' 0)).const_add (f 0)).hasDerivWithinAt
      refine hlin.congr (fun u (hu : u ≤ 0) ↦ ?_) (by simp [extendC1Left])
      rcases hu.eq_or_lt with rfl | hlt
      · simp [extendC1Left]
      · exact ite_eq_right_iff.mpr fun h0 ↦ (not_le.mpr hlt h0).elim
    · have hmem : Set.Ico 0 T ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
        inter_mem_nhdsWithin _ (Iio_mem_nhds hT)
      exact ((hd 0 ⟨le_rfl, hT⟩).mono_of_mem_nhdsWithin hmem).congr
        (fun u (hu : 0 ≤ u) ↦ extendC1Left_of_nonneg f (f' 0) hu)
        (extendC1Left_of_nonneg f (f' 0) le_rfl)
  · have hev : extendC1Left f (f' 0) =ᶠ[𝓝 t] f :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun u (hu : 0 < u) ↦
        extendC1Left_of_nonneg f (f' 0) hu.le
    exact ((hd t ht).hasDerivAt (Ico_mem_nhds hpos ht.2)).congr_of_eventuallyEq hev

/-- Full reconstruction of a `4 × 4` two-peakon ODE solution `(q₁, q₂, p₁, p₂)` on `[0, T)`
from `IsQHWZSol` when `q(t) ∈ (0, 2π)` on `[0, T)`. -/
theorem exists_isTwoPeakonODESol_of_isQHWZSol {a b μ h₀ w₀ z₀ T q₁₀ q₂₀ p₁₀ p₂₀ : ℝ}
    {q h w z : ℝ → ℝ} (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hμ : q₂₀ - q₁₀ = μ) (hh₀ : p₂₀ - p₁₀ = h₀) (hw₀ : p₁₀ + p₂₀ = w₀)
    (hz₀ : p₁₀ * p₂₀ = z₀) (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ioo 0 (2 * Real.pi)) :
    ∃ q₁ q₂ p₁ p₂ : ℝ → ℝ,
      IsTwoPeakonODESol a b (Set.Ico 0 T) q₁ q₂ p₁ p₂ ∧
      q₁ 0 = q₁₀ ∧ q₂ 0 = q₂₀ ∧ p₁ 0 = p₁₀ ∧ p₂ 0 = p₂₀ ∧
      ∀ t ∈ Set.Ico 0 T,
        p₁ t = (w t - h t) / 2 ∧
        p₂ t = (w t + h t) / 2 ∧
        q₁ t = q₁₀ + ∫ s in (0 : ℝ)..t, twoPeakonQ1RHS a (q₁ s) (q₂ s) (p₁ s) (p₂ s) ∧
        q₂ t = q₂₀ + ∫ s in (0 : ℝ)..t, twoPeakonQ2RHS a (q₁ s) (q₂ s) (p₁ s) (p₂ s) ∧
        q₂ t - q₁ t = q t ∧
        p₁ t * p₂ t = z t := by
  have hsol' := isQHWZSol_iff.mp hsol
  have hT : 0 < T := hsol'.1
  have hq_ico : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi) :=
    fun t ht ↦ ⟨(hq t ht).1.le, (hq t ht).2⟩
  have hd := hasDerivWithinAt_reconstructed_Ico hsol hμ hh₀ hw₀ hz₀ hq
  have hq_diff := qhwzQ2_sub_qhwzQ1 hsol hμ hq_ico
  have hp_mul := qhwzP1_mul_qhwzP2 hsol hh₀ hw₀ hz₀
  let q₁₀' := qhwzQ1 a q₁₀ q h w; let q₂₀' := qhwzQ2 a q₂₀ q h w
  let p₁₀' := qhwzP1 h w; let p₂₀' := qhwzP2 h w
  let q₁ := extendC1Left q₁₀' (twoPeakonQ1RHS a (q₁₀' 0) (q₂₀' 0) (p₁₀' 0) (p₂₀' 0))
  let q₂ := extendC1Left q₂₀' (twoPeakonQ2RHS a (q₁₀' 0) (q₂₀' 0) (p₁₀' 0) (p₂₀' 0))
  let p₁ := extendC1Left p₁₀' (twoPeakonP1RHS b (q₁₀' 0) (q₂₀' 0) (p₁₀' 0) (p₂₀' 0))
  let p₂ := extendC1Left p₂₀' (twoPeakonP2RHS b (q₁₀' 0) (q₂₀' 0) (p₁₀' 0) (p₂₀' 0))
  have heq : ∀ s ∈ Set.Ico 0 T,
      q₁ s = q₁₀' s ∧ q₂ s = q₂₀' s ∧ p₁ s = p₁₀' s ∧ p₂ s = p₂₀' s :=
    fun s hs ↦ ⟨extendC1Left_of_nonneg _ _ hs.1, extendC1Left_of_nonneg _ _ hs.1,
      extendC1Left_of_nonneg _ _ hs.1, extendC1Left_of_nonneg _ _ hs.1⟩
  refine ⟨q₁, q₂, p₁, p₂, ?_, ?_, ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [isTwoPeakonODESol_iff]
    intro t ht
    obtain ⟨hq1t, hq2t, hp1t, hp2t⟩ := heq t ht
    exact ⟨(hasDerivAt_extendC1Left hT (fun s hs ↦ (hd s hs).1) ht).congr_deriv
        (by rw [hq1t, hq2t, hp1t, hp2t]),
      (hasDerivAt_extendC1Left hT (fun s hs ↦ (hd s hs).2.1) ht).congr_deriv
        (by rw [hq1t, hq2t, hp1t, hp2t]),
      (hasDerivAt_extendC1Left hT (fun s hs ↦ (hd s hs).2.2.1) ht).congr_deriv
        (by rw [hq1t, hq2t, hp1t, hp2t]),
      (hasDerivAt_extendC1Left hT (fun s hs ↦ (hd s hs).2.2.2) ht).congr_deriv
        (by rw [hq1t, hq2t, hp1t, hp2t])⟩
  · rw [(heq 0 ⟨le_rfl, hT⟩).1]; exact qhwzQ1_zero a q₁₀ q h w
  · rw [(heq 0 ⟨le_rfl, hT⟩).2.1]; exact qhwzQ2_zero a q₂₀ q h w
  · rw [(heq 0 ⟨le_rfl, hT⟩).2.2.1]; dsimp [p₁₀']; rw [qhwzP1_apply, hsol'.2.2.2.1, hsol'.2.2.1]
    linarith
  · rw [(heq 0 ⟨le_rfl, hT⟩).2.2.2]; dsimp [p₂₀']; rw [qhwzP2_apply, hsol'.2.2.2.1, hsol'.2.2.1]
    linarith
  · obtain ⟨hq1t, hq2t, hp1t, hp2t⟩ := heq t ht
    refine ⟨by rw [hp1t]; rfl, by rw [hp2t]; rfl, ?_, ?_,
      by rw [hq1t, hq2t]; exact hq_diff t ht, by rw [hp1t, hp2t]; exact hp_mul t ht⟩
    · rw [hq1t]; dsimp [q₁₀']; rw [qhwzQ1_def]
      refine congrArg (q₁₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [Set.uIcc_of_le ht.1] at hs
      have hs' : s ∈ Set.Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
      obtain ⟨hq1s, hq2s, hp1s, hp2s⟩ := heq s hs'
      have hsub_s : q₁ s - q₂ s = 0 - q s := by rw [hq1s, hq2s, ← hq_diff s hs']; ring
      rw [twoPeakonQ1RHS_def, twoPeakonQ1RHS_def, hp1s, hp2s, hsub_s]
    · rw [hq2t]; dsimp [q₂₀']; rw [qhwzQ2_def]
      refine congrArg (q₂₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [Set.uIcc_of_le ht.1] at hs
      have hs' : s ∈ Set.Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
      obtain ⟨hq1s, hq2s, hp1s, hp2s⟩ := heq s hs'
      have hsub_s : q₂ s - q₁ s = q s - 0 := by rw [hq1s, hq2s, hq_diff s hs', sub_zero]
      rw [twoPeakonQ2RHS_def, twoPeakonQ2RHS_def, hp1s, hp2s, hsub_s]

private lemma antitoneOn_of_hasDerivWithinAt_le_zero_Ico {f f' : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt f (f' t) (Set.Ico 0 T) t)
    (hle : ∀ t ∈ Set.Ico 0 T, f' t ≤ 0) :
    AntitoneOn f (Set.Ico 0 T) := by
  intro s hs t ht hst
  have hsub : Set.Icc s t ⊆ Set.Ico 0 T := fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.trans_lt ht.2⟩
  have hcont : ContinuousOn f (Set.Icc s t) :=
    fun u hu ↦ (hd u (hsub hu)).continuousWithinAt.mono hsub
  have hint : ∀ u ∈ interior (Set.Icc s t),
      HasDerivWithinAt f (f' u) (interior (Set.Icc s t)) u := by
    rw [interior_Icc]
    exact fun u hu ↦ (hd u (hsub (Set.Ioo_subset_Icc_self hu))).mono
      (Set.Ioo_subset_Icc_self.trans hsub)
  have hneg : ∀ u ∈ interior (Set.Icc s t), f' u ≤ 0 := by
    rw [interior_Icc]
    exact fun u hu ↦ hle u (hsub (Set.Ioo_subset_Icc_self hu))
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) hcont hint hneg
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst

/-- Upper bound `q(t) ≤ μ - ε t` and finite collision-horizon bound `T ≤ μ / ε` whenever `q > 0`
and `q' ≤ -ε < 0` on `[0, T)`. -/
theorem qhwz_time_le_div_of_deriv_le_neg {q q' : ℝ → ℝ} {T μ ε : ℝ}
    (hT : 0 < T) (hq0 : q 0 = μ) (hε : 0 < ε)
    (hq_pos : ∀ t ∈ Set.Ico 0 T, 0 < q t)
    (hd : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt q (q' t) (Set.Ico 0 T) t)
    (hle : ∀ t ∈ Set.Ico 0 T, q' t ≤ -ε) :
    (∀ t ∈ Set.Ico 0 T, q t ≤ μ - ε * t) ∧ T ≤ μ / ε := by
  let φ : ℝ → ℝ := fun s ↦ q s + ε * s
  have hdφ : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt φ (q' s + ε) (Set.Ico 0 T) s := fun s hs ↦ by
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ ε * u) ε (Set.Ico 0 T) s := by
      simpa using ((hasDerivAt_id s).const_mul ε).hasDerivWithinAt
    exact (hd s hs).add hlin
  have hanti := antitoneOn_of_hasDerivWithinAt_le_zero_Ico hdφ fun s hs ↦ by linarith [hle s hs]
  have hbound : ∀ t ∈ Set.Ico 0 T, q t ≤ μ - ε * t := fun t ht ↦ by
    have h1 := hanti ⟨le_rfl, hT⟩ ht ht.1
    dsimp [φ] at h1; linarith
  refine ⟨hbound, ?_⟩
  by_contra hgt
  have hlt : μ / ε < T := not_le.mp hgt
  have hμ_pos : 0 < μ := hq0 ▸ hq_pos 0 ⟨le_rfl, hT⟩
  have hmem : μ / ε ∈ Set.Ico 0 T := ⟨(div_pos hμ_pos hε).le, hlt⟩
  have hpos_at := hq_pos (μ / ε) hmem
  have hle_at := hbound (μ / ε) hmem
  rw [mul_div_cancel₀ μ hε.ne', sub_self] at hle_at
  linarith

private lemma exists_tendsto_nhdsLT_of_hasDerivWithinAt_bdd {f f' : ℝ → ℝ} {T L : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L)
    (hd : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt f (f' t) (Set.Ico 0 T) t)
    (hbdd : ∀ t ∈ Set.Ico 0 T, |f' t| ≤ L) :
    ∃ c : ℝ, Tendsto f (𝓝[<] T) (𝓝 c) := by
  have hlip : ∀ s ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico 0 T, dist (f t) (f s) ≤ L * dist t s :=
    fun s hs t ht ↦ by
      simpa only [Real.dist_eq, Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
          (fun u hu ↦ by simpa only [Real.norm_eq_abs] using hbdd u hu)
          (convex_Ico 0 T) hs ht
  have hcauchy : Cauchy (Filter.map f (𝓝[<] T)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    have hL1 : 0 < 2 * (L + 1) := by linarith
    let δ : ℝ := min T (ε / (2 * (L + 1)))
    have hδ_pos : 0 < δ := lt_min hT (div_pos hε hL1)
    let S : Set ℝ := Set.Ioo (T - δ) T
    have hS_nhds : S ∈ 𝓝[<] T := Ioo_mem_nhdsLT (by linarith)
    have hS_sub : S ⊆ Set.Ico 0 T :=
      fun u hu ↦ ⟨by linarith [hu.1, min_le_left T (ε / (2 * (L + 1)))], hu.2⟩
    refine ⟨f '' S, Filter.image_mem_map hS_nhds, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hst : dist t s < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hs.1, hs.2, ht.1, ht.2], by linarith [hs.1, hs.2, ht.1, ht.2]⟩
    have hδ_le : δ ≤ ε / (2 * (L + 1)) := min_le_right _ _
    calc dist (f s) (f t) = dist (f t) (f s) := dist_comm _ _
      _ ≤ L * dist t s := hlip s (hS_sub hs) t (hS_sub ht)
      _ ≤ (L + 1) * (ε / (2 * (L + 1))) := by nlinarith [dist_nonneg (x := t) (y := s)]
      _ = ε / 2 := by field_simp [show L + 1 ≠ 0 by linarith]
      _ < ε := half_lt_self hε
  exact CompleteSpace.complete hcauchy

/-- Existence of finite left limits as `t → T⁻` for `(q, h, w, z)` and the reconstructed
`(q₁, q₂, p₁, p₂)` on any finite horizon `T > 0` where `q(t) ∈ (0, 2π) ∩ [q_min, q_max]` and
`abKernelFactorSmooth a` has no zeros on `[q_min, q_max]`. -/
theorem qhwz_exists_left_limits {a b μ h₀ w₀ z₀ T q_min q_max q₁₀ q₂₀ p₁₀ p₂₀ : ℝ}
    {q h w z q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hμ : q₂₀ - q₁₀ = μ) (hh₀ : p₂₀ - p₁₀ = h₀) (hw₀ : p₁₀ + p₂₀ = w₀)
    (hz₀ : p₁₀ * p₂₀ = z₀)
    (hq : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ioo 0 (2 * Real.pi))
    (hq_icc : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Icc q_min q_max)
    (hL : ∀ r ∈ Set.Icc q_min q_max, abKernelFactorSmooth a r ≠ 0)
    (hq₁_eq : Set.EqOn q₁ (qhwzQ1 a q₁₀ q h w) (Set.Ico 0 T))
    (hq₂_eq : Set.EqOn q₂ (qhwzQ2 a q₂₀ q h w) (Set.Ico 0 T))
    (hp₁_eq : Set.EqOn p₁ (qhwzP1 h w) (Set.Ico 0 T))
    (hp₂_eq : Set.EqOn p₂ (qhwzP2 h w) (Set.Ico 0 T)) :
    ∃ q_lim h_star w_star z_star q₁_star q₂_star p₁_star p₂_star : ℝ,
      Tendsto q (𝓝[<] T) (𝓝 q_lim) ∧
      Tendsto h (𝓝[<] T) (𝓝 h_star) ∧
      Tendsto w (𝓝[<] T) (𝓝 w_star) ∧
      Tendsto z (𝓝[<] T) (𝓝 z_star) ∧
      Tendsto q₁ (𝓝[<] T) (𝓝 q₁_star) ∧
      Tendsto q₂ (𝓝[<] T) (𝓝 q₂_star) ∧
      Tendsto p₁ (𝓝[<] T) (𝓝 p₁_star) ∧
      Tendsto p₂ (𝓝[<] T) (𝓝 p₂_star) ∧
      q₂_star - q₁_star = q_lim ∧
      p₁_star = (w_star - h_star) / 2 ∧
      p₂_star = (w_star + h_star) / 2 ∧
      p₁_star * p₂_star = z_star := by
  have hq_ico : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ico 0 (2 * Real.pi) :=
    fun t ht ↦ ⟨(hq t ht).1.le, (hq t ht).2⟩
  obtain ⟨M_h, hMh, M_w, hMw, M_z, hMz, hbds⟩ :=
    qhwz_uniform_bounds_of_mem_Icc hsol hq_ico hq_icc hL
  have hd_rec := hasDerivWithinAt_reconstructed_Ico hsol hμ hh₀ hw₀ hz₀ hq
  have hq_diff := qhwzQ2_sub_qhwzQ1 hsol hμ hq_ico
  have hp_mul := qhwzP1_mul_qhwzP2 hsol hh₀ hw₀ hz₀
  obtain ⟨hT, _, _, _, _, hd⟩ := isQHWZSol_iff.mp hsol
  let B : Fin 4 → Set ℝ :=
    ![Set.Icc 0 (2 * Real.pi), Set.Icc (-M_h) M_h, Set.Icc (-M_w) M_w, Set.Icc (-M_z) M_z]
  let K : Set (Fin 4 → ℝ) := Set.pi Set.univ B
  have hK_comp : IsCompact K := isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  have hvK : ∀ t ∈ Set.Ico 0 T, ![q t, h t, w t, z t] ∈ K := fun t ht i _ ↦ by
    obtain ⟨hbh, hbw, hbz⟩ := hbds t ht
    fin_cases i
    · exact ⟨(hq_ico t ht).1, (hq_ico t ht).2.le⟩
    · exact abs_le.mp hbh
    · exact abs_le.mp hbw
    · exact abs_le.mp hbz
  have hK_ne : K.Nonempty := ⟨![q 0, h 0, w 0, z 0], hvK 0 ⟨le_rfl, hT⟩⟩
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)
  have hcoord_bdd : ∀ i : Fin 4, ∃ L ≥ (0 : ℝ), ∀ t ∈ Set.Ico 0 T,
      |qhwzVecField a b (qhwzVec (q t) (h t) (w t) (z t)) i| ≤ L := fun i ↦ by
    let gi : (Fin 4 → ℝ) → ℝ := fun u ↦ |qhwzVecField a b (e.symm u) i|
    have hgi : Continuous gi :=
      (((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap).continuous.comp
        ((contDiff_qhwzVecField a b).continuous.comp e.symm.continuous)).abs
    obtain ⟨u₀, _, hu₀⟩ := hK_comp.exists_isMaxOn hK_ne hgi.continuousOn
    refine ⟨gi u₀, abs_nonneg _, fun t ht ↦ ?_⟩
    have heq_v : qhwzVec (q t) (h t) (w t) (z t) = e.symm ![q t, h t, w t, z t] := by
      ext j; fin_cases j <;> rfl
    rw [heq_v]
    exact hu₀ (hvK t ht)
  obtain ⟨L0, hL0, hb0⟩ := hcoord_bdd 0
  obtain ⟨L1, hL1, hb1⟩ := hcoord_bdd 1
  obtain ⟨L2, hL2, hb2⟩ := hcoord_bdd 2
  obtain ⟨q_lim, hq_lim⟩ := exists_tendsto_nhdsLT_of_hasDerivWithinAt_bdd hT hL0
    (fun t ht ↦ (hd t ht).1) fun t ht ↦ by
      obtain ⟨hLs, _, _⟩ := smooth_kernels_eq_of_mem_Ico (a := a) (hq_ico t ht)
      simpa [hLs] using hb0 t ht
  obtain ⟨h_star, hh_lim⟩ := exists_tendsto_nhdsLT_of_hasDerivWithinAt_bdd hT hL1
    (fun t ht ↦ (hd t ht).2.1) fun t ht ↦ by
      obtain ⟨_, hcs, hss⟩ := smooth_kernels_eq_of_mem_Ico (a := a) (hq_ico t ht)
      simpa [hcs, hss] using hb1 t ht
  obtain ⟨w_star, hw_lim⟩ := exists_tendsto_nhdsLT_of_hasDerivWithinAt_bdd hT hL2
    (fun t ht ↦ (hd t ht).2.2.1) fun t ht ↦ by
      obtain ⟨_, hcs, hss⟩ := smooth_kernels_eq_of_mem_Ico (a := a) (hq_ico t ht)
      simpa [hcs, hss] using hb2 t ht
  let gQ1 : (Fin 4 → ℝ) → ℝ := fun u ↦
    |((u 2 - u 1) / 2) ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) +
      2 * ((u 2 - u 1) / 2) * ((u 2 + u 1) / 2) * Real.cosh Real.pi * Real.cosh (u 0 - Real.pi) +
      ((u 2 + u 1) / 2) ^ 2 * (1 + (1 - 3 * a) * Real.sinh (u 0 - Real.pi) ^ 2)|
  have hgQ1 : Continuous gQ1 := by dsimp [gQ1]; fun_prop
  obtain ⟨uQ, _, huQ⟩ := hK_comp.exists_isMaxOn hK_ne hgQ1.continuousOn
  obtain ⟨q₁_star, hq₁_lim'⟩ := exists_tendsto_nhdsLT_of_hasDerivWithinAt_bdd hT (abs_nonneg _)
    (fun t ht ↦ (hd_rec t ht).1) fun t ht ↦ by
      obtain ⟨_, hcs, hss⟩ := smooth_kernels_eq_of_mem_Ico (a := a) (hq_ico t ht)
      have hsub_t : qhwzQ1 a q₁₀ q h w t - qhwzQ2 a q₂₀ q h w t = -(q t) := by
        linarith [hq_diff t ht]
      have h1 : peakonKernel (qhwzQ1 a q₁₀ q h w t - qhwzQ2 a q₂₀ q h w t) =
          Real.cosh (q t - Real.pi) := by rw [hsub_t, peakonKernel_neg, ← hcs]
      have h2 : peakonDerivKernel (qhwzQ1 a q₁₀ q h w t - qhwzQ2 a q₂₀ q h w t) ^ 2 =
          Real.sinh (q t - Real.pi) ^ 2 := by
        rw [hsub_t, peakonDerivKernel_neg (ne_two_pi_mul_int_of_mem_Ioo (hq t ht)), neg_sq, ← hss]
      have heval : |twoPeakonQ1RHS a (qhwzQ1 a q₁₀ q h w t) (qhwzQ2 a q₂₀ q h w t)
          (qhwzP1 h w t) (qhwzP2 h w t)| = gQ1 ![q t, h t, w t, z t] := by
        simp [twoPeakonQ1RHS_def, h1, h2, gQ1]
      rw [heval]
      exact huQ (hvK t ht)
  have hIco_nhds : Set.Ico 0 T ∈ 𝓝[<] T :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hT) fun _ hu ↦ ⟨hu.1.le, hu.2⟩
  let p₁_star := (w_star - h_star) / 2
  let p₂_star := (w_star + h_star) / 2
  let z_star := p₁_star * p₂_star
  let q₂_star := q₁_star + q_lim
  have hp₁_lim : Tendsto p₁ (𝓝[<] T) (𝓝 p₁_star) :=
    ((hw_lim.sub hh_lim).div_const 2).congr'
      (Filter.eventually_of_mem hIco_nhds fun t ht ↦ (hp₁_eq ht).symm)
  have hp₂_lim : Tendsto p₂ (𝓝[<] T) (𝓝 p₂_star) :=
    ((hw_lim.add hh_lim).div_const 2).congr'
      (Filter.eventually_of_mem hIco_nhds fun t ht ↦ (hp₂_eq ht).symm)
  have hz_lim : Tendsto z (𝓝[<] T) (𝓝 z_star) :=
    (((hw_lim.sub hh_lim).div_const 2).mul ((hw_lim.add hh_lim).div_const 2)).congr'
      (Filter.eventually_of_mem hIco_nhds fun t ht ↦ hp_mul t ht)
  have hq₁_lim : Tendsto q₁ (𝓝[<] T) (𝓝 q₁_star) :=
    hq₁_lim'.congr' (Filter.eventually_of_mem hIco_nhds fun t ht ↦ (hq₁_eq ht).symm)
  have hq₂_lim : Tendsto q₂ (𝓝[<] T) (𝓝 q₂_star) :=
    (hq₁_lim'.add hq_lim).congr'
      (Filter.eventually_of_mem hIco_nhds fun t ht ↦ by
        rw [hq₂_eq ht]; linarith [hq_diff t ht])
  exact ⟨q_lim, h_star, w_star, z_star, q₁_star, q₂_star, p₁_star, p₂_star,
    hq_lim, hh_lim, hw_lim, hz_lim, hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim,
    by dsimp [q₂_star]; ring, rfl, rfl, rfl⟩

/-- Finite-time collision convergence: when `q(t) ∈ (0, μ]` (`μ < 2π`),
`abKernelFactorSmooth a ≠ 0` on `[0, μ]`, `q' ≤ -ε < 0` on `[0, T)`, and `q` approaches `0`
(`∀ δ > 0, ∃ t ∈ [0, T), q t < δ`), we have `T ≤ μ / ε`, `q(t) → 0` as `t → T⁻`, and the
reconstructed `(q₁, q₂, p₁, p₂)` converge as `t → T⁻` to `(q*, q*, p₁*, p₂*)`. -/
theorem qhwz_collision_limits {a b μ h₀ w₀ z₀ T ε q₁₀ q₂₀ p₁₀ p₂₀ : ℝ}
    {q q' h w z q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hμ : q₂₀ - q₁₀ = μ) (hh₀ : p₂₀ - p₁₀ = h₀) (hw₀ : p₁₀ + p₂₀ = w₀)
    (hz₀ : p₁₀ * p₂₀ = z₀) (hμ2 : μ < 2 * Real.pi) (hε : 0 < ε)
    (hq_mem : ∀ t ∈ Set.Ico 0 T, q t ∈ Set.Ioc 0 μ)
    (hL : ∀ r ∈ Set.Icc 0 μ, abKernelFactorSmooth a r ≠ 0)
    (hdq : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt q (q' t) (Set.Ico 0 T) t)
    (hq_le : ∀ t ∈ Set.Ico 0 T, q' t ≤ -ε)
    (hexit : ∀ δ > 0, ∃ t ∈ Set.Ico 0 T, q t < δ)
    (hq₁_eq : Set.EqOn q₁ (qhwzQ1 a q₁₀ q h w) (Set.Ico 0 T))
    (hq₂_eq : Set.EqOn q₂ (qhwzQ2 a q₂₀ q h w) (Set.Ico 0 T))
    (hp₁_eq : Set.EqOn p₁ (qhwzP1 h w) (Set.Ico 0 T))
    (hp₂_eq : Set.EqOn p₂ (qhwzP2 h w) (Set.Ico 0 T)) :
    T ≤ μ / ε ∧
    Tendsto q (𝓝[<] T) (𝓝 0) ∧
    ∃ q_star p₁_star p₂_star : ℝ,
      Tendsto q₁ (𝓝[<] T) (𝓝 q_star) ∧
      Tendsto q₂ (𝓝[<] T) (𝓝 q_star) ∧
      Tendsto p₁ (𝓝[<] T) (𝓝 p₁_star) ∧
      Tendsto p₂ (𝓝[<] T) (𝓝 p₂_star) := by
  have hsol' := isQHWZSol_iff.mp hsol
  have hT_le := (qhwz_time_le_div_of_deriv_le_neg hsol'.1 hsol'.2.1 hε
    (fun t ht ↦ (hq_mem t ht).1) hdq hq_le).2
  have hanti := antitoneOn_of_hasDerivWithinAt_le_zero_Ico hdq
    fun t ht ↦ (hq_le t ht).trans (by linarith)
  have hq_zero : Tendsto q (𝓝[<] T) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨t₀, ht₀, hqt₀⟩ := hexit r hr
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
    have ht_mem : t ∈ Set.Ico 0 T := ⟨ht₀.1.trans ht.1.le, ht.2⟩
    have hpos : 0 < q t := (hq_mem t ht_mem).1
    have hle : q t ≤ q t₀ := hanti ht₀ ht_mem ht.1.le
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hle.trans_lt hqt₀
  obtain ⟨q_lim, _, _, _, q₁_star, q₂_star, p₁_star, p₂_star,
    hq_lim, _, _, _, hq₁_lim, hq₂_lim, hp₁_lim, hp₂_lim, hdiff, _, _, _⟩ :=
    qhwz_exists_left_limits hsol hμ hh₀ hw₀ hz₀
      (fun t ht ↦ ⟨(hq_mem t ht).1, (hq_mem t ht).2.trans_lt hμ2⟩)
      (fun t ht ↦ ⟨(hq_mem t ht).1.le, (hq_mem t ht).2⟩)
      hL hq₁_eq hq₂_eq hp₁_eq hp₂_eq
  have hq_lim_eq : q_lim = 0 := tendsto_nhds_unique hq_lim hq_zero
  have hq₂_eq_star : q₂_star = q₁_star := by linarith
  exact ⟨hT_le, hq_zero, q₁_star, p₁_star, p₂_star, hq₁_lim, hq₂_eq_star ▸ hq₂_lim,
    hp₁_lim, hp₂_lim⟩

end Papers.arxiv_2003_09250

end
