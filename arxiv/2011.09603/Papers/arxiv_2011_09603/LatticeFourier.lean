module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Sharafutdinov, "Killing tensor
   fields of third rank on a two-dimensional Riemannian torus", arXiv:2011.09603v1,
   https://arxiv.org/abs/2011.09603. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Group.FundamentalDomain
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Lattice Fourier Analysis on Two-Dimensional Tori

Two-dimensional lattice Fourier analysis on `(ℂ, Γ)` for a full lattice `Γ ⊂ ℂ`
(`arXiv:2011.09603v1`, Section 1) under standard Lean axioms: `2π`-scaled dual lattice `Γ'`,
basis-independent Fourier coefficients, pointwise Wirtinger derivatives and Fourier multipliers
(through order `3`), Parseval `L²` summability, `C⁰` uniqueness, product convolution, rapid
polynomial decay, `C^m` and `C^∞` Fourier synthesis, and the spectral characterization of
one-dimensional periodic profiles.

## Main declarations

* `Papers.arxiv_2011_09603.IsLatticePeriodic`, `Papers.arxiv_2011_09603.dualLattice2Pi`,
  `Papers.arxiv_2011_09603.latticeChar`, `Papers.arxiv_2011_09603.fourierCoeffLattice`.
* `Papers.arxiv_2011_09603.wzDeriv`, `Papers.arxiv_2011_09603.wzBarDeriv`,
  `Papers.arxiv_2011_09603.laplacian2D`.
* `Papers.arxiv_2011_09603.hasSum_fourierCoeffLattice`,
  `Papers.arxiv_2011_09603.latticeFourierSeries`,
  `Papers.arxiv_2011_09603.smooth_synthesis_of_summable`.
* `Papers.arxiv_2011_09603.latticeSpectrum`,
  `Papers.arxiv_2011_09603.IsOneDimensionalPeriodic`,
  `Papers.arxiv_2011_09603.isOneDimensionalPeriodic_iff_spectrum_subset_line`.

## Source correspondence

* Eq. (1.5): `hasSum_fourierCoeffLattice`, `hasSum_fourierCoeffLattice_of_contDiff_three`,
  `fourierCoeffLattice_neg_ofReal`, `exists_norm_fourierCoeffLattice_le`.
* Eq. (1.9): `IsOneDimensionalPeriodic`, `isOneDimensionalPeriodic_iff_spectrum_subset_line`.
-/

public section

open Complex Filter Function MeasureTheory Module Set Submodule Topology
open scoped ContDiff ComplexConjugate Pointwise Real RealInnerProductSpace

namespace Papers.arxiv_2011_09603

/-! ### Lattice periodicity and the `2π`-scaled dual lattice -/

/-- A function `f : ℂ → α` is `Γ`-periodic if every `γ ∈ Γ` is a period of `f`. -/
def IsLatticePeriodic {α : Type*} (Γ : Submodule ℤ ℂ) (f : ℂ → α) : Prop :=
  ∀ γ ∈ Γ, Function.Periodic f γ

/-- Unfolding lemma for `IsLatticePeriodic`. -/
theorem isLatticePeriodic_def {α : Type*} (Γ : Submodule ℤ ℂ) (f : ℂ → α) :
    IsLatticePeriodic Γ f = ∀ γ ∈ Γ, Function.Periodic f γ := by rfl

/-- Membership characterization of `IsLatticePeriodic`. -/
@[simp, grind =] theorem isLatticePeriodic_iff {α : Type*} {Γ : Submodule ℤ ℂ} {f : ℂ → α} :
    IsLatticePeriodic Γ f ↔ ∀ γ ∈ Γ, ∀ z : ℂ, f (z + γ) = f z := by rfl

/-- Constant functions are `Γ`-periodic. -/
theorem isLatticePeriodic_const {α : Type*} (Γ : Submodule ℤ ℂ) (c : α) :
    IsLatticePeriodic Γ (fun _ ↦ c) := fun _ _ _ ↦ rfl

/-- Sums of `Γ`-periodic functions are `Γ`-periodic. -/
theorem IsLatticePeriodic.add {α : Type*} [Add α] {Γ : Submodule ℤ ℂ} {f g : ℂ → α}
    (hf : IsLatticePeriodic Γ f) (hg : IsLatticePeriodic Γ g) : IsLatticePeriodic Γ (f + g) :=
  fun γ hγ z ↦ by simp [hf γ hγ z, hg γ hγ z]

/-- Pointwise sums of `Γ`-periodic functions are `Γ`-periodic. -/
theorem IsLatticePeriodic.fun_add {α : Type*} [Add α] {Γ : Submodule ℤ ℂ} {f g : ℂ → α}
    (hf : IsLatticePeriodic Γ f) (hg : IsLatticePeriodic Γ g) :
    IsLatticePeriodic Γ (fun z ↦ f z + g z) := hf.add hg

/-- Products of `Γ`-periodic functions are `Γ`-periodic. -/
theorem IsLatticePeriodic.mul {α : Type*} [Mul α] {Γ : Submodule ℤ ℂ} {f g : ℂ → α}
    (hf : IsLatticePeriodic Γ f) (hg : IsLatticePeriodic Γ g) : IsLatticePeriodic Γ (f * g) :=
  fun γ hγ z ↦ by simp [hf γ hγ z, hg γ hγ z]

/-- Pointwise products of `Γ`-periodic functions are `Γ`-periodic. -/
theorem IsLatticePeriodic.fun_mul {α : Type*} [Mul α] {Γ : Submodule ℤ ℂ} {f g : ℂ → α}
    (hf : IsLatticePeriodic Γ f) (hg : IsLatticePeriodic Γ g) :
    IsLatticePeriodic Γ (fun z ↦ f z * g z) := hf.mul hg

/-- Scalar multiples of `Γ`-periodic functions are `Γ`-periodic. -/
theorem IsLatticePeriodic.const_smul {R α : Type*} [SMul R α] {Γ : Submodule ℤ ℂ} {f : ℂ → α}
    (hf : IsLatticePeriodic Γ f) (c : R) : IsLatticePeriodic Γ (c • f) :=
  fun γ hγ z ↦ by simp [hf γ hγ z]

/-- Casting a real-valued `Γ`-periodic function to `ℂ` preserves `Γ`-periodicity. -/
theorem IsLatticePeriodic.ofReal {Γ : Submodule ℤ ℂ} {lam : ℂ → ℝ} (h : IsLatticePeriodic Γ lam) :
    IsLatticePeriodic Γ (fun z ↦ (lam z : ℂ)) := fun γ hγ z ↦ congrArg Complex.ofReal (h γ hγ z)

/-- Directional derivatives of `Γ`-periodic functions are `Γ`-periodic. -/
theorem IsLatticePeriodic.fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : Submodule ℤ ℂ} {f : ℂ → E} (hf : IsLatticePeriodic Γ f) (v : ℂ) :
    IsLatticePeriodic Γ (fun z ↦ _root_.fderiv ℝ f z v) := fun γ hγ z ↦ by
  have hd := congrArg (fun g ↦ _root_.fderiv ℝ g z v) (funext (hf γ hγ) : (f <| · + γ) = f)
  rwa [fderiv_comp_add_right] at hd

/-- The `2π`-scaled dual lattice `Γ' = {k ∈ ℂ | ∀ n ∈ Γ, k₁ n₁ + k₂ n₂ ∈ 2π ℤ}` of `Γ ⊂ ℂ`. -/
noncomputable def dualLattice2Pi (Γ : Submodule ℤ ℂ) : Submodule ℤ ℂ :=
  (2 * Real.pi) • ZLattice.dual Γ

/-- Unfolding lemma for `dualLattice2Pi`. -/
theorem dualLattice2Pi_def (Γ : Submodule ℤ ℂ) :
    dualLattice2Pi Γ = (2 * Real.pi) • ZLattice.dual Γ := by rfl

/-- Inner-product characterization of `dualLattice2Pi`. -/
theorem mem_dualLattice2Pi_iff_inner {Γ : Submodule ℤ ℂ} {k : ℂ} :
    k ∈ dualLattice2Pi Γ ↔ ∀ n ∈ Γ, ∃ m : ℤ, ⟪k, n⟫ = 2 * Real.pi * m := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [dualLattice2Pi_def, ← SetLike.mem_coe, Submodule.coe_pointwise_smul,
    Set.mem_smul_set_iff_inv_smul_mem₀ h2pi, SetLike.mem_coe, ZLattice.mem_dual]
  refine forall₂_congr fun n _ ↦ ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
  · rw [real_inner_smul_left] at hm; exact (inv_mul_eq_iff_eq_mul₀ h2pi).mp hm
  · rw [real_inner_smul_left, hm, inv_mul_cancel_left₀ h2pi]

/-- Coordinate characterization of membership in the `2π`-scaled dual lattice `Γ'`. -/
@[simp, grind =] theorem mem_dualLattice2Pi_iff {Γ : Submodule ℤ ℂ} {k : ℂ} :
    k ∈ dualLattice2Pi Γ ↔ ∀ n ∈ Γ, ∃ m : ℤ, k.re * n.re + k.im * n.im = 2 * Real.pi * m := by
  rw [mem_dualLattice2Pi_iff_inner]; refine forall₂_congr fun n _ ↦ exists_congr fun m ↦ ?_
  rw [Complex.inner]; simp only [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add]
  rw [mul_comm n.re, mul_comm n.im]

instance instDiscreteTopologyDualLattice2Pi (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] : DiscreteTopology (dualLattice2Pi Γ) := by
  have : NeZero (2 * Real.pi) := ⟨by positivity⟩; rw [dualLattice2Pi_def]; infer_instance

instance instIsZLatticeDualLattice2Pi (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] : IsZLattice ℝ (dualLattice2Pi Γ) where
  span_top := by
    have : NeZero (2 * Real.pi) := ⟨by positivity⟩
    rw [dualLattice2Pi_def]; exact IsZLattice.span_top

/-- Every full lattice in `ℂ` has `ℤ`-rank `2`. -/
theorem finrank_int_lattice_eq_two (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    Module.finrank ℤ Γ = 2 := by rw [ZLattice.rank ℝ Γ, Complex.finrank_real_complex]

/-- A canonical `ℤ`-basis of a full lattice `Γ ⊂ ℂ` indexed by `Fin 2`. -/
noncomputable def stdBasis (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    Module.Basis (Fin 2) ℤ Γ :=
  have := ZLattice.module_free ℝ Γ; Module.finBasisOfFinrankEq ℤ Γ (finrank_int_lattice_eq_two Γ)

/-- Planar exponential character `z ↦ exp(i (k₁ x + k₂ y))` associated with frequency `k ∈ ℂ`. -/
noncomputable def latticeChar (k z : ℂ) : ℂ := Complex.exp (Complex.I * (⟪k, z⟫ : ℂ))

/-- Unfolding lemma for `latticeChar`. -/
theorem latticeChar_def (k z : ℂ) :
    latticeChar k z = Complex.exp (Complex.I * (⟪k, z⟫ : ℂ)) := by rfl

/-- Coordinate expression `exp(i (k.re * z.re + k.im * z.im))` for `latticeChar`. -/
theorem latticeChar_apply (k z : ℂ) :
    latticeChar k z = Complex.exp (Complex.I * ((k.re * z.re + k.im * z.im : ℝ) : ℂ)) := by
  rw [latticeChar_def, Complex.inner]; simp only [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add]
  rw [mul_comm z.re, mul_comm z.im]

@[simp] theorem latticeChar_zero_left (z : ℂ) : latticeChar 0 z = 1 := by simp [latticeChar_def]
@[simp] theorem latticeChar_zero_right (k : ℂ) : latticeChar k 0 = 1 := by simp [latticeChar_def]
theorem latticeChar_add_left (k₁ k₂ z : ℂ) :
    latticeChar (k₁ + k₂) z = latticeChar k₁ z * latticeChar k₂ z := by
  simp only [latticeChar_def, inner_add_left, ofReal_add, mul_add, Complex.exp_add]
theorem latticeChar_add_right (k z₁ z₂ : ℂ) :
    latticeChar k (z₁ + z₂) = latticeChar k z₁ * latticeChar k z₂ := by
  simp only [latticeChar_def, inner_add_right, ofReal_add, mul_add, Complex.exp_add]
theorem latticeChar_neg_left (k z : ℂ) : latticeChar (-k) z = conj (latticeChar k z) := by
  rw [latticeChar_def, latticeChar_def, inner_neg_left, ofReal_neg, mul_neg, ← Complex.exp_conj]
  congr 1; simp
@[simp] theorem norm_latticeChar (k z : ℂ) : ‖latticeChar k z‖ = 1 := by
  rw [latticeChar_def, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Smoothness of the planar exponential character `z ↦ latticeChar k z`. -/
theorem contDiff_latticeChar (k : ℂ) : ContDiff ℝ ∞ (latticeChar k) :=
  Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ k).contDiff))

/-- For `k ∈ dualLattice2Pi Γ`, the character `latticeChar k` is `Γ`-periodic. -/
theorem isLatticePeriodic_latticeChar {Γ : Submodule ℤ ℂ} {k : ℂ} (hk : k ∈ dualLattice2Pi Γ) :
    IsLatticePeriodic Γ (latticeChar k) := fun γ hγ z ↦ by
  obtain ⟨m, hm⟩ := mem_dualLattice2Pi_iff_inner.mp hk γ hγ
  rw [latticeChar_add_right, latticeChar_def k γ, hm,
    show Complex.I * ((2 * Real.pi * m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Pointwise Wirtinger derivatives -/

/-- Complex-linear planar Wirtinger derivative `∂_z f = (∂_x f - i ∂_y f) / 2` evaluated on `1`. -/
noncomputable def wzDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ := TauCeti.wirtingerDeriv f z 1
/-- Complex-antilinear planar Wirtinger derivative `∂_{z̄} f = (∂_x f + i ∂_y f) / 2` on `1`. -/
noncomputable def wzBarDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ := TauCeti.conjWirtingerDeriv f z 1
/-- Unfolding lemma for `wzDeriv`. -/
theorem wzDeriv_def (f : ℂ → ℂ) (z : ℂ) : wzDeriv f z = TauCeti.wirtingerDeriv f z 1 := by rfl
/-- Unfolding lemma for `wzBarDeriv`. -/
theorem wzBarDeriv_def (f : ℂ → ℂ) (z : ℂ) :
    wzBarDeriv f z = TauCeti.conjWirtingerDeriv f z 1 := by rfl

/-- Real-derivative formula for `wzDeriv`. -/
theorem wzDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    wzDeriv f z = (2 : ℂ)⁻¹ * (_root_.fderiv ℝ f z 1 - Complex.I * _root_.fderiv ℝ f z Complex.I) :=
  by simpa [wzDeriv_def, smul_eq_mul] using TauCeti.wirtingerDeriv_apply f z 1

/-- Real-derivative formula for `wzBarDeriv`. -/
theorem wzBarDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    wzBarDeriv f z =
      (2 : ℂ)⁻¹ * (_root_.fderiv ℝ f z 1 + Complex.I * _root_.fderiv ℝ f z Complex.I) := by
  simpa [wzBarDeriv_def, smul_eq_mul] using TauCeti.conjWirtingerDeriv_apply f z 1

@[simp] theorem wzDeriv_const (c : ℂ) : wzDeriv (fun _ ↦ c) = 0 := by ext z; simp [wzDeriv_apply]
@[simp] theorem wzBarDeriv_const (c : ℂ) : wzBarDeriv (fun _ ↦ c) = 0 := by
  ext z; simp [wzBarDeriv_apply]

/-- `∂_z` preserves `Γ`-periodicity. -/
theorem IsLatticePeriodic.wzDeriv {Γ : Submodule ℤ ℂ} {f : ℂ → ℂ} (hf : IsLatticePeriodic Γ f) :
    IsLatticePeriodic Γ (wzDeriv f) :=
  fun γ hγ z ↦ by simp only [wzDeriv_apply, hf.fderiv 1 γ hγ z, hf.fderiv Complex.I γ hγ z]

/-- `∂_{z̄}` preserves `Γ`-periodicity. -/
theorem IsLatticePeriodic.wzBarDeriv {Γ : Submodule ℤ ℂ} {f : ℂ → ℂ} (hf : IsLatticePeriodic Γ f) :
    IsLatticePeriodic Γ (wzBarDeriv f) :=
  fun γ hγ z ↦ by simp only [wzBarDeriv_apply, hf.fderiv 1 γ hγ z, hf.fderiv Complex.I γ hγ z]

/-- `C^{m+1}` regularity implies `C^m` regularity of `wzDeriv f`. -/
theorem contDiff_wzDeriv {m n : WithTop ℕ∞} {f : ℂ → ℂ} (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (wzDeriv f) := by
  rw [funext (wzDeriv_apply f)]
  exact contDiff_const.mul (((hf.fderiv_right hmn).clm_apply contDiff_const).sub
    (contDiff_const.mul ((hf.fderiv_right hmn).clm_apply contDiff_const)))

/-- `C^{m+1}` regularity implies `C^m` regularity of `wzBarDeriv f`. -/
theorem contDiff_wzBarDeriv {m n : WithTop ℕ∞} {f : ℂ → ℂ} (hf : ContDiff ℝ n f)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (wzBarDeriv f) := by
  rw [funext (wzBarDeriv_apply f)]
  exact contDiff_const.mul (((hf.fderiv_right hmn).clm_apply contDiff_const).add
    (contDiff_const.mul ((hf.fderiv_right hmn).clm_apply contDiff_const)))

/-- Continuity of the third-order Wirtinger derivative `∂_z³ f` for a `C³` function `f`. -/
theorem continuous_wzDeriv_three {f : ℂ → ℂ} (hf : ContDiff ℝ 3 f) :
    Continuous (wzDeriv (wzDeriv (wzDeriv f))) :=
  (contDiff_wzDeriv (contDiff_wzDeriv (contDiff_wzDeriv hf (m := 2) (by norm_num))
    (m := 1) (by norm_num)) (m := 0) (by norm_num)).continuous

/-- Continuity of the third-order conjugate Wirtinger derivative `∂_{z̄}³ f` for `C³` `f`. -/
theorem continuous_wzBarDeriv_three {f : ℂ → ℂ} (hf : ContDiff ℝ 3 f) :
    Continuous (wzBarDeriv (wzBarDeriv (wzBarDeriv f))) :=
  (contDiff_wzBarDeriv (contDiff_wzBarDeriv (contDiff_wzBarDeriv hf (m := 2) (by norm_num))
    (m := 1) (by norm_num)) (m := 0) (by norm_num)).continuous

/-! ### Canonical basis-independent Fourier coefficients and `UnitAddTorus` bridge -/

/-- Canonical basis-independent `k`-th Fourier coefficient of `f : ℂ → ℂ` for a lattice `Γ ⊂ ℂ`. -/
noncomputable def fourierCoeffLattice (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (f : ℂ → ℂ) (k : ℂ) : ℂ :=
  @ite _ (k ∈ dualLattice2Pi Γ) (Classical.propDecidable _)
    (((ZLattice.covolume Γ volume : ℝ) : ℂ)⁻¹ *
      ∫ z in ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ Γ).ofZLatticeBasis ℝ Γ),
        latticeChar (-k) z * f z) 0

/-- Unfolding lemma for `fourierCoeffLattice`. -/
theorem fourierCoeffLattice_def (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (f : ℂ → ℂ) (k : ℂ) :
    fourierCoeffLattice Γ f k = @ite _ (k ∈ dualLattice2Pi Γ) (Classical.propDecidable _)
      (((ZLattice.covolume Γ volume : ℝ) : ℂ)⁻¹ *
        ∫ z in ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ Γ).ofZLatticeBasis ℝ Γ),
          latticeChar (-k) z * f z) 0 := by rfl

/-- Outside `dualLattice2Pi Γ`, `fourierCoeffLattice` vanishes. -/
theorem fourierCoeffLattice_of_notMem (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (f : ℂ → ℂ) {k : ℂ} (hk : k ∉ dualLattice2Pi Γ) : fourierCoeffLattice Γ f k = 0 := by
  classical simp [fourierCoeffLattice, hk]

section WithLattice
variable {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]

/-- Fundamental-domain independence of `fourierCoeffLattice` for `Γ`-periodic functions. -/
theorem fourierCoeffLattice_eq_of_isAddFundamentalDomain {f : ℂ → ℂ} (hf : IsLatticePeriodic Γ f)
    {k : ℂ} (hk : k ∈ dualLattice2Pi Γ) {F : Set ℂ} (hF : IsAddFundamentalDomain Γ F volume) :
    fourierCoeffLattice Γ f k =
      ((ZLattice.covolume Γ volume : ℝ) : ℂ)⁻¹ * ∫ z in F, latticeChar (-k) z * f z := by
  classical
  have : MeasurableVAdd Γ ℂ := (inferInstance : MeasurableVAdd Γ.toAddSubgroup ℂ)
  have : VAddInvariantMeasure Γ ℂ volume :=
    (inferInstance : VAddInvariantMeasure Γ.toAddSubgroup ℂ volume)
  have hF₀ := ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ Γ) (volume : Measure ℂ)
  have hper := (isLatticePeriodic_latticeChar (Submodule.neg_mem _ hk)).fun_mul hf
  simp only [fourierCoeffLattice, hk, ↓reduceIte,
    hF₀.setIntegral_eq (f := fun z ↦ latticeChar (-k) z * f z) hF fun g z ↦ by
      change latticeChar (-k) ((g : ℂ) + z) * f ((g : ℂ) + z) = _
      rw [add_comm (g : ℂ) z]; exact hper g.1 g.2 z]

/-- Descends `f : ℂ → ℂ` to `UnitAddTorus (Fin 2)` along a `ℤ`-basis `b` of `Γ`. -/
noncomputable def torusDescent (b : Module.Basis (Fin 2) ℤ Γ) (f : ℂ → ℂ)
    (u : UnitAddTorus (Fin 2)) : ℂ := f (Quotient.out (b.orbitRelQuotientLatticeEquiv.symm u))

/-- Lifting `torusDescent b f` to `Fin 2 → ℝ` recovers `f` in the real coordinates of `b`. -/
theorem torusDescent_coe (b : Module.Basis (Fin 2) ℤ Γ) {f : ℂ → ℂ} (hf : IsLatticePeriodic Γ f)
    (x : Fin 2 → ℝ) :
    torusDescent b f (fun i ↦ (x i : UnitAddCircle)) =
      f ((b.ofZLatticeBasis ℝ Γ).equivFun.symm x) := by
  rw [torusDescent, b.orbitRelQuotientLatticeEquiv_symm_apply]
  set y := (b.ofZLatticeBasis ℝ Γ).equivFun.symm x
  obtain ⟨γ, hγ⟩ := Quotient.exact (Quotient.out_eq (_root_.Quotient.mk (AddAction.orbitRel Γ ℂ) y))
  change (γ : ℂ) + y = _ at hγ; rw [← hγ, add_comm]; exact hf γ.1 γ.2 y

/-- Continuity of `torusDescent b f` for a continuous `Γ`-periodic function `f`. -/
theorem continuous_torusDescent (b : Module.Basis (Fin 2) ℤ Γ) {f : ℂ → ℂ} (hfc : Continuous f)
    (hfp : IsLatticePeriodic Γ f) : Continuous (torusDescent b f) := by
  refine TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.mpr ?_
  rw [show torusDescent b f ∘ (fun x : Fin 2 → ℝ ↦ fun i ↦ (x i : UnitAddCircle)) =
      f ∘ (b.ofZLatticeBasis ℝ Γ).equivFun.symm.toContinuousLinearEquiv from
    funext (torusDescent_coe b hfp)]
  exact hfc.comp (b.ofZLatticeBasis ℝ Γ).equivFun.symm.toContinuousLinearEquiv.continuous

/-- `C^m` regularity of the torus lift of `torusDescent b f`. -/
theorem contDiff_torusDescent_coe (b : Module.Basis (Fin 2) ℤ Γ) {m : WithTop ℕ∞} {f : ℂ → ℂ}
    (hfm : ContDiff ℝ m f) (hfp : IsLatticePeriodic Γ f) :
    ContDiff ℝ m (fun x : Fin 2 → ℝ ↦ torusDescent b f (fun i ↦ (x i : UnitAddCircle))) := by
  rw [funext (torusDescent_coe b hfp)]
  exact hfm.comp (b.ofZLatticeBasis ℝ Γ).equivFun.symm.toContinuousLinearEquiv.contDiff

private theorem torusDescent_mem_smoothFunctions (b : Module.Basis (Fin 2) ℤ Γ) {f : ℂ → ℂ}
    (hfm : ContDiff ℝ ∞ f) (hfp : IsLatticePeriodic Γ f) :
    torusDescent b f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2) :=
  TauCeti.UnitAddTorus.mem_smoothFunctions.mpr (contDiff_torusDescent_coe b hfm hfp)

/-- The `2π`-scaled dual `ℤ`-basis of `dualLattice2Pi Γ` paired with a `ℤ`-basis `b` of `Γ`. -/
noncomputable def dualLatticeBasis (b : Module.Basis (Fin 2) ℤ Γ) :
    Module.Basis (Fin 2) ℤ (dualLattice2Pi Γ) :=
  ZLattice.basisSmul (((LinearMap.BilinForm.dualBasis (innerₗ ℂ) TauCeti.nondegenerate_inner
    (b.ofZLatticeBasis ℝ Γ)).restrictScalars ℤ).map (LinearEquiv.ofEq _ _
      ((ZLattice.dual_span_basis (b.ofZLatticeBasis ℝ Γ)).symm.trans
        (congrArg ZLattice.dual (b.ofZLatticeBasis_span ℝ Γ))))) (by positivity : (2 * Real.pi) ≠ 0)

/-- Pairing `dualLatticeBasis b` with `b` gives `2π` times the Kronecker delta. -/
theorem inner_dualLatticeBasis (b : Module.Basis (Fin 2) ℤ Γ) (j i : Fin 2) :
    ⟪(dualLatticeBasis b j : ℂ), (b i : ℂ)⟫ = if j = i then 2 * Real.pi else 0 := by
  let β := b.ofZLatticeBasis ℝ Γ
  let βDual := LinearMap.BilinForm.dualBasis (innerₗ ℂ) TauCeti.nondegenerate_inner β
  have hcoe : (dualLatticeBasis b j : ℂ) = (2 * Real.pi) • βDual j :=
    (ZLattice.coe_basisSmul_apply _ (by positivity : (2 * Real.pi : ℝ) ≠ 0) j).trans
      (by simp [βDual, β])
  have hd : ⟪βDual j, β i⟫ = if j = i then 1 else 0 := by
    simpa [innerₗ_apply_apply, βDual, eq_comm] using
      LinearMap.BilinForm.apply_dualBasis_left TauCeti.nondegenerate_inner β j i
  rw [hcoe, (b.ofZLatticeBasis_apply ℝ Γ i).symm, real_inner_smul_left, hd]; split_ifs <;> ring

/-- Coordinates of `k : dualLattice2Pi Γ` in `dualLatticeBasis b` satisfy `⟪k, b i⟫ = 2π * n i`. -/
theorem inner_eq_two_pi_mul_dualLatticeBasis_equivFun (b : Module.Basis (Fin 2) ℤ Γ)
    (k : dualLattice2Pi Γ) (i : Fin 2) :
    ⟪(k : ℂ), (b i : ℂ)⟫ = 2 * Real.pi * ((dualLatticeBasis b).equivFun k i : ℝ) := by
  have hk : (k : ℂ) = ∑ j : Fin 2, ((dualLatticeBasis b).equivFun k j : ℝ) •
      (dualLatticeBasis b j : ℂ) := by
    conv_lhs => rw [← (dualLatticeBasis b).sum_equivFun k]
    rw [Submodule.coe_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ]
  rw [hk, Fin.sum_univ_two, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_dualLatticeBasis, inner_dualLatticeBasis]; fin_cases i <;> simp [mul_comm]

private theorem latticeChar_eq_mFourier_coe (b : Module.Basis (Fin 2) ℤ Γ) {k : ℂ} {n : Fin 2 → ℤ}
    (hn : ∀ i : Fin 2, ⟪k, (b i : ℂ)⟫ = 2 * Real.pi * n i) (x : Fin 2 → ℝ) :
    latticeChar k ((b.ofZLatticeBasis ℝ Γ).equivFun.symm x) =
      UnitAddTorus.mFourier n (fun i ↦ (x i : UnitAddCircle)) := by
  rw [latticeChar_def, Basis.equivFun_symm_apply,
    Finset.sum_congr rfl fun i _ ↦ by rw [b.ofZLatticeBasis_apply ℝ Γ i],
    TauCeti.UnitAddTorus.mFourier_coe_apply]; congr 1
  simp only [Fin.sum_univ_two, inner_add_right, real_inner_smul_right, hn]; push_cast; ring

/-- Bridge between `fourierCoeffLattice` and `UnitAddTorus.mFourierCoeff` for any `ℤ`-basis `b`. -/
theorem fourierCoeffLattice_eq_mFourierCoeff (b : Module.Basis (Fin 2) ℤ Γ) {f : ℂ → ℂ}
    (hf : IsLatticePeriodic Γ f) {k : ℂ} (hk : k ∈ dualLattice2Pi Γ) {n : Fin 2 → ℤ}
    (hn : ∀ i : Fin 2, ⟪k, (b i : ℂ)⟫ = 2 * Real.pi * n i) :
    fourierCoeffLattice Γ f k = UnitAddTorus.mFourierCoeff (torusDescent b f) n := by
  let β := b.ofZLatticeBasis ℝ Γ
  have hFD := ZLattice.isAddFundamentalDomain b (volume : Measure ℂ)
  rw [fourierCoeffLattice_eq_of_isAddFundamentalDomain hf hk hFD]
  let e : ℂ ≃ᵐ (Fin 2 → ℝ) := β.equivFun.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  set c := ZLattice.covolume Γ volume; have hc_pos : 0 < c := ZLattice.covolume_pos Γ volume
  have hcov : volume (ZSpan.fundamentalDomain β) = ENNReal.ofReal c := by
    rw [show c = volume.real (ZSpan.fundamentalDomain β) from
      ZLattice.covolume_eq_measure_fundamentalDomain Γ volume hFD, measureReal_def,
      ENNReal.ofReal_toReal ((ZSpan.fundamentalDomain_isBounded β).measure_lt_top).ne]
  have hmeas : (ENNReal.ofReal c • (volume : Measure (Fin 2 → ℝ))).map e.symm = volume := by
    ext s hs; rw [Measure.map_apply e.symm.measurable hs, smul_apply, smul_eq_mul, ← hcov,
      β.addHaar_eq_measure_fundamentalDomain_mul_volume_image volume s]
    congr 2; ext x; simp [e, LinearEquiv.image_eq_preimage_symm]
  set IcoCube : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1
  have hIco_img : e.symm '' IcoCube = ZSpan.fundamentalDomain β := by
    ext z; simp only [MeasurableEquiv.image_eq_preimage_symm, MeasurableEquiv.symm_symm,
      mem_preimage, e, IcoCube, mem_univ_pi, ZSpan.mem_fundamentalDomain]; rfl
  have hint_map : ∫ z in ZSpan.fundamentalDomain β, latticeChar (-k) z * f z =
      (c : ℂ) * ∫ x in IcoCube, latticeChar (-k) (β.equivFun.symm x) * f (β.equivFun.symm x) := by
    conv_lhs => rw [← hIco_img, ← hmeas]
    rw [e.symm.measurableEmbedding.setIntegral_map, Set.preimage_image_eq _ e.symm.injective,
      Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, real_smul]; rfl
  have hIco_ae : IcoCube =ᵐ[volume]
      {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)} := by
    have h1 := Measure.univ_pi_Ico_ae_eq_Icc
      (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ)) (f := 0) (g := 1)
    have h2 := Measure.univ_pi_Ioc_ae_eq_Icc
      (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ)) (f := 0) (g := 1)
    simpa [IcoCube, Set.pi, volume_pi, zero_add] using h1.trans h2.symm
  rw [hint_map, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne'),
    setIntegral_congr_set hIco_ae, UnitAddTorus.mFourierCoeff_eq_integral _ n 0]
  refine setIntegral_congr_fun (by measurability) fun x _ ↦ ?_
  rw [smul_eq_mul, torusDescent_coe b hf x,
    latticeChar_eq_mFourier_coe b (n := -n) (fun i ↦ by simp [hn i]) x]

/-- Specialization of `fourierCoeffLattice_eq_mFourierCoeff` to `k : dualLattice2Pi Γ`. -/
theorem fourierCoeffLattice_eq_mFourierCoeff_dualBasis (b : Module.Basis (Fin 2) ℤ Γ) {f : ℂ → ℂ}
    (hf : IsLatticePeriodic Γ f) (k : dualLattice2Pi Γ) :
    fourierCoeffLattice Γ f k =
      UnitAddTorus.mFourierCoeff (torusDescent b f) ((dualLatticeBasis b).equivFun k) :=
  fourierCoeffLattice_eq_mFourierCoeff b hf k.2 (inner_eq_two_pi_mul_dualLatticeBasis_equivFun b k)

end WithLattice

/-! ### Algebraic properties, decay, synthesis, Parseval, and convolution -/

@[simp] theorem fourierCoeffLattice_zero (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (k : ℂ) : fourierCoeffLattice Γ 0 k = 0 := by classical simp [fourierCoeffLattice]

/-- Scalar-multiple linearity of `fourierCoeffLattice`. -/
theorem fourierCoeffLattice_const_mul (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (c : ℂ) (f : ℂ → ℂ) (k : ℂ) :
    fourierCoeffLattice Γ (fun z ↦ c * f z) k = c * fourierCoeffLattice Γ f k := by
  classical
  by_cases hk : k ∈ dualLattice2Pi Γ
  · simp only [fourierCoeffLattice, hk, ↓reduceIte]
    rw [show (fun z ↦ latticeChar (-k) z * (c * f z)) = fun z ↦ c * (latticeChar (-k) z * f z) from
      funext fun _ ↦ by ring, integral_const_mul]; ring
  · simp [fourierCoeffLattice_of_notMem Γ _ hk]

/-- Module-scalar linearity of `fourierCoeffLattice`. -/
theorem fourierCoeffLattice_smul (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (c : ℂ) (f : ℂ → ℂ) (k : ℂ) :
    fourierCoeffLattice Γ (c • f) k = c * fourierCoeffLattice Γ f k :=
  fourierCoeffLattice_const_mul Γ c f k

/-- Negation linearity of `fourierCoeffLattice`. -/
theorem fourierCoeffLattice_neg (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (f : ℂ → ℂ) (k : ℂ) : fourierCoeffLattice Γ (-f) k = -fourierCoeffLattice Γ f k := by
  rw [show (-f) = fun z ↦ (-1 : ℂ) * f z by ext; simp, fourierCoeffLattice_const_mul]; ring

/-- Fourier coefficient of a constant function: `c` at frequency `0`, and `0` elsewhere. -/
theorem fourierCoeffLattice_const (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (c : ℂ) (k : ℂ) :
    fourierCoeffLattice Γ (fun _ ↦ c) k = @ite _ (k = 0) (Classical.propDecidable _) c 0 := by
  classical
  let b := stdBasis Γ
  have hdesc : torusDescent b (fun _ ↦ c) = c • ⇑(UnitAddTorus.mFourier (0 : Fin 2 → ℤ)) := by
    ext u; simp [torusDescent, UnitAddTorus.mFourier_zero]
  by_cases hk0 : k = 0
  · subst hk0; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      fourierCoeffLattice_eq_mFourierCoeff b (isLatticePeriodic_const Γ c) (zero_mem _) (n := 0)
        (by simp), hdesc, UnitAddTorus.mFourierCoeff_smul,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim]
    by_cases hk : k ∈ dualLattice2Pi Γ
    · let k' : dualLattice2Pi Γ := ⟨k, hk⟩
      rw [show k = (k' : ℂ) from rfl,
        fourierCoeffLattice_eq_mFourierCoeff_dualBasis b (isLatticePeriodic_const Γ c) k', hdesc,
        UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
        Pi.single_eq_of_ne ((dualLatticeBasis b).equivFun.map_ne_zero_iff.mpr fun h ↦
          hk0 (congrArg Subtype.val h)), smul_zero]
    · exact fourierCoeffLattice_of_notMem Γ _ hk

@[simp] theorem fourierCoeffLattice_const_zero (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (c : ℂ) : fourierCoeffLattice Γ (fun _ ↦ c) 0 = c := by
  simp [fourierCoeffLattice_const]

/-- Fourier coefficients of a constant function vanish at nonzero frequencies. -/
theorem fourierCoeffLattice_const_of_ne_zero (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (c : ℂ) {k : ℂ} (hk : k ≠ 0) :
    fourierCoeffLattice Γ (fun _ ↦ c) k = 0 := by classical simp [fourierCoeffLattice_const, hk]

/-- Reality parity condition: for a real-valued `lam : ℂ → ℝ`, `f̂_{-k} = conj f̂_k`. -/
theorem fourierCoeffLattice_neg_ofReal (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (lam : ℂ → ℝ) (k : ℂ) :
    fourierCoeffLattice Γ (fun z ↦ (lam z : ℂ)) (-k) =
      conj (fourierCoeffLattice Γ (fun z ↦ (lam z : ℂ)) k) := by
  classical
  by_cases hk : k ∈ dualLattice2Pi Γ
  · simp only [fourierCoeffLattice, hk, Submodule.neg_mem _ hk, ↓reduceIte, neg_neg]
    rw [show (fun z ↦ latticeChar k z * (lam z : ℂ)) =
        fun z ↦ conj (latticeChar (-k) z * (lam z : ℂ)) by
      ext z; rw [map_mul, latticeChar_neg_left, conj_conj, conj_ofReal],
      integral_conj, map_mul, map_inv₀, conj_ofReal]
  · simp [fourierCoeffLattice_of_notMem Γ _ hk,
      fourierCoeffLattice_of_notMem Γ _ fun h ↦ hk (neg_neg k ▸ Submodule.neg_mem _ h)]

section WithLattice
variable {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]

private theorem integrableOn_latticeChar_mul_of_continuous {f : ℂ → ℂ} (hf : Continuous f)
    (k : ℂ) : IntegrableOn (fun z ↦ latticeChar (-k) z * f z)
      (ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ Γ).ofZLatticeBasis ℝ Γ)) volume := by
  obtain ⟨R, hR⟩ := (ZSpan.fundamentalDomain_isBounded
    ((Module.Free.chooseBasis ℤ Γ).ofZLatticeBasis ℝ Γ)).subset_closedBall 0
  exact (((contDiff_latticeChar (-k)).continuous.mul hf).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 R)).mono_set hR

/-- Additive linearity of `fourierCoeffLattice` on continuous functions. -/
theorem fourierCoeffLattice_add {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℂ) :
    fourierCoeffLattice Γ (f + g) k = fourierCoeffLattice Γ f k + fourierCoeffLattice Γ g k := by
  classical
  by_cases hk : k ∈ dualLattice2Pi Γ
  · simp only [fourierCoeffLattice, hk, ↓reduceIte, Pi.add_apply, mul_add]
    rw [integral_add (integrableOn_latticeChar_mul_of_continuous hf k)
      (integrableOn_latticeChar_mul_of_continuous hg k), mul_add]
  · simp [fourierCoeffLattice_of_notMem Γ _ hk]

/-- Subtractive linearity of `fourierCoeffLattice` on continuous functions. -/
theorem fourierCoeffLattice_sub {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℂ) :
    fourierCoeffLattice Γ (f - g) k = fourierCoeffLattice Γ f k - fourierCoeffLattice Γ g k := by
  rw [sub_eq_add_neg, fourierCoeffLattice_add hf hg.neg, fourierCoeffLattice_neg, sub_eq_add_neg]

private noncomputable abbrev haarTorusMeasure : Measure (UnitAddTorus (Fin 2)) :=
  (@MeasureSpace.pi (Fin 2) _ _ fun _ ↦ ⟨AddCircle.haarAddCircle⟩).volume

private theorem isProbabilityMeasure_haarTorusMeasure : IsProbabilityMeasure haarTorusMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle))

/-- Parseval `L²` summability of Fourier coefficients of a continuous `Γ`-periodic function. -/
theorem summable_norm_fourierCoeffLattice_sq {f : ℂ → ℂ} (hfc : Continuous f)
    (hfp : IsLatticePeriodic Γ f) :
    Summable (fun k : dualLattice2Pi Γ ↦ ‖fourierCoeffLattice Γ f k‖ ^ 2) := by
  have := isProbabilityMeasure_haarTorusMeasure; let b := stdBasis Γ
  let F : C(UnitAddTorus (Fin 2), ℂ) := ⟨torusDescent b f, continuous_torusDescent b hfc hfp⟩
  have hsq := (UnitAddTorus.hasSum_sq_mFourierCoeff (F.toLp 2 haarTorusMeasure ℂ)).summable
  have hm (n : Fin 2 → ℤ) := @UnitAddTorus.mFourierCoeff_toLp (Fin 2) _ F n
  simp only [hm] at hsq
  refine ((dualLatticeBasis b).equivFun.toEquiv.summable_iff.mpr hsq).congr fun k ↦ ?_
  dsimp only [Function.comp_apply, LinearEquiv.coe_toEquiv]
  rw [fourierCoeffLattice_eq_mFourierCoeff_dualBasis b hfp k]; rfl

/-- `C⁰` uniqueness: a continuous `Γ`-periodic function with vanishing Fourier coefficients is `0`.
-/
theorem eq_zero_of_fourierCoeffLattice_eq_zero {f : ℂ → ℂ} (hfc : Continuous f)
    (hfp : IsLatticePeriodic Γ f)
    (hzero : ∀ k : dualLattice2Pi Γ, fourierCoeffLattice Γ f k = 0) : f = 0 := by
  have := isProbabilityMeasure_haarTorusMeasure; let b := stdBasis Γ
  let F : C(UnitAddTorus (Fin 2), ℂ) := ⟨torusDescent b f, continuous_torusDescent b hfc hfp⟩
  have hm0 (n : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff (F.toLp 2 haarTorusMeasure ℂ) n = 0 := by
    rw [@UnitAddTorus.mFourierCoeff_toLp (Fin 2) _ F n]
    have hk := hzero ((dualLatticeBasis b).equivFun.symm n)
    rwa [fourierCoeffLattice_eq_mFourierCoeff_dualBasis b hfp, LinearEquiv.apply_symm_apply] at hk
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff (F.toLp 2 haarTorusMeasure ℂ)
  simp only [hm0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hparseval
  have hint0 : ∫ t : UnitAddTorus (Fin 2), ‖F t‖ ^ 2 = 0 := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact (integral_congr_ae ((ContinuousMap.coeFn_toLp haarTorusMeasure F).mono fun t ht ↦
      by rw [ht])).trans (hparseval.unique hasSum_zero)
  have hcont_sq : Continuous (fun t : UnitAddTorus (Fin 2) ↦ ‖F t‖ ^ 2) :=
    (continuous_norm.comp F.continuous).pow 2
  have hF0 := (Continuous.ae_eq_iff_eq volume hcont_sq continuous_const).mp
    ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hcont_sq.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hint0)
  ext z; set x := ((b.ofZLatticeBasis ℝ Γ).equivFun z : Fin 2 → ℝ)
  have hFx : ‖torusDescent b f (fun i ↦ (x i : UnitAddCircle))‖ ^ 2 = 0 := congrFun hF0 _
  rwa [torusDescent_coe b hfp x, LinearEquiv.symm_apply_apply, sq_eq_zero_iff, norm_eq_zero] at hFx

/-- Two continuous `Γ`-periodic functions with identical Fourier coefficients coincide. -/
theorem eq_of_fourierCoeffLattice_eq {f g : ℂ → ℂ} (hfc : Continuous f) (hgc : Continuous g)
    (hfp : IsLatticePeriodic Γ f) (hgp : IsLatticePeriodic Γ g)
    (heq : ∀ k : dualLattice2Pi Γ, fourierCoeffLattice Γ f k = fourierCoeffLattice Γ g k) :
    f = g :=
  sub_eq_zero.mp <| eq_zero_of_fourierCoeffLattice_eq_zero (Γ := Γ) (hfc.sub hgc)
    (fun γ hγ z ↦ by simp only [Pi.sub_apply, hfp γ hγ z, hgp γ hγ z]) fun k ↦ by
      rw [fourierCoeffLattice_sub hfc hgc, heq k, sub_self]

/-- Product convolution theorem (`HasSum` form) for continuous `Γ`-periodic functions. -/
theorem hasSum_fourierCoeffLattice_mul {f g : ℂ → ℂ} (hfc : Continuous f) (hgc : Continuous g)
    (hfp : IsLatticePeriodic Γ f) (hgp : IsLatticePeriodic Γ g) (n : dualLattice2Pi Γ) :
    HasSum (fun k : dualLattice2Pi Γ ↦
        fourierCoeffLattice Γ f k * fourierCoeffLattice Γ g ((n : ℂ) - (k : ℂ)))
      (fourierCoeffLattice Γ (f * g) n) := by
  have := isProbabilityMeasure_haarTorusMeasure; let b := stdBasis Γ
  let F : C(UnitAddTorus (Fin 2), ℂ) := ⟨torusDescent b f, continuous_torusDescent b hfc hfp⟩
  let G : C(UnitAddTorus (Fin 2), ℂ) := ⟨torusDescent b g, continuous_torusDescent b hgc hgp⟩
  let m₀ := (dualLatticeBasis b).equivFun n
  let U : C(UnitAddTorus (Fin 2), ℂ) := star F
  let V : C(UnitAddTorus (Fin 2), ℂ) := UnitAddTorus.mFourier (-m₀) * G
  have hp := UnitAddTorus.hasSum_prod_mFourierCoeff
    (U.toLp 2 haarTorusMeasure ℂ) (V.toLp 2 haarTorusMeasure ℂ)
  have hmU (m : Fin 2 → ℤ) := @UnitAddTorus.mFourierCoeff_toLp (Fin 2) _ U m
  have hmV (m : Fin 2 → ℤ) := @UnitAddTorus.mFourierCoeff_toLp (Fin 2) _ V m
  have hU (m : Fin 2 → ℤ) : conj (UnitAddTorus.mFourierCoeff U m) =
      UnitAddTorus.mFourierCoeff F (-m) := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
    exact integral_congr_ae (.of_forall fun t ↦ by simp [U, smul_eq_mul, UnitAddTorus.mFourier_neg])
  have hV (m : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff V m =
      UnitAddTorus.mFourierCoeff G (m₀ + m) := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (.of_forall fun t ↦
      by simp [V, smul_eq_mul, ← mul_assoc, ← UnitAddTorus.mFourier_add])
  have hUV : ∫ t, conj (U.toLp 2 haarTorusMeasure ℂ t) * V.toLp 2 haarTorusMeasure ℂ t
      ∂haarTorusMeasure = fourierCoeffLattice Γ (f * g) n := by
    have hae : (fun t ↦ conj (U.toLp 2 haarTorusMeasure ℂ t) * V.toLp 2 haarTorusMeasure ℂ t)
        =ᵐ[haarTorusMeasure] fun t ↦ UnitAddTorus.mFourier (-m₀) t • torusDescent b (f * g) t := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarTorusMeasure U,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarTorusMeasure V] with t hUt hVt
      rw [hUt, hVt]; simp [U, V, F, G, torusDescent, smul_eq_mul]; ring
    rw [integral_congr_ae hae, show haarTorusMeasure = volume from
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm,
      ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      ← fourierCoeffLattice_eq_mFourierCoeff_dualBasis b (hfp.mul hgp) n]
  simp only [hmU, hmV, hU, hV, hUV] at hp
  let eqv := (dualLatticeBasis b).equivFun.toEquiv.trans (Equiv.neg (Fin 2 → ℤ))
  refine (eqv.hasSum_iff.mpr hp).congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply]; have h1 : -eqv k = (dualLatticeBasis b).equivFun k := neg_neg _
  rw [h1, show m₀ + eqv k = (dualLatticeBasis b).equivFun (n - k) by simp [eqv, m₀, sub_eq_add_neg]]
  simp only [F, G, ContinuousMap.coe_mk]
  rw [← fourierCoeffLattice_eq_mFourierCoeff_dualBasis b hfp k,
    ← fourierCoeffLattice_eq_mFourierCoeff_dualBasis b hgp (n - k)]; rfl

/-- Product convolution theorem (`tsum` form) for continuous `Γ`-periodic functions. -/
theorem fourierCoeffLattice_mul {f g : ℂ → ℂ} (hfc : Continuous f) (hgc : Continuous g)
    (hfp : IsLatticePeriodic Γ f) (hgp : IsLatticePeriodic Γ g) (n : dualLattice2Pi Γ) :
    fourierCoeffLattice Γ (f * g) n = ∑' k : dualLattice2Pi Γ,
      fourierCoeffLattice Γ f k * fourierCoeffLattice Γ g ((n : ℂ) - (k : ℂ)) :=
  (hasSum_fourierCoeffLattice_mul hfc hgc hfp hgp n).tsum_eq.symm

/-- Directional derivative multiplier: `i ⟪k, v⟫` on `C¹` `Γ`-periodic functions. -/
theorem fourierCoeffLattice_fderiv {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hfp : IsLatticePeriodic Γ f)
    (v : ℂ) {k : ℂ} (hk : k ∈ dualLattice2Pi Γ) :
    fourierCoeffLattice Γ (fun z ↦ _root_.fderiv ℝ f z v) k =
      Complex.I * (⟪k, v⟫ : ℂ) * fourierCoeffLattice Γ f k := by
  let b := stdBasis Γ; let β := b.ofZLatticeBasis ℝ Γ
  let w : Fin 2 → ℝ := β.equivFun v; let k' : dualLattice2Pi Γ := ⟨k, hk⟩
  let n := (dualLatticeBasis b).equivFun k'; set g : ℂ → ℂ := fun z ↦ _root_.fderiv ℝ f z v
  have hgc : Continuous g := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgp : IsLatticePeriodic Γ g := hfp.fderiv v
  have hderiv (u : UnitAddTorus (Fin 2)) :
      HasDerivAt (fun t : ℝ ↦ torusDescent b f (u + fun i ↦ ((t * w i : ℝ) : UnitAddCircle)))
        (torusDescent b g u) 0 := by
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe u
    have hline : (fun t : ℝ ↦ torusDescent b f
        ((fun i ↦ (x i : UnitAddCircle)) + fun i ↦ ((t * w i : ℝ) : UnitAddCircle))) =
        fun t : ℝ ↦ f (β.equivFun.symm x + t • v) := by
      ext t; rw [show ((fun i ↦ (x i : UnitAddCircle)) + fun i ↦ ((t * w i : ℝ) : UnitAddCircle)) =
          fun i ↦ ((x i + t * w i : ℝ) : UnitAddCircle) by ext i; simp, torusDescent_coe b hfp]
      congr 1; change β.equivFun.symm (x + t • w) = β.equivFun.symm x + t • v
      rw [map_add, map_smul, LinearEquiv.symm_apply_apply]
    rw [hline, torusDescent_coe b hgp x]
    have hf0 : HasFDerivAt f (_root_.fderiv ℝ f (β.equivFun.symm x))
        (β.equivFun.symm x + (0 : ℝ) • v) := by
      simpa using (hf.differentiable one_ne_zero (β.equivFun.symm x)).hasFDerivAt
    simpa only [Function.comp_def, id_eq, one_smul, g, β] using hf0.comp_hasDerivAt (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (β.equivFun.symm x))
  rw [show k = (k' : ℂ) from rfl, fourierCoeffLattice_eq_mFourierCoeff_dualBasis b hgp k',
    fourierCoeffLattice_eq_mFourierCoeff_dualBasis b hfp k',
    TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt
      (continuous_torusDescent b hf.continuous hfp) (continuous_torusDescent b hgc hgp) hderiv n,
    smul_eq_mul]; congr 1
  have hv : v = ∑ i : Fin 2, w i • (b i : ℂ) := by
    conv_lhs => rw [← LinearEquiv.symm_apply_apply β.equivFun v]
    rw [Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [b.ofZLatticeBasis_apply ℝ Γ i]
  rw [show ⟪(k' : ℂ), v⟫ = 2 * Real.pi * ∑ i : Fin 2, (n i : ℝ) * w i by
    rw [hv, Fin.sum_univ_two, Fin.sum_univ_two, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_eq_two_pi_mul_dualLatticeBasis_equivFun b k',
      inner_eq_two_pi_mul_dualLatticeBasis_equivFun b k']; dsimp only [n]; ring]; push_cast; ring

/-- Wirtinger `∂_z` multiplier: `(i / 2) * conj k` on `C¹` `Γ`-periodic functions. -/
theorem fourierCoeffLattice_wzDeriv {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hfp : IsLatticePeriodic Γ f)
    {k : ℂ} (hk : k ∈ dualLattice2Pi Γ) :
    fourierCoeffLattice Γ (wzDeriv f) k = Complex.I / 2 * conj k * fourierCoeffLattice Γ f k := by
  have hd (v : ℂ) : Continuous (fun z ↦ _root_.fderiv ℝ f z v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [show wzDeriv f = (2 : ℂ)⁻¹ • ((fun z ↦ _root_.fderiv ℝ f z 1) -
      Complex.I • fun z ↦ _root_.fderiv ℝ f z Complex.I) from funext (wzDeriv_apply f),
    fourierCoeffLattice_smul, fourierCoeffLattice_sub (hd 1) ((hd _).const_smul Complex.I),
    fourierCoeffLattice_smul, fourierCoeffLattice_fderiv hf hfp 1 hk,
    fourierCoeffLattice_fderiv hf hfp Complex.I hk,
    show ⟪k, (1 : ℂ)⟫ = k.re by simp [Complex.inner],
    show ⟪k, Complex.I⟫ = k.im by simp [Complex.inner]]
  apply Complex.ext <;> simp <;> ring

/-- Conjugate Wirtinger `∂_{z̄}` multiplier: `(i / 2) * k` on `C¹` `Γ`-periodic functions. -/
theorem fourierCoeffLattice_wzBarDeriv {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hfp : IsLatticePeriodic Γ f) {k : ℂ} (hk : k ∈ dualLattice2Pi Γ) :
    fourierCoeffLattice Γ (wzBarDeriv f) k = Complex.I / 2 * k * fourierCoeffLattice Γ f k := by
  have hd (v : ℂ) : Continuous (fun z ↦ _root_.fderiv ℝ f z v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [show wzBarDeriv f = (2 : ℂ)⁻¹ • ((fun z ↦ _root_.fderiv ℝ f z 1) +
      Complex.I • fun z ↦ _root_.fderiv ℝ f z Complex.I) from funext (wzBarDeriv_apply f),
    fourierCoeffLattice_smul, fourierCoeffLattice_add (hd 1) ((hd _).const_smul Complex.I),
    fourierCoeffLattice_smul, fourierCoeffLattice_fderiv hf hfp 1 hk,
    fourierCoeffLattice_fderiv hf hfp Complex.I hk,
    show ⟪k, (1 : ℂ)⟫ = k.re by simp [Complex.inner],
    show ⟪k, Complex.I⟫ = k.im by simp [Complex.inner]]
  apply Complex.ext <;> simp <;> ring

/-- Planar Laplacian `Δ f = 4 ∂_z ∂_{z̄} f` on `ℂ → ℂ`. -/
noncomputable def laplacian2D (f : ℂ → ℂ) : ℂ → ℂ := fun z ↦ 4 * wzDeriv (wzBarDeriv f) z

/-- Unfolding lemma for `laplacian2D`. -/
theorem laplacian2D_def (f : ℂ → ℂ) (z : ℂ) :
    laplacian2D f z = 4 * wzDeriv (wzBarDeriv f) z := by rfl

/-- Fourier multiplier `-‖k‖²` of the planar Laplacian on `C²` `Γ`-periodic functions. -/
theorem fourierCoeffLattice_laplacian2D {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f)
    (hfp : IsLatticePeriodic Γ f) {k : ℂ} (hk : k ∈ dualLattice2Pi Γ) :
    fourierCoeffLattice Γ (laplacian2D f) k =
      (-(‖k‖ ^ 2 : ℝ) : ℂ) * fourierCoeffLattice Γ f k := by
  unfold laplacian2D
  rw [fourierCoeffLattice_const_mul,
    fourierCoeffLattice_wzDeriv (contDiff_wzBarDeriv hf (by norm_num)) hfp.wzBarDeriv hk,
    fourierCoeffLattice_wzBarDeriv (hf.of_le (by norm_num)) hfp hk]
  have hck : conj k * k = (‖k‖ ^ 2 : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  calc 4 * (Complex.I / 2 * conj k * (Complex.I / 2 * k * fourierCoeffLattice Γ f k))
      = Complex.I ^ 2 * (conj k * k) * fourierCoeffLattice Γ f k := by ring
    _ = (-(‖k‖ ^ 2 : ℝ) : ℂ) * fourierCoeffLattice Γ f k := by
      rw [Complex.I_sq, hck]; push_cast; ring

/-- Iterated `∂_z²` Fourier multiplier `-(1/4) * (conj k)²` on `C²` `Γ`-periodic functions. -/
theorem fourierCoeffLattice_wzDeriv_two {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f)
    (hfp : IsLatticePeriodic Γ f) {k : ℂ} (hk : k ∈ dualLattice2Pi Γ) :
    fourierCoeffLattice Γ (wzDeriv (wzDeriv f)) k =
      -(1 / 4 : ℂ) * conj k ^ 2 * fourierCoeffLattice Γ f k := by
  rw [fourierCoeffLattice_wzDeriv (contDiff_wzDeriv hf (by norm_num)) hfp.wzDeriv hk,
    fourierCoeffLattice_wzDeriv (hf.of_le (by norm_num)) hfp hk]
  linear_combination (1 / 4 : ℂ) * conj k ^ 2 * fourierCoeffLattice Γ f k * Complex.I_sq

/-- Iterated `∂_{z̄}²` Fourier multiplier `-(1/4) * k²` on `C²` `Γ`-periodic functions. -/
theorem fourierCoeffLattice_wzBarDeriv_two {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f)
    (hfp : IsLatticePeriodic Γ f) {k : ℂ} (hk : k ∈ dualLattice2Pi Γ) :
    fourierCoeffLattice Γ (wzBarDeriv (wzBarDeriv f)) k =
      -(1 / 4 : ℂ) * k ^ 2 * fourierCoeffLattice Γ f k := by
  rw [fourierCoeffLattice_wzBarDeriv (contDiff_wzBarDeriv hf (by norm_num)) hfp.wzBarDeriv hk,
    fourierCoeffLattice_wzBarDeriv (hf.of_le (by norm_num)) hfp hk]
  linear_combination (1 / 4 : ℂ) * k ^ 2 * fourierCoeffLattice Γ f k * Complex.I_sq

/-- Iterated `∂_z³` Fourier multiplier `-(i/8) * (conj k)³` on `C³` `Γ`-periodic functions. -/
theorem fourierCoeffLattice_wzDeriv_three {f : ℂ → ℂ} (hf : ContDiff ℝ 3 f)
    (hfp : IsLatticePeriodic Γ f) {k : ℂ} (hk : k ∈ dualLattice2Pi Γ) :
    fourierCoeffLattice Γ (wzDeriv (wzDeriv (wzDeriv f))) k =
      -(Complex.I / 8) * conj k ^ 3 * fourierCoeffLattice Γ f k := by
  rw [fourierCoeffLattice_wzDeriv (contDiff_wzDeriv (contDiff_wzDeriv hf (m := 2) (by norm_num))
    (by norm_num)) hfp.wzDeriv.wzDeriv hk,
    fourierCoeffLattice_wzDeriv_two (hf.of_le (by norm_num)) hfp hk]; ring

/-- Iterated `∂_{z̄}³` Fourier multiplier `-(i/8) * k³` on `C³` `Γ`-periodic functions. -/
theorem fourierCoeffLattice_wzBarDeriv_three {f : ℂ → ℂ} (hf : ContDiff ℝ 3 f)
    (hfp : IsLatticePeriodic Γ f) {k : ℂ} (hk : k ∈ dualLattice2Pi Γ) :
    fourierCoeffLattice Γ (wzBarDeriv (wzBarDeriv (wzBarDeriv f))) k =
      -(Complex.I / 8) * k ^ 3 * fourierCoeffLattice Γ f k := by
  rw [fourierCoeffLattice_wzBarDeriv (contDiff_wzBarDeriv
    (contDiff_wzBarDeriv hf (m := 2) (by norm_num)) (by norm_num)) hfp.wzBarDeriv.wzBarDeriv hk,
    fourierCoeffLattice_wzBarDeriv_two (hf.of_le (by norm_num)) hfp hk]; ring

/-- For a `C³` `Γ`-periodic function `f`, `‖f̂_k‖ * ‖k‖ ^ j` is summable on `Γ'` for `j ≤ 1`. -/
theorem summable_fourierCoeffLattice_of_contDiff_three {f : ℂ → ℂ} (hf : ContDiff ℝ 3 f)
    (hfp : IsLatticePeriodic Γ f) :
    Summable (fun k : dualLattice2Pi Γ ↦ ‖fourierCoeffLattice Γ f k‖) ∧
      Summable (fun k : dualLattice2Pi Γ ↦ ‖fourierCoeffLattice Γ f k‖ * ‖(k : ℂ)‖) := by
  have hs3 : Summable fun k : dualLattice2Pi Γ ↦
      (‖(k : ℂ)‖ ^ 3 * ‖fourierCoeffLattice Γ f k‖) ^ 2 :=
    ((summable_norm_fourierCoeffLattice_sq (continuous_wzDeriv_three hf)
      hfp.wzDeriv.wzDeriv.wzDeriv).mul_left 64).congr fun k ↦ by
      rw [fourierCoeffLattice_wzDeriv_three hf hfp k.2]
      simp only [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat, norm_pow,
        RCLike.norm_conj]; ring
  have hgen (p : ℕ) (hp : 2 < 2 * p) (hle : p ≤ 3) : Summable fun k : dualLattice2Pi Γ ↦
      ‖fourierCoeffLattice Γ f k‖ * ‖(k : ℂ)‖ ^ (3 - p) := by
    have hp2 := ZLattice.summable_norm_pow_inv (dualLattice2Pi Γ) (2 * p)
      (by rw [finrank_int_lattice_eq_two]; exact hp)
    refine Summable.of_norm_bounded_eventually ((hp2.add hs3).div_const 2) ?_
    filter_upwards [(Set.finite_singleton (0 : dualLattice2Pi Γ)).compl_mem_cofinite] with k hk
    have hk0 : ‖(k : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (ZeroMemClass.coe_eq_zero.not.mpr hk)
    rw [Real.norm_of_nonneg (by positivity)]
    set a : ℝ := ‖k‖⁻¹ ^ p; set b : ℝ := ‖(k : ℂ)‖ ^ 3 * ‖fourierCoeffLattice Γ f k‖
    have hab : ‖fourierCoeffLattice Γ f k‖ * ‖(k : ℂ)‖ ^ (3 - p) = a * b := by
      change _ = ‖(k : ℂ)‖⁻¹ ^ p * (‖(k : ℂ)‖ ^ 3 * _)
      rw [inv_pow, mul_comm ‖fourierCoeffLattice Γ f k‖, ← mul_assoc]
      congr 1; rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero p hk0), ← pow_add, Nat.add_sub_of_le hle]
    have ha2 : a ^ 2 = ‖k‖⁻¹ ^ (2 * p) := by dsimp only [a]; rw [mul_comm 2 p, pow_mul]
    nlinarith [sq_nonneg (a - b)]
  exact ⟨by simpa using hgen 3 (by norm_num) le_rfl,
    by simpa using hgen 2 (by norm_num) (by norm_num)⟩

private theorem dualBasis_norm_equiv (b : Module.Basis (Fin 2) ℤ Γ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : dualLattice2Pi Γ,
      ‖(k : ℂ)‖ ≤ C₁ * ‖(dualLatticeBasis b).equivFun k‖ ∧
        ‖(dualLatticeBasis b).equivFun k‖ ≤ C₂ * ‖(k : ℂ)‖ := by
  let βDual := (dualLatticeBasis b).ofZLatticeBasis ℝ (dualLattice2Pi Γ)
  let E := βDual.equivFun.toContinuousLinearEquiv
  refine ⟨‖(E.symm : (Fin 2 → ℝ) →L[ℝ] ℂ)‖ + 1, ‖(E : ℂ →L[ℝ] (Fin 2 → ℝ))‖ + 1,
    by positivity, by positivity, fun k ↦ ?_⟩
  set n := (dualLatticeBasis b).equivFun k
  have hEk : E (k : ℂ) = fun i ↦ (n i : ℝ) := by
    ext i; change βDual.repr (k : ℂ) i = (n i : ℝ)
    conv_lhs => rw [← (dualLatticeBasis b).sum_equivFun k]
    rw [Submodule.coe_sum, Fin.sum_univ_two, map_add, Finsupp.add_apply]
    simp only [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, map_smul, Finsupp.smul_apply,
      smul_eq_mul]
    have hrepr (j : Fin 2) : βDual.repr (dualLatticeBasis b j : ℂ) = Finsupp.single j 1 := by
      rw [← (dualLatticeBasis b).ofZLatticeBasis_apply ℝ (dualLattice2Pi Γ) j]
      exact βDual.repr_self j
    simp only [hrepr, Finsupp.single_apply]; fin_cases i <;> simp [n]
  have hnorm_eq : ‖E (k : ℂ)‖ = ‖n‖ := by rw [hEk, Pi.norm_def, Pi.norm_def]; congr 1
  exact ⟨by calc ‖(k : ℂ)‖ = ‖E.symm (E (k : ℂ))‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ ‖(E.symm : (Fin 2 → ℝ) →L[ℝ] ℂ)‖ * ‖n‖ := by
          rw [← hnorm_eq]; exact E.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := by nlinarith [norm_nonneg n],
    by calc ‖n‖ = ‖E (k : ℂ)‖ := hnorm_eq.symm
      _ ≤ ‖(E : ℂ →L[ℝ] (Fin 2 → ℝ))‖ * ‖(k : ℂ)‖ := E.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := by nlinarith [norm_nonneg (k : ℂ)]⟩

/-- Rapid polynomial decay of Fourier coefficients of a smooth `Γ`-periodic function. -/
theorem exists_norm_fourierCoeffLattice_le {f : ℂ → ℂ} (hfs : ContDiff ℝ ∞ f)
    (hfp : IsLatticePeriodic Γ f) (N : ℕ) :
    ∃ C : ℝ, ∀ k : dualLattice2Pi Γ,
      ‖fourierCoeffLattice Γ f k‖ ≤ C * ((k.1.re ^ 2 + k.1.im ^ 2 + 1) ^ N)⁻¹ := by
  let b := stdBasis Γ
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound
    (torusDescent_mem_smoothFunctions b hfs hfp) (2 * N)
  obtain ⟨C₁, _, hC₁_pos, _, hnorm⟩ := dualBasis_norm_equiv b
  set A : ℝ := C₁ ^ 2 + 1
  refine ⟨A ^ N * (2 ^ (2 * N + 1) * M), fun k ↦ ?_⟩
  set n := (dualLatticeBasis b).equivFun k
  have hdec := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
    ((contDiff_torusDescent_coe b hfs hfp).of_le (WithTop.coe_le_coe.mpr le_top)) hM n
  rw [← fourierCoeffLattice_eq_mFourierCoeff_dualBasis b hfp k] at hdec
  have hksq : k.1.re ^ 2 + k.1.im ^ 2 + 1 ≤ A * (1 + ‖n‖) ^ 2 := by
    have hsq1 : k.1.re ^ 2 + k.1.im ^ 2 = ‖(k : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsq2 := (pow_le_pow_left₀ (norm_nonneg _) (hnorm k).1 2).trans_eq (by ring :
      (C₁ * ‖n‖) ^ 2 = C₁ ^ 2 * ‖n‖ ^ 2)
    nlinarith [norm_nonneg n, sq_nonneg ‖n‖, sq_nonneg C₁]
  have hpow : (k.1.re ^ 2 + k.1.im ^ 2 + 1) ^ N ≤ A ^ N * (1 + ‖n‖) ^ (2 * N) :=
    (pow_le_pow_left₀ (by positivity) hksq N).trans_eq (by rw [mul_pow, ← pow_mul])
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖fourierCoeffLattice Γ f k‖ * (k.1.re ^ 2 + k.1.im ^ 2 + 1) ^ N
      ≤ ‖fourierCoeffLattice Γ f k‖ * (A ^ N * (1 + ‖n‖) ^ (2 * N)) := by gcongr
    _ = A ^ N * ((1 + ‖n‖) ^ (2 * N) * ‖fourierCoeffLattice Γ f k‖) := by ring
    _ ≤ A ^ N * (2 ^ (2 * N + 1) * M) := by gcongr

/-- Polynomial-weight summability of Fourier coefficients of a smooth `Γ`-periodic function. -/
theorem summable_pow_mul_norm_fourierCoeffLattice {f : ℂ → ℂ} (hfs : ContDiff ℝ ∞ f)
    (hfp : IsLatticePeriodic Γ f) (N : ℕ) :
    Summable (fun k : dualLattice2Pi Γ ↦ ‖(k : ℂ)‖ ^ N * ‖fourierCoeffLattice Γ f k‖) := by
  let b := stdBasis Γ; obtain ⟨C₁, _, hC₁_pos, _, hnorm⟩ := dualBasis_norm_equiv b
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((dualLatticeBasis b).equivFun.toEquiv.summable_iff.mpr
      (TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
        (torusDescent_mem_smoothFunctions b hfs hfp) hC₁_pos.le N))
  have hk1 : ‖(k : ℂ)‖ ^ N ≤ (1 + C₁ * ‖(dualLatticeBasis b).equivFun k‖) ^ N :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith [(hnorm k).1]) N
  refine (mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)).trans_eq ?_
  dsimp only [Function.comp_apply, LinearEquiv.coe_toEquiv]
  rw [fourierCoeffLattice_eq_mFourierCoeff_dualBasis b hfp k, mul_comm]

/-- Pointwise convergence (`HasSum`) of the lattice Fourier series of a `C³` `Γ`-periodic `f`. -/
theorem hasSum_fourierCoeffLattice_of_contDiff_three {f : ℂ → ℂ} (hf : ContDiff ℝ 3 f)
    (hfp : IsLatticePeriodic Γ f) (z : ℂ) :
    HasSum (fun k : dualLattice2Pi Γ ↦ fourierCoeffLattice Γ f k * latticeChar k z) (f z) := by
  let b := stdBasis Γ; let β := b.ofZLatticeBasis ℝ Γ
  let F : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨torusDescent b f, continuous_torusDescent b hf.continuous hfp⟩
  have hF3 : ContDiff ℝ (3 : ℕ) (fun x : Fin 2 → ℝ ↦ F (fun i ↦ (x i : UnitAddCircle))) :=
    contDiff_torusDescent_coe b hf hfp
  have hsum := TauCeti.UnitAddTorus.hasSum_mFourier_series_of_contDiff
    (by decide : Fintype.card (Fin 2) < 3) hF3
  set x : Fin 2 → ℝ := β.equivFun z
  set u : UnitAddTorus (Fin 2) := fun i ↦ (x i : UnitAddCircle)
  have hpt := (ContinuousMap.evalCLM ℂ u).hasSum hsum
  rw [ContinuousMap.evalCLM_apply, show F u = f z by
    change torusDescent b f (fun i ↦ (x i : UnitAddCircle)) = f z
    rw [torusDescent_coe b hfp x, LinearEquiv.symm_apply_apply]] at hpt
  refine ((dualLatticeBasis b).equivFun.toEquiv.hasSum_iff.mpr hpt).congr_fun fun k ↦ ?_
  change fourierCoeffLattice Γ f k * latticeChar k z =
    UnitAddTorus.mFourierCoeff (torusDescent b f) ((dualLatticeBasis b).equivFun k) *
      UnitAddTorus.mFourier ((dualLatticeBasis b).equivFun k) u
  rw [← fourierCoeffLattice_eq_mFourierCoeff_dualBasis b hfp k]; congr 1
  simpa only [β, x, u, LinearEquiv.symm_apply_apply] using
    latticeChar_eq_mFourier_coe b (inner_eq_two_pi_mul_dualLatticeBasis_equivFun b k) x

/-- Pointwise convergence (`HasSum`) of the lattice Fourier series of a smooth `Γ`-periodic `f`. -/
theorem hasSum_fourierCoeffLattice {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hfp : IsLatticePeriodic Γ f)
    (z : ℂ) :
    HasSum (fun k : dualLattice2Pi Γ ↦ fourierCoeffLattice Γ f k * latticeChar k z) (f z) :=
  hasSum_fourierCoeffLattice_of_contDiff_three (hf.of_le (by simp)) hfp z

end WithLattice

/-- Lattice Fourier series synthesized from a coefficient family `c : dualLattice2Pi Γ → ℂ`. -/
noncomputable def latticeFourierSeries (Γ : Submodule ℤ ℂ)
    (c : dualLattice2Pi Γ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : dualLattice2Pi Γ, c k * latticeChar k z

/-- Unfolding lemma for `latticeFourierSeries`. -/
theorem latticeFourierSeries_def (Γ : Submodule ℤ ℂ)
    (c : dualLattice2Pi Γ → ℂ) (z : ℂ) :
    latticeFourierSeries Γ c z = ∑' k : dualLattice2Pi Γ, c k * latticeChar k z := by rfl

/-- Reality of a synthesized series under the parity condition `c (-k) = conj (c k)`. -/
theorem im_latticeFourierSeries_eq_zero {Γ : Submodule ℤ ℂ} {c : dualLattice2Pi Γ → ℂ}
    (hpar : ∀ k : dualLattice2Pi Γ, c (-k) = conj (c k)) (z : ℂ) :
    (latticeFourierSeries Γ c z).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  unfold latticeFourierSeries; rw [Complex.conj_tsum]
  conv_rhs => rw [← (Equiv.neg (dualLattice2Pi Γ)).tsum_eq]
  congr 1 with k
  simp only [Equiv.neg_apply, map_mul, hpar k, Submodule.coe_neg, latticeChar_neg_left]

section WithLattice
variable {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]

/-- Finite-regularity synthesis: if `‖c k‖ * ‖k‖ ^ j` is summable for all `j ≤ m`, then
`latticeFourierSeries Γ c` is `C^m`, `Γ`-periodic, and has Fourier coefficients equal to `c`. -/
theorem contDiff_nat_latticeFourierSeries {m : ℕ} {c : dualLattice2Pi Γ → ℂ}
    (hc : ∀ j ≤ m, Summable (fun k : dualLattice2Pi Γ ↦ ‖c k‖ * ‖(k : ℂ)‖ ^ j)) :
    ContDiff ℝ m (latticeFourierSeries Γ c) ∧
      IsLatticePeriodic Γ (latticeFourierSeries Γ c) ∧
      ∀ k : dualLattice2Pi Γ, fourierCoeffLattice Γ (latticeFourierSeries Γ c) k = c k := by
  let b := stdBasis Γ; let β := b.ofZLatticeBasis ℝ Γ; let eqv := (dualLatticeBasis b).equivFun
  obtain ⟨_, C₂, _, _, hnorm⟩ := dualBasis_norm_equiv b
  let c' : (Fin 2 → ℤ) → ℂ := fun n ↦ c (eqv.symm n)
  have hc' (j : ℕ) (hj : j ≤ m) : Summable (fun n : Fin 2 → ℤ ↦ ‖c' n‖ * ‖n‖ ^ j) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((eqv.symm.toEquiv.summable_iff.mpr (hc j hj)).mul_left (C₂ ^ j))
    have hn : ‖n‖ ≤ C₂ * ‖(eqv.symm n : ℂ)‖ := by
      have h := (hnorm (eqv.symm n)).2
      rwa [show (dualLatticeBasis b).equivFun (eqv.symm n) = n from eqv.apply_symm_apply n] at h
    calc ‖c' n‖ * ‖n‖ ^ j ≤ ‖c (eqv.symm n)‖ * (C₂ * ‖(eqv.symm n : ℂ)‖) ^ j := by gcongr
      _ = C₂ ^ j * (‖c (eqv.symm n)‖ * ‖(eqv.symm n : ℂ)‖ ^ j) := by ring
  let G : UnitAddTorus (Fin 2) → ℂ := fun u ↦ ∑' n : Fin 2 → ℤ, c' n • UnitAddTorus.mFourier n u
  have hG_cm : ContDiff ℝ m (fun x : Fin 2 → ℝ ↦ G (fun i ↦ (x i : UnitAddCircle))) := by
    refine contDiff_tsum (N := (m : ℕ∞))
      (fun n ↦ ((TauCeti.UnitAddTorus.contDiff_mFourier_coe n).const_smul (c' n)).of_le
        (WithTop.coe_le_coe.mpr le_top))
      (v := fun j n ↦ ‖c' n‖ * (2 * Real.pi * Fintype.card (Fin 2) * ‖n‖) ^ j)
      (fun j hj ↦ ((hc' j (Nat.cast_le.mp hj)).mul_left
        ((2 * Real.pi * Fintype.card (Fin 2)) ^ j)).congr fun n ↦ by ring)
      fun j n x _ ↦ ?_
    rw [iteratedFDeriv_const_smul_apply'
      ((TauCeti.UnitAddTorus.contDiff_mFourier_coe n).contDiffAt.of_le
        (WithTop.coe_le_coe.mpr le_top)), norm_smul]
    exact mul_le_mul_of_nonneg_left
      (TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_le n j x) (norm_nonneg _)
  have hper : IsLatticePeriodic Γ (latticeFourierSeries Γ c) := fun γ hγ z ↦ by
    simp only [latticeFourierSeries]; congr 1 with k; rw [isLatticePeriodic_latticeChar k.2 γ hγ z]
  have heq_G (z : ℂ) : latticeFourierSeries Γ c z =
      G (fun i ↦ (β.equivFun z i : UnitAddCircle)) := by
    simp only [latticeFourierSeries, G, ← eqv.toEquiv.tsum_eq]; congr 1 with k
    have hchr := latticeChar_eq_mFourier_coe b
      (inner_eq_two_pi_mul_dualLatticeBasis_equivFun b k) (β.equivFun z)
    rw [LinearEquiv.symm_apply_apply] at hchr
    rw [show c' (eqv.toEquiv k) = c k by dsimp [c']; rw [eqv.symm_apply_apply], smul_eq_mul, hchr]
    rfl
  refine ⟨by rw [show latticeFourierSeries Γ c =
      (fun x : Fin 2 → ℝ ↦ G (fun i ↦ (x i : UnitAddCircle))) ∘
        β.equivFun.toContinuousLinearEquiv from funext heq_G]
             exact hG_cm.comp β.equivFun.toContinuousLinearEquiv.contDiff, hper, fun k ↦ ?_⟩
  have htd : torusDescent b (latticeFourierSeries Γ c) = G := by
    ext u; obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe u
    rw [torusDescent_coe b hper x, heq_G, LinearEquiv.apply_symm_apply]
  rw [fourierCoeffLattice_eq_mFourierCoeff_dualBasis b hper k, htd,
    TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier (by simpa using hc' 0 (Nat.zero_le m))]
  dsimp only [c']; exact eqv.symm_apply_apply k |>.symm ▸ rfl

/-- Smooth synthesis: if `‖c k‖ * ‖k‖ ^ N` is summable for every `N`, then
`latticeFourierSeries Γ c` is `C^∞`, `Γ`-periodic, and has Fourier coefficients equal to `c`. -/
theorem smooth_synthesis_of_summable {c : dualLattice2Pi Γ → ℂ}
    (hc : ∀ N : ℕ, Summable (fun k : dualLattice2Pi Γ ↦ ‖c k‖ * ‖(k : ℂ)‖ ^ N)) :
    ContDiff ℝ ∞ (latticeFourierSeries Γ c) ∧
      IsLatticePeriodic Γ (latticeFourierSeries Γ c) ∧
      ∀ k : dualLattice2Pi Γ, fourierCoeffLattice Γ (latticeFourierSeries Γ c) k = c k :=
  ⟨contDiff_infty.mpr fun _ ↦ (contDiff_nat_latticeFourierSeries fun j _ ↦ hc j).1,
    (contDiff_nat_latticeFourierSeries (m := 0) fun j _ ↦ hc j).2⟩

end WithLattice

/-! ### Spectrum and one-dimensional periodic functions -/

/-- The spectrum of `f : ℂ → ℂ` with respect to `Γ`: dual lattice nodes `k ∈ Γ'` with `f̂_k ≠ 0`. -/
def latticeSpectrum (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (f : ℂ → ℂ) :
    Set ℂ := {k ∈ dualLattice2Pi Γ | fourierCoeffLattice Γ f k ≠ 0}

/-- Unfolding lemma for `latticeSpectrum`. -/
theorem latticeSpectrum_def (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (f : ℂ → ℂ) : latticeSpectrum Γ f = {k ∈ dualLattice2Pi Γ | fourierCoeffLattice Γ f k ≠ 0} := by
  rfl

/-- A real `Γ`-periodic function `lam : ℂ → ℝ` is a one-dimensional periodic profile if it has the
form `lam(x + i y) = μ(α x + β y)` for some smooth `μ : ℝ → ℝ` and `(α, β) ∈ ℝ²`. -/
def IsOneDimensionalPeriodic (Γ : Submodule ℤ ℂ) (lam : ℂ → ℝ) : Prop :=
  IsLatticePeriodic Γ lam ∧
    ∃ (μ : ℝ → ℝ) (α β : ℝ), ContDiff ℝ ∞ μ ∧ ∀ z : ℂ, lam z = μ (α * z.re + β * z.im)

/-- Unfolding lemma for `IsOneDimensionalPeriodic`. -/
theorem isOneDimensionalPeriodic_def (Γ : Submodule ℤ ℂ) (lam : ℂ → ℝ) :
    IsOneDimensionalPeriodic Γ lam =
      (IsLatticePeriodic Γ lam ∧
        ∃ (μ : ℝ → ℝ) (α β : ℝ), ContDiff ℝ ∞ μ ∧ ∀ z : ℂ, lam z = μ (α * z.re + β * z.im)) := by
  rfl

/-- Characterization of `IsOneDimensionalPeriodic`. -/
@[simp, grind =]
theorem isOneDimensionalPeriodic_iff {Γ : Submodule ℤ ℂ} {lam : ℂ → ℝ} :
    IsOneDimensionalPeriodic Γ lam ↔
      IsLatticePeriodic Γ lam ∧
        ∃ (μ : ℝ → ℝ) (α β : ℝ), ContDiff ℝ ∞ μ ∧ ∀ z : ℂ, lam z = μ (α * z.re + β * z.im) := by
  rfl

section WithLattice
variable {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]

/-- Membership characterization of `latticeSpectrum`. -/
@[simp, grind =]
theorem mem_latticeSpectrum_iff {f : ℂ → ℂ} {k : ℂ} :
    k ∈ latticeSpectrum Γ f ↔ k ∈ dualLattice2Pi Γ ∧ fourierCoeffLattice Γ f k ≠ 0 := by rfl

/-- Spectral characterization of one-dimensional periodic profiles: a smooth `Γ`-periodic real
function is one-dimensional if and only if its Fourier spectrum lies in a `1`-dimensional real
subspace of `ℂ`. -/
theorem isOneDimensionalPeriodic_iff_spectrum_subset_line {lam : ℂ → ℝ}
    (hSmooth : ContDiff ℝ ∞ lam) (hPer : IsLatticePeriodic Γ lam) :
    IsOneDimensionalPeriodic Γ lam ↔
      ∃ L : Submodule ℝ ℂ,
        Module.finrank ℝ L = 1 ∧ latticeSpectrum Γ (fun z ↦ (lam z : ℂ)) ⊆ (L : Set ℂ) := by
  set Λ : ℂ → ℂ := fun z ↦ (lam z : ℂ)
  have hΛ_sm : ContDiff ℝ ∞ Λ := Complex.ofRealCLM.contDiff.comp hSmooth
  have hΛ_per : IsLatticePeriodic Γ Λ := hPer.ofReal
  constructor
  · rintro ⟨-, μ, α, β, -, hlam⟩
    by_cases hαβ : α = 0 ∧ β = 0
    · refine ⟨ℝ ∙ (1 : ℂ), finrank_span_singleton one_ne_zero, fun k hk ↦ ?_⟩
      obtain ⟨_, hkne⟩ := mem_latticeSpectrum_iff.mp hk
      rw [show Λ = fun _ ↦ (μ 0 : ℂ) by ext z; simp [Λ, hlam z, hαβ.1, hαβ.2]] at hkne
      by_cases hk0 : k = 0
      · simp [hk0]
      · exact (hkne (fourierCoeffLattice_const_of_ne_zero Γ _ hk0)).elim
    · set η : ℂ := (α : ℂ) + Complex.I * β
      have hη : η ≠ 0 := fun h0 ↦ hαβ ⟨by simpa [η] using congrArg Complex.re h0,
        by simpa [η] using congrArg Complex.im h0⟩
      refine ⟨ℝ ∙ η, finrank_span_singleton hη, fun k hk ↦ ?_⟩
      obtain ⟨hk_mem, hkne⟩ := mem_latticeSpectrum_iff.mp hk
      set v : ℂ := (-β : ℂ) + Complex.I * α
      have hfd0 (z : ℂ) : _root_.fderiv ℝ Λ z v = 0 := by
        have hf0 : HasFDerivAt Λ (_root_.fderiv ℝ Λ z) (z + (0 : ℝ) • v) := by
          simpa using (hΛ_sm.differentiable (by simp) z).hasFDerivAt
        have hd1 : HasDerivAt (fun t : ℝ ↦ Λ (z + t • v)) (_root_.fderiv ℝ Λ z v) 0 := by
          simpa only [Function.comp_def, id_eq, one_smul] using
            hf0.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z)
        rw [show (fun t : ℝ ↦ Λ (z + t • v)) = fun _ ↦ Λ z by
          ext t; simp only [Λ, hlam]; congr 2; simp [v]; ring] at hd1
        exact hd1.unique (hasDerivAt_const 0 (Λ z))
      have hcf := fourierCoeffLattice_fderiv (hΛ_sm.of_le (by simp)) hΛ_per v hk_mem
      simp only [hfd0, Pi.zero_def.symm, fourierCoeffLattice_zero] at hcf
      have hinner0 : ⟪k, v⟫ = 0 :=
        (mul_eq_zero.mp hcf.symm).elim
          (fun hIv ↦ Complex.ofReal_eq_zero.mp
            ((mul_eq_zero.mp hIv).resolve_left Complex.I_ne_zero))
          fun hc0 ↦ (hkne hc0).elim
      have hrel : -β * k.re + α * k.im = 0 := by simpa [Complex.inner, v] using hinner0
      have hsq_pos : 0 < α ^ 2 + β ^ 2 := by
        by_contra hle; exact hαβ ⟨by nlinarith [sq_nonneg α, sq_nonneg β],
          by nlinarith [sq_nonneg α, sq_nonneg β]⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      set r : ℝ := (α * k.re + β * k.im) / (α ^ 2 + β ^ 2)
      refine ⟨r, Complex.ext ?_ ?_⟩
      · rw [show (r • η).re = r * α by simp [real_smul, η], show r = _ from rfl,
          div_mul_eq_mul_div, div_eq_iff hsq_pos.ne']; linear_combination β * hrel
      · rw [show (r • η).im = r * β by simp [real_smul, η], show r = _ from rfl,
          div_mul_eq_mul_div, div_eq_iff hsq_pos.ne']; linear_combination -α * hrel
  · rintro ⟨L, hL1, hSpec⟩
    obtain ⟨w₀, hw₀_ne, hw₀_span⟩ := finrank_eq_one_iff'.mp hL1
    have hw_ne : (w₀ : ℂ) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hw₀_ne
    set u : ℂ := ‖(w₀ : ℂ)‖⁻¹ • (w₀ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have hns := Complex.normSq_eq_norm_sq u
      rw [Complex.normSq_apply, hu_norm, one_pow] at hns; linear_combination hns
    set v : ℂ := Complex.I * u
    have hL_orth : ∀ k ∈ L, ⟪k, v⟫ = 0 := fun k hkL ↦ by
      obtain ⟨c, hc⟩ := hw₀_span ⟨k, hkL⟩
      have hc' : c • (w₀ : ℂ) = k := congrArg Subtype.val hc
      have hku : k = (c * ‖(w₀ : ℂ)‖) • u := by
        rw [← hc']; dsimp only [u]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), mul_one]
      rw [hku, real_inner_smul_left, show ⟪u, v⟫ = 0 by simp [Complex.inner, v]; ring, mul_zero]
    have hfd_zero : (fun z : ℂ ↦ _root_.fderiv ℝ Λ z v) = 0 :=
      eq_zero_of_fourierCoeffLattice_eq_zero
        (((hΛ_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv
          one_ne_zero).clm_apply continuous_const) (hΛ_per.fderiv v) fun k ↦ by
        rw [fourierCoeffLattice_fderiv (hΛ_sm.of_le (by simp)) hΛ_per v k.2]
        by_cases hck : fourierCoeffLattice Γ Λ k = 0
        · simp [hck]
        · simp [hL_orth (k : ℂ) (hSpec (mem_latticeSpectrum_iff.mpr ⟨k.2, hck⟩))]
    refine ⟨hPer, fun t : ℝ ↦ lam (t • u), u.re, u.im,
      hSmooth.comp (contDiff_id.smul contDiff_const), fun z ↦ ?_⟩
    set t₀ : ℝ := u.re * z.re + u.im * z.im; set s₀ : ℝ := -u.im * z.re + u.re * z.im
    have hdecomp : t₀ • u + s₀ • v = z := by
      apply Complex.ext <;> simp [real_smul, v, t₀, s₀]
      · linear_combination z.re * hu_sq
      · linear_combination z.im * hu_sq
    let φ : ℝ → ℂ := fun s ↦ Λ (t₀ • u + s • v)
    have hφ_deriv (s : ℝ) : HasDerivAt φ 0 s := by
      have h0 : _root_.fderiv ℝ Λ (t₀ • u + s • v) v = 0 := congrFun hfd_zero _
      simpa only [Function.comp_def, id_eq, one_smul, φ, h0] using
        (hΛ_sm.differentiable (by simp) (t₀ • u + s • v)).hasFDerivAt.comp_hasDerivAt s
          (((hasDerivAt_id s).smul_const v).const_add (t₀ • u))
    have hφ_eq : φ s₀ = φ 0 := is_const_of_deriv_eq_zero (fun s ↦ (hφ_deriv s).differentiableAt)
      (fun s ↦ (hφ_deriv s).deriv) s₀ 0
    simp only [φ, zero_smul, add_zero, hdecomp, Λ] at hφ_eq
    exact Complex.ofReal_injective hφ_eq

end WithLattice

end Papers.arxiv_2011_09603
