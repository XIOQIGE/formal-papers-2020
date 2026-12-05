module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Deep Sarkar, "Boundary behaviour of
   the Span metric and its higher-order curvatures", arXiv:2011.15022 (v1),
   https://arxiv.org/abs/2011.15022v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.Primitive

/-!
# Dirichlet Space, Reduced Bergman Kernel, and the Span Metric

This module formalizes under standard Lean axioms the Hilbert-space and reproducing-kernel
foundations of the span metric on planar domains from Amar Deep Sarkar, *Boundary behaviour of
the Span metric and its higher-order curvatures* (`arXiv:2011.15022v1`):

1. **Dirichlet space and exact Bergman subspace**: `MemDirichlet`, `MemPointedDirichlet`,
   `dirichletIntegral`, `dirichletInner`, the closed subspace `exactBergmanSubspace D` of exact
   holomorphic derivatives in `Lp ℂ 2 (volume.restrict D)`, the pointed Hilbert carrier
   `DirichletSpace D ζ`, the linear isometric equivalence `dirichletDerivEquiv`, and boundedness
   of derivative evaluation.
2. **Reduced Bergman kernel and reproducing kernel**: `reducedBergmanKernel`,
   `dirichletReproducingKernel`, holomorphy in the first variable, anti-holomorphy in the second
   variable, reproducing and self-reproducing identities, Hermitian symmetry, diagonal positivity
   on bounded open domains, Cauchy–Schwarz inequality, biholomorphic transformation law, and
   agreement with the full Bergman space on simply connected open sets.
3. **Span metric**: `spanMetric`, nonnegativity, domain monotonicity, conformal pullback
   invariance, positivity on bounded domains, and the diagonal kernel identity
   `s_D(z) = π \tilde{K}_D(z, z)`.

Explicit closed-form evaluations on model domains, conformal-radius comparison, bivariate
analyticity and smoothness of `spanMetric`, and Carathéodory–Kobayashi comparison bounds are
established in `Papers.arxiv_2011_15022.SpanMetricModels`.

## Main declarations

* `Papers.arxiv_2011_15022.MemDirichlet`, `Papers.arxiv_2011_15022.MemPointedDirichlet`,
  `Papers.arxiv_2011_15022.dirichletIntegral`, `Papers.arxiv_2011_15022.dirichletInner`.
* `Papers.arxiv_2011_15022.exactBergmanSubspace`,
  `Papers.arxiv_2011_15022.isClosed_exactBergmanSubspace`,
  `Papers.arxiv_2011_15022.DirichletSpace`, `Papers.arxiv_2011_15022.dirichletDerivEquiv`.
* `Papers.arxiv_2011_15022.reducedBergmanKernel`,
  `Papers.arxiv_2011_15022.dirichletReproducingKernel`,
  `Papers.arxiv_2011_15022.reducedBergmanKernel_biholomorph`,
  `Papers.arxiv_2011_15022.exactBergmanSubspace_eq_bergmanSpace`.
* `Papers.arxiv_2011_15022.spanMetric`, `Papers.arxiv_2011_15022.spanMetric_anti`,
  `Papers.arxiv_2011_15022.spanMetric_pullback`,
  `Papers.arxiv_2011_15022.spanMetric_eq_pi_mul_reducedBergmanKernel`.

## Source correspondence

* `main.tex`, Section 1 (lines 200–256) and Section 3
  (lines 555–576).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Interval

namespace Papers.arxiv_2011_15022

/-! ### 1. Dirichlet Space and Exact Bergman Subspace -/

/-- Unpointed Dirichlet membership: `f` is holomorphic on `D` and `deriv f` belongs to
`L²(D, dA)`. -/
def MemDirichlet (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f D ∧
    MeasureTheory.MemLp (deriv f) 2 (MeasureTheory.volume.restrict D)

/-- Definitional expansion of `MemDirichlet`. -/
theorem memDirichlet_def (D : Set ℂ) (f : ℂ → ℂ) :
    MemDirichlet D f ↔
      DifferentiableOn ℂ f D ∧
        MeasureTheory.MemLp (deriv f) 2 (MeasureTheory.volume.restrict D) := Iff.rfl

/-- Simp characterization of `MemDirichlet`. -/
@[simp, grind =]
theorem memDirichlet_iff {D : Set ℂ} {f : ℂ → ℂ} :
    MemDirichlet D f ↔
      DifferentiableOn ℂ f D ∧
        MeasureTheory.MemLp (deriv f) 2 (MeasureTheory.volume.restrict D) := Iff.rfl

/-- Complex differentiability on `D` of a function satisfying `MemDirichlet D f`. -/
theorem MemDirichlet.differentiableOn {D : Set ℂ} {f : ℂ → ℂ} (hf : MemDirichlet D f) :
    DifferentiableOn ℂ f D := hf.1

/-- `L²` integrability of `deriv f` on `D` for a function satisfying `MemDirichlet D f`. -/
theorem MemDirichlet.memLp_deriv {D : Set ℂ} {f : ℂ → ℂ} (hf : MemDirichlet D f) :
    MemLp (deriv f) 2 (volume.restrict D) := hf.2

/-- Square-integrability of `‖deriv f ·‖` on `D` for `MemDirichlet D f`. -/
theorem MemDirichlet.integrableOn_norm_deriv_sq {D : Set ℂ} {f : ℂ → ℂ}
    (hf : MemDirichlet D f) : IntegrableOn (fun z ↦ ‖deriv f z‖ ^ 2) D volume :=
  (memLp_two_iff_integrable_sq_norm hf.2.aestronglyMeasurable).mp hf.2

/-- The zero function belongs to the Dirichlet class on `D`. -/
theorem MemDirichlet.zero (D : Set ℂ) : MemDirichlet D 0 :=
  ⟨differentiableOn_const 0, by
    have h0 : deriv (0 : ℂ → ℂ) = 0 := funext fun _ ↦ deriv_const _ (0 : ℂ)
    rw [h0]; exact MemLp.zero⟩

/-- Every constant function belongs to the Dirichlet class on `D`. -/
theorem MemDirichlet.const (D : Set ℂ) (c : ℂ) : MemDirichlet D (fun _ ↦ c) :=
  ⟨differentiableOn_const c, by
    have hc : deriv (fun _ : ℂ ↦ c) = 0 := funext fun _ ↦ deriv_const _ c
    rw [hc]; exact MemLp.zero⟩

/-- Negation preserves `MemDirichlet`. -/
theorem MemDirichlet.neg {D : Set ℂ} {f : ℂ → ℂ} (hf : MemDirichlet D f) :
    MemDirichlet D (-f) := by
  refine ⟨hf.1.neg, ?_⟩
  have hneg : deriv (-f) = -deriv f := funext fun _ ↦ deriv.neg
  rw [hneg]; exact hf.2.neg

/-- Complex scalar multiplication preserves `MemDirichlet`. -/
theorem MemDirichlet.const_smul {D : Set ℂ} {f : ℂ → ℂ} (c : ℂ) (hf : MemDirichlet D f) :
    MemDirichlet D (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  have hsmul : deriv (c • f) = c • deriv f := funext fun _ ↦ deriv_const_smul_field c f
  rw [hsmul]; exact hf.2.const_smul c

/-- Subtracting a constant preserves `MemDirichlet`. -/
theorem MemDirichlet.sub_const {D : Set ℂ} {f : ℂ → ℂ} (hf : MemDirichlet D f) (c : ℂ) :
    MemDirichlet D (fun z ↦ f z - c) := by
  refine ⟨hf.1.sub_const c, ?_⟩
  have hsub : deriv (fun z ↦ f z - c) = deriv f := funext fun _ ↦ deriv_sub_const c
  rw [hsub]; exact hf.2

/-- Adding a constant preserves `MemDirichlet`. -/
theorem MemDirichlet.add_const {D : Set ℂ} {f : ℂ → ℂ} (hf : MemDirichlet D f) (c : ℂ) :
    MemDirichlet D (fun z ↦ f z + c) := by
  refine ⟨hf.1.add_const c, ?_⟩
  have hadd : deriv (fun z ↦ f z + c) = deriv f := funext fun _ ↦ deriv_add_const c
  rw [hadd]; exact hf.2

/-- Closure of `MemDirichlet` under addition on an open set `D`. -/
theorem MemDirichlet.add {D : Set ℂ} {f g : ℂ → ℂ} (hDo : IsOpen D)
    (hf : MemDirichlet D f) (hg : MemDirichlet D g) : MemDirichlet D (f + g) := by
  refine ⟨hf.1.add hg.1, MemLp.ae_eq ?_ (hf.2.add hg.2)⟩
  filter_upwards [ae_restrict_mem hDo.measurableSet] with z hz
  exact (deriv_add (hf.1.differentiableAt (hDo.mem_nhds hz))
    (hg.1.differentiableAt (hDo.mem_nhds hz))).symm

/-- Closure of `MemDirichlet` under subtraction on an open set `D`. -/
theorem MemDirichlet.sub {D : Set ℂ} {f g : ℂ → ℂ} (hDo : IsOpen D)
    (hf : MemDirichlet D f) (hg : MemDirichlet D g) : MemDirichlet D (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hDo hg.neg

/-- Restriction of `MemDirichlet` to a subset `D₁ ⊆ D₂`. -/
theorem MemDirichlet.mono {D₁ D₂ : Set ℂ} {f : ℂ → ℂ} (hsub : D₁ ⊆ D₂)
    (hf : MemDirichlet D₂ f) : MemDirichlet D₁ f :=
  ⟨hf.1.mono hsub, hf.2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩

/-- Congruence of `MemDirichlet` under `EqOn` on an open set `D`. -/
theorem MemDirichlet.congr {D : Set ℂ} {f g : ℂ → ℂ} (hDo : IsOpen D) (heq : EqOn f g D)
    (hf : MemDirichlet D f) : MemDirichlet D g := by
  refine ⟨hf.1.congr heq.symm, MemLp.ae_eq ?_ hf.2⟩
  filter_upwards [ae_restrict_mem hDo.measurableSet] with z hz
  exact (heq.eventuallyEq_of_mem (hDo.mem_nhds hz)).deriv_eq

/-- Biholomorphic pullback invariance of `MemDirichlet`. -/
theorem MemDirichlet.comp_biholomorph {D₁ D₂ : Set ℂ} {φ f : ℂ → ℂ}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hφ : DifferentiableOn ℂ φ D₁)
    (hbij : BijOn φ D₁ D₂) (hf : MemDirichlet D₂ f) :
    MemDirichlet D₁ (f ∘ φ) := by
  refine ⟨hf.1.comp hφ hbij.mapsTo, ?_⟩
  have hmeas : AEStronglyMeasurable (deriv (f ∘ φ)) (volume.restrict D₁) :=
    (measurable_deriv (f ∘ φ)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint₂ : IntegrableOn (fun w ↦ ‖deriv f w‖ ^ 2) (φ '' D₁) volume := by
    rw [hbij.image_eq]; exact hf.integrableOn_norm_deriv_sq
  have hint₁ := (TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
    (fun z hz ↦ hφ.differentiableAt (hD₁.mem_nhds hz)) hD₁.measurableSet hbij.injOn
    (fun w ↦ ‖deriv f w‖ ^ 2)).mp hint₂
  refine hint₁.congr_fun (fun z hz ↦ ?_) hD₁.measurableSet
  have hdφ : DifferentiableAt ℂ φ z := hφ.differentiableAt (hD₁.mem_nhds hz)
  have hdf : DifferentiableAt ℂ f (φ z) := hf.1.differentiableAt (hD₂.mem_nhds (hbij.mapsTo hz))
  dsimp only; rw [deriv_comp z hdf hdφ, norm_mul, mul_pow, smul_eq_mul, mul_comm]

/-- Pointed Dirichlet membership at `ζ`: `MemDirichlet D f` together with `f ζ = 0`. -/
def MemPointedDirichlet (D : Set ℂ) (ζ : ℂ) (f : ℂ → ℂ) : Prop :=
  MemDirichlet D f ∧ f ζ = 0

/-- Definitional expansion of `MemPointedDirichlet`. -/
theorem memPointedDirichlet_def (D : Set ℂ) (ζ : ℂ) (f : ℂ → ℂ) :
    MemPointedDirichlet D ζ f ↔ MemDirichlet D f ∧ f ζ = 0 := Iff.rfl

/-- Simp characterization of `MemPointedDirichlet`. -/
@[simp, grind =]
theorem memPointedDirichlet_iff {D : Set ℂ} {ζ : ℂ} {f : ℂ → ℂ} :
    MemPointedDirichlet D ζ f ↔ MemDirichlet D f ∧ f ζ = 0 := Iff.rfl

/-- The Dirichlet energy `∫ z in D, ‖deriv f z‖ ^ 2` of `f` on `D`. -/
@[expose] noncomputable def dirichletIntegral (D : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  ∫ z in D, ‖deriv f z‖ ^ 2

/-- Definitional expansion of `dirichletIntegral`. -/
theorem dirichletIntegral_def (D : Set ℂ) (f : ℂ → ℂ) :
    dirichletIntegral D f = ∫ z in D, ‖deriv f z‖ ^ 2 := rfl

/-- The sesquilinear Dirichlet pairing `∫ z in D, deriv f z * conj (deriv g z)` on `D`. -/
@[expose] noncomputable def dirichletInner (D : Set ℂ) (f g : ℂ → ℂ) : ℂ :=
  ∫ z in D, deriv f z * starRingEnd ℂ (deriv g z)

/-- Definitional expansion of `dirichletInner`. -/
theorem dirichletInner_def (D : Set ℂ) (f g : ℂ → ℂ) :
    dirichletInner D f g = ∫ z in D, deriv f z * starRingEnd ℂ (deriv g z) := rfl

/-- Nonnegativity of `dirichletIntegral D f`. -/
theorem dirichletIntegral_nonneg (D : Set ℂ) (f : ℂ → ℂ) : 0 ≤ dirichletIntegral D f :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp] theorem dirichletIntegral_zero (D : Set ℂ) : dirichletIntegral D 0 = 0 := by
  simp [dirichletIntegral_def]

/-- Homogeneous quadratic scaling of `dirichletIntegral` under complex scalar multiplication. -/
theorem dirichletIntegral_const_smul (D : Set ℂ) (c : ℂ) (f : ℂ → ℂ) :
    dirichletIntegral D (c • f) = ‖c‖ ^ 2 * dirichletIntegral D f := by
  rw [dirichletIntegral_def, dirichletIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change ‖deriv (c • f) z‖ ^ 2 = ‖c‖ ^ 2 * ‖deriv f z‖ ^ 2
  rw [deriv_const_smul_field c f, norm_smul, mul_pow]

/-- Translation invariance of `dirichletIntegral` under subtracting a constant. -/
theorem dirichletIntegral_sub_const (D : Set ℂ) (f : ℂ → ℂ) (c : ℂ) :
    dirichletIntegral D (fun z ↦ f z - c) = dirichletIntegral D f := by
  simp [dirichletIntegral_def, deriv_sub_const]

/-- Under `MemDirichlet D f`, `dirichletIntegral D f` equals the squared `L²` norm of `deriv f`. -/
theorem dirichletIntegral_eq_eLpNorm_sq {D : Set ℂ} {f : ℂ → ℂ} (hf : MemDirichlet D f) :
    dirichletIntegral D f =
      (MeasureTheory.eLpNorm (deriv f) 2 (MeasureTheory.volume.restrict D)).toReal ^ 2 := by
  have hnorm : ‖hf.2.toLp (deriv f)‖ =
      (eLpNorm (deriv f) 2 (volume.restrict D)).toReal := Lp.norm_toLp _ hf.2
  rw [← hnorm, norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def, dirichletIntegral_def]
  rw [← RCLike.reCLM_apply, ← RCLike.reCLM.integral_comp_comm
    (L2.integrable_inner (𝕜 := ℂ) (hf.2.toLp (deriv f)) (hf.2.toLp (deriv f)))]
  refine integral_congr_ae ?_
  filter_upwards [hf.2.coeFn_toLp] with z hz
  change ‖deriv f z‖ ^ 2 = RCLike.re ⟪(hf.2.toLp (deriv f) : ℂ → ℂ) z,
    (hf.2.toLp (deriv f) : ℂ → ℂ) z⟫_ℂ
  rw [hz, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_re _

/-- Conformal invariance of `dirichletIntegral` under biholomorphic maps. -/
theorem dirichletIntegral_comp_biholomorph {D₁ D₂ : Set ℂ} {φ : ℂ → ℂ}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hφ : DifferentiableOn ℂ φ D₁)
    (hbij : BijOn φ D₁ D₂) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f D₂) :
    dirichletIntegral D₁ (f ∘ φ) = dirichletIntegral D₂ f := by
  rw [dirichletIntegral_def, dirichletIntegral_def, ← hbij.image_eq,
    TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
      (fun z hz ↦ hφ.differentiableAt (hD₁.mem_nhds hz)) hD₁.measurableSet hbij.injOn]
  refine setIntegral_congr_fun hD₁.measurableSet fun z hz ↦ ?_
  have hdφ : DifferentiableAt ℂ φ z := hφ.differentiableAt (hD₁.mem_nhds hz)
  have hdf : DifferentiableAt ℂ f (φ z) := hf.differentiableAt (hD₂.mem_nhds (hbij.mapsTo hz))
  rw [deriv_comp z hdf hdφ, norm_mul, mul_pow, smul_eq_mul, mul_comm]

/-- Conformal invariance of `dirichletInner` under biholomorphic maps. -/
theorem dirichletInner_comp_biholomorph {D₁ D₂ : Set ℂ} {φ f g : ℂ → ℂ}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hφ : DifferentiableOn ℂ φ D₁)
    (hbij : BijOn φ D₁ D₂) (hf : DifferentiableOn ℂ f D₂) (hg : DifferentiableOn ℂ g D₂) :
    dirichletInner D₁ (f ∘ φ) (g ∘ φ) = dirichletInner D₂ f g := by
  rw [dirichletInner_def, dirichletInner_def, ← hbij.image_eq,
    TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
      (fun z hz ↦ hφ.differentiableAt (hD₁.mem_nhds hz)) hD₁.measurableSet hbij.injOn]
  refine setIntegral_congr_fun hD₁.measurableSet fun z hz ↦ ?_
  have hdφ : DifferentiableAt ℂ φ z := hφ.differentiableAt (hD₁.mem_nhds hz)
  have hdf : DifferentiableAt ℂ f (φ z) := hf.differentiableAt (hD₂.mem_nhds (hbij.mapsTo hz))
  have hdg : DifferentiableAt ℂ g (φ z) := hg.differentiableAt (hD₂.mem_nhds (hbij.mapsTo hz))
  rw [deriv_comp z hdf hdφ, deriv_comp z hdg hdφ, map_mul, Complex.real_smul]
  have hsq : ((‖deriv φ z‖ ^ 2 : ℝ) : ℂ) = deriv φ z * starRingEnd ℂ (deriv φ z) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [hsq]; ring

private lemma indicator_interior_deriv_add {D : Set ℂ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (interior D)) (hg : DifferentiableOn ℂ g (interior D)) :
    (interior D).indicator (deriv (f + g)) =
      (interior D).indicator (deriv f) + (interior D).indicator (deriv g) := by
  ext z
  by_cases hz : z ∈ interior D
  · simp [hz, deriv_add (hf.differentiableAt (isOpen_interior.mem_nhds hz))
      (hg.differentiableAt (isOpen_interior.mem_nhds hz))]
  · simp [hz]

private lemma indicator_interior_deriv_smul {D : Set ℂ} (c : ℂ) (f : ℂ → ℂ) :
    (interior D).indicator (deriv (c • f)) = c • (interior D).indicator (deriv f) := by
  have hsmul : deriv (c • f) = c • deriv f := funext fun _ ↦ deriv_const_smul_field c f
  rw [hsmul]; ext z; by_cases hz : z ∈ interior D <;> simp [hz]

/-- The subspace of exact holomorphic derivatives in `Lp ℂ 2 (volume.restrict D)`. On any open set
`D` (`IsOpen D`), `u ∈ exactBergmanSubspace D` holds if and only if there exists `f : ℂ → ℂ` with
`DifferentiableOn ℂ f D` and `u =ᵐ[volume.restrict D] deriv f` (`mem_exactBergmanSubspace_iff`). -/
def exactBergmanSubspace (D : Set ℂ) :
    Submodule ℂ (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict D)) where
  carrier := {u | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (interior D) ∧
    u =ᵐ[MeasureTheory.volume.restrict D] (interior D).indicator (deriv f)}
  zero_mem' := ⟨0, differentiableOn_const 0, by
    refine (Lp.coeFn_zero ℂ 2 (volume.restrict D)).trans (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ interior D <;> simp [hz]⟩
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    refine ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans ((hu.add hv).trans ?_)⟩
    exact Eventually.of_forall fun z ↦ (congrFun (indicator_interior_deriv_add hf hg) z).symm
  smul_mem' := by
    rintro c u ⟨f, hf, hu⟩
    refine ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans ((hu.const_smul c).trans ?_)⟩
    exact Eventually.of_forall fun z ↦ (congrFun (indicator_interior_deriv_smul c f) z).symm

/-- On any open set `D`, `exactBergmanSubspace D` is the exact subspace of `L²` classes
`{u | ∃ f, DifferentiableOn ℂ f D ∧ u =ᵐ[volume.restrict D] deriv f}`. -/
theorem mem_exactBergmanSubspace_iff {D : Set ℂ} (hDo : IsOpen D)
    {u : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict D)} :
    u ∈ exactBergmanSubspace D ↔
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧
        u =ᵐ[MeasureTheory.volume.restrict D] deriv f := by
  change (∃ f : ℂ → ℂ, DifferentiableOn ℂ f (interior D) ∧
      u =ᵐ[volume.restrict D] (interior D).indicator (deriv f)) ↔ _
  rw [hDo.interior_eq]
  constructor <;> rintro ⟨f, hf, hu⟩ <;> refine ⟨f, hf, hu.trans ?_⟩ <;>
    filter_upwards [ae_restrict_mem hDo.measurableSet] with z hz
  · exact indicator_of_mem hz _
  · exact (indicator_of_mem hz _).symm

private lemma closed_contour_integral_deriv_eq_zero {D : Set ℂ} (hDo : IsOpen D) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγD : MapsTo γ (uIcc a b) D) (hclosed : γ a = γ b) :
    ∫ t in a..b, deriv γ t • deriv f (γ t) = 0 := by
  obtain ⟨P, hP, hγ_diff⟩ := hγ.exists_countable_differentiableAt
  have hF_cont : ContinuousOn (f ∘ γ) (uIcc a b) := hf.continuousOn.comp hγ.continuousOn hγD
  have hd : ∀ t ∈ Ioo (min a b) (max a b) \ P,
      HasDerivAt (f ∘ γ) (deriv γ t • deriv f (γ t)) t := by
    intro t ht
    have ht_mem : t ∈ uIcc a b := Ioo_subset_Icc_self ht.1
    have hf_at : HasDerivAt f (deriv f (γ t)) (γ t) :=
      (hf.differentiableAt (hDo.mem_nhds (hγD ht_mem))).hasDerivAt
    exact hf_at.scomp t (hγ_diff t ht).hasDerivAt
  have hint : IntervalIntegrable (fun t ↦ deriv γ t • deriv f (γ t)) volume a b :=
    hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo (hf.deriv hDo).continuousOn hγD
  have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable (f ∘ γ)
    (fun t ↦ deriv γ t • deriv f (γ t)) hP hF_cont hd hint
  simpa [Function.comp_apply, hclosed] using hftc

/-- For an open set `D`, `exactBergmanSubspace D` is closed in `Lp ℂ 2 (volume.restrict D)`. -/
theorem isClosed_exactBergmanSubspace {D : Set ℂ} (hDo : IsOpen D) :
    IsClosed (exactBergmanSubspace D : Set (Lp ℂ 2 (volume.restrict D))) := by
  let U : Opens ℂ := ⟨D, hDo⟩
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_
  have hv' : ∀ n, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ v n =ᵐ[volume.restrict D] deriv f :=
    fun n ↦ (mem_exactBergmanSubspace_iff hDo).mp (hv n)
  choose f hf hu using hv'
  have hg_seq : ∀ n, DifferentiableOn ℂ (deriv (f n)) U := fun n ↦ (hf n).deriv hDo
  obtain ⟨g, hg, hfg⟩ :=
    TauCeti.HolomorphicFunctions.exists_tendstoLocallyUniformlyOn_of_cauchySeq
      hg_seq hu hlim.cauchySeq
  have hu_ae : u =ᵐ[volume.restrict D] g := by
    obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hae : ∀ᵐ x ∂volume.restrict D, ∀ n, (v n : ℂ → ℂ) x = deriv (f n) x :=
      ae_all_iff.2 hu
    filter_upwards [hns_lim, hae, ae_restrict_mem hDo.measurableSet] with x hx hxu hxD
    exact tendsto_nhds_unique hx (((hfg.tendsto_at hxD).comp hns.tendsto_atTop).congr
      (fun n ↦ (hxu (ns n)).symm))
  have hexact : Complex.IsExactOn g D := by
    refine TauCeti.Contour.isExactOn_of_forall_closed_integral_eq_zero hDo hg.continuousOn ?_
    intro γ a b hγ hγD hclosed
    have hK_compact : IsCompact (γ '' uIcc a b) :=
      isCompact_uIcc.image_of_continuousOn hγ.continuousOn
    have hK_sub : γ '' uIcc a b ⊆ D := image_subset_iff.mpr hγD
    have hunif : TendstoUniformlyOn (fun n ↦ deriv (f n)) g atTop (γ '' uIcc a b) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hDo).mp hfg _ hK_sub hK_compact
    have htend : Tendsto (fun n ↦ ∫ t in a..b, deriv γ t • deriv (f n) (γ t))
        atTop (𝓝 (∫ t in a..b, deriv γ t • g (γ t))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let L : ℝ := ∫ t in Ι a b, ‖deriv γ t‖
      have hL_nn : 0 ≤ L := integral_nonneg fun _ ↦ norm_nonneg _
      have hγ_int : IntegrableOn (fun t ↦ ‖deriv γ t‖) (Ι a b) volume :=
        intervalIntegrable_iff.mp hγ.intervalIntegrable_deriv.norm
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (ε / (L + 1))
        (div_pos hε (by positivity)))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hint_n := hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo
        ((hf n).deriv hDo).continuousOn hγD
      have hint_g := hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo hg.continuousOn hγD
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_n hint_g,
        intervalIntegral.norm_integral_eq_norm_integral_uIoc]
      have hbound : ‖∫ t in Ι a b, (deriv γ t • deriv (f n) (γ t) - deriv γ t • g (γ t))‖ ≤
          ∫ t in Ι a b, ‖deriv γ t‖ * (ε / (L + 1)) := by
        refine norm_integral_le_of_norm_le (hγ_int.mul_const _) ?_
        refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
        rw [← smul_sub, norm_smul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hmem : γ t ∈ γ '' uIcc a b := mem_image_of_mem γ (uIoc_subset_uIcc ht)
        have hd := hN n hn (γ t) hmem
        rw [dist_comm, dist_eq_norm] at hd; exact hd.le
      calc ‖∫ t in Ι a b, (deriv γ t • deriv (f n) (γ t) - deriv γ t • g (γ t))‖
          ≤ ∫ t in Ι a b, ‖deriv γ t‖ * (ε / (L + 1)) := hbound
        _ = L * (ε / (L + 1)) := integral_mul_const _ _
        _ < (L + 1) * (ε / (L + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hzero_seq : ∀ n, ∫ t in a..b, deriv γ t • deriv (f n) (γ t) = 0 :=
      fun n ↦ closed_contour_integral_deriv_eq_zero hDo (hf n) hγ hγD hclosed
    exact tendsto_nhds_unique (htend.congr hzero_seq) tendsto_const_nhds
  obtain ⟨F, hF⟩ := hexact
  refine (mem_exactBergmanSubspace_iff hDo).mpr ⟨F, ?_, ?_⟩
  · exact fun z hz ↦ (hF z hz).differentiableAt.differentiableWithinAt
  · refine hu_ae.trans ?_
    filter_upwards [ae_restrict_mem hDo.measurableSet] with z hz
    exact (hF z hz).deriv.symm

/-- Completeness of `exactBergmanSubspace D` for any open set `D`. -/
theorem completeSpace_exactBergmanSubspace {D : Set ℂ} (hDo : IsOpen D) :
    CompleteSpace (exactBergmanSubspace D) :=
  (isClosed_exactBergmanSubspace hDo).completeSpace_coe

/-- `CompleteSpace` instance on `exactBergmanSubspace D` under `[Fact (IsOpen D)]`. -/
instance instCompleteSpaceExactBergmanSubspace (D : Set ℂ) [Fact (IsOpen D)] :
    CompleteSpace (exactBergmanSubspace D) :=
  completeSpace_exactBergmanSubspace Fact.out

/-- Canonical inclusion of `exactBergmanSubspace D` into `TauCeti.bergmanSpace ℂ ⟨D, hDo⟩`. -/
noncomputable def exactBergmanToBergman {D : Set ℂ} (hDo : IsOpen D) :
    exactBergmanSubspace D →ₗᵢ[ℂ] TauCeti.bergmanSpace ℂ ⟨D, hDo⟩ where
  toFun u := ⟨u.1, (TauCeti.mem_bergmanSpace_iff ℂ ⟨D, hDo⟩).mpr <| by
    obtain ⟨f, hf, hu⟩ := (mem_exactBergmanSubspace_iff hDo).mp u.2
    exact ⟨deriv f, hf.deriv hDo, hu⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private lemma exists_holomorphic_rep_exactBergman {D : Set ℂ} (hDo : IsOpen D)
    (u : exactBergmanSubspace D) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
      (u : Lp ℂ 2 (volume.restrict D)) =ᵐ[volume.restrict D] g :=
  let ⟨f, hf, hu⟩ := (mem_exactBergmanSubspace_iff hDo).mp u.2
  ⟨deriv f, hf.deriv hDo, hu⟩

/-- Canonical holomorphic representative on `D` of an element of `exactBergmanSubspace D`. -/
noncomputable def exactBergmanRepresentative {D : Set ℂ} (hDo : IsOpen D)
    (u : exactBergmanSubspace D) : ℂ → ℂ :=
  (exists_holomorphic_rep_exactBergman hDo u).choose

/-- Complex differentiability of `exactBergmanRepresentative hDo u` on `D`. -/
theorem differentiableOn_exactBergmanRepresentative {D : Set ℂ} (hDo : IsOpen D)
    (u : exactBergmanSubspace D) :
    DifferentiableOn ℂ (exactBergmanRepresentative hDo u) D :=
  (exists_holomorphic_rep_exactBergman hDo u).choose_spec.1

/-- Almost-everywhere agreement of `u` with `exactBergmanRepresentative hDo u` on `D`. -/
theorem coeFn_ae_eq_exactBergmanRepresentative {D : Set ℂ} (hDo : IsOpen D)
    (u : exactBergmanSubspace D) :
    (u : Lp ℂ 2 (volume.restrict D)) =ᵐ[volume.restrict D] exactBergmanRepresentative hDo u :=
  (exists_holomorphic_rep_exactBergman hDo u).choose_spec.2

/-- Uniqueness of `exactBergmanRepresentative hDo u` on `D` from a.e. equality. -/
theorem eqOn_exactBergmanRepresentative {D : Set ℂ} (hDo : IsOpen D)
    {u : exactBergmanSubspace D} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D)
    (hu : (u : Lp ℂ 2 (volume.restrict D)) =ᵐ[volume.restrict D] g) :
    EqOn (exactBergmanRepresentative hDo u) g D :=
  Measure.eqOn_open_of_ae_eq ((coeFn_ae_eq_exactBergmanRepresentative hDo u).symm.trans hu) hDo
    (differentiableOn_exactBergmanRepresentative hDo u).continuousOn hg.continuousOn

/-- Pointwise additivity of `exactBergmanRepresentative` at `z ∈ D`. -/
theorem exactBergmanRepresentative_add {D : Set ℂ} (hDo : IsOpen D)
    (u v : exactBergmanSubspace D) {z : ℂ} (hz : z ∈ D) :
    exactBergmanRepresentative hDo (u + v) z =
      exactBergmanRepresentative hDo u z + exactBergmanRepresentative hDo v z :=
  eqOn_exactBergmanRepresentative hDo
    ((differentiableOn_exactBergmanRepresentative hDo u).add
      (differentiableOn_exactBergmanRepresentative hDo v))
    ((Lp.coeFn_add u.1 v.1).trans
      ((coeFn_ae_eq_exactBergmanRepresentative hDo u).add
        (coeFn_ae_eq_exactBergmanRepresentative hDo v))) hz

/-- Pointwise complex homogeneity of `exactBergmanRepresentative` at `z ∈ D`. -/
theorem exactBergmanRepresentative_smul {D : Set ℂ} (hDo : IsOpen D) (c : ℂ)
    (u : exactBergmanSubspace D) {z : ℂ} (hz : z ∈ D) :
    exactBergmanRepresentative hDo (c • u) z = c • exactBergmanRepresentative hDo u z :=
  eqOn_exactBergmanRepresentative hDo
    ((differentiableOn_exactBergmanRepresentative hDo u).const_smul c)
    ((Lp.coeFn_smul c u.1).trans ((coeFn_ae_eq_exactBergmanRepresentative hDo u).const_smul c)) hz

/-- Construct an element of `exactBergmanSubspace D` from a Dirichlet function `f` on open `D`. -/
noncomputable def exactBergmanOfDirichlet {D : Set ℂ} (hDo : IsOpen D) {f : ℂ → ℂ}
    (hf : MemDirichlet D f) : exactBergmanSubspace D :=
  ⟨hf.2.toLp (deriv f), (mem_exactBergmanSubspace_iff hDo).mpr ⟨f, hf.1, hf.2.coeFn_toLp⟩⟩

@[simp] theorem exactBergmanRepresentative_ofDirichlet {D : Set ℂ} (hDo : IsOpen D) {f : ℂ → ℂ}
    (hf : MemDirichlet D f) {z : ℂ} (hz : z ∈ D) :
    exactBergmanRepresentative hDo (exactBergmanOfDirichlet hDo hf) z = deriv f z :=
  eqOn_exactBergmanRepresentative hDo (hf.1.deriv hDo) hf.2.coeFn_toLp hz

/-- Squared `L²` norm of `exactBergmanOfDirichlet hDo hf` equals `dirichletIntegral D f`. -/
theorem norm_exactBergmanOfDirichlet_sq {D : Set ℂ} (hDo : IsOpen D) {f : ℂ → ℂ}
    (hf : MemDirichlet D f) :
    ‖exactBergmanOfDirichlet hDo hf‖ ^ 2 = dirichletIntegral D f := by
  change ‖hf.2.toLp (deriv f)‖ ^ 2 = dirichletIntegral D f
  rw [Lp.norm_toLp _ hf.2, dirichletIntegral_eq_eLpNorm_sq hf]

/-- Bounded point-evaluation functional `u ↦ exactBergmanRepresentative hDo u ζ` on
`exactBergmanSubspace D`. -/
noncomputable def exactBergmanEvalCLM {D : Set ℂ} (hDo : IsOpen D) {ζ : ℂ} (hζ : ζ ∈ D) :
    exactBergmanSubspace D →L[ℂ] ℂ :=
  let r : ℝ := (Metric.nhds_basis_closedBall.mem_iff.mp (hDo.mem_nhds hζ)).choose
  have hr := (Metric.nhds_basis_closedBall.mem_iff.mp (hDo.mem_nhds hζ)).choose_spec
  LinearMap.mkContinuous
    { toFun := fun u ↦ exactBergmanRepresentative hDo u ζ
      map_add' := fun u v ↦ exactBergmanRepresentative_add hDo u v hζ
      map_smul' := fun c u ↦ exactBergmanRepresentative_smul hDo c u hζ }
    ((volume.real (ball (0 : ℂ) r))⁻¹ * ((volume (ball (0 : ℂ) r)) ^ (1 / 2 : ℝ)).toReal)
    (fun u ↦ TauCeti.HolomorphicFunctions.norm_le_Lp_norm (U := ⟨D, hDo⟩)
      (differentiableOn_exactBergmanRepresentative hDo u)
      (coeFn_ae_eq_exactBergmanRepresentative hDo u) hr.1 hr.2)

@[simp] theorem exactBergmanEvalCLM_apply {D : Set ℂ} (hDo : IsOpen D) {ζ : ℂ} (hζ : ζ ∈ D)
    (u : exactBergmanSubspace D) :
    exactBergmanEvalCLM hDo hζ u = exactBergmanRepresentative hDo u ζ := by rfl

/-- Pointed Dirichlet Hilbert carrier on `D` at `ζ`: functions vanishing outside `interior D` and
at `ζ` that belong to the Dirichlet class on `interior D` (on open `D`, equivalent to
`(∀ z ∉ D, f z = 0) ∧ MemPointedDirichlet D ζ f`). -/
structure DirichletSpace (D : Set ℂ) (ζ : ℂ) where
  /-- Underlying function `ℂ → ℂ`. -/
  toFun : ℂ → ℂ
  /-- Canonical zero extension outside `interior D`. -/
  eq_zero_of_notMem : ∀ z ∉ interior D, toFun z = 0 := by intro _ _; rfl
  /-- Complex differentiability on `interior D`. -/
  differentiableOn_interior : DifferentiableOn ℂ toFun (interior D)
  /-- Square-integrability of the derivative on `interior D`. -/
  memLp_indicator_deriv : MemLp ((interior D).indicator (deriv toFun)) 2 (volume.restrict D)
  /-- Pointed normalization `f ζ = 0`. -/
  apply_basepoint : toFun ζ = 0

namespace DirichletSpace

variable {D : Set ℂ} {ζ : ℂ}

/-- Coercion of `DirichletSpace D ζ` elements to functions `ℂ → ℂ`. -/
instance instCoeFun : CoeFun (DirichletSpace D ζ) (fun _ ↦ ℂ → ℂ) := ⟨DirichletSpace.toFun⟩

/-- Pointwise extensionality for `DirichletSpace D ζ`. -/
@[ext] theorem ext {f g : DirichletSpace D ζ} (h : ∀ z, f z = g z) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

/-- On an open set `D`, `DirichletSpace D ζ` characterizes functions with
`(∀ z ∉ D, f z = 0) ∧ MemPointedDirichlet D ζ f`. -/
theorem prop_iff_of_isOpen (hDo : IsOpen D) (f : ℂ → ℂ) :
    ((∀ z ∉ interior D, f z = 0) ∧ DifferentiableOn ℂ f (interior D) ∧
        MemLp ((interior D).indicator (deriv f)) 2 (volume.restrict D) ∧ f ζ = 0) ↔
      (∀ z ∉ D, f z = 0) ∧ MemPointedDirichlet D ζ f := by
  rw [hDo.interior_eq, memPointedDirichlet_iff, memDirichlet_iff]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, ⟨h2, MemLp.ae_eq ?_ h3⟩, h4⟩,
    fun ⟨h1, ⟨h2, h3⟩, h4⟩ ↦ ⟨h1, h2, MemLp.ae_eq ?_ h3, h4⟩⟩
  · filter_upwards [ae_restrict_mem hDo.measurableSet] with z hz
    exact indicator_of_mem hz _
  · filter_upwards [ae_restrict_mem hDo.measurableSet] with z hz
    exact (indicator_of_mem hz _).symm

/-- Construct a `DirichletSpace D ζ` element from `MemPointedDirichlet D ζ f` on open `D`. -/
noncomputable def ofMemPointedDirichlet (hDo : IsOpen D) (hζ : ζ ∈ D) {f : ℂ → ℂ}
    (hf : MemPointedDirichlet D ζ f) : DirichletSpace D ζ :=
  have hp := (prop_iff_of_isOpen hDo (D.indicator f)).mpr ⟨fun _ hz ↦ indicator_of_notMem hz f,
    hf.1.congr hDo (fun _ hz ↦ (indicator_of_mem hz f).symm),
    (indicator_of_mem hζ f).trans hf.2⟩
  ⟨D.indicator f, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩

@[simp] theorem ofMemPointedDirichlet_apply_of_mem (hDo : IsOpen D) (hζ : ζ ∈ D) {f : ℂ → ℂ}
    (hf : MemPointedDirichlet D ζ f) {z : ℂ} (hz : z ∈ D) :
    ofMemPointedDirichlet hDo hζ hf z = f z :=
  indicator_of_mem hz f

@[simp] theorem ofMemPointedDirichlet_apply_of_notMem (hDo : IsOpen D) (hζ : ζ ∈ D) {f : ℂ → ℂ}
    (hf : MemPointedDirichlet D ζ f) {z : ℂ} (hz : z ∉ D) :
    ofMemPointedDirichlet hDo hζ hf z = 0 :=
  indicator_of_notMem hz f

/-- Every `f : DirichletSpace D ζ` on open `D` satisfies `MemPointedDirichlet D ζ f`. -/
theorem memPointedDirichlet (hDo : IsOpen D) (f : DirichletSpace D ζ) :
    MemPointedDirichlet D ζ f :=
  ((prop_iff_of_isOpen hDo f).mp
    ⟨f.eq_zero_of_notMem, f.differentiableOn_interior, f.memLp_indicator_deriv,
      f.apply_basepoint⟩).2

/-- Every `f : DirichletSpace D ζ` on open `D` satisfies `MemDirichlet D f`. -/
theorem memDirichlet (hDo : IsOpen D) (f : DirichletSpace D ζ) : MemDirichlet D f :=
  (memPointedDirichlet hDo f).1

/-- Zero element of `DirichletSpace D ζ`. -/
instance instZero : Zero (DirichletSpace D ζ) :=
  ⟨⟨0, fun _ _ ↦ rfl, differentiableOn_const 0, by
    have h0 : (interior D).indicator (deriv (0 : ℂ → ℂ)) = 0 := by
      ext z; by_cases hz : z ∈ interior D <;> simp [hz]
    rw [h0]; exact MemLp.zero, rfl⟩⟩

/-- Pointwise addition on `DirichletSpace D ζ`. -/
instance instAdd : Add (DirichletSpace D ζ) :=
  ⟨fun f g ↦ ⟨f + g, fun z hz ↦ by simp [f.eq_zero_of_notMem z hz, g.eq_zero_of_notMem z hz],
    f.differentiableOn_interior.add g.differentiableOn_interior, by
      rw [indicator_interior_deriv_add f.differentiableOn_interior g.differentiableOn_interior]
      exact f.memLp_indicator_deriv.add g.memLp_indicator_deriv,
    by simp [f.apply_basepoint, g.apply_basepoint]⟩⟩

/-- Pointwise negation on `DirichletSpace D ζ`. -/
instance instNeg : Neg (DirichletSpace D ζ) :=
  ⟨fun f ↦ ⟨-f, fun z hz ↦ by simp [f.eq_zero_of_notMem z hz],
    f.differentiableOn_interior.neg, by
      have hneg : (interior D).indicator (deriv (-f : ℂ → ℂ)) =
          -(interior D).indicator (deriv f) := by
        ext z; by_cases hz : z ∈ interior D <;> simp [hz]
      rw [hneg]; exact f.memLp_indicator_deriv.neg,
    by simp [f.apply_basepoint]⟩⟩

/-- Pointwise subtraction on `DirichletSpace D ζ`. -/
instance instSub : Sub (DirichletSpace D ζ) := ⟨fun f g ↦ f + -g⟩

/-- Pointwise complex scalar multiplication on `DirichletSpace D ζ`. -/
instance instSMulComplex : SMul ℂ (DirichletSpace D ζ) :=
  ⟨fun c f ↦ ⟨c • (f : ℂ → ℂ), fun z hz ↦ by simp [f.eq_zero_of_notMem z hz],
    f.differentiableOn_interior.const_smul c, by
      rw [indicator_interior_deriv_smul]; exact f.memLp_indicator_deriv.const_smul c,
    by simp [f.apply_basepoint]⟩⟩

@[simp] theorem coe_zero : ((0 : DirichletSpace D ζ) : ℂ → ℂ) = 0 := rfl

@[simp] theorem coe_add (f g : DirichletSpace D ζ) :
    ((f + g : DirichletSpace D ζ) : ℂ → ℂ) = f + g := rfl

@[simp] theorem coe_neg (f : DirichletSpace D ζ) : ((-f : DirichletSpace D ζ) : ℂ → ℂ) = -f := rfl

@[simp] theorem coe_sub (f g : DirichletSpace D ζ) :
    ((f - g : DirichletSpace D ζ) : ℂ → ℂ) = f - g := rfl

@[simp] theorem coe_smul (c : ℂ) (f : DirichletSpace D ζ) :
    ((c • f : DirichletSpace D ζ) : ℂ → ℂ) = c • (f : ℂ → ℂ) := rfl

/-- Additive commutative group structure on `DirichletSpace D ζ`. -/
instance instAddCommGroup : AddCommGroup (DirichletSpace D ζ) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := rfl

/-- Complex vector space structure on `DirichletSpace D ζ`. -/
instance instModuleComplex : Module ℂ (DirichletSpace D ζ) where
  one_smul f := ext fun z ↦ one_smul ℂ (f z)
  mul_smul c₁ c₂ f := ext fun z ↦ mul_smul c₁ c₂ (f z)
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c f g := ext fun z ↦ smul_add c (f z) (g z)
  add_smul c₁ c₂ f := ext fun z ↦ add_smul c₁ c₂ (f z)
  zero_smul f := ext fun z ↦ zero_smul ℂ (f z)

private lemma mem_exactBergmanSubspace_toLp (f : DirichletSpace D ζ) :
    f.memLp_indicator_deriv.toLp ((interior D).indicator (deriv f)) ∈
      exactBergmanSubspace D :=
  ⟨f, f.differentiableOn_interior, f.memLp_indicator_deriv.coeFn_toLp⟩

/-- Canonical `L²` derivative map from `DirichletSpace D ζ` into `exactBergmanSubspace D`. -/
noncomputable def toExactBergmanLM : DirichletSpace D ζ →ₗ[ℂ] exactBergmanSubspace D where
  toFun f := ⟨f.memLp_indicator_deriv.toLp ((interior D).indicator (deriv f)),
    mem_exactBergmanSubspace_toLp f⟩
  map_add' f g := by
    apply Subtype.ext
    change (f + g).memLp_indicator_deriv.toLp _ =
      f.memLp_indicator_deriv.toLp _ + g.memLp_indicator_deriv.toLp _
    apply Lp.ext
    have hadd := indicator_interior_deriv_add f.differentiableOn_interior
      g.differentiableOn_interior
    filter_upwards [(f + g).memLp_indicator_deriv.coeFn_toLp,
      Lp.coeFn_add (f.memLp_indicator_deriv.toLp _) (g.memLp_indicator_deriv.toLp _),
      f.memLp_indicator_deriv.coeFn_toLp, g.memLp_indicator_deriv.coeFn_toLp] with z hfg hsum hf hg
    rw [hfg, coe_add, congrFun hadd z, Pi.add_apply, hsum, Pi.add_apply, hf, hg]
  map_smul' c f := by
    apply Subtype.ext
    change (c • f).memLp_indicator_deriv.toLp _ = c • f.memLp_indicator_deriv.toLp _
    apply Lp.ext
    have hsmul := indicator_interior_deriv_smul (D := D) c f
    filter_upwards [(c • f).memLp_indicator_deriv.coeFn_toLp,
      Lp.coeFn_smul c (f.memLp_indicator_deriv.toLp _),
      f.memLp_indicator_deriv.coeFn_toLp] with z hcf hsc hf
    rw [hcf, coe_smul, congrFun hsmul z]
    exact (hsc.trans (by rw [Pi.smul_apply, hf]; rfl)).symm

/-- Seminormed additive group structure on `DirichletSpace D ζ` induced by `deriv`. -/
noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (DirichletSpace D ζ) :=
  SeminormedAddCommGroup.induced (DirichletSpace D ζ) (exactBergmanSubspace D) toExactBergmanLM

/-- Complex normed space structure on `DirichletSpace D ζ` induced by `deriv`. -/
noncomputable instance instNormedSpace : NormedSpace ℂ (DirichletSpace D ζ) :=
  NormedSpace.induced ℂ (DirichletSpace D ζ) (exactBergmanSubspace D) toExactBergmanLM

/-- Hermitian inner product on `DirichletSpace D ζ` induced from `exactBergmanSubspace D`. -/
noncomputable instance instInner : Inner ℂ (DirichletSpace D ζ) where
  inner f g := ⟪toExactBergmanLM f, toExactBergmanLM g⟫_ℂ

/-- Complex inner product space structure on `DirichletSpace D ζ`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (DirichletSpace D ζ) where
  norm_sq_eq_re_inner f := InnerProductSpace.norm_sq_eq_re_inner (toExactBergmanLM f)
  conj_inner_symm f g := inner_conj_symm (toExactBergmanLM f) (toExactBergmanLM g)
  add_left f g h := by
    change ⟪toExactBergmanLM (f + g), toExactBergmanLM h⟫_ℂ =
      ⟪toExactBergmanLM f, toExactBergmanLM h⟫_ℂ + ⟪toExactBergmanLM g, toExactBergmanLM h⟫_ℂ
    rw [map_add, inner_add_left]
  smul_left f g r := by
    change ⟪toExactBergmanLM (r • f), toExactBergmanLM g⟫_ℂ =
      starRingEnd ℂ r * ⟪toExactBergmanLM f, toExactBergmanLM g⟫_ℂ
    rw [map_smul]
    exact inner_smul_left (𝕜 := ℂ)
      (toExactBergmanLM f : Lp ℂ 2 (volume.restrict D))
      (toExactBergmanLM g : Lp ℂ 2 (volume.restrict D)) r

/-- Canonical linear isometry `f ↦ deriv f` from `DirichletSpace D ζ` into
`exactBergmanSubspace D`. -/
noncomputable def toExactBergman : DirichletSpace D ζ →ₗᵢ[ℂ] exactBergmanSubspace D :=
  { toExactBergmanLM with norm_map' := fun _ ↦ rfl }

/-- Almost-everywhere agreement of `toExactBergman f` with `deriv f` on open `D`. -/
theorem toExactBergman_coeFn_ae (hDo : IsOpen D) (f : DirichletSpace D ζ) :
    (toExactBergman f : Lp ℂ 2 (volume.restrict D)) =ᵐ[volume.restrict D] deriv f := by
  refine f.memLp_indicator_deriv.coeFn_toLp.trans ?_
  filter_upwards [ae_restrict_mem hDo.measurableSet] with z hz
  have hz' : z ∈ interior D := by rwa [hDo.interior_eq]
  exact indicator_of_mem hz' (deriv f)

/-- Squared norm on `DirichletSpace D ζ` equals `dirichletIntegral D f` on open `D`. -/
theorem norm_sq_eq_dirichletIntegral (hDo : IsOpen D) (f : DirichletSpace D ζ) :
    ‖f‖ ^ 2 = dirichletIntegral D f := by
  have hf : MemDirichlet D f := memDirichlet hDo f
  have heq : (toExactBergman f : Lp ℂ 2 (volume.restrict D)) = hf.2.toLp (deriv f) := by
    apply Lp.ext; exact (toExactBergman_coeFn_ae hDo f).trans hf.2.coeFn_toLp.symm
  change ‖(toExactBergman f : Lp ℂ 2 (volume.restrict D))‖ ^ 2 = dirichletIntegral D f
  rw [heq, Lp.norm_toLp _ hf.2, dirichletIntegral_eq_eLpNorm_sq hf]

/-- On open `D`, `⟪f, g⟫_ℂ` on `DirichletSpace D ζ` equals `dirichletInner D g f`. -/
theorem inner_eq_dirichletInner (hDo : IsOpen D) (f g : DirichletSpace D ζ) :
    ⟪f, g⟫_ℂ = dirichletInner D g f := by
  change ⟪(toExactBergman f : Lp ℂ 2 (volume.restrict D)),
    (toExactBergman g : Lp ℂ 2 (volume.restrict D))⟫_ℂ = dirichletInner D g f
  rw [MeasureTheory.L2.inner_def, dirichletInner_def]
  refine integral_congr_ae ?_
  filter_upwards [toExactBergman_coeFn_ae hDo f, toExactBergman_coeFn_ae hDo g] with z hf hg
  rw [hf, hg, RCLike.inner_apply, mul_comm]

/-- Definiteness of the Dirichlet seminorm on a connected open domain `D` with `ζ ∈ D`. -/
theorem eq_zero_of_norm_eq_zero (hDo : IsOpen D) (hDc : IsConnected D) (hζ : ζ ∈ D)
    {f : DirichletSpace D ζ} (h0 : ‖f‖ = 0) : f = 0 := by
  have hu0 : (toExactBergman f : Lp ℂ 2 (volume.restrict D)) = 0 := norm_eq_zero.mp h0
  have hae : deriv (f : ℂ → ℂ) =ᵐ[volume.restrict D] (0 : ℂ → ℂ) :=
    (toExactBergman_coeFn_ae hDo f).symm.trans (by rw [hu0]; exact Lp.coeFn_zero ℂ 2 _)
  have hf_diff : DifferentiableOn ℂ f D := (memDirichlet hDo f).1
  have hderiv_zero : EqOn (deriv (f : ℂ → ℂ)) 0 D :=
    Measure.eqOn_open_of_ae_eq hae hDo (hf_diff.deriv hDo).continuousOn continuousOn_const
  ext z
  by_cases hz : z ∈ D
  · have hconst := hDo.is_const_of_deriv_eq_zero hDc.isPreconnected hf_diff hderiv_zero hz hζ
    rw [hconst, f.apply_basepoint]; rfl
  · have hz' : z ∉ interior D := by rwa [hDo.interior_eq]
    exact f.eq_zero_of_notMem z hz'

end DirichletSpace

/-- `NormedAddCommGroup` on `DirichletSpace D ζ` for connected open `D` with `ζ ∈ D`. -/
noncomputable instance DirichletSpace.instNormedAddCommGroup (D : Set ℂ) (ζ : ℂ)
    [Fact (IsOpen D)] [Fact (IsConnected D)] [Fact (ζ ∈ D)] :
    NormedAddCommGroup (DirichletSpace D ζ) :=
  { DirichletSpace.instSeminormedAddCommGroup with
    eq_of_dist_eq_zero := fun {f g} h ↦ sub_eq_zero.mp <|
      DirichletSpace.eq_zero_of_norm_eq_zero Fact.out Fact.out Fact.out
        (by rwa [dist_eq_norm] at h) }

private lemma surjective_toExactBergman {D : Set ℂ} {ζ : ℂ} (hDo : IsOpen D) (hζ : ζ ∈ D) :
    Function.Surjective (DirichletSpace.toExactBergman (D := D) (ζ := ζ)) := by
  intro u
  obtain ⟨g, hg, hu⟩ := (mem_exactBergmanSubspace_iff hDo).mp u.2
  let f0 : ℂ → ℂ := D.indicator (fun z ↦ g z - g ζ)
  have heq_on : EqOn f0 (fun z ↦ g z - g ζ) D := fun z hz ↦ indicator_of_mem hz _
  have hf0_diff : DifferentiableOn ℂ f0 D := (hg.sub_const (g ζ)).congr heq_on
  have hderiv_eq : EqOn (deriv f0) (deriv g) D := fun z hz ↦ by
    rw [(heq_on.eventuallyEq_of_mem (hDo.mem_nhds hz)).deriv_eq, deriv_sub_const]
  have hmemLp : MemLp (deriv f0) 2 (volume.restrict D) := by
    refine MemLp.ae_eq ?_ (Lp.memLp u.1)
    filter_upwards [hu, ae_restrict_mem hDo.measurableSet] with z hzu hz
    rw [hzu, hderiv_eq hz]
  have hf0_pt : MemPointedDirichlet D ζ f0 := ⟨⟨hf0_diff, hmemLp⟩, by simp [f0, hζ]⟩
  let f := DirichletSpace.ofMemPointedDirichlet hDo hζ hf0_pt
  have hf_eq : (f : ℂ → ℂ) = f0 := by
    ext z
    by_cases hz : z ∈ D
    · exact (DirichletSpace.ofMemPointedDirichlet_apply_of_mem hDo hζ hf0_pt hz)
    · exact (DirichletSpace.ofMemPointedDirichlet_apply_of_notMem hDo hζ hf0_pt hz).trans
        (indicator_of_notMem hz _).symm
  refine ⟨f, ?_⟩
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [DirichletSpace.toExactBergman_coeFn_ae hDo f, hu,
    ae_restrict_mem hDo.measurableSet] with z hf_ae hzu hz
  rw [hf_ae, hf_eq, hderiv_eq hz, hzu]

private noncomputable def exactBergmanInvFun {D : Set ℂ} {ζ : ℂ} (hDo : IsOpen D) (hζ : ζ ∈ D)
    (u : exactBergmanSubspace D) : DirichletSpace D ζ :=
  (surjective_toExactBergman hDo hζ u).choose

private lemma toExactBergman_exactBergmanInvFun {D : Set ℂ} {ζ : ℂ} (hDo : IsOpen D) (hζ : ζ ∈ D)
    (u : exactBergmanSubspace D) :
    DirichletSpace.toExactBergman (exactBergmanInvFun hDo hζ u) = u :=
  (surjective_toExactBergman hDo hζ u).choose_spec

private lemma exactBergmanInvFun_toExactBergman {D : Set ℂ} {ζ : ℂ} (hDo : IsOpen D)
    (hDc : IsConnected D) (hζ : ζ ∈ D) (f : DirichletSpace D ζ) :
    exactBergmanInvFun hDo hζ (DirichletSpace.toExactBergman f) = f := by
  refine sub_eq_zero.mp (DirichletSpace.eq_zero_of_norm_eq_zero hDo hDc hζ ?_)
  change ‖DirichletSpace.toExactBergman
    (exactBergmanInvFun hDo hζ (DirichletSpace.toExactBergman f) - f)‖ = 0
  rw [map_sub, toExactBergman_exactBergmanInvFun, sub_self, norm_zero]

/-- Linear isometric equivalence `DirichletSpace D ζ ≃ₗᵢ[ℂ] exactBergmanSubspace D` sending
`f ↦ deriv f` on any connected open domain `D` with `ζ ∈ D`. -/
noncomputable def dirichletDerivEquiv {D : Set ℂ} {ζ : ℂ}
    (hDo : IsOpen D) (hDc : IsConnected D) (hζ : ζ ∈ D) :
    DirichletSpace D ζ ≃ₗᵢ[ℂ] exactBergmanSubspace D :=
  LinearIsometryEquiv.ofLinearIsometry DirichletSpace.toExactBergman
    { toFun := exactBergmanInvFun hDo hζ
      map_add' := fun u v ↦ by
        refine sub_eq_zero.mp (DirichletSpace.eq_zero_of_norm_eq_zero hDo hDc hζ ?_)
        change ‖DirichletSpace.toExactBergman _‖ = 0
        rw [map_sub, map_add, toExactBergman_exactBergmanInvFun,
          toExactBergman_exactBergmanInvFun, toExactBergman_exactBergmanInvFun, sub_self,
          norm_zero]
      map_smul' := fun c u ↦ by
        refine sub_eq_zero.mp (DirichletSpace.eq_zero_of_norm_eq_zero hDo hDc hζ ?_)
        change ‖DirichletSpace.toExactBergman _‖ = 0
        rw [map_sub, RingHom.id_apply, map_smul, toExactBergman_exactBergmanInvFun,
          toExactBergman_exactBergmanInvFun, sub_self, norm_zero] }
    (LinearMap.ext fun u ↦ toExactBergman_exactBergmanInvFun hDo hζ u)
    (LinearMap.ext fun f ↦ exactBergmanInvFun_toExactBergman hDo hDc hζ f)

@[simp] theorem dirichletDerivEquiv_apply {D : Set ℂ} {ζ : ℂ}
    (hDo : IsOpen D) (hDc : IsConnected D) (hζ : ζ ∈ D) (f : DirichletSpace D ζ) :
    dirichletDerivEquiv hDo hDc hζ f = DirichletSpace.toExactBergman f := by rfl

/-- Completeness of `DirichletSpace D ζ` on any connected open domain `D` with `ζ ∈ D`. -/
theorem completeSpace_dirichletSpace {D : Set ℂ} {ζ : ℂ}
    (hDo : IsOpen D) (hDc : IsConnected D) (hζ : ζ ∈ D) :
    CompleteSpace (DirichletSpace D ζ) := by
  have : CompleteSpace (exactBergmanSubspace D) := completeSpace_exactBergmanSubspace hDo
  exact (dirichletDerivEquiv hDo hDc hζ).toLinearIsometry.isometry.isUniformInducing
    |>.completeSpace_congr (dirichletDerivEquiv hDo hDc hζ).surjective |>.mpr inferInstance

/-- `CompleteSpace` on `DirichletSpace D ζ` for connected open `D` with `ζ ∈ D`. -/
instance instCompleteSpaceDirichletSpace (D : Set ℂ) (ζ : ℂ)
    [Fact (IsOpen D)] [Fact (IsConnected D)] [Fact (ζ ∈ D)] :
    CompleteSpace (DirichletSpace D ζ) :=
  completeSpace_dirichletSpace Fact.out Fact.out Fact.out

/-- Bounded linear derivative-evaluation functional `f ↦ deriv f ζ` on `DirichletSpace D ζ`. -/
noncomputable def dirichletDerivEvalCLM {D : Set ℂ} (hDo : IsOpen D) {ζ : ℂ} (hζ : ζ ∈ D) :
    DirichletSpace D ζ →L[ℂ] ℂ :=
  (exactBergmanEvalCLM hDo hζ).comp DirichletSpace.toExactBergman.toContinuousLinearMap

@[simp] theorem dirichletDerivEvalCLM_apply {D : Set ℂ} (hDo : IsOpen D) {ζ : ℂ} (hζ : ζ ∈ D)
    (f : DirichletSpace D ζ) :
    dirichletDerivEvalCLM hDo hζ f = deriv (f : ℂ → ℂ) ζ := by
  rw [dirichletDerivEvalCLM, ContinuousLinearMap.comp_apply, exactBergmanEvalCLM_apply]
  have hf_diff : DifferentiableOn ℂ (deriv (f : ℂ → ℂ)) D := (f.memDirichlet hDo).1.deriv hDo
  exact eqOn_exactBergmanRepresentative hDo hf_diff
    (DirichletSpace.toExactBergman_coeFn_ae hDo f) hζ

/-! ### 2. Reproducing Kernel and Reduced Bergman Kernel -/

/-- Riesz representer in `exactBergmanSubspace D` of point evaluation at `ζ ∈ D`. -/
noncomputable def exactBergmanRiesz {D : Set ℂ} (hDo : IsOpen D) {ζ : ℂ} (hζ : ζ ∈ D) :
    exactBergmanSubspace D :=
  let _ : CompleteSpace (exactBergmanSubspace D) := completeSpace_exactBergmanSubspace hDo
  (InnerProductSpace.toDual ℂ (exactBergmanSubspace D)).symm (exactBergmanEvalCLM hDo hζ)

/-- Reproducing property of `exactBergmanRiesz hDo hζ` on `exactBergmanSubspace D`. -/
theorem inner_exactBergmanRiesz {D : Set ℂ} (hDo : IsOpen D) {ζ : ℂ} (hζ : ζ ∈ D)
    (u : exactBergmanSubspace D) :
    ⟪exactBergmanRiesz hDo hζ, u⟫_ℂ = exactBergmanRepresentative hDo u ζ := by
  let _ : CompleteSpace (exactBergmanSubspace D) := completeSpace_exactBergmanSubspace hDo
  exact InnerProductSpace.toDual_symm_apply

/-- The reduced Bergman kernel `\tilde{K}_D(z, ζ)` of `D`, defined for `IsOpen D` and `z, ζ ∈ D`
as the unique holomorphic representative on `D` of the Riesz representer of `u ↦ u(ζ)` in
`exactBergmanSubspace D`, and `0` otherwise. -/
noncomputable def reducedBergmanKernel (D : Set ℂ) (z ζ : ℂ) : ℂ := by
  classical
  exact if h : IsOpen D ∧ z ∈ D ∧ ζ ∈ D then
    exactBergmanRepresentative h.1 (exactBergmanRiesz h.1 h.2.2) z
  else 0

/-- Evaluation of `reducedBergmanKernel D z ζ` for `z, ζ ∈ D` on an open set `D`. -/
theorem reducedBergmanKernel_of_mem {D : Set ℂ} (hDo : IsOpen D) {z ζ : ℂ}
    (hz : z ∈ D) (hζ : ζ ∈ D) :
    reducedBergmanKernel D z ζ =
      exactBergmanRepresentative hDo (exactBergmanRiesz hDo hζ) z := by
  classical
  have h : IsOpen D ∧ z ∈ D ∧ ζ ∈ D := ⟨hDo, hz, hζ⟩
  rw [reducedBergmanKernel]; split_ifs; rfl

/-- Vanishing of `reducedBergmanKernel D z ζ` when `¬ (IsOpen D ∧ z ∈ D ∧ ζ ∈ D)`. -/
theorem reducedBergmanKernel_of_not {D : Set ℂ} {z ζ : ℂ}
    (h : ¬ (IsOpen D ∧ z ∈ D ∧ ζ ∈ D)) :
    reducedBergmanKernel D z ζ = 0 := by
  classical
  rw [reducedBergmanKernel]; split_ifs; rfl

private lemma reducedBergmanKernel_eq_inner {D : Set ℂ} (hDo : IsOpen D) {z ζ : ℂ}
    (hz : z ∈ D) (hζ : ζ ∈ D) :
    reducedBergmanKernel D z ζ = ⟪exactBergmanRiesz hDo hz, exactBergmanRiesz hDo hζ⟫_ℂ := by
  rw [reducedBergmanKernel_of_mem hDo hz hζ, ← inner_exactBergmanRiesz hDo hz]

/-- Pointed reproducing kernel `M(·, ζ)` of `DirichletSpace D ζ` on connected open `D`. -/
noncomputable def dirichletReproducingKernel (D : Set ℂ) (ζ : ℂ) : ℂ → ℂ := by
  classical
  exact if h : IsOpen D ∧ IsConnected D ∧ ζ ∈ D then
    ((dirichletDerivEquiv h.1 h.2.1 h.2.2).symm (exactBergmanRiesz h.1 h.2.2) : ℂ → ℂ)
  else 0

/-- Pointed Dirichlet membership of `dirichletReproducingKernel D ζ` on connected open `D`. -/
theorem memPointedDirichlet_dirichletReproducingKernel {D : Set ℂ} {ζ : ℂ}
    (hDo : IsOpen D) (hDc : IsConnected D) (hζ : ζ ∈ D) :
    MemPointedDirichlet D ζ (dirichletReproducingKernel D ζ) := by
  classical
  have h : IsOpen D ∧ IsConnected D ∧ ζ ∈ D := ⟨hDo, hDc, hζ⟩
  have heq : dirichletReproducingKernel D ζ =
      ((dirichletDerivEquiv hDo hDc hζ).symm (exactBergmanRiesz hDo hζ) : ℂ → ℂ) := by
    rw [dirichletReproducingKernel]; split_ifs; rfl
  rw [heq]; exact DirichletSpace.memPointedDirichlet hDo _

/-- Complex derivative of `dirichletReproducingKernel` on connected open `D` (`z, ζ ∈ D`). -/
theorem deriv_dirichletReproducingKernel {D : Set ℂ} {z ζ : ℂ}
    (hDo : IsOpen D) (hDc : IsConnected D) (hz : z ∈ D) (hζ : ζ ∈ D) :
    deriv (dirichletReproducingKernel D ζ) z = reducedBergmanKernel D z ζ := by
  classical
  have h : IsOpen D ∧ IsConnected D ∧ ζ ∈ D := ⟨hDo, hDc, hζ⟩
  let M : DirichletSpace D ζ := (dirichletDerivEquiv hDo hDc hζ).symm (exactBergmanRiesz hDo hζ)
  have heq : dirichletReproducingKernel D ζ = (M : ℂ → ℂ) := by
    rw [dirichletReproducingKernel]; split_ifs; rfl
  rw [heq, reducedBergmanKernel_of_mem hDo hz hζ]
  have hM_to : DirichletSpace.toExactBergman M = exactBergmanRiesz hDo hζ := by
    rw [← dirichletDerivEquiv_apply hDo hDc hζ M]
    exact (dirichletDerivEquiv hDo hDc hζ).apply_symm_apply _
  have hM_diff : DifferentiableOn ℂ (deriv (M : ℂ → ℂ)) D := (M.memDirichlet hDo).1.deriv hDo
  refine (eqOn_exactBergmanRepresentative hDo hM_diff ?_ hz).symm
  rw [← hM_to]; exact DirichletSpace.toExactBergman_coeFn_ae hDo M

/-- Holomorphy of `reducedBergmanKernel D · ζ` in the first variable. -/
theorem differentiableOn_reducedBergmanKernel_left {D : Set ℂ} (hDo : IsOpen D) (ζ : ℂ) :
    DifferentiableOn ℂ (fun z ↦ reducedBergmanKernel D z ζ) D := by
  by_cases hζ : ζ ∈ D
  · refine (differentiableOn_exactBergmanRepresentative hDo (exactBergmanRiesz hDo hζ)).congr ?_
    intro z hz; exact reducedBergmanKernel_of_mem hDo hz hζ
  · refine (differentiableOn_const (0 : ℂ)).congr fun z _ ↦ ?_
    exact reducedBergmanKernel_of_not fun ⟨_, _, h⟩ ↦ hζ h

/-- Square-integrability of `reducedBergmanKernel D · ζ` in the first variable. -/
theorem memLp_reducedBergmanKernel_left (D : Set ℂ) (ζ : ℂ) :
    MemLp (fun ξ ↦ reducedBergmanKernel D ξ ζ) 2 (volume.restrict D) := by
  by_cases h : IsOpen D ∧ ζ ∈ D
  · refine MemLp.ae_eq ?_ (Lp.memLp (exactBergmanRiesz h.1 h.2 : Lp ℂ 2 (volume.restrict D)))
    filter_upwards [coeFn_ae_eq_exactBergmanRepresentative h.1 (exactBergmanRiesz h.1 h.2),
      ae_restrict_mem h.1.measurableSet] with ξ hξ hξD
    exact hξ.trans (reducedBergmanKernel_of_mem h.1 hξD h.2).symm
  · have h0 : (fun ξ ↦ reducedBergmanKernel D ξ ζ) = 0 :=
      funext fun ξ ↦ reducedBergmanKernel_of_not fun ⟨h1, _, h3⟩ ↦ h ⟨h1, h3⟩
    rw [h0]; exact MemLp.zero

/-- `z ↦ reducedBergmanKernel D z ζ` belongs to `exactBergmanSubspace D` (via `toLp`). -/
theorem mem_exactBergmanSubspace_reducedBergmanKernel {D : Set ℂ} (hDo : IsOpen D) (ζ : ℂ) :
    (memLp_reducedBergmanKernel_left D ζ).toLp (fun ξ ↦ reducedBergmanKernel D ξ ζ) ∈
      exactBergmanSubspace D := by
  by_cases hζ : ζ ∈ D
  · have heq : (memLp_reducedBergmanKernel_left D ζ).toLp (fun ξ ↦ reducedBergmanKernel D ξ ζ) =
        (exactBergmanRiesz hDo hζ : Lp ℂ 2 (volume.restrict D)) := by
      apply Lp.ext
      filter_upwards [(memLp_reducedBergmanKernel_left D ζ).coeFn_toLp,
        coeFn_ae_eq_exactBergmanRepresentative hDo (exactBergmanRiesz hDo hζ),
        ae_restrict_mem hDo.measurableSet] with ξ h1 h2 hξ
      have h3 := reducedBergmanKernel_of_mem hDo hξ hζ
      exact h1.trans (h3.trans h2.symm)
    rw [heq]; exact (exactBergmanRiesz hDo hζ).2
  · have heq : (memLp_reducedBergmanKernel_left D ζ).toLp (fun ξ ↦ reducedBergmanKernel D ξ ζ) =
        0 := by
      apply Lp.ext
      filter_upwards [(memLp_reducedBergmanKernel_left D ζ).coeFn_toLp,
        Lp.coeFn_zero ℂ 2 (volume.restrict D)] with ξ h1 h2
      have h0 : reducedBergmanKernel D ξ ζ = 0 :=
        reducedBergmanKernel_of_not fun ⟨_, _, h⟩ ↦ hζ h
      exact h1.trans (h0.trans h2.symm)
    rw [heq]; exact Submodule.zero_mem _

/-- Reproducing identity for derivatives of Dirichlet functions against `reducedBergmanKernel`. -/
theorem reducedBergmanKernel_reproducing {D : Set ℂ} (hDo : IsOpen D) {ζ : ℂ} (hζ : ζ ∈ D)
    {f : ℂ → ℂ} (hf : MemDirichlet D f) :
    deriv f ζ = ∫ z in D, deriv f z * starRingEnd ℂ (reducedBergmanKernel D z ζ) := by
  let u := exactBergmanOfDirichlet hDo hf
  have hrep := inner_exactBergmanRiesz hDo hζ u
  rw [exactBergmanRepresentative_ofDirichlet hDo hf hζ] at hrep; rw [← hrep]
  change ⟪(exactBergmanRiesz hDo hζ : Lp ℂ 2 (volume.restrict D)),
    hf.2.toLp (deriv f)⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq_exactBergmanRepresentative hDo (exactBergmanRiesz hDo hζ),
    hf.2.coeFn_toLp, ae_restrict_mem hDo.measurableSet] with z hk hu_ae hz
  rw [hk, hu_ae, ← reducedBergmanKernel_of_mem hDo hz hζ, RCLike.inner_apply, mul_comm]

/-- Reproducing identity in terms of `dirichletInner` and `dirichletReproducingKernel`. -/
theorem dirichletInner_dirichletReproducingKernel {D : Set ℂ} (hDo : IsOpen D)
    (hDc : IsConnected D) {ζ : ℂ} (hζ : ζ ∈ D) {f : ℂ → ℂ} (hf : MemDirichlet D f) :
    dirichletInner D f (dirichletReproducingKernel D ζ) = deriv f ζ := by
  rw [dirichletInner_def, reducedBergmanKernel_reproducing hDo hζ hf]
  refine setIntegral_congr_fun hDo.measurableSet fun z hz ↦ ?_
  rw [deriv_dirichletReproducingKernel hDo hDc hz hζ]

/-- Self-reproducing identity of `reducedBergmanKernel`. -/
theorem reducedBergmanKernel_self_reproducing {D : Set ℂ} (hDo : IsOpen D) {z ζ : ℂ}
    (hz : z ∈ D) (hζ : ζ ∈ D) :
    reducedBergmanKernel D z ζ =
      ∫ ξ in D, reducedBergmanKernel D ξ ζ * starRingEnd ℂ (reducedBergmanKernel D ξ z) := by
  rw [reducedBergmanKernel_eq_inner hDo hz hζ]
  change ⟪(exactBergmanRiesz hDo hz : Lp ℂ 2 (volume.restrict D)),
    (exactBergmanRiesz hDo hζ : Lp ℂ 2 (volume.restrict D))⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq_exactBergmanRepresentative hDo (exactBergmanRiesz hDo hz),
    coeFn_ae_eq_exactBergmanRepresentative hDo (exactBergmanRiesz hDo hζ),
    ae_restrict_mem hDo.measurableSet] with ξ hkz hkζ hξ
  rw [hkz, hkζ, ← reducedBergmanKernel_of_mem hDo hξ hz, ← reducedBergmanKernel_of_mem hDo hξ hζ,
    RCLike.inner_apply, mul_comm]

/-- Hermitian symmetry of `reducedBergmanKernel`. -/
theorem reducedBergmanKernel_conj_symm (D : Set ℂ) (z ζ : ℂ) :
    starRingEnd ℂ (reducedBergmanKernel D z ζ) = reducedBergmanKernel D ζ z := by
  by_cases h : IsOpen D ∧ z ∈ D ∧ ζ ∈ D
  · rw [reducedBergmanKernel_eq_inner h.1 h.2.1 h.2.2,
      reducedBergmanKernel_eq_inner h.1 h.2.2 h.2.1]
    exact inner_conj_symm (exactBergmanRiesz h.1 h.2.2) (exactBergmanRiesz h.1 h.2.1)
  · have h' : ¬ (IsOpen D ∧ ζ ∈ D ∧ z ∈ D) := fun ⟨h1, h2, h3⟩ ↦ h ⟨h1, h3, h2⟩
    rw [reducedBergmanKernel_of_not h, reducedBergmanKernel_of_not h', map_zero]

private lemma reducedBergmanKernel_diag_eq_norm_sq {D : Set ℂ} (hDo : IsOpen D) {ζ : ℂ}
    (hζ : ζ ∈ D) :
    reducedBergmanKernel D ζ ζ = ((‖exactBergmanRiesz hDo hζ‖ ^ 2 : ℝ) : ℂ) := by
  rw [reducedBergmanKernel_eq_inner hDo hζ hζ, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

@[simp] theorem reducedBergmanKernel_diag_im (D : Set ℂ) (ζ : ℂ) :
    (reducedBergmanKernel D ζ ζ).im = 0 := by
  by_cases h : IsOpen D ∧ ζ ∈ D
  · rw [reducedBergmanKernel_diag_eq_norm_sq h.1 h.2, Complex.ofReal_im]
  · rw [reducedBergmanKernel_of_not fun ⟨h1, h2, _⟩ ↦ h ⟨h1, h2⟩, Complex.zero_im]

/-- Nonnegativity of the real part of the diagonal kernel `reducedBergmanKernel D ζ ζ`. -/
theorem reducedBergmanKernel_diag_re_nonneg (D : Set ℂ) (ζ : ℂ) :
    0 ≤ (reducedBergmanKernel D ζ ζ).re := by
  by_cases h : IsOpen D ∧ ζ ∈ D
  · rw [reducedBergmanKernel_diag_eq_norm_sq h.1 h.2, Complex.ofReal_re]; exact sq_nonneg _
  · rw [reducedBergmanKernel_of_not fun ⟨h1, h2, _⟩ ↦ h ⟨h1, h2⟩, Complex.zero_re]

/-- The diagonal kernel `reducedBergmanKernel D ζ ζ` is real-valued. -/
theorem reducedBergmanKernel_diag_eq_ofReal_re (D : Set ℂ) (ζ : ℂ) :
    reducedBergmanKernel D ζ ζ = ((reducedBergmanKernel D ζ ζ).re : ℂ) := by
  have h := Complex.re_add_im (reducedBergmanKernel D ζ ζ)
  rw [reducedBergmanKernel_diag_im, Complex.ofReal_zero, zero_mul, add_zero] at h
  exact h.symm

/-- Norm of `reducedBergmanKernel D ζ ζ` equals its real part. -/
theorem norm_reducedBergmanKernel_diag (D : Set ℂ) (ζ : ℂ) :
    ‖reducedBergmanKernel D ζ ζ‖ = (reducedBergmanKernel D ζ ζ).re := by
  conv_lhs => rw [reducedBergmanKernel_diag_eq_ofReal_re]
  rw [Complex.norm_real, Real.norm_of_nonneg (reducedBergmanKernel_diag_re_nonneg D ζ)]

/-- Anti-holomorphy of `reducedBergmanKernel D z ·` in the second variable. -/
theorem differentiableOn_reducedBergmanKernel_conj_right {D : Set ℂ} (hDo : IsOpen D) (z : ℂ) :
    DifferentiableOn ℂ (fun w ↦ reducedBergmanKernel D z (starRingEnd ℂ w))
      ((starRingEnd ℂ) '' D) := by
  intro w hw
  obtain ⟨ζ, hζ, rfl⟩ := hw
  have hleft : DifferentiableAt ℂ (fun u ↦ reducedBergmanKernel D u z) ζ :=
    (differentiableOn_reducedBergmanKernel_left hDo z).differentiableAt (hDo.mem_nhds hζ)
  have hstar : DifferentiableAt ℂ (fun u ↦ star (reducedBergmanKernel D (star u) z)) (star ζ) :=
    hleft.star_star
  refine hstar.differentiableWithinAt.congr (fun u _ ↦ ?_) ?_
  · change reducedBergmanKernel D z (star u) = star (reducedBergmanKernel D (star u) z)
    exact (reducedBergmanKernel_conj_symm D (star u) z).symm
  · change reducedBergmanKernel D z (star (star ζ)) =
      star (reducedBergmanKernel D (star (star ζ)) z)
    exact (reducedBergmanKernel_conj_symm D (star (star ζ)) z).symm

/-- Cauchy–Schwarz inequality for `reducedBergmanKernel` (real-part diagonal form). -/
theorem norm_reducedBergmanKernel_sq_le_re (D : Set ℂ) (ζ z : ℂ) :
    ‖reducedBergmanKernel D ζ z‖ ^ 2 ≤
      (reducedBergmanKernel D ζ ζ).re * (reducedBergmanKernel D z z).re := by
  by_cases h : IsOpen D ∧ ζ ∈ D ∧ z ∈ D
  · rw [reducedBergmanKernel_eq_inner h.1 h.2.1 h.2.2,
      reducedBergmanKernel_diag_eq_norm_sq h.1 h.2.1,
      reducedBergmanKernel_diag_eq_norm_sq h.1 h.2.2,
      Complex.ofReal_re, Complex.ofReal_re, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_inner_le_norm (exactBergmanRiesz h.1 h.2.1) (exactBergmanRiesz h.1 h.2.2)) 2
  · rw [reducedBergmanKernel_of_not h, norm_zero, sq, mul_zero]
    exact mul_nonneg (reducedBergmanKernel_diag_re_nonneg D ζ)
      (reducedBergmanKernel_diag_re_nonneg D z)

/-- Cauchy–Schwarz inequality for `reducedBergmanKernel` (norm diagonal form). -/
theorem norm_reducedBergmanKernel_sq_le (D : Set ℂ) (ζ z : ℂ) :
    ‖reducedBergmanKernel D ζ z‖ ^ 2 ≤
      ‖reducedBergmanKernel D ζ ζ‖ * ‖reducedBergmanKernel D z z‖ := by
  rw [norm_reducedBergmanKernel_diag, norm_reducedBergmanKernel_diag]
  exact norm_reducedBergmanKernel_sq_le_re D ζ z

/-- Strict positivity of the diagonal reduced Bergman kernel on bounded open sets. -/
theorem reducedBergmanKernel_diag_re_pos_of_isBounded {D : Set ℂ} (hDo : IsOpen D)
    (hbdd : Bornology.IsBounded D) {ζ : ℂ} (hζ : ζ ∈ D) :
    0 < (reducedBergmanKernel D ζ ζ).re := by
  have : Fact (volume D < ⊤) := ⟨hbdd.measure_lt_top⟩
  let f : ℂ → ℂ := fun z ↦ z - ζ
  have hderiv : deriv f = fun _ ↦ (1 : ℂ) :=
    funext fun z ↦ ((hasDerivAt_id z).sub_const ζ).deriv
  have hf : MemDirichlet D f := by
    refine ⟨differentiable_id.differentiableOn.sub_const ζ, ?_⟩
    rw [hderiv]; exact memLp_const (1 : ℂ)
  have hrep := inner_exactBergmanRiesz hDo hζ (exactBergmanOfDirichlet hDo hf)
  rw [exactBergmanRepresentative_ofDirichlet hDo hf hζ, hderiv] at hrep
  have hne : exactBergmanRiesz hDo hζ ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hrep; exact zero_ne_one hrep
  rw [reducedBergmanKernel_diag_eq_norm_sq hDo hζ, Complex.ofReal_re]
  exact pow_pos (norm_pos_iff.mpr hne) 2

/-- Uniqueness characterization of `reducedBergmanKernel D · ζ`: any element of
`exactBergmanSubspace D` with holomorphic representative `K` on `D` that reproduces `deriv f ζ`
for all `MemDirichlet D f` agrees with `reducedBergmanKernel D · ζ` on `D`. -/
theorem eqOn_reducedBergmanKernel_of_reproducing {D : Set ℂ} (hDo : IsOpen D) {ζ : ℂ}
    (hζ : ζ ∈ D) {K : ℂ → ℂ}
    (hK_mem : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G D ∧ EqOn (deriv G) K D ∧
      MemLp K 2 (volume.restrict D))
    (hrep : ∀ f : ℂ → ℂ, MemDirichlet D f →
      deriv f ζ = ∫ z in D, deriv f z * starRingEnd ℂ (K z)) :
    EqOn K (fun z ↦ reducedBergmanKernel D z ζ) D := by
  have : CompleteSpace (exactBergmanSubspace D) := completeSpace_exactBergmanSubspace hDo
  obtain ⟨G, hG_diff, hGK, hK_lp⟩ := hK_mem
  have hG_dir : MemDirichlet D G := ⟨hG_diff, MemLp.ae_eq (by
    filter_upwards [ae_restrict_mem hDo.measurableSet] with z hz
    exact (hGK hz).symm) hK_lp⟩
  let uK : exactBergmanSubspace D := exactBergmanOfDirichlet hDo hG_dir
  have huK_eq : uK = exactBergmanRiesz hDo hζ := by
    refine ext_inner_right ℂ fun v ↦ ?_
    obtain ⟨f, hf_diff, hv_ae⟩ := (mem_exactBergmanSubspace_iff hDo).mp v.2
    have hf_dir : MemDirichlet D f := ⟨hf_diff, MemLp.ae_eq hv_ae (Lp.memLp v.1)⟩
    rw [inner_exactBergmanRiesz hDo hζ v,
      eqOn_exactBergmanRepresentative hDo (hf_diff.deriv hDo) hv_ae hζ,
      hrep f hf_dir]
    change ⟪hG_dir.2.toLp (deriv G), (v : Lp ℂ 2 (volume.restrict D))⟫_ℂ = _
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG_dir.2.coeFn_toLp, hv_ae, ae_restrict_mem hDo.measurableSet] with z hG hv hz
    rw [hG, hv, hGK hz, RCLike.inner_apply, mul_comm]
  intro z hz
  change K z = reducedBergmanKernel D z ζ
  rw [reducedBergmanKernel_of_mem hDo hz hζ, ← huK_eq,
    exactBergmanRepresentative_ofDirichlet hDo hG_dir hz, hGK hz]

/-- Biholomorphic transformation law for `reducedBergmanKernel`. -/
theorem reducedBergmanKernel_biholomorph {D₁ D₂ : Set ℂ} {φ : ℂ → ℂ} {z ζ : ℂ}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hφ : DifferentiableOn ℂ φ D₁)
    (hbij : BijOn φ D₁ D₂) (hz : z ∈ D₁) (hζ : ζ ∈ D₁) :
    reducedBergmanKernel D₁ z ζ =
      reducedBergmanKernel D₂ (φ z) (φ ζ) * deriv φ z * starRingEnd ℂ (deriv φ ζ) := by
  let ψ : ℂ → ℂ := Function.invFunOn φ D₁
  have hψ_bij : BijOn ψ D₂ D₁ :=
    ⟨hbij.surjOn.mapsTo_invFunOn, hbij.surjOn.rightInvOn_invFunOn.injOn,
      fun u hu ↦ ⟨φ u, hbij.mapsTo hu, hbij.injOn.leftInvOn_invFunOn hu⟩⟩
  have hψ_diff : DifferentiableOn ℂ ψ D₂ := by
    have h := DifferentiableOn.invFunOn hφ hD₁ hbij.injOn; rwa [hbij.image_eq] at h
  have hφζ : φ ζ ∈ D₂ := hbij.mapsTo hζ
  obtain ⟨G₂, hG₂_diff, hG₂_ae⟩ := (mem_exactBergmanSubspace_iff hD₂).mp
    (exactBergmanRiesz hD₂ hφζ).2
  have hG₂_eq : EqOn (deriv G₂) (fun w ↦ reducedBergmanKernel D₂ w (φ ζ)) D₂ := by
    intro w hw
    change deriv G₂ w = reducedBergmanKernel D₂ w (φ ζ)
    rw [reducedBergmanKernel_of_mem hD₂ hw hφζ]
    exact (eqOn_exactBergmanRepresentative hD₂ (hG₂_diff.deriv hD₂) hG₂_ae hw).symm
  have hG₂_dir : MemDirichlet D₂ G₂ := ⟨hG₂_diff,
    MemLp.ae_eq (by
      filter_upwards [ae_restrict_mem hD₂.measurableSet] with w hw
      exact (hG₂_eq hw).symm) (memLp_reducedBergmanKernel_left D₂ (φ ζ))⟩
  let G₁ : ℂ → ℂ := starRingEnd ℂ (deriv φ ζ) • (G₂ ∘ φ)
  have hG₁_dir : MemDirichlet D₁ G₁ :=
    (hG₂_dir.comp_biholomorph hD₁ hD₂ hφ hbij).const_smul _
  let K₁ : ℂ → ℂ := fun u ↦
    reducedBergmanKernel D₂ (φ u) (φ ζ) * deriv φ u * starRingEnd ℂ (deriv φ ζ)
  have hK₁_eq : EqOn (deriv G₁) K₁ D₁ := fun u hu ↦ by
    have hdφ : DifferentiableAt ℂ φ u := hφ.differentiableAt (hD₁.mem_nhds hu)
    have hdG₂ : DifferentiableAt ℂ G₂ (φ u) :=
      hG₂_diff.differentiableAt (hD₂.mem_nhds (hbij.mapsTo hu))
    change deriv (starRingEnd ℂ (deriv φ ζ) • (G₂ ∘ φ)) u = K₁ u
    rw [deriv_const_smul_field (starRingEnd ℂ (deriv φ ζ)), deriv_comp u hdG₂ hdφ,
      hG₂_eq (hbij.mapsTo hu), smul_eq_mul]
    dsimp only [K₁]; ring
  have hK₁_lp : MemLp K₁ 2 (volume.restrict D₁) := MemLp.ae_eq (by
    filter_upwards [ae_restrict_mem hD₁.measurableSet] with u hu
    exact hK₁_eq hu) hG₁_dir.2
  refine (eqOn_reducedBergmanKernel_of_reproducing hD₁ hζ
    ⟨G₁, hG₁_dir.1, hK₁_eq, hK₁_lp⟩ (fun f hf ↦ ?_) hz).symm
  let f₂ : ℂ → ℂ := f ∘ ψ
  have hf₂_dir : MemDirichlet D₂ f₂ := hf.comp_biholomorph hD₂ hD₁ hψ_diff hψ_bij
  have hrep₂ := reducedBergmanKernel_reproducing hD₂ hφζ hf₂_dir
  have hψ_left : ∀ u ∈ D₁, ψ (φ u) = u := fun u hu ↦ hbij.injOn.leftInvOn_invFunOn hu
  have hψ_der_at : ∀ u ∈ D₁, deriv ψ (φ u) = (deriv φ u)⁻¹ := fun u hu ↦
    (TauCeti.hasDerivAt_invFunOn hφ hD₁ hbij.injOn hu).deriv
  have hdφ_ne : ∀ u ∈ D₁, deriv φ u ≠ 0 := fun u hu ↦
    TauCeti.deriv_ne_zero_of_injOn hφ hD₁ hbij.injOn hu
  have hf₂_der : ∀ u ∈ D₁, deriv f₂ (φ u) = deriv f u * (deriv φ u)⁻¹ := fun u hu ↦ by
    have hdψ : DifferentiableAt ℂ ψ (φ u) :=
      hψ_diff.differentiableAt (hD₂.mem_nhds (hbij.mapsTo hu))
    have hdf : DifferentiableAt ℂ f (ψ (φ u)) := by
      rw [hψ_left u hu]; exact hf.1.differentiableAt (hD₁.mem_nhds hu)
    rw [deriv_comp (φ u) hdf hdψ, hψ_left u hu, hψ_der_at u hu]
  have hint_eq : ∫ z in D₂, deriv f₂ z * starRingEnd ℂ (reducedBergmanKernel D₂ z (φ ζ)) =
      ∫ u in D₁, ‖deriv φ u‖ ^ 2 •
        (deriv f₂ (φ u) * starRingEnd ℂ (reducedBergmanKernel D₂ (φ u) (φ ζ))) := by
    have hcov := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
      (fun u hu ↦ hφ.differentiableAt (hD₁.mem_nhds hu)) hD₁.measurableSet hbij.injOn
      (fun z ↦ deriv f₂ z * starRingEnd ℂ (reducedBergmanKernel D₂ z (φ ζ)))
    rwa [hbij.image_eq] at hcov
  rw [hint_eq, hf₂_der ζ hζ] at hrep₂
  have hmul := congrArg (· * deriv φ ζ) hrep₂
  rw [mul_assoc, inv_mul_cancel₀ (hdφ_ne ζ hζ), mul_one, ← integral_mul_const] at hmul
  rw [hmul]
  refine setIntegral_congr_fun hD₁.measurableSet fun u hu ↦ ?_
  dsimp only [K₁]
  rw [hf₂_der u hu, Complex.real_smul]
  have hsq : ((‖deriv φ u‖ ^ 2 : ℝ) : ℂ) = deriv φ u * starRingEnd ℂ (deriv φ u) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [hsq, map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  field_simp [hdφ_ne u hu]

/-- On any simply connected open set `D`, every square-integrable holomorphic function has a
global holomorphic primitive, so `exactBergmanSubspace D = TauCeti.bergmanSpace ℂ ⟨D, hDo⟩`. -/
theorem exactBergmanSubspace_eq_bergmanSpace {D : Set ℂ} (hDo : IsOpen D)
    (hDs : IsSimplyConnected D) :
    exactBergmanSubspace D = TauCeti.bergmanSpace ℂ ⟨D, hDo⟩ := by
  ext u
  rw [mem_exactBergmanSubspace_iff hDo, TauCeti.mem_bergmanSpace_iff]
  constructor
  · rintro ⟨f, hf, hu⟩
    exact ⟨deriv f, hf.deriv hDo, hu⟩
  · rintro ⟨g, hg, hu⟩
    obtain ⟨F, hF⟩ := TauCeti.Contour.isExactOn_of_filledHull_subset hDo
      (hDs.filledHull_subset hDo) hg
    refine ⟨F, fun z hz ↦ (hF z hz).differentiableAt.differentiableWithinAt, hu.trans ?_⟩
    filter_upwards [ae_restrict_mem hDo.measurableSet] with z hz
    exact (hF z hz).deriv.symm

/-- On a simply connected open set `D`, `reducedBergmanKernel D` is the full Bergman reproducing
kernel of `L²` holomorphic functions on `D`. -/
theorem bergman_reproducing_of_isSimplyConnected {D : Set ℂ} (hDo : IsOpen D)
    (hDs : IsSimplyConnected D) {ζ : ℂ} (hζ : ζ ∈ D) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g D) (hm : MemLp g 2 (volume.restrict D)) :
    g ζ = ∫ z in D, g z * starRingEnd ℂ (reducedBergmanKernel D z ζ) := by
  obtain ⟨F, hF⟩ := TauCeti.Contour.isExactOn_of_filledHull_subset hDo
    (hDs.filledHull_subset hDo) hg
  have hderiv : EqOn (deriv F) g D := fun z hz ↦ (hF z hz).deriv
  have hF_dir : MemDirichlet D F :=
    ⟨fun z hz ↦ (hF z hz).differentiableAt.differentiableWithinAt,
      MemLp.ae_eq (by
        filter_upwards [ae_restrict_mem hDo.measurableSet] with z hz
        exact (hderiv hz).symm) hm⟩
  rw [← hderiv hζ, reducedBergmanKernel_reproducing hDo hζ hF_dir]
  refine setIntegral_congr_fun hDo.measurableSet fun z hz ↦ ?_
  rw [hderiv hz]

/-! ### 3. Span Metric -/

/-- The span metric density `s_D(ζ)` of a planar set `D` at `ζ`:
`sup { ‖deriv f ζ‖ ^ 2 | MemDirichlet D f ∧ dirichletIntegral D f ≤ π }`. -/
@[expose] noncomputable def spanMetric (D : Set ℂ) (ζ : ℂ) : ℝ :=
  sSup {t : ℝ | ∃ f : ℂ → ℂ, MemDirichlet D f ∧ dirichletIntegral D f ≤ Real.pi ∧
    t = ‖deriv f ζ‖ ^ 2}

/-- Definitional expansion of `spanMetric`. -/
theorem spanMetric_def (D : Set ℂ) (ζ : ℂ) :
    spanMetric D ζ =
      sSup {t : ℝ | ∃ f : ℂ → ℂ, MemDirichlet D f ∧ dirichletIntegral D f ≤ Real.pi ∧
        t = ‖deriv f ζ‖ ^ 2} := rfl

private lemma zero_mem_spanMetric_set (D : Set ℂ) (ζ : ℂ) :
    (0 : ℝ) ∈ {t : ℝ | ∃ f : ℂ → ℂ, MemDirichlet D f ∧ dirichletIntegral D f ≤ Real.pi ∧
      t = ‖deriv f ζ‖ ^ 2} :=
  ⟨0, MemDirichlet.zero D, by simp [Real.pi_pos.le], by simp⟩

/-- The span metric is always nonnegative. -/
theorem spanMetric_nonneg (D : Set ℂ) (ζ : ℂ) : 0 ≤ spanMetric D ζ := by
  rw [spanMetric_def]
  by_cases hbdd : BddAbove {t : ℝ | ∃ f : ℂ → ℂ, MemDirichlet D f ∧
      dirichletIntegral D f ≤ Real.pi ∧ t = ‖deriv f ζ‖ ^ 2}
  · exact le_csSup hbdd (zero_mem_spanMetric_set D ζ)
  · rw [Real.sSup_of_not_bddAbove hbdd]

private lemma bddAbove_spanMetric_set {D : Set ℂ} (hDo : IsOpen D) {z : ℂ} (hz : z ∈ D) :
    ∀ t ∈ {t : ℝ | ∃ f : ℂ → ℂ, MemDirichlet D f ∧ dirichletIntegral D f ≤ Real.pi ∧
      t = ‖deriv f z‖ ^ 2}, t ≤ Real.pi * (reducedBergmanKernel D z z).re := by
  rintro t ⟨f, hf, hpi, rfl⟩
  let u := exactBergmanOfDirichlet hDo hf
  have hrep := inner_exactBergmanRiesz hDo hz u
  rw [exactBergmanRepresentative_ofDirichlet hDo hf hz] at hrep
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (exactBergmanRiesz hDo hz) u
  rw [hrep] at hcs
  have hsq : ‖deriv f z‖ ^ 2 ≤ ‖exactBergmanRiesz hDo hz‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  rw [norm_exactBergmanOfDirichlet_sq hDo hf] at hsq
  have hdiag : (reducedBergmanKernel D z z).re = ‖exactBergmanRiesz hDo hz‖ ^ 2 := by
    rw [reducedBergmanKernel_diag_eq_norm_sq hDo hz, Complex.ofReal_re]
  rw [hdiag, mul_comm Real.pi]
  exact hsq.trans (mul_le_mul_of_nonneg_left hpi (sq_nonneg _))

/-- Exact identity between the span metric and the diagonal reduced Bergman kernel:
`spanMetric D z = π * (reducedBergmanKernel D z z).re`. -/
theorem spanMetric_eq_pi_mul_reducedBergmanKernel {D : Set ℂ} (hDo : IsOpen D) {z : ℂ}
    (hz : z ∈ D) :
    spanMetric D z = Real.pi * (reducedBergmanKernel D z z).re := by
  have hbdd : BddAbove {t : ℝ | ∃ f : ℂ → ℂ, MemDirichlet D f ∧
      dirichletIntegral D f ≤ Real.pi ∧ t = ‖deriv f z‖ ^ 2} :=
    ⟨Real.pi * (reducedBergmanKernel D z z).re, bddAbove_spanMetric_set hDo hz⟩
  refine le_antisymm ?_ ?_
  · rw [spanMetric_def]
    exact csSup_le ⟨0, zero_mem_spanMetric_set D z⟩ (bddAbove_spanMetric_set hDo hz)
  · let k := exactBergmanRiesz hDo hz
    have hdiag : (reducedBergmanKernel D z z).re = ‖k‖ ^ 2 := by
      rw [reducedBergmanKernel_diag_eq_norm_sq hDo hz, Complex.ofReal_re]
    by_cases hk0 : ‖k‖ = 0
    · rw [hdiag, hk0, sq, mul_zero, mul_zero]; exact spanMetric_nonneg D z
    · obtain ⟨g, hg_diff, hg_ae⟩ := (mem_exactBergmanSubspace_iff hDo).mp k.2
      have hg_dir : MemDirichlet D g := ⟨hg_diff, MemLp.ae_eq hg_ae (Lp.memLp k.1)⟩
      have hg_der_z : deriv g z = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
        have heq := eqOn_exactBergmanRepresentative hDo (hg_diff.deriv hDo) hg_ae hz
        rw [← heq, ← reducedBergmanKernel_of_mem hDo hz hz,
          reducedBergmanKernel_diag_eq_norm_sq hDo hz]
      have hg_energy : dirichletIntegral D g = ‖k‖ ^ 2 := by
        rw [← norm_exactBergmanOfDirichlet_sq hDo hg_dir]
        have heq_lp : (exactBergmanOfDirichlet hDo hg_dir : Lp ℂ 2 (volume.restrict D)) = k.1 := by
          apply Lp.ext; exact hg_dir.2.coeFn_toLp.trans hg_ae.symm
        change ‖(exactBergmanOfDirichlet hDo hg_dir : Lp ℂ 2 (volume.restrict D))‖ ^ 2 = ‖k‖ ^ 2
        rw [heq_lp]; rfl
      let c : ℝ := Real.sqrt Real.pi / ‖k‖
      have hc_nn : 0 ≤ c := by positivity
      let f : ℂ → ℂ := (c : ℂ) • g
      have hf_dir : MemDirichlet D f := hg_dir.const_smul (c : ℂ)
      have hf_energy : dirichletIntegral D f ≤ Real.pi := by
        rw [dirichletIntegral_const_smul, Complex.norm_real, Real.norm_of_nonneg hc_nn,
          hg_energy, div_pow, Real.sq_sqrt Real.pi_pos.le, div_mul_cancel₀ _ (pow_ne_zero 2 hk0)]
      have hf_val : Real.pi * (reducedBergmanKernel D z z).re = ‖deriv f z‖ ^ 2 := by
        rw [hdiag]
        change Real.pi * ‖k‖ ^ 2 = ‖deriv ((c : ℂ) • g) z‖ ^ 2
        rw [deriv_const_smul_field (c : ℂ), hg_der_z, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hc_nn, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖k‖),
          mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le]
        field_simp [hk0]
      rw [spanMetric_def]
      exact le_csSup hbdd ⟨f, hf_dir, hf_energy, hf_val⟩

/-- Complex-cast form of `spanMetric_eq_pi_mul_reducedBergmanKernel`. -/
theorem ofReal_spanMetric_eq_pi_mul_reducedBergmanKernel {D : Set ℂ} (hDo : IsOpen D)
    {z : ℂ} (hz : z ∈ D) :
    (spanMetric D z : ℂ) = (Real.pi : ℂ) * reducedBergmanKernel D z z := by
  rw [spanMetric_eq_pi_mul_reducedBergmanKernel hDo hz, Complex.ofReal_mul,
    ← reducedBergmanKernel_diag_eq_ofReal_re]

/-- Domain monotonicity: `D₁ ⊆ D₂` implies `spanMetric D₂ ζ ≤ spanMetric D₁ ζ`. -/
theorem spanMetric_anti {D₁ D₂ : Set ℂ} {ζ : ℂ} (hD₁ : IsOpen D₁)
    (hsub : D₁ ⊆ D₂) (hζ : ζ ∈ D₁) :
    spanMetric D₂ ζ ≤ spanMetric D₁ ζ := by
  rw [spanMetric_def, spanMetric_def]
  refine csSup_le_csSup ⟨_, bddAbove_spanMetric_set hD₁ hζ⟩ ⟨0, zero_mem_spanMetric_set D₂ ζ⟩ ?_
  rintro t ⟨f, hf, hpi, rfl⟩
  refine ⟨f, hf.mono hsub, ?_, rfl⟩
  exact (setIntegral_mono_set hf.integrableOn_norm_deriv_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset).trans hpi

/-- Conformal pullback invariance of the span metric under biholomorphic maps. -/
theorem spanMetric_pullback {D₁ D₂ : Set ℂ} {φ : ℂ → ℂ} {z : ℂ}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hφ : DifferentiableOn ℂ φ D₁)
    (hbij : BijOn φ D₁ D₂) (hz : z ∈ D₁) :
    spanMetric D₂ (φ z) * ‖deriv φ z‖ ^ 2 = spanMetric D₁ z := by
  rw [spanMetric_eq_pi_mul_reducedBergmanKernel hD₁ hz,
    spanMetric_eq_pi_mul_reducedBergmanKernel hD₂ (hbij.mapsTo hz),
    reducedBergmanKernel_biholomorph hD₁ hD₂ hφ hbij hz hz]
  have hsq : deriv φ z * starRingEnd ℂ (deriv φ z) = ((‖deriv φ z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc (reducedBergmanKernel D₂ (φ z) (φ z)), hsq, Complex.re_mul_ofReal]
  ring

/-- Strict positivity of `spanMetric` on any bounded open domain. -/
theorem spanMetric_pos_of_isBounded {D : Set ℂ} {ζ : ℂ} (hDo : IsOpen D)
    (hbdd : Bornology.IsBounded D) (hζ : ζ ∈ D) :
    0 < spanMetric D ζ := by
  rw [spanMetric_eq_pi_mul_reducedBergmanKernel hDo hζ]
  exact mul_pos Real.pi_pos (reducedBergmanKernel_diag_re_pos_of_isBounded hDo hbdd hζ)

end Papers.arxiv_2011_15022
