module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Timsit, "Moduli of Legendrian
   foliations and quadratic differentials in the Heisenberg group", arXiv:2012.02694,
   https://arxiv.org/abs/2012.02694, DOI: https://doi.org/10.2140/pjm.2021.314.233. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02694.CRQuadraticDifferential

/-!
# Exterior Subbundles `∧², ∧^{1,1}, ∧^{2,0}` and Heisenberg Coframe Pullback Weights

Formalization of the Section 1.1 CR exterior bundle geometry from Robin Timsit, *Moduli of
Legendrian foliations and quadratic differentials in the Heisenberg group* (`arXiv:2012.02694`,
`main.tex` line 196 and Definition `\ref{def104}`):

1. **Complexified 2-forms and CR form splitting** (`main.tex:196`): `complexifyAlt2`, `alt2Wedge`,
   `wedge2Fiber`, `wedge11Fiber`, `wedge20Fiber`, and the 3D direct-sum splitting
   `disjoint_wedge11Fiber_wedge20Fiber` and `wedge11Fiber_sup_wedge20Fiber_eq`.
2. **Fiber pullbacks and Heisenberg CR pullback weights**: `contactAnnihilatorPullback`,
   `lambda10Pullback`, `wedge20Pullback`, `wedge11Pullback`, `crQDPullbackFiber`, canonical forms
   `heisenbergOmegaAnnihilator`, `heisenbergOmegaDZ`, `heisenbergOmegaDZBar`, and exact `C^2`
   analytic CR pullback weights (`‖ψ‖^2`, `ψ`, `ψ^2 * star ψ`, `ψ * star ψ ^ 2`).

## Formalization Notes

None in this module (global Definition `\ref{def104}` operators and Proposition `\ref{prop105}`
flattening, together with the right-translation counterexample, are formalized in
`Papers.arxiv_2012_02694.SphericalCRFlattening`).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Bundle Complex CRManifold Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ComplexConjugate ContDiff Manifold TensorProduct

local notation:max "Euclid3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Complexified 2-Forms and CR Form Subbundles `∧², ∧^{1,1}, ∧^{2,0}` (`main.tex:196`) -/

section ComplexTwoForms

private lemma comp_vec2 {A B : Type*} (f : A → B) (a₁ a₂ : A) :
    f ∘ ![a₁, a₂] = ![f a₁, f a₂] := by
  ext i; fin_cases i <;> rfl

private lemma alt2_swap {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (η : W [⋀^Fin 2]→L[ℝ] ℂ) (u v : W) : η ![u, v] = -η ![v, u] := by
  have hs := η.map_swap ![v, u] (by decide : (0 : Fin 2) ≠ 1)
  rwa [show (![v, u] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![u, v] by
    ext i; fin_cases i <;> rfl] at hs

private lemma alt2_add_left {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (η : W [⋀^Fin 2]→L[ℝ] ℂ) (u₁ u₂ v : W) :
    η ![u₁ + u₂, v] = η ![u₁, v] + η ![u₂, v] :=
  η.toAlternatingMap.map_vecCons_add ![v] u₁ u₂

private lemma alt2_smul_left {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (η : W [⋀^Fin 2]→L[ℝ] ℂ) (r : ℝ) (u v : W) : η ![r • u, v] = r • η ![u, v] :=
  η.toAlternatingMap.map_vecCons_smul ![v] r u

private lemma alt2_add_right {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (η : W [⋀^Fin 2]→L[ℝ] ℂ) (u v₁ v₂ : W) :
    η ![u, v₁ + v₂] = η ![u, v₁] + η ![u, v₂] := by
  rw [alt2_swap, alt2_add_left, alt2_swap (η := η) v₁ u, alt2_swap (η := η) v₂ u]; ring

private lemma alt2_smul_right {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (η : W [⋀^Fin 2]→L[ℝ] ℂ) (r : ℝ) (u v : W) : η ![u, r • v] = r • η ![u, v] := by
  rw [alt2_swap, alt2_smul_left, alt2_swap (η := η) v u, Complex.real_smul, Complex.real_smul]
  ring

private lemma alt2_diag {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (η : W [⋀^Fin 2]→L[ℝ] ℂ) (u : W) : η ![u, u] = 0 :=
  η.map_eq_zero_of_eq (i := 0) (j := 1) ![u, u] rfl (by decide)

private lemma alt2_zero_left {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (η : W [⋀^Fin 2]→L[ℝ] ℂ) (v : W) : η ![0, v] = 0 := by
  have h := alt2_smul_left η 0 0 v
  simpa using h

private lemma alt2_zero_right {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (η : W [⋀^Fin 2]→L[ℝ] ℂ) (u : W) : η ![u, 0] = 0 := by
  rw [alt2_swap, alt2_zero_left, neg_zero]

/-- Canonical `ℂ`-linear extension of an `ℝ`-bilinear continuous alternating 2-form
`η : W [⋀^Fin 2]→L[ℝ] ℂ` to a `ℂ`-bilinear alternating 2-form on `ℂ ⊗[ℝ] W`. -/
def complexifyAlt2 {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] :
    (W [⋀^Fin 2]→L[ℝ] ℂ) →ₗ[ℂ] ((ℂ ⊗[ℝ] W) [⋀^Fin 2]→ₗ[ℂ] ℂ) where
  toFun η :=
    { toFun := fun w ↦
        η ![realPart W (w 0), realPart W (w 1)] -
          η ![imaginaryPart W (w 0), imaginaryPart W (w 1)] +
        Complex.I * (η ![realPart W (w 0), imaginaryPart W (w 1)] +
          η ![imaginaryPart W (w 0), realPart W (w 1)])
      map_update_add' := fun m i x y ↦ by
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · simp only [Function.update_self, Function.update_of_ne (by omega : (1 : Fin 2) ≠ 0),
            map_add, alt2_add_left]
          ring
        · simp only [Function.update_self, Function.update_of_ne (by omega : (0 : Fin 2) ≠ 1),
            map_add, alt2_add_right]
          ring
      map_update_smul' := fun m i c x ↦ by
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · simp only [Function.update_self, Function.update_of_ne (by omega : (1 : Fin 2) ≠ 0),
            TauCeti.realPart_smul, TauCeti.imaginaryPart_smul, sub_eq_add_neg, ← neg_smul,
            alt2_add_left, alt2_smul_left, smul_eq_mul, Complex.real_smul]
          apply Complex.ext <;> simp <;> ring
        · simp only [Function.update_self, Function.update_of_ne (by omega : (0 : Fin 2) ≠ 1),
            TauCeti.realPart_smul, TauCeti.imaginaryPart_smul, sub_eq_add_neg, ← neg_smul,
            alt2_add_right, alt2_smul_right, smul_eq_mul, Complex.real_smul]
          apply Complex.ext <;> simp <;> ring
      map_eq_zero_of_eq' := fun w i j hij hne ↦ by
        have h01 : w 0 = w 1 := by fin_cases i <;> fin_cases j <;> simp_all
        simp only [h01, alt2_diag, sub_self,
          alt2_swap (η := η) (imaginaryPart W (w 1)) (realPart W (w 1)),
          add_neg_cancel, mul_zero, add_zero] }
  map_add' _ _ := by ext w; simp; ring
  map_smul' _ _ := by ext w; simp [smul_eq_mul]; ring

@[simp] theorem complexifyAlt2_apply {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (η : W [⋀^Fin 2]→L[ℝ] ℂ) (w₁ w₂ : ℂ ⊗[ℝ] W) :
    complexifyAlt2 η ![w₁, w₂] = η ![realPart W w₁, realPart W w₂] -
      η ![imaginaryPart W w₁, imaginaryPart W w₂] +
      Complex.I * (η ![realPart W w₁, imaginaryPart W w₂] +
        η ![imaginaryPart W w₁, realPart W w₂]) := by
  simp [complexifyAlt2]

theorem complexifyAlt2_tmul {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (η : W [⋀^Fin 2]→L[ℝ] ℂ) (c₁ c₂ : ℂ) (u₁ u₂ : W) :
    complexifyAlt2 η ![c₁ ⊗ₜ[ℝ] u₁, c₂ ⊗ₜ[ℝ] u₂] = c₁ * c₂ * η ![u₁, u₂] := by
  simp only [complexifyAlt2_apply, realPart_tmul, imaginaryPart_tmul, alt2_smul_left,
    alt2_smul_right, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

theorem complexifyAlt2_one_tmul {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] (η : W [⋀^Fin 2]→L[ℝ] ℂ) (u₁ u₂ : W) :
    complexifyAlt2 η ![(1 : ℂ) ⊗ₜ[ℝ] u₁, (1 : ℂ) ⊗ₜ[ℝ] u₂] = η ![u₁, u₂] := by
  rw [complexifyAlt2_tmul, one_mul, one_mul]

theorem complexifyAlt2_injective {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] :
    Function.Injective (complexifyAlt2 (W := W)) := fun η₁ η₂ h ↦ by
  ext v
  rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl,
    ← complexifyAlt2_one_tmul η₁ (v 0) (v 1), ← complexifyAlt2_one_tmul η₂ (v 0) (v 1), h]

theorem complexifyAlt2_compContinuousLinearMap {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    (L : W₁ →L[ℝ] W₂) (η : W₂ [⋀^Fin 2]→L[ℝ] ℂ) (w₁ w₂ : ℂ ⊗[ℝ] W₁) :
    complexifyAlt2 (η.compContinuousLinearMap L) ![w₁, w₂] =
      complexifyAlt2 η ![L.toLinearMap.baseChange ℂ w₁, L.toLinearMap.baseChange ℂ w₂] := by
  simp [complexifyAlt2_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    comp_vec2, realPart_baseChange, imaginaryPart_baseChange]

/-- Wedge product `α ∧ β` of two continuous `ℝ`-linear `ℂ`-valued 1-forms at a point. -/
def alt2Wedge {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α β : W →L[ℝ] ℂ) : W [⋀^Fin 2]→L[ℝ] ℂ where
  toFun v := α (v 0) * β (v 1) - α (v 1) * β (v 0)
  map_update_add' := fun m i x y ↦ by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simp; ring
    · simp; ring
  map_update_smul' := fun m i r x ↦ by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simp [Complex.real_smul]; ring
    · simp [Complex.real_smul]; ring
  map_eq_zero_of_eq' := fun v i j hij hne ↦ by
    have h01 : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
    simp [h01]
  cont := ((α.continuous.comp (continuous_apply 0)).mul
    (β.continuous.comp (continuous_apply 1))).sub
    ((α.continuous.comp (continuous_apply 1)).mul (β.continuous.comp (continuous_apply 0)))

@[simp] theorem alt2Wedge_apply {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α β : W →L[ℝ] ℂ) (u v : W) : alt2Wedge α β ![u, v] = α u * β v - α v * β u := rfl

@[simp] theorem alt2Wedge_self {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α : W →L[ℝ] ℂ) : alt2Wedge α α = 0 := by
  ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]; simp; ring

@[simp] theorem alt2Wedge_add_left {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α₁ α₂ β : W →L[ℝ] ℂ) : alt2Wedge (α₁ + α₂) β = alt2Wedge α₁ β + alt2Wedge α₂ β := by
  ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]; simp; ring

@[simp] theorem alt2Wedge_add_right {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α β₁ β₂ : W →L[ℝ] ℂ) : alt2Wedge α (β₁ + β₂) = alt2Wedge α β₁ + alt2Wedge α β₂ := by
  ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]; simp; ring

@[simp] theorem alt2Wedge_smul_left {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (c : ℂ) (α β : W →L[ℝ] ℂ) : alt2Wedge (c • α) β = c • alt2Wedge α β := by
  ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
  simp [smul_eq_mul]; ring

@[simp] theorem alt2Wedge_smul_right {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (c : ℂ) (α β : W →L[ℝ] ℂ) : alt2Wedge α (c • β) = c • alt2Wedge α β := by
  ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
  simp [smul_eq_mul]; ring

theorem alt2Wedge_compContinuousLinearMap {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    (α β : W₂ →L[ℝ] ℂ) (L : W₁ →L[ℝ] W₂) :
    (alt2Wedge α β).compContinuousLinearMap L = alt2Wedge (α.comp L) (β.comp L) := by
  ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_vec2]

theorem complexifyAlt2_alt2Wedge {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α β : W →L[ℝ] ℂ) (w₁ w₂ : ℂ ⊗[ℝ] W) :
    complexifyAlt2 (alt2Wedge α β) ![w₁, w₂] =
      α.toLinearMap.liftBaseChange ℂ w₁ * β.toLinearMap.liftBaseChange ℂ w₂ -
        α.toLinearMap.liftBaseChange ℂ w₂ * β.toLinearMap.liftBaseChange ℂ w₁ := by
  rw [← one_tmul_realPart_add_I_tmul_imaginaryPart W w₁,
    ← one_tmul_realPart_add_I_tmul_imaginaryPart W w₂]
  simp only [complexifyAlt2_apply, map_add, realPart_tmul, imaginaryPart_tmul,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero,
    zero_add, LinearMap.liftBaseChange_tmul, ContinuousLinearMap.coe_coe, smul_eq_mul, one_mul,
    alt2Wedge_apply]
  ring_nf; simp [Complex.I_sq]; ring

/-- The **subbundle `∧²` of complex 2-forms vanishing on `P²`** (`main.tex:196`). -/
def wedge2Fiber {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (V : Submodule ℂ (ℂ ⊗[ℝ] W)) : Submodule ℂ (W [⋀^Fin 2]→L[ℝ] ℂ) where
  carrier := {η | ∀ u ∈ realDistributionSubmodule V,
    ∀ v ∈ realDistributionSubmodule V, η ![u, v] = 0}
  add_mem' h₁ h₂ u hu v hv := by simp [h₁ u hu v hv, h₂ u hu v hv]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c η h u hu v hv := by simp [h u hu v hv]

theorem mem_wedge2Fiber_iff {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {V : Submodule ℂ (ℂ ⊗[ℝ] W)} {η : W [⋀^Fin 2]→L[ℝ] ℂ} :
    η ∈ wedge2Fiber V ↔
      ∀ u ∈ realDistributionSubmodule V, ∀ v ∈ realDistributionSubmodule V, η ![u, v] = 0 :=
  Iff.rfl

private lemma one_tmul_realPart_eq_avg {W : Type*} [AddCommGroup W] [Module ℝ W]
    (w : ℂ ⊗[ℝ] W) :
    (1 : ℂ) ⊗ₜ[ℝ] realPart W w = (2 : ℂ)⁻¹ • (w + tmulConj W w) := by
  apply TauCeti.complexification_ext
  · simp only [realPart_tmul, Complex.one_re, one_smul, TauCeti.realPart_smul,
      Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat, map_add, realPart_tmulConj,
      imaginaryPart_tmulConj]
    module
  · simp [TauCeti.imaginaryPart_smul]

private lemma realPart_imaginaryPart_mem_of_mem_sup_conj {W : Type*} [AddCommGroup W] [Module ℝ W]
    {V : Submodule ℂ (ℂ ⊗[ℝ] W)} {w : ℂ ⊗[ℝ] W} (hw : w ∈ V ⊔ conjSubmodule V) :
    realPart W w ∈ realDistributionSubmodule V ∧
      imaginaryPart W w ∈ realDistributionSubmodule V := by
  have hre : ∀ u ∈ V ⊔ conjSubmodule V, realPart W u ∈ realDistributionSubmodule V := fun u hu ↦ by
    rw [mem_realDistributionSubmodule_iff, one_tmul_realPart_eq_avg]
    have hconj : tmulConj W u ∈ V ⊔ conjSubmodule V := by
      rw [← mem_conjSubmodule_iff, conjSubmodule_sup, conjSubmodule_conjSubmodule, sup_comm]
      exact hu
    exact (V ⊔ conjSubmodule V).smul_mem _ ((V ⊔ conjSubmodule V).add_mem hu hconj)
  refine ⟨hre w hw, ?_⟩
  have him : realPart W ((-Complex.I) • w) = imaginaryPart W w := by
    simp [TauCeti.realPart_smul]
  rw [← him]
  exact hre _ ((V ⊔ conjSubmodule V).smul_mem _ hw)

theorem mem_wedge2Fiber_iff_complexifyAlt2 {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {V : Submodule ℂ (ℂ ⊗[ℝ] W)} {η : W [⋀^Fin 2]→L[ℝ] ℂ} :
    η ∈ wedge2Fiber V ↔
      ∀ w₁ ∈ V ⊔ conjSubmodule V, ∀ w₂ ∈ V ⊔ conjSubmodule V, complexifyAlt2 η ![w₁, w₂] = 0 := by
  refine ⟨fun hη w₁ hw₁ w₂ hw₂ ↦ ?_, fun hη u hu v hv ↦ ?_⟩
  · obtain ⟨hr₁, hi₁⟩ := realPart_imaginaryPart_mem_of_mem_sup_conj hw₁
    obtain ⟨hr₂, hi₂⟩ := realPart_imaginaryPart_mem_of_mem_sup_conj hw₂
    rw [complexifyAlt2_apply, hη _ hr₁ _ hr₂, hη _ hi₁ _ hi₂, hη _ hr₁ _ hi₂, hη _ hi₁ _ hr₂]
    simp
  · rw [← complexifyAlt2_one_tmul η u v]
    exact hη _ (mem_realDistributionSubmodule_iff.mp hu) _ (mem_realDistributionSubmodule_iff.mp hv)

/-- The **subbundle `∧^{1,1}`**: 2-forms in `∧²` whose interior product with every vector in `V`
vanishes (`main.tex:196`). -/
def wedge11Fiber {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (V : Submodule ℂ (ℂ ⊗[ℝ] W)) : Submodule ℂ (W [⋀^Fin 2]→L[ℝ] ℂ) where
  carrier := {η | η ∈ wedge2Fiber V ∧ ∀ z ∈ V, ∀ w : ℂ ⊗[ℝ] W, complexifyAlt2 η ![z, w] = 0}
  add_mem' h₁ h₂ := ⟨(wedge2Fiber V).add_mem h₁.1 h₂.1,
    fun z hz w ↦ by simp [h₁.2 z hz w, h₂.2 z hz w]⟩
  zero_mem' := ⟨(wedge2Fiber V).zero_mem, fun _ _ _ ↦ by simp⟩
  smul_mem' c η h := ⟨(wedge2Fiber V).smul_mem c h.1, fun z hz w ↦ by simp [h.2 z hz w]⟩

theorem mem_wedge11Fiber_iff {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {V : Submodule ℂ (ℂ ⊗[ℝ] W)} {η : W [⋀^Fin 2]→L[ℝ] ℂ} :
    η ∈ wedge11Fiber V ↔
      η ∈ wedge2Fiber V ∧ ∀ z ∈ V, ∀ w : ℂ ⊗[ℝ] W, complexifyAlt2 η ![z, w] = 0 :=
  Iff.rfl

theorem wedge11Fiber_le_wedge2Fiber {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (V : Submodule ℂ (ℂ ⊗[ℝ] W)) : wedge11Fiber V ≤ wedge2Fiber V := fun _ h ↦ h.1

/-- The **subbundle `∧^{2,0}`**: 2-forms in `∧²` whose interior product with every vector in `V̄`
vanishes (`main.tex:196`). -/
def wedge20Fiber {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (V : Submodule ℂ (ℂ ⊗[ℝ] W)) : Submodule ℂ (W [⋀^Fin 2]→L[ℝ] ℂ) where
  carrier :=
    {η | η ∈ wedge2Fiber V ∧ ∀ z ∈ conjSubmodule V, ∀ w : ℂ ⊗[ℝ] W, complexifyAlt2 η ![z, w] = 0}
  add_mem' h₁ h₂ := ⟨(wedge2Fiber V).add_mem h₁.1 h₂.1,
    fun z hz w ↦ by simp [h₁.2 z hz w, h₂.2 z hz w]⟩
  zero_mem' := ⟨(wedge2Fiber V).zero_mem, fun _ _ _ ↦ by simp⟩
  smul_mem' c η h := ⟨(wedge2Fiber V).smul_mem c h.1, fun z hz w ↦ by simp [h.2 z hz w]⟩

theorem mem_wedge20Fiber_iff {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {V : Submodule ℂ (ℂ ⊗[ℝ] W)} {η : W [⋀^Fin 2]→L[ℝ] ℂ} :
    η ∈ wedge20Fiber V ↔
      η ∈ wedge2Fiber V ∧ ∀ z ∈ conjSubmodule V, ∀ w : ℂ ⊗[ℝ] W, complexifyAlt2 η ![z, w] = 0 :=
  Iff.rfl

theorem wedge20Fiber_le_wedge2Fiber {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (V : Submodule ℂ (ℂ ⊗[ℝ] W)) : wedge20Fiber V ≤ wedge2Fiber V := fun _ h ↦ h.1

private lemma exists_three_dim_frame_of_rankOne {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = 3)
    {V : Submodule ℂ (ℂ ⊗[ℝ] W)} (hV1 : Module.finrank ℂ V = 1)
    (hdisj : Disjoint V (conjSubmodule V)) :
    ∃ (Z₀ : ℂ ⊗[ℝ] W) (T₀ : W) (b₀ b₁ ωR : W →L[ℝ] ℝ),
      Z₀ ∈ V ∧ Z₀ ≠ 0 ∧
      (∀ u ∈ realDistributionSubmodule V, ωR u = 0) ∧ ωR T₀ = 1 ∧
      b₀ (realPart W Z₀) = 1 ∧ b₀ (imaginaryPart W Z₀) = 0 ∧ b₀ T₀ = 0 ∧
      b₁ (realPart W Z₀) = 0 ∧ b₁ (imaginaryPart W Z₀) = 1 ∧ b₁ T₀ = 0 ∧
      ∀ v : W, v = b₀ v • realPart W Z₀ + b₁ v • imaginaryPart W Z₀ + ωR v • T₀ := by
  have hnebot : V ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hV1; norm_num at hV1
  obtain ⟨Z₀, hZ₀, hZne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnebot
  let Z : V := ⟨Z₀, hZ₀⟩
  have hZne' : Z ≠ 0 := fun h0 ↦ hZne (congrArg Subtype.val h0)
  have hbZ : LinearIndependent ℂ (fun _ : Fin 1 ↦ Z) := linearIndependent_unique_iff.mpr hZne'
  have hspanZ : Submodule.span ℂ {Z} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hZne', hV1])
  let bV : Module.Basis (Fin 1) ℂ V := (Module.Basis.span hbZ).map
    ((LinearEquiv.ofEq _ _ (by simpa using hspanZ)).trans Submodule.topEquiv)
  let bR := realDistributionBasis hdisj bV
  have hbR0 : (bR (Sum.inl 0) : W) = realPart W Z₀ := by
    rw [coe_realDistributionBasis_inl]; simp [bV, Module.Basis.span_apply, Z]
  have hbR1 : (bR (Sum.inr 0) : W) = imaginaryPart W Z₀ := by
    rw [coe_realDistributionBasis_inr]; simp [bV, Module.Basis.span_apply, Z]
  have hP_lt : realDistributionSubmodule V < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have h2 : Module.finrank ℝ (realDistributionSubmodule V) = 2 := by
      rw [finrank_realDistributionSubmodule hdisj, hV1]
    rw [htop, finrank_top, hdim] at h2; omega
  obtain ⟨T₀, -, hT₀⟩ := IsConcreteLE.exists_of_lt hP_lt
  let X₀ := realPart W Z₀; let Y₀ := imaginaryPart W Z₀
  let fam : Fin 3 → W := ![X₀, Y₀, T₀]
  have hli : LinearIndependent ℝ fam := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum : (g 0 • X₀ + g 1 • Y₀) + g 2 • T₀ = 0 := by
      simpa [fam, Fin.sum_univ_three] using hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      have hP : g 0 • X₀ + g 1 • Y₀ ∈ realDistributionSubmodule V :=
        (realDistributionSubmodule V).add_mem
          ((realDistributionSubmodule V).smul_mem _ (realPart_mem_realDistributionSubmodule hZ₀))
          ((realDistributionSubmodule V).smul_mem _
            (imaginaryPart_mem_realDistributionSubmodule hZ₀))
      have hTmem : T₀ ∈ realDistributionSubmodule V := by
        rw [show T₀ = (g 2)⁻¹ • -(g 0 • X₀ + g 1 • Y₀) by
          rw [← eq_neg_of_add_eq_zero_right hsum, smul_smul, inv_mul_cancel₀ h2, one_smul]]
        exact (realDistributionSubmodule V).smul_mem _ ((realDistributionSubmodule V).neg_mem hP)
      exact hT₀ hTmem
    rw [hg2, zero_smul, add_zero] at hsum
    have hg01 : ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ ↦ g 0) (fun _ ↦ g 1)) k = 0 :=
      Fintype.linearIndependent_iff.mp bR.linearIndependent _ <| Subtype.ext <| by
        simpa [Fintype.sum_sum_type, hbR0, hbR1, X₀, Y₀] using hsum
    intro i; fin_cases i
    · exact hg01 (Sum.inl 0)
    · exact hg01 (Sum.inr 0)
    · exact hg2
  let B := basisOfLinearIndependentOfCardEqFinrank' fam hli (by rw [Fintype.card_fin, hdim])
  have hB0 : B 0 = X₀ := by simp [B, fam]
  have hB1 : B 1 = Y₀ := by simp [B, fam]
  have hB2 : B 2 = T₀ := by simp [B, fam]
  let c₀ := (B.dualBasis 0).toContinuousLinearMap
  let c₁ := (B.dualBasis 1).toContinuousLinearMap
  let c₂ := (B.dualBasis 2).toContinuousLinearMap
  refine ⟨Z₀, T₀, c₀, c₁, c₂, hZ₀, hZne, fun u hu ↦ ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v ↦ ?_⟩
  · have hu' : u = bR.repr ⟨u, hu⟩ (Sum.inl 0) • X₀ + bR.repr ⟨u, hu⟩ (Sum.inr 0) • Y₀ := by
      have hsum : (⟨u, hu⟩ : realDistributionSubmodule V) = ∑ i, bR.repr ⟨u, hu⟩ i • bR i :=
        (bR.sum_repr ⟨u, hu⟩).symm
      have hs : u = ∑ i, (bR.repr ⟨u, hu⟩ i : ℝ) • (bR i : W) := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hsum
      conv_lhs => rw [hs, Fintype.sum_sum_type]
      simp [hbR0, hbR1, X₀, Y₀]
    rw [hu', map_add, map_smul, map_smul, ← hB0, ← hB1]
    simp [c₂]
  · simp [c₂, ← hB2]
  · simp [c₀, ← hB0, X₀]
  · simp [c₀, ← hB1, Y₀]
  · simp [c₀, ← hB2]
  · simp [c₁, ← hB0, X₀]
  · simp [c₁, ← hB1, Y₀]
  · simp [c₁, ← hB2]
  · have hv := B.sum_repr v
    rw [Fin.sum_univ_three, hB0, hB1, hB2] at hv
    simpa [c₀, c₁, c₂, X₀, Y₀] using hv.symm

/-- **Direct-sum disjointness `∧^{1,1} ∩ ∧^{2,0} = {0}`** on a 3-dimensional CR manifold
(`main.tex:196`). -/
theorem disjoint_wedge11Fiber_wedge20Fiber {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = 3) {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hV1 : Module.finrank ℂ V = 1) (hdisj : Disjoint V (conjSubmodule V)) :
    Disjoint (wedge11Fiber V) (wedge20Fiber V) := by
  rw [Submodule.disjoint_def]; intro η h11 h20
  obtain ⟨Z₀, T₀, b₀, b₁, ωR, hZ₀, _, _, _, _, _, _, _, _, _, hdecomp⟩ :=
    exists_three_dim_frame_of_rankOne hdim hV1 hdisj
  let X₀ := realPart W Z₀; let Y₀ := imaginaryPart W Z₀
  have hXY : η ![X₀, Y₀] = 0 := h11.1 _ (realPart_mem_realDistributionSubmodule hZ₀) _
    (imaginaryPart_mem_realDistributionSubmodule hZ₀)
  have hTZ : complexifyAlt2 η ![(1 : ℂ) ⊗ₜ[ℝ] T₀, Z₀] = 0 := by
    have hs := (complexifyAlt2 η).map_swap ![Z₀, (1 : ℂ) ⊗ₜ[ℝ] T₀] (by decide : (0 : Fin 2) ≠ 1)
    rw [show (![Z₀, (1 : ℂ) ⊗ₜ[ℝ] T₀] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) =
      ![(1 : ℂ) ⊗ₜ[ℝ] T₀, Z₀] by ext i; fin_cases i <;> rfl] at hs
    rw [hs, h11.2 Z₀ hZ₀ ((1 : ℂ) ⊗ₜ[ℝ] T₀), neg_zero]
  have hTZb : complexifyAlt2 η ![(1 : ℂ) ⊗ₜ[ℝ] T₀, tmulConj W Z₀] = 0 := by
    have hs := (complexifyAlt2 η).map_swap ![tmulConj W Z₀, (1 : ℂ) ⊗ₜ[ℝ] T₀]
      (by decide : (0 : Fin 2) ≠ 1)
    rw [show (![tmulConj W Z₀, (1 : ℂ) ⊗ₜ[ℝ] T₀] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) =
      ![(1 : ℂ) ⊗ₜ[ℝ] T₀, tmulConj W Z₀] by ext i; fin_cases i <;> rfl] at hs
    rw [hs, h20.2 _ (tmulConj_mem_conjSubmodule_iff.mpr hZ₀) ((1 : ℂ) ⊗ₜ[ℝ] T₀), neg_zero]
  rw [complexifyAlt2_apply, realPart_tmul, imaginaryPart_tmul] at hTZ hTZb
  simp only [Complex.one_re, Complex.one_im, one_smul, zero_smul, realPart_tmulConj,
    imaginaryPart_tmulConj, alt2_zero_left] at hTZ hTZb
  change η ![T₀, X₀] - 0 + Complex.I * (η ![T₀, Y₀] + 0) = 0 at hTZ
  change η ![T₀, X₀] - 0 + Complex.I * (η ![T₀, -Y₀] + 0) = 0 at hTZb
  rw [show ![T₀, -Y₀] = ![T₀, (-1 : ℝ) • Y₀] by simp, alt2_smul_right] at hTZb
  simp only [sub_zero, add_zero, Complex.real_smul, Complex.ofReal_neg,
    Complex.ofReal_one] at hTZ hTZb
  have hTX : η ![T₀, X₀] = 0 := by linear_combination (hTZ + hTZb) / 2
  have hTY : η ![T₀, Y₀] = 0 := by
    have him : Complex.I * η ![T₀, Y₀] = 0 := by linear_combination (hTZ - hTZb) / 2
    exact (mul_eq_zero.mp him).resolve_left Complex.I_ne_zero
  ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
  have hX0 : realPart W Z₀ = X₀ := rfl
  have hY0 : imaginaryPart W Z₀ = Y₀ := rfl
  conv_lhs => rw [hdecomp (v 0), hdecomp (v 1)]
  simp only [hX0, hY0, alt2_add_left, alt2_smul_left, alt2_add_right, alt2_smul_right, alt2_diag,
    hXY, hTX, hTY, alt2_swap (η := η) Y₀ X₀, alt2_swap (η := η) X₀ T₀,
    alt2_swap (η := η) Y₀ T₀]
  simp

/-- **Hodge-type splitting `∧^{1,1} ⊔ ∧^{2,0} = ∧²`** on a 3-dimensional CR manifold
(`main.tex:196`). -/
theorem wedge11Fiber_sup_wedge20Fiber_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = 3) {V : Submodule ℂ (ℂ ⊗[ℝ] W)}
    (hV1 : Module.finrank ℂ V = 1) (hdisj : Disjoint V (conjSubmodule V)) :
    wedge11Fiber V ⊔ wedge20Fiber V = wedge2Fiber V := by
  refine le_antisymm (sup_le (wedge11Fiber_le_wedge2Fiber V) (wedge20Fiber_le_wedge2Fiber V))
    fun η hη ↦ ?_
  obtain ⟨Z₀, T₀, b₀, b₁, ωR, hZ₀, _, hωP, _, hb₀X, hb₀Y, _, hb₁X, hb₁Y, _, hdecomp⟩ :=
    exists_three_dim_frame_of_rankOne hdim hV1 hdisj
  let X₀ := realPart W Z₀; let Y₀ := imaginaryPart W Z₀
  let ωC : W →L[ℝ] ℂ := Complex.ofRealCLM.comp ωR
  let ζ₀ : W →L[ℝ] ℂ := (2⁻¹ : ℂ) • (Complex.ofRealCLM.comp b₀ -
    Complex.I • Complex.ofRealCLM.comp b₁)
  let ζb₀ : W →L[ℝ] ℂ := (2⁻¹ : ℂ) • (Complex.ofRealCLM.comp b₀ +
    Complex.I • Complex.ofRealCLM.comp b₁)
  let a := η ![T₀, X₀] + Complex.I * η ![T₀, Y₀]
  let b := η ![T₀, X₀] - Complex.I * η ![T₀, Y₀]
  let η₂₀ := a • alt2Wedge ωC ζ₀
  let η₁₁ := b • alt2Wedge ωC ζb₀
  have hωC_P : ∀ u ∈ realDistributionSubmodule V, ωC u = 0 := fun u hu ↦ by
    simp [ωC, hωP u hu]
  have hωZ₀ : ωC.toLinearMap.liftBaseChange ℂ Z₀ = 0 := by
    rw [← one_tmul_realPart_add_I_tmul_imaginaryPart W Z₀, map_add,
      LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
    simp [hωC_P _ (realPart_mem_realDistributionSubmodule hZ₀),
      hωC_P _ (imaginaryPart_mem_realDistributionSubmodule hZ₀)]
  have hωZ₀b : ωC.toLinearMap.liftBaseChange ℂ (tmulConj W Z₀) = 0 := by
    rw [← one_tmul_realPart_add_I_tmul_imaginaryPart W (tmulConj W Z₀), map_add,
      LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
      realPart_tmulConj, imaginaryPart_tmulConj]
    simp [hωC_P _ (realPart_mem_realDistributionSubmodule hZ₀),
      hωC_P _ (imaginaryPart_mem_realDistributionSubmodule hZ₀)]
  have hζ₀Z₀b : ζ₀.toLinearMap.liftBaseChange ℂ (tmulConj W Z₀) = 0 := by
    rw [← one_tmul_realPart_add_I_tmul_imaginaryPart W (tmulConj W Z₀), map_add,
      LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
      realPart_tmulConj, imaginaryPart_tmulConj]
    change _ • (ζ₀ (realPart W Z₀)) + _ • (ζ₀ (-imaginaryPart W Z₀)) = 0
    rw [map_neg]
    simp only [ζ₀, smul_apply, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Complex.ofRealCLM_apply, hb₀X, hb₀Y, hb₁X, hb₁Y]
    simp [smul_eq_mul]; ring_nf; simp [Complex.I_sq]
  have hζb₀Z₀ : ζb₀.toLinearMap.liftBaseChange ℂ Z₀ = 0 := by
    rw [← one_tmul_realPart_add_I_tmul_imaginaryPart W Z₀, map_add,
      LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
    change _ • (ζb₀ (realPart W Z₀)) + _ • (ζb₀ (imaginaryPart W Z₀)) = 0
    simp only [ζb₀, smul_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Complex.ofRealCLM_apply, hb₀X, hb₀Y, hb₁X, hb₁Y]
    simp [smul_eq_mul]; ring_nf; simp [Complex.I_sq]
  have hspanZ : Submodule.span ℂ {Z₀} = V := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hZ₀)) (by
      rw [finrank_span_singleton (fun h0 ↦ by
        have : (b₀ (realPart W Z₀) : ℂ) = 0 := by simp [h0]
        rw [hb₀X] at this; norm_num at this), hV1])
  have hspanZb : Submodule.span ℂ {tmulConj W Z₀} = conjSubmodule V := by
    rw [← hspanZ]; ext z; simp only [mem_conjSubmodule_iff, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨star c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨star c, ?_⟩⟩
    · rw [← hc, map_smulₛₗ, tmulConj_tmulConj]; simp
    · have h := congrArg (tmulConj W) hc
      rw [map_smulₛₗ, tmulConj_tmulConj] at h
      simpa using h
  have hη₂₀ : η₂₀ ∈ wedge20Fiber V := by
    refine ⟨fun u hu v hv ↦ by simp [η₂₀, hωC_P u hu, hωC_P v hv], fun z hz w ↦ ?_⟩
    rw [← hspanZb, Submodule.mem_span_singleton] at hz; obtain ⟨c, rfl⟩ := hz
    simp only [η₂₀, map_smul, smul_apply]
    rw [(complexifyAlt2 (alt2Wedge ωC ζ₀)).map_vecCons_smul ![w] c (tmulConj W Z₀),
      complexifyAlt2_alt2Wedge, hωZ₀b, hζ₀Z₀b]
    simp
  have hη₁₁ : η₁₁ ∈ wedge11Fiber V := by
    refine ⟨fun u hu v hv ↦ by simp [η₁₁, hωC_P u hu, hωC_P v hv], fun z hz w ↦ ?_⟩
    rw [← hspanZ, Submodule.mem_span_singleton] at hz; obtain ⟨c, rfl⟩ := hz
    simp only [η₁₁, map_smul, smul_apply]
    rw [(complexifyAlt2 (alt2Wedge ωC ζb₀)).map_vecCons_smul ![w] c Z₀,
      complexifyAlt2_alt2Wedge, hωZ₀, hζb₀Z₀]
    simp
  have heq : η = η₁₁ + η₂₀ := by
    ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
    have hsum : η₁₁ ![v 0, v 1] + η₂₀ ![v 0, v 1] =
        (ωR (v 0) * (b₀ (v 1) * η ![T₀, X₀] + b₁ (v 1) * η ![T₀, Y₀]) -
          ωR (v 1) * (b₀ (v 0) * η ![T₀, X₀] + b₁ (v 0) * η ![T₀, Y₀]) : ℂ) := by
      simp only [η₁₁, η₂₀, ContinuousAlternatingMap.smul_apply, alt2Wedge_apply, ωC, ζ₀, ζb₀,
        ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.ofRealCLM_apply,
        smul_apply, sub_apply, add_apply, smul_eq_mul, a, b]
      ring_nf; simp only [Complex.I_sq]; ring
    have hXY : η ![X₀, Y₀] = 0 := hη _ (realPart_mem_realDistributionSubmodule hZ₀) _
      (imaginaryPart_mem_realDistributionSubmodule hZ₀)
    have hX0 : realPart W Z₀ = X₀ := rfl
    have hY0 : imaginaryPart W Z₀ = Y₀ := rfl
    have hL : η ![v 0, v 1] = (ωR (v 0) * (b₀ (v 1) * η ![T₀, X₀] + b₁ (v 1) * η ![T₀, Y₀]) -
        ωR (v 1) * (b₀ (v 0) * η ![T₀, X₀] + b₁ (v 0) * η ![T₀, Y₀]) : ℂ) := by
      conv_lhs => rw [hdecomp (v 0), hdecomp (v 1)]
      simp only [hX0, hY0, alt2_add_left, alt2_smul_left, alt2_add_right, alt2_smul_right,
        alt2_diag, hXY, alt2_swap (η := η) Y₀ X₀, alt2_swap (η := η) X₀ T₀,
        alt2_swap (η := η) Y₀ T₀, Complex.real_smul]
      ring
    simp only [ContinuousAlternatingMap.add_apply]; rw [hL, hsum]
  rw [heq]; exact Submodule.add_mem_sup hη₁₁ hη₂₀

end ComplexTwoForms

/-! ### 2. Canonical Fiber Pullbacks and Heisenberg Coframe Weights -/

section FiberPullbacks

/-- Pullback of complexified dual covectors along a real continuous linear map `L : W₁ →L[ℝ] W₂`. -/
def dualPullback {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [TopologicalSpace W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂] (L : W₁ →L[ℝ] W₂) :
    Module.Dual ℂ (ℂ ⊗[ℝ] W₂) →ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℝ] W₁) where
  toFun η := η.comp (L.toLinearMap.baseChange ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem dualPullback_apply {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    (L : W₁ →L[ℝ] W₂) (η : Module.Dual ℂ (ℂ ⊗[ℝ] W₂))
    (w : ℂ ⊗[ℝ] W₁) : dualPullback L η w = η (L.toLinearMap.baseChange ℂ w) := rfl

lemma map_conjSubmodule_le {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)} {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} {L : W₁ →L[ℝ] W₂}
    (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) :
    (conjSubmodule V₁).map (L.toLinearMap.baseChange ℂ) ≤ conjSubmodule V₂ := by
  rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe, mem_conjSubmodule_iff] at hw
  rw [mem_conjSubmodule_iff, tmulConj_baseChange]
  exact hmap (Submodule.mem_map_of_mem hw)

lemma map_realDist_le {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)} {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} {L : W₁ →L[ℝ] W₂}
    (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) :
    (realDistributionSubmodule V₁).map L.toLinearMap ≤ realDistributionSubmodule V₂ := by
  rintro _ ⟨u, hu, rfl⟩
  rw [SetLike.mem_coe, mem_realDistributionSubmodule_iff] at hu
  rw [mem_realDistributionSubmodule_iff]
  rcases Submodule.mem_sup.mp hu with ⟨v, hv, c, hc, hvc⟩
  have h1 : L.toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] u) =
      L.toLinearMap.baseChange ℂ v + L.toLinearMap.baseChange ℂ c := by
    rw [← hvc, map_add]
  change L.toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] u) ∈ V₂ ⊔ conjSubmodule V₂
  rw [h1]
  exact Submodule.add_mem_sup (hmap (Submodule.mem_map_of_mem hv))
    (map_conjSubmodule_le hmap (Submodule.mem_map_of_mem hc))

/-- Pullback on contact-annihilator fibers `A_y →ₗ[ℂ] A_x` along a CR map differential. -/
def contactAnnihilatorPullback {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)} {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)}
    (L : W₁ →L[ℝ] W₂) (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) :
    contactAnnihilatorSubmodule V₂ →ₗ[ℂ] contactAnnihilatorSubmodule V₁ where
  toFun η := ⟨dualPullback L η.1, mem_contactAnnihilatorSubmodule_iff.mpr fun z hz ↦
    (mem_contactAnnihilatorSubmodule_iff.mp η.2) _ <| by
      rcases Submodule.mem_sup.mp hz with ⟨v, hv, c, hc, rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup (hmap (Submodule.mem_map_of_mem hv))
        (map_conjSubmodule_le hmap (Submodule.mem_map_of_mem hc))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coe_contactAnnihilatorPullback_apply {W₁ W₂ : Type*} [AddCommGroup W₁]
    [Module ℝ W₁] [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)} {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} (L : W₁ →L[ℝ] W₂)
    (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) (η : contactAnnihilatorSubmodule V₂) :
    (contactAnnihilatorPullback L hmap η).1 = dualPullback L η.1 := rfl

/-- Pullback on `B^{1,0}` covector fibers along a CR differential. -/
def b10Pullback {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [TopologicalSpace W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂] {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)}
    {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} (L : W₁ →L[ℝ] W₂)
    (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) :
    b10Submodule V₂ →ₗ[ℂ] b10Submodule V₁ where
  toFun η := ⟨dualPullback L η.1, mem_b10Submodule_iff.mpr fun _z hz ↦
    (mem_b10Submodule_iff.mp η.2) _ (map_conjSubmodule_le hmap (Submodule.mem_map_of_mem hz))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coe_b10Pullback_apply {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)} {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} (L : W₁ →L[ℝ] W₂)
    (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) (η : b10Submodule V₂) :
    (b10Pullback L hmap η).1 = dualPullback L η.1 := rfl

/-- Pullback on `(1,0)`-cotangent quotient fibers `Λ^{1,0}_y →ₗ[ℂ] Λ^{1,0}_x`. -/
def lambda10Pullback {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [TopologicalSpace W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂] {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)}
    {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} (L : W₁ →L[ℝ] W₂)
    (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) :
    lambda10Fiber V₂ →ₗ[ℂ] lambda10Fiber V₁ :=
  Submodule.liftQ ((contactAnnihilatorSubmodule V₂).comap (b10Submodule V₂).subtype)
    (((contactAnnihilatorSubmodule V₁).comap (b10Submodule V₁).subtype).mkQ.comp
      (b10Pullback L hmap))
    fun η hη ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        mem_contactAnnihilatorSubmodule_iff, coe_b10Pullback_apply]
      intro z hz
      rcases Submodule.mem_sup.mp hz with ⟨v, hv, c, hc, rfl⟩
      rw [dualPullback_apply, map_add]
      exact (mem_contactAnnihilatorSubmodule_iff.mp hη) _
        (Submodule.add_mem_sup (hmap (Submodule.mem_map_of_mem hv))
          (map_conjSubmodule_le hmap (Submodule.mem_map_of_mem hc)))

@[simp] theorem lambda10Pullback_mk {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)} {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} (L : W₁ →L[ℝ] W₂)
    (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) (η : b10Submodule V₂) :
    lambda10Pullback L hmap (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk ⟨dualPullback L η.1, mem_b10Submodule_iff.mpr fun _z hz ↦
        (mem_b10Submodule_iff.mp η.2) _
          (map_conjSubmodule_le hmap (Submodule.mem_map_of_mem hz))⟩ :=
  rfl

/-- Evaluation pairing under `lambda10Pullback`: `(L^* α)(z) = α(L_ℂ z)`. -/
theorem lambda10FiberEquivDual_lambda10Pullback {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)} {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)}
    (hdisj₁ : Disjoint V₁ (conjSubmodule V₁)) (hdisj₂ : Disjoint V₂ (conjSubmodule V₂))
    (L : W₁ →L[ℝ] W₂) (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂)
    (α : lambda10Fiber V₂) (z : V₁) :
    lambda10FiberEquivDual hdisj₁ (lambda10Pullback L hmap α) z =
      lambda10FiberEquivDual hdisj₂ α ⟨L.toLinearMap.baseChange ℂ z.1,
        hmap (Submodule.mem_map_of_mem z.2)⟩ := by
  induction α using Submodule.Quotient.induction_on with | _ η =>
  simp [lambda10Pullback_mk, lambda10FiberEquivDual_apply_mk]

/-- Pullback of `∧^{2,0}` fibers along a CR differential. -/
def wedge20Pullback {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [TopologicalSpace W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂] {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)}
    {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} (L : W₁ →L[ℝ] W₂)
    (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) :
    wedge20Fiber V₂ →ₗ[ℂ] wedge20Fiber V₁ where
  toFun η := ⟨η.1.compContinuousLinearMap L,
    ⟨fun u hu v hv ↦ by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_vec2]
      exact η.2.1 _ (map_realDist_le hmap (Submodule.mem_map_of_mem hu)) _
        (map_realDist_le hmap (Submodule.mem_map_of_mem hv)),
    fun z hz w ↦ by
      rw [complexifyAlt2_compContinuousLinearMap]
      exact η.2.2 _ (map_conjSubmodule_le hmap (Submodule.mem_map_of_mem hz)) _⟩⟩
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

@[simp] theorem coe_wedge20Pullback_apply {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)} {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} (L : W₁ →L[ℝ] W₂)
    (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) (η : wedge20Fiber V₂) :
    (wedge20Pullback L hmap η).1 = η.1.compContinuousLinearMap L := rfl

/-- Pullback of `∧^{1,1}` fibers along a CR differential. -/
def wedge11Pullback {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [TopologicalSpace W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂] {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)}
    {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} (L : W₁ →L[ℝ] W₂)
    (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) :
    wedge11Fiber V₂ →ₗ[ℂ] wedge11Fiber V₁ where
  toFun η := ⟨η.1.compContinuousLinearMap L,
    ⟨fun u hu v hv ↦ by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_vec2]
      exact η.2.1 _ (map_realDist_le hmap (Submodule.mem_map_of_mem hu)) _
        (map_realDist_le hmap (Submodule.mem_map_of_mem hv)),
    fun z hz w ↦ by
      rw [complexifyAlt2_compContinuousLinearMap]
      exact η.2.2 _ (hmap (Submodule.mem_map_of_mem hz)) _⟩⟩
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

@[simp] theorem coe_wedge11Pullback_apply {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)} {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} (L : W₁ →L[ℝ] W₂)
    (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) (η : wedge11Fiber V₂) :
    (wedge11Pullback L hmap η).1 = η.1.compContinuousLinearMap L := rfl

/-- Pointwise CR pullback of `Λ^{1,0} ⊗ Λ^{1,0}` tensors along a CR differential. -/
def crQDPullbackFiber {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [TopologicalSpace W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂] {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)}
    {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} (L : W₁ →L[ℝ] W₂)
    (hmap : V₁.map (L.toLinearMap.baseChange ℂ) ≤ V₂) :
    (lambda10Fiber V₂ ⊗[ℂ] lambda10Fiber V₂) →ₗ[ℂ]
      (lambda10Fiber V₁ ⊗[ℂ] lambda10Fiber V₁) :=
  TensorProduct.map (lambda10Pullback L hmap) (lambda10Pullback L hmap)

theorem contactAnnihilatorPullback_comp {W₁ W₂ W₃ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    [AddCommGroup W₃] [Module ℝ W₃] [TopologicalSpace W₃] {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)}
    {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} {V₃ : Submodule ℂ (ℂ ⊗[ℝ] W₃)}
    {L₁ : W₁ →L[ℝ] W₂} {L₂ : W₂ →L[ℝ] W₃}
    (h₁ : V₁.map (L₁.toLinearMap.baseChange ℂ) ≤ V₂)
    (h₂ : V₂.map (L₂.toLinearMap.baseChange ℂ) ≤ V₃)
    (h₃ : V₁.map ((L₂.comp L₁).toLinearMap.baseChange ℂ) ≤ V₃)
    (η : contactAnnihilatorSubmodule V₃) :
    contactAnnihilatorPullback (L₂.comp L₁) h₃ η =
      contactAnnihilatorPullback L₁ h₁ (contactAnnihilatorPullback L₂ h₂ η) := by
  ext w; simp [LinearMap.baseChange_comp]

theorem lambda10Pullback_comp {W₁ W₂ W₃ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    [AddCommGroup W₃] [Module ℝ W₃] [TopologicalSpace W₃] {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)}
    {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} {V₃ : Submodule ℂ (ℂ ⊗[ℝ] W₃)}
    {L₁ : W₁ →L[ℝ] W₂} {L₂ : W₂ →L[ℝ] W₃}
    (h₁ : V₁.map (L₁.toLinearMap.baseChange ℂ) ≤ V₂)
    (h₂ : V₂.map (L₂.toLinearMap.baseChange ℂ) ≤ V₃)
    (h₃ : V₁.map ((L₂.comp L₁).toLinearMap.baseChange ℂ) ≤ V₃) (α : lambda10Fiber V₃) :
    lambda10Pullback (L₂.comp L₁) h₃ α =
      lambda10Pullback L₁ h₁ (lambda10Pullback L₂ h₂ α) := by
  induction α using Submodule.Quotient.induction_on with | _ η =>
  simp only [lambda10Pullback_mk]
  apply (Submodule.Quotient.eq _).mpr
  rw [Submodule.mem_comap]
  have heq : (dualPullback (L₂.comp L₁) η.1 : Module.Dual ℂ (ℂ ⊗[ℝ] W₁)) =
      dualPullback L₁ (dualPullback L₂ η.1) := by
    ext w; simp [LinearMap.baseChange_comp]
  change dualPullback (L₂.comp L₁) η.1 - dualPullback L₁ (dualPullback L₂ η.1) ∈ _
  rw [heq, sub_self]; exact (contactAnnihilatorSubmodule V₁).zero_mem

theorem wedge20Pullback_comp {W₁ W₂ W₃ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    [AddCommGroup W₃] [Module ℝ W₃] [TopologicalSpace W₃] {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)}
    {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} {V₃ : Submodule ℂ (ℂ ⊗[ℝ] W₃)} {L₁ : W₁ →L[ℝ] W₂}
    {L₂ : W₂ →L[ℝ] W₃} (h₁ : V₁.map (L₁.toLinearMap.baseChange ℂ) ≤ V₂)
    (h₂ : V₂.map (L₂.toLinearMap.baseChange ℂ) ≤ V₃)
    (h₃ : V₁.map ((L₂.comp L₁).toLinearMap.baseChange ℂ) ≤ V₃) (η : wedge20Fiber V₃) :
    wedge20Pullback (L₂.comp L₁) h₃ η = wedge20Pullback L₁ h₁ (wedge20Pullback L₂ h₂ η) := by
  ext v; simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

theorem wedge11Pullback_comp {W₁ W₂ W₃ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    [AddCommGroup W₃] [Module ℝ W₃] [TopologicalSpace W₃] {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)}
    {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} {V₃ : Submodule ℂ (ℂ ⊗[ℝ] W₃)} {L₁ : W₁ →L[ℝ] W₂}
    {L₂ : W₂ →L[ℝ] W₃} (h₁ : V₁.map (L₁.toLinearMap.baseChange ℂ) ≤ V₂)
    (h₂ : V₂.map (L₂.toLinearMap.baseChange ℂ) ≤ V₃)
    (h₃ : V₁.map ((L₂.comp L₁).toLinearMap.baseChange ℂ) ≤ V₃) (η : wedge11Fiber V₃) :
    wedge11Pullback (L₂.comp L₁) h₃ η = wedge11Pullback L₁ h₁ (wedge11Pullback L₂ h₂ η) := by
  ext v; simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

theorem crQDPullbackFiber_comp {W₁ W₂ W₃ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₁] [AddCommGroup W₂] [Module ℝ W₂] [TopologicalSpace W₂]
    [AddCommGroup W₃] [Module ℝ W₃] [TopologicalSpace W₃] {V₁ : Submodule ℂ (ℂ ⊗[ℝ] W₁)}
    {V₂ : Submodule ℂ (ℂ ⊗[ℝ] W₂)} {V₃ : Submodule ℂ (ℂ ⊗[ℝ] W₃)} {L₁ : W₁ →L[ℝ] W₂}
    {L₂ : W₂ →L[ℝ] W₃} (h₁ : V₁.map (L₁.toLinearMap.baseChange ℂ) ≤ V₂)
    (h₂ : V₂.map (L₂.toLinearMap.baseChange ℂ) ≤ V₃)
    (h₃ : V₁.map ((L₂.comp L₁).toLinearMap.baseChange ℂ) ≤ V₃)
    (q : lambda10Fiber V₃ ⊗[ℂ] lambda10Fiber V₃) :
    crQDPullbackFiber (L₂.comp L₁) h₃ q = crQDPullbackFiber L₁ h₁ (crQDPullbackFiber L₂ h₂ q) := by
  induction q using TensorProduct.inductionOn with
  | tmul α β => simp [crQDPullbackFiber, lambda10Pullback_comp h₁ h₂ h₃]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

theorem crQDPullbackFiber_tmul_pair {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {k : ℕ∞ω} (V : CRStructure I M k 1) (x : M) {y : CRHeisenberg 1}
    (L : TangentSpace I x →L[ℝ] TangentSpace (𝓡 3) y)
    (hmap : (V.dist x).map (L.toLinearMap.baseChange ℂ) ≤ CRHeisenberg.standardCRStructure.dist y)
    (z : V.dist x) :
    crQDPointwiseEval V x (crQDPullbackFiber L hmap
        (heisenbergDZClass y ⊗ₜ[ℂ] heisenbergDZClass y)) z =
      (lambda10FiberEquivDual (CRHeisenberg.standardCRStructure.disjoint_conj y)
        (heisenbergDZClass y) ⟨L.toLinearMap.baseChange ℂ z.1,
          hmap (Submodule.mem_map_of_mem z.2)⟩) ^ 2 := by
  simp [crQDPullbackFiber,
    lambda10FiberEquivDual_lambda10Pullback (V.disjoint_conj x)
      (CRHeisenberg.standardCRStructure.disjoint_conj y) L hmap, sq]

theorem crQDPullbackFiber_eq_imp_eval_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {k : ℕ∞ω} (V : CRStructure I M k 1) {x : M} {y : CRHeisenberg 1}
    (L : TangentSpace I x →L[ℝ] TangentSpace (𝓡 3) y)
    (hmap : (V.dist x).map (L.toLinearMap.baseChange ℂ) ≤ CRHeisenberg.standardCRStructure.dist y)
    (q_y : lambda10Fiber (CRHeisenberg.standardCRStructure.dist y) ⊗[ℂ]
      lambda10Fiber (CRHeisenberg.standardCRStructure.dist y))
    (z : V.dist x) :
    crQDPointwiseEval V x (crQDPullbackFiber L hmap q_y) z =
      crQDPointwiseEval CRHeisenberg.standardCRStructure y q_y
        ⟨L.toLinearMap.baseChange ℂ z.1, hmap (Submodule.mem_map_of_mem z.2)⟩ := by
  induction q_y using TensorProduct.inductionOn with
  | tmul α β =>
    simp [crQDPullbackFiber,
      lambda10FiberEquivDual_lambda10Pullback (V.disjoint_conj x)
        (CRHeisenberg.standardCRStructure.disjoint_conj y) L hmap]
  | add _ _ ih₁ ih₂ => simp only [map_add, crQDPointwiseEval_add_left, ih₁, ih₂]

theorem crQDPullbackFiber_injective_of_surjective {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {k : ℕ∞ω} (V : CRStructure I M k 1) {x : M}
    {y : CRHeisenberg 1} (L : TangentSpace I x →L[ℝ] TangentSpace (𝓡 3) y)
    (heq : (V.dist x).map (L.toLinearMap.baseChange ℂ) = CRHeisenberg.standardCRStructure.dist y)
    (hmap : (V.dist x).map (L.toLinearMap.baseChange ℂ) ≤ CRHeisenberg.standardCRStructure.dist y) :
    Function.Injective (crQDPullbackFiber L hmap) := by
  have hmem : CRHeisenberg.standardCRGenerator y ∈
      (V.dist x).map (L.toLinearMap.baseChange ℂ) :=
    heq.symm ▸ standardCRGenerator_mem_standardCRStructure y
  obtain ⟨z₀, hz₀, hz₀_eq⟩ := Submodule.mem_map.mp hmem
  intro q₁ q₂ hq
  apply crQDPointwiseEval_injective_of_rankOne CRHeisenberg.standardCRStructure y
    (z := ⟨CRHeisenberg.standardCRGenerator y, standardCRGenerator_mem_standardCRStructure y⟩)
    (fun h0 ↦ CRHeisenberg.standardCRGenerator_ne_zero y (congrArg Subtype.val h0))
  have h1 := (crQDPullbackFiber_eq_imp_eval_eq V L hmap q₁ ⟨z₀, hz₀⟩).symm
  have h2 := (crQDPullbackFiber_eq_imp_eval_eq V L hmap q₂ ⟨z₀, hz₀⟩).symm
  have hzsub : (⟨L.toLinearMap.baseChange ℂ z₀, hmap (Submodule.mem_map_of_mem hz₀)⟩ :
      CRHeisenberg.standardCRStructure.dist y) =
      ⟨CRHeisenberg.standardCRGenerator y, standardCRGenerator_mem_standardCRStructure y⟩ :=
    Subtype.ext hz₀_eq
  dsimp only; rw [← hzsub, h1, h2, hq]

end FiberPullbacks

/-! #### Heisenberg Canonical Forms and Exact CR Pullback Weights -/

section HeisenbergCoframeForms

/-- Contact 1-form `ω_ℍ` at `p : CRHeisenberg 1` viewed as `TangentSpace (𝓡 3) p →L[ℝ] ℂ`. -/
def heisenbergOmegaC (p : CRHeisenberg 1) : TangentSpace (𝓡 3) p →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    (show TangentSpace (𝓡 3) p →L[ℝ] ℝ from
      { toFun := fun v ↦ CRHeisenberg.standardContactForm.1 p ![v]
        map_add' := fun u v ↦
          (CRHeisenberg.standardContactForm.1 p).toAlternatingMap.map_vecCons_add ![] u v
        map_smul' := fun r u ↦
          (CRHeisenberg.standardContactForm.1 p).toAlternatingMap.map_vecCons_smul ![] r u
        cont := (CRHeisenberg.standardContactForm.1 p).cont.comp
          (continuous_pi fun i ↦ by fin_cases i; exact continuous_id) })

@[simp] theorem heisenbergOmegaC_apply (p : CRHeisenberg 1) (v : TangentSpace (𝓡 3) p) :
    heisenbergOmegaC p v = (CRHeisenberg.standardContactForm.1 p ![v] : ℂ) := rfl

/-- Complexified contact dual covector `ω_ℍ` at `p : CRHeisenberg 1`. -/
def heisenbergOmegaDual (p : CRHeisenberg 1) : Module.Dual ℂ (ℂ ⊗[ℝ] TangentSpace (𝓡 3) p) :=
  (heisenbergOmegaC p).toLinearMap.liftBaseChange ℂ

@[simp] theorem heisenbergOmegaDual_tmul (p : CRHeisenberg 1) (c : ℂ)
    (v : TangentSpace (𝓡 3) p) :
    heisenbergOmegaDual p (c ⊗ₜ[ℝ] v) = c * (CRHeisenberg.standardContactForm.1 p ![v] : ℂ) := by
  simp [heisenbergOmegaDual, smul_eq_mul]

/-- Canonical element `ω_ℍ ∈ A_p` (`contactAnnihilatorSubmodule`) on `CRHeisenberg 1`. -/
def heisenbergOmegaAnnihilator (p : CRHeisenberg 1) :
    contactAnnihilatorSubmodule (CRHeisenberg.standardCRStructure.dist p) :=
  ⟨heisenbergOmegaDual p, mem_contactAnnihilatorSubmodule_iff.mpr fun w hw ↦ by
    have hr := realPart_imaginaryPart_mem_of_mem_sup_conj hw
    have hker : ∀ u ∈ realDistributionSubmodule (CRHeisenberg.standardCRStructure.dist p),
        CRHeisenberg.standardContactForm.1 p ![u] = 0 := fun u hu ↦ by
      rw [← CRStructure.realDistribution_def CRHeisenberg.standardCRStructure p,
        CRHeisenberg.realDistribution_standardCRStructure_eq_kerDistribution,
        SmoothForm.mem_kerDistribution] at hu
      exact hu
    rw [← one_tmul_realPart_add_I_tmul_imaginaryPart (TangentSpace (𝓡 3) p) w, map_add,
      heisenbergOmegaDual_tmul, heisenbergOmegaDual_tmul, hker _ hr.1, hker _ hr.2]
    simp⟩

@[simp] theorem coe_heisenbergOmegaAnnihilator (p : CRHeisenberg 1) :
    (heisenbergOmegaAnnihilator p).1 = heisenbergOmegaDual p := rfl

theorem heisenbergOmegaAnnihilator_vertTTangent (p : CRHeisenberg 1) :
    (heisenbergOmegaAnnihilator p).1 ((1 : ℂ) ⊗ₜ[ℝ] CRHeisenberg.vertTTangent p) = 1 := by
  simp

theorem heisenbergOmegaAnnihilator_ne_zero (p : CRHeisenberg 1) :
    heisenbergOmegaAnnihilator p ≠ 0 := fun h0 ↦ by
  have := congrArg (fun α : contactAnnihilatorSubmodule _ ↦
    α.1 ((1 : ℂ) ⊗ₜ[ℝ] CRHeisenberg.vertTTangent p)) h0
  rw [heisenbergOmegaAnnihilator_vertTTangent] at this
  simp at this

/-- Canonical complex 1-form `dz` at `p : CRHeisenberg 1`. -/
def heisenbergDZC (p : CRHeisenberg 1) : TangentSpace (𝓡 3) p →L[ℝ] ℂ :=
  mvfderiv (𝓡 3) CRHeisenberg.zCoord p

/-- Canonical conjugate complex 1-form `dz̄` at `p : CRHeisenberg 1`. -/
def heisenbergDZBarC (p : CRHeisenberg 1) : TangentSpace (𝓡 3) p →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (heisenbergDZC p)

@[simp] theorem heisenbergDZC_liftBaseChange (p : CRHeisenberg 1)
    (w : ℂ ⊗[ℝ] TangentSpace (𝓡 3) p) :
    (heisenbergDZC p).toLinearMap.liftBaseChange ℂ w = (heisenbergDZForm p).1 w := by
  induction w using TensorProduct.inductionOn with
  | tmul c v =>
    rw [LinearMap.liftBaseChange_tmul, heisenbergDZForm_apply, complexDirDeriv_tmul, smul_eq_mul]
    rfl
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

@[simp] theorem heisenbergDZBarC_liftBaseChange (p : CRHeisenberg 1)
    (w : ℂ ⊗[ℝ] TangentSpace (𝓡 3) p) :
    (heisenbergDZBarC p).toLinearMap.liftBaseChange ℂ w =
      star ((heisenbergDZForm p).1 (tmulConj (TangentSpace (𝓡 3) p) w)) := by
  induction w using TensorProduct.inductionOn with
  | tmul c v =>
    rw [LinearMap.liftBaseChange_tmul, tmulConj_tmul, heisenbergDZForm_apply,
      complexDirDeriv_tmul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_conj]
    rfl
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, star_add]

@[simp] theorem heisenbergDZC_apply (p : CRHeisenberg 1) (v : TangentSpace (𝓡 3) p) :
    heisenbergDZC p v = (CRHeisenberg.tangentEquivEuclid p v 0 : ℂ) +
      Complex.I * (CRHeisenberg.tangentEquivEuclid p v 1 : ℂ) := by
  let zCLM : Euclid3 →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj 0 : Euclid3 →L[ℝ] ℝ) +
      Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 1 : Euclid3 →L[ℝ] ℝ)
  have hz : CRHeisenberg.zCoord = zCLM ∘ CRHeisenberg.euclidCoords 1 := funext fun q ↦ by
    apply Complex.ext <;> simp [zCLM]
  rw [heisenbergDZC, hz, ContinuousLinearMap.mvfderiv_comp_apply _
    ((CRHeisenberg.contMDiff_euclidCoords 1 1).mdifferentiable one_ne_zero _) v,
    CRHeisenberg.mvfderiv_euclidCoords_one]
  simp [zCLM, smul_eq_mul]

@[simp] theorem heisenbergDZBarC_apply (p : CRHeisenberg 1) (v : TangentSpace (𝓡 3) p) :
    heisenbergDZBarC p v = (CRHeisenberg.tangentEquivEuclid p v 0 : ℂ) -
      Complex.I * (CRHeisenberg.tangentEquivEuclid p v 1 : ℂ) := by
  change (starRingEnd ℂ) (heisenbergDZC p v) = _
  rw [heisenbergDZC_apply]; simp; ring

theorem heisenbergDZC_leftXTangent (p : CRHeisenberg 1) :
    heisenbergDZC p (CRHeisenberg.leftXTangent p) = 1 := by simp

theorem heisenbergDZC_leftYTangent (p : CRHeisenberg 1) :
    heisenbergDZC p (CRHeisenberg.leftYTangent p) = Complex.I := by simp

theorem heisenbergDZC_vertTTangent (p : CRHeisenberg 1) :
    heisenbergDZC p (CRHeisenberg.vertTTangent p) = 0 := by simp

theorem heisenbergDZBarC_leftXTangent (p : CRHeisenberg 1) :
    heisenbergDZBarC p (CRHeisenberg.leftXTangent p) = 1 := by simp

theorem heisenbergDZBarC_leftYTangent (p : CRHeisenberg 1) :
    heisenbergDZBarC p (CRHeisenberg.leftYTangent p) = -Complex.I := by simp

theorem heisenbergDZBarC_vertTTangent (p : CRHeisenberg 1) :
    heisenbergDZBarC p (CRHeisenberg.vertTTangent p) = 0 := by simp

/-- Canonical `∧^{2,0}` generator `ω_ℍ ∧ dz` at `p : CRHeisenberg 1`. -/
def heisenbergOmegaDZ (p : CRHeisenberg 1) :
    wedge20Fiber (CRHeisenberg.standardCRStructure.dist p) :=
  ⟨alt2Wedge (heisenbergOmegaC p) (heisenbergDZC p),
    ⟨fun u hu v hv ↦ by
      have h0 : ∀ w ∈ realDistributionSubmodule (CRHeisenberg.standardCRStructure.dist p),
          heisenbergOmegaC p w = 0 := fun w hw ↦ by
        rw [← CRStructure.realDistribution_def CRHeisenberg.standardCRStructure p,
          CRHeisenberg.realDistribution_standardCRStructure_eq_kerDistribution,
          SmoothForm.mem_kerDistribution] at hw
        rw [heisenbergOmegaC_apply, hw, Complex.ofReal_zero]
      simp [h0 u hu, h0 v hv],
    fun z hz w ↦ by
      rw [complexifyAlt2_alt2Wedge]
      have hω : (heisenbergOmegaC p).toLinearMap.liftBaseChange ℂ z = 0 :=
        (mem_contactAnnihilatorSubmodule_iff.mp (heisenbergOmegaAnnihilator p).2) _
          (Submodule.mem_sup_right hz)
      have hdz : (heisenbergDZC p).toLinearMap.liftBaseChange ℂ z = 0 := by
        rw [heisenbergDZC_liftBaseChange]
        exact (mem_b10Submodule_iff.mp (heisenbergDZForm p).2) z hz
      simp [hω, hdz]⟩⟩

@[simp] theorem coe_heisenbergOmegaDZ (p : CRHeisenberg 1) :
    (heisenbergOmegaDZ p).1 = alt2Wedge (heisenbergOmegaC p) (heisenbergDZC p) := rfl

theorem heisenbergOmegaDZ_eval (p : CRHeisenberg 1) :
    (heisenbergOmegaDZ p).1 ![CRHeisenberg.vertTTangent p, CRHeisenberg.leftXTangent p] = 1 := by
  rw [coe_heisenbergOmegaDZ, alt2Wedge_apply, heisenbergOmegaC_apply, heisenbergOmegaC_apply,
    CRHeisenberg.standardContactForm_vertTTangent, CRHeisenberg.standardContactForm_leftXTangent,
    heisenbergDZC_leftXTangent, heisenbergDZC_vertTTangent]
  norm_num

theorem heisenbergOmegaDZ_ne_zero (p : CRHeisenberg 1) : heisenbergOmegaDZ p ≠ 0 := fun h0 ↦ by
  have := congrArg (fun η : wedge20Fiber _ ↦
    η.1 ![CRHeisenberg.vertTTangent p, CRHeisenberg.leftXTangent p]) h0
  rw [heisenbergOmegaDZ_eval] at this
  simp at this

/-- Canonical `∧^{1,1}` generator `ω_ℍ ∧ dz̄` at `p : CRHeisenberg 1`. -/
def heisenbergOmegaDZBar (p : CRHeisenberg 1) :
    wedge11Fiber (CRHeisenberg.standardCRStructure.dist p) :=
  ⟨alt2Wedge (heisenbergOmegaC p) (heisenbergDZBarC p),
    ⟨fun u hu v hv ↦ by
      have h0 : ∀ w ∈ realDistributionSubmodule (CRHeisenberg.standardCRStructure.dist p),
          heisenbergOmegaC p w = 0 := fun w hw ↦ by
        rw [← CRStructure.realDistribution_def CRHeisenberg.standardCRStructure p,
          CRHeisenberg.realDistribution_standardCRStructure_eq_kerDistribution,
          SmoothForm.mem_kerDistribution] at hw
        rw [heisenbergOmegaC_apply, hw, Complex.ofReal_zero]
      simp [h0 u hu, h0 v hv],
    fun z hz w ↦ by
      rw [complexifyAlt2_alt2Wedge]
      have hω : (heisenbergOmegaC p).toLinearMap.liftBaseChange ℂ z = 0 :=
        (mem_contactAnnihilatorSubmodule_iff.mp (heisenbergOmegaAnnihilator p).2) _
          (Submodule.mem_sup_left hz)
      have hdzb : (heisenbergDZBarC p).toLinearMap.liftBaseChange ℂ z = 0 := by
        rw [heisenbergDZBarC_liftBaseChange,
          (mem_b10Submodule_iff.mp (heisenbergDZForm p).2) _
            (tmulConj_mem_conjSubmodule_iff.mpr hz),
          star_zero]
      simp [hω, hdzb]⟩⟩

@[simp] theorem coe_heisenbergOmegaDZBar (p : CRHeisenberg 1) :
    (heisenbergOmegaDZBar p).1 = alt2Wedge (heisenbergOmegaC p) (heisenbergDZBarC p) := rfl

theorem heisenbergOmegaDZBar_eval (p : CRHeisenberg 1) :
    (heisenbergOmegaDZBar p).1 ![CRHeisenberg.vertTTangent p, CRHeisenberg.leftXTangent p] = 1 := by
  rw [coe_heisenbergOmegaDZBar, alt2Wedge_apply, heisenbergOmegaC_apply, heisenbergOmegaC_apply,
    CRHeisenberg.standardContactForm_vertTTangent, CRHeisenberg.standardContactForm_leftXTangent,
    heisenbergDZBarC_leftXTangent, heisenbergDZBarC_vertTTangent]
  norm_num

theorem heisenbergOmegaDZBar_ne_zero (p : CRHeisenberg 1) : heisenbergOmegaDZBar p ≠ 0 :=
  fun h0 ↦ by
    have := congrArg (fun η : wedge11Fiber _ ↦
      η.1 ![CRHeisenberg.vertTTangent p, CRHeisenberg.leftXTangent p]) h0
    rw [heisenbergOmegaDZBar_eval] at this
    simp at this

private lemma heisenberg_tangent_decomp (p : CRHeisenberg 1) (v : TangentSpace (𝓡 3) p) :
    v = CRHeisenberg.tangentEquivEuclid p v 0 • CRHeisenberg.leftXTangent p +
      CRHeisenberg.tangentEquivEuclid p v 1 • CRHeisenberg.leftYTangent p +
      CRHeisenberg.standardContactForm.1 p ![v] • CRHeisenberg.vertTTangent p := by
  apply (CRHeisenberg.tangentEquivEuclid p).injective
  ext i; fin_cases i
  · simp [smul_eq_mul]
  · simp [smul_eq_mul]
  · simp [smul_eq_mul]; ring

private lemma mvfderiv_eq_fderiv_euclidCoords_local {F : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) F p) (v : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) F p v = fderiv ℝ (F ∘ (CRHeisenberg.euclidCoords 1).symm)
      (CRHeisenberg.euclidCoords 1 p) (CRHeisenberg.tangentEquivEuclid p v) := by
  conv_lhs => rw [show F = (F ∘ (CRHeisenberg.euclidCoords 1).symm) ∘ CRHeisenberg.euclidCoords 1
    from funext fun q ↦ congrArg F ((CRHeisenberg.euclidCoords 1).symm_apply_apply q).symm]
  rw [mvfderiv_comp_apply_of_differentiableAt
    ((CRHeisenberg.mdifferentiableAt_iff_differentiableAt_euclidCoords (n := 1)).mp hF)
    ((CRHeisenberg.contMDiff_euclidCoords 1 1).mdifferentiable one_ne_zero p) v,
    CRHeisenberg.mvfderiv_euclidCoords_one]

private lemma mvfderiv_leftXTangent_eq {F : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) F p) :
    mvfderiv (𝓡 3) F p (CRHeisenberg.leftXTangent p) = CRHeisenberg.leftXC 0 F p := by
  rw [mvfderiv_eq_fderiv_euclidCoords_local hF, CRHeisenberg.tangentEquivEuclid_leftXTangent,
    CRHeisenberg.leftXC_zero_eq_fderiv_euclidCoords hF, map_add, map_smul, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma mvfderiv_leftYTangent_eq {F : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) F p) :
    mvfderiv (𝓡 3) F p (CRHeisenberg.leftYTangent p) = CRHeisenberg.leftYC 0 F p := by
  rw [mvfderiv_eq_fderiv_euclidCoords_local hF, CRHeisenberg.tangentEquivEuclid_leftYTangent,
    CRHeisenberg.leftYC_zero_eq_fderiv_euclidCoords hF, map_sub, map_smul, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma mvfderiv_vertTTangent_eq {F : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) F p) :
    mvfderiv (𝓡 3) F p (CRHeisenberg.vertTTangent p) = CRHeisenberg.vertTC F p := by
  rw [mvfderiv_eq_fderiv_euclidCoords_local hF, CRHeisenberg.tangentEquivEuclid_vertTTangent,
    CRHeisenberg.vertTC_eq_fderiv_euclidCoords hF]

theorem heisenbergOmegaC_comp_mfderiv {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    (hg2 : ContMDiffOn (𝓡 3) (𝓡 3) 2 g U) {p : CRHeisenberg 1} (hp : p ∈ U) :
    (heisenbergOmegaC (g p)).comp (mfderiv (𝓡 3) (𝓡 3) g p) =
      ((‖CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p‖ ^ 2 : ℝ) : ℂ) • heisenbergOmegaC p := by
  have hg_int := (CRHeisenberg.isCRMapOn_standardCRStructure_iff hU).mpr hg_cr
  have hg_d := ((hg_cr.1.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero)
  have hω_zero : ∀ u ∈ CRHeisenberg.standardCRStructure.realDistribution p,
      heisenbergOmegaC (g p) (mfderiv (𝓡 3) (𝓡 3) g p u) = 0 := fun u hu ↦ by
    have hmem := hg_int.map_realDistribution_le hp (Submodule.mem_map_of_mem hu)
    rw [CRHeisenberg.realDistribution_standardCRStructure_eq_kerDistribution,
      SmoothForm.mem_kerDistribution] at hmem
    rw [heisenbergOmegaC_apply]
    exact congrArg Complex.ofReal hmem
  have hXmem :
      CRHeisenberg.leftXTangent p ∈ CRHeisenberg.standardCRStructure.realDistribution p := by
    have h := (CRStructure.realDistribution_def CRHeisenberg.standardCRStructure p).symm ▸
      two_smul_realPart_mem_realDistributionSubmodule
        (standardCRGenerator_mem_standardCRStructure p)
    rwa [CRHeisenberg.realPart_standardCRGenerator, smul_smul,
      show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul] at h
  have hYmem :
      CRHeisenberg.leftYTangent p ∈ CRHeisenberg.standardCRStructure.realDistribution p := by
    have h := (CRHeisenberg.standardCRStructure.realDistribution p).smul_mem (-2 : ℝ)
      ((CRStructure.realDistribution_def CRHeisenberg.standardCRStructure p).symm ▸
        imaginaryPart_mem_realDistributionSubmodule
          (standardCRGenerator_mem_standardCRStructure p))
    rwa [CRHeisenberg.imaginaryPart_standardCRGenerator, smul_smul,
      show (-2 : ℝ) * -(2⁻¹ : ℝ) = 1 by norm_num, one_smul] at h
  have hT_omega : heisenbergOmegaC (g p) (mfderiv (𝓡 3) (𝓡 3) g p (CRHeisenberg.vertTTangent p)) =
      ((‖CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p‖ ^ 2 : ℝ) : ℂ) := by
    let vT := mfderiv (𝓡 3) (𝓡 3) g p (CRHeisenberg.vertTTangent p)
    have hdz_T : CRHeisenberg.vertTC (CRHeisenberg.zCoord ∘ g) p =
        (CRHeisenberg.tangentEquivEuclid (g p) vT 0 : ℂ) +
          Complex.I * (CRHeisenberg.tangentEquivEuclid (g p) vT 1 : ℂ) := by
      have hzd := ((CRHeisenberg.contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero (g p))
      rw [← mvfderiv_vertTTangent_eq (hzd.comp p hg_d), mvfderiv_apply_eq_mfderiv_apply,
        mfderiv_comp_apply p hzd hg_d (CRHeisenberg.vertTTangent p),
        ← mvfderiv_apply_eq_mfderiv_apply,
        show mvfderiv (𝓡 3) CRHeisenberg.zCoord (g p) vT = heisenbergDZC (g p) vT from rfl,
        heisenbergDZC_apply]
    have hvt_T : CRHeisenberg.vertTC (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p =
        (CRHeisenberg.tangentEquivEuclid (g p) vT 2 : ℂ) := by
      let vCLM : Euclid3 →L[ℝ] ℂ :=
        Complex.ofRealCLM.comp (EuclideanSpace.proj 2 : Euclid3 →L[ℝ] ℝ)
      have hv_eq : (Complex.ofReal ∘ CRHeisenberg.vert : CRHeisenberg 1 → ℂ) =
          vCLM ∘ CRHeisenberg.euclidCoords 1 := funext fun q ↦ rfl
      have hvd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (Complex.ofReal ∘ CRHeisenberg.vert) (g p) := by
        rw [hv_eq]
        exact (vCLM.contDiff.contMDiff.comp
          (CRHeisenberg.contMDiff_euclidCoords 1 1)).mdifferentiable one_ne_zero _
      rw [show (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) =
          (Complex.ofReal ∘ CRHeisenberg.vert) ∘ g from rfl,
        ← mvfderiv_vertTTangent_eq (hvd.comp p hg_d), mvfderiv_apply_eq_mfderiv_apply,
        mfderiv_comp_apply p hvd hg_d (CRHeisenberg.vertTTangent p),
        ← mvfderiv_apply_eq_mfderiv_apply, hv_eq, ContinuousLinearMap.mvfderiv_comp_apply _
          ((CRHeisenberg.contMDiff_euclidCoords 1 1).mdifferentiable one_ne_zero _) vT,
        CRHeisenberg.mvfderiv_euclidCoords_one]
      rfl
    have hcp_re : (CRHeisenberg.vertTC (CRHeisenberg.complexPotential ∘ g) p).re =
        CRHeisenberg.tangentEquivEuclid (g p) vT 2 := by
      have hvg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) p :=
        ((Complex.ofRealCLM.contDiff.contMDiff.comp
          (CRHeisenberg.contMDiff_vert_one (k := 1))).mdifferentiable one_ne_zero (g p)).comp p hg_d
      have hzg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (CRHeisenberg.zCoord ∘ g) p :=
        ((CRHeisenberg.contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero (g p)).comp p hg_d
      have hng : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ)
          (fun q ↦ Complex.I * ((‖(g q).zCoord‖ ^ 2 : ℝ) : ℂ)) p := by
        have hnz : ∀ q, ((‖(g q).zCoord‖ ^ 2 : ℝ) : ℂ) =
            (CRHeisenberg.zCoord ∘ g) q * star ((CRHeisenberg.zCoord ∘ g) q) := fun q ↦ by
          symm; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
        simp_rw [hnz]
        exact mdifferentiableAt_const.mul
          (hzg.mul ((Complex.conjCLE.contDiff.contMDiff.mdifferentiable
            one_ne_zero _).comp p hzg))
      have hEq : CRHeisenberg.complexPotential ∘ g =
          fun q ↦ (Complex.ofReal ∘ CRHeisenberg.vert ∘ g) q +
            Complex.I * ((‖(g q).zCoord‖ ^ 2 : ℝ) : ℂ) := funext fun q ↦ by
        simp [CRHeisenberg.complexPotential_def]
      rw [hEq, CRHeisenberg.vertTC_add hvg hng, CRHeisenberg.vertTC_const_mul,
        CRHeisenberg.vertTC_ofReal (fun q ↦ ‖(g q).zCoord‖ ^ 2), hvt_T]
      simp
    have hsub := congrArg Complex.re
      (hg_cr.vertTC_complexPotential_sub hU hp (hg2.contMDiffAt (hU.mem_nhds hp)))
    simp only [Complex.sub_re, hcp_re, Complex.ofReal_re] at hsub
    have hmul_re : (2 * Complex.I * star (g p).zCoord *
        CRHeisenberg.vertTC (CRHeisenberg.zCoord ∘ g) p).re =
        -2 * ((g p).zCoord.re * CRHeisenberg.tangentEquivEuclid (g p) vT 1 -
          (g p).zCoord.im * CRHeisenberg.tangentEquivEuclid (g p) vT 0) := by
      rw [hdz_T]; simp; ring
    rw [hmul_re] at hsub
    have hform : CRHeisenberg.standardContactForm.1 (g p) ![vT] =
        ‖CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p‖ ^ 2 := by
      rw [CRHeisenberg.standardContactForm_apply]; linarith
    simp [heisenbergOmegaC_apply, vT, hform]
  ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  conv_lhs => rw [heisenberg_tangent_decomp p v]
  simp only [map_add, map_smul, Complex.real_smul, hω_zero _ hXmem, hω_zero _ hYmem, mul_zero,
    zero_add, hT_omega]
  simp [heisenbergOmegaC_apply, mul_comm]

theorem heisenbergDZC_comp_mfderiv {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    {p : CRHeisenberg 1} (hp : p ∈ U) :
    (heisenbergDZC (g p)).comp (mfderiv (𝓡 3) (𝓡 3) g p) =
      CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p • heisenbergDZC p +
        CRHeisenberg.vertTC (CRHeisenberg.zCoord ∘ g) p • heisenbergOmegaC p := by
  have hg_d := ((hg_cr.1.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero)
  have hzd := (CRHeisenberg.contMDiff_zCoord (k := 1)).mdifferentiable one_ne_zero (g p)
  have hzgd := hzd.comp p hg_d
  have hval (v : TangentSpace (𝓡 3) p) :
      heisenbergDZC (g p) (mfderiv (𝓡 3) (𝓡 3) g p v) =
        mvfderiv (𝓡 3) (CRHeisenberg.zCoord ∘ g) p v := by
    change mvfderiv (𝓡 3) CRHeisenberg.zCoord (g p) (mfderiv (𝓡 3) (𝓡 3) g p v) = _
    rw [mvfderiv_apply_eq_mfderiv_apply, ← mfderiv_comp_apply p hzd hg_d v,
      ← mvfderiv_apply_eq_mfderiv_apply]
  have hX : heisenbergDZC (g p) (mfderiv (𝓡 3) (𝓡 3) g p (CRHeisenberg.leftXTangent p)) =
      CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p := by
    rw [hval, mvfderiv_leftXTangent_eq hzgd, CRHeisenberg.leftXC_eq_crZ_add_crZBar,
      CRHeisenberg.crZ_eq_crZ1, CRHeisenberg.crZBar_eq_crZBar1, hg_cr.2.1 p hp, add_zero]
  have hY : heisenbergDZC (g p) (mfderiv (𝓡 3) (𝓡 3) g p (CRHeisenberg.leftYTangent p)) =
      Complex.I * CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p := by
    rw [hval, mvfderiv_leftYTangent_eq hzgd, CRHeisenberg.leftYC_eq_I_mul_crZ_sub_crZBar,
      CRHeisenberg.crZ_eq_crZ1, CRHeisenberg.crZBar_eq_crZBar1, hg_cr.2.1 p hp, sub_zero]
  have hT : heisenbergDZC (g p) (mfderiv (𝓡 3) (𝓡 3) g p (CRHeisenberg.vertTTangent p)) =
      CRHeisenberg.vertTC (CRHeisenberg.zCoord ∘ g) p := by
    rw [hval, mvfderiv_vertTTangent_eq hzgd]
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul]
  conv_lhs => rw [heisenberg_tangent_decomp p v]
  simp only [map_add, map_smul, Complex.real_smul, hX, hY, hT, heisenbergDZC_apply,
    heisenbergOmegaC_apply]
  ring

theorem heisenbergDZBarC_comp_mfderiv {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    {p : CRHeisenberg 1} (hp : p ∈ U) :
    (heisenbergDZBarC (g p)).comp (mfderiv (𝓡 3) (𝓡 3) g p) =
      star (CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p) • heisenbergDZBarC p +
        star (CRHeisenberg.vertTC (CRHeisenberg.zCoord ∘ g) p) • heisenbergOmegaC p := by
  ext v
  have h := congrArg star (congrArg (fun L : TangentSpace (𝓡 3) p →L[ℝ] ℂ ↦ L v)
    (heisenbergDZC_comp_mfderiv hU hg_cr hp))
  simpa [heisenbergDZBarC, Complex.star_def, smul_eq_mul] using h

theorem contactAnnihilatorPullback_heisenbergOmegaAnnihilator {U : Set (CRHeisenberg 1)}
    (hU : IsOpen U) {g : CRHeisenberg 1 → CRHeisenberg 1}
    (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g) (hg2 : ContMDiffOn (𝓡 3) (𝓡 3) 2 g U)
    {p : CRHeisenberg 1} (hp : p ∈ U)
    (hmap : (CRHeisenberg.standardCRStructure.dist p).map
      ((mfderiv (𝓡 3) (𝓡 3) g p).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (g p)) :
    contactAnnihilatorPullback (mfderiv (𝓡 3) (𝓡 3) g p) hmap (heisenbergOmegaAnnihilator (g p)) =
      ((‖CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p‖ ^ 2 : ℝ) : ℂ) •
        heisenbergOmegaAnnihilator p := by
  apply Subtype.ext; apply LinearMap.ext; intro w
  change (heisenbergOmegaC (g p)).toLinearMap.liftBaseChange ℂ
      ((mfderiv (𝓡 3) (𝓡 3) g p).toLinearMap.baseChange ℂ w) = _
  rw [← LinearMap.comp_apply, ← LinearMap.liftBaseChange_comp,
    ← ContinuousLinearMap.toLinearMap_comp, heisenbergOmegaC_comp_mfderiv hU hg_cr hg2 hp]
  simp [heisenbergOmegaDual]

private lemma liftBaseChange_add_clm {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f g : W →ₗ[ℝ] ℂ) (w : ℂ ⊗[ℝ] W) :
    (f + g).liftBaseChange ℂ w = f.liftBaseChange ℂ w + g.liftBaseChange ℂ w := by
  induction w using TensorProduct.inductionOn with
  | tmul a v => simp [smul_eq_mul]
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]; ring

private lemma liftBaseChange_smul_clm {W : Type*} [AddCommGroup W] [Module ℝ W]
    (c : ℂ) (f : W →ₗ[ℝ] ℂ) (w : ℂ ⊗[ℝ] W) :
    (c • f).liftBaseChange ℂ w = c * f.liftBaseChange ℂ w := by
  induction w using TensorProduct.inductionOn with
  | tmul a v => simp [smul_eq_mul]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, mul_add]

theorem lambda10Pullback_heisenbergDZClass {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    {p : CRHeisenberg 1} (hp : p ∈ U)
    (hmap : (CRHeisenberg.standardCRStructure.dist p).map
      ((mfderiv (𝓡 3) (𝓡 3) g p).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (g p)) :
    lambda10Pullback (mfderiv (𝓡 3) (𝓡 3) g p) hmap (heisenbergDZClass (g p)) =
      CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p • heisenbergDZClass p := by
  change lambda10Pullback (mfderiv (𝓡 3) (𝓡 3) g p) hmap
      (Submodule.Quotient.mk (heisenbergDZForm (g p))) =
    CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p • Submodule.Quotient.mk (heisenbergDZForm p)
  rw [lambda10Pullback_mk, ← Submodule.Quotient.mk_smul]
  apply (Submodule.Quotient.eq _).mpr
  rw [Submodule.mem_comap, mem_contactAnnihilatorSubmodule_iff]
  intro w hw
  change dualPullback (mfderiv (𝓡 3) (𝓡 3) g p) (heisenbergDZForm (g p)).1 w -
    CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p * (heisenbergDZForm p).1 w = 0
  rw [dualPullback_apply, ← heisenbergDZC_liftBaseChange, ← LinearMap.comp_apply,
    ← LinearMap.liftBaseChange_comp, ← ContinuousLinearMap.toLinearMap_comp,
    heisenbergDZC_comp_mfderiv hU hg_cr hp, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul,
    liftBaseChange_add_clm, liftBaseChange_smul_clm, liftBaseChange_smul_clm,
    heisenbergDZC_liftBaseChange,
    show (heisenbergOmegaC p).toLinearMap.liftBaseChange ℂ w = (heisenbergOmegaAnnihilator p).1 w
      from rfl,
    (mem_contactAnnihilatorSubmodule_iff.mp (heisenbergOmegaAnnihilator p).2) w hw]
  ring

theorem wedge20Pullback_heisenbergOmegaDZ {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    (hg2 : ContMDiffOn (𝓡 3) (𝓡 3) 2 g U) {p : CRHeisenberg 1} (hp : p ∈ U)
    (hmap : (CRHeisenberg.standardCRStructure.dist p).map
      ((mfderiv (𝓡 3) (𝓡 3) g p).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (g p)) :
    let ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p
    wedge20Pullback (mfderiv (𝓡 3) (𝓡 3) g p) hmap (heisenbergOmegaDZ (g p)) =
      (ψ ^ 2 * star ψ) • heisenbergOmegaDZ p := by
  intro ψ; ext v
  rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
  simp only [coe_wedge20Pullback_apply, coe_heisenbergOmegaDZ, SetLike.val_smul,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [alt2Wedge_compContinuousLinearMap, heisenbergOmegaC_comp_mfderiv hU hg_cr hg2 hp,
    heisenbergDZC_comp_mfderiv hU hg_cr hp]
  simp only [alt2Wedge_apply, add_apply, smul_apply, smul_eq_mul]
  have hnorm : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ψ * star ψ := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  dsimp only [ψ] at hnorm ⊢; rw [hnorm]; ring

theorem wedge11Pullback_heisenbergOmegaDZBar {U : Set (CRHeisenberg 1)} (hU : IsOpen U)
    {g : CRHeisenberg 1 → CRHeisenberg 1} (hg_cr : CRHeisenberg.IsAnalyticCRMapOn U g)
    (hg2 : ContMDiffOn (𝓡 3) (𝓡 3) 2 g U) {p : CRHeisenberg 1} (hp : p ∈ U)
    (hmap : (CRHeisenberg.standardCRStructure.dist p).map
      ((mfderiv (𝓡 3) (𝓡 3) g p).toLinearMap.baseChange ℂ) ≤
        CRHeisenberg.standardCRStructure.dist (g p)) :
    let ψ := CRHeisenberg.crZ1 (CRHeisenberg.zCoord ∘ g) p
    wedge11Pullback (mfderiv (𝓡 3) (𝓡 3) g p) hmap (heisenbergOmegaDZBar (g p)) =
      (ψ * star ψ ^ 2) • heisenbergOmegaDZBar p := by
  intro ψ; ext v
  rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
  simp only [coe_wedge11Pullback_apply, coe_heisenbergOmegaDZBar, SetLike.val_smul,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [alt2Wedge_compContinuousLinearMap, heisenbergOmegaC_comp_mfderiv hU hg_cr hg2 hp,
    heisenbergDZBarC_comp_mfderiv hU hg_cr hp]
  simp only [alt2Wedge_apply, add_apply, smul_apply, smul_eq_mul]
  have hnorm : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ψ * star ψ := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  dsimp only [ψ] at hnorm ⊢; rw [hnorm]; ring

end HeisenbergCoframeForms

end Papers.arxiv_2012_02694
