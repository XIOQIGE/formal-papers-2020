module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Frobenius
public import Papers.arxiv_2003_11950.Defs
public import Papers.arxiv_2003_11950.PhiModuleCategories
public import TauCeti.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Order

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Examples: `φ`-Modules and Harder–Narasimhan Data
Formalization of Section 8, items `(8.5)`–`(8.15)` of Jonathan Pottharst, *Harder–Narasimhan
theory* (`arXiv:2003.11950v1`).
## Main declarations
- `Papers.arxiv_2003_11950.detPhiM_mul_of_shortExact`,
  `Papers.arxiv_2003_11950.topExteriorWeakPhiModule`: multiplicativity of `det(φ_M)` over
  short exact sequences and rank-`1` top exterior power weak `φ`-module `(8.5)`.
- `Papers.arxiv_2003_11950.baseChangePhiMap`, `Papers.arxiv_2003_11950.baseChangePhiFunctor`,
  `Papers.arxiv_2003_11950.baseChangePhiModuleFunctor`: scalar extension `K ⊗[R] -` and
  verification of the `F` and `rk` axioms `(8.6)`–`(8.8)`.
- `Papers.arxiv_2003_11950.hnCategoryDataWeakPhiModule`,
  `Papers.arxiv_2003_11950.ValuationOrderGroup`,
  `Papers.arxiv_2003_11950.hnCategoryDataValuationRing`,
  `Papers.arxiv_2003_11950.powerSeriesFrobPhi`,
  `Papers.arxiv_2003_11950.hnCategoryDataPowerSeries`,
  `Papers.arxiv_2003_11950.powerSeriesRankTwoWitness`: first variant `(8.9)`–`(8.10)` and
  valuation ring / formal power series example `(8.11)`.
- `Papers.arxiv_2003_11950.hnCategoryDataPhiModule`, `Papers.arxiv_2003_11950.RobbaBoundedPair`,
  `Papers.arxiv_2003_11950.hnCategoryDataRobbaBounded`,
  `Papers.arxiv_2003_11950.padicPowerSeriesHNData`,
  `Papers.arxiv_2003_11950.no_deg_for_wittFCrystals`: second variant `(8.12)`–`(8.13)`,
  abstract bounded-unit interface for `(8.14)` (without constructing Kedlaya's analytic Robba
  ring), concrete `ℚ_[p]⟦X⟧` instantiation of `(8.12)`, and Witt vector `F`-crystal non-example
  `(8.15)`.
## Source correspondence
Corresponds to `HN.tex` (`arXiv:2003.11950v1`), Section 8:
`(8.5)`, `(8.6)`–`(8.8)`, `(8.9)`–`(8.11)`, and `(8.12)`–`(8.15)`.
-/
universe u v
@[expose] public section
namespace Papers.arxiv_2003_11950
open CategoryTheory CategoryTheory.Limits TauCeti TensorProduct

noncomputable section

/-! ### Section 8.5b: Top Exterior Power Weak `φ`-Module and Short-Exact Multiplicativity -/
section TopExteriorWeak
/-- Multiplicativity of `det(φ_M)` over short exact sequences up to `φ(u)/u` `(8.5)`. -/
theorem detPhiM_mul_of_shortExact {R : Type*} [CommRing R] [Nontrivial R] (φ : R →+* R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] {d₁ d₂ d₃ : ℕ}
    (b₁ : Module.Basis (Fin d₁) R M₁) (b₂ : Module.Basis (Fin d₂) R M₂)
    (b₃ : Module.Basis (Fin d₃) R M₃) (i : M₁ →ₗ[R] M₂) (p : M₂ →ₗ[R] M₃)
    (hi : Function.Injective i) (he : Function.Exact i p) (hp : Function.Surjective p)
    (f₁ : PhiPullback φ M₁ →ₗ[R] M₁) (f₂ : PhiPullback φ M₂ →ₗ[R] M₂)
    (f₃ : PhiPullback φ M₃ →ₗ[R] M₃) (hci : i.comp f₁ = f₂.comp (phiPullbackMap φ i))
    (hcp : p.comp f₂ = f₃.comp (phiPullbackMap φ p)) :
    ∃ u : Rˣ, detPhiM φ b₂ f₂ * u = φ u * (detPhiM φ b₁ f₁ * detPhiM φ b₃ f₃) := by
  have : Module.Free R M₃ := Module.Free.of_basis b₃
  obtain ⟨r, s, hrf, hgs, hgf, hrs, htot, _⟩ := split_shortExact_of_free hi he hp
  exact detPhiM_mul_of_split φ b₁ b₂ b₃ i p r s hrf hgs hgf hrs htot f₁ f₂ f₃ hci hcp
/-- The top exterior power weak `φ`-module `(M^{∧ d}, φ_{M^{∧ d}})` of rank `1` `(8.5)`. -/
def topExteriorWeakPhiModule {R : Type u} [CommRing R] [IsDomain R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (M : WeakPhiModule R K φ) {d : ℕ} (hd : Module.finrank R M.obj = d) :
    WeakPhiModule R K φ where
  obj := { carrier := ⋀[R]^d M.obj, phiMap := topExteriorPhiMap φ d M.obj.phiMap }
  property := by
    have : Module.Finite R M.obj := M.property.1; have : Module.Free R M.obj := M.property.2.1
    let b : Module.Basis (Fin d) R M.obj := Module.finBasisOfFinrankEq R M.obj hd
    let b1 : Module.Basis (Fin 1) R (⋀[R]^d M.obj) :=
      (Module.Basis.singleton (Fin 1) R).map b.exteriorPowerTopEquiv.symm
    have hdet1 : detPhiM φ b1 (topExteriorPhiMap φ d M.obj.phiMap) = detPhiM φ b M.obj.phiMap := by
      have hb10 : b1 0 = exteriorPower.ιMulti R d b := by
        simp [b1, b.exteriorPowerTopEquiv_symm_apply]
      change (LinearMap.toMatrix (phiPullbackBasis φ b1) b1
        (topExteriorPhiMap φ d M.obj.phiMap)).det = detPhiM φ b M.obj.phiMap
      rw [Matrix.det_fin_one, LinearMap.toMatrix_apply, phiPullbackBasis_apply,
        hb10, topExteriorPhiMap_tmul_basis, map_smul, ← hb10, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    refine ⟨Module.Finite.equiv b.exteriorPowerTopEquiv.symm,
      Module.Free.of_equiv b.exteriorPowerTopEquiv.symm, ?_⟩
    rw [isIsogeny_iff_detPhiM_ne_zero K φ b1, hdet1]
    exact (isIsogeny_iff_detPhiM_ne_zero K φ b M.obj.phiMap).mp M.property.2.2
end TopExteriorWeak
/-! ### Sections 8.6–8.8: Base Change Functor `K ⊗_R -`, Strict Subobjects, and Rank -/
section BaseChangeAndSubobjects
/-- Base change of `f : PhiPullback φ M →ₗ[R] N` to
`PhiPullback (extendFractionRingHom K φ hφ) (K ⊗[R] M) →ₗ[K] (K ⊗[R] N)` `(8.6)`. -/
def baseChangePhiLinear {R : Type u} [CommRing R] [IsDomain R] (K : Type (max u v))
    [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : PhiPullback φ M →ₗ[R] N) :
    (K ⊗[R] M) →ₛₗ[extendFractionRingHom K φ hφ] (K ⊗[R] N) :=
  let φ_K := extendFractionRingHom K φ hφ
  let _ : Module R (PhiTwistedTarget φ_K (K ⊗[R] N)) :=
    Module.compHom (PhiTwistedTarget φ_K (K ⊗[R] N)) (algebraMap R K)
  let B : K →ₗ[R] M →ₗ[R] PhiTwistedTarget φ_K (K ⊗[R] N) :=
    { toFun := fun c ↦
        { toFun := fun m ↦ ⟨φ_K c ⊗ₜ[R] f (phiTmul φ 1 m)⟩
          map_add' := fun m₁ m₂ ↦ PhiTwistedTarget.ext (by
            change φ_K c ⊗ₜ[R] f (phiTmul φ 1 (m₁ + m₂)) =
              φ_K c ⊗ₜ[R] f (phiTmul φ 1 m₁) + φ_K c ⊗ₜ[R] f (phiTmul φ 1 m₂)
            rw [phiTmul_add, map_add, TensorProduct.tmul_add])
          map_smul' := fun r m ↦ PhiTwistedTarget.ext (by
            change φ_K c ⊗ₜ[R] f (phiTmul φ 1 (r • m)) =
              φ_K (algebraMap R K r) • (φ_K c ⊗ₜ[R] f (phiTmul φ 1 m))
            rw [phiPullback_tmul_smul, map_smul, extendFractionRingHom_algebraMap,
              TensorProduct.tmul_smul]
            exact (algebraMap_smul K (φ r) (φ_K c ⊗ₜ[R] f (phiTmul φ 1 m))).symm) }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun m ↦ PhiTwistedTarget.ext (by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, val_add, map_add,
          TensorProduct.add_tmul])
      map_smul' := fun r c ↦ LinearMap.ext fun m ↦ PhiTwistedTarget.ext (by
        simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Algebra.smul_def, map_mul]; rfl) }
  let liftB := TensorProduct.lift B
  { toFun := fun z ↦ (liftB z).val
    map_add' := fun z₁ z₂ ↦ congrArg PhiTwistedTarget.val (map_add liftB z₁ z₂)
    map_smul' := fun a z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c m =>
        change (liftB ((a * c) ⊗ₜ[R] m)).val = φ_K a • (liftB (c ⊗ₜ[R] m)).val
        rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        change φ_K (a * c) ⊗ₜ[R] f (phiTmul φ 1 m) = φ_K a • (φ_K c ⊗ₜ[R] f (phiTmul φ 1 m))
        rw [map_mul]; rfl
      | add z₁ z₂ ih₁ ih₂ =>
        change (liftB (a • (z₁ + z₂))).val = φ_K a • (liftB (z₁ + z₂)).val
        rw [smul_add, map_add, val_add, map_add, val_add, smul_add, ih₁, ih₂] }
/-- Base-change `K`-linear map `φ_K^* (K ⊗_R M) →ₗ[K] (K ⊗_R N)` induced by `f` `(8.6)`. -/
def baseChangePhiMap {R : Type u} [CommRing R] [IsDomain R] (K : Type (max u v)) [Field K]
    [Algebra R K] [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : PhiPullback φ M →ₗ[R] N) :
    PhiPullback (extendFractionRingHom K φ hφ) (K ⊗[R] M) →ₗ[K] (K ⊗[R] N) :=
  phiSemilinearLift (extendFractionRingHom K φ hφ) (baseChangePhiLinear K φ hφ f)
@[simp]
theorem baseChangePhiMap_tmul {R : Type u} [CommRing R] [IsDomain R] (K : Type (max u v)) [Field K]
    [Algebra R K] [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : PhiPullback φ M →ₗ[R] N) (a : PhiBase (extendFractionRingHom K φ hφ)) (c : K) (m : M) :
    baseChangePhiMap K φ hφ f (phiTmul (extendFractionRingHom K φ hφ) a (c ⊗ₜ[R] m)) =
      ((PhiBase.ringEquiv (extendFractionRingHom K φ hφ)).symm a *
        extendFractionRingHom K φ hφ c) ⊗ₜ[R] f (phiTmul φ 1 m) := by
  let φ_K := extendFractionRingHom K φ hφ
  have ha : phiTmul φ_K a (c ⊗ₜ[R] m) =
      (PhiBase.ringEquiv φ_K).symm a • phiTmul φ_K 1 (c ⊗ₜ[R] m) :=
    PhiPullback.ext (by simp [toTensor_phiTmul])
  rw [ha, map_smul]
  have h1 : baseChangePhiMap K φ hφ f (phiTmul φ_K 1 (c ⊗ₜ[R] m)) =
      φ_K c ⊗ₜ[R] f (phiTmul φ 1 m) := by
    have hlift := DFunLike.congr_fun
      ((phiPullbackLinearEquivSemilinear φ_K (K ⊗[R] M) (K ⊗[R] N)).apply_symm_apply
        (baseChangePhiLinear K φ hφ f)) (c ⊗ₜ[R] m)
    refine hlift.trans ?_
    let _ : Module R (PhiTwistedTarget φ_K (K ⊗[R] N)) :=
      Module.compHom (PhiTwistedTarget φ_K (K ⊗[R] N)) (algebraMap R K)
    change PhiTwistedTarget.val ((TensorProduct.lift _) (c ⊗ₜ[R] m)) = _
    rw [TensorProduct.lift.tmul]; rfl
  rw [h1]; exact (TensorProduct.smul_tmul' _ _ _).symm
theorem baseChangePhiMap_phiMatrix {R : Type u} [CommRing R] [IsDomain R] (K : Type (max u v))
    [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {d : ℕ}
    (bM : Module.Basis (Fin d) R M) (bN : Module.Basis (Fin d) R N)
    (f : PhiPullback φ M →ₗ[R] N) :
    phiMatrix (extendFractionRingHom K φ hφ) (bM.baseChange K) (bN.baseChange K)
      (baseChangePhiMap K φ hφ f) = (phiMatrix φ bM bN f).map (algebraMap R K) := by
  ext i j
  change (LinearMap.toMatrix (phiPullbackBasis (extendFractionRingHom K φ hφ) (bM.baseChange K))
      (bN.baseChange K) (baseChangePhiMap K φ hφ f)) i j =
    ((LinearMap.toMatrix (phiPullbackBasis φ bM) bN f).map (algebraMap R K)) i j
  simp only [LinearMap.toMatrix_apply, Matrix.map_apply, phiPullbackBasis_apply,
    Module.Basis.baseChange_apply, baseChangePhiMap_tmul (R := R), map_one,
    Module.Basis.baseChange_repr_tmul, mul_one, Algebra.algebraMap_eq_smul_one]
theorem baseChangePhiMap_bijective_of_isIsogeny {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* R) (hφ : Function.Injective φ)
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
    {f : PhiPullback φ M →ₗ[R] M} (hf : IsIsogeny K f) :
    Function.Bijective (baseChangePhiMap K φ hφ f) := by
  let b := Module.finBasis R M
  rw [isBijective_phiMap_iff_isUnit_detPhiM (extendFractionRingHom K φ hφ) (b.baseChange K),
    isUnit_iff_ne_zero]
  change (phiMatrix (extendFractionRingHom K φ hφ) (b.baseChange K) (b.baseChange K)
    (baseChangePhiMap K φ hφ f)).det ≠ 0
  rw [baseChangePhiMap_phiMatrix]
  have hdet : ((phiMatrix φ b b f).map (algebraMap R K)).det = algebraMap R K (detPhiM φ b f) :=
    (RingHom.map_det (algebraMap R K) (phiMatrix φ b b f)).symm
  rw [hdet, ne_eq, map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K)]
  exact (isIsogeny_iff_detPhiM_ne_zero K φ b f).mp hf
/-- Object map of the base-change functor `K ⊗[R] -` on `WeakPhiModule R K φ` `(8.6)`. -/
abbrev baseChangeWeakObj {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) (M : WeakPhiModule R K φ) :
    PhiModuleK K (extendFractionRingHom K φ hφ) :=
  have : Module.Finite R M.obj := M.property.1; have : Module.Free R M.obj := M.property.2.1
  ⟨⟨K ⊗[R] M.obj, baseChangePhiMap K φ hφ M.obj.phiMap⟩,
    ⟨inferInstance, baseChangePhiMap_bijective_of_isIsogeny K φ hφ M.property.2.2⟩⟩
/-- The base-change functor `F = K ⊗_R - : WeakPhiModule R K φ ⥤ PhiModuleK K φ_K` `(8.6)`. -/
def baseChangePhiFunctor {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) :
    WeakPhiModule R K φ ⥤ PhiModuleK K (extendFractionRingHom K φ hφ) where
  obj := baseChangeWeakObj K φ hφ
  map g :=
    ⟨LinearMap.baseChange K g.hom.toLinearMap, by
      apply phiPullback_hom_ext; intro c z
      induction z using TensorProduct.inductionOn with
      | tmul x m =>
        simp only [LinearMap.comp_apply, phiPullbackMap_tmul, baseChangePhiMap_tmul (R := R),
          LinearMap.baseChange_tmul, PrePhiModuleHom.comm_apply]
      | add z₁ z₂ ih₁ ih₂ => rw [phiTmul_add, map_add, map_add, ih₁, ih₂]⟩
  map_id _ := InducedCategory.hom_ext (PrePhiModuleHom.ext LinearMap.baseChange_id)
  map_comp _ _ := InducedCategory.hom_ext (PrePhiModuleHom.ext (LinearMap.baseChange_comp _ _))
instance baseChangePhiFunctor_additive {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) : (baseChangePhiFunctor K φ hφ).Additive where
  map_add := InducedCategory.hom_ext (PrePhiModuleHom.ext (LinearMap.baseChange_add _ _))
instance baseChangePhiFunctor_faithful {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) : (baseChangePhiFunctor K φ hφ).Faithful where
  map_injective {M N} {f g} hfg := by
    have : Module.Free R N.obj := N.property.2.1
    apply InducedCategory.hom_ext; apply PrePhiModuleHom.ext; apply LinearMap.ext; intro m
    have hm := LinearMap.congr_fun
      (congrArg PrePhiModuleHom.toLinearMap (congrArg InducedCategory.Hom.hom hfg))
      ((1 : K) ⊗ₜ[R] m)
    simp only [baseChangePhiFunctor] at hm
    exact tensorMkOne_injective_of_isBezout (R := R) (K := K) hm
/-- Base-change functor restricted to `PhiModule R K φ` `(8.6)`. -/
def baseChangePhiModuleFunctor {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) : PhiModule R K φ ⥤ PhiModuleK K (extendFractionRingHom K φ hφ) :=
  (isPhiModuleProp K φ).ι ⋙ baseChangePhiFunctor K φ hφ
instance baseChangePhiModuleFunctor_additive {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) : (baseChangePhiModuleFunctor K φ hφ).Additive where
  map_add := InducedCategory.hom_ext (PrePhiModuleHom.ext (LinearMap.baseChange_add _ _))
instance baseChangePhiModuleFunctor_faithful {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) : (baseChangePhiModuleFunctor K φ hφ).Faithful :=
  Functor.Faithful.comp _ _
lemma shortExact_phiModuleK_iff_map_ι {K : Type*} [Field K] {φ_K : K →+* K}
    (S : ShortComplex (PhiModuleK K φ_K)) :
    S.ShortExact ↔ (S.map (isPhiModuleKProp K φ_K).ι).ShortExact := by
  let P := isPhiModuleKProp K φ_K
  have : P.ι.PreservesMonomorphisms := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have : P.ι.PreservesEpimorphisms := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  have : PreservesLimit (parallelPair S.g 0) P.ι := P.preservesKernels_ι S.g
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · have : Mono S.f := hS.mono_f; have : Epi S.g := hS.epi_g
    have hk : IsLimit (KernelFork.ofι S.f S.zero) :=
      (S.exact_and_mono_f_iff_f_is_kernel.mp ⟨hS.exact, hS.mono_f⟩).some
    have h1 := (S.map P.ι).exact_and_mono_f_iff_f_is_kernel.mpr ⟨KernelFork.mapIsLimit _ hk P.ι⟩
    exact { exact := h1.1, mono_f := h1.2, epi_g := P.ι.map_epi S.g }
  · have : Mono S.f := P.ι.mono_of_mono_map hS.mono_f
    have : Epi S.g := P.ι.epi_of_epi_map (show Epi (P.ι.map S.g) from hS.epi_g)
    have hk'' : IsLimit (KernelFork.ofι (S.map P.ι).f (S.map P.ι).zero) :=
      ((S.map P.ι).exact_and_mono_f_iff_f_is_kernel.mp ⟨hS.exact, hS.mono_f⟩).some
    have hlift : ∀ {W : PhiModuleK K φ_K} (w : W ⟶ S.X₂) (hw : w ≫ S.g = 0),
        ∃ m : W ⟶ S.X₁, m ≫ S.f = w := by
      intro W w hw
      have hw' : P.ι.map w ≫ (S.map P.ι).g = 0 := by
        change P.ι.map w ≫ P.ι.map S.g = 0; rw [← P.ι.map_comp, hw, P.ι.map_zero]
      obtain ⟨m', hm'⟩ := KernelFork.IsLimit.lift' hk'' (P.ι.map w) hw'
      rw [KernelFork.ι_ofι] at hm'
      exact ⟨P.ι.preimage m', P.ι.map_injective
        (by rw [P.ι.map_comp, P.ι.map_preimage]; exact hm')⟩
    let hk : IsLimit (KernelFork.ofι S.f S.zero) :=
      KernelFork.IsLimit.ofι S.f S.zero (fun w hw ↦ (hlift w hw).choose)
        (fun w hw ↦ (hlift w hw).choose_spec)
        (fun w hw m hm ↦ (cancel_mono S.f).mp (hm.trans (hlift w hw).choose_spec.symm))
    exact ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel S hk)
lemma shortExact_of_split_prePhi {K : Type*} [CommRing K] {φ_K : K →+* K}
    {S : ShortComplex (PrePhiModule K φ_K)} (p : S.X₂ →ₗ[K] S.X₁) (s : S.X₃ →ₗ[K] S.X₂)
    (hpf : p.comp S.f.toLinearMap = LinearMap.id) (hgs : S.g.toLinearMap.comp s = LinearMap.id)
    (htot : S.f.toLinearMap.comp p + s.comp S.g.toLinearMap = LinearMap.id) : S.ShortExact := by
  have hfinj : Function.Injective S.f.toLinearMap :=
    Function.HasLeftInverse.injective ⟨p, LinearMap.congr_fun hpf⟩
  have hgsurj : Function.Surjective S.g.toLinearMap :=
    Function.HasRightInverse.surjective ⟨s, LinearMap.congr_fun hgs⟩
  have hex : LinearMap.range S.f.toLinearMap = LinearMap.ker S.g.toLinearMap := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap S.zero) x
    · intro y hy; refine ⟨p y, ?_⟩; have h1 := LinearMap.congr_fun htot y
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.mem_ker.mp hy, map_zero, add_zero] at h1
      exact h1
  let ek : S.X₁ ≃ₗ[K] LinearMap.ker S.g.toLinearMap :=
    (LinearEquiv.ofInjective S.f.toLinearMap hfinj).trans (LinearEquiv.ofEq _ _ hex)
  have hek_apply : ∀ z : LinearMap.ker S.g.toLinearMap, S.f.toLinearMap (ek.symm z) = z.1 :=
    fun z ↦ congrArg Subtype.val ((LinearEquiv.ofInjective S.f.toLinearMap hfinj).apply_symm_apply
      ((LinearEquiv.ofEq _ _ hex).symm z))
  let hk : IsLimit (KernelFork.ofι (f := S.g) S.f S.zero) :=
    KernelFork.IsLimit.ofι S.f S.zero (fun {W} w h ↦
        let p0 : W →ₗ[K] LinearMap.ker S.g.toLinearMap :=
          w.toLinearMap.codRestrict (LinearMap.ker S.g.toLinearMap) fun x ↦
            LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h) x
        let g : W →ₗ[K] S.X₁ := ek.symm.toLinearMap.comp p0
        ⟨g, by
          apply phiPullback_hom_ext; intro c y; apply hfinj
          change S.f.toLinearMap (ek.symm (p0 (W.phiMap (phiTmul φ_K c y)))) =
            S.f.toLinearMap (S.X₁.phiMap (phiPullbackMap φ_K g (phiTmul φ_K c y)))
          rw [hek_apply, phiPullbackMap_tmul, PrePhiModuleHom.comm_apply S.f]
          dsimp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe]; rw [hek_apply]
          change w.toLinearMap (W.phiMap (phiTmul φ_K c y)) =
            S.X₂.phiMap (phiTmul φ_K c (w.toLinearMap y))
          exact PrePhiModuleHom.comm_apply w c y⟩)
      (fun _ _ ↦ PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ hek_apply _))
      (fun {W} w hw m hm ↦ PrePhiModuleHom.ext (LinearMap.ext fun x ↦ hfinj
        ((LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hm) x).trans
          (hek_apply ⟨w.toLinearMap x,
            LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hw) x⟩).symm)))
  exact
    { exact := ShortComplex.exact_of_f_is_kernel S hk
      mono_f := ⟨fun _ _ hab ↦ PrePhiModuleHom.ext (LinearMap.ext fun x ↦
        hfinj (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hab) x))⟩
      epi_g := ⟨fun _ _ hab ↦ PrePhiModuleHom.ext (LinearMap.ext fun y ↦ by
        obtain ⟨x, rfl⟩ := hgsurj y
        exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hab) x)⟩ }
/-- `baseChangePhiFunctor` is conflation-exact `(8.7)`. -/
theorem baseChangePhiFunctor_isConflationExact {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) : (exactStructureWeakPhiModule K φ).IsConflationExact
      (ExactStructure.abelian (PhiModuleK K (extendFractionRingHom K φ hφ)))
      (baseChangePhiFunctor K φ hφ) where
  map_conflation {S} hS := by
    rw [TauCeti.ExactStructure.abelian_conflation, shortExact_phiModuleK_iff_map_ι]
    have hS' : (S.map (isWeakPhiModuleProp K φ).ι).ShortExact :=
      (TauCeti.ExactStructure.abelian_conflation _).mp
        ((TauCeti.ExactStructure.fullSubcategory_conflation_iff
          (isExtensionClosed_isWeakPhiModuleProp K φ) S).mp hS)
    have : Module.Free R (S.map (isWeakPhiModuleProp K φ).ι).X₃ := S.X₃.property.2.1
    obtain ⟨hf, he, hg⟩ := shortExact_prePhi_linear hS'
    obtain ⟨p, s, hpf, hgs, _, _, htot, _⟩ := split_shortExact_of_free hf he hg
    have hpK : (LinearMap.baseChange K p).comp
        (LinearMap.baseChange K (S.map (isWeakPhiModuleProp K φ).ι).f.toLinearMap) =
        LinearMap.id := by rw [← LinearMap.baseChange_comp, hpf, LinearMap.baseChange_id]
    have hsK : (LinearMap.baseChange K (S.map (isWeakPhiModuleProp K φ).ι).g.toLinearMap).comp
        (LinearMap.baseChange K s) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hgs, LinearMap.baseChange_id]
    have htotK : (LinearMap.baseChange K (S.map (isWeakPhiModuleProp K φ).ι).f.toLinearMap).comp
        (LinearMap.baseChange K p) +
        (LinearMap.baseChange K s).comp
          (LinearMap.baseChange K (S.map (isWeakPhiModuleProp K φ).ι).g.toLinearMap) =
        LinearMap.id := by
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_add,
        htot, LinearMap.baseChange_id]
    exact shortExact_of_split_prePhi (LinearMap.baseChange K p) (LinearMap.baseChange K s)
      hpK hsK htotK
/-- `baseChangePhiModuleFunctor` is conflation-exact `(8.7)`. -/
theorem baseChangePhiModuleFunctor_isConflationExact {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) : (exactStructurePhiModule K φ).IsConflationExact
      (ExactStructure.abelian (PhiModuleK K (extendFractionRingHom K φ hφ)))
      (baseChangePhiModuleFunctor K φ hφ) :=
  (TauCeti.ExactStructure.isConflationExact_ι (isExtensionClosed_isPhiModuleProp K φ)).comp
    (baseChangePhiFunctor_isConflationExact K φ hφ)
lemma range_baseChange_subtype_eq {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]
    {M : Type*} [AddCommGroup M] [Module R M] (N : Submodule R M) :
    LinearMap.range (LinearMap.baseChange K N.subtype) = N.baseChange K := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩; induction z using TensorProduct.inductionOn with
    | tmul c n => exact Submodule.tmul_mem_baseChange_of_mem c n.2
    | add z₁ z₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩; exact ⟨(1 : K) ⊗ₜ[R] ⟨m, hm⟩, rfl⟩
lemma strictSubobject_saturated_range {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) (M : WeakPhiModule R K φ)
    (s : StrictSubobject (exactStructureWeakPhiModule K φ) M) :
    let i := s.1.arrow.hom.toLinearMap
    ∃ (_hi : Function.Injective i) (_hsat : IsSaturatedSubmodule K (LinearMap.range i)),
      (LinearMap.range ((baseChangePhiFunctor K φ hφ).map s.1.arrow).hom.toLinearMap :
        Submodule K (K ⊗[R] M.obj.carrier)) = (LinearMap.range i).baseChange K := by
  have : Module.Finite R M.obj.carrier := M.property.1
  have : Module.Free R M.obj.carrier := M.property.2.1
  let S := ShortComplex.mk s.1.arrow (StrictSubobject.quotπ s) (StrictSubobject.arrow_comp_quotπ s)
  have hS' : (S.map (isWeakPhiModuleProp K φ).ι).ShortExact :=
    (TauCeti.ExactStructure.abelian_conflation _).mp
      ((TauCeti.ExactStructure.fullSubcategory_conflation_iff
        (isExtensionClosed_isWeakPhiModuleProp K φ) S).mp (StrictSubobject.conflation s))
  have : Module.Free R (S.map (isWeakPhiModuleProp K φ).ι).X₃ :=
    (StrictSubobject.quotObj s).property.2.1
  obtain ⟨hf, he, hg⟩ := shortExact_prePhi_linear hS'
  obtain ⟨p, _, hpf, _, _, _, _, _⟩ := split_shortExact_of_free hf he hg
  let N := LinearMap.range s.1.arrow.hom.toLinearMap
  have hsat : IsSaturatedSubmodule K N := (isSaturatedSubmodule_iff_isCompl N).mpr
    ⟨LinearMap.ker p, isCompl_iff.mpr ⟨Submodule.disjoint_def.mpr fun _ ⟨x, hx⟩ hker ↦ by
        have hx0 : x = 0 := by
          have h1 := LinearMap.congr_fun hpf x; change p (s.1.arrow.hom.toLinearMap x) = x at h1
          rw [← h1, hx]; exact hker
        rw [← hx, hx0, map_zero],
      Submodule.codisjoint_iff_exists_add_eq.mpr fun m ↦
        ⟨s.1.arrow.hom.toLinearMap (p m), m - s.1.arrow.hom.toLinearMap (p m), ⟨p m, rfl⟩, by
            have h1 := LinearMap.congr_fun hpf (p m)
            change p (s.1.arrow.hom.toLinearMap (p m)) = p m at h1
            simp [LinearMap.mem_ker, h1],
          add_sub_cancel _ _⟩⟩⟩
  let e : (s.1 : WeakPhiModule R K φ).obj.carrier ≃ₗ[R] N :=
    LinearEquiv.ofInjective s.1.arrow.hom.toLinearMap hf
  refine ⟨hf, hsat, ?_⟩
  change LinearMap.range (LinearMap.baseChange K (N.subtype.comp e.toLinearMap)) = N.baseChange K
  have hsurj : Function.Surjective (LinearMap.baseChange K e.toLinearMap) :=
    (LinearEquiv.baseChange R K _ _ e).surjective
  rw [LinearMap.baseChange_comp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj,
    Submodule.map_top, range_baseChange_subtype_eq]
lemma isInflation_weakPhiModule_mono {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    {A B : WeakPhiModule R K φ} (f : A ⟶ B)
    (hf : (exactStructureWeakPhiModule K φ).IsInflation f) : Mono f :=
  (isWeakPhiModuleProp K φ).ι.mono_of_mono_map ((ExactStructure.abelian_isInflation_iff _).mp
      ((TauCeti.ExactStructure.isConflationExact_ι
        (isExtensionClosed_isWeakPhiModuleProp K φ)).map_isInflation hf))
lemma isInflation_phiModule_mono {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    {A B : PhiModule R K φ} (f : A ⟶ B)
    (hf : (exactStructurePhiModule K φ).IsInflation f) : Mono f :=
  (isPhiModuleProp K φ).ι.mono_of_mono_map (isInflation_weakPhiModule_mono K φ _
      ((TauCeti.ExactStructure.isConflationExact_ι
        (isExtensionClosed_isPhiModuleProp K φ)).map_isInflation hf))
lemma baseChange_isInflation_mono {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) {A B : WeakPhiModule R K φ} (g : A ⟶ B)
    (hg : (exactStructureWeakPhiModule K φ).IsInflation g) :
    Mono ((baseChangePhiFunctor K φ hφ).map g) :=
  (ExactStructure.abelian_isInflation_iff _).mp (ExactStructure.IsConflationExact.map_isInflation
      (baseChangePhiFunctor_isConflationExact K φ hφ) hg)
lemma eq_of_baseChange_eq_of_isSaturated {R K M : Type*} [CommRing R]
    [Field K] [Algebra R K] [AddCommGroup M] [Module R M]
    {N₁ N₂ : Submodule R M}
    (h₁ : IsSaturatedSubmodule K N₁) (h₂ : IsSaturatedSubmodule K N₂)
    (h : N₁.baseChange K = N₂.baseChange K) : N₁ = N₂ := by
  rw [← (isSaturatedSubmodule_def K N₁).mp h₁, ← (isSaturatedSubmodule_def K N₂).mp h₂, h]
lemma strictSubobjectBijective_weakPhiModule_inj {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* R) (hφ : Function.Injective φ) (M : WeakPhiModule R K φ) :
    Function.Injective (fun s : StrictSubobject (exactStructureWeakPhiModule K φ) M ↦
        have : Mono ((baseChangePhiFunctor K φ hφ).map s.1.arrow) :=
          baseChange_isInflation_mono K φ hφ _ s.2
        Subobject.mk ((baseChangePhiFunctor K φ hφ).map s.1.arrow)) := by
  have : Module.Finite R M.obj.carrier := M.property.1
  have : Module.Free R M.obj.carrier := M.property.2.1
  let F := baseChangePhiFunctor K φ hφ; let φ_K := extendFractionRingHom K φ hφ; intro s₁ s₂ h
  have hm₁ : Mono (F.map s₁.1.arrow) := baseChange_isInflation_mono K φ hφ _ s₁.2
  have hm₂ : Mono (F.map s₂.1.arrow) := baseChange_isInflation_mono K φ hφ _ s₂.2
  obtain ⟨hi₁, hsat₁, hr₁⟩ := strictSubobject_saturated_range K φ hφ M s₁
  obtain ⟨hi₂, hsat₂, hr₂⟩ := strictSubobject_saturated_range K φ hφ M s₂
  let e' : F.obj s₁.1 ≅ F.obj s₂.1 :=
    Subobject.isoOfMkEqMk (F.map s₁.1.arrow) (F.map s₂.1.arrow) h
  have hcomp : e'.hom ≫ F.map s₂.1.arrow = F.map s₁.1.arrow := by simp [e']
  have hrange' : (LinearMap.range ((baseChangePhiFunctor K φ hφ).map s₁.1.arrow).hom.toLinearMap :
        Submodule K (K ⊗[R] M.obj.carrier)) =
      LinearMap.range ((baseChangePhiFunctor K φ hφ).map s₂.1.arrow).hom.toLinearMap := by
    have hcompL : (((baseChangePhiFunctor K φ hφ).map s₁.1.arrow).hom.toLinearMap :
          (F.obj s₁.1).obj.carrier →ₗ[K] K ⊗[R] M.obj.carrier) =
        (((baseChangePhiFunctor K φ hφ).map s₂.1.arrow).hom.toLinearMap :
          (F.obj s₂.1).obj.carrier →ₗ[K] K ⊗[R] M.obj.carrier).comp e'.hom.hom.toLinearMap :=
      congrArg PrePhiModuleHom.toLinearMap (congrArg InducedCategory.Hom.hom hcomp.symm)
    rw [hcompL]; exact LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr ((prePhiModule_isIso_iff_bijective e'.hom.hom).mp
        (inferInstance : IsIso ((isPhiModuleKProp K φ_K).ι.map e'.hom))).2)
  have hN : LinearMap.range s₁.1.arrow.hom.toLinearMap =
      LinearMap.range s₂.1.arrow.hom.toLinearMap :=
    eq_of_baseChange_eq_of_isSaturated hsat₁ hsat₂ (hr₁.symm.trans (hrange'.trans hr₂))
  let eR : (s₁.1 : WeakPhiModule R K φ).obj ≃ₗ[R] (s₂.1 : WeakPhiModule R K φ).obj :=
    (LinearEquiv.ofInjective _ hi₁).trans
      ((LinearEquiv.ofEq _ _ hN).trans (LinearEquiv.ofInjective _ hi₂).symm)
  have heR_comp : ∀ x : (s₁.1 : WeakPhiModule R K φ).obj,
      s₂.1.arrow.hom.toLinearMap (eR x) = s₁.1.arrow.hom.toLinearMap x := fun x ↦
    congrArg Subtype.val ((LinearEquiv.ofInjective _ hi₂).apply_symm_apply
      ((LinearEquiv.ofEq _ _ hN) ((LinearEquiv.ofInjective _ hi₁) x)))
  let e : (s₁.1 : WeakPhiModule R K φ) ≅ (s₂.1 : WeakPhiModule R K φ) :=
    { hom := ⟨⟨eR.toLinearMap, by
        apply phiPullback_hom_ext; intro c x; apply hi₂
        have c1 := PrePhiModuleHom.comm_apply s₁.1.arrow.hom c x
        have c2 := PrePhiModuleHom.comm_apply s₂.1.arrow.hom c (eR x)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, phiPullbackMap_tmul, LinearEquiv.coe_coe,
          heR_comp, c1, c2, heR_comp]⟩⟩
      inv := ⟨⟨eR.symm.toLinearMap, by
        apply phiPullback_hom_ext; intro c y; apply hi₁
        have hsymm : ∀ z, s₁.1.arrow.hom.toLinearMap (eR.symm z) =
            s₂.1.arrow.hom.toLinearMap z := fun z ↦ by rw [← heR_comp, eR.apply_symm_apply]
        have c1 := PrePhiModuleHom.comm_apply s₂.1.arrow.hom c y
        have c2 := PrePhiModuleHom.comm_apply s₁.1.arrow.hom c (eR.symm y)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, phiPullbackMap_tmul, LinearEquiv.coe_coe,
          hsymm, c1, c2, hsymm]⟩⟩
      hom_inv_id := InducedCategory.hom_ext (PrePhiModuleHom.ext (LinearMap.ext
        eR.symm_apply_apply))
      inv_hom_id := InducedCategory.hom_ext (PrePhiModuleHom.ext (LinearMap.ext
        eR.apply_symm_apply)) }
  exact Subtype.ext (Subobject.eq_of_comm e
    (InducedCategory.hom_ext (PrePhiModuleHom.ext (LinearMap.ext heR_comp))))
lemma strictSubobjectBijective_weakPhiModule_surj {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* R) (hφ : Function.Injective φ) (M : WeakPhiModule R K φ) :
    Function.Surjective (fun s : StrictSubobject (exactStructureWeakPhiModule K φ) M ↦
        have : Mono ((baseChangePhiFunctor K φ hφ).map s.1.arrow) :=
          baseChange_isInflation_mono K φ hφ _ s.2
        Subobject.mk ((baseChangePhiFunctor K φ hφ).map s.1.arrow)) := by
  have : Module.Finite R M.obj := M.property.1; have : Module.Free R M.obj := M.property.2.1
  let F := baseChangePhiFunctor K φ hφ; let φ_K := extendFractionRingHom K φ hφ
  let E := exactStructureWeakPhiModule K φ; intro t
  let N' : Submodule K (K ⊗[R] M.obj.carrier) := LinearMap.range t.arrow.hom.toLinearMap
  let N := (saturatedEquivSubspace (R := R) (K := K) M.obj).symm N'
  have hN'_base : N.1.baseChange K = N' := (saturatedEquivSubspace _ _ M.obj).apply_symm_apply N'
  have hN'_eq : LinearMap.range (LinearMap.baseChange K N.1.subtype) = N' :=
    (range_baseChange_subtype_eq K N.1).trans hN'_base
  have : Module.Finite R N.1 := (isSaturatedSubmodule_finite_free N.2).1
  have : Module.Free R N.1 := (isSaturatedSubmodule_finite_free N.2).2
  have ht_inj : Function.Injective t.arrow.hom.toLinearMap := by
    have hm_t : Mono ((isPhiModuleKProp K φ_K).ι.map t.arrow) := by
      let P := isPhiModuleKProp K φ_K
      have := P.preservesMonomorphisms_ι_of_isNormalEpiCategory; exact P.ι.map_mono t.arrow
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    have h0 := (cancel_mono ((isPhiModuleKProp K φ_K).ι.map t.arrow)).mp
      (PrePhiModuleHom.ext (LinearMap.ext fun ⟨m, hm⟩ ↦ by
        simp only [PrePhiModuleHom.comp_toLinearMap, PrePhiModuleHom.zero_toLinearMap,
          LinearMap.comp_apply, LinearMap.zero_apply]
        exact (LinearMap.mem_ker.mp hm).trans (map_zero _).symm) :
        prePhiKernelι ((isPhiModuleKProp K φ_K).ι.map t.arrow) ≫
          (isPhiModuleKProp K φ_K).ι.map t.arrow = 0 ≫ (isPhiModuleKProp K φ_K).ι.map t.arrow)
    exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap h0) ⟨x, hx⟩
  have hstab_pt : ∀ n : N.1, M.obj.phiMap (phiTmul φ 1 n.1) ∈ N.1 := fun n ↦ by
    obtain ⟨y, hy⟩ : (1 : K) ⊗ₜ[R] (n.1 : M.obj) ∈ N' := hN'_eq ▸ ⟨1 ⊗ₜ[R] n, rfl⟩
    have hmem2 : (1 : K) ⊗ₜ[R] M.obj.phiMap (phiTmul φ 1 n.1) ∈ N' := by
      refine ⟨(t : PhiModuleK K φ_K).obj.phiMap (phiTmul φ_K 1 y), ?_⟩
      have hcomm_y : t.arrow.hom.toLinearMap
          ((t : PhiModuleK K φ_K).obj.phiMap (phiTmul φ_K 1 y)) =
          baseChangePhiMap K φ hφ M.obj.phiMap
            (phiPullbackMap φ_K t.arrow.hom.toLinearMap (phiTmul φ_K 1 y)) :=
        PrePhiModuleHom.comm_apply t.arrow.hom 1 y
      have hpull_y : phiPullbackMap φ_K t.arrow.hom.toLinearMap (phiTmul φ_K 1 y) =
          phiTmul φ_K 1 ((1 : K) ⊗ₜ[R] (n.1 : M.obj)) := by
        rw [phiPullbackMap_tmul]; exact congrArg (phiTmul φ_K 1) hy
      exact hcomm_y.trans (by rw [hpull_y, baseChangePhiMap_tmul, map_one, one_mul, map_one])
    have hmem3 : M.obj.phiMap (phiTmul φ 1 n.1) ∈
        Submodule.comap (TensorProduct.mk R K M.obj.carrier 1)
          (Submodule.restrictScalars R (N.1.baseChange K)) := hN'_base.symm ▸ hmem2
    rwa [(isSaturatedSubmodule_def K N.1).mp N.2] at hmem3
  have hstab : ∀ z : PhiPullback φ N.1, M.obj.phiMap (phiPullbackMap φ N.1.subtype z) ∈ N.1 := by
    intro ⟨z⟩; induction z using TensorProduct.inductionOn with
    | tmul c n =>
      change M.obj.phiMap (phiPullbackMap φ N.1.subtype (phiTmul φ c n)) ∈ N.1
      have hc : phiTmul φ c n = (PhiBase.ringEquiv φ).symm c • phiTmul φ 1 n :=
        PhiPullback.ext (by simp [toTensor_phiTmul])
      rw [hc, map_smul, map_smul]; exact N.1.smul_mem _ (hstab_pt n)
    | add z₁ z₂ ih₁ ih₂ =>
      change M.obj.phiMap
        (phiPullbackMap φ N.1.subtype (PhiPullback.mk z₁ + PhiPullback.mk z₂)) ∈ N.1
      rw [map_add, map_add]; exact N.1.add_mem ih₁ ih₂
  let φ_N := (M.obj.phiMap.comp (phiPullbackMap φ N.1.subtype)).codRestrict N.1 hstab
  obtain ⟨Q, hNQ⟩ := (isSaturatedSubmodule_iff_isCompl N.1).mp N.2
  have hpN : ((LinearMap.fst R N.1 Q).comp
      (Submodule.prodEquivOfIsCompl N.1 Q hNQ).symm.toLinearMap).comp N.1.subtype =
      LinearMap.id := LinearMap.ext fun n ↦ by
    have h1 : (Submodule.prodEquivOfIsCompl N.1 Q hNQ) (n, 0) = n.1 := by simp
    change ((Submodule.prodEquivOfIsCompl N.1 Q hNQ).symm n.1).1 = n
    rw [← h1, LinearEquiv.symm_apply_apply]
  have hbc_inj : Function.Injective (LinearMap.baseChange K N.1.subtype) := by
    have hbc_left : (LinearMap.baseChange K ((LinearMap.fst R N.1 Q).comp
        (Submodule.prodEquivOfIsCompl N.1 Q hNQ).symm.toLinearMap)).comp
        (LinearMap.baseChange K N.1.subtype) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hpN, LinearMap.baseChange_id]
    exact Function.HasLeftInverse.injective ⟨_, LinearMap.congr_fun hbc_left⟩
  let eN' : (K ⊗[R] N.1) ≃ₗ[K] (t : PhiModuleK K φ_K).obj :=
    (LinearEquiv.ofInjective _ hbc_inj).trans
      ((LinearEquiv.ofEq _ N' hN'_eq).trans (LinearEquiv.ofInjective _ ht_inj).symm)
  have heN'_comp : ∀ z : K ⊗[R] N.1,
      t.arrow.hom.toLinearMap (eN'.toLinearMap z) = LinearMap.baseChange K N.1.subtype z :=
    fun z ↦ congrArg Subtype.val ((LinearEquiv.ofInjective _ ht_inj).apply_symm_apply
      ((LinearEquiv.ofEq _ N' hN'_eq) ((LinearEquiv.ofInjective _ hbc_inj) z)))
  have hcommN : eN'.toLinearMap.comp (baseChangePhiMap K φ hφ φ_N) =
      (t : PhiModuleK K φ_K).obj.phiMap.comp (phiPullbackMap φ_K eN'.toLinearMap) := by
    apply phiPullback_hom_ext; intro c z; apply ht_inj
    induction z using TensorProduct.inductionOn with
    | tmul x n =>
      have h1 : (t.arrow.hom.toLinearMap (eN'.toLinearMap
          (baseChangePhiMap K φ hφ φ_N (phiTmul φ_K c (x ⊗ₜ[R] n)))) :
          K ⊗[R] M.obj.carrier) = (((PhiBase.ringEquiv φ_K).symm c * φ_K x) ⊗ₜ[R]
          (M.obj.phiMap (phiTmul φ 1 n.1) : M.obj.carrier)) := by
        rw [baseChangePhiMap_tmul (R := R), heN'_comp, LinearMap.baseChange_tmul]; rfl
      have h2 : (t.arrow.hom.toLinearMap ((t : PhiModuleK K φ_K).obj.phiMap
          (phiPullbackMap φ_K eN'.toLinearMap (phiTmul φ_K c (x ⊗ₜ[R] n)))) :
          K ⊗[R] M.obj.carrier) = (((PhiBase.ringEquiv φ_K).symm c * φ_K x) ⊗ₜ[R]
          (M.obj.phiMap (phiTmul φ 1 n.1) : M.obj.carrier)) := by
        rw [phiPullbackMap_tmul, PrePhiModuleHom.comm_apply t.arrow.hom]
        change baseChangePhiMap K φ hφ M.obj.phiMap
          (phiTmul φ_K c (t.arrow.hom.toLinearMap (eN'.toLinearMap (x ⊗ₜ[R] n)))) = _
        rw [heN'_comp, LinearMap.baseChange_tmul, baseChangePhiMap_tmul (R := R)]; rfl
      exact h1.trans h2.symm
    | add z₁ z₂ ih₁ ih₂ => rw [phiTmul_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
  have hphiN_bij : Function.Bijective (baseChangePhiMap K φ hφ φ_N) := by
    have hbi : Function.Bijective (eN'.toLinearMap.comp (baseChangePhiMap K φ hφ φ_N)) := by
      rw [hcommN]
      exact (t : PhiModuleK K φ_K).property.2.comp (phiPullbackMap_linearEquiv_bijective φ_K eN')
    exact (eN'.bijective.of_comp_iff' _).mp hbi
  have hisogN : IsIsogeny K φ_N := by
    let bN := Module.finBasis R N.1; rw [isIsogeny_iff_detPhiM_ne_zero K φ bN]
    have hunitK := (isBijective_phiMap_iff_isUnit_detPhiM φ_K (bN.baseChange K) _).mp hphiN_bij
    change IsUnit (phiMatrix φ_K (bN.baseChange K) (bN.baseChange K)
      (baseChangePhiMap K φ hφ φ_N)).det at hunitK
    rw [baseChangePhiMap_phiMatrix] at hunitK
    have hdet : ((phiMatrix φ bN bN φ_N).map (algebraMap R K)).det =
        algebraMap R K (detPhiM φ bN φ_N) :=
      (RingHom.map_det (algebraMap R K) (phiMatrix φ bN bN φ_N)).symm
    rw [hdet] at hunitK; intro h0; rw [h0, map_zero] at hunitK; exact not_isUnit_zero hunitK
  let N_obj : WeakPhiModule R K φ := ⟨⟨N.1, φ_N⟩, ⟨inferInstance, inferInstance, hisogN⟩⟩
  let i_mor : N_obj ⟶ M := ⟨⟨N.1.subtype, by apply phiPullback_hom_ext; intro _ _; rfl⟩⟩
  let eQ := (Submodule.quotientEquivOfIsCompl N.1 Q hNQ).symm
  have : Module.Finite R Q := Module.Finite.of_surjective
    ((LinearMap.snd R N.1 Q).comp (Submodule.prodEquivOfIsCompl N.1 Q hNQ).symm.toLinearMap)
    (fun q ↦ ⟨Submodule.prodEquivOfIsCompl N.1 Q hNQ (0, q), by simp⟩)
  have : Module.Free R Q := free_of_fg_torsionFree_of_isBezout
  have : Module.Finite R (M.obj.carrier ⧸ N.1) := Module.Finite.equiv eQ
  have : Module.Free R (M.obj.carrier ⧸ N.1) := Module.Free.of_equiv eQ
  let gQ : (M.obj.carrier ⧸ N.1) →ₛₗ[φ] (M.obj.carrier ⧸ N.1) := N.1.liftQ
    { toFun := fun m ↦ N.1.mkQ (M.obj.phiMap (phiTmul φ 1 m))
      map_add' := fun m₁ m₂ ↦ by rw [phiTmul_add, map_add, map_add]
      map_smul' := fun r m ↦ by
        rw [phiPullback_tmul_smul, map_smul, Submodule.mkQ_apply,
          Submodule.Quotient.mk_smul]; rfl }
    (fun n hn ↦ (Submodule.Quotient.mk_eq_zero N.1).mpr (hstab_pt ⟨n, hn⟩))
  let φ_Q := phiSemilinearLift φ gQ
  have hq_comm : N.1.mkQ.comp M.obj.phiMap = φ_Q.comp (phiPullbackMap φ N.1.mkQ) := by
    apply phiPullback_hom_ext; intro c m
    have hc1 : phiTmul φ c m = (PhiBase.ringEquiv φ).symm c • phiTmul φ 1 m :=
      PhiPullback.ext (by simp [toTensor_phiTmul])
    have hc2 : phiTmul φ c (N.1.mkQ m) = (PhiBase.ringEquiv φ).symm c • phiTmul φ 1 (N.1.mkQ m) :=
      PhiPullback.ext (by simp [toTensor_phiTmul])
    have hliftQ : φ_Q (phiTmul φ 1 (N.1.mkQ m)) = gQ (N.1.mkQ m) :=
      DFunLike.congr_fun ((phiPullbackLinearEquivSemilinear φ _ _).apply_symm_apply gQ) _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, phiPullbackMap_tmul, hc1, hc2,
      map_smul, map_smul, map_smul, hliftQ]; rfl
  have hisogQ : IsIsogeny K φ_Q := by
    let bN := Module.finBasis R N.1; let bM := Module.finBasis R M.obj.carrier
    let bQ := Module.finBasis R (M.obj.carrier ⧸ N.1)
    obtain ⟨u, hu⟩ := detPhiM_mul_of_shortExact (R := R) (M₁ := N.1) (M₂ := M.obj.carrier)
      (M₃ := M.obj.carrier ⧸ N.1) φ bN bM bQ N.1.subtype N.1.mkQ
      (Submodule.subtype_injective N.1) (LinearMap.exact_subtype_mkQ N.1)
      (Submodule.mkQ_surjective N.1) φ_N M.obj.phiMap φ_Q
      (LinearMap.ext fun _ ↦ rfl) hq_comm
    rw [isIsogeny_iff_detPhiM_ne_zero K φ bQ]; intro h0; rw [h0, mul_zero, mul_zero] at hu
    exact (isIsogeny_iff_detPhiM_ne_zero K φ bM M.obj.phiMap).mp M.property.2.2
      ((mul_eq_zero.mp hu).resolve_right u.ne_zero)
  let Q_obj : WeakPhiModule R K φ := ⟨⟨M.obj.carrier ⧸ N.1, φ_Q⟩, ⟨inferInstance, inferInstance,
    hisogQ⟩⟩
  let q_mor : M ⟶ Q_obj := ⟨⟨N.1.mkQ, hq_comm⟩⟩
  have hiq0 : i_mor ≫ q_mor = 0 := InducedCategory.hom_ext (PrePhiModuleHom.ext
    (LinearMap.ext fun n ↦ (Submodule.Quotient.mk_eq_zero N.1).mpr n.2))
  let Sw := (ShortComplex.mk i_mor q_mor hiq0).map (isWeakPhiModuleProp K φ).ι
  let p_split := (LinearMap.fst R N.1 Q).comp (Submodule.prodEquivOfIsCompl N.1 Q
    hNQ).symm.toLinearMap
  let s_split := Q.subtype.comp eQ.symm.toLinearMap
  have hSw_ex : Sw.ShortExact := shortExact_of_split_prePhi (S := Sw) p_split s_split hpN
    (LinearMap.ext fun q ↦ eQ.apply_symm_apply q) (LinearMap.ext fun (m : M.obj.carrier) ↦ by
      have hsum : (((Submodule.prodEquivOfIsCompl N.1 Q hNQ).symm m).1 : M.obj.carrier) +
          (((Submodule.prodEquivOfIsCompl N.1 Q hNQ).symm m).2 : M.obj.carrier) = m :=
        (Submodule.prodEquivOfIsCompl N.1 Q hNQ).apply_symm_apply m
      have hq : eQ.symm (N.1.mkQ m) = ((Submodule.prodEquivOfIsCompl N.1 Q hNQ).symm m).2 := by
        apply eQ.injective; rw [eQ.apply_symm_apply]; have hq2 := congrArg N.1.mkQ hsum
        rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N.1).mpr
          ((Submodule.prodEquivOfIsCompl N.1 Q hNQ).symm m).1.2, zero_add] at hq2
        exact hq2.symm
      change (((Submodule.prodEquivOfIsCompl N.1 Q hNQ).symm m).1 : M.obj.carrier) +
        (eQ.symm (N.1.mkQ m) : M.obj.carrier) = m
      rw [hq]; exact hsum)
  have hi_inf : E.IsInflation i_mor :=
    (ConflationClass.isInflation_iff E.toConflationClass i_mor).mpr ⟨Q_obj, q_mor, hiq0,
      (TauCeti.ExactStructure.fullSubcategory_conflation_iff
        (isExtensionClosed_isWeakPhiModuleProp K φ) (ShortComplex.mk i_mor q_mor hiq0)).mpr
        ((TauCeti.ExactStructure.abelian_conflation _).mpr hSw_ex)⟩
  have : Mono i_mor := isInflation_weakPhiModule_mono K φ i_mor hi_inf
  have : Mono (F.map i_mor) := baseChange_isInflation_mono K φ hφ i_mor hi_inf
  let s : StrictSubobject E M := ⟨Subobject.mk i_mor, (isStrictSubobject_mk_iff E i_mor).mpr hi_inf⟩
  have : Mono (F.map s.1.arrow) := baseChange_isInflation_mono K φ hφ _ s.2; refine ⟨s, ?_⟩
  let e_iso : F.obj N_obj ≅ (t : PhiModuleK K φ_K) :=
    { hom := ⟨⟨eN'.toLinearMap, hcommN⟩⟩
      inv := ⟨⟨eN'.symm.toLinearMap, by
        apply phiPullback_hom_ext; intro c y
        have h := LinearMap.congr_fun hcommN
          (phiPullbackMap φ_K eN'.symm.toLinearMap (phiTmul φ_K c y))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eN'.apply_symm_apply,
          phiPullbackMap_tmul] at h ⊢
        have h2 := congrArg eN'.symm h.symm; rw [eN'.symm_apply_apply] at h2; exact h2⟩⟩
      hom_inv_id := InducedCategory.hom_ext (PrePhiModuleHom.ext (LinearMap.ext
        eN'.symm_apply_apply))
      inv_hom_id := InducedCategory.hom_ext (PrePhiModuleHom.ext (LinearMap.ext
        eN'.apply_symm_apply)) }
  have hmk_i : Subobject.mk (F.map i_mor) = t := Subobject.mk_eq_of_comm (F.map i_mor) e_iso
    (InducedCategory.hom_ext (PrePhiModuleHom.ext (LinearMap.ext heN'_comp)))
  have hmk_s : Subobject.mk (F.map s.1.arrow) = Subobject.mk (F.map i_mor) := by
    refine Subobject.mk_eq_mk_of_comm _ _ (F.mapIso (Subobject.underlyingIso i_mor)) ?_
    rw [Functor.mapIso_hom, ← Functor.map_comp, Subobject.underlyingIso_hom_comp_eq_mk]
  exact hmk_s.trans hmk_i
/-- Bijection between strict subobjects in `WeakPhiModule R K φ` and subobjects in
`PhiModuleK` `(8.7)`. -/
theorem strictSubobjectBijective_weakPhiModule {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) (M : WeakPhiModule R K φ) :
    Function.Bijective (fun s : StrictSubobject (exactStructureWeakPhiModule K φ) M ↦
        have : Mono ((baseChangePhiFunctor K φ hφ).map s.1.arrow) :=
          baseChange_isInflation_mono K φ hφ _ s.2
        Subobject.mk ((baseChangePhiFunctor K φ hφ).map s.1.arrow)) :=
  ⟨strictSubobjectBijective_weakPhiModule_inj K φ hφ M,
    strictSubobjectBijective_weakPhiModule_surj K φ hφ M⟩
lemma weakPhiModule_conflation_det_rel {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    {S : ShortComplex (WeakPhiModule R K φ)}
    (hS : (exactStructureWeakPhiModule K φ).Conflation S) :
    have : Module.Finite R S.X₁.obj := S.X₁.property.1
    have : Module.Free R S.X₁.obj := S.X₁.property.2.1
    have : Module.Finite R S.X₂.obj := S.X₂.property.1
    have : Module.Free R S.X₂.obj := S.X₂.property.2.1
    have : Module.Finite R S.X₃.obj := S.X₃.property.1
    have : Module.Free R S.X₃.obj := S.X₃.property.2.1
    ∃ u : Rˣ, detPhiM φ (Module.finBasis R S.X₂.obj) S.X₂.obj.phiMap * u =
      φ u * (detPhiM φ (Module.finBasis R S.X₁.obj) S.X₁.obj.phiMap *
        detPhiM φ (Module.finBasis R S.X₃.obj) S.X₃.obj.phiMap) := by
  have hS' : (S.map (isWeakPhiModuleProp K φ).ι).ShortExact :=
    (TauCeti.ExactStructure.abelian_conflation _).mp
      ((TauCeti.ExactStructure.fullSubcategory_conflation_iff
        (isExtensionClosed_isWeakPhiModuleProp K φ) S).mp hS)
  have : Module.Finite R S.X₁.obj := S.X₁.property.1
  have : Module.Free R S.X₁.obj := S.X₁.property.2.1
  have : Module.Finite R S.X₂.obj := S.X₂.property.1
  have : Module.Free R S.X₂.obj := S.X₂.property.2.1
  have : Module.Finite R S.X₃.obj := S.X₃.property.1
  have : Module.Free R S.X₃.obj := S.X₃.property.2.1
  obtain ⟨hf, he, hg⟩ := shortExact_prePhi_linear hS'
  exact detPhiM_mul_of_shortExact φ (Module.finBasis R S.X₁.obj)
    (Module.finBasis R S.X₂.obj) (Module.finBasis R S.X₃.obj) S.f.hom.toLinearMap
    S.g.hom.toLinearMap hf he hg S.X₁.obj.phiMap S.X₂.obj.phiMap S.X₃.obj.phiMap
    S.f.hom.comm S.g.hom.comm
/-- Bijection between strict subobjects in `PhiModule R K φ` and subobjects in
`PhiModuleK` `(8.7)`. -/
theorem strictSubobjectBijective_phiModule {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) (M : PhiModule R K φ) :
    Function.Bijective (fun s : StrictSubobject (exactStructurePhiModule K φ) M ↦
        have : Mono ((baseChangePhiModuleFunctor K φ hφ).map s.1.arrow) :=
          baseChange_isInflation_mono K φ hφ _ ((TauCeti.ExactStructure.isConflationExact_ι
              (isExtensionClosed_isPhiModuleProp K φ)).map_isInflation s.2)
        Subobject.mk ((baseChangePhiModuleFunctor K φ hφ).map s.1.arrow)) := by
  let ι := (isPhiModuleProp K φ).ι
  let Ew := exactStructureWeakPhiModule K φ; let Ep := exactStructurePhiModule K φ
  have hbijW := strictSubobjectBijective_weakPhiModule K φ hφ (ι.obj M)
  have hinfW : ∀ {A B : PhiModule R K φ} (g : A ⟶ B), Ep.IsInflation g → Ew.IsInflation (ι.map g) :=
    fun g hg ↦ (TauCeti.ExactStructure.isConflationExact_ι
      (isExtensionClosed_isPhiModuleProp K φ)).map_isInflation hg
  let liftStrict : StrictSubobject Ep M → StrictSubobject Ew (ι.obj M) := fun s ↦
    have : Mono (ι.map s.1.arrow) := isInflation_weakPhiModule_mono K φ _ (hinfW _ s.2)
    ⟨Subobject.mk (ι.map s.1.arrow),
      (isStrictSubobject_mk_iff Ew (ι.map s.1.arrow)).mpr (hinfW _ s.2)⟩
  have hcomp_eq : (fun s : StrictSubobject Ep M ↦
      have : Mono ((baseChangePhiModuleFunctor K φ hφ).map s.1.arrow) :=
        baseChange_isInflation_mono K φ hφ _ (hinfW _ s.2)
      Subobject.mk ((baseChangePhiModuleFunctor K φ hφ).map s.1.arrow)) =
      (fun sw : StrictSubobject Ew (ι.obj M) ↦
        have : Mono ((baseChangePhiFunctor K φ hφ).map sw.1.arrow) :=
          baseChange_isInflation_mono K φ hφ _ sw.2
        Subobject.mk ((baseChangePhiFunctor K φ hφ).map sw.1.arrow)) ∘ liftStrict := by
    funext s; dsimp only [liftStrict, baseChangePhiModuleFunctor, Function.comp_apply]
    have : Mono (ι.map s.1.arrow) := isInflation_weakPhiModule_mono K φ _ (hinfW _ s.2)
    let f_s := (baseChangePhiFunctor K φ hφ).map (ι.map s.1.arrow)
    let g_s := (baseChangePhiFunctor K φ hφ).map (Subobject.mk (ι.map s.1.arrow)).arrow
    have : Mono f_s := baseChange_isInflation_mono K φ hφ _ (hinfW _ s.2)
    have : Mono g_s := baseChange_isInflation_mono K φ hφ _
      ((isStrictSubobject_mk_iff Ew (ι.map s.1.arrow)).mpr (hinfW _ s.2))
    refine Subobject.mk_eq_mk_of_comm f_s g_s ((baseChangePhiFunctor K φ hφ).mapIso
        (Subobject.underlyingIso (ι.map s.1.arrow)).symm) ?_
    dsimp only [f_s, g_s, Iso.symm_hom, Functor.mapIso_hom]
    rw [← Functor.map_comp, Subobject.underlyingIso_arrow]
  rw [hcomp_eq]; refine Function.Bijective.comp hbijW ⟨fun s₁ s₂ h ↦ ?_, fun sw ↦ ?_⟩
  · have : Mono (ι.map s₁.1.arrow) := isInflation_weakPhiModule_mono K φ _ (hinfW _ s₁.2)
    have : Mono (ι.map s₂.1.arrow) := isInflation_weakPhiModule_mono K φ _ (hinfW _ s₂.2)
    let eW := Subobject.isoOfMkEqMk (ι.map s₁.1.arrow) (ι.map s₂.1.arrow) (congrArg Subtype.val h)
    have heW : eW.hom ≫ ι.map s₂.1.arrow = ι.map s₁.1.arrow := by simp [eW]
    exact Subtype.ext (Subobject.eq_of_comm
      (ι.preimageIso eW : (s₁.1 : PhiModule R K φ) ≅ (s₂.1 : PhiModule R K φ))
      (ι.map_injective (by simpa using heW)))
  · obtain ⟨w, hw⟩ := weakPhiModule_conflation_det_rel K φ (StrictSubobject.conflation sw)
    let W₁ := (sw.1 : WeakPhiModule R K φ); let W₃ := StrictSubobject.quotObj sw
    have : Module.Finite R W₁.obj := W₁.property.1; have : Module.Free R W₁.obj := W₁.property.2.1
    have : Module.Finite R (ι.obj M).obj := (ι.obj M).property.1
    have : Module.Free R (ι.obj M).obj := (ι.obj M).property.2.1
    have : Module.Finite R W₃.obj := W₃.property.1; have : Module.Free R W₃.obj := W₃.property.2.1
    let b₁ := Module.finBasis R (sw.1 : WeakPhiModule R K φ).obj
    let b₂ := Module.finBasis R (ι.obj M).obj
    let b₃ := Module.finBasis R (StrictSubobject.quotObj sw).obj
    have huM := (isBijective_phiMap_iff_isUnit_detPhiM φ b₂ (ι.obj M).obj.phiMap).mp M.property
    have hprod : IsUnit (φ w * (detPhiM φ b₁ (sw.1 : WeakPhiModule R K φ).obj.phiMap *
        detPhiM φ b₃ (StrictSubobject.quotObj sw).obj.phiMap)) := hw ▸ huM.mul w.isUnit
    let X₁ : PhiModule R K φ := ⟨(sw.1 : WeakPhiModule R K φ),
      (isBijective_phiMap_iff_isUnit_detPhiM φ b₁ _).mpr
        (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hprod))⟩
    let X₃ : PhiModule R K φ := ⟨StrictSubobject.quotObj sw,
      (isBijective_phiMap_iff_isUnit_detPhiM φ b₃ _).mpr
        (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hprod))⟩
    let i_p : X₁ ⟶ M := ObjectProperty.homMk sw.1.arrow
    let p_p : M ⟶ X₃ := ObjectProperty.homMk (StrictSubobject.quotπ sw)
    have hip0 : i_p ≫ p_p = 0 := ι.map_injective (StrictSubobject.arrow_comp_quotπ sw)
    have hconf_p : Ep.Conflation (ShortComplex.mk i_p p_p hip0) :=
      (TauCeti.ExactStructure.fullSubcategory_conflation_iff
        (isExtensionClosed_isPhiModuleProp K φ) (ShortComplex.mk i_p p_p hip0)).mpr
        (StrictSubobject.conflation sw)
    have hinf_p : Ep.IsInflation i_p :=
      (ConflationClass.isInflation_iff Ep.toConflationClass i_p).mpr ⟨X₃, p_p, hip0, hconf_p⟩
    have : Mono i_p := isInflation_phiModule_mono K φ i_p hinf_p
    refine ⟨⟨Subobject.mk i_p, (isStrictSubobject_mk_iff Ep i_p).mpr hinf_p⟩, ?_⟩
    apply Subtype.ext; dsimp [liftStrict]; have : Mono (ι.map (Subobject.mk i_p).arrow) :=
      isInflation_weakPhiModule_mono K φ _ (hinfW _ ((isStrictSubobject_mk_iff Ep i_p).mpr hinf_p))
    have h1 : (Subobject.underlyingIso i_p).hom ≫ i_p = (Subobject.mk i_p).arrow :=
      Subobject.underlyingIso_hom_comp_eq_mk i_p
    have h2 := congrArg ι.map h1; rw [Functor.map_comp] at h2
    exact Subobject.mk_eq_of_comm (ι.map (Subobject.mk i_p).arrow)
      (ι.mapIso (Subobject.underlyingIso i_p)) h2
/-- Rank function `rk(M') = dim_K M'` on `PhiModuleK K φ_K` `(8.6)`, `(8.8)`. -/
def phiModuleKRank (K : Type*) [Field K] (φ_K : K →+* K) (M' : PhiModuleK K φ_K) : ℕ :=
  Module.finrank K M'.obj
theorem phiModuleKRank_of_iso {K : Type*} [Field K] {φ_K : K →+* K}
    {M₁ M₂ : PhiModuleK K φ_K} (e : M₁ ≅ M₂) : phiModuleKRank K φ_K M₁ = phiModuleKRank K φ_K M₂ :=
  (prePhiIsoToLinearEquiv ((isPhiModuleKProp K φ_K).ι.mapIso e)).finrank_eq
theorem phiModuleKRank_add_of_shortExact {K : Type*} [Field K] {φ_K : K →+* K}
    {S : ShortComplex (PhiModuleK K φ_K)} (hS : S.ShortExact) :
    phiModuleKRank K φ_K S.X₂ = phiModuleKRank K φ_K S.X₁ + phiModuleKRank K φ_K S.X₃ := by
  have hS' : (S.map (isPhiModuleKProp K φ_K).ι).ShortExact :=
    (shortExact_phiModuleK_iff_map_ι S).mp hS
  have : Module.Finite K (S.map (isPhiModuleKProp K φ_K).ι).X₁.carrier := S.X₁.property.1
  have : Module.Finite K (S.map (isPhiModuleKProp K φ_K).ι).X₃.carrier := S.X₃.property.1
  have : Module.Free K (S.map (isPhiModuleKProp K φ_K).ι).X₃.carrier :=
    Module.Free.of_divisionRing K _
  obtain ⟨hf, he, hg⟩ := shortExact_prePhi_linear hS'
  obtain ⟨_, _, _, _, _, _, _, ⟨e⟩⟩ := split_shortExact_of_free hf he hg
  exact e.finrank_eq.trans Module.finrank_prod
theorem phiModuleKRank_eq_zero_iff {K : Type*} [Field K] {φ_K : K →+* K}
    (M' : PhiModuleK K φ_K) : phiModuleKRank K φ_K M' = 0 ↔ IsZero M' := by
  have : FiniteDimensional K M'.obj.carrier := M'.property.1
  rw [phiModuleKRank, Module.finrank_zero_iff]; refine ⟨fun hsub ↦ ?_, fun hz ↦ ⟨fun x y ↦ ?_⟩⟩
  · have : Subsingleton M'.obj.carrier := hsub
    have : Subsingleton (PhiPullback φ_K M'.obj.carrier) := by
      have h0 : ∀ z : PhiPullback φ_K M'.obj.carrier, z = 0 := fun ⟨z⟩ ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul x m => rw [Subsingleton.elim m 0]; exact phiTmul_zero φ_K x
        | add x y ihx ihy => change PhiPullback.mk x + PhiPullback.mk y = 0; rw [ihx, ihy, add_zero]
      exact ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩
    exact ⟨fun Y ↦ ⟨⟨0⟩, fun f ↦ InducedCategory.hom_ext (PrePhiModuleHom.ext (LinearMap.ext
        fun x ↦ by rw [@Subsingleton.elim M'.obj.carrier hsub x 0, map_zero, map_zero]))⟩,
      fun Y ↦ ⟨⟨0⟩, fun f ↦ InducedCategory.hom_ext (PrePhiModuleHom.ext (LinearMap.ext fun x ↦
        @Subsingleton.elim M'.obj.carrier hsub
          (f.hom.toLinearMap x) ((0 : Y ⟶ M').hom.toLinearMap x)))⟩⟩
  · have h0 := congrArg PrePhiModuleHom.toLinearMap
      (congrArg ((isPhiModuleKProp K φ_K).ι.map) (hz.eq_of_src (𝟙 M') 0))
    exact (LinearMap.congr_fun h0 x).trans (LinearMap.congr_fun h0 y).symm
end BaseChangeAndSubobjects
/-! ### Sections 8.9–8.15: Degree Variants, Valuation Rings, Robba Ring, and Witt `F`-Crystals -/
section DegreeVariants
lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → ι →₀ M) (i : ι) : (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp | cons a s ha _ => simp [Finset.sum_insert ha]
lemma detPhiM_iso_rel {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] (φ : R →+* R)
    {M₁ M₂ : WeakPhiModule R K φ} (e : M₁ ≅ M₂) :
    have : Module.Finite R M₁.obj := M₁.property.1; have : Module.Free R M₁.obj := M₁.property.2.1
    have : Module.Finite R M₂.obj := M₂.property.1; have : Module.Free R M₂.obj := M₂.property.2.1
    ∃ u : Rˣ, detPhiM φ (Module.finBasis R M₂.obj) M₂.obj.phiMap * u =
      φ u * detPhiM φ (Module.finBasis R M₁.obj) M₁.obj.phiMap := by
  have : Module.Finite R M₁.obj := M₁.property.1; have : Module.Free R M₁.obj := M₁.property.2.1
  have : Module.Finite R M₂.obj := M₂.property.1; have : Module.Free R M₂.obj := M₂.property.2.1
  let eR : M₁.obj ≃ₗ[R] M₂.obj := prePhiIsoToLinearEquiv ((isWeakPhiModuleProp K φ).ι.mapIso e)
  have hd : Module.finrank R M₁.obj = Module.finrank R M₂.obj := eR.finrank_eq
  let b₁ := Module.finBasis R M₁.obj; let b₂ := Module.finBasis R M₂.obj
  let b₂' := (b₁.map eR).reindex (finCongr hd)
  have hdet_eq : detPhiM φ b₂' M₂.obj.phiMap = detPhiM φ b₁ M₁.obj.phiMap := by
    have hmat : phiMatrix φ b₂' b₂' M₂.obj.phiMap =
        (phiMatrix φ b₁ b₁ M₁.obj.phiMap).submatrix (finCongr hd).symm (finCongr hd).symm := by
      ext i j
      change (LinearMap.toMatrix (phiPullbackBasis φ b₂') b₂' M₂.obj.phiMap) i j =
        ((LinearMap.toMatrix (phiPullbackBasis φ b₁) b₁ M₁.obj.phiMap).submatrix
          (finCongr hd).symm (finCongr hd).symm) i j
      simp only [LinearMap.toMatrix_apply, Matrix.submatrix_apply, b₂',
        Module.Basis.reindex_apply, Module.Basis.map_apply, phiPullbackBasis_apply]
      have hc := PrePhiModuleHom.comm_apply ((isWeakPhiModuleProp K φ).ι.mapIso e).hom 1
        (b₁ ((finCongr hd).symm j))
      change eR (M₁.obj.phiMap (phiTmul φ 1 (b₁ ((finCongr hd).symm j)))) =
        M₂.obj.phiMap (phiTmul φ 1 (eR (b₁ ((finCongr hd).symm j)))) at hc
      have hrepr : ∀ v : M₁.obj, b₂'.repr (eR v) i = b₁.repr v ((finCongr hd).symm i) := fun v ↦ by
        conv_lhs => rw [← b₁.sum_repr v]
        rw [map_sum, map_sum, finsupp_sum_apply, Finset.sum_eq_single ((finCongr hd).symm i)]
        · simp [b₂', Module.Basis.repr_self]
        · intro x _ hx; rw [map_smul, ← show b₂' ((finCongr hd) x) = eR (b₁ x) by simp [b₂'],
            LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
            Finsupp.single_apply, smul_eq_mul]
          split_ifs with h
          · exact absurd ((finCongr hd).eq_symm_apply.mpr h) hx
          · ring
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [← hc, hrepr]
    change (phiMatrix φ b₂' b₂' M₂.obj.phiMap).det = (phiMatrix φ b₁ b₁ M₁.obj.phiMap).det
    rw [hmat, Matrix.det_submatrix_equiv_self (finCongr hd).symm]
  have hunit : IsUnit (b₂'.toMatrix (⇑b₂)).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]; exact ⟨⟨b₂'.toMatrix (⇑b₂), b₂.toMatrix (⇑b₂'),
      b₂'.toMatrix_mul_toMatrix_flip b₂, b₂.toMatrix_mul_toMatrix_flip b₂'⟩, rfl⟩
  refine ⟨hunit.unit, ?_⟩
  have hcb := detPhiM_change_basis φ b₂' b₂ M₂.obj.phiMap; rwa [hdet_eq] at hcb
lemma baseChange_isIso_detPhiM_rel {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) {M N : WeakPhiModule R K φ} (f : M ⟶ N)
    (hf : IsIso ((baseChangePhiFunctor K φ hφ).map f)) :
    have : Module.Finite R M.obj := M.property.1; have : Module.Free R M.obj := M.property.2.1
    have : Module.Finite R N.obj := N.property.1; have : Module.Free R N.obj := N.property.2.1
    ∃ (r : R) (_hr0 : r ≠ 0), r * detPhiM φ (Module.finBasis R M.obj) M.obj.phiMap =
      detPhiM φ (Module.finBasis R N.obj) N.obj.phiMap * φ r ∧ (IsUnit r ↔ IsIso f) := by
  have : Module.Finite R M.obj := M.property.1; have : Module.Free R M.obj := M.property.2.1
  have : Module.Finite R N.obj := N.property.1; have : Module.Free R N.obj := N.property.2.1
  let eK := prePhiIsoToLinearEquiv ((isPhiModuleKProp K _).ι.mapIso
    (asIso ((baseChangePhiFunctor K φ hφ).map f)))
  have hd : Module.finrank R M.obj = Module.finrank R N.obj := by
    rw [← Module.finrank_baseChange (R := K) (S := R),
      ← Module.finrank_baseChange (R := K) (S := R)]; exact eK.finrank_eq
  let bM := Module.finBasis R M.obj; let bN := (Module.finBasis R N.obj).reindex (finCongr hd).symm
  let A := LinearMap.toMatrix bM bN f.hom.toLinearMap
  have hmat : A * phiMatrix φ bM bM M.obj.phiMap = phiMatrix φ bN bN N.obj.phiMap * A.map φ := by
    ext i j; have h1 : (A * phiMatrix φ bM bM M.obj.phiMap) i j =
        bN.repr (f.hom.toLinearMap (M.obj.phiMap (phiTmul φ 1 (bM j)))) i := by
      change (A * LinearMap.toMatrix (phiPullbackBasis φ bM) bM M.obj.phiMap) i j = _
      simp only [A, Matrix.mul_apply, LinearMap.toMatrix_apply, phiPullbackBasis_apply]
      conv_rhs => rw [← bM.sum_repr (M.obj.phiMap (phiTmul φ 1 (bM j))), map_sum, map_sum]
      rw [finsupp_sum_apply]; exact Finset.sum_congr rfl fun x _ ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hcomm := LinearMap.congr_fun f.hom.comm (phiPullbackBasis φ bM j)
    simp only [LinearMap.comp_apply, phiPullbackBasis_apply, phiPullbackMap_tmul] at hcomm
    have hfbj : f.hom.toLinearMap (bM j) = ∑ l, A l j • bN l := by
      rw [← bN.sum_repr (f.hom.toLinearMap (bM j))]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [A, LinearMap.toMatrix_apply]
    rw [h1, hcomm, hfbj]
    have htsum : ∀ (s : Finset (Fin (Module.finrank R M.obj))) (g : _ → N.obj),
        phiTmul φ 1 (∑ l ∈ s, g l) = ∑ l ∈ s, phiTmul φ 1 (g l) := fun s g ↦ by
      induction s using Finset.cons_induction with
      | empty => simp [phiTmul_zero]
      | cons a s ha ih => simp [Finset.sum_insert ha, phiTmul_add, ih]
    change _ = (LinearMap.toMatrix (phiPullbackBasis φ bN) bN N.obj.phiMap * A.map φ) i j
    simp only [Matrix.mul_apply, LinearMap.toMatrix_apply, Matrix.map_apply,
      phiPullbackBasis_apply]
    rw [htsum, map_sum, map_sum, finsupp_sum_apply]; exact Finset.sum_congr rfl fun l _ ↦ by
      rw [phiPullback_tmul_smul, map_smul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul,
        mul_comm]
  have hdet_rel : A.det * detPhiM φ bM M.obj.phiMap = detPhiM φ bN N.obj.phiMap * φ A.det := by
    have h := congrArg Matrix.det hmat; rw [Matrix.det_mul, Matrix.det_mul] at h
    change A.det * detPhiM φ bM M.obj.phiMap =
      detPhiM φ bN N.obj.phiMap * (φ.mapMatrix A).det at h; rwa [← RingHom.map_det] at h
  have hr0 : A.det ≠ 0 := by
    have hbijK : Function.Bijective (LinearMap.baseChange K f.hom.toLinearMap) := eK.bijective
    have hmatK : LinearMap.toMatrix (bM.baseChange K) (bN.baseChange K)
        (LinearMap.baseChange K f.hom.toLinearMap) = A.map (algebraMap R K) := by
      ext i j; simp [A, LinearMap.toMatrix_apply, LinearMap.baseChange_tmul,
        Algebra.algebraMap_eq_smul_one]
    rw [linearMap_bijective_iff_isUnit_toMatrix (bM.baseChange K) (bN.baseChange K), hmatK,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hbijK
    have hdetK : (A.map (algebraMap R K)).det = algebraMap R K A.det :=
      (RingHom.map_det (algebraMap R K) A).symm
    rwa [hdetK, ne_eq, map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K)] at hbijK
  have hdetN_eq : detPhiM φ bN N.obj.phiMap = detPhiM φ (Module.finBasis R N.obj) N.obj.phiMap := by
    have hsub : phiMatrix φ bN bN N.obj.phiMap =
        (phiMatrix φ (Module.finBasis R N.obj) (Module.finBasis R N.obj) N.obj.phiMap).submatrix
          (⇑(finCongr hd)) (⇑(finCongr hd)) := by
      ext i j
      change (LinearMap.toMatrix (phiPullbackBasis φ bN) bN N.obj.phiMap) i j =
        ((LinearMap.toMatrix (phiPullbackBasis φ (Module.finBasis R N.obj))
          (Module.finBasis R N.obj) N.obj.phiMap).submatrix (⇑(finCongr hd)) (⇑(finCongr hd))) i j
      simp [bN, LinearMap.toMatrix_apply, phiPullbackBasis_apply]
    change (phiMatrix φ bN bN N.obj.phiMap).det =
      (phiMatrix φ (Module.finBasis R N.obj) (Module.finBasis R N.obj) N.obj.phiMap).det
    rw [hsub, Matrix.det_submatrix_equiv_self (finCongr hd)]
  refine ⟨A.det, hr0, hdetN_eq ▸ hdet_rel, ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← linearMap_bijective_iff_isUnit_toMatrix bM bN
    f.hom.toLinearMap, ← prePhiModule_isIso_iff_bijective f.hom]
  exact ⟨fun hi ↦ let _ : IsIso ((isWeakPhiModuleProp K φ).ι.map f) := hi
      isIso_of_fully_faithful (isWeakPhiModuleProp K φ).ι f, fun hi ↦ inferInstance⟩
lemma algebraMap_ne_zero_of_ne_zero {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {r : R} (hr : r ≠ 0) : algebraMap R K r ≠ 0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K)
    (mem_nonZeroDivisors_of_ne_zero hr)
/-- Determinant unit `det(φ_M) ∈ Kˣ` of a weak `φ`-module `M` `(8.9)`. -/
def weakPhiDetUnit {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (M : WeakPhiModule R K φ) : Kˣ :=
  have : Module.Finite R M.obj := M.property.1; have : Module.Free R M.obj := M.property.2.1
  let b := Module.finBasis R M.obj
  Units.mk0 (algebraMap R K (detPhiM φ b M.obj.phiMap)) (algebraMap_ne_zero_of_ne_zero
      ((isIsogeny_iff_detPhiM_ne_zero K φ b M.obj.phiMap).mp M.property.2.2))
lemma unitsMk0_eq_mul_phiDivSelfUnit {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    (hφ : Function.Injective φ) {a b r : R} (ha : algebraMap R K a ≠ 0) (hb : algebraMap R K b ≠ 0)
    (hr : r ≠ 0) (hrel : r * a = b * φ r) : Units.mk0 (algebraMap R K a) ha =
      Units.mk0 (algebraMap R K b) hb * phiDivSelfUnit K φ hφ hr := by
  ext; simp only [Units.val_mul, Units.val_mk0, coe_phiDivSelfUnit]
  rw [mul_div_assoc', eq_div_iff (algebraMap_ne_zero_of_ne_zero hr), ← map_mul, ← map_mul,
    mul_comm, hrel]
lemma weakPhiDetUnit_eq_phiDivSelfUnit_mul {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* R) (hφ : Function.Injective φ) (M N : WeakPhiModule R K φ) {u : Rˣ}
    (hu : have : Module.Finite R M.obj := M.property.1
      have : Module.Free R M.obj := M.property.2.1
      have : Module.Finite R N.obj := N.property.1; have : Module.Free R N.obj := N.property.2.1
      detPhiM φ (Module.finBasis R M.obj) M.obj.phiMap * u =
        φ u * detPhiM φ (Module.finBasis R N.obj) N.obj.phiMap) :
    weakPhiDetUnit K φ M = phiDivSelfUnit K φ hφ u.ne_zero * weakPhiDetUnit K φ N := by
  ext; simp only [weakPhiDetUnit, Units.val_mk0, Units.val_mul, coe_phiDivSelfUnit]
  rw [div_mul_eq_mul_div, eq_div_iff (algebraMap_ne_zero_of_ne_zero u.ne_zero),
    ← map_mul, ← map_mul, hu]
/-- Harder–Narasimhan category data for `WeakPhiModule R K φ` under `(8.9)`. -/
def hnCategoryDataWeakPhiModule {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* R) (hφ : Function.Injective φ)
    {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
    (ord : Kˣ →* Multiplicative V)
    (hord_nonneg : ∀ (r : R) (hr : r ≠ 0), 1 ≤ ord (phiDivSelfUnit K φ hφ hr))
    (hord_eq_zero : ∀ (r : R) (hr : r ≠ 0), ord (phiDivSelfUnit K φ hφ hr) = 1 ↔ IsUnit r) :
    HNCategoryData (exactStructureWeakPhiModule K φ)
      (PhiModuleK K (extendFractionRingHom K φ hφ)) (baseChangePhiFunctor K φ hφ) V where
  exact_F := baseChangePhiFunctor_isConflationExact K φ hφ
  strictSubobjectBijective := strictSubobjectBijective_weakPhiModule K φ hφ
  rk := phiModuleKRank K _; rk_of_iso := phiModuleKRank_of_iso
  rk_add_of_shortExact := phiModuleKRank_add_of_shortExact
  rk_eq_zero_iff := phiModuleKRank_eq_zero_iff; deg M := -(ord (weakPhiDetUnit K φ M)).toAdd
  deg_of_iso {M₁ M₂} e := by
    obtain ⟨u, hu⟩ := detPhiM_iso_rel K φ e
    rw [weakPhiDetUnit_eq_phiDivSelfUnit_mul K φ hφ M₂ M₁ hu, map_mul,
      (hord_eq_zero _ u.ne_zero).mpr u.isUnit, one_mul]
  deg_add_of_conflation {S} hS := by
    obtain ⟨u, hu⟩ := weakPhiModule_conflation_det_rel K φ hS
    have hdiv : weakPhiDetUnit K φ S.X₂ =
        phiDivSelfUnit K φ hφ u.ne_zero * (weakPhiDetUnit K φ S.X₁ * weakPhiDetUnit K φ S.X₃) := by
      ext; simp only [weakPhiDetUnit, Units.val_mk0, Units.val_mul, coe_phiDivSelfUnit]
      rw [div_mul_eq_mul_div, eq_div_iff (algebraMap_ne_zero_of_ne_zero u.ne_zero),
        ← map_mul, ← map_mul, ← map_mul, hu]
    simp only [hdiv, map_mul, (hord_eq_zero _ u.ne_zero).mpr u.isUnit, one_mul, toAdd_mul, neg_add]
  deg_le_of_isIso_map {M N} f hf := by
    obtain ⟨r, hr0, hrel, _⟩ := baseChange_isIso_detPhiM_rel K φ hφ f hf
    have hdiv : weakPhiDetUnit K φ M = weakPhiDetUnit K φ N * phiDivSelfUnit K φ hφ hr0 :=
      unitsMk0_eq_mul_phiDivSelfUnit K φ hφ (weakPhiDetUnit K φ M).ne_zero
        (weakPhiDetUnit K φ N).ne_zero hr0 hrel
    rw [hdiv, map_mul, toAdd_mul]; exact neg_le_neg (le_add_of_nonneg_right (hord_nonneg r hr0))
  deg_eq_iff_isIso_of_isIso_map {M N} f hf := by
    obtain ⟨r, hr0, hrel, hiso⟩ := baseChange_isIso_detPhiM_rel K φ hφ f hf
    have hdiv : weakPhiDetUnit K φ M = weakPhiDetUnit K φ N * phiDivSelfUnit K φ hφ hr0 :=
      unitsMk0_eq_mul_phiDivSelfUnit K φ hφ (weakPhiDetUnit K φ M).ne_zero
        (weakPhiDetUnit K φ N).ne_zero hr0 hrel
    have h1 : (ord (phiDivSelfUnit K φ hφ hr0)).toAdd = 0 ↔ IsUnit r := by
      rw [← hord_eq_zero r hr0]; exact ⟨fun h ↦ Multiplicative.toAdd.injective h, congrArg _⟩
    rw [hdiv, map_mul, toAdd_mul, neg_inj, add_eq_left, h1, hiso]
/-- Value group `V = Kˣ / Rˣ` of a valuation ring `R` written additively `(8.11)`. -/
def ValuationOrderGroup (R : Type u) (K : Type v) [CommRing R] [Field K] [Algebra R K] : Type v :=
  Additive (Kˣ ⧸ (Units.map (algebraMap R K).toMonoidHom).range)
instance {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K] :
    AddCommGroup (ValuationOrderGroup R K) :=
  inferInstanceAs (AddCommGroup (Additive _))
@[elab_as_elim]
private lemma valuationOrderGroup_ind {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]
    {motive : ValuationOrderGroup R K → Prop}
    (h : ∀ x : Kˣ, motive (Additive.ofMul (QuotientGroup.mk x))) (a) : motive a := by
  induction a using Additive.rec with | ofMul a =>
  induction a using Quotient.inductionOn' with | h x => exact h x
instance {R : Type u} {K : Type v} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] : LinearOrder (ValuationOrderGroup R K) where
  le a b := Quotient.liftOn₂ a.toMul b.toMul
    (fun x y : Kˣ ↦ ((y / x : Kˣ) : K) ∈ (algebraMap R K).range) (fun x₁ y₁ x₂ y₂ hx hy ↦ by
      obtain ⟨u, hu⟩ := QuotientGroup.leftRel_apply.mp hx
      obtain ⟨v, hv⟩ := QuotientGroup.leftRel_apply.mp hy
      have hrel : ((y₂ / x₂ : Kˣ) : K) = ((y₁ / x₁ : Kˣ) : K) * algebraMap R K (v.1 * u⁻¹.1) := by
        rw [eq_mul_of_inv_mul_eq hu.symm, eq_mul_of_inv_mul_eq hv.symm]
        simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      exact propext ⟨fun ⟨r, hr⟩ ↦ ⟨r * (v.1 * u⁻¹.1), by rw [map_mul, hr, hrel]⟩,
        fun ⟨s, hs⟩ ↦ ⟨s * (u.1 * v⁻¹.1), by
          rw [map_mul, hs, hrel, mul_assoc, ← map_mul, ← mul_assoc (v.1 * u⁻¹.1),
            mul_assoc v.1, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
            ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, mul_one]⟩⟩)
  le_refl a := by
    induction a using valuationOrderGroup_ind with | h _ => exact ⟨1, by simp⟩
  le_trans a b c hab hbc := by
    induction a using valuationOrderGroup_ind with | h x =>
    induction b using valuationOrderGroup_ind with | h y =>
    induction c using valuationOrderGroup_ind with | h z =>
    obtain ⟨r, hr⟩ := hab; obtain ⟨s, hs⟩ := hbc; refine ⟨s * r, ?_⟩
    rw [map_mul, hs, hr]; push_cast; exact div_mul_div_cancel₀ (Units.ne_zero y)
  le_antisymm a b hab hba := by
    induction a using valuationOrderGroup_ind with | h x =>
    induction b using valuationOrderGroup_ind with | h y =>
    obtain ⟨r, hr⟩ := hab; obtain ⟨s, hs⟩ := hba
    have hrs : r * s = 1 := IsFractionRing.injective R K (by
      rw [map_mul, hr, hs, map_one]; push_cast
      exact (div_mul_div_cancel₀ (Units.ne_zero x)).trans (div_self (Units.ne_zero y)))
    apply congrArg Additive.ofMul; rw [QuotientGroup.eq]
    exact ⟨⟨r, s, hrs, mul_comm r s ▸ hrs⟩, by ext; simp [hr, div_eq_mul_inv, mul_comm]⟩
  le_total a b := by
    induction a using valuationOrderGroup_ind with | h x =>
    induction b using valuationOrderGroup_ind with | h y =>
    rcases ValuationRing.isInteger_or_isInteger (R := R) (K := K) ((y / x : Kˣ) : K) with
      ⟨r, hr⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨r, hr⟩
    · exact Or.inr ⟨s, by rw [hs]; push_cast; rw [inv_div]⟩
  toDecidableLE := Classical.decRel _
instance {R : Type u} {K : Type v} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    IsOrderedAddMonoid (ValuationOrderGroup R K) where
  add_le_add_left a b hab c := by
    induction a using valuationOrderGroup_ind with | h x =>
    induction b using valuationOrderGroup_ind with | h y =>
    induction c using valuationOrderGroup_ind with | h z =>
    obtain ⟨r, hr⟩ := hab; exact ⟨r, by rw [hr]; simp [div_eq_mul_inv, mul_assoc]⟩
/-- Canonical valuation homomorphism `Kˣ →* Multiplicative (ValuationOrderGroup R K)` `(8.11)`. -/
def valuationOrderHom (R : Type u) (K : Type v) [CommRing R] [Field K] [Algebra R K] :
    Kˣ →* Multiplicative (ValuationOrderGroup R K) where
  toFun x := Multiplicative.ofAdd (Additive.ofMul (QuotientGroup.mk x))
  map_one' := rfl; map_mul' _ _ := rfl
/-- Harder–Narasimhan category data for weak `φ`-modules over a valuation ring `(8.11)`. -/
def hnCategoryDataValuationRing {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* R) (hφ : Function.Injective φ) (hφ_div : ∀ (r : R), r ≠ 0 → ∃ c : R, φ r = r * c)
    (hφ_unit : ∀ (r : R), r ≠ 0 → (∃ u : Rˣ, φ r = r * u.1) → IsUnit r) :
    HNCategoryData (exactStructureWeakPhiModule K φ) (PhiModuleK K (extendFractionRingHom K φ hφ))
      (baseChangePhiFunctor K φ hφ) (ValuationOrderGroup R K) :=
  hnCategoryDataWeakPhiModule K φ hφ (valuationOrderHom R K) (fun r hr ↦ by
      obtain ⟨c, hc⟩ := hφ_div r hr
      change ((phiDivSelfUnit K φ hφ hr / 1 : Kˣ) : K) ∈ (algebraMap R K).range; refine ⟨c, ?_⟩
      rw [div_one, coe_phiDivSelfUnit, eq_div_iff (algebraMap_ne_zero_of_ne_zero hr),
        ← map_mul, mul_comm, hc])
    (fun r hr ↦ by
      change (QuotientGroup.mk (phiDivSelfUnit K φ hφ hr) :
        Kˣ ⧸ (Units.map (algebraMap R K).toMonoidHom).range) = 1 ↔ IsUnit r
      rw [QuotientGroup.eq_one_iff]
      refine ⟨fun ⟨u, hu⟩ ↦ hφ_unit r hr ⟨u, IsFractionRing.injective R K (by
          have hval : algebraMap R K u.1 = algebraMap R K (φ r) / algebraMap R K r :=
            (congrArg Units.val hu).trans (coe_phiDivSelfUnit K φ hφ hr)
          rw [map_mul, mul_comm, hval, div_mul_cancel₀ _ (algebraMap_ne_zero_of_ne_zero hr)])⟩,
        fun hu ↦ ⟨(hu.map φ).unit * hu.unit⁻¹, by
          ext; change algebraMap R K ((hu.map φ).unit * hu.unit⁻¹).1 =
            (phiDivSelfUnit K φ hφ hr : K)
          rw [coe_phiDivSelfUnit, eq_div_iff (algebraMap_ne_zero_of_ne_zero hr), ← map_mul]
          congr 1; calc
            (hu.map φ).unit.1 * hu.unit⁻¹.1 * r = (φ r * hu.unit⁻¹.1) * hu.unit.1 := by
              rw [IsUnit.unit_spec (hu.map φ), IsUnit.unit_spec hu]
            _ = φ r := by rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]⟩⟩)
/-- Frobenius-twisted power-series endomorphism `∑ a_n X^n ↦ ∑ σ(a_n) X^{qn}` on `k⟦X⟧` `(8.11)`. -/
def powerSeriesFrobPhi (k : Type u) [Field k] (σ : k ≃+* k) (q : ℕ) (hq : 2 ≤ q) :
    PowerSeries k →+* PowerSeries k :=
  ((PowerSeries.expand q (by omega) : PowerSeries k →ₐ[k] PowerSeries k).toRingHom).comp
    (PowerSeries.map σ.toRingHom)
theorem powerSeriesFrobPhi_injective (k : Type u) [Field k] (σ : k ≃+* k) (q : ℕ) (hq : 2 ≤ q) :
    Function.Injective (powerSeriesFrobPhi k σ q hq) :=
  (PowerSeries.expand_injective q (by omega)).comp
    (PowerSeries.map_injective σ.toRingHom σ.injective)
lemma powerSeries_isUnit_iff_order_eq_zero {k : Type*} [Field k] (f : PowerSeries k) :
    IsUnit f ↔ f.order = 0 := by
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    ← PowerSeries.coeff_zero_eq_constantCoeff]
  refine ⟨fun h0 ↦ le_antisymm (by simpa using PowerSeries.order_le 0 h0)
    (bot_le : (0 : ℕ∞) ≤ f.order), fun hord ↦ ?_⟩
  have hf0 : f ≠ 0 := PowerSeries.order_eq_top.not.mp (by simp [hord])
  simpa [hord] using PowerSeries.coeff_order hf0
/-- Harder–Narasimhan category data for weak `φ`-modules over `k⟦X⟧` `(8.11)`. -/
def hnCategoryDataPowerSeries (k : Type u) [Field k] (σ : k ≃+* k) (q : ℕ) (hq : 2 ≤ q) :
    HNCategoryData (exactStructureWeakPhiModule (FractionRing (PowerSeries k))
        (powerSeriesFrobPhi k σ q hq))
      (PhiModuleK (FractionRing (PowerSeries k))
        (extendFractionRingHom (FractionRing (PowerSeries k))
          (powerSeriesFrobPhi k σ q hq) (powerSeriesFrobPhi_injective k σ q hq)))
      (baseChangePhiFunctor (FractionRing (PowerSeries k))
        (powerSeriesFrobPhi k σ q hq) (powerSeriesFrobPhi_injective k σ q hq))
      (ValuationOrderGroup (PowerSeries k) (FractionRing (PowerSeries k))) :=
  let R := PowerSeries k; let K := FractionRing R; let φ := powerSeriesFrobPhi k σ q hq
  have hord_fn : ∀ r : R, (φ r).order = q * r.order := fun r ↦ by
    change ((PowerSeries.expand q (by omega)) (PowerSeries.map σ.toRingHom r)).order = q * r.order
    rw [PowerSeries.order_expand, PowerSeries.order_map_of_injective σ.injective r, nsmul_eq_mul]
  hnCategoryDataValuationRing K φ (powerSeriesFrobPhi_injective k σ q hq) (fun r hr ↦ by
      rcases ValuationRing.isInteger_or_isInteger (R := R)
        (algebraMap R K (φ r) / algebraMap R K r) with ⟨c, hc⟩ | ⟨s, hs⟩
      · refine ⟨c, IsFractionRing.injective R K ?_⟩
        rw [map_mul, mul_comm, eq_comm, ← eq_div_iff (algebraMap_ne_zero_of_ne_zero hr)]; exact hc
      · have hsr : r = φ r * s := IsFractionRing.injective R K (by
          rw [map_mul, mul_comm, eq_comm, ← eq_div_iff (algebraMap_ne_zero_of_ne_zero
            (map_ne_zero_of_mem_nonZeroDivisors _ (powerSeriesFrobPhi_injective k σ q hq)
              (mem_nonZeroDivisors_of_ne_zero hr)))]
          rw [hs, inv_div])
        have hord_sr : r.order = (φ r).order + s.order := by
          conv_lhs => rw [hsr]; exact PowerSeries.order_mul _ _
        have hs0 : s.order = 0 := by
          obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr hr)
          rw [← hn, hord_fn r, ← hn] at hord_sr; rcases eq_or_ne s.order ⊤ with hstop | hsntop
          · simp [hstop] at hord_sr
          · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hsntop; rw [← hm] at hord_sr
            have hnm : n = q * n + m := by
              rw [← Nat.cast_mul, ← Nat.cast_add, Nat.cast_inj] at hord_sr; exact hord_sr
            have hm0 : m = 0 := by nlinarith
            rw [← hm, hm0]; rfl
        have hu := (powerSeries_isUnit_iff_order_eq_zero s).mpr hs0; refine ⟨hu.unit⁻¹.1, ?_⟩
        calc φ r = (φ r * s) * hu.unit⁻¹.1 := by
              rw [mul_assoc, show s * hu.unit⁻¹.1 = 1 from by
                change hu.unit.1 * hu.unit⁻¹.1 = 1; rw [← Units.val_mul, mul_inv_cancel,
                  Units.val_one], mul_one]
          _ = r * hu.unit⁻¹.1 := by rw [← hsr])
    (fun r hr ⟨u, hu⟩ ↦ by
      have hord_u : (φ r).order = r.order := by
        rw [hu, PowerSeries.order_mul, (powerSeries_isUnit_iff_order_eq_zero u.1).mp u.isUnit,
          add_zero]
      rw [hord_fn r] at hord_u
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr hr)
      rw [← hn] at hord_u
      have hqn : q * n = n := by rw [← Nat.cast_mul, Nat.cast_inj] at hord_u; exact hord_u
      have hn0 : n = 0 := by nlinarith
      exact (powerSeries_isUnit_iff_order_eq_zero r).mpr (by rw [← hn, hn0]; rfl))
/-- Non-degenerate rank-`2` weak `φ`-module over `k⟦X⟧` with `det(φ_M) = X` `(8.11)`. -/
def powerSeriesRankTwoWitness (k : Type u) [Field k] (σ : k ≃+* k) (q : ℕ) (hq : 2 ≤ q) :
    WeakPhiModule (PowerSeries k) (FractionRing (PowerSeries k)) (powerSeriesFrobPhi k σ q hq) :=
  let φ := powerSeriesFrobPhi k σ q hq
  let g : (Fin 2 → PowerSeries k) →ₛₗ[φ] (Fin 2 → PowerSeries k) :=
    { toFun := fun v i ↦ if i = 0 then φ (v 0) else PowerSeries.X * φ (v 1)
      map_add' := fun _ _ ↦ by
        ext i; dsimp only [Pi.add_apply]; split_ifs <;> simp [map_add, mul_add]
      map_smul' := fun _ _ ↦ by
        ext i; dsimp only [Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp [map_mul, mul_left_comm] }
  { obj := { carrier := Fin 2 → PowerSeries k, phiMap := phiSemilinearLift φ g }
    property := by
      let b := Pi.basisFun (PowerSeries k) (Fin 2)
      have hlift : ∀ v, phiSemilinearLift φ g (phiTmul φ 1 v) = g v :=
        fun v ↦ DFunLike.congr_fun ((phiPullbackLinearEquivSemilinear φ _ _).apply_symm_apply g) v
      have hdet : detPhiM φ b (phiSemilinearLift φ g) = PowerSeries.X := by
        change (LinearMap.toMatrix (phiPullbackBasis φ b) b (phiSemilinearLift φ g)).det =
          PowerSeries.X
        rw [Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply, phiPullbackBasis_apply, b, hlift, g]
      refine ⟨inferInstance, inferInstance, ?_⟩
      rw [isIsogeny_iff_detPhiM_ne_zero _ _ b, hdet]; exact PowerSeries.X_ne_zero }
lemma phiModule_unit_quot_eq {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    {u a b : Rˣ} {w : R} (hw : w ≠ 0) (hrel : a.1 * w = φ w * b.1) (hu : u = a * b⁻¹) :
    algebraMap R K u.1 = algebraMap R K (φ w) / algebraMap R K w := by
  rw [eq_div_iff (algebraMap_ne_zero_of_ne_zero hw), ← map_mul, hu]; congr 1
  calc (a * b⁻¹).1 * w = (a.1 * w) * b⁻¹.1 := by rw [Units.val_mul]; ring
    _ = (φ w * b.1) * b⁻¹.1 := by rw [hrel]
    _ = φ w := by rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
/-- Unit determinant of a `φ`-module `M` over `R` `(8.12)`. -/
def phiModuleUnit {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] (φ : R →+* R)
    (M : PhiModule R K φ) : Rˣ :=
  let _ : Module.Finite R M.obj.obj := M.obj.property.1
  let _ : Module.Free R M.obj.obj := M.obj.property.2.1
  ((isBijective_phiMap_iff_isUnit_detPhiM φ (Module.finBasis R M.obj.obj) M.obj.obj.phiMap).mp
    M.property).unit
lemma phiModule_isIso_unit_quot_eq {R : Type u} [CommRing R] [IsDomain R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* R) (hφ : Function.Injective φ) {M N : PhiModule R K φ} (f : M ⟶ N)
    (hf : IsIso ((baseChangePhiModuleFunctor K φ hφ).map f)) :
    ∃ (r : R) (_hr0 : r ≠ 0), algebraMap R K (phiModuleUnit K φ M * (phiModuleUnit K φ N)⁻¹).1 =
        algebraMap R K (φ r) / algebraMap R K r ∧ (IsUnit r ↔ IsIso f) := by
  have : Module.Finite R M.obj.obj := M.obj.property.1
  have : Module.Free R M.obj.obj := M.obj.property.2.1
  have : Module.Finite R N.obj.obj := N.obj.property.1
  have : Module.Free R N.obj.obj := N.obj.property.2.1
  let ι := (isPhiModuleProp K φ).ι
  obtain ⟨r, hr0, hrel, hiso⟩ := baseChange_isIso_detPhiM_rel K φ hφ (ι.map f) hf
  change r * detPhiM φ (Module.finBasis R M.obj.obj.carrier) M.obj.obj.phiMap =
    detPhiM φ (Module.finBasis R N.obj.obj.carrier) N.obj.obj.phiMap * φ r at hrel
  refine ⟨r, hr0, ?_, hiso.trans
    ⟨fun hi ↦ let _ : IsIso (ι.map f) := hi; isIso_of_fully_faithful ι f, fun hi ↦ inferInstance⟩⟩
  have huM : (phiModuleUnit K φ M : R) = detPhiM φ _ M.obj.obj.phiMap := IsUnit.unit_spec _
  have huN : (phiModuleUnit K φ N : R) = detPhiM φ _ N.obj.obj.phiMap := IsUnit.unit_spec _
  exact phiModule_unit_quot_eq K φ hr0 (by rw [huM, huN, mul_comm _ r, hrel, mul_comm]) rfl
/-- Harder–Narasimhan category data for `PhiModule R K φ` under `(8.12)`. -/
def hnCategoryDataPhiModule {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    (K : Type (max u v)) [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* R) (hφ : Function.Injective φ)
    {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
    (ord : Rˣ →* Multiplicative V) (hord_nonneg : ∀ (r : R) (_hr : r ≠ 0) (u : Rˣ),
      algebraMap R K u.1 = algebraMap R K (φ r) / algebraMap R K r → 1 ≤ ord u)
    (hord_eq_zero : ∀ (r : R) (_hr : r ≠ 0) (u : Rˣ),
      algebraMap R K u.1 = algebraMap R K (φ r) / algebraMap R K r → (ord u = 1 ↔ IsUnit r)) :
    HNCategoryData (exactStructurePhiModule K φ)
      (PhiModuleK K (extendFractionRingHom K φ hφ)) (baseChangePhiModuleFunctor K φ hφ) V where
  exact_F := baseChangePhiModuleFunctor_isConflationExact K φ hφ
  strictSubobjectBijective := strictSubobjectBijective_phiModule K φ hφ
  rk := phiModuleKRank K _; rk_of_iso := phiModuleKRank_of_iso
  rk_add_of_shortExact := phiModuleKRank_add_of_shortExact
  rk_eq_zero_iff := phiModuleKRank_eq_zero_iff
  deg M := -(ord (phiModuleUnit K φ M)).toAdd
  deg_of_iso {M₁ M₂} e := by
    obtain ⟨w, hw⟩ := detPhiM_iso_rel K φ ((isPhiModuleProp K φ).ι.mapIso e)
    have hord_w := (hord_eq_zero w.1 w.ne_zero _ (phiModule_unit_quot_eq K φ
      (a := phiModuleUnit K φ M₂) (b := phiModuleUnit K φ M₁) w.ne_zero hw rfl)).mpr w.isUnit
    rw [map_mul, map_inv, mul_inv_eq_one] at hord_w
    exact congrArg Neg.neg (congrArg Multiplicative.toAdd hord_w.symm)
  deg_add_of_conflation {S} hS := by
    obtain ⟨w, hw⟩ := weakPhiModule_conflation_det_rel K φ
      ((TauCeti.ExactStructure.isConflationExact_ι
        (isExtensionClosed_isPhiModuleProp K φ)).map_conflation hS)
    have hord_w := (hord_eq_zero w.1 w.ne_zero _ (phiModule_unit_quot_eq K φ
      (a := phiModuleUnit K φ S.X₂) (b := phiModuleUnit K φ S.X₁ * phiModuleUnit K φ S.X₃)
      w.ne_zero hw rfl)).mpr w.isUnit
    rw [map_mul, map_inv, mul_inv_eq_one] at hord_w; rw [hord_w, map_mul, toAdd_mul, neg_add]
  deg_le_of_isIso_map {M N} f hf := by
    obtain ⟨r, hr0, hu_rel, _⟩ := phiModule_isIso_unit_quot_eq K φ hφ f hf
    have hmul : ord (phiModuleUnit K φ M) =
        ord (phiModuleUnit K φ N) * ord (phiModuleUnit K φ M * (phiModuleUnit K φ N)⁻¹) := by
      rw [← map_mul, mul_left_comm, mul_inv_cancel, mul_one]
    rw [hmul, toAdd_mul]; exact neg_le_neg (le_add_of_nonneg_right (hord_nonneg r hr0 _ hu_rel))
  deg_eq_iff_isIso_of_isIso_map {M N} f hf := by
    obtain ⟨r, hr0, hu_rel, hiso⟩ := phiModule_isIso_unit_quot_eq K φ hφ f hf
    have h1 : (ord (phiModuleUnit K φ M * (phiModuleUnit K φ N)⁻¹)).toAdd = 0 ↔ IsUnit r := by
      rw [← hord_eq_zero r hr0 _ hu_rel]
      exact ⟨fun h ↦ Multiplicative.toAdd.injective h, congrArg _⟩
    have hmul : ord (phiModuleUnit K φ M) =
        ord (phiModuleUnit K φ N) * ord (phiModuleUnit K φ M * (phiModuleUnit K φ N)⁻¹) := by
      rw [← map_mul, mul_left_comm, mul_inv_cancel, mul_one]
    rw [hmul, toAdd_mul, neg_inj, add_eq_left, h1, hiso]
/-- Abstract bounded-unit pair `(R, E, φ, ord)` packaging the `(8.12)` hypotheses and the
bounded-subfield unit bijection `Eˣ ≃* Rˣ` cited from Kedlaya `[K]` in Example `(8.14)`
(does not construct the analytic Robba ring `R ⊂ ℚ_p⟦X, X⁻¹⟧` with `φ(X) = (1+X)^p - 1`). -/
structure RobbaBoundedPair (R : Type u) (K : Type (max u v)) (E : Type u) (V : Type*)
    [CommRing R] [IsDomain R] [IsBezout R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] where
  /-- Frobenius endomorphism `φ : R →+* R`. -/ φ : R →+* R
  /-- Injectivity of `φ`. -/ hφ : Function.Injective φ
  /-- Inclusion of the bounded subfield `E ↪ R`. -/ ι : E →+* R
  /-- Bijection `Eˣ ≃* Rˣ` (`Eˣ ⊆ Rˣ` is a bijection). -/ unitsEquiv : Eˣ ≃* Rˣ
  /-- Compatibility of `unitsEquiv` with `ι`. -/
  unitsEquiv_apply : ∀ e : Eˣ, (unitsEquiv e : R) = ι e
  /-- Valuation homomorphism `ord : Eˣ →* Multiplicative V`. -/ ord : Eˣ →* Multiplicative V
  /-- Nonnegativity of `ord(φ(r)/r)` whenever `φ(r)/r ∈ Rˣ` `(8.12)`. -/
  ord_nonneg : ∀ (r : R) (_hr : r ≠ 0) (u : Rˣ),
    algebraMap R K u.1 = algebraMap R K (φ r) / algebraMap R K r → 1 ≤ ord (unitsEquiv.symm u)
  /-- Zero-valuation criterion `ord(φ(r)/r) = 0 ↔ r ∈ Rˣ` `(8.12)`. -/
  ord_eq_zero : ∀ (r : R) (_hr : r ≠ 0) (u : Rˣ),
    algebraMap R K u.1 = algebraMap R K (φ r) / algebraMap R K r →
      (ord (unitsEquiv.symm u) = 1 ↔ IsUnit r)

/-- Harder–Narasimhan category data induced by a `RobbaBoundedPair` via `(8.12)` (algebraic
reduction for `(8.14)`). -/
def hnCategoryDataRobbaBounded {R : Type u} {K : Type (max u v)} {E : Type u} {V : Type*}
    [CommRing R] [IsDomain R] [IsBezout R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
    (P : RobbaBoundedPair R K E V) : HNCategoryData (exactStructurePhiModule K P.φ)
      (PhiModuleK K (extendFractionRingHom K P.φ P.hφ))
      (baseChangePhiModuleFunctor K P.φ P.hφ) V :=
  hnCategoryDataPhiModule K P.φ P.hφ (P.ord.comp P.unitsEquiv.symm.toMonoidHom)
    P.ord_nonneg P.ord_eq_zero

/-- Frobenius endomorphism `X ↦ X^p` on `ℚ_[p]⟦X⟧` (for the concrete `(8.12)` witness below). -/
abbrev padicExpandPhi (p : ℕ) [Fact (Nat.Prime p)] : PowerSeries ℚ_[p] →+* PowerSeries ℚ_[p] :=
  (PowerSeries.expand p (Fact.out : Nat.Prime p).ne_zero).toRingHom
lemma padicPowerSeries_expand_unit_spec (p : ℕ) [Fact (Nat.Prime p)]
    (r : PowerSeries ℚ_[p]) (hr : r ≠ 0) (u : (PowerSeries ℚ_[p])ˣ)
    (hu : algebraMap (PowerSeries ℚ_[p]) (FractionRing (PowerSeries ℚ_[p])) u.1 =
      algebraMap (PowerSeries ℚ_[p]) (FractionRing (PowerSeries ℚ_[p])) (padicExpandPhi p r) /
        algebraMap (PowerSeries ℚ_[p]) (FractionRing (PowerSeries ℚ_[p])) r) :
    IsUnit r ∧ PowerSeries.constantCoeff u.1 = 1 := by
  let R := PowerSeries ℚ_[p]; let K := FractionRing R
  have hru : padicExpandPhi p r = r * u.1 := IsFractionRing.injective R K (by
    rw [map_mul, mul_comm, eq_comm, ← eq_div_iff (algebraMap_ne_zero_of_ne_zero hr)]; exact hu)
  have hord := congrArg PowerSeries.order hru
  change ((PowerSeries.expand p _) r).order = (r * u.1).order at hord
  rw [PowerSeries.order_expand, PowerSeries.order_mul,
    (powerSeries_isUnit_iff_order_eq_zero u.1).mp u.isUnit, add_zero, nsmul_eq_mul] at hord
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr hr)
  rw [← hn] at hord
  have hpn : p * n = n := by rw [← Nat.cast_mul, Nat.cast_inj] at hord; exact hord
  have hn0 : n = 0 := by nlinarith
  have hur : IsUnit r := (powerSeries_isUnit_iff_order_eq_zero r).mpr (by rw [← hn, hn0]; rfl)
  have hrc : PowerSeries.constantCoeff r ≠ 0 :=
    isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp hur)
  have hc := congrArg PowerSeries.constantCoeff hru
  change PowerSeries.constantCoeff ((PowerSeries.expand p _) r) =
    PowerSeries.constantCoeff (r * u.1) at hc
  rw [PowerSeries.constantCoeff_expand, map_mul] at hc
  exact ⟨hur, mul_left_cancel₀ hrc (hc.symm.trans (mul_one _).symm)⟩

/-- Concrete instantiation of Second Variant `(8.12)` on `ℚ_[p]⟦X⟧` with `φ(X) = X^p` and the
constant-term `p`-adic valuation (distinct from Kedlaya's analytic Robba ring in `(8.14)`). -/
def padicPowerSeriesHNData (p : ℕ) [Fact (Nat.Prime p)] :
    HNCategoryData (exactStructurePhiModule (FractionRing (PowerSeries ℚ_[p])) (padicExpandPhi p))
      (PhiModuleK (FractionRing (PowerSeries ℚ_[p]))
        (extendFractionRingHom (FractionRing (PowerSeries ℚ_[p])) (padicExpandPhi p)
          (PowerSeries.expand_injective p (Fact.out : Nat.Prime p).ne_zero)))
      (baseChangePhiModuleFunctor (FractionRing (PowerSeries ℚ_[p])) (padicExpandPhi p)
        (PowerSeries.expand_injective p (Fact.out : Nat.Prime p).ne_zero)) ℤ :=
  hnCategoryDataPhiModule (FractionRing (PowerSeries ℚ_[p])) (padicExpandPhi p)
    (PowerSeries.expand_injective p (Fact.out : Nat.Prime p).ne_zero)
    { toFun := fun u ↦ Multiplicative.ofAdd (Padic.valuation (PowerSeries.constantCoeff u.1))
      map_one' := by simp
      map_mul' := fun u v ↦ by
        simp only [Units.val_mul, map_mul]
        exact congrArg Multiplicative.ofAdd (Padic.valuation_mul
          (isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit))
          (isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp v.isUnit))) }
    (fun r hr u hu ↦ by simp [(padicPowerSeries_expand_unit_spec p r hr u hu).2])
    (fun r hr u hu ↦ by
      obtain ⟨hur, huc⟩ := padicPowerSeries_expand_unit_spec p r hr u hu; simp [huc, hur])
lemma wittFrobenius_phiMap_bijective (p : ℕ) [Fact (Nat.Prime p)] (k : Type u) [Field k] :
    Function.Bijective
      (phiSemilinearLift (WittVector.frobenius : WittVector p k →+* WittVector p k)
        (WittVector.frobenius : WittVector p k →+* WittVector p k).toSemilinearMap) := by
  let R := WittVector p k; let φ : R →+* R := WittVector.frobenius
  let b := (Pi.basisFun R (Fin 1)).map (LinearEquiv.funUnique (Fin 1) R R)
  rw [isBijective_phiMap_iff_isUnit_detPhiM φ b]; have hb0 : b 0 = 1 := by simp [b]
  have hlift : phiSemilinearLift φ φ.toSemilinearMap (phiTmul φ 1 1) = 1 :=
    (DFunLike.congr_fun ((phiPullbackLinearEquivSemilinear φ R R).apply_symm_apply
      φ.toSemilinearMap) 1).trans (map_one φ)
  have hdet : detPhiM φ b (phiSemilinearLift φ φ.toSemilinearMap) = 1 := by
    change (LinearMap.toMatrix (phiPullbackBasis φ b) b
      (phiSemilinearLift φ φ.toSemilinearMap)).det = 1
    rw [Matrix.det_fin_one]; simp only [LinearMap.toMatrix_apply, phiPullbackBasis_apply]
    nth_rw 1 [hb0]; rw [hlift]; nth_rw 1 [← hb0]
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [hdet]; exact isUnit_one
lemma phiTmul_natCast_smul {A : Type*} [CommRing A] (ψ : A →+* A)
    {N : Type*} [AddCommGroup N] [Module A N] (y : PhiBase ψ) (n : N) (p : ℕ) :
    phiTmul ψ y ((p : A) • n) = (p : A) • phiTmul ψ y n := by
  apply PhiPullback.ext; simp only [toTensor_phiTmul, toTensor_smul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def, map_natCast]
lemma phiTmul_natCast_inv_smul {K : Type*} [Field K] (ψ : K →+* K)
    {N : Type*} [AddCommGroup N] [Module K N] (y : PhiBase ψ) (n : N) (p : ℕ) :
    phiTmul ψ y ((p : K)⁻¹ • n) = (p : K)⁻¹ • phiTmul ψ y n := by
  apply PhiPullback.ext; simp only [toTensor_phiTmul, toTensor_smul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def, PhiBase.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]; rw [map_inv₀, map_natCast]; rfl

/-- Non-existence of a valid degree function `deg` on `F`-crystals over `W(k)` `(8.15)`. -/
theorem no_deg_for_wittFCrystals (p : ℕ) [Fact (Nat.Prime p)] (k : Type u) [Field k]
    [CharP k p] [PerfectRing k p] (V : Type*)
    (deg : WeakPhiModule (WittVector p k) (FractionRing (WittVector p k))
      WittVector.frobenius → V)
    (hdeg_eq_iff : ∀ {M N} (f : M ⟶ N),
      IsIso ((baseChangePhiFunctor (FractionRing (WittVector p k)) WittVector.frobenius
        (WittVector.frobenius_bijective p k).injective).map f) →
      (deg M = deg N ↔ IsIso f)) : False := by
  let W := WittVector p k; let K := FractionRing W; let φ : W →+* W := WittVector.frobenius
  have hφ : Function.Injective φ := (WittVector.frobenius_bijective p k).injective
  let M : WeakPhiModule W K φ :=
    { obj := { carrier := W, phiMap := phiSemilinearLift φ φ.toSemilinearMap }
      property := ⟨inferInstance, inferInstance, IsIsogeny.of_linearEquiv _
        (LinearEquiv.ofBijective _ (wittFrobenius_phiMap_bijective p k))⟩ }
  let f : M ⟶ M := ⟨(p : W) • LinearMap.id, by
    apply phiPullback_hom_ext; intro y m; simp only [LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, phiPullbackMap_tmul, phiTmul_natCast_smul, map_smul]⟩
  have hpK : (p : K) ≠ 0 := by
    simpa using algebraMap_ne_zero_of_ne_zero (K := K) (WittVector.p_ne_zero p k)
  let F := baseChangePhiFunctor K φ hφ
  let gK : F.obj M ⟶ F.obj M := ⟨(p : K)⁻¹ • LinearMap.id, by
    apply phiPullback_hom_ext; intro y m; simp only [LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, phiPullbackMap_tmul, phiTmul_natCast_inv_smul, map_smul]⟩
  have hFmap : ∀ z : K ⊗[W] W,
      (F.map f).hom.toLinearMap z = LinearMap.baseChange K f.hom.toLinearMap z := fun _ ↦ rfl
  have hgK_apply : ∀ z : K ⊗[W] W, gK.hom.toLinearMap z = (p : K)⁻¹ • z := fun _ ↦ rfl
  have hinv_tmul : ∀ (c : K) (m : W), (p : K)⁻¹ • (c ⊗ₜ[W] ((p : W) • m)) = c ⊗ₜ[W] m :=
    fun c m ↦ by
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K (p : W), map_natCast,
        smul_smul, inv_mul_cancel₀ hpK, one_smul]
  have hfgK : ∀ z : K ⊗[W] W, gK.hom.toLinearMap ((F.map f).hom.toLinearMap z) = z := fun z ↦ by
    rw [hFmap, hgK_apply]; induction z using TensorProduct.inductionOn with
    | tmul c m => rw [LinearMap.baseChange_tmul]; exact hinv_tmul c m
    | add z₁ z₂ ih₁ ih₂ => rw [map_add, smul_add, ih₁, ih₂]
  have hgfK : ∀ z : K ⊗[W] W, (F.map f).hom.toLinearMap (gK.hom.toLinearMap z) = z := fun z ↦ by
    rw [hgK_apply, hFmap]; induction z using TensorProduct.inductionOn with
    | tmul c m => rw [map_smul, LinearMap.baseChange_tmul]; exact hinv_tmul c m
    | add z₁ z₂ ih₁ ih₂ => rw [smul_add, map_add, ih₁, ih₂]
  have hfK : IsIso (F.map f) := ⟨⟨gK, InducedCategory.hom_ext (PrePhiModuleHom.ext
    (LinearMap.ext hfgK)), InducedCategory.hom_ext (PrePhiModuleHom.ext (LinearMap.ext hgfK))⟩⟩
  obtain ⟨inv_f, _, hinv⟩ := (hdeg_eq_iff f hfK).mp rfl; have h1 := LinearMap.congr_fun
    (congrArg PrePhiModuleHom.toLinearMap (congrArg InducedCategory.Hom.hom hinv)) (1 : W)
  change (p : W) • (inv_f.hom.toLinearMap 1) = (1 : W) at h1; rw [smul_eq_mul] at h1
  exact (WittVector.irreducible p).not_isUnit
    ⟨⟨(p : W), inv_f.hom.toLinearMap 1, h1, mul_comm (p : W) _ ▸ h1⟩, rfl⟩
end DegreeVariants
end
end Papers.arxiv_2003_11950
