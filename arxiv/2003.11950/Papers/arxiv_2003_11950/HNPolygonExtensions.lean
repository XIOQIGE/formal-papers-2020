module

public import Papers.arxiv_2003_11950.HNFiltration
public import Papers.arxiv_2003_11950.PhiModuleCategories
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.TensorProduct.Finite

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Extensions and Slope Orderings in Weak `φ`-Modules

Formalization of Section 7 (`HN polygons`, Remark `(7.7)`) of Jonathan Pottharst,
*Harder–Narasimhan theory* (`arXiv:2003.11950v1`).

## Main declarations

- `Papers.arxiv_2003_11950.hnCategoryDataPowerSeriesWeak`: Harder–Narasimhan category datum on
  weak `φ`-modules over `k⟦X⟧` with Frobenius `X ↦ X^2`.
- `Papers.arxiv_2003_11950.rankOnePowerSeriesPhiModule`,
  `Papers.arxiv_2003_11950.extPowerSeriesPhiModule`,
  `Papers.arxiv_2003_11950.extPowerSeriesShortComplex_conflation`,
  `Papers.arxiv_2003_11950.extPowerSeriesShortComplex_not_split`: rank-`1` weak `φ`-modules
  `L(a)` of slope `-a` and rank-`2` nonsplit extensions `0 → L(a) → E_{a,b} → L(b) → 0`.
- `Papers.arxiv_2003_11950.split_and_nonsplit_extensions_of_pos_powers`,
  `Papers.arxiv_2003_11950.slope_conditions_neither_force_nor_forbid_splitting`: explicit
  realization of both split and nonsplit short strict exact sequences across all slope orderings
  `(7.7)`.

## Source correspondence

Corresponds to `HN.tex` (`arXiv:2003.11950v1`), Section 7, Remark `(7.7)`.
-/

@[expose] public section

namespace Papers.arxiv_2003_11950

open CategoryTheory CategoryTheory.Limits TauCeti TensorProduct

noncomputable section

/-! ### Remark (7.7): Slope conditions neither force nor forbid splitting -/

section SlopeConditionsAndSplitting

universe u

private theorem detPhiM_def {R : Type*} [CommRing R] (φ : R →+* R)
    {M : Type*} [AddCommGroup M] [Module R M] {d : ℕ}
    (b : Module.Basis (Fin d) R M) (f : PhiPullback φ M →ₗ[R] M) :
    detPhiM φ b f = (phiMatrix φ b b f).det := rfl

private theorem phiMatrix_def {R : Type*} [CommRing R] (φ : R →+* R)
    {M : Type*} [AddCommGroup M] [Module R M] {d : ℕ}
    (b₁ b₂ : Module.Basis (Fin d) R M) (f : PhiPullback φ M →ₗ[R] M) :
    phiMatrix φ b₁ b₂ f = LinearMap.toMatrix (phiPullbackBasis φ b₁) b₂ f := rfl

private theorem phiTmul_smul_base {R : Type*} [CommRing R] (φ : R →+* R)
    {M : Type*} [AddCommGroup M] [Module R M] (a : PhiBase φ) (m : M) :
    phiTmul φ a m = (PhiBase.ringEquiv φ).symm a • phiTmul φ 1 m :=
  PhiPullback.ext (by simp [toTensor_phiTmul])

/-- Standard Frobenius-like endomorphism `∑ a_n X^n ↦ ∑ a_n X^{2n}` on `k⟦X⟧` `(7.7)`. -/
def powerSeriesStdPhi (k : Type u) [Field k] : PowerSeries k →+* PowerSeries k :=
  (PowerSeries.expand 2 (by decide)).toRingHom

theorem powerSeriesStdPhi_injective (k : Type u) [Field k] :
    Function.Injective (powerSeriesStdPhi k) :=
  PowerSeries.expand_injective 2 (by decide)

/-- Base-change `φ`-linear map on `K ⊗_{k⟦X⟧} M` `(7.7)`. -/
def powerSeriesBaseChangeMap (k : Type u) [Field k] (M : PrePhiModule (PowerSeries k)
    (powerSeriesStdPhi k)) :
    PhiPullback (extendFractionRingHom (FractionRing (PowerSeries k))
      (powerSeriesStdPhi k) (powerSeriesStdPhi_injective k))
      (FractionRing (PowerSeries k) ⊗[PowerSeries k] M) →ₗ[FractionRing (PowerSeries k)]
      (FractionRing (PowerSeries k) ⊗[PowerSeries k] M) :=
  let R := PowerSeries k; let K := FractionRing R
  let φ := powerSeriesStdPhi k; let φ_K := extendFractionRingHom K φ (powerSeriesStdPhi_injective k)
  let B : K →ₛₗ[φ] M →ₛₗ[φ] (K ⊗[R] M) :=
    { toFun := fun c ↦
        { toFun := fun m ↦ φ_K c ⊗ₜ[R] M.phiMap (phiTmul φ 1 m)
          map_add' := fun m₁ m₂ ↦ by rw [phiTmul_add, map_add, TensorProduct.tmul_add]
          map_smul' := fun r m ↦ by
            rw [phiPullback_tmul_smul, map_smul, TensorProduct.tmul_smul,
              TensorProduct.smul_tmul'] }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun r c ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        rw [Algebra.smul_def, map_mul,
          extendFractionRingHom_algebraMap K φ (powerSeriesStdPhi_injective k),
          ← Algebra.smul_def, TensorProduct.smul_tmul'] }
  phiSemilinearLift φ_K
    { toFun := TensorProduct.lift B
      map_add' := map_add (TensorProduct.lift B)
      map_smul' := fun a z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c m =>
          change TensorProduct.lift B ((a * c) ⊗ₜ[R] m) = φ_K a • TensorProduct.lift B (c ⊗ₜ[R] m)
          rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
          change φ_K (a * c) ⊗ₜ[R] _ = φ_K a • (φ_K c ⊗ₜ[R] _)
          rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
        | add z₁ z₂ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂] }

private lemma phiSemilinearLift_tmul_one {R : Type*} [CommRing R] (φ : R →+* R)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₛₗ[φ] N) (m : M) :
    phiSemilinearLift φ f (phiTmul φ 1 m) = f m :=
  DFunLike.congr_fun ((phiPullbackLinearEquivSemilinear φ M N).apply_symm_apply f) m

@[simp]
private lemma powerSeriesBaseChangeMap_tmul (k : Type u) [Field k]
    (M : PrePhiModule (PowerSeries k) (powerSeriesStdPhi k))
    (a : PhiBase (extendFractionRingHom (FractionRing (PowerSeries k))
      (powerSeriesStdPhi k) (powerSeriesStdPhi_injective k)))
    (c : FractionRing (PowerSeries k)) (m : M.carrier) :
    powerSeriesBaseChangeMap k M
      (phiTmul (extendFractionRingHom (FractionRing (PowerSeries k))
        (powerSeriesStdPhi k) (powerSeriesStdPhi_injective k)) a (c ⊗ₜ[PowerSeries k] m)) =
      ((PhiBase.ringEquiv (extendFractionRingHom (FractionRing (PowerSeries k))
        (powerSeriesStdPhi k) (powerSeriesStdPhi_injective k))).symm a *
        extendFractionRingHom (FractionRing (PowerSeries k))
          (powerSeriesStdPhi k) (powerSeriesStdPhi_injective k) c) ⊗ₜ[PowerSeries k]
        M.phiMap (phiTmul (powerSeriesStdPhi k) 1 m) := by
  have ha : phiTmul _ a (c ⊗ₜ[PowerSeries k] m) =
      (PhiBase.ringEquiv _).symm a • phiTmul _ 1 (c ⊗ₜ[PowerSeries k] m) :=
    phiTmul_smul_base _ _ _
  rw [ha, map_smul]; dsimp only [powerSeriesBaseChangeMap]
  rw [phiSemilinearLift_tmul_one]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [TensorProduct.lift.tmul]
  change (PhiBase.ringEquiv _).symm a • (_ ⊗ₜ[PowerSeries k] _) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul]

private lemma powerSeriesBaseChangeMap_bijective_iff (k : Type u) [Field k]
    (M : PrePhiModule (PowerSeries k) (powerSeriesStdPhi k))
    [Module.Finite (PowerSeries k) M.carrier] [Module.Free (PowerSeries k) M.carrier] :
    Function.Bijective (powerSeriesBaseChangeMap k M) ↔
      IsIsogeny (FractionRing (PowerSeries k)) M.phiMap := by
  let R := PowerSeries k; let K := FractionRing R
  let φ := powerSeriesStdPhi k; let φ_K := extendFractionRingHom K φ (powerSeriesStdPhi_injective k)
  let b := Module.finBasis R M.carrier
  rw [isBijective_phiMap_iff_isUnit_detPhiM φ_K (b.baseChange K), detPhiM_def, isUnit_iff_ne_zero]
  have hmat : phiMatrix φ_K (b.baseChange K) (b.baseChange K) (powerSeriesBaseChangeMap k M) =
      (phiMatrix φ b b M.phiMap).map (algebraMap R K) := by
    ext i j
    rw [phiMatrix_def, LinearMap.toMatrix_apply, Matrix.map_apply, phiPullbackBasis_apply,
      Module.Basis.baseChange_apply, powerSeriesBaseChangeMap_tmul,
      show (PhiBase.ringEquiv (extendFractionRingHom K φ (powerSeriesStdPhi_injective k))).symm 1 =
        1 from map_one _,
      one_mul, map_one, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one,
      phiMatrix_def, LinearMap.toMatrix_apply, phiPullbackBasis_apply]
  have hdet : ((phiMatrix φ b b M.phiMap).map (algebraMap R K)).det =
      algebraMap R K (detPhiM φ b M.phiMap) :=
    (RingHom.map_det (algebraMap R K) (phiMatrix φ b b M.phiMap)).symm
  rw [hmat, hdet, ne_eq, map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K),
    isIsogeny_iff_detPhiM_ne_zero K φ b M.phiMap]

lemma powerSeriesBaseChangeMap_bijective (k : Type u) [Field k]
    (M : WeakPhiModule (PowerSeries k) (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)) :
    Function.Bijective (powerSeriesBaseChangeMap k M.obj) :=
  have : Module.Finite (PowerSeries k) M.obj.carrier := M.property.1
  have : Module.Free (PowerSeries k) M.obj.carrier := M.property.2.1
  (powerSeriesBaseChangeMap_bijective_iff k M.obj).mpr M.property.2.2

/-- Base-change morphism `K ⊗_{k⟦X⟧} g` for a morphism `g` of pre-`φ`-modules over `k⟦X⟧`. -/
noncomputable def prePhiBaseChangeHom (k : Type u) [Field k]
    {M₀ M₁ : PrePhiModule (PowerSeries k) (powerSeriesStdPhi k)} (g : M₀ ⟶ M₁) :
    (⟨FractionRing (PowerSeries k) ⊗[PowerSeries k] M₀.carrier,
      powerSeriesBaseChangeMap k M₀⟩ :
      PrePhiModule (FractionRing (PowerSeries k))
        (extendFractionRingHom (FractionRing (PowerSeries k))
          (powerSeriesStdPhi k) (powerSeriesStdPhi_injective k))) ⟶
      ⟨FractionRing (PowerSeries k) ⊗[PowerSeries k] M₁.carrier,
        powerSeriesBaseChangeMap k M₁⟩ :=
  ⟨LinearMap.baseChange _ g.toLinearMap, by
    let φ_K := extendFractionRingHom (FractionRing (PowerSeries k))
      (powerSeriesStdPhi k) (powerSeriesStdPhi_injective k)
    apply phiPullback_hom_ext; intro c z
    induction z using TensorProduct.inductionOn with
    | tmul x m =>
      have h1 : phiPullbackMap φ_K
          (LinearMap.baseChange (FractionRing (PowerSeries k)) g.toLinearMap)
          (phiTmul φ_K c (x ⊗ₜ[PowerSeries k] m)) =
        phiTmul φ_K c
          ((LinearMap.baseChange (FractionRing (PowerSeries k)) g.toLinearMap)
            (x ⊗ₜ[PowerSeries k] m)) :=
        phiPullbackMap_tmul _ _ _ _
      change (LinearMap.baseChange (FractionRing (PowerSeries k)) g.toLinearMap)
          (powerSeriesBaseChangeMap k M₀ (phiTmul φ_K c (x ⊗ₜ[PowerSeries k] m))) =
        powerSeriesBaseChangeMap k M₁
          (phiPullbackMap φ_K (LinearMap.baseChange (FractionRing (PowerSeries k))
            g.toLinearMap) (phiTmul φ_K c (x ⊗ₜ[PowerSeries k] m)))
      rw [h1, LinearMap.baseChange_tmul, powerSeriesBaseChangeMap_tmul,
        powerSeriesBaseChangeMap_tmul, LinearMap.baseChange_tmul, PrePhiModuleHom.comm_apply]
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [LinearMap.comp_apply, phiTmul_add, LinearMap.map_add, ih₁, ih₂]⟩

/-- Base-change functor `K ⊗_{k⟦X⟧} -` on weak `φ`-modules over `k⟦X⟧` `(7.7)`. -/
def weakPhiBaseChangeFunctor (k : Type u) [Field k] :
    WeakPhiModule (PowerSeries k) (FractionRing (PowerSeries k)) (powerSeriesStdPhi k) ⥤
      PhiModuleK (FractionRing (PowerSeries k))
        (extendFractionRingHom (FractionRing (PowerSeries k))
          (powerSeriesStdPhi k) (powerSeriesStdPhi_injective k)) where
  obj M :=
    have : Module.Finite (PowerSeries k) M.obj := M.property.1
    ⟨⟨FractionRing (PowerSeries k) ⊗[PowerSeries k] M.obj, powerSeriesBaseChangeMap k M.obj⟩,
      ⟨inferInstance, powerSeriesBaseChangeMap_bijective k M⟩⟩
  map g := ⟨prePhiBaseChangeHom k g.hom⟩
  map_id M := by
    apply (isPhiModuleKProp _ _).ι.map_injective; apply PrePhiModuleHom.ext
    apply LinearMap.ext; intro (z : FractionRing (PowerSeries k) ⊗[PowerSeries k] M.obj)
    induction z using TensorProduct.inductionOn with
    | tmul x m =>
      change (LinearMap.baseChange (FractionRing (PowerSeries k))
          (LinearMap.id : M.obj →ₗ[PowerSeries k] M.obj)) (x ⊗ₜ[PowerSeries k] m) =
        x ⊗ₜ[PowerSeries k] m
      rw [LinearMap.baseChange_tmul, LinearMap.id_apply]
    | add z₁ z₂ ih₁ ih₂ => simp only [LinearMap.map_add, ih₁, ih₂]
  map_comp {M N P} f g := by
    apply (isPhiModuleKProp _ _).ι.map_injective; apply PrePhiModuleHom.ext
    apply LinearMap.ext; intro (z : FractionRing (PowerSeries k) ⊗[PowerSeries k] M.obj)
    induction z using TensorProduct.inductionOn with
    | tmul x m =>
      change (LinearMap.baseChange (FractionRing (PowerSeries k))
          (g.hom.toLinearMap.comp f.hom.toLinearMap)) (x ⊗ₜ[PowerSeries k] m) =
        (LinearMap.baseChange (FractionRing (PowerSeries k)) g.hom.toLinearMap)
          ((LinearMap.baseChange (FractionRing (PowerSeries k)) f.hom.toLinearMap)
            (x ⊗ₜ[PowerSeries k] m))
      simp only [LinearMap.baseChange_tmul, LinearMap.comp_apply]
    | add z₁ z₂ ih₁ ih₂ => simp only [LinearMap.map_add, ih₁, ih₂]

instance (k : Type u) [Field k] : (weakPhiBaseChangeFunctor k).Additive where
  map_add {_ _ f g} :=
    (isPhiModuleKProp _ _).ι.map_injective (PrePhiModuleHom.ext
      (LinearMap.baseChange_add f.hom.toLinearMap g.hom.toLinearMap))

instance (k : Type u) [Field k] : (weakPhiBaseChangeFunctor k).Faithful where
  map_injective {M N} {f g} hfg := by
    have : Module.Free (PowerSeries k) N.obj.carrier := N.property.2.1
    apply (isWeakPhiModuleProp _ _).ι.map_injective; apply PrePhiModuleHom.ext
    apply LinearMap.ext; intro m
    exact tensorMkOne_injective_of_isBezout
      (R := PowerSeries k) (K := FractionRing (PowerSeries k)) (M := N.obj.carrier)
      (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
        (congrArg (isPhiModuleKProp _ _).ι.map hfg)) ((1 : FractionRing (PowerSeries k)) ⊗ₜ m))

/-- Underlying `PrePhiModule` of the rank-`1` weak `φ`-module `L(a)` over `k⟦X⟧` `(7.7)`. -/
abbrev rankOnePowerSeriesPrePhi (k : Type u) [Field k] (a : ℕ) :
    PrePhiModule (PowerSeries k) (powerSeriesStdPhi k) where
  carrier := PowerSeries k
  phiMap := phiSemilinearLift (powerSeriesStdPhi k)
    { toFun := fun r ↦ PowerSeries.X ^ a * powerSeriesStdPhi k r
      map_add' := fun _ _ ↦ by simp [map_add, mul_add]
      map_smul' := fun c r ↦ by simp [smul_eq_mul, map_mul, mul_left_comm] }

/-- Rank-`1` weak `φ`-module `L(a)` over `k⟦X⟧` with Frobenius matrix `(X^a)` `(7.7)`. -/
def rankOnePowerSeriesPhiModule (k : Type u) [Field k] (a : ℕ) :
    WeakPhiModule (PowerSeries k) (FractionRing (PowerSeries k)) (powerSeriesStdPhi k) :=
  ⟨rankOnePowerSeriesPrePhi k a, by
    let b := Module.Basis.singleton (Fin 1) (PowerSeries k)
    have hdet : detPhiM (powerSeriesStdPhi k) b (rankOnePowerSeriesPrePhi k a).phiMap =
        PowerSeries.X ^ a := by
      rw [detPhiM_def, Matrix.det_fin_one, phiMatrix_def, LinearMap.toMatrix_apply,
        phiPullbackBasis_apply]
      change b.repr ((rankOnePowerSeriesPrePhi k a).phiMap (phiTmul _ 1 (b 0))) 0 = _
      dsimp only [rankOnePowerSeriesPrePhi]; rw [phiSemilinearLift_tmul_one]; simp [b]
    refine ⟨inferInstance, inferInstance, ?_⟩
    rw [isIsogeny_iff_detPhiM_ne_zero _ _ b, hdet]; exact pow_ne_zero a PowerSeries.X_ne_zero⟩

/-- Underlying `PrePhiModule` of the rank-`2` extension `E_{a,b}` over `k⟦X⟧` `(7.7)`. -/
abbrev extPowerSeriesPrePhi (k : Type u) [Field k] (a b : ℕ) :
    PrePhiModule (PowerSeries k) (powerSeriesStdPhi k) where
  carrier := Fin 2 → PowerSeries k
  phiMap := phiSemilinearLift (powerSeriesStdPhi k)
    { toFun := fun v i ↦ if i = 0 then
        PowerSeries.X ^ a * powerSeriesStdPhi k (v 0) + powerSeriesStdPhi k (v 1)
      else PowerSeries.X ^ b * powerSeriesStdPhi k (v 1)
      map_add' := fun _ _ ↦ by
        ext i; fin_cases i <;> simp [map_add, mul_add, add_add_add_comm]
      map_smul' := fun _ _ ↦ by
        ext i; fin_cases i <;> simp [smul_eq_mul, map_mul, mul_add, mul_left_comm] }

/-- Rank-`2` extension `0 → L(a) → E_{a,b} → L(b) → 0` over `k⟦X⟧` with Frobenius matrix
`[[X^a, 1], [0, X^b]]` `(7.7)`. -/
def extPowerSeriesPhiModule (k : Type u) [Field k] (a b : ℕ) :
    WeakPhiModule (PowerSeries k) (FractionRing (PowerSeries k)) (powerSeriesStdPhi k) :=
  ⟨extPowerSeriesPrePhi k a b, by
    let bas := Pi.basisFun (PowerSeries k) (Fin 2)
    have hdet : detPhiM (powerSeriesStdPhi k) bas (extPowerSeriesPrePhi k a b).phiMap =
        PowerSeries.X ^ a * PowerSeries.X ^ b := by
      rw [detPhiM_def, Matrix.det_fin_two]
      dsimp only [extPowerSeriesPrePhi]
      simp [phiMatrix_def, LinearMap.toMatrix_apply, phiPullbackBasis_apply, bas,
        phiSemilinearLift_tmul_one]
    refine ⟨inferInstance, inferInstance, ?_⟩
    rw [isIsogeny_iff_detPhiM_ne_zero _ _ bas, hdet]
    exact mul_ne_zero (pow_ne_zero a PowerSeries.X_ne_zero) (pow_ne_zero b PowerSeries.X_ne_zero)⟩

/-- The canonical short exact sequence `0 → L(a) → E_{a,b} → L(b) → 0` in
`exactStructureWeakPhiModule` `(7.7)`. -/
def extPowerSeriesShortComplex (k : Type u) [Field k] (a b : ℕ) :
    ShortComplex (WeakPhiModule (PowerSeries k) (FractionRing (PowerSeries k))
      (powerSeriesStdPhi k)) :=
  let fHom : rankOnePowerSeriesPrePhi k a ⟶ extPowerSeriesPrePhi k a b :=
    { toLinearMap :=
        { toFun := fun (x : PowerSeries k) (i : Fin 2) ↦ if i = 0 then x else 0
          map_add' := fun (x y : PowerSeries k) ↦
            funext fun i ↦ by dsimp only; fin_cases i <;> simp
          map_smul' := fun r (x : PowerSeries k) ↦
            funext fun i ↦ by dsimp only; fin_cases i <;> simp }
      comm := by
        apply phiPullback_hom_ext; intro c (x : PowerSeries k)
        have hx : phiTmul (powerSeriesStdPhi k) c x =
            (PhiBase.ringEquiv (powerSeriesStdPhi k)).symm c • phiTmul _ 1 x :=
          phiTmul_smul_base _ _ _
        rw [hx, LinearMap.map_smul, LinearMap.map_smul, LinearMap.comp_apply,
          LinearMap.comp_apply, phiPullbackMap_tmul]; congr 1
        dsimp only [extPowerSeriesPrePhi, rankOnePowerSeriesPrePhi]
        ext i; fin_cases i <;> simp [phiSemilinearLift_tmul_one] }
  let gHom : extPowerSeriesPrePhi k a b ⟶ rankOnePowerSeriesPrePhi k b :=
    { toLinearMap :=
        { toFun := fun (v : Fin 2 → PowerSeries k) ↦ v 1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      comm := by
        apply phiPullback_hom_ext; intro c (v : Fin 2 → PowerSeries k)
        have hv : phiTmul (powerSeriesStdPhi k) c v =
            (PhiBase.ringEquiv (powerSeriesStdPhi k)).symm c •
              phiTmul (powerSeriesStdPhi k) 1 v :=
          phiTmul_smul_base _ _ _
        rw [hv, LinearMap.map_smul, LinearMap.map_smul, LinearMap.comp_apply,
          LinearMap.comp_apply, phiPullbackMap_tmul]; congr 1 }
  { X₁ := rankOnePowerSeriesPhiModule k a
    X₂ := extPowerSeriesPhiModule k a b
    X₃ := rankOnePowerSeriesPhiModule k b
    f := ⟨fHom⟩
    g := ⟨gHom⟩
    zero := (isWeakPhiModuleProp _ _).ι.map_injective
      (PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl)) }

theorem extPowerSeriesShortComplex_conflation (k : Type u) [Field k] (a b : ℕ) :
    (exactStructureWeakPhiModule (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)).Conflation
      (extPowerSeriesShortComplex k a b) := by
  refine (TauCeti.ExactStructure.fullSubcategory_conflation_iff
    (isExtensionClosed_isWeakPhiModuleProp (FractionRing (PowerSeries k)) (powerSeriesStdPhi k))
    (extPowerSeriesShortComplex k a b)).mpr ((TauCeti.ExactStructure.abelian_conflation _).mpr ?_)
  let S := (extPowerSeriesShortComplex k a b).map
    (isWeakPhiModuleProp (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)).ι
  have hmono : Mono S.f := by
    rw [Preadditive.mono_iff_cancel_zero]; intro W h hh
    apply PrePhiModuleHom.ext; apply LinearMap.ext; intro w
    exact congrFun (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hh) w) 0
  have hepi : Epi S.g := by
    rw [Preadditive.epi_iff_cancel_zero]; intro Z h hh
    apply PrePhiModuleHom.ext; apply LinearMap.ext; intro y
    exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hh)
      (fun i : Fin 2 ↦ if i = 0 then 0 else y)
  have hlim : IsLimit (KernelFork.ofι S.f S.zero) :=
    KernelFork.IsLimit.ofι S.f S.zero
      (fun {W} h hh ↦
        { toLinearMap :=
            { toFun := fun w ↦ (h.toLinearMap w) 0
              map_add' := fun w₁ w₂ ↦ congrFun (map_add h.toLinearMap w₁ w₂) 0
              map_smul' := fun r w ↦ congrFun (map_smul h.toLinearMap r w) 0 }
          comm := by
            apply phiPullback_hom_ext; intro c w
            let u : W.carrier →ₗ[PowerSeries k] (rankOnePowerSeriesPrePhi k a).carrier :=
              { toFun := fun w ↦ (h.toLinearMap w) 0
                map_add' := fun w₁ w₂ ↦ congrFun (map_add h.toLinearMap w₁ w₂) 0
                map_smul' := fun r w ↦ congrFun (map_smul h.toLinearMap r w) 0 }
            have hw : phiTmul (powerSeriesStdPhi k) c w =
                (PhiBase.ringEquiv (powerSeriesStdPhi k)).symm c • phiTmul _ 1 w :=
              phiTmul_smul_base _ _ _
            have hfw : phiTmul (powerSeriesStdPhi k) c (u w) =
                (PhiBase.ringEquiv (powerSeriesStdPhi k)).symm c • phiTmul _ 1 (u w) :=
              phiTmul_smul_base _ _ _
            change u (W.phiMap (phiTmul _ c w)) =
              (rankOnePowerSeriesPrePhi k a).phiMap (phiPullbackMap _ u (phiTmul _ c w))
            rw [phiPullbackMap_tmul, hw, hfw, map_smul, map_smul, map_smul]; congr 1
            have h1 : (h.toLinearMap w) 1 = 0 :=
              LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hh) w
            have hcomm := congrFun (PrePhiModuleHom.comm_apply h 1 w) 0
            have h0 : u (W.phiMap (phiTmul _ 1 w)) =
                (S.X₂.phiMap (phiTmul _ 1 (h.toLinearMap w))) 0 := hcomm
            rw [h0]
            let v : Fin 2 → PowerSeries k := h.toLinearMap w
            change ((extPowerSeriesPrePhi k a b).phiMap (phiTmul _ 1 v)) 0 =
              (rankOnePowerSeriesPrePhi k a).phiMap (phiTmul _ 1 (u w))
            dsimp [extPowerSeriesPrePhi, rankOnePowerSeriesPrePhi]
            rw [phiSemilinearLift_tmul_one, phiSemilinearLift_tmul_one]; simp [v, h1]; rfl })
      (fun {W} h hh ↦ by
        apply PrePhiModuleHom.ext; apply LinearMap.ext; intro w; funext i
        have h1 : (h.toLinearMap w) 1 = 0 :=
          LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hh) w
        fin_cases i
        · rfl
        · exact h1.symm)
      (fun {W} h _ u hu ↦
        PrePhiModuleHom.ext (LinearMap.ext fun w ↦
          congrFun (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hu) w) 0))
  exact { exact := S.exact_of_f_is_kernel hlim, mono_f := hmono, epi_g := hepi }

/-- Remark `(7.7)`: for any `a, b ≥ 1`, the extension `0 → L(a) → E_{a,b} → L(b) → 0` is
nonsplit in `WeakPhiModule`, even though `0 → L(a) → L(a) ⊞ L(b) → L(b) → 0` is split. -/
theorem extPowerSeriesShortComplex_not_split (k : Type u) [Field k] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ ∃ s : (extPowerSeriesShortComplex k a b).X₃ ⟶ (extPowerSeriesShortComplex k a b).X₂,
      s ≫ (extPowerSeriesShortComplex k a b).g = 𝟙 (extPowerSeriesShortComplex k a b).X₃ := by
  rintro ⟨s, hs⟩
  let one_b : (extPowerSeriesShortComplex k a b).X₃.obj.carrier := (1 : PowerSeries k)
  let r : PowerSeries k := (s.hom.toLinearMap one_b) 0
  have hu : (s.hom.toLinearMap one_b) 1 = 1 :=
    LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
      (congrArg (isWeakPhiModuleProp _ _).ι.map hs)) one_b
  have hcomm := PrePhiModuleHom.comm_apply s.hom 1 one_b
  have h0 := congrFun hcomm 0
  change (s.hom.toLinearMap ((rankOnePowerSeriesPrePhi k b).phiMap (phiTmul _ 1 one_b))) 0 =
    ((extPowerSeriesPrePhi k a b).phiMap (phiTmul _ 1 (s.hom.toLinearMap one_b))) 0 at h0
  erw [phiSemilinearLift_tmul_one] at h0
  erw [phiSemilinearLift_tmul_one] at h0
  simp only [LinearMap.coe_mk, AddHom.coe_mk, one_b, map_one, mul_one, hu, ↓reduceIte] at h0
  change (s.hom.toLinearMap (PowerSeries.X ^ b : PowerSeries k)) 0 = _ at h0
  have hsmul : (s.hom.toLinearMap (PowerSeries.X ^ b : PowerSeries k)) 0 =
      PowerSeries.X ^ b * r := by
    have h1 : (PowerSeries.X ^ b : PowerSeries k) =
        (PowerSeries.X ^ b : PowerSeries k) • (1 : PowerSeries k) := by
      rw [smul_eq_mul, mul_one]
    conv_lhs => rw [h1]
    erw [map_smul]; rfl
  rw [hsmul] at h0
  have hconst := congrArg PowerSeries.constantCoeff h0
  simp only [map_mul, map_add, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_X_pow, show 0 ≠ b by omega, show 0 ≠ a by omega, ↓reduceIte,
    zero_mul, zero_add] at hconst
  exact zero_ne_one hconst

private lemma prePhi_kernel_comm_of_split {K : Type*} [Field K] {φ_K : K →+* K}
    {W M₁ M₂ M₃ : PrePhiModule K φ_K} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (h : W ⟶ M₂)
    (p : M₂ →ₗ[K] M₁) (s : M₃ →ₗ[K] M₂)
    (hpf : p.comp f.toLinearMap = LinearMap.id)
    (htot : f.toLinearMap.comp p + s.comp g.toLinearMap = LinearMap.id)
    (hgw_all : ∀ w, g.toLinearMap (h.toLinearMap w) = 0) :
    (p.comp h.toLinearMap).comp W.phiMap =
      M₁.phiMap.comp (phiPullbackMap φ_K (p.comp h.toLinearMap)) := by
  apply phiPullback_hom_ext; intro c w
  apply Function.HasLeftInverse.injective ⟨p, LinearMap.congr_fun hpf⟩
  have hker : ∀ y : M₂, g.toLinearMap y = 0 → f.toLinearMap (p y) = y := fun y hy ↦ by
    have h0 := LinearMap.congr_fun htot y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h0
    rw [hy, map_zero, add_zero] at h0; exact h0
  have hpfx := LinearMap.congr_fun hpf (p (h.toLinearMap w))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hpfx
  simp only [LinearMap.comp_apply, phiPullbackMap_tmul]
  rw [hker _ (hgw_all _), PrePhiModuleHom.comm_apply h c w, ← hker _ (hgw_all w),
    hpfx, PrePhiModuleHom.comm_apply f c _]

/-- Base-change `K ⊗_{k⟦X⟧} -` preserves conflations of weak `φ`-modules `(7.7)`. -/
lemma powerSeries_baseChange_exact (k : Type u) [Field k] :
    (exactStructureWeakPhiModule (FractionRing (PowerSeries k))
      (powerSeriesStdPhi k)).IsConflationExact
      (ExactStructure.abelian (PhiModuleK (FractionRing (PowerSeries k))
        (extendFractionRingHom (FractionRing (PowerSeries k))
          (powerSeriesStdPhi k) (powerSeriesStdPhi_injective k))))
      (weakPhiBaseChangeFunctor k) where
  map_conflation {S} hS := by
    rw [TauCeti.ExactStructure.abelian_conflation]
    let ι := isWeakPhiModuleProp (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)
    have hS' := (TauCeti.ExactStructure.abelian_conflation _).mp
      ((TauCeti.ExactStructure.fullSubcategory_conflation_iff
        (isExtensionClosed_isWeakPhiModuleProp _ _) S).mp hS)
    obtain ⟨hf, he, hg⟩ := shortExact_prePhi_linear hS'
    have : Module.Free (PowerSeries k) (S.map ι.ι).X₃.carrier := S.X₃.property.2.1
    obtain ⟨p, s, hpf, hgs, _, _, htot, _⟩ := split_shortExact_of_free hf he hg
    let K := FractionRing (PowerSeries k)
    let F := weakPhiBaseChangeFunctor k
    let f0 : (S.map ι.ι).X₁.carrier →ₗ[PowerSeries k] (S.map ι.ι).X₂.carrier :=
      (S.map ι.ι).f.toLinearMap
    let g0 : (S.map ι.ι).X₂.carrier →ₗ[PowerSeries k] (S.map ι.ι).X₃.carrier :=
      (S.map ι.ι).g.toLinearMap
    let fK := LinearMap.baseChange K f0
    let gK := LinearMap.baseChange K g0
    let pK := LinearMap.baseChange K p
    let sK := LinearMap.baseChange K s
    have hpfK : pK.comp fK = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hpf, LinearMap.baseChange_id]
    have hgsK : gK.comp sK = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hgs, LinearMap.baseChange_id]
    have htotK : fK.comp pK + sK.comp gK = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_add,
        htot, LinearMap.baseChange_id]
    have hmono : Mono (F.map S.f) := by
      rw [Preadditive.mono_iff_cancel_zero]; intro W h hh
      apply (isPhiModuleKProp _ _).ι.map_injective; apply PrePhiModuleHom.ext
      apply LinearMap.ext; intro w
      have h1 := LinearMap.congr_fun hpfK (h.hom.toLinearMap w)
      have h2 := LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
        (congrArg (isPhiModuleKProp _ _).ι.map hh)) w
      change pK (fK (h.hom.toLinearMap w)) = h.hom.toLinearMap w at h1
      change fK (h.hom.toLinearMap w) = 0 at h2; rw [h2, map_zero] at h1; exact h1.symm
    have hepi : Epi (F.map S.g) := by
      rw [Preadditive.epi_iff_cancel_zero]; intro Z h hh
      apply (isPhiModuleKProp _ _).ι.map_injective; apply PrePhiModuleHom.ext
      apply LinearMap.ext; intro z
      have h1 := LinearMap.congr_fun hgsK z
      have h2 := LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
        (congrArg (isPhiModuleKProp _ _).ι.map hh)) (sK z)
      change gK (sK z) = z at h1
      change h.hom.toLinearMap (gK (sK z)) = 0 at h2; rw [h1] at h2; exact h2
    have hlim : IsLimit (KernelFork.ofι (F.map S.f) (S.map F).zero) :=
      KernelFork.IsLimit.ofι (F.map S.f) (S.map F).zero
        (fun {W} h hh ↦
          { hom :=
              { toLinearMap := pK.comp h.hom.toLinearMap
                comm := prePhi_kernel_comm_of_split (F.map S.f).hom (F.map S.g).hom h.hom
                  pK sK hpfK htotK fun w ↦
                  LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
                    (congrArg (isPhiModuleKProp _ _).ι.map hh)) w } })
        (fun {W} h hh ↦ by
          apply (isPhiModuleKProp _ _).ι.map_injective; apply PrePhiModuleHom.ext
          apply LinearMap.ext; intro w
          have h0 := LinearMap.congr_fun htotK (h.hom.toLinearMap w)
          have hgw : gK (h.hom.toLinearMap w) = 0 :=
            LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
              (congrArg (isPhiModuleKProp _ _).ι.map hh)) w
          change fK (pK (h.hom.toLinearMap w)) + sK (gK (h.hom.toLinearMap w)) =
            h.hom.toLinearMap w at h0
          rw [hgw, map_zero, add_zero] at h0; exact h0)
        (fun {W} h _ u hu ↦ by
          apply (isPhiModuleKProp _ _).ι.map_injective; apply PrePhiModuleHom.ext
          apply LinearMap.ext; intro w
          have huw := LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
            (congrArg (isPhiModuleKProp _ _).ι.map hu)) w
          have h1 := LinearMap.congr_fun hpfK (u.hom.toLinearMap w)
          change pK (fK (u.hom.toLinearMap w)) = u.hom.toLinearMap w at h1
          change fK (u.hom.toLinearMap w) = h.hom.toLinearMap w at huw
          change u.hom.toLinearMap w = pK (h.hom.toLinearMap w)
          rw [← huw]; exact h1.symm)
    exact { exact := (S.map F).exact_of_f_is_kernel hlim, mono_f := hmono, epi_g := hepi }

private lemma isPhiModuleKProp_prePhiKernel {K : Type*} [Field K] {φ_K : K →+* K}
    {M N : PrePhiModule K φ_K} (hM : isPhiModuleKProp K φ_K M) (f : M ⟶ N) :
    isPhiModuleKProp K φ_K (prePhiKernel f) := by
  have : FiniteDimensional K M := hM.1
  have hinj : Function.Injective (prePhiKernelPhiMap f) := fun a b hab ↦ by
    have h1 : (prePhiKernelι f).toLinearMap (prePhiKernelPhiMap f a) =
        (prePhiKernelι f).toLinearMap (prePhiKernelPhiMap f b) := congrArg Subtype.val hab
    have c1 := LinearMap.congr_fun (prePhiKernelι f).comm a
    have c2 := LinearMap.congr_fun (prePhiKernelι f).comm b
    simp only [LinearMap.comp_apply] at c1 c2; rw [c1, c2] at h1
    have ha := hM.2.1 h1
    have : Module.Free K (LinearMap.ker f.toLinearMap) := Module.Free.of_divisionRing K _
    have : Module.Free K M := Module.Free.of_divisionRing K _
    obtain ⟨r, _, hr, _, _, _, _, _⟩ := split_shortExact_of_free
      (Submodule.subtype_injective (LinearMap.ker f.toLinearMap))
      (LinearMap.exact_subtype_mkQ (LinearMap.ker f.toLinearMap))
      (Submodule.mkQ_surjective (LinearMap.ker f.toLinearMap))
    have h2 := congrArg (phiPullbackMap φ_K r) ha
    change (phiPullbackMap φ_K r).comp
        (phiPullbackMap φ_K (LinearMap.ker f.toLinearMap).subtype) a =
      (phiPullbackMap φ_K r).comp
        (phiPullbackMap φ_K (LinearMap.ker f.toLinearMap).subtype) b at h2
    rw [← phiPullbackMap_comp, hr, phiPullbackMap_id, LinearMap.id_apply,
      LinearMap.id_apply] at h2; exact h2
  exact ⟨inferInstance, ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_phiPullback φ_K)).mp hinj⟩⟩

private lemma isPhiModuleKProp_prePhiCokernel {K : Type*} [Field K] {φ_K : K →+* K}
    {M N : PrePhiModule K φ_K} (hN : isPhiModuleKProp K φ_K N) (f : M ⟶ N) :
    isPhiModuleKProp K φ_K (prePhiCokernel f) := by
  have : FiniteDimensional K N := hN.1
  have hsurj : Function.Surjective (prePhiCokernelPhiMap f) := fun q ↦ by
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨z, hz⟩ := hN.2.2 n
    refine ⟨phiPullbackMap φ_K (prePhiCokernelπ f).toLinearMap z, ?_⟩
    have c1 := LinearMap.congr_fun (prePhiCokernelπ f).comm z
    simp only [LinearMap.comp_apply] at c1; rw [← c1, hz]; rfl
  exact ⟨inferInstance, ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_phiPullback φ_K)).mpr hsurj, hsurj⟩⟩

private noncomputable def linearEquivOfRangeEq {K : Type*} [Field K]
    {A B C : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    (f : A →ₗ[K] C) (hf : Function.Injective f)
    (g : B →ₗ[K] C) (hg : Function.Injective g)
    (hr : LinearMap.range f = LinearMap.range g) : A ≃ₗ[K] B :=
  (LinearEquiv.ofInjective f hf).trans
    ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective g hg).symm)

private lemma linearEquivOfRangeEq_apply {K : Type*} [Field K]
    {A B C : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    (f : A →ₗ[K] C) (hf : Function.Injective f)
    (g : B →ₗ[K] C) (hg : Function.Injective g)
    (hr : LinearMap.range f = LinearMap.range g) (w : A) :
    g (linearEquivOfRangeEq f hf g hg hr w) = f w := by
  dsimp [linearEquivOfRangeEq]
  exact congrArg Subtype.val ((LinearEquiv.ofInjective g hg).apply_symm_apply _)

/-- Rank additivity on short exact sequences of `φ`-modules over a field `K`. -/
lemma phiModuleK_finrank_add_of_shortExact {K : Type*} [Field K] {φ_K : K →+* K}
    {S : ShortComplex (PhiModuleK K φ_K)} (hS : S.ShortExact) :
    Module.finrank K S.X₂.obj = Module.finrank K S.X₁.obj + Module.finrank K S.X₃.obj := by
  let ι := (isPhiModuleKProp K φ_K).ι
  let K_phi : PhiModuleK K φ_K :=
    ⟨prePhiKernel S.g.hom, isPhiModuleKProp_prePhiKernel S.X₂.property S.g.hom⟩
  let C_phi : PhiModuleK K φ_K :=
    ⟨prePhiCokernel S.f.hom, isPhiModuleKProp_prePhiCokernel S.X₂.property S.f.hom⟩
  let eK : S.X₁ ≅ K_phi := IsLimit.conePointUniqueUpToIso hS.fIsKernel
    (KernelFork.IsLimit.ofι ({ hom := prePhiKernelι S.g.hom } : K_phi ⟶ S.X₂)
      (ι.map_injective (PrePhiModuleHom.ext (LinearMap.ext fun x ↦ by
        simp only [Functor.map_comp, PrePhiModuleHom.comp_toLinearMap, LinearMap.comp_apply]
        exact x.property)))
      (fun {W} h hh ↦ { hom := {
        toLinearMap := h.hom.toLinearMap.codRestrict _ fun x ↦
          LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap (congrArg ι.map hh)) x
        comm := by apply phiPullback_hom_ext; intro c y
                   exact Subtype.ext (PrePhiModuleHom.comm_apply h.hom c y) } })
      (fun _ _ ↦ ι.map_injective (PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl)))
      (fun _ _ _ hm ↦ ι.map_injective (PrePhiModuleHom.ext (LinearMap.ext fun x ↦
        Subtype.ext (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
          (congrArg ι.map hm)) x)))))
  let cC_lim := CokernelCofork.IsColimit.ofπ ({ hom := prePhiCokernelπ S.f.hom } : S.X₂ ⟶ C_phi)
    (ι.map_injective (PrePhiModuleHom.ext (LinearMap.ext fun m ↦ by
      simp only [Functor.map_comp, Functor.map_zero, PrePhiModuleHom.comp_toLinearMap,
        LinearMap.comp_apply, PrePhiModuleHom.zero_toLinearMap, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ m))))
    (fun {Z} h hh ↦ { hom := {
      toLinearMap := (LinearMap.range S.f.hom.toLinearMap).liftQ
        h.hom.toLinearMap (by
          rintro _ ⟨m, rfl⟩
          exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap (congrArg ι.map hh)) m)
      comm := by apply phiPullback_hom_ext; intro c q
                 simp only [LinearMap.comp_apply]
                 obtain ⟨n, hn⟩ :=
                   Submodule.Quotient.mk_surjective (LinearMap.range S.f.hom.toLinearMap) q
                 have hq : (prePhiCokernel S.f.hom).phiMap
                     (phiTmul _ c ((LinearMap.range S.f.hom.toLinearMap).mkQ n)) =
                     (LinearMap.range S.f.hom.toLinearMap).mkQ (S.X₂.obj.phiMap (phiTmul _ c n)) :=
                   (LinearMap.congr_fun (prePhiCokernelπ S.f.hom).comm (phiTmul _ c n)).symm
                 rw [← hn]
                 change ((LinearMap.range S.f.hom.toLinearMap).liftQ h.hom.toLinearMap _)
                     ((prePhiCokernel S.f.hom).phiMap
                       (phiTmul _ c ((LinearMap.range S.f.hom.toLinearMap).mkQ n))) =
                   Z.obj.phiMap (phiPullbackMap _ _
                     (phiTmul _ c ((LinearMap.range S.f.hom.toLinearMap).mkQ n)))
                 rw [hq]; exact PrePhiModuleHom.comm_apply h.hom c n } })
    (fun _ _ ↦ ι.map_injective (PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl)))
    (fun _ _ _ hm ↦ ι.map_injective (PrePhiModuleHom.ext (LinearMap.ext fun q ↦ by
      obtain ⟨n, hn⟩ :=
        Submodule.Quotient.mk_surjective (LinearMap.range S.f.hom.toLinearMap) q
      rw [← hn]
      exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
        (congrArg ι.map hm)) n)))
  let eC : S.X₃ ≅ C_phi := IsColimit.coconePointUniqueUpToIso hS.gIsCokernel cC_lim
  have hinj : Function.Injective S.f.hom.toLinearMap := by
    have hf_eq : S.f.hom = (ι.mapIso eK).hom ≫ prePhiKernelι S.g.hom :=
      congrArg ι.map (IsLimit.conePointUniqueUpToIso_hom_comp hS.fIsKernel _
        WalkingParallelPair.zero).symm
    rw [hf_eq]; exact (Submodule.subtype_injective _).comp
      (prePhiIsoToLinearEquiv (ι.mapIso eK)).injective
  have hsurj : Function.Surjective S.g.hom.toLinearMap := by
    have hg_eq : S.g.hom ≫ (ι.mapIso eC).hom = prePhiCokernelπ S.f.hom :=
      congrArg ι.map (IsColimit.comp_coconePointUniqueUpToIso_hom hS.gIsCokernel cC_lim
        WalkingParallelPair.one)
    intro y; obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective
      (LinearMap.range S.f.hom.toLinearMap) ((prePhiIsoToLinearEquiv (ι.mapIso eC)) y)
    refine ⟨x, (prePhiIsoToLinearEquiv (ι.mapIso eC)).injective ?_⟩
    have h1 := LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hg_eq) x
    exact h1.trans hx
  have hexact : Function.Exact S.f.hom.toLinearMap S.g.hom.toLinearMap := by
    rw [LinearMap.exact_iff]; ext x
    have hf_eq : S.f.hom = (ι.mapIso eK).hom ≫ prePhiKernelι S.g.hom :=
      congrArg ι.map (IsLimit.conePointUniqueUpToIso_hom_comp hS.fIsKernel _
        WalkingParallelPair.zero).symm
    simp only [LinearMap.mem_ker, LinearMap.mem_range]; refine ⟨fun hx ↦ ?_, ?_⟩
    · refine ⟨(prePhiIsoToLinearEquiv (ι.mapIso eK)).symm ⟨x, hx⟩, ?_⟩
      have h1 := LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hf_eq)
        ((prePhiIsoToLinearEquiv (ι.mapIso eK)).symm ⟨x, hx⟩)
      simp only [PrePhiModuleHom.comp_toLinearMap, LinearMap.comp_apply] at h1
      rw [h1]; exact congrArg Subtype.val ((prePhiIsoToLinearEquiv (ι.mapIso eK)).apply_symm_apply
        ⟨x, hx⟩)
    · rintro ⟨w, rfl⟩
      exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap (congrArg ι.map S.zero)) w
  have : FiniteDimensional K S.X₂.obj.carrier := S.X₂.property.1
  rw [← LinearMap.finrank_range_add_finrank_ker S.g.hom.toLinearMap,
    LinearMap.exact_iff.mp hexact, LinearMap.finrank_range_of_inj hinj,
    LinearMap.range_eq_top.mpr hsurj, finrank_top, add_comm]

private lemma prePhiEquivOfFactor_comm {K : Type*} [Field K] {φ_K : K →+* K}
    {M₀ M₁ M₂ : PrePhiModule K φ_K} (f : M₀ ⟶ M₂) (u : M₁ ⟶ M₂)
    (hu : Function.Injective u.toLinearMap) (e : M₀ ≃ₗ[K] M₁)
    (he : ∀ w, u.toLinearMap (e w) = f.toLinearMap w) :
    e.toLinearMap.comp M₀.phiMap = M₁.phiMap.comp (phiPullbackMap φ_K e.toLinearMap) := by
  apply phiPullback_hom_ext; intro c w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, phiPullbackMap_tmul]
  apply hu
  have h1 := PrePhiModuleHom.comm_apply f c w
  have h2 := PrePhiModuleHom.comm_apply u c (e w)
  rw [he, h1, h2, he]

private lemma prePhiBijectiveOfFactor {K : Type*} [Field K] {φ_K : K →+* K}
    {M₀ M₁ M₂ : PrePhiModule K φ_K} (f : M₀ ⟶ M₂) (u : M₁ ⟶ M₂)
    (hu : Function.Injective u.toLinearMap) (e : M₀ ≃ₗ[K] M₁)
    (he : ∀ w, u.toLinearMap (e w) = f.toLinearMap w)
    (hbij₁ : Function.Bijective M₁.phiMap) : Function.Bijective M₀.phiMap := by
  have hcomm := prePhiEquivOfFactor_comm f u hu e he
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · have h1 := congrArg e hab
    have ca := LinearMap.congr_fun hcomm a
    have cb := LinearMap.congr_fun hcomm b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at ca cb
    rw [ca, cb] at h1
    exact (phiPullbackMap_linearEquiv_bijective φ_K e).1 (hbij₁.1 h1)
  · obtain ⟨w, hw⟩ := hbij₁.2 (e y)
    obtain ⟨z, rfl⟩ := (phiPullbackMap_linearEquiv_bijective φ_K e).2 w
    have cz := LinearMap.congr_fun hcomm z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at cz
    exact ⟨z, e.injective (cz.trans hw)⟩

private lemma prePhiBijectiveOfSplitEpi {K : Type*} [Field K] {φ_K : K →+* K}
    {M Q : PrePhiModule K φ_K} [FiniteDimensional K Q] (g : M ⟶ Q)
    (s : Q →ₗ[K] M) (hgs : g.toLinearMap.comp s = LinearMap.id)
    (hsurjM : Function.Surjective M.phiMap) : Function.Bijective Q.phiMap := by
  have hsurjQ : Function.Surjective Q.phiMap := fun y ↦ by
    obtain ⟨w, hw⟩ := hsurjM (s y)
    refine ⟨phiPullbackMap φ_K g.toLinearMap w, ?_⟩
    have c := LinearMap.congr_fun g.comm w
    simp only [LinearMap.comp_apply] at c
    rw [← c, hw]; exact LinearMap.congr_fun hgs y
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_phiPullback φ_K)).mpr hsurjQ, hsurjQ⟩

private lemma isPhiModuleKProp_prePhiKernelι_zero {K : Type*} [Field K] {φ_K : K →+* K}
    {M N : PhiModuleK K φ_K} (f : M ⟶ N) :
    ({ hom := prePhiKernelι f.hom } :
      (⟨prePhiKernel f.hom, isPhiModuleKProp_prePhiKernel M.property f.hom⟩ : PhiModuleK K φ_K) ⟶
        M) ≫ f =
      ({ hom := 0 } :
        (⟨prePhiKernel f.hom, isPhiModuleKProp_prePhiKernel M.property f.hom⟩ : PhiModuleK K φ_K) ⟶
          M) ≫ f := by
  apply (isPhiModuleKProp K φ_K).ι.map_injective
  apply PrePhiModuleHom.ext; apply LinearMap.ext; intro x
  exact x.property.trans (map_zero f.hom.toLinearMap).symm

/-- Strict subobjects of a weak `φ`-module over `k⟦X⟧` correspond bijectively to `φ`-submodules
after base change to `K` `(7.7)`. -/
lemma powerSeries_strictSubobjectBijective (k : Type u) [Field k]
    (M : WeakPhiModule (PowerSeries k) (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)) :
    Function.Bijective (fun s : StrictSubobject (exactStructureWeakPhiModule
        (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)) M ↦
      have : Mono ((weakPhiBaseChangeFunctor k).map s.1.arrow) :=
        (ExactStructure.abelian_isInflation_iff _).mp
          (ExactStructure.IsConflationExact.map_isInflation
            (powerSeries_baseChange_exact k) s.2)
      Subobject.mk ((weakPhiBaseChangeFunctor k).map s.1.arrow)) := by
  let R := PowerSeries k
  let K := FractionRing R
  let φ := powerSeriesStdPhi k
  let φ_K := extendFractionRingHom K φ (powerSeriesStdPhi_injective k)
  let F := weakPhiBaseChangeFunctor k
  have : Module.Finite R M.obj.carrier := M.property.1
  have : Module.Free R M.obj.carrier := M.property.2.1
  have hrange_bc : ∀ s : StrictSubobject (exactStructureWeakPhiModule K φ) M,
      (LinearMap.range (F.map s.1.arrow).hom.toLinearMap :
          Submodule K (K ⊗[R] M.obj.carrier)) =
        (LinearMap.range s.1.arrow.hom.toLinearMap).baseChange K := by
    intro s
    change LinearMap.range (LinearMap.baseChange K s.1.arrow.hom.toLinearMap) =
      (LinearMap.range s.1.arrow.hom.toLinearMap).baseChange K
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      induction w using TensorProduct.inductionOn with
      | tmul c y =>
        rw [LinearMap.baseChange_tmul]
        have h2 := Submodule.smul_mem ((LinearMap.range s.1.arrow.hom.toLinearMap).baseChange K) c
          (Submodule.tmul_mem_baseChange_of_mem (1 : K) ⟨y, rfl⟩)
        rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h2
      | add w₁ w₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    · rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨(1 : K) ⊗ₜ[R] y, rfl⟩
  have hsat : ∀ s : StrictSubobject (exactStructureWeakPhiModule K φ) M,
      ((LinearMap.range (F.map s.1.arrow).hom.toLinearMap :
          Submodule K (K ⊗[R] M.obj.carrier)).restrictScalars R).comap
        (TensorProduct.mk R K M.obj.carrier 1) =
        LinearMap.range s.1.arrow.hom.toLinearMap := by
    intro s; rw [hrange_bc s, ← isSaturatedSubmodule_def, isSaturatedSubmodule_iff_isCompl]
    obtain ⟨Q, p, hz_p, hconf⟩ := (ConflationClass.isInflation_iff
      (exactStructureWeakPhiModule K φ).toConflationClass _).mp s.2
    let S_Q : ShortComplex (WeakPhiModule R K φ) := ShortComplex.mk s.1.arrow p hz_p
    have hS' := (TauCeti.ExactStructure.abelian_conflation _).mp
      ((TauCeti.ExactStructure.fullSubcategory_conflation_iff
        (isExtensionClosed_isWeakPhiModuleProp K φ) S_Q).mp hconf)
    obtain ⟨hf, he, hg⟩ := shortExact_prePhi_linear hS'
    have : Module.Free (PowerSeries k)
        (S_Q.map (isWeakPhiModuleProp K φ).ι).X₃.carrier := Q.property.2.1
    obtain ⟨_, s_sec, _, hgs, _, _, htot, _⟩ := split_shortExact_of_free hf he hg
    refine ⟨LinearMap.range s_sec, isCompl_iff.mpr ⟨?_, ?_⟩⟩
    · rw [Submodule.disjoint_def]; rintro _ ⟨y, rfl⟩ ⟨q, hq_eq⟩
      have hq : q = 0 := by
        have h1 : p.hom.toLinearMap (s_sec q) = q := LinearMap.congr_fun hgs q
        rw [← h1, hq_eq]; exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
          (congrArg (isWeakPhiModuleProp K φ).ι.map hz_p)) y
      rw [← hq_eq, hq, map_zero]
    · rw [Submodule.codisjoint_iff_exists_add_eq]; intro m
      let sm : M.obj.carrier := s_sec (p.hom.toLinearMap m)
      have hdiff : m - sm ∈ LinearMap.range s.1.arrow.hom.toLinearMap := by
        change m - sm ∈ LinearMap.range (S_Q.map (isWeakPhiModuleProp K φ).ι).f.toLinearMap
        rw [← LinearMap.exact_iff.mp he, LinearMap.mem_ker, map_sub]
        change (S_Q.map (isWeakPhiModuleProp K φ).ι).g.toLinearMap m -
          ((S_Q.map (isWeakPhiModuleProp K φ).ι).g.toLinearMap.comp s_sec)
            ((S_Q.map (isWeakPhiModuleProp K φ).ι).g.toLinearMap m) = 0
        rw [hgs, LinearMap.id_apply, sub_self]
      exact ⟨m - sm, sm, hdiff, ⟨p.hom.toLinearMap m, rfl⟩, sub_add_cancel m sm⟩
  refine ⟨fun s₁ s₂ heq ↦ ?_, fun U ↦ ?_⟩
  · have : Mono (F.map s₁.1.arrow) := (ExactStructure.abelian_isInflation_iff _).mp
      (ExactStructure.IsConflationExact.map_isInflation (powerSeries_baseChange_exact k) s₁.2)
    have : Mono (F.map s₂.1.arrow) := (ExactStructure.abelian_isInflation_iff _).mp
      (ExactStructure.IsConflationExact.map_isInflation (powerSeries_baseChange_exact k) s₂.2)
    let hisoK : ((Subobject.mk (F.map s₁.1.arrow) : Subobject (F.obj M)) :
        PhiModuleK K φ_K) ≅
        ((Subobject.mk (F.map s₂.1.arrow) : Subobject (F.obj M)) : PhiModuleK K φ_K) :=
      eqToIso (congrArg (fun Z : Subobject (F.obj M) ↦ (Z : PhiModuleK K φ_K)) heq)
    let hiso1 := Subobject.underlyingIso (F.map s₁.1.arrow)
    let hiso2 := Subobject.underlyingIso (F.map s₂.1.arrow)
    have h1_arr : hiso1.inv ≫ (Subobject.mk (F.map s₁.1.arrow)).arrow = F.map s₁.1.arrow :=
      Subobject.underlyingIso_arrow (F.map s₁.1.arrow)
    have h2_arr : hiso2.inv ≫ (Subobject.mk (F.map s₂.1.arrow)).arrow = F.map s₂.1.arrow :=
      Subobject.underlyingIso_arrow (F.map s₂.1.arrow)
    have harr_eq : hisoK.inv ≫ (Subobject.mk (F.map s₁.1.arrow)).arrow =
        (Subobject.mk (F.map s₂.1.arrow)).arrow :=
      Subobject.arrow_congr _ _ heq.symm
    have harr_eq' : hisoK.hom ≫ (Subobject.mk (F.map s₂.1.arrow)).arrow =
        (Subobject.mk (F.map s₁.1.arrow)).arrow :=
      Subobject.arrow_congr _ _ heq
    have hstep2 : hiso2.hom ≫ F.map s₂.1.arrow =
        hisoK.inv ≫ (Subobject.mk (F.map s₁.1.arrow)).arrow :=
      (((Iso.inv_comp_eq hiso2).mp h2_arr).symm).trans harr_eq.symm
    have hstep1 : hiso1.hom ≫ F.map s₁.1.arrow =
        hisoK.hom ≫ (Subobject.mk (F.map s₂.1.arrow)).arrow :=
      (((Iso.inv_comp_eq hiso1).mp h1_arr).symm).trans harr_eq'.symm
    have hcomp : (hiso1.inv ≫ hisoK.hom ≫ hiso2.hom) ≫ F.map s₂.1.arrow = F.map s₁.1.arrow := by
      rw [Category.assoc, Category.assoc, hstep2, Iso.hom_inv_id_assoc, h1_arr]
    have hcomp' : (hiso2.inv ≫ hisoK.inv ≫ hiso1.hom) ≫ F.map s₁.1.arrow = F.map s₂.1.arrow := by
      rw [Category.assoc, Category.assoc, hstep1, Iso.inv_hom_id_assoc, h2_arr]
    have hrangeK : (LinearMap.range (F.map s₁.1.arrow).hom.toLinearMap :
          Submodule K (K ⊗[R] M.obj.carrier)) =
        (LinearMap.range (F.map s₂.1.arrow).hom.toLinearMap :
          Submodule K (K ⊗[R] M.obj.carrier)) := by
      ext x
      change (∃ z, (F.map s₁.1.arrow).hom.toLinearMap z = x) ↔
        (∃ z, (F.map s₂.1.arrow).hom.toLinearMap z = x)
      refine ⟨?_, ?_⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(hiso1.inv ≫ hisoK.hom ≫ hiso2.hom).hom.toLinearMap z,
          LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
            (congrArg (isPhiModuleKProp K φ_K).ι.map hcomp)) z⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(hiso2.inv ≫ hisoK.inv ≫ hiso1.hom).hom.toLinearMap z,
          LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
            (congrArg (isPhiModuleKProp K φ_K).ι.map hcomp')) z⟩
    have hrangeR : LinearMap.range s₁.1.arrow.hom.toLinearMap =
        LinearMap.range s₂.1.arrow.hom.toLinearMap := by
      rw [← hsat s₁, ← hsat s₂, hrangeK]
    have hinj1 : Function.Injective s₁.1.arrow.hom.toLinearMap :=
      (shortExact_prePhi_linear ((TauCeti.ExactStructure.abelian_conflation _).mp
        ((TauCeti.ExactStructure.fullSubcategory_conflation_iff
          (isExtensionClosed_isWeakPhiModuleProp K φ) _).mp
          (StrictSubobject.conflation s₁)))).1
    have hinj2 : Function.Injective s₂.1.arrow.hom.toLinearMap :=
      (shortExact_prePhi_linear ((TauCeti.ExactStructure.abelian_conflation _).mp
        ((TauCeti.ExactStructure.fullSubcategory_conflation_iff
          (isExtensionClosed_isWeakPhiModuleProp K φ) _).mp
          (StrictSubobject.conflation s₂)))).1
    let eLin : ((s₁.1 : WeakPhiModule R K φ)).obj.carrier ≃ₗ[R]
        ((s₂.1 : WeakPhiModule R K φ)).obj.carrier :=
      (LinearEquiv.ofInjective _ hinj1).trans
        ((LinearEquiv.ofEq _ _ hrangeR).trans (LinearEquiv.ofInjective _ hinj2).symm)
    have he_spec : ∀ x, s₂.1.arrow.hom.toLinearMap (eLin x) = s₁.1.arrow.hom.toLinearMap x :=
      fun x ↦ congrArg Subtype.val ((LinearEquiv.ofInjective _ hinj2).apply_symm_apply _)
    have hcomm_e : eLin.toLinearMap.comp
        ((s₁.1 : WeakPhiModule R K φ)).obj.phiMap =
        ((s₂.1 : WeakPhiModule R K φ)).obj.phiMap.comp
          (phiPullbackMap φ eLin.toLinearMap) := by
      apply phiPullback_hom_ext; intro c x; apply hinj2
      change s₂.1.arrow.hom.toLinearMap
          (eLin (((s₁.1 : WeakPhiModule R K φ)).obj.phiMap (phiTmul φ c x))) =
        s₂.1.arrow.hom.toLinearMap (((s₂.1 : WeakPhiModule R K φ)).obj.phiMap
          (phiPullbackMap φ eLin.toLinearMap (phiTmul φ c x)))
      rw [he_spec, PrePhiModuleHom.comm_apply s₁.1.arrow.hom c x, phiPullbackMap_tmul]
      exact ((PrePhiModuleHom.comm_apply s₂.1.arrow.hom c (eLin x)).trans
        (congrArg (fun z ↦ M.obj.phiMap (phiTmul φ c z)) (he_spec x))).symm
    let f_pre : ((s₁.1 : WeakPhiModule R K φ)).obj ⟶ ((s₂.1 : WeakPhiModule R K φ)).obj :=
      ⟨eLin.toLinearMap, hcomm_e⟩
    have : IsIso f_pre := (prePhiModule_isIso_iff_bijective f_pre).mpr eLin.bijective
    apply Subtype.ext; apply Subobject.eq_of_comm
      (ObjectProperty.isoMk (isWeakPhiModuleProp K φ) (asIso f_pre))
    apply (isWeakPhiModuleProp K φ).ι.map_injective
    apply PrePhiModuleHom.ext; apply LinearMap.ext; intro x
    have hmap_eq : ((isWeakPhiModuleProp K φ).ι.map
        ((ObjectProperty.isoMk (isWeakPhiModuleProp K φ) (asIso f_pre)).hom ≫
          s₂.1.arrow)).toLinearMap x = s₂.1.arrow.hom.toLinearMap (eLin x) := rfl
    exact hmap_eq.trans (he_spec x)
  · let UK : Submodule K (K ⊗[R] M.obj.carrier) := LinearMap.range U.arrow.hom.toLinearMap
    let N : Submodule R M.obj.carrier :=
      (UK.restrictScalars R).comap (TensorProduct.mk R K M.obj.carrier 1)
    have hN_sat : IsSaturatedSubmodule K N := by
      rw [isSaturatedSubmodule_def, comap_baseChange_eq_self UK]
    have hN_phi : ∀ {m : M.obj.carrier}, m ∈ N → M.obj.phiMap (phiTmul φ 1 m) ∈ N := by
      intro m hm
      obtain ⟨y, hy⟩ : ∃ y, U.arrow.hom.toLinearMap y = (1 : K) ⊗ₜ[R] m := hm
      refine ⟨(Subobject.underlying.obj U).obj.phiMap (phiTmul φ_K 1 y), ?_⟩
      have h1 := PrePhiModuleHom.comm_apply U.arrow.hom 1 y
      have h2 : (F.obj M).obj.phiMap (phiTmul φ_K 1 ((1 : K) ⊗ₜ[R] m)) =
          (1 : K) ⊗ₜ[R] M.obj.phiMap (phiTmul φ 1 m) := by
        change powerSeriesBaseChangeMap k M.obj (phiTmul φ_K 1 ((1 : K) ⊗ₜ[R] m)) = _
        rw [powerSeriesBaseChangeMap_tmul k M.obj 1 1 m]; simp; rfl
      rw [hy, h2] at h1; exact h1
    let N_pre : PrePhiModule R φ :=
      { carrier := N
        phiMap := phiSemilinearLift φ
          { toFun := fun n ↦ ⟨M.obj.phiMap (phiTmul φ 1 n.1), hN_phi n.2⟩
            map_add' := fun _ _ ↦ Subtype.ext (by simp [phiTmul_add])
            map_smul' := fun c n ↦ Subtype.ext (by
              change M.obj.phiMap (phiTmul φ 1 (c • n.1)) =
                φ c • M.obj.phiMap (phiTmul φ 1 n.1)
              rw [phiPullback_tmul_smul, map_smul]) } }
    let i_pre : N_pre ⟶ M.obj :=
      ⟨N.subtype, by
        apply phiPullback_hom_ext; intro c n
        have hc : phiTmul φ c n = (PhiBase.ringEquiv φ).symm c • phiTmul φ 1 n :=
          phiTmul_smul_base _ _ _
        have hc' : phiTmul φ c n.1 = (PhiBase.ringEquiv φ).symm c • phiTmul φ 1 n.1 :=
          phiTmul_smul_base _ _ _
        change N.subtype (N_pre.phiMap (phiTmul φ c n)) =
          M.obj.phiMap (phiPullbackMap φ N.subtype (phiTmul φ c n))
        rw [phiPullbackMap_tmul, Submodule.coe_subtype, hc, hc', map_smul, map_smul,
          Submodule.coe_smul]
        congr 1; dsimp [N_pre]
        exact congrArg Subtype.val (phiSemilinearLift_tmul_one φ _ n)⟩
    obtain ⟨hN_fin, hN_free⟩ := isSaturatedSubmodule_finite_free hN_sat
    have hQ_tf : Module.IsTorsionFree R (M.obj.carrier ⧸ N) := by
      refine ⟨fun r hr x y hxy ↦ ?_⟩
      obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective N x
      obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective N y
      dsimp only at hxy
      rw [← sub_eq_zero, ← smul_sub, ← Submodule.Quotient.mk_sub,
        ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hxy
      exact (Submodule.Quotient.eq N).mpr
        ((isSaturatedSubmodule_iff_mem_of_smul_mem N).mp hN_sat r (m₁ - m₂) hr.ne_zero hxy)
    have hQ_free : Module.Free R (M.obj.carrier ⧸ N) := free_of_fg_torsionFree_of_isBezout
    obtain ⟨p, s, hpf, hgs, _, _, _, _⟩ := split_shortExact_of_free
      (Submodule.subtype_injective N) (LinearMap.exact_subtype_mkQ N) (Submodule.mkQ_surjective N)
    let fK := LinearMap.baseChange K N.subtype
    let pK := LinearMap.baseChange K p
    have hfK_inj : Function.Injective fK := by
      refine Function.HasLeftInverse.injective ⟨pK, fun w ↦ ?_⟩
      exact LinearMap.congr_fun (by rw [← LinearMap.baseChange_comp, hpf,
        LinearMap.baseChange_id] : pK.comp fK = LinearMap.id) w
    have hfK_range : LinearMap.range fK = UK := by
      rw [← comap_baseChange_eq_self UK]; refine le_antisymm ?_ ?_
      · rintro _ ⟨w, rfl⟩
        induction w using TensorProduct.inductionOn with
        | tmul c n =>
          change c ⊗ₜ[R] (n : M.obj.carrier) ∈ Submodule.baseChange K N
          rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul']
          exact Submodule.smul_mem _ c (Submodule.tmul_mem_baseChange_of_mem _ n.2)
        | add w₁ w₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      · rw [Submodule.baseChange_eq_span, Submodule.span_le]
        rintro _ ⟨m, hm, rfl⟩; exact ⟨(1 : K) ⊗ₜ[R] (⟨m, hm⟩ : N_pre.carrier), rfl⟩
    have hU_inj : Function.Injective U.arrow.hom.toLinearMap := by
      have : Mono U.arrow := inferInstance
      let kU : PhiModuleK K φ_K := ⟨prePhiKernel U.arrow.hom,
        isPhiModuleKProp_prePhiKernel (Subobject.underlying.obj U).property U.arrow.hom⟩
      have hk_zero : ({ hom := prePhiKernelι U.arrow.hom } : kU ⟶ Subobject.underlying.obj U) =
          ({ hom := 0 } : kU ⟶ Subobject.underlying.obj U) :=
        (cancel_mono U.arrow).mp (isPhiModuleKProp_prePhiKernelι_zero U.arrow)
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
        (congrArg (isPhiModuleKProp K φ_K).ι.map hk_zero)) ⟨x, hx⟩
    let eU : (K ⊗[R] N_pre) ≃ₗ[K] (Subobject.underlying.obj U).obj.carrier :=
      linearEquivOfRangeEq fK hfK_inj U.arrow.hom.toLinearMap hU_inj hfK_range
    have heU_spec : ∀ w, U.arrow.hom.toLinearMap (eU w) = fK w :=
      linearEquivOfRangeEq_apply fK hfK_inj U.arrow.hom.toLinearMap hU_inj hfK_range
    let i_bc := prePhiBaseChangeHom k i_pre
    have hN_isog : IsIsogeny K N_pre.phiMap := by
      rw [← powerSeriesBaseChangeMap_bijective_iff k N_pre]
      exact prePhiBijectiveOfFactor i_bc U.arrow.hom hU_inj eU
        heU_spec (Subobject.underlying.obj U).property.2
    let Q_pre := prePhiCokernel i_pre
    have hQ_free' : Module.Free R Q_pre.carrier := by
      change Module.Free R (M.obj.carrier ⧸ LinearMap.range N.subtype)
      rw [Submodule.range_subtype]; exact hQ_free
    have hQ_isog : IsIsogeny K Q_pre.phiMap := by
      rw [← powerSeriesBaseChangeMap_bijective_iff k Q_pre]
      let gK : K ⊗[R] M.obj.carrier →ₗ[K] K ⊗[R] Q_pre.carrier :=
        LinearMap.baseChange K (prePhiCokernelπ i_pre).toLinearMap
      let s' : Q_pre.carrier →ₗ[R] M.obj.carrier :=
        s.comp (Submodule.quotEquivOfEq _ _ (Submodule.range_subtype N)).toLinearMap
      have hgs' : (prePhiCokernelπ i_pre).toLinearMap.comp s' = LinearMap.id := by
        apply LinearMap.ext; intro q
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range N.subtype) q
        have hm : N.mkQ (s (Submodule.Quotient.mk m)) = N.mkQ m :=
          LinearMap.congr_fun hgs (Submodule.Quotient.mk m)
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hm
        have hm' : s (Submodule.Quotient.mk m) - m ∈ LinearMap.range N.subtype := by
          rw [Submodule.range_subtype N]; exact hm
        exact (Submodule.Quotient.eq (LinearMap.range N.subtype)).mpr hm'
      let sK : K ⊗[R] Q_pre.carrier →ₗ[K] K ⊗[R] M.obj.carrier := LinearMap.baseChange K s'
      have hgsK : gK.comp sK = LinearMap.id := by
        rw [← LinearMap.baseChange_comp, hgs', LinearMap.baseChange_id]
      let g_bc := prePhiBaseChangeHom k (prePhiCokernelπ i_pre)
      have : FiniteDimensional K (K ⊗[R] Q_pre.carrier) := inferInstance
      exact prePhiBijectiveOfSplitEpi g_bc sK hgsK (F.obj M).property.2.2
    let N_weak : WeakPhiModule R K φ := ⟨N_pre, ⟨hN_fin, hN_free, hN_isog⟩⟩
    let Q_weak : WeakPhiModule R K φ := ⟨Q_pre, ⟨inferInstance, hQ_free', hQ_isog⟩⟩
    let S_ext : ShortComplex (WeakPhiModule R K φ) :=
      ShortComplex.mk ({ hom := i_pre } : N_weak ⟶ M)
        ({ hom := prePhiCokernelπ i_pre } : M ⟶ Q_weak)
        ((isWeakPhiModuleProp K φ).ι.map_injective
          (PrePhiModuleHom.ext (LinearMap.ext fun n ↦
            (Submodule.Quotient.mk_eq_zero _).mpr ⟨n, rfl⟩)))
    have hS_conf : (exactStructureWeakPhiModule K φ).Conflation S_ext := by
      refine (TauCeti.ExactStructure.fullSubcategory_conflation_iff
        (isExtensionClosed_isWeakPhiModuleProp K φ) S_ext).mpr
        ((TauCeti.ExactStructure.abelian_conflation _).mpr ?_)
      have hmono_i : Mono i_pre := by
        rw [Preadditive.mono_iff_cancel_zero]; intro W h hh
        apply PrePhiModuleHom.ext; apply LinearMap.ext; intro w
        exact Subtype.ext (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hh) w)
      have hepi_p : Epi (prePhiCokernelπ i_pre) := by
        rw [Preadditive.epi_iff_cancel_zero]; intro Z h hh
        apply PrePhiModuleHom.ext; apply LinearMap.ext; intro q
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range N.subtype) q
        exact LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hh) m
      have hlim_i : IsLimit (KernelFork.ofι (S_ext.map (isWeakPhiModuleProp K φ).ι).f
          (S_ext.map (isWeakPhiModuleProp K φ).ι).zero) :=
        KernelFork.IsLimit.ofι i_pre
          (PrePhiModuleHom.ext (LinearMap.ext fun n ↦
            (Submodule.Quotient.mk_eq_zero (LinearMap.range N.subtype)).mpr ⟨n, rfl⟩))
          (fun {W} h hh ↦
            ⟨{ toFun := fun w ↦ ⟨h.toLinearMap w,
                 (Submodule.range_subtype N) ▸
                   (Submodule.Quotient.mk_eq_zero (LinearMap.range N.subtype)).mp
                     (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hh) w)⟩
               map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
               map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }, by
              apply phiPullback_hom_ext; intro c w; apply Subtype.ext
              exact (PrePhiModuleHom.comm_apply h c w).trans (PrePhiModuleHom.comm_apply i_pre c
                (⟨h.toLinearMap w, (Submodule.range_subtype N) ▸
                  (Submodule.Quotient.mk_eq_zero (LinearMap.range N.subtype)).mp
                    (LinearMap.congr_fun
                      (congrArg PrePhiModuleHom.toLinearMap hh) w)⟩ : N_pre)).symm⟩)
          (fun _ _ ↦ PrePhiModuleHom.ext (LinearMap.ext fun _ ↦ rfl))
          (fun {W} h _ u hu ↦ PrePhiModuleHom.ext (LinearMap.ext fun w ↦ Subtype.ext
            (LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap hu) w)))
      exact { exact := (S_ext.map (isWeakPhiModuleProp K φ).ι).exact_of_f_is_kernel hlim_i,
              mono_f := hmono_i, epi_g := hepi_p }
    have hmono_S : Mono S_ext.f :=
      ((exactStructureWeakPhiModule K φ).isKernelCokernelPair _ hS_conf).mono_f
    let s_sub : StrictSubobject (exactStructureWeakPhiModule K φ) M :=
      ⟨Subobject.mk S_ext.f, (isStrictSubobject_mk_iff _ S_ext.f).mpr
        ((exactStructureWeakPhiModule K φ).isInflation_f hS_conf)⟩
    have : Mono (F.map s_sub.1.arrow) :=
      (ExactStructure.abelian_isInflation_iff _).mp
        (ExactStructure.IsConflationExact.map_isInflation
          (powerSeries_baseChange_exact k) s_sub.2)
    let f_eU : (F.obj N_weak).obj ⟶ (Subobject.underlying.obj U).obj :=
      ⟨eU.toLinearMap, prePhiEquivOfFactor_comm i_bc U.arrow.hom hU_inj eU heU_spec⟩
    have : IsIso f_eU := (prePhiModule_isIso_iff_bijective f_eU).mpr eU.bijective
    refine ⟨s_sub, ?_⟩
    let hisoU := Subobject.underlyingIso (F.map s_sub.1.arrow)
    apply Subobject.eq_of_comm (hisoU ≪≫ (F.mapIso (Subobject.underlyingIso S_ext.f)) ≪≫
      (ObjectProperty.isoMk (isPhiModuleKProp K φ_K) (asIso f_eU)))
    calc (hisoU ≪≫ (F.mapIso (Subobject.underlyingIso S_ext.f)) ≪≫
            (ObjectProperty.isoMk (isPhiModuleKProp K φ_K) (asIso f_eU))).hom ≫ U.arrow
      _ = hisoU.hom ≫ F.map (Subobject.underlyingIso S_ext.f).hom ≫
            ((ObjectProperty.isoMk (isPhiModuleKProp K φ_K) (asIso f_eU)).hom ≫ U.arrow) := by
          simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
      _ = hisoU.hom ≫ F.map (Subobject.underlyingIso S_ext.f).hom ≫ F.map S_ext.f := by
          congr 2; apply (isPhiModuleKProp K φ_K).ι.map_injective
          apply PrePhiModuleHom.ext; apply LinearMap.ext; intro z; exact heU_spec z
      _ = hisoU.hom ≫ F.map s_sub.1.arrow := by
          rw [← F.map_comp]; congr 2
          exact ((Iso.inv_comp_eq (Subobject.underlyingIso S_ext.f)).mp
            (Subobject.underlyingIso_arrow S_ext.f)).symm
      _ = (Subobject.mk (F.map s_sub.1.arrow)).arrow :=
          ((Iso.inv_comp_eq hisoU).mp (Subobject.underlyingIso_arrow (F.map s_sub.1.arrow))).symm

private lemma powerSeries_detPhiM_map_eq (k : Type u) [Field k]
    {M N : PrePhiModule (PowerSeries k) (powerSeriesStdPhi k)}
    (g : M ⟶ N) {d : ℕ} (bM : Module.Basis (Fin d) (PowerSeries k) M)
    (bN : Module.Basis (Fin d) (PowerSeries k) N) :
    (LinearMap.toMatrix bM bN g.toLinearMap).det * detPhiM (powerSeriesStdPhi k) bM M.phiMap =
      detPhiM (powerSeriesStdPhi k) bN N.phiMap *
        powerSeriesStdPhi k (LinearMap.toMatrix bM bN g.toLinearMap).det := by
  let φ := powerSeriesStdPhi k
  let A : Matrix (Fin d) (Fin d) (PowerSeries k) := LinearMap.toMatrix bM bN g.toLinearMap
  have hmat : A * phiMatrix φ bM bM M.phiMap = phiMatrix φ bN bN N.phiMap * A.map φ := by
    ext i j
    simp only [A, phiMatrix_def, Matrix.mul_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
      phiPullbackBasis_apply]
    have hcomm := PrePhiModuleHom.comm_apply g 1 (bM j)
    have h1 :
        ∑ l, bN.repr (g.toLinearMap (bM l)) i * bM.repr (M.phiMap (phiTmul φ 1 (bM j))) l =
          bN.repr (g.toLinearMap (M.phiMap (phiTmul φ 1 (bM j)))) i := by
      have hs := congrArg (fun v ↦ bN.repr (g.toLinearMap v) i)
        (bM.sum_repr (M.phiMap (phiTmul φ 1 (bM j))))
      simp only [map_sum, map_smul] at hs
      change (Finsupp.applyAddHom i : (Fin d →₀ PowerSeries k) →+ PowerSeries k) _ = _ at hs
      rw [map_sum] at hs
      simp only [Finsupp.applyAddHom_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hs
      exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans hs
    have h2 :
        ∑ l, bN.repr (N.phiMap (phiTmul φ 1 (bN l))) i * φ (bN.repr (g.toLinearMap (bM j)) l) =
          bN.repr (N.phiMap (phiTmul φ 1 (g.toLinearMap (bM j)))) i := by
      have hs := congrArg (fun v ↦ bN.repr (N.phiMap (phiTmul φ 1 v)) i)
        (bN.sum_repr (g.toLinearMap (bM j)))
      have htsum : ∀ (s : Finset (Fin d)) (f : Fin d → N),
          phiTmul φ 1 (∑ l ∈ s, f l) = ∑ l ∈ s, phiTmul φ 1 (f l) := fun s f ↦ by
        induction s using Finset.cons_induction with
        | empty => simp [phiTmul_zero]
        | cons a s ha ih => simp [Finset.sum_insert ha, phiTmul_add, ih]
      rw [htsum] at hs
      simp only [map_sum, phiPullback_tmul_smul, map_smul] at hs
      change (Finsupp.applyAddHom i : (Fin d →₀ PowerSeries k) →+ PowerSeries k) _ = _ at hs
      rw [map_sum] at hs
      simp only [Finsupp.applyAddHom_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hs
      exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans hs
    rw [h1, h2, hcomm]
  have hmap : (A.map φ).det = φ A.det := (RingHom.map_det φ A).symm
  rw [detPhiM_def, detPhiM_def, ← Matrix.det_mul, hmat, Matrix.det_mul, hmap]

/-- Chosen `k⟦X⟧`-basis of a weak `φ`-module over `k⟦X⟧`. -/
noncomputable def weakPhiFinBasis (k : Type u) [Field k]
    (M : WeakPhiModule (PowerSeries k) (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)) :
    Module.Basis (Fin (Module.finrank (PowerSeries k) M.obj.carrier))
      (PowerSeries k) M.obj.carrier :=
  have : Module.Finite (PowerSeries k) M.obj.carrier := M.property.1
  have : Module.Free (PowerSeries k) M.obj.carrier := M.property.2.1
  Module.finBasis (PowerSeries k) M.obj.carrier

private lemma powerSeries_order_formula (k : Type u) [Field k]
    {M N : WeakPhiModule (PowerSeries k) (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)}
    (g : M ⟶ N) (hg : IsIso ((weakPhiBaseChangeFunctor k).map g)) :
    ∃ hd : Module.finrank (PowerSeries k) N.obj.carrier =
        Module.finrank (PowerSeries k) M.obj.carrier,
      (detPhiM (powerSeriesStdPhi k) (weakPhiFinBasis k M) M.obj.phiMap).order.toNat =
        (detPhiM (powerSeriesStdPhi k) (weakPhiFinBasis k N) N.obj.phiMap).order.toNat +
          (LinearMap.toMatrix (weakPhiFinBasis k M)
            ((weakPhiFinBasis k N).reindex (finCongr hd))
            g.hom.toLinearMap).det.order.toNat ∧
        (LinearMap.toMatrix (weakPhiFinBasis k M)
          ((weakPhiFinBasis k N).reindex (finCongr hd))
          g.hom.toLinearMap).det ≠ 0 := by
  let φ := powerSeriesStdPhi k
  have : Module.Finite (PowerSeries k) M.obj.carrier := M.property.1
  have : Module.Free (PowerSeries k) M.obj.carrier := M.property.2.1
  have : Module.Finite (PowerSeries k) N.obj.carrier := N.property.1
  have : Module.Free (PowerSeries k) N.obj.carrier := N.property.2.1
  have hbijK : Function.Bijective
      (LinearMap.baseChange (FractionRing (PowerSeries k)) g.hom.toLinearMap) :=
    (prePhiModule_isIso_iff_bijective ((weakPhiBaseChangeFunctor k).map g).hom).mp
      (Functor.map_isIso (isPhiModuleKProp (FractionRing (PowerSeries k)) _).ι
        ((weakPhiBaseChangeFunctor k).map g))
  have hfrK : Module.finrank (PowerSeries k) N.obj.carrier =
      Module.finrank (PowerSeries k) M.obj.carrier := by
    have h := (LinearEquiv.ofBijective _ hbijK).finrank_eq.symm
    rwa [Module.finrank_baseChange, Module.finrank_baseChange] at h
  let bM := weakPhiFinBasis k M
  let bN := (weakPhiFinBasis k N).reindex (finCongr hfrK)
  let A := LinearMap.toMatrix bM bN g.hom.toLinearMap
  have hmatK : LinearMap.toMatrix (bM.baseChange (FractionRing (PowerSeries k)))
      (bN.baseChange (FractionRing (PowerSeries k)))
      (LinearMap.baseChange (FractionRing (PowerSeries k)) g.hom.toLinearMap) =
      A.map (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) := by
    ext i j; simp [A, LinearMap.toMatrix_apply, LinearMap.baseChange_tmul,
      Algebra.algebraMap_eq_smul_one]
  have hdetA_ne : A.det ≠ 0 := by
    have hu := (linearMap_bijective_iff_isUnit_toMatrix
      (bM.baseChange (FractionRing (PowerSeries k)))
      (bN.baseChange (FractionRing (PowerSeries k)))
      (LinearMap.baseChange (FractionRing (PowerSeries k)) g.hom.toLinearMap)).mp hbijK
    rw [hmatK, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu
    have hmap : (A.map (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)))).det =
        algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) A.det :=
      (RingHom.map_det (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) A).symm
    rw [hmap, ne_eq, map_eq_zero_iff (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)))
      (IsFractionRing.injective (PowerSeries k) (FractionRing (PowerSeries k)))] at hu
    exact hu
  have hdetM_ne : detPhiM φ bM M.obj.phiMap ≠ 0 :=
    (isIsogeny_iff_detPhiM_ne_zero (FractionRing (PowerSeries k)) φ bM M.obj.phiMap).mp
      M.property.2.2
  have hdetN_ne : detPhiM φ bN N.obj.phiMap ≠ 0 :=
    (isIsogeny_iff_detPhiM_ne_zero (FractionRing (PowerSeries k)) φ bN N.obj.phiMap).mp
      N.property.2.2
  have hord := congrArg PowerSeries.order (powerSeries_detPhiM_map_eq k g.hom bM bN)
  rw [PowerSeries.order_mul, PowerSeries.order_mul,
    show φ A.det = PowerSeries.expand 2 (by decide) A.det from rfl,
    PowerSeries.order_expand, nsmul_eq_mul,
    ← PowerSeries.coe_toNat_order hdetA_ne, ← PowerSeries.coe_toNat_order hdetM_ne,
    ← PowerSeries.coe_toNat_order hdetN_ne, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_add] at hord
  have hnat : A.det.order.toNat + (detPhiM φ bM M.obj.phiMap).order.toNat =
      (detPhiM φ bN N.obj.phiMap).order.toNat + 2 * A.det.order.toNat := by exact_mod_cast hord
  have hsub : phiMatrix φ bN bN N.obj.phiMap =
      (phiMatrix φ (weakPhiFinBasis k N) (weakPhiFinBasis k N) N.obj.phiMap).submatrix
        (finCongr hfrK).symm (finCongr hfrK).symm := by
    ext i j; simp [bN, phiMatrix_def, LinearMap.toMatrix_apply, phiPullbackBasis_apply]
  have hdetN_eq : detPhiM φ bN N.obj.phiMap =
      detPhiM φ (weakPhiFinBasis k N) N.obj.phiMap := by
    rw [detPhiM_def, hsub, Matrix.det_submatrix_equiv_self]; rfl
  refine ⟨hfrK, ?_, hdetA_ne⟩
  change (detPhiM φ bM M.obj.phiMap).order.toNat =
    (detPhiM φ (weakPhiFinBasis k N) N.obj.phiMap).order.toNat + A.det.order.toNat
  rw [← hdetN_eq]; omega

/-- Harder–Narasimhan data on weak `φ`-modules over `k⟦X⟧` with `rk = dim_K(K ⊗ -)` and
`deg(M) = -ord_X(det(φ_M))` `(7.7)`, `(8.11)`. -/
def hnCategoryDataPowerSeriesWeak (k : Type u) [Field k] :
    HNCategoryData
      (exactStructureWeakPhiModule (FractionRing (PowerSeries k)) (powerSeriesStdPhi k))
      (PhiModuleK (FractionRing (PowerSeries k))
        (extendFractionRingHom (FractionRing (PowerSeries k))
          (powerSeriesStdPhi k) (powerSeriesStdPhi_injective k)))
      (weakPhiBaseChangeFunctor k) ℤ where
  exact_F := powerSeries_baseChange_exact k
  strictSubobjectBijective := powerSeries_strictSubobjectBijective k
  rk M' := Module.finrank (FractionRing (PowerSeries k)) M'.obj
  rk_of_iso e := (prePhiIsoToLinearEquiv ((isPhiModuleKProp _ _).ι.mapIso e)).finrank_eq
  rk_add_of_shortExact hS := phiModuleK_finrank_add_of_shortExact hS
  rk_eq_zero_iff M' := by
    have : FiniteDimensional (FractionRing (PowerSeries k)) M'.obj.carrier := M'.property.1
    rw [Module.finrank_zero_iff]
    refine ⟨fun hsub ↦ ?_, fun hz ↦ ?_⟩
    · have h0 : ∀ x : M'.obj.carrier, x = 0 := fun x ↦ hsub.elim x 0
      exact ⟨fun N ↦ ⟨⟨{ hom := 0 }⟩,
          fun f ↦ (isPhiModuleKProp _ _).ι.map_injective (PrePhiModuleHom.ext (LinearMap.ext
            fun x ↦ by rw [h0 x, map_zero]; rfl))⟩,
        fun N ↦ ⟨⟨{ hom := 0 }⟩,
          fun f ↦ (isPhiModuleKProp _ _).ι.map_injective (PrePhiModuleHom.ext (LinearMap.ext
            fun x ↦ (h0 _ : ((isPhiModuleKProp _ _).ι.map f).toLinearMap x = 0)))⟩⟩
    · have hx0 : ∀ x : M'.obj.carrier, x = 0 := fun x ↦
        LinearMap.congr_fun (congrArg PrePhiModuleHom.toLinearMap
          (congrArg (isPhiModuleKProp _ _).ι.map (hz.eq_of_src (𝟙 M') 0))) x
      exact ⟨fun x y ↦ (hx0 x).trans (hx0 y).symm⟩
  deg M := -((detPhiM (powerSeriesStdPhi k) (weakPhiFinBasis k M) M.obj.phiMap).order.toNat : ℤ)
  deg_of_iso {M N} e := by
    have : IsIso ((weakPhiBaseChangeFunctor k).map e.hom) := inferInstance
    obtain ⟨hd, hord, _⟩ := powerSeries_order_formula k e.hom this
    let A := LinearMap.toMatrix (weakPhiFinBasis k M)
      ((weakPhiFinBasis k N).reindex (finCongr hd)) e.hom.hom.toLinearMap
    have hbij : Function.Bijective e.hom.hom.toLinearMap :=
      (prePhiModule_isIso_iff_bijective ((isWeakPhiModuleProp _ _).ι.mapIso e).hom).mp inferInstance
    have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
      ((linearMap_bijective_iff_isUnit_toMatrix _ _ _).mp hbij)
    have hord0 : A.det.order.toNat = 0 := by
      have h0 : A.det.order = 0 := by
        by_contra hne
        exact (PowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero
          (PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp (Order.one_le_iff_ne_zero.mpr hne))
      simp [h0]
    dsimp [A] at hord0; omega
  deg_add_of_conflation {S} hS := by
    let φ := powerSeriesStdPhi k
    have hS' := (TauCeti.ExactStructure.abelian_conflation _).mp
      ((TauCeti.ExactStructure.fullSubcategory_conflation_iff
        (isExtensionClosed_isWeakPhiModuleProp (FractionRing (PowerSeries k)) φ) S).mp hS)
    obtain ⟨hf, he, hg⟩ := shortExact_prePhi_linear hS'
    have : Module.Finite (PowerSeries k) S.X₁.obj.carrier := S.X₁.property.1
    have : Module.Free (PowerSeries k) S.X₁.obj.carrier := S.X₁.property.2.1
    have : Module.Finite (PowerSeries k) S.X₂.obj.carrier := S.X₂.property.1
    have : Module.Free (PowerSeries k) S.X₂.obj.carrier := S.X₂.property.2.1
    have : Module.Finite (PowerSeries k) S.X₃.obj.carrier := S.X₃.property.1
    have : Module.Free (PowerSeries k)
        (S.map (isWeakPhiModuleProp (FractionRing (PowerSeries k)) φ).ι).X₃.carrier :=
      S.X₃.property.2.1
    obtain ⟨r, s, hrf, hgs, hgf, hrs, htot, _⟩ := split_shortExact_of_free hf he hg
    obtain ⟨u, hu⟩ := detPhiM_mul_of_split φ (weakPhiFinBasis k S.X₁)
      (weakPhiFinBasis k S.X₂) (weakPhiFinBasis k S.X₃)
      S.f.hom.toLinearMap S.g.hom.toLinearMap r s hrf hgs hgf hrs htot
      S.X₁.obj.phiMap S.X₂.obj.phiMap S.X₃.obj.phiMap S.f.hom.comm S.g.hom.comm
    have hu_ord : u.val.order = 0 := by
      by_contra hne
      exact (PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit).ne_zero
        (PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp (Order.one_le_iff_ne_zero.mpr hne))
    have hφu_ord : (φ u.val).order = 0 := by
      rw [show φ u.val = PowerSeries.expand 2 (by decide) u.val from rfl,
        PowerSeries.order_expand, hu_ord, smul_zero]
    have hd1 : detPhiM φ (weakPhiFinBasis k S.X₁) S.X₁.obj.phiMap ≠ 0 :=
      (isIsogeny_iff_detPhiM_ne_zero (FractionRing (PowerSeries k)) φ _ _).mp S.X₁.property.2.2
    have hd2 : detPhiM φ (weakPhiFinBasis k S.X₂) S.X₂.obj.phiMap ≠ 0 :=
      (isIsogeny_iff_detPhiM_ne_zero (FractionRing (PowerSeries k)) φ _ _).mp S.X₂.property.2.2
    have hd3 : detPhiM φ (weakPhiFinBasis k S.X₃) S.X₃.obj.phiMap ≠ 0 :=
      (isIsogeny_iff_detPhiM_ne_zero (FractionRing (PowerSeries k)) φ _ _).mp S.X₃.property.2.2
    have hord := congrArg PowerSeries.order hu
    rw [PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_mul, hu_ord, hφu_ord,
      add_zero, zero_add, ← PowerSeries.coe_toNat_order hd1, ← PowerSeries.coe_toNat_order hd2,
      ← PowerSeries.coe_toNat_order hd3, ← Nat.cast_add] at hord
    have hnat : (detPhiM φ (weakPhiFinBasis k S.X₂) S.X₂.obj.phiMap).order.toNat =
        (detPhiM φ (weakPhiFinBasis k S.X₁) S.X₁.obj.phiMap).order.toNat +
        (detPhiM φ (weakPhiFinBasis k S.X₃) S.X₃.obj.phiMap).order.toNat := by exact_mod_cast hord
    change -((detPhiM φ (weakPhiFinBasis k S.X₂) S.X₂.obj.phiMap).order.toNat : ℤ) =
      -((detPhiM φ (weakPhiFinBasis k S.X₁) S.X₁.obj.phiMap).order.toNat : ℤ) +
      -((detPhiM φ (weakPhiFinBasis k S.X₃) S.X₃.obj.phiMap).order.toNat : ℤ)
    omega
  deg_le_of_isIso_map {M N} g hg := by
    obtain ⟨_, hord, _⟩ := powerSeries_order_formula k g hg; omega
  deg_eq_iff_isIso_of_isIso_map {M N} g hg := by
    obtain ⟨hd, hord, hdetA_ne⟩ := powerSeries_order_formula k g hg
    let bM := weakPhiFinBasis k M; let bN := (weakPhiFinBasis k N).reindex (finCongr hd)
    let A := LinearMap.toMatrix bM bN g.hom.toLinearMap
    have hord_iff : A.det.order.toNat = 0 ↔ IsUnit A.det := by
      refine ⟨fun h0 ↦ ?_, fun hu ↦ ?_⟩
      · have hord0 : A.det.order = 0 := by rw [← PowerSeries.coe_toNat_order hdetA_ne, h0]; rfl
        rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, ne_eq,
          ← PowerSeries.one_le_order_iff_constCoeff_eq_zero, hord0]; decide
      · have h0 : A.det.order = 0 := by
          by_contra hne
          exact (PowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero
            (PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp (Order.one_le_iff_ne_zero.mpr hne))
        simp [h0]
    have hiso_iff : IsUnit A.det ↔ IsIso g := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← linearMap_bijective_iff_isUnit_toMatrix bM bN,
        ← prePhiModule_isIso_iff_bijective g.hom]
      exact ⟨fun h ↦ by
          have : IsIso ((isWeakPhiModuleProp _ _).ι.map g) := h
          exact isIso_of_fully_faithful (isWeakPhiModuleProp _ _).ι g,
        fun h ↦ inferInstance⟩
    dsimp [A, bM, bN] at hord_iff; rw [← hiso_iff, ← hord_iff]; omega

/-- Rank and degree of `L(a)` on `hnCategoryDataPowerSeriesWeak`: `rk(L(a)) = 1`, `deg(L(a)) = -a`,
and `μ(L(a)) = -a • ofVal ℤ 1` `(7.7)`. -/
theorem rankOnePowerSeriesPhiModule_slope (k : Type u) [Field k] (a : ℕ) :
    (hnCategoryDataPowerSeriesWeak k).objRank (rankOnePowerSeriesPhiModule k a) = 1 ∧
      (hnCategoryDataPowerSeriesWeak k).deg (rankOnePowerSeriesPhiModule k a) = -(a : ℤ) ∧
      (hnCategoryDataPowerSeriesWeak k).slope (rankOnePowerSeriesPhiModule k a) =
        -(a : ℚ) • SlopeSpace.ofVal ℤ 1 := by
  let φ := powerSeriesStdPhi k
  let L := rankOnePowerSeriesPhiModule k a
  have hrk : (hnCategoryDataPowerSeriesWeak k).objRank L = 1 := by
    have : Module.Free (PowerSeries k) L.obj.carrier := L.property.2.1
    have h1 : Module.finrank (FractionRing (PowerSeries k))
        (FractionRing (PowerSeries k) ⊗[PowerSeries k] L.obj.carrier) = 1 := by
      rw [Module.finrank_baseChange]
      dsimp only [L, rankOnePowerSeriesPhiModule, rankOnePowerSeriesPrePhi]
      exact Module.finrank_self (PowerSeries k)
    exact h1
  have hdeg : (hnCategoryDataPowerSeriesWeak k).deg L = -(a : ℤ) := by
    have hdeg_def : (hnCategoryDataPowerSeriesWeak k).deg L =
        -((detPhiM (powerSeriesStdPhi k) (weakPhiFinBasis k L) L.obj.phiMap).order.toNat : ℤ) :=
      rfl
    rw [hdeg_def]
    have hfr1 : Module.finrank (PowerSeries k) L.obj.carrier = 1 :=
      Module.finrank_self (PowerSeries k)
    let b0 : Module.Basis (Fin 1) (PowerSeries k) L.obj.carrier :=
      (weakPhiFinBasis k L).reindex (finCongr hfr1)
    let v : PowerSeries k := b0 0
    have hv_unit : IsUnit v := by
      let oneL : L.obj.carrier := (1 : PowerSeries k)
      have hsum := b0.sum_repr oneL
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
      exact isUnit_iff_exists_inv'.mpr ⟨b0.repr oneL 0, hsum⟩
    have hv_ord : v.order = 0 := by
      by_contra hne
      exact (PowerSeries.isUnit_iff_constantCoeff.mp hv_unit).ne_zero
        (PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp (Order.one_le_iff_ne_zero.mpr hne))
    have hφv_ord : (φ v).order = 0 := by
      rw [show φ v = PowerSeries.expand 2 (by decide) v from rfl,
        PowerSeries.order_expand, hv_ord, smul_zero]
    have h_eq1 : (L.obj.phiMap (phiTmul φ 1 (b0 0)) : PowerSeries k) =
        detPhiM φ b0 L.obj.phiMap * v := by
      have hsum := b0.sum_repr (L.obj.phiMap (phiTmul φ 1 (b0 0)))
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
      have hdet : b0.repr (L.obj.phiMap (phiTmul φ 1 (b0 0))) 0 = detPhiM φ b0 L.obj.phiMap := by
        rw [detPhiM_def, Matrix.det_fin_one, phiMatrix_def, LinearMap.toMatrix_apply,
          phiPullbackBasis_apply]
      rw [hdet] at hsum; exact hsum.symm
    have h_eq2 : (L.obj.phiMap (phiTmul φ 1 (b0 0)) : PowerSeries k) = PowerSeries.X ^ a * φ v :=
      one_mul (PowerSeries.X ^ a * φ v)
    have hdet0_ne : detPhiM φ b0 L.obj.phiMap ≠ 0 :=
      (isIsogeny_iff_detPhiM_ne_zero (FractionRing (PowerSeries k)) φ b0
        L.obj.phiMap).mp L.property.2.2
    have h_eq12 : detPhiM φ b0 L.obj.phiMap * v = PowerSeries.X ^ a * φ v := h_eq1.symm.trans h_eq2
    have hord := congrArg PowerSeries.order h_eq12
    rw [PowerSeries.order_mul, PowerSeries.order_mul, hv_ord, hφv_ord, add_zero, add_zero,
      PowerSeries.order_X_pow, ← PowerSeries.coe_toNat_order hdet0_ne] at hord
    have hsub : phiMatrix φ b0 b0 L.obj.phiMap =
        (phiMatrix φ (weakPhiFinBasis k L) (weakPhiFinBasis k L) L.obj.phiMap).submatrix
          (finCongr hfr1).symm (finCongr hfr1).symm := by
      ext i j
      simp only [phiMatrix_def, Matrix.submatrix_apply, LinearMap.toMatrix_apply,
        phiPullbackBasis_apply, b0, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply,
        Module.Basis.reindex_apply]
    have hdet_eq : detPhiM φ b0 L.obj.phiMap = detPhiM φ (weakPhiFinBasis k L) L.obj.phiMap := by
      rw [detPhiM_def, hsub, Matrix.det_submatrix_equiv_self]; rfl
    rw [show (detPhiM φ (weakPhiFinBasis k L) L.obj.phiMap).order.toNat = a by
      rw [← hdet_eq]; exact Nat.cast_injective hord]
  refine ⟨hrk, hdeg, ?_⟩
  rw [HNCategoryData.slope_def, hrk, hdeg, Nat.cast_one, div_one, one_smul,
    SlopeSpace.ofVal_neg, neg_smul]; congr 1
  rw [← SlopeSpace.ofVal_nsmul, nsmul_eq_mul, mul_one]

/-- Remark `(7.7)`: for any positive integers `a + 1, b + 1 ≥ 1`, there exist both a split short
strict exact sequence `0 → L(a + 1) → L(a + 1) ⊞ L(b + 1) → L(b + 1) → 0` and a nonsplit short
strict exact sequence `0 → L(a + 1) → E_{a+1, b+1} → L(b + 1) → 0` in `WeakPhiModule`, with
slopes `μ(L(a + 1)) = -(a + 1)` and `μ(L(b + 1)) = -(b + 1)`. -/
theorem split_and_nonsplit_extensions_of_pos_powers (k : Type u) [Field k] (a b : ℕ) :
    let E := exactStructureWeakPhiModule (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)
    let H := hnCategoryDataPowerSeriesWeak k
    let X' := rankOnePowerSeriesPhiModule k (a + 1)
    let X'' := rankOnePowerSeriesPhiModule k (b + 1)
    H.slope X' = -((a + 1 : ℕ) : ℚ) • SlopeSpace.ofVal ℤ 1 ∧
      H.slope X'' = -((b + 1 : ℕ) : ℚ) • SlopeSpace.ofVal ℤ 1 ∧
      (∃ S_split : ShortComplex (WeakPhiModule (PowerSeries k)
          (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)),
        E.Conflation S_split ∧ S_split.X₁ = X' ∧ S_split.X₃ = X'' ∧
        ∃ s : S_split.X₃ ⟶ S_split.X₂, s ≫ S_split.g = 𝟙 S_split.X₃) ∧
      (∃ S_nonsplit : ShortComplex (WeakPhiModule (PowerSeries k)
          (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)),
        E.Conflation S_nonsplit ∧ S_nonsplit.X₁ = X' ∧ S_nonsplit.X₃ = X'' ∧
        ¬ ∃ s : S_nonsplit.X₃ ⟶ S_nonsplit.X₂, s ≫ S_nonsplit.g = 𝟙 S_nonsplit.X₃) := by
  intro E H X' X''
  refine ⟨(rankOnePowerSeriesPhiModule_slope k (a + 1)).2.2,
    (rankOnePowerSeriesPhiModule_slope k (b + 1)).2.2,
    ⟨ShortComplex.mk (biprod.inl : X' ⟶ X' ⊞ X'') biprod.snd biprod.inl_snd,
      E.conflation_biprodShortComplex X' X'', rfl, rfl, ⟨biprod.inr, biprod.inr_snd⟩⟩,
    ⟨extPowerSeriesShortComplex k (a + 1) (b + 1),
      extPowerSeriesShortComplex_conflation k (a + 1) (b + 1), rfl, rfl,
      extPowerSeriesShortComplex_not_split k (Nat.succ_pos a) (Nat.succ_pos b)⟩⟩

/-- Remark `(7.7)`: none of the three slope relations `μ(X') > μ(X'')`, `μ(X') = μ(X'')`, or
`μ(X') < μ(X'')` forces an extension `0 → X' → X → X'' → 0` to split or prevents it from
splitting. -/
theorem slope_conditions_neither_force_nor_forbid_splitting (k : Type u) [Field k] :
    let E := exactStructureWeakPhiModule (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)
    let H := hnCategoryDataPowerSeriesWeak k
    let HasBoth (X' X'' : WeakPhiModule (PowerSeries k)
        (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)) : Prop :=
      (∃ S : ShortComplex (WeakPhiModule (PowerSeries k)
          (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)),
        E.Conflation S ∧ S.X₁ = X' ∧ S.X₃ = X'' ∧
        ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃) ∧
      (∃ S : ShortComplex (WeakPhiModule (PowerSeries k)
          (FractionRing (PowerSeries k)) (powerSeriesStdPhi k)),
        E.Conflation S ∧ S.X₁ = X' ∧ S.X₃ = X'' ∧
        ¬ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃)
    (∃ X' X'' : WeakPhiModule (PowerSeries k)
        (FractionRing (PowerSeries k)) (powerSeriesStdPhi k),
      H.slope X'' < H.slope X' ∧ HasBoth X' X'') ∧
      (∃ X' X'', H.slope X' = H.slope X'' ∧ HasBoth X' X'') ∧
      (∃ X' X'', H.slope X' < H.slope X'' ∧ HasBoth X' X'') := by
  intro E H HasBoth
  have h1 : (0 : SlopeSpace ℤ) < SlopeSpace.ofVal ℤ 1 := by
    rw [← SlopeSpace.ofVal_zero]; exact SlopeSpace.ofVal_lt_iff.mpr Int.zero_lt_one
  refine ⟨⟨rankOnePowerSeriesPhiModule k 1, rankOnePowerSeriesPhiModule k 2, ?_,
      (split_and_nonsplit_extensions_of_pos_powers k 0 1).2.2⟩,
    ⟨rankOnePowerSeriesPhiModule k 1, rankOnePowerSeriesPhiModule k 1, rfl,
      (split_and_nonsplit_extensions_of_pos_powers k 0 0).2.2⟩,
    ⟨rankOnePowerSeriesPhiModule k 2, rankOnePowerSeriesPhiModule k 1, ?_,
      (split_and_nonsplit_extensions_of_pos_powers k 1 0).2.2⟩⟩
  · obtain ⟨hs1, hs2, _, _⟩ := split_and_nonsplit_extensions_of_pos_powers k 0 1
    rw [hs1, hs2, neg_smul, neg_smul, neg_lt_neg_iff]; push_cast
    exact smul_lt_smul_of_pos_right (by norm_num) h1
  · obtain ⟨hs1, hs2, _, _⟩ := split_and_nonsplit_extensions_of_pos_powers k 1 0
    rw [hs1, hs2, neg_smul, neg_smul, neg_lt_neg_iff]; push_cast
    exact smul_lt_smul_of_pos_right (by norm_num) h1

end SlopeConditionsAndSplitting

end

end Papers.arxiv_2003_11950
