module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Bezout
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Pullback `φ^* M`, Saturated Submodules, Isogenies, and Determinant

Formalization of Section 8, items `(8.1)`–`(8.4a)` and `(8.5)` of Jonathan Pottharst,
*Harder–Narasimhan theory* (`arXiv:2003.11950v1`).

## Main declarations

- `Papers.arxiv_2003_11950.extendFractionRingHom`,
  `Papers.arxiv_2003_11950.extendFractionRingHom_unique`,
  `Papers.arxiv_2003_11950.phiDivSelfUnit`: unique extension of an injective ring endomorphism
  `φ : R →+* R` of a Bézout domain to its fraction field `K` `(8.1)`.
- `Papers.arxiv_2003_11950.IsSaturatedSubmodule`,
  `Papers.arxiv_2003_11950.isSaturatedSubmodule_iff_isCompl`,
  `Papers.arxiv_2003_11950.directSummandEquivSaturated`,
  `Papers.arxiv_2003_11950.saturatedEquivSubspace`,
  `Papers.arxiv_2003_11950.directSummandEquivSubspace`: saturated submodules of finite free
  modules over a Bézout domain and the bijections `(8.2.1)`.
- `Papers.arxiv_2003_11950.IsIsogeny`,
  `Papers.arxiv_2003_11950.isIsogeny_iff_injective_and_exists_smul_le_range`: isogenies of
  finite free modules `(8.3)`.
- `Papers.arxiv_2003_11950.PhiBase`, `Papers.arxiv_2003_11950.PhiPullback`,
  `Papers.arxiv_2003_11950.phiPullbackLinearEquivSemilinear`,
  `Papers.arxiv_2003_11950.phiPullbackBasis`,
  `Papers.arxiv_2003_11950.phiPullbackProdEquiv`: pullback `φ^* M = R ⊗_{φ, R} M`, its
  universal property against `φ`-semilinear maps, basis pullback, and product preservation
  `(8.4a)`.
- `Papers.arxiv_2003_11950.phiMatrix`, `Papers.arxiv_2003_11950.detPhiM`,
  `Papers.arxiv_2003_11950.topExteriorPhiMap`,
  `Papers.arxiv_2003_11950.detPhiM_change_basis`,
  `Papers.arxiv_2003_11950.isBijective_phiMap_iff_isUnit_detPhiM`,
  `Papers.arxiv_2003_11950.isIsogeny_iff_detPhiM_ne_zero`,
  `Papers.arxiv_2003_11950.detPhiM_mul_of_shortExact`: top exterior power `φ`-map and
  determinant `det(φ_M)` `(8.5)`.

## Source correspondence

Corresponds to `HN.tex` (`arXiv:2003.11950v1`), Section 8:

- `(8.1)`: `extendFractionRingHom`, `extendFractionRingHom_unique`, `phiDivSelfUnit`.
- `(8.2)`: `IsSaturatedSubmodule`, `isSaturatedSubmodule_iff_isCompl`,
  `directSummandEquivSaturated`, `saturatedEquivSubspace`, `directSummandEquivSubspace`.
- `(8.3)`: `IsIsogeny`, `isIsogeny_iff_injective_and_exists_smul_le_range`.
- `(8.4a)`: `PhiBase`, `PhiPullback`, `phiPullbackLinearEquivSemilinear`, `phiPullbackBasis`,
  `phiPullbackProdEquiv`.
- `(8.5)`: `phiMatrix`, `detPhiM`, `topExteriorPhiMap`, `detPhiM_change_basis`,
  `isBijective_phiMap_iff_isUnit_detPhiM`, `isIsogeny_iff_detPhiM_ne_zero`,
  `detPhiM_mul_of_shortExact`.
-/

@[expose] public section

namespace Papers.arxiv_2003_11950

open TensorProduct

noncomputable section

/-! ### Section 8.1: Common Inputs and Unique Extension to the Fraction Field -/

section CommonInputs

/-- The unique ring endomorphism of the fraction field `K` extending an injective ring
endomorphism `φ : R →+* R`. -/
def extendFractionRingHom {R : Type*} (K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ) : K →+* K :=
  IsLocalization.map K φ (M := nonZeroDivisors R) (T := nonZeroDivisors R) fun _ hs ↦
    mem_nonZeroDivisors_of_ne_zero (map_ne_zero_of_mem_nonZeroDivisors φ hφ hs)

@[simp]
theorem extendFractionRingHom_algebraMap {R : Type*} (K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ)
    (r : R) :
    extendFractionRingHom K φ hφ (algebraMap R K r) = algebraMap R K (φ r) :=
  IsLocalization.map_eq _ r

theorem extendFractionRingHom_div {R : Type*} (K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ) (r s : R) :
    extendFractionRingHom K φ hφ (algebraMap R K r / algebraMap R K s) =
      algebraMap R K (φ r) / algebraMap R K (φ s) := by
  rw [map_div₀, extendFractionRingHom_algebraMap, extendFractionRingHom_algebraMap]

/-- Uniqueness of the extension of `φ : R →+* R` to `K →+* K`. -/
theorem extendFractionRingHom_unique {R : Type*} (K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {φ : R →+* R} (hφ : Function.Injective φ)
    {ψ : K →+* K} (hψ : ∀ r : R, ψ (algebraMap R K r) = algebraMap R K (φ r)) :
    ψ = extendFractionRingHom K φ hφ :=
  IsLocalization.ringHom_ext (S := K) (nonZeroDivisors R) (RingHom.ext fun r ↦ by
    simp only [RingHom.comp_apply, hψ, extendFractionRingHom_algebraMap])

theorem extendFractionRingHom_injective {R : Type*} (K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ) :
    Function.Injective (extendFractionRingHom K φ hφ) :=
  RingHom.injective (extendFractionRingHom K φ hφ)

/-- Group endomorphism on `Kˣ` induced by `extendFractionRingHom K φ hφ`. -/
def extendUnitsHom {R : Type*} (K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ) : Kˣ →* Kˣ :=
  Units.map (extendFractionRingHom K φ hφ).toMonoidHom

@[simp]
theorem coe_extendUnitsHom {R : Type*} (K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ) (u : Kˣ) :
    ((extendUnitsHom K φ hφ u : Kˣ) : K) = extendFractionRingHom K φ hφ u := rfl

/-- For a nonzero element `r : R`, the unit `φ(r) / r` in `Kˣ`. -/
def phiDivSelfUnit {R : Type*} (K : Type*) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ) {r : R} (hr : r ≠ 0) : Kˣ :=
  Units.mk0 (algebraMap R K (φ r) / algebraMap R K r)
    (div_ne_zero
      ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr
        ((map_ne_zero_iff φ hφ).mpr hr))
      ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr))

@[simp]
theorem coe_phiDivSelfUnit {R : Type*} (K : Type*) [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ) {r : R}
    (hr : r ≠ 0) :
    ((phiDivSelfUnit K φ hφ hr : Kˣ) : K) = algebraMap R K (φ r) / algebraMap R K r := rfl

theorem phiDivSelfUnit_mul {R : Type*} (K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ) {r s : R}
    (hr : r ≠ 0) (hs : s ≠ 0) :
    phiDivSelfUnit K φ hφ (mul_ne_zero hr hs) =
      phiDivSelfUnit K φ hφ hr * phiDivSelfUnit K φ hφ hs := by
  ext
  simp only [coe_phiDivSelfUnit, Units.val_mul, map_mul, div_mul_div_comm]

theorem phiDivSelfUnit_one {R : Type*} (K : Type*) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (φ : R →+* R) (hφ : Function.Injective φ) :
    phiDivSelfUnit K φ hφ (one_ne_zero : (1 : R) ≠ 0) = 1 := by
  ext
  simp only [coe_phiDivSelfUnit, Units.val_one, map_one, div_one]

private lemma tmul_one_smul_eq {R K M : Type*} [CommRing R] [CommSemiring K] [Algebra R K]
    [AddCommMonoid M] [Module R M] (r : R) (m : M) :
    (1 : K) ⊗ₜ[R] (r • m) = algebraMap R K r • ((1 : K) ⊗ₜ[R] m) := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

private lemma exists_smul_eq_tmul_one {R K M : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M] (u : K ⊗[R] M) :
    ∃ (r : R) (m : M), r ≠ 0 ∧ algebraMap R K r • u = (1 : K) ⊗ₜ[R] m := by
  induction u using TensorProduct.inductionOn with
  | tmul k m =>
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective R k
    have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero hs
    have hsk : algebraMap R K s ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs0
    refine ⟨s, a • m, hs0, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_div_cancel₀ _ hsk, tmul_one_smul_eq,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add u₁ u₂ ih₁ ih₂ =>
    obtain ⟨r₁, m₁, hr₁, h₁⟩ := ih₁
    obtain ⟨r₂, m₂, hr₂, h₂⟩ := ih₂
    refine ⟨r₁ * r₂, r₂ • m₁ + r₁ • m₂, mul_ne_zero hr₁ hr₂, ?_⟩
    have h1' : algebraMap R K (r₁ * r₂) • u₁ = algebraMap R K r₂ • ((1 : K) ⊗ₜ[R] m₁) := by
      rw [map_mul, mul_comm, mul_smul, h₁]
    have h2' : algebraMap R K (r₁ * r₂) • u₂ = algebraMap R K r₁ • ((1 : K) ⊗ₜ[R] m₂) := by
      rw [map_mul, mul_smul, h₂]
    rw [smul_add, h1', h2', TensorProduct.tmul_add, tmul_one_smul_eq, tmul_one_smul_eq]

private lemma exists_common_den_fin {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {d : ℕ} (v : Fin d → K) :
    ∃ (r : R) (w : Fin d → R),
      r ≠ 0 ∧ ∀ i : Fin d, algebraMap R K (w i) = algebraMap R K r * v i := by
  have hden : ∀ i : Fin d, ∃ (a c : R), c ≠ 0 ∧ v i = algebraMap R K a / algebraMap R K c := by
    intro i
    obtain ⟨a, c, hc, hdiv⟩ := IsFractionRing.div_surjective R (v i)
    exact ⟨a, c, nonZeroDivisors.ne_zero hc, hdiv.symm⟩
  choose a c hc hspec using hden
  let r : R := ∏ i : Fin d, c i
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc i
  refine ⟨r, fun i ↦ a i * ∏ j ∈ Finset.univ.erase i, c j, hr, fun i ↦ ?_⟩
  have hcsK : algebraMap R K (c i) ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr (hc i)
  have hr_fac : r = c i * ∏ j ∈ Finset.univ.erase i, c j := by
    dsimp [r]
    rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i)]
  rw [hr_fac, hspec i, map_mul, map_mul]
  field_simp [hcsK]

end CommonInputs

/-! ### Section 8.2: Saturated Submodules and Direct Summands over Bézout Domains -/

section SaturatedSubmodules

/-- The natural `R`-linear map `m ↦ 1 ⊗ₜ m` into `K ⊗[R] M` is injective for any torsion-free
module `M` over a Bézout domain `R`. -/
theorem tensorMkOne_injective_of_isBezout {R K M : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] :
    Function.Injective (TensorProduct.mk R K M 1) := by
  have : FaithfulSMul R K :=
    (faithfulSMul_iff_algebraMap_injective R K).mpr (IsFractionRing.injective R K)
  have hflat : Module.Flat R M := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro m ⟨⟨r, hr⟩, hrm⟩
    rw [Submodule.mem_bot]
    exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero hr)).mp hrm
  exact Module.Flat.tensorProduct_mk_injective R M K

/-- An `R`-submodule `N` of `M` is *saturated* relative to `K` if `N = (K ⊗[R] N) ∩ M` within
`K ⊗[R] M`. -/
def IsSaturatedSubmodule {R M : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] (N : Submodule R M) : Prop :=
  ((N.baseChange K).restrictScalars R).comap (TensorProduct.mk R K M 1) = N

theorem isSaturatedSubmodule_def {R M : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] (N : Submodule R M) :
    IsSaturatedSubmodule K N ↔
      ((N.baseChange K).restrictScalars R).comap (TensorProduct.mk R K M 1) = N :=
  Iff.rfl

/-- An element `1 ⊗ₜ m` lies in `N.baseChange K` if and only if `r • m ∈ N` for some nonzero
`r : R`. -/
theorem tmul_one_mem_baseChange_iff {R K M : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] (N : Submodule R M) (m : M) :
    (1 : K) ⊗ₜ[R] m ∈ N.baseChange K ↔ ∃ r : R, r ≠ 0 ∧ r • m ∈ N := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    obtain ⟨r, n, hr, hru⟩ := exists_smul_eq_tmul_one u
    refine ⟨r, hr, ?_⟩
    have hmap := congrArg (N.subtype.baseChange K) hru
    rw [map_smul, LinearMap.baseChange_eq_lTensor] at hmap
    change algebraMap R K r • (N.subtype.baseChange K u) = (1 : K) ⊗ₜ[R] (n : M) at hmap
    rw [hu, ← tmul_one_smul_eq] at hmap
    have heq : r • m = (n : M) :=
      tensorMkOne_injective_of_isBezout (R := R) (K := K) (by simpa using hmap)
    rw [heq]
    exact n.2
  · rintro ⟨r, hr, hrm⟩
    have hrk : algebraMap R K r ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr
    have hmem : (1 : K) ⊗ₜ[R] (r • m) ∈ N.baseChange K :=
      ⟨(1 : K) ⊗ₜ[R] ⟨r • m, hrm⟩, rfl⟩
    have hsmul : (algebraMap R K r)⁻¹ • ((1 : K) ⊗ₜ[R] (r • m)) ∈ N.baseChange K :=
      (N.baseChange K).smul_mem _ hmem
    rwa [tmul_one_smul_eq, inv_smul_smul₀ hrk] at hsmul

/-- Saturation over a Bézout domain is equivalent to closure under division by nonzero scalars. -/
theorem isSaturatedSubmodule_iff_mem_of_smul_mem {R K M : Type*} [CommRing R] [IsDomain R]
    [IsBezout R] [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] (N : Submodule R M) :
    IsSaturatedSubmodule K N ↔ ∀ (r : R) (m : M), r ≠ 0 → r • m ∈ N → m ∈ N := by
  rw [isSaturatedSubmodule_def, Submodule.ext_iff]
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply,
    tmul_one_mem_baseChange_iff]
  refine ⟨fun h r m hr hrm ↦ (h m).mp ⟨r, hr, hrm⟩, fun h m ↦ ?_⟩
  exact ⟨fun ⟨r, hr, hrm⟩ ↦ h r m hr hrm, fun hm ↦ ⟨1, one_ne_zero, by simpa using hm⟩⟩

/-- Every finitely generated submodule of `Fin d → R` over a Bézout domain `R` is free. -/
theorem free_of_fg_submodule_fin_of_isBezout {R : Type*} [CommRing R] [IsDomain R] [IsBezout R] :
    ∀ (d : ℕ) (L : Submodule R (Fin d → R)), L.FG → Module.Free R L
  | 0, L, _ => by
    have : Subsingleton L := ⟨fun x y ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    exact Module.Free.of_subsingleton (R := R) (N := L)
  | d + 1, L, hL => by
    have : Module.Finite R L := Module.Finite.iff_fg.mpr hL
    let π₀ : (Fin (d + 1) → R) →ₗ[R] R := LinearMap.proj 0
    have hfg₀ : (L.map π₀).FG := hL.map π₀
    have hex_a := (IsBezout.isPrincipal_of_FG (L.map π₀) hfg₀).principal
    let a : R := Classical.choose hex_a
    have ha_span : L.map π₀ = Submodule.span R {a} := Classical.choose_spec hex_a
    by_cases ha : a = 0
    · let tail : (Fin (d + 1) → R) →ₗ[R] (Fin d → R) :=
        { toFun := Fin.tail
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective (tail.comp L.subtype) := by
        intro x y hxy
        ext i
        refine Fin.cases ?_ (fun j ↦ congrFun hxy j) i
        have hx0 : x.1 0 ∈ L.map π₀ := Submodule.mem_map_of_mem x.2
        have hy0 : y.1 0 ∈ L.map π₀ := Submodule.mem_map_of_mem y.2
        rw [ha_span, ha, Submodule.span_zero_singleton, Submodule.mem_bot] at hx0 hy0
        exact hx0.trans hy0.symm
      have hfree_img := free_of_fg_submodule_fin_of_isBezout d (L.map tail) (hL.map tail)
      have hequiv : L ≃ₗ[R] L.map tail := by
        refine (LinearEquiv.ofInjective (tail.comp L.subtype) hinj).trans (LinearEquiv.ofEq _ _ ?_)
        ext z
        simp [LinearMap.comp_apply]
      exact Module.Free.of_equiv hequiv.symm
    · have ha_mem : a ∈ L.map π₀ := by
        rw [ha_span]
        exact Submodule.subset_span (Set.mem_singleton a)
      obtain ⟨x₀, hx₀L, hx₀_eq⟩ := Submodule.mem_map.mp ha_mem
      have hcoeff : ∀ x : L, ∃ c : R, c * a = x.1 0 := by
        intro x
        have hx_mem : x.1 0 ∈ Submodule.span R {a} := by
          rw [← ha_span]
          exact Submodule.mem_map_of_mem x.2
        exact Ideal.mem_span_singleton'.mp hx_mem
      choose qFun hq_spec using hcoeff
      let q : L →ₗ[R] R :=
        { toFun := qFun
          map_add' := fun x y ↦ mul_right_cancel₀ ha (by
            rw [hq_spec (x + y), add_mul, hq_spec x, hq_spec y]; rfl)
          map_smul' := fun r x ↦ mul_right_cancel₀ ha (by
            rw [RingHom.id_apply, smul_eq_mul, hq_spec (r • x), mul_assoc, hq_spec x]; rfl) }
      have hqx₀ : q ⟨x₀, hx₀L⟩ = 1 := by
        apply mul_right_cancel₀ ha
        have h := hq_spec ⟨x₀, hx₀L⟩
        dsimp [q]
        rw [h, one_mul]
        exact hx₀_eq
      let projKer : L →ₗ[R] LinearMap.ker q :=
        { toFun := fun x ↦ ⟨x - q x • ⟨x₀, hx₀L⟩, by
            rw [LinearMap.mem_ker, map_sub, map_smul, hqx₀, smul_eq_mul, mul_one, sub_self]⟩
          map_add' := fun x y ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            simp only [map_add, add_smul, Submodule.coe_add, AddMemClass.mk_add_mk,
              Submodule.coe_sub, Pi.sub_apply, Pi.add_apply, Submodule.coe_smul, Pi.smul_apply]
            ring))
          map_smul' := fun r x ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, SetLike.val_smul,
              Submodule.coe_sub, Pi.sub_apply, Pi.smul_apply]
            ring)) }
      have hproj_surj : Function.Surjective projKer := by
        intro k
        refine ⟨k.1, Subtype.ext ?_⟩
        have hqk : q k.1 = 0 := LinearMap.mem_ker.mp k.2
        have hzero : q k.1 • (⟨x₀, hx₀L⟩ : L) = 0 := by rw [hqk, zero_smul]
        change k.1 - q k.1 • ⟨x₀, hx₀L⟩ = k.1
        rw [hzero, sub_zero]
      have : Module.Finite R (LinearMap.ker q) := Module.Finite.of_surjective projKer hproj_surj
      let tailKer : LinearMap.ker q →ₗ[R] (Fin d → R) :=
        { toFun := fun k ↦ Fin.tail k.1.1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have htail_inj : Function.Injective tailKer := by
        intro k₁ k₂ hk
        ext i
        refine Fin.cases ?_ (fun j ↦ congrFun hk j) i
        have hk₁ : k₁.1.1 0 = 0 := by
          rw [← hq_spec k₁.1]; change q k₁.1 * a = 0; rw [LinearMap.mem_ker.mp k₁.2, zero_mul]
        have hk₂ : k₂.1.1 0 = 0 := by
          rw [← hq_spec k₂.1]; change q k₂.1 * a = 0; rw [LinearMap.mem_ker.mp k₂.2, zero_mul]
        exact hk₁.trans hk₂.symm
      have hrange_fg : (LinearMap.range tailKer).FG :=
        Module.Finite.iff_fg.mp (Module.Finite.range tailKer)
      have hfree_ker_img :=
        free_of_fg_submodule_fin_of_isBezout d (LinearMap.range tailKer) hrange_fg
      have hfree_ker : Module.Free R (LinearMap.ker q) :=
        Module.Free.of_equiv (LinearEquiv.ofInjective tailKer htail_inj).symm
      let splitEquiv : L ≃ₗ[R] LinearMap.ker q × R :=
        { toFun := fun x ↦ (projKer x, q x)
          invFun := fun p ↦ p.1.1 + p.2 • ⟨x₀, hx₀L⟩
          left_inv := fun x ↦ sub_add_cancel x (q x • ⟨x₀, hx₀L⟩)
          right_inv := fun p ↦ by
            have hq2 : q (p.2 • ⟨x₀, hx₀L⟩) = p.2 := by rw [map_smul, hqx₀, smul_eq_mul, mul_one]
            have hqsum : q (p.1.1 + p.2 • ⟨x₀, hx₀L⟩) = p.2 := by
              rw [map_add, LinearMap.mem_ker.mp p.1.2, zero_add, hq2]
            have hsub :
                (p.1.1 + p.2 • ⟨x₀, hx₀L⟩) - q (p.1.1 + p.2 • ⟨x₀, hx₀L⟩) • ⟨x₀, hx₀L⟩ =
                  p.1.1 := by
              rw [hqsum, add_sub_cancel_right]
            ext
            · exact congrArg (fun z : L ↦ z.1 _) hsub
            · exact hqsum
          map_add' := fun x y ↦ Prod.ext (map_add projKer x y) (map_add q x y)
          map_smul' := fun r x ↦ Prod.ext (map_smul projKer r x) (map_smul q r x) }
      exact Module.Free.of_equiv splitEquiv.symm

/-- Every finitely generated, torsion-free module over a Bézout domain is free. -/
theorem free_of_fg_torsionFree_of_isBezout {R Q : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.IsTorsionFree R Q] :
    Module.Free R Q := by
  classical
  let K := FractionRing R
  let d := Module.finrank K (K ⊗[R] Q)
  let b : Module.Basis (Fin d) K (K ⊗[R] Q) := Module.finBasis K (K ⊗[R] Q)
  have hex_s := Module.Finite.fg_top (R := R) (M := Q)
  let s : Finset Q := Classical.choose hex_s
  have hs : Submodule.span R (s : Set Q) = ⊤ := Classical.choose_spec hex_s
  let m := s.card
  let e : Fin m ≃ s := s.equivFin.symm
  obtain ⟨r, W, hr, hW⟩ := exists_common_den_fin (R := R) (K := K)
    (fun p : Fin (m * d) ↦
      let q := finProdFinEquiv.symm p
      b.repr ((1 : K) ⊗ₜ[R] (e q.1 : Q)) q.2)
  have hmem_span : ∀ q : Q, ∃ v : Fin d → R, ∀ i : Fin d,
      algebraMap R K (v i) = algebraMap R K r * b.repr ((1 : K) ⊗ₜ[R] q) i := by
    intro q
    have hq : q ∈ Submodule.span R (s : Set Q) := hs.symm ▸ Submodule.mem_top
    induction hq using Submodule.span_induction with
    | mem x hx =>
      let j : Fin m := e.symm ⟨x, hx⟩
      refine ⟨fun i ↦ W (finProdFinEquiv (j, i)), fun i ↦ ?_⟩
      rw [hW (finProdFinEquiv (j, i))]
      simp [j]
    | zero => exact ⟨0, fun i ↦ by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨vx, hvx⟩ := ihx
      obtain ⟨vy, hvy⟩ := ihy
      refine ⟨vx + vy, fun i ↦ ?_⟩
      simp [TensorProduct.tmul_add, map_add, mul_add, hvx i, hvy i]
    | smul a x _ ihx =>
      obtain ⟨vx, hvx⟩ := ihx
      refine ⟨a • vx, fun i ↦ ?_⟩
      rw [tmul_one_smul_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
        map_mul, hvx i]
      ring
  choose ΦFun hΦ_spec using hmem_span
  let Φ : Q →ₗ[R] (Fin d → R) :=
    { toFun := ΦFun
      map_add' := fun x y ↦ funext fun i ↦ IsFractionRing.injective R K (by
        simp only [Pi.add_apply, map_add, hΦ_spec, TensorProduct.tmul_add, Finsupp.add_apply,
          mul_add])
      map_smul' := fun a x ↦ funext fun i ↦ IsFractionRing.injective R K (by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, hΦ_spec,
          tmul_one_smul_eq, map_smul, Finsupp.smul_apply]
        ring) }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have hrK : algebraMap R K r ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr
    have hrepr : b.repr ((1 : K) ⊗ₜ[R] q) = 0 := by
      ext i
      have h1 := hΦ_spec q i
      change algebraMap R K (Φ q i) = _ at h1
      rw [hq, Pi.zero_apply, map_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hrK
    have htmul : (1 : K) ⊗ₜ[R] q = 0 := b.repr.injective (by simpa using hrepr)
    exact tensorMkOne_injective_of_isBezout (R := R) (K := K) (M := Q) (by simpa using htmul)
  have hfg_img : (LinearMap.range Φ).FG := Module.Finite.iff_fg.mp (Module.Finite.range Φ)
  have hfree_img := free_of_fg_submodule_fin_of_isBezout d (LinearMap.range Φ) hfg_img
  exact Module.Free.of_equiv (LinearEquiv.ofInjective Φ hΦ_inj).symm

/-- Over a Bézout domain, a submodule `N` of a finite free module `M` is saturated if and only if
it is a direct summand of `M`. -/
theorem isSaturatedSubmodule_iff_isCompl {R K M : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] (N : Submodule R M) :
    IsSaturatedSubmodule K N ↔ ∃ P : Submodule R M, IsCompl N P := by
  rw [isSaturatedSubmodule_iff_mem_of_smul_mem]
  refine ⟨fun hsat ↦ ?_, fun ⟨P, hNP⟩ r m hr hrm ↦ ?_⟩
  · have htf : Module.IsTorsionFree R (M ⧸ N) := by
      refine ⟨fun r hr x y hxy ↦ ?_⟩
      obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective N x
      obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective N y
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      refine hsat r (m₁ - m₂) hr.ne_zero ?_
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_sub,
        smul_sub, sub_eq_zero]
      exact hxy
    have hfree : Module.Free R (M ⧸ N) := free_of_fg_torsionFree_of_isBezout
    obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id
      (Submodule.mkQ_surjective N)
    refine ⟨LinearMap.range s, isCompl_iff.mpr ⟨?_, ?_⟩⟩
    · rw [Submodule.disjoint_def]
      rintro x hxN ⟨y, rfl⟩
      have hy : y = 0 := by
        have hy_eq : N.mkQ (s y) = y := LinearMap.congr_fun hs y
        rw [← hy_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hxN
      simp [hy]
    · rw [Submodule.codisjoint_iff_exists_add_eq]
      intro m
      have hdiff : m - s (N.mkQ m) ∈ N := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
          ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
      exact ⟨m - s (N.mkQ m), s (N.mkQ m), hdiff, ⟨N.mkQ m, rfl⟩, sub_add_cancel m _⟩
  · obtain ⟨n, p, hn, hp, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hNP.codisjoint m
    have hrp : r • p ∈ N ⊓ P := by
      refine ⟨?_, P.smul_mem r hp⟩
      have : r • p = r • (n + p) - r • n := by module
      rw [this]
      exact N.sub_mem hrm (N.smul_mem r hn)
    rw [hNP.disjoint.eq_bot, Submodule.mem_bot] at hrp
    have hp0 : p = 0 := (smul_eq_zero_iff_right hr).mp hrp
    simpa [hp0] using hn

/-- Every saturated submodule of a finite free module over a Bézout domain is finite and free. -/
theorem isSaturatedSubmodule_finite_free {R K M : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] {N : Submodule R M} (hN : IsSaturatedSubmodule K N) :
    Module.Finite R N ∧ Module.Free R N := by
  obtain ⟨P, hNP⟩ := (isSaturatedSubmodule_iff_isCompl N).mp hN
  let e : M ≃ₗ[R] N × P := (Submodule.prodEquivOfIsCompl N P hNP).symm
  have hfin : Module.Finite R N :=
    Module.Finite.of_surjective (LinearMap.fst R N P ∘ₗ e.toLinearMap)
      ((Prod.fst_surjective).comp e.surjective)
  have hfree : Module.Free R N := free_of_fg_torsionFree_of_isBezout
  exact ⟨hfin, hfree⟩

/-- Every `K`-subspace `W` of `K ⊗[R] M` is the base change of `W ∩ M`. -/
theorem comap_baseChange_eq_self {R K M : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] (W : Submodule K (K ⊗[R] M)) :
    ((W.restrictScalars R).comap (TensorProduct.mk R K M 1)).baseChange K = W := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    exact hm
  · intro w hw
    let d := Module.finrank R M
    let b : Module.Basis (Fin d) R M := Module.finBasis R M
    let bK : Module.Basis (Fin d) K (K ⊗[R] M) := b.baseChange K
    obtain ⟨r, c, hr, hc⟩ := exists_common_den_fin (R := R) (K := K) (fun i : Fin d ↦ bK.repr w i)
    have hrK : algebraMap R K r ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hr
    let m : M := ∑ i : Fin d, c i • b i
    have hrm : algebraMap R K r • w = (1 : K) ⊗ₜ[R] m := by
      apply bK.repr.injective
      ext i
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← hc i]
      have htmul : (1 : K) ⊗ₜ[R] m = ∑ j : Fin d, algebraMap R K (c j) • bK j := by
        simp only [m, TensorProduct.tmul_sum, bK, Module.Basis.baseChange_apply, tmul_one_smul_eq]
      have hsum_apply : ∀ (s : Finset (Fin d)) (g : Fin d → Fin d →₀ K),
          (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i := fun s g ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      rw [htmul, map_sum, hsum_apply, Finset.sum_eq_single i]
      · rw [map_smul, bK.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.single_eq_same]
      · intro j _ hji
        rw [map_smul, bK.repr_self, Finsupp.smul_single, Finsupp.single_eq_of_ne hji.symm]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hm_mem : m ∈ (W.restrictScalars R).comap (TensorProduct.mk R K M 1) := by
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply, ← hrm]
      exact W.smul_mem _ hw
    have hw_eq : w = (algebraMap R K r)⁻¹ • ((1 : K) ⊗ₜ[R] m) := by
      rw [← hrm, inv_smul_smul₀ hrK]
    rw [hw_eq]
    exact (((W.restrictScalars R).comap (TensorProduct.mk R K M 1)).baseChange K).smul_mem _
      ⟨(1 : K) ⊗ₜ[R] ⟨m, hm_mem⟩, rfl⟩

/-- The first bijection of `(8.2.1)`: `R`-direct summands of `M` correspond bijectively to
saturated `R`-submodules of `M`. -/
def directSummandEquivSaturated (R K M : Type*) [CommRing R] [IsDomain R] [IsBezout R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] :
    {N : Submodule R M // ∃ P : Submodule R M, IsCompl N P} ≃
      {N : Submodule R M // IsSaturatedSubmodule K N} where
  toFun s := ⟨s.1, (isSaturatedSubmodule_iff_isCompl s.1).mpr s.2⟩
  invFun s := ⟨s.1, (isSaturatedSubmodule_iff_isCompl s.1).mp s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The second bijection of `(8.2.1)`: saturated `R`-submodules of `M` correspond bijectively to
`K`-subspaces of `K ⊗[R] M` via `N ↦ K ⊗[R] N`. -/
def saturatedEquivSubspace (R K M : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] :
    {N : Submodule R M // IsSaturatedSubmodule K N} ≃ Submodule K (K ⊗[R] M) where
  toFun s := s.1.baseChange K
  invFun W := ⟨(W.restrictScalars R).comap (TensorProduct.mk R K M 1), by
    rw [isSaturatedSubmodule_def, comap_baseChange_eq_self]⟩
  left_inv s := Subtype.ext s.2
  right_inv W := comap_baseChange_eq_self W

/-- Composite bijection of `(8.2.1)` between `R`-direct summands of `M` and `K`-subspaces of
`K ⊗[R] M`. -/
def directSummandEquivSubspace (R K M : Type*) [CommRing R] [IsDomain R] [IsBezout R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] :
    {N : Submodule R M // ∃ P : Submodule R M, IsCompl N P} ≃ Submodule K (K ⊗[R] M) :=
  (directSummandEquivSaturated R K M).trans (saturatedEquivSubspace R K M)

end SaturatedSubmodules

/-! ### Section 8.3: Isogenies Between Finite Free Modules -/

section Isogenies

/-- An `R`-linear map `f : M →ₗ[R] N` is an *isogeny* relative to `K` if `f.baseChange K` is
bijective. -/
def IsIsogeny {R M N : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) : Prop :=
  Function.Bijective (f.baseChange K)

theorem isIsogeny_def {R M N : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    IsIsogeny K f ↔ Function.Bijective (f.baseChange K) :=
  Iff.rfl

theorem IsIsogeny.id {R M : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] : IsIsogeny K (LinearMap.id : M →ₗ[R] M) := by
  rw [isIsogeny_def, LinearMap.baseChange_id]
  exact Function.bijective_id

theorem IsIsogeny.comp {R M N P : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {g : N →ₗ[R] P} {f : M →ₗ[R] N} (hg : IsIsogeny K g) (hf : IsIsogeny K f) :
    IsIsogeny K (g.comp f) := by
  rw [isIsogeny_def, LinearMap.baseChange_comp, LinearMap.coe_comp]
  exact Function.Bijective.comp hg hf

theorem IsIsogeny.of_linearEquiv {R M N : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    IsIsogeny K e.toLinearMap :=
  (e.baseChange R K M N).bijective

theorem IsIsogeny.finrank_eq {R M N : Type*} [CommRing R] [StrongRankCondition R]
    (K : Type*) [Field K] [Algebra R K] [AddCommGroup M] [Module R M]
    [Module.Free R M] [AddCommGroup N] [Module R N] [Module.Free R N]
    {f : M →ₗ[R] N} (hf : IsIsogeny K f) :
    Module.finrank R M = Module.finrank R N := by
  have hK : Module.finrank K (K ⊗[R] M) = Module.finrank K (K ⊗[R] N) :=
    (LinearEquiv.ofBijective (f.baseChange K) hf).finrank_eq
  rwa [Module.finrank_baseChange, Module.finrank_baseChange] at hK

/-- Characterization of isogenies between finite free modules over a Bézout domain: `f` is an
isogeny if and only if `f` is injective and `r • N ⊆ f(M)` for some nonzero `r`. -/
theorem isIsogeny_iff_injective_and_exists_smul_le_range {R K M N : Type*} [CommRing R]
    [IsDomain R] [IsBezout R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup M] [Module R M] [Module.Free R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Free R N] (f : M →ₗ[R] N) :
    IsIsogeny K f ↔
      Function.Injective f ∧ ∃ r : R, r ≠ 0 ∧ ∀ n : N, ∃ m : M, f m = r • n := by
  refine ⟨fun hf ↦ ⟨?_, ?_⟩, fun ⟨hinj, r, hr, hrange⟩ ↦ ⟨?_, ?_⟩⟩
  · intro m₁ m₂ h
    apply tensorMkOne_injective_of_isBezout (R := R) (K := K)
    apply hf.1
    simp [h]
  · let d := Module.finrank R N
    let b : Module.Basis (Fin d) R N := Module.finBasis R N
    have hlift : ∀ i : Fin d, ∃ (s : R) (m : M), s ≠ 0 ∧ f m = s • b i := by
      intro i
      obtain ⟨u, hu⟩ := hf.2 ((1 : K) ⊗ₜ[R] b i)
      obtain ⟨s, m, hs0, hsu⟩ := exists_smul_eq_tmul_one u
      refine ⟨s, m, hs0, tensorMkOne_injective_of_isBezout (R := R) (K := K) ?_⟩
      have hmap := congrArg (f.baseChange K) hsu
      rw [map_smul, hu, LinearMap.baseChange_tmul, ← tmul_one_smul_eq] at hmap
      exact (by simpa using hmap.symm)
    let r : R := ∏ i : Fin d, Classical.choose (hlift i)
    have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (Classical.choose_spec (Classical.choose_spec (hlift i))).1
    refine ⟨r, hr, fun n ↦ ?_⟩
    have hn : n ∈ Submodule.span R (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem _ hi =>
      obtain ⟨i, rfl⟩ := hi
      let c : R := ∏ j ∈ Finset.univ.erase i, Classical.choose (hlift j)
      refine ⟨c • Classical.choose (Classical.choose_spec (hlift i)), ?_⟩
      rw [map_smul, (Classical.choose_spec (Classical.choose_spec (hlift i))).2, smul_smul]
      congr 1
      dsimp [r, c]
      rw [mul_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨mx, hmx⟩ := ihx
      obtain ⟨my, hmy⟩ := ihy
      exact ⟨mx + my, by rw [map_add, smul_add, hmx, hmy]⟩
    | smul a x _ ihx =>
      obtain ⟨mx, hmx⟩ := ihx
      exact ⟨a • mx, by rw [map_smul, hmx, smul_comm]⟩
  · rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨s, m, hs, hsu⟩ := exists_smul_eq_tmul_one u
    have hsK : algebraMap R K s ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs
    have hfm : (1 : K) ⊗ₜ[R] f m = 0 := by
      have hmap := congrArg (f.baseChange K) hsu
      rw [map_smul, hu, smul_zero, LinearMap.baseChange_tmul] at hmap
      exact hmap.symm
    have hm0 : m = 0 := hinj (by
      rw [map_zero]
      exact tensorMkOne_injective_of_isBezout (R := R) (K := K) (M := N) (by simpa using hfm))
    rw [hm0, TensorProduct.tmul_zero] at hsu
    exact (smul_eq_zero_iff_right hsK).mp hsu
  · intro w
    obtain ⟨s, n, hs, hsw⟩ := exists_smul_eq_tmul_one w
    obtain ⟨m, hm⟩ := hrange n
    have hrsK : algebraMap R K (r * s) ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr (mul_ne_zero hr hs)
    refine ⟨(algebraMap R K (r * s))⁻¹ • ((1 : K) ⊗ₜ[R] m), ?_⟩
    rw [map_smul, LinearMap.baseChange_tmul, hm, tmul_one_smul_eq, ← hsw,
      ← mul_smul, ← mul_smul, mul_assoc ((algebraMap R K (r * s))⁻¹), ← map_mul,
      inv_mul_cancel₀ hrsK, one_smul]

end Isogenies

/-! ### Section 8.4: Pullback `φ^* M` and Categories of `φ`-Modules -/

section PhiPullback

/-- Copy of a commutative ring `R` equipped with the `R`-algebra structure given by `φ : R →+* R`,
serving as the left factor in `φ^* M = R ⊗_{φ, R} M`. -/
def PhiBase {R : Type*} [CommRing R] (_φ : R →+* R) : Type _ := R

namespace PhiBase

variable {R : Type*} [CommRing R] (φ : R →+* R)

instance : CommRing (PhiBase φ) := inferInstanceAs (CommRing R)

instance [IsDomain R] : IsDomain (PhiBase φ) := inferInstanceAs (IsDomain R)

instance : Algebra R (PhiBase φ) := φ.toAlgebra

/-- The identity ring isomorphism between `R` and `PhiBase φ`. -/
def ringEquiv : R ≃+* PhiBase φ := RingEquiv.refl R

@[simp]
theorem algebraMap_apply (r : R) : algebraMap R (PhiBase φ) r = φ r := rfl

end PhiBase

/-- The pullback `φ^* M = R ⊗_{φ, R} M` of an `R`-module `M` along `φ : R →+* R`. -/
@[ext]
structure PhiPullback {R : Type*} [CommRing R] (φ : R →+* R) (M : Type*) [AddCommGroup M]
    [Module R M] where
  /-- Underlying tensor product element in `PhiBase φ ⊗[R] M`. -/
  toTensor : PhiBase φ ⊗[R] M

instance instAddCommGroupPhiPullback {R : Type*} [CommRing R] (φ : R →+* R) (M : Type*)
    [AddCommGroup M] [Module R M] : AddCommGroup (PhiPullback φ M) :=
  Equiv.addCommGroup
    { toFun := PhiPullback.toTensor
      invFun := PhiPullback.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instModulePhiPullback {R : Type*} [CommRing R] (φ : R →+* R) (M : Type*)
    [AddCommGroup M] [Module R M] : Module R (PhiPullback φ M) where
  smul a u := ⟨PhiBase.ringEquiv φ a • u.toTensor⟩
  one_smul u := PhiPullback.ext
    (by change PhiBase.ringEquiv φ 1 • u.toTensor = u.toTensor; rw [map_one, one_smul])
  mul_smul a b u := PhiPullback.ext
    (by change PhiBase.ringEquiv φ (a * b) • u.toTensor =
          PhiBase.ringEquiv φ a • (PhiBase.ringEquiv φ b • u.toTensor)
        rw [map_mul, mul_smul])
  smul_zero a := PhiPullback.ext
    (by change PhiBase.ringEquiv φ a • (0 : PhiBase φ ⊗[R] M) = 0; rw [smul_zero])
  smul_add a u v := PhiPullback.ext
    (by change PhiBase.ringEquiv φ a • (u.toTensor + v.toTensor) =
          PhiBase.ringEquiv φ a • u.toTensor + PhiBase.ringEquiv φ a • v.toTensor
        rw [smul_add])
  add_smul a b u := PhiPullback.ext
    (by change PhiBase.ringEquiv φ (a + b) • u.toTensor =
          PhiBase.ringEquiv φ a • u.toTensor + PhiBase.ringEquiv φ b • u.toTensor
        rw [map_add, add_smul])
  zero_smul u := PhiPullback.ext
    (by change PhiBase.ringEquiv φ 0 • u.toTensor = 0; rw [map_zero, zero_smul])

@[simp]
theorem toTensor_add {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M]
    [Module R M] (u v : PhiPullback φ M) :
    (u + v).toTensor = u.toTensor + v.toTensor := rfl

@[simp]
theorem toTensor_smul {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M]
    [Module R M] (a : R) (u : PhiPullback φ M) :
    (a • u).toTensor = (PhiBase.ringEquiv φ a) • u.toTensor := rfl

/-- Elementary tensor `x ⊗ₜ m` in `PhiPullback φ M`. -/
def phiTmul {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M] [Module R M]
    (x : PhiBase φ) (m : M) : PhiPullback φ M :=
  ⟨x ⊗ₜ[R] m⟩

@[simp]
theorem toTensor_phiTmul {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M]
    [Module R M] (x : PhiBase φ) (m : M) :
    (phiTmul φ x m).toTensor = x ⊗ₜ[R] m := rfl

@[simp]
theorem phiTmul_add {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M]
    [Module R M] (x : PhiBase φ) (m₁ m₂ : M) :
    phiTmul φ x (m₁ + m₂) = phiTmul φ x m₁ + phiTmul φ x m₂ :=
  PhiPullback.ext (TensorProduct.tmul_add (R := R) x m₁ m₂)

@[simp]
theorem phiTmul_zero {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M]
    [Module R M] (x : PhiBase φ) :
    phiTmul φ x (0 : M) = 0 :=
  PhiPullback.ext (TensorProduct.tmul_zero (R := R) _ x)

@[simp]
theorem phiTmul_neg {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M]
    [Module R M] (x : PhiBase φ) (m : M) :
    phiTmul φ x (-m) = -phiTmul φ x m :=
  PhiPullback.ext (TensorProduct.tmul_neg (R := R) x m)

@[simp]
theorem phiTmul_sub {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M]
    [Module R M] (x : PhiBase φ) (m₁ m₂ : M) :
    phiTmul φ x (m₁ - m₂) = phiTmul φ x m₁ - phiTmul φ x m₂ :=
  PhiPullback.ext (TensorProduct.tmul_sub (R := R) x m₁ m₂)

@[simp]
theorem phiTmul_nsmul {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M]
    [Module R M] (x : PhiBase φ) (n : ℕ) (m : M) :
    phiTmul φ x (n • m) = n • phiTmul φ x m :=
  PhiPullback.ext (map_nsmul (TensorProduct.mk R (PhiBase φ) M x) n m)

@[simp]
theorem phiTmul_zsmul {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M]
    [Module R M] (x : PhiBase φ) (n : ℤ) (m : M) :
    phiTmul φ x (n • m) = n • phiTmul φ x m :=
  PhiPullback.ext (map_zsmul (TensorProduct.mk R (PhiBase φ) M x) n m)

@[simp]
theorem phiPullback_smul_tmul {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*}
    [AddCommGroup M] [Module R M] (a : R) (x : PhiBase φ) (m : M) :
    a • phiTmul φ x m = phiTmul φ (PhiBase.ringEquiv φ a * x) m :=
  PhiPullback.ext (TensorProduct.smul_tmul' (R := R) (PhiBase.ringEquiv φ a) x m)

theorem phiPullback_tmul_smul {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*}
    [AddCommGroup M] [Module R M] (r : R) (m : M) :
    phiTmul φ 1 (r • m) = φ r • phiTmul φ 1 m := by
  apply PhiPullback.ext
  simp only [toTensor_phiTmul, toTensor_smul, ← TensorProduct.smul_tmul, Algebra.smul_def,
    PhiBase.algebraMap_apply]
  rfl

@[ext]
theorem phiPullback_hom_ext {R : Type*} [CommRing R] (φ : R →+* R) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f g : PhiPullback φ M →ₗ[R] N} (h : ∀ x m, f (phiTmul φ x m) = g (phiTmul φ x m)) :
    f = g := by
  ext ⟨u⟩
  induction u using TensorProduct.inductionOn with
  | tmul x m => exact h x m
  | add u v ihu ihv =>
    have hadd : (⟨u + v⟩ : PhiPullback φ M) = ⟨u⟩ + ⟨v⟩ := rfl
    rw [hadd, map_add, map_add, ihu, ihv]

/-- Pullback functoriality `φ^* f : φ^* M →ₗ[R] φ^* N` for an `R`-linear map `f : M →ₗ[R] N`. -/
def phiPullbackMap {R : Type*} [CommRing R] (φ : R →+* R) {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    PhiPullback φ M →ₗ[R] PhiPullback φ N where
  toFun u := ⟨f.baseChange (PhiBase φ) u.toTensor⟩
  map_add' u v := PhiPullback.ext (map_add (f.baseChange (PhiBase φ)) u.toTensor v.toTensor)
  map_smul' r u := PhiPullback.ext
    ((f.baseChange (PhiBase φ)).map_smul (PhiBase.ringEquiv φ r) u.toTensor)

@[simp]
theorem phiPullbackMap_tmul {R : Type*} [CommRing R] (φ : R →+* R) {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (x : PhiBase φ) (m : M) :
    phiPullbackMap φ f (phiTmul φ x m) = phiTmul φ x (f m) :=
  PhiPullback.ext (LinearMap.baseChange_tmul f x m)

@[simp]
theorem phiPullbackMap_id {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M]
    [Module R M] :
    phiPullbackMap φ (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext x m
  simp

@[simp]
theorem phiPullbackMap_comp {R : Type*} [CommRing R] (φ : R →+* R) {M N P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    phiPullbackMap φ (g.comp f) = (phiPullbackMap φ g).comp (phiPullbackMap φ f) := by
  ext x m
  simp

/-- Target wrapper equipping `N` with the twisted `R`-action `r • y = φ(r) • y`. -/
@[ext]
structure PhiTwistedTarget {R : Type*} [CommRing R] (_φ : R →+* R) (N : Type*) where
  /-- Underlying element of `N`. -/
  val : N

instance instAddCommGroupPhiTwistedTarget {R : Type*} [CommRing R] (φ : R →+* R) (N : Type*)
    [AddCommGroup N] : AddCommGroup (PhiTwistedTarget φ N) :=
  Equiv.addCommGroup
    { toFun := PhiTwistedTarget.val
      invFun := PhiTwistedTarget.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instModulePhiTwistedTarget {R : Type*} [CommRing R] (φ : R →+* R) (N : Type*)
    [AddCommGroup N] [Module R N] : Module R (PhiTwistedTarget φ N) where
  smul a u := ⟨φ a • u.val⟩
  one_smul u := PhiTwistedTarget.ext (by change φ 1 • u.val = u.val; rw [map_one, one_smul])
  mul_smul a b u := PhiTwistedTarget.ext
    (by change φ (a * b) • u.val = φ a • (φ b • u.val); rw [map_mul, mul_smul])
  smul_zero a := PhiTwistedTarget.ext (by change φ a • (0 : N) = 0; rw [smul_zero])
  smul_add a u v := PhiTwistedTarget.ext
    (by change φ a • (u.val + v.val) = φ a • u.val + φ a • v.val; rw [smul_add])
  add_smul a b u := PhiTwistedTarget.ext
    (by change φ (a + b) • u.val = φ a • u.val + φ b • u.val; rw [map_add, add_smul])
  zero_smul u := PhiTwistedTarget.ext (by change φ 0 • u.val = 0; rw [map_zero, zero_smul])

@[simp]
theorem val_add {R : Type*} [CommRing R] (φ : R →+* R) {N : Type*} [AddCommGroup N]
    (u v : PhiTwistedTarget φ N) :
    (u + v).val = u.val + v.val := rfl

@[simp]
theorem val_smul {R : Type*} [CommRing R] (φ : R →+* R) {N : Type*} [AddCommGroup N] [Module R N]
    (a : R) (u : PhiTwistedTarget φ N) :
    (a • u).val = φ a • u.val := rfl

/-- Canonical `R`-linear lift `φ^* M →ₗ[R] N` of a `φ`-semilinear map `g : M →ₛₗ[φ] N` `(8.4)`. -/
def phiSemilinearLift {R : Type*} [CommRing R] (φ : R →+* R) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (g : M →ₛₗ[φ] N) :
    PhiPullback φ M →ₗ[R] N :=
  let B : PhiBase φ →ₗ[R] M →ₗ[R] PhiTwistedTarget φ N :=
    { toFun := fun x ↦
        { toFun := fun m ↦ ⟨(PhiBase.ringEquiv φ).symm x • g m⟩
          map_add' := fun m₁ m₂ ↦ PhiTwistedTarget.ext (by
            change (PhiBase.ringEquiv φ).symm x • g (m₁ + m₂) =
              (PhiBase.ringEquiv φ).symm x • g m₁ + (PhiBase.ringEquiv φ).symm x • g m₂
            rw [map_add, smul_add])
          map_smul' := fun r m ↦ PhiTwistedTarget.ext (by
            change (PhiBase.ringEquiv φ).symm x • g (r • m) =
              φ r • ((PhiBase.ringEquiv φ).symm x • g m)
            have hgm : g (r • m) = φ r • g m := g.map_smul' r m
            rw [hgm, smul_smul, mul_comm, ← smul_smul]) }
      map_add' := fun x₁ x₂ ↦ by
        ext m
        exact add_smul ((PhiBase.ringEquiv φ).symm x₁) ((PhiBase.ringEquiv φ).symm x₂) (g m)
      map_smul' := fun r x ↦ by
        ext m
        change (PhiBase.ringEquiv φ).symm (r • x) • g m =
          φ r • ((PhiBase.ringEquiv φ).symm x • g m)
        have hrx : (PhiBase.ringEquiv φ).symm (r • x) = φ r * (PhiBase.ringEquiv φ).symm x := by
          rw [Algebra.smul_def, PhiBase.algebraMap_apply]
          rfl
        rw [hrx, mul_smul] }
  { toFun := fun u ↦ (TensorProduct.lift B u.toTensor).val
    map_add' := fun u v ↦ congrArg PhiTwistedTarget.val
      (map_add (TensorProduct.lift B) u.toTensor v.toTensor)
    map_smul' := fun a ⟨u⟩ ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul x m =>
        change ((TensorProduct.lift B) ((PhiBase.ringEquiv φ a • x) ⊗ₜ[R] m)).val =
          a • ((TensorProduct.lift B) (x ⊗ₜ[R] m)).val
        rw [TensorProduct.lift.tmul]
        change (PhiBase.ringEquiv φ).symm (PhiBase.ringEquiv φ a * x) • g m =
          a • ((PhiBase.ringEquiv φ).symm x • g m)
        rw [map_mul, RingEquiv.symm_apply_apply, mul_smul]
      | add u v ihu ihv =>
        change ((TensorProduct.lift B) (PhiBase.ringEquiv φ a • (u + v))).val =
          a • ((TensorProduct.lift B) (u + v)).val
        rw [smul_add, map_add, val_add, map_add, val_add, smul_add]
        exact congrArg₂ (· + ·) ihu ihv }

/-- Universal property of `φ^* M`: `R`-linear maps `φ^* M →ₗ[R] N` correspond bijectively to
`φ`-semilinear maps `M →ₛₗ[φ] N`. -/
def phiPullbackLinearEquivSemilinear {R : Type*} [CommRing R] (φ : R →+* R) (M N : Type*)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    (PhiPullback φ M →ₗ[R] N) ≃ (M →ₛₗ[φ] N) where
  toFun f :=
    { toFun := fun m ↦ f (phiTmul φ 1 m)
      map_add' := fun m₁ m₂ ↦ by rw [phiTmul_add, map_add]
      map_smul' := fun r m ↦ by rw [phiPullback_tmul_smul, f.map_smul] }
  invFun g := phiSemilinearLift φ g
  left_inv f := by
    ext x m
    change (PhiBase.ringEquiv φ).symm x • f (phiTmul φ 1 m) = f (phiTmul φ x m)
    have hx : phiTmul φ x m = (PhiBase.ringEquiv φ).symm x • phiTmul φ 1 m :=
      PhiPullback.ext (by simp [phiTmul, TensorProduct.smul_tmul'])
    rw [hx, f.map_smul]
  right_inv g := by
    ext m
    simp [phiSemilinearLift, phiTmul]

/-- Coordinate representation `φ^* M ≃ₗ[R] (ι →₀ R)` induced by a basis `b` of `M`. -/
def phiPullbackRepr {R ι M : Type*} [CommRing R] (φ : R →+* R) [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) : PhiPullback φ M ≃ₗ[R] (ι →₀ R) :=
  LinearEquiv.ofLinearMap
    { toFun := fun u ↦ ((b.baseChange (PhiBase φ)).repr u.toTensor).mapRange
        (PhiBase.ringEquiv φ).symm (map_zero _)
      map_add' := fun u v ↦ by
        ext i
        simp [map_add]
      map_smul' := fun r u ↦ by
        ext i
        simp [map_mul] }
    { toFun := fun f ↦ ⟨(b.baseChange (PhiBase φ)).repr.symm
        (f.mapRange (PhiBase.ringEquiv φ) (map_zero _))⟩
      map_add' := fun f g ↦ PhiPullback.ext (by
        have h : (f + g).mapRange (PhiBase.ringEquiv φ) (map_zero _) =
            f.mapRange (PhiBase.ringEquiv φ) (map_zero _) +
              g.mapRange (PhiBase.ringEquiv φ) (map_zero _) := by
          ext i
          simp [map_add]
        change (b.baseChange (PhiBase φ)).repr.symm _ =
          (b.baseChange (PhiBase φ)).repr.symm _ + (b.baseChange (PhiBase φ)).repr.symm _
        rw [h, map_add])
      map_smul' := fun r f ↦ PhiPullback.ext (by
        have h : (r • f).mapRange (PhiBase.ringEquiv φ) (map_zero _) =
            PhiBase.ringEquiv φ r • f.mapRange (PhiBase.ringEquiv φ) (map_zero _) := by
          ext i
          simp [map_mul]
        change (b.baseChange (PhiBase φ)).repr.symm _ =
          PhiBase.ringEquiv φ r • (b.baseChange (PhiBase φ)).repr.symm _
        rw [h, map_smul]) }
    (LinearMap.ext fun f ↦ by
      ext i
      simp)
    (LinearMap.ext fun ⟨u⟩ ↦ by
      apply PhiPullback.ext
      have h : (((b.baseChange (PhiBase φ)).repr u).mapRange
          (PhiBase.ringEquiv φ).symm (map_zero _)).mapRange
          (PhiBase.ringEquiv φ) (map_zero _) = (b.baseChange (PhiBase φ)).repr u := by
        ext i
        simp
      change (b.baseChange (PhiBase φ)).repr.symm _ = u
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [h, LinearEquiv.symm_apply_apply])

/-- A basis `b` of `M` pulls back to a basis `1 ⊗ₜ b i` of `φ^* M`. -/
def phiPullbackBasis {R ι M : Type*} [CommRing R] (φ : R →+* R) [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) : Module.Basis ι R (PhiPullback φ M) :=
  Module.Basis.ofRepr (phiPullbackRepr φ b)

@[simp]
theorem phiPullbackBasis_apply {R ι M : Type*} [CommRing R] (φ : R →+* R) [AddCommGroup M]
    [Module R M] (b : Module.Basis ι R M) (i : ι) :
    phiPullbackBasis φ b i = phiTmul φ 1 (b i) := by
  apply PhiPullback.ext
  change (b.baseChange (PhiBase φ)).repr.symm
    ((Finsupp.single i (1 : R)).mapRange (PhiBase.ringEquiv φ) (map_zero _)) =
    1 ⊗ₜ[R] b i
  have h : (Finsupp.single i (1 : R)).mapRange (PhiBase.ringEquiv φ) (map_zero _) =
      Finsupp.single i (1 : PhiBase φ) := by
    ext j
    simp
  rw [h, Module.Basis.repr_symm_single, Module.Basis.baseChange_apply, one_smul]

instance instFinitePhiPullback {R M : Type*} [CommRing R] (φ : R →+* R) [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Free R M] :
    Module.Finite R (PhiPullback φ M) :=
  Module.Finite.of_basis (phiPullbackBasis φ (Module.Free.chooseBasis R M))

instance instFreePhiPullback {R M : Type*} [CommRing R] (φ : R →+* R) [AddCommGroup M]
    [Module R M] [Module.Free R M] :
    Module.Free R (PhiPullback φ M) :=
  Module.Free.of_basis (phiPullbackBasis φ (Module.Free.chooseBasis R M))

@[simp]
theorem finrank_phiPullback {R M : Type*} [CommRing R] [StrongRankCondition R] (φ : R →+* R)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M] :
    Module.finrank R (PhiPullback φ M) = Module.finrank R M := by
  let b := Module.finBasis R M
  simp [Module.finrank_eq_card_basis (phiPullbackBasis φ b)]

/-- Pullback distributes over binary products of `R`-modules. -/
def phiPullbackProdEquiv {R : Type*} [CommRing R] (φ : R →+* R) (M N : Type*)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    PhiPullback φ (M × N) ≃ₗ[R] PhiPullback φ M × PhiPullback φ N :=
  let fwd : PhiPullback φ (M × N) →ₗ[R] PhiPullback φ M × PhiPullback φ N :=
    LinearMap.prod (phiPullbackMap φ (LinearMap.fst R M N))
      (phiPullbackMap φ (LinearMap.snd R M N))
  let invL : PhiPullback φ M →ₗ[R] PhiPullback φ (M × N) :=
    phiPullbackMap φ (LinearMap.inl R M N)
  let invR : PhiPullback φ N →ₗ[R] PhiPullback φ (M × N) :=
    phiPullbackMap φ (LinearMap.inr R M N)
  let fstP : PhiPullback φ M × PhiPullback φ N →ₗ[R] PhiPullback φ M :=
    LinearMap.fst R (PhiPullback φ M) (PhiPullback φ N)
  let sndP : PhiPullback φ M × PhiPullback φ N →ₗ[R] PhiPullback φ N :=
    LinearMap.snd R (PhiPullback φ M) (PhiPullback φ N)
  let inv : PhiPullback φ M × PhiPullback φ N →ₗ[R] PhiPullback φ (M × N) :=
    invL ∘ₗ fstP + invR ∘ₗ sndP
  have h11 : (phiPullbackMap φ (LinearMap.fst R M N)).comp invL = LinearMap.id := by
    ext x m
    simp [invL, phiPullbackMap_tmul]
  have h12 : (phiPullbackMap φ (LinearMap.fst R M N)).comp invR = 0 := by
    ext x n
    simp [invR, phiPullbackMap_tmul]
  have h21 : (phiPullbackMap φ (LinearMap.snd R M N)).comp invL = 0 := by
    ext x m
    simp [invL, phiPullbackMap_tmul]
  have h22 : (phiPullbackMap φ (LinearMap.snd R M N)).comp invR = LinearMap.id := by
    ext x n
    simp [invR, phiPullbackMap_tmul]
  LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun ⟨u₁, u₂⟩ ↦ Prod.ext
      (by
        change (phiPullbackMap φ (LinearMap.fst R M N)) (invL u₁ + invR u₂) = u₁
        rw [map_add, ← LinearMap.comp_apply, h11, ← LinearMap.comp_apply, h12]
        simp)
      (by
        change (phiPullbackMap φ (LinearMap.snd R M N)) (invL u₁ + invR u₂) = u₂
        rw [map_add, ← LinearMap.comp_apply, h21, ← LinearMap.comp_apply, h22]
        simp))
    (by
      apply phiPullback_hom_ext
      intro x p
      rcases p with ⟨m, n⟩
      have hp : (m, n) = (m, (0 : N)) + ((0 : M), n) := by ext <;> simp
      change invL (phiPullbackMap φ (LinearMap.fst R M N) (phiTmul φ x (m, n))) +
        invR (phiPullbackMap φ (LinearMap.snd R M N) (phiTmul φ x (m, n))) =
        phiTmul φ x (m, n)
      simp only [invL, invR, phiPullbackMap_tmul, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.inl_apply, LinearMap.inr_apply, ← phiTmul_add, ← hp])

end PhiPullback

/-! ### Section 8.5: Top Exterior Power and Determinant `det(φ_M)` -/

section TopExterior

/-- Matrix of `f : PhiPullback φ M →ₗ[R] N` with respect to bases `bM` of `M` and `bN` of `N`. -/
def phiMatrix {R : Type*} [CommRing R] (φ : R →+* R) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {d : ℕ} (bM : Module.Basis (Fin d) R M)
    (bN : Module.Basis (Fin d) R N) (f : PhiPullback φ M →ₗ[R] N) :
    Matrix (Fin d) (Fin d) R :=
  LinearMap.toMatrix (phiPullbackBasis φ bM) bN f

/-- Determinant `det(φ_M) ∈ R` with respect to a basis `b : Module.Basis (Fin d) R M`. -/
def detPhiM {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M] [Module R M]
    {d : ℕ} (b : Module.Basis (Fin d) R M) (f : PhiPullback φ M →ₗ[R] M) : R :=
  (phiMatrix φ b b f).det

theorem detPhiM_eq_basis_det {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M]
    [Module R M] {d : ℕ} (b : Module.Basis (Fin d) R M) (f : PhiPullback φ M →ₗ[R] M) :
    detPhiM φ b f = b.det (fun j ↦ f (phiPullbackBasis φ b j)) := by
  rw [detPhiM, phiMatrix, Module.Basis.det_apply]
  congr 1; ext i j
  simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]

/-- Induced structural map `φ^*(M^{∧ d}) ≅ (φ^* M)^{∧ d} →[f^{∧ d}] N^{∧ d}` `(8.5)`. -/
def topExteriorPhiMap {R : Type*} [CommRing R] (φ : R →+* R) {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (d : ℕ) (f : PhiPullback φ M →ₗ[R] N) :
    PhiPullback φ (⋀[R]^d M) →ₗ[R] ⋀[R]^d N :=
  let alt : M [⋀^Fin d]→ₗ[R] PhiTwistedTarget φ (⋀[R]^d N) :=
    { toFun := fun m ↦ ⟨exteriorPower.ιMulti R d (fun i ↦ f (phiTmul φ 1 (m i)))⟩
      map_update_add' := fun m i x y ↦ PhiTwistedTarget.ext (by
        have hfun : (fun j ↦ f (phiTmul φ 1 (Function.update m i (x + y) j))) =
            Function.update (fun j ↦ f (phiTmul φ 1 (m j))) i
              (f (phiTmul φ 1 x) + f (phiTmul φ 1 y)) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [phiTmul_add]
          · simp [hj]
        change exteriorPower.ιMulti R d _ =
          exteriorPower.ιMulti R d _ + exteriorPower.ιMulti R d _
        rw [hfun, AlternatingMap.map_update_add]
        congr 1 <;> (congr 1; ext j; by_cases hj : j = i <;> simp [hj]))
      map_update_smul' := fun m i r x ↦ PhiTwistedTarget.ext (by
        have hfun : (fun j ↦ f (phiTmul φ 1 (Function.update m i (r • x) j))) =
            Function.update (fun j ↦ f (phiTmul φ 1 (m j))) i
              (φ r • f (phiTmul φ 1 x)) := by
          ext j; by_cases hj : j = i
          · subst hj
            rw [Function.update_self, Function.update_self, phiPullback_tmul_smul, map_smul]
          · simp [hj]
        change exteriorPower.ιMulti R d _ = φ r • exteriorPower.ιMulti R d _
        rw [hfun, AlternatingMap.map_update_smul]
        congr 1; congr 1; ext j; by_cases hj : j = i <;> simp [hj])
      map_eq_zero_of_eq' := fun m i j hm hij ↦ PhiTwistedTarget.ext (by
        change exteriorPower.ιMulti R d (fun k ↦ f (phiTmul φ 1 (m k))) = 0
        exact (exteriorPower.ιMulti R d).map_eq_zero_of_eq _
          (congrArg (fun x ↦ f (phiTmul φ 1 x)) hm) hij) }
  let gLinear := exteriorPower.alternatingMapLinearEquiv alt
  let gSemi : (⋀[R]^d M) →ₛₗ[φ] (⋀[R]^d N) :=
    { toFun := fun u ↦ (gLinear u).val
      map_add' := fun u₁ u₂ ↦ congrArg PhiTwistedTarget.val (map_add gLinear u₁ u₂)
      map_smul' := fun r u ↦ congrArg PhiTwistedTarget.val (gLinear.map_smul r u) }
  phiSemilinearLift φ gSemi

@[simp]
theorem topExteriorPhiMap_tmul_ιMulti {R : Type*} [CommRing R] (φ : R →+* R) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (d : ℕ)
    (f : PhiPullback φ M →ₗ[R] N) (m : Fin d → M) :
    topExteriorPhiMap φ d f (phiTmul φ 1 (exteriorPower.ιMulti R d m)) =
      exteriorPower.ιMulti R d (fun i ↦ f (phiTmul φ 1 (m i))) := by
  dsimp only [topExteriorPhiMap]
  have hlift : ∀ g : (⋀[R]^d M) →ₛₗ[φ] (⋀[R]^d N), ∀ u : ⋀[R]^d M,
      phiSemilinearLift φ g (phiTmul φ 1 u) = g u := fun g u ↦ by
    have h := (phiPullbackLinearEquivSemilinear φ (⋀[R]^d M) (⋀[R]^d N)).apply_symm_apply g
    exact DFunLike.congr_fun h u
  rw [hlift]
  exact congrArg PhiTwistedTarget.val (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ m)

/-- On the basis element `v = b_0 ∧ ... ∧ b_{d-1}`, `φ_{M^{∧ d}}(1 ⊗ v) = det(φ_M) • v` `(8.5)`. -/
theorem topExteriorPhiMap_tmul_basis {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*}
    [AddCommGroup M] [Module R M] {d : ℕ} (b : Module.Basis (Fin d) R M)
    (f : PhiPullback φ M →ₗ[R] M) :
    topExteriorPhiMap φ d f (phiTmul φ 1 (exteriorPower.ιMulti R d b)) =
      detPhiM φ b f • exteriorPower.ιMulti R d b := by
  rw [topExteriorPhiMap_tmul_ιMulti, Module.Basis.exteriorPower_ιMulti_eq_det_smul,
    detPhiM_eq_basis_det]
  exact congrArg (· • exteriorPower.ιMulti R d b)
    (congrArg b.det (funext fun j ↦ congrArg f (phiPullbackBasis_apply φ b j).symm))

/-- Change-of-basis transformation law `det(φ_M)' * u = φ(u) * det(φ_M)` `(8.5)`. -/
theorem detPhiM_change_basis {R : Type*} [CommRing R] (φ : R →+* R) {M : Type*} [AddCommGroup M]
    [Module R M] {d : ℕ} (b b' : Module.Basis (Fin d) R M) (f : PhiPullback φ M →ₗ[R] M) :
    detPhiM φ b' f * (b.toMatrix (⇑b')).det = φ (b.toMatrix (⇑b')).det * detPhiM φ b f := by
  let P : Matrix (Fin d) (Fin d) R := b.toMatrix (⇑b')
  let Q : Matrix (Fin d) (Fin d) R := b'.toMatrix (⇑b)
  have hQP : Q * P = 1 := by
    ext i j
    simp only [Q, P, Matrix.mul_apply, Matrix.one_apply, Module.Basis.toMatrix_apply]
    have h0 := congrArg (fun v ↦ b'.repr v i) (b.sum_repr (b' j))
    rw [Module.Basis.repr_self, Finsupp.single_apply, map_sum] at h0
    simpa [Finsupp.smul_apply, smul_eq_mul, mul_comm, eq_comm] using h0
  have hmat : phiMatrix φ b' b' f = Q * phiMatrix φ b b f * P.map φ := by
    ext i j
    simp only [phiMatrix, LinearMap.toMatrix_apply, Matrix.mul_apply, Matrix.map_apply, Q, P,
      Module.Basis.toMatrix_apply]
    have hb'j : phiPullbackBasis φ b' j = ∑ l, φ (b.repr (b' j) l) • phiPullbackBasis φ b l := by
      rw [phiPullbackBasis_apply]
      conv_lhs => rw [← b.sum_repr (b' j)]
      have htsum : ∀ (s : Finset (Fin d)) (g : Fin d → M),
          phiTmul φ 1 (∑ l ∈ s, g l) = ∑ l ∈ s, phiTmul φ 1 (g l) := fun s g ↦ by
        induction s using Finset.cons_induction with
        | empty => simp [phiTmul_zero]
        | cons a s ha ih => simp [Finset.sum_insert ha, phiTmul_add, ih]
      rw [htsum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [phiPullback_tmul_smul, phiPullbackBasis_apply]
    have h1 : b'.repr (f (phiPullbackBasis φ b' j)) i =
        ∑ l, φ (b.repr (b' j) l) * b'.repr (f (phiPullbackBasis φ b l)) i := by
      rw [hb'j, map_sum, map_sum]
      have hsa : ∀ (s : Finset (Fin d)) (g : Fin d → Fin d →₀ R),
          (∑ l ∈ s, g l) i = ∑ l ∈ s, g l i := fun s g ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha _ => simp [Finset.sum_insert ha]
      rw [hsa]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [h1]
    have hfl : ∀ l, b'.repr (f (phiPullbackBasis φ b l)) i =
        ∑ m, b'.repr (b m) i * b.repr (f (phiPullbackBasis φ b l)) m := fun l ↦ by
      have h := congrArg (fun v ↦ b'.repr v i) (b.sum_repr (f (phiPullbackBasis φ b l)))
      rw [map_sum] at h
      simpa [Finsupp.smul_apply, smul_eq_mul, mul_comm] using h.symm
    simp_rw [hfl, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have hmapdet : (P.map φ).det = φ P.det := by
    change (φ.mapMatrix P).det = φ P.det
    exact (RingHom.map_det φ P).symm
  rw [detPhiM, hmat, Matrix.det_mul, Matrix.det_mul, hmapdet, detPhiM]
  calc
    Q.det * (phiMatrix φ b b f).det * φ P.det * P.det
      = (phiMatrix φ b b f).det * φ P.det * (Q * P).det := by
        rw [Matrix.det_mul]; ring
    _ = φ P.det * (phiMatrix φ b b f).det := by
        rw [hQP, Matrix.det_one]; ring

/-- A linear map between finite free modules is bijective iff its matrix is a unit. -/
theorem linearMap_bijective_iff_isUnit_toMatrix {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {d : ℕ}
    (b₁ : Module.Basis (Fin d) R M) (b₂ : Module.Basis (Fin d) R N) (f : M →ₗ[R] N) :
    Function.Bijective f ↔ IsUnit (LinearMap.toMatrix b₁ b₂ f) := by
  constructor
  · intro hf
    let e := LinearEquiv.ofBijective f hf
    have hAB : LinearMap.toMatrix b₁ b₂ e.toLinearMap *
        LinearMap.toMatrix b₂ b₁ e.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix_comp b₂ b₁ b₂,
        show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
          LinearMap.ext fun x ↦ e.apply_symm_apply x, LinearMap.toMatrix_id]
    have hBA : LinearMap.toMatrix b₂ b₁ e.symm.toLinearMap *
        LinearMap.toMatrix b₁ b₂ e.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix_comp b₁ b₂ b₁,
        show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
          LinearMap.ext fun x ↦ e.symm_apply_apply x, LinearMap.toMatrix_id]
    exact ⟨⟨_, _, hAB, hBA⟩, rfl⟩
  · rintro ⟨u, hu⟩
    let g : N →ₗ[R] M := Matrix.toLin b₂ b₁ u.inv
    have hfg : f.comp g = LinearMap.id := by
      have hf' : f = Matrix.toLin b₁ b₂ u.val := by
        rw [hu]; exact (Matrix.toLin_toMatrix b₁ b₂ f).symm
      rw [hf', ← Matrix.toLin_mul b₂ b₁ b₂, u.val_inv, Matrix.toLin_one]
    have hgf : g.comp f = LinearMap.id := by
      have hf' : f = Matrix.toLin b₁ b₂ u.val := by
        rw [hu]; exact (Matrix.toLin_toMatrix b₁ b₂ f).symm
      rw [hf', ← Matrix.toLin_mul b₁ b₂ b₁, u.inv_val, Matrix.toLin_one]
    exact ⟨fun x y hxy ↦ by
        have := congrArg g hxy
        simpa [LinearMap.comp_apply] using
          (LinearMap.congr_fun hgf x).symm.trans (this.trans (LinearMap.congr_fun hgf y)),
      fun y ↦ ⟨g y, LinearMap.congr_fun hfg y⟩⟩

/-- `(M, φ_M)` has bijective `φ_M` iff `det(φ_M) ∈ Rˣ` `(8.5)`. -/
theorem isBijective_phiMap_iff_isUnit_detPhiM {R : Type*} [CommRing R] (φ : R →+* R)
    {M : Type*} [AddCommGroup M] [Module R M] {d : ℕ} (b : Module.Basis (Fin d) R M)
    (f : PhiPullback φ M →ₗ[R] M) :
    Function.Bijective f ↔ IsUnit (detPhiM φ b f) := by
  rw [detPhiM, ← Matrix.isUnit_iff_isUnit_det, phiMatrix]
  exact linearMap_bijective_iff_isUnit_toMatrix (phiPullbackBasis φ b) b f

/-- `f : PhiPullback φ M →ₗ[R] M` is an isogeny iff `det(φ_M) ≠ 0` `(8.5)`. -/
theorem isIsogeny_iff_detPhiM_ne_zero {R : Type*} (K : Type*) [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (φ : R →+* R)
    {M : Type*} [AddCommGroup M] [Module R M] {d : ℕ} (b : Module.Basis (Fin d) R M)
    (f : PhiPullback φ M →ₗ[R] M) :
    IsIsogeny K f ↔ detPhiM φ b f ≠ 0 := by
  have hmat : LinearMap.toMatrix ((phiPullbackBasis φ b).baseChange K) (b.baseChange K)
      (LinearMap.baseChange K f) = (phiMatrix φ b b f).map (algebraMap R K) := by
    ext i j
    simp [phiMatrix, LinearMap.toMatrix_apply, LinearMap.baseChange_tmul,
      Algebra.algebraMap_eq_smul_one]
  rw [IsIsogeny, linearMap_bijective_iff_isUnit_toMatrix ((phiPullbackBasis φ b).baseChange K)
    (b.baseChange K), hmat, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : ((phiMatrix φ b b f).map (algebraMap R K)).det = algebraMap R K (detPhiM φ b f) := by
    change ((algebraMap R K).mapMatrix (phiMatrix φ b b f)).det = algebraMap R K (detPhiM φ b f)
    exact (RingHom.map_det (algebraMap R K) (phiMatrix φ b b f)).symm
  rw [hdet, ne_eq, map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K)]

/-- Multiplicativity of `det(φ_M)` over split short exact sequences up to `φ(u)/u` `(8.5)`. -/
theorem detPhiM_mul_of_split {R : Type*} [CommRing R] [Nontrivial R] (φ : R →+* R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] {d₁ d₂ d₃ : ℕ}
    (b₁ : Module.Basis (Fin d₁) R M₁) (b₂ : Module.Basis (Fin d₂) R M₂)
    (b₃ : Module.Basis (Fin d₃) R M₃) (i : M₁ →ₗ[R] M₂) (p : M₂ →ₗ[R] M₃)
    (r : M₂ →ₗ[R] M₁) (s : M₃ →ₗ[R] M₂)
    (hrf : r.comp i = LinearMap.id) (hgs : p.comp s = LinearMap.id)
    (hgf : p.comp i = 0) (hrs : r.comp s = 0) (htot : i.comp r + s.comp p = LinearMap.id)
    (f₁ : PhiPullback φ M₁ →ₗ[R] M₁) (f₂ : PhiPullback φ M₂ →ₗ[R] M₂)
    (f₃ : PhiPullback φ M₃ →ₗ[R] M₃)
    (hci : i.comp f₁ = f₂.comp (phiPullbackMap φ i))
    (hcp : p.comp f₂ = f₃.comp (phiPullbackMap φ p)) :
    ∃ u : Rˣ, detPhiM φ b₂ f₂ * u = φ u * (detPhiM φ b₁ f₁ * detPhiM φ b₃ f₃) := by
  let v : Fin (d₁ + d₃) → M₂ :=
    Sum.elim (fun j₁ ↦ i (b₁ j₁)) (fun j₃ ↦ s (b₃ j₃)) ∘ finSumFinEquiv.symm
  have hv_li : LinearIndependent R v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type] at hc
    simp only [v, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at hc
    intro j; obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective j
    rcases k with j₁ | j₃
    · have h1 := congrArg r hc
      simp only [map_add, map_sum, map_smul, map_zero, ← LinearMap.comp_apply, hrf, hrs,
        LinearMap.id_apply, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, add_zero] at h1
      exact Fintype.linearIndependent_iff.mp b₁.linearIndependent _ h1 j₁
    · have h2 := congrArg p hc
      simp only [map_add, map_sum, map_smul, map_zero, ← LinearMap.comp_apply, hgf, hgs,
        LinearMap.id_apply, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, zero_add] at h2
      exact Fintype.linearIndependent_iff.mp b₃.linearIndependent _ h2 j₃
  have hv_sp : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro m₂ _
    have hm₂ := (LinearMap.congr_fun htot m₂).symm
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply] at hm₂
    rw [hm₂]; refine Submodule.add_mem _ ?_ ?_
    · rw [← b₁.sum_repr (r m₂), map_sum]
      refine Submodule.sum_mem _ fun j₁ _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨finSumFinEquiv (Sum.inl j₁), by simp [v]⟩
    · rw [← b₃.sum_repr (p m₂), map_sum]
      refine Submodule.sum_mem _ fun j₃ _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨finSumFinEquiv (Sum.inr j₃), by simp [v]⟩
  let b₂' : Module.Basis (Fin (d₁ + d₃)) R M₂ := Module.Basis.mk hv_li hv_sp
  have hb₂'_inl : ∀ j₁, b₂' (finSumFinEquiv (Sum.inl j₁)) = i (b₁ j₁) := fun j₁ ↦ by
    simp [b₂', Module.Basis.coe_mk, v]
  have hb₂'_inr : ∀ j₃, b₂' (finSumFinEquiv (Sum.inr j₃)) = s (b₃ j₃) := fun j₃ ↦ by
    simp [b₂', Module.Basis.coe_mk, v]
  have hrepr : ∀ m₂ : M₂, b₂'.repr m₂ = Finsupp.equivFunOnFinite.symm
      (Sum.elim (b₁.repr (r m₂)) (b₃.repr (p m₂)) ∘ finSumFinEquiv.symm) := fun m₂ ↦ by
    ext j
    refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b₂'.linearIndependent
      (fun k ↦ b₂'.repr m₂ k - Finsupp.equivFunOnFinite.symm
        (Sum.elim (b₁.repr (r m₂)) (b₃.repr (p m₂)) ∘ finSumFinEquiv.symm) k) ?_ j)
    simp_rw [sub_smul, Finset.sum_sub_distrib, b₂'.sum_repr, ← Equiv.sum_comp finSumFinEquiv,
      Fintype.sum_sum_type]
    simp only [hb₂'_inl, hb₂'_inr, ← map_smul, ← map_sum, Finsupp.coe_equivFunOnFinite_symm,
      Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      b₁.sum_repr, b₃.sum_repr]
    exact sub_eq_zero.mpr (LinearMap.congr_fun htot m₂).symm
  have hrepr_inl : ∀ m₂ i₁, b₂'.repr m₂ (finSumFinEquiv (Sum.inl i₁)) = b₁.repr (r m₂) i₁ :=
    fun m₂ i₁ ↦ by simp [hrepr]
  have hrepr_inr : ∀ m₂ i₃, b₂'.repr m₂ (finSumFinEquiv (Sum.inr i₃)) = b₃.repr (p m₂) i₃ :=
    fun m₂ i₃ ↦ by simp [hrepr]
  let B : Matrix (Fin d₁ ⊕ Fin d₃) (Fin d₁ ⊕ Fin d₃) R :=
    (phiMatrix φ b₂' b₂' f₂).submatrix finSumFinEquiv finSumFinEquiv
  have hf2_inl : ∀ j₁, f₂ (phiPullbackBasis φ b₂' (finSumFinEquiv (Sum.inl j₁))) =
      i (f₁ (phiPullbackBasis φ b₁ j₁)) := fun j₁ ↦ by
    have hpb : phiPullbackBasis φ b₂' (finSumFinEquiv (Sum.inl j₁)) =
        phiPullbackMap φ i (phiPullbackBasis φ b₁ j₁) := by
      rw [phiPullbackBasis_apply, hb₂'_inl, ← phiPullbackMap_tmul, phiPullbackBasis_apply]
    rw [hpb, ← LinearMap.comp_apply, ← hci, LinearMap.comp_apply]
  have hB11 : B.toBlocks₁₁ = phiMatrix φ b₁ b₁ f₁ := by
    ext i₁ j₁
    simp only [B, Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply, phiMatrix,
      LinearMap.toMatrix_apply, hrepr_inl, hf2_inl]
    rw [← LinearMap.comp_apply, hrf, LinearMap.id_apply]
  have hB21 : B.toBlocks₂₁ = 0 := by
    ext i₃ j₁
    simp only [B, Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, phiMatrix,
      LinearMap.toMatrix_apply, Matrix.zero_apply, hrepr_inr, hf2_inl]
    rw [← LinearMap.comp_apply, hgf, LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
  have hB22 : B.toBlocks₂₂ = phiMatrix φ b₃ b₃ f₃ := by
    ext i₃ j₃
    simp only [B, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, phiMatrix,
      LinearMap.toMatrix_apply, hrepr_inr]
    have hpb : phiPullbackBasis φ b₂' (finSumFinEquiv (Sum.inr j₃)) =
        phiPullbackMap φ s (phiPullbackBasis φ b₃ j₃) := by
      rw [phiPullbackBasis_apply, hb₂'_inr, ← phiPullbackMap_tmul, phiPullbackBasis_apply]
    have hpf2 : p (f₂ (phiPullbackBasis φ b₂' (finSumFinEquiv (Sum.inr j₃)))) =
        f₃ (phiPullbackBasis φ b₃ j₃) := by
      rw [hpb, ← LinearMap.comp_apply, hcp, LinearMap.comp_apply]
      change f₃ ((phiPullbackMap φ p ∘ₗ phiPullbackMap φ s) (phiPullbackBasis φ b₃ j₃)) = _
      rw [← phiPullbackMap_comp, hgs, phiPullbackMap_id, LinearMap.id_apply]
    rw [hpf2]
  have hdet' : detPhiM φ b₂' f₂ = detPhiM φ b₁ f₁ * detPhiM φ b₃ f₃ := by
    have hBdet : B.det = detPhiM φ b₂' f₂ :=
      Matrix.det_submatrix_equiv_self finSumFinEquiv (phiMatrix φ b₂' b₂' f₂)
    rw [← hBdet, ← Matrix.fromBlocks_toBlocks B, hB21, Matrix.det_fromBlocks_zero₂₁, hB11, hB22]
    rfl
  have hd : d₂ = d₁ + d₃ :=
    (Fintype.card_fin d₂).symm.trans
      ((Fintype.card_eq.mpr ⟨b₂.indexEquiv b₂'⟩).trans (Fintype.card_fin (d₁ + d₃)))
  let b₂₀ : Module.Basis (Fin (d₁ + d₃)) R M₂ := b₂.reindex (finCongr hd)
  have hdet0 : detPhiM φ b₂₀ f₂ = detPhiM φ b₂ f₂ := by
    have hsub : phiMatrix φ b₂₀ b₂₀ f₂ =
        (phiMatrix φ b₂ b₂ f₂).submatrix (finCongr hd).symm (finCongr hd).symm := by
      ext a c; simp [b₂₀, phiMatrix, LinearMap.toMatrix_apply, phiPullbackBasis_apply]
    rw [detPhiM, hsub, Matrix.det_submatrix_equiv_self]; rfl
  have hunit : IsUnit (b₂'.toMatrix (⇑b₂₀)).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact ⟨⟨b₂'.toMatrix (⇑b₂₀), b₂₀.toMatrix (⇑b₂'),
      b₂'.toMatrix_mul_toMatrix_flip b₂₀, b₂₀.toMatrix_mul_toMatrix_flip b₂'⟩, rfl⟩
  refine ⟨hunit.unit, ?_⟩
  have hcb := detPhiM_change_basis φ b₂' b₂₀ f₂
  rw [hdet0, hdet'] at hcb; exact hcb

end TopExterior

end

end Papers.arxiv_2003_11950
