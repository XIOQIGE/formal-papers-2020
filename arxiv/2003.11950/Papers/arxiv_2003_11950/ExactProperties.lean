module

public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Papers.arxiv_2003_11950.Defs

import Mathlib.CategoryTheory.Abelian.Images

/-!
# Exactness Properties of the Functor `F` and Rank Function `rk`

Formalization of Sections 2 (`Properties of F`) and 3 (`Properties of rk`) of Jonathan Pottharst,
*Harder–Narasimhan theory* (`arXiv:2003.11950v1`).

## Main declarations

- `Papers.arxiv_2003_11950.HNCategoryData.strictSubobjectOrderIso`: order isomorphism
  `StrictSubobject E X ≃o Subobject (F.obj X)` `(2.1)`.
- `Papers.arxiv_2003_11950.mono_of_mono_map`,
  `Papers.arxiv_2003_11950.mono_of_isIso_map`,
  `Papers.arxiv_2003_11950.HNCategoryData.mono_map_of_mono`: reflection and preservation of
  monomorphisms along `F` `(2.2)`–`(2.3)`.
- `Papers.arxiv_2003_11950.HNCategoryData.imageSubobj`,
  `Papers.arxiv_2003_11950.HNCategoryData.saturation`: saturation of an arbitrary subobject
  `X' : Subobject X` and its universal properties `(2.4)`–`(2.5)`.
- `Papers.arxiv_2003_11950.HNCategoryData.hasKernel`,
  `Papers.arxiv_2003_11950.HNCategoryData.isInflation_kernel_ι`,
  `Papers.arxiv_2003_11950.HNCategoryData.hasImage`,
  `Papers.arxiv_2003_11950.HNCategoryData.conflation_kernel_factorThruImage`: existence of
  kernels and images in `C` with canonical quotient conflation `X / ker f ≅ image f` `(2.7)`.
- `Papers.arxiv_2003_11950.HNCategoryData.supSubobj`,
  `Papers.arxiv_2003_11950.HNCategoryData.infSubobj`,
  `Papers.arxiv_2003_11950.HNCategoryData.latticeSubobject`,
  `Papers.arxiv_2003_11950.HNCategoryData.conflation_inf_biprod_sup`,
  `Papers.arxiv_2003_11950.HNCategoryData.isStrictSubobject_inf`: lattice operations `⊔`, `⊓` on
  `Subobject X`, conflation `0 → X' ⊓ X'' → X' ⊞ X'' → X' ⊔ X'' → 0`, and strictness of
  intersections of strict subobjects `(2.8)`–`(2.9)`.
- `Papers.arxiv_2003_11950.HNCategoryData.isIso_secondIsoMap`,
  `Papers.arxiv_2003_11950.HNCategoryData.mono_secondIsoQuotMap`: second isomorphism theorem
  `X' / (X' ⊓ X'') ≅ (X' ⊔ X'') / X''` and embedding into `X / X''` `(2.10)`.
- `Papers.arxiv_2003_11950.HNCategoryData.isArtinianObject`,
  `Papers.arxiv_2003_11950.HNCategoryData.isNoetherianObject`,
  `Papers.arxiv_2003_11950.HNCategoryData.strictMono_chain_length_le_rk`,
  `Papers.arxiv_2003_11950.HNCategoryData.exists_compositionSeries`,
  `Papers.arxiv_2003_11950.HNCategoryData.exists_greatest_of_sup_closed`: finite length of
  objects in `D` bounded by `rk` and maximal elements of nonempty `⊔`-closed collections `(3.1)`.
- `Papers.arxiv_2003_11950.HNCategoryData.objRank_saturation`,
  `Papers.arxiv_2003_11950.HNCategoryData.saturation_eq_of_objRank_eq`,
  `Papers.arxiv_2003_11950.HNCategoryData.saturation_eq_top_of_objRank_eq`: rank invariance and
  equality detection for saturation `(3.2)`.

## Source correspondence

Corresponds to `HN.tex` (`arXiv:2003.11950v1`), Sections 2–3:

- `(2.1)`: `strictSubobjectOrderIso`.
- `(2.2)`–`(2.3)`: `mono_of_mono_map`, `mono_of_isIso_map`, `mono_map_of_mono`.
- `(2.4)`–`(2.5)`: `imageSubobj`, `saturation`, `le_saturation`, `saturation_le_saturation_iff`,
  `saturation_eq_saturation_iff`, `saturation_idem`, `isGreatest_saturation_fiber`,
  `unique_strict_in_fiber`, `isLeast_saturation_strict_above`, `isIso_map_ofLE_saturation`,
  `eq_saturation_of_isIso_map_ofLE`.
- `(2.7)`: `hasKernel`, `isInflation_kernel_ι`, `hasImage`, `conflation_kernel_factorThruImage`.
- `(2.8)`–`(2.9)`: `supSubobj`, `infSubobj`, `latticeSubobject`, `conflation_inf_biprod_sup`,
  `isStrictSubobject_inf`.
- `(2.10)`: `isInflation_ofLE_of_isStrictSubobject`, `secondIsoMap`, `isIso_secondIsoMap`,
  `secondIsoQuotMap`, `mono_secondIsoQuotMap`.
- `(3.1)`: `rk_subobject_le`, `rk_subobject_eq_iff_eq`, `strictMono_rk_subobject`,
  `strictMono_chain_length_le_rk`, `isArtinianObject`, `isNoetherianObject`,
  `IsCompositionSeries`, `exists_compositionSeries`, `exists_greatest_of_sup_closed`.
- `(3.2)`: `objRank_saturation`, `saturation_eq_of_objRank_eq`, `saturation_eq_top_of_objRank_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2003_11950

open CategoryTheory CategoryTheory.Limits TauCeti

noncomputable section

section FaithfulReflection

variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D) [F.Faithful]

/-- If `F.map f` is a monomorphism in `D`, then `f` is a monomorphism in `C`. -/
theorem mono_of_mono_map {X Y : C} (f : X ⟶ Y) (hf : Mono (F.map f)) : Mono f where
  right_cancellation {Z} g₁ g₂ h := by
    apply F.map_injective
    apply (cancel_mono (F.map f)).mp
    rw [← F.map_comp, ← F.map_comp, h]

/-- If `F.map f` is an isomorphism in `D`, then `f` is a monomorphism in `C`. -/
theorem mono_of_isIso_map {X Y : C} (f : X ⟶ Y) (hf : IsIso (F.map f)) : Mono f :=
  mono_of_mono_map F f inferInstance

end FaithfulReflection

namespace HNCategoryData

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V] (H : HNCategoryData E D F V)

/-! ### Section 2.1–2.3: Order isomorphism of subobjects and preservation of monomorphisms -/

include H in
/-- Order isomorphism between strict subobjects of `X` in `(C, E)` and subobjects of `F.obj X`
in `D`. -/
def strictSubobjectOrderIso (X : C) : StrictSubobject E X ≃o Subobject (F.obj X) where
  toEquiv := Equiv.ofBijective H.mapStrictSubobject (H.mapStrictSubobject_bijective X)
  map_rel_iff' {s₁ s₂} := by
    change H.mapStrictSubobject s₁ ≤ H.mapStrictSubobject s₂ ↔ s₁.1 ≤ s₂.1
    refine ⟨fun hF ↦ ?_, fun hle ↦ ?_⟩
    · have : Mono (F.map s₁.1.arrow) := H.mono_map_strictSubobject s₁
      have : Mono (F.map s₂.1.arrow) := H.mono_map_strictSubobject s₂
      rw [mapStrictSubobject_def, mapStrictSubobject_def] at hF
      have hzF : F.map (s₁.1.arrow ≫ s₂.quotπ) = 0 := by
        rw [F.map_comp, ← Subobject.ofMkLEMk_comp hF, Category.assoc, ← F.map_comp,
          s₂.arrow_comp_quotπ, F.map_zero, comp_zero]
      have hz : s₁.1.arrow ≫ s₂.quotπ = 0 := F.map_injective (by simpa using hzF)
      have hpair₂ := E.isKernelCokernelPair _ s₂.conflation
      exact Subobject.le_of_comm (hpair₂.lift s₁.1.arrow hz) (hpair₂.lift_f s₁.1.arrow hz)
    · have : Mono (F.map s₁.1.arrow) := H.mono_map_strictSubobject s₁
      have : Mono (F.map s₂.1.arrow) := H.mono_map_strictSubobject s₂
      rw [mapStrictSubobject_def, mapStrictSubobject_def]
      refine Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE s₁.1 s₂.1 hle)) ?_
      rw [← F.map_comp, Subobject.ofLE_arrow]

@[simp]
theorem strictSubobjectOrderIso_apply (X : C) (s : StrictSubobject E X) :
    H.strictSubobjectOrderIso X s = H.mapStrictSubobject s := rfl

@[simp]
theorem mapStrictSubobject_strictSubobjectOrderIso_symm (X : C) (t : Subobject (F.obj X)) :
    H.mapStrictSubobject ((H.strictSubobjectOrderIso X).symm t) = t :=
  (H.strictSubobjectOrderIso X).apply_symm_apply t

@[simp]
theorem strictSubobjectOrderIso_symm_mapStrictSubobject (X : C) (s : StrictSubobject E X) :
    (H.strictSubobjectOrderIso X).symm (H.mapStrictSubobject s) = s :=
  (H.strictSubobjectOrderIso X).symm_apply_apply s

include H in
/-- `F` sends every monomorphism in `C` to a monomorphism in `D`. -/
theorem mono_map_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] : Mono (F.map f) := by
  let k := kernel.ι (F.map f)
  let K : StrictSubobject E X := (H.strictSubobjectOrderIso X).symm (Subobject.mk k)
  have hK : H.mapStrictSubobject K = Subobject.mk k :=
    H.mapStrictSubobject_strictSubobjectOrderIso_symm X (Subobject.mk k)
  have : Mono (F.map K.1.arrow) := H.mono_map_strictSubobject K
  rw [mapStrictSubobject_def] at hK
  let e : F.obj (K.1 : C) ≅ kernel (F.map f) := Subobject.isoOfMkEqMk _ _ hK
  have he : e.hom ≫ k = F.map K.1.arrow := Subobject.ofMkLEMk_comp hK.le
  have hzF : F.map (K.1.arrow ≫ f) = 0 := by
    rw [F.map_comp, ← he, Category.assoc]
    simp [k]
  have hz : K.1.arrow ≫ f = 0 := F.map_injective (by simpa using hzF)
  have hK0 : K.1.arrow = 0 := (cancel_mono f).mp (by simpa using hz)
  have hk0 : k = 0 := by
    have : e.hom ≫ k = 0 := by rw [he, hK0, F.map_zero]
    exact (cancel_epi e.hom).mp (by simpa using this)
  exact Preadditive.mono_of_kernel_zero hk0

/-! ### Section 2.4–2.5: Saturation of a subobject -/

/-- The subobject of `F.obj X` given by the image of `F.map X'.arrow` for `X' : Subobject X`. -/
def imageSubobj {X : C} (X' : Subobject X) : Subobject (F.obj X) :=
  let _ := H
  Subobject.mk (Limits.image.ι (F.map X'.arrow))

theorem imageSubobj_def {X : C} (X' : Subobject X) :
    H.imageSubobj X' = Subobject.mk (Limits.image.ι (F.map X'.arrow)) := rfl

include H in
/-- For a strict subobject `s`, `H.imageSubobj s.1` coincides with `H.mapStrictSubobject s`. -/
@[simp]
theorem imageSubobj_coe_strict {X : C} (s : StrictSubobject E X) :
    H.imageSubobj s.1 = H.mapStrictSubobject s := by
  have : Mono (F.map s.1.arrow) := H.mono_map_strictSubobject s
  rw [imageSubobj_def, mapStrictSubobject_def]
  exact Subobject.mk_eq_mk_of_comm _ _ (Limits.imageMonoIsoSource (F.map s.1.arrow))
    (Limits.imageMonoIsoSource_hom_self _)

/-- `H.imageSubobj` is monotone in `X' : Subobject X`. -/
theorem imageSubobj_monotone {X : C} : Monotone (H.imageSubobj (X := X)) := by
  intro X' X'' hle
  rw [imageSubobj_def, imageSubobj_def]
  have hfac : F.map X'.arrow =
      (F.map (Subobject.ofLE X' X'' hle) ≫ Limits.factorThruImage (F.map X''.arrow)) ≫
        Limits.image.ι (F.map X''.arrow) := by
    rw [Category.assoc, Limits.image.fac, ← F.map_comp, Subobject.ofLE_arrow]
  let F' : MonoFactorisation (F.map X'.arrow) :=
    { I := Limits.image (F.map X''.arrow),
      m := Limits.image.ι (F.map X''.arrow),
      e := F.map (Subobject.ofLE X' X'' hle) ≫ Limits.factorThruImage (F.map X''.arrow),
      fac := hfac.symm }
  exact Subobject.mk_le_mk_of_comm (Limits.image.lift F') (Limits.image.lift_fac F')

include H in
/-- The saturation of a subobject `X' : Subobject X`, defined as the unique strict subobject
corresponding to `H.imageSubobj X'`. -/
def saturation {X : C} (X' : Subobject X) : StrictSubobject E X :=
  (H.strictSubobjectOrderIso X).symm (H.imageSubobj X')

include H in
theorem saturation_def {X : C} (X' : Subobject X) :
    H.saturation X' = (H.strictSubobjectOrderIso X).symm (H.imageSubobj X') := rfl

include H in
@[simp]
theorem mapStrictSubobject_saturation {X : C} (X' : Subobject X) :
    H.mapStrictSubobject (H.saturation X') = H.imageSubobj X' :=
  H.mapStrictSubobject_strictSubobjectOrderIso_symm X (H.imageSubobj X')

include H in
@[simp]
theorem saturation_coe_strict {X : C} (s : StrictSubobject E X) :
    H.saturation s.1 = s := by
  rw [saturation_def, imageSubobj_coe_strict, strictSubobjectOrderIso_symm_mapStrictSubobject]

include H in
/-- Every subobject is contained in its saturation. -/
theorem le_saturation {X : C} (X' : Subobject X) : X' ≤ (H.saturation X').1 := by
  let S := H.saturation X'
  have hS : H.mapStrictSubobject S = H.imageSubobj X' := H.mapStrictSubobject_saturation X'
  have : Mono (F.map S.1.arrow) := H.mono_map_strictSubobject S
  rw [mapStrictSubobject_def, imageSubobj_def] at hS
  let e : F.obj (S.1 : C) ≅ Limits.image (F.map X'.arrow) := Subobject.isoOfMkEqMk _ _ hS
  have he : e.hom ≫ Limits.image.ι (F.map X'.arrow) = F.map S.1.arrow :=
    Subobject.ofMkLEMk_comp hS.le
  have hinv : Limits.image.ι (F.map X'.arrow) = e.inv ≫ F.map S.1.arrow :=
    ((Iso.inv_comp_eq e).mpr he.symm).symm
  have hzF : F.map (X'.arrow ≫ S.quotπ) = 0 := by
    rw [F.map_comp, ← Limits.image.fac (F.map X'.arrow), hinv,
      Category.assoc, Category.assoc, ← F.map_comp, S.arrow_comp_quotπ, F.map_zero,
      comp_zero, comp_zero]
  have hz : X'.arrow ≫ S.quotπ = 0 := F.map_injective (by simpa using hzF)
  have hpair := E.isKernelCokernelPair _ S.conflation
  exact Subobject.le_of_comm (hpair.lift X'.arrow hz) (hpair.lift_f X'.arrow hz)

include H in
/-- Comparison of saturations is equivalent to comparison of image subobjects under `F`. -/
theorem saturation_le_saturation_iff {X : C} (X' X'' : Subobject X) :
    H.saturation X' ≤ H.saturation X'' ↔ H.imageSubobj X' ≤ H.imageSubobj X'' := by
  rw [← (H.strictSubobjectOrderIso X).le_iff_le, strictSubobjectOrderIso_apply,
    strictSubobjectOrderIso_apply, mapStrictSubobject_saturation, mapStrictSubobject_saturation]

include H in
/-- Equality of saturations is equivalent to equality of image subobjects under `F`. -/
theorem saturation_eq_saturation_iff {X : C} (X' X'' : Subobject X) :
    H.saturation X' = H.saturation X'' ↔ H.imageSubobj X' = H.imageSubobj X'' := by
  simp only [le_antisymm_iff, H.saturation_le_saturation_iff]

include H in
/-- Saturation is idempotent. -/
theorem saturation_idem {X : C} (X' : Subobject X) :
    H.saturation (H.saturation X').1 = H.saturation X' :=
  H.saturation_coe_strict (H.saturation X')

include H in
/-- Within the equivalence class `{Y | H.imageSubobj Y = H.imageSubobj X'}`, the saturation
`(H.saturation X').1` is the greatest element. -/
theorem isGreatest_saturation_fiber {X : C} (X' : Subobject X) :
    IsGreatest {Y : Subobject X | H.imageSubobj Y = H.imageSubobj X'} (H.saturation X').1 := by
  refine ⟨?_, fun Y hY ↦ ?_⟩
  · change H.imageSubobj (H.saturation X').1 = H.imageSubobj X'
    rw [imageSubobj_coe_strict, mapStrictSubobject_saturation]
  · calc
      Y ≤ (H.saturation Y).1 := H.le_saturation Y
      _ = (H.saturation X').1 := by rw [(H.saturation_eq_saturation_iff Y X').mpr hY]

include H in
/-- The saturation is the unique strict subobject in the equivalence class of `X'`. -/
theorem unique_strict_in_fiber {X : C} (X' : Subobject X) (S : StrictSubobject E X)
    (hS : H.imageSubobj S.1 = H.imageSubobj X') : S = H.saturation X' := by
  rw [← H.saturation_coe_strict S, (H.saturation_eq_saturation_iff S.1 X').mpr hS]

include H in
/-- The saturation `H.saturation X'` is the least strict subobject of `X` containing `X'`. -/
theorem isLeast_saturation_strict_above {X : C} (X' : Subobject X) :
    IsLeast {S : StrictSubobject E X | X' ≤ S.1} (H.saturation X') := by
  refine ⟨H.le_saturation X', fun S hS ↦ ?_⟩
  rw [← H.saturation_coe_strict S, H.saturation_le_saturation_iff]
  exact H.imageSubobj_monotone hS

include H in
/-- `F` sends the inclusion `X' ⊆ H.saturation X'` to an isomorphism in `D`. -/
theorem isIso_map_ofLE_saturation {X : C} (X' : Subobject X) :
    IsIso (F.map (Subobject.ofLE X' (H.saturation X').1 (H.le_saturation X'))) := by
  let i := Subobject.ofLE X' (H.saturation X').1 (H.le_saturation X')
  have hi : i ≫ (H.saturation X').1.arrow = X'.arrow := Subobject.ofLE_arrow _
  have hS : H.mapStrictSubobject (H.saturation X') = H.imageSubobj X' :=
    H.mapStrictSubobject_saturation X'
  have : Mono (F.map (H.saturation X').1.arrow) := H.mono_map_strictSubobject (H.saturation X')
  rw [mapStrictSubobject_def, imageSubobj_def] at hS
  let e : F.obj ((H.saturation X').1 : C) ≅ Limits.image (F.map X'.arrow) :=
    Subobject.isoOfMkEqMk _ _ hS
  have he : e.hom ≫ Limits.image.ι (F.map X'.arrow) = F.map (H.saturation X').1.arrow :=
    Subobject.ofMkLEMk_comp hS.le
  have hfac : F.map i ≫ e.hom = Limits.factorThruImage (F.map X'.arrow) := by
    apply (cancel_mono (Limits.image.ι (F.map X'.arrow))).mp
    rw [Category.assoc, he, ← F.map_comp, hi, Limits.image.fac]
  have heq : F.map i = Limits.factorThruImage (F.map X'.arrow) ≫ e.inv :=
    (Iso.eq_comp_inv e).mpr hfac
  have : Epi (F.map i) := by rw [heq]; infer_instance
  have : Mono (F.map i) := H.mono_map_of_mono i
  exact isIso_of_mono_of_epi (F.map i)

include H in
/-- Uniqueness characterization of saturation: if `S` is a strict subobject containing `X'` such
that `F` sends `X' ⊆ S` to an isomorphism, then `S = H.saturation X'`. -/
theorem eq_saturation_of_isIso_map_ofLE {X : C} (X' : Subobject X) (S : StrictSubobject E X)
    (hle : X' ≤ S.1) (hiso : IsIso (F.map (Subobject.ofLE X' S.1 hle))) :
    S = H.saturation X' := by
  apply H.unique_strict_in_fiber X' S
  rw [H.imageSubobj_coe_strict S, mapStrictSubobject_def, imageSubobj_def]
  have : Mono (F.map S.1.arrow) := H.mono_map_strictSubobject S
  have hfac : F.map (Subobject.ofLE X' S.1 hle) ≫ F.map S.1.arrow = F.map X'.arrow := by
    rw [← F.map_comp, Subobject.ofLE_arrow]
  have : Mono (F.map X'.arrow) := by rw [← hfac]; infer_instance
  refine (Subobject.mk_eq_mk_of_comm _ _ (asIso (F.map (Subobject.ofLE X' S.1 hle))).symm
    ((IsIso.inv_comp_eq _).mpr hfac.symm)).trans
    (Subobject.mk_eq_mk_of_comm _ _ (Limits.imageMonoIsoSource (F.map X'.arrow)).symm
      ((Iso.inv_comp_eq _).mpr (Limits.imageMonoIsoSource_hom_self _).symm))

/-! ### Section 2.7: Existence of kernels and images in `C` -/

private def kernelStrictSubobj {X Y : C} (f : X ⟶ Y) : StrictSubobject E X :=
  (H.strictSubobjectOrderIso X).symm (Subobject.mk (kernel.ι (F.map f)))

private lemma kernelStrictSubobj_comp_zero {X Y : C} (f : X ⟶ Y) :
    (kernelStrictSubobj H f).1.arrow ≫ f = 0 := by
  let kF := kernel.ι (F.map f)
  let K := kernelStrictSubobj H f
  have hK : H.mapStrictSubobject K = Subobject.mk kF :=
    H.mapStrictSubobject_strictSubobjectOrderIso_symm X (Subobject.mk kF)
  have : Mono (F.map K.1.arrow) := H.mono_map_strictSubobject K
  rw [mapStrictSubobject_def] at hK
  let eK : F.obj (K.1 : C) ≅ kernel (F.map f) := Subobject.isoOfMkEqMk _ _ hK
  have heK : eK.hom ≫ kF = F.map K.1.arrow := Subobject.ofMkLEMk_comp hK.le
  have hzF : F.map (K.1.arrow ≫ f) = 0 := by
    rw [F.map_comp, ← heK, Category.assoc]
    simp [kF]
  exact F.map_injective (by simpa using hzF)

private def isLimitKernelStrictSubobj {X Y : C} (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι (kernelStrictSubobj H f).1.arrow
      (kernelStrictSubobj_comp_zero H f)) := by
  let kF := kernel.ι (F.map f)
  let K := kernelStrictSubobj H f
  have hK : H.mapStrictSubobject K = Subobject.mk kF :=
    H.mapStrictSubobject_strictSubobjectOrderIso_symm X (Subobject.mk kF)
  have : Mono (F.map K.1.arrow) := H.mono_map_strictSubobject K
  rw [mapStrictSubobject_def] at hK
  let eK : F.obj (K.1 : C) ≅ kernel (F.map f) := Subobject.isoOfMkEqMk _ _ hK
  have heK : eK.hom ≫ kF = F.map K.1.arrow := Subobject.ofMkLEMk_comp hK.le
  have hpair := E.isKernelCokernelPair _ K.conflation
  refine KernelFork.IsLimit.ofι' K.1.arrow (kernelStrictSubobj_comp_zero H f) fun {W} w hw ↦ ?_
  have hwF : F.map w ≫ F.map f = 0 := by rw [← F.map_comp, hw, F.map_zero]
  let uF : F.obj W ⟶ F.obj (K.1 : C) := kernel.lift (F.map f) (F.map w) hwF ≫ eK.inv
  have huF : uF ≫ F.map K.1.arrow = F.map w := by
    rw [Category.assoc, ← heK]
    simp [kF]
  have hwqF : F.map (w ≫ K.quotπ) = 0 := by
    rw [F.map_comp, ← huF, Category.assoc, ← F.map_comp, K.arrow_comp_quotπ, F.map_zero,
      comp_zero]
  have hwq : w ≫ K.quotπ = 0 := F.map_injective (by simpa using hwqF)
  exact ⟨hpair.lift w hwq, hpair.lift_f w hwq⟩

include H in
/-- Every morphism `f : X ⟶ Y` in `C` has a kernel, realized by the strict subobject
corresponding to `ker F(f)`. -/
theorem hasKernel {X Y : C} (f : X ⟶ Y) : HasKernel f :=
  ⟨⟨⟨KernelFork.ofι (kernelStrictSubobj H f).1.arrow (kernelStrictSubobj_comp_zero H f),
    isLimitKernelStrictSubobj H f⟩⟩⟩

include H in
/-- The kernel inclusion `kernel.ι f : kernel f ⟶ X` is an `E`-inflation. -/
theorem isInflation_kernel_ι {X Y : C} (f : X ⟶ Y) :
    let _ := H.hasKernel f
    E.IsInflation (kernel.ι f) := by
  dsimp only
  let _ := H.hasKernel f
  let K := kernelStrictSubobj H f
  have hlim := isLimitKernelStrictSubobj H f
  let iso : kernel f ≅ (K.1 : C) := IsLimit.conePointUniqueUpToIso (kernelIsKernel f) hlim
  have hiso : iso.hom ≫ K.1.arrow = kernel.ι f :=
    IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel f) hlim WalkingParallelPair.zero
  rw [← hiso]
  exact E.inflations.comp_mem iso.hom K.1.arrow (E.inflations.of_isIso iso.hom) K.2

private theorem imageFactorisationOfKernel {X Y : C} (f : X ⟶ Y) :
    let _ := H.hasKernel f
    ∃ (I₀ : C) (p₀ : X ⟶ I₀) (m₀ : I₀ ⟶ Y) (hz₀ : kernel.ι f ≫ p₀ = 0),
      E.Conflation (ShortComplex.mk (kernel.ι f) p₀ hz₀) ∧ Mono m₀ ∧ p₀ ≫ m₀ = f := by
  let _ := H.hasKernel f
  let k := kernel.ι f
  obtain ⟨I₀, p₀, hz₀, hconf₀⟩ :=
    (ConflationClass.isInflation_iff E.toConflationClass _).mp (H.isInflation_kernel_ι f)
  have hpair₀ := E.isKernelCokernelPair _ hconf₀
  let m₀ : I₀ ⟶ Y := hpair₀.desc f (kernel.condition f)
  have hm₀ : p₀ ≫ m₀ = f := hpair₀.g_desc f (kernel.condition f)
  have hscF := (ExactStructure.abelian_conflation _).mp (H.exact_F.map_conflation hconf₀)
  have hpairF := IsKernelCokernelPair.of_shortExact hscF
  have : Epi (F.map p₀) := hpairF.epi_g
  let K := kernelStrictSubobj H f
  have hlim := isLimitKernelStrictSubobj H f
  let isoK : kernel f ≅ (K.1 : C) := IsLimit.conePointUniqueUpToIso (kernelIsKernel f) hlim
  have hisoK : isoK.hom ≫ K.1.arrow = k :=
    IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel f) hlim WalkingParallelPair.zero
  have hK : H.mapStrictSubobject K = Subobject.mk (kernel.ι (F.map f)) :=
    H.mapStrictSubobject_strictSubobjectOrderIso_symm X (Subobject.mk (kernel.ι (F.map f)))
  have : Mono (F.map K.1.arrow) := H.mono_map_strictSubobject K
  rw [mapStrictSubobject_def] at hK
  let eK : F.obj (K.1 : C) ≅ kernel (F.map f) := Subobject.isoOfMkEqMk _ _ hK
  have heK : eK.hom ≫ kernel.ι (F.map f) = F.map K.1.arrow := Subobject.ofMkLEMk_comp hK.le
  let eKer : F.obj (kernel f) ≅ kernel (F.map f) := F.mapIso isoK ≪≫ eK
  have heKer : eKer.hom ≫ kernel.ι (F.map f) = F.map k := by
    simp [eKer, heK, ← F.map_comp, hisoK]
  have hzF : F.map k ≫ F.map p₀ = 0 := by rw [← F.map_comp, hz₀, F.map_zero]
  have hzF' : kernel.ι (F.map f) ≫ F.map p₀ = 0 := by
    apply (cancel_epi eKer.hom).mp
    rw [← Category.assoc, heKer, hzF, comp_zero]
  let eCok_hom : F.obj I₀ ⟶ Abelian.coimage (F.map f) :=
    hpairF.desc (cokernel.π (kernel.ι (F.map f)))
      (by dsimp; rw [← heKer, Category.assoc, cokernel.condition, comp_zero])
  let eCok_inv : Abelian.coimage (F.map f) ⟶ F.obj I₀ :=
    cokernel.desc (kernel.ι (F.map f)) (F.map p₀) hzF'
  have heCok : F.map p₀ ≫ eCok_hom = cokernel.π (kernel.ι (F.map f)) :=
    hpairF.g_desc _ _
  let eCok : F.obj I₀ ≅ Abelian.coimage (F.map f) :=
    { hom := eCok_hom, inv := eCok_inv,
      hom_inv_id := (cancel_epi (F.map p₀)).mp
        (by rw [← Category.assoc, heCok, cokernel.π_desc, Category.comp_id]),
      inv_hom_id := (cancel_epi (cokernel.π (kernel.ι (F.map f)))).mp
        (by rw [← Category.assoc, cokernel.π_desc, heCok, Category.comp_id]) }
  have hm₀F : F.map m₀ =
      eCok.hom ≫ Abelian.coimageImageComparison (F.map f) ≫ Abelian.image.ι (F.map f) := by
    apply (cancel_epi (F.map p₀)).mp
    rw [← F.map_comp, hm₀, ← Category.assoc, heCok, Abelian.coimage_image_factorisation]
  have hmono_m₀F : Mono (F.map m₀) := by
    let _ : IsIso eCok.hom := Iso.isIso_hom eCok
    rw [hm₀F]
    exact mono_comp _ _
  exact ⟨I₀, p₀, m₀, hz₀, hconf₀, mono_of_mono_map F m₀ hmono_m₀F, hm₀⟩

include H in
/-- Every morphism `f : X ⟶ Y` in `C` has an image, canonically identified with `X / ker f`. -/
theorem hasImage {X Y : C} (f : X ⟶ Y) : HasImage f := by
  let _ := H.hasKernel f
  obtain ⟨I₀, p₀, m₀, hz₀, hconf₀, hm₀_mono, hm₀⟩ := imageFactorisationOfKernel H f
  have hpair₀ := E.isKernelCokernelPair _ hconf₀
  have : Epi p₀ := hpair₀.epi_g
  let F₀ : MonoFactorisation f := { I := I₀, m := m₀, m_mono := hm₀_mono, e := p₀, fac := hm₀ }
  refine HasImage.mk ⟨F₀, ⟨fun F' ↦ ?_, fun F' ↦ ?_⟩⟩
  · have hkerF' : kernel.ι f ≫ F'.e = 0 := by
      apply (cancel_mono F'.m).mp
      rw [Category.assoc, F'.fac, kernel.condition, zero_comp]
    exact hpair₀.desc F'.e hkerF'
  · apply (cancel_epi p₀).mp
    rw [← Category.assoc, hpair₀.g_desc, F'.fac, hm₀]

include H in
/-- For every morphism `f : X ⟶ Y` in `C`, the sequence `0 → kernel f → X → image f → 0` is an
`E`-conflation, identifying `X / ker f` with `image f`. -/
theorem conflation_kernel_factorThruImage {X Y : C} (f : X ⟶ Y) :
    let _ := H.hasKernel f
    let _ := H.hasImage f
    E.Conflation (ShortComplex.mk (kernel.ι f) (Limits.factorThruImage f)
      (by rw [← cancel_mono (Limits.image.ι f), Category.assoc, Limits.image.fac,
        kernel.condition, zero_comp])) := by
  let _ := H.hasKernel f
  let _ := H.hasImage f
  obtain ⟨I₀, p₀, m₀, hz₀, hconf₀, hm₀_mono, hm₀⟩ := imageFactorisationOfKernel H f
  have hpair₀ := E.isKernelCokernelPair _ hconf₀
  have : Epi p₀ := hpair₀.epi_g
  let F₀ : MonoFactorisation f := { I := I₀, m := m₀, m_mono := hm₀_mono, e := p₀, fac := hm₀ }
  have hF₀ : IsImage F₀ := ⟨fun F' ↦ hpair₀.desc F'.e ((cancel_mono F'.m).mp
    (by rw [Category.assoc, F'.fac, kernel.condition, zero_comp])),
    fun F' ↦ (cancel_epi p₀).mp (by rw [← Category.assoc, hpair₀.g_desc, F'.fac, hm₀])⟩
  let eI : I₀ ≅ Limits.image f := IsImage.isoExt hF₀ (Image.isImage f)
  have heI : p₀ ≫ eI.hom = Limits.factorThruImage f := IsImage.e_isoExt_hom hF₀ (Image.isImage f)
  exact E.conflation_of_iso (S := ShortComplex.mk (kernel.ι f) p₀ hz₀)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eI (by simp) (by simp [heI])) hconf₀

/-! ### Section 2.8–2.9: Lattice of subobjects and intersections of strict subobjects -/

section SubobjectLattice

include H in
/-- Least upper bound `X' + X''` of two subobjects `X', X'' : Subobject X`, defined as the image
of `X' ⊞ X'' ⟶ X`. -/
def supSubobj {X : C} (X' X'' : Subobject X) : Subobject X :=
  let _ := H.hasImage (biprod.desc X'.arrow X''.arrow)
  Subobject.mk (Limits.image.ι (biprod.desc X'.arrow X''.arrow))

include H in
theorem le_supSubobj_left {X : C} (X' X'' : Subobject X) : X' ≤ H.supSubobj X' X'' := by
  let _ := H.hasImage (biprod.desc X'.arrow X''.arrow)
  refine Subobject.le_mk_of_comm
    (biprod.inl ≫ Limits.factorThruImage (biprod.desc X'.arrow X''.arrow)) ?_
  rw [Category.assoc, Limits.image.fac, biprod.inl_desc]

include H in
theorem le_supSubobj_right {X : C} (X' X'' : Subobject X) : X'' ≤ H.supSubobj X' X'' := by
  let _ := H.hasImage (biprod.desc X'.arrow X''.arrow)
  refine Subobject.le_mk_of_comm
    (biprod.inr ≫ Limits.factorThruImage (biprod.desc X'.arrow X''.arrow)) ?_
  rw [Category.assoc, Limits.image.fac, biprod.inr_desc]

include H in
theorem supSubobj_le {X : C} {X' X'' Z : Subobject X} (h₁ : X' ≤ Z) (h₂ : X'' ≤ Z) :
    H.supSubobj X' X'' ≤ Z := by
  let _ := H.hasImage (biprod.desc X'.arrow X''.arrow)
  let F' : MonoFactorisation (biprod.desc X'.arrow X''.arrow) :=
    { I := (Z : C), m := Z.arrow,
      e := biprod.desc (Subobject.ofLE X' Z h₁) (Subobject.ofLE X'' Z h₂),
      fac := by apply biprod.hom_ext' <;> simp }
  exact Subobject.mk_le_of_comm (Limits.image.lift F') (Limits.image.lift_fac F')

lemma mono_kernel_biprod_fst {X : C} (X' X'' : Subobject X) :
    let φ := biprod.desc X'.arrow X''.arrow
    let _ := H.hasKernel φ
    Mono (kernel.ι φ ≫ biprod.fst ≫ X'.arrow) := by
  let φ := biprod.desc X'.arrow X''.arrow
  let _ := H.hasKernel φ
  refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
  suffices h0 : (g₁ - g₂) ≫ kernel.ι φ = 0 by
    have hsub : g₁ - g₂ = 0 := (cancel_mono (kernel.ι φ)).mp (by simpa using h0)
    exact sub_eq_zero.mp hsub
  have h1 : ((g₁ - g₂) ≫ kernel.ι φ) ≫ biprod.fst = 0 := by
    apply (cancel_mono X'.arrow).mp
    rw [Category.assoc, Category.assoc, Preadditive.sub_comp, hg, sub_self, zero_comp]
  have hsum : kernel.ι φ ≫ biprod.fst ≫ X'.arrow + kernel.ι φ ≫ biprod.snd ≫ X''.arrow = 0 := by
    have : kernel.ι φ ≫ (biprod.fst ≫ X'.arrow + biprod.snd ≫ X''.arrow) = 0 := by
      simpa [φ, biprod.desc_eq] using kernel.condition φ
    rwa [Preadditive.comp_add] at this
  have h2 : ((g₁ - g₂) ≫ kernel.ι φ) ≫ biprod.snd = 0 := by
    apply (cancel_mono X''.arrow).mp
    have heq : kernel.ι φ ≫ biprod.snd ≫ X''.arrow = -(kernel.ι φ ≫ biprod.fst ≫ X'.arrow) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [Category.assoc, Category.assoc, heq, Preadditive.comp_neg, ← Category.assoc,
      ← Category.assoc, h1, zero_comp, neg_zero, zero_comp]
  exact biprod.hom_ext _ _ (by simpa using h1) (by simpa using h2)

include H in
/-- Greatest lower bound `X' ∩ X''` of two subobjects `X', X'' : Subobject X`, defined via the
kernel of `X' ⊞ X'' ⟶ X`. -/
def infSubobj {X : C} (X' X'' : Subobject X) : Subobject X :=
  let φ := biprod.desc X'.arrow X''.arrow
  let _ := H.hasKernel φ
  @Subobject.mk _ _ _ _ (kernel.ι φ ≫ biprod.fst ≫ X'.arrow) (H.mono_kernel_biprod_fst X' X'')

include H in
theorem infSubobj_le_left {X : C} (X' X'' : Subobject X) : H.infSubobj X' X'' ≤ X' := by
  let φ := biprod.desc X'.arrow X''.arrow
  let _ := H.hasKernel φ
  let _ : Mono (kernel.ι φ ≫ biprod.fst ≫ X'.arrow) := H.mono_kernel_biprod_fst X' X''
  exact Subobject.mk_le_of_comm (kernel.ι φ ≫ biprod.fst) (Category.assoc _ _ _)

include H in
theorem infSubobj_le_right {X : C} (X' X'' : Subobject X) : H.infSubobj X' X'' ≤ X'' := by
  let φ := biprod.desc X'.arrow X''.arrow
  let _ := H.hasKernel φ
  let _ : Mono (kernel.ι φ ≫ biprod.fst ≫ X'.arrow) := H.mono_kernel_biprod_fst X' X''
  have hsum : kernel.ι φ ≫ biprod.fst ≫ X'.arrow + kernel.ι φ ≫ biprod.snd ≫ X''.arrow = 0 := by
    have : kernel.ι φ ≫ (biprod.fst ≫ X'.arrow + biprod.snd ≫ X''.arrow) = 0 := by
      simpa [φ, biprod.desc_eq] using kernel.condition φ
    rwa [Preadditive.comp_add] at this
  refine Subobject.mk_le_of_comm (-(kernel.ι φ ≫ biprod.snd)) ?_
  rw [Preadditive.neg_comp, Category.assoc, eq_neg_of_add_eq_zero_right hsum, neg_neg]

include H in
theorem le_infSubobj {X : C} {Y X' X'' : Subobject X} (h₁ : Y ≤ X') (h₂ : Y ≤ X'') :
    Y ≤ H.infSubobj X' X'' := by
  let φ := biprod.desc X'.arrow X''.arrow
  let _ := H.hasKernel φ
  let _ : Mono (kernel.ι φ ≫ biprod.fst ≫ X'.arrow) := H.mono_kernel_biprod_fst X' X''
  let u := biprod.lift (Subobject.ofLE Y X' h₁) (-Subobject.ofLE Y X'' h₂)
  have hu : u ≫ φ = 0 := by
    simp [u, φ, biprod.lift_desc]
  refine Subobject.le_mk_of_comm (kernel.lift φ u hu) ?_
  rw [kernel.lift_ι_assoc]
  simp [u]

include H in
/-- Lattice structure on `Subobject X` induced by `supSubobj` and `infSubobj`. -/
@[instance_reducible]
def latticeSubobject (X : C) : Lattice (Subobject X) where
  sup := H.supSubobj
  le_sup_left := H.le_supSubobj_left
  le_sup_right := H.le_supSubobj_right
  sup_le _ _ _ := H.supSubobj_le
  inf := H.infSubobj
  inf_le_left := H.infSubobj_le_left
  inf_le_right := H.infSubobj_le_right
  le_inf _ _ _ := H.le_infSubobj

include H in
/-- Canonical short strict exact sequence `0 → X' ⊓ X'' → X' ⊞ X'' → X' ⊔ X'' → 0` for any two
subobjects `X', X'' : Subobject X`. -/
theorem conflation_inf_biprod_sup {X : C} (X' X'' : Subobject X) :
    let iInf : ((H.infSubobj X' X'') : C) ⟶ (X' : C) ⊞ (X'' : C) :=
      biprod.lift (Subobject.ofLE (H.infSubobj X' X'') X' (H.infSubobj_le_left X' X''))
        (-Subobject.ofLE (H.infSubobj X' X'') X'' (H.infSubobj_le_right X' X''))
    let pSup : (X' : C) ⊞ (X'' : C) ⟶ ((H.supSubobj X' X'') : C) :=
      biprod.desc (Subobject.ofLE X' (H.supSubobj X' X'') (H.le_supSubobj_left X' X''))
        (Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X''))
    E.Conflation (ShortComplex.mk iInf pSup (by
      apply (cancel_mono (H.supSubobj X' X'').arrow).mp
      rw [zero_comp, Category.assoc]
      have hp : pSup ≫ (H.supSubobj X' X'').arrow = biprod.desc X'.arrow X''.arrow := by
        apply biprod.hom_ext' <;> simp [pSup]
      rw [hp, biprod.lift_desc]
      simp)) := by
  let φ := biprod.desc X'.arrow X''.arrow
  let _ := H.hasKernel φ
  let _ := H.hasImage φ
  have hconf := H.conflation_kernel_factorThruImage φ
  let eSup : Limits.image φ ≅ ((H.supSubobj X' X'') : C) :=
    (Subobject.underlyingIso (Limits.image.ι φ)).symm
  have heSup : eSup.hom ≫ (H.supSubobj X' X'').arrow = Limits.image.ι φ :=
    Subobject.underlyingIso_arrow (Limits.image.ι φ)
  have hpSup : Limits.factorThruImage φ ≫ eSup.hom =
      biprod.desc (Subobject.ofLE X' (H.supSubobj X' X'') (H.le_supSubobj_left X' X''))
        (Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'')) := by
    apply (cancel_mono (H.supSubobj X' X'').arrow).mp
    rw [Category.assoc, heSup, Limits.image.fac]
    apply biprod.hom_ext' <;> simp [φ]
  let _ : Mono (kernel.ι φ ≫ biprod.fst ≫ X'.arrow) := H.mono_kernel_biprod_fst X' X''
  let eInf : ((H.infSubobj X' X'') : C) ≅ kernel φ :=
    Subobject.underlyingIso (kernel.ι φ ≫ biprod.fst ≫ X'.arrow)
  have heInf : eInf.hom ≫ kernel.ι φ ≫ biprod.fst ≫ X'.arrow = (H.infSubobj X' X'').arrow :=
    ((Iso.inv_comp_eq eInf).mp (Subobject.underlyingIso_arrow _)).symm
  have hiInf : eInf.hom ≫ kernel.ι φ =
      biprod.lift (Subobject.ofLE (H.infSubobj X' X'') X' (H.infSubobj_le_left X' X''))
        (-Subobject.ofLE (H.infSubobj X' X'') X'' (H.infSubobj_le_right X' X'')) := by
    apply biprod.hom_ext
    · apply (cancel_mono X'.arrow).mp
      simp [heInf]
    · apply (cancel_mono X''.arrow).mp
      have hsum : kernel.ι φ ≫ biprod.fst ≫ X'.arrow + kernel.ι φ ≫ biprod.snd ≫ X''.arrow = 0 := by
        have : kernel.ι φ ≫ (biprod.fst ≫ X'.arrow + biprod.snd ≫ X''.arrow) = 0 := by
          simpa [φ, biprod.desc_eq] using kernel.condition φ
        rwa [Preadditive.comp_add] at this
      have heq : kernel.ι φ ≫ biprod.snd ≫ X''.arrow = -(kernel.ι φ ≫ biprod.fst ≫ X'.arrow) :=
        eq_neg_of_add_eq_zero_right hsum
      rw [Category.assoc, Category.assoc, heq, Preadditive.comp_neg,
        heInf, biprod.lift_snd, Preadditive.neg_comp, Subobject.ofLE_arrow]
  let eInf_inv : kernel φ ≅ ((H.infSubobj X' X'') : C) := eInf.symm
  let eSup_inv : Limits.image φ ≅ ((H.supSubobj X' X'') : C) := eSup
  let S_ker := ShortComplex.mk (kernel.ι φ) (Limits.factorThruImage φ)
    (by rw [← cancel_mono (Limits.image.ι φ), Category.assoc, Limits.image.fac,
      kernel.condition, zero_comp])
  let S_lat := ShortComplex.mk
    (biprod.lift (Subobject.ofLE (H.infSubobj X' X'') X' (H.infSubobj_le_left X' X''))
      (-Subobject.ofLE (H.infSubobj X' X'') X'' (H.infSubobj_le_right X' X'')))
    (biprod.desc (Subobject.ofLE X' (H.supSubobj X' X'') (H.le_supSubobj_left X' X''))
      (Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'')))
    (by
      apply (cancel_mono (H.supSubobj X' X'').arrow).mp
      rw [zero_comp, Category.assoc]
      have hp : biprod.desc (Subobject.ofLE X' (H.supSubobj X' X'') (H.le_supSubobj_left X' X''))
          (Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'')) ≫
          (H.supSubobj X' X'').arrow = biprod.desc X'.arrow X''.arrow := by
        apply biprod.hom_ext' <;> simp
      rw [hp, biprod.lift_desc]
      simp)
  exact E.conflation_of_iso (T := S_lat)
    (ShortComplex.isoMk (S₁ := S_ker) (S₂ := S_lat) eInf_inv (Iso.refl _) eSup_inv
      (by
        dsimp [S_ker, S_lat, eInf_inv]
        rw [Category.comp_id]
        exact (Iso.inv_comp_eq eInf).mpr hiInf.symm)
      (by
        dsimp [S_ker, S_lat, eSup_inv]
        rw [Category.id_comp]
        exact hpSup.symm))
    hconf

include H in
/-- The intersection `X' ⊓ X''` of two strict subobjects `X', X''` of `X` is again a strict
subobject of `X`. -/
theorem isStrictSubobject_inf {X : C} {X' X'' : Subobject X}
    (hX' : IsStrictSubobject E X') (hX'' : IsStrictSubobject E X'') :
    IsStrictSubobject E (H.infSubobj X' X'') := by
  let s' : StrictSubobject E X := ⟨X', hX'⟩
  let s'' : StrictSubobject E X := ⟨X'', hX''⟩
  let S : StrictSubobject E X :=
    (H.strictSubobjectOrderIso X).symm (H.mapStrictSubobject s' ⊓ H.mapStrictSubobject s'')
  have hS : H.mapStrictSubobject S = H.mapStrictSubobject s' ⊓ H.mapStrictSubobject s'' :=
    H.mapStrictSubobject_strictSubobjectOrderIso_symm X _
  have hS_le' : S ≤ s' := by
    rw [← (H.strictSubobjectOrderIso X).le_iff_le, strictSubobjectOrderIso_apply,
      strictSubobjectOrderIso_apply, hS]
    exact inf_le_left
  have hS_le'' : S ≤ s'' := by
    rw [← (H.strictSubobjectOrderIso X).le_iff_le, strictSubobjectOrderIso_apply,
      strictSubobjectOrderIso_apply, hS]
    exact inf_le_right
  have h1 : S.1 ≤ H.infSubobj X' X'' := H.le_infSubobj hS_le' hS_le''
  have h2 : H.infSubobj X' X'' ≤ S.1 := by
    have himg : H.imageSubobj (H.infSubobj X' X'') ≤ H.mapStrictSubobject S := by
      rw [hS]
      refine le_inf ?_ ?_
      · rw [← H.imageSubobj_coe_strict s']
        exact H.imageSubobj_monotone (H.infSubobj_le_left X' X'')
      · rw [← H.imageSubobj_coe_strict s'']
        exact H.imageSubobj_monotone (H.infSubobj_le_right X' X'')
    have hsat : H.saturation (H.infSubobj X' X'') ≤ S := by
      rw [← H.saturation_coe_strict S, H.saturation_le_saturation_iff,
        H.imageSubobj_coe_strict S]
      exact himg
    exact (H.le_saturation (H.infSubobj X' X'')).trans hsat
  have heq : H.infSubobj X' X'' = S.1 := le_antisymm h2 h1
  rw [heq]
  exact S.2

end SubobjectLattice

/-! ### Section 2.10: Second isomorphism theorem -/

include H in
/-- If `A ≤ B` in `Subobject X` and `A` is strict in `X`, then the inclusion `A ⟶ B` is an
`E`-inflation. -/
theorem isInflation_ofLE_of_isStrictSubobject {X : C} {A B : Subobject X} (hle : A ≤ B)
    (hA : IsStrictSubobject E A) : E.IsInflation (Subobject.ofLE A B hle) := by
  let i := Subobject.ofLE A B hle
  obtain ⟨Z, p, hz, hconf⟩ := (ConflationClass.isInflation_iff E.toConflationClass _).mp hA
  have hpair := E.isKernelCokernelPair _ hconf
  let _ := H.hasKernel (B.arrow ≫ p)
  let _ := H.hasImage (B.arrow ≫ p)
  have hconfK := H.conflation_kernel_factorThruImage (B.arrow ≫ p)
  dsimp only at hconfK
  have hiz : i ≫ (B.arrow ≫ p) = 0 := by
    rw [← Category.assoc, Subobject.ofLE_arrow, hz]
  let u : (A : C) ⟶ kernel (B.arrow ≫ p) := kernel.lift (B.arrow ≫ p) i hiz
  have hu : u ≫ kernel.ι (B.arrow ≫ p) = i := kernel.lift_ι _ _ _
  have hkz : (kernel.ι (B.arrow ≫ p) ≫ B.arrow) ≫ p = 0 := by
    rw [Category.assoc, kernel.condition]
  let v : kernel (B.arrow ≫ p) ⟶ (A : C) := hpair.lift (kernel.ι (B.arrow ≫ p) ≫ B.arrow) hkz
  have hv : v ≫ i = kernel.ι (B.arrow ≫ p) := by
    apply (cancel_mono B.arrow).mp
    rw [Category.assoc, Subobject.ofLE_arrow, hpair.lift_f]
  let iso : (A : C) ≅ kernel (B.arrow ≫ p) :=
    { hom := u, inv := v,
      hom_inv_id := (cancel_mono i).mp (by rw [Category.assoc, hv, hu, Category.id_comp]),
      inv_hom_id := (cancel_mono (kernel.ι (B.arrow ≫ p))).mp
        (by rw [Category.assoc, hu, hv, Category.id_comp]) }
  let S₁ := ShortComplex.mk (kernel.ι (B.arrow ≫ p)) (Limits.factorThruImage (B.arrow ≫ p))
    (by
      apply (cancel_mono (Limits.image.ι (B.arrow ≫ p))).mp
      rw [Category.assoc, Limits.image.fac, zero_comp]
      exact kernel.condition _)
  let S₂ := ShortComplex.mk i (Limits.factorThruImage (B.arrow ≫ p))
    (by
      apply (cancel_mono (Limits.image.ι (B.arrow ≫ p))).mp
      rw [Category.assoc, Limits.image.fac, zero_comp]
      exact hiz)
  have hconf' := E.conflation_of_iso (T := S₂)
    (ShortComplex.isoMk (S₁ := S₁) (S₂ := S₂) iso.symm (Iso.refl _) (Iso.refl _)
      (by dsimp [S₁, S₂]; rw [Category.comp_id]; exact hv)
      (by dsimp [S₁, S₂]; rw [Category.id_comp, Category.comp_id])) hconfK
  exact E.isInflation_f hconf'

include H in
/-- Canonical morphism `X' / (X' ⊓ X'') ⟶ (X' ⊔ X'') / X''` induced by `X' ≤ X' ⊔ X''`. -/
def secondIsoMap {X : C} (X' X'' : Subobject X) {Q₁ Q₂ : C}
    {p₁ : (X' : C) ⟶ Q₁}
    {hz₁ : Subobject.ofLE (H.infSubobj X' X'') X' (H.infSubobj_le_left X' X'') ≫ p₁ = 0}
    (hc₁ : E.Conflation (ShortComplex.mk
      (Subobject.ofLE (H.infSubobj X' X'') X' (H.infSubobj_le_left X' X'')) p₁ hz₁))
    {p₂ : ((H.supSubobj X' X'') : C) ⟶ Q₂}
    {hz₂ : Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'') ≫ p₂ = 0}
    (_hc₂ : E.Conflation (ShortComplex.mk
      (Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'')) p₂ hz₂)) :
    Q₁ ⟶ Q₂ :=
  let hpair₁ := E.isKernelCokernelPair _ hc₁
  hpair₁.desc (Subobject.ofLE X' (H.supSubobj X' X'') (H.le_supSubobj_left X' X'') ≫ p₂) (by
    rw [← Category.assoc]
    have heq : Subobject.ofLE (H.infSubobj X' X'') X' (H.infSubobj_le_left X' X'') ≫
        Subobject.ofLE X' (H.supSubobj X' X'') (H.le_supSubobj_left X' X'') =
        Subobject.ofLE (H.infSubobj X' X'') X'' (H.infSubobj_le_right X' X'') ≫
          Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'') := by
      apply (cancel_mono (H.supSubobj X' X'').arrow).mp
      simp
    rw [heq, Category.assoc, hz₂, comp_zero])

include H in
@[reassoc (attr := simp)]
theorem comp_secondIsoMap {X : C} (X' X'' : Subobject X) {Q₁ Q₂ : C}
    {p₁ : (X' : C) ⟶ Q₁}
    {hz₁ : Subobject.ofLE (H.infSubobj X' X'') X' (H.infSubobj_le_left X' X'') ≫ p₁ = 0}
    (hc₁ : E.Conflation (ShortComplex.mk
      (Subobject.ofLE (H.infSubobj X' X'') X' (H.infSubobj_le_left X' X'')) p₁ hz₁))
    {p₂ : ((H.supSubobj X' X'') : C) ⟶ Q₂}
    {hz₂ : Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'') ≫ p₂ = 0}
    (hc₂ : E.Conflation (ShortComplex.mk
      (Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'')) p₂ hz₂)) :
    p₁ ≫ H.secondIsoMap X' X'' hc₁ hc₂ =
      Subobject.ofLE X' (H.supSubobj X' X'') (H.le_supSubobj_left X' X'') ≫ p₂ :=
  (E.isKernelCokernelPair _ hc₁).g_desc _ _

include H in
/-- Second isomorphism theorem: assuming `X' ⊓ X'' ⊆ X'` and `X'' ⊆ X' ⊔ X''` are strict, the
canonical morphism `X' / (X' ⊓ X'') ⟶ (X' ⊔ X'') / X''` is an isomorphism in `C`. -/
theorem isIso_secondIsoMap {X : C} (X' X'' : Subobject X) {Q₁ Q₂ : C}
    {p₁ : (X' : C) ⟶ Q₁}
    {hz₁ : Subobject.ofLE (H.infSubobj X' X'') X' (H.infSubobj_le_left X' X'') ≫ p₁ = 0}
    (hc₁ : E.Conflation (ShortComplex.mk
      (Subobject.ofLE (H.infSubobj X' X'') X' (H.infSubobj_le_left X' X'')) p₁ hz₁))
    {p₂ : ((H.supSubobj X' X'') : C) ⟶ Q₂}
    {hz₂ : Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'') ≫ p₂ = 0}
    (hc₂ : E.Conflation (ShortComplex.mk
      (Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'')) p₂ hz₂)) :
    IsIso (H.secondIsoMap X' X'' hc₁ hc₂) := by
  let f := H.secondIsoMap X' X'' hc₁ hc₂
  let i₁ := Subobject.ofLE (H.infSubobj X' X'') X' (H.infSubobj_le_left X' X'')
  let i₂ := Subobject.ofLE (H.infSubobj X' X'') X'' (H.infSubobj_le_right X' X'')
  let j₁ := Subobject.ofLE X' (H.supSubobj X' X'') (H.le_supSubobj_left X' X'')
  let j₂ := Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'')
  let iInf : ((H.infSubobj X' X'') : C) ⟶ (X' : C) ⊞ (X'' : C) := biprod.lift i₁ (-i₂)
  let pSup : (X' : C) ⊞ (X'' : C) ⟶ ((H.supSubobj X' X'') : C) := biprod.desc j₁ j₂
  have hconfB : E.Conflation (ShortComplex.mk iInf pSup _) := H.conflation_inf_biprod_sup X' X''
  have hsc₁ := (ExactStructure.abelian_conflation _).mp (H.exact_F.map_conflation hc₁)
  have hsc₂ := (ExactStructure.abelian_conflation _).mp (H.exact_F.map_conflation hc₂)
  have hscB := (ExactStructure.abelian_conflation _).mp (H.exact_F.map_conflation hconfB)
  have hp₁F : Epi (F.map p₁) := (IsKernelCokernelPair.of_shortExact hsc₁).epi_g
  have hp₂F : Epi (F.map p₂) := (IsKernelCokernelPair.of_shortExact hsc₂).epi_g
  have hpSupF : Epi (F.map pSup) := (IsKernelCokernelPair.of_shortExact hscB).epi_g
  have hcommF : F.map p₁ ≫ F.map f = F.map j₁ ≫ F.map p₂ := by
    rw [← F.map_comp, ← F.map_comp, H.comp_secondIsoMap X' X'' hc₁ hc₂]
  have hepiF : Epi (F.map f) := by
    let fst' : (X' : C) ⊞ (X'' : C) ⟶ (X' : C) := biprod.fst
    have hfac : F.map pSup ≫ F.map p₂ = (F.map fst' ≫ F.map p₁) ≫ F.map f := by
      have : pSup ≫ p₂ = (fst' ≫ p₁) ≫ f := by
        apply biprod.hom_ext'
        · simp [pSup, fst', H.comp_secondIsoMap X' X'' hc₁ hc₂, j₁, f]
        · simp [pSup, fst', hz₂, j₂]
      rw [← F.map_comp, this, F.map_comp, F.map_comp]
    have : Epi ((F.map fst' ≫ F.map p₁) ≫ F.map f) := by
      rw [← hfac]
      exact epi_comp _ _
    exact epi_of_epi (F.map fst' ≫ F.map p₁) (F.map f)
  have hmonoF : Mono (F.map f) := by
    refine ⟨fun {T} t₁ t₂ ht ↦ ?_⟩
    suffices h0 : (t₁ - t₂) ≫ F.map f = 0 by
      exact sub_eq_zero.mp (by
        let t := t₁ - t₂
        let P := pullback (F.map p₁) t
        let a := pullback.fst (F.map p₁) t
        let q := pullback.snd (F.map p₁) t
        have : Epi q := (ExactStructure.abelian_isDeflation_iff _).mp
          ((ExactStructure.abelian D).isStableUnderBaseChange_deflations.of_isPullback
            (IsPullback.of_hasPullback (F.map p₁) t)
            ((ExactStructure.abelian_isDeflation_iff _).mpr hp₁F))
        have h1 : (a ≫ F.map j₁) ≫ F.map p₂ = 0 := by
          rw [Category.assoc, ← hcommF, ← Category.assoc, pullback.condition, Category.assoc, h0,
            comp_zero]
        have hpair₂ := IsKernelCokernelPair.of_shortExact hsc₂
        let b : P ⟶ F.obj (X'' : C) := hpair₂.lift (a ≫ F.map j₁) h1
        have hb : b ≫ F.map j₂ = a ≫ F.map j₁ := hpair₂.lift_f _ _
        let ab : P ⟶ F.obj ((X' : C) ⊞ (X'' : C)) :=
          a ≫ F.map biprod.inl - b ≫ F.map biprod.inr
        have habF : ab ≫ F.map pSup = 0 := by
          have hinl : biprod.inl ≫ pSup = j₁ := biprod.inl_desc _ _
          have hinr : biprod.inr ≫ pSup = j₂ := biprod.inr_desc _ _
          rw [Preadditive.sub_comp, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
            hinl, hinr, hb, sub_self]
        have hpairB := IsKernelCokernelPair.of_shortExact hscB
        let c : P ⟶ F.obj ((H.infSubobj X' X'') : C) := hpairB.lift ab habF
        have hc : c ≫ F.map iInf = ab := hpairB.lift_f _ _
        have ha_eq : c ≫ F.map i₁ = a := by
          have hfst : iInf ≫ biprod.fst = i₁ := biprod.lift_fst _ _
          have hinl : (biprod.inl : (X' : C) ⟶ (X' : C) ⊞ (X'' : C)) ≫ biprod.fst = 𝟙 (X' : C) :=
            biprod.inl_fst
          have hinr : (biprod.inr : (X'' : C) ⟶ (X' : C) ⊞ (X'' : C)) ≫ biprod.fst = 0 :=
            biprod.inr_fst
          rw [← hfst, F.map_comp, ← Category.assoc, hc, Preadditive.sub_comp, Category.assoc,
            Category.assoc, ← F.map_comp, ← F.map_comp, hinl, hinr, F.map_id, F.map_zero,
            Category.comp_id, comp_zero, sub_zero]
        have hqt : q ≫ t = 0 := by
          have hpb : a ≫ F.map p₁ = q ≫ t := pullback.condition (f := F.map p₁) (g := t)
          rw [← hpb, ← ha_eq, Category.assoc, ← F.map_comp, hz₁, F.map_zero, comp_zero]
        have hqt' : q ≫ (t₁ - t₂) = 0 := hqt
        exact (cancel_epi q).mp (by rw [comp_zero]; exact hqt'))
    rw [Preadditive.sub_comp, ht, sub_self]
  have : IsIso (F.map f) := isIso_of_mono_of_epi (F.map f)
  have hmono_f : Mono f := mono_of_isIso_map F f inferInstance
  have hdef : E.IsDeflation (pSup ≫ p₂) :=
    E.isDeflation_comp pSup p₂ (E.isDeflation_g hconfB) (E.isDeflation_g hc₂)
  obtain ⟨K₀, k₀, hkz₀, hconfK₀⟩ :=
    (ConflationClass.isDeflation_iff E.toConflationClass _).mp hdef
  have hpairK₀ := E.isKernelCokernelPair _ hconfK₀
  have : Epi (pSup ≫ p₂) := hpairK₀.epi_g
  have hfac_p : pSup ≫ p₂ = (biprod.fst ≫ p₁) ≫ f := by
    apply biprod.hom_ext'
    · simp [pSup, H.comp_secondIsoMap X' X'' hc₁ hc₂, j₁, f]
    · simp [pSup, hz₂, j₂]
  have hk₀_u : k₀ ≫ (biprod.fst ≫ p₁) = 0 := by
    apply (cancel_mono f).mp
    rw [Category.assoc, ← hfac_p, hkz₀, zero_comp]
  let g : Q₂ ⟶ Q₁ := hpairK₀.desc (biprod.fst ≫ p₁) hk₀_u
  have hg : (pSup ≫ p₂) ≫ g = biprod.fst ≫ p₁ := hpairK₀.g_desc _ _
  have hgf : g ≫ f = 𝟙 Q₂ := by
    apply (cancel_epi (pSup ≫ p₂)).mp
    rw [← Category.assoc, hg, hfac_p, Category.comp_id]
  have hfg : f ≫ g = 𝟙 Q₁ := by
    apply (cancel_mono f).mp
    rw [Category.assoc, hgf, Category.comp_id, Category.id_comp]
  exact ⟨⟨g, hfg, hgf⟩⟩

include H in
/-- Canonical morphism `(X' ⊔ X'') / X'' ⟶ X / X''` induced by `X' ⊔ X'' ≤ X` when `X''` is strict
in `X`. -/
def secondIsoQuotMap {X : C} (X' X'' : Subobject X) {Q₂ Q : C}
    {p₂ : ((H.supSubobj X' X'') : C) ⟶ Q₂}
    {hz₂ : Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'') ≫ p₂ = 0}
    (hc₂ : E.Conflation (ShortComplex.mk
      (Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'')) p₂ hz₂))
    {p : X ⟶ Q} {hz : X''.arrow ≫ p = 0}
    (_hc : E.Conflation (ShortComplex.mk X''.arrow p hz)) : Q₂ ⟶ Q :=
  let hpair₂ := E.isKernelCokernelPair _ hc₂
  hpair₂.desc ((H.supSubobj X' X'').arrow ≫ p) (by
    rw [← Category.assoc, Subobject.ofLE_arrow, hz])

include H in
/-- The canonical morphism `(X' ⊔ X'') / X'' ⟶ X / X''` is a monomorphism in `C`. -/
theorem mono_secondIsoQuotMap {X : C} (X' X'' : Subobject X) {Q₂ Q : C}
    {p₂ : ((H.supSubobj X' X'') : C) ⟶ Q₂}
    {hz₂ : Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'') ≫ p₂ = 0}
    (hc₂ : E.Conflation (ShortComplex.mk
      (Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'')) p₂ hz₂))
    {p : X ⟶ Q} {hz : X''.arrow ≫ p = 0}
    (hc : E.Conflation (ShortComplex.mk X''.arrow p hz)) :
    Mono (H.secondIsoQuotMap X' X'' hc₂ hc) := by
  let ι := H.secondIsoQuotMap X' X'' hc₂ hc
  let j₂ := Subobject.ofLE X'' (H.supSubobj X' X'') (H.le_supSubobj_right X' X'')
  have hcomm : p₂ ≫ ι = (H.supSubobj X' X'').arrow ≫ p :=
    (E.isKernelCokernelPair _ hc₂).g_desc _ _
  have hsc₂ := (ExactStructure.abelian_conflation _).mp (H.exact_F.map_conflation hc₂)
  have hsc := (ExactStructure.abelian_conflation _).mp (H.exact_F.map_conflation hc)
  have hp₂F : Epi (F.map p₂) := (IsKernelCokernelPair.of_shortExact hsc₂).epi_g
  have hmono_sup : Mono (F.map (H.supSubobj X' X'').arrow) :=
    H.mono_map_of_mono (H.supSubobj X' X'').arrow
  have hmonoF : Mono (F.map ι) := by
    refine ⟨fun {T} t₁ t₂ ht ↦ ?_⟩
    suffices h0 : (t₁ - t₂) ≫ F.map ι = 0 by
      exact sub_eq_zero.mp (by
        let t := t₁ - t₂
        let P := pullback (F.map p₂) t
        let a := pullback.fst (F.map p₂) t
        let q := pullback.snd (F.map p₂) t
        have : Epi q := (ExactStructure.abelian_isDeflation_iff _).mp
          ((ExactStructure.abelian D).isStableUnderBaseChange_deflations.of_isPullback
            (IsPullback.of_hasPullback (F.map p₂) t)
            ((ExactStructure.abelian_isDeflation_iff _).mpr hp₂F))
        have h1 : (a ≫ F.map (H.supSubobj X' X'').arrow) ≫ F.map p = 0 := by
          have hcommF : F.map p₂ ≫ F.map ι = F.map (H.supSubobj X' X'').arrow ≫ F.map p := by
            rw [← F.map_comp, ← F.map_comp, hcomm]
          rw [Category.assoc, ← hcommF, ← Category.assoc, pullback.condition, Category.assoc, h0,
            comp_zero]
        have hpair := IsKernelCokernelPair.of_shortExact hsc
        let b : P ⟶ F.obj (X'' : C) := hpair.lift (a ≫ F.map (H.supSubobj X' X'').arrow) h1
        have hb : b ≫ F.map X''.arrow = a ≫ F.map (H.supSubobj X' X'').arrow := hpair.lift_f _ _
        have hbj₂ : b ≫ F.map j₂ = a := by
          apply (cancel_mono (F.map (H.supSubobj X' X'').arrow)).mp
          rw [Category.assoc, ← F.map_comp, Subobject.ofLE_arrow, hb]
        have hqt : q ≫ t = 0 := by
          have hpb : a ≫ F.map p₂ = q ≫ t := pullback.condition (f := F.map p₂) (g := t)
          rw [← hpb, ← hbj₂, Category.assoc, ← F.map_comp, hz₂, F.map_zero, comp_zero]
        have hqt' : q ≫ (t₁ - t₂) = 0 := hqt
        exact (cancel_epi q).mp (by rw [comp_zero]; exact hqt'))
    rw [Preadditive.sub_comp, ht, sub_self]
  exact mono_of_mono_map F ι hmonoF

/-! ### Section 3.1–3.2: Properties of `rk` -/

include H in
/-- For any subobject `A : Subobject Y` in `D`, `H.rk (A : D) ≤ H.rk Y`. -/
theorem rk_subobject_le {Y : D} (A : Subobject Y) : H.rk (A : D) ≤ H.rk Y := by
  have hsc := (ExactStructure.abelian_conflation _).mp
    (ExactStructure.abelian_conflation_of_mono A.arrow)
  have hadd := H.rk_add_of_shortExact hsc
  dsimp at hadd
  omega

include H in
/-- For `A ≤ B` in `Subobject Y`,
`H.rk (B : D) = H.rk (A : D) + H.rk (cokernel (Subobject.ofLE A B h))`. -/
theorem rk_subobject_add_cokernel {Y : D} {A B : Subobject Y} (hle : A ≤ B) :
    H.rk (B : D) = H.rk (A : D) + H.rk (cokernel (Subobject.ofLE A B hle)) := by
  have hsc := (ExactStructure.abelian_conflation _).mp
    (ExactStructure.abelian_conflation_of_mono (Subobject.ofLE A B hle))
  exact H.rk_add_of_shortExact hsc

include H in
/-- For `A ≤ B` in `Subobject Y`, `H.rk (A : D) = H.rk (B : D)` if and only if `A = B`. -/
theorem rk_subobject_eq_iff_eq {Y : D} {A B : Subobject Y} (hle : A ≤ B) :
    H.rk (A : D) = H.rk (B : D) ↔ A = B := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hadd := H.rk_subobject_add_cokernel hle
  have h0 : H.rk (cokernel (Subobject.ofLE A B hle)) = 0 := by omega
  have hzero : IsZero (cokernel (Subobject.ofLE A B hle)) := (H.rk_eq_zero_iff _).mp h0
  have hepi : Epi (Subobject.ofLE A B hle) :=
    Preadditive.epi_of_cokernel_zero (hzero.eq_of_tgt _ _)
  have : IsIso (Subobject.ofLE A B hle) := isIso_of_mono_of_epi (Subobject.ofLE A B hle)
  exact Subobject.eq_of_comm (asIso (Subobject.ofLE A B hle)) (Subobject.ofLE_arrow hle)

include H in
/-- `A ↦ H.rk (A : D)` is strictly monotone on `Subobject Y`. -/
theorem strictMono_rk_subobject (Y : D) : StrictMono (fun A : Subobject Y ↦ H.rk (A : D)) := by
  intro A B hlt
  have hadd := H.rk_subobject_add_cokernel hlt.le
  have hne : H.rk (cokernel (Subobject.ofLE A B hlt.le)) ≠ 0 := by
    intro h0
    exact hlt.ne ((H.rk_subobject_eq_iff_eq hlt.le).mp (by omega))
  dsimp only
  omega

include H in
/-- Any strictly increasing chain `c : Fin (n + 1) → Subobject Y` has length `n ≤ H.rk Y`. -/
theorem strictMono_chain_length_le_rk {Y : D} {n : ℕ} (c : Fin (n + 1) → Subobject Y)
    (hc : StrictMono c) : n ≤ H.rk Y := by
  have hstep : ∀ k : Fin (n + 1), k.1 ≤ H.rk (c k : D) := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
      have hlt : H.rk (c ⟨k, hk'⟩ : D) < H.rk (c ⟨k + 1, hk⟩ : D) :=
        H.strictMono_rk_subobject Y (hc (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
      have ih' := ih hk'
      dsimp only at hlt ih' ⊢
      omega
  exact (hstep (Fin.last n)).trans (H.rk_subobject_le (c (Fin.last n)))

include H in
/-- Every object `Y : D` is Artinian (`WellFoundedLT (Subobject Y)`). -/
theorem isArtinianObject (Y : D) : IsArtinianObject Y := by
  rw [isArtinianObject_iff_not_strictAnti]
  intro f hf
  have hanti : StrictAnti (fun n : ℕ ↦ H.rk (f n : D)) :=
    fun a b hab ↦ H.strictMono_rk_subobject Y (hf hab)
  have hle : ∀ k : ℕ, H.rk (f k : D) + k ≤ H.rk (f 0 : D) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      have hlt : H.rk (f (k + 1) : D) < H.rk (f k : D) := hanti (Nat.lt_succ_self k)
      omega
  have := hle (H.rk (f 0 : D) + 1)
  omega

include H in
/-- Every object `Y : D` is Noetherian (`WellFoundedGT (Subobject Y)`). -/
theorem isNoetherianObject (Y : D) : IsNoetherianObject Y := by
  rw [isNoetherianObject_iff_not_strictMono]
  intro f hf
  let c : Fin (H.rk Y + 2) → Subobject Y := fun i ↦ f i.1
  have hc : StrictMono c := fun i j hij ↦ hf (Fin.mk_lt_mk.mp hij)
  exact Nat.not_succ_le_self (H.rk Y) (H.strictMono_chain_length_le_rk c hc)

private theorem pullback_cokernel_bot {Y : D} (S : Subobject Y) :
    (Subobject.pullback (cokernel.π S.arrow)).obj ⊥ = S := by
  have hsc := (ExactStructure.abelian_conflation _).mp
    (ExactStructure.abelian_conflation_of_mono S.arrow)
  have hker : IsLimit (KernelFork.ofι S.arrow (cokernel.condition S.arrow)) :=
    (IsKernelCokernelPair.of_shortExact hsc).fIsKernel
  have hzeroQ : IsZero ((⊥ : Subobject (cokernel S.arrow)) : D) :=
    IsZero.of_iso (isZero_zero D) Subobject.botCoeIsoZero
  apply le_antisymm
  · have hpb_sq0 := Subobject.isPullback (cokernel.π S.arrow) (⊥ : Subobject (cokernel S.arrow))
    have hcomp0 :
        ((Subobject.pullback (cokernel.π S.arrow)).obj
          (⊥ : Subobject (cokernel S.arrow))).arrow ≫ cokernel.π S.arrow = 0 := by
      rw [← hpb_sq0.w,
        hzeroQ.eq_of_tgt (Subobject.pullbackπ (cokernel.π S.arrow) ⊥) 0, zero_comp]
    exact Subobject.le_of_comm
      (hker.lift (KernelFork.ofι
        ((Subobject.pullback (cokernel.π S.arrow)).obj ⊥).arrow hcomp0))
      (hker.fac _ WalkingParallelPair.zero)
  · exact Subobject.le_pullback_of_comm (cokernel.π S.arrow)
      (0 : (S : D) ⟶ ((⊥ : Subobject (cokernel S.arrow)) : D))
      (by rw [cokernel.condition S.arrow, zero_comp])

private theorem exists_pullback_eq_of_epi {Y Q : D} (π : Y ⟶ Q) [Epi π] (Z : Subobject Q) :
    (Subobject.exists π).obj ((Subobject.pullback π).obj Z) = Z := by
  apply le_antisymm (Subobject.exists_pullback_le π Z)
  have hpb_sq := Subobject.isPullback π Z
  have hepi_pb : Epi (Subobject.pullbackπ π Z) :=
    (ExactStructure.abelian_isDeflation_iff _).mp
      ((ExactStructure.abelian D).isStableUnderBaseChange_deflations.of_isPullback
        hpb_sq.flip ((ExactStructure.abelian_isDeflation_iff _).mpr inferInstance))
  let A := (Subobject.pullback π).obj Z
  have hz_cok : Z.arrow ≫ cokernel.π ((Subobject.exists π).obj A).arrow = 0 := by
    apply (cancel_epi (Subobject.pullbackπ π Z)).mp
    rw [← Category.assoc, hpb_sq.w, ← (Subobject.imageFactorisation π A).F.fac,
      Category.assoc, Subobject.imageFactorisation_F_m]
    have h0 : ((Subobject.exists π).obj A).arrow ≫
        cokernel.π ((Subobject.exists π).obj A).arrow = 0 :=
      cokernel.condition _
    erw [h0, comp_zero, comp_zero]
  have hsc_E := (ExactStructure.abelian_conflation _).mp
    (ExactStructure.abelian_conflation_of_mono ((Subobject.exists π).obj A).arrow)
  have hpair_E := IsKernelCokernelPair.of_shortExact hsc_E
  exact Subobject.le_of_comm (hpair_E.lift Z.arrow hz_cok)
    (hpair_E.lift_f Z.arrow hz_cok)

private theorem simple_cokernel_pullback_ofLE {Y Q : D} (π : Y ⟶ Q) [Epi π]
    {Z₁ Z₂ : Subobject Q} (hleQ : Z₁ ≤ Z₂)
    (hsimp : Simple (cokernel (Subobject.ofLE Z₁ Z₂ hleQ)))
    (hle : (Subobject.pullback π).obj Z₁ ≤ (Subobject.pullback π).obj Z₂) :
    Simple (cokernel (Subobject.ofLE
      ((Subobject.pullback π).obj Z₁) ((Subobject.pullback π).obj Z₂) hle)) := by
  have := hsimp
  let A := (Subobject.pullback π).obj Z₁
  let B := (Subobject.pullback π).obj Z₂
  have hle' : A ≤ B := hle
  change Simple (cokernel (Subobject.ofLE A B hle'))
  let pA := Subobject.pullbackπ π Z₁
  let pB := Subobject.pullbackπ π Z₂
  have hsqA := Subobject.isPullback π Z₁
  have hsqB := Subobject.isPullback π Z₂
  have hpB_epi : Epi pB :=
    (ExactStructure.abelian_isDeflation_iff _).mp
      ((ExactStructure.abelian D).isStableUnderBaseChange_deflations.of_isPullback
        hsqB.flip ((ExactStructure.abelian_isDeflation_iff _).mpr inferInstance))
  have hcomm_pb : Subobject.ofLE A B hle' ≫ pB =
      pA ≫ Subobject.ofLE Z₁ Z₂ hleQ := by
    apply (cancel_mono Z₂.arrow).mp
    dsimp [pA, pB]
    rw [Category.assoc, hsqB.w, ← Category.assoc, Subobject.ofLE_arrow, ← hsqA.w,
      Category.assoc, Subobject.ofLE_arrow]
  let ψ : cokernel (Subobject.ofLE A B hle') ⟶
      cokernel (Subobject.ofLE Z₁ Z₂ hleQ) :=
    cokernel.desc _ (pB ≫ cokernel.π _) (by
      rw [← Category.assoc, hcomm_pb, Category.assoc, cokernel.condition, comp_zero])
  have hψ_epi : Epi ψ := by
    have hcomp : pB ≫ cokernel.π _ = cokernel.π _ ≫ ψ := (cokernel.π_desc _ _ _).symm
    have : Epi (cokernel.π _ ≫ ψ) := by
      rw [← hcomp]
      exact epi_comp _ _
    exact epi_of_epi (cokernel.π _) ψ
  have hψ_mono : Mono ψ := by
    refine ⟨fun {T} t₁ t₂ ht ↦ ?_⟩
    suffices h0 : (t₁ - t₂) ≫ ψ = 0 by
      exact sub_eq_zero.mp (by
        let t := t₁ - t₂
        let P := pullback (cokernel.π (Subobject.ofLE A B hle')) t
        let a := pullback.fst (cokernel.π (Subobject.ofLE A B hle')) t
        let q := pullback.snd (cokernel.π (Subobject.ofLE A B hle')) t
        have : Epi q := (ExactStructure.abelian_isDeflation_iff _).mp
          ((ExactStructure.abelian D).isStableUnderBaseChange_deflations.of_isPullback
            (IsPullback.of_hasPullback _ t)
            ((ExactStructure.abelian_isDeflation_iff _).mpr inferInstance))
        have hψ_comm : pB ≫ cokernel.π (Subobject.ofLE Z₁ Z₂ hleQ) =
            cokernel.π (Subobject.ofLE A B hle') ≫ ψ :=
          (cokernel.π_desc _ _ _).symm
        have h1 : (a ≫ pB) ≫ cokernel.π (Subobject.ofLE Z₁ Z₂ hleQ) = 0 := by
          rw [Category.assoc, hψ_comm, ← Category.assoc, pullback.condition,
            Category.assoc, h0, comp_zero]
        have hscQ := (ExactStructure.abelian_conflation _).mp
          (ExactStructure.abelian_conflation_of_mono (Subobject.ofLE Z₁ Z₂ hleQ))
        have hpairQ := IsKernelCokernelPair.of_shortExact hscQ
        let uQ : P ⟶ (Z₁ : D) := hpairQ.lift (a ≫ pB) h1
        have huQ : uQ ≫ Subobject.ofLE Z₁ Z₂ hleQ = a ≫ pB :=
          hpairQ.lift_f _ _
        let uA : P ⟶ (A : D) := hsqA.lift uQ (a ≫ B.arrow) (by
          dsimp [pB, B]
          rw [← Subobject.ofLE_arrow hleQ, ← Category.assoc, huQ, Category.assoc,
            hsqB.w, Category.assoc])
        have huA : uA ≫ Subobject.ofLE A B hle' = a := by
          apply (cancel_mono B.arrow).mp
          rw [Category.assoc, Subobject.ofLE_arrow, hsqA.lift_snd]
        have hpb_cond : a ≫ cokernel.π (Subobject.ofLE A B hle') = q ≫ t :=
          pullback.condition (f := cokernel.π (Subobject.ofLE A B hle')) (g := t)
        have hqt : q ≫ t = 0 := by
          rw [← hpb_cond, ← huA, Category.assoc, cokernel.condition, comp_zero]
        exact (cancel_epi q).mp (by rw [comp_zero]; exact hqt))
    rw [Preadditive.sub_comp, ht, sub_self]
  have : IsIso ψ := isIso_of_mono_of_epi ψ
  exact Simple.of_iso (asIso ψ)

/-- A finite composition series `0 = Y_0 < Y_1 < ⋯ < Y_n = Y` of `Y : D` with simple successive
quotients `cokernel (Subobject.ofLE (Y_i) (Y_{i+1}) _)`. -/
def IsCompositionSeries {Y : D} {n : ℕ} (c : Fin (n + 1) → Subobject Y) : Prop :=
  StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last n) = ⊤ ∧
    ∀ (i : Fin n) (hle : c i.castSucc ≤ c i.succ),
      Simple (cokernel (Subobject.ofLE (c i.castSucc) (c i.succ) hle))

include H in
/-- Every object `Y : D` admits a composition series of length `n ≤ H.rk Y`. -/
theorem exists_compositionSeries (Y : D) :
    ∃ (n : ℕ) (c : Fin (n + 1) → Subobject Y),
      n ≤ H.rk Y ∧ IsCompositionSeries c := by
  have hmain : ∀ (r : ℕ) (Y : D), H.rk Y ≤ r →
      ∃ (n : ℕ) (c : Fin (n + 1) → Subobject Y),
        n ≤ H.rk Y ∧ IsCompositionSeries c := by
    intro r
    induction r with
    | zero =>
      intro Y hr
      have h0 : H.rk Y = 0 := Nat.eq_zero_of_le_zero hr
      have hzero : IsZero Y := (H.rk_eq_zero_iff Y).mp h0
      have := Subobject.subsingleton_of_isZero hzero
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      refine ⟨0, fun _ ↦ ⊥, Nat.zero_le _, ⟨Subsingleton.strictMono _, rfl,
        Subsingleton.elim _ _, fun i ↦ Fin.elim0 i⟩⟩
    | succ r ih =>
      intro Y hr
      by_cases hzero : IsZero Y
      · have := Subobject.subsingleton_of_isZero hzero
        have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
        refine ⟨0, fun _ ↦ ⊥, Nat.zero_le _, ⟨Subsingleton.strictMono _, rfl,
          Subsingleton.elim _ _, fun i ↦ Fin.elim0 i⟩⟩
      · have : IsArtinianObject Y := H.isArtinianObject Y
        obtain ⟨S, hS_simple⟩ := exists_simple_subobject hzero
        have := hS_simple
        have hS_notZero : ¬ IsZero (S : D) := Simple.not_isZero (S : D)
        have hS_rk_pos : 0 < H.rk (S : D) :=
          Nat.pos_of_ne_zero (fun h ↦ hS_notZero ((H.rk_eq_zero_iff (S : D)).mp h))
        let Q := cokernel S.arrow
        let π := cokernel.π S.arrow
        have hsc := (ExactStructure.abelian_conflation _).mp
          (ExactStructure.abelian_conflation_of_mono S.arrow)
        have hadd := H.rk_add_of_shortExact hsc
        change H.rk Y = H.rk (S : D) + H.rk Q at hadd
        have hQ_rk : H.rk Q ≤ r := by omega
        obtain ⟨m, cQ, hm_le, hcQ_mono, hcQ_zero, hcQ_last, hcQ_simple⟩ := ih Q hQ_rk
        let c : Fin (m + 2) → Subobject Y :=
          Fin.cons ⊥ (fun i ↦ (Subobject.pullback π).obj (cQ i))
        have hpb_bot : (Subobject.pullback π).obj ⊥ = S :=
          pullback_cokernel_bot S
        have hc_mono : StrictMono c := by
          intro i j hij
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact absurd hij (lt_irrefl _)
            | succ j' =>
              have hle_j : (Subobject.pullback π).obj ⊥ ≤ (Subobject.pullback π).obj (cQ j') :=
                (Subobject.pullback π).monotone bot_le
              rw [hpb_bot] at hle_j
              have hS_ne_bot : ⊥ < S := bot_lt_iff_ne_bot.mpr fun h ↦ by
                have heq0 : (S : D) = ((⊥ : Subobject Y) : D) := congrArg _ h
                exact hS_notZero (IsZero.of_iso (isZero_zero D)
                  (eqToIso heq0 ≪≫ Subobject.botCoeIsoZero))
              exact lt_of_lt_of_le hS_ne_bot hle_j
          | succ i' =>
            induction j using Fin.cases with
            | zero => exact absurd hij (Nat.not_lt_zero _)
            | succ j' =>
              have hij' : i' < j' := Nat.succ_lt_succ_iff.mp hij
              have hltQ : cQ i' < cQ j' := hcQ_mono hij'
              refine lt_of_le_of_ne ((Subobject.pullback π).monotone hltQ.le) fun heq ↦ ?_
              have hmap : (Subobject.exists π).obj ((Subobject.pullback π).obj (cQ i')) =
                  (Subobject.exists π).obj ((Subobject.pullback π).obj (cQ j')) :=
                congrArg (Subobject.exists π).obj heq
              rw [exists_pullback_eq_of_epi, exists_pullback_eq_of_epi] at hmap
              exact hltQ.ne hmap
        refine ⟨m + 1, c, by omega, ⟨hc_mono, rfl, ?_, fun i ↦ ?_⟩⟩
        · change (Subobject.pullback π).obj (cQ (Fin.last m)) = ⊤
          rw [hcQ_last, Subobject.pullback_top]
        · induction i using Fin.cases with
          | zero =>
            intro hle
            have heqS : c (Fin.succ 0) = S := by
              change (Subobject.pullback π).obj (cQ 0) = S
              rw [hcQ_zero, hpb_bot]
            have hbot0 : (c (Fin.castSucc 0)).arrow = 0 := Subobject.bot_arrow
            have h_zero : Subobject.ofLE (c (Fin.castSucc 0)) (c (Fin.succ 0)) hle = 0 := by
              apply (cancel_mono (c (Fin.succ 0)).arrow).mp
              rw [Subobject.ofLE_arrow, zero_comp, hbot0]
            have hcok_colim :
                IsColimit (CokernelCofork.ofπ
                  (f := Subobject.ofLE (c (Fin.castSucc 0)) (c (Fin.succ 0)) hle)
                  (𝟙 (c (Fin.succ 0) : D)) (by rw [h_zero, zero_comp])) :=
              CokernelCofork.IsColimit.ofπ'
                (f := Subobject.ofLE (c (Fin.castSucc 0)) (c (Fin.succ 0)) hle)
                (𝟙 (c (Fin.succ 0) : D)) (by rw [h_zero, zero_comp])
                fun {W} w _ ↦ ⟨w, Category.id_comp w⟩
            have hcok_iso :
                cokernel (Subobject.ofLE (c (Fin.castSucc 0)) (c (Fin.succ 0)) hle) ≅
                  (c (Fin.succ 0) : D) :=
              (cokernelIsCokernel _).coconePointUniqueUpToIso hcok_colim
            have hS_iso : (c (Fin.succ 0) : D) ≅ (S : D) :=
              eqToIso (congrArg (fun Z : Subobject Y ↦ (Z : D)) heqS)
            exact Simple.of_iso (hcok_iso ≪≫ hS_iso)
          | succ i' =>
            intro hle
            have hleQ : cQ i'.castSucc ≤ cQ i'.succ :=
              StrictMono.monotone hcQ_mono (Fin.castSucc_le_succ i')
            exact simple_cokernel_pullback_ofLE π hleQ (hcQ_simple i' hleQ) hle
  exact hmain (H.rk Y) Y le_rfl

include H in
/-- Any nonempty `⊔`-closed collection of subobjects of `Y : D` admits a greatest element. -/
theorem exists_greatest_of_sup_closed {Y : D} (𝒮 : Set (Subobject Y)) (hne : 𝒮.Nonempty)
    (hsup : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ⊔ B ∈ 𝒮) :
    ∃ M : Subobject Y, IsGreatest 𝒮 M := by
  let R : Set ℕ := (fun A : Subobject Y ↦ H.rk (A : D)) '' 𝒮
  have hR_ne : R.Nonempty := hne.image _
  have hR_bdd : BddAbove R := ⟨H.rk Y, by
    rintro _ ⟨A, _, rfl⟩
    exact H.rk_subobject_le A⟩
  obtain ⟨M, hM_mem, hM_rk⟩ := Nat.sSup_mem hR_ne hR_bdd
  refine ⟨M, hM_mem, fun A hA ↦ ?_⟩
  have hMA_mem : M ⊔ A ∈ 𝒮 := hsup M hM_mem A hA
  have hMA_le_sup : H.rk ((M ⊔ A : Subobject Y) : D) ≤ sSup R :=
    le_csSup hR_bdd ⟨M ⊔ A, hMA_mem, rfl⟩
  have hM_le_MA : H.rk (M : D) ≤ H.rk ((M ⊔ A : Subobject Y) : D) :=
    (H.strictMono_rk_subobject Y).monotone le_sup_left
  change H.rk (M : D) = sSup R at hM_rk
  rw [← hM_rk] at hMA_le_sup
  have heq_rk : H.rk (M : D) = H.rk ((M ⊔ A : Subobject Y) : D) :=
    le_antisymm hM_le_MA hMA_le_sup
  have heq : M = M ⊔ A := (H.rk_subobject_eq_iff_eq le_sup_left).mp heq_rk
  exact le_sup_right.trans heq.ge

/-! ### Section 3.2: Rank and saturation -/

include H in
/-- A subobject `X' : Subobject X` and its saturation have the same rank. -/
@[simp]
theorem objRank_saturation {X : C} (X' : Subobject X) :
    H.objRank ((H.saturation X').1 : C) = H.objRank (X' : C) := by
  have hiso := H.isIso_map_ofLE_saturation X'
  rw [objRank_def, objRank_def]
  exact (H.rk_of_iso
    (asIso (F.map (Subobject.ofLE X' (H.saturation X').1 (H.le_saturation X'))))).symm

include H in
/-- If `X' ≤ X''` in `Subobject X` have equal rank, then they have the same saturation. -/
theorem saturation_eq_of_objRank_eq {X : C} {X' X'' : Subobject X} (hle : X' ≤ X'')
    (hrk : H.objRank (X' : C) = H.objRank (X'' : C)) :
    H.saturation X' = H.saturation X'' := by
  have himg_le : H.imageSubobj X' ≤ H.imageSubobj X'' := H.imageSubobj_monotone hle
  have hrk_img : ∀ Z : Subobject X, H.rk ((H.imageSubobj Z : Subobject (F.obj X)) : D) =
      H.objRank (Z : C) := by
    intro Z
    have hZ : H.imageSubobj Z = H.mapStrictSubobject (H.saturation Z) :=
      (H.mapStrictSubobject_saturation Z).symm
    have : Mono (F.map (H.saturation Z).1.arrow) := H.mono_map_strictSubobject (H.saturation Z)
    rw [hZ, mapStrictSubobject_def]
    have hiso : ((Subobject.mk (F.map (H.saturation Z).1.arrow) : Subobject (F.obj X)) : D) ≅
        F.obj ((H.saturation Z).1 : C) :=
      Subobject.underlyingIso (F.map (H.saturation Z).1.arrow)
    rw [H.rk_of_iso hiso, ← objRank_def, H.objRank_saturation Z]
  have heq_img : H.imageSubobj X' = H.imageSubobj X'' :=
    (H.rk_subobject_eq_iff_eq himg_le).mp (by rw [hrk_img X', hrk_img X'', hrk])
  exact (H.saturation_eq_saturation_iff X' X'').mpr heq_img

include H in
/-- Any subobject `X' : Subobject X` with `H.objRank X' = H.objRank X` has saturation `⊤`. -/
theorem saturation_eq_top_of_objRank_eq {X : C} {X' : Subobject X}
    (hrk : H.objRank (X' : C) = H.objRank X) :
    H.saturation X' = StrictSubobject.top E X := by
  have htop_rk : H.objRank (((⊤ : Subobject X) : Subobject X) : C) = H.objRank X := by
    rw [objRank_def, objRank_def]
    exact H.rk_of_iso (F.mapIso (asIso (⊤ : Subobject X).arrow))
  have heq := H.saturation_eq_of_objRank_eq (le_top : X' ≤ ⊤) (hrk.trans htop_rk.symm)
  exact heq.trans (H.saturation_coe_strict (StrictSubobject.top E X))

end HNCategoryData

end

end Papers.arxiv_2003_11950
