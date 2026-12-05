module

public import Papers.arxiv_2003_11950.Semistability

/-!
# Subobjects of Maximal Slope and Subobjects Strongly Contradicting Semistability

Formalization of Section 5 (`Subobjects of maximal slope`, items `(5.1)`–`(5.7)`) of Jonathan
Pottharst, *Harder–Narasimhan theory* (`arXiv:2003.11950v1`).

## Main declarations

- `Papers.arxiv_2003_11950.IsMaximalSlopeSubobject`,
  `Papers.arxiv_2003_11950.IsMaximalSlopeSubobject.sup`,
  `Papers.arxiv_2003_11950.IsMaximalSlopeSubobject.inf`,
  `Papers.arxiv_2003_11950.exists_greatest_isMaximalSlopeSubobject_of_nonempty`: subobjects of
  maximal slope, closure under `+` and nonzero `∩`, and existence of a unique greatest element
  `(5.1)`–`(5.2)`.
- `Papers.arxiv_2003_11950.SatisfiesStrictSlopeDrop`,
  `Papers.arxiv_2003_11950.slope_lt_of_satisfiesStrictSlopeDrop_of_not_le`: strict slope-drop
  condition `(5.3.1)` and comparison against semistable subobjects `(5.3)`–`(5.4)`.
- `Papers.arxiv_2003_11950.IsSCSS`,
  `Papers.arxiv_2003_11950.isSCSS_iff_satisfiesStrictSlopeDrop_and_isSemistable`,
  `Papers.arxiv_2003_11950.isSCSS_iff_satisfiesStrictSlopeDrop_and_isMaximalSlopeSubobject`,
  `Papers.arxiv_2003_11950.HNCategoryData.exists_isSCSS`,
  `Papers.arxiv_2003_11950.HNCategoryData.scss`: subobjects strongly contradicting semistability
  (SCSS), their equivalent characterizations, uniqueness, and existence `(5.5)`–`(5.7)`.

## Source correspondence

Corresponds to `HN.tex` (`arXiv:2003.11950v1`), Section 5:

- `(5.1)`: `IsMaximalSlopeSubobject`, `isSemistable_iff_isMaximalSlopeSubobject_top`,
  `IsMaximalSlopeSubobject.isSemistable`, `IsMaximalSlopeSubobject.isStrictSubobject`.
- `(5.2)`: `IsMaximalSlopeSubobject.sup`, `IsMaximalSlopeSubobject.inf`,
  `exists_greatest_isMaximalSlopeSubobject_of_nonempty`.
- `(5.3)`: `SatisfiesStrictSlopeDrop`, `SatisfiesStrictSlopeDrop.isStrictSubobject`,
  `satisfiesStrictSlopeDrop_iff_forall_strict`.
- `(5.4)`: `slope_lt_of_satisfiesStrictSlopeDrop_of_not_le`.
- `(5.5)`–`(5.6)`: `IsSCSS`, `isSCSS_iff_satisfiesStrictSlopeDrop_and_isSemistable`,
  `isSCSS_iff_satisfiesStrictSlopeDrop_and_isMaximalSlopeSubobject`, `IsSCSS.unique`,
  `IsSCSS.isStrictSubobject`, `IsSCSS.isSemistable`, `isSemistable_iff_isSCSS_top`.
- `(5.7)`: `HNCategoryData.exists_isSCSS`, `HNCategoryData.scss`, `HNCategoryData.isSCSS_scss`.
-/

@[expose] public section

namespace Papers.arxiv_2003_11950

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ZeroObject

noncomputable section

/-! ### Subobject restriction, extension, quotient, and preimage helpers -/

section SubobjectTransport

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V] (H : HNCategoryData E D F V)

/-- Transport a subobject `Z ≤ X'` in `Subobject X` to a subobject of `(X' : C)`. -/
def restrictSubobject {X : C} {Z X' : Subobject X} (hle : Z ≤ X') : Subobject (X' : C) :=
  Subobject.mk (Subobject.ofLE Z X' hle)

/-- Canonical isomorphism `((restrictSubobject hle : Subobject (X' : C)) : C) ≅ (Z : C)`. -/
def restrictSubobjectIso {X : C} {Z X' : Subobject X} (hle : Z ≤ X') :
    ((restrictSubobject hle : Subobject (X' : C)) : C) ≅ (Z : C) :=
  Subobject.underlyingIso (Subobject.ofLE Z X' hle)

omit [Preadditive C] [HasBinaryBiproducts C] in
theorem restrictSubobject_ne_bot_iff {X : C} {Z X' : Subobject X} (hle : Z ≤ X') :
    restrictSubobject hle ≠ ⊥ ↔ Z ≠ ⊥ := by
  refine ⟨fun hne hbot ↦ hne ((HNCategoryData.isZero_coe_iff_eq_bot _).mp ?_),
    fun hne hbot ↦ hne ((HNCategoryData.isZero_coe_iff_eq_bot _).mp ?_)⟩
  · exact IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot Z).mpr hbot)
      (restrictSubobjectIso hle)
  · exact IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot _).mpr hbot)
      (restrictSubobjectIso hle).symm

include H in
theorem slope_restrictSubobject {X : C} {Z X' : Subobject X} (hle : Z ≤ X') :
    H.slope ((restrictSubobject hle : Subobject (X' : C)) : C) = H.slope (Z : C) :=
  H.slope_of_iso (restrictSubobjectIso hle)

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
theorem restrictSubobjectIso_hom_comp_arrow {X : C} {Z X' : Subobject X} (hle : Z ≤ X') :
    (restrictSubobjectIso hle).hom ≫ Z.arrow = (restrictSubobject hle).arrow ≫ X'.arrow := by
  dsimp only [restrictSubobjectIso, restrictSubobject]
  rw [← Subobject.ofLE_arrow hle, ← Category.assoc,
    Subobject.underlyingIso_hom_comp_eq_mk (Subobject.ofLE Z X' hle)]

include H in
theorem isStrictSubobject_restrictSubobject {X : C} {Z X' : Subobject X} (hle : Z ≤ X')
    (hZ : IsStrictSubobject E Z) : IsStrictSubobject E (restrictSubobject hle) := by
  rw [restrictSubobject, isStrictSubobject_mk_iff]
  exact H.isInflation_ofLE_of_isStrictSubobject hle hZ

/-- Transport a subobject `Y : Subobject (X' : C)` to a subobject of `X`. -/
def extendSubobject {X : C} (X' : Subobject X) (Y : Subobject (X' : C)) : Subobject X :=
  Subobject.mk (Y.arrow ≫ X'.arrow)

/-- Canonical isomorphism `((extendSubobject X' Y : Subobject X) : C) ≅ (Y : C)`. -/
def extendSubobjectIso {X : C} (X' : Subobject X) (Y : Subobject (X' : C)) :
    ((extendSubobject X' Y : Subobject X) : C) ≅ (Y : C) :=
  Subobject.underlyingIso (Y.arrow ≫ X'.arrow)

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
theorem extendSubobject_le {X : C} (X' : Subobject X) (Y : Subobject (X' : C)) :
    extendSubobject X' Y ≤ X' :=
  Subobject.mk_le_of_comm Y.arrow rfl

omit [Preadditive C] [HasBinaryBiproducts C] in
theorem extendSubobject_ne_bot_iff {X : C} (X' : Subobject X) (Y : Subobject (X' : C)) :
    extendSubobject X' Y ≠ ⊥ ↔ Y ≠ ⊥ := by
  refine ⟨fun hne hbot ↦ hne ((HNCategoryData.isZero_coe_iff_eq_bot _).mp ?_),
    fun hne hbot ↦ hne ((HNCategoryData.isZero_coe_iff_eq_bot _).mp ?_)⟩
  · exact IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot Y).mpr hbot)
      (extendSubobjectIso X' Y)
  · exact IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot _).mpr hbot)
      (extendSubobjectIso X' Y).symm

theorem isStrictSubobject_extendSubobject {X : C} {X' : Subobject X}
    (hX' : IsStrictSubobject E X') {Y : Subobject (X' : C)} (hY : IsStrictSubobject E Y) :
    IsStrictSubobject E (extendSubobject X' Y) := by
  rw [extendSubobject, isStrictSubobject_mk_iff]
  exact E.inflations.comp_mem Y.arrow X'.arrow hY hX'

include H in
theorem slope_extendSubobject {X : C} (X' : Subobject X) (Y : Subobject (X' : C)) :
    H.slope ((extendSubobject X' Y : Subobject X) : C) = H.slope (Y : C) :=
  H.slope_of_iso (extendSubobjectIso X' Y)

include H in
/-- Semistability is invariant under isomorphism in `C`. -/
theorem HNCategoryData.isSemistable_of_iso {X Y : C} (e : X ≅ Y) (hX : IsSemistable H X) :
    IsSemistable H Y := by
  refine ⟨fun hY ↦ hX.1 (IsZero.of_iso hY e), fun Z hZ _ ↦ ?_⟩
  let Z' : Subobject X := Subobject.mk (Z.arrow ≫ e.inv)
  have hisoZ : (Z' : C) ≅ (Z : C) := Subobject.underlyingIso (Z.arrow ≫ e.inv)
  have hZ'_bot : Z' ≠ ⊥ := fun h0 ↦ hZ ((HNCategoryData.isZero_coe_iff_eq_bot Z).mp
    (IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot Z').mpr h0) hisoZ.symm))
  rw [← H.slope_of_iso hisoZ, ← H.slope_of_iso e]
  exact H.slope_le_of_isSemistable hX Z' hZ'_bot

section QuotAndPreimage

include H in
theorem quotStrictSubobjData {X : C} (s t : StrictSubobject E X) (hle : s.1 ≤ t.1) :
    ∃ (u : StrictSubobject E s.quotObj)
      (p : (t.1 : C) ⟶ (u.1 : C)) (hz : Subobject.ofLE s.1 t.1 hle ≫ p = 0),
      E.Conflation (ShortComplex.mk (Subobject.ofLE s.1 t.1 hle) p hz) ∧
        p ≫ u.1.arrow = t.1.arrow ≫ s.quotπ := by
  have hinf : E.IsInflation (Subobject.ofLE s.1 t.1 hle) :=
    H.isInflation_ofLE_of_isStrictSubobject hle s.2
  obtain ⟨Z, p₀, hz₀, hc₀⟩ := (ConflationClass.isInflation_iff E.toConflationClass _).mp hinf
  obtain ⟨Q, c, α, β, hc, _, hQ₁, hQ₂, hjc, _⟩ := E.exists_conflation_comp hc₀ t.conflation
  have hQ₁' : E.Conflation (ShortComplex.mk s.1.arrow c
      (by rw [← Subobject.ofLE_arrow hle]; exact hc)) := by
    convert hQ₁ using 2
    exact (Subobject.ofLE_arrow hle).symm
  let eQ : Q ≅ s.quotObj :=
    IsColimit.coconePointUniqueUpToIso
      (E.isKernelCokernelPair _ hQ₁').gIsCokernel
      (E.isKernelCokernelPair _ s.conflation).gIsCokernel
  have hcQ : c ≫ eQ.hom = s.quotπ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (E.isKernelCokernelPair _ hQ₁').gIsCokernel
      (E.isKernelCokernelPair _ s.conflation).gIsCokernel
      WalkingParallelPair.one
  let m : Z ⟶ s.quotObj := α ≫ eQ.hom
  have hm_inf : E.IsInflation m :=
    E.inflations.comp_mem α eQ.hom (E.isInflation_f hQ₂) (E.inflations.of_isIso eQ.hom)
  have hm_mono : Mono m := hm_inf.mono
  let u : StrictSubobject E s.quotObj :=
    ⟨Subobject.mk m, (isStrictSubobject_mk_iff E m).mpr hm_inf⟩
  let eZ : Z ≅ (u.1 : C) := (Subobject.underlyingIso m).symm
  have heZ : eZ.hom ≫ u.1.arrow = m := Subobject.underlyingIso_arrow m
  let p : (t.1 : C) ⟶ (u.1 : C) := p₀ ≫ eZ.hom
  have hzp : Subobject.ofLE s.1 t.1 hle ≫ p = 0 := by
    rw [← Category.assoc, hz₀, zero_comp]
  have hcp : E.Conflation (ShortComplex.mk (Subobject.ofLE s.1 t.1 hle) p hzp) :=
    E.conflation_of_iso (S := ShortComplex.mk (Subobject.ofLE s.1 t.1 hle) p₀ hz₀)
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eZ (by simp) (by simp [p])) hc₀
  have hpu : p ≫ u.1.arrow = t.1.arrow ≫ s.quotπ := by
    dsimp [p, m]
    rw [Category.assoc, heZ, ← Category.assoc, ← hjc, Category.assoc, hcQ]
  exact ⟨u, p, hzp, hcp, hpu⟩

include H in
/-- Given strict subobjects `s, t` of `X` with `s.1 ≤ t.1`, the quotient strict subobject
`t / s` of `X / s`. -/
def HNCategoryData.quotStrictSubobj {X : C} (s t : StrictSubobject E X) (hle : s.1 ≤ t.1) :
    StrictSubobject E s.quotObj :=
  (quotStrictSubobjData H s t hle).choose

include H in
/-- Canonical quotient conflation `0 → s → t → t / s → 0` for `s.1 ≤ t.1`. -/
theorem HNCategoryData.quotStrictSubobj_conflation {X : C} (s t : StrictSubobject E X)
    (hle : s.1 ≤ t.1) :
    ∃ (p : (t.1 : C) ⟶ ((H.quotStrictSubobj s t hle).1 : C))
      (hz : Subobject.ofLE s.1 t.1 hle ≫ p = 0),
      E.Conflation (ShortComplex.mk (Subobject.ofLE s.1 t.1 hle) p hz) ∧
        p ≫ (H.quotStrictSubobj s t hle).1.arrow = t.1.arrow ≫ s.quotπ :=
  (quotStrictSubobjData H s t hle).choose_spec

include H in
/-- Rank additivity `rk(t) = rk(s) + rk(t / s)` for `s.1 ≤ t.1`. -/
theorem HNCategoryData.objRank_eq_add_quotStrictSubobj {X : C} (s t : StrictSubobject E X)
    (hle : s.1 ≤ t.1) :
    H.objRank (t.1 : C) =
      H.objRank (s.1 : C) + H.objRank ((H.quotStrictSubobj s t hle).1 : C) := by
  obtain ⟨p, hz, hconf, _⟩ := H.quotStrictSubobj_conflation s t hle
  exact H.objRank_add_of_conflation hconf

include H in
/-- When `s.1 < t.1`, the quotient subobject `t / s` in `X / s` is nonzero. -/
theorem HNCategoryData.quotStrictSubobj_ne_bot_of_lt {X : C} (s t : StrictSubobject E X)
    (hlt : s.1 < t.1) :
    (H.quotStrictSubobj s t hlt.le).1 ≠ ⊥ := by
  intro hbot
  obtain ⟨p, hz, hconf, _⟩ := H.quotStrictSubobj_conflation s t hlt.le
  have hzQ : IsZero ((H.quotStrictSubobj s t hlt.le).1 : C) :=
    (HNCategoryData.isZero_coe_iff_eq_bot _).mpr hbot
  have hiso : IsIso (Subobject.ofLE s.1 t.1 hlt.le) :=
    HNCategoryData.isIso_f_of_conflation_of_isZero_X₃ hconf hzQ
  exact hlt.ne (Subobject.eq_of_comm (asIso (Subobject.ofLE s.1 t.1 hlt.le))
    (Subobject.ofLE_arrow hlt.le))

theorem preimageStrictSubobjData {X : C} (s : StrictSubobject E X)
    (u : StrictSubobject E s.quotObj) :
    ∃ (t : StrictSubobject E X) (β : (s.1 : C) ⟶ (t.1 : C)) (p : (t.1 : C) ⟶ (u.1 : C))
      (hz : β ≫ p = 0) (hzt : t.1.arrow ≫ (s.quotπ ≫ u.quotπ) = 0),
      β ≫ t.1.arrow = s.1.arrow ∧
        p ≫ u.1.arrow = t.1.arrow ≫ s.quotπ ∧
        E.Conflation (ShortComplex.mk β p hz) ∧
        E.Conflation (ShortComplex.mk t.1.arrow (s.quotπ ≫ u.quotπ) hzt) ∧
        Nonempty (t.quotObj ≅ u.quotObj) := by
  obtain ⟨P, c, α, β₀, hc, hβ₀, hP₁, hP₂, hcq, hβ₀c⟩ :=
    E.exists_conflation_comp' u.conflation s.conflation
  have hc_inf : E.IsInflation c := E.isInflation_f hP₁
  have hc_mono : Mono c := hc_inf.mono
  let t : StrictSubobject E X :=
    ⟨Subobject.mk c, (isStrictSubobject_mk_iff E c).mpr hc_inf⟩
  let eP : (t.1 : C) ≅ P := Subobject.underlyingIso c
  have heP : eP.hom ≫ c = t.1.arrow := Subobject.underlyingIso_hom_comp_eq_mk c
  let β : (s.1 : C) ⟶ (t.1 : C) := β₀ ≫ eP.inv
  let p : (t.1 : C) ⟶ (u.1 : C) := eP.hom ≫ α
  have hzp : β ≫ p = 0 := by
    dsimp [β, p]; rw [Category.assoc, Iso.inv_hom_id_assoc, hβ₀]
  have hβt : β ≫ t.1.arrow = s.1.arrow := by
    dsimp [β]; rw [← heP, Category.assoc, Iso.inv_hom_id_assoc, hβ₀c]
  have hpu : p ≫ u.1.arrow = t.1.arrow ≫ s.quotπ := by
    dsimp [p]; rw [Category.assoc, ← hcq, ← Category.assoc, heP]
  have hcp : E.Conflation (ShortComplex.mk β p hzp) :=
    E.conflation_of_iso (S := ShortComplex.mk β₀ α hβ₀)
      (ShortComplex.isoMk (Iso.refl _) eP.symm (Iso.refl _)
        (by dsimp [β]; rw [Category.id_comp])
        (by dsimp [p]; rw [Iso.inv_hom_id_assoc, Category.comp_id])) hP₂
  have hzt : t.1.arrow ≫ (s.quotπ ≫ u.quotπ) = 0 := by
    rw [← heP, Category.assoc, hc, comp_zero]
  have hc_t : E.Conflation (ShortComplex.mk t.1.arrow (s.quotπ ≫ u.quotπ) hzt) :=
    E.conflation_of_iso (S := ShortComplex.mk c (s.quotπ ≫ u.quotπ) hc)
      (ShortComplex.isoMk eP.symm (Iso.refl _) (Iso.refl _)
        (by dsimp; rw [Category.comp_id, ← heP, Iso.inv_hom_id_assoc])
        (by dsimp; rw [Category.id_comp, Category.comp_id])) hP₁
  let eQ : t.quotObj ≅ u.quotObj :=
    IsColimit.coconePointUniqueUpToIso
      (E.isKernelCokernelPair _ t.conflation).gIsCokernel
      (E.isKernelCokernelPair _ hc_t).gIsCokernel
  exact ⟨t, β, p, hzp, hzt, hβt, hpu, hcp, hc_t, ⟨eQ⟩⟩

/-- Preimage of a strict subobject `u` of `X / s` as a strict subobject of `X` containing `s`. -/
def preimageStrictSubobj {X : C} (s : StrictSubobject E X)
    (u : StrictSubobject E s.quotObj) : StrictSubobject E X :=
  (preimageStrictSubobjData s u).choose

theorem preimageStrictSubobj_conflation {X : C} (s : StrictSubobject E X)
    (u : StrictSubobject E s.quotObj) :
    ∃ (β : (s.1 : C) ⟶ ((preimageStrictSubobj s u).1 : C))
      (p : ((preimageStrictSubobj s u).1 : C) ⟶ (u.1 : C))
      (hz : β ≫ p = 0)
      (hzt : (preimageStrictSubobj s u).1.arrow ≫ (s.quotπ ≫ u.quotπ) = 0),
      β ≫ (preimageStrictSubobj s u).1.arrow = s.1.arrow ∧
        p ≫ u.1.arrow = (preimageStrictSubobj s u).1.arrow ≫ s.quotπ ∧
        E.Conflation (ShortComplex.mk β p hz) ∧
        E.Conflation (ShortComplex.mk (preimageStrictSubobj s u).1.arrow
          (s.quotπ ≫ u.quotπ) hzt) ∧
        Nonempty ((preimageStrictSubobj s u).quotObj ≅ u.quotObj) :=
  (preimageStrictSubobjData s u).choose_spec

theorem le_preimageStrictSubobj {X : C} (s : StrictSubobject E X)
    (u : StrictSubobject E s.quotObj) : s.1 ≤ (preimageStrictSubobj s u).1 := by
  obtain ⟨β, _, _, _, hβt, _, _, _, _⟩ := preimageStrictSubobj_conflation s u
  exact Subobject.le_of_comm β hβt

include H in
theorem HNCategoryData.objRank_preimageStrictSubobj {X : C} (s : StrictSubobject E X)
    (u : StrictSubobject E s.quotObj) :
    H.objRank ((preimageStrictSubobj s u).1 : C) =
      H.objRank (s.1 : C) + H.objRank (u.1 : C) := by
  obtain ⟨_, _, _, _, _, _, hconf, _, _⟩ := preimageStrictSubobj_conflation s u
  exact H.objRank_add_of_conflation hconf

include H in
theorem HNCategoryData.lt_preimageStrictSubobj_of_ne_bot {X : C} (s : StrictSubobject E X)
    (u : StrictSubobject E s.quotObj) (hu : u.1 ≠ ⊥) :
    s.1 < (preimageStrictSubobj s u).1 := by
  refine lt_of_le_of_ne (le_preimageStrictSubobj s u) fun heq ↦ ?_
  have hrk := H.objRank_preimageStrictSubobj s u
  rw [← heq] at hrk
  have hu0 : H.objRank (u.1 : C) = 0 := by omega
  exact hu ((HNCategoryData.isZero_coe_iff_eq_bot u.1).mp
    ((H.objRank_eq_zero_iff (u.1 : C)).mp hu0))

theorem preimageStrictSubobj_monotone {X : C} (s : StrictSubobject E X) :
    Monotone (preimageStrictSubobj s) := by
  intro u₁ u₂ hle
  obtain ⟨_, p₁, _, _, _, hp₁u, _, _, _⟩ := preimageStrictSubobj_conflation s u₁
  obtain ⟨_, _, _, hzt₂, _, _, _, hc₂, _⟩ := preimageStrictSubobj_conflation s u₂
  have h1_zero : (preimageStrictSubobj s u₁).1.arrow ≫ (s.quotπ ≫ u₂.quotπ) = 0 := by
    rw [← Category.assoc, ← hp₁u, Category.assoc, ← Subobject.ofLE_arrow hle, Category.assoc,
      u₂.arrow_comp_quotπ, comp_zero, comp_zero]
  have hpair₂ := E.isKernelCokernelPair _ hc₂
  exact Subobject.le_of_comm (hpair₂.lift _ h1_zero) (hpair₂.lift_f _ h1_zero)

include H in
theorem HNCategoryData.preimageStrictSubobj_strictMono {X : C} (s : StrictSubobject E X) :
    StrictMono (preimageStrictSubobj s) := by
  intro u₁ u₂ hlt
  refine lt_of_le_of_ne (preimageStrictSubobj_monotone s hlt.le) fun heq ↦ ?_
  have hrk₁ := H.objRank_preimageStrictSubobj s u₁
  have hrk₂ := H.objRank_preimageStrictSubobj s u₂
  rw [heq] at hrk₁
  have hrk_eq : H.objRank (u₁.1 : C) = H.objRank (u₂.1 : C) := by omega
  have hsat := H.saturation_eq_of_objRank_eq hlt.le hrk_eq
  rw [H.saturation_coe_strict, H.saturation_coe_strict] at hsat
  exact hlt.ne hsat

include H in
theorem HNCategoryData.preimageStrictSubobj_bot {X : C} (s : StrictSubobject E X) :
    preimageStrictSubobj s (StrictSubobject.bot E s.quotObj) = s := by
  apply Subtype.ext
  refine le_antisymm ?_ (le_preimageStrictSubobj s _)
  have hrk := H.objRank_preimageStrictSubobj s (StrictSubobject.bot E s.quotObj)
  have hb0 : H.objRank (((StrictSubobject.bot E s.quotObj).1 : Subobject s.quotObj) : C) = 0 :=
    H.objRank_zero_of_isZero ((HNCategoryData.isZero_coe_iff_eq_bot _).mpr rfl)
  rw [hb0, add_zero] at hrk
  have hsat := H.saturation_eq_of_objRank_eq (le_preimageStrictSubobj s _) hrk.symm
  rw [H.saturation_coe_strict, H.saturation_coe_strict] at hsat
  exact (congrArg Subtype.val hsat).ge

include H in
theorem HNCategoryData.preimageStrictSubobj_top {X : C} (s : StrictSubobject E X) :
    preimageStrictSubobj s (StrictSubobject.top E s.quotObj) = StrictSubobject.top E X := by
  apply Subtype.ext
  obtain ⟨_, _, _, _, _, _, _, _, ⟨eQ⟩⟩ :=
    preimageStrictSubobj_conflation s (StrictSubobject.top E s.quotObj)
  have hq0 : IsZero (preimageStrictSubobj s (StrictSubobject.top E s.quotObj)).quotObj :=
    IsZero.of_iso (HNCategoryData.isZero_quotObj_of_eq_top (StrictSubobject.top E s.quotObj) rfl) eQ
  have hadd := H.objRank_add_of_conflation
    (preimageStrictSubobj s (StrictSubobject.top E s.quotObj)).conflation
  dsimp at hadd
  rw [H.objRank_zero_of_isZero hq0, add_zero] at hadd
  have hsat := H.saturation_eq_top_of_objRank_eq hadd.symm
  rw [H.saturation_coe_strict] at hsat
  exact congrArg Subtype.val hsat

include H in
theorem HNCategoryData.preimageStrictSubobj_quotStrictSubobj {X : C} (s t : StrictSubobject E X)
    (hle : s.1 ≤ t.1) : preimageStrictSubobj s (H.quotStrictSubobj s t hle) = t := by
  let u := H.quotStrictSubobj s t hle
  obtain ⟨p, _, _, hpu⟩ := H.quotStrictSubobj_conflation s t hle
  obtain ⟨_, _, _, hzt, _, _, _, hc_t, _⟩ := preimageStrictSubobj_conflation s u
  have h1_zero : t.1.arrow ≫ (s.quotπ ≫ u.quotπ) = 0 := by
    rw [← Category.assoc, ← hpu, Category.assoc, u.arrow_comp_quotπ, comp_zero]
  have hpair := E.isKernelCokernelPair _ hc_t
  have hle_pre : t.1 ≤ (preimageStrictSubobj s u).1 :=
    Subobject.le_of_comm (hpair.lift t.1.arrow h1_zero) (hpair.lift_f t.1.arrow h1_zero)
  have hrk_eq : H.objRank (t.1 : C) = H.objRank ((preimageStrictSubobj s u).1 : C) := by
    rw [H.objRank_eq_add_quotStrictSubobj s t hle, H.objRank_preimageStrictSubobj s u]
  have hsat := H.saturation_eq_of_objRank_eq hle_pre hrk_eq
  rw [H.saturation_coe_strict, H.saturation_coe_strict] at hsat
  exact hsat.symm

/-- Given `u₁ ≤ u₂` in `StrictSubobject E s.quotObj` and a conflation `0 → u₁ → u₂ → Q → 0`,
there is a conflation `0 → preimage(u₁) → preimage(u₂) → Q → 0`. -/
theorem quotConflation_preimageStrictSubobj {X : C} (s : StrictSubobject E X)
    {u₁ u₂ : StrictSubobject E s.quotObj} (hle : u₁ ≤ u₂) {Q : C}
    {q : (u₂.1 : C) ⟶ Q} {hzq : Subobject.ofLE u₁.1 u₂.1 hle ≫ q = 0}
    (hcQ : E.Conflation (ShortComplex.mk (Subobject.ofLE u₁.1 u₂.1 hle) q hzq)) :
    ∃ (p : ((preimageStrictSubobj s u₂).1 : C) ⟶ Q)
      (hz : Subobject.ofLE (preimageStrictSubobj s u₁).1 (preimageStrictSubobj s u₂).1
        (preimageStrictSubobj_monotone s hle) ≫ p = 0),
      E.Conflation (ShortComplex.mk
        (Subobject.ofLE (preimageStrictSubobj s u₁).1 (preimageStrictSubobj s u₂).1
          (preimageStrictSubobj_monotone s hle)) p hz) := by
  let t₁ := preimageStrictSubobj s u₁
  let t₂ := preimageStrictSubobj s u₂
  obtain ⟨β₁, p₁, hz₁, _, hβ₁t, hp₁u, hc₁, _, _⟩ := preimageStrictSubobj_conflation s u₁
  obtain ⟨β₂, p₂, hz₂, _, hβ₂t, hp₂u, hc₂, _, _⟩ := preimageStrictSubobj_conflation s u₂
  let i_t : (t₁.1 : C) ⟶ (t₂.1 : C) :=
    Subobject.ofLE t₁.1 t₂.1 (preimageStrictSubobj_monotone s hle)
  let i_u : (u₁.1 : C) ⟶ (u₂.1 : C) := Subobject.ofLE u₁.1 u₂.1 hle
  have hcomm₁ : β₁ ≫ i_t = 𝟙 (s.1 : C) ≫ β₂ := by
    apply (cancel_mono t₂.1.arrow).mp
    rw [Category.assoc, Subobject.ofLE_arrow, hβ₁t, Category.id_comp, hβ₂t]
  have hcomm₂ : p₁ ≫ i_u = i_t ≫ p₂ := by
    apply (cancel_mono u₂.1.arrow).mp
    rw [Category.assoc, Subobject.ofLE_arrow, hp₁u, Category.assoc, hp₂u, ← Category.assoc,
      Subobject.ofLE_arrow]
  let p : (t₂.1 : C) ⟶ Q := p₂ ≫ q
  have hzp : i_t ≫ p = 0 := by
    rw [← Category.assoc, ← hcomm₂, Category.assoc, hzq, comp_zero]
  have hpb : IsPullback i_t p₁ p₂ i_u :=
    E.isPullback_of_conflation_of_isIso₁
      ({ τ₁ := 𝟙 (s.1 : C), τ₂ := i_t, τ₃ := i_u,
         comm₁₂ := hcomm₁.symm, comm₂₃ := hcomm₂.symm } :
        ShortComplex.mk β₁ p₁ hz₁ ⟶ ShortComplex.mk β₂ p₂ hz₂)
      hc₁ hc₂
  exact ⟨p, hzp, E.conflation_comp_of_isPullback hcQ hc₂ hpb⟩

end QuotAndPreimage

end SubobjectTransport

/-! ### Sections 5.1–5.2: Subobjects of maximal slope -/

section MaximalSlopeSubobjects

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V]

/-- `(5.1)`: a subobject `X' : Subobject X` is *of maximal slope* if it is nonzero and
`μ(X'') ≤ μ(X')` for every nonzero subobject `X'' : Subobject X`. -/
def IsMaximalSlopeSubobject (H : HNCategoryData E D F V) (X : C) (X' : Subobject X) : Prop :=
  X' ≠ ⊥ ∧ ∀ X'' : Subobject X, X'' ≠ ⊥ → H.slope (X'' : C) ≤ H.slope (X' : C)

theorem isMaximalSlopeSubobject_def (H : HNCategoryData E D F V) (X : C) (X' : Subobject X) :
    IsMaximalSlopeSubobject H X X' =
      (X' ≠ ⊥ ∧ ∀ X'' : Subobject X, X'' ≠ ⊥ → H.slope (X'' : C) ≤ H.slope (X' : C)) := rfl

theorem isMaximalSlopeSubobject_iff (H : HNCategoryData E D F V) (X : C) (X' : Subobject X) :
    IsMaximalSlopeSubobject H X X' ↔
      X' ≠ ⊥ ∧ ∀ X'' : Subobject X, X'' ≠ ⊥ → H.slope (X'' : C) ≤ H.slope (X' : C) := Iff.rfl

namespace IsMaximalSlopeSubobject

variable {H : HNCategoryData E D F V} {X : C} {X' X'' : Subobject X}

theorem ne_bot (h : IsMaximalSlopeSubobject H X X') : X' ≠ ⊥ := h.1

theorem not_isZero_coe (h : IsMaximalSlopeSubobject H X X') : ¬ IsZero (X' : C) :=
  HNCategoryData.not_isZero_coe_of_ne_bot h.1

theorem slope_le (h : IsMaximalSlopeSubobject H X X') (Z : Subobject X) (hZ : Z ≠ ⊥) :
    H.slope (Z : C) ≤ H.slope (X' : C) :=
  h.2 Z hZ

theorem slope_eq_of_isMaximalSlopeSubobject (h₁ : IsMaximalSlopeSubobject H X X')
    (h₂ : IsMaximalSlopeSubobject H X X'') : H.slope (X' : C) = H.slope (X'' : C) :=
  le_antisymm (h₂.2 X' h₁.1) (h₁.2 X'' h₂.1)

/-- `(5.1)` / `(4.2)`: every subobject of maximal slope is strict. -/
theorem isStrictSubobject (h : IsMaximalSlopeSubobject H X X') : IsStrictSubobject E X' :=
  H.isStrictSubobject_of_maximal_slope h.1 h.2

/-- `(5.1)` / `(4.7)`: every subobject of maximal slope is semistable. -/
theorem isSemistable (h : IsMaximalSlopeSubobject H X X') : IsSemistable H (X' : C) :=
  H.isSemistable_of_maximal_slope h.1 h.2

end IsMaximalSlopeSubobject

/-- `(5.1)`: a nonzero object `X` is semistable if and only if `⊤ : Subobject X` is of maximal
slope. -/
theorem isSemistable_iff_isMaximalSlopeSubobject_top (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) : IsSemistable H X ↔ IsMaximalSlopeSubobject H X ⊤ := by
  have htop_ne : (⊤ : Subobject X) ≠ ⊥ := fun h0 ↦
    hX (IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot (⊤ : Subobject X)).mpr h0)
      (asIso (⊤ : Subobject X).arrow).symm)
  have htop_slope : H.slope ((⊤ : Subobject X) : C) = H.slope X :=
    H.slope_of_iso (asIso (⊤ : Subobject X).arrow)
  refine ⟨fun hss ↦ ⟨htop_ne, fun Z hZ ↦ ?_⟩, fun hmax ↦ ?_⟩
  · rw [htop_slope]
    exact H.slope_le_of_isSemistable hss Z hZ
  · refine ⟨hX, fun Z hZ _ ↦ ?_⟩
    rw [← htop_slope]
    exact hmax.2 Z hZ

private theorem maximalSlope_sup_and_inf_aux (H : HNCategoryData E D F V) {X : C}
    {X' X'' : Subobject X} (h₁ : IsMaximalSlopeSubobject H X X')
    (h₂ : IsMaximalSlopeSubobject H X X'') :
    IsMaximalSlopeSubobject H X (H.supSubobj X' X'') ∧
      (H.infSubobj X' X'' ≠ ⊥ → IsMaximalSlopeSubobject H X (H.infSubobj X' X'')) := by
  let U := H.supSubobj X' X''
  let I := H.infSubobj X' X''
  have hU_ne : U ≠ ⊥ := fun h0 ↦ h₁.1 (le_bot_iff.mp (h0 ▸ H.le_supSubobj_left X' X''))
  have hU_le₁ : H.slope (U : C) ≤ H.slope (X' : C) := h₁.2 U hU_ne
  have hU_le₂ : H.slope (U : C) ≤ H.slope (X'' : C) := h₂.2 U hU_ne
  have hslope_eq : H.slope (X' : C) = H.slope (X'' : C) :=
    h₁.slope_eq_of_isMaximalSlopeSubobject h₂
  have hI_strict : IsStrictSubobject E I :=
    H.isStrictSubobject_inf h₁.isStrictSubobject h₂.isStrictSubobject
  have hinf₁ : E.IsInflation (Subobject.ofLE I X' (H.infSubobj_le_left X' X'')) :=
    H.isInflation_ofLE_of_isStrictSubobject (H.infSubobj_le_left X' X'') hI_strict
  obtain ⟨Q₁, p₁, hz₁, hc₁⟩ := (ConflationClass.isInflation_iff E.toConflationClass _).mp hinf₁
  have hinf₂ : E.IsInflation (Subobject.ofLE X'' U (H.le_supSubobj_right X' X'')) :=
    H.isInflation_ofLE_of_isStrictSubobject (H.le_supSubobj_right X' X'') h₂.isStrictSubobject
  obtain ⟨Q₂, p₂, hz₂, hc₂⟩ := (ConflationClass.isInflation_iff E.toConflationClass _).mp hinf₂
  have : IsIso (H.secondIsoMap X' X'' hc₁ hc₂) := H.isIso_secondIsoMap X' X'' hc₁ hc₂
  let isoQ : Q₁ ≅ Q₂ := asIso (H.secondIsoMap X' X'' hc₁ hc₂)
  have hU_slope : H.slope (U : C) = H.slope (X' : C) := by
    by_cases hQ₂_zero : IsZero Q₂
    · have : IsIso (Subobject.ofLE X'' U (H.le_supSubobj_right X' X'')) :=
        HNCategoryData.isIso_f_of_conflation_of_isZero_X₃ hc₂ hQ₂_zero
      exact (H.slope_of_iso (asIso (Subobject.ofLE X'' U
        (H.le_supSubobj_right X' X'')))).symm.trans hslope_eq.symm
    · have hQ₁_ne : ¬ IsZero Q₁ := fun hQ₁ ↦ hQ₂_zero (IsZero.of_iso hQ₁ isoQ.symm)
      have hX'_le_Q₁ : H.slope (X' : C) ≤ H.slope Q₁ := by
        by_cases hI_zero : IsZero (I : C)
        · have : IsIso p₁ := HNCategoryData.isIso_g_of_conflation_of_isZero_X₁ hc₁ hI_zero
          exact (H.slope_of_iso (asIso p₁)).le
        · exact (H.slope_le_middle_iff_middle_le_right hc₁ hI_zero hQ₁_ne).mp
            (by
              rw [← slope_restrictSubobject H (H.infSubobj_le_left X' X'')]
              exact H.slope_le_of_isSemistable h₁.isSemistable
                (restrictSubobject (H.infSubobj_le_left X' X''))
                ((restrictSubobject_ne_bot_iff _).mpr
                  (fun h0 ↦ hI_zero ((HNCategoryData.isZero_coe_iff_eq_bot I).mpr h0))))
      have hQ₂_le_U : H.slope Q₂ ≤ H.slope (U : C) := by
        rcases H.slope_conflation_trichotomy hc₂ h₂.not_isZero_coe hQ₂_zero with
          ⟨h12, _⟩ | ⟨h32, _⟩ | ⟨_, h23⟩
        · exact absurd h12 hU_le₂.not_gt
        · exact h32.le
        · exact h23.ge
      exact le_antisymm hU_le₁ (hX'_le_Q₁.trans ((H.slope_of_iso isoQ).le.trans hQ₂_le_U))
  refine ⟨⟨hU_ne, fun Z hZ ↦ (h₁.2 Z hZ).trans hU_slope.ge⟩, fun hI_ne ↦ ?_⟩
  have hI_notZero : ¬ IsZero (I : C) := HNCategoryData.not_isZero_coe_of_ne_bot hI_ne
  have hI_slope : H.slope (I : C) = H.slope (X' : C) := by
    by_cases hQ₁_zero : IsZero Q₁
    · have : IsIso (Subobject.ofLE I X' (H.infSubobj_le_left X' X'')) :=
        HNCategoryData.isIso_f_of_conflation_of_isZero_X₃ hc₁ hQ₁_zero
      exact H.slope_of_iso (asIso (Subobject.ofLE I X' (H.infSubobj_le_left X' X'')))
    · have hQ₂_ne : ¬ IsZero Q₂ := fun hQ₂ ↦ hQ₁_zero (IsZero.of_iso hQ₂ isoQ)
      have hU_eq_X'' : H.slope (U : C) = H.slope (X'' : C) := hU_slope.trans hslope_eq
      have hQ₂_eq_U : H.slope (U : C) = H.slope Q₂ :=
        (H.slope_eq_middle_iff_middle_eq_right hc₂ h₂.not_isZero_coe hQ₂_ne).mp hU_eq_X''.symm
      have hX'_eq_Q₁ : H.slope (X' : C) = H.slope Q₁ :=
        hU_slope.symm.trans (hQ₂_eq_U.trans (H.slope_of_iso isoQ.symm))
      exact (H.slope_eq_middle_iff_middle_eq_right hc₁ hI_notZero hQ₁_zero).mpr hX'_eq_Q₁
  exact ⟨hI_ne, fun Z hZ ↦ (h₁.2 Z hZ).trans hI_slope.ge⟩

/-- Proposition `(5.2)` (sum closure): if `X', X'' : Subobject X` have maximal slope, then so
does `X' + X''`. -/
theorem IsMaximalSlopeSubobject.sup {H : HNCategoryData E D F V} {X : C} {X' X'' : Subobject X}
    (h₁ : IsMaximalSlopeSubobject H X X') (h₂ : IsMaximalSlopeSubobject H X X'') :
    IsMaximalSlopeSubobject H X (H.supSubobj X' X'') :=
  (maximalSlope_sup_and_inf_aux H h₁ h₂).1

/-- Proposition `(5.2)` (intersection closure): if `X', X'' : Subobject X` have maximal slope
and `X' ∩ X'' ≠ ⊥`, then `X' ∩ X''` also has maximal slope. -/
theorem IsMaximalSlopeSubobject.inf {H : HNCategoryData E D F V} {X : C} {X' X'' : Subobject X}
    (h₁ : IsMaximalSlopeSubobject H X X') (h₂ : IsMaximalSlopeSubobject H X X'')
    (hne : H.infSubobj X' X'' ≠ ⊥) :
    IsMaximalSlopeSubobject H X (H.infSubobj X' X'') :=
  (maximalSlope_sup_and_inf_aux H h₁ h₂).2 hne

/-- Proposition `(5.2)` (uniqueness of greatest maximal-slope subobject): if `X` admits any
subobject of maximal slope, then it admits a unique greatest subobject of maximal slope. -/
theorem exists_greatest_isMaximalSlopeSubobject_of_nonempty (H : HNCategoryData E D F V) (X : C)
    (hne : {Z : Subobject X | IsMaximalSlopeSubobject H X Z}.Nonempty) :
    ∃! M : Subobject X, IsGreatest {Z : Subobject X | IsMaximalSlopeSubobject H X Z} M := by
  let 𝒮 : Set (Subobject (F.obj X)) :=
    (fun s : StrictSubobject E X ↦ H.mapStrictSubobject s) ''
      {s : StrictSubobject E X | IsMaximalSlopeSubobject H X s.1}
  have h𝒮_ne : 𝒮.Nonempty := by
    obtain ⟨Z₀, hZ₀⟩ := hne
    exact ⟨H.mapStrictSubobject ⟨Z₀, hZ₀.isStrictSubobject⟩,
      ⟨⟨Z₀, hZ₀.isStrictSubobject⟩, hZ₀, rfl⟩⟩
  have h𝒮_sup : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ⊔ B ∈ 𝒮 := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    have hU : IsMaximalSlopeSubobject H X (H.supSubobj s₁.1 s₂.1) := hs₁.sup hs₂
    let sU : StrictSubobject E X := ⟨H.supSubobj s₁.1 s₂.1, hU.isStrictSubobject⟩
    have hmap_sup : H.mapStrictSubobject sU =
        H.mapStrictSubobject s₁ ⊔ H.mapStrictSubobject s₂ := by
      refine le_antisymm ?_ (sup_le ?_ ?_)
      · let sSup : StrictSubobject E X :=
          (H.strictSubobjectOrderIso X).symm (H.mapStrictSubobject s₁ ⊔ H.mapStrictSubobject s₂)
        have h1 : s₁ ≤ sSup :=
          (H.strictSubobjectOrderIso X).le_iff_le.mp (by simp [sSup])
        have h2 : s₂ ≤ sSup :=
          (H.strictSubobjectOrderIso X).le_iff_le.mp (by simp [sSup])
        have hU_le : sU ≤ sSup := H.supSubobj_le h1 h2
        simpa [sSup] using (H.strictSubobjectOrderIso X).monotone hU_le
      · exact (H.strictSubobjectOrderIso X).monotone (H.le_supSubobj_left s₁.1 s₂.1)
      · exact (H.strictSubobjectOrderIso X).monotone (H.le_supSubobj_right s₁.1 s₂.1)
    exact ⟨sU, hU, hmap_sup⟩
  obtain ⟨M₀, ⟨sM, hsM, rfl⟩, hM_max⟩ := H.exists_greatest_of_sup_closed 𝒮 h𝒮_ne h𝒮_sup
  refine ⟨sM.1, ⟨hsM, fun Z hZ ↦ ?_⟩, fun M' hM' ↦ hM'.unique ⟨hsM, fun Z hZ ↦ ?_⟩⟩
  · exact (H.strictSubobjectOrderIso X).le_iff_le.mp
      (hM_max ⟨⟨Z, hZ.isStrictSubobject⟩, hZ, rfl⟩)
  · exact (H.strictSubobjectOrderIso X).le_iff_le.mp
      (hM_max ⟨⟨Z, hZ.isStrictSubobject⟩, hZ, rfl⟩)

end MaximalSlopeSubobjects

/-! ### Sections 5.3–5.4: Condition `(5.3.1)` and Proposition `(5.4)` -/

section StrictSlopeDrop

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V]

/-- `(5.3.1)`: a nonzero subobject `X' : Subobject X` satisfies the strict slope-drop condition
if every subobject `X'' : Subobject X` properly containing `X'` has `μ(X'') < μ(X')`. -/
def SatisfiesStrictSlopeDrop (H : HNCategoryData E D F V) (X : C) (X' : Subobject X) : Prop :=
  X' ≠ ⊥ ∧ ∀ X'' : Subobject X, X' < X'' → H.slope (X'' : C) < H.slope (X' : C)

theorem satisfiesStrictSlopeDrop_def (H : HNCategoryData E D F V) (X : C) (X' : Subobject X) :
    SatisfiesStrictSlopeDrop H X X' =
      (X' ≠ ⊥ ∧ ∀ X'' : Subobject X, X' < X'' → H.slope (X'' : C) < H.slope (X' : C)) := rfl

theorem satisfiesStrictSlopeDrop_iff (H : HNCategoryData E D F V) (X : C) (X' : Subobject X) :
    SatisfiesStrictSlopeDrop H X X' ↔
      X' ≠ ⊥ ∧ ∀ X'' : Subobject X, X' < X'' → H.slope (X'' : C) < H.slope (X' : C) := Iff.rfl

/-- `(5.3)`: any subobject satisfying `(5.3.1)` is strict (by `(4.1)`). -/
theorem SatisfiesStrictSlopeDrop.isStrictSubobject {H : HNCategoryData E D F V} {X : C}
    {X' : Subobject X} (h : SatisfiesStrictSlopeDrop H X X') : IsStrictSubobject E X' := by
  have heq : X' = (H.saturation X').1 :=
    eq_of_le_of_not_lt (H.le_saturation X') fun hlt ↦
      (h.2 (H.saturation X').1 hlt).not_ge (H.slope_le_slope_saturation X' h.1)
  rw [heq]
  exact (H.saturation X').2

/-- `(5.3)`: condition `(5.3.1)` can be checked on strict subobjects `X''` properly containing
`X'`. -/
theorem satisfiesStrictSlopeDrop_iff_forall_strict (H : HNCategoryData E D F V) {X : C}
    (X' : Subobject X) :
    SatisfiesStrictSlopeDrop H X X' ↔
      X' ≠ ⊥ ∧ ∀ s : StrictSubobject E X, X' < s.1 → H.slope (s.1 : C) < H.slope (X' : C) := by
  refine ⟨fun h ↦ ⟨h.1, fun s hlt ↦ h.2 s.1 hlt⟩, fun ⟨hbot, hstrict⟩ ↦ ⟨hbot, fun X'' hlt ↦ ?_⟩⟩
  have hX''_ne : X'' ≠ ⊥ := ne_bot_of_gt (lt_of_le_of_lt bot_le hlt)
  have hlt_sat : X' < (H.saturation X'').1 := lt_of_lt_of_le hlt (H.le_saturation X'')
  exact lt_of_le_of_lt (H.slope_le_slope_saturation X'' hX''_ne)
    (hstrict (H.saturation X'') hlt_sat)

/-- Proposition `(5.4)`: if `s₁, s₂` are nonzero strict subobjects of `X`, `s₁` satisfies
`(5.3.1)`, `s₂` is semistable, and `¬ s₂.1 ≤ s₁.1`, then `μ(s₂) < μ(s₁)`. -/
theorem slope_lt_of_satisfiesStrictSlopeDrop_of_not_le (H : HNCategoryData E D F V) {X : C}
    (s₁ s₂ : StrictSubobject E X) (hs₁_bot : s₁.1 ≠ ⊥)
    (hdrop : SatisfiesStrictSlopeDrop H X s₁.1) (hss₂ : IsSemistable H (s₂.1 : C))
    (hnle : ¬ s₂.1 ≤ s₁.1) :
    H.slope (s₂.1 : C) < H.slope (s₁.1 : C) := by
  let f : (s₂.1 : C) ⟶ s₁.quotObj := s₂.1.arrow ≫ s₁.quotπ
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hpair := E.isKernelCokernelPair _ s₁.conflation
    exact hnle (Subobject.le_of_comm (hpair.lift s₂.1.arrow hf0) (hpair.lift_f s₂.1.arrow hf0))
  let _ := H.hasKernel f
  let _ := H.hasImage f
  have himg_ne : ¬ IsZero (Limits.image f) := by
    intro hz
    apply hf_ne
    rw [← Limits.image.fac f, hz.eq_of_src (Limits.image.ι f) 0, comp_zero]
  have hs₂_le_img : H.slope (s₂.1 : C) ≤ H.slope (Limits.image f) := by
    have hconf := H.conflation_kernel_factorThruImage f
    dsimp only at hconf
    by_cases hker_zero : IsZero (kernel f)
    · have : IsIso (Limits.factorThruImage f) :=
        HNCategoryData.isIso_g_of_conflation_of_isZero_X₁ hconf hker_zero
      exact (H.slope_of_iso (asIso (Limits.factorThruImage f))).le
    · let K : Subobject (s₂.1 : C) := Subobject.mk (kernel.ι f)
      have hK_bot : K ≠ ⊥ := fun h0 ↦ hker_zero
        (IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot K).mpr h0)
          (Subobject.underlyingIso (kernel.ι f)).symm)
      have hK_le : H.slope (kernel f) ≤ H.slope (s₂.1 : C) := by
        rw [← H.slope_of_iso (Subobject.underlyingIso (kernel.ι f))]
        exact H.slope_le_of_isSemistable hss₂ K hK_bot
      exact (H.slope_le_middle_iff_middle_le_right hconf hker_zero himg_ne).mp hK_le
  let I : Subobject s₁.quotObj := Subobject.mk (Limits.image.ι f)
  have hI_bot : I ≠ ⊥ := fun h0 ↦ himg_ne
    (IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot I).mpr h0)
      (Subobject.underlyingIso (Limits.image.ι f)).symm)
  let Isat : StrictSubobject E s₁.quotObj := H.saturation I
  have hIsat_bot : Isat.1 ≠ ⊥ := fun h0 ↦ hI_bot (le_bot_iff.mp (h0 ▸ H.le_saturation I))
  have himg_le_sat : H.slope (Limits.image f) ≤ H.slope (Isat.1 : C) := by
    rw [← H.slope_of_iso (Subobject.underlyingIso (Limits.image.ι f))]
    exact H.slope_le_slope_saturation I hI_bot
  let X₃ : StrictSubobject E X := preimageStrictSubobj s₁ Isat
  have hs₁_lt_X₃ : s₁.1 < X₃.1 := H.lt_preimageStrictSubobj_of_ne_bot s₁ Isat hIsat_bot
  have hX₃_lt_s₁ : H.slope (X₃.1 : C) < H.slope (s₁.1 : C) := hdrop.2 X₃.1 hs₁_lt_X₃
  obtain ⟨β, p, hz, _, _, _, hconf₃, _, _⟩ := preimageStrictSubobj_conflation s₁ Isat
  have hsat_lt_X₃ : H.slope (Isat.1 : C) < H.slope (X₃.1 : C) := by
    rcases H.slope_conflation_trichotomy hconf₃
      (HNCategoryData.not_isZero_coe_of_ne_bot hs₁_bot)
      (HNCategoryData.not_isZero_coe_of_ne_bot hIsat_bot) with
      ⟨h12, _⟩ | ⟨h32, _⟩ | ⟨h12, _⟩
    · exact absurd h12 hX₃_lt_s₁.not_gt
    · exact h32
    · exact absurd h12 hX₃_lt_s₁.ne'
  exact lt_of_le_of_lt (hs₂_le_img.trans himg_le_sat) (hsat_lt_X₃.trans hX₃_lt_s₁)

end StrictSlopeDrop

/-! ### Sections 5.5–5.7: Strongly Contradicting Semistability (`IsSCSS`) and Existence -/

section SCSS

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V]

/-- `(5.5)`–`(5.6)`: a subobject `X' : Subobject X` is the *SCSS* (strongly contradicting
semistability) for `X` if it is the final (greatest) subobject of `X` of maximal slope. -/
def IsSCSS (H : HNCategoryData E D F V) (X : C) (X' : Subobject X) : Prop :=
  IsGreatest {Z : Subobject X | IsMaximalSlopeSubobject H X Z} X'

theorem isSCSS_def (H : HNCategoryData E D F V) (X : C) (X' : Subobject X) :
    IsSCSS H X X' = IsGreatest {Z : Subobject X | IsMaximalSlopeSubobject H X Z} X' := rfl

theorem isSCSS_iff (H : HNCategoryData E D F V) (X : C) (X' : Subobject X) :
    IsSCSS H X X' ↔ IsGreatest {Z : Subobject X | IsMaximalSlopeSubobject H X Z} X' := Iff.rfl

namespace IsSCSS

variable {H : HNCategoryData E D F V} {X : C} {X' X'' : Subobject X}

theorem unique (h₁ : IsSCSS H X X') (h₂ : IsSCSS H X X'') : X' = X'' :=
  IsGreatest.unique h₁ h₂

theorem isMaximalSlopeSubobject (h : IsSCSS H X X') : IsMaximalSlopeSubobject H X X' :=
  h.1

theorem ne_bot (h : IsSCSS H X X') : X' ≠ ⊥ :=
  h.1.1

theorem isStrictSubobject (h : IsSCSS H X X') : IsStrictSubobject E X' :=
  h.1.isStrictSubobject

theorem isSemistable (h : IsSCSS H X X') : IsSemistable H (X' : C) :=
  h.1.isSemistable

end IsSCSS

private theorem isMaximalSlope_of_drop_and_semistable (H : HNCategoryData E D F V) {X : C}
    {X' : Subobject X} (hdrop : SatisfiesStrictSlopeDrop H X X')
    (hss : IsSemistable H (X' : C)) :
    IsMaximalSlopeSubobject H X X' := by
  refine ⟨hdrop.1, fun X'' hX''_bot ↦ ?_⟩
  let s'' := H.saturation X''
  have hs''_bot : s''.1 ≠ ⊥ := fun h0 ↦ hX''_bot (le_bot_iff.mp (h0 ▸ H.le_saturation X''))
  let U := H.supSubobj s''.1 X'
  let I := H.infSubobj s''.1 X'
  have hX'_le_U : X' ≤ U := H.le_supSubobj_right s''.1 X'
  refine (H.slope_le_slope_saturation X'' hX''_bot).trans ?_
  rcases eq_or_lt_of_le hX'_le_U with heq | hlt
  · have hs''_le_X' : s''.1 ≤ X' := (H.le_supSubobj_left s''.1 X').trans heq.symm.le
    rw [← slope_restrictSubobject H hs''_le_X']
    exact H.slope_le_of_isSemistable hss (restrictSubobject hs''_le_X')
      ((restrictSubobject_ne_bot_iff hs''_le_X').mpr hs''_bot)
  · have hU_lt : H.slope (U : C) < H.slope (X' : C) := hdrop.2 U hlt
    have hX'_strict : IsStrictSubobject E X' := hdrop.isStrictSubobject
    have hI_strict : IsStrictSubobject E I := H.isStrictSubobject_inf s''.2 hX'_strict
    have hinf₁ : E.IsInflation (Subobject.ofLE I s''.1 (H.infSubobj_le_left s''.1 X')) :=
      H.isInflation_ofLE_of_isStrictSubobject (H.infSubobj_le_left s''.1 X') hI_strict
    obtain ⟨Q₁, p₁, hz₁, hc₁⟩ :=
      (ConflationClass.isInflation_iff E.toConflationClass _).mp hinf₁
    have hinf₂ : E.IsInflation (Subobject.ofLE X' U (H.le_supSubobj_right s''.1 X')) :=
      H.isInflation_ofLE_of_isStrictSubobject (H.le_supSubobj_right s''.1 X') hX'_strict
    obtain ⟨Q₂, p₂, hz₂, hc₂⟩ :=
      (ConflationClass.isInflation_iff E.toConflationClass _).mp hinf₂
    have : IsIso (H.secondIsoMap s''.1 X' hc₁ hc₂) := H.isIso_secondIsoMap s''.1 X' hc₁ hc₂
    let isoQ : Q₁ ≅ Q₂ := asIso (H.secondIsoMap s''.1 X' hc₁ hc₂)
    have hQ₂_ne : ¬ IsZero Q₂ := by
      intro hQ₂
      have : IsIso (Subobject.ofLE X' U (H.le_supSubobj_right s''.1 X')) :=
        HNCategoryData.isIso_f_of_conflation_of_isZero_X₃ hc₂ hQ₂
      exact hlt.ne (Subobject.eq_of_comm
        (asIso (Subobject.ofLE X' U (H.le_supSubobj_right s''.1 X'))) (Subobject.ofLE_arrow _))
    have hQ₂_lt : H.slope Q₂ < H.slope (U : C) := by
      rcases H.slope_conflation_trichotomy hc₂
        (HNCategoryData.not_isZero_coe_of_ne_bot hdrop.1) hQ₂_ne with
        ⟨h12, _⟩ | ⟨h32, _⟩ | ⟨h12, _⟩
      · exact absurd h12 hU_lt.not_gt
      · exact h32
      · exact absurd h12 hU_lt.ne'
    have hQ₁_lt : H.slope Q₁ < H.slope (X' : C) := by
      rw [H.slope_of_iso isoQ]
      exact hQ₂_lt.trans hU_lt
    by_cases hI_zero : IsZero (I : C)
    · have : IsIso p₁ := HNCategoryData.isIso_g_of_conflation_of_isZero_X₁ hc₁ hI_zero
      rw [H.slope_of_iso (asIso p₁)]
      exact hQ₁_lt.le
    · have hI_le : H.slope (I : C) ≤ H.slope (X' : C) := by
        rw [← slope_restrictSubobject H (H.infSubobj_le_right s''.1 X')]
        exact H.slope_le_of_isSemistable hss (restrictSubobject (H.infSubobj_le_right s''.1 X'))
          ((restrictSubobject_ne_bot_iff _).mpr
            (fun h0 ↦ hI_zero ((HNCategoryData.isZero_coe_iff_eq_bot I).mpr h0)))
      have hQ₁_ne : ¬ IsZero Q₁ := fun hQ₁ ↦ hQ₂_ne (IsZero.of_iso hQ₁ isoQ.symm)
      rcases H.slope_conflation_trichotomy hc₁ hI_zero hQ₁_ne with
        ⟨_, h23⟩ | ⟨_, h21⟩ | ⟨h12, _⟩
      · exact (h23.trans hQ₁_lt).le
      · exact h21.le.trans hI_le
      · exact h12.symm.le.trans hI_le

/-- Proposition `(5.5)` `(b) ↔ (c)`: `X'` is the SCSS for `X` if and only if `X'` satisfies
`(5.3.1)` and is of maximal slope. -/
theorem isSCSS_iff_satisfiesStrictSlopeDrop_and_isMaximalSlopeSubobject
    (H : HNCategoryData E D F V) (X : C) (X' : Subobject X) :
    IsSCSS H X X' ↔ SatisfiesStrictSlopeDrop H X X' ∧ IsMaximalSlopeSubobject H X X' := by
  refine ⟨fun hscss ↦ ⟨⟨hscss.1.1, fun X'' hlt ↦ ?_⟩, hscss.1⟩,
    fun ⟨hdrop, hmax⟩ ↦ ⟨hmax, fun Z hZ ↦ ?_⟩⟩
  · have hX''_bot : X'' ≠ ⊥ := ne_bot_of_gt (lt_of_le_of_lt bot_le hlt)
    refine lt_of_le_of_ne (hscss.1.2 X'' hX''_bot) fun heq ↦ hlt.not_ge (hscss.2 ?_)
    refine ⟨hX''_bot, fun Y hY ↦ ?_⟩
    rw [heq]
    exact hscss.1.2 Y hY
  · by_contra hnle
    have hlt := slope_lt_of_satisfiesStrictSlopeDrop_of_not_le H
      ⟨X', hmax.isStrictSubobject⟩ ⟨Z, hZ.isStrictSubobject⟩
      hmax.1 hdrop hZ.isSemistable hnle
    exact hlt.ne (hZ.slope_eq_of_isMaximalSlopeSubobject hmax)

/-- Proposition `(5.5)` `(a) ↔ (c)`: `X'` is the SCSS for `X` if and only if `X'` satisfies
`(5.3.1)` and is semistable. -/
theorem isSCSS_iff_satisfiesStrictSlopeDrop_and_isSemistable
    (H : HNCategoryData E D F V) (X : C) (X' : Subobject X) :
    IsSCSS H X X' ↔ SatisfiesStrictSlopeDrop H X X' ∧ IsSemistable H (X' : C) := by
  rw [isSCSS_iff_satisfiesStrictSlopeDrop_and_isMaximalSlopeSubobject]
  exact ⟨fun ⟨hdrop, hmax⟩ ↦ ⟨hdrop, hmax.isSemistable⟩,
    fun ⟨hdrop, hss⟩ ↦ ⟨hdrop, isMaximalSlope_of_drop_and_semistable H hdrop hss⟩⟩

theorem IsSCSS.satisfiesStrictSlopeDrop {H : HNCategoryData E D F V} {X : C} {X' : Subobject X}
    (h : IsSCSS H X X') : SatisfiesStrictSlopeDrop H X X' :=
  ((isSCSS_iff_satisfiesStrictSlopeDrop_and_isMaximalSlopeSubobject H X X').mp h).1

/-- `(5.6)`: a nonzero object `X` is semistable if and only if `⊤ : Subobject X` is the SCSS
for `X`. -/
theorem isSemistable_iff_isSCSS_top (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X) :
    IsSemistable H X ↔ IsSCSS H X ⊤ := by
  rw [isSemistable_iff_isMaximalSlopeSubobject_top H hX]
  exact ⟨fun hmax ↦ ⟨hmax, fun _ _ ↦ le_top⟩, fun hscss ↦ hscss.1⟩

private theorem exists_isSCSS_le_of_slope_ge (H : HNCategoryData E D F V) {X : C}
    {Y : StrictSubobject E X} (hY_bot : Y.1 ≠ ⊥) (hY_slope : H.slope X < H.slope (Y.1 : C))
    (hY_rk_max : ∀ Z : Subobject X, Z ≠ ⊥ → H.slope X < H.slope (Z : C) →
      H.objRank (Z : C) ≤ H.objRank (Y.1 : C))
    {Y'_in_Y : Subobject (Y.1 : C)} (hY'_scss : IsSCSS H (Y.1 : C) Y'_in_Y)
    {s' : StrictSubobject E X} (hs'_bot : s'.1 ≠ ⊥)
    (hs'_slope : H.slope ((extendSubobject Y.1 Y'_in_Y : Subobject X) : C) ≤ H.slope (s'.1 : C)) :
    s'.1 ≤ extendSubobject Y.1 Y'_in_Y := by
  let X' := s'.1
  let U := H.supSubobj Y.1 X'
  let I := H.infSubobj Y.1 X'
  have hY'_slope : H.slope ((extendSubobject Y.1 Y'_in_Y : Subobject X) : C) =
      H.slope (Y'_in_Y : C) := slope_extendSubobject H Y.1 Y'_in_Y
  have hY_le_Y' :
      H.slope (Y.1 : C) ≤ H.slope ((extendSubobject Y.1 Y'_in_Y : Subobject X) : C) := by
    rw [hY'_slope, ← H.slope_of_iso (asIso (⊤ : Subobject (Y.1 : C)).arrow)]
    have htop_ne : (⊤ : Subobject (Y.1 : C)) ≠ ⊥ := fun h0 ↦
      HNCategoryData.not_isZero_coe_of_ne_bot hY_bot
        (IsZero.of_iso ((HNCategoryData.isZero_coe_iff_eq_bot (⊤ : Subobject (Y.1 : C))).mpr h0)
          (asIso (⊤ : Subobject (Y.1 : C)).arrow).symm)
    exact hY'_scss.1.2 ⊤ htop_ne
  have hU_bot : U ≠ ⊥ := fun h0 ↦ hY_bot (le_bot_iff.mp (h0 ▸ H.le_supSubobj_left Y.1 X'))
  have hU_ne : ¬ IsZero (U : C) := HNCategoryData.not_isZero_coe_of_ne_bot hU_bot
  have hY_le_X' : H.slope (Y.1 : C) ≤ H.slope (X' : C) := hY_le_Y'.trans hs'_slope
  have hconf_sup := H.conflation_inf_biprod_sup Y.1 X'
  have hrk_add : H.objRank (I : C) + H.objRank (U : C) =
      H.objRank (Y.1 : C) + H.objRank (X' : C) :=
    (H.objRank_add_of_conflation hconf_sup).symm.trans
      (H.objRank_add_of_conflation (E.conflation_biprodShortComplex (Y.1 : C) (X' : C)))
  have hdeg_add : H.deg (I : C) + H.deg (U : C) =
      H.deg (Y.1 : C) + H.deg (X' : C) :=
    (H.deg_add_of_conflation hconf_sup).symm.trans
      (H.deg_add_of_conflation (E.conflation_biprodShortComplex (Y.1 : C) (X' : C)))
  have hY_le_U : H.slope (Y.1 : C) ≤ H.slope (U : C) := by
    have hwU : (0 : ℚ) < (H.objRank (U : C) : ℚ) := Nat.cast_pos.mpr (H.objRank_pos hU_ne)
    have hzero_smul : ∀ Z : C, (H.objRank Z : ℚ) • H.slope Z =
        SlopeSpace.ofVal V (H.deg Z) := fun Z ↦ by
      by_cases hZ : IsZero Z
      · simp [H.objRank_zero_of_isZero hZ, H.deg_zero_of_isZero hZ]
      · exact H.objRank_smul_slope hZ
    have hdeg_q : (H.objRank (I : C) : ℚ) • H.slope (I : C) +
        (H.objRank (U : C) : ℚ) • H.slope (U : C) =
        (H.objRank (Y.1 : C) : ℚ) • H.slope (Y.1 : C) +
        (H.objRank (X' : C) : ℚ) • H.slope (X' : C) := by
      rw [hzero_smul, hzero_smul, hzero_smul, hzero_smul, ← SlopeSpace.ofVal_add,
        ← SlopeSpace.ofVal_add, hdeg_add]
    have hrk_q : (H.objRank (I : C) : ℚ) + (H.objRank (U : C) : ℚ) =
        (H.objRank (Y.1 : C) : ℚ) + (H.objRank (X' : C) : ℚ) := by
      exact_mod_cast hrk_add
    have hbal : (H.objRank (U : C) : ℚ) • (H.slope (U : C) - H.slope (Y.1 : C)) =
        (H.objRank (X' : C) : ℚ) • (H.slope (X' : C) - H.slope (Y.1 : C)) -
          (H.objRank (I : C) : ℚ) • (H.slope (I : C) - H.slope (Y.1 : C)) := by
      simp only [smul_sub]
      calc
        (H.objRank (U : C) : ℚ) • H.slope (U : C) - (H.objRank (U : C) : ℚ) • H.slope (Y.1 : C)
          = ((H.objRank (I : C) : ℚ) • H.slope (I : C) +
              (H.objRank (U : C) : ℚ) • H.slope (U : C)) -
            (H.objRank (I : C) : ℚ) • H.slope (I : C) -
            (((H.objRank (I : C) : ℚ) + (H.objRank (U : C) : ℚ)) • H.slope (Y.1 : C) -
              (H.objRank (I : C) : ℚ) • H.slope (Y.1 : C)) := by rw [add_smul]; abel
        _ = ((H.objRank (Y.1 : C) : ℚ) • H.slope (Y.1 : C) +
              (H.objRank (X' : C) : ℚ) • H.slope (X' : C)) -
            (H.objRank (I : C) : ℚ) • H.slope (I : C) -
            (((H.objRank (Y.1 : C) : ℚ) + (H.objRank (X' : C) : ℚ)) • H.slope (Y.1 : C) -
              (H.objRank (I : C) : ℚ) • H.slope (Y.1 : C)) := by rw [hdeg_q, hrk_q]
        _ = (H.objRank (X' : C) : ℚ) • H.slope (X' : C) -
              (H.objRank (X' : C) : ℚ) • H.slope (Y.1 : C) -
              ((H.objRank (I : C) : ℚ) • H.slope (I : C) -
                (H.objRank (I : C) : ℚ) • H.slope (Y.1 : C)) := by rw [add_smul]; abel
    have hnonneg : (0 : SlopeSpace V) ≤
        (H.objRank (U : C) : ℚ) • (H.slope (U : C) - H.slope (Y.1 : C)) := by
      rw [hbal]
      by_cases hI_bot : I = ⊥
      · have hI0 : IsZero (I : C) := (HNCategoryData.isZero_coe_iff_eq_bot I).mpr hI_bot
        rw [H.objRank_zero_of_isZero hI0, Nat.cast_zero, zero_smul, sub_zero]
        exact smul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hY_le_X')
      · have hI_le_X' : H.slope (I : C) ≤ H.slope (X' : C) := by
          change H.slope ((H.infSubobj Y.1 X' : Subobject X) : C) ≤ H.slope (X' : C)
          rw [← slope_restrictSubobject H (H.infSubobj_le_left Y.1 X')]
          exact (hY'_scss.1.2 (restrictSubobject (H.infSubobj_le_left Y.1 X'))
            ((restrictSubobject_ne_bot_iff _).mpr hI_bot)).trans
            (hY'_slope.symm.trans_le hs'_slope)
        obtain ⟨_, _, _, hc⟩ := (ConflationClass.isInflation_iff E.toConflationClass _).mp
          (H.isInflation_ofLE_of_isStrictSubobject (H.infSubobj_le_right Y.1 X')
            (H.isStrictSubobject_inf Y.2 s'.2))
        have hadd := H.objRank_add_of_conflation hc
        dsimp at hadd
        have hrk_I_le : H.objRank (I : C) ≤ H.objRank (X' : C) := by
          change H.objRank ((H.infSubobj Y.1 X' : Subobject X) : C) ≤ _
          omega
        exact sub_nonneg.mpr ((smul_le_smul_of_nonneg_left (sub_le_sub_right hI_le_X' _)
          (Nat.cast_nonneg _)).trans (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hrk_I_le)
            (sub_nonneg.mpr hY_le_X')))
    by_contra hlt_U
    push Not at hlt_U
    exact not_lt_of_ge hnonneg (smul_neg_of_pos_of_neg hwU (sub_neg.mpr hlt_U))
  have hU_rk_le : H.objRank (U : C) ≤ H.objRank (Y.1 : C) :=
    hY_rk_max U hU_bot (lt_of_lt_of_le hY_slope hY_le_U)
  obtain ⟨_, _, _, hcU⟩ := (ConflationClass.isInflation_iff E.toConflationClass _).mp
    (H.isInflation_ofLE_of_isStrictSubobject (H.le_supSubobj_left Y.1 X') Y.2)
  have haddU := H.objRank_add_of_conflation hcU
  dsimp at haddU
  have hsat_eq : H.saturation Y.1 = H.saturation U :=
    H.saturation_eq_of_objRank_eq (H.le_supSubobj_left Y.1 X') (by
      change H.objRank (Y.1 : C) = H.objRank ((H.supSubobj Y.1 X' : Subobject X) : C)
      have hU_rk_le' : H.objRank ((H.supSubobj Y.1 X' : Subobject X) : C) ≤ H.objRank (Y.1 : C) :=
        hU_rk_le
      omega)
  have hU_le_Y : U ≤ Y.1 := by
    have h1 := H.le_saturation U
    rwa [← hsat_eq, H.saturation_coe_strict Y] at h1
  have hX'_le_Y : X' ≤ Y.1 := (H.le_supSubobj_right Y.1 X').trans hU_le_Y
  let X'_in_Y : Subobject (Y.1 : C) := restrictSubobject hX'_le_Y
  have hX'_in_Y_le : X'_in_Y ≤ Y'_in_Y := hY'_scss.2
    ⟨(restrictSubobject_ne_bot_iff hX'_le_Y).mpr hs'_bot, fun Z hZ ↦ by
      dsimp only [X'_in_Y]
      rw [slope_restrictSubobject H hX'_le_Y]
      exact (hY'_scss.1.2 Z hZ).trans (hY'_slope.symm.trans_le hs'_slope)⟩
  refine Subobject.le_mk_of_comm
    ((restrictSubobjectIso hX'_le_Y).inv ≫
      Subobject.ofLE X'_in_Y Y'_in_Y hX'_in_Y_le) ?_
  rw [Category.assoc, ← Category.assoc (X'_in_Y.ofLE Y'_in_Y hX'_in_Y_le), Subobject.ofLE_arrow,
    ← Category.assoc]
  simp only [X'_in_Y, restrictSubobject, restrictSubobjectIso, Subobject.underlyingIso_arrow,
    Subobject.ofLE_arrow]
  rfl

namespace HNCategoryData

/-- Proposition `(5.7)`: every nonzero object `X : C` admits an SCSS. -/
theorem exists_isSCSS (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X) :
    ∃ X' : Subobject X, IsSCSS H X X' := by
  have hmain : ∀ (d : ℕ) (X : C), H.objRank X = d → ¬ IsZero X →
      ∃ X' : Subobject X, IsSCSS H X X' := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro X hrk hX
      by_cases hss : IsSemistable H X
      · exact ⟨⊤, (isSemistable_iff_isSCSS_top H hX).mp hss⟩
      · have hex_Y₀ : ∃ Y₀ : Subobject X, Y₀ ≠ ⊥ ∧ H.slope X < H.slope (Y₀ : C) := by
          by_contra hno
          push Not at hno
          exact hss ⟨hX, fun Z hZ _ ↦ hno Z hZ⟩
        let S_cand : Set (Subobject X) :=
          {Z : Subobject X | Z ≠ ⊥ ∧ H.slope X < H.slope (Z : C)}
        let R : Set ℕ := (fun Z : Subobject X ↦ H.objRank (Z : C)) '' S_cand
        obtain ⟨Y₀, hY₀_bot, hY₀_slope⟩ := hex_Y₀
        have hR_ne : R.Nonempty := ⟨H.objRank (Y₀ : C), Y₀, ⟨hY₀_bot, hY₀_slope⟩, rfl⟩
        have hrk_lt : ∀ Z ∈ S_cand, H.objRank (Z : C) < d := by
          rintro Z ⟨hZ_bot, hZ_slope⟩
          have hadd := H.objRank_add_of_conflation (H.saturation Z).conflation
          dsimp at hadd
          rw [H.objRank_saturation] at hadd
          refine lt_of_le_of_ne (by omega) fun heq ↦ ?_
          have hsat_top := H.saturation_eq_top_of_objRank_eq (heq.trans hrk.symm)
          have htop_slope := H.slope_of_iso (asIso (⊤ : Subobject X).arrow)
          have hslope_top : H.slope ((H.saturation Z).1 : C) = H.slope X := by
            rw [hsat_top]; exact htop_slope
          exact hZ_slope.not_ge (hslope_top ▸ H.slope_le_slope_saturation Z hZ_bot)
        have hR_bdd : BddAbove R := ⟨d, by rintro _ ⟨Z, hZ, rfl⟩; exact (hrk_lt Z hZ).le⟩
        obtain ⟨Y₁, hY₁_mem, hY₁_rk⟩ := Nat.sSup_mem hR_ne hR_bdd
        let Y : StrictSubobject E X := H.saturation Y₁
        have hY_bot : Y.1 ≠ ⊥ := fun h0 ↦ hY₁_mem.1 (le_bot_iff.mp (h0 ▸ H.le_saturation Y₁))
        have hY_slope : H.slope X < H.slope (Y.1 : C) :=
          lt_of_lt_of_le hY₁_mem.2 (H.slope_le_slope_saturation Y₁ hY₁_mem.1)
        have hY_rk_lt : H.objRank (Y.1 : C) < d := by
          rw [H.objRank_saturation]; exact hrk_lt Y₁ hY₁_mem
        have hY_rk_max : ∀ Z : Subobject X, Z ≠ ⊥ → H.slope X < H.slope (Z : C) →
            H.objRank (Z : C) ≤ H.objRank (Y.1 : C) := fun Z hZ_bot hZ_slope ↦ by
          dsimp only at hY₁_rk
          rw [H.objRank_saturation, hY₁_rk]
          exact le_csSup hR_bdd ⟨Z, ⟨hZ_bot, hZ_slope⟩, rfl⟩
        obtain ⟨Y'_in_Y, hY'_scss⟩ := ih (H.objRank (Y.1 : C)) hY_rk_lt (Y.1 : C) rfl
          (HNCategoryData.not_isZero_coe_of_ne_bot hY_bot)
        let Y' : Subobject X := extendSubobject Y.1 Y'_in_Y
        have hY'_bot : Y' ≠ ⊥ := (extendSubobject_ne_bot_iff Y.1 Y'_in_Y).mpr hY'_scss.ne_bot
        have hkey := fun s' hs'_bot hs'_slope ↦
          exists_isSCSS_le_of_slope_ge H hY_bot hY_slope hY_rk_max hY'_scss
            (s' := s') hs'_bot hs'_slope
        have hY'_max : IsMaximalSlopeSubobject H X Y' := by
          refine ⟨hY'_bot, fun Z hZ_bot ↦ (H.slope_le_slope_saturation Z hZ_bot).trans ?_⟩
          let sZ := H.saturation Z
          have hsZ_bot : sZ.1 ≠ ⊥ := fun h0 ↦ hZ_bot (le_bot_iff.mp (h0 ▸ H.le_saturation Z))
          by_cases hle : H.slope (Y' : C) ≤ H.slope (sZ.1 : C)
          · have hsZ_le_Y : sZ.1 ≤ Y.1 :=
              (hkey sZ hsZ_bot hle).trans (extendSubobject_le Y.1 Y'_in_Y)
            calc H.slope (sZ.1 : C)
                = H.slope (restrictSubobject hsZ_le_Y : C) :=
                  (slope_restrictSubobject H hsZ_le_Y).symm
              _ ≤ H.slope (Y'_in_Y : C) :=
                  hY'_scss.1.2 (restrictSubobject hsZ_le_Y)
                    ((restrictSubobject_ne_bot_iff hsZ_le_Y).mpr hsZ_bot)
              _ = H.slope (Y' : C) :=
                  (slope_extendSubobject H Y.1 Y'_in_Y).symm
          · exact le_of_not_ge hle
        exact ⟨Y', hY'_max, fun Z hZ ↦
          hkey ⟨Z, hZ.isStrictSubobject⟩ hZ.1 (hZ.2 Y' hY'_bot)⟩
  exact hmain (H.objRank X) X rfl hX

/-- Chosen SCSS `H.scss hX : StrictSubobject E X` for a nonzero object `X : C` `(5.6)`–`(5.7)`. -/
def scss (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X) : StrictSubobject E X :=
  ⟨(H.exists_isSCSS hX).choose, (H.exists_isSCSS hX).choose_spec.isStrictSubobject⟩

/-- `H.scss hX` satisfies `IsSCSS`. -/
theorem isSCSS_scss (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X) :
    IsSCSS H X (H.scss hX).1 :=
  (H.exists_isSCSS hX).choose_spec

end HNCategoryData

end SCSS

end

end Papers.arxiv_2003_11950
