module

public import Papers.arxiv_2003_11950.ExactProperties
public import TauCeti.CategoryTheory.Exact.ExtensionClosed

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Semistability, Slope Arithmetic, and the Abelian Category of Semistable Objects

Formalization of Remark `(1.4)` (slope formulation of the degree axiom) and Section 4
(`Properties of deg and μ`, items `(4.1)`–`(4.12)`) of Jonathan Pottharst,
*Harder–Narasimhan theory* (`arXiv:2003.11950v1`).

## Main declarations

- `Papers.arxiv_2003_11950.HNCategoryData.slope_le_of_isIso_map`,
  `Papers.arxiv_2003_11950.HNCategoryData.slope_eq_iff_isIso_of_isIso_map`: slope monotonicity
  and isomorphism detection along `F`-isomorphisms `(1.4)`.
- `Papers.arxiv_2003_11950.HNCategoryData.deg_le_deg_saturation`,
  `Papers.arxiv_2003_11950.HNCategoryData.deg_eq_deg_saturation_iff`,
  `Papers.arxiv_2003_11950.HNCategoryData.slope_le_slope_saturation`,
  `Papers.arxiv_2003_11950.HNCategoryData.slope_eq_slope_saturation_iff`: saturation uniquely
  maximizes degree and slope in each equivalence class `(4.1)`.
- `Papers.arxiv_2003_11950.HNCategoryData.isStrictSubobject_of_maximal_slope`: any subobject of
  maximal slope is strict `(4.2)`.
- `Papers.arxiv_2003_11950.HNCategoryData.deg_eq_sum_graded`,
  `Papers.arxiv_2003_11950.HNCategoryData.objRank_eq_sum_graded`,
  `Papers.arxiv_2003_11950.HNCategoryData.slope_eq_sum_weights_smul`,
  `Papers.arxiv_2003_11950.HNCategoryData.slope_filtration_trichotomy`: weighted-average slope
  formula and trichotomy for strict filtrations `(4.3)`.
- `Papers.arxiv_2003_11950.HNCategoryData.slope_conflation_trichotomy`: slope trichotomy and
  pairwise order equivalences for short strict exact sequences `(4.4)`.
- `Papers.arxiv_2003_11950.HNCategoryData.isSemistable_iff_forall_strict`,
  `Papers.arxiv_2003_11950.HNCategoryData.isSemistable_iff_forall_quot`,
  `Papers.arxiv_2003_11950.HNCategoryData.isStable_iff_forall_strict`,
  `Papers.arxiv_2003_11950.HNCategoryData.isStable_iff_forall_quot`: equivalent characterizations
  of semistability and stability via strict subobjects and quotients `(4.5)`–`(4.6)`.
- `Papers.arxiv_2003_11950.HNCategoryData.isSemistable_of_maximal_slope`,
  `Papers.arxiv_2003_11950.HNCategoryData.isStable_of_objRank_eq_one`,
  `Papers.arxiv_2003_11950.HNCategoryData.isSemistable_of_objRank_eq_one`: semistability of
  maximal-slope subobjects and stability of rank-one objects `(4.7)`.
- `Papers.arxiv_2003_11950.HNCategoryData.isSemistable_of_conflation`,
  `Papers.arxiv_2003_11950.HNCategoryData.isSemistable_biprod`: extension and biproduct closure
  of semistable objects of slope `μ` `(4.8)`.
- `Papers.arxiv_2003_11950.HNCategoryData.isSemistable_of_strictSubobject_of_slope_eq`,
  `Papers.arxiv_2003_11950.HNCategoryData.isSemistable_of_strictQuot_of_slope_eq`: semistability
  of strict subobjects and quotients of equal slope `(4.9)`.
- `Papers.arxiv_2003_11950.HNCategoryData.isSemistable_or_isZero_kernel`,
  `Papers.arxiv_2003_11950.HNCategoryData.isSemistable_or_isZero_image`,
  `Papers.arxiv_2003_11950.HNCategoryData.isStrictSubobject_imageSubobj_of_semistable`: kernels,
  images, and strictness of images for morphisms between semistable objects of equal slope `(4.10)`.
- `Papers.arxiv_2003_11950.HNCategoryData.isSemistableOfSlopeProp`,
  `Papers.arxiv_2003_11950.HNCategoryData.SemistableSubcategory`,
  `Papers.arxiv_2003_11950.HNCategoryData.isExtensionClosed_isSemistableOfSlopeProp`,
  `Papers.arxiv_2003_11950.HNCategoryData.abelianSemistableSubcategory`,
  `Papers.arxiv_2003_11950.HNCategoryData.exactStructureSemistableSubcategory`,
  `Papers.arxiv_2003_11950.HNCategoryData.shortExact_semistableSubcategory_iff_conflation`,
  `Papers.arxiv_2003_11950.HNCategoryData.exactStructure_abelian_semistableSubcategory_eq`,
  `Papers.arxiv_2003_11950.HNCategoryData.isConflationExact_abelianSemistableSubcategory_ι`,
  `Papers.arxiv_2003_11950.HNCategoryData.reflectsConflations_abelianSemistableSubcategory_ι`:
  the full subcategory `C^{(μ)}` of semistable objects of slope `μ` is an abelian, exact,
  extension-closed subcategory of `C` whose abelian exact structure coincides with the induced
  exact structure from `(C, E)` `(4.11)`–`(4.12)`.

## Source correspondence

Corresponds to `HN.tex` (`arXiv:2003.11950v1`), Remark `(1.4)` and Section 4 (`(4.1)`–`(4.12)`).
-/

@[expose] public section

namespace Papers.arxiv_2003_11950

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ZeroObject

noncomputable section

namespace HNCategoryData

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V] (H : HNCategoryData E D F V)

/-! ### Basic additivity and zero-object helpers -/

include H in
/-- Rank is additive over short strict exact sequences (conflations) in `C`. -/
theorem objRank_add_of_conflation {S : ShortComplex C} (hS : E.Conflation S) :
    H.objRank S.X₂ = H.objRank S.X₁ + H.objRank S.X₃ := by
  have hsc := (ExactStructure.abelian_conflation _).mp (H.exact_F.map_conflation hS)
  exact H.rk_add_of_shortExact hsc

/-- Any zero object `X : C` has degree `0`. -/
theorem deg_zero_of_isZero {X : C} (hX : IsZero X) : H.deg X = 0 := by
  have hsplit : ShortComplex.Splitting (ShortComplex.mk (𝟙 X) (𝟙 X) (hX.eq_of_src _ _)) :=
    ShortComplex.Splitting.ofIsZeroOfIsIso
      (S := ShortComplex.mk (𝟙 X) (𝟙 X) (hX.eq_of_src _ _)) hX inferInstance
  have hadd := H.deg_add_of_conflation (E.conflation_of_splitting hsplit)
  dsimp at hadd
  exact left_eq_add.mp hadd

/-- Any zero object `X : C` has rank `0`. -/
theorem objRank_zero_of_isZero {X : C} (hX : IsZero X) : H.objRank X = 0 :=
  (H.objRank_eq_zero_iff X).mpr hX

/-- Any zero object `X : C` has slope `0`. -/
theorem slope_zero_of_isZero {X : C} (hX : IsZero X) : H.slope X = 0 := by
  simp [slope_def, H.objRank_zero_of_isZero hX, H.deg_zero_of_isZero hX]

/-- For a nonzero object `X : C`, `(H.objRank X : ℚ) • H.slope X = SlopeSpace.ofVal V (H.deg X)`. -/
theorem objRank_smul_slope {X : C} (hX : ¬ IsZero X) :
    (H.objRank X : ℚ) • H.slope X = SlopeSpace.ofVal V (H.deg X) := by
  have hrk : (H.objRank X : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H.objRank_pos hX).ne'
  rw [slope_def, ← mul_smul, mul_one_div_cancel hrk, one_smul]

omit [Preadditive C] [HasBinaryBiproducts C] in
/-- A subobject `X' : Subobject X` has `IsZero (X' : C)` if and only if `X' = ⊥`. -/
theorem isZero_coe_iff_eq_bot {X : C} (X' : Subobject X) : IsZero (X' : C) ↔ X' = ⊥ := by
  refine ⟨fun hz ↦ le_bot_iff.mp ?_, fun h ↦ ?_⟩
  · exact Subobject.le_of_comm (hz.to_ _) (hz.eq_of_src _ _)
  · exact IsZero.of_iso (isZero_zero C)
      (eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) h) ≪≫ Subobject.botCoeIsoZero)

omit [Preadditive C] [HasBinaryBiproducts C] in
/-- A nonzero subobject `X' ≠ ⊥` has a nonzero underlying object. -/
theorem not_isZero_coe_of_ne_bot {X : C} {X' : Subobject X} (h : X' ≠ ⊥) : ¬ IsZero (X' : C) :=
  fun hz ↦ h ((isZero_coe_iff_eq_bot X').mp hz)

include H in
/-- A proper strict subobject `s.1 ≠ ⊤` has a nonzero quotient object `s.quotObj`. -/
theorem not_isZero_quotObj_of_ne_top {X : C} (s : StrictSubobject E X) (htop : s.1 ≠ ⊤) :
    ¬ IsZero s.quotObj := by
  intro hz
  have hadd := H.objRank_add_of_conflation s.conflation
  dsimp at hadd
  rw [H.objRank_zero_of_isZero hz, add_zero] at hadd
  have hsat := H.saturation_eq_top_of_objRank_eq hadd.symm
  rw [H.saturation_coe_strict s] at hsat
  exact htop (congrArg Subtype.val hsat)

/-- If `s.1 = ⊤`, then the quotient object `s.quotObj` is zero. -/
theorem isZero_quotObj_of_eq_top {X : C} (s : StrictSubobject E X) (htop : s.1 = ⊤) :
    IsZero s.quotObj := by
  have hs : s = StrictSubobject.top E X := Subtype.ext htop
  subst hs
  have hzero : (StrictSubobject.top E X).quotπ = 0 := by
    apply (cancel_epi (⊤ : Subobject X).arrow).mp
    rw [comp_zero]
    exact (StrictSubobject.top E X).arrow_comp_quotπ
  have : Epi (StrictSubobject.top E X).quotπ :=
    (E.isKernelCokernelPair _ (StrictSubobject.top E X).conflation).epi_g
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (StrictSubobject.top E X).quotπ).mp
  rw [hzero, Category.comp_id, comp_zero]

/-- In a conflation `0 → X₁ → X₂ → X₃ → 0` with `IsZero X₁`, the deflation `X₂ ⟶ X₃` is an
isomorphism. -/
theorem isIso_g_of_conflation_of_isZero_X₁ {S : ShortComplex C} (hS : E.Conflation S)
    (h₁ : IsZero S.X₁) : IsIso S.g := by
  have hpair := E.isKernelCokernelPair _ hS
  have : Epi S.g := hpair.epi_g
  let inv : S.X₃ ⟶ S.X₂ := hpair.desc (𝟙 S.X₂) (h₁.eq_of_src _ _)
  have hinv : S.g ≫ inv = 𝟙 S.X₂ := hpair.g_desc (𝟙 S.X₂) (h₁.eq_of_src _ _)
  refine ⟨⟨inv, hinv, (cancel_epi S.g).mp ?_⟩⟩
  rw [← Category.assoc, hinv, Category.id_comp, Category.comp_id]

/-- In a conflation `0 → X₁ → X₂ → X₃ → 0` with `IsZero X₃`, the inflation `X₁ ⟶ X₂` is an
isomorphism. -/
theorem isIso_f_of_conflation_of_isZero_X₃ {S : ShortComplex C} (hS : E.Conflation S)
    (h₃ : IsZero S.X₃) : IsIso S.f := by
  have hpair := E.isKernelCokernelPair _ hS
  have : Mono S.f := hpair.mono_f
  let inv : S.X₂ ⟶ S.X₁ := hpair.lift (𝟙 S.X₂) (h₃.eq_of_tgt _ _)
  have hinv : inv ≫ S.f = 𝟙 S.X₂ := hpair.lift_f (𝟙 S.X₂) (h₃.eq_of_tgt _ _)
  refine ⟨⟨inv, (cancel_mono S.f).mp ?_, hinv⟩⟩
  rw [Category.assoc, hinv, Category.comp_id, Category.id_comp]

/-! ### Remark (1.4): Slope formulation of the degree axiom -/

/-- If `F(f)` is an isomorphism, then `X` and `Y` have the same rank. -/
theorem objRank_eq_of_isIso_map {X Y : C} (f : X ⟶ Y) (hf : IsIso (F.map f)) :
    H.objRank X = H.objRank Y := by
  rw [objRank_def, objRank_def]
  exact H.rk_of_iso (asIso (F.map f))

include H in
/-- If `F(f)` is an isomorphism and `¬ IsZero X`, then `¬ IsZero Y`. -/
theorem not_isZero_tgt_of_isIso_map {X Y : C} (f : X ⟶ Y) (hf : IsIso (F.map f))
    (hX : ¬ IsZero X) : ¬ IsZero Y := by
  intro hY
  apply hX
  rw [← H.objRank_eq_zero_iff, H.objRank_eq_of_isIso_map f hf, H.objRank_zero_of_isZero hY]

include H in
/-- If `F(f)` is an isomorphism and `¬ IsZero Y`, then `¬ IsZero X`. -/
theorem not_isZero_src_of_isIso_map {X Y : C} (f : X ⟶ Y) (hf : IsIso (F.map f))
    (hY : ¬ IsZero Y) : ¬ IsZero X := by
  intro hX
  apply hY
  rw [← H.objRank_eq_zero_iff, ← H.objRank_eq_of_isIso_map f hf, H.objRank_zero_of_isZero hX]

include H in
/-- Remark `(1.4)`: if `f : X ⟶ Y` has `IsIso (F.map f)` and `¬ IsZero X`, then
`H.slope X ≤ H.slope Y`. -/
theorem slope_le_of_isIso_map {X Y : C} (f : X ⟶ Y) (hf : IsIso (F.map f))
    (hX : ¬ IsZero X) : H.slope X ≤ H.slope Y := by
  have hY : ¬ IsZero Y := H.not_isZero_tgt_of_isIso_map f hf hX
  rw [H.slope_le_slope_iff hX hY, ← H.objRank_eq_of_isIso_map f hf]
  exact nsmul_le_nsmul_right (H.deg_le_of_isIso_map f hf) (H.objRank X)

include H in
/-- Remark `(1.4)`: if `f : X ⟶ Y` has `IsIso (F.map f)` and `¬ IsZero X`, then
`H.slope X = H.slope Y` if and only if `IsIso f`. -/
theorem slope_eq_iff_isIso_of_isIso_map {X Y : C} (f : X ⟶ Y) (hf : IsIso (F.map f))
    (hX : ¬ IsZero X) : H.slope X = H.slope Y ↔ IsIso f := by
  have hY : ¬ IsZero Y := H.not_isZero_tgt_of_isIso_map f hf hX
  have hrk : H.objRank X = H.objRank Y := H.objRank_eq_of_isIso_map f hf
  refine ⟨fun hslope ↦ ?_, fun hiso ↦ H.slope_of_iso (asIso f)⟩
  have hdeg : H.deg X = H.deg Y := by
    have hle1 : H.objRank X • H.deg X ≤ H.objRank X • H.deg Y := by
      have h := (H.slope_le_slope_iff hX hY).mp hslope.le
      rwa [← hrk] at h
    have hle2 : H.objRank X • H.deg Y ≤ H.objRank X • H.deg X := by
      have h := (H.slope_le_slope_iff hY hX).mp hslope.ge
      rwa [← hrk] at h
    have hpos : 0 < H.objRank X := H.objRank_pos hX
    refine le_antisymm ?_ ?_
    · by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hle1 (nsmul_lt_nsmul_right hpos.ne' hlt)
    · by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hle2 (nsmul_lt_nsmul_right hpos.ne' hlt)
  exact (H.deg_eq_iff_isIso_of_isIso_map f hf).mp hdeg

/-! ### Proposition (4.1): Degree, slope, and saturation -/

include H in
/-- Proposition `(4.1)`: the degree of any subobject `X'` is bounded above by the degree of its
saturation. -/
theorem deg_le_deg_saturation {X : C} (X' : Subobject X) :
    H.deg (X' : C) ≤ H.deg ((H.saturation X').1 : C) :=
  H.deg_le_of_isIso_map (Subobject.ofLE X' (H.saturation X').1 (H.le_saturation X'))
    (H.isIso_map_ofLE_saturation X')

include H in
/-- Proposition `(4.1)`: a subobject `X'` has the same degree as its saturation if and only if
`X'` is strict. -/
theorem deg_eq_deg_saturation_iff {X : C} (X' : Subobject X) :
    H.deg (X' : C) = H.deg ((H.saturation X').1 : C) ↔ IsStrictSubobject E X' := by
  rw [H.deg_eq_iff_isIso_of_isIso_map _ (H.isIso_map_ofLE_saturation X')]
  refine ⟨fun hiso ↦ ?_, fun hstrict ↦ ?_⟩
  · have heq : X' = (H.saturation X').1 :=
      Subobject.eq_of_comm (asIso (Subobject.ofLE X' (H.saturation X').1 (H.le_saturation X')))
        (Subobject.ofLE_arrow _)
    rw [heq]
    exact (H.saturation X').2
  · have heq : (H.saturation X').1 = X' :=
      congrArg Subtype.val (H.saturation_coe_strict ⟨X', hstrict⟩)
    let inv : ((H.saturation X').1 : C) ⟶ (X' : C) :=
      Subobject.ofLE (H.saturation X').1 X' heq.le
    refine ⟨⟨inv, (cancel_mono X'.arrow).mp ?_, (cancel_mono (H.saturation X').1.arrow).mp ?_⟩⟩
    · rw [Category.assoc, Subobject.ofLE_arrow, Subobject.ofLE_arrow, Category.id_comp]
    · rw [Category.assoc, Subobject.ofLE_arrow, Subobject.ofLE_arrow, Category.id_comp]

include H in
/-- Proposition `(4.1)` (strict form): a non-strict subobject has strictly smaller degree than its
saturation. -/
theorem deg_lt_deg_saturation_of_not_isStrictSubobject {X : C} (X' : Subobject X)
    (hnot : ¬ IsStrictSubobject E X') :
    H.deg (X' : C) < H.deg ((H.saturation X').1 : C) :=
  lt_of_le_of_ne (H.deg_le_deg_saturation X')
    (fun heq ↦ hnot ((H.deg_eq_deg_saturation_iff X').mp heq))

include H in
/-- Proposition `(4.1)`: the slope of any nonzero subobject `X'` is bounded above by the slope of
its saturation. -/
theorem slope_le_slope_saturation {X : C} (X' : Subobject X) (hX' : X' ≠ ⊥) :
    H.slope (X' : C) ≤ H.slope ((H.saturation X').1 : C) :=
  H.slope_le_of_isIso_map (Subobject.ofLE X' (H.saturation X').1 (H.le_saturation X'))
    (H.isIso_map_ofLE_saturation X') (not_isZero_coe_of_ne_bot hX')

include H in
/-- Proposition `(4.1)`: a nonzero subobject `X'` has the same slope as its saturation if and
only if `X'` is strict. -/
theorem slope_eq_slope_saturation_iff {X : C} (X' : Subobject X) (hX' : X' ≠ ⊥) :
    H.slope (X' : C) = H.slope ((H.saturation X').1 : C) ↔ IsStrictSubobject E X' := by
  rw [H.slope_eq_iff_isIso_of_isIso_map _ (H.isIso_map_ofLE_saturation X')
    (not_isZero_coe_of_ne_bot hX'),
    ← H.deg_eq_iff_isIso_of_isIso_map _ (H.isIso_map_ofLE_saturation X'),
    H.deg_eq_deg_saturation_iff]

include H in
/-- Proposition `(4.1)` (strict slope form): a nonzero non-strict subobject has strictly smaller
slope than its saturation. -/
theorem slope_lt_slope_saturation_of_not_isStrictSubobject {X : C} (X' : Subobject X)
    (hX' : X' ≠ ⊥) (hnot : ¬ IsStrictSubobject E X') :
    H.slope (X' : C) < H.slope ((H.saturation X').1 : C) :=
  lt_of_le_of_ne (H.slope_le_slope_saturation X' hX')
    (fun heq ↦ hnot ((H.slope_eq_slope_saturation_iff X' hX').mp heq))

/-! ### Proposition (4.2): Maximal slope subobjects are strict -/

include H in
/-- Proposition `(4.2)`: any nonzero subobject `X' : Subobject X` whose slope is maximal among
nonzero subobjects of `X` is a strict subobject. -/
theorem isStrictSubobject_of_maximal_slope {X : C} {X' : Subobject X} (hbot : X' ≠ ⊥)
    (hmax : ∀ X'' : Subobject X, X'' ≠ ⊥ → H.slope (X'' : C) ≤ H.slope (X' : C)) :
    IsStrictSubobject E X' := by
  have hsat_ne_bot : (H.saturation X').1 ≠ ⊥ :=
    fun h0 ↦ hbot (le_bot_iff.mp (h0 ▸ H.le_saturation X'))
  have hle₁ : H.slope (X' : C) ≤ H.slope ((H.saturation X').1 : C) :=
    H.slope_le_slope_saturation X' hbot
  have hle₂ : H.slope ((H.saturation X').1 : C) ≤ H.slope (X' : C) :=
    hmax (H.saturation X').1 hsat_ne_bot
  exact (H.slope_eq_slope_saturation_iff X' hbot).mp (le_antisymm hle₁ hle₂)

/-! ### Proposition (4.3): Weighted-average slope formula and trichotomy for filtrations -/

section Filtration

include H

private theorem deg_and_objRank_step {X : C} (filt : StrictFiltration E X)
    (Gr : Fin filt.length → C)
    (hGr : ∀ i : Fin filt.length,
      ∃ (incl : ((filt.step i.castSucc).1 : C) ⟶ ((filt.step i.succ).1 : C))
        (proj : ((filt.step i.succ).1 : C) ⟶ Gr i) (zero : incl ≫ proj = 0),
        incl ≫ (filt.step i.succ).1.arrow = (filt.step i.castSucc).1.arrow ∧
          E.Conflation (ShortComplex.mk incl proj zero)) :
    ∀ (k : ℕ) (hk : k ≤ filt.length),
      H.deg ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C) =
        ∑ i : Fin k, H.deg (Gr ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) ∧
      H.objRank ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C) =
        ∑ i : Fin k, H.objRank (Gr ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : IsZero ((filt.step ⟨0, Nat.lt_succ_of_le hk⟩).1 : C) :=
      (isZero_coe_iff_eq_bot _).mpr filt.step_zero
    rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty]
    exact ⟨H.deg_zero_of_isZero h0, H.objRank_zero_of_isZero h0⟩
  | succ k ih =>
    intro hk
    let idx : Fin filt.length := ⟨k, hk⟩
    obtain ⟨incl, proj, zero, -, hconf⟩ := hGr idx
    have hdeg_step := H.deg_add_of_conflation hconf
    have hrk_step := H.objRank_add_of_conflation hconf
    dsimp [idx] at hdeg_step hrk_step
    obtain ⟨ih_deg, ih_rk⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨?_, ?_⟩
    · rw [hdeg_step, ih_deg, Fin.sum_univ_castSucc]
      rfl
    · rw [hrk_step, ih_rk, Fin.sum_univ_castSucc]
      rfl

/-- Proposition `(4.3)`: along a strict filtration `0 = X_0 < X_1 < ⋯ < X_N = X`, the degree of
`X` is the sum of the degrees of the graded pieces `Gr_i`. -/
theorem deg_eq_sum_graded {X : C} (filt : StrictFiltration E X) (Gr : Fin filt.length → C)
    (hGr : ∀ i : Fin filt.length,
      ∃ (incl : ((filt.step i.castSucc).1 : C) ⟶ ((filt.step i.succ).1 : C))
        (proj : ((filt.step i.succ).1 : C) ⟶ Gr i) (zero : incl ≫ proj = 0),
        incl ≫ (filt.step i.succ).1.arrow = (filt.step i.castSucc).1.arrow ∧
          E.Conflation (ShortComplex.mk incl proj zero)) :
    H.deg X = ∑ i : Fin filt.length, H.deg (Gr i) := by
  have htop_iso : ((filt.step (Fin.last filt.length)).1 : C) ≅ X :=
    eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) filt.step_last) ≪≫
      asIso (⊤ : Subobject X).arrow
  rw [← H.deg_of_iso htop_iso]
  exact (deg_and_objRank_step H filt Gr hGr filt.length le_rfl).1

/-- Proposition `(4.3)`: along a strict filtration `0 = X_0 < X_1 < ⋯ < X_N = X`, the rank of `X`
is the sum of the ranks of the graded pieces `Gr_i`. -/
theorem objRank_eq_sum_graded {X : C} (filt : StrictFiltration E X) (Gr : Fin filt.length → C)
    (hGr : ∀ i : Fin filt.length,
      ∃ (incl : ((filt.step i.castSucc).1 : C) ⟶ ((filt.step i.succ).1 : C))
        (proj : ((filt.step i.succ).1 : C) ⟶ Gr i) (zero : incl ≫ proj = 0),
        incl ≫ (filt.step i.succ).1.arrow = (filt.step i.castSucc).1.arrow ∧
          E.Conflation (ShortComplex.mk incl proj zero)) :
    H.objRank X = ∑ i : Fin filt.length, H.objRank (Gr i) := by
  have htop_iso : ((filt.step (Fin.last filt.length)).1 : C) ≅ X :=
    eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) filt.step_last) ≪≫
      asIso (⊤ : Subobject X).arrow
  rw [← H.objRank_eq_of_isIso_map htop_iso.hom (F.mapIso htop_iso).isIso_hom]
  exact (deg_and_objRank_step H filt Gr hGr filt.length le_rfl).2

/-- Each graded piece `Gr_i` of a strict filtration is nonzero. -/
theorem not_isZero_graded {X : C} (filt : StrictFiltration E X) (Gr : Fin filt.length → C)
    (hGr : ∀ i : Fin filt.length,
      ∃ (incl : ((filt.step i.castSucc).1 : C) ⟶ ((filt.step i.succ).1 : C))
        (proj : ((filt.step i.succ).1 : C) ⟶ Gr i) (zero : incl ≫ proj = 0),
        incl ≫ (filt.step i.succ).1.arrow = (filt.step i.castSucc).1.arrow ∧
          E.Conflation (ShortComplex.mk incl proj zero))
    (i : Fin filt.length) : ¬ IsZero (Gr i) := by
  intro hz
  obtain ⟨incl, proj, zero, -, hconf⟩ := hGr i
  have hrk := H.objRank_add_of_conflation hconf
  dsimp at hrk
  rw [H.objRank_zero_of_isZero hz, add_zero] at hrk
  have hle : (filt.step i.castSucc).1 ≤ (filt.step i.succ).1 :=
    StrictMono.monotone filt.strictMono (Fin.castSucc_le_succ i)
  have hsat := H.saturation_eq_of_objRank_eq hle hrk.symm
  rw [H.saturation_coe_strict, H.saturation_coe_strict] at hsat
  exact (filt.strictMono (Fin.castSucc_lt_succ (i := i))).ne hsat

/-- Cleared-denominator weighted-average identity `(4.3.a)` for a strict filtration. -/
theorem slope_eq_sum_graded_smul {X : C} (filt : StrictFiltration E X) (Gr : Fin filt.length → C)
    (hGr : ∀ i : Fin filt.length,
      ∃ (incl : ((filt.step i.castSucc).1 : C) ⟶ ((filt.step i.succ).1 : C))
        (proj : ((filt.step i.succ).1 : C) ⟶ Gr i) (zero : incl ≫ proj = 0),
        incl ≫ (filt.step i.succ).1.arrow = (filt.step i.castSucc).1.arrow ∧
          E.Conflation (ShortComplex.mk incl proj zero))
    (hX : ¬ IsZero X) :
    (H.objRank X : ℚ) • H.slope X =
      ∑ i : Fin filt.length, (H.objRank (Gr i) : ℚ) • H.slope (Gr i) := by
  rw [H.objRank_smul_slope hX, H.deg_eq_sum_graded filt Gr hGr, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [H.objRank_smul_slope (H.not_isZero_graded filt Gr hGr i)]

/-- Proposition `(4.3.a)`: along a strict filtration `0 = X_0 < X_1 < ⋯ < X_N = X` of a nonzero
object `X`, `μ(X) = ∑ i, (rk(Gr_i) / rk(X)) • μ(Gr_i)`. -/
theorem slope_eq_sum_weights_smul {X : C} (filt : StrictFiltration E X) (Gr : Fin filt.length → C)
    (hGr : ∀ i : Fin filt.length,
      ∃ (incl : ((filt.step i.castSucc).1 : C) ⟶ ((filt.step i.succ).1 : C))
        (proj : ((filt.step i.succ).1 : C) ⟶ Gr i) (zero : incl ≫ proj = 0),
        incl ≫ (filt.step i.succ).1.arrow = (filt.step i.castSucc).1.arrow ∧
          E.Conflation (ShortComplex.mk incl proj zero))
    (hX : ¬ IsZero X) :
    H.slope X =
      ∑ i : Fin filt.length,
        ((H.objRank (Gr i) : ℚ) / (H.objRank X : ℚ)) • H.slope (Gr i) := by
  have hrk : (H.objRank X : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H.objRank_pos hX).ne'
  calc
    H.slope X = ((H.objRank X : ℚ)⁻¹) • ((H.objRank X : ℚ) • H.slope X) := by
      rw [← mul_smul, inv_mul_cancel₀ hrk, one_smul]
    _ = ((H.objRank X : ℚ)⁻¹) •
          ∑ i : Fin filt.length, (H.objRank (Gr i) : ℚ) • H.slope (Gr i) := by
      rw [H.slope_eq_sum_graded_smul filt Gr hGr hX]
    _ = ∑ i : Fin filt.length,
          ((H.objRank (Gr i) : ℚ) / (H.objRank X : ℚ)) • H.slope (Gr i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_smul, div_eq_inv_mul]

/-- Proposition `(4.3.b)`: along a strict filtration of a nonzero object `X`, either some graded
piece has slope strictly less than `μ(X)` and some graded piece has slope strictly greater than
`μ(X)`, or all graded pieces have slope equal to `μ(X)`. -/
theorem slope_filtration_trichotomy {X : C} (filt : StrictFiltration E X) (Gr : Fin filt.length → C)
    (hGr : ∀ i : Fin filt.length,
      ∃ (incl : ((filt.step i.castSucc).1 : C) ⟶ ((filt.step i.succ).1 : C))
        (proj : ((filt.step i.succ).1 : C) ⟶ Gr i) (zero : incl ≫ proj = 0),
        incl ≫ (filt.step i.succ).1.arrow = (filt.step i.castSucc).1.arrow ∧
          E.Conflation (ShortComplex.mk incl proj zero))
    (hX : ¬ IsZero X) :
    (∃ i j : Fin filt.length, H.slope (Gr i) < H.slope X ∧ H.slope X < H.slope (Gr j)) ∨
      (∀ i : Fin filt.length, H.slope (Gr i) = H.slope X) := by
  by_cases hall : ∀ i : Fin filt.length, H.slope (Gr i) = H.slope X
  · exact Or.inr hall
  · push Not at hall
    left
    have hsum0 :
        ∑ i : Fin filt.length, (H.objRank (Gr i) : ℚ) • (H.slope (Gr i) - H.slope X) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hrk_sum : (∑ i : Fin filt.length, (H.objRank (Gr i) : ℚ)) = (H.objRank X : ℚ) := by
        exact_mod_cast (H.objRank_eq_sum_graded filt Gr hGr).symm
      rw [← H.slope_eq_sum_graded_smul filt Gr hGr hX, hrk_sum, sub_self]
    have hw_pos : ∀ i : Fin filt.length, (0 : ℚ) < (H.objRank (Gr i) : ℚ) := fun i ↦
      Nat.cast_pos.mpr (H.objRank_pos (H.not_isZero_graded filt Gr hGr i))
    have hex_lt : ∃ i : Fin filt.length, H.slope (Gr i) < H.slope X := by
      by_contra hno_lt
      push Not at hno_lt
      obtain ⟨k, hk⟩ := hall
      have hk_gt : H.slope X < H.slope (Gr k) := lt_of_le_of_ne (hno_lt k) (Ne.symm hk)
      have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin filt.length)),
          (0 : SlopeSpace V) ≤ (H.objRank (Gr i) : ℚ) • (H.slope (Gr i) - H.slope X) :=
        fun i _ ↦ smul_nonneg (hw_pos i).le (sub_nonneg.mpr (hno_lt i))
      have hterm_pos : (0 : SlopeSpace V) <
          (H.objRank (Gr k) : ℚ) • (H.slope (Gr k) - H.slope X) :=
        smul_pos (hw_pos k) (sub_pos.mpr hk_gt)
      have hsum_pos : (0 : SlopeSpace V) <
          ∑ i : Fin filt.length, (H.objRank (Gr i) : ℚ) • (H.slope (Gr i) - H.slope X) :=
        Finset.sum_pos' hterm_nonneg ⟨k, Finset.mem_univ k, hterm_pos⟩
      exact hsum_pos.ne' hsum0
    obtain ⟨i₀, hi₀⟩ := hex_lt
    have hex_gt : ∃ j : Fin filt.length, H.slope X < H.slope (Gr j) := by
      by_contra hno_gt
      push Not at hno_gt
      have hterm_nonpos : ∀ i ∈ (Finset.univ : Finset (Fin filt.length)),
          (H.objRank (Gr i) : ℚ) • (H.slope (Gr i) - H.slope X) ≤ 0 :=
        fun i _ ↦ smul_nonpos_of_nonneg_of_nonpos (hw_pos i).le (sub_nonpos.mpr (hno_gt i))
      have hterm_neg : (H.objRank (Gr i₀) : ℚ) • (H.slope (Gr i₀) - H.slope X) < 0 :=
        smul_neg_of_pos_of_neg (hw_pos i₀) (sub_neg.mpr hi₀)
      have hsum_neg :
          (∑ i : Fin filt.length, (H.objRank (Gr i) : ℚ) • (H.slope (Gr i) - H.slope X)) < 0 :=
        Finset.sum_neg' hterm_nonpos ⟨i₀, Finset.mem_univ i₀, hterm_neg⟩
      exact hsum_neg.ne hsum0
    obtain ⟨j₀, hj₀⟩ := hex_gt
    exact ⟨i₀, j₀, hi₀, hj₀⟩

end Filtration

/-! ### Remark (4.4): Short strict exact sequence slope trichotomy -/

section ConflationSlope

include H

/-- In a conflation `0 → X₁ → X₂ → X₃ → 0` with `¬ IsZero X₁`, `¬ IsZero X₂`. -/
theorem not_isZero_X₂_of_conflation_of_not_isZero_X₁ {S : ShortComplex C} (hS : E.Conflation S)
    (h₁ : ¬ IsZero S.X₁) : ¬ IsZero S.X₂ := by
  intro h₂
  have hadd := H.objRank_add_of_conflation hS
  rw [H.objRank_zero_of_isZero h₂] at hadd
  have h1_pos := H.objRank_pos h₁
  omega

/-- In a conflation `0 → X₁ → X₂ → X₃ → 0` with `¬ IsZero X₃`, `¬ IsZero X₂`. -/
theorem not_isZero_X₂_of_conflation_of_not_isZero_X₃ {S : ShortComplex C} (hS : E.Conflation S)
    (h₃ : ¬ IsZero S.X₃) : ¬ IsZero S.X₂ := by
  intro h₂
  have hadd := H.objRank_add_of_conflation hS
  rw [H.objRank_zero_of_isZero h₂] at hadd
  have h3_pos := H.objRank_pos h₃
  omega

/-- Remark `(4.4)`: for any short strict exact sequence `0 → X₁ → X₂ → X₃ → 0` with `X₁, X₃`
nonzero, one of `μ(X₁) < μ(X₂) < μ(X₃)`, `μ(X₃) < μ(X₂) < μ(X₁)`, or `μ(X₁) = μ(X₂) = μ(X₃)`
holds. -/
theorem slope_conflation_trichotomy {S : ShortComplex C} (hS : E.Conflation S)
    (h₁ : ¬ IsZero S.X₁) (h₃ : ¬ IsZero S.X₃) :
    (H.slope S.X₁ < H.slope S.X₂ ∧ H.slope S.X₂ < H.slope S.X₃) ∨
      (H.slope S.X₃ < H.slope S.X₂ ∧ H.slope S.X₂ < H.slope S.X₁) ∨
      (H.slope S.X₁ = H.slope S.X₂ ∧ H.slope S.X₂ = H.slope S.X₃) := by
  have h₂ : ¬ IsZero S.X₂ := H.not_isZero_X₂_of_conflation_of_not_isZero_X₁ hS h₁
  have hbal :
      (H.objRank S.X₁ : ℚ) • (H.slope S.X₁ - H.slope S.X₂) +
        (H.objRank S.X₃ : ℚ) • (H.slope S.X₃ - H.slope S.X₂) = 0 := by
    simp only [smul_sub]
    have hrk : (H.objRank S.X₁ : ℚ) + (H.objRank S.X₃ : ℚ) = (H.objRank S.X₂ : ℚ) := by
      exact_mod_cast (H.objRank_add_of_conflation hS).symm
    have hdeg :
        (H.objRank S.X₁ : ℚ) • H.slope S.X₁ + (H.objRank S.X₃ : ℚ) • H.slope S.X₃ =
          (H.objRank S.X₂ : ℚ) • H.slope S.X₂ := by
      rw [H.objRank_smul_slope h₁, H.objRank_smul_slope h₃, H.objRank_smul_slope h₂,
        ← SlopeSpace.ofVal_add, ← H.deg_add_of_conflation hS]
    calc
      (H.objRank S.X₁ : ℚ) • H.slope S.X₁ - (H.objRank S.X₁ : ℚ) • H.slope S.X₂ +
          ((H.objRank S.X₃ : ℚ) • H.slope S.X₃ - (H.objRank S.X₃ : ℚ) • H.slope S.X₂)
        = ((H.objRank S.X₁ : ℚ) • H.slope S.X₁ + (H.objRank S.X₃ : ℚ) • H.slope S.X₃) -
            ((H.objRank S.X₁ : ℚ) + (H.objRank S.X₃ : ℚ)) • H.slope S.X₂ := by
          rw [add_smul]
          abel
      _ = 0 := by rw [hdeg, hrk, sub_self]
  have hw₁ : (0 : ℚ) < (H.objRank S.X₁ : ℚ) := Nat.cast_pos.mpr (H.objRank_pos h₁)
  have hw₃ : (0 : ℚ) < (H.objRank S.X₃ : ℚ) := Nat.cast_pos.mpr (H.objRank_pos h₃)
  rcases lt_trichotomy (H.slope S.X₁) (H.slope S.X₂) with hlt | heq | hgt
  · left
    refine ⟨hlt, ?_⟩
    have hneg : (H.objRank S.X₁ : ℚ) • (H.slope S.X₁ - H.slope S.X₂) < 0 :=
      smul_neg_of_pos_of_neg hw₁ (sub_neg.mpr hlt)
    have hpos : (0 : SlopeSpace V) < (H.objRank S.X₃ : ℚ) • (H.slope S.X₃ - H.slope S.X₂) := by
      rw [eq_neg_of_add_eq_zero_right hbal, neg_pos]
      exact hneg
    exact sub_pos.mp ((smul_pos_iff_of_pos_left hw₃).mp hpos)
  · right; right
    refine ⟨heq, ?_⟩
    have hz₁ : (H.objRank S.X₁ : ℚ) • (H.slope S.X₁ - H.slope S.X₂) = 0 := by
      rw [heq, sub_self, smul_zero]
    rw [hz₁, zero_add] at hbal
    exact (sub_eq_zero.mp ((smul_eq_zero_iff_right hw₃.ne').mp hbal)).symm
  · right; left
    refine ⟨?_, hgt⟩
    have hpos : (0 : SlopeSpace V) < (H.objRank S.X₁ : ℚ) • (H.slope S.X₁ - H.slope S.X₂) :=
      smul_pos hw₁ (sub_pos.mpr hgt)
    have hneg : (H.objRank S.X₃ : ℚ) • (H.slope S.X₃ - H.slope S.X₂) < 0 := by
      rw [eq_neg_of_add_eq_zero_right hbal, neg_lt_zero]
      exact hpos
    exact sub_neg.mp ((smul_neg_iff_of_pos_left hw₃).mp hneg)

/-- Remark `(4.4)`: in a conflation `0 → X₁ → X₂ → X₃ → 0` with `X₁, X₃` nonzero,
`μ(X₁) ≤ μ(X₂) ↔ μ(X₂) ≤ μ(X₃)`. -/
theorem slope_le_middle_iff_middle_le_right {S : ShortComplex C} (hS : E.Conflation S)
    (h₁ : ¬ IsZero S.X₁) (h₃ : ¬ IsZero S.X₃) :
    H.slope S.X₁ ≤ H.slope S.X₂ ↔ H.slope S.X₂ ≤ H.slope S.X₃ := by
  rcases H.slope_conflation_trichotomy hS h₁ h₃ with ⟨h12, h23⟩ | ⟨h32, h21⟩ | ⟨h12, h23⟩
  · exact ⟨fun _ ↦ h23.le, fun _ ↦ h12.le⟩
  · exact ⟨fun h ↦ absurd h h21.not_ge, fun h ↦ absurd h h32.not_ge⟩
  · exact ⟨fun _ ↦ h23.le, fun _ ↦ h12.le⟩

/-- Remark `(4.4)`: in a conflation `0 → X₁ → X₂ → X₃ → 0` with `X₁, X₃` nonzero,
`μ(X₁) < μ(X₂) ↔ μ(X₂) < μ(X₃)`. -/
theorem slope_lt_middle_iff_middle_lt_right {S : ShortComplex C} (hS : E.Conflation S)
    (h₁ : ¬ IsZero S.X₁) (h₃ : ¬ IsZero S.X₃) :
    H.slope S.X₁ < H.slope S.X₂ ↔ H.slope S.X₂ < H.slope S.X₃ := by
  rcases H.slope_conflation_trichotomy hS h₁ h₃ with ⟨h12, h23⟩ | ⟨h32, h21⟩ | ⟨h12, h23⟩
  · exact ⟨fun _ ↦ h23, fun _ ↦ h12⟩
  · exact ⟨fun h ↦ absurd (lt_trans h h21) (lt_irrefl _),
      fun h ↦ absurd (lt_trans h h32) (lt_irrefl _)⟩
  · exact ⟨fun h ↦ absurd h12 h.ne, fun h ↦ absurd h23 h.ne⟩

/-- Remark `(4.4)`: in a conflation `0 → X₁ → X₂ → X₃ → 0` with `X₁, X₃` nonzero,
`μ(X₁) = μ(X₂) ↔ μ(X₂) = μ(X₃)`. -/
theorem slope_eq_middle_iff_middle_eq_right {S : ShortComplex C} (hS : E.Conflation S)
    (h₁ : ¬ IsZero S.X₁) (h₃ : ¬ IsZero S.X₃) :
    H.slope S.X₁ = H.slope S.X₂ ↔ H.slope S.X₂ = H.slope S.X₃ := by
  rcases H.slope_conflation_trichotomy hS h₁ h₃ with ⟨h12, h23⟩ | ⟨h32, h21⟩ | ⟨h12, h23⟩
  · exact ⟨fun h ↦ absurd h h12.ne, fun h ↦ absurd h h23.ne⟩
  · exact ⟨fun h ↦ absurd h h21.ne', fun h ↦ absurd h h32.ne'⟩
  · exact ⟨fun _ ↦ h23, fun _ ↦ h12⟩

/-- Remark `(4.4)`: in a conflation `0 → X₁ → X₂ → X₃ → 0` with `X₁, X₃` nonzero,
`μ(X₁) ≤ μ(X₂) ↔ μ(X₁) ≤ μ(X₃)`. -/
theorem slope_le_middle_iff_left_le_right {S : ShortComplex C} (hS : E.Conflation S)
    (h₁ : ¬ IsZero S.X₁) (h₃ : ¬ IsZero S.X₃) :
    H.slope S.X₁ ≤ H.slope S.X₂ ↔ H.slope S.X₁ ≤ H.slope S.X₃ := by
  rcases H.slope_conflation_trichotomy hS h₁ h₃ with ⟨h12, h23⟩ | ⟨h32, h21⟩ | ⟨h12, h23⟩
  · exact ⟨fun _ ↦ (lt_trans h12 h23).le, fun _ ↦ h12.le⟩
  · exact ⟨fun h ↦ absurd h h21.not_ge, fun h ↦ absurd h (lt_trans h32 h21).not_ge⟩
  · exact ⟨fun _ ↦ (h12.trans h23).le, fun _ ↦ h12.le⟩

/-- Remark `(4.4)`: in a conflation `0 → X₁ → X₂ → X₃ → 0` with `X₁, X₃` nonzero,
`μ(X₁) < μ(X₂) ↔ μ(X₁) < μ(X₃)`. -/
theorem slope_lt_middle_iff_left_lt_right {S : ShortComplex C} (hS : E.Conflation S)
    (h₁ : ¬ IsZero S.X₁) (h₃ : ¬ IsZero S.X₃) :
    H.slope S.X₁ < H.slope S.X₂ ↔ H.slope S.X₁ < H.slope S.X₃ := by
  rcases H.slope_conflation_trichotomy hS h₁ h₃ with ⟨h12, h23⟩ | ⟨h32, h21⟩ | ⟨h12, h23⟩
  · exact ⟨fun _ ↦ lt_trans h12 h23, fun _ ↦ h12⟩
  · exact ⟨fun h ↦ absurd (lt_trans h h21) (lt_irrefl _),
      fun h ↦ absurd (lt_trans h (lt_trans h32 h21)) (lt_irrefl _)⟩
  · exact ⟨fun h ↦ absurd h12 h.ne, fun h ↦ absurd (h12.trans h23) h.ne⟩

end ConflationSlope

/-! ### Propositions (4.5)–(4.6): Equivalent characterizations of semistability and stability -/

section SemistabilityChar

include H

/-- Proposition `(4.5)`: for a nonzero object `X`, semistability can be tested on nonzero proper
strict subobjects. -/
theorem isSemistable_iff_forall_strict {X : C} (hX : ¬ IsZero X) :
    IsSemistable H X ↔
      ∀ s : StrictSubobject E X, s.1 ≠ ⊥ → s.1 ≠ ⊤ → H.slope (s.1 : C) ≤ H.slope X := by
  refine ⟨fun hs s hbot htop ↦ hs.2 s.1 hbot htop, fun hstrict ↦ ⟨hX, fun X' hbot htop ↦ ?_⟩⟩
  let s := H.saturation X'
  have hs_bot : s.1 ≠ ⊥ := fun h0 ↦ hbot (le_bot_iff.mp (h0 ▸ H.le_saturation X'))
  by_cases hs_top : s.1 = ⊤
  · have hiso : (s.1 : C) ≅ X :=
      eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) hs_top) ≪≫ asIso (⊤ : Subobject X).arrow
    rw [← H.slope_of_iso hiso]
    exact H.slope_le_slope_saturation X' hbot
  · exact (H.slope_le_slope_saturation X' hbot).trans (hstrict s hs_bot hs_top)

/-- Proposition `(4.5)`: for a nonzero object `X`, stability can be tested on nonzero proper
strict subobjects. -/
theorem isStable_iff_forall_strict {X : C} (hX : ¬ IsZero X) :
    IsStable H X ↔
      ∀ s : StrictSubobject E X, s.1 ≠ ⊥ → s.1 ≠ ⊤ → H.slope (s.1 : C) < H.slope X := by
  refine ⟨fun hs s hbot htop ↦ hs.2 s.1 hbot htop, fun hstrict ↦ ⟨hX, fun X' hbot htop ↦ ?_⟩⟩
  let s := H.saturation X'
  have hs_bot : s.1 ≠ ⊥ := fun h0 ↦ hbot (le_bot_iff.mp (h0 ▸ H.le_saturation X'))
  by_cases hs_top : s.1 = ⊤
  · have hnot : ¬ IsStrictSubobject E X' := by
      intro hstr
      have heq : s.1 = X' := congrArg Subtype.val (H.saturation_coe_strict ⟨X', hstr⟩)
      exact htop (heq.symm.trans hs_top)
    have hiso : (s.1 : C) ≅ X :=
      eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) hs_top) ≪≫ asIso (⊤ : Subobject X).arrow
    rw [← H.slope_of_iso hiso]
    exact H.slope_lt_slope_saturation_of_not_isStrictSubobject X' hbot hnot
  · exact lt_of_le_of_lt (H.slope_le_slope_saturation X' hbot) (hstrict s hs_bot hs_top)

/-- Proposition `(4.5)`: for a nonzero object `X`, semistability can be tested on nontrivial
strict quotients `X / X'`. -/
theorem isSemistable_iff_forall_quot {X : C} (hX : ¬ IsZero X) :
    IsSemistable H X ↔
      ∀ s : StrictSubobject E X, s.1 ≠ ⊥ → s.1 ≠ ⊤ → H.slope X ≤ H.slope s.quotObj := by
  rw [H.isSemistable_iff_forall_strict hX]
  refine ⟨fun h s hbot htop ↦ ?_, fun h s hbot htop ↦ ?_⟩
  · exact (H.slope_le_middle_iff_middle_le_right s.conflation (not_isZero_coe_of_ne_bot hbot)
      (H.not_isZero_quotObj_of_ne_top s htop)).mp (h s hbot htop)
  · exact (H.slope_le_middle_iff_middle_le_right s.conflation (not_isZero_coe_of_ne_bot hbot)
      (H.not_isZero_quotObj_of_ne_top s htop)).mpr (h s hbot htop)

/-- Proposition `(4.5)`: for a nonzero object `X`, stability can be tested on nontrivial strict
quotients `X / X'`. -/
theorem isStable_iff_forall_quot {X : C} (hX : ¬ IsZero X) :
    IsStable H X ↔
      ∀ s : StrictSubobject E X, s.1 ≠ ⊥ → s.1 ≠ ⊤ → H.slope X < H.slope s.quotObj := by
  rw [H.isStable_iff_forall_strict hX]
  refine ⟨fun h s hbot htop ↦ ?_, fun h s hbot htop ↦ ?_⟩
  · exact (H.slope_lt_middle_iff_middle_lt_right s.conflation (not_isZero_coe_of_ne_bot hbot)
      (H.not_isZero_quotObj_of_ne_top s htop)).mp (h s hbot htop)
  · exact (H.slope_lt_middle_iff_middle_lt_right s.conflation (not_isZero_coe_of_ne_bot hbot)
      (H.not_isZero_quotObj_of_ne_top s htop)).mpr (h s hbot htop)

/-- If `X` is semistable, every nonzero subobject `X' : Subobject X` satisfies `μ(X') ≤ μ(X)`. -/
theorem slope_le_of_isSemistable {X : C} (hX : IsSemistable H X) (X' : Subobject X)
    (hbot : X' ≠ ⊥) : H.slope (X' : C) ≤ H.slope X := by
  by_cases htop : X' = ⊤
  · have hiso : (X' : C) ≅ X :=
      eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) htop) ≪≫ asIso (⊤ : Subobject X).arrow
    exact (H.slope_of_iso hiso).le
  · exact hX.2 X' hbot htop

/-- If `X` is semistable, every proper strict subobject `s` satisfies `μ(X) ≤ μ(X / s)`. -/
theorem slope_le_quotObj_of_isSemistable {X : C} (hX : IsSemistable H X) (s : StrictSubobject E X)
    (htop : s.1 ≠ ⊤) : H.slope X ≤ H.slope s.quotObj := by
  by_cases hbot : s.1 = ⊥
  · have hz : IsZero (s.1 : C) := (isZero_coe_iff_eq_bot s.1).mpr hbot
    have : IsIso s.quotπ := isIso_g_of_conflation_of_isZero_X₁ s.conflation hz
    exact (H.slope_of_iso (asIso s.quotπ)).le
  · exact (H.isSemistable_iff_forall_quot hX.1).mp hX s hbot htop

end SemistabilityChar

/-! ### Proposition (4.7): Maximal-slope subobjects and rank-one objects -/

section MaximalSlopeAndRankOne

include H

/-- Proposition `(4.7)`: any nonzero subobject `X' : Subobject X` whose slope is maximal among
nonzero subobjects of `X` is semistable. -/
theorem isSemistable_of_maximal_slope {X : C} {X' : Subobject X} (hbot : X' ≠ ⊥)
    (hmax : ∀ X'' : Subobject X, X'' ≠ ⊥ → H.slope (X'' : C) ≤ H.slope (X' : C)) :
    IsSemistable H (X' : C) := by
  refine ⟨not_isZero_coe_of_ne_bot hbot, fun Y hY_bot _ ↦ ?_⟩
  let Y' : Subobject X := Subobject.mk (Y.arrow ≫ X'.arrow)
  have hiso : (Y' : C) ≅ (Y : C) := Subobject.underlyingIso (Y.arrow ≫ X'.arrow)
  have hY'_bot : Y' ≠ ⊥ := fun h0 ↦ hY_bot ((isZero_coe_iff_eq_bot Y).mp
    (IsZero.of_iso ((isZero_coe_iff_eq_bot Y').mpr h0) hiso.symm))
  rw [← H.slope_of_iso hiso]
  exact hmax Y' hY'_bot

/-- Proposition `(4.7)`: any object `X : C` of rank `1` is stable. -/
theorem isStable_of_objRank_eq_one {X : C} (hrk : H.objRank X = 1) : IsStable H X := by
  have hX : ¬ IsZero X := fun hz ↦ by
    have := H.objRank_zero_of_isZero hz
    omega
  rw [H.isStable_iff_forall_strict hX]
  intro s hbot htop
  have h1 : 0 < H.objRank (s.1 : C) := H.objRank_pos (not_isZero_coe_of_ne_bot hbot)
  have h2 : 0 < H.objRank s.quotObj := H.objRank_pos (H.not_isZero_quotObj_of_ne_top s htop)
  have hadd := H.objRank_add_of_conflation s.conflation
  dsimp at hadd
  omega

/-- Proposition `(4.7)`: any object `X : C` of rank `1` is semistable. -/
theorem isSemistable_of_objRank_eq_one {X : C} (hrk : H.objRank X = 1) : IsSemistable H X :=
  (H.isStable_of_objRank_eq_one hrk).isSemistable

end MaximalSlopeAndRankOne

/-! ### Proposition (4.8): Extension and biproduct closure -/

section ExtensionClosure

include H

/-- In a conflation `0 → X₁ → X₂ → X₃ → 0` with `X₁, X₃` nonzero of slope `μ`, the middle term
`X₂` also has slope `μ`. -/
theorem slope_eq_of_conflation {S : ShortComplex C} (hS : E.Conflation S) {μ : SlopeSpace V}
    (h₁ : ¬ IsZero S.X₁) (hμ₁ : H.slope S.X₁ = μ)
    (h₃ : ¬ IsZero S.X₃) (hμ₃ : H.slope S.X₃ = μ) :
    H.slope S.X₂ = μ := by
  rcases H.slope_conflation_trichotomy hS h₁ h₃ with ⟨h12, h23⟩ | ⟨h32, h21⟩ | ⟨h12, _⟩
  · rw [hμ₁] at h12
    rw [hμ₃] at h23
    exact absurd (lt_trans h12 h23) (lt_irrefl _)
  · rw [hμ₃] at h32
    rw [hμ₁] at h21
    exact absurd (lt_trans h32 h21) (lt_irrefl _)
  · exact h12.symm.trans hμ₁

/-- Proposition `(4.8)`: in a short strict exact sequence `0 → X₁ → X₂ → X₃ → 0`, if `X₁` and
`X₃` are semistable of the same slope `μ`, then `X₂` is also semistable of slope `μ`. -/
theorem isSemistable_of_conflation {S : ShortComplex C} (hS : E.Conflation S) {μ : SlopeSpace V}
    (h₁ : IsSemistable H S.X₁) (hμ₁ : H.slope S.X₁ = μ)
    (h₃ : IsSemistable H S.X₃) (hμ₃ : H.slope S.X₃ = μ) :
    IsSemistable H S.X₂ ∧ H.slope S.X₂ = μ := by
  have hX₂_ne : ¬ IsZero S.X₂ := H.not_isZero_X₂_of_conflation_of_not_isZero_X₁ hS h₁.1
  have hX₂_μ : H.slope S.X₂ = μ := H.slope_eq_of_conflation hS h₁.1 hμ₁ h₃.1 hμ₃
  refine ⟨?_, hX₂_μ⟩
  rw [H.isSemistable_iff_forall_strict hX₂_ne, hX₂_μ]
  intro Y hY_bot _
  have hY_ne : ¬ IsZero (Y.1 : C) := not_isZero_coe_of_ne_bot hY_bot
  have hmono_f : Mono S.f := (E.isKernelCokernelPair _ hS).mono_f
  let X₁Sub : StrictSubobject E S.X₂ :=
    ⟨Subobject.mk S.f, (isStrictSubobject_mk_iff E S.f).mpr (E.isInflation_f hS)⟩
  let eX₁ : (X₁Sub.1 : C) ≅ S.X₁ := Subobject.underlyingIso S.f
  have heX₁ : eX₁.hom ≫ S.f = X₁Sub.1.arrow := Subobject.underlyingIso_hom_comp_eq_mk S.f
  have hz_top : X₁Sub.1.arrow ≫ S.g = 0 := by
    rw [← heX₁, Category.assoc, S.zero, comp_zero]
  let S_top := ShortComplex.mk X₁Sub.1.arrow S.g hz_top
  have hc_top : E.Conflation S_top :=
    E.conflation_of_iso (ShortComplex.isoMk eX₁.symm (Iso.refl _) (Iso.refl _)
      (by dsimp [S_top]; rw [Category.comp_id, ← heX₁, Iso.inv_hom_id_assoc])
      (by dsimp [S_top]; rw [Category.id_comp, Category.comp_id])) hS
  let I : Subobject S.X₂ := H.infSubobj Y.1 X₁Sub.1
  have hI_strict : IsStrictSubobject E I := H.isStrictSubobject_inf Y.2 X₁Sub.2
  have hinf_I : E.IsInflation (Subobject.ofLE I Y.1 (H.infSubobj_le_left Y.1 X₁Sub.1)) :=
    H.isInflation_ofLE_of_isStrictSubobject (H.infSubobj_le_left Y.1 X₁Sub.1) hI_strict
  obtain ⟨Q, p₁, hz₁, hc₁⟩ :=
    (ConflationClass.isInflation_iff E.toConflationClass _).mp hinf_I
  have hI_bound : ¬ IsZero (I : C) → H.slope (I : C) ≤ μ := by
    intro hI_ne
    let I' : Subobject S.X₁ :=
      Subobject.mk (Subobject.ofLE I X₁Sub.1 (H.infSubobj_le_right Y.1 X₁Sub.1) ≫ eX₁.hom)
    have hisoI : (I' : C) ≅ (I : C) :=
      Subobject.underlyingIso
        (Subobject.ofLE I X₁Sub.1 (H.infSubobj_le_right Y.1 X₁Sub.1) ≫ eX₁.hom)
    have hI'_bot : I' ≠ ⊥ := fun h0 ↦ hI_ne
      (IsZero.of_iso ((isZero_coe_iff_eq_bot I').mpr h0) hisoI.symm)
    rw [← H.slope_of_iso hisoI, ← hμ₁]
    exact H.slope_le_of_isSemistable h₁ I' hI'_bot
  have hinf_U : E.IsInflation
      (Subobject.ofLE X₁Sub.1 (H.supSubobj Y.1 X₁Sub.1) (H.le_supSubobj_right Y.1 X₁Sub.1)) :=
    H.isInflation_ofLE_of_isStrictSubobject (H.le_supSubobj_right Y.1 X₁Sub.1) X₁Sub.2
  obtain ⟨Q₂, p₂, hz₂, hc₂⟩ :=
    (ConflationClass.isInflation_iff E.toConflationClass _).mp hinf_U
  have hisoQ : Q ≅ Q₂ := by
    have : IsIso (H.secondIsoMap Y.1 X₁Sub.1 hc₁ hc₂) :=
      H.isIso_secondIsoMap Y.1 X₁Sub.1 hc₁ hc₂
    exact asIso (H.secondIsoMap Y.1 X₁Sub.1 hc₁ hc₂)
  have hmonoQ₂ : Mono (H.secondIsoQuotMap Y.1 X₁Sub.1 hc₂ hc_top) :=
    H.mono_secondIsoQuotMap Y.1 X₁Sub.1 hc₂ hc_top
  have hQ_bound : ¬ IsZero Q → H.slope Q ≤ μ := by
    intro hQ_ne
    let mQ : Q ⟶ S.X₃ := hisoQ.hom ≫ H.secondIsoQuotMap Y.1 X₁Sub.1 hc₂ hc_top
    let Q' : Subobject S.X₃ := Subobject.mk mQ
    have hisoQ' : (Q' : C) ≅ Q := Subobject.underlyingIso mQ
    have hQ'_bot : Q' ≠ ⊥ := fun h0 ↦ hQ_ne
      (IsZero.of_iso ((isZero_coe_iff_eq_bot Q').mpr h0) hisoQ'.symm)
    rw [← H.slope_of_iso hisoQ', ← hμ₃]
    exact H.slope_le_of_isSemistable h₃ Q' hQ'_bot
  by_cases hI_zero : IsZero (I : C)
  · have : IsIso p₁ := isIso_g_of_conflation_of_isZero_X₁ hc₁ hI_zero
    have hQ_ne : ¬ IsZero Q := fun hQ ↦ hY_ne (IsZero.of_iso hQ (asIso p₁))
    rw [H.slope_of_iso (asIso p₁)]
    exact hQ_bound hQ_ne
  · by_cases hQ_zero : IsZero Q
    · have : IsIso (Subobject.ofLE I Y.1 (H.infSubobj_le_left Y.1 X₁Sub.1)) :=
        isIso_f_of_conflation_of_isZero_X₃ hc₁ hQ_zero
      rw [← H.slope_of_iso (asIso (Subobject.ofLE I Y.1 (H.infSubobj_le_left Y.1 X₁Sub.1)))]
      exact hI_bound hI_zero
    · rcases H.slope_conflation_trichotomy hc₁ hI_zero hQ_zero with
        ⟨_, h23⟩ | ⟨_, h21⟩ | ⟨h12, _⟩
      · exact h23.le.trans (hQ_bound hQ_zero)
      · exact h21.le.trans (hI_bound hI_zero)
      · have h12' : H.slope (I : C) = H.slope (Y.1 : C) := h12
        rw [← h12']
        exact hI_bound hI_zero

/-- Proposition `(4.8)`: the binary biproduct `X' ⊞ X''` of two semistable objects of slope `μ`
is semistable of slope `μ`. -/
theorem isSemistable_biprod {X' X'' : C} {μ : SlopeSpace V}
    (h₁ : IsSemistable H X') (hμ₁ : H.slope X' = μ)
    (h₂ : IsSemistable H X'') (hμ₂ : H.slope X'' = μ) :
    IsSemistable H (X' ⊞ X'') ∧ H.slope (X' ⊞ X'') = μ :=
  H.isSemistable_of_conflation (E.conflation_biprodShortComplex X' X'') h₁ hμ₁ h₂ hμ₂

/-- Slope of a binary biproduct of two nonzero objects of the same slope `μ`. -/
theorem slope_biprod {X' X'' : C} {μ : SlopeSpace V}
    (h₁ : ¬ IsZero X') (hμ₁ : H.slope X' = μ)
    (h₂ : ¬ IsZero X'') (hμ₂ : H.slope X'' = μ) :
    H.slope (X' ⊞ X'') = μ :=
  H.slope_eq_of_conflation (E.conflation_biprodShortComplex X' X'') h₁ hμ₁ h₂ hμ₂

end ExtensionClosure

/-! ### Proposition (4.9): Strict subobjects and quotients of equal slope -/

section SubobjectQuotientSlope

include H

/-- Proposition `(4.9)`: any nonzero strict subobject of slope `μ` of a semistable object of
slope `μ` is semistable. -/
theorem isSemistable_of_strictSubobject_of_slope_eq {X : C} {μ : SlopeSpace V}
    (hX : IsSemistable H X) (hμ : H.slope X = μ) (s : StrictSubobject E X)
    (hbot : s.1 ≠ ⊥) (hsμ : H.slope (s.1 : C) = μ) :
    IsSemistable H (s.1 : C) := by
  refine ⟨not_isZero_coe_of_ne_bot hbot, fun Y hY_bot _ ↦ ?_⟩
  let Y' : Subobject X := Subobject.mk (Y.arrow ≫ s.1.arrow)
  have hiso : (Y' : C) ≅ (Y : C) := Subobject.underlyingIso (Y.arrow ≫ s.1.arrow)
  have hY'_bot : Y' ≠ ⊥ := fun h0 ↦ hY_bot ((isZero_coe_iff_eq_bot Y).mp
    (IsZero.of_iso ((isZero_coe_iff_eq_bot Y').mpr h0) hiso.symm))
  rw [← H.slope_of_iso hiso, hsμ, ← hμ]
  exact H.slope_le_of_isSemistable hX Y' hY'_bot

/-- Proposition `(4.9)`: any nonzero strict quotient of slope `μ` of a semistable object of
slope `μ` is semistable. -/
theorem isSemistable_of_strictQuot_of_slope_eq {X : C} {μ : SlopeSpace V}
    (hX : IsSemistable H X) (hμ : H.slope X = μ) (s : StrictSubobject E X)
    (htop : s.1 ≠ ⊤) (hqμ : H.slope s.quotObj = μ) :
    IsSemistable H s.quotObj := by
  have hQ_ne : ¬ IsZero s.quotObj := H.not_isZero_quotObj_of_ne_top s htop
  rw [H.isSemistable_iff_forall_quot hQ_ne]
  intro t _ ht_top
  have hdef : E.IsDeflation (s.quotπ ≫ t.quotπ) :=
    E.isDeflation_comp s.quotπ t.quotπ
      (E.isDeflation_g s.conflation) (E.isDeflation_g t.conflation)
  obtain ⟨K, k, hzk, hconfK⟩ :=
    (ConflationClass.isDeflation_iff E.toConflationClass _).mp hdef
  have : Mono k := (E.isKernelCokernelPair _ hconfK).mono_f
  let u : StrictSubobject E X :=
    ⟨Subobject.mk k, (isStrictSubobject_mk_iff E k).mpr (E.isInflation_f hconfK)⟩
  let eK : (u.1 : C) ≅ K := Subobject.underlyingIso k
  have heK : eK.hom ≫ k = u.1.arrow := Subobject.underlyingIso_hom_comp_eq_mk k
  have hzu : u.1.arrow ≫ (s.quotπ ≫ t.quotπ) = 0 := by
    rw [← heK, Category.assoc, hzk, comp_zero]
  let S_u := ShortComplex.mk u.1.arrow (s.quotπ ≫ t.quotπ) hzu
  have hconf_u : E.Conflation S_u :=
    E.conflation_of_iso (S := ShortComplex.mk k (s.quotπ ≫ t.quotπ) hzk) (T := S_u)
      (ShortComplex.isoMk eK.symm (Iso.refl _) (Iso.refl _)
        (by dsimp [S_u]; rw [Category.comp_id, ← heK, Iso.inv_hom_id_assoc])
        (by dsimp [S_u]; rw [Category.id_comp, Category.comp_id])) hconfK
  have hisoQ : u.quotObj ≅ t.quotObj :=
    IsColimit.coconePointUniqueUpToIso
      (E.isKernelCokernelPair _ u.conflation).gIsCokernel
      (E.isKernelCokernelPair _ hconf_u).gIsCokernel
  have hu_top : u.1 ≠ ⊤ := fun hu ↦
    H.not_isZero_quotObj_of_ne_top t ht_top
      (IsZero.of_iso (isZero_quotObj_of_eq_top u hu) hisoQ.symm)
  rw [← H.slope_of_iso hisoQ, hqμ, ← hμ]
  exact H.slope_le_quotObj_of_isSemistable hX u hu_top

end SubobjectQuotientSlope

/-! ### Proposition (4.10): Kernels and images of morphisms between semistable objects -/

section KernelImageSemistable

include H

/-- Proposition `(4.10)`: if `f : X ⟶ Y` is a morphism between semistable objects of slope `μ`
and `kernel f` is nonzero, then `kernel f` is semistable of slope `μ`. -/
theorem isSemistable_kernel_of_ne_zero {X Y : C} (f : X ⟶ Y) {μ : SlopeSpace V}
    (hX : IsSemistable H X) (hXμ : H.slope X = μ)
    (hY : IsSemistable H Y) (hYμ : H.slope Y = μ) :
    let _ := H.hasKernel f
    ¬ IsZero (kernel f) → IsSemistable H (kernel f) ∧ H.slope (kernel f) = μ := by
  dsimp only
  let _ := H.hasKernel f
  let _ := H.hasImage f
  intro hker_ne
  let kSub : StrictSubobject E X :=
    ⟨Subobject.mk (kernel.ι f),
      (isStrictSubobject_mk_iff E (kernel.ι f)).mpr (H.isInflation_kernel_ι f)⟩
  let ek : (kSub.1 : C) ≅ kernel f := Subobject.underlyingIso (kernel.ι f)
  have hk_bot : kSub.1 ≠ ⊥ := fun h0 ↦ hker_ne
    (IsZero.of_iso ((isZero_coe_iff_eq_bot kSub.1).mpr h0) ek.symm)
  have hconf := H.conflation_kernel_factorThruImage f
  dsimp only at hconf
  by_cases himg_zero : IsZero (image f)
  · have : IsIso (kernel.ι f) := isIso_f_of_conflation_of_isZero_X₃ hconf himg_zero
    have hk_slope : H.slope (kernel f) = μ :=
      (H.slope_of_iso (asIso (kernel.ι f))).trans hXμ
    have hkSub_slope : H.slope (kSub.1 : C) = μ := (H.slope_of_iso ek).trans hk_slope
    have hkSub_ss : IsSemistable H (kSub.1 : C) :=
      H.isSemistable_of_strictSubobject_of_slope_eq hX hXμ kSub hk_bot hkSub_slope
    refine ⟨⟨hker_ne, fun Z hZ_bot _ ↦ ?_⟩, hk_slope⟩
    let Z' : Subobject (kSub.1 : C) := Subobject.mk (Z.arrow ≫ ek.inv)
    have hisoZ : (Z' : C) ≅ (Z : C) := Subobject.underlyingIso (Z.arrow ≫ ek.inv)
    have hZ'_bot : Z' ≠ ⊥ := fun h0 ↦ hZ_bot ((isZero_coe_iff_eq_bot Z).mp
      (IsZero.of_iso ((isZero_coe_iff_eq_bot Z').mpr h0) hisoZ.symm))
    rw [← H.slope_of_iso hisoZ, ← H.slope_of_iso ek]
    exact H.slope_le_of_isSemistable hkSub_ss Z' hZ'_bot
  · let imgSub : Subobject Y := Subobject.mk (image.ι f)
    have himg_bot : imgSub ≠ ⊥ := fun h0 ↦ himg_zero
      (IsZero.of_iso ((isZero_coe_iff_eq_bot imgSub).mpr h0)
        (Subobject.underlyingIso (image.ι f)).symm)
    have hk_le : H.slope (kernel f) ≤ μ := by
      rw [← H.slope_of_iso ek, ← hXμ]
      exact H.slope_le_of_isSemistable hX kSub.1 hk_bot
    have himg_le : H.slope (image f) ≤ μ := by
      rw [← H.slope_of_iso (Subobject.underlyingIso (image.ι f)), ← hYμ]
      exact H.slope_le_of_isSemistable hY imgSub himg_bot
    have hk_slope : H.slope (kernel f) = μ := by
      rcases H.slope_conflation_trichotomy hconf hker_ne himg_zero with
        ⟨_, h23⟩ | ⟨_, h21⟩ | ⟨h12, _⟩
      · rw [hXμ] at h23
        exact absurd (lt_of_lt_of_le h23 himg_le) (lt_irrefl _)
      · exact le_antisymm hk_le (hXμ ▸ h21.le)
      · exact h12.trans hXμ
    have hkSub_slope : H.slope (kSub.1 : C) = μ := (H.slope_of_iso ek).trans hk_slope
    have hkSub_ss : IsSemistable H (kSub.1 : C) :=
      H.isSemistable_of_strictSubobject_of_slope_eq hX hXμ kSub hk_bot hkSub_slope
    refine ⟨⟨hker_ne, fun Z hZ_bot _ ↦ ?_⟩, hk_slope⟩
    let Z' : Subobject (kSub.1 : C) := Subobject.mk (Z.arrow ≫ ek.inv)
    have hisoZ : (Z' : C) ≅ (Z : C) := Subobject.underlyingIso (Z.arrow ≫ ek.inv)
    have hZ'_bot : Z' ≠ ⊥ := fun h0 ↦ hZ_bot ((isZero_coe_iff_eq_bot Z).mp
      (IsZero.of_iso ((isZero_coe_iff_eq_bot Z').mpr h0) hisoZ.symm))
    rw [← H.slope_of_iso hisoZ, ← H.slope_of_iso ek]
    exact H.slope_le_of_isSemistable hkSub_ss Z' hZ'_bot

/-- Proposition `(4.10)`: for any morphism `f : X ⟶ Y` between semistable objects of slope `μ`,
`kernel f` is either zero or semistable of slope `μ`. -/
theorem isSemistable_or_isZero_kernel {X Y : C} (f : X ⟶ Y) {μ : SlopeSpace V}
    (hX : IsSemistable H X) (hXμ : H.slope X = μ)
    (hY : IsSemistable H Y) (hYμ : H.slope Y = μ) :
    let _ := H.hasKernel f
    IsZero (kernel f) ∨ (IsSemistable H (kernel f) ∧ H.slope (kernel f) = μ) := by
  dsimp only
  let _ := H.hasKernel f
  by_cases hz : IsZero (kernel f)
  · exact Or.inl hz
  · exact Or.inr (H.isSemistable_kernel_of_ne_zero f hX hXμ hY hYμ hz)

/-- Proposition `(4.10)`: if `f : X ⟶ Y` is a morphism between semistable objects of slope `μ`
and `image f` is nonzero, then `image f` is semistable of slope `μ`. -/
theorem isSemistable_image_of_ne_zero {X Y : C} (f : X ⟶ Y) {μ : SlopeSpace V}
    (hX : IsSemistable H X) (hXμ : H.slope X = μ)
    (hY : IsSemistable H Y) (hYμ : H.slope Y = μ) :
    let _ := H.hasImage f
    ¬ IsZero (image f) → IsSemistable H (image f) ∧ H.slope (image f) = μ := by
  dsimp only
  let _ := H.hasKernel f
  let _ := H.hasImage f
  intro himg_ne
  let kSub : StrictSubobject E X :=
    ⟨Subobject.mk (kernel.ι f),
      (isStrictSubobject_mk_iff E (kernel.ι f)).mpr (H.isInflation_kernel_ι f)⟩
  let ek : (kSub.1 : C) ≅ kernel f := Subobject.underlyingIso (kernel.ι f)
  have hek : ek.hom ≫ kernel.ι f = kSub.1.arrow := Subobject.underlyingIso_hom_comp_eq_mk _
  have hconf := H.conflation_kernel_factorThruImage f
  dsimp only at hconf
  have hz_orig : kernel.ι f ≫ Limits.factorThruImage f = 0 := by
    rw [← cancel_mono (Limits.image.ι f), Category.assoc, Limits.image.fac,
      kernel.condition, zero_comp]
  have hzkSub : kSub.1.arrow ≫ Limits.factorThruImage f = 0 := by
    rw [← hek, Category.assoc, hz_orig, comp_zero]
  let S_kSub := ShortComplex.mk kSub.1.arrow (Limits.factorThruImage f) hzkSub
  have hconf_kSub : E.Conflation S_kSub :=
    E.conflation_of_iso (S := ShortComplex.mk (kernel.ι f) (Limits.factorThruImage f) hz_orig)
      (T := S_kSub)
      (ShortComplex.isoMk ek.symm (Iso.refl _) (Iso.refl _)
        (by dsimp [S_kSub]; rw [Category.comp_id, ← hek, Iso.inv_hom_id_assoc])
        (by dsimp [S_kSub]; rw [Category.id_comp, Category.comp_id])) hconf
  have hisoQ : kSub.quotObj ≅ image f :=
    IsColimit.coconePointUniqueUpToIso
      (E.isKernelCokernelPair _ kSub.conflation).gIsCokernel
      (E.isKernelCokernelPair _ hconf_kSub).gIsCokernel
  have hk_top : kSub.1 ≠ ⊤ := fun hk ↦
    himg_ne (IsZero.of_iso (isZero_quotObj_of_eq_top kSub hk) hisoQ.symm)
  let imgSub : Subobject Y := Subobject.mk (image.ι f)
  have himg_bot : imgSub ≠ ⊥ := fun h0 ↦ himg_ne
    (IsZero.of_iso ((isZero_coe_iff_eq_bot imgSub).mpr h0)
      (Subobject.underlyingIso (image.ι f)).symm)
  have himg_le : H.slope (image f) ≤ μ := by
    rw [← H.slope_of_iso (Subobject.underlyingIso (image.ι f)), ← hYμ]
    exact H.slope_le_of_isSemistable hY imgSub himg_bot
  have himg_ge : μ ≤ H.slope (image f) := by
    rw [← H.slope_of_iso hisoQ, ← hXμ]
    exact H.slope_le_quotObj_of_isSemistable hX kSub hk_top
  have himg_slope : H.slope (image f) = μ := le_antisymm himg_le himg_ge
  have hq_slope : H.slope kSub.quotObj = μ := (H.slope_of_iso hisoQ).trans himg_slope
  have hq_ss : IsSemistable H kSub.quotObj :=
    H.isSemistable_of_strictQuot_of_slope_eq hX hXμ kSub hk_top hq_slope
  refine ⟨⟨himg_ne, fun Z hZ_bot _ ↦ ?_⟩, himg_slope⟩
  let Z' : Subobject kSub.quotObj := Subobject.mk (Z.arrow ≫ hisoQ.inv)
  have hisoZ : (Z' : C) ≅ (Z : C) := Subobject.underlyingIso (Z.arrow ≫ hisoQ.inv)
  have hZ'_bot : Z' ≠ ⊥ := fun h0 ↦ hZ_bot ((isZero_coe_iff_eq_bot Z).mp
    (IsZero.of_iso ((isZero_coe_iff_eq_bot Z').mpr h0) hisoZ.symm))
  rw [← H.slope_of_iso hisoZ, ← H.slope_of_iso hisoQ]
  exact H.slope_le_of_isSemistable hq_ss Z' hZ'_bot

/-- Proposition `(4.10)`: for any morphism `f : X ⟶ Y` between semistable objects of slope `μ`,
`image f` is either zero or semistable of slope `μ`. -/
theorem isSemistable_or_isZero_image {X Y : C} (f : X ⟶ Y) {μ : SlopeSpace V}
    (hX : IsSemistable H X) (hXμ : H.slope X = μ)
    (hY : IsSemistable H Y) (hYμ : H.slope Y = μ) :
    let _ := H.hasImage f
    IsZero (image f) ∨ (IsSemistable H (image f) ∧ H.slope (image f) = μ) := by
  dsimp only
  let _ := H.hasImage f
  by_cases hz : IsZero (image f)
  · exact Or.inl hz
  · exact Or.inr (H.isSemistable_image_of_ne_zero f hX hXμ hY hYμ hz)

/-- Proposition `(4.10)`: for any morphism `f : X ⟶ Y` between semistable objects of slope `μ`,
the image subobject `Subobject.mk (image.ι f)` is strict in `Y`. -/
theorem isStrictSubobject_imageSubobj_of_semistable {X Y : C} (f : X ⟶ Y) {μ : SlopeSpace V}
    (hX : IsSemistable H X) (hXμ : H.slope X = μ)
    (hY : IsSemistable H Y) (hYμ : H.slope Y = μ) :
    let _ := H.hasImage f
    IsStrictSubobject E (Subobject.mk (image.ι f)) := by
  dsimp only
  let _ := H.hasImage f
  let imgSub : Subobject Y := Subobject.mk (image.ι f)
  by_cases himg_zero : IsZero (image f)
  · have hbot : imgSub = ⊥ := (isZero_coe_iff_eq_bot imgSub).mp
      (IsZero.of_iso himg_zero (Subobject.underlyingIso (image.ι f)))
    change IsStrictSubobject E imgSub
    rw [hbot]
    exact isStrictSubobject_bot E Y
  · have himg_bot : imgSub ≠ ⊥ := fun h0 ↦ himg_zero
      (IsZero.of_iso ((isZero_coe_iff_eq_bot imgSub).mpr h0)
        (Subobject.underlyingIso (image.ι f)).symm)
    have himg_slope : H.slope (image f) = μ :=
      (H.isSemistable_image_of_ne_zero f hX hXμ hY hYμ himg_zero).2
    change IsStrictSubobject E imgSub
    refine H.isStrictSubobject_of_maximal_slope himg_bot fun Y' hY'_bot ↦ ?_
    change H.slope (Y' : C) ≤ H.slope ((Subobject.mk (image.ι f) : Subobject Y) : C)
    rw [H.slope_of_iso (Subobject.underlyingIso (image.ι f)), himg_slope, ← hYμ]
    exact H.slope_le_of_isSemistable hY Y' hY'_bot

end KernelImageSemistable

/-! ### (4.11)–(4.12): The abelian, exact, extension-closed subcategory `C^{(μ)}` -/

section SemistableSubcategory

/-- `(4.11)`: the object property defining `C^{(μ)}`: objects `X : C` that are either zero or
semistable of slope `μ`. -/
def isSemistableOfSlopeProp (μ : SlopeSpace V) : ObjectProperty C :=
  fun X ↦ IsZero X ∨ (IsSemistable H X ∧ H.slope X = μ)

theorem isSemistableOfSlopeProp_def (μ : SlopeSpace V) (X : C) :
    H.isSemistableOfSlopeProp μ X = (IsZero X ∨ (IsSemistable H X ∧ H.slope X = μ)) := rfl

@[simp]
theorem isSemistableOfSlopeProp_iff (μ : SlopeSpace V) (X : C) :
    H.isSemistableOfSlopeProp μ X ↔ IsZero X ∨ (IsSemistable H X ∧ H.slope X = μ) := Iff.rfl

theorem isSemistableOfSlopeProp_of_isZero (μ : SlopeSpace V) {X : C} (hX : IsZero X) :
    H.isSemistableOfSlopeProp μ X := Or.inl hX

theorem isSemistableOfSlopeProp_of_isSemistable (μ : SlopeSpace V) {X : C}
    (hX : IsSemistable H X) (hμ : H.slope X = μ) :
    H.isSemistableOfSlopeProp μ X := Or.inr ⟨hX, hμ⟩

/-- `(4.11)`: the full subcategory `C^{(μ)}` of semistable objects of slope `μ` together with zero
objects. -/
abbrev SemistableSubcategory (μ : SlopeSpace V) : Type _ :=
  (H.isSemistableOfSlopeProp μ).FullSubcategory

/-- `C^{(μ)}` contains a zero object. -/
theorem containsZero_isSemistableOfSlopeProp (μ : SlopeSpace V) :
    (H.isSemistableOfSlopeProp μ).ContainsZero :=
  ⟨(0 : C), isZero_zero C, Or.inl (isZero_zero C)⟩

include H in
/-- Proposition `(4.12)`: `C^{(μ)}` is closed under extensions in `(C, E)`. -/
theorem isExtensionClosed_isSemistableOfSlopeProp (μ : SlopeSpace V) :
    E.IsExtensionClosed (H.isSemistableOfSlopeProp μ) where
  prop_X₂ {S} hS h₁ h₃ := by
    rcases h₁ with h₁_zero | ⟨h₁_ss, h₁_μ⟩
    · have : IsIso S.g := isIso_g_of_conflation_of_isZero_X₁ hS h₁_zero
      rcases h₃ with h₃_zero | ⟨h₃_ss, h₃_μ⟩
      · exact Or.inl (IsZero.of_iso h₃_zero (asIso S.g))
      · refine Or.inr ⟨⟨fun h₂_zero ↦ h₃_ss.1 (IsZero.of_iso h₂_zero (asIso S.g).symm),
          fun Y hY_bot _ ↦ ?_⟩, (H.slope_of_iso (asIso S.g)).trans h₃_μ⟩
        let Y' : Subobject S.X₃ := Subobject.mk (Y.arrow ≫ S.g)
        have hisoY : (Y' : C) ≅ (Y : C) := Subobject.underlyingIso (Y.arrow ≫ S.g)
        have hY'_bot : Y' ≠ ⊥ := fun h0 ↦ hY_bot ((isZero_coe_iff_eq_bot Y).mp
          (IsZero.of_iso ((isZero_coe_iff_eq_bot Y').mpr h0) hisoY.symm))
        rw [← H.slope_of_iso hisoY, H.slope_of_iso (asIso S.g)]
        exact H.slope_le_of_isSemistable h₃_ss Y' hY'_bot
    · rcases h₃ with h₃_zero | ⟨h₃_ss, h₃_μ⟩
      · have : IsIso S.f := isIso_f_of_conflation_of_isZero_X₃ hS h₃_zero
        refine Or.inr ⟨⟨fun h₂_zero ↦ h₁_ss.1 (IsZero.of_iso h₂_zero (asIso S.f)),
          fun Y hY_bot _ ↦ ?_⟩, (H.slope_of_iso (asIso S.f).symm).trans h₁_μ⟩
        let Y' : Subobject S.X₁ := Subobject.mk (Y.arrow ≫ inv S.f)
        have hisoY : (Y' : C) ≅ (Y : C) := Subobject.underlyingIso (Y.arrow ≫ inv S.f)
        have hY'_bot : Y' ≠ ⊥ := fun h0 ↦ hY_bot ((isZero_coe_iff_eq_bot Y).mp
          (IsZero.of_iso ((isZero_coe_iff_eq_bot Y').mpr h0) hisoY.symm))
        rw [← H.slope_of_iso hisoY, H.slope_of_iso (asIso S.f).symm]
        exact H.slope_le_of_isSemistable h₁_ss Y' hY'_bot
      · exact Or.inr (H.isSemistable_of_conflation hS h₁_ss h₁_μ h₃_ss h₃_μ)

attribute [local instance] containsZero_isSemistableOfSlopeProp

include H in
/-- `C^{(μ)}` is closed under isomorphisms in `C`. -/
theorem isClosedUnderIsomorphisms_isSemistableOfSlopeProp (μ : SlopeSpace V) :
    (H.isSemistableOfSlopeProp μ).IsClosedUnderIsomorphisms :=
  (H.isExtensionClosed_isSemistableOfSlopeProp μ).isClosedUnderIsomorphisms

attribute [local instance] isClosedUnderIsomorphisms_isSemistableOfSlopeProp

include H in
/-- `C^{(μ)}` is closed under binary products in `C`. -/
theorem isClosedUnderBinaryProducts_isSemistableOfSlopeProp (μ : SlopeSpace V) :
    (H.isSemistableOfSlopeProp μ).IsClosedUnderBinaryProducts :=
  (H.isExtensionClosed_isSemistableOfSlopeProp μ).isClosedUnderBinaryProducts

attribute [local instance] isClosedUnderBinaryProducts_isSemistableOfSlopeProp

section AbelianStructure

private theorem isZero_kernel_of_src_isZero {X Y : C} (f : X ⟶ Y) (hX : IsZero X) :
    let _ := H.hasKernel f; IsZero (kernel f) := by
  dsimp only; let _ := H.hasKernel f
  rw [IsZero.iff_id_eq_zero]; exact (cancel_mono (kernel.ι f)).mp (hX.eq_of_tgt _ _)

private theorem isZero_image_of_eq_zero {X Y : C} (f : X ⟶ Y) (hf0 : f = 0) :
    let _ := H.hasImage f; IsZero (image f) := by
  dsimp only; let _ := H.hasKernel f; let _ := H.hasImage f
  have hconf := H.conflation_kernel_factorThruImage f; dsimp only at hconf
  have hfac0 : Limits.factorThruImage f = 0 :=
    (cancel_mono (Limits.image.ι f)).mp (by rw [Limits.image.fac, zero_comp]; exact hf0)
  have : Epi (Limits.factorThruImage f) := (E.isKernelCokernelPair _ hconf).epi_g
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_epi (Limits.factorThruImage f)).mp (by rw [hfac0, Category.comp_id, comp_zero])

private theorem prop_kernel_and_image_and_cokernel {μ : SlopeSpace V}
    {X Y : H.SemistableSubcategory μ} (f : X ⟶ Y) :
    let _ := H.hasKernel f.hom
    let _ := H.hasImage f.hom
    H.isSemistableOfSlopeProp μ (kernel f.hom) ∧
      H.isSemistableOfSlopeProp μ (image f.hom) ∧
      ∃ (Q : C) (p : Y.obj ⟶ Q) (hz : image.ι f.hom ≫ p = 0),
        E.Conflation (ShortComplex.mk (image.ι f.hom) p hz) ∧
          H.isSemistableOfSlopeProp μ Q := by
  dsimp only
  let _ := H.hasKernel f.hom
  let _ := H.hasImage f.hom
  have hX := X.property
  have hY := Y.property
  have hker_prop : H.isSemistableOfSlopeProp μ (kernel f.hom) := by
    rcases hX with hX_zero | ⟨hX_ss, hX_μ⟩
    · exact Or.inl (isZero_kernel_of_src_isZero H f.hom hX_zero)
    · rcases hY with hY_zero | ⟨hY_ss, hY_μ⟩
      · have hconf := H.conflation_kernel_factorThruImage f.hom
        dsimp only at hconf
        have himg_zero : IsZero (image f.hom) :=
          isZero_image_of_eq_zero H f.hom (hY_zero.eq_of_tgt _ _)
        have : IsIso (kernel.ι f.hom) := isIso_f_of_conflation_of_isZero_X₃ hconf himg_zero
        exact (H.isSemistableOfSlopeProp μ).prop_of_iso
          (asIso (kernel.ι f.hom)).symm (Or.inr ⟨hX_ss, hX_μ⟩)
      · exact H.isSemistable_or_isZero_kernel f.hom hX_ss hX_μ hY_ss hY_μ
  have himg_prop : H.isSemistableOfSlopeProp μ (image f.hom) := by
    rcases hX with hX_zero | ⟨hX_ss, hX_μ⟩
    · exact Or.inl (isZero_image_of_eq_zero H f.hom (hX_zero.eq_of_src _ _))
    · rcases hY with hY_zero | ⟨hY_ss, hY_μ⟩
      · exact Or.inl (isZero_image_of_eq_zero H f.hom (hY_zero.eq_of_tgt _ _))
      · exact H.isSemistable_or_isZero_image f.hom hX_ss hX_μ hY_ss hY_μ
  have hinf_img : E.IsInflation (Limits.image.ι f.hom) := by
    rcases himg_prop with himg_zero | ⟨himg_ss, _⟩
    · have h0 : Limits.image.ι f.hom = 0 := himg_zero.eq_of_src _ _
      rw [h0]
      refine (ConflationClass.isInflation_iff E.toConflationClass _).mpr
        ⟨Y.obj, 𝟙 Y.obj, by simp, ?_⟩
      exact E.conflation_of_splitting
        (ShortComplex.Splitting.ofIsZeroOfIsIso
          (S := ShortComplex.mk (0 : image f.hom ⟶ Y.obj) (𝟙 Y.obj) (by simp))
          himg_zero inferInstance)
    · rcases hX with hX_zero | ⟨hX_ss, hX_μ⟩
      · exact absurd (isZero_image_of_eq_zero H f.hom (hX_zero.eq_of_src _ _)) himg_ss.1
      · rcases hY with hY_zero | ⟨hY_ss, hY_μ⟩
        · exact absurd (isZero_image_of_eq_zero H f.hom (hY_zero.eq_of_tgt _ _)) himg_ss.1
        · exact (isStrictSubobject_mk_iff E (Limits.image.ι f.hom)).mp
            (H.isStrictSubobject_imageSubobj_of_semistable f.hom hX_ss hX_μ hY_ss hY_μ)
  obtain ⟨Q, p, hz, hconfQ⟩ :=
    (ConflationClass.isInflation_iff E.toConflationClass _).mp hinf_img
  have hQ_prop : H.isSemistableOfSlopeProp μ Q := by
    by_cases hQ_zero : IsZero Q
    · exact Or.inl hQ_zero
    · rcases hY with hY_zero | ⟨hY_ss, hY_μ⟩
      · exfalso
        have hp0 : p = 0 := hY_zero.eq_of_src _ _
        have hepi : Epi p := (E.isKernelCokernelPair _ hconfQ).epi_g
        have hQ0 : IsZero Q := by
          rw [IsZero.iff_id_eq_zero]
          apply (cancel_epi p).mp
          rw [hp0, Category.comp_id, comp_zero]
        exact hQ_zero hQ0
      · rcases himg_prop with himg_zero | ⟨himg_ss, himg_μ⟩
        · have : IsIso p := isIso_g_of_conflation_of_isZero_X₁ hconfQ himg_zero
          exact (H.isSemistableOfSlopeProp μ).prop_of_iso (asIso p) (Or.inr ⟨hY_ss, hY_μ⟩)
        · have hQ_μ : H.slope Q = μ := by
            rcases H.slope_conflation_trichotomy hconfQ himg_ss.1 hQ_zero with
              ⟨h12, _⟩ | ⟨_, h21⟩ | ⟨_, h23⟩
            · rw [himg_μ, hY_μ] at h12
              exact absurd h12 (lt_irrefl _)
            · rw [himg_μ, hY_μ] at h21
              exact absurd h21 (lt_irrefl _)
            · exact h23.symm.trans hY_μ
          let imgSub : StrictSubobject E Y.obj :=
            ⟨Subobject.mk (Limits.image.ι f.hom),
              (isStrictSubobject_mk_iff E (Limits.image.ι f.hom)).mpr hinf_img⟩
          let eImg : (imgSub.1 : C) ≅ image f.hom := Subobject.underlyingIso (Limits.image.ι f.hom)
          have heImg : eImg.hom ≫ Limits.image.ι f.hom = imgSub.1.arrow :=
            Subobject.underlyingIso_hom_comp_eq_mk _
          have hz_sub : imgSub.1.arrow ≫ p = 0 := by
            rw [← heImg, Category.assoc, hz, comp_zero]
          let S_sub := ShortComplex.mk imgSub.1.arrow p hz_sub
          have hconf_sub : E.Conflation S_sub :=
            E.conflation_of_iso (S := ShortComplex.mk (Limits.image.ι f.hom) p hz) (T := S_sub)
              (ShortComplex.isoMk eImg.symm (Iso.refl _) (Iso.refl _)
                (by dsimp [S_sub]; rw [Category.comp_id, ← heImg, Iso.inv_hom_id_assoc])
                (by dsimp [S_sub]; rw [Category.id_comp, Category.comp_id])) hconfQ
          have hisoQ : imgSub.quotObj ≅ Q :=
            IsColimit.coconePointUniqueUpToIso
              (E.isKernelCokernelPair _ imgSub.conflation).gIsCokernel
              (E.isKernelCokernelPair _ hconf_sub).gIsCokernel
          have himgSub_top : imgSub.1 ≠ ⊤ := fun ht ↦
            hQ_zero (IsZero.of_iso (isZero_quotObj_of_eq_top imgSub ht) hisoQ.symm)
          have hq_μ : H.slope imgSub.quotObj = μ := (H.slope_of_iso hisoQ).trans hQ_μ
          have hq_ss : IsSemistable H imgSub.quotObj :=
            H.isSemistable_of_strictQuot_of_slope_eq hY_ss hY_μ imgSub himgSub_top hq_μ
          refine Or.inr ⟨⟨hQ_zero, fun Z hZ_bot _ ↦ ?_⟩, hQ_μ⟩
          let Z' : Subobject imgSub.quotObj := Subobject.mk (Z.arrow ≫ hisoQ.inv)
          have hisoZ : (Z' : C) ≅ (Z : C) := Subobject.underlyingIso (Z.arrow ≫ hisoQ.inv)
          have hZ'_bot : Z' ≠ ⊥ := fun h0 ↦ hZ_bot ((isZero_coe_iff_eq_bot Z).mp
            (IsZero.of_iso ((isZero_coe_iff_eq_bot Z').mpr h0) hisoZ.symm))
          rw [← H.slope_of_iso hisoZ, ← H.slope_of_iso hisoQ]
          exact H.slope_le_of_isSemistable hq_ss Z' hZ'_bot
  exact ⟨hker_prop, himg_prop, Q, p, hz, hconfQ, hQ_prop⟩

private def isColimitCokernelSub {μ : SlopeSpace V} {X Y : H.SemistableSubcategory μ}
    (f : X ⟶ Y) {Q : C} {p : Y.obj ⟶ Q}
    {hzQ : let _ := H.hasImage f.hom; Limits.image.ι f.hom ≫ p = 0}
    (hconfQ : let _ := H.hasImage f.hom
      E.Conflation (ShortComplex.mk (Limits.image.ι f.hom) p hzQ))
    (hQ_prop : H.isSemistableOfSlopeProp μ Q) :
    let _ := H.hasImage f.hom
    IsColimit (CokernelCofork.ofπ (f := f) (ObjectProperty.homMk p : Y ⟶ ⟨Q, hQ_prop⟩)
      (ObjectProperty.hom_ext _ (by
        change f.hom ≫ p = 0; rw [← Limits.image.fac f.hom, Category.assoc, hzQ, comp_zero]))) := by
  let _ := H.hasKernel f.hom; let _ := H.hasImage f.hom
  have hpair_Q := E.isKernelCokernelPair _ hconfQ
  have hconf_img := H.conflation_kernel_factorThruImage f.hom; dsimp only at hconf_img
  have : Epi (Limits.factorThruImage f.hom) := (E.isKernelCokernelPair _ hconf_img).epi_g
  have : Epi p := hpair_Q.epi_g
  exact Cofork.IsColimit.mk _
    (fun s ↦ ObjectProperty.homMk (hpair_Q.desc (Cofork.π s).hom ((cancel_epi _).mp (by
      have hwC : f.hom ≫ (Cofork.π s).hom = 0 :=
        (congrArg InducedCategory.Hom.hom (Cofork.condition s)).trans (by simp)
      rw [← Category.assoc, Limits.image.fac, hwC, comp_zero]))))
    (fun s ↦ ObjectProperty.hom_ext _ (hpair_Q.g_desc _ _))
    (fun s m hm ↦ ObjectProperty.hom_ext _ ((cancel_epi p).mp
      ((congrArg InducedCategory.Hom.hom hm).trans (hpair_Q.g_desc _ _).symm)))

include H in
/-- Proposition `(4.12)`: for every slope `μ`, the full subcategory `C^{(μ)}` is an abelian
category. -/
@[instance_reducible]
def abelianSemistableSubcategory (μ : SlopeSpace V) : Abelian (H.SemistableSubcategory μ) :=
  have : HasFiniteProducts (H.SemistableSubcategory μ) :=
    hasFiniteProducts_of_has_binary_and_terminal
  Abelian.mk' fun {X Y} f ↦ by
    let _ := H.hasKernel f.hom; let _ := H.hasImage f.hom
    obtain ⟨hker_prop, himg_prop, Q, p, hzQ, hconfQ, hQ_prop⟩ :=
      prop_kernel_and_image_and_cokernel H f
    let k_sub : (⟨kernel f.hom, hker_prop⟩ : H.SemistableSubcategory μ) ⟶ X :=
      ObjectProperty.homMk (kernel.ι f.hom)
    let π_sub : X ⟶ (⟨image f.hom, himg_prop⟩ : H.SemistableSubcategory μ) :=
      ObjectProperty.homMk (Limits.factorThruImage f.hom)
    let ι_sub : (⟨image f.hom, himg_prop⟩ : H.SemistableSubcategory μ) ⟶ Y :=
      ObjectProperty.homMk (Limits.image.ι f.hom)
    let p_sub : Y ⟶ (⟨Q, hQ_prop⟩ : H.SemistableSubcategory μ) := ObjectProperty.homMk p
    have hconf_img := H.conflation_kernel_factorThruImage f.hom; dsimp only at hconf_img
    have hpair_img := E.isKernelCokernelPair _ hconf_img
    have hpair_Q := E.isKernelCokernelPair _ hconfQ
    have : Epi (Limits.factorThruImage f.hom) := hpair_img.epi_g
    have hz_img : kernel.ι f.hom ≫ Limits.factorThruImage f.hom = 0 := by
      rw [← cancel_mono (Limits.image.ι f.hom), Category.assoc, Limits.image.fac,
        kernel.condition, zero_comp]
    have hz_cok : f.hom ≫ p = 0 := by rw [← Limits.image.fac f.hom, Category.assoc, hzQ, comp_zero]
    refine ⟨{
      kernelFork := KernelFork.ofι k_sub (ObjectProperty.hom_ext _ (kernel.condition f.hom))
      isLimitKernelFork := Fork.IsLimit.mk _
        (fun s ↦ ObjectProperty.homMk (kernel.lift f.hom (Fork.ι s).hom
          ((congrArg InducedCategory.Hom.hom (Fork.condition s)).trans (by simp))))
        (fun s ↦ ObjectProperty.hom_ext _ (kernel.lift_ι f.hom _ _))
        (fun s m hm ↦ ObjectProperty.hom_ext _ ((cancel_mono (kernel.ι f.hom)).mp (by
          have hm' : m.hom ≫ kernel.ι f.hom = (Fork.ι s).hom := congrArg InducedCategory.Hom.hom hm
          simp [hm'])))
      cokernelCofork := CokernelCofork.ofπ p_sub (ObjectProperty.hom_ext _ hz_cok)
      isColimitCokernelCofork := isColimitCokernelSub H f hconfQ hQ_prop
      image := ⟨image f.hom, himg_prop⟩
      imageπ := π_sub
      ι_imageπ := ObjectProperty.hom_ext _ hz_img
      imageIsCokernel := Cofork.IsColimit.mk (CokernelCofork.ofπ (f := k_sub) π_sub
          (ObjectProperty.hom_ext _ hz_img))
        (fun s ↦ ObjectProperty.homMk (hpair_img.desc (Cofork.π s).hom
          ((congrArg InducedCategory.Hom.hom (Cofork.condition s)).trans (by simp))))
        (fun s ↦ ObjectProperty.hom_ext _ (hpair_img.g_desc _ _))
        (fun s m hm ↦ ObjectProperty.hom_ext _ ((cancel_epi (Limits.factorThruImage f.hom)).mp
          ((congrArg InducedCategory.Hom.hom hm).trans (hpair_img.g_desc _ _).symm)))
      imageι := ι_sub
      imageι_π := ObjectProperty.hom_ext _ hzQ
      imageIsKernel := Fork.IsLimit.mk (KernelFork.ofι (f := p_sub) ι_sub
          (ObjectProperty.hom_ext _ hzQ))
        (fun s ↦ ObjectProperty.homMk (hpair_Q.lift (Fork.ι s).hom
          ((congrArg InducedCategory.Hom.hom (Fork.condition s)).trans (by simp))))
        (fun s ↦ ObjectProperty.hom_ext _ (hpair_Q.lift_f _ _))
        (fun s m hm ↦ ObjectProperty.hom_ext _ ((cancel_mono (Limits.image.ι f.hom)).mp
          ((congrArg InducedCategory.Hom.hom hm).trans (hpair_Q.lift_f _ _).symm)))
      fac := ObjectProperty.hom_ext _ (Limits.image.fac f.hom)
    }⟩

end AbelianStructure

include H in
/-- Proposition `(4.12)`: the exact structure induced on `C^{(μ)}` as an extension-closed full
subcategory of `(C, E)`. -/
def exactStructureSemistableSubcategory (μ : SlopeSpace V) :
    ExactStructure (H.SemistableSubcategory μ) :=
  E.fullSubcategory (H.isSemistableOfSlopeProp μ) (H.isExtensionClosed_isSemistableOfSlopeProp μ)

include H in
/-- Proposition `(4.12)`: under the abelian structure on `C^{(μ)}`, a short complex in `C^{(μ)}`
is short exact if and only if its image in `C` is an `E`-conflation. -/
theorem shortExact_semistableSubcategory_iff_conflation (μ : SlopeSpace V)
    (S : ShortComplex (H.SemistableSubcategory μ)) :
    let _ := H.abelianSemistableSubcategory μ
    S.ShortExact ↔ E.Conflation (S.map (H.isSemistableOfSlopeProp μ).ι) := by
  let _ := H.abelianSemistableSubcategory μ
  refine ⟨fun hS ↦ ?_, fun hconf ↦ (ExactStructure.abelian_conflation _).mp <|
    (ExactStructure.abelian_conflation_iff_isKernelCokernelPair S).mpr
      ((E.isKernelCokernelPair _ hconf).of_map (H.isSemistableOfSlopeProp μ).ι)⟩
  let _ := H.hasKernel S.f.hom; let _ := H.hasImage S.f.hom
  obtain ⟨hker_prop, _, Q, p, hzQ, hconfQ, hQ_prop⟩ := prop_kernel_and_image_and_cokernel H S.f
  have hconf_img := H.conflation_kernel_factorThruImage S.f.hom; dsimp only at hconf_img
  have : Mono S.f := hS.mono_f
  have hker0 : IsZero (kernel S.f.hom) := by
    have hk : (ObjectProperty.homMk (kernel.ι S.f.hom) :
        (⟨kernel S.f.hom, hker_prop⟩ : H.SemistableSubcategory μ) ⟶ S.X₁) = 0 :=
      (cancel_mono S.f).mp (ObjectProperty.hom_ext _ (by simp [kernel.condition]))
    have hι0 : kernel.ι S.f.hom = 0 := (congrArg InducedCategory.Hom.hom hk).trans rfl
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono (kernel.ι S.f.hom)).mp (by simp [hι0])
  have : IsIso (Limits.factorThruImage S.f.hom) :=
    isIso_g_of_conflation_of_isZero_X₁ hconf_img hker0
  have hcolim_p := isColimitCokernelSub H S.f hconfQ hQ_prop
  let eQ : (⟨Q, hQ_prop⟩ : H.SemistableSubcategory μ) ≅ S.X₃ :=
    IsColimit.coconePointUniqueUpToIso hcolim_p hS.gIsCokernel
  have heQ : p ≫ eQ.hom.hom = S.g.hom := congrArg InducedCategory.Hom.hom
    (IsColimit.comp_coconePointUniqueUpToIso_hom hcolim_p hS.gIsCokernel WalkingParallelPair.one)
  exact E.conflation_of_iso (S := ShortComplex.mk (Limits.image.ι S.f.hom) p hzQ)
    (ShortComplex.isoMk (asIso (Limits.factorThruImage S.f.hom)).symm (Iso.refl _)
      ((H.isSemistableOfSlopeProp μ).ι.mapIso eQ)
      (by dsimp; rw [Category.comp_id, IsIso.inv_comp_eq]; exact (Limits.image.fac _).symm)
      (by simpa using heQ.symm)) hconfQ
include H in
/-- Theorem `(1.6)(1)` / Proposition `(4.12)`: the canonical abelian exact structure on `C^{(μ)}`
coincides with the exact structure induced from `(C, E)`. -/
theorem exactStructure_abelian_semistableSubcategory_eq (μ : SlopeSpace V) :
    let _ := H.abelianSemistableSubcategory μ
    ExactStructure.abelian (H.SemistableSubcategory μ) =
      H.exactStructureSemistableSubcategory μ := by
  dsimp only; let _ := H.abelianSemistableSubcategory μ
  ext S; rw [ExactStructure.abelian_conflation, exactStructureSemistableSubcategory,
    ExactStructure.fullSubcategory_conflation_iff]
  exact H.shortExact_semistableSubcategory_iff_conflation μ S
include H in
/-- Theorem `(1.6)(1)` / Proposition `(4.12)`: the inclusion `C^{(μ)} ⥤ C` is conflation-exact
with respect to the canonical abelian exact structure on `C^{(μ)}`. -/
theorem isConflationExact_abelianSemistableSubcategory_ι (μ : SlopeSpace V) :
    let _ := H.abelianSemistableSubcategory μ
    (ExactStructure.abelian (H.SemistableSubcategory μ)).IsConflationExact E
      (H.isSemistableOfSlopeProp μ).ι := by
  dsimp only; let _ := H.abelianSemistableSubcategory μ
  rw [H.exactStructure_abelian_semistableSubcategory_eq μ]
  exact E.isConflationExact_ι (H.isExtensionClosed_isSemistableOfSlopeProp μ)
include H in
/-- Theorem `(1.6)(1)` / Proposition `(4.12)`: the inclusion `C^{(μ)} ⥤ C` reflects conflations
with respect to the canonical abelian exact structure on `C^{(μ)}`. -/
theorem reflectsConflations_abelianSemistableSubcategory_ι (μ : SlopeSpace V) :
    let _ := H.abelianSemistableSubcategory μ
    (ExactStructure.abelian (H.SemistableSubcategory μ)).ReflectsConflations E
      (H.isSemistableOfSlopeProp μ).ι := by
  dsimp only; let _ := H.abelianSemistableSubcategory μ
  rw [H.exactStructure_abelian_semistableSubcategory_eq μ]
  exact E.reflectsConflations_ι (H.isExtensionClosed_isSemistableOfSlopeProp μ)
include H in
/-- Proposition `(4.12)`: the inclusion functor `C^{(μ)} ⥤ C` is conflation-exact. -/
theorem isConflationExact_semistableSubcategory_ι (μ : SlopeSpace V) :
    (H.exactStructureSemistableSubcategory μ).IsConflationExact E
      (H.isSemistableOfSlopeProp μ).ι :=
  E.isConflationExact_ι (H.isExtensionClosed_isSemistableOfSlopeProp μ)
include H in
/-- Proposition `(4.12)`: the inclusion functor `C^{(μ)} ⥤ C` reflects conflations. -/
theorem reflectsConflations_semistableSubcategory_ι (μ : SlopeSpace V) :
    (H.exactStructureSemistableSubcategory μ).ReflectsConflations E
      (H.isSemistableOfSlopeProp μ).ι :=
  E.reflectsConflations_ι (H.isExtensionClosed_isSemistableOfSlopeProp μ)
end SemistableSubcategory
end HNCategoryData
end
end Papers.arxiv_2003_11950
