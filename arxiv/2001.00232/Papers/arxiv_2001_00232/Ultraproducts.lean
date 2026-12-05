module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis Hartonas, "A Characterization
   Result for Non-Distributive Logics", arXiv:2001.00232v1, https://arxiv.org/abs/2001.00232.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_00232.Defs
public import PaperLib.ModelTheory.MultiSorted.Defs
public import PaperLib.ModelTheory.MultiSorted.Syntax
public import PaperLib.ModelTheory.MultiSorted.WithConstants
public import PaperLib.ModelTheory.MultiSorted.ElementaryMap
public import PaperLib.ModelTheory.ManySorted.Ultraproduct
public import PaperLib.ModelTheory.ManySorted.Unification.Syntax
public import PaperLib.ModelTheory.Saturation.CountablyIncomplete

import PaperLib.ModelTheory.MultiSorted.Basic
import PaperLib.ModelTheory.MultiSorted.Compactness
import PaperLib.ModelTheory.Saturation.GoodUltrafilter
import PaperLib.ModelTheory.Saturation.SaturatedUltrapower
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Sorted Ultraproducts, Ultrapowers, and $\omega$-Saturated Extensions

Formalizes Sections 4.3–4.4 of Chrysafis Hartonas, *A Characterization Result for Non-Distributive
Logics* (`arXiv:2001.00232v1`, `main.tex` L520–615):

- **Definition 4.3 & Eq. (7)**:
  `SortedFrame.ultraproduct`, `SortedFrame.ultraproduct_inc_iff`,
  `SortedFrame.ultraproduct_rel_iff`, `SortedFrame.ultrapower`.
- **Definition 4.6 & modal Łoś**: `SortedModel.ultrapower`, `SortedModel.ultrapowerConst`,
  `SortedModel.sat_ultrapower_iff`, `SortedModel.sat_ultrapowerConst_iff`.
- **Łoś's theorem (Eq. (8)) & Corollaries 4.4–4.5**:
  `msReducedProduct_realize_formula_iff`, `msUltrapower_realize_formula_iff`,
  `msUltrapower_elementarilyEquivalent`, `msUltrapower_elementaryEmbedding`,
  `msUltrapower_realize_formula_const_iff`, `msUltrapower_realize_singleSort_const_iff`,
  `msUltrapower_realize_unary_const_iff`.
- **Sorted $\omega$-saturation** (Section 4.4): `IsMSOmegaSaturated`,
  `finitelyRealized_iff_consistent_completeTheory`,
  `isMSOmegaSaturated_iff_consistent_completeTheory`, `msEquiv_isMSOmegaSaturated_iff`.
- **Theorem 4.7**: `msUltrapowerUnifySortsEquiv`,
  `isMSOmegaSaturated_of_unifySorts`, `isMSOmegaSaturated_msUltrapower_of_isCountablyIncomplete`,
  `exists_elementaryEmbedding_isMSOmegaSaturated_of_countable`,
  `exists_elementaryEmbedding_isMSOmegaSaturated`.
-/

public section

namespace Papers.arxiv_2001_00232

open Filter FirstOrder.MSLanguage
open FirstOrder (MSLanguage)
open scoped FirstOrder FirstOrder.MSLanguage

universe u v w w₁ w₂ z z₁

/-! ### Sorted Ultraproducts and Ultrapowers of Polarity Frames and Models -/

section PolarityUltraproduct

variable {τ : SimilarityType} {I : Type v}

private abbrev reducedCarrier (U : Ultrafilter I) (F : I → SortedFrame.{u} τ) (s : Sort2) :
    Type (max u v) :=
  MSReducedProduct (U : Filter I) (fun i ↦ (F i).toPolarity.carrier) s

private abbrev ultraproductPolarity (U : Ultrafilter I) (F : I → SortedFrame.{u} τ) :
    Polarity.{max u v} where
  A := reducedCarrier U F Sort2.one
  B := reducedCarrier U F Sort2.partial_
  inc a b := ∃ (fa : ∀ i, (F i).A) (fb : ∀ i, (F i).B),
    MSReducedProduct.mkCoord (U : Filter I) Sort2.one fa = a ∧
    MSReducedProduct.mkCoord (U : Filter I) Sort2.partial_ fb = b ∧
    ∀ᶠ i in (U : Filter I), (F i).inc (fa i) (fb i)

private def reducedToPolCarrier (U : Ultrafilter I) (F : I → SortedFrame.{u} τ) :
    (s : Sort2) → reducedCarrier U F s ≃ (ultraproductPolarity U F).carrier s
  | .one => _root_.Equiv.refl _
  | .partial_ => _root_.Equiv.refl _

/-- Sorted ultraproduct of a family of sorted polarity frames over an ultrafilter `U`. -/
def SortedFrame.ultraproduct (U : Ultrafilter I) (F : I → SortedFrame.{u} τ) :
    SortedFrame.{max u v} τ where
  toPolarity := ultraproductPolarity U F
  rel idx x ys :=
    ∃ (fx : ∀ i, (F i).toPolarity.carrier (τ.dist idx).outSort)
      (fys : ∀ j : Fin (τ.dist idx).arity, ∀ i, (F i).toPolarity.carrier ((τ.dist idx).argSort j)),
      reducedToPolCarrier U F (τ.dist idx).outSort
          (MSReducedProduct.mkCoord (U : Filter I) (τ.dist idx).outSort fx) = x ∧
      (∀ j, reducedToPolCarrier U F ((τ.dist idx).argSort j)
          (MSReducedProduct.mkCoord (U : Filter I) ((τ.dist idx).argSort j) (fys j)) = ys j) ∧
      ∀ᶠ i in (U : Filter I), (F i).rel idx (fx i) (fun j ↦ fys j i)

namespace SortedFrame

/-- Equivalence class `f_U` in `(SortedFrame.ultraproduct U F).toPolarity.carrier s`. -/
def ultraproductMk (U : Ultrafilter I) (F : I → SortedFrame.{u} τ) {s : Sort2}
    (f : ∀ i, (F i).toPolarity.carrier s) : (ultraproduct U F).toPolarity.carrier s :=
  reducedToPolCarrier U F s (MSReducedProduct.mkCoord (U : Filter I) s f)

/-- Canonical sortwise equivalence between `SortedFrame.ultraproduct` and `MSReducedProduct`. -/
def ultraproductEquiv (U : Ultrafilter I) (F : I → SortedFrame.{u} τ) (s : Sort2) :
    (ultraproduct U F).toPolarity.carrier s ≃
      MSReducedProduct (U : Filter I) (fun i ↦ (F i).toPolarity.carrier) s :=
  (reducedToPolCarrier U F s).symm

/-- `ultraproductEquiv` sends `ultraproductMk U F f` to `MSReducedProduct.mkCoord`. -/
@[simp, grind =] lemma ultraproductEquiv_mk (U : Ultrafilter I) (F : I → SortedFrame.{u} τ)
    {s : Sort2} (f : ∀ i, (F i).toPolarity.carrier s) :
    ultraproductEquiv U F s (ultraproductMk U F f) =
      MSReducedProduct.mkCoord (U : Filter I) s f :=
  (reducedToPolCarrier U F s).symm_apply_apply _

/-- `(ultraproductEquiv U F s).symm` sends `MSReducedProduct.mkCoord` to `ultraproductMk`. -/
@[simp, grind =] lemma ultraproductEquiv_symm_mkCoord (U : Ultrafilter I)
    (F : I → SortedFrame.{u} τ) {s : Sort2} (f : ∀ i, (F i).toPolarity.carrier s) :
    (ultraproductEquiv U F s).symm (MSReducedProduct.mkCoord (U : Filter I) s f) =
      ultraproductMk U F f := by rfl

/-- Two sections represent the same element of `SortedFrame.ultraproduct U F` iff they agree
`U`-eventually. -/
@[simp, grind =] lemma ultraproductMk_eq_iff {U : Ultrafilter I} {F : I → SortedFrame.{u} τ}
    {s : Sort2} {f g : ∀ i, (F i).toPolarity.carrier s} :
    ultraproductMk U F f = ultraproductMk U F g ↔ ∀ᶠ i in (U : Filter I), f i = g i := by
  change (reducedToPolCarrier U F s) (MSReducedProduct.mkCoord (U : Filter I) s f) =
      (reducedToPolCarrier U F s) (MSReducedProduct.mkCoord (U : Filter I) s g) ↔ _
  rw [(reducedToPolCarrier U F s).injective.eq_iff]
  exact MSReducedProduct.coe_eq_coe_iff

/-- The quotient map `ultraproductMk U F` is surjective in each sort. -/
theorem ultraproductMk_surjective (U : Ultrafilter I) (F : I → SortedFrame.{u} τ) (s : Sort2) :
    Function.Surjective (ultraproductMk U F (s := s)) := fun x ↦ by
  obtain ⟨f, hf⟩ := MSReducedProduct.mk_surjective (U : Filter I) s (ultraproductEquiv U F s x)
  exact ⟨f, (ultraproductEquiv U F s).injective (by simpa using hf)⟩

/-- Incidence relation `I_U` on `SortedFrame.ultraproduct U F`. -/
@[simp, grind =] theorem ultraproduct_inc_iff (U : Ultrafilter I) (F : I → SortedFrame.{u} τ)
    (fa : ∀ i, (F i).A) (fb : ∀ i, (F i).B) :
    (ultraproduct U F).inc (ultraproductMk U F (s := .one) fa)
        (ultraproductMk U F (s := .partial_) fb) ↔
      ∀ᶠ i in (U : Filter I), (F i).inc (fa i) (fb i) := by
  refine ⟨fun ⟨fa', fb', hfa, hfb, hinc⟩ ↦ ?_, fun h ↦ ⟨fa, fb, rfl, rfl, h⟩⟩
  exact (hinc.and ((MSReducedProduct.coe_eq_coe_iff.mp hfa).and
    (MSReducedProduct.coe_eq_coe_iff.mp hfb))).mono fun _ ⟨hi, ha, hb⟩ ↦ ha ▸ hb ▸ hi

/-- Sorted accessibility relation `R_U` on `SortedFrame.ultraproduct U F`. -/
@[simp] theorem ultraproduct_rel_iff (U : Ultrafilter I) (F : I → SortedFrame.{u} τ)
    (idx : Fin τ.numOps) (fx : ∀ i, (F i).toPolarity.carrier (τ.dist idx).outSort)
    (fys : ∀ j : Fin (τ.dist idx).arity, ∀ i, (F i).toPolarity.carrier ((τ.dist idx).argSort j)) :
    (ultraproduct U F).rel idx (ultraproductMk U F fx) (fun j ↦ ultraproductMk U F (fys j)) ↔
      ∀ᶠ i in (U : Filter I), (F i).rel idx (fx i) (fun j ↦ fys j i) := by
  refine ⟨fun ⟨fx', fys', hfx, hfys, hrel⟩ ↦ ?_, fun h ↦ ⟨fx, fys, rfl, fun _ ↦ rfl, h⟩⟩
  have hys : ∀ᶠ i in (U : Filter I), ∀ j, fys' j i = fys j i :=
    eventually_all.mpr fun j ↦ ultraproductMk_eq_iff.mp (hfys j)
  exact (hrel.and ((ultraproductMk_eq_iff.mp hfx).and hys)).mono fun _ ⟨hr, hxi, hysi⟩ ↦ by
    rw [← hxi]; convert hr using 1; exact funext fun j ↦ (hysi j).symm

/-- Ultrapower of a sorted polarity frame `F` over `U : Ultrafilter I`. -/
abbrev ultrapower (U : Ultrafilter I) (F : SortedFrame.{u} τ) : SortedFrame.{max u v} τ :=
  ultraproduct U (fun _ ↦ F)

end SortedFrame

/-- Ultrapower of a sorted modal model `M` over an ultrafilter `U : Ultrafilter I`. -/
def SortedModel.ultrapower (U : Ultrafilter I) (M : SortedModel.{u} τ) : SortedModel.{max u v} τ
    where
  frame := M.frame.ultrapower U
  valOne k := { x | ∃ f : I → M.frame.A,
    SortedFrame.ultraproductMk U (fun _ ↦ M.frame) (s := .one) f = x ∧
    ∀ᶠ i in (U : Filter I), f i ∈ M.valOne k }
  valPartial k := { y | ∃ g : I → M.frame.B,
    SortedFrame.ultraproductMk U (fun _ ↦ M.frame) (s := .partial_) g = y ∧
    ∀ᶠ i in (U : Filter I), g i ∈ M.valPartial k }

namespace SortedModel

/-- The underlying frame of `M.ultrapower U` is `M.frame.ultrapower U`. -/
lemma ultrapower_frame (U : Ultrafilter I) (M : SortedModel.{u} τ) :
    (M.ultrapower U).frame = M.frame.ultrapower U := by rfl

/-- Equivalence class `f_U` in `(M.ultrapower U).frame.toPolarity.carrier s`. -/
def ultrapowerMk (U : Ultrafilter I) (M : SortedModel.{u} τ) {s : Sort2}
    (f : I → M.frame.toPolarity.carrier s) : (M.ultrapower U).frame.toPolarity.carrier s :=
  SortedFrame.ultraproductMk U (fun _ ↦ M.frame) f

/-- Constant-section embedding `a ↦ f_{a,U}` into a model ultrapower `M.ultrapower U`. -/
def ultrapowerConst (U : Ultrafilter I) (M : SortedModel.{u} τ) {s : Sort2}
    (x : M.frame.toPolarity.carrier s) : (M.ultrapower U).frame.toPolarity.carrier s :=
  M.ultrapowerMk U (fun _ ↦ x)

/-- Canonical sortwise equivalence between `(M.ultrapower U).frame` and `MSUltrapower`. -/
def ultrapowerEquiv (U : Ultrafilter I) (M : SortedModel.{u} τ) (s : Sort2) :
    (M.ultrapower U).frame.toPolarity.carrier s ≃ MSUltrapower U M.frame.toPolarity.carrier s :=
  SortedFrame.ultraproductEquiv U (fun _ ↦ M.frame) s

/-- `ultrapowerEquiv` sends `ultrapowerMk U M f` to the reduced-product germ of `f`. -/
@[simp, grind =] lemma ultrapowerEquiv_mk (U : Ultrafilter I) (M : SortedModel.{u} τ) {s : Sort2}
    (f : I → M.frame.toPolarity.carrier s) :
    M.ultrapowerEquiv U s (M.ultrapowerMk U f) = MSReducedProduct.mkCoord (U : Filter I) s f :=
  SortedFrame.ultraproductEquiv_mk U (fun _ ↦ M.frame) f

/-- `ultrapowerEquiv` sends `ultrapowerConst U M x` to `MSUltrapower.const`. -/
@[simp, grind =] lemma ultrapowerEquiv_const (U : Ultrafilter I) (M : SortedModel.{u} τ)
    {s : Sort2} (x : M.frame.toPolarity.carrier s) :
    M.ultrapowerEquiv U s (M.ultrapowerConst U x) =
      MSUltrapower.const U M.frame.toPolarity.carrier s x :=
  M.ultrapowerEquiv_mk U (fun _ ↦ x)

/-- Two sections represent the same element of `M.ultrapower U` iff they agree `U`-eventually. -/
@[simp, grind =] lemma ultrapowerMk_eq_iff {U : Ultrafilter I} {M : SortedModel.{u} τ} {s : Sort2}
    {f g : I → M.frame.toPolarity.carrier s} :
    M.ultrapowerMk U f = M.ultrapowerMk U g ↔ ∀ᶠ i in (U : Filter I), f i = g i :=
  SortedFrame.ultraproductMk_eq_iff

/-- `ultrapowerMk U M` is surjective in every sort. -/
theorem ultrapowerMk_surjective (U : Ultrafilter I) (M : SortedModel.{u} τ) (s : Sort2) :
    Function.Surjective (M.ultrapowerMk U (s := s)) :=
  SortedFrame.ultraproductMk_surjective U (fun _ ↦ M.frame) s

/-- Constant sections `ultrapowerConst U M` are injective in every sort. -/
@[simp, grind =] lemma ultrapowerConst_inj {U : Ultrafilter I} {M : SortedModel.{u} τ} {s : Sort2}
    {x y : M.frame.toPolarity.carrier s} :
    M.ultrapowerConst U x = M.ultrapowerConst U y ↔ x = y := by
  change M.ultrapowerMk U (fun _ ↦ x) = M.ultrapowerMk U (fun _ ↦ y) ↔ x = y; simp

/-- Polarity incidence on `M.ultrapower U` in terms of `ultrapowerMk`. -/
@[simp, grind =] lemma ultrapower_inc_iff (U : Ultrafilter I) (M : SortedModel.{u} τ)
    (fa : I → M.frame.A) (fb : I → M.frame.B) :
    (M.ultrapower U).frame.inc (M.ultrapowerMk U (s := .one) fa)
        (M.ultrapowerMk U (s := .partial_) fb) ↔
      ∀ᶠ i in (U : Filter I), M.frame.inc (fa i) (fb i) :=
  SortedFrame.ultraproduct_inc_iff U (fun _ ↦ M.frame) fa fb

/-- Sorted accessibility relation on `M.ultrapower U` in terms of `ultrapowerMk`. -/
@[simp] lemma ultrapower_rel_iff (U : Ultrafilter I) (M : SortedModel.{u} τ) (idx : Fin τ.numOps)
    (fx : I → M.frame.toPolarity.carrier (τ.dist idx).outSort)
    (fys : ∀ j : Fin (τ.dist idx).arity, I → M.frame.toPolarity.carrier ((τ.dist idx).argSort j)) :
    (M.ultrapower U).frame.rel idx (M.ultrapowerMk U fx) (fun j ↦ M.ultrapowerMk U (fys j)) ↔
      ∀ᶠ i in (U : Filter I), M.frame.rel idx (fx i) (fun j ↦ fys j i) :=
  SortedFrame.ultraproduct_rel_iff U (fun _ ↦ M.frame) idx fx fys

/-- Valuation membership of `ultrapowerMk` at sort `1` in `M.ultrapower U`. -/
lemma ultrapowerMk_mem_valOne_iff (U : Ultrafilter I) (M : SortedModel.{u} τ)
    (k : ℕ) (f : I → M.frame.A) :
    M.ultrapowerMk U (s := .one) f ∈ (M.ultrapower U).valOne k ↔
      ∀ᶠ i in (U : Filter I), f i ∈ M.valOne k := by
  refine ⟨fun ⟨f', hf', hmem⟩ ↦ ?_, fun h ↦ ⟨f, rfl, h⟩⟩
  exact (hmem.and (SortedFrame.ultraproductMk_eq_iff.mp hf')).mono fun _ ⟨hm, he⟩ ↦ he ▸ hm

/-- Valuation membership of `ultrapowerMk` at sort `∂` in `M.ultrapower U`. -/
lemma ultrapowerMk_mem_valPartial_iff (U : Ultrafilter I) (M : SortedModel.{u} τ)
    (k : ℕ) (g : I → M.frame.B) :
    M.ultrapowerMk U (s := .partial_) g ∈ (M.ultrapower U).valPartial k ↔
      ∀ᶠ i in (U : Filter I), g i ∈ M.valPartial k := by
  refine ⟨fun ⟨g', hg', hmem⟩ ↦ ?_, fun h ↦ ⟨g, rfl, h⟩⟩
  exact (hmem.and (SortedFrame.ultraproductMk_eq_iff.mp hg')).mono fun _ ⟨hm, he⟩ ↦ he ▸ hm

/-- Constant-section valuation membership at sort `1` in `M.ultrapower U`. -/
lemma ultrapowerConst_mem_valOne_iff (U : Ultrafilter I) (M : SortedModel.{u} τ)
    (k : ℕ) (a : M.frame.A) :
    M.ultrapowerConst U (s := .one) a ∈ (M.ultrapower U).valOne k ↔ a ∈ M.valOne k := by
  change M.ultrapowerMk U (s := .one) (fun _ ↦ a) ∈ (M.ultrapower U).valOne k ↔ a ∈ M.valOne k
  rw [ultrapowerMk_mem_valOne_iff, eventually_const]

/-- Constant-section valuation membership at sort `∂` in `M.ultrapower U`. -/
lemma ultrapowerConst_mem_valPartial_iff (U : Ultrafilter I)
    (M : SortedModel.{u} τ) (k : ℕ) (b : M.frame.B) :
    M.ultrapowerConst U (s := .partial_) b ∈ (M.ultrapower U).valPartial k ↔
      b ∈ M.valPartial k := by
  change M.ultrapowerMk U (s := .partial_) (fun _ ↦ b) ∈ (M.ultrapower U).valPartial k ↔
    b ∈ M.valPartial k
  rw [ultrapowerMk_mem_valPartial_iff, eventually_const]

private lemma box_ultrapower_step {U : Ultrafilter I} {X : Type u} {R : I → X → Prop} {P : X → Prop}
    (h : ∀ y : I → X, (∀ᶠ i in (U : Filter I), R i (y i)) → ∀ᶠ i in (U : Filter I), P (y i)) :
    ∀ᶠ i in (U : Filter I), ∀ x : X, R i x → P x := by
  by_contra hnot
  rw [← Ultrafilter.eventually_not] at hnot
  have hne : Nonempty X := by
    obtain ⟨_, hi₀⟩ := U.nonempty_of_mem hnot; push Not at hi₀; exact ⟨hi₀.choose⟩
  classical
  let y : I → X := fun i ↦ if h : ∃ x : X, R i x ∧ ¬ P x then h.choose else Classical.choice hne
  have hR : ∀ᶠ i in (U : Filter I), R i (y i) := hnot.mono fun _ hi ↦ by
    push Not at hi; simpa only [y, dite_eq_left hi] using hi.choose_spec.1
  exact U.empty_notMem <| (hnot.and (h y hR)).mono fun _ ⟨hi, hP⟩ ↦ by
    push Not at hi; exact (by simpa only [y, dite_eq_left hi] using hi.choose_spec.2 : ¬ P _) hP

/-- Modal Łoś theorem for ultrapowers of sorted modal models. -/
theorem sat_ultrapower_iff (U : Ultrafilter I) (M : SortedModel.{u} τ) :
    ∀ {s : Sort2} (φ : ModalFormula τ s) (f : I → M.frame.toPolarity.carrier s),
      (M.ultrapower U).Sat (M.ultrapowerMk U f) φ ↔ ∀ᶠ i in (U : Filter I), M.Sat (f i) φ
  | _, .var .one k, f => by simpa only [sat_var_one] using M.ultrapowerMk_mem_valOne_iff U k f
  | _, .var .partial_ k, g => by
    simpa only [sat_var_partial] using M.ultrapowerMk_mem_valPartial_iff U k g
  | _, .neg φ, f => by simp only [sat_neg, sat_ultrapower_iff U M φ f, Ultrafilter.eventually_not]
  | _, .imp φ ψ, f => by
    simp only [sat_imp, sat_ultrapower_iff U M φ f, sat_ultrapower_iff U M ψ f,
      Ultrafilter.eventually_imp]
  | _, .box (s := .one) β, fa => by
    simp only [sat_box_one]
    refine ⟨fun hall ↦ box_ultrapower_step (U := U) fun fb hR ↦
        (sat_ultrapower_iff U M β fb).mp (hall _ ((M.ultrapower_inc_iff U fa fb).mpr hR)),
      fun hev b hinc ↦ ?_⟩
    obtain ⟨fb, rfl⟩ := M.ultrapowerMk_surjective U .partial_ b
    exact (sat_ultrapower_iff U M β fb).mpr
      ((hev.and ((M.ultrapower_inc_iff U fa fb).mp hinc)).mono fun _ ⟨h1, h2⟩ ↦ h1 _ h2)
  | _, .box (s := .partial_) α, fb => by
    simp only [sat_box_partial]
    refine ⟨fun hall ↦ box_ultrapower_step (U := U) fun fa hR ↦
        (sat_ultrapower_iff U M α fa).mp (hall _ ((M.ultrapower_inc_iff U fa fb).mpr hR)),
      fun hev a hinc ↦ ?_⟩
    obtain ⟨fa, rfl⟩ := M.ultrapowerMk_surjective U .one a
    exact (sat_ultrapower_iff U M α fa).mpr
      ((hev.and ((M.ultrapower_inc_iff U fa fb).mp hinc)).mono fun _ ⟨h1, h2⟩ ↦ h1 _ h2)
  | _, .dia idx args, fx => by
    simp only [sat_dia]
    refine ⟨fun ⟨ws, hrel, hsat⟩ ↦ ?_, fun hev ↦ ?_⟩
    · choose fys hfys using fun j ↦ M.ultrapowerMk_surjective U _ (ws j)
      have hws : ws = fun j ↦ M.ultrapowerMk U (fys j) := funext fun j ↦ (hfys j).symm
      rw [hws] at hrel hsat
      exact (((M.ultrapower_rel_iff U idx fx fys).mp hrel).and (eventually_all.mpr fun j ↦
        (sat_ultrapower_iff U M (args j) (fys j)).mp (hsat j))).mono fun i ⟨hr, hs⟩ ↦
        ⟨fun j ↦ fys j i, hr, hs⟩
    · obtain ⟨_, ws₀, -, -⟩ := U.nonempty_of_mem hev
      classical
      let f : I → ∀ j : Fin (τ.dist idx).arity,
          M.frame.toPolarity.carrier ((τ.dist idx).argSort j) := fun i ↦
        if h : ∃ ws, M.frame.rel idx (fx i) ws ∧ ∀ j, M.Sat (ws j) (args j) then h.choose else ws₀
      refine ⟨fun j ↦ M.ultrapowerMk U (fun i ↦ f i j),
        (M.ultrapower_rel_iff U idx fx (fun j i ↦ f i j)).mpr
          (hev.mono fun _ hi ↦ by simpa only [f, dite_eq_left hi] using hi.choose_spec.1),
        fun j ↦ (sat_ultrapower_iff U M (args j) (fun i ↦ f i j)).mpr
          (hev.mono fun _ hi ↦ by simpa only [f, dite_eq_left hi] using hi.choose_spec.2 j)⟩

/-- A sorted modal model and its ultrapower satisfy the same modal formulas at constant points. -/
@[simp] theorem sat_ultrapowerConst_iff (U : Ultrafilter I) (M : SortedModel.{u} τ) {s : Sort2}
    (φ : ModalFormula τ s) (x : M.frame.toPolarity.carrier s) :
    (M.ultrapower U).Sat (M.ultrapowerConst U x) φ ↔ M.Sat x φ := by
  change (M.ultrapower U).Sat (M.ultrapowerMk U (fun _ ↦ x)) φ ↔ M.Sat x φ
  rw [sat_ultrapower_iff, eventually_const]

end SortedModel
end PolarityUltraproduct

/-! ### Multi-Sorted Łoś Theorem and Elementary Ultrapower Corollaries -/

/-- Free-variable family with a single variable `.self` of sort `s₀ : S`. -/
inductive SingleSortVar {S : Type w} (s₀ : S) : S → Type
  /-- The unique variable of sort `s₀`. -/
  | self : SingleSortVar s₀ s₀

namespace SingleSortVar

/-- Valuation assigning `x : M s₀` to the unique variable `.self` of sort `s₀`. -/
def val {S : Type w} {M : S → Type w₁} {s₀ : S} (x : M s₀) :
    ∀ s : S, SingleSortVar s₀ s → M s
  | _, .self => x

/-- Evaluating `SingleSortVar.val x` at `.self` returns `x`. -/
@[simp, grind =] lemma val_self {S : Type w} {M : S → Type w₁} {s₀ : S} (x : M s₀) :
    val x s₀ .self = x := by rfl

end SingleSortVar

/-- Many-sorted Łoś theorem for filter reduced products under uniform sort nonemptiness. -/
theorem msReducedProduct_realize_formula_iff {S : Type w} {L : MSLanguage.{u, v, w} S} {I : Type z}
    {U : Ultrafilter I} {M : I → S → Type w₁} [∀ i, L.MSStructure (M i)] {α : S → Type z₁}
    (hU : IsUniformSortNonempty U M) (φ : L.MSFormula α) (v : ∀ i s, α s → M i s) :
    φ.Realize (fun s a ↦ (fun i ↦ v i s a : MSReducedProduct (U : Filter I) M s)) ↔
      ∀ᶠ i in (U : Filter I), φ.Realize (v i) :=
  MSReducedProduct.realize_formula_iff hU φ v

/-- Many-sorted Łoś theorem for ultrapowers (unconditional on sort nonemptiness). -/
theorem msUltrapower_realize_formula_iff {S : Type w} {L : MSLanguage.{u, v, w} S} {I : Type z}
    (U : Ultrafilter I) {M : S → Type w₁} [L.MSStructure M] {α : S → Type z₁}
    (φ : L.MSFormula α) (v : ∀ _ : I, ∀ s, α s → M s) :
    φ.Realize (fun s a ↦ (fun i ↦ v i s a : MSUltrapower U M s)) ↔
      ∀ᶠ i in (U : Filter I), φ.Realize (v i) :=
  MSReducedProduct.realize_formula_iff (isUniformSortNonempty_const U M) φ v

/-- Every multi-sorted `L`-structure is elementarily equivalent to its ultrapower. -/
theorem msUltrapower_elementarilyEquivalent {S : Type w} (L : MSLanguage.{u, v, w} S) {I : Type z}
    (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] : M ≅[L] MSUltrapower U M :=
  MSUltrapower.elementarilyEquivalent U M

/-- The constant-section diagonal map is a multi-sorted elementary embedding into the ultrapower. -/
noncomputable def msUltrapower_elementaryEmbedding {S : Type w} (L : MSLanguage.{u, v, w} S)
    {I : Type z} (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] :
    M ↪ₑ[L] MSUltrapower U M :=
  MSUltrapower.elementaryEmbedding U M

/-- Definitional unfolding of `msUltrapower_elementaryEmbedding`. -/
lemma msUltrapower_elementaryEmbedding_def {S : Type w} (L : MSLanguage.{u, v, w} S) {I : Type z}
    (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] :
    msUltrapower_elementaryEmbedding L U M = MSUltrapower.elementaryEmbedding U M := by rfl

/-- Evaluation of `msUltrapower_elementaryEmbedding` at `x : M s` yields `MSUltrapower.const`. -/
@[simp, grind =] lemma msUltrapower_elementaryEmbedding_apply {S : Type w}
    (L : MSLanguage.{u, v, w} S) {I : Type z} (U : Ultrafilter I) (M : S → Type w₁)
    [L.MSStructure M] (s : S) (x : M s) :
    msUltrapower_elementaryEmbedding L U M s x = MSUltrapower.const U M s x := by rfl

/-- Satisfaction of an arbitrary formula at constant sections in `MSUltrapower U M` agrees with
satisfaction in `M`. -/
theorem msUltrapower_realize_formula_const_iff {S : Type w} {L : MSLanguage.{u, v, w} S}
    {I : Type z} (U : Ultrafilter I) {M : S → Type w₁} [L.MSStructure M] {α : S → Type z₁}
    (φ : L.MSFormula α) (v : ∀ s, α s → M s) :
    φ.Realize (fun s a ↦ MSUltrapower.const U M s (v s a)) ↔ φ.Realize v :=
  (MSUltrapower.elementaryEmbedding (L := L) U M).map_formula φ v

/-- Unary free-variable specialization of constant-section formula satisfaction in an ultrapower. -/
theorem msUltrapower_realize_singleSort_const_iff {S : Type w} {L : MSLanguage.{u, v, w} S}
    {I : Type z} (U : Ultrafilter I) {M : S → Type w₁} [L.MSStructure M] {s₀ : S}
    (φ : L.MSFormula (SingleSortVar s₀)) (a : M s₀) :
    φ.Realize (SingleSortVar.val (MSUltrapower.const U M s₀ a)) ↔
      φ.Realize (SingleSortVar.val a) := by
  have hv : (fun s (x : SingleSortVar s₀ s) ↦ MSUltrapower.const U M s (SingleSortVar.val a s x)) =
      SingleSortVar.val (MSUltrapower.const U M s₀ a) := by funext _ x; cases x; rfl
  simpa only [hv] using msUltrapower_realize_formula_const_iff U φ (SingleSortVar.val a)

/-- Unary bounded-formula specialization of constant-section satisfaction in an ultrapower. -/
theorem msUltrapower_realize_unary_const_iff {S : Type w} {L : MSLanguage.{u, v, w} S} {I : Type z}
    (U : Ultrafilter I) {M : S → Type w₁} [L.MSStructure M] {s₀ : S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) [s₀]) (a : M s₀) :
    φ.Realize (fun _ ↦ Empty.elim) (BVar.cons (MSUltrapower.const U M s₀ a) BVar.elimNil) ↔
      φ.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil) := by
  have hv : (fun s (e : Empty) ↦ MSUltrapower.const U M s (Empty.elim e)) = fun _ ↦ Empty.elim :=
    funext fun _ ↦ funext fun e ↦ e.elim
  have hxs : (fun ⦃s⦄ (u : BVar [s₀] s) ↦
      MSUltrapower.const U M s (BVar.cons a BVar.elimNil u)) =
      BVar.cons (MSUltrapower.const U M s₀ a) BVar.elimNil :=
    funext fun _ ↦ funext fun u ↦ by cases u with | zero => rfl | succ w => nomatch w
  simpa only [MSUltrapower.elementaryEmbedding_apply, hv, hxs] using
    (MSUltrapower.elementaryEmbedding (L := L) U M).map_boundedFormula φ
      (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil)

/-! ### Sorted $\omega$-Saturation and Consistency with $\mathrm{Th}_s(\mathfrak{F}_C)$ -/

/-- Converts a unary bounded formula over `[s₀]` to an open formula over `SingleSortVar s₀`. -/
def unaryToSingleFormula {S : Type w} {L : MSLanguage.{u, v, w} S} {s₀ : S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) [s₀]) : L.MSFormula (SingleSortVar s₀) :=
  φ.mapVars (β := SingleSortVar s₀) (Δ := []) fun ⦃_⦄ x ↦
    match x with | Sum.inl e => e.elim | Sum.inr .zero => Sum.inl .self

/-- Satisfaction of `unaryToSingleFormula φ` at `a : M s₀` agrees with satisfaction of `φ`. -/
@[simp] theorem realize_unaryToSingleFormula_iff {S : Type w} {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {s₀ : S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) [s₀]) (a : M s₀) :
    (unaryToSingleFormula φ).Realize (SingleSortVar.val a) ↔
      φ.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil) := by
  rw [MSFormula.realize_iff, unaryToSingleFormula, MSBoundedFormula.realize_mapVars]
  refine Eq.to_iff (congrArg₂ φ.Realize (by funext _ e; exact e.elim)
    (by funext _ u; cases u with | zero => rfl | succ w => nomatch w))

/-- Evaluates a unary bounded formula `φ` at the added constant `SingleSortVar.self`. -/
def unaryToConstSentence {S : Type w} {L : MSLanguage.{u, v, w} S} {s₀ : S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) [s₀]) : L[[SingleSortVar s₀]].MSSentence :=
  MSSentence.constantsVarsEquiv.symm (unaryToSingleFormula φ)

/-- Satisfaction of `unaryToConstSentence φ` in an `L[[SingleSortVar s₀]]`-structure equals
satisfaction of `φ` in its `L`-reduct at the interpretation of `con SingleSortVar.self`. -/
theorem realize_unaryToConstSentence_iff {S : Type w} {L : MSLanguage.{u, v, w} S} {s₀ : S}
    {N : S → Type w₁} (inst : L[[SingleSortVar s₀]].MSStructure N)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) [s₀]) :
    @MSSentence.Realize S L[[SingleSortVar s₀]] N inst (unaryToConstSentence φ) ↔
      @MSBoundedFormula.Realize S L N ((L.lhomWithConstants (SingleSortVar s₀)).reduct N)
        (fun _ ↦ Empty) [s₀] φ (fun _ ↦ Empty.elim)
        (BVar.cons (@constantMap S L[[SingleSortVar s₀]] N inst s₀ (con .self)) BVar.elimNil) := by
  let strL := (L.lhomWithConstants (SingleSortVar s₀)).reduct N
  let c : N s₀ := @constantMap S L[[SingleSortVar s₀]] N inst s₀ (con .self)
  have hparams : (fun s (x : SingleSortVar s₀ s) ↦
      @constantMap S L[[SingleSortVar s₀]] N inst s (con x)) = SingleSortVar.val c := by
    funext _ x; cases x; rfl
  have h1 := @MSSentence.realize_constantsVarsEquiv S L (SingleSortVar s₀) N strL
    (SingleSortVar.val c) (unaryToConstSentence φ)
  have hstr : @MSStructure.withConstants S L N strL (SingleSortVar s₀) (SingleSortVar.val c) =
      inst := by rw [← hparams]; exact MSStructure.withConstants_constantMap inst
  rw [hstr, unaryToConstSentence, _root_.Equiv.apply_symm_apply] at h1
  exact h1.symm.trans (@realize_unaryToSingleFormula_iff S L N strL s₀ φ c)

/-- A multi-sorted `L`-structure `M` is *$\omega$-saturated* if for every finite sorted parameter
subset `C` (`Finite (Σ s, ↥(C s))`), every sort `s₀`, and every finitely realized unary type `Γ`
of sort `s₀` over `L[[C]]`, there exists `a : M s₀` realizing all of `Γ` in `M_C`. -/
def IsMSOmegaSaturated {S : Type w} (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] : Prop :=
  ∀ (C : ∀ s, Set (M s)), Finite (Σ s, ↥(C s)) →
    ∀ (s₀ : S) (Γ : Set (L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
      (∀ Γ₀ : Finset (L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]),
        (Γ₀ : Set _) ⊆ Γ →
        ∃ a : M s₀, ∀ φ ∈ Γ₀, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil)) →
      ∃ a : M s₀, ∀ φ ∈ Γ, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil)

/-- Definitional unfolding of `IsMSOmegaSaturated`. -/
lemma isMSOmegaSaturated_def {S : Type w} (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] :
    IsMSOmegaSaturated L M =
      (∀ (C : ∀ s, Set (M s)), Finite (Σ s, ↥(C s)) →
        ∀ (s₀ : S) (Γ : Set (L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
          (∀ Γ₀ : Finset (L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]),
            (Γ₀ : Set _) ⊆ Γ →
            ∃ a : M s₀, ∀ φ ∈ Γ₀, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil)) →
          ∃ a : M s₀, ∀ φ ∈ Γ, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil)) := by
  rfl

/-- Unfolding characterization of `IsMSOmegaSaturated`. -/
@[grind =] lemma isMSOmegaSaturated_iff {S : Type w} {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] :
    IsMSOmegaSaturated L M ↔
      ∀ (C : ∀ s, Set (M s)), Finite (Σ s, ↥(C s)) →
        ∀ (s₀ : S) (Γ : Set (L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
          (∀ Γ₀ : Finset (L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]),
            (Γ₀ : Set _) ⊆ Γ →
            ∃ a : M s₀, ∀ φ ∈ Γ₀, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil)) →
          ∃ a : M s₀, ∀ φ ∈ Γ, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil) := by
  exact Iff.rfl

/-- A unary `L[[C]]`-type `Γ` of sort `s₀` is finitely realized in `M_C` iff it is jointly
satisfiable with the complete sorted theory `Th_s(M_C)`. -/
theorem finitelyRealized_iff_consistent_completeTheory {S : Type w} {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] (C : ∀ s, Set (M s)) (s₀ : S)
    (Γ : Set (L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])) :
    (∀ Γ₀ : Finset (L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]),
      (Γ₀ : Set _) ⊆ Γ →
      ∃ a : M s₀, ∀ φ ∈ Γ₀, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil)) ↔
    MSTheory.IsSatisfiable
      ((L[[fun s ↦ ↥(C s)]].lhomWithConstants (SingleSortVar s₀)).onTheory
          (L[[fun s ↦ ↥(C s)]].completeTheory M) ∪
        unaryToConstSentence '' Γ) := by
  let LC := L[[fun s ↦ ↥(C s)]]
  let L' := LC[[SingleSortVar s₀]]
  constructor
  · intro hfin
    rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
    intro T₀ hT₀
    classical
    let FΓ : Finset L'.MSSentence := T₀.filter fun σ ↦ ∃ φ ∈ Γ, unaryToConstSentence φ = σ
    choose g hgΓ hgeq using fun σ : ↥FΓ ↦ (Finset.mem_filter.mp σ.2).2
    obtain ⟨a, ha⟩ := hfin (FΓ.attach.image g) fun φ hφ ↦ by
      rcases Finset.mem_image.mp hφ with ⟨σ, _, rfl⟩; exact hgΓ σ
    let instM' : L'.MSStructure M := MSStructure.withConstants (L := LC) (SingleSortVar.val a)
    have _ : @LHom.IsExpansionOn S LC L' (LC.lhomWithConstants (SingleSortVar s₀)) M _ instM' :=
      LHom.isExpansionOn_withConstants (L := LC) (SingleSortVar.val a)
    let e : ∀ s, M s ≃ ULift.{max u v w} (M s) := fun _ ↦ _root_.Equiv.ulift.symm
    let M₁ : S → Type (max u v w w₁) := fun s ↦ ULift.{max u v w} (M s)
    let inst₁ : L'.MSStructure M₁ :=
      @FirstOrder.MSLanguage.Equiv.inducedStructure S L' M M₁ instM' e
    refine ⟨M₁, inst₁, fun σ hσ ↦
      (@FirstOrder.MSLanguage.Equiv.realize_sentence S L' M M₁ instM' inst₁
        (@FirstOrder.MSLanguage.Equiv.ofEquiv S L' M M₁ instM' e) σ).mp ?_⟩
    rcases hT₀ hσ with ⟨ψ, hψ, rfl⟩ | ⟨φ, hφ, rfl⟩
    · exact (@LHom.realize_onSentence S LC L' M _ instM'
        (LC.lhomWithConstants (SingleSortVar s₀)) _ ψ).mpr hψ
    · let φ' := g ⟨unaryToConstSentence φ, Finset.mem_filter.mpr ⟨hσ, φ, hφ, rfl⟩⟩
      rw [← show unaryToConstSentence φ' = unaryToConstSentence φ from hgeq _]
      exact (@MSSentence.realize_constantsVarsEquiv S LC (SingleSortVar s₀) M _
        (SingleSortVar.val a) (unaryToConstSentence φ')).mp (by
          rw [unaryToConstSentence, _root_.Equiv.apply_symm_apply,
            realize_unaryToSingleFormula_iff]
          exact ha φ' (Finset.mem_image_of_mem g (Finset.mem_attach _ _)))
  · rintro ⟨N, instN, hN⟩ Γ₀ hΓ₀
    let strN : LC.MSStructure N := (LC.lhomWithConstants (SingleSortVar s₀)).reduct N
    have _ : @LHom.IsExpansionOn S LC L' (LC.lhomWithConstants (SingleSortVar s₀)) N strN instN :=
      LHom.isExpansionOn_reduct (LC.lhomWithConstants (SingleSortVar s₀)) N
    let ψ : LC.MSSentence := (MSBoundedFormula.listInf Γ₀.toList).ex s₀
    have hNψ : @MSSentence.Realize S LC N strN ψ := by
      rw [MSSentence.realize_iff, @MSBoundedFormula.realize_ex S LC N strN]
      refine ⟨@constantMap S L' N instN s₀ (con .self),
        (@MSBoundedFormula.realize_listInf S LC N strN _ _ _ _ _).mpr fun φ hφ ↦
          (realize_unaryToConstSentence_iff instN φ).mp
            (hN (unaryToConstSentence φ) (Or.inr ⟨φ, hΓ₀ (Finset.mem_toList.mp hφ), rfl⟩))⟩
    have hMψ : M ⊨ ψ := by
      by_contra hnot
      exact ((@LHom.realize_onSentence S LC L' N strN instN _ _ (∼ψ)).mp
        (hN _ (Or.inl ⟨∼ψ, hnot, rfl⟩))) hNψ
    obtain ⟨a, ha⟩ := (MSBoundedFormula.realize_ex (M := M)).mp hMψ
    exact ⟨a, fun φ hφ ↦
      (MSBoundedFormula.realize_listInf _ _ _).mp ha φ (Finset.mem_toList.mpr hφ)⟩

/-- Equivalence between `IsMSOmegaSaturated L M` and realizing every unary `L[[C]]`-type
consistent with the complete sorted theory `Th_s(M_C)`. -/
theorem isMSOmegaSaturated_iff_consistent_completeTheory {S : Type w} {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] :
    IsMSOmegaSaturated L M ↔
      ∀ (C : ∀ s, Set (M s)), Finite (Σ s, ↥(C s)) →
        ∀ (s₀ : S) (Γ : Set (L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])),
          MSTheory.IsSatisfiable
            ((L[[fun s ↦ ↥(C s)]].lhomWithConstants (SingleSortVar s₀)).onTheory
                (L[[fun s ↦ ↥(C s)]].completeTheory M) ∪
              unaryToConstSentence '' Γ) →
          ∃ a : M s₀, ∀ φ ∈ Γ, φ.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil) := by
  simp_rw [isMSOmegaSaturated_iff, finitelyRealized_iff_consistent_completeTheory]

private theorem isMSOmegaSaturated_of_msEquiv {S : Type w} {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (e : M ≃[L] N) (hN : IsMSOmegaSaturated L N) : IsMSOmegaSaturated L M := by
  intro C hC s₀ Γ hfin
  let D : ∀ s, Set (N s) := fun s ↦ e s '' C s
  let fCD : ∀ s, ↥(C s) → ↥(D s) := fun s c ↦ ⟨e s c.1, c.1, c.2, rfl⟩
  have hD : Finite (Σ s, ↥(D s)) := Finite.of_surjective
    (fun p : Σ s, ↥(C s) ↦ (⟨p.1, fCD p.1 p.2⟩ : Σ s, ↥(D s)))
    fun ⟨s, ⟨_, x, hx, hxy⟩⟩ ↦ ⟨⟨s, ⟨x, hx⟩⟩, by subst hxy; rfl⟩
  let ϕ : L[[fun s ↦ ↥(C s)]] →ᴸ L[[fun s ↦ ↥(D s)]] := LHom.mapConstants L fCD
  let instNC : L[[fun s ↦ ↥(C s)]].MSStructure N :=
    MSStructure.withConstants (L := L) (fun s c ↦ e s c.1)
  have _ : @LHom.IsExpansionOn S L[[fun s ↦ ↥(C s)]] L[[fun s ↦ ↥(D s)]] ϕ N instNC _ :=
    LHom.isExpansionOn_mapConstants_withConstants (L := L) fCD (fun _ d ↦ d.1)
  let eC : @FirstOrder.MSLanguage.Equiv S L[[fun s ↦ ↥(C s)]] M N _ instNC :=
    { toEquiv := e.toEquiv
      map_fun' := fun {n _ _} sym x ↦ by
        cases sym with
        | inl f => exact e.map_fun f x
        | inr c => cases n with | zero => rfl | succ _ => exact c.elim
      map_rel' := fun {_ _} r x ↦ by
        cases r with | inl R => exact e.map_rel R x | inr emp => exact emp.elim }
  have htrans : ∀ (φ : L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]) (a : M s₀),
      (ϕ.onBoundedFormula φ).Realize (M := N) (fun _ ↦ Empty.elim)
          (BVar.cons (e s₀ a) BVar.elimNil) ↔
        φ.Realize (M := M) (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil) := fun φ a ↦ by
    let _ : L[[fun s ↦ ↥(C s)]].MSStructure N := instNC
    have h2 := @FirstOrder.MSLanguage.Equiv.realize_boundedFormula S L[[fun s ↦ ↥(C s)]] M N
      _ instNC (fun _ ↦ Empty) eC [s₀] φ (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil)
    rw [show (fun s (x : Empty) ↦ eC s (Empty.elim x)) = fun _ ↦ Empty.elim from by
        funext _ x; exact x.elim,
      show (fun ⦃s⦄ (u : BVar [s₀] s) ↦ eC s (BVar.cons a BVar.elimNil u)) =
        BVar.cons (e s₀ a) BVar.elimNil from by
        funext _ u; cases u with | zero => rfl | succ w => nomatch w] at h2
    exact (LHom.realize_onBoundedFormula (M := N) ϕ φ
      (fun _ ↦ Empty.elim) (BVar.cons (e s₀ a) BVar.elimNil)).trans h2
  obtain ⟨b, hb⟩ := hN D hD s₀ (ϕ.onBoundedFormula '' Γ) fun Δ₀ hΔ₀ ↦ by
    classical
    choose g hgΓ hgeq using fun ψ : ↥Δ₀ ↦ hΔ₀ ψ.2
    obtain ⟨a, ha⟩ := hfin (Δ₀.attach.image g) fun φ hφ ↦ by
      rcases Finset.mem_image.mp hφ with ⟨ψ, _, rfl⟩; exact hgΓ ψ
    refine ⟨e s₀ a, fun ψ hψ ↦ ?_⟩
    rw [← show ϕ.onBoundedFormula (g ⟨ψ, hψ⟩) = ψ from hgeq ⟨ψ, hψ⟩, htrans]
    exact ha _ (Finset.mem_image_of_mem g (Finset.mem_attach _ ⟨ψ, hψ⟩))
  refine ⟨e.symm s₀ b, fun φ hφ ↦ ?_⟩
  have hmem := hb (ϕ.onBoundedFormula φ) ⟨φ, hφ, rfl⟩
  rw [← e.apply_symm_apply s₀ b] at hmem
  exact (htrans φ (e.symm s₀ b)).mp hmem

/-- Multi-sorted $\omega$-saturation is invariant under multi-sorted `L`-isomorphisms. -/
theorem msEquiv_isMSOmegaSaturated_iff {S : Type w} {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N] (e : M ≃[L] N) :
    IsMSOmegaSaturated L M ↔ IsMSOmegaSaturated L N :=
  ⟨isMSOmegaSaturated_of_msEquiv e.symm, isMSOmegaSaturated_of_msEquiv e⟩

/-! ### Canonical Unification Isomorphism and Existence of $\omega$-Saturated Extensions -/

private lemma sigma_mk_cast {S : Type w} {M : S → Type w₁} {s₁ s₂ : S} (h : s₁ = s₂) (a : M s₁) :
    (⟨s₁, a⟩ : Σ r, M r) = ⟨s₂, h ▸ a⟩ := by subst h; rfl

private lemma eq_cast_of_sigma_eq {S : Type w} {M : S → Type w₁} {s₁ s₂ : S} {a : M s₁} {b : M s₂}
    (h : (⟨s₁, a⟩ : Σ r, M r) = ⟨s₂, b⟩) : (Sigma.mk.inj h).1 ▸ a = b := by
  obtain ⟨hs, ha⟩ := Sigma.mk.inj h; subst hs; exact eq_of_heq ha

private lemma msUltrapower_cast_coe {S : Type w} {I : Type z} {U : Ultrafilter I} {M : S → Type w₁}
    {s₁ s₂ : S} (h : s₁ = s₂) (f : I → M s₁) :
    h ▸ (f : MSUltrapower U M s₁) =
      MSReducedProduct.mkCoord (U : Filter I) s₂ (fun i ↦ h ▸ f i) := by subst h; rfl

private def msUltrapowerToUnifyFun {S : Type w} {I : Type z} (U : Ultrafilter I)
    (M : S → Type w₁) :
    (Σ s : S, MSUltrapower U M s) → FirstOrder.Language.Ultrapower U (Σ s : S, M s)
  | ⟨s, q⟩ => Quotient.liftOn' q
      (fun f : I → M s ↦ ((fun i ↦ (⟨s, f i⟩ : Σ r, M r)) :
        FirstOrder.Language.Ultrapower U (Σ r, M r)))
      fun _ _ h ↦ Quotient.sound' (h.mono fun _ hi ↦ congrArg (Sigma.mk s) hi)

private lemma msUltrapowerToUnifyFun_injective {S : Type w} {I : Type z} (U : Ultrafilter I)
    (M : S → Type w₁) : Function.Injective (msUltrapowerToUnifyFun U M) := by
  rintro ⟨s₁, q₁⟩ ⟨s₂, q₂⟩ h
  induction q₁ using MSReducedProduct.ind with | _ f₁ =>
  induction q₂ using MSReducedProduct.ind with | _ f₂ =>
  have hev : ∀ᶠ i in (U : Filter I), (⟨s₁, f₁ i⟩ : Σ r, M r) = ⟨s₂, f₂ i⟩ := Quotient.exact' h
  obtain ⟨_, hi₀⟩ := U.nonempty_of_mem hev
  have hs : s₁ = s₂ := (Sigma.mk.inj hi₀).1; subst hs
  exact congrArg (Sigma.mk s₁) (MSReducedProduct.coe_eq_coe_iff.mpr
    (hev.mono fun _ hi ↦ eq_of_heq (Sigma.mk.inj hi).2))

private lemma msUltrapowerToUnifyFun_surjective {S : Type w} [Finite S] {I : Type z}
    (U : Ultrafilter I) (M : S → Type w₁) : Function.Surjective (msUltrapowerToUnifyFun U M) :=
  fun y ↦ Quotient.inductionOn' y fun g ↦ by
    let _ := Fintype.ofFinite S
    obtain ⟨s₀, hs₀⟩ := Ultrafilter.eventually_exists_iff.mp
      (Eventually.of_forall fun i ↦ (⟨(g i).1, rfl⟩ : ∃ s : S, (g i).1 = s))
    obtain ⟨i₀, hi₀⟩ := U.nonempty_of_mem hs₀
    classical
    let f : I → M s₀ := fun i ↦ if h : (g i).1 = s₀ then h ▸ (g i).2 else hi₀ ▸ (g i₀).2
    refine ⟨⟨s₀, (f : MSUltrapower U M s₀)⟩, Quotient.sound' (hs₀.mono fun i hi ↦ ?_)⟩
    dsimp only [f]; rw [dite_eq_left hi]; exact (sigma_mk_cast hi (g i).2).symm

/-- Canonical first-order isomorphism between the sort-unification of a many-sorted ultrapower
`Σ s, MSUltrapower U M s` and the single-sorted ultrapower `Ultrapower U (Σ s, M s)` over a finite
sort type `S`. -/
noncomputable def msUltrapowerUnifySortsEquiv {S : Type w} [Finite S] (L : MSLanguage.{u, v, w} S)
    {I : Type z} (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] :
    (Σ s : S, MSUltrapower U M s) ≃[L.unifySorts]
      FirstOrder.Language.Ultrapower U (Σ s : S, M s) where
  toEquiv := _root_.Equiv.ofBijective (msUltrapowerToUnifyFun U M)
    ⟨msUltrapowerToUnifyFun_injective U M, msUltrapowerToUnifyFun_surjective U M⟩
  map_fun' {_} f _ := PEmpty.elim f
  map_rel' {m} sym x := by
    choose f hf using fun k : Fin m ↦ MSReducedProduct.mk_surjective (U : Filter I) (x k).1 (x k).2
    have hcomp : (msUltrapowerToUnifyFun U M ∘ x) = fun k ↦
        ((fun i ↦ (⟨(x k).1, f k i⟩ : Σ r, M r)) :
          FirstOrder.Language.Ultrapower U (Σ r, M r)) := funext fun k ↦ by
      change msUltrapowerToUnifyFun U M ⟨(x k).1, (x k).2⟩ = _; rw [← hf k]; rfl
    change FirstOrder.Language.Structure.RelMap (L := L.unifySorts) sym
        (msUltrapowerToUnifyFun U M ∘ x) ↔ _
    rw [hcomp]
    refine (FirstOrder.Language.relMap_quotient_mk' (L := L.unifySorts)
      ((U : Filter I).productSetoid fun _ ↦ Σ r, M r) sym
      (fun k i ↦ (⟨(x k).1, f k i⟩ : Σ r, M r))).trans ?_
    cases sym with
    | sortPred s₀ =>
      change (∀ᶠ _ : I in (U : Filter I), (x 0).1 = s₀) ↔ (x 0).1 = s₀; exact eventually_const
    | @rel _ σ R =>
      change (∀ᶠ i in (U : Filter I), ∃ a ∈ MSStructure.relMap (L := L) (M := M) R,
          ∀ j : Fin m, (⟨(x j).1, f j i⟩ : Σ r, M r) = ⟨σ j, a j⟩) ↔
        ∃ a ∈ MSStructure.relMap (L := L) (M := MSUltrapower U M) R, ∀ j : Fin m, x j = ⟨σ j, a j⟩
      constructor
      · intro hev
        obtain ⟨_, _, _, ha₀⟩ := U.nonempty_of_mem hev
        have hs : ∀ j, (x j).1 = σ j := fun j ↦ (Sigma.mk.inj (ha₀ j)).1
        let f' : ∀ j : Fin m, I → M (σ j) := fun j i ↦ (hs j) ▸ f j i
        refine ⟨fun j ↦ (f' j : MSUltrapower U M (σ j)),
          (MSReducedProduct.mem_relMap_coe_iff R f').mpr (hev.mono fun i ⟨a, haR, haj⟩ ↦ by
            rwa [show (fun j ↦ f' j i) = a from funext fun j ↦ eq_cast_of_sigma_eq (haj j)]),
          fun j ↦ by
            dsimp only; rw [← msUltrapower_cast_coe (hs j) (f j), hf j]
            exact sigma_mk_cast (hs j) (x j).2⟩
      · rintro ⟨a, haR, hax⟩
        have hs : ∀ j, (x j).1 = σ j := fun j ↦ (Sigma.mk.inj (hax j)).1
        let f' : ∀ j : Fin m, I → M (σ j) := fun j i ↦ (hs j) ▸ f j i
        have ha_eq : a = fun j ↦ (f' j : MSUltrapower U M (σ j)) := funext fun j ↦ by
          rw [← msUltrapower_cast_coe (hs j) (f j), hf j]; exact (eq_cast_of_sigma_eq (hax j)).symm
        rw [ha_eq, MSReducedProduct.mem_relMap_coe_iff] at haR
        exact haR.mono fun i hi ↦ ⟨fun j ↦ f' j i, hi, fun j ↦ sigma_mk_cast (hs j) (f j i)⟩
    | @funGraph n σ s_out g =>
      change (∀ᶠ i in (U : Filter I), ∃ a : ∀ j : Fin n, M (σ j),
          (∀ j : Fin n, (⟨(x j.castSucc).1, f j.castSucc i⟩ : Σ r, M r) = ⟨σ j, a j⟩) ∧
          (⟨(x (Fin.last n)).1, f (Fin.last n) i⟩ : Σ r, M r) =
            ⟨s_out, MSStructure.funMap (L := L) (M := M) g a⟩) ↔
        ∃ a : ∀ j : Fin n, MSUltrapower U M (σ j),
          (∀ j : Fin n, x j.castSucc = ⟨σ j, a j⟩) ∧
          x (Fin.last n) = ⟨s_out, MSStructure.funMap (L := L) (M := MSUltrapower U M) g a⟩
      constructor
      · intro hev
        obtain ⟨_, _, ha₀, hlast₀⟩ := U.nonempty_of_mem hev
        have hs : ∀ j : Fin n, (x j.castSucc).1 = σ j := fun j ↦ (Sigma.mk.inj (ha₀ j)).1
        have hsl : (x (Fin.last n)).1 = s_out := (Sigma.mk.inj hlast₀).1
        let f' : ∀ j : Fin n, I → M (σ j) := fun j i ↦ (hs j) ▸ f j.castSucc i
        let fl : I → M s_out := fun i ↦ hsl ▸ f (Fin.last n) i
        have heq_ev : ∀ᶠ i in (U : Filter I),
            fl i = MSStructure.funMap (L := L) (M := M) g (fun j ↦ f' j i) :=
          hev.mono fun i ⟨a, haj, hlast⟩ ↦ by
            rw [show (fun j ↦ f' j i) = a from funext fun j ↦ eq_cast_of_sigma_eq (haj j)]
            exact eq_cast_of_sigma_eq hlast
        refine ⟨fun j ↦ (f' j : MSUltrapower U M (σ j)), fun j ↦ by
            dsimp only; rw [← msUltrapower_cast_coe (hs j) (f j.castSucc), hf j.castSucc]
            exact sigma_mk_cast (hs j) (x j.castSucc).2, by
          rw [MSReducedProduct.funMap_coe, ← MSReducedProduct.coe_eq_coe_iff.mpr heq_ev,
            ← msUltrapower_cast_coe hsl (f (Fin.last n)), hf (Fin.last n)]
          exact sigma_mk_cast hsl (x (Fin.last n)).2⟩
      · rintro ⟨a, hax, hlast⟩
        have hs : ∀ j : Fin n, (x j.castSucc).1 = σ j := fun j ↦ (Sigma.mk.inj (hax j)).1
        have hsl : (x (Fin.last n)).1 = s_out := (Sigma.mk.inj hlast).1
        let f' : ∀ j : Fin n, I → M (σ j) := fun j i ↦ (hs j) ▸ f j.castSucc i
        let fl : I → M s_out := fun i ↦ hsl ▸ f (Fin.last n) i
        have ha_eq : a = fun j ↦ (f' j : MSUltrapower U M (σ j)) := funext fun j ↦ by
          rw [← msUltrapower_cast_coe (hs j) (f j.castSucc), hf j.castSucc]
          exact (eq_cast_of_sigma_eq (hax j)).symm
        have hfl_eq : (fl : MSUltrapower U M s_out) =
            (fun i ↦ MSStructure.funMap (L := L) (M := M) g (fun j ↦ f' j i) :
              MSUltrapower U M s_out) := by
          rw [← msUltrapower_cast_coe hsl (f (Fin.last n)), hf (Fin.last n),
            ← MSReducedProduct.funMap_coe, ← ha_eq]; exact eq_cast_of_sigma_eq hlast
        exact (MSReducedProduct.coe_eq_coe_iff.mp hfl_eq).mono fun i hi ↦
          ⟨fun j ↦ f' j i, fun j ↦ sigma_mk_cast (hs j) (f j.castSucc i),
            (sigma_mk_cast hsl (f (Fin.last n) i)).trans (congrArg (Sigma.mk s_out) hi)⟩

/-- Evaluation of `msUltrapowerUnifySortsEquiv` on a sort-tagged section germ. -/
@[simp, grind =] lemma msUltrapowerUnifySortsEquiv_apply {S : Type w} [Finite S]
    (L : MSLanguage.{u, v, w} S) {I : Type z} (U : Ultrafilter I) (M : S → Type w₁)
    [L.MSStructure M] (s : S) (f : I → M s) :
    msUltrapowerUnifySortsEquiv L U M ⟨s, (f : MSUltrapower U M s)⟩ =
      ((fun i ↦ (⟨s, f i⟩ : Σ r, M r)) : FirstOrder.Language.Ultrapower U (Σ r, M r)) := by
  change msUltrapowerToUnifyFun U M ⟨s, (f : MSUltrapower U M s)⟩ = _; rfl

/-- Evaluation of `msUltrapowerUnifySortsEquiv` on a constant-section element. -/
@[simp, grind =] lemma msUltrapowerUnifySortsEquiv_const {S : Type w} [Finite S]
    (L : MSLanguage.{u, v, w} S) {I : Type z} (U : Ultrafilter I) (M : S → Type w₁)
    [L.MSStructure M] (s : S) (a : M s) :
    msUltrapowerUnifySortsEquiv L U M ⟨s, MSUltrapower.const U M s a⟩ =
      ((fun _ : I ↦ (⟨s, a⟩ : Σ r, M r)) : FirstOrder.Language.Ultrapower U (Σ r, M r)) :=
  msUltrapowerUnifySortsEquiv_apply L U M s (fun _ ↦ a)

/-- Sort-reduction of $\omega$-saturation: if the single-sorted unification `Σ s, M s` is
$\omega$-saturated over `L.unifySorts`, then `M` is multi-sorted $\omega$-saturated over `L`. -/
theorem isMSOmegaSaturated_of_unifySorts {S : Type w} (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M]
    (hsat : L.unifySorts.IsOmegaSaturated (Σ s, M s)) : IsMSOmegaSaturated L M := by
  intro C hC s₀ Γ hfin
  let Y : Set (Σ s, M s) := { p | p.2 ∈ C p.1 }
  have hY : Y.Finite := by
    have : Finite ↥Y := Finite.of_equiv (Σ s, ↥(C s))
      { toFun := fun ⟨s, ⟨m, hm⟩⟩ ↦ ⟨⟨s, m⟩, hm⟩, invFun := fun ⟨⟨s, m⟩, hm⟩ ↦ ⟨s, ⟨m, hm⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact Set.toFinite Y
  let gVar : (Σ s, ↥(C s) ⊕ SingleSortVar s₀ s) → ↥Y ⊕ Unit
    | ⟨s, Sum.inl c⟩ => Sum.inl ⟨⟨s, c.1⟩, c.2⟩
    | ⟨_, Sum.inr .self⟩ => Sum.inr ()
  let mapFun : ∀ ⦃r : S⦄, (↥(C r) ⊕ Empty) ⊕ BVar [s₀] r →
      (↥(C r) ⊕ SingleSortVar s₀ r) ⊕ BVar [] r
    | _, Sum.inl (Sum.inl c) => Sum.inl (Sum.inl c)
    | _, Sum.inl (Sum.inr e) => e.elim
    | _, Sum.inr .zero => Sum.inl (Sum.inr .self)
  let toMSOpen : L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀] →
      L.MSFormula (fun s ↦ ↥(C s) ⊕ SingleSortVar s₀ s) :=
    fun φ ↦ (MSBoundedFormula.constantsVarsEquiv φ).mapVars mapFun
  let trans : L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀] →
      L.unifySorts[[↥Y]].Formula Unit := fun φ ↦
    FirstOrder.Language.BoundedFormula.constantsVarsEquiv.symm
      (FirstOrder.Language.Formula.relabel gVar (toMSOpen φ).unifySorts)
  have htrans : ∀ (φ : L[[fun s ↦ ↥(C s)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]) (a : M s₀),
      (trans φ).Realize (M := Σ s, M s) (fun _ : Unit ↦ (⟨s₀, a⟩ : Σ s, M s)) ↔
        φ.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil) := fun φ a ↦ by
    have h1 := (FirstOrder.Language.BoundedFormula.realize_constantsVarsEquiv
      (L := L.unifySorts) (α := ↥Y) (M := Σ s, M s)
      (φ := trans φ) (v := fun _ : Unit ↦ (⟨s₀, a⟩ : Σ s, M s)) (xs := default)).symm
    dsimp only [trans] at h1; rw [_root_.Equiv.apply_symm_apply] at h1
    change (trans φ).Realize (fun _ : Unit ↦ (⟨s₀, a⟩ : Σ s, M s)) ↔ _
    rw [FirstOrder.Language.Formula.Realize, h1, ← FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.Formula.realize_relabel]
    let vMS : ∀ s, (↥(C s) ⊕ SingleSortVar s₀ s) → M s
      | _, Sum.inl c => c.1
      | _, Sum.inr .self => a
    have hv_eq : (Sum.elim (fun y : ↥Y ↦ (L.unifySorts.con y : Σ s, M s))
          (fun _ : Unit ↦ (⟨s₀, a⟩ : Σ s, M s)) ∘ gVar) =
        fun p : Σ s, ↥(C s) ⊕ SingleSortVar s₀ s ↦ (⟨p.1, vMS p.1 p.2⟩ : Σ s, M s) := by
      funext ⟨_, x⟩
      rcases x with _ | hself
      · rfl
      · cases hself; rfl
    have hxs_eq : (fun i : Fin 0 ↦ (⟨(BVar.finRevToSigma [] i).1,
        BVar.elimNil (M := M) (BVar.finRevToSigma [] i).2⟩ : Σ s, M s)) = default :=
      funext fun i ↦ i.elim0
    rw [FirstOrder.Language.Formula.Realize, hv_eq, ← hxs_eq]
    refine (MSBoundedFormula.realize_unifySorts_iff (L := L) (M := M)
      (toMSOpen φ) vMS BVar.elimNil).symm.trans ?_
    dsimp only [toMSOpen]; rw [MSBoundedFormula.realize_mapVars]
    refine (Eq.to_iff (congrArg₂ (MSBoundedFormula.constantsVarsEquiv φ).Realize
      (by funext _ x; cases x with | inl _ => rfl | inr e => exact e.elim)
      (by funext _ u; cases u with | zero => rfl | succ w => nomatch w))).trans
      (MSBoundedFormula.realize_constantsVarsEquiv (L := L) (M := M)
        (fun _ (c : ↥(C _)) ↦ c.1) φ (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil))
  let sortForm : L.unifySorts[[↥Y]].Formula Unit :=
    (L.unifySorts.lhomWithConstants ↥Y).onFormula
      (FirstOrder.Language.Relations.formula₁ (sortPredRel (L := L) s₀)
        (FirstOrder.Language.Term.var ()))
  have hsort : ∀ p : Σ s, M s, sortForm.Realize (M := Σ s, M s) (fun _ : Unit ↦ p) ↔ p.1 = s₀ :=
    fun _ ↦ by
      simp [sortForm, FirstOrder.Language.LHom.realize_onFormula,
        FirstOrder.Language.Relations.formula₁]
  let Γu : Set (L.unifySorts[[↥Y]].Formula Unit) := insert sortForm (trans '' Γ)
  have hSat : FirstOrder.Language.Theory.IsSatisfiable
      ((L.unifySorts[[↥Y]].lhomWithConstants Unit).onTheory
          (L.unifySorts[[↥Y]].completeTheory (Σ s, M s)) ∪
        FirstOrder.Language.Formula.equivSentence '' Γu) := by
    rw [FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro T₀ hT₀
    classical
    let FΓ : Finset L.unifySorts[[↥Y]][[Unit]].Sentence :=
      T₀.filter fun σ ↦ ∃ φ ∈ Γ, FirstOrder.Language.Formula.equivSentence (trans φ) = σ
    choose g hgΓ hgeq using fun σ : ↥FΓ ↦ (Finset.mem_filter.mp σ.2).2
    obtain ⟨a, ha⟩ := hfin (FΓ.attach.image g) fun φ hφ ↦ by
      rcases Finset.mem_image.mp hφ with ⟨σ, _, rfl⟩; exact hgΓ σ
    have _ : Nonempty (Σ s, M s) := ⟨⟨s₀, a⟩⟩
    let _ : (FirstOrder.Language.constantsOn Unit).Structure (Σ s, M s) :=
      FirstOrder.Language.constantsOn.structure (fun _ ↦ (⟨s₀, a⟩ : Σ s, M s))
    have _ : (Σ s, M s) ⊨ (T₀ : L.unifySorts[[↥Y]][[Unit]].Theory) := by
      rw [FirstOrder.Language.Theory.model_iff]
      intro σ hσ
      rcases hT₀ hσ with hleft | ⟨ψ, hψ, rfl⟩
      · exact ((FirstOrder.Language.LHom.onTheory_model _ _).mpr
          inferInstance).realize_of_mem σ hleft
      · rcases hψ with rfl | ⟨φ, hφ, rfl⟩
        · exact (FirstOrder.Language.Formula.realize_equivSentence _ _).mpr
            ((hsort ⟨s₀, a⟩).mpr rfl)
        · let φ' := g ⟨FirstOrder.Language.Formula.equivSentence (trans φ),
            Finset.mem_filter.mpr ⟨hσ, φ, hφ, rfl⟩⟩
          rw [← show FirstOrder.Language.Formula.equivSentence (trans φ') =
              FirstOrder.Language.Formula.equivSentence (trans φ) from hgeq _]
          exact (FirstOrder.Language.Formula.realize_equivSentence _ _).mpr
            ((htrans φ' a).mpr (ha φ' (Finset.mem_image_of_mem g (Finset.mem_attach _ _))))
    exact FirstOrder.Language.Theory.Model.isSatisfiable (Σ s, M s)
  obtain ⟨⟨s, a⟩, hp⟩ := hsat Y hY Γu hSat
  have hs : s = s₀ := (hsort ⟨s, a⟩).mp (hp sortForm (Set.mem_insert _ _)); subst hs
  exact ⟨a, fun φ hφ ↦ (htrans φ a).mp (hp (trans φ) (Set.mem_insert_of_mem _ ⟨φ, hφ, rfl⟩))⟩

/-- Every countably incomplete ultrapower of a multi-sorted structure over a finite sort type and
a language with countably many unified symbols is $\omega$-saturated. -/
theorem isMSOmegaSaturated_msUltrapower_of_isCountablyIncomplete {S : Type w} [Finite S]
    (L : MSLanguage.{u, v, w} S) [Countable L.unifySorts.Symbols] {I : Type z} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) (M : S → Type w₁) [L.MSStructure M] :
    IsMSOmegaSaturated L (MSUltrapower U M) :=
  isMSOmegaSaturated_of_unifySorts L (MSUltrapower U M)
    ((msUltrapowerUnifySortsEquiv L U M).isOmegaSaturated_iff.mpr
      (Ultrafilter.isOmegaSaturated_ultrapower_of_isCountablyIncomplete hU (Σ s, M s)))

/-- Every multi-sorted `L`-structure over a finite sort type with countably many unified symbols
has an $\omega$-saturated elementary extension in the same carrier universe. -/
theorem exists_elementaryEmbedding_isMSOmegaSaturated_of_countable {S : Type w} [Finite S]
    (L : MSLanguage.{u, v, w} S) [Countable L.unifySorts.Symbols]
    (M : S → Type w₁) [L.MSStructure M] :
    ∃ (N : S → Type w₁) (_ : L.MSStructure N), Nonempty (M ↪ₑ[L] N) ∧ IsMSOmegaSaturated L N := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_isCountablyIncomplete_nat
  exact ⟨MSUltrapower U M, inferInstance, ⟨MSUltrapower.elementaryEmbedding U M⟩,
    isMSOmegaSaturated_msUltrapower_of_isCountablyIncomplete L hU M⟩

/-- Every multi-sorted `L`-structure over a finite sort type (without countability restrictions on
`L`) admits an $\omega$-saturated elementary extension via the canonical good ultrapower. -/
theorem exists_elementaryEmbedding_isMSOmegaSaturated {S : Type w} [Finite S]
    (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) [L.MSStructure M] :
    ∃ (N : S → Type (max u v w w₁)) (_ : L.MSStructure N),
      Nonempty (M ↪ₑ[L] N) ∧ IsMSOmegaSaturated L N := by
  let U := L.unifySorts.omegaSaturatingUltrafilter
  exact ⟨MSUltrapower U M, inferInstance, ⟨MSUltrapower.elementaryEmbedding U M⟩,
    isMSOmegaSaturated_of_unifySorts L (MSUltrapower U M)
      ((msUltrapowerUnifySortsEquiv L U M).isOmegaSaturated_iff.mpr
        (FirstOrder.Language.isOmegaSaturated_ultrapower_omegaSaturatingUltrafilter
          L.unifySorts (Σ s, M s)))⟩

end Papers.arxiv_2001_00232
