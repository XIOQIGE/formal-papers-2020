module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanija Mitrovic, Mahouton Norbert
   Hounkonnou, Marian Alexandru Baroni, "Theory of constructive semigroups with apartness --
   foundations, development and practice", arXiv:2008.11008 (v1),
   https://arxiv.org/abs/2008.11008v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Constructive.Omniscience.BishopReal
public import PaperLib.Logic.Constructive.Omniscience.Principles
public import PaperLib.Logic.Constructive.Omniscience.Searchable
public import Papers.arxiv_2008_11008.Defs

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Sets with Apartness, Distinguishing Subsets, Co-Quasiorders, and Brouwerian Reversals

This module formalizes the theory of sets with apartness, distinguishing subsets, relation
apartness complements, co-quasiorders, Brouwerian reversals, and the Constant Domain Axiom (`CD`)
from Melanija Mitrović, Mahouton Norbert Hounkonnou, and Marian Alexandru Baroni,
*Theory of Constructive Semigroups with Apartness -- Foundations, Development and Practice*
(`arXiv:2008.11008v1`).

Every theorem in this module—including both the universal Brouwerian reversals (proved via Cantor
space `ℕ → Bool` and `ConstructiveLogic.cantorApart` / `ConstructiveLogic.cantorLt`) and the
concrete real-line reversals on Bishop's constructive reals `ConstructiveLogic.BishopReal`
(`ConstructiveLogic.bishopApart`)—is proved without `Classical.choice` and verified with
`@[constructive_zf]`.

## Main declarations

* Tight apartness instances and constructors:
  `isTightApartness_cantorApart`, `isTightApartness_bishopApart`, `isTightApartness_ulift`,
  `isTightApartness_subtype`.
* Equivalence relations vs. apartness (`Remark `):
  `aset1_excludedMiddle`, `aset1_deMorgan`.
* Apartness complements and distinguishing subsets (`Theorem `):
  `mem_apartCompl_iff_subset_apartSingleton`, `apartCompl_subset_compl`,
  `mp_of_forall_tight_compl_subset_apartCompl`, `mp_of_bishopReal_compl_subset_apartCompl`,
  `isQDSubset_apartSingleton`, `senegcom_i_fwd`, `senegcom_i_conv`, `senegcom_i_conv_bishopReal`,
  `senegcom_ii`, `senegcom_iii`, `senegcom_iii_bishopReal`, `senegcom_iv`,
  `senegcom_iv_bishopReal`, `senegcom_v_fwd`, `senegcom_v_conv`, `senegcom_v_conv_bishopReal`,
  `senegcom_vi`, `senegcom_vi_bishopReal`.
* Irreflexivity, relation complements, and co-transitivity
  (`Lemma `, `Remark `):
  `isIrreflRel_of_isStronglyIrrefl`, `mp_of_forall_tight_isStronglyIrrefl_of_isIrreflRel`,
  `mp_of_bishopReal_isStronglyIrrefl_of_isIrreflRel`, `reflexiveconsistent_i`,
  `reflexiveconsistent_ii`, `reflexiveconsistent_iii`, `reflexiveconsistent_iv`,
  `trans_not_of_isCoTransitive`, `llpo_of_forall_isCoTransitive_not_of_trans`,
  `llpo_of_bishopReal_not_lt_isCoTransitive`, `relApartCompl_not_cantorLt_eq`,
  `relApartCompl_not_bishopRealLt_eq`.
* Co-quasiorders and their classes
  (`Proposition `, `Lemma `, `Proposition `):
  `senegcompl_i`, `senegcompl_ii_set`, `senegcompl_ii`, `lem3_1`, `lem3_1_dual`,
  `isCoQuasiorder_self`, `p11_bhm_i`, `p11_bhm_ii`, `p11_bhm_i_bishopReal`,
  `p11_bhm_ii_bishopReal`.
* Constant Domain Axiom (`Lemma ` and accompanying remark):
  `isQDSubset_leftClass_of_isCoQuasiorder`, `isQDSubset_rightClass_of_isCoQuasiorder`,
  `apartFromSet_leftClass_of_isCoQuasiorder`, `apartFromSet_rightClass_of_isCoQuasiorder`,
  `leftClass_union_rightClass_eq_univ`, `isSDSubset_iff_isQDSubset_of_cda`, `lem3_2`,
  `lpo_of_constantDomainAxiom`.

## Source correspondence

* `8941-final.tex` (`arXiv:2008.11008v1`):
  - Section 3.1 (, lines 1056--1062): `Remark `
    (`aset1_excludedMiddle`, `aset1_deMorgan`).
  - Section 3.1.1 (, lines 1158--1281): basic apartness complement properties,
    `Theorem ` (`senegcom_i_fwd` through `senegcom_vi_bishopReal`).
  - Section 3.1.2 (, lines 1328--1557): irreflexivity vs. strong irreflexivity,
    `Lemma `, `Remark `, Remark (lines 1430--1436),
    `Proposition `, `Lemma `, `Proposition `.
  - Constant domain subsection (lines 1564--1605): `Lemma `, Remark
    (lines 1602--1605), and `lpo_of_constantDomainAxiom`.

## Formalization Notes

None in these sections; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2008_11008

open PaperLib

universe u v

/-! ### Tight apartness instances and constructors -/

section TightApartnessInstances

/-- The canonical apartness `ConstructiveLogic.cantorApart` on Cantor space `ℕ → Bool` is a tight
apartness. -/
@[constructive_zf]
instance isTightApartness_cantorApart :
    IsTightApartness ConstructiveLogic.cantorApart where
  irrefl := ConstructiveLogic.cantorApart_irrefl
  symm _ _ h := ConstructiveLogic.cantorApart_symm h
  cotrans _ _ h b := ConstructiveLogic.cantorApart_cotrans h b
  tight _ _ h := ConstructiveLogic.cantorApart_tight h

/-- The canonical apartness `ConstructiveLogic.bishopApart` on Bishop's constructive reals
`ConstructiveLogic.BishopReal` is a tight apartness. -/
@[constructive_zf]
instance isTightApartness_bishopApart :
    IsTightApartness ConstructiveLogic.bishopApart where
  irrefl := ConstructiveLogic.bishopApart_irrefl
  symm _ _ h := ConstructiveLogic.bishopApart_symm h
  cotrans _ _ h y := ConstructiveLogic.bishopApart_cotrans h y
  tight _ _ h := ConstructiveLogic.bishopApart_tight h

/-- Lifting a tight apartness on `S : Type u` to `ULift.{v} S` preserves tight apartness. -/
@[constructive_zf]
instance isTightApartness_ulift {S : Type u} {ap : S → S → Prop} [IsTightApartness ap] :
    IsTightApartness (fun x y : ULift.{v} S ↦ ap x.down y.down) where
  irrefl x := IsApartness.irrefl x.down
  symm _ _ h := IsApartness.symm h
  cotrans _ _ h y := IsApartness.cotrans h y.down
  tight x y h := by
    cases x with
    | up a =>
      cases y with
      | up b =>
        exact congrArg ULift.up (IsTightApartness.tight h)

/-- Restricting a tight apartness on `S` to any subtype `{x : S // P x}` preserves tight
apartness. -/
@[constructive_zf]
instance isTightApartness_subtype {S : Type u} {ap : S → S → Prop} [IsTightApartness ap]
    {P : S → Prop} :
    IsTightApartness (fun x y : {x : S // P x} ↦ ap x.1 y.1) where
  irrefl x := IsApartness.irrefl x.1
  symm _ _ h := IsApartness.symm h
  cotrans _ _ h y := IsApartness.cotrans h y.1
  tight _ _ h := Subtype.ext (IsTightApartness.tight h)

end TightApartnessInstances

/-! ### Equivalence relations and apartness (`aset1`) -/

section EquivalenceVsApartness

/-- Every equivalence relation on every type in universe `w` is the negation of some apartness
relation if and only if the law of excluded middle holds. -/
@[constructive_zf]
theorem aset1_excludedMiddle.{w} :
    (∀ (S : Type w) (E : S → S → Prop), Equivalence E →
      ∃ ap : S → S → Prop, IsApartness ap ∧ ∀ x y : S, E x y ↔ ¬ ap x y) ↔
    ExcludedMiddleProp := by
  constructor
  · intro h
    refine ConstructiveLogic.excludedMiddle_of_dne fun P hnnp ↦ ?_
    let E : ULift.{w} Bool → ULift.{w} Bool → Prop := fun x y ↦ x = y ∨ P
    have hE : Equivalence E :=
      { refl := fun _ ↦ Or.inl rfl
        symm := fun hxy ↦ hxy.elim (fun heq ↦ Or.inl heq.symm) Or.inr
        trans := fun hxy hyz ↦
          hxy.elim (fun h1 ↦ hyz.elim (fun h2 ↦ Or.inl (h1.trans h2)) Or.inr) Or.inr }
    rcases h (ULift.{w} Bool) E hE with ⟨ap, _, hiff⟩
    have hnotap : ¬ ap (ULift.up false) (ULift.up true) := fun hap ↦
      hnnp fun hp ↦ ((hiff (ULift.up false) (ULift.up true)).mp (Or.inr hp)) hap
    rcases (hiff (ULift.up false) (ULift.up true)).mpr hnotap with hft | hp
    · have hbool : false = true := congrArg ULift.down hft
      cases hbool
    · exact hp
  · intro hem S E hE
    refine ⟨fun x y ↦ ¬ E x y, ?_, fun x y ↦ ?_⟩
    · exact
        { irrefl := fun x hxx ↦ hxx (hE.refl x)
          symm := fun _ _ hxy hyx ↦ hxy (hE.symm hyx)
          cotrans := fun x z hxz y ↦
            (excludedMiddleProp_iff.mp hem (E x y)).elim
              (fun hxy ↦ Or.inr fun hyz ↦ hxz (hE.trans hxy hyz))
              Or.inl }
    · constructor
      · exact fun hxy hn ↦ hn hxy
      · exact fun hnn ↦
          (excludedMiddleProp_iff.mp hem (E x y)).elim id (fun hn ↦ False.elim (hnn hn))

/-- The negation of every equivalence relation on every type in universe `w` is an apartness
relation if and only if propositional De Morgan's law holds. -/
@[constructive_zf]
theorem aset1_deMorgan.{w} :
    (∀ (S : Type w) (E : S → S → Prop), Equivalence E →
      IsApartness (fun x y ↦ ¬ E x y)) ↔
    ConstructiveLogic.DeMorganProp := by
  constructor
  · intro h
    refine ConstructiveLogic.deMorganProp_iff.mpr fun P Q hnpq ↦ ?_
    let E0 : Option Bool → Option Bool → Prop
      | none, none => True
      | some false, some false => True
      | some true, some true => True
      | none, some false => P
      | some false, none => P
      | some false, some true => Q
      | some true, some false => Q
      | none, some true => P ∧ Q
      | some true, none => P ∧ Q
    let E : ULift.{w} (Option Bool) → ULift.{w} (Option Bool) → Prop :=
      fun x y ↦ E0 x.down y.down
    have hE : Equivalence E :=
      { refl := fun ⟨x⟩ ↦ by rcases x with _ | (_ | _) <;> trivial
        symm := fun {x y} hxy ↦ by
          rcases x with ⟨_ | (_ | _)⟩ <;> rcases y with ⟨_ | (_ | _)⟩ <;> exact hxy
        trans := fun {x y z} hxy hyz ↦ by
          rcases x with ⟨_ | (_ | _)⟩ <;> rcases y with ⟨_ | (_ | _)⟩ <;>
            rcases z with ⟨_ | (_ | _)⟩ <;>
            first | exact True.intro | exact hxy | exact hyz | exact hxy.1 | exact hxy.2 |
              exact hyz.1 | exact hyz.2 | exact ⟨hxy, hyz⟩ | exact ⟨hyz, hxy⟩ }
    have hap : IsApartness (fun x y ↦ ¬ E x y) := h (ULift.{w} (Option Bool)) E hE
    exact hap.cotrans (x := ULift.up none) (z := ULift.up (some true)) hnpq
      (ULift.up (some false))
  · intro hdm S E hE
    exact
      { irrefl := fun x hxx ↦ hxx (hE.refl x)
        symm := fun _ _ hxy hyx ↦ hxy (hE.symm hyx)
        cotrans := fun x z hxz y ↦
          ConstructiveLogic.deMorganProp_iff.mp hdm (E x y) (E y z) fun ⟨hxy, hyz⟩ ↦
            hxz (hE.trans hxy hyz) }

end EquivalenceVsApartness

/-! ### Apartness complements and distinguishing subsets (`senegcom`) -/

section DistinguishingSubsets

/-- An element `x` lies in the apartness complement `~Y` if and only if `Y ⊆ x̃`. -/
@[constructive_zf]
theorem mem_apartCompl_iff_subset_apartSingleton {S : Type u} {ap : S → S → Prop}
    [IsApartness ap] {Y : Set S} {x : S} :
    x ∈ apartCompl ap Y ↔ Y ⊆ apartSingleton ap x := by
  constructor
  · intro hx y hy
    exact mem_apartSingleton_iff.mpr (IsApartness.symm ((mem_apartCompl_iff.mp hx) y hy))
  · intro hsub
    exact mem_apartCompl_iff.mpr fun y hy ↦
      IsApartness.symm (mem_apartSingleton_iff.mp (hsub hy))

/-- The apartness complement of a subset is always contained in its logical complement. -/
@[constructive_zf]
theorem apartCompl_subset_compl {S : Type u} {ap : S → S → Prop} [IsApartness ap] (Y : Set S) :
    apartCompl ap Y ⊆ Yᶜ := fun x hx hmem ↦
  IsApartness.irrefl x ((mem_apartCompl_iff.mp hx) x hmem)

/-- If the logical complement of every subset of every tight apartness set in universe `w` is
contained in its apartness complement, then Markov's principle holds. -/
@[constructive_zf]
theorem mp_of_forall_tight_compl_subset_apartCompl.{w}
    (h : ∀ (S : Type w) (ap : S → S → Prop) [IsTightApartness ap] (Y : Set S),
      Yᶜ ⊆ apartCompl ap Y) :
    ConstructiveLogic.MarkovPrinciple := by
  refine ConstructiveLogic.mp_of_forall_cantor_apart_of_ne fun a hne ↦ ?_
  let S := ULift.{w} (ℕ → Bool)
  let ap : S → S → Prop := fun x y ↦ ConstructiveLogic.cantorApart x.down y.down
  let z : ℕ → Bool := fun _ ↦ false
  let Y : Set S := {ULift.up z}
  have hmem : ULift.up a ∈ Yᶜ := fun ha ↦
    hne (congrArg ULift.down (Set.mem_singleton_iff.mp ha))
  have hcompl : ULift.up a ∈ apartCompl ap Y := h S ap Y hmem
  exact (mem_apartCompl_iff.mp hcompl) (ULift.up z) (Set.mem_singleton (ULift.up z))

/-- Real-line specialization on Bishop's constructive reals: if `Yᶜ ⊆ ~Y` for every subset
`Y ⊆ BishopReal` under `bishopApart`, then Markov's principle holds. -/
@[constructive_zf]
theorem mp_of_bishopReal_compl_subset_apartCompl
    (h : ∀ Y : Set ConstructiveLogic.BishopReal,
      Yᶜ ⊆ apartCompl ConstructiveLogic.bishopApart Y) :
    ConstructiveLogic.MarkovPrinciple := by
  refine ConstructiveLogic.mp_of_forall_bishopReal_apart_of_ne fun x hne ↦ ?_
  have hmem : x ∈ ({(0 : ConstructiveLogic.BishopReal)} : Set ConstructiveLogic.BishopReal)ᶜ :=
    fun hx ↦ hne (Set.mem_singleton_iff.mp hx)
  exact (mem_apartCompl_iff.mp (h {0} hmem)) 0 (Set.mem_singleton 0)

/-- The apartness complement `ã` of any singleton `{a}` is a quasi-detachable subset. -/
@[constructive_zf]
theorem isQDSubset_apartSingleton {S : Type u} {ap : S → S → Prop} [IsApartness ap] (a : S) :
    IsQDSubset ap (apartSingleton ap a) := by
  refine isQDSubset_iff.mpr fun x y hy ↦ ?_
  have hya : ap y a := mem_apartSingleton_iff.mp hy
  rcases IsApartness.cotrans hya x with hyx | hxa
  · exact Or.inr (IsApartness.symm hyx)
  · exact Or.inl (mem_apartSingleton_iff.mpr hxa)

/-- Every strongly detachable subset is quasi-detachable. -/
@[constructive_zf]
theorem senegcom_i_fwd {S : Type u} {ap : S → S → Prop} {Y : Set S}
    (hY : IsSDSubset ap Y) : IsQDSubset ap Y := by
  refine isQDSubset_iff.mpr fun x y hy ↦ ?_
  rcases isSDSubset_iff.mp hY x with hx | hcompl
  · exact Or.inl hx
  · exact Or.inr ((mem_apartCompl_iff.mp hcompl) y hy)

/-- If every quasi-detachable subset of every tight apartness set in universe `w` is strongly
detachable, then `LPO` holds. -/
@[constructive_zf]
theorem senegcom_i_conv.{w}
    (h : ∀ (S : Type w) (ap : S → S → Prop) [IsTightApartness ap] (Y : Set S),
      IsQDSubset ap Y → IsSDSubset ap Y) :
    ConstructiveLogic.LPO := by
  refine ConstructiveLogic.lpo_of_forall_cantor_eq_or_apart fun a ↦ ?_
  let S := ULift.{w} (ℕ → Bool)
  let ap : S → S → Prop := fun x y ↦ ConstructiveLogic.cantorApart x.down y.down
  let z : S := ULift.up (fun _ ↦ false)
  have hsd : IsSDSubset ap (apartSingleton ap z) :=
    h S ap (apartSingleton ap z) (isQDSubset_apartSingleton z)
  rcases isSDSubset_iff.mp hsd (ULift.up a) with hmem | hcompl
  · have hap : ap (ULift.up a) z := mem_apartSingleton_iff.mp hmem
    exact Or.inr hap
  · have hnot : ¬ ap (ULift.up a) z := fun hap ↦
      apartCompl_subset_compl (apartSingleton ap z) hcompl (mem_apartSingleton_iff.mpr hap)
    exact Or.inl (ConstructiveLogic.cantorApart_tight hnot)

/-- Real-line specialization on Bishop's constructive reals: if every quasi-detachable subset of
`BishopReal` under `bishopApart` is strongly detachable, then `LPO` holds. -/
@[constructive_zf]
theorem senegcom_i_conv_bishopReal
    (h : ∀ Y : Set ConstructiveLogic.BishopReal,
      IsQDSubset ConstructiveLogic.bishopApart Y →
        IsSDSubset ConstructiveLogic.bishopApart Y) :
    ConstructiveLogic.LPO := by
  refine ConstructiveLogic.lpo_of_forall_bishopReal_eq_or_apart fun x ↦ ?_
  have hsd : IsSDSubset ConstructiveLogic.bishopApart
      (apartSingleton ConstructiveLogic.bishopApart 0) :=
    h (apartSingleton ConstructiveLogic.bishopApart 0) (isQDSubset_apartSingleton 0)
  rcases isSDSubset_iff.mp hsd x with hmem | hcompl
  · exact Or.inr (mem_apartSingleton_iff.mp hmem)
  · have hnot : ¬ ConstructiveLogic.bishopApart x 0 := fun hap ↦
      apartCompl_subset_compl (apartSingleton ConstructiveLogic.bishopApart 0) hcompl
        (mem_apartSingleton_iff.mpr hap)
    exact Or.inl (ConstructiveLogic.bishopApart_tight hnot)

/-- For every quasi-detachable subset `Y`, the apartness complement `~Y` equals the logical
complement `Yᶜ`. -/
@[constructive_zf]
theorem senegcom_ii {S : Type u} {ap : S → S → Prop} [IsApartness ap] {Y : Set S}
    (hY : IsQDSubset ap Y) : apartCompl ap Y = Yᶜ := by
  refine Set.Subset.antisymm (apartCompl_subset_compl Y) fun x hx ↦ ?_
  refine mem_apartCompl_iff.mpr fun y hy ↦ ?_
  rcases isQDSubset_iff.mp hY x y hy with hxy | hap
  · exact False.elim (hx hxy)
  · exact hap

/-- If every quasi-detachable subset of every tight apartness set in universe `w` is detachable,
then `LPO` holds. -/
@[constructive_zf]
theorem senegcom_iii.{w}
    (h : ∀ (S : Type w) (ap : S → S → Prop) [IsTightApartness ap] (Y : Set S),
      IsQDSubset ap Y → IsDSubset Y) :
    ConstructiveLogic.LPO := by
  refine ConstructiveLogic.lpo_of_forall_cantor_eq_or_apart fun a ↦ ?_
  let S := ULift.{w} (ℕ → Bool)
  let ap : S → S → Prop := fun x y ↦ ConstructiveLogic.cantorApart x.down y.down
  let z : S := ULift.up (fun _ ↦ false)
  have hd : IsDSubset (apartSingleton ap z) :=
    h S ap (apartSingleton ap z) (isQDSubset_apartSingleton z)
  rcases isDSubset_iff.mp hd (ULift.up a) with hmem | hnmem
  · have hap : ap (ULift.up a) z := mem_apartSingleton_iff.mp hmem
    exact Or.inr hap
  · exact Or.inl (ConstructiveLogic.cantorApart_tight fun hap ↦
      hnmem (mem_apartSingleton_iff.mpr hap))

/-- Real-line specialization on Bishop's constructive reals: if every quasi-detachable subset of
`BishopReal` under `bishopApart` is detachable, then `LPO` holds. -/
@[constructive_zf]
theorem senegcom_iii_bishopReal
    (h : ∀ Y : Set ConstructiveLogic.BishopReal,
      IsQDSubset ConstructiveLogic.bishopApart Y → IsDSubset Y) :
    ConstructiveLogic.LPO := by
  refine ConstructiveLogic.lpo_of_forall_bishopReal_eq_or_apart fun x ↦ ?_
  have hd : IsDSubset (apartSingleton ConstructiveLogic.bishopApart 0) :=
    h (apartSingleton ConstructiveLogic.bishopApart 0) (isQDSubset_apartSingleton 0)
  rcases isDSubset_iff.mp hd x with hmem | hnmem
  · exact Or.inr (mem_apartSingleton_iff.mp hmem)
  · exact Or.inl (ConstructiveLogic.bishopApart_tight fun hap ↦
      hnmem (mem_apartSingleton_iff.mpr hap))

/-- If every detachable subset of every tight apartness set in universe `w` is quasi-detachable,
then Markov's principle holds. -/
@[constructive_zf]
theorem senegcom_iv.{w}
    (h : ∀ (S : Type w) (ap : S → S → Prop) [IsTightApartness ap] (Y : Set S),
      IsDSubset Y → IsQDSubset ap Y) :
    ConstructiveLogic.MarkovPrinciple := by
  refine ConstructiveLogic.mp_of_forall_cantor_apart_of_ne fun a hne ↦ ?_
  let z : ℕ → Bool := fun _ ↦ false
  let Sub := {x : ℕ → Bool // x = z ∨ x = a}
  let S := ULift.{w} Sub
  let apSub : Sub → Sub → Prop := fun x y ↦ ConstructiveLogic.cantorApart x.1 y.1
  let ap : S → S → Prop := fun x y ↦ apSub x.down y.down
  let Y : Set S := {x : S | x.down.1 = z}
  have hd : IsDSubset Y := isDSubset_iff.mpr fun x ↦ by
    rcases x.down.2 with hxz | hxa
    · exact Or.inl hxz
    · exact Or.inr fun hxz ↦ hne (hxa.symm.trans hxz)
  have hqd : IsQDSubset ap Y := h S ap Y hd
  let xA : S := ULift.up ⟨a, Or.inr rfl⟩
  let xZ : S := ULift.up ⟨z, Or.inl rfl⟩
  rcases isQDSubset_iff.mp hqd xA xZ rfl with haz | hap
  · exact False.elim (hne haz)
  · exact hap

/-- Real-line specialization on Bishop's constructive reals: if on every subset `A ⊆ BishopReal`
(with the induced tight apartness) every detachable subset is quasi-detachable, then Markov's
principle holds. -/
@[constructive_zf]
theorem senegcom_iv_bishopReal
    (h : ∀ (A : Set ConstructiveLogic.BishopReal) (Y : Set A),
      IsDSubset Y →
        IsQDSubset (fun x y : A ↦ ConstructiveLogic.bishopApart x.1 y.1) Y) :
    ConstructiveLogic.MarkovPrinciple := by
  refine ConstructiveLogic.mp_of_forall_bishopReal_apart_of_ne fun a hne ↦ ?_
  let A : Set ConstructiveLogic.BishopReal := {0, a}
  let Y : Set A := {x : A | x.1 = 0}
  have hd : IsDSubset Y := isDSubset_iff.mpr fun x ↦ by
    rcases x.2 with hx0 | hxa
    · exact Or.inl hx0
    · exact Or.inr fun hx0 ↦ hne ((Set.mem_singleton_iff.mp hxa).symm.trans hx0)
  have hqd := h A Y hd
  let xA : A := ⟨a, Set.mem_insert_of_mem 0 (Set.mem_singleton a)⟩
  let x0 : A := ⟨0, Set.mem_insert 0 {a}⟩
  rcases isQDSubset_iff.mp hqd xA x0 rfl with ha0 | hap
  · exact False.elim (hne ha0)
  · exact hap

/-- Every strongly detachable subset is detachable. -/
@[constructive_zf]
theorem senegcom_v_fwd {S : Type u} {ap : S → S → Prop} [IsApartness ap] {Y : Set S}
    (hY : IsSDSubset ap Y) : IsDSubset Y := by
  refine isDSubset_iff.mpr fun x ↦ ?_
  rcases isSDSubset_iff.mp hY x with hx | hcompl
  · exact Or.inl hx
  · exact Or.inr (apartCompl_subset_compl Y hcompl)

/-- If every detachable subset of every tight apartness set in universe `w` is strongly
detachable, then Markov's principle holds. -/
@[constructive_zf]
theorem senegcom_v_conv.{w}
    (h : ∀ (S : Type w) (ap : S → S → Prop) [IsTightApartness ap] (Y : Set S),
      IsDSubset Y → IsSDSubset ap Y) :
    ConstructiveLogic.MarkovPrinciple :=
  senegcom_iv.{w} fun S ap _ Y hd ↦ senegcom_i_fwd (h S ap Y hd)

/-- Real-line specialization on Bishop's constructive reals: if on every subset `A ⊆ BishopReal`
(with the induced tight apartness) every detachable subset is strongly detachable, then Markov's
principle holds. -/
@[constructive_zf]
theorem senegcom_v_conv_bishopReal
    (h : ∀ (A : Set ConstructiveLogic.BishopReal) (Y : Set A),
      IsDSubset Y →
        IsSDSubset (fun x y : A ↦ ConstructiveLogic.bishopApart x.1 y.1) Y) :
    ConstructiveLogic.MarkovPrinciple :=
  senegcom_iv_bishopReal fun A Y hd ↦ senegcom_i_fwd (h A Y hd)

/-- If every subset of every tight apartness set in universe `w` is quasi-detachable, then `LPO`
holds. -/
@[constructive_zf]
theorem senegcom_vi.{w}
    (h : ∀ (S : Type w) (ap : S → S → Prop) [IsTightApartness ap] (Y : Set S),
      IsQDSubset ap Y) :
    ConstructiveLogic.LPO := by
  refine ConstructiveLogic.lpo_of_forall_cantor_eq_or_apart fun a ↦ ?_
  let S := ULift.{w} (ℕ → Bool)
  let ap : S → S → Prop := fun x y ↦ ConstructiveLogic.cantorApart x.down y.down
  let z : S := ULift.up (fun _ ↦ false)
  have hqd : IsQDSubset ap {z} := h S ap {z}
  rcases isQDSubset_iff.mp hqd (ULift.up a) z (Set.mem_singleton z) with haz | hap
  · exact Or.inl (congrArg ULift.down (Set.mem_singleton_iff.mp haz))
  · exact Or.inr hap

/-- Real-line specialization on Bishop's constructive reals: if every subset of `BishopReal` under
`bishopApart` is quasi-detachable, then `LPO` holds. -/
@[constructive_zf]
theorem senegcom_vi_bishopReal
    (h : ∀ Y : Set ConstructiveLogic.BishopReal, IsQDSubset ConstructiveLogic.bishopApart Y) :
    ConstructiveLogic.LPO := by
  refine ConstructiveLogic.lpo_of_forall_bishopReal_eq_or_apart fun x ↦ ?_
  rcases isQDSubset_iff.mp (h {0}) x 0 (Set.mem_singleton 0) with hx0 | hap
  · exact Or.inl (Set.mem_singleton_iff.mp hx0)
  · exact Or.inr hap

end DistinguishingSubsets

/-! ### Irreflexivity, relation apartness complements, and co-transitivity -/

section CoRelationProperties

/-- Every strongly irreflexive relation on a set with apartness is irreflexive. -/
@[constructive_zf]
theorem isIrreflRel_of_isStronglyIrrefl {S : Type u} {ap : S → S → Prop} [IsApartness ap]
    {α : S → S → Prop} (hα : IsStronglyIrrefl ap α) : IsIrreflRel α :=
  isIrreflRel_iff.mpr fun x hxx ↦ IsApartness.irrefl x (isStronglyIrrefl_iff.mp hα hxx)

/-- If every irreflexive relation on every tight apartness set in universe `w` is strongly
irreflexive, then Markov's principle holds. -/
@[constructive_zf]
theorem mp_of_forall_tight_isStronglyIrrefl_of_isIrreflRel.{w}
    (h : ∀ (S : Type w) (ap : S → S → Prop) [IsTightApartness ap] (α : S → S → Prop),
      IsIrreflRel α → IsStronglyIrrefl ap α) :
    ConstructiveLogic.MarkovPrinciple := by
  refine ConstructiveLogic.mp_of_forall_cantor_apart_of_ne fun a hne ↦ ?_
  let S := ULift.{w} (ℕ → Bool)
  let ap : S → S → Prop := fun x y ↦ ConstructiveLogic.cantorApart x.down y.down
  let α : S → S → Prop := fun x y ↦ x ≠ y
  have hirr : IsIrreflRel α := isIrreflRel_iff.mpr fun _ hxx ↦ hxx rfl
  have hsi : IsStronglyIrrefl ap α := h S ap α hirr
  have hne' : ULift.up.{w} a ≠ ULift.up.{w} (fun _ ↦ false) := fun heq ↦
    hne (congrArg ULift.down heq)
  exact isStronglyIrrefl_iff.mp hsi hne'

/-- Real-line specialization on Bishop's constructive reals: if every irreflexive relation on
`BishopReal` is strongly irreflexive with respect to `bishopApart`, then Markov's principle
holds. -/
@[constructive_zf]
theorem mp_of_bishopReal_isStronglyIrrefl_of_isIrreflRel
    (h : ∀ α : ConstructiveLogic.BishopReal → ConstructiveLogic.BishopReal → Prop,
      IsIrreflRel α → IsStronglyIrrefl ConstructiveLogic.bishopApart α) :
    ConstructiveLogic.MarkovPrinciple := by
  refine ConstructiveLogic.mp_of_forall_bishopReal_apart_of_ne fun x hne ↦ ?_
  have hirr : IsIrreflRel (fun a b : ConstructiveLogic.BishopReal ↦ a ≠ b) :=
    isIrreflRel_iff.mpr fun _ hxx ↦ hxx rfl
  exact isStronglyIrrefl_iff.mp (h _ hirr) hne

/-- A relation `α` is strongly irreflexive if and only if its apartness complement `~α` is
reflexive. -/
@[constructive_zf]
theorem reflexiveconsistent_i {S : Type u} {ap : S → S → Prop} [IsApartness ap]
    {α : S → S → Prop} :
    IsStronglyIrrefl ap α ↔ ∀ x : S, relApartCompl ap α x x := by
  constructor
  · intro hsi x
    refine relApartCompl_iff.mpr fun a b hab ↦ ?_
    rcases IsApartness.cotrans (isStronglyIrrefl_iff.mp hsi hab) x with hax | hxb
    · exact Or.inl (IsApartness.symm hax)
    · exact Or.inr hxb
  · intro hrefl
    refine isStronglyIrrefl_iff.mpr fun a b hab ↦ ?_
    rcases (relApartCompl_iff.mp (hrefl a)) a b hab with haa | hab'
    · exact False.elim (IsApartness.irrefl a haa)
    · exact hab'

/-- If `α` is reflexive, then its apartness complement `~α` is strongly irreflexive. -/
@[constructive_zf]
theorem reflexiveconsistent_ii {S : Type u} {ap : S → S → Prop} [IsApartness ap]
    {α : S → S → Prop} (hrefl : ∀ x : S, α x x) :
    IsStronglyIrrefl ap (relApartCompl ap α) := by
  refine isStronglyIrrefl_iff.mpr fun x y hxy ↦ ?_
  rcases (relApartCompl_iff.mp hxy) y y (hrefl y) with hap | hyy
  · exact hap
  · exact False.elim (IsApartness.irrefl y hyy)

/-- If `α` is symmetric, then its apartness complement `~α` is symmetric. -/
@[constructive_zf]
theorem reflexiveconsistent_iii {S : Type u} {ap : S → S → Prop} {α : S → S → Prop}
    (hsymm : ∀ x y : S, α x y → α y x) :
    ∀ x y : S, relApartCompl ap α x y → relApartCompl ap α y x := fun _ _ hxy ↦
  relApartCompl_iff.mpr fun a b hab ↦ ((relApartCompl_iff.mp hxy) b a (hsymm a b hab)).symm

/-- If `α` is co-transitive, then its apartness complement `~α` is transitive. -/
@[constructive_zf]
theorem reflexiveconsistent_iv {S : Type u} {ap : S → S → Prop} [IsApartness ap]
    {α : S → S → Prop} (hct : IsCoTransitive α) :
    ∀ x y z : S, relApartCompl ap α x y → relApartCompl ap α y z →
      relApartCompl ap α x z := by
  intro x y z hxy hyz
  refine relApartCompl_iff.mpr fun a b hab ↦ ?_
  rcases isCoTransitive_iff.mp hct hab y with hay | hyb
  · rcases (relApartCompl_iff.mp hxy) a y hay with hxa | hyy
    · exact Or.inl hxa
    · exact False.elim (IsApartness.irrefl y hyy)
  · rcases (relApartCompl_iff.mp hyz) y b hyb with hyy | hzb
    · exact False.elim (IsApartness.irrefl y hyy)
    · exact Or.inr hzb

/-- The logical complement of a co-transitive relation is transitive. -/
@[constructive_zf]
theorem trans_not_of_isCoTransitive {S : Type u} {α : S → S → Prop} (hα : IsCoTransitive α) :
    ∀ x y z : S, ¬ α x y → ¬ α y z → ¬ α x z :=
  fun _ y _ hxy hyz hxz ↦ (isCoTransitive_iff.mp hα hxz y).elim hxy hyz

/-- If the logical complement of every transitive relation on every type in universe `w` is
co-transitive, then `LLPO` holds. -/
@[constructive_zf]
theorem llpo_of_forall_isCoTransitive_not_of_trans.{w}
    (h : ∀ (S : Type w) (r : S → S → Prop),
      (∀ x y z : S, r x y → r y z → r x z) → IsCoTransitive (fun x y ↦ ¬ r x y)) :
    ConstructiveLogic.LLPO := by
  refine ConstructiveLogic.llpo_of_forall_cantor_not_lt_or fun a b ↦ ?_
  let S := ULift.{w} (ℕ → Bool)
  let r : S → S → Prop := fun x y ↦ ConstructiveLogic.cantorLt x.down y.down
  have htrans : ∀ x y z : S, r x y → r y z → r x z :=
    fun _ _ _ hxy hyz ↦ ConstructiveLogic.cantorLt_trans hxy hyz
  have hct : IsCoTransitive (fun x y ↦ ¬ r x y) := h S r htrans
  exact isCoTransitive_iff.mp hct (ConstructiveLogic.cantorLt_irrefl a) (ULift.up b)

/-- Real-line specialization on Bishop's constructive reals: if the logical complement
`¬ (· < ·)` of `<` on `BishopReal` is co-transitive, then `LLPO` holds. -/
@[constructive_zf]
theorem llpo_of_bishopReal_not_lt_isCoTransitive
    (h : IsCoTransitive (fun x y : ConstructiveLogic.BishopReal ↦ ¬ x < y)) :
    ConstructiveLogic.LLPO :=
  ConstructiveLogic.llpo_of_forall_bishopReal_not_lt_or fun x ↦
    isCoTransitive_iff.mp h (ConstructiveLogic.bishopReal_lt_irrefl x) 0

/-- On Cantor space `ℕ → Bool`, the apartness complement of `¬ cantorLt` is `cantorLt`. -/
@[constructive_zf]
theorem relApartCompl_not_cantorLt_eq :
    ∀ a b : ℕ → Bool,
      relApartCompl ConstructiveLogic.cantorApart
        (fun x y ↦ ¬ ConstructiveLogic.cantorLt x y) a b ↔
      ConstructiveLogic.cantorLt a b := by
  intro a b
  constructor
  · intro h
    have hba : ConstructiveLogic.cantorApart b a := by
      rcases (relApartCompl_iff.mp h) a a (ConstructiveLogic.cantorLt_irrefl a) with haa | hba
      · exact False.elim (ConstructiveLogic.cantorApart_irrefl a haa)
      · exact hba
    rcases ConstructiveLogic.cantorLt_or_gt_of_cantorApart hba with hlt | hgt
    · exfalso
      rcases (relApartCompl_iff.mp h) a b (ConstructiveLogic.cantorLt_asymm hlt) with haa | hbb
      · exact ConstructiveLogic.cantorApart_irrefl a haa
      · exact ConstructiveLogic.cantorApart_irrefl b hbb
    · exact hgt
  · intro hab
    refine relApartCompl_iff.mpr fun x y hnxy ↦ ?_
    rcases ConstructiveLogic.cantorLt_cotrans hab x with hax | hxb
    · exact Or.inl (ConstructiveLogic.cantorApart_of_cantorLt hax)
    · rcases ConstructiveLogic.cantorLt_cotrans hxb y with hxy | hyb
      · exact False.elim (hnxy hxy)
      · exact Or.inr
          (ConstructiveLogic.cantorApart_symm (ConstructiveLogic.cantorApart_of_cantorLt hyb))

/-- On Bishop's constructive reals `BishopReal`, the apartness complement of the logical
complement `¬ (· < ·)` of `<` is `<`. -/
@[constructive_zf]
theorem relApartCompl_not_bishopRealLt_eq :
    ∀ x y : ConstructiveLogic.BishopReal,
      relApartCompl ConstructiveLogic.bishopApart (fun a b ↦ ¬ a < b) x y ↔ x < y := by
  intro x y
  constructor
  · intro h
    have hyx : ConstructiveLogic.bishopApart y x := by
      rcases (relApartCompl_iff.mp h) x x (ConstructiveLogic.bishopReal_lt_irrefl x) with
        hxx | hyx
      · exact False.elim (ConstructiveLogic.bishopApart_irrefl x hxx)
      · exact hyx
    rcases ConstructiveLogic.bishopApart_iff.mp hyx with hlt | hgt
    · exfalso
      rcases (relApartCompl_iff.mp h) x y (ConstructiveLogic.bishopReal_lt_asymm hlt) with
        hxx | hyy
      · exact ConstructiveLogic.bishopApart_irrefl x hxx
      · exact ConstructiveLogic.bishopApart_irrefl y hyy
    · exact hgt
  · intro hxy
    refine relApartCompl_iff.mpr fun a b hnab ↦ ?_
    rcases ConstructiveLogic.bishopReal_lt_cotrans hxy a with hxa | hay
    · exact Or.inl (ConstructiveLogic.bishopApart_iff.mpr (Or.inl hxa))
    · rcases ConstructiveLogic.bishopReal_lt_cotrans hay b with hab | hby
      · exact False.elim (hnab hab)
      · exact Or.inr (ConstructiveLogic.bishopApart_iff.mpr (Or.inr hby))

end CoRelationProperties

/-! ### Co-quasiorders and their classes -/

section CoQuasiorders

/-- Every co-quasiorder is a quasi-detachable subset of `S × S` under the product apartness. -/
@[constructive_zf]
theorem senegcompl_i {S : Type u} {ap : S → S → Prop} [IsApartness ap]
    {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) :
    IsQDSubset (prodApart ap ap) (relGraph τ) := by
  rcases isCoQuasiorder_iff.mp hτ with ⟨hsi, hct⟩
  refine isQDSubset_iff.mpr fun ⟨x, y⟩ ⟨a, b⟩ hab ↦ ?_
  have hab' : τ a b := mem_relGraph_iff.mp hab
  rcases isCoTransitive_iff.mp hct hab' x with hax | hxb
  · exact Or.inr (prodApart_iff.mpr (Or.inl (IsApartness.symm (isStronglyIrrefl_iff.mp hsi hax))))
  · rcases isCoTransitive_iff.mp hct hxb y with hxy | hyb
    · exact Or.inl (mem_relGraph_iff.mpr hxy)
    · exact Or.inr (prodApart_iff.mpr (Or.inr (isStronglyIrrefl_iff.mp hsi hyb)))

/-- The graph of the apartness complement of a co-quasiorder coincides with the logical complement
of its graph. -/
@[constructive_zf]
theorem senegcompl_ii_set {S : Type u} {ap : S → S → Prop} [IsApartness ap]
    {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) :
    relGraph (relApartCompl ap τ) = (relGraph τ)ᶜ := by
  rw [relGraph_relApartCompl]
  exact senegcom_ii (senegcompl_i hτ)

/-- For every co-quasiorder `τ`, the apartness complement `~τ` coincides pointwise with `¬ τ`. -/
@[constructive_zf]
theorem senegcompl_ii {S : Type u} {ap : S → S → Prop} [IsApartness ap]
    {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) :
    ∀ x y : S, relApartCompl ap τ x y ↔ ¬ τ x y := by
  intro x y
  have h := Set.ext_iff.mp (senegcompl_ii_set hτ) (x, y)
  simp only [mem_relGraph_iff, Set.mem_compl_iff] at h
  exact h

/-- Any strongly detachable subset `T` induces a co-quasiorder `a ∈ ~T ∧ b ∈ T`. -/
@[constructive_zf]
theorem lem3_1 {S : Type u} {ap : S → S → Prop} {T : Set S} (hT : IsSDSubset ap T) :
    IsCoQuasiorder ap (fun a b ↦ a ∈ apartCompl ap T ∧ b ∈ T) := by
  refine isCoQuasiorder_iff.mpr ⟨?_, ?_⟩
  · exact isStronglyIrrefl_iff.mpr fun _ _ ⟨ha, hb⟩ ↦ (mem_apartCompl_iff.mp ha) _ hb
  · refine isCoTransitive_iff.mpr fun _ _ ⟨ha, hb⟩ x ↦ ?_
    rcases isSDSubset_iff.mp hT x with hx | hxcompl
    · exact Or.inl ⟨ha, hx⟩
    · exact Or.inr ⟨hxcompl, hb⟩

/-- Dual construction: any strongly detachable subset `T` induces a co-quasiorder
`a ∈ T ∧ b ∈ ~T`. -/
@[constructive_zf]
theorem lem3_1_dual {S : Type u} {ap : S → S → Prop} [IsApartness ap] {T : Set S}
    (hT : IsSDSubset ap T) :
    IsCoQuasiorder ap (fun a b ↦ a ∈ T ∧ b ∈ apartCompl ap T) := by
  refine isCoQuasiorder_iff.mpr ⟨?_, ?_⟩
  · exact isStronglyIrrefl_iff.mpr fun _ _ ⟨ha, hb⟩ ↦
      IsApartness.symm ((mem_apartCompl_iff.mp hb) _ ha)
  · refine isCoTransitive_iff.mpr fun _ _ ⟨ha, hb⟩ x ↦ ?_
    rcases isSDSubset_iff.mp hT x with hx | hxcompl
    · exact Or.inr ⟨hx, hb⟩
    · exact Or.inl ⟨ha, hxcompl⟩

/-- Every apartness relation is a co-quasiorder with respect to itself. -/
@[constructive_zf]
theorem isCoQuasiorder_self {S : Type u} (ap : S → S → Prop) [IsApartness ap] :
    IsCoQuasiorder ap ap :=
  isCoQuasiorder_iff.mpr
    ⟨isStronglyIrrefl_iff.mpr fun _ _ h ↦ h,
     isCoTransitive_iff.mpr fun _ _ h z ↦ IsApartness.cotrans h z⟩

/-- If every left class `aτ` of every co-quasiorder `τ` on every tight apartness set in universe
`w` is detachable, then `LPO` holds. -/
@[constructive_zf]
theorem p11_bhm_i.{w}
    (h : ∀ (S : Type w) (ap : S → S → Prop) [IsTightApartness ap] (τ : S → S → Prop),
      IsCoQuasiorder ap τ → ∀ a : S, IsDSubset (leftClass τ a)) :
    ConstructiveLogic.LPO := by
  refine ConstructiveLogic.lpo_of_forall_cantor_eq_or_apart fun b ↦ ?_
  let S := ULift.{w} (ℕ → Bool)
  let ap : S → S → Prop := fun x y ↦ ConstructiveLogic.cantorApart x.down y.down
  let z : S := ULift.up (fun _ ↦ false)
  have hd : IsDSubset (leftClass ap z) := h S ap ap (isCoQuasiorder_self ap) z
  rcases isDSubset_iff.mp hd (ULift.up b) with hmem | hnmem
  · have hap : ap z (ULift.up b) := mem_leftClass_iff.mp hmem
    exact Or.inr (ConstructiveLogic.cantorApart_symm hap)
  · have hnot : ¬ ConstructiveLogic.cantorApart b (fun _ ↦ false) := fun hap ↦
      hnmem (mem_leftClass_iff.mpr (ConstructiveLogic.cantorApart_symm hap))
    exact Or.inl (ConstructiveLogic.cantorApart_tight hnot)

/-- If every left class `aτ` of every co-quasiorder `τ` on every tight apartness set in universe
`w` is strongly detachable, then `LPO` holds. -/
@[constructive_zf]
theorem p11_bhm_ii.{w}
    (h : ∀ (S : Type w) (ap : S → S → Prop) [IsTightApartness ap] (τ : S → S → Prop),
      IsCoQuasiorder ap τ → ∀ a : S, IsSDSubset ap (leftClass τ a)) :
    ConstructiveLogic.LPO :=
  p11_bhm_i.{w} fun S ap _ τ hτ a ↦ senegcom_v_fwd (h S ap τ hτ a)

/-- Real-line specialization on Bishop's constructive reals: if every left class of every
co-quasiorder on `(BishopReal, bishopApart)` is detachable, then `LPO` holds. -/
@[constructive_zf]
theorem p11_bhm_i_bishopReal
    (h : ∀ τ : ConstructiveLogic.BishopReal → ConstructiveLogic.BishopReal → Prop,
      IsCoQuasiorder ConstructiveLogic.bishopApart τ →
        ∀ a : ConstructiveLogic.BishopReal, IsDSubset (leftClass τ a)) :
    ConstructiveLogic.LPO := by
  refine ConstructiveLogic.lpo_of_forall_bishopReal_eq_or_apart fun x ↦ ?_
  have hd : IsDSubset (leftClass ConstructiveLogic.bishopApart 0) :=
    h ConstructiveLogic.bishopApart (isCoQuasiorder_self ConstructiveLogic.bishopApart) 0
  rcases isDSubset_iff.mp hd x with hmem | hnmem
  · exact Or.inr (ConstructiveLogic.bishopApart_symm (mem_leftClass_iff.mp hmem))
  · have hnot : ¬ ConstructiveLogic.bishopApart x 0 := fun hap ↦
      hnmem (mem_leftClass_iff.mpr (ConstructiveLogic.bishopApart_symm hap))
    exact Or.inl (ConstructiveLogic.bishopApart_tight hnot)

/-- Real-line specialization on Bishop's constructive reals: if every left class of every
co-quasiorder on `(BishopReal, bishopApart)` is strongly detachable, then `LPO` holds. -/
@[constructive_zf]
theorem p11_bhm_ii_bishopReal
    (h : ∀ τ : ConstructiveLogic.BishopReal → ConstructiveLogic.BishopReal → Prop,
      IsCoQuasiorder ConstructiveLogic.bishopApart τ →
        ∀ a : ConstructiveLogic.BishopReal,
          IsSDSubset ConstructiveLogic.bishopApart (leftClass τ a)) :
    ConstructiveLogic.LPO :=
  p11_bhm_i_bishopReal fun τ hτ a ↦ senegcom_v_fwd (h τ hτ a)

end CoQuasiorders

/-! ### Intuitionistic logic of constant domains (`CD`) -/

section ConstantDomain

/-- Constructively (without `CD`), every left class `aτ` of a co-quasiorder `τ` is
quasi-detachable. -/
@[constructive_zf]
theorem isQDSubset_leftClass_of_isCoQuasiorder {S : Type u} {ap : S → S → Prop}
    {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) (a : S) :
    IsQDSubset ap (leftClass τ a) := by
  rcases isCoQuasiorder_iff.mp hτ with ⟨hsi, hct⟩
  refine isQDSubset_iff.mpr fun x y hy ↦ ?_
  rcases isCoTransitive_iff.mp hct (mem_leftClass_iff.mp hy) x with hax | hxy
  · exact Or.inl (mem_leftClass_iff.mpr hax)
  · exact Or.inr (isStronglyIrrefl_iff.mp hsi hxy)

/-- Constructively (without `CD`), every right class `τa` of a co-quasiorder `τ` is
quasi-detachable. -/
@[constructive_zf]
theorem isQDSubset_rightClass_of_isCoQuasiorder {S : Type u} {ap : S → S → Prop} [IsApartness ap]
    {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) (a : S) :
    IsQDSubset ap (rightClass τ a) := by
  rcases isCoQuasiorder_iff.mp hτ with ⟨hsi, hct⟩
  refine isQDSubset_iff.mpr fun x y hy ↦ ?_
  rcases isCoTransitive_iff.mp hct (mem_rightClass_iff.mp hy) x with hyx | hxa
  · exact Or.inr (IsApartness.symm (isStronglyIrrefl_iff.mp hsi hyx))
  · exact Or.inl (mem_rightClass_iff.mpr hxa)

/-- Every element `a` is apart from its left class `aτ` for a co-quasiorder `τ`. -/
@[constructive_zf]
theorem apartFromSet_leftClass_of_isCoQuasiorder {S : Type u} {ap : S → S → Prop}
    {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) (a : S) :
    ApartFromSet ap a (leftClass τ a) :=
  apartFromSet_iff.mpr fun _ hy ↦
    isStronglyIrrefl_iff.mp (isCoQuasiorder_iff.mp hτ).1 (mem_leftClass_iff.mp hy)

/-- Every element `a` is apart from its right class `τa` for a co-quasiorder `τ`. -/
@[constructive_zf]
theorem apartFromSet_rightClass_of_isCoQuasiorder {S : Type u} {ap : S → S → Prop}
    [IsApartness ap] {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) (a : S) :
    ApartFromSet ap a (rightClass τ a) :=
  apartFromSet_iff.mpr fun _ hy ↦
    IsApartness.symm
      (isStronglyIrrefl_iff.mp (isCoQuasiorder_iff.mp hτ).1 (mem_rightClass_iff.mp hy))

/-- If `τ a b` holds for a co-quasiorder `τ`, then `aτ ∪ τb = S`. -/
@[constructive_zf]
theorem leftClass_union_rightClass_eq_univ {S : Type u} {ap : S → S → Prop}
    {τ : S → S → Prop} (hτ : IsCoQuasiorder ap τ) {a b : S} (hab : τ a b) :
    leftClass τ a ∪ rightClass τ b = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_leftClass_iff, mem_rightClass_iff, Set.mem_univ, iff_true]
  exact isCoTransitive_iff.mp (isCoQuasiorder_iff.mp hτ).2 hab x

/-- Under the Constant Domain Axiom (`CDA`), strongly detachable and quasi-detachable subsets
coincide. -/
@[constructive_zf]
theorem isSDSubset_iff_isQDSubset_of_cda.{w}
    (hcd : ConstructiveLogic.ConstantDomainAxiom.{w})
    {S : Type w} {ap : S → S → Prop} (Y : Set S) :
    IsSDSubset ap Y ↔ IsQDSubset ap Y := by
  constructor
  · exact senegcom_i_fwd
  · intro hqd
    refine isSDSubset_iff.mpr fun x ↦ ?_
    have hdisj :
        x ∈ Y ∨ ∀ y : {y : S // y ∈ Y}, ap x y.1 :=
      ConstructiveLogic.constantDomainAxiom_iff.mp hcd {y : S // y ∈ Y} (x ∈ Y)
        (fun y ↦ ap x y.1) fun y ↦ isQDSubset_iff.mp hqd x y.1 y.2
    rcases hdisj with hx | hall
    · exact Or.inl hx
    · exact Or.inr (mem_apartCompl_iff.mpr fun y hy ↦ hall ⟨y, hy⟩)

/-- Under the Constant Domain Axiom (`CDA`), every left and right class of a co-quasiorder `τ` is
strongly detachable and apart from its defining element, and `τ a b` implies `aτ ∪ τb = S`. -/
@[constructive_zf]
theorem lem3_2.{w} (hcd : ConstructiveLogic.ConstantDomainAxiom.{w})
    {S : Type w} {ap : S → S → Prop} [IsApartness ap] {τ : S → S → Prop}
    (hτ : IsCoQuasiorder ap τ) :
    (∀ a : S, IsSDSubset ap (leftClass τ a) ∧ ApartFromSet ap a (leftClass τ a)) ∧
    (∀ a : S, IsSDSubset ap (rightClass τ a) ∧ ApartFromSet ap a (rightClass τ a)) ∧
    (∀ a b : S, τ a b → leftClass τ a ∪ rightClass τ b = Set.univ) :=
  ⟨fun a ↦
      ⟨(isSDSubset_iff_isQDSubset_of_cda.{w} hcd (leftClass τ a)).mpr
          (isQDSubset_leftClass_of_isCoQuasiorder hτ a),
        apartFromSet_leftClass_of_isCoQuasiorder hτ a⟩,
    fun a ↦
      ⟨(isSDSubset_iff_isQDSubset_of_cda.{w} hcd (rightClass τ a)).mpr
          (isQDSubset_rightClass_of_isCoQuasiorder hτ a),
        apartFromSet_rightClass_of_isCoQuasiorder hτ a⟩,
    fun _ _ hab ↦ leftClass_union_rightClass_eq_univ hτ hab⟩

/-- The Constant Domain Axiom at any universe `w` constructively implies `LPO`. -/
@[constructive_zf]
theorem lpo_of_constantDomainAxiom.{w} (hcd : ConstructiveLogic.ConstantDomainAxiom.{w}) :
    ConstructiveLogic.LPO :=
  p11_bhm_ii.{w} fun _ _ _ _ hτ a ↦ ((lem3_2.{w} hcd hτ).1 a).1

end ConstantDomain

end Papers.arxiv_2008_11008

end
