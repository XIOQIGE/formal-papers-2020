module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Bouc, "Germs in a poset",
   arXiv:2012.05171 (v1), https://arxiv.org/abs/2012.05171v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Hom.Set
public import Papers.arxiv_2012_05171.GermClosure
import Mathlib.Data.Set.Finite.Basic

/-!
# Hereditary Germs, Lattice Reconstruction, and Automorphism Groups

This module completes Section 2 of Serge Bouc, *"Germs in a poset"* (`arXiv:2012.05171v1`),
formalizing hereditary germ behavior in finite germ extensions, the reconstruction of any finite
lattice $T$ from its non-germ complement $T \setminus \mathrm{Grm}(T)$, the complement
characterization $\underline{U} = G(U) \setminus \mathrm{Grm}(G(U))$, isomorphism invariance of
$G(U)$, and the automorphism group isomorphism $\mathrm{Aut}(G(U)) \simeq \mathrm{Aut}(U)$, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_05171.isGerm_of_isGerm_subtype`,
  `Papers.arxiv_2012_05171.isGerm_of_mem_of_isGermExtension`: every germ of a finite germ
  extension $S$ of $U$ lying in $U$ is a germ of $U$.
- `Papers.arxiv_2012_05171.isGerm_or_exists_isGreatest_of_isGermExtension`,
  `Papers.arxiv_2012_05171.germ_interval_and_dichotomy_in_extension`,
  `Papers.arxiv_2012_05171.isGerm_in_extension_of_isLUB`,
  `Papers.arxiv_2012_05171.germ_of_isGreatest_Iio_in_extension`: interval preservation and the
  dichotomy for a germ of $U$ inside a finite germ extension $S$.
- `Papers.arxiv_2012_05171.germClosureIsoOfComplement`,
  `Papers.arxiv_2012_05171.latticeIsoGermClosureCompl`,
  `Papers.arxiv_2012_05171.latticeIsoGermClosureCompl_of_nonempty`: reconstruction isomorphism
  $T \simeq G(T \setminus \mathrm{Grm}(T))$ for finite bounded and nonempty lattices.
- `Papers.arxiv_2012_05171.germBase_eq_compl_germSet`,
  `Papers.arxiv_2012_05171.germClosureIso_image_germBase`,
  `Papers.arxiv_2012_05171.orderIsoOfGermClosureIso`,
  `Papers.arxiv_2012_05171.germClosureIso_preserves_base_and_iso`,
  `Papers.arxiv_2012_05171.germClosureMap`,
  `Papers.arxiv_2012_05171.germClosureAutMulEquiv`,
  `Papers.arxiv_2012_05171.germClosureAutMulEquiv_apply`,
  `Papers.arxiv_2012_05171.germClosureAutMulEquiv_unique_spec`: complement characterization of
  $\underline{U}$, functoriality, isomorphism invariance, and $\mathrm{Aut}(G(U)) \simeq
  \mathrm{Aut}(U)$.
- `Papers.arxiv_2012_05171.nonVacuity_vPoset`,
  `Papers.arxiv_2012_05171.nonVacuity_boolLattice`: Section 2 non-vacuity checks on the
  three-element V-poset and the four-element Boolean lattice.

## Source correspondence

- `main.tex` (Section 2, `arXiv:2012.05171v1`):
  - : `Papers.arxiv_2012_05171.isGerm_of_isGerm_subtype`,
    `Papers.arxiv_2012_05171.isGerm_of_mem_of_isGermExtension`,
    `Papers.arxiv_2012_05171.isGerm_or_exists_isGreatest_of_isGermExtension`,
    `Papers.arxiv_2012_05171.germ_interval_and_dichotomy_in_extension`,
    `Papers.arxiv_2012_05171.isGerm_in_extension_of_isLUB`,
    `Papers.arxiv_2012_05171.germ_of_isGreatest_Iio_in_extension`
  - : `Papers.arxiv_2012_05171.germClosureIsoOfComplement`,
    `Papers.arxiv_2012_05171.latticeIsoGermClosureCompl`,
    `Papers.arxiv_2012_05171.latticeIsoGermClosureCompl_of_nonempty`,
    `Papers.arxiv_2012_05171.germBase_eq_compl_germSet`,
    `Papers.arxiv_2012_05171.germClosureIso_image_germBase`,
    `Papers.arxiv_2012_05171.orderIsoOfGermClosureIso`,
    `Papers.arxiv_2012_05171.germClosureIso_preserves_base_and_iso`,
    `Papers.arxiv_2012_05171.germClosureMap`,
    `Papers.arxiv_2012_05171.germClosureAutMulEquiv`,
    `Papers.arxiv_2012_05171.germClosureAutMulEquiv_apply`,
    `Papers.arxiv_2012_05171.germClosureAutMulEquiv_unique_spec`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_05171

open Set

section Hereditary

variable {S : Type*} [PartialOrder S] [Finite S]

/-- Every germ of a finite germ extension `S` of `U` that lies in `U` is also a germ of `U`. -/
theorem isGerm_of_isGerm_subtype {U : Set S} (hExt : IsGermExtension U)
    {s : S} (hsU : s ∈ U) (hsGerm : IsGerm s) :
    IsGerm (⟨s, hsU⟩ : U) := by
  set s_hat := cogerm hsGerm
  have hsPair : IsGermPair s s_hat := cogerm_spec hsGerm
  have hs_hatU : s_hat ∈ U := by
    rcases eq_or_lt_of_le hsPair.le with hEq | hlt
    · exact hEq ▸ hsU
    · by_contra hs_hatNotU
      have hs_hatGerm : IsGerm s_hat :=
        (isGermExtension_iff.mp hExt s_hat).resolve_left hs_hatNotU
      exact lt_irrefl s_hat (cogerm_lt_of_lt hsGerm hs_hatGerm hlt)
  let r : U := ⟨s, hsU⟩
  let r_hat : U := ⟨s_hat, hs_hatU⟩
  refine isGerm_iff.mpr ⟨r_hat, isGermPair_iff.mpr
    ⟨hsPair.le, ⟨fun u hu ↦ hu.le, fun u hu ↦ ?_⟩,
      ⟨fun v hv ↦ hv.le, fun v hv ↦ le_cogerm_of_forall_gt_mem hExt hsGerm hv⟩,
      fun w hw ↦ hsPair.le_or_gt_of_le hw, fun w hw ↦ hsPair.lt_or_le_of_le hw,
      fun x hx y hy hxy ↦ hsPair.isChain_Icc hx hy (Subtype.coe_ne_coe.mpr hxy)⟩⟩
  by_contra hsu
  have hEx : (Set.Iio s ∩ {t : S | ¬t ≤ (u : S)}).Nonempty := by
    by_contra! hEmpty
    have hUB : (u : S) ∈ upperBounds (Set.Iio s) := by
      intro t ht
      by_contra htu
      exact Set.not_nonempty_iff_eq_empty.mpr hEmpty ⟨t, ht, htu⟩
    exact hsu (hsPair.isLUB_Iio.2 hUB)
  obtain ⟨t, htMem, htMin⟩ := wellFounded_lt.has_min (Set.Iio s ∩ {t : S | ¬t ≤ (u : S)}) hEx
  have htU : t ∉ U := by
    intro ht
    have hlt : (⟨t, ht⟩ : U) < ⟨s, hsU⟩ := htMem.1
    exact htMem.2 (hu hlt)
  have htGerm : IsGerm t := (isGermExtension_iff.mp hExt t).resolve_left htU
  have htUB : (u : S) ∈ upperBounds (Set.Iio t) := by
    intro t' ht'
    by_contra ht'u
    exact htMin t' ⟨ht'.trans htMem.1, ht'u⟩ ht'
  exact htMem.2 (htGerm.isLUB_Iio.2 htUB)

/-- Explicit-binder form of `isGerm_of_isGerm_subtype`: if `S` is a finite germ extension of `U`
and `s ∈ U` is a germ of `S`, then `s` is a germ of `U`. -/
theorem isGerm_of_mem_of_isGermExtension {U : Set S} (hExt : IsGermExtension U)
    {s : S} (hsU : s ∈ U) (hsGerm : IsGerm s) :
    IsGerm (⟨s, hsU⟩ : U) :=
  isGerm_of_isGerm_subtype hExt hsU hsGerm

/-- Dichotomy for a germ `r` of `U` (with cogerm `r_hat`) inside a finite germ extension `S` of
`U`: `[r, r_hat]_S = [r, r_hat]_U`, and either `r = \mathrm{Sup}_S ]., r[_S` (so `r` is a germ of
`S` with cogerm `r_hat`) or `]., r[_S` has a greatest element `s ∈ S \ U` which is a germ of `S`
with cogerm `r_hat` and `r = \min ]s, .[_S`. -/
theorem isGerm_or_exists_isGreatest_of_isGermExtension
    {U : Set S} (hExt : IsGermExtension U) {r : U} (hrGerm : IsGerm r) :
    (∀ x : S, (r : S) ≤ x → x ≤ (cogerm (P := U) hrGerm : S) → x ∈ U) ∧
      ((IsLUB (Set.Iio (r : S)) (r : S) ∧
          IsGermPair (r : S) (cogerm (P := U) hrGerm : S)) ∨
        (∃ s : S, IsGreatest (Set.Iio (r : S)) s ∧ IsLeast (Set.Ioi s) (r : S) ∧
          s ∉ U ∧ IsGermPair s (cogerm (P := U) hrGerm : S))) := by
  set r_hat := cogerm (P := U) hrGerm
  have hrPair : IsGermPair r r_hat := cogerm_spec hrGerm
  have hIccU : ∀ x : S, (r : S) ≤ x → x ≤ (r_hat : S) → x ∈ U := by
    intro x hrx hxr
    obtain ⟨u, _, rfl⟩ := exists_mem_Icc_coe_eq_of_detects hExt.detects
      (exists_lowerCone_or_strictLowerSet_of_isGermExtension hExt) hrGerm hrx hxr
    exact u.2
  have hGLB : IsGLB (Set.Ioi (r_hat : S)) (r_hat : S) := by
    refine ⟨fun x hx ↦ hx.le, fun t ht ↦ hExt.detects.le_iff.mpr fun u hu ↦ ?_⟩
    rw [SetLike.mem_coe, mem_principalLowerIn_iff] at hu ⊢
    exact hrPair.isGLB_Ioi.2 fun v hv ↦ hu.trans (ht hv)
  have hLeft : ∀ t : S, t ≤ (r_hat : S) → t < (r : S) ∨ (r : S) ≤ t := by
    intro t htr
    by_cases hAll : ∀ u : U, (u : S) ≤ t → u < r
    · refine Or.inl (lt_of_le_of_ne (hExt.detects.le_iff.mpr fun u hu ↦ ?_) fun hEq ↦ ?_)
      · rw [SetLike.mem_coe, mem_principalLowerIn_iff] at hu ⊢
        exact (hAll u hu).le
      · exact lt_irrefl r (hAll r hEq.ge)
    · push Not at hAll
      obtain ⟨u₀, hu₀t, hu₀r⟩ := hAll
      have hu₀r_ge : r ≤ u₀ :=
        (hrPair.lt_or_le_of_le (hu₀t.trans htr)).resolve_left hu₀r
      let M : Set U := {u : U | r ≤ u ∧ u ≤ r_hat ∧ (u : S) ≤ t}
      obtain ⟨u_max, hu_maxMem, hu_maxMax⟩ :=
        wellFounded_gt.has_min M ⟨u₀, hu₀r_ge, hu₀t.trans htr, hu₀t⟩
      have hSub : principalLowerIn U t ≤ principalLowerIn U (u_max : S) := by
        intro v hvt
        rw [SetLike.mem_coe, mem_principalLowerIn_iff] at hvt ⊢
        by_cases hvr : v < r
        · exact hvr.le.trans hu_maxMem.1
        · have hvr_ge : r ≤ v :=
            (hrPair.lt_or_le_of_le (hvt.trans htr)).resolve_left hvr
          exact hrPair.isChain_Icc.le_of_not_gt
            ⟨hu_maxMem.1, hu_maxMem.2.1⟩ ⟨hvr_ge, hvt.trans htr⟩
            fun huv ↦ hu_maxMax v ⟨hvr_ge, hvt.trans htr, hvt⟩ huv
      have htu : t = (u_max : S) := le_antisymm (hExt.detects.le_iff.mpr hSub) hu_maxMem.2.2
      exact Or.inr (htu ▸ hu_maxMem.1)
  have hRight : ∀ t : S, (r : S) ≤ t → t ≤ (r_hat : S) ∨ (r_hat : S) < t := by
    intro t hrt
    rcases exists_lowerCone_or_strictLowerSet_of_isGermExtension hExt t with
      ⟨B, hBU, htCone⟩ | ⟨r', hr'Germ, htStrict⟩
    · have hrMem : r ∈ lowerCone U B := by
        rw [← htCone, mem_principalLowerIn_iff]
        exact hrt
      by_cases hAllGT : ∀ b ∈ B, (r_hat : S) < b
      · have hr_hatMem : r_hat ∈ principalLowerIn U t := by
          rw [htCone, mem_lowerCone_iff]
          intro b hb
          exact (hAllGT b hb).le
        rw [mem_principalLowerIn_iff] at hr_hatMem
        exact lt_or_eq_of_le hr_hatMem |>.elim Or.inr fun hEq ↦ Or.inl hEq.ge
      · push Not at hAllGT
        obtain ⟨b₀, hb₀B, hb₀NotGT⟩ := hAllGT
        have hb₀Le : ⟨b₀, hBU hb₀B⟩ ≤ r_hat :=
          (hrPair.le_or_gt_of_le ((mem_lowerCone_iff.mp hrMem) b₀ hb₀B)).resolve_right hb₀NotGT
        let L : Set U := {u : U | r ≤ u ∧ u ≤ r_hat ∧ (u : S) ∈ B}
        obtain ⟨u_min, hu_minMem, hu_minMin⟩ :=
          wellFounded_lt.has_min L
            ⟨⟨b₀, hBU hb₀B⟩, (mem_lowerCone_iff.mp hrMem) b₀ hb₀B, hb₀Le, hb₀B⟩
        have hSub : principalLowerIn U (u_min : S) ≤ principalLowerIn U t := by
          intro v hv
          rw [SetLike.mem_coe, mem_principalLowerIn_iff] at hv
          rw [SetLike.mem_coe, htCone, mem_lowerCone_iff]
          intro b hb
          have hrb_le : r ≤ ⟨b, hBU hb⟩ := (mem_lowerCone_iff.mp hrMem) b hb
          rcases hrPair.le_or_gt_of_le hrb_le with hbr | hrb
          · exact hv.trans (hrPair.isChain_Icc.le_of_not_gt
              ⟨hrb_le, hbr⟩ ⟨hu_minMem.1, hu_minMem.2.1⟩
              fun hbu ↦ hu_minMin ⟨b, hBU hb⟩ ⟨hrb_le, hbr, hb⟩ hbu)
          · exact hv.trans (hu_minMem.2.1.trans hrb.le)
        have hSub' : principalLowerIn U t ≤ principalLowerIn U (u_min : S) := by
          intro v hv
          rw [SetLike.mem_coe, htCone, mem_lowerCone_iff] at hv
          rw [SetLike.mem_coe, mem_principalLowerIn_iff]
          exact hv (u_min : S) hu_minMem.2.2
        have hEq : t = (u_min : S) := hExt.detects.ext (le_antisymm hSub' hSub)
        exact Or.inl (hEq ▸ hu_minMem.2.1)
    · have hrMem : r ∈ LowerSet.Iio r' := by
        rw [← htStrict, mem_principalLowerIn_iff]
        exact hrt
      have hr_hat_lt : r_hat < r' := cogerm_lt_of_lt hrGerm hr'Germ hrMem
      have hr_hatMem : r_hat ∈ principalLowerIn U t := by
        rw [htStrict]
        exact hr_hat_lt
      rw [mem_principalLowerIn_iff] at hr_hatMem
      exact lt_or_eq_of_le hr_hatMem |>.elim Or.inr fun hEq ↦ Or.inl hEq.ge
  have hChainR : IsChain (· ≤ ·) (Set.Icc (r : S) (r_hat : S)) := by
    intro x hx y hy hxy
    have hxU : x ∈ U := hIccU x hx.1 hx.2
    have hyU : y ∈ U := hIccU y hy.1 hy.2
    exact hrPair.isChain_Icc (x := ⟨x, hxU⟩) (y := ⟨y, hyU⟩) hx hy
      (fun hEq ↦ hxy (congrArg Subtype.val hEq))
  refine ⟨hIccU, ?_⟩
  by_cases hLUB : IsLUB (Set.Iio (r : S)) (r : S)
  · exact Or.inl ⟨hLUB, isGermPair_iff.mpr ⟨hrPair.le, hLUB, hGLB, hRight, hLeft, hChainR⟩⟩
  · refine Or.inr ?_
    have hStrictOfUB : ∀ x : S, x ∈ upperBounds (Set.Iio (r : S)) → ¬(r : S) ≤ x →
        principalLowerIn U x = LowerSet.Iio r := by
      intro x hxUB hrx
      rcases exists_lowerCone_or_strictLowerSet_of_isGermExtension hExt x with
        ⟨B, hBU, hxCone⟩ | ⟨r', _, hxStrict⟩
      · exfalso
        refine hrx ?_
        have hrMem : r ∈ lowerCone U B := by
          rw [mem_lowerCone_iff]
          intro b hb
          refine (hrPair.isLUB_Iio.2 fun u hu ↦ ?_ : r ≤ ⟨b, hBU hb⟩)
          have huMem : u ∈ principalLowerIn U x :=
            mem_principalLowerIn_iff.mpr (hxUB (Subtype.mk_lt_mk.mpr hu))
          rw [hxCone, mem_lowerCone_iff] at huMem
          exact huMem b hb
        rw [← hxCone, mem_principalLowerIn_iff] at hrMem
        exact hrMem
      · have hr'UB : r' ∈ upperBounds (Set.Iio r) := by
          intro u hu
          have huMem : u ∈ principalLowerIn U x :=
            mem_principalLowerIn_iff.mpr (hxUB (Subtype.mk_lt_mk.mpr hu))
          rw [hxStrict] at huMem
          exact huMem.le
        have hrr' : r ≤ r' := hrPair.isLUB_Iio.2 hr'UB
        have hEq : r' = r := by
          refine le_antisymm ?_ hrr'
          by_contra hNotLe
          have hlt : r < r' := lt_of_le_of_ne hrr' fun heq ↦ hNotLe heq.ge
          have hrMem : r ∈ principalLowerIn U x := by
            rw [hxStrict]
            exact hlt
          exact hrx (mem_principalLowerIn_iff.mp hrMem)
        rw [hxStrict, hEq]
    have hEx : ∃ s : S, s ∈ upperBounds (Set.Iio (r : S)) ∧ ¬(r : S) ≤ s := by
      by_contra! hAll
      exact hLUB ⟨fun x hx ↦ hx.le, hAll⟩
    obtain ⟨s, hsUB, hrs⟩ := hEx
    have hsStrict : principalLowerIn U s = LowerSet.Iio r := hStrictOfUB s hsUB hrs
    have hsr : s < (r : S) := by
      have hSub : principalLowerIn U s ≤ principalLowerIn U (r : S) := by
        rw [hsStrict]
        intro u hu
        rw [SetLike.mem_coe, LowerSet.mem_Iio_iff] at hu
        rw [SetLike.mem_coe, mem_principalLowerIn_iff]
        exact hu.le
      exact lt_of_le_of_ne (hExt.detects.le_iff.mpr hSub) fun hEq ↦ hrs hEq.ge
    have hsU : s ∉ U := by
      intro hsMem
      have hsUB_U : (⟨s, hsMem⟩ : U) ∈ upperBounds (Set.Iio r) :=
        fun u hu ↦ hsUB (Subtype.mk_lt_mk.mpr hu)
      exact hrs (hrPair.isLUB_Iio.2 hsUB_U)
    have hsLeastIoi : IsLeast (Set.Ioi s) (r : S) := by
      refine ⟨hsr, fun t ht ↦ ?_⟩
      by_contra hrt
      have htUB : t ∈ upperBounds (Set.Iio (r : S)) :=
        fun x hx ↦ (hsUB hx).trans ht.le
      have htStrict : principalLowerIn U t = LowerSet.Iio r := hStrictOfUB t htUB hrt
      have hSub : principalLowerIn U t ≤ principalLowerIn U s := by
        rw [htStrict, hsStrict]
      exact not_lt_of_ge (hExt.detects.le_iff.mpr hSub) ht
    have hsLUB : IsLUB (Set.Iio s) s := by
      refine ⟨fun x hx ↦ hx.le, fun t ht ↦ hExt.detects.le_iff.mpr fun u hu ↦ ?_⟩
      rw [SetLike.mem_coe, mem_principalLowerIn_iff] at hu ⊢
      exact ht (lt_of_le_of_ne hu fun hEq ↦ hsU (hEq ▸ u.2))
    have hsRight : ∀ t : S, s ≤ t → t ≤ (r_hat : S) ∨ (r_hat : S) < t := by
      intro t hst
      rcases eq_or_lt_of_le hst with rfl | hst_lt
      · exact Or.inl (hsr.le.trans hrPair.le)
      · exact hRight t (hsLeastIoi.2 hst_lt)
    have hsLeft : ∀ t : S, t ≤ (r_hat : S) → t < s ∨ s ≤ t := by
      intro t htr
      rcases hLeft t htr with htr_lt | hrt
      · exact (lt_or_eq_of_le (hsUB htr_lt)).elim Or.inl fun hEq ↦ Or.inr hEq.ge
      · exact Or.inr (hsr.le.trans hrt)
    have hsChain : IsChain (· ≤ ·) (Set.Icc s (r_hat : S)) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hx.1 with rfl | hsx
      · exact Or.inl hy.1
      · rcases eq_or_lt_of_le hy.1 with rfl | hsy
        · exact Or.inr hx.1
        · exact hChainR ⟨hsLeastIoi.2 hsx, hx.2⟩ ⟨hsLeastIoi.2 hsy, hy.2⟩ hxy
    have hsPair : IsGermPair s (r_hat : S) :=
      isGermPair_iff.mpr ⟨hsr.le.trans hrPair.le, hsLUB, hGLB, hsRight, hsLeft, hsChain⟩
    exact ⟨s, ⟨hsr, hsUB⟩, hsLeastIoi, hsU, hsPair⟩

/-- Behavior of a germ `r` of `U` (with cogerm `r_hat` in `U`) inside a finite germ extension `S`
of `U`: `[r, r_hat]_S = [r, r_hat]_U`, and either (a) `r = \mathrm{Sup}_S ]., r[_S` and `r` is a
germ of `S` with cogerm `r_hat` in `S`, or (b) `]., r[_S` has a greatest element `s ∈ S \ U`, `r`
is the least element of `]s, .[_S`, `s` is a germ of `S` with cogerm `r_hat` in `S`, and `r` is not
a germ of `S`. -/
theorem germ_interval_and_dichotomy_in_extension {U : Set S} (hExt : IsGermExtension U)
    {r : U} (hrGerm : IsGerm r) :
    Set.Icc (r : S) (cogerm (P := U) hrGerm : S) =
        Subtype.val '' Set.Icc r (cogerm (P := U) hrGerm) ∧
      ((IsLUB (Set.Iio (r : S)) (r : S) ∧
          ∃ hrS : IsGerm (r : S),
            cogerm hrS = (cogerm (P := U) hrGerm : S)) ∨
        (∃ s : S, IsGreatest (Set.Iio (r : S)) s ∧ IsLeast (Set.Ioi s) (r : S) ∧
          s ∉ U ∧
          (∃ hsS : IsGerm s,
            cogerm hsS = (cogerm (P := U) hrGerm : S)) ∧
          ¬ IsGerm (r : S))) := by
  obtain ⟨hIcc, hDich⟩ := isGerm_or_exists_isGreatest_of_isGermExtension hExt hrGerm
  refine ⟨?_, ?_⟩
  · ext x
    refine ⟨fun hx ↦ ⟨⟨x, hIcc x hx.1 hx.2⟩, hx, rfl⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    exact hu
  · rcases hDich with ⟨hLUB, hPair⟩ | ⟨s, hsGreatest, hsLeast, hsU, hPair⟩
    · have hrS : IsGerm (r : S) := isGerm_iff.mpr ⟨_, hPair⟩
      exact Or.inl ⟨hLUB, hrS, (cogerm_unique hrS hPair).symm⟩
    · have hsS : IsGerm s := isGerm_iff.mpr ⟨_, hPair⟩
      refine Or.inr ⟨s, hsGreatest, hsLeast, hsU,
        ⟨hsS, (cogerm_unique hsS hPair).symm⟩, fun hrS ↦ ?_⟩
      exact not_le_of_gt hsGreatest.1 (hrS.isLUB_Iio.2 hsGreatest.2)

/-- First case of the germ extension dichotomy: if `r` is a germ of `U` with cogerm `r_hat` in `U`
and `r = \mathrm{Sup}_S ]., r[_S` in a finite germ extension `S` of `U`, then `r` is a germ of `S`
with cogerm `r_hat`. -/
theorem isGerm_in_extension_of_isLUB {U : Set S} (hExt : IsGermExtension U)
    {r : U} (hrGerm : IsGerm r) (hLUB : IsLUB (Set.Iio (r : S)) (r : S)) :
    ∃ hrS : IsGerm (r : S), cogerm hrS = (cogerm (P := U) hrGerm : S) := by
  rcases (germ_interval_and_dichotomy_in_extension hExt hrGerm).2 with
    ⟨_, hRes⟩ | ⟨s, hsGreatest, _⟩
  · exact hRes
  · exact absurd (hLUB.2 hsGreatest.2) (not_le_of_gt hsGreatest.1)

/-- Second case of the germ extension dichotomy: if `r` is a germ of `U` with cogerm `r_hat` in
`U` and `]., r[_S` has greatest element `s` in a finite germ extension `S` of `U`, then `r` is the
least element of `]s, .[_S`, `s ∈ S \ U` is a germ of `S` with cogerm `r_hat`, and `r` is not a
germ of `S`. -/
theorem germ_of_isGreatest_Iio_in_extension {U : Set S} (hExt : IsGermExtension U)
    {r : U} (hrGerm : IsGerm r) {s : S} (hsGreatest : IsGreatest (Set.Iio (r : S)) s) :
    IsLeast (Set.Ioi s) (r : S) ∧ s ∉ U ∧
      (∃ hsS : IsGerm s, cogerm hsS = (cogerm (P := U) hrGerm : S)) ∧
      ¬ IsGerm (r : S) := by
  rcases (germ_interval_and_dichotomy_in_extension hExt hrGerm).2 with
    ⟨hLUB, _⟩ | ⟨s', hs'Greatest, hRest⟩
  · exact absurd (hLUB.2 hsGreatest.2) (not_le_of_gt hsGreatest.1)
  · obtain rfl : s' = s := hs'Greatest.unique hsGreatest
    exact hRest

end Hereditary

section Reconstruction

/-- Reconstruction of a finite bounded lattice `T` from its non-germ elements
`U = T \ \mathrm{Grm}(T)`: `T ≃o G(T \ \mathrm{Grm}(T))`. -/
noncomputable def germClosureIsoOfComplement (T : Type*) [Lattice T] [BoundedOrder T] [Finite T] :
    T ≃o GermClosure ↥(germSet T)ᶜ := by
  let U : Set T := (germSet T)ᶜ
  have hExt : IsGermExtension U := by
    rw [isGermExtension_iff]
    intro s
    by_cases hs : s ∈ germSet T
    · exact Or.inr (mem_germSet_iff.mp hs)
    · exact Or.inl hs
  let f : U ↪o T := OrderEmbedding.subtype (· ∈ U)
  have hExtRange : IsGermExtension (Set.range f) := by
    simpa [f, Subtype.range_coe] using hExt
  refine OrderIso.ofSurjective (germExtensionMap f hExtRange) fun x ↦ ?_
  have hx := x.2
  rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff] at hx
  rcases hx with ⟨B, hB⟩ | ⟨r, hrGerm, hrEq⟩
  · let m : T := ((Subtype.val : U → T) '' B).toFinite.toFinset.inf id
    refine ⟨m, Subtype.ext (LowerSet.ext (Set.ext fun u ↦ ?_))⟩
    rw [coe_germExtensionMap_apply, hB]
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_lowerConeIn_iff, m, Finset.le_inf_iff,
      Set.Finite.mem_toFinset, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    rfl
  · have hrNotGerm : ¬IsGerm (r : T) := fun h ↦ r.2 (mem_germSet_iff.mpr h)
    obtain ⟨_, hDich⟩ := isGerm_or_exists_isGreatest_of_isGermExtension hExt hrGerm
    rcases hDich with ⟨_, hPair⟩ | ⟨s, hsGreatest, _, _, _⟩
    · exact absurd (isGerm_iff.mpr ⟨_, hPair⟩) hrNotGerm
    · refine ⟨s, Subtype.ext (LowerSet.ext (Set.ext fun u ↦ ?_))⟩
      rw [coe_germExtensionMap_apply, hrEq]
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LowerSet.mem_Iio_iff]
      refine ⟨fun hus ↦ Subtype.mk_lt_mk.mpr (hus.trans_lt hsGreatest.1), fun hur ↦ ?_⟩
      exact hsGreatest.2 (Subtype.mk_lt_mk.mp hur)

/-- Alias for `germClosureIsoOfComplement` matching Section 2 nomenclature. -/
noncomputable def latticeIsoGermClosureCompl (T : Type*) [Lattice T] [BoundedOrder T] [Finite T] :
    T ≃o GermClosure ↥(germSet T)ᶜ :=
  germClosureIsoOfComplement T

/-- Reconstruction of any nonempty finite lattice `T` from `T \ \mathrm{Grm}(T)` without an
explicit `BoundedOrder` binder. -/
noncomputable def latticeIsoGermClosureCompl_of_nonempty (T : Type*) [Lattice T] [Finite T]
    [Nonempty T] :
    T ≃o GermClosure ↥(germSet T)ᶜ := by
  have hTopEx : ∃ topVal : T, ∀ x : T, x ≤ topVal := by
    obtain ⟨topVal, _, hTopMax⟩ := wellFounded_gt.has_min (Set.univ : Set T) Set.univ_nonempty
    refine ⟨topVal, fun x ↦ ?_⟩
    have hlt : ¬ topVal < topVal ⊔ x := fun h ↦ hTopMax (topVal ⊔ x) trivial h
    exact (eq_of_le_of_not_lt le_sup_left hlt) ▸ le_sup_right
  have hBotEx : ∃ botVal : T, ∀ x : T, botVal ≤ x := by
    obtain ⟨botVal, _, hBotMin⟩ := wellFounded_lt.has_min (Set.univ : Set T) Set.univ_nonempty
    refine ⟨botVal, fun x ↦ ?_⟩
    have hlt : ¬ botVal ⊓ x < botVal := fun h ↦ hBotMin (botVal ⊓ x) trivial h
    exact (eq_of_le_of_not_lt inf_le_left hlt) ▸ inf_le_right
  let _ : BoundedOrder T :=
    { top := Classical.choose hTopEx
      le_top := Classical.choose_spec hTopEx
      bot := Classical.choose hBotEx
      bot_le := Classical.choose_spec hBotEx }
  exact germClosureIsoOfComplement T

/-- In the germ closure `G(U)` of a finite poset `U`, the canonical image `\underline{U}` is
precisely `G(U) \ \mathrm{Grm}(G(U))`. -/
theorem germBase_eq_compl_germSet (U : Type*) [PartialOrder U] [Finite U] :
    germBase U = (germSet (GermClosure U))ᶜ := by
  ext s
  refine ⟨fun hsBase hsGermMem ↦ ?_, fun hsNotGermMem ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := mem_germBase_iff.mp hsBase
    have hsGerm : IsGerm (germEmbed U u) := mem_germSet_iff.mp hsGermMem
    have huMem : germEmbed U u ∈ germBase U := mem_germBase_iff.mpr ⟨u, rfl⟩
    have huGerm : IsGerm (germEmbedIso U u) := by
      have h1 := isGerm_of_isGerm_subtype (isGermExtension_germBase U) huMem hsGerm
      have hEq : (⟨germEmbed U u, huMem⟩ : germBase U) = germEmbedIso U u :=
        Subtype.ext (coe_germEmbedIso_apply u).symm
      rwa [hEq] at h1
    have huGermU : IsGerm u := (isGerm_orderIso_iff (germEmbedIso U)).mp huGerm
    let t : GermClosure U := ⟨LowerSet.Iio u, Iio_mem_germClosureSet huGermU⟩
    have hts : t < germEmbed U u := by
      refine lt_of_le_of_ne (fun v hv ↦ ?_) fun hEq ↦ ?_
      · rw [SetLike.mem_coe, LowerSet.mem_Iio_iff] at hv
        rw [SetLike.mem_coe, coe_germEmbed, LowerSet.mem_Iic_iff]
        exact hv.le
      · have huMemIic : u ∈ (germEmbed U u).1 := by
          rw [coe_germEmbed, LowerSet.mem_Iic_iff]
        have huMemT : u ∈ t.1 := by
          have hVal := congrArg Subtype.val hEq
          rwa [hVal]
        exact lt_irrefl u (LowerSet.mem_Iio_iff.mp huMemT)
    have htUB : t ∈ upperBounds (Set.Iio (germEmbed U u)) := by
      intro x hx v hv
      have hxu : x ≤ germEmbed U u := hx.le
      have hvMemU : v ∈ (germEmbed U u).1 := hxu hv
      rw [coe_germEmbed, LowerSet.mem_Iic_iff] at hvMemU
      rw [SetLike.mem_coe, LowerSet.mem_Iio_iff]
      refine lt_of_le_of_ne hvMemU fun hEq ↦ ?_
      subst hEq
      have hSub : germEmbed U v ≤ x := germEmbed_le_iff.mpr (SetLike.mem_coe.mp hv)
      exact not_le_of_gt hx hSub
    exact not_le_of_gt hts (hsGerm.isLUB_Iio.2 htUB)
  · have hsNotGerm : ¬ IsGerm s := fun h ↦ hsNotGermMem (mem_germSet_iff.mpr h)
    exact (isGermExtension_iff.mp (isGermExtension_germBase U) s).resolve_right hsNotGerm

/-- Any order isomorphism `φ : G(U) ≃o G(V)` between germ closures of finite posets maps
`\underline{U}` onto `\underline{V}`. -/
theorem germClosureIso_image_germBase {U V : Type*} [PartialOrder U] [Finite U]
    [PartialOrder V] [Finite V] (φ : GermClosure U ≃o GermClosure V) :
    φ '' germBase U = germBase V := by
  rw [germBase_eq_compl_germSet U, germBase_eq_compl_germSet V,
    ← germSet_image_orderIso φ]
  exact φ.toEquiv.image_compl (germSet (GermClosure U))

/-- Any order isomorphism `φ : G(U) ≃o G(V)` between germ closures of finite posets restricts to
an order isomorphism `U ≃o V`. -/
noncomputable def orderIsoOfGermClosureIso {U V : Type*} [PartialOrder U] [Finite U]
    [PartialOrder V] [Finite V] (φ : GermClosure U ≃o GermClosure V) :
    U ≃o V where
  toFun u := (germEmbedIso V).symm ⟨φ (germEmbed U u),
    germClosureIso_image_germBase φ ▸ Set.mem_image_of_mem φ (mem_germBase_iff.mpr ⟨u, rfl⟩)⟩
  invFun v := (germEmbedIso U).symm ⟨φ.symm (germEmbed V v), by
    have hvMem : germEmbed V v ∈ φ '' germBase U :=
      (germClosureIso_image_germBase φ).symm ▸ mem_germBase_iff.mpr ⟨v, rfl⟩
    rcases hvMem with ⟨u, hu, huEq⟩
    rw [← huEq, φ.symm_apply_apply]
    exact hu⟩
  left_inv u := (germEmbed U).injective <|
    (germEmbed_symm_apply _).trans <|
      (congrArg φ.symm (germEmbed_symm_apply _)).trans (φ.symm_apply_apply _)
  right_inv v := (germEmbed V).injective <|
    (germEmbed_symm_apply _).trans <|
      (congrArg φ (germEmbed_symm_apply _)).trans (φ.apply_symm_apply _)
  map_rel_iff' {u u'} := by
    rw [← (germEmbed V).le_iff_le]
    have h1 := germEmbed_symm_apply (U := V) ⟨φ (germEmbed U u),
      germClosureIso_image_germBase φ ▸ Set.mem_image_of_mem φ (mem_germBase_iff.mpr ⟨u, rfl⟩)⟩
    have h2 := germEmbed_symm_apply (U := V) ⟨φ (germEmbed U u'),
      germClosureIso_image_germBase φ ▸ Set.mem_image_of_mem φ (mem_germBase_iff.mpr ⟨u', rfl⟩)⟩
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    rw [h1, h2, φ.le_iff_le, (germEmbed U).le_iff_le]

@[simp]
lemma germEmbed_orderIsoOfGermClosureIso {U V : Type*} [PartialOrder U] [Finite U]
    [PartialOrder V] [Finite V] (φ : GermClosure U ≃o GermClosure V) (u : U) :
    germEmbed V (orderIsoOfGermClosureIso φ u) = φ (germEmbed U u) := by
  dsimp only [orderIsoOfGermClosureIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
  exact germEmbed_symm_apply _

/-- Isomorphism invariance of `G(U)`: any order isomorphism `φ : G(U) ≃o G(V)` between germ closures
of finite posets maps `\underline{U}` onto `\underline{V}`, and hence `U` and `V` are
order-isomorphic. -/
theorem germClosureIso_preserves_base_and_iso {U V : Type*} [PartialOrder U] [Finite U]
    [PartialOrder V] [Finite V] (φ : GermClosure U ≃o GermClosure V) :
    φ '' germBase U = germBase V ∧ Nonempty (U ≃o V) :=
  ⟨germClosureIso_image_germBase φ, ⟨orderIsoOfGermClosureIso φ⟩⟩

/-- Functorial action of `G(-)` on order isomorphisms `α : U ≃o V`. -/
def germClosureMap {U V : Type*} [PartialOrder U] [PartialOrder V] (α : U ≃o V) :
    GermClosure U ≃o GermClosure V where
  toFun s := ⟨LowerSet.map α s.1, by
    have hs := s.2
    rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff] at hs ⊢
    rcases hs with ⟨B, hB⟩ | ⟨r, hr, hrEq⟩
    · refine Or.inl ⟨α '' B, SetLike.ext fun v ↦ ?_⟩
      rw [LowerSet.mem_map, hB]
      simp only [mem_lowerConeIn_iff, Set.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, α.symm_apply_le]
    · refine Or.inr ⟨α r, (isGerm_orderIso_iff α).mpr hr, ?_⟩
      rw [hrEq, LowerSet.map_Iio]⟩
  invFun t := ⟨LowerSet.map α.symm t.1, by
    have ht := t.2
    rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff] at ht ⊢
    rcases ht with ⟨B, hB⟩ | ⟨r, hr, hrEq⟩
    · refine Or.inl ⟨α.symm '' B, SetLike.ext fun u ↦ ?_⟩
      rw [LowerSet.mem_map, hB]
      simp only [mem_lowerConeIn_iff, Set.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, α.symm.symm_apply_le]
    · refine Or.inr ⟨α.symm r, (isGerm_orderIso_iff α.symm).mpr hr, ?_⟩
      rw [hrEq, LowerSet.map_Iio]⟩
  left_inv s := Subtype.ext (SetLike.ext fun _ ↦ by simp)
  right_inv t := Subtype.ext (SetLike.ext fun _ ↦ by simp)
  map_rel_iff' := (LowerSet.map α).le_iff_le

@[simp]
lemma coe_germClosureMap_apply {U V : Type*} [PartialOrder U] [PartialOrder V]
    (α : U ≃o V) (s : GermClosure U) :
    ((germClosureMap α s).1 : Set V) = α '' (s.1 : Set U) := by rfl

@[simp]
lemma germClosureMap_germEmbed {U V : Type*} [PartialOrder U] [PartialOrder V]
    (α : U ≃o V) (u : U) :
    germClosureMap α (germEmbed U u) = germEmbed V (α u) := by
  refine Subtype.ext (SetLike.ext fun v ↦ ?_)
  change v ∈ LowerSet.map α (germEmbed U u).1 ↔ v ∈ (germEmbed V (α u)).1
  rw [coe_germEmbed, coe_germEmbed, LowerSet.map_Iic]

/-- For any finite poset `U`, restriction to `\underline{U}` induces a group isomorphism
`\mathrm{Aut}(G(U)) ≃* \mathrm{Aut}(U)`. -/
noncomputable def germClosureAutMulEquiv (U : Type*) [PartialOrder U] [Finite U] :
    (GermClosure U ≃o GermClosure U) ≃* (U ≃o U) := by
  let res : (GermClosure U ≃o GermClosure U) →* (U ≃o U) :=
    { toFun := orderIsoOfGermClosureIso
      map_one' := by
        ext u
        apply (germEmbed U).injective
        simp
      map_mul' := fun φ ψ ↦ by
        ext u
        apply (germEmbed U).injective
        simp [RelIso.mul_apply] }
  refine MulEquiv.ofBijective res ⟨fun φ ψ hEq ↦ ?_, fun α ↦ ⟨germClosureMap α, ?_⟩⟩
  · have hBase : ∀ u : U, φ (germEmbed U u) = ψ (germEmbed U u) := fun u ↦ by
      rw [← germEmbed_orderIsoOfGermClosureIso φ u, ← germEmbed_orderIsoOfGermClosureIso ψ u]
      exact congrArg (fun α : U ≃o U ↦ germEmbed U (α u)) hEq
    have hComp : (φ.trans ψ.symm).toOrderEmbedding = RelEmbedding.refl (· ≤ ·) := by
      have hBaseRange : IsGermExtension (Set.range (germEmbed U)) := by
        rw [← germBase_def]
        exact isGermExtension_germBase U
      have h1 := germExtensionMap_unique (germEmbed U) hBaseRange
        (φ.trans ψ.symm).toOrderEmbedding fun u ↦ by
          change ψ.symm (φ (germEmbed U u)) = germEmbed U u
          rw [hBase u, ψ.symm_apply_apply]
      have h2 := germExtensionMap_unique (germEmbed U) hBaseRange
        (RelEmbedding.refl (· ≤ ·)) fun _ ↦ rfl
      exact h1.trans h2.symm
    exact DFunLike.ext φ ψ fun x ↦ ψ.symm_apply_eq.mp (DFunLike.congr_fun hComp x)
  · ext u
    apply (germEmbed U).injective
    simp [res]

/-- Action of `germClosureAutMulEquiv`: for `φ : \mathrm{Aut}(G(U))` and `u : U`,
`\underline{(germClosureAutMulEquiv U φ) u} = φ \underline{u}`. -/
@[simp]
theorem germClosureAutMulEquiv_apply {U : Type*} [PartialOrder U] [Finite U]
    (φ : GermClosure U ≃o GermClosure U) (u : U) :
    germEmbed U ((germClosureAutMulEquiv U φ) u) = φ (germEmbed U u) := by
  change germEmbed U (orderIsoOfGermClosureIso φ u) = φ (germEmbed U u)
  exact germEmbed_orderIsoOfGermClosureIso φ u

/-- Uniqueness characterization of `germClosureAutMulEquiv`: for any automorphism
`φ : \mathrm{Aut}(G(U))`, `germClosureAutMulEquiv U φ` is the unique automorphism `α` of `U`
satisfying `\underline{α u} = φ \underline{u}` for all `u : U`. -/
theorem germClosureAutMulEquiv_unique_spec {U : Type*} [PartialOrder U] [Finite U]
    (φ : GermClosure U ≃o GermClosure U) (α : U ≃o U) :
    (∀ u : U, germEmbed U (α u) = φ (germEmbed U u)) ↔
      α = germClosureAutMulEquiv U φ := by
  refine ⟨fun hα ↦ ?_, fun hEq u ↦ ?_⟩
  · ext u
    apply (germEmbed U).injective
    rw [hα u, germClosureAutMulEquiv_apply]
  · subst hEq
    exact germClosureAutMulEquiv_apply φ u

end Reconstruction

section NonVacuity

/-- Non-vacuity check on the three-element V-poset `U = {x : Fin 2 × Fin 2 // x ≠ (0, 0)}`
(`(1, 0) < (1, 1) > (0, 1)`): `(1, 1)` is a self-cogerm germ of `U`, `(1, 0)` and `(0, 1)` are
not germs, `G(U)` is a germ extension of `\underline{U}`, and the strict lower set
`]., (1, 1)[_U` lies in `\widehat{G}(U) \ (\Lambda(U) \cup \underline{U})`. -/
theorem nonVacuity_vPoset :
    let U := {x : Fin 2 × Fin 2 // x ≠ (0, 0)}
    let a : U := ⟨(1, 0), by decide⟩
    let b : U := ⟨(0, 1), by decide⟩
    let c : U := ⟨(1, 1), by decide⟩
    (∃ hc : IsGerm c, cogerm hc = c) ∧
      ¬ IsGerm a ∧ ¬ IsGerm b ∧
      IsGermExtension (germBase U) ∧
      ∃ s : GermClosure U,
        s.1 ∈ germHatSet U ∧ s.1 ∉ germLambdaSet U ∧ s ∉ germBase U := by
  intro U a b c
  have hLUB : IsLUB (Set.Iio c) c := by
    refine ⟨fun _ hx ↦ hx.le, fun u hu ↦ ?_⟩
    have ha : a ≤ u := hu (show a < c from
      lt_iff_le_not_ge.mpr (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) ∧ ¬ (1, 1) ≤ (1, 0)))
    have hb : b ≤ u := hu (show b < c from
      lt_iff_le_not_ge.mpr (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) ∧ ¬ (1, 1) ≤ (0, 1)))
    exact show ((1, 0) : Fin 2 × Fin 2) ⊔ (0, 1) ≤ u.1 from sup_le ha hb
  have hGLB : IsGLB (Set.Ioi c) c :=
    ⟨fun _ hx ↦ hx.le, fun u _ ↦ show u.1 ≤ (1, 1) from le_top⟩
  obtain ⟨hc, hcSelf⟩ := isGerm_and_cogerm_self hLUB hGLB
  have haNotGerm : ¬ IsGerm a := by
    intro ha
    have hub : b ∈ upperBounds (Set.Iio a) := by
      rintro ⟨x, hx0⟩ hx
      rw [Set.mem_Iio, Subtype.mk_lt_mk, lt_iff_le_not_ge] at hx
      change x ≤ (0, 1)
      revert x hx0 hx
      decide
    have hle : ((1, 0) : Fin 2 × Fin 2) ≤ (0, 1) := ha.isLUB_Iio.2 hub
    revert hle
    decide
  have hbNotGerm : ¬ IsGerm b := by
    intro hb
    have hub : a ∈ upperBounds (Set.Iio b) := by
      rintro ⟨x, hx0⟩ hx
      rw [Set.mem_Iio, Subtype.mk_lt_mk, lt_iff_le_not_ge] at hx
      change x ≤ (1, 0)
      revert x hx0 hx
      decide
    have hle : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 0) := hb.isLUB_Iio.2 hub
    revert hle
    decide
  let s : GermClosure U := ⟨LowerSet.Iio c, Iio_mem_germClosureSet hc⟩
  have hsHat : s.1 ∈ germHatSet U := mem_germHatSet_iff.mpr ⟨c, hc, rfl⟩
  have hsNotLambda : s.1 ∉ germLambdaSet U :=
    Set.disjoint_right.mp (disjoint_germLambdaSet_germHatSet U) hsHat
  have hsNotBase : s ∉ germBase U := by
    intro hsMem
    obtain ⟨u, hu⟩ := mem_germBase_iff.mp hsMem
    have huLambda : (germEmbed U u).1 ∈ germLambdaSet U := by
      rw [coe_germEmbed, mem_germLambdaSet_iff]
      exact ⟨{u}, (lowerConeIn_singleton u).symm⟩
    exact hsNotLambda (hu ▸ huLambda)
  exact ⟨⟨hc, hcSelf hc⟩, haNotGerm, hbNotGerm,
    isGermExtension_germBase U, s, hsHat, hsNotLambda, hsNotBase⟩

/-- Non-vacuity check on the four-element Boolean lattice `T = Fin 2 × Fin 2`: `(0, 0)` and
`(1, 1)` are germs while `(1, 0)` and `(0, 1)` are not, and `T` is order-isomorphic to
`G(T \ \mathrm{Grm}(T))`. -/
theorem nonVacuity_boolLattice :
    IsGerm ((0, 0) : Fin 2 × Fin 2) ∧
      IsGerm ((1, 1) : Fin 2 × Fin 2) ∧
      ¬ IsGerm ((1, 0) : Fin 2 × Fin 2) ∧
      ¬ IsGerm ((0, 1) : Fin 2 × Fin 2) ∧
      Nonempty ((Fin 2 × Fin 2) ≃o GermClosure ↥(germSet (Fin 2 × Fin 2))ᶜ) := by
  have h00 : IsGerm ((0, 0) : Fin 2 × Fin 2) := by
    refine isGerm_of_isLUB_isGLB ⟨fun _ hx ↦ hx.le, fun _ _ ↦ bot_le⟩
      ⟨fun _ hx ↦ hx.le, fun u hu ↦ ?_⟩
    have h10 : ((1, 0) : Fin 2 × Fin 2) ∈ Set.Ioi (0, 0) :=
      lt_iff_le_not_ge.mpr (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) ∧ ¬ (1, 0) ≤ (0, 0))
    have h01 : ((0, 1) : Fin 2 × Fin 2) ∈ Set.Ioi (0, 0) :=
      lt_iff_le_not_ge.mpr (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) ∧ ¬ (0, 1) ≤ (0, 0))
    exact le_inf (hu h10) (hu h01)
  have h11 : IsGerm ((1, 1) : Fin 2 × Fin 2) := by
    refine isGerm_of_isLUB_isGLB ⟨fun _ hx ↦ hx.le, fun u hu ↦ ?_⟩
      ⟨fun _ hx ↦ hx.le, fun _ _ ↦ le_top⟩
    have h10 : ((1, 0) : Fin 2 × Fin 2) ∈ Set.Iio (1, 1) :=
      lt_iff_le_not_ge.mpr (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) ∧ ¬ (1, 1) ≤ (1, 0))
    have h01 : ((0, 1) : Fin 2 × Fin 2) ∈ Set.Iio (1, 1) :=
      lt_iff_le_not_ge.mpr (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) ∧ ¬ (1, 1) ≤ (0, 1))
    exact sup_le (hu h10) (hu h01)
  have h10 : ¬ IsGerm ((1, 0) : Fin 2 × Fin 2) := by
    intro h
    have hub : ((0, 0) : Fin 2 × Fin 2) ∈ upperBounds (Set.Iio (1, 0)) := by
      intro x hx
      rw [Set.mem_Iio, lt_iff_le_not_ge] at hx
      revert hx x
      decide
    have hle : ((1, 0) : Fin 2 × Fin 2) ≤ (0, 0) := h.isLUB_Iio.2 hub
    revert hle
    decide
  have h01 : ¬ IsGerm ((0, 1) : Fin 2 × Fin 2) := by
    intro h
    have hub : ((0, 0) : Fin 2 × Fin 2) ∈ upperBounds (Set.Iio (0, 1)) := by
      intro x hx
      rw [Set.mem_Iio, lt_iff_le_not_ge] at hx
      revert hx x
      decide
    have hle : ((0, 1) : Fin 2 × Fin 2) ≤ (0, 0) := h.isLUB_Iio.2 hub
    revert hle
    decide
  exact ⟨h00, h11, h10, h01, ⟨latticeIsoGermClosureCompl (Fin 2 × Fin 2)⟩⟩

end NonVacuity

end Papers.arxiv_2012_05171
