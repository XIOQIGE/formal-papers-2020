module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Bouc, "Germs in a poset",
   arXiv:2012.05171 (v1), https://arxiv.org/abs/2012.05171v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2012_05171.Basic

/-!
# Lower-Set Dichotomy and Converse Characterization of Germ Extensions

This module formalizes the characterization of finite germ extensions in Section 2 of Serge Bouc,
*"Germs in a poset"* (`arXiv:2012.05171v1`), under standard Lean axioms. It proves the exclusive
lower-set dichotomy for finite germ extensions, its converse characterization via detection and
the lower-set dichotomy, and the hereditary property on intermediate full subposets.

## Main declarations

- `Papers.arxiv_2012_05171.lowerConeIn`,
  `Papers.arxiv_2012_05171.not_lowerConeIn_eq_strictLowerSet`,
  `Papers.arxiv_2012_05171.not_lowerCone_eq_strictLowerSet`: lower cones $U_{\le B}$ in
  `LowerSet U` and disjointness from strict principal lower sets $]\,.\,, r[_U$ of germs.
- `Papers.arxiv_2012_05171.lowerConeIn_eq_iInf_Iic`,
  `Papers.arxiv_2012_05171.lowerConeIn_eq_sInf_Iic`,
  `Papers.arxiv_2012_05171.lowerCone_subset_eq_iInf_Iic`: meet representations of lower cones as
  intersections of principal lower sets.
- `Papers.arxiv_2012_05171.exists_lowerCone_or_strictLowerSet_of_isGermExtension`,
  `Papers.arxiv_2012_05171.lowerSet_dichotomy_of_isGermExtension`: exclusive lower-set dichotomy
  in a finite germ extension.
- `Papers.arxiv_2012_05171.isGermExtension_of_detects_of_lowerSet`: converse characterization
  of finite germ extensions via detection and the lower-set dichotomy.
- `Papers.arxiv_2012_05171.IsGermExtension.mono_subset`,
  `Papers.arxiv_2012_05171.isGermExtension_intermediate`: intermediate full subposets of finite
  germ extensions.

## Source correspondence

- `main.tex` (Section 2, lines 443–523, `arXiv:2012.05171v1`):
  - :
    `Papers.arxiv_2012_05171.exists_lowerCone_or_strictLowerSet_of_isGermExtension`,
    `Papers.arxiv_2012_05171.not_lowerCone_eq_strictLowerSet`,
    `Papers.arxiv_2012_05171.lowerSet_dichotomy_of_isGermExtension`
  - : `Papers.arxiv_2012_05171.isGermExtension_of_detects_of_lowerSet`
  - : `Papers.arxiv_2012_05171.IsGermExtension.mono_subset`,
    `Papers.arxiv_2012_05171.isGermExtension_intermediate`
  - : `Papers.arxiv_2012_05171.lowerConeIn_eq_iInf_Iic`,
    `Papers.arxiv_2012_05171.lowerConeIn_eq_sInf_Iic`,
    `Papers.arxiv_2012_05171.lowerCone_subset_eq_iInf_Iic`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_05171

open OrderDual Set

section LowerConeHelpers

variable {U : Type*} [PartialOrder U]

/-- For a subset `B` of a poset `U`, `lowerConeIn B` is the lower subset
`U_{\le B} = \{u : U \mid ∀ b ∈ B, u ≤ b\}`. -/
def lowerConeIn (B : Set U) : LowerSet U where
  carrier := {u : U | ∀ b ∈ B, u ≤ b}
  lower' _ _ hba ha b hb := le_trans hba (ha b hb)

/-- Definitional unfolding of the carrier of `lowerConeIn`. -/
theorem lowerConeIn_def (B : Set U) :
    (lowerConeIn B : Set U) = {u : U | ∀ b ∈ B, u ≤ b} := by rfl

@[simp, grind =]
lemma mem_lowerConeIn_iff {B : Set U} {u : U} :
    u ∈ lowerConeIn B ↔ ∀ b ∈ B, u ≤ b := by rfl

@[simp]
lemma lowerConeIn_empty : lowerConeIn (∅ : Set U) = ⊤ :=
  SetLike.ext fun _ ↦ by simp

@[simp]
lemma lowerConeIn_singleton (u : U) : lowerConeIn ({u} : Set U) = LowerSet.Iic u :=
  SetLike.ext fun _ ↦ by simp

@[simp]
lemma lowerConeIn_union (A B : Set U) :
    lowerConeIn (A ∪ B) = lowerConeIn A ⊓ lowerConeIn B := by
  refine SetLike.ext fun u ↦ ?_
  simp only [mem_lowerConeIn_iff, Set.mem_union, LowerSet.mem_inf_iff]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun b hb ↦ h b (Or.inr hb)⟩,
    fun ⟨hA, hB⟩ x hx ↦ hx.elim (hA x) (hB x)⟩

lemma lowerCone_eq_lowerConeIn_of_subset {S : Type*} [PartialOrder S] {U B : Set S}
    (hBU : B ⊆ U) :
    lowerCone U B = lowerConeIn ((Subtype.val : U → S) ⁻¹' B) := by
  refine SetLike.ext fun u ↦ ?_
  rw [mem_lowerCone_iff, mem_lowerConeIn_iff]
  exact ⟨fun h b hb ↦ h (b : S) hb, fun h b hb ↦ h ⟨b, hBU hb⟩ hb⟩

/-- Disjointness in the lower-set dichotomy: no lower cone `lowerConeIn B` equals a strict
principal lower set `LowerSet.Iio r` for a germ `r` of `U`. -/
theorem not_lowerConeIn_eq_strictLowerSet (B : Set U) {r : U} (hr : IsGerm r) :
    lowerConeIn B ≠ LowerSet.Iio r := by
  intro heq
  have hrMem : r ∈ lowerConeIn B := by
    rw [mem_lowerConeIn_iff]
    intro b hb
    refine hr.isLUB_Iio.2 fun u hu ↦ ?_
    have huMem : u ∈ LowerSet.Iio r := hu
    rw [← heq, mem_lowerConeIn_iff] at huMem
    exact huMem b hb
  rw [heq] at hrMem
  exact lt_irrefl r hrMem

/-- Disjointness in the lower-set dichotomy for subsets `B ⊆ U` of an ambient poset `S`. -/
theorem not_lowerCone_eq_strictLowerSet {S : Type*} [PartialOrder S] {U B : Set S}
    (hBU : B ⊆ U) {r : U} (hr : IsGerm r) :
    lowerCone U B ≠ LowerSet.Iio r := by
  rw [lowerCone_eq_lowerConeIn_of_subset hBU]
  exact not_lowerConeIn_eq_strictLowerSet _ hr

/-- Meet representation of lower cones in `LowerSet U`: `U_{\le B} = \bigwedge_{b \in B} ]., b]_U`.
-/
theorem lowerConeIn_eq_iInf_Iic (B : Set U) :
    lowerConeIn B = ⨅ b : B, LowerSet.Iic (b : U) := by
  ext u
  simp

/-- Set-infimum representation of lower cones in `LowerSet U`:
`U_{\le B} = \mathrm{sInf} \{]., b]_U \mid b \in B\}`. -/
theorem lowerConeIn_eq_sInf_Iic (B : Set U) :
    lowerConeIn B = sInf (LowerSet.Iic '' B) := by
  ext u
  simp

/-- Ambient-poset meet representation of lower cones: for `B ⊆ U` in a poset `S`,
`lowerCone U B = \bigwedge_{b \in B} ]., b]_U` in `LowerSet U`. -/
theorem lowerCone_subset_eq_iInf_Iic {S : Type*} [PartialOrder S] {U B : Set S}
    (hBU : B ⊆ U) :
    lowerCone U B = ⨅ b : B, LowerSet.Iic (⟨b.1, hBU b.2⟩ : U) := by
  ext u
  simp only [SetLike.mem_coe, mem_lowerCone_iff, LowerSet.mem_iInf_iff,
    LowerSet.mem_Iic_iff, Subtype.forall]
  rfl

end LowerConeHelpers

section DichotomyAndConverse

variable {S : Type*} [PartialOrder S] [Finite S]

/-- Cogerm upper-meet lemma: in a finite germ extension `S` of `U`, if `s` is a germ of `S` with
cogerm `s_hat` and `u ∈ U` bounds `]s_hat, .[_S ∩ U` from below, then `u ≤ s_hat`. -/
lemma le_cogerm_of_forall_gt_mem {U : Set S} (hExt : IsGermExtension U)
    {s : S} (hs : IsGerm s) {u : U} (hu : ∀ v : U, cogerm hs < (v : S) → u ≤ v) :
    (u : S) ≤ cogerm hs := by
  set s_hat := cogerm hs
  have hsPair : IsGermPair s s_hat := cogerm_spec hs
  suffices hNo : ∀ t : S, s_hat < t → (u : S) ≤ t from hsPair.isGLB_Ioi.2 hNo
  by_contra! hEx
  let A : Set S := {x : S | s_hat < x ∧ ¬(u : S) ≤ x}
  obtain ⟨t, htA, htMax⟩ := wellFounded_gt.has_min A hEx
  have hStep : ∀ x ∈ A, (∀ y ∈ A, x < y → False) →
      x < (u : S) ∧ ∀ y : S, y < (u : S) → y ≤ x := by
    intro x hxA hxMax
    have hxU : x ∉ U := fun hx ↦ hxA.2 (hu ⟨x, hx⟩ hxA.1)
    have hxGerm : IsGerm x := (isGermExtension_iff.mp hExt x).resolve_left hxU
    set x_hat := cogerm hxGerm
    have hxPair : IsGermPair x x_hat := cogerm_spec hxGerm
    have hxx : x < x_hat := by
      refine lt_of_le_of_ne hxPair.le fun heq ↦ hxA.2 ?_
      have hxGLB : IsGLB (Set.Ioi x) x := heq ▸ hxPair.isGLB_Ioi
      refine hxGLB.2 fun y hy ↦ ?_
      by_contra hyu
      exact hxMax y ⟨hxA.1.trans hy, hyu⟩ hy
    obtain ⟨x₁, hx₁Mem, hx₁Min⟩ :=
      wellFounded_lt.has_min (Set.Ioc x x_hat) ⟨x_hat, hxx, le_rfl⟩
    have hx₁Least : ∀ z ∈ Set.Ioc x x_hat, x₁ ≤ z :=
      fun z hz ↦ hxPair.isChain_Icc.le_of_not_gt
        ⟨hz.1.le, hz.2⟩ ⟨hx₁Mem.1.le, hx₁Mem.2⟩ (fun hzx ↦ hx₁Min z hz hzx)
    have hx₁U : x₁ ∈ U := by
      by_contra hx₁NotU
      have hx₁Germ : IsGerm x₁ := (isGermExtension_iff.mp hExt x₁).resolve_left hx₁NotU
      exact not_lt_of_ge hx₁Mem.2 (cogerm_lt_of_lt hxGerm hx₁Germ hx₁Mem.1)
    have hux₁ : (u : S) ≤ x₁ := hu ⟨x₁, hx₁U⟩ (hxA.1.trans hx₁Mem.1)
    have hEq : (u : S) = x₁ := by
      refine le_antisymm hux₁ ?_
      by_contra hNotLe
      have hlt : (u : S) < x₁ := lt_of_le_of_ne hux₁ fun heq ↦ hNotLe heq.ge
      rcases hxPair.lt_or_le_of_le (hux₁.trans hx₁Mem.2) with hux | hxu
      · exact hxA.2 hux.le
      · have hxu_lt : x < (u : S) := lt_of_le_of_ne hxu fun heq ↦ hxA.2 heq.ge
        exact not_lt_of_ge (hx₁Least (u : S) ⟨hxu_lt, hux₁.trans hx₁Mem.2⟩) hlt
    refine ⟨hEq ▸ hx₁Mem.1, fun y hy ↦ ?_⟩
    rw [hEq] at hy
    rcases hxPair.lt_or_le_of_le (hy.le.trans hx₁Mem.2) with hyx | hxy
    · exact hyx.le
    · rcases eq_or_lt_of_le hxy with rfl | hxy_lt
      · exact le_rfl
      · exact absurd (hx₁Least y ⟨hxy_lt, hy.le.trans hx₁Mem.2⟩) (not_le_of_gt hy)
  obtain ⟨htu, hMaxLT⟩ := hStep t htA htMax
  have hAllAbove : ∀ y : S, s_hat < y → y ≤ t ∨ (u : S) ≤ y := by
    intro y hy
    by_cases hyu : (u : S) ≤ y
    · exact Or.inr hyu
    · obtain ⟨m, hmA, hmMax⟩ := wellFounded_gt.has_min {z ∈ A | y ≤ z} ⟨y, ⟨hy, hyu⟩, le_rfl⟩
      have hmMaxA : ∀ z ∈ A, m < z → False := fun z hzA hmz ↦
        hmMax z ⟨hzA, hmA.2.trans hmz.le⟩ hmz
      obtain ⟨hmu, _⟩ := hStep m hmA.1 hmMaxA
      exact Or.inl (hmA.2.trans (hMaxLT m hmu))
  by_cases hIoo : (Set.Ioo s_hat t).Nonempty
  · obtain ⟨t', ht'Mem, ht'Max⟩ := wellFounded_gt.has_min (Set.Ioo s_hat t) hIoo
    have ht'U : t' ∉ U := by
      intro ht'
      have hut' : (u : S) ≤ t' := hu ⟨t', ht'⟩ ht'Mem.1
      exact htA.2 (hut'.trans ht'Mem.2.le)
    have ht'Germ : IsGerm t' := (isGermExtension_iff.mp hExt t').resolve_left ht'U
    set t'_hat := cogerm ht'Germ
    have ht'Pair : IsGermPair t' t'_hat := cogerm_spec ht'Germ
    have ht'Eq : t' = t'_hat := by
      refine le_antisymm ht'Pair.le ?_
      by_contra hNotLe
      have hlt : t' < t'_hat := lt_of_le_of_ne ht'Pair.le fun heq ↦ hNotLe heq.ge
      obtain ⟨w, hwMem, hwMin⟩ :=
        wellFounded_lt.has_min (Set.Ioc t' t'_hat) ⟨t'_hat, hlt, le_rfl⟩
      have hwLeast : ∀ z ∈ Set.Ioc t' t'_hat, w ≤ z :=
        fun z hz ↦ ht'Pair.isChain_Icc.le_of_not_gt
          ⟨hz.1.le, hz.2⟩ ⟨hwMem.1.le, hwMem.2⟩ (fun hzw ↦ hwMin z hz hzw)
      have hwU : w ∈ U := by
        by_contra hwNotU
        have hwGerm : IsGerm w := (isGermExtension_iff.mp hExt w).resolve_left hwNotU
        exact not_lt_of_ge hwMem.2 (cogerm_lt_of_lt ht'Germ hwGerm hwMem.1)
      have huw : (u : S) ≤ w := hu ⟨w, hwU⟩ (ht'Mem.1.trans hwMem.1)
      have htw : t < w := htu.trans_le huw
      by_cases hwt : w ≤ t'_hat
      · exact not_lt_of_ge (hwLeast t ⟨ht'Mem.2, htw.le.trans hwMem.2⟩) htw
      · exact hwt hwMem.2
    have htLB : t ∈ lowerBounds (Set.Ioi t') := by
      intro y hy
      rcases hAllAbove y (ht'Mem.1.trans hy) with hyt | huy
      · rcases eq_or_lt_of_le hyt with rfl | hty
        · exact le_rfl
        · exact absurd hy (fun hy' ↦ ht'Max y ⟨ht'Mem.1.trans hy', hty⟩ hy')
      · exact htu.le.trans huy
    have ht'GLB : IsGLB (Set.Ioi t') t' := ht'Eq ▸ ht'Pair.isGLB_Ioi
    exact not_lt_of_ge (ht'GLB.2 htLB) ht'Mem.2
  · rw [Set.not_nonempty_iff_eq_empty] at hIoo
    have htLB : t ∈ lowerBounds (Set.Ioi s_hat) := by
      intro y hy
      rcases hAllAbove y hy with hyt | huy
      · rcases eq_or_lt_of_le hyt with rfl | hty
        · exact le_rfl
        · have hyMem : y ∈ Set.Ioo s_hat t := ⟨hy, hty⟩
          rw [hIoo] at hyMem
          exact hyMem.elim
      · exact htu.le.trans huy
    exact not_lt_of_ge (hsPair.isGLB_Ioi.2 htLB) htA.1

/-- Lower-set dichotomy in a finite germ extension (disjunctive form): for every `s` in a finite
germ extension `S` of `U`, `U_{\le s}` is either `U_{\le B}` for some `B ⊆ U` or `]., r[_U` for
some germ `r` of `U`. -/
theorem exists_lowerCone_or_strictLowerSet_of_isGermExtension
    {U : Set S} (hExt : IsGermExtension U) (s : S) :
    (∃ B : Set S, B ⊆ U ∧ principalLowerIn U s = lowerCone U B) ∨
      (∃ r : U, IsGerm r ∧ principalLowerIn U s = LowerSet.Iio r) := by
  by_cases hsU : s ∈ U
  · refine Or.inl ⟨{s}, Set.singleton_subset_iff.mpr hsU, ?_⟩
    exact principalLowerIn_eq_lowerCone U s
  · have hsGerm : IsGerm s := (isGermExtension_iff.mp hExt s).resolve_left hsU
    set s_hat := cogerm hsGerm
    have hsPair : IsGermPair s s_hat := cogerm_spec hsGerm
    have hEq4 : ∀ u : U, (∀ v : U, s_hat < (v : S) → u ≤ v) ↔ (u : S) ≤ s_hat :=
      fun u ↦ ⟨le_cogerm_of_forall_gt_mem hExt hsGerm, fun hu v hv ↦ hu.trans hv.le⟩
    by_cases hSelf : s = s_hat
    · refine Or.inl ⟨{x : S | s < x ∧ x ∈ U}, fun _ hx ↦ hx.2, ?_⟩
      refine SetLike.ext fun u ↦ ?_
      rw [mem_principalLowerIn_iff, mem_lowerCone_iff]
      refine ⟨fun hu x (hx : s < x ∧ x ∈ U) ↦ hu.trans hx.1.le, fun h ↦ ?_⟩
      have hle : (u : S) ≤ s_hat := (hEq4 u).mp fun v hv ↦ h (v : S) ⟨hSelf ▸ hv, v.2⟩
      exact hSelf ▸ hle
    · have hss_hat : s < s_hat := lt_of_le_of_ne hsPair.le hSelf
      have hIocU : ∀ x, x ∈ Set.Ioc s s_hat → x ∈ U := by
        intro x hx
        by_contra hxNotU
        have hxGerm : IsGerm x := (isGermExtension_iff.mp hExt x).resolve_left hxNotU
        exact not_lt_of_ge hx.2 (cogerm_lt_of_lt hsGerm hxGerm hx.1)
      obtain ⟨s₁, hs₁Mem, hs₁Min⟩ :=
        wellFounded_lt.has_min (Set.Ioc s s_hat) ⟨s_hat, hss_hat, le_rfl⟩
      have hs₁Least : ∀ x ∈ Set.Ioc s s_hat, s₁ ≤ x :=
        fun x hx ↦ hsPair.isChain_Icc.le_of_not_gt
          ⟨hx.1.le, hx.2⟩ ⟨hs₁Mem.1.le, hs₁Mem.2⟩ (fun hxs₁ ↦ hs₁Min x hx hxs₁)
      have hs₁U : s₁ ∈ U := hIocU s₁ hs₁Mem
      have hs_hatU : s_hat ∈ U := hIocU s_hat ⟨hss_hat, le_rfl⟩
      let r : U := ⟨s₁, hs₁U⟩
      let r_hat : U := ⟨s_hat, hs_hatU⟩
      have hPrincipal : principalLowerIn U s = LowerSet.Iio r := by
        refine SetLike.ext fun u ↦ ?_
        rw [mem_principalLowerIn_iff, LowerSet.mem_Iio_iff]
        refine ⟨fun hus ↦ hus.trans_lt hs₁Mem.1, fun hus₁ ↦ ?_⟩
        have hus₁' : (u : S) < s₁ := hus₁
        rcases hsPair.lt_or_le_of_le (hus₁'.le.trans hs₁Mem.2) with hus | hsu
        · exact hus.le
        · have hsu_lt : s < (u : S) := lt_of_le_of_ne hsu fun heq ↦ hsU (heq ▸ u.2)
          exact absurd (hs₁Least (u : S) ⟨hsu_lt, hus₁'.le.trans hs₁Mem.2⟩) (not_le_of_gt hus₁')
      have hrPair : IsGermPair r r_hat := by
        rw [isGermPair_iff]
        refine ⟨hs₁Mem.2, ⟨fun u hu ↦ hu.le, fun u hu ↦ ?_⟩,
          ⟨fun v hv ↦ hv.le, fun v hv ↦ (hEq4 v).mp hv⟩,
          fun w hw ↦ hsPair.le_or_gt_of_le (hs₁Mem.1.le.trans hw),
          fun w hw ↦ ?_,
          fun x hx y hy hxy ↦ hsPair.isChain_Icc ⟨hs₁Mem.1.le.trans hx.1, hx.2⟩
            ⟨hs₁Mem.1.le.trans hy.1, hy.2⟩ (Subtype.coe_ne_coe.mpr hxy)⟩
        · have hSub : principalLowerIn U s ≤ principalLowerIn U (u : S) := by
            intro x hx
            rw [SetLike.mem_coe, hPrincipal, LowerSet.mem_Iio_iff] at hx
            exact SetLike.mem_coe.mpr (mem_principalLowerIn_iff.mpr (hu hx))
          have hsu : s ≤ (u : S) := hExt.detects.le_iff.mpr hSub
          have hsu_lt : s < (u : S) := lt_of_le_of_ne hsu fun heq ↦ hsU (heq ▸ u.2)
          rcases hsPair.le_or_gt_of_le hsu with hus_hat | hs_hatu
          · exact hs₁Least (u : S) ⟨hsu_lt, hus_hat⟩
          · exact hs₁Mem.2.trans hs_hatu.le
        · rcases hsPair.lt_or_le_of_le hw with hws | hsw
          · exact Or.inl (hws.trans hs₁Mem.1)
          · have hsw_lt : s < (w : S) := lt_of_le_of_ne hsw fun heq ↦ hsU (heq ▸ w.2)
            exact Or.inr (hs₁Least (w : S) ⟨hsw_lt, hw⟩)
      exact Or.inr ⟨r, isGerm_iff.mpr ⟨r_hat, hrPair⟩, hPrincipal⟩

/-- Exclusive lower-set dichotomy in a finite germ extension: for every `s : S`, one and only one
holds: either `U_{\le s} = U_{\le B}` for some `B ⊆ U`, or `U_{\le s} = ]., r[_U` for some germ
`r` of `U`. -/
theorem lowerSet_dichotomy_of_isGermExtension {U : Set S} (hExt : IsGermExtension U) (s : S) :
    Xor (∃ B : Set S, B ⊆ U ∧ principalLowerIn U s = lowerCone U B)
      (∃ r : U, IsGerm r ∧ principalLowerIn U s = LowerSet.Iio r) := by
  have hDisj : ¬ ((∃ B : Set S, B ⊆ U ∧ principalLowerIn U s = lowerCone U B) ∧
      (∃ r : U, IsGerm r ∧ principalLowerIn U s = LowerSet.Iio r)) := by
    rintro ⟨⟨B, hBU, hEqB⟩, ⟨r, hr, hEqr⟩⟩
    exact not_lowerCone_eq_strictLowerSet hBU hr (hEqB.symm.trans hEqr)
  rcases exists_lowerCone_or_strictLowerSet_of_isGermExtension hExt s with h1 | h2
  · exact Or.inl ⟨h1, fun h2 ↦ hDisj ⟨h1, h2⟩⟩
  · exact Or.inr ⟨h2, fun h1 ↦ hDisj ⟨h1, h2⟩⟩

/-- Interval membership lemma: if `U` detects `S`, every element satisfies the lower-set
dichotomy, `r` is a germ of `U` with cogerm `r_hat`, and `(r : S) ≤ x ≤ (r_hat : S)`, then `x ∈ U`
and `x` lies in `[r, r_hat]_U`. -/
lemma exists_mem_Icc_coe_eq_of_detects {U : Set S} (hDet : Detects U)
    (hDich : ∀ s : S,
      (∃ B : Set S, B ⊆ U ∧ principalLowerIn U s = lowerCone U B) ∨
        (∃ r : U, IsGerm r ∧ principalLowerIn U s = LowerSet.Iio r))
    {r : U} (hrGerm : IsGerm r) {x : S}
    (hrx : (r : S) ≤ x) (hxr : x ≤ (cogerm (P := U) hrGerm : S)) :
    ∃ u ∈ Set.Icc r (cogerm (P := U) hrGerm), x = (u : S) := by
  set r_hat := cogerm (P := U) hrGerm
  have hrPair : IsGermPair r r_hat := cogerm_spec hrGerm
  let K : Set U := {u : U | r ≤ u ∧ u ≤ r_hat ∧ (u : S) ≤ x}
  obtain ⟨r_m, hr_mMem, hr_mMax⟩ :=
    wellFounded_gt.has_min K ⟨r, le_rfl, hrPair.le, hrx⟩
  refine ⟨r_m, ⟨hr_mMem.1, hr_mMem.2.1⟩, le_antisymm ?_ hr_mMem.2.2⟩
  by_contra hxNotLe
  have hr_m_lt : r_m < r_hat := lt_of_le_of_ne hr_mMem.2.1 fun heq ↦
    hxNotLe (hxr.trans heq.symm.le)
  obtain ⟨r_next, hr_nextMem, hr_nextMin⟩ :=
    wellFounded_lt.has_min (Set.Ioc r_m r_hat) ⟨r_hat, hr_m_lt, le_rfl⟩
  have hr_nextLeast : ∀ z ∈ Set.Ioc r_m r_hat, r_next ≤ z :=
    fun z hz ↦ hrPair.isChain_Icc.le_of_not_gt
      ⟨hr_mMem.1.trans hz.1.le, hz.2⟩
      ⟨hr_mMem.1.trans hr_nextMem.1.le, hr_nextMem.2⟩ (fun hzr ↦ hr_nextMin z hz hzr)
  have hr_nextNotLe : ¬(r_next : S) ≤ x := fun hle ↦
    hr_mMax r_next ⟨hr_mMem.1.trans hr_nextMem.1.le, hr_nextMem.2, hle⟩ hr_nextMem.1
  rcases hDich x with ⟨B, hBU, hxCone⟩ | ⟨r', hr'Germ, hxStrict⟩
  · have hr_mInB : (r_m : S) ∈ B := by
      by_contra hr_mNotInB
      have hr_nextInCone : r_next ∈ lowerCone U B := by
        rw [mem_lowerCone_iff]
        intro b hb
        have hr_mCone : r_m ∈ lowerCone U B := by
          rw [← hxCone, mem_principalLowerIn_iff]
          exact hr_mMem.2.2
        have hr_m_lt_b : r_m < ⟨b, hBU hb⟩ :=
          lt_of_le_of_ne ((mem_lowerCone_iff.mp hr_mCone) b hb) fun heq ↦
            hr_mNotInB (congrArg Subtype.val heq ▸ hb)
        rcases hrPair.le_or_gt_of_le (hr_mMem.1.trans hr_m_lt_b.le) with hbr | hrb
        · exact hr_nextLeast ⟨b, hBU hb⟩ ⟨hr_m_lt_b, hbr⟩
        · exact hr_nextMem.2.trans hrb.le
      rw [← hxCone, mem_principalLowerIn_iff] at hr_nextInCone
      exact hr_nextNotLe hr_nextInCone
    have hSub : principalLowerIn U x ≤ principalLowerIn U (r_m : S) := by
      rw [hxCone]
      intro u hu
      rw [SetLike.mem_coe] at hu ⊢
      exact mem_principalLowerIn_iff.mpr ((mem_lowerCone_iff.mp hu) (r_m : S) hr_mInB)
    exact hxNotLe (hDet.le_iff.mpr hSub)
  · have hrMem : r ∈ principalLowerIn U x := mem_principalLowerIn_iff.mpr hrx
    rw [hxStrict] at hrMem
    have hr_hat_lt : r_hat < r' := cogerm_lt_of_lt hrGerm hr'Germ hrMem
    have hSub : principalLowerIn U (r_hat : S) ≤ principalLowerIn U x := by
      intro u hu
      rw [SetLike.mem_coe, hxStrict]
      exact (mem_principalLowerIn_iff.mp (SetLike.mem_coe.mp hu)).trans_lt hr_hat_lt
    exact hr_mMax r_hat ⟨hrPair.le, le_rfl, hDet.le_iff.mpr hSub⟩ hr_m_lt

/-- Converse characterization of finite germ extensions: if `U` detects `S` and every `s ∈ S` has
`U_{\le s}` equal either to `U_{\le B}` for some `B ⊆ U` or to `]., r[_U` for some germ `r` of `U`,
then `S` is a germ extension of `U`. -/
theorem isGermExtension_of_detects_of_lowerSet {U : Set S} (hDet : Detects U)
    (hDich : ∀ s : S,
      (∃ B : Set S, B ⊆ U ∧ principalLowerIn U s = lowerCone U B) ∨
        (∃ r : U, IsGerm r ∧ principalLowerIn U s = LowerSet.Iio r)) :
    IsGermExtension U := by
  rw [isGermExtension_iff]
  intro s
  by_cases hsU : s ∈ U
  · exact Or.inl hsU
  · refine Or.inr ?_
    have hsLUB : IsLUB (Set.Iio s) s := by
      refine ⟨fun x hx ↦ hx.le, fun t ht ↦ hDet.le_iff.mpr fun u hu ↦ ?_⟩
      rw [SetLike.mem_coe] at hu ⊢
      exact mem_principalLowerIn_iff.mpr
        (ht (lt_of_le_of_ne (mem_principalLowerIn_iff.mp hu) fun heq ↦ hsU (heq ▸ u.2)))
    rcases hDich s with ⟨B, hBU, hCone⟩ | ⟨r, hrGerm, hStrict⟩
    · refine isGerm_of_isLUB_isGLB hsLUB ⟨fun x hx ↦ hx.le, fun t ht ↦ hDet.le_iff.mpr ?_⟩
      rw [hCone]
      intro u hu
      rw [SetLike.mem_coe] at hu ⊢
      rw [mem_lowerCone_iff]
      intro b hb
      have hsb : principalLowerIn U s ≤ principalLowerIn U b := by
        rw [hCone]
        intro x hx
        rw [SetLike.mem_coe] at hx ⊢
        exact mem_principalLowerIn_iff.mpr ((mem_lowerCone_iff.mp hx) b hb)
      have hsb_le : s ≤ b := hDet.le_iff.mpr hsb
      have hsb_lt : s < b := lt_of_le_of_ne hsb_le fun heq ↦ hsU (heq ▸ hBU hb)
      exact le_trans (mem_principalLowerIn_iff.mp hu) (ht hsb_lt)
    · set r_hat := cogerm (P := U) hrGerm
      have hrPair : IsGermPair r r_hat := cogerm_spec hrGerm
      have hsr_lt : s < (r : S) := by
        have hSub : principalLowerIn U s ≤ principalLowerIn U (r : S) := by
          rw [hStrict]
          intro u hu
          rw [SetLike.mem_coe, LowerSet.mem_Iio_iff] at hu
          exact SetLike.mem_coe.mpr (mem_principalLowerIn_iff.mpr hu.le)
        exact lt_of_le_of_ne (hDet.le_iff.mpr hSub) fun heq ↦ hsU (heq ▸ r.2)
      have hrLeast : ∀ t : S, s < t → (r : S) ≤ t := by
        intro t hst
        rcases hDich t with ⟨B, hBU, htCone⟩ | ⟨r', _, htStrict⟩
        · have hrMem : r ∈ principalLowerIn U t := by
            rw [htCone, mem_lowerCone_iff]
            intro b hb
            refine (hrPair.isLUB_Iio.2 fun u hu ↦ ?_ : r ≤ ⟨b, hBU hb⟩)
            have hus : u ∈ principalLowerIn U s := by
              rw [hStrict]
              exact hu
            have hut : u ∈ principalLowerIn U t := principalLowerIn_mono hst.le hus
            rw [htCone] at hut
            exact (mem_lowerCone_iff.mp hut) b hb
          exact mem_principalLowerIn_iff.mp hrMem
        · have hr'UB : r' ∈ upperBounds (Set.Iio r) := by
            intro u hu
            have hus : u ∈ principalLowerIn U s := by
              rw [hStrict]
              exact hu
            have hut : u ∈ principalLowerIn U t := principalLowerIn_mono hst.le hus
            rw [htStrict] at hut
            exact hut.le
          have hrr' : r ≤ r' := hrPair.isLUB_Iio.2 hr'UB
          have hne : r ≠ r' := by
            rintro rfl
            have hSub : principalLowerIn U t ≤ principalLowerIn U s := by
              rw [htStrict, hStrict]
            exact not_lt_of_ge (hDet.le_iff.mpr hSub) hst
          have hlt : r < r' := lt_of_le_of_ne hrr' hne
          have hrMem : r ∈ principalLowerIn U t := by
            rw [htStrict]
            exact hlt
          exact mem_principalLowerIn_iff.mp hrMem
      have hRight : ∀ t : S, s ≤ t → t ≤ (r_hat : S) ∨ (r_hat : S) < t := by
        intro t hst
        by_cases htr : t ≤ (r_hat : S)
        · exact Or.inl htr
        · by_cases hrt_lt : (r_hat : S) < t
          · exact Or.inr hrt_lt
          · exfalso
            have hst_lt : s < t :=
              lt_of_le_of_ne hst fun heq ↦ htr (heq ▸ hsr_lt.le.trans hrPair.le)
            have hrt : (r : S) ≤ t := hrLeast t hst_lt
            rcases hDich t with ⟨B, hBU, htCone⟩ | ⟨r', hr'Germ, htStrict⟩
            · let K : Set U := {u : U | r ≤ u ∧ u ≤ r_hat ∧ (u : S) ≤ t}
              obtain ⟨r_m, hr_mMem, hr_mMax⟩ :=
                wellFounded_gt.has_min K ⟨r, le_rfl, hrPair.le, hrt⟩
              have hr_m_lt : r_m < r_hat := by
                refine lt_of_le_of_ne hr_mMem.2.1 fun heq ↦ ?_
                have hr_hat_le : (r_hat : S) ≤ t := heq ▸ hr_mMem.2.2
                exact hrt_lt (lt_of_le_of_ne hr_hat_le fun hEq' ↦ htr hEq'.ge)
              obtain ⟨r_next, hr_nextMem, hr_nextMin⟩ :=
                wellFounded_lt.has_min (Set.Ioc r_m r_hat) ⟨r_hat, hr_m_lt, le_rfl⟩
              have hr_nextLeast : ∀ z ∈ Set.Ioc r_m r_hat, r_next ≤ z :=
                fun z hz ↦ hrPair.isChain_Icc.le_of_not_gt
                  ⟨hr_mMem.1.trans hz.1.le, hz.2⟩
                  ⟨hr_mMem.1.trans hr_nextMem.1.le, hr_nextMem.2⟩ (fun hzr ↦ hr_nextMin z hz hzr)
              have hr_nextNotLe : ¬(r_next : S) ≤ t := fun hle ↦
                hr_mMax r_next ⟨hr_mMem.1.trans hr_nextMem.1.le, hr_nextMem.2, hle⟩ hr_nextMem.1
              have hr_mInB : (r_m : S) ∈ B := by
                by_contra hr_mNotInB
                have hr_nextInCone : r_next ∈ lowerCone U B := by
                  rw [mem_lowerCone_iff]
                  intro b hb
                  have hr_mCone : r_m ∈ lowerCone U B := by
                    rw [← htCone, mem_principalLowerIn_iff]
                    exact hr_mMem.2.2
                  have hr_m_lt_b : r_m < ⟨b, hBU hb⟩ :=
                    lt_of_le_of_ne ((mem_lowerCone_iff.mp hr_mCone) b hb) fun heq ↦
                      hr_mNotInB (congrArg Subtype.val heq ▸ hb)
                  rcases hrPair.le_or_gt_of_le (hr_mMem.1.trans hr_m_lt_b.le) with hbr | hrb
                  · exact hr_nextLeast ⟨b, hBU hb⟩ ⟨hr_m_lt_b, hbr⟩
                  · exact hr_nextMem.2.trans hrb.le
                rw [← htCone, mem_principalLowerIn_iff] at hr_nextInCone
                exact hr_nextNotLe hr_nextInCone
              have hSub : principalLowerIn U t ≤ principalLowerIn U (r_m : S) := by
                rw [htCone]
                intro u hu
                rw [SetLike.mem_coe] at hu ⊢
                exact mem_principalLowerIn_iff.mpr ((mem_lowerCone_iff.mp hu) (r_m : S) hr_mInB)
              exact htr ((hDet.le_iff.mpr hSub).trans hr_mMem.2.1)
            · have hrMem : r ∈ principalLowerIn U t := mem_principalLowerIn_iff.mpr hrt
              rw [htStrict] at hrMem
              have hr_hat_lt : r_hat < r' := cogerm_lt_of_lt hrGerm hr'Germ hrMem
              have hSub : principalLowerIn U (r_hat : S) ≤ principalLowerIn U t := by
                intro u hu
                rw [SetLike.mem_coe] at hu ⊢
                rw [htStrict]
                exact (mem_principalLowerIn_iff.mp hu).trans_lt hr_hat_lt
              have hr_hat_le : (r_hat : S) ≤ t := hDet.le_iff.mpr hSub
              exact hrt_lt (lt_of_le_of_ne hr_hat_le fun heq ↦ htr heq.ge)
      have hLeft : ∀ t : S, t ≤ (r_hat : S) → t < s ∨ s ≤ t := by
        intro t htr
        by_cases hAll : ∀ u : U, (u : S) ≤ t → u < r
        · have hSub : principalLowerIn U t ≤ principalLowerIn U s := by
            intro u hu
            rw [SetLike.mem_coe] at hu ⊢
            rw [hStrict]
            exact hAll u (mem_principalLowerIn_iff.mp hu)
          rcases lt_or_eq_of_le (hDet.le_iff.mpr hSub) with hlt | rfl
          · exact Or.inl hlt
          · exact Or.inr le_rfl
        · push Not at hAll
          obtain ⟨u₀, hu₀t, hu₀r⟩ := hAll
          have hu₀r_ge : r ≤ u₀ :=
            (hrPair.lt_or_le_of_le (hu₀t.trans htr)).resolve_left hu₀r
          let M : Set U := {u : U | r ≤ u ∧ u ≤ r_hat ∧ (u : S) ≤ t}
          obtain ⟨u_max, hu_maxMem, hu_maxMax⟩ :=
            wellFounded_gt.has_min M ⟨u₀, hu₀r_ge, hu₀t.trans htr, hu₀t⟩
          have hSub : principalLowerIn U t ≤ principalLowerIn U (u_max : S) := by
            intro v hvt
            rw [SetLike.mem_coe] at hvt ⊢
            have hvt' := mem_principalLowerIn_iff.mp hvt
            refine mem_principalLowerIn_iff.mpr ?_
            by_cases hvr : v < r
            · exact hvr.le.trans hu_maxMem.1
            · have hvr_ge : r ≤ v :=
                (hrPair.lt_or_le_of_le (hvt'.trans htr)).resolve_left hvr
              exact hrPair.isChain_Icc.le_of_not_gt
                ⟨hu_maxMem.1, hu_maxMem.2.1⟩ ⟨hvr_ge, hvt'.trans htr⟩
                fun huv ↦ hu_maxMax v ⟨hvr_ge, hvt'.trans htr, hvt'⟩ huv
          have htu : t = (u_max : S) :=
            le_antisymm (hDet.le_iff.mpr hSub) hu_maxMem.2.2
          exact Or.inr (htu ▸ hsr_lt.le.trans hu_maxMem.1)
      have hGLB : IsGLB (Set.Ioi (r_hat : S)) (r_hat : S) := by
        refine ⟨fun x hx ↦ hx.le, fun t ht ↦ hDet.le_iff.mpr fun u hu ↦ ?_⟩
        rw [SetLike.mem_coe] at hu ⊢
        refine mem_principalLowerIn_iff.mpr (hrPair.isGLB_Ioi.2 fun v hv ↦ ?_)
        exact (mem_principalLowerIn_iff.mp hu).trans (ht hv)
      have hChain : IsChain (· ≤ ·) (Set.Icc s (r_hat : S)) := by
        intro x hx y hy hxy
        rcases eq_or_lt_of_le hx.1 with rfl | hsx
        · exact Or.inl hy.1
        · rcases eq_or_lt_of_le hy.1 with rfl | hsy
          · exact Or.inr hx.1
          · obtain ⟨u, huIcc, rfl⟩ :=
              exists_mem_Icc_coe_eq_of_detects hDet hDich hrGerm (hrLeast x hsx) hx.2
            obtain ⟨v, hvIcc, rfl⟩ :=
              exists_mem_Icc_coe_eq_of_detects hDet hDich hrGerm (hrLeast y hsy) hy.2
            exact hrPair.isChain_Icc huIcc hvIcc (Subtype.coe_ne_coe.mp hxy)
      exact isGerm_iff.mpr
        ⟨(r_hat : S), isGermPair_iff.mpr ⟨hsr_lt.le.trans hrPair.le, hsLUB, hGLB,
          hRight, hLeft, hChain⟩⟩

/-- Hereditary property of germ extensions: any full subposet `R` of a finite germ extension `S`
of `U` containing `U` is itself a germ extension of `U`. -/
theorem IsGermExtension.mono_subset {U R : Set S} (hUR : U ⊆ R)
    (hExt : IsGermExtension U) :
    IsGermExtension {x : R | (x : S) ∈ U} := by
  let U_R : Set R := {x : R | (x : S) ∈ U}
  let e : U ≃o U_R :=
    { toFun := fun u ↦ ⟨⟨u.1, hUR u.2⟩, u.2⟩
      invFun := fun u ↦ ⟨u.1.1, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hDet : Detects U_R := by
    rw [detects_iff]
    intro x y
    refine ⟨fun hxy ↦ principalLowerIn_mono hxy, fun hSub ↦ ?_⟩
    refine hExt.detects.le_iff.mpr fun u hu ↦ ?_
    rw [SetLike.mem_coe, mem_principalLowerIn_iff] at hu ⊢
    have huR : e u ∈ (principalLowerIn U_R x : Set U_R) :=
      SetLike.mem_coe.mpr (mem_principalLowerIn_iff.mpr hu)
    have hyR : e u ∈ principalLowerIn U_R y := SetLike.mem_coe.mp (hSub huR)
    exact (mem_principalLowerIn_iff (U := U_R)).mp hyR
  refine isGermExtension_of_detects_of_lowerSet hDet fun x ↦ ?_
  rcases exists_lowerCone_or_strictLowerSet_of_isGermExtension hExt (x : S) with
    ⟨B, hBU, hCone⟩ | ⟨r, hrGerm, hStrict⟩
  · refine Or.inl ⟨{y : R | (y : S) ∈ B}, fun y hy ↦ hBU hy, SetLike.ext fun u ↦ ?_⟩
    have hu : e.symm u ∈ principalLowerIn U (x : S) ↔ e.symm u ∈ lowerCone U B := by
      rw [hCone]
    simp only [mem_principalLowerIn_iff, mem_lowerCone_iff] at hu
    change u ∈ principalLowerIn U_R x ↔ u ∈ lowerCone U_R {y : R | (y : S) ∈ B}
    rw [mem_principalLowerIn_iff, mem_lowerCone_iff]
    exact hu.trans ⟨fun h y hy ↦ h (y : S) hy, fun h b hb ↦ h ⟨b, hUR (hBU hb)⟩ hb⟩
  · refine Or.inr ⟨e r, (isGerm_orderIso_iff e).mpr hrGerm, SetLike.ext fun u ↦ ?_⟩
    have hu : e.symm u ∈ principalLowerIn U (x : S) ↔ e.symm u ∈ LowerSet.Iio r := by
      rw [hStrict]
    simp only [mem_principalLowerIn_iff, LowerSet.mem_Iio_iff] at hu
    change u ∈ principalLowerIn U_R x ↔ u ∈ LowerSet.Iio (e r)
    rw [mem_principalLowerIn_iff, LowerSet.mem_Iio_iff]
    exact hu.trans (OrderIso.symm_apply_lt e).symm

/-- Standalone form of `IsGermExtension.mono_subset`: if `S` is a finite germ extension of `U` and
`U ⊆ R ⊆ S`, then `R` is a germ extension of `U`. -/
theorem isGermExtension_intermediate {U R : Set S} (hUR : U ⊆ R)
    (hExt : IsGermExtension U) :
    IsGermExtension {x : R | (x : S) ∈ U} :=
  hExt.mono_subset hUR

end DichotomyAndConverse

end Papers.arxiv_2012_05171
