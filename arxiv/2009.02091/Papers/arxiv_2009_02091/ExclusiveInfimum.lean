module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elbracht, Jay Lilian Kneip, "A
   canonical tree-of-tangles theorem for structurally submodular separation systems",
   arXiv:2009.02091v2, https://arxiv.org/abs/2009.02091. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SeparationSystem.Defs
public import PaperLib.Combinatorics.SeparationSystem.Fish
public import Papers.arxiv_2009_02091.PSubmodularity
public import Papers.arxiv_2009_02091.Exclusivity

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Minimal


/-!
# Non-Emptiness and Canonical Infima of Maximal Exclusive Sets

Existence of non-empty maximal exclusive sets $M_P$ for finite $\mathcal{P}$-submodular systems
and canonical construction of the relative infimum $\vec{s}_P = \inf M_P$ as a
$P$-exclusive representative preserving nestedness and separation isomorphisms.

## Main declarations

- `Papers.arxiv_2009_02091.exists_not_isPExclusive_of_two_le`,
  `Papers.arxiv_2009_02091.exists_isExclusive_of_nonempty`,
  `Papers.arxiv_2009_02091.exists_maxExclusiveSet_nonempty`.
- `Papers.arxiv_2009_02091.exists_isGLB_maxExclusiveSet`,
  `Papers.arxiv_2009_02091.repSep`, `Papers.arxiv_2009_02091.repSep_isGLB`,
  `Papers.arxiv_2009_02091.repSep_isPExclusive`,
  `Papers.arxiv_2009_02091.repSep_isNested_of_forall_mem`,
  `Papers.arxiv_2009_02091.SepIso.map_repSep`.

## Source correspondence

Corresponds to `canonicalsubmodular.tex`, Section 4:

- Lemma 6: `Papers.arxiv_2009_02091.exists_not_isPExclusive_of_two_le`,
  `Papers.arxiv_2009_02091.exists_isExclusive_of_nonempty`,
  `Papers.arxiv_2009_02091.exists_maxExclusiveSet_nonempty`.
- Lemma 8: `Papers.arxiv_2009_02091.exists_isGLB_maxExclusiveSet`,
  `Papers.arxiv_2009_02091.repSep`, `Papers.arxiv_2009_02091.repSep_isGLB`,
  `Papers.arxiv_2009_02091.repSep_isPExclusive`,
  `Papers.arxiv_2009_02091.repSep_isNested_of_forall_mem`,
  `Papers.arxiv_2009_02091.SepIso.map_repSep`.
-/

@[expose] public section

namespace Papers.arxiv_2009_02091

open Separation

/-! ### Existence of Exclusive Separations and Non-Empty $M_P$ (Lemma 6) -/

section NonEmptyMaxExclusive

private lemma isPExclusive_of_sdiff_singleton {α : Type*} {Pcal : Set (Set α)} {P Q : Set α}
    {a : α} (hexcl : IsPExclusive (Pcal \ {P}) Q a) (haP : a ∉ P) :
    IsPExclusive Pcal Q a := by
  refine ⟨hexcl.mem_pcal.1, hexcl.mem, fun R hR haR ↦ ?_⟩
  by_cases hRP : R = P
  · exact (haP (hRP ▸ haR)).elim
  · exact hexcl.eq_of_mem ⟨hR, hRP⟩ haR

variable {α : Type*} [PartialOrder α] [SepInvolution α]

private lemma isPExclusive_sepInv_of_le_of_sdiff {Pcal : Set (Set α)}
    (hPcal : ∀ R ∈ Pcal, IsOrientation R ∧ IsConsistent R)
    {P Q Q' : Set α} (hP : P ∈ Pcal) (hQQ' : Q ≠ Q')
    (hQP_mem : Q ∈ Pcal \ {P})
    {r s : α} (hr : IsPExclusive (Pcal \ {P}) Q r) (hs : IsPExclusive (Pcal \ {P}) Q' s)
    (hsP : s ∈ P) (hle : r ≤ sepInv s) :
    IsPExclusive Pcal Q (sepInv s) := by
  have horQ : IsOrientation Q := (hPcal Q hQP_mem.1).1
  have horP : IsOrientation P := (hPcal P hP).1
  have hsinvQ : sepInv s ∈ Q := hs.sepInv_mem_of_ne horQ hQP_mem hQQ'
  have hs_ne_inv : s ≠ sepInv s := hs.ne_sepInv_of_exists_ne horQ hQP_mem hQQ'
  rw [isOrientation_def] at horP
  have hsinv_not_P : sepInv s ∉ P := fun hinvP ↦
    horP.not_mem_of_sepInv_mem hs_ne_inv hinvP hsP
  refine ⟨hQP_mem.1, hsinvQ, fun R hR hsinvR ↦ ?_⟩
  by_cases hRP : R = P
  · exact (hsinv_not_P (hRP ▸ hsinvR)).elim
  · by_contra hRQ
    obtain ⟨horR, hconsR⟩ := hPcal R hR
    have hr_ne_s : r ≠ s := fun hEq ↦ hr.not_mem_of_ne hs.mem_pcal hQQ'.symm (hEq ▸ hs.mem)
    rw [isOrientation_def] at horR
    have hrR : r ∈ R :=
      hconsR.mem_of_le_of_ne_sepInv horR (Set.mem_univ r) hsinvR hle (by simpa using hr_ne_s)
    exact hr.not_mem_of_ne ⟨hR, hRP⟩ hRQ hrR

private lemma isPExclusive_join_of_cross_sdiff {Pcal : Set (Set α)}
    (hPcal : ∀ R ∈ Pcal, IsOrientation R ∧ IsConsistent R)
    {P Q Q' : Set α} (hP : P ∈ Pcal) (hQP : Q ≠ P) (hQQ' : Q ≠ Q')
    {r s v : α} (hr : IsPExclusive (Pcal \ {P}) Q r) (hs : IsPExclusive (Pcal \ {P}) Q' s)
    (hsP : s ∈ P) (hv : IsPJoin Pcal r (sepInv s) v) :
    IsPExclusive Pcal Q v := by
  have hQ_mem : Q ∈ Pcal := hr.mem_pcal.1
  have horQ : IsOrientation Q := (hPcal Q hQ_mem).1
  have hsinvQ : sepInv s ∈ Q := hs.sepInv_mem_of_ne horQ ⟨hQ_mem, hQP⟩ hQQ'
  have hvQ : v ∈ Q := hv.mem hQ_mem hr.mem hsinvQ
  have hrv : r ≤ v := hv.isLUB.1 (Set.mem_insert r {sepInv s})
  have hsinvv : sepInv s ≤ v := hv.isLUB.1 (Set.mem_insert_of_mem r rfl)
  have hPcal' : ∀ R ∈ Pcal \ {P}, IsOrientation R ∧ IsConsistent R := fun R hR ↦ hPcal R hR.1
  have hv_excl' : IsPExclusive (Pcal \ {P}) Q v := hr.of_le hPcal' hvQ hrv
  have hv_not_P : v ∉ P := by
    intro hvP
    obtain ⟨horP, hconsP⟩ := hPcal P hP
    have hs_ne_inv : s ≠ sepInv s :=
      hs.ne_sepInv_of_exists_ne horQ ⟨hQ_mem, hQP⟩ hQQ'
    rw [isOrientation_def] at horP
    have hsinv_not_P : sepInv s ∉ P := fun hinvP ↦
      horP.not_mem_of_sepInv_mem hs_ne_inv hinvP hsP
    have hsinv_ne_vinv : sepInv s ≠ sepInv v := by
      intro hEq
      have hv_eq_s : v = s := sepInv_injective hEq.symm
      exact hs.not_mem_of_ne ⟨hQ_mem, hQP⟩ hQQ' (hv_eq_s ▸ hvQ)
    exact hsinv_not_P (hconsP.mem_of_le_of_ne_sepInv horP (Set.mem_univ (sepInv s))
      hvP hsinvv hsinv_ne_vinv)
  exact isPExclusive_of_sdiff_singleton hv_excl' hv_not_P

variable [IsOrderReversingInvolution α]

/-- Inductive step of Lemma 6: for any finite collection `Pcal` of at least two consistent
orientations of a `Pcal`-submodular separation system and any `P ∈ Pcal`, there exists an oriented
separation that is exclusive for `Pcal` and not `P`-exclusive. -/
theorem exists_not_isPExclusive_of_two_le {Pcal : Set (Set α)} (hfin : Pcal.Finite)
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    (hcard : 2 ≤ Pcal.ncard) {P : Set α} (hP : P ∈ Pcal) :
    ∃ a : α, IsExclusive Pcal a ∧ ¬ IsPExclusive Pcal P a := by
  obtain ⟨n, hn⟩ : ∃ n, Pcal.ncard = n + 2 := ⟨Pcal.ncard - 2, by omega⟩
  induction n generalizing Pcal P with
  | zero =>
    obtain ⟨Q, hQ, hQP⟩ : ∃ Q ∈ Pcal, Q ≠ P := by
      have hne : (Pcal \ {P}).Nonempty := by
        rw [← Set.ncard_pos (hfin.subset Set.sdiff_subset),
          Set.ncard_sdiff_singleton_of_mem hP, hn]
        omega
      obtain ⟨Q, hQ⟩ := hne
      exact ⟨Q, hQ.1, hQ.2⟩
    have hPQ_ne : P ≠ Q := hQP.symm
    obtain ⟨horP, _⟩ := hPcal P hP
    obtain ⟨horQ, _⟩ := hPcal Q hQ
    rw [isOrientation_def] at horP horQ
    obtain ⟨a, haQ, haP⟩ : ∃ a ∈ Q, a ∉ P := by
      by_contra hall
      push Not at hall
      have hsubQP : Q ⊆ P := fun a ha ↦ hall a ha
      have hsubPQ : P ⊆ Q := by
        intro a haP
        by_contra haQ
        have hinvQ : sepInv a ∈ Q := horQ.sepInv_mem_of_not_mem (Set.mem_univ a) haQ
        have hinvP : sepInv a ∈ P := hsubQP hinvQ
        have hdeg : a = sepInv a := by
          by_contra hne
          exact horP.not_mem_of_sepInv_mem hne hinvP haP
        exact haQ (hdeg ▸ hinvQ)
      exact hPQ_ne (Set.Subset.antisymm hsubPQ hsubQP)
    have hPcal_eq : Pcal = {P, Q} := by
      refine (Set.eq_of_subset_of_ncard_le (Set.insert_subset hP (Set.singleton_subset_iff.mpr hQ))
        ?_ hfin).symm
      rw [Set.ncard_pair hPQ_ne, hn]
    have ha_excl : IsPExclusive Pcal Q a := by
      refine ⟨hQ, haQ, fun R hR haR ↦ ?_⟩
      rw [hPcal_eq] at hR
      rcases hR with rfl | rfl
      · exact (haP haR).elim
      · rfl
    exact ⟨a, ⟨Q, ha_excl⟩, fun hPa ↦ hPQ_ne (ha_excl.eq_of_mem hP hPa.mem)⟩
  | succ k ih =>
    let Pcal' : Set (Set α) := Pcal \ {P}
    have hfin' : Pcal'.Finite := hfin.subset Set.sdiff_subset
    have hcard' : Pcal'.ncard = k + 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem hP, hn]
      omega
    have hPcal' : ∀ R ∈ Pcal', IsOrientation R ∧ IsConsistent R := fun R hR ↦ hPcal R hR.1
    have hsub' : IsPSubmodular Pcal' := hsub.mono Set.sdiff_subset
    obtain ⟨Q₀, hQ₀⟩ : Pcal'.Nonempty := by
      rw [← Set.ncard_pos hfin', hcard']
      omega
    obtain ⟨r, ⟨Q, hr⟩, hnot_Q₀⟩ := ih hfin' hPcal' hsub' (by omega) hQ₀ hcard'
    obtain ⟨s, ⟨Q', hs⟩, hnot_Q⟩ := ih hfin' hPcal' hsub' (by omega) hr.mem_pcal hcard'
    have hQP : Q ≠ P := hr.mem_pcal.2
    have hQ'P : Q' ≠ P := hs.mem_pcal.2
    have hQQ' : Q ≠ Q' := fun hEq ↦ hnot_Q (hEq ▸ hs)
    by_cases hrP : r ∈ P
    · by_cases hsP : s ∈ P
      · by_cases hle : r ≤ sepInv s
        · have hv := isPExclusive_sepInv_of_le_of_sdiff hPcal hP hQQ' hr.mem_pcal hr hs hsP hle
          exact ⟨sepInv s, ⟨Q, hv⟩, fun hPinv ↦ hQP.symm (hv.eq_of_mem hP hPinv.mem)⟩
        · obtain ⟨horP, hconsP⟩ := hPcal P hP
          obtain ⟨horQ, hconsQ⟩ := hPcal Q hr.mem_pcal.1
          obtain ⟨horQ', hconsQ'⟩ := hPcal Q' hs.mem_pcal.1
          have hr_ne_s : r ≠ s := fun hEq ↦ hr.not_mem_of_ne hs.mem_pcal hQQ'.symm (hEq ▸ hs.mem)
          have hsinvQ : sepInv s ∈ Q := hs.sepInv_mem_of_ne horQ hr.mem_pcal hQQ'
          have hs_ne_inv : s ≠ sepInv s := hs.ne_sepInv_of_exists_ne horQ hr.mem_pcal hQQ'
          rw [isOrientation_def] at horP horQ horQ'
          have hcross : AreCrossing r (sepInv s) := by
            rw [areCrossing_iff, areNested_iff]
            rintro (h1 | h2 | h3 | h4)
            · exact hle h1
            · rw [sepInv_idem] at h2
              have hr_not_Q' : r ∉ Q' := hr.not_mem_of_ne hs.mem_pcal hQQ'.symm
              have hs_not_Q : s ∉ Q := hs.not_mem_of_ne hr.mem_pcal hQQ'
              have hr_ne_sinv : r ≠ sepInv s := fun hEq ↦
                horP.not_mem_of_sepInv_mem hs_ne_inv (hEq ▸ hrP) hsP
              exact hr_not_Q' (hconsQ'.mem_of_le_of_ne_sepInv horQ' (Set.mem_univ r)
                hs.mem h2 hr_ne_sinv)
            · have hsinv_not_P : sepInv s ∉ P := fun hinvP ↦
                horP.not_mem_of_sepInv_mem hs_ne_inv hinvP hsP
              exact hsinv_not_P (hconsP.mem_of_le_of_ne_sepInv horP (Set.mem_univ (sepInv s))
                hrP h3 (by simpa using hr_ne_s.symm))
            · have hs_not_Q : s ∉ Q := hs.not_mem_of_ne hr.mem_pcal hQQ'
              have hle_sr : s ≤ r := sepInv_le_sepInv_iff.mp (by simpa [sepInv_idem] using h4)
              have hr_ne_inv : r ≠ sepInv r :=
                hr.ne_sepInv_of_exists_ne horQ' hs.mem_pcal hQQ'.symm
              exact hs_not_Q (hconsQ.mem_of_le_of_ne_sepInv horQ (Set.mem_univ s)
                hr.mem hle_sr fun hEq ↦
                  horP.not_mem_of_sepInv_mem hr_ne_inv (hEq ▸ hsP) hrP)
          rcases hsub hcross with ⟨v, hv⟩ | ⟨u, hu⟩
          · have hv_excl := isPExclusive_join_of_cross_sdiff hPcal hP hQP hQQ' hr hs hsP hv
            exact ⟨v, ⟨Q, hv_excl⟩, fun hPv ↦ hQP.symm (hv_excl.eq_of_mem hP hPv.mem)⟩
          · have hcross' : AreCrossing s (sepInv r) := by
              have hc : AreCrossing (sepInv r) (sepInv (sepInv s)) :=
                areCrossing_sepInv_left.mpr (areCrossing_sepInv_right.mpr hcross)
              rw [sepInv_idem] at hc
              exact hc.symm
            have hu' : IsPJoin Pcal s (sepInv r) (sepInv u) := by
              have hj := (isPMeet_iff_isPJoin_sepInv.mp hu).symm
              rwa [sepInv_idem] at hj
            have hu_excl := isPExclusive_join_of_cross_sdiff hPcal hP hQ'P hQQ'.symm hs hr hrP hu'
            exact ⟨sepInv u, ⟨Q', hu_excl⟩, fun hPu ↦ hQ'P.symm (hu_excl.eq_of_mem hP hPu.mem)⟩
      · have hs_excl := isPExclusive_of_sdiff_singleton hs hsP
        exact ⟨s, ⟨Q', hs_excl⟩, fun hPs ↦ hQ'P.symm (hs_excl.eq_of_mem hP hPs.mem)⟩
    · have hr_excl := isPExclusive_of_sdiff_singleton hr hrP
      exact ⟨r, ⟨Q, hr_excl⟩, fun hPr ↦ hQP.symm (hr_excl.eq_of_mem hP hPr.mem)⟩

/-- If `α` is non-empty and `Pcal` is a non-empty finite collection of consistent orientations of
a `Pcal`-submodular separation system, then at least one separation in `α` is exclusive for
`Pcal`. -/
theorem exists_isExclusive_of_nonempty [Nonempty α] {Pcal : Set (Set α)} (hfin : Pcal.Finite)
    (hne : Pcal.Nonempty) (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q)
    (hsub : IsPSubmodular Pcal) :
    ∃ a : α, IsExclusive Pcal a := by
  by_cases hcard : 2 ≤ Pcal.ncard
  · obtain ⟨P, hP⟩ := hne
    obtain ⟨a, hexcl, -⟩ := exists_not_isPExclusive_of_two_le hfin hPcal hsub hcard hP
    exact ⟨a, hexcl⟩
  · have hpos : 0 < Pcal.ncard := (Set.ncard_pos hfin).mpr hne
    have h1 : Pcal.ncard = 1 := by omega
    obtain ⟨P, rfl⟩ := Set.ncard_eq_one.mp h1
    obtain ⟨a⟩ := ‹Nonempty α›
    have horP : IsOrientation P := (hPcal P (Set.mem_singleton P)).1
    rw [isOrientation_def] at horP
    rcases horP.mem_or_sepInv_mem (Set.mem_univ a) with ha | hinv
    · exact ⟨a, P, Set.mem_singleton P, ha, fun Q hQ _ ↦ hQ⟩
    · exact ⟨sepInv a, P, Set.mem_singleton P, hinv, fun Q hQ _ ↦ hQ⟩

/-- Lemma 6: on a non-empty finite separation system `α`, if `Pcal` is a non-empty family of
consistent orientations such that `α` is `Pcal`-submodular, then `maxExclusiveSet Pcal P` is
non-empty for at least one `P ∈ Pcal`. -/
theorem exists_maxExclusiveSet_nonempty [Finite α] [Nonempty α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    (hne : Pcal.Nonempty) :
    ∃ P ∈ Pcal, (maxExclusiveSet Pcal P).Nonempty := by
  obtain ⟨a, P, hP_excl⟩ :=
    exists_isExclusive_of_nonempty (Set.toFinite Pcal) hne hPcal hsub
  obtain ⟨m, hm⟩ := (Set.toFinite {x : α | IsPExclusive Pcal P x}).exists_maximal ⟨a, hP_excl⟩
  exact ⟨P, hP_excl.mem_pcal, m, hm⟩

end NonEmptyMaxExclusive

/-! ### Relative Infima of $M_P$ (Lemma 8) -/

section MaxExclusiveInfimum
variable {α : Type*} [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]

private lemma exists_isGLB_finset_maxExclusiveSet {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    {P : Set α} (hP : P ∈ Pcal) (hQ : ∃ Q ∈ Pcal, Q ≠ P) :
    ∀ F : Finset α, F.Nonempty → (F : Set α) ⊆ maxExclusiveSet Pcal P →
      ∃ u : α, IsGLB (F : Set α) u ∧ IsPExclusive Pcal P u ∧
        ∀ t : UnorientedSep α, (∀ r ∈ (F : Set α), t.IsNested (UnorientedSep.mk r)) →
          t.IsNested (UnorientedSep.mk u) := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty => intro hne; exact (Finset.not_nonempty_empty hne).elim
  | @insert r F' _ ih =>
    intro _ hF_sub
    have hr_max : r ∈ maxExclusiveSet Pcal P :=
      hF_sub (Finset.mem_coe.mpr (Finset.mem_insert_self r F'))
    have hr_excl : IsPExclusive Pcal P r := IsPExclusive.of_mem_maxExclusiveSet hr_max
    rcases F'.eq_empty_or_nonempty with rfl | hF'_ne
    · exact ⟨r, by simp, hr_excl, fun t ht ↦ ht r (by simp)⟩
    · have hF'_sub : (F' : Set α) ⊆ maxExclusiveSet Pcal P := fun x hx ↦
        hF_sub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
      obtain ⟨s, hs_glb, hs_excl, hs_nest⟩ := ih hF'_ne hF'_sub
      obtain ⟨Q, hQ_mem, hQP⟩ := hQ
      obtain ⟨horQ, hconsQ⟩ := hPcal Q hQ_mem
      obtain ⟨horP, hconsP⟩ := hPcal P hP
      have hr_ne_inv : r ≠ sepInv r := hr_excl.ne_sepInv_of_exists_ne horQ hQ_mem hQP
      have hs_ne_inv : s ≠ sepInv s := hs_excl.ne_sepInv_of_exists_ne horQ hQ_mem hQP
      by_cases hmk : UnorientedSep.mk s = UnorientedSep.mk r
      · rcases UnorientedSep.mk_eq_iff.mp hmk with hsr_eq | hEq
        · cases hsr_eq
          refine ⟨r, ?_, hr_excl, fun t ht ↦ ht r (by simp)⟩
          rw [Finset.coe_insert]
          refine ⟨?_, ?_⟩
          · rintro x (hx_eq | hx)
            · rw [hx_eq]
            · exact hs_glb.1 hx
          · intro y hy
            exact hs_glb.2 fun x hx ↦ hy (Set.mem_insert_of_mem r hx)
        · rw [isOrientation_def] at horP
          exact (horP.not_mem_of_sepInv_mem hr_ne_inv (hEq ▸ hs_excl.mem) hr_excl.mem).elim
      · by_cases hnest_rs : AreNested r s
        · rcases areNested_iff.mp hnest_rs with hrs | hr_sinv | hsr | hrinv_s
          · refine ⟨r, ?_, hr_excl, fun t ht ↦ ht r (by simp)⟩
            rw [Finset.coe_insert]
            refine ⟨?_, ?_⟩
            · rintro x (hx_eq | hx)
              · rw [hx_eq]
              · exact hrs.trans (hs_glb.1 hx)
            · intro y hy
              exact hy (Set.mem_insert r _)
          · have hsinvQ : sepInv s ∈ Q := hs_excl.sepInv_mem_of_ne horQ hQ_mem hQP
            have hrinvQ : sepInv r ∈ Q := hr_excl.sepInv_mem_of_ne horQ hQ_mem hQP
            have hmk' := hconsQ.eq_mk_of_sepInv_le hrinvQ hsinvQ (by simpa using hr_sinv)
            rw [UnorientedSep.mk_sepInv, UnorientedSep.mk_sepInv] at hmk'
            exact (hmk hmk'.symm).elim
          · refine ⟨s, ?_, hs_excl, fun t ht ↦ hs_nest t fun x hx ↦
              ht x (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))⟩
            rw [Finset.coe_insert]
            refine ⟨?_, ?_⟩
            · rintro x (hx_eq | hx)
              · rw [hx_eq]; exact hsr
              · exact hs_glb.1 hx
            · intro y hy
              exact hs_glb.2 fun x hx ↦ hy (Set.mem_insert_of_mem r hx)
          · exact (hmk (hconsP.eq_mk_of_sepInv_le hs_excl.mem hr_excl.mem hrinv_s)).elim
        · have hcross : AreCrossing r s := areCrossing_iff.mpr hnest_rs
          rcases hsub hcross with ⟨v, hv⟩ | ⟨u, hu⟩
          · exfalso
            have hvP : v ∈ P := hv.mem hP hr_excl.mem hs_excl.mem
            have hrv : r ≤ v := hv.isLUB.1 (Set.mem_insert r {s})
            have hv_excl : IsPExclusive Pcal P v := hr_excl.of_le hPcal hvP hrv
            have hvr : v ≤ r := hr_max.2 hv_excl hrv
            have hsv : s ≤ v := hv.isLUB.1 (Set.mem_insert_of_mem r rfl)
            exact hnest_rs (areNested_iff.mpr (Or.inr (Or.inr (Or.inl (hsv.trans hvr)))))
          · refine ⟨u, ?_, ?_, ?_⟩
            · rw [Finset.coe_insert]
              refine ⟨?_, ?_⟩
              · rintro x (hx_eq | hx)
                · rw [hx_eq]; exact hu.isGLB.1 (Set.mem_insert r {s})
                · exact (hu.isGLB.1 (Set.mem_insert_of_mem r rfl)).trans (hs_glb.1 hx)
              · intro y hy
                refine hu.isGLB.2 ?_
                rintro x (hx_eq | hx)
                · rw [hx_eq]; exact hy (Set.mem_insert r _)
                · rcases Set.mem_singleton_iff.mp hx with rfl
                  exact hs_glb.2 fun z hz ↦ hy (Set.mem_insert_of_mem r hz)
            · have hur : u ≤ r := hu.isGLB.1 (Set.mem_insert r {s})
              have hus : u ≤ s := hu.isGLB.1 (Set.mem_insert_of_mem r rfl)
              have hu_ne_rinv : u ≠ sepInv r := by
                intro hEq
                have hsinv_le_r : sepInv s ≤ r := by
                  have h1 := sepInv_le_sepInv_iff.mpr hus
                  rwa [hEq, sepInv_idem] at h1
                exact hnest_rs (areNested_iff.mpr (Or.inr (Or.inr (Or.inr hsinv_le_r))))
              rw [isOrientation_def] at horP
              have huP : u ∈ P :=
                hconsP.mem_of_le_of_ne_sepInv horP (Set.mem_univ u) hr_excl.mem hur hu_ne_rinv
              refine ⟨hP, huP, fun Q'' hQ'' huQ'' ↦ ?_⟩
              by_contra hQ''P
              obtain ⟨horQ'', _⟩ := hPcal Q'' hQ''
              have hrinvQ'' : sepInv r ∈ Q'' := hr_excl.sepInv_mem_of_ne horQ'' hQ'' hQ''P
              have hsinvQ'' : sepInv s ∈ Q'' := hs_excl.sepInv_mem_of_ne horQ'' hQ'' hQ''P
              have huinvQ'' : sepInv u ∈ Q'' := hu.sepInv_mem hQ'' hrinvQ'' hsinvQ''
              have hu_ne_inv : u ≠ sepInv u := by
                intro hEq
                have hrinv_le_s : sepInv r ≤ s :=
                  (sepInv_le_sepInv_iff.mpr hur).trans (hEq.symm.trans_le hus)
                exact hnest_rs (areNested_iff.mpr (Or.inr (Or.inr (Or.inr
                  (sepInv_le_iff_le_sepInv.mp hrinv_le_s)))))
              rw [isOrientation_def] at horQ''
              exact horQ''.not_mem_of_sepInv_mem hu_ne_inv huinvQ'' huQ''
            · intro t ht
              have htr : t.IsNested (UnorientedSep.mk r) := ht r (by simp)
              have hts : t.IsNested (UnorientedSep.mk s) :=
                hs_nest t fun x hx ↦ ht x (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
              exact hcross.isNested_of_isGLB htr hts hu.isGLB

/-- Lemma 8: when `α` is finite, `Pcal` is a family of consistent orientations of a
`Pcal`-submodular system with at least one orientation distinct from `P`, and
`maxExclusiveSet Pcal P` is non-empty, `maxExclusiveSet Pcal P` has an infimum `s_P` in `α` that is
`P`-exclusive for `Pcal` and nested with every separation nested with `maxExclusiveSet Pcal P`. -/
theorem exists_isGLB_maxExclusiveSet [Finite α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    {P : Set α} (hP : P ∈ Pcal) (hQ : ∃ Q ∈ Pcal, Q ≠ P)
    (hne : (maxExclusiveSet Pcal P).Nonempty) :
    ∃ s_P : α, IsGLB (maxExclusiveSet Pcal P) s_P ∧ IsPExclusive Pcal P s_P ∧
      ∀ t : UnorientedSep α,
        (∀ r ∈ maxExclusiveSet Pcal P, t.IsNested (UnorientedSep.mk r)) →
          t.IsNested (UnorientedSep.mk s_P) := by
  classical
  have hfin : (maxExclusiveSet Pcal P).Finite := Set.toFinite _
  obtain ⟨u, hglb, hexcl, hnest⟩ := exists_isGLB_finset_maxExclusiveSet hPcal hsub hP hQ
    hfin.toFinset (Set.Finite.toFinset_nonempty hfin |>.mpr hne)
    (by simp)
  rw [Set.Finite.coe_toFinset] at hglb hnest
  exact ⟨u, hglb, hexcl, hnest⟩

omit [SepInvolution α] [IsOrderReversingInvolution α] in
/-- Canonical `P`-exclusive representative $\vec{s}_P = \inf M_P$ chosen as the unique greatest
lower bound of `maxExclusiveSet Pcal P` whenever `maxExclusiveSet Pcal P` is non-empty. -/
noncomputable def repSep (Pcal : Set (Set α)) (P : Set α)
    (hne : (maxExclusiveSet Pcal P).Nonempty) : α :=
  @dite α (∃ u : α, IsGLB (maxExclusiveSet Pcal P) u) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ hne.some)

omit [SepInvolution α] [IsOrderReversingInvolution α] in
private lemma repSep_eq_choose {Pcal : Set (Set α)} {P : Set α}
    (hne : (maxExclusiveSet Pcal P).Nonempty)
    (hex : ∃ u : α, IsGLB (maxExclusiveSet Pcal P) u) :
    repSep Pcal P hne = Classical.choose hex :=
  dite_eq_left_of_eq_true (eq_true hex)

/-- `repSep Pcal P hne` is the greatest lower bound of `maxExclusiveSet Pcal P`. -/
theorem repSep_isGLB [Finite α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    {P : Set α} (hP : P ∈ Pcal) (hQ : ∃ Q ∈ Pcal, Q ≠ P)
    (hne : (maxExclusiveSet Pcal P).Nonempty) :
    IsGLB (maxExclusiveSet Pcal P) (repSep Pcal P hne) := by
  have hex : ∃ u : α, IsGLB (maxExclusiveSet Pcal P) u := by
    obtain ⟨u, hglb, -, -⟩ := exists_isGLB_maxExclusiveSet hPcal hsub hP hQ hne
    exact ⟨u, hglb⟩
  rw [repSep_eq_choose hne hex]
  exact Classical.choose_spec hex

/-- `repSep Pcal P hne` is `P`-exclusive for `Pcal`. -/
theorem repSep_isPExclusive [Finite α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    {P : Set α} (hP : P ∈ Pcal) (hQ : ∃ Q ∈ Pcal, Q ≠ P)
    (hne : (maxExclusiveSet Pcal P).Nonempty) :
    IsPExclusive Pcal P (repSep Pcal P hne) := by
  obtain ⟨u, hglb, hexcl, -⟩ := exists_isGLB_maxExclusiveSet hPcal hsub hP hQ hne
  have hrep_glb := repSep_isGLB hPcal hsub hP hQ hne
  rwa [hrep_glb.unique hglb]

/-- Every unoriented separation `t` nested with `maxExclusiveSet Pcal P` is nested with
`UnorientedSep.mk (repSep Pcal P hne)`. -/
theorem repSep_isNested_of_forall_mem [Finite α] {Pcal : Set (Set α)}
    (hPcal : ∀ Q ∈ Pcal, IsOrientation Q ∧ IsConsistent Q) (hsub : IsPSubmodular Pcal)
    {P : Set α} (hP : P ∈ Pcal) (hQ : ∃ Q ∈ Pcal, Q ≠ P)
    (hne : (maxExclusiveSet Pcal P).Nonempty) {t : UnorientedSep α}
    (ht : ∀ r ∈ maxExclusiveSet Pcal P, t.IsNested (UnorientedSep.mk r)) :
    t.IsNested (UnorientedSep.mk (repSep Pcal P hne)) := by
  obtain ⟨u, hglb, -, hnest⟩ := exists_isGLB_maxExclusiveSet hPcal hsub hP hQ hne
  have hrep_glb := repSep_isGLB hPcal hsub hP hQ hne
  rw [hrep_glb.unique hglb]
  exact hnest t ht

end MaxExclusiveInfimum

section MaxExclusiveInfimumIso
variable {α β : Type*} [PartialOrder α] [SepInvolution α] [PartialOrder β] [SepInvolution β]

/-- Separation isomorphisms transport `repSep` equivariantly whenever `maxExclusiveSet Pcal P`
admits a greatest lower bound. -/
theorem SepIso.map_repSep (e : SepIso α β) (Pcal : Set (Set α)) (P : Set α)
    (hne : (maxExclusiveSet Pcal P).Nonempty)
    (hex : ∃ u : α, IsGLB (maxExclusiveSet Pcal P) u) :
    e (repSep Pcal P hne) =
      repSep ((fun Q ↦ e '' Q) '' Pcal) (e '' P)
        (by rw [SepIso.image_maxExclusiveSet]; exact hne.image e) := by
  have hglb1 : IsGLB (maxExclusiveSet Pcal P) (repSep Pcal P hne) := by
    rw [repSep_eq_choose hne hex]
    exact Classical.choose_spec hex
  have hglb_img : IsGLB (maxExclusiveSet ((fun Q ↦ e '' Q) '' Pcal) (e '' P))
      (e (repSep Pcal P hne)) := by
    rw [SepIso.image_maxExclusiveSet]
    exact e.isGLB_image_iff.mpr hglb1
  have hex2 : ∃ v : β, IsGLB (maxExclusiveSet ((fun Q ↦ e '' Q) '' Pcal) (e '' P)) v :=
    ⟨e (repSep Pcal P hne), hglb_img⟩
  have hglb2 : IsGLB (maxExclusiveSet ((fun Q ↦ e '' Q) '' Pcal) (e '' P))
      (repSep ((fun Q ↦ e '' Q) '' Pcal) (e '' P)
        (by rw [SepIso.image_maxExclusiveSet]; exact hne.image e)) := by
    rw [repSep_eq_choose _ hex2]
    exact Classical.choose_spec hex2
  exact hglb_img.unique hglb2

end MaxExclusiveInfimumIso

end Papers.arxiv_2009_02091
