module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio César Hernández Arzusa,
   "Pseudocompact and precompact subsemigroups of topological groups", arXiv:2012.10570v1,
   https://arxiv.org/abs/2012.10570 (2020-12-18).
   Original paper copyright (c) 2020 Julio César Hernández Arzusa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2012_10570.PrecompactSubsemigroups

import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
import Mathlib.Topology.Algebra.FilterBasis

/-!
# Pseudocompact Subsemigroups, Locally Compact Corollaries, and Rothman's Embedding

This module formalizes the pseudocompactness results and Rothman's embedding application from
Section 2 of Julio César Hernández Arzusa,
*Pseudocompact and precompact subsemigroups of topological groups* (`arXiv:2012.10570v1`).

## Main declarations

- `theorem_2810_isSubgroup_of_isPrecompactSet_isPseudocompact_admissible_normal`
  (Theorem 2.5): every nonempty precompact pseudocompact subsemigroup of a topological
  group containing an admissible normal subgroup is a subgroup.
- `prop_910_isSubgroup_of_isPrecompactSet_isPseudocompact_gdelta`
  (Proposition 2.6): every precompact pseudocompact subsemigroup containing a $G_\delta$
  set $P$ with $1 \in P$ is a subgroup.
- `theorem_2910_isClosed_subgroup_of_isOpen_isPseudocompact_submonoid`
  (Theorem 2.7): every open pseudocompact submonoid of a topological group is a
  precompact closed subgroup.
- `coro_1010_isCompact_subgroup_of_locallyCompact_isOpen_isPseudocompact_submonoid`
  (Corollary 2.8): every open pseudocompact submonoid of a locally compact topological
  group is a compact subgroup.
- `Papers.«arxiv-2012.10570».theorem_2910_from_2012` (line 158): direct deduction of Theorem
  2.7 from Theorem 2.10 and Lemma 2.2.
- `Papers.«arxiv-2012.10570».rothman_embedding_of_comm_cancellative` and
  `Papers.«arxiv-2012.10570».cor_132_isGroup_of_comm_cancellative_isPseudocompact` (line 132):
  Rothman's open topological embedding of a commutative cancellative $T_2$ topological semigroup
  with open shifts and continuous division into a $T_2$ topological group, and the consequence
  that if it is additionally pseudocompact then it is a topological group.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.10570v1`), Section 2:
- Theorem 2.5 (lines 109–113)
- Proposition 2.6 (lines 116–121)
- Theorem 2.7 (lines 125–130)
- Rothman embedding and pseudocompact topological group consequence (line 132)
- Corollary 2.8 (lines 136–141)
- Alternative deduction of Theorem 2.7 from Theorem 2.10 (line 158)

## Formalization notes

See `README.md#formalization-notes` and `WitnessesAndErrata.lean` regarding the proof-step
claim on line 112 that $G/N$ has a countable base (it is $\overline{S}/N$ that is compact and
metrizable, which suffices for the proof).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped Pointwise

namespace Papers.arxiv_2012_10570

section PseudocompactSubsemigroups

private lemma isSubgroup_of_isCompact_subsemigroup {Q : Type*} [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [T2Space Q] (A : Subsemigroup Q) (hne : (A : Set Q).Nonempty)
    (hcomp : IsCompact (A : Set Q)) : ∃ H : Subgroup Q, (H : Set Q) = A := by
  obtain ⟨H, hH_coe, -, -⟩ :=
    prop_8102_topologicalClosure_subgroup_of_isPrecompactSet A hne
      (IsCompact.isPrecompactSet hcomp)
  rw [hcomp.isClosed.closure_eq] at hH_coe
  exact ⟨H, hH_coe⟩

/-- Every nonempty precompact pseudocompact subsemigroup of a topological group $G$ containing an
admissible normal subgroup of $G$ is a subgroup of $G$. -/
theorem theorem_2810_isSubgroup_of_isPrecompactSet_isPseudocompact_admissible_normal
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (S : Subsemigroup G) (hne : (S : Set G).Nonempty)
    (hpre : IsPrecompactSet (S : Set G)) [IsPseudocompact (S : Set G)]
    (hadm : ∃ N : Subgroup G, N.Normal ∧ IsAdmissibleSubgroup N ∧
      (N : Set G) ⊆ S) :
    ∃ H : Subgroup G, (H : Set G) = S := by
  obtain ⟨N, _hN_norm, hN_adm, hNS⟩ := hadm
  obtain ⟨H₀, hH₀_coe, -, -⟩ :=
    prop_8102_topologicalClosure_subgroup_of_isPrecompactSet S hne hpre
  have hclS_ps : IsPseudocompact (closure (S : Set G)) := IsPseudocompact.closure
  let eH₀ : H₀ ≃ₜ closure (S : Set G) :=
    { toFun := fun x ↦ ⟨x.1, show x.1 ∈ closure (S : Set G) from hH₀_coe ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, show x.1 ∈ (H₀ : Set G) from hH₀_coe.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hH₀_ps : IsPseudocompact H₀ := (Homeomorph.isPseudocompact_iff eH₀).mpr hclS_ps
  let N₀ : Subgroup H₀ := N.subgroupOf H₀
  have hN₀_normal : N₀.Normal := Subgroup.normal_subgroupOf
  have hN_closed : IsClosed (N : Set G) := hN_adm.isClosed
  have hN₀_closed : IsClosed (N₀ : Set H₀) := hN_closed.preimage continuous_subtype_val
  let Q := H₀ ⧸ N₀
  let π : H₀ →* Q := QuotientGroup.mk' N₀
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N₀
  have hQ_ps : IsPseudocompact Q :=
    @IsPseudocompact.of_continuous_surjective H₀ Q _ _ hH₀_ps π hπ_cont hπ_surj
  obtain ⟨U, hU_prop, hN_eq⟩ := isAdmissibleSubgroup_iff.mp hN_adm
  have hU_anti : Antitone U := by
    refine antitone_nat_of_succ_le fun n x hx ↦ ?_
    have h1 : (1 : G) ∈ U (n + 1) := mem_of_mem_nhds (hU_prop (n + 1)).1
    exact (hU_prop n).2.2 ⟨1, h1, x, hx, one_mul x⟩
  let B : ℕ → Set Q := fun n ↦ π '' (Subtype.val ⁻¹' interior (U (3 * n + 1)))
  have h1_intU : ∀ k : ℕ, (1 : G) ∈ interior (U k) := fun k ↦
    mem_interior_iff_mem_nhds.mpr (hU_prop k).1
  have hB_open : ∀ n : ℕ, IsOpen (B n) := fun n ↦
    QuotientGroup.isOpenQuotientMap_mk.isOpenMap _
      (isOpen_interior.preimage continuous_subtype_val)
  have h1B : ∀ n : ℕ, (1 : Q) ∈ B n := fun n ↦
    ⟨1, h1_intU (3 * n + 1), map_one π⟩
  have hB_anti : Antitone B := antitone_nat_of_succ_le fun n q ⟨x, hx, hxq⟩ ↦ by
    refine ⟨x, interior_mono (hU_anti (by omega : 3 * n + 1 ≤ 3 * (n + 1) + 1)) hx, hxq⟩
  have hU_succ_sub_int : ∀ k : ℕ, U (k + 1) ⊆ interior (U k) := fun k x hx ↦ by
    refine mem_interior_iff_mem_nhds.mpr ?_
    have hmul : (fun y : G ↦ x⁻¹ * y) ⁻¹' U (k + 1) = x • U (k + 1) := by
      ext y
      simp only [mem_preimage, mem_smul_set, smul_eq_mul]
      exact ⟨fun h ↦ ⟨x⁻¹ * y, h, mul_inv_cancel_left x y⟩,
        fun ⟨u, hu, hxu⟩ ↦ by simpa [← hxu] using hu⟩
    have hxU_nhds : x • U (k + 1) ∈ 𝓝 x := by
      rw [← hmul]
      exact (continuous_const_mul x⁻¹).continuousAt.preimage_mem_nhds
        (by simpa using (hU_prop (k + 1)).1)
    refine Filter.mem_of_superset hxU_nhds fun y ⟨u, hu, hy⟩ ↦ ?_
    rw [← hy]
    exact (hU_prop k).2.2 ⟨x, hx, u, hu, rfl⟩
  have hB_cl_sub : ∀ n : ℕ, closure (B (n + 1)) ⊆ B n := fun n q hq ↦ by
    obtain ⟨h, rfl⟩ := hπ_surj q
    have hnbhd : (π h • B (n + 1)) ∈ 𝓝 (π h) :=
      ((hB_open (n + 1)).smul (π h)).mem_nhds ⟨1, h1B (n + 1), mul_one (π h)⟩
    obtain ⟨z, ⟨x₁, hx₁, hzx₁⟩, ⟨a₂, ha₂, hza₂⟩⟩ :=
      mem_closure_iff_nhds.mp hq (π h • B (n + 1)) hnbhd
    rcases hx₁ with ⟨a₁, ha₁, rfl⟩
    have hπ_eq : π (h * a₁) = π a₂ := by
      have : π h * π a₁ = z := hzx₁
      rw [map_mul, this, ← hza₂]
    have hker : h * a₁ * a₂⁻¹ ∈ N₀ := by
      rw [← QuotientGroup.eq_one_iff]
      change π (h * a₁ * a₂⁻¹) = 1
      rw [map_mul, map_inv, hπ_eq, mul_inv_cancel]
    have hker_N : (h : G) * a₁.1 * a₂.1⁻¹ ∈ N := hker
    have hker_U : (h : G) * a₁.1 * a₂.1⁻¹ ∈ U (3 * n + 4) := by
      have : (h : G) * a₁.1 * a₂.1⁻¹ ∈ (N : Set G) := hker_N
      rw [hN_eq] at this
      exact mem_iInter.mp this (3 * n + 4)
    have ha₁U : a₁.1 ∈ U (3 * n + 4) := interior_subset ha₁
    have ha₂U : a₂.1 ∈ U (3 * n + 4) := interior_subset ha₂
    have ha₁invU : a₁.1⁻¹ ∈ U (3 * n + 4) := by
      rw [← (hU_prop (3 * n + 4)).2.1, Set.mem_inv, inv_inv]
      exact ha₁U
    have ha_prod : a₂.1 * a₁.1⁻¹ ∈ U (3 * n + 3) :=
      (hU_prop (3 * n + 3)).2.2 ⟨a₂.1, ha₂U, a₁.1⁻¹, ha₁invU, rfl⟩
    have hker_U3 : (h : G) * a₁.1 * a₂.1⁻¹ ∈ U (3 * n + 3) :=
      hU_anti (Nat.le_succ (3 * n + 3)) hker_U
    have hh_U2 : (h : G) ∈ U (3 * n + 2) := by
      have heq : (h : G) = ((h : G) * a₁.1 * a₂.1⁻¹) * (a₂.1 * a₁.1⁻¹) := by group
      rw [heq]
      exact (hU_prop (3 * n + 2)).2.2 ⟨_, hker_U3, _, ha_prod, rfl⟩
    exact ⟨h, hU_succ_sub_int (3 * n + 1) hh_U2, rfl⟩
  have hB_iInter : (⋂ n : ℕ, B n) = {(1 : Q)} := by
    ext q
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro hq
      obtain ⟨h, rfl⟩ := hπ_surj q
      have hh_N : h ∈ N₀ := by
        change (h : G) ∈ (N : Set G)
        rw [hN_eq, mem_iInter]
        intro m
        obtain ⟨x, hx, hxh⟩ := hq m
        have hx_ker : h * x⁻¹ ∈ N₀ := by
          rw [← QuotientGroup.eq_one_iff]
          change π (h * x⁻¹) = 1
          rw [map_mul, map_inv, hxh, mul_inv_cancel]
        have hx_N : (h : G) * x.1⁻¹ ∈ (N : Set G) := hx_ker
        have hx_Um1 : (h : G) * x.1⁻¹ ∈ U (3 * m + 1) := by
          rw [hN_eq] at hx_N
          exact mem_iInter.mp hx_N (3 * m + 1)
        have hxU : x.1 ∈ U (3 * m + 1) := interior_subset hx
        have hh_U : (h : G) ∈ U (3 * m) := by
          have heq : (h : G) = ((h : G) * x.1⁻¹) * x.1 := by group
          rw [heq]
          exact (hU_prop (3 * m)).2.2 ⟨_, hx_Um1, _, hxU, rfl⟩
        exact hU_anti (by omega : m ≤ 3 * m) hh_U
      exact (QuotientGroup.eq_one_iff h).mpr hh_N
    · rintro rfl n
      exact h1B n
  have hQ_basis : (𝓝 (1 : Q)).HasBasis (fun _ : ℕ ↦ True) B := by
    refine ⟨fun W ↦ ⟨fun hW ↦ ?_, fun ⟨n, _, hnW⟩ ↦
      Filter.mem_of_superset ((hB_open n).mem_nhds (h1B n)) hnW⟩⟩
    obtain ⟨F, hF_nhds, hF_closed, hFW⟩ := exists_mem_nhds_isClosed_subset hW
    let W₀ : Set Q := interior F
    have hW₀_open : IsOpen W₀ := isOpen_interior
    have h1W₀ : (1 : Q) ∈ W₀ := mem_interior_iff_mem_nhds.mpr hF_nhds
    have hclW₀_sub : closure W₀ ⊆ W :=
      (closure_minimal interior_subset hF_closed).trans hFW
    by_contra! hnot
    let V : ℕ → Set Q := fun n ↦ B n \ closure W₀
    have hV_open : ∀ n, IsOpen (V n) := fun n ↦ (hB_open n).sdiff isClosed_closure
    have hV_ne : ∀ n, (V n).Nonempty := fun n ↦ by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hnot n trivial (hempty.trans hclW₀_sub)
    have hV_anti : Antitone V := fun m n hmn ↦
      Set.sdiff_subset_sdiff_left (hB_anti hmn)
    have hne_inter : (⋂ n : ℕ, closure (V n)).Nonempty := by
      have hQ_fc_space : FeeblyCompactSpace Q :=
        @FeeblyCompactSpace.of_isPseudocompact Q _ inferInstance hQ_ps
      exact (feeblyCompactSpace_iff_antitone_open_closure_nonempty.mp hQ_fc_space)
        V hV_open hV_ne hV_anti
    obtain ⟨z, hz⟩ := hne_inter
    have hz_B : z ∈ ⋂ n : ℕ, B n := by
      refine mem_iInter.mpr fun n ↦ ?_
      have hz_n1 : z ∈ closure (V (n + 1)) := mem_iInter.mp hz (n + 1)
      exact hB_cl_sub n (closure_mono Set.sdiff_subset hz_n1)
    have hz1 : z = 1 := by simpa [hB_iInter] using hz_B
    have hz_compl : z ∈ (W₀)ᶜ := by
      have hz0 : z ∈ closure (V 0) := mem_iInter.mp hz 0
      have hsub_compl : V 0 ⊆ (W₀)ᶜ := fun x hx hxW₀ ↦ hx.2 (subset_closure hxW₀)
      exact closure_minimal hsub_compl hW₀_open.isClosed_compl hz0
    exact hz_compl (hz1 ▸ h1W₀)
  have hQ_fc : FirstCountableTopology Q := by
    refine ⟨fun q ↦ ?_⟩
    have hq_eq : (Homeomorph.mulLeft q) 1 = q := mul_one q
    rw [← hq_eq, ← (Homeomorph.mulLeft q).map_nhds_eq 1]
    exact (hQ_basis.map (Homeomorph.mulLeft q)).isCountablyGenerated
  have hQ_met : MetrizableSpace Q :=
    TopologicalGroup.metrizableSpace_of_firstCountableTopology
  have hQ_comp : CompactSpace Q := IsPseudocompact.compactSpace_of_metrizableSpace
  let S₀ : Subsemigroup H₀ :=
    { carrier := Subtype.val ⁻¹' (S : Set G)
      mul_mem' := fun {a b} ha hb ↦ S.mul_mem ha hb }
  have hS₀_ne : (S₀ : Set H₀).Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hne
    exact ⟨⟨s₀, show s₀ ∈ (H₀ : Set G) from hH₀_coe.symm ▸ subset_closure hs₀⟩, hs₀⟩
  let eS : (S : Set G) ≃ₜ (S₀ : Set H₀) :=
    { toFun := fun x ↦ ⟨⟨x.1, show x.1 ∈ (H₀ : Set G) from hH₀_coe.symm ▸ subset_closure x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hS₀_ps : IsPseudocompact (S₀ : Set H₀) :=
    (Homeomorph.isPseudocompact_iff eS).mp inferInstance
  let SQ : Subsemigroup Q := S₀.map π
  have hSQ_ps : IsPseudocompact (SQ : Set Q) := by
    have himg : (SQ : Set Q) = π '' (S₀ : Set H₀) := rfl
    rw [himg]
    exact @IsPseudocompact.image H₀ Q _ _ (S₀ : Set H₀) hS₀_ps π hπ_cont.continuousOn
  have hSQ_comp_sp : CompactSpace (SQ : Set Q) :=
    @IsPseudocompact.compactSpace_of_metrizableSpace (SQ : Set Q) _ inferInstance hSQ_ps
  have hSQ_comp : IsCompact (SQ : Set Q) := isCompact_iff_compactSpace.mpr hSQ_comp_sp
  have hSQ_ne : (SQ : Set Q).Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hS₀_ne
    exact ⟨π s₀, s₀, hs₀, rfl⟩
  obtain ⟨HQ, hHQ⟩ := isSubgroup_of_isCompact_subsemigroup SQ hSQ_ne hSQ_comp
  have h1S : (1 : G) ∈ S := hNS N.one_mem
  have hS_inv : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx ↦ by
    let x₀ : H₀ := ⟨x, show x ∈ (H₀ : Set G) from hH₀_coe.symm ▸ subset_closure hx⟩
    have hx₀_SQ : π x₀ ∈ (HQ : Set Q) := hHQ.symm ▸ ⟨x₀, hx, rfl⟩
    have hx₀_inv_SQ : (π x₀)⁻¹ ∈ SQ := by
      change (π x₀)⁻¹ ∈ (SQ : Set Q)
      rw [← hHQ]
      exact HQ.inv_mem hx₀_SQ
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := hx₀_inv_SQ
    have hs₀_eq' : π s₀ = (π x₀)⁻¹ := hs₀_eq
    have hker : s₀⁻¹ * x₀⁻¹ ∈ N₀ := by
      rw [← QuotientGroup.eq_one_iff]
      change π (s₀⁻¹ * x₀⁻¹) = 1
      rw [map_mul, map_inv, map_inv, hs₀_eq', inv_inv, mul_inv_cancel]
    have hker_N : s₀.1⁻¹ * x⁻¹ ∈ N := hker
    have hx_eq : x⁻¹ = s₀.1 * (s₀.1⁻¹ * x⁻¹) := by group
    rw [hx_eq]
    exact S.mul_mem hs₀ (hNS hker_N)
  exact (Subsemigroup.isSubgroup_iff S).mpr ⟨h1S, hS_inv⟩

private structure ConjInvOpenNhd (H₀ : Type*) [Group H₀] [TopologicalSpace H₀] where
  carrier : Set H₀
  isOpen' : IsOpen carrier
  one_mem' : (1 : H₀) ∈ carrier
  symm' : carrier⁻¹ = carrier
  conj' : ∀ g : H₀, (fun x : H₀ ↦ g * x * g⁻¹) '' carrier = carrier

/-- Let $G$ be a topological group and let $P \subseteq G$ be a $G_\delta$ set containing
$1$. Then any precompact pseudocompact subsemigroup of $G$ containing $P$ is a subgroup of $G$. -/
theorem prop_910_isSubgroup_of_isPrecompactSet_isPseudocompact_gdelta
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Set G} (hPgdelta : IsGδ P) (h1P : (1 : G) ∈ P) (S : Subsemigroup G) (hPS : P ⊆ S)
    (hpre : IsPrecompactSet (S : Set G)) [IsPseudocompact (S : Set G)] :
    ∃ H : Subgroup G, (H : Set G) = S := by
  have hne : (S : Set G).Nonempty := ⟨1, hPS h1P⟩
  obtain ⟨H₀, hH₀_coe, _hH₀_set, hH₀_pre⟩ :=
    prop_8102_topologicalClosure_subgroup_of_isPrecompactSet S hne hpre
  let P₀ : Set H₀ := Subtype.val ⁻¹' P
  have hP₀_gdelta : IsGδ P₀ := hPgdelta.preimage continuous_subtype_val
  obtain ⟨O, hO_open, hP₀_eq⟩ := isGδ_iff_eq_iInter_nat.mp hP₀_gdelta
  have h1O : ∀ n : ℕ, (1 : H₀) ∈ O n := fun n ↦
    mem_iInter.mp (hP₀_eq ▸ (show (1 : H₀) ∈ P₀ from h1P)) n
  have hH₀_univ : IsPrecompactSet (Set.univ : Set H₀) := by
    have htop := (isPrecompactSet_subgroup_iff_isPrecompact (⊤ : Subgroup H₀)).mpr
      (hH₀_pre.subgroup ⊤)
    simpa using htop
  have hconj_open_nhd : ∀ U : Set H₀, IsOpen U → (1 : H₀) ∈ U →
      ∃ V : ConjInvOpenNhd H₀, V.carrier ⊆ U := by
    intro U hUo h1U
    obtain ⟨W, hW_nhds, hW_conj⟩ :=
      lemma_143_exists_nhds_one_conj_subset_of_isPrecompactSet hH₀_univ (hUo.mem_nhds h1U)
    obtain ⟨W₀, hW₀W, hW₀o, h1W₀⟩ := mem_nhds_iff.mp hW_nhds
    let W₁ : Set H₀ := W₀ ∩ W₀⁻¹
    have hW₁o : IsOpen W₁ := hW₀o.inter hW₀o.inv
    have h1W₁ : (1 : H₀) ∈ W₁ := ⟨h1W₀, by simpa using h1W₀⟩
    let V : Set H₀ := ⋃ g : H₀, (fun x : H₀ ↦ g * x * g⁻¹) '' W₁
    have hV_open : IsOpen V := isOpen_iUnion fun g ↦ by
      have himg : (fun x : H₀ ↦ g * x * g⁻¹) '' W₁ =
          (Homeomorph.mulRight g⁻¹) '' ((Homeomorph.mulLeft g) '' W₁) := by
        ext y
        simp only [mem_image, Homeomorph.coe_mulRight, Homeomorph.coe_mulLeft]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨g * x, ⟨x, hx, rfl⟩, hxy⟩,
          fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
      rw [himg]
      exact (Homeomorph.mulRight g⁻¹).isOpenMap _ ((Homeomorph.mulLeft g).isOpenMap _ hW₁o)
    refine ⟨{
      carrier := V
      isOpen' := hV_open
      one_mem' := mem_iUnion.mpr ⟨1, 1, h1W₁, by simp⟩
      symm' := by
        ext x
        simp only [V, Set.mem_inv, mem_iUnion, mem_image]
        constructor
        · rintro ⟨g, w, hw, hgw⟩
          refine ⟨g, w⁻¹, ⟨by simpa using hw.2, by simpa using hw.1⟩, ?_⟩
          rw [← inv_inv x, ← hgw]
          group
        · rintro ⟨g, w, hw, hgw⟩
          refine ⟨g, w⁻¹, ⟨by simpa using hw.2, by simpa using hw.1⟩, ?_⟩
          rw [← inv_inv x, ← hgw]
          group
      conj' := fun g ↦ by
        ext y
        simp only [V, mem_image, mem_iUnion]
        constructor
        · rintro ⟨x, ⟨k, w, hw, rfl⟩, rfl⟩
          exact ⟨g * k, w, hw, by group⟩
        · rintro ⟨k, w, hw, rfl⟩
          refine ⟨(g⁻¹ * k) * w * (g⁻¹ * k)⁻¹, ⟨g⁻¹ * k, w, hw, rfl⟩, by group⟩ }, ?_⟩
    rintro _ ⟨_, ⟨g, rfl⟩, w, hw, rfl⟩
    exact hW_conj g trivial w (hW₀W hw.1)
  let seq0 := hconj_open_nhd (O 0) (hO_open 0) (h1O 0)
  let stepNext : ∀ n : ℕ, { V : ConjInvOpenNhd H₀ // V.carrier ⊆ O n } →
      { V : ConjInvOpenNhd H₀ // V.carrier ⊆ O (n + 1) } := fun n ⟨Vn, _⟩ ↦
    let hmul := exists_open_nhds_one_mul_subset
      ((Vn.isOpen'.inter (hO_open (n + 1))).mem_nhds ⟨Vn.one_mem', h1O (n + 1)⟩)
    let W := hmul.choose
    let hW := hmul.choose_spec
    let hsubW : W ⊆ O (n + 1) := fun w hw ↦
      (mul_one w ▸ hW.2.2 (Set.mul_mem_mul hw hW.2.1)).2
    let hex := hconj_open_nhd W hW.1 hW.2.1
    ⟨hex.choose, hex.choose_spec.trans hsubW⟩
  let seq : ∀ n : ℕ, { V : ConjInvOpenNhd H₀ // V.carrier ⊆ O n } :=
    Nat.rec ⟨seq0.choose, seq0.choose_spec⟩ stepNext
  have hseq_mul : ∀ n : ℕ, (seq (n + 1)).1.carrier * (seq (n + 1)).1.carrier ⊆
      (seq n).1.carrier := fun n ↦ by
    change ((stepNext n (seq n)).1.carrier) * ((stepNext n (seq n)).1.carrier) ⊆
      (seq n).1.carrier
    let hmul := exists_open_nhds_one_mul_subset
      (((seq n).1.isOpen'.inter (hO_open (n + 1))).mem_nhds ⟨(seq n).1.one_mem', h1O (n + 1)⟩)
    have hsubW := (hconj_open_nhd hmul.choose hmul.choose_spec.1 hmul.choose_spec.2.1).choose_spec
    exact (Set.mul_subset_mul hsubW hsubW).trans (hmul.choose_spec.2.2.trans inter_subset_left)
  let N₀ : Subgroup H₀ :=
    { carrier := ⋂ n : ℕ, (seq n).1.carrier
      one_mem' := mem_iInter.mpr fun n ↦ (seq n).1.one_mem'
      mul_mem' := fun {a b} ha hb ↦ mem_iInter.mpr fun n ↦
        hseq_mul n (Set.mul_mem_mul (mem_iInter.mp ha (n + 1)) (mem_iInter.mp hb (n + 1)))
      inv_mem' := fun {a} ha ↦ mem_iInter.mpr fun n ↦ by
        rw [← (seq n).1.symm', Set.mem_inv, inv_inv]
        exact mem_iInter.mp ha n }
  have hN₀_norm : N₀.Normal := ⟨fun x hx g ↦ mem_iInter.mpr fun n ↦ by
    have heq := (seq n).1.conj' g
    rw [← heq]
    exact ⟨x, mem_iInter.mp hx n, rfl⟩⟩
  have hN₀_adm : IsAdmissibleSubgroup N₀ :=
    isAdmissibleSubgroup_iff.mpr
      ⟨fun n ↦ (seq n).1.carrier, fun n ↦
        ⟨(seq n).1.isOpen'.mem_nhds (seq n).1.one_mem', (seq n).1.symm', hseq_mul n⟩, rfl⟩
  let S₀ : Subsemigroup H₀ :=
    { carrier := Subtype.val ⁻¹' (S : Set G)
      mul_mem' := fun {a b} ha hb ↦ S.mul_mem ha hb }
  have hN₀_sub_S₀ : (N₀ : Set H₀) ⊆ S₀ := fun x hx ↦ by
    have hxP₀ : x ∈ P₀ := by
      rw [hP₀_eq, mem_iInter]
      exact fun n ↦ (seq n).2 (mem_iInter.mp hx n)
    exact hPS hxP₀
  have hS₀_ne : (S₀ : Set H₀).Nonempty := ⟨1, hPS h1P⟩
  have hS₀_pre : IsPrecompactSet (S₀ : Set H₀) :=
    hH₀_univ.mono (Set.subset_univ _)
  let eS : (S : Set G) ≃ₜ (S₀ : Set H₀) :=
    { toFun := fun x ↦ ⟨⟨x.1, show x.1 ∈ (H₀ : Set G) from hH₀_coe.symm ▸ subset_closure x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hS₀_ps : IsPseudocompact (S₀ : Set H₀) :=
    (Homeomorph.isPseudocompact_iff eS).mp inferInstance
  obtain ⟨K₀, hK₀⟩ :=
    theorem_2810_isSubgroup_of_isPrecompactSet_isPseudocompact_admissible_normal
      S₀ hS₀_ne hS₀_pre ⟨N₀, hN₀_norm, hN₀_adm, hN₀_sub_S₀⟩
  have h1S : (1 : G) ∈ S := hPS h1P
  have hS_inv : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx ↦ by
    let x₀ : H₀ := ⟨x, show x ∈ (H₀ : Set G) from hH₀_coe.symm ▸ subset_closure hx⟩
    have hx₀_K₀ : x₀ ∈ K₀ := by
      change x₀ ∈ (K₀ : Set H₀)
      rw [hK₀]
      exact hx
    have hx₀_inv_S₀ : x₀⁻¹ ∈ (S₀ : Set H₀) := by
      rw [← hK₀]
      exact K₀.inv_mem hx₀_K₀
    exact hx₀_inv_S₀
  exact (Subsemigroup.isSubgroup_iff S).mpr ⟨h1S, hS_inv⟩

/-- Every open pseudocompact submonoid of a topological group $G$ is a precompact closed
subgroup of $G$. -/
theorem theorem_2910_isClosed_subgroup_of_isOpen_isPseudocompact_submonoid
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (S : Submonoid G) (hopen : IsOpen (S : Set G)) [IsPseudocompact (S : Set G)] :
    (∃ H : Subgroup G, (H : Set G) = S) ∧ IsClosed (S : Set G) ∧
      IsPrecompactSet (S : Set G) := by
  have hpre : IsPrecompactSet (S : Set G) :=
    lemma_810_isPrecompactSet_of_isOpen_isPseudocompact_submonoid S hopen
  obtain ⟨H, hH⟩ := prop_910_isSubgroup_of_isPrecompactSet_isPseudocompact_gdelta
    hopen.isGδ S.one_mem S.toSubsemigroup Subset.rfl hpre
  exact ⟨⟨H, hH⟩, hH ▸ H.isClosed_of_isOpen (hH.symm ▸ hopen), hpre⟩

/-- Alternative deduction of the closed-subgroup conclusion for open pseudocompact submonoids
directly from the open precompact subsemigroup theorem. -/
theorem theorem_2910_from_2012
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (S : Submonoid G) (hopen : IsOpen (S : Set G)) [IsPseudocompact (S : Set G)] :
    (∃ H : Subgroup G, (H : Set G) = S) ∧ IsClosed (S : Set G) :=
  theorem_2012_isClosed_subgroup_of_isOpen_isPrecompactSet_subsemigroup S.toSubsemigroup
    ⟨1, S.one_mem⟩ hopen
    (lemma_810_isPrecompactSet_of_isOpen_isPseudocompact_submonoid S hopen)

/-- Every open pseudocompact submonoid of a locally compact topological group $G$ is a compact
subgroup of $G$. -/
theorem coro_1010_isCompact_subgroup_of_locallyCompact_isOpen_isPseudocompact_submonoid
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (S : Submonoid G) (hopen : IsOpen (S : Set G))
    [IsPseudocompact (S : Set G)] :
    (∃ H : Subgroup G, (H : Set G) = S) ∧ IsCompact (S : Set G) := by
  obtain ⟨⟨H, hH⟩, hclosed, hpre⟩ :=
    theorem_2910_isClosed_subgroup_of_isOpen_isPseudocompact_submonoid S hopen
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨F, hFL, _⟩ := (isPrecompactSet_iff.mp hpre) K hK_nhds
  have hFK_comp : IsCompact ((F : Set G) * K) := by
    rw [← Set.iUnion_mul_left_image]
    exact F.finite_toSet.isCompact_biUnion fun f _ ↦
      hK_comp.image (continuous_const_mul f)
  exact ⟨⟨H, hH⟩, hFK_comp.of_isClosed_subset hclosed hFL⟩

end PseudocompactSubsemigroups

section RothmanEmbedding

universe u

private def fracSetoid (S : Type u) [CommSemigroup S] [IsCancelMul S] : Setoid (S × S) where
  r x y := x.1 * y.2 = y.1 * x.2
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun {x y z} hxy hyz ↦ by
        apply mul_right_cancel (b := y.2)
        calc (x.1 * z.2) * y.2 = (x.1 * y.2) * z.2 := by
              rw [mul_assoc, mul_comm z.2 y.2, ← mul_assoc]
          _ = (y.1 * x.2) * z.2 := by rw [hxy]
          _ = (y.1 * z.2) * x.2 := by rw [mul_assoc, mul_comm x.2 z.2, ← mul_assoc]
          _ = (z.1 * y.2) * x.2 := by rw [hyz]
          _ = (z.1 * x.2) * y.2 := by rw [mul_assoc, mul_comm y.2 x.2, ← mul_assoc] }

private def FracGroup (S : Type u) [CommSemigroup S] [IsCancelMul S] : Type u :=
  Quotient (fracSetoid S)

@[instance_reducible]
private noncomputable def fracCommGroup (S : Type u) [CommSemigroup S] [IsCancelMul S]
    [Nonempty S] : CommGroup (FracGroup S) :=
  let s₀ : S := Classical.arbitrary S
  { mul := Quotient.map₂ (fun x y ↦ (x.1 * y.1, x.2 * y.2)) fun x₁ x₂ hx y₁ y₂ hy ↦ by
      change (x₁.1 * y₁.1) * (x₂.2 * y₂.2) = (x₂.1 * y₂.1) * (x₁.2 * y₁.2)
      have hx' : x₁.1 * x₂.2 = x₂.1 * x₁.2 := hx
      have hy' : y₁.1 * y₂.2 = y₂.1 * y₁.2 := hy
      calc (x₁.1 * y₁.1) * (x₂.2 * y₂.2) = (x₁.1 * x₂.2) * (y₁.1 * y₂.2) := by ac_rfl
        _ = (x₂.1 * x₁.2) * (y₂.1 * y₁.2) := by rw [hx', hy']
        _ = (x₂.1 * y₂.1) * (x₁.2 * y₁.2) := by ac_rfl
    one := Quotient.mk (fracSetoid S) (s₀, s₀)
    inv := Quotient.map (fun x ↦ (x.2, x.1)) fun x y h ↦ by
      change x.2 * y.1 = y.2 * x.1
      have h' : x.1 * y.2 = y.1 * x.2 := h
      rw [mul_comm x.2 y.1, mul_comm y.2 x.1, h'.symm]
    mul_assoc := fun a b c ↦ Quotient.inductionOn₃ a b c fun x y z ↦ Quotient.sound (by
      change ((x.1 * y.1) * z.1) * (x.2 * (y.2 * z.2)) =
        (x.1 * (y.1 * z.1)) * ((x.2 * y.2) * z.2)
      ac_rfl)
    one_mul := fun a ↦ Quotient.inductionOn a fun x ↦ Quotient.sound (by
      change (s₀ * x.1) * x.2 = x.1 * (s₀ * x.2)
      ac_rfl)
    mul_one := fun a ↦ Quotient.inductionOn a fun x ↦ Quotient.sound (by
      change (x.1 * s₀) * x.2 = x.1 * (x.2 * s₀)
      ac_rfl)
    inv_mul_cancel := fun a ↦ Quotient.inductionOn a fun x ↦ Quotient.sound (by
      change (x.2 * x.1) * s₀ = s₀ * (x.1 * x.2)
      ac_rfl)
    mul_comm := fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound (by
      change (x.1 * y.1) * (y.2 * x.2) = (y.1 * x.1) * (x.2 * y.2)
      ac_rfl) }

private noncomputable def fracEmb {S : Type u} [CommSemigroup S] [IsCancelMul S]
    (s₀ : S) (s : S) : @FracGroup S _ _ :=
  Quotient.mk (fracSetoid S) (s * s₀, s₀)

/-- **Rothman's embedding theorem**: Every nonempty commutative cancellative $T_2$ topological
semigroup $S$ with open shifts and continuous division embeds as an open subsemigroup of a $T_2$
commutative topological group $G$. -/
theorem rothman_embedding_of_comm_cancellative (S : Type u) [CommSemigroup S] [IsCancelMul S]
    [TopologicalSpace S] [ContinuousMul S] [T2Space S] [Nonempty S]
    (hopen : HasOpenShifts S) (hdiv : HasContinuousDivision S) :
    ∃ (G : Type u) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : T2Space G) (ι : S → G),
      IsEmbedding ι ∧ IsOpen (Set.range ι) ∧ ∀ x y : S, ι (x * y) = ι x * ι y := by
  let _ : CommGroup (FracGroup S) := fracCommGroup S
  let s₀ : S := Classical.arbitrary S
  let ι : S → FracGroup S := fracEmb s₀
  have hι_mul : ∀ x y : S, ι (x * y) = ι x * ι y := fun x y ↦ Quotient.sound (by
    change ((x * y) * s₀) * (s₀ * s₀) = ((x * s₀) * (y * s₀)) * s₀
    ac_rfl)
  have hι_inj : Function.Injective ι := fun x y hxy ↦ by
    have heq : (x * s₀) * s₀ = (y * s₀) * s₀ := Quotient.exact hxy
    exact mul_right_cancel (mul_right_cancel heq)
  have hι_div : ∀ a b : S, ι a * (ι b)⁻¹ = Quotient.mk (fracSetoid S) (a, b) := fun a b ↦
    Quotient.sound (by
      change ((a * s₀) * s₀) * b = a * (s₀ * (b * s₀))
      ac_rfl)
  let B : S → Set S → Set (FracGroup S) := fun x U ↦ { g | ∃ u ∈ U, g = ι u * (ι x)⁻¹ }
  let sets : Set (Set (FracGroup S)) :=
    { W | ∃ (x : S) (U : Set S), IsOpen U ∧ x ∈ U ∧ W = B x U }
  let F : GroupFilterBasis (FracGroup S) := groupFilterBasisOfComm sets
    ⟨B s₀ Set.univ, s₀, Set.univ, isOpen_univ, mem_univ s₀, rfl⟩
    (by
      rintro _ _ ⟨x₁, U₁, hU₁o, hx₁U₁, rfl⟩ ⟨x₂, U₂, hU₂o, hx₂U₂, rfl⟩
      let U : Set S := ((x₂ * ·) '' U₁) ∩ ((x₁ * ·) '' U₂)
      have hUo : IsOpen U :=
        (hopen.1 x₂ _ hU₁o).inter (hopen.1 x₁ _ hU₂o)
      have hxU : x₁ * x₂ ∈ U :=
        ⟨⟨x₁, hx₁U₁, mul_comm x₂ x₁⟩, ⟨x₂, hx₂U₂, rfl⟩⟩
      refine ⟨B (x₁ * x₂) U, ⟨x₁ * x₂, U, hUo, hxU, rfl⟩, ?_⟩
      rintro _ ⟨u, ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hu₂_eq⟩⟩, rfl⟩
      refine ⟨⟨u₁, hu₁, ?_⟩, ⟨u₂, hu₂, ?_⟩⟩
      · simp [hι_mul, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
      · rw [← hu₂_eq]
        simp [hι_mul, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm])
    (by
      rintro _ ⟨x, U, _, hxU, rfl⟩
      exact ⟨x, hxU, (mul_inv_cancel (ι x)).symm⟩)
    (by
      rintro _ ⟨x, U, hUo, hxU, rfl⟩
      have hxUo : IsOpen ((x * ·) '' U) := hopen.1 x U hUo
      have hxx_mem : x * x ∈ (x * ·) '' U := ⟨x, hxU, rfl⟩
      have hnhd : (fun p : S × S ↦ p.1 * p.2) ⁻¹' ((x * ·) '' U) ∈ 𝓝 (x, x) :=
        continuous_mul.continuousAt.preimage_mem_nhds (hxUo.mem_nhds hxx_mem)
      rcases mem_nhds_prod_iff.mp hnhd with ⟨V₁, hV₁, V₂, hV₂, hVprod⟩
      obtain ⟨O₁, hO₁V₁, hO₁o, hxO₁⟩ := mem_nhds_iff.mp hV₁
      obtain ⟨O₂, hO₂V₂, hO₂o, hxO₂⟩ := mem_nhds_iff.mp hV₂
      let V : Set S := O₁ ∩ O₂
      refine ⟨B x V, ⟨x, V, hO₁o.inter hO₂o, ⟨hxO₁, hxO₂⟩, rfl⟩, ?_⟩
      rintro _ ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩
      have hv_prod : v₁ * v₂ ∈ (x * ·) '' U :=
        hVprod (Set.mk_mem_prod (hO₁V₁ hv₁.1) (hO₂V₂ hv₂.2))
      rcases hv_prod with ⟨u, huU, huv⟩
      have huv' : x * u = v₁ * v₂ := huv
      refine ⟨u, huU, ?_⟩
      have hmul_eq : ι u * ι x = ι v₁ * ι v₂ := by
        rw [← hι_mul, ← hι_mul, mul_comm u x, huv']
      calc (ι v₁ * (ι x)⁻¹) * (ι v₂ * (ι x)⁻¹)
          = (ι v₁ * ι v₂) * ((ι x)⁻¹ * (ι x)⁻¹) := by ac_rfl
        _ = (ι u * ι x) * ((ι x)⁻¹ * (ι x)⁻¹) := by rw [hmul_eq]
        _ = ι u * (ι x)⁻¹ := by simp [mul_assoc])
    (by
      rintro _ ⟨x, U, hUo, hxU, rfl⟩
      obtain ⟨⟨V, W, hVo, hxV, _, hxxW, hWV⟩, -⟩ := hdiv x x U hUo hxU
      refine ⟨B x V, ⟨x, V, hVo, hxV, rfl⟩, ?_⟩
      rintro _ ⟨v, hvV, rfl⟩
      have hxx_in : x * x ∈ v • U := hWV v hvV hxxW
      rcases hxx_in with ⟨u, huU, huv⟩
      have huv' : v * u = x * x := huv
      refine ⟨u, huU, ?_⟩
      have hmul_eq : ι v * ι u = ι x * ι x := by rw [← hι_mul, ← hι_mul, huv']
      change (ι v * (ι x)⁻¹)⁻¹ = ι u * (ι x)⁻¹
      apply mul_right_cancel (b := ι v)
      calc (ι v * (ι x)⁻¹)⁻¹ * ι v = ι x := by simp [mul_inv_rev, mul_comm]
        _ = (ι x * ι x) * (ι x)⁻¹ := by simp [mul_assoc]
        _ = (ι v * ι u) * (ι x)⁻¹ := by rw [hmul_eq]
        _ = ι u * (ι x)⁻¹ * ι v := by ac_rfl)
  let _ : TopologicalSpace (FracGroup S) := F.topology
  have _ : IsTopologicalGroup (FracGroup S) := F.isTopologicalGroup
  have hT2 : T2Space (FracGroup S) := by
    rw [F.t2Space_iff_sInter_subset rfl]
    intro g hg
    rcases Quotient.exists_rep g with ⟨p, rfl⟩
    rcases p with ⟨a, b⟩
    by_contra hg1
    have hab : a ≠ b := by
      rintro rfl
      apply hg1
      exact Quotient.sound (by change a * s₀ = s₀ * a; rw [mul_comm])
    obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := t2_separation hab
    have hmem : Quotient.mk (fracSetoid S) (a, b) ∈ B b V := by
      apply hg (B b V)
      exact ⟨b, V, hVo, hbV, rfl⟩
    rcases hmem with ⟨v, hvV, hv_eq⟩
    have hdiv_eq : Quotient.mk (fracSetoid S) (a, b) = ι a * (ι b)⁻¹ := (hι_div a b).symm
    rw [hdiv_eq] at hv_eq
    have hι_eq : ι a = ι v := by
      calc ι a = (ι a * (ι b)⁻¹) * ι b := by simp [mul_assoc]
        _ = (ι v * (ι b)⁻¹) * ι b := by rw [hv_eq]
        _ = ι v := by simp [mul_assoc]
    have hav : a = v := hι_inj hι_eq
    exact disjoint_left.mp hUV haU (hav ▸ hvV)
  have hopen_img : ∀ U : Set S, IsOpen U → IsOpen (ι '' U) := by
    intro U hUo
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hxU, rfl⟩
    have hB_nhds : B x U ∈ 𝓝 (1 : FracGroup S) :=
      F.mem_nhds_one ⟨x, U, hUo, hxU, rfl⟩
    have hmul_nhds : (ι x • B x U) ∈ 𝓝 (ι x) := by
      have heq : (fun y : FracGroup S ↦ (ι x)⁻¹ * y) ⁻¹' B x U = ι x • B x U := by
        ext y
        simp only [mem_preimage, mem_smul_set, smul_eq_mul]
        exact ⟨fun h ↦ ⟨(ι x)⁻¹ * y, h, mul_inv_cancel_left (ι x) y⟩,
          fun ⟨b, hb, hxb⟩ ↦ by simpa [← hxb] using hb⟩
      rw [← heq]
      exact (continuous_const_mul (ι x)⁻¹).continuousAt.preimage_mem_nhds (by simpa using hB_nhds)
    refine Filter.mem_of_superset hmul_nhds ?_
    rintro _ ⟨_, ⟨u, huU, rfl⟩, rfl⟩
    refine ⟨u, huU, ?_⟩
    simp [mul_comm]
  have hcont : Continuous ι := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [ContinuousAt, (nhds_basis_opens s).tendsto_iff (F.nhds_hasBasis (ι s))]
    rintro W ⟨x, V, hVo, hxV, rfl⟩
    have hsVo : IsOpen ((s * ·) '' V) := hopen.1 s V hVo
    have hxs_mem : x * s ∈ (s * ·) '' V := ⟨x, hxV, mul_comm s x⟩
    let U : Set S := (x * ·) ⁻¹' ((s * ·) '' V)
    have hUo : IsOpen U := hsVo.preimage (continuous_const.mul continuous_id)
    refine ⟨U, ⟨hxs_mem, hUo⟩, fun u hu ↦ ?_⟩
    rcases hu with ⟨v, hvV, huv⟩
    have huv' : s * v = x * u := huv
    refine ⟨ι v * (ι x)⁻¹, ⟨v, hvV, rfl⟩, ?_⟩
    have hmul_eq : ι x * ι u = ι s * ι v := by rw [← hι_mul, ← hι_mul, huv']
    calc ι s * (ι v * (ι x)⁻¹) = (ι x)⁻¹ * (ι s * ι v) := by ac_rfl
      _ = (ι x)⁻¹ * (ι x * ι u) := by rw [hmul_eq]
      _ = ι u := by simp
  have hopenMap : IsOpenMap ι := hopen_img
  have hind : IsInducing ι := isInducing_iff_nhds.mpr fun s ↦ by
    refine le_antisymm (hcont.continuousAt.tendsto.le_comap) ?_
    intro U hU
    obtain ⟨O, hOU, hOo, hsO⟩ := mem_nhds_iff.mp hU
    refine mem_comap.mpr ⟨ι '' O, (hopenMap O hOo).mem_nhds ⟨s, hsO, rfl⟩, ?_⟩
    rintro x ⟨y, hyO, hyx⟩
    exact hOU (hι_inj hyx ▸ hyO)
  exact ⟨FracGroup S, inferInstance, inferInstance, inferInstance, hT2, ι,
    ⟨hind, hι_inj⟩, Set.image_univ ▸ hopenMap _ isOpen_univ, hι_mul⟩

/-- If a nonempty commutative cancellative $T_2$ topological semigroup with open shifts and
continuous division is additionally pseudocompact, then it is a topological group. -/
theorem cor_132_isGroup_of_comm_cancellative_isPseudocompact (S : Type u) [CommSemigroup S]
    [IsCancelMul S] [TopologicalSpace S] [ContinuousMul S] [T2Space S] [Nonempty S]
    [IsPseudocompact S] (hopen : HasOpenShifts S)
    (hdiv : HasContinuousDivision S) :
    ∃ (one : S) (inv : S → S),
      (∀ x, one * x = x) ∧ (∀ x, x * one = x) ∧
      (∀ x, inv x * x = one) ∧ (∀ x, x * inv x = one) ∧ Continuous inv := by
  obtain ⟨G, _, _, _, _, ι, hι_emb, hι_open, hι_mul⟩ :=
    rothman_embedding_of_comm_cancellative S hopen hdiv
  let SG : Subsemigroup G :=
    { carrier := Set.range ι
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x * y, hι_mul x y⟩ }
  have hSG_ne : (SG : Set G).Nonempty := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact ⟨ι s₀, s₀, rfl⟩
  have hSG_ps : IsPseudocompact (SG : Set G) :=
    (Homeomorph.isPseudocompact_iff hι_emb.toHomeomorph).mp inferInstance
  have hSG_pre : IsPrecompactSet (SG : Set G) :=
    isPrecompactSet_of_isPseudocompact
  obtain ⟨⟨H, hH⟩, -⟩ :=
    theorem_2012_isClosed_subgroup_of_isOpen_isPrecompactSet_subsemigroup
      SG hSG_ne hι_open hSG_pre
  have h1_mem : (1 : G) ∈ Set.range ι := by
    change (1 : G) ∈ (SG : Set G)
    rw [← hH]
    exact H.one_mem
  obtain ⟨e, he⟩ := h1_mem
  have hinv_mem : ∀ x : S, (ι x)⁻¹ ∈ Set.range ι := fun x ↦ by
    have hxH : ι x ∈ H := by
      change ι x ∈ (H : Set G)
      rw [hH]
      exact ⟨x, rfl⟩
    have hinvH : (ι x)⁻¹ ∈ (H : Set G) := H.inv_mem hxH
    rw [hH] at hinvH
    exact hinvH
  let invFun : S → S := fun x ↦ (hinv_mem x).choose
  have hinv_spec : ∀ x : S, ι (invFun x) = (ι x)⁻¹ := fun x ↦ (hinv_mem x).choose_spec
  refine ⟨e, invFun, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply hι_emb.injective
    rw [hι_mul, he, one_mul]
  · intro x
    apply hι_emb.injective
    rw [hι_mul, he, mul_one]
  · intro x
    apply hι_emb.injective
    rw [hι_mul, hinv_spec, he, inv_mul_cancel]
  · intro x
    apply hι_emb.injective
    rw [hι_mul, hinv_spec, he, mul_inv_cancel]
  · rw [hι_emb.continuous_iff]
    have hcomp : ι ∘ invFun = (fun g : G ↦ g⁻¹) ∘ ι := funext hinv_spec
    rw [hcomp]
    exact continuous_inv.comp hι_emb.continuous

end RothmanEmbedding

end Papers.arxiv_2012_10570
