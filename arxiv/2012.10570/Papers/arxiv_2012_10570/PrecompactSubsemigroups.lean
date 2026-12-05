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

public import PaperLib.Topology.Cardinal.Defs
public import Papers.arxiv_2012_10570.Preliminaries

import PaperLib.Topology.Order.DedekindCompletion
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Precompact Subsemigroups, Closure Subgroups, and Countable Cellularity

This module formalizes the precompactness results of Section 2 of
Julio César Hernández Arzusa, *Pseudocompact and precompact subsemigroups of topological groups*
(`arXiv:2012.10570v1`).

## Main declarations

- `Papers.«arxiv-2012.10570».lemma_810_isPrecompactSet_of_isOpen_isPseudocompact_submonoid`
  (Lemma 2.2): every open pseudocompact submonoid of a topological group is
  precompact.
- `Papers.«arxiv-2012.10570».lemma_1810_one_mem_closure_mul_inv` (Lemma 2.3):
  for every sequence `(x n)` in a precompact set `A`, `1 ∈ closure {x i * (x j)⁻¹ | i < j}`.
- `Papers.«arxiv-2012.10570».prop_8102_topologicalClosure_subgroup_of_isPrecompactSet`
  (Proposition 2.4): the closure of a nonempty precompact subsemigroup is a precompact
  subgroup of $G$.
- `Papers.«arxiv-2012.10570».cor_3_4_tomita_closure_subsemigroup_of_isPrecompact` (Section 2,
  line 106): the closure of every nonempty subsemigroup of a precompact group is a subgroup.
- `Papers.«arxiv-2012.10570».lemma_143_exists_nhds_one_conj_subset_of_isPrecompactSet` (Lemma 2.9,
  line 143): for any precompact $B \subseteq G$ and $U \in \mathcal{N}(1)$, there is
  $V \in \mathcal{N}(1)$ such that $b V b^{-1} \subseteq U$ for all $b \in B$.
- `Papers.«arxiv-2012.10570».theorem_2012_isClosed_subgroup_of_isOpen_isPrecompactSet_subsemigroup`
  (Theorem 2.10): every nonempty open precompact subsemigroup of a topological group
  is a closed subgroup.
- `Papers.«arxiv-2012.10570».example_158_non_open_precompact_subsemigroup` (line 158):
  $(\mathbb{Z} + \sqrt{2}\mathbb{N}^+)/\mathbb{Z}$ in `UnitAddCircle` is a nonempty precompact
  additive subsemigroup that is neither open nor a subgroup.
- `Papers.«arxiv-2012.10570».hasSuslinProperty_of_compactSpace_t2_group`,
  `Papers.«arxiv-2012.10570».hasSuslinProperty_of_isPrecompact_t2_group`,
  `Papers.«arxiv-2012.10570».cor_1212_hasSuslinProperty_of_isPrecompactSet_subsemigroup`,
  `Papers.«arxiv-2012.10570».cor_1212_hasSuslinProperty_of_isOpen_isPseudocompact_submonoid`,
  `Papers.«arxiv-2012.10570».remark_164_hasSuslinProperty_of_isOpen_countablyCompact_submonoid`
  (Corollary 2.11 and line 164): every nonempty precompact subsemigroup (hence every open
  pseudocompact or countably compact submonoid) of a $T_2$ topological group has countable
  cellularity (`TopologicalSpace.HasSuslinProperty`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.10570v1`), Section 2:
- Lemma 2.2 (lines 88–92)
- Lemma 2.3 (line 94)
- Proposition 2.4 (lines 100–104) and line 106
- Lemma 2.9 (line 143)
- Theorem 2.10 (lines 149–155)
- Non-open example $(\mathbb{Z} + \sqrt{2}\mathbb{N})/\mathbb{Z}$ (line 158)
- Corollary 2.11 (lines 159–162) and countably compact remark (line 164)

## Formalization notes

See `README.md#formalization-notes` and `WitnessesAndErrata.lean` regarding the proof-step
claim on line 154 that $H = \bigcap_{s \in \overline{S}} s K s^{-1}$ is normal in $G$ (it is normal
in $\overline{S}$, which suffices for the proof).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped Cardinal ENNReal Pointwise

namespace Papers.arxiv_2012_10570

section PrecompactLemmas

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every open pseudocompact submonoid of a topological group $G$ is precompact in $G$. -/
theorem lemma_810_isPrecompactSet_of_isOpen_isPseudocompact_submonoid
    (S : Submonoid G) (hopen : IsOpen (S : Set G)) [IsPseudocompact (S : Set G)] :
    IsPrecompactSet (S : Set G) := by
  classical
  let H : Subgroup G :=
    { carrier := (S : Set G) ∩ (S : Set G)⁻¹
      one_mem' := ⟨S.one_mem, by simp⟩
      mul_mem' := fun {a b} ha hb ↦
        ⟨S.mul_mem ha.1 hb.1, by
          change (a * b)⁻¹ ∈ S
          rw [mul_inv_rev]
          exact S.mul_mem (by simpa using hb.2) (by simpa using ha.2)⟩
      inv_mem' := fun {a} ha ↦
        ⟨by simpa using ha.2, by simpa using ha.1⟩ }
  have hH_open : IsOpen (H : Set G) := hopen.inter hopen.inv
  have hcoset_open : ∀ s : G, IsOpen ((s * ·) '' (H : Set G)) := fun s ↦
    (Homeomorph.mulLeft s).isOpenMap _ hH_open
  have hcoset_sub : ∀ s ∈ S, (s * ·) '' (H : Set G) ⊆ (S : Set G) := by
    rintro s hs _ ⟨h, hh, rfl⟩
    exact S.mul_mem hs hh.1
  let U : (s : S) → Set (S : Set G) := fun s ↦ Subtype.val ⁻¹' ((s.1 * ·) '' (H : Set G))
  have hU_open : ∀ s : S, IsOpen (U s) := fun s ↦
    (hcoset_open s.1).preimage continuous_subtype_val
  have hU_ne : ∀ s : S, (U s).Nonempty := fun s ↦
    ⟨⟨s.1, s.2⟩, 1, H.one_mem, mul_one s.1⟩
  have hU_disj_or_eq : ∀ s t : S, U s = U t ∨ Disjoint (U s) (U t) := fun s t ↦ by
    by_cases hst : ∃ x, x ∈ U s ∩ U t
    · left
      rcases hst with ⟨x, ⟨h₁, hh₁, hx₁⟩, ⟨h₂, hh₂, hx₂⟩⟩
      have hst_eq : s.1 * h₁ = t.1 * h₂ := hx₁.trans hx₂.symm
      ext y
      simp only [U, mem_preimage, mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨h, hh, hy⟩
        refine ⟨h₂ * h₁⁻¹ * h, H.mul_mem (H.mul_mem hh₂ (H.inv_mem hh₁)) hh, ?_⟩
        calc t.1 * (h₂ * h₁⁻¹ * h) = (t.1 * h₂) * h₁⁻¹ * h := by group
          _ = (s.1 * h₁) * h₁⁻¹ * h := by rw [← hst_eq]
          _ = s.1 * h := by group
          _ = y.1 := hy
      · rintro ⟨h, hh, hy⟩
        refine ⟨h₁ * h₂⁻¹ * h, H.mul_mem (H.mul_mem hh₁ (H.inv_mem hh₂)) hh, ?_⟩
        calc s.1 * (h₁ * h₂⁻¹ * h) = (s.1 * h₁) * h₂⁻¹ * h := by group
          _ = (t.1 * h₂) * h₂⁻¹ * h := by rw [hst_eq]
          _ = t.1 * h := by group
          _ = y.1 := hy
    · right
      rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      intro x hx
      exact hst ⟨x, hx⟩
  have hU_closed : ∀ s : S, IsClosed (U s) := fun s ↦ by
    rw [← isOpen_compl_iff]
    have hcompl : (U s)ᶜ = ⋃ (t : S) (_ : ¬ U s = U t), U t := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      constructor
      · intro hxs
        exact ⟨x, fun heq ↦ hxs (heq ▸ ⟨1, H.one_mem, mul_one x.1⟩), 1, H.one_mem, mul_one x.1⟩
      · rintro ⟨t, hne, hxt⟩ hxs
        rcases hU_disj_or_eq s t with heq | hdisj
        · exact hne heq
        · exact Set.disjoint_left.mp hdisj hxs hxt
    rw [hcompl]
    exact isOpen_iUnion fun t ↦ isOpen_iUnion fun _ ↦ hU_open t
  have hU_clopen : ∀ s : S, IsClopen (U s) := fun s ↦ ⟨hU_closed s, hU_open s⟩
  have hfin_cosets : ∃ F : Finset S, (S : Set G) = ⋃ s ∈ F, ((s.1 * ·) '' (H : Set G)) := by
    by_contra hnot
    push Not at hnot
    let stepSeq : (n : ℕ) →
        { s : Fin n → S // Pairwise (fun i j ↦ Disjoint (U (s i)) (U (s j))) } →
        { s : Fin (n + 1) → S // Pairwise (fun i j ↦ Disjoint (U (s i)) (U (s j))) } :=
      fun n ⟨sn, hsn⟩ ↦
        let F : Finset S := Finset.univ.image sn
        have hsub_S : (⋃ x ∈ F, ((x.1 * ·) '' (H : Set G))) ⊆ (S : Set G) :=
          iUnion₂_subset fun x _ ↦ hcoset_sub x.1 x.2
        have hssub : (⋃ x ∈ F, ((x.1 * ·) '' (H : Set G))) ⊂ (S : Set G) :=
          ssubset_iff_subset_ne.mpr ⟨hsub_S, (hnot F).symm⟩
        let ex := Set.exists_of_ssubset hssub
        let yS : S := ⟨ex.choose, ex.choose_spec.1⟩
        let hy_not : ex.choose ∉ ⋃ x ∈ F, ((x.1 * ·) '' (H : Set G)) := ex.choose_spec.2
        ⟨Fin.snoc sn yS, fun i j hij ↦ by
          induction i using Fin.lastCases with
          | last =>
            induction j using Fin.lastCases with
            | last => exact absurd rfl hij
            | cast j =>
              rw [Fin.snoc_last, Fin.snoc_castSucc]
              rcases hU_disj_or_eq yS (sn j) with heq | hdisj
              · exfalso
                have hy_in : yS ∈ U yS := ⟨1, H.one_mem, mul_one yS.1⟩
                have hy_in' : yS ∈ U (sn j) := heq ▸ hy_in
                exact hy_not (mem_iUnion₂.mpr
                  ⟨sn j, Finset.mem_image_of_mem sn (Finset.mem_univ j), hy_in'⟩)
              · exact hdisj
          | cast i =>
            induction j using Fin.lastCases with
            | last =>
              rw [Fin.snoc_castSucc, Fin.snoc_last]
              rcases hU_disj_or_eq (sn i) yS with heq | hdisj
              · exfalso
                have hy_in : yS ∈ U yS := ⟨1, H.one_mem, mul_one yS.1⟩
                have hy_in' : yS ∈ U (sn i) := heq ▸ hy_in
                exact hy_not (mem_iUnion₂.mpr
                  ⟨sn i, Finset.mem_image_of_mem sn (Finset.mem_univ i), hy_in'⟩)
              · exact hdisj
            | cast j =>
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hsn (fun h ↦ hij (congrArg Fin.castSucc h))⟩
    let seqRec : (n : ℕ) →
        { s : Fin n → S // Pairwise (fun i j ↦ Disjoint (U (s i)) (U (s j))) } :=
      Nat.rec ⟨Fin.elim0, fun i ↦ i.elim0⟩ stepSeq
    let s : ℕ → S := fun n ↦ (seqRec (n + 1)).1 (Fin.last n)
    have hcompat : ∀ m n (h : m ≤ n) (i : Fin m),
        (seqRec n).1 (Fin.castLE h i) = (seqRec m).1 i := by
      intro m n h
      induction n with
      | zero =>
        have hm : m = 0 := Nat.le_zero.mp h
        subst hm
        intro i
        exact i.elim0
      | succ n ih =>
        intro i
        by_cases hmn : m = n + 1
        · subst hmn; rfl
        · have hm_le : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne h hmn)
          rw [show (Fin.castLE h i : Fin (n + 1)) = Fin.castSucc (Fin.castLE hm_le i) from rfl]
          change (stepSeq n (seqRec n)).1 (Fin.castSucc (Fin.castLE hm_le i)) = (seqRec m).1 i
          dsimp only [stepSeq]
          rw [Fin.snoc_castSucc]
          exact ih hm_le i
    have hs_pw : Pairwise (fun i j ↦ Disjoint (U (s i)) (U (s j))) := by
      suffices hlt_pw : ∀ a b : ℕ, a < b → Disjoint (U (s a)) (U (s b)) by
        intro i j hij
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hlt_pw i j hlt
        · exact (hlt_pw j i hgt).symm
      intro a b hab
      have hb_eq : s b = (seqRec (b + 1)).1 (Fin.last b) := rfl
      have ha_eq :
          s a = (seqRec (b + 1)).1 (Fin.castLE (by omega : a + 1 ≤ b + 1) (Fin.last a)) :=
        (hcompat (a + 1) (b + 1) (by omega) (Fin.last a)).symm
      rw [ha_eq, hb_eq]
      exact (seqRec (b + 1)).2 (by
        intro heq
        have hval := congrArg Fin.val heq
        simp at hval
        omega)
    let V : ℕ → Set (S : Set G) := fun n ↦ ⋃ k ≥ n, U (s k)
    have hV_open : ∀ n, IsOpen (V n) := fun n ↦
      isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hU_open (s k)
    have hV_ne : ∀ n, (V n).Nonempty := fun n ↦ by
      obtain ⟨x, hx⟩ := hU_ne (s n)
      exact ⟨x, mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩⟩
    have hV_anti : Antitone V := fun m n hmn ↦
      iUnion₂_subset fun k hk ↦ subset_iUnion₂ (s := fun k _ ↦ U (s k)) k (hmn.trans hk)
    let _ : FeeblyCompactSpace (S : Set G) := FeeblyCompactSpace.of_isPseudocompact
    obtain ⟨x, hx⟩ :=
      (feeblyCompactSpace_iff_antitone_open_closure_nonempty.mp inferInstance)
        V hV_open hV_ne hV_anti
    have hx_disj : ∀ n : ℕ, x ∉ U (s n) := fun n hxn ↦ by
      have hxV : x ∈ closure (V (n + 1)) := mem_iInter.mp hx (n + 1)
      have hdisj : Disjoint (U (s n)) (V (n + 1)) := by
        rw [Set.disjoint_iUnion₂_right]
        intro k hk
        exact hs_pw (by omega)
      have hnot_cl : x ∉ closure (V (n + 1)) := by
        intro hcl
        obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp hcl (U (s n)) (hU_open (s n)) hxn
        exact Set.disjoint_left.mp hdisj hyU hyV
      exact hnot_cl hxV
    have hx0 : x ∈ closure (V 0) := mem_iInter.mp hx 0
    have hV0_sub : V 0 ⊆ (U x)ᶜ := by
      intro y hy hyUx
      rcases mem_iUnion₂.mp hy with ⟨k, -, hyUk⟩
      rcases hU_disj_or_eq x (s k) with heq | hdisj
      · exact hx_disj k (heq ▸ ⟨1, H.one_mem, mul_one x.1⟩)
      · exact Set.disjoint_left.mp hdisj hyUx hyUk
    have hx_compl : x ∈ (U x)ᶜ := closure_minimal hV0_sub (isClosed_compl_iff.mpr (hU_open x)) hx0
    exact hx_compl ⟨1, H.one_mem, mul_one x.1⟩
  obtain ⟨F, hF⟩ := hfin_cosets
  let s₀ : S := ⟨1, S.one_mem⟩
  have hU_ret : IsRetract (U s₀) :=
    IsClopen.isRetract (hU_clopen s₀) (hU_ne s₀)
  have hU_ps : IsPseudocompact (U s₀) := hU_ret.isPseudocompact
  have hU_img_ps : IsPseudocompact ((Subtype.val : ↥(S : Set G) → G) '' U s₀) :=
    @IsPseudocompact.image (S : Set G) G _ _ (U s₀) hU_ps (Subtype.val : ↥(S : Set G) → G)
      continuous_subtype_val.continuousOn
  have hH_eq : (Subtype.val : ↥(S : Set G) → G) '' U s₀ = (H : Set G) := by
    ext g
    simp only [U, mem_image, mem_preimage, SetLike.mem_coe, Subtype.exists]
    constructor
    · rintro ⟨x, hxS, ⟨h, hh, rfl⟩, rfl⟩
      simpa [s₀] using hh
    · intro hg
      refine ⟨g, hg.1, ⟨g, hg, ?_⟩, rfl⟩
      change (1 : G) * g = g
      exact one_mul g
  have hH_ps : IsPseudocompact (H : Set G) := hH_eq ▸ hU_img_ps
  have hH_pre : IsPrecompactSet (H : Set G) :=
    isPrecompactSet_of_isPseudocompact
  have hcoset_pre : ∀ s ∈ F, IsPrecompactSet ((s.1 * ·) '' (H : Set G)) :=
    fun s _ ↦ hH_pre.singleton_mul s.1
  rw [hF]
  exact IsPrecompactSet.biUnion_finset F hcoset_pre

/-- If $A$ is a precompact subset of a topological group $G$ and $(x_n)_{n \in \mathbb{N}}$ is a
sequence in $A$, then $1 \in \overline{\{ x_i x_j^{-1} \mid i < j \}}$. -/
theorem lemma_1810_one_mem_closure_mul_inv {A : Set G}
    (hA : IsPrecompactSet A) (x : ℕ → G) (hx : ∀ n, x n ∈ A) :
    (1 : G) ∈ closure {y : G | ∃ i j : ℕ, i < j ∧ y = x i * (x j)⁻¹} := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨W₀, hW₀o, h1W₀, hW₀mul⟩ := exists_open_nhds_one_mul_subset hU
  let W : Set G := W₀ ∩ W₀⁻¹
  have hW_nhds : W ∈ 𝓝 (1 : G) :=
    inter_mem (hW₀o.mem_nhds h1W₀) (inv_mem_nhds_one G (hW₀o.mem_nhds h1W₀))
  obtain ⟨K, _, hKR⟩ := (isPrecompactSet_iff.mp hA) W hW_nhds
  have hpick : ∀ n : ℕ, ∃ k : G, k ∈ K ∧ ∃ w ∈ W, w * k = x n := fun n ↦ by
    obtain ⟨w, hw, k, hk, hwk⟩ := hKR (hx n)
    exact ⟨k, hk, w, hw, hwk⟩
  choose k hkK w hwW hwk using hpick
  let kSub : ℕ → K := fun n ↦ ⟨k n, hkK n⟩
  obtain ⟨i, j, hij, hkij⟩ := Finite.exists_ne_map_eq_of_infinite kSub
  have hk_eq : k i = k j := congr_arg Subtype.val hkij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨x i * (x j)⁻¹, ?_, i, j, hlt, rfl⟩
    have hprod : x i * (x j)⁻¹ = w i * (w j)⁻¹ := by
      rw [← hwk i, ← hwk j, hk_eq, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    rw [hprod]
    exact hW₀mul (Set.mul_mem_mul (hwW i).1 (by simpa using (hwW j).2))
  · refine ⟨x j * (x i)⁻¹, ?_, j, i, hgt, rfl⟩
    have hprod : x j * (x i)⁻¹ = w j * (w i)⁻¹ := by
      rw [← hwk j, ← hwk i, hk_eq, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    rw [hprod]
    exact hW₀mul (Set.mul_mem_mul (hwW j).1 (by simpa using (hwW i).2))

/-- Let $S$ be a nonempty precompact subsemigroup of a topological group $G$. Then
$\overline{S}$ is a precompact subgroup of $G$. -/
theorem prop_8102_topologicalClosure_subgroup_of_isPrecompactSet
    (S : Subsemigroup G) (hne : (S : Set G).Nonempty)
    (hS : IsPrecompactSet (S : Set G)) :
    ∃ H : Subgroup G, (H : Set G) = closure (S : Set G) ∧
      IsPrecompactSet (H : Set G) ∧ TopologicalGroup.IsPrecompact H := by
  have hcl_pre : IsPrecompactSet (closure (S : Set G)) := hS.closure
  let Sbar : Subsemigroup G := S.topologicalClosure
  have hSbar_coe : (Sbar : Set G) = closure (S : Set G) := S.coe_topologicalClosure
  have h1_mem : (1 : G) ∈ Sbar := by
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_bar : x₀ ∈ Sbar := S.le_topologicalClosure hx₀
    let seq : ℕ → G := fun n ↦ x₀ ^ (n + 2)
    have hseq : ∀ n, seq n ∈ (Sbar : Set G) := fun n ↦ by
      change x₀ ^ (n + 2) ∈ Sbar
      induction n with
      | zero => simpa [pow_two] using Sbar.mul_mem hx₀_bar hx₀_bar
      | succ n ih => simpa [pow_succ] using Sbar.mul_mem ih hx₀_bar
    have h1_cl := lemma_1810_one_mem_closure_mul_inv (hSbar_coe ▸ hcl_pre) seq hseq
    have hsub_inv : {y : G | ∃ i j : ℕ, i < j ∧ y = seq i * (seq j)⁻¹} ⊆
        {y : G | ∃ k : ℕ, y = (x₀ ^ (k + 1))⁻¹} := by
      rintro _ ⟨i, j, hij, rfl⟩
      refine ⟨j - i - 1, ?_⟩
      have hji : j - i - 1 + 1 = j - i := by omega
      rw [hji]
      dsimp only [seq]
      have hpow_j : x₀ ^ (j + 2) = x₀ ^ (j - i) * x₀ ^ (i + 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_j, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    have h1_invcl : (1 : G) ∈ closure {y : G | ∃ k : ℕ, y = (x₀ ^ (k + 1))⁻¹} :=
      closure_mono hsub_inv h1_cl
    have himg : (Homeomorph.inv G) '' closure {y : G | ∃ k : ℕ, y = (x₀ ^ (k + 1))⁻¹} =
        closure ((Homeomorph.inv G) '' {y : G | ∃ k : ℕ, y = (x₀ ^ (k + 1))⁻¹}) :=
      (Homeomorph.inv G).image_closure _
    have h1_img : (1 : G) ∈ closure
        ((Homeomorph.inv G) '' {y : G | ∃ k : ℕ, y = (x₀ ^ (k + 1))⁻¹}) := by
      rw [← himg]
      exact ⟨1, h1_invcl, inv_one⟩
    have hpos_sub : (Homeomorph.inv G) '' {y : G | ∃ k : ℕ, y = (x₀ ^ (k + 1))⁻¹} ⊆
        (Sbar : Set G) := by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      change (x₀ ^ (k + 1))⁻¹⁻¹ ∈ Sbar
      rw [inv_inv]
      induction k with
      | zero => simpa using hx₀_bar
      | succ k ih => simpa [pow_succ] using Sbar.mul_mem ih hx₀_bar
    have hcl_Sbar : closure (Sbar : Set G) = Sbar :=
      S.isClosed_topologicalClosure.closure_eq
    change (1 : G) ∈ (Sbar : Set G)
    rw [← hcl_Sbar]
    exact closure_mono hpos_sub h1_img
  have hinv_mem : ∀ x ∈ Sbar, x⁻¹ ∈ Sbar := fun x hx ↦ by
    let seq : ℕ → G := fun n ↦ x ^ (n + 2)
    have hseq : ∀ n, seq n ∈ (Sbar : Set G) := fun n ↦ by
      change x ^ (n + 2) ∈ Sbar
      induction n with
      | zero => simpa [pow_two] using Sbar.mul_mem hx hx
      | succ n ih => simpa [pow_succ] using Sbar.mul_mem ih hx
    have h1_cl := lemma_1810_one_mem_closure_mul_inv (hSbar_coe ▸ hcl_pre) seq hseq
    have hsub_inv : {y : G | ∃ i j : ℕ, i < j ∧ y = seq i * (seq j)⁻¹} ⊆
        {y : G | ∃ k : ℕ, y = (x ^ (k + 1))⁻¹} := by
      rintro _ ⟨i, j, hij, rfl⟩
      refine ⟨j - i - 1, ?_⟩
      have hji : j - i - 1 + 1 = j - i := by omega
      rw [hji]
      dsimp only [seq]
      have hpow_j : x ^ (j + 2) = x ^ (j - i) * x ^ (i + 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_j, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    have h1_invcl : (1 : G) ∈ closure {y : G | ∃ k : ℕ, y = (x ^ (k + 1))⁻¹} :=
      closure_mono hsub_inv h1_cl
    have himg : (Homeomorph.inv G) '' closure {y : G | ∃ k : ℕ, y = (x ^ (k + 1))⁻¹} =
        closure ((Homeomorph.inv G) '' {y : G | ∃ k : ℕ, y = (x ^ (k + 1))⁻¹}) :=
      (Homeomorph.inv G).image_closure _
    have h1_poscl : (1 : G) ∈ closure
        ((Homeomorph.inv G) '' {y : G | ∃ k : ℕ, y = (x ^ (k + 1))⁻¹}) := by
      rw [← himg]
      exact ⟨1, h1_invcl, inv_one⟩
    have hmul_img : (Homeomorph.mulLeft x⁻¹) ''
          closure ((Homeomorph.inv G) '' {y : G | ∃ k : ℕ, y = (x ^ (k + 1))⁻¹}) =
        closure ((Homeomorph.mulLeft x⁻¹) ''
          ((Homeomorph.inv G) '' {y : G | ∃ k : ℕ, y = (x ^ (k + 1))⁻¹})) :=
      (Homeomorph.mulLeft x⁻¹).image_closure _
    have hxinv_mem : x⁻¹ ∈ closure ((Homeomorph.mulLeft x⁻¹) ''
        ((Homeomorph.inv G) '' {y : G | ∃ k : ℕ, y = (x ^ (k + 1))⁻¹})) := by
      rw [← hmul_img]
      exact ⟨1, h1_poscl, mul_one x⁻¹⟩
    have hpow_sub : (Homeomorph.mulLeft x⁻¹) ''
        ((Homeomorph.inv G) '' {y : G | ∃ k : ℕ, y = (x ^ (k + 1))⁻¹}) ⊆ (Sbar : Set G) := by
      rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
      change x⁻¹ * (x ^ (k + 1))⁻¹⁻¹ ∈ Sbar
      rw [inv_inv, pow_succ', ← mul_assoc, inv_mul_cancel, one_mul]
      induction k with
      | zero => simpa using h1_mem
      | succ k ih => simpa [pow_succ] using Sbar.mul_mem ih hx
    have hcl_Sbar : closure (Sbar : Set G) = Sbar :=
      S.isClosed_topologicalClosure.closure_eq
    change x⁻¹ ∈ (Sbar : Set G)
    rw [← hcl_Sbar]
    exact closure_mono hpow_sub hxinv_mem
  obtain ⟨H, hH⟩ := (Subsemigroup.isSubgroup_iff Sbar).mpr ⟨h1_mem, hinv_mem⟩
  have hH_coe : (H : Set G) = closure (S : Set G) := hH.trans hSbar_coe
  exact ⟨H, hH_coe, hH_coe ▸ hcl_pre,
    (isPrecompactSet_subgroup_iff_isPrecompact H).mp (hH_coe ▸ hcl_pre)⟩

/-- The closure of any nonempty subsemigroup of a precompact topological group is a subgroup. -/
theorem cor_3_4_tomita_closure_subsemigroup_of_isPrecompact
    [hG : TopologicalGroup.IsPrecompact G] (S : Subsemigroup G) (hne : (S : Set G).Nonempty) :
    ∃ H : Subgroup G, (H : Set G) = closure (S : Set G) := by
  have htop : IsPrecompactSet ((⊤ : Subgroup G) : Set G) :=
    (isPrecompactSet_subgroup_iff_isPrecompact (⊤ : Subgroup G)).mpr
      (hG.subgroup ⊤)
  have hS : IsPrecompactSet (S : Set G) :=
    htop.mono (Set.subset_univ _)
  obtain ⟨H, hH, -, -⟩ := prop_8102_topologicalClosure_subgroup_of_isPrecompactSet S hne hS
  exact ⟨H, hH⟩

/-- If $B$ is a precompact subset of a topological group $G$ and $U \in \mathcal{N}(1)$, then
there exists $V \in \mathcal{N}(1)$ such that $b v b^{-1} \in U$ for every $b \in B$ and
$v \in V$. -/
theorem lemma_143_exists_nhds_one_conj_subset_of_isPrecompactSet {B : Set G}
    (hB : IsPrecompactSet B) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), ∀ b ∈ B, ∀ v ∈ V, b * v * b⁻¹ ∈ U := by
  obtain ⟨W₁, hW₁o, h1W₁, hW₁mul⟩ := exists_open_nhds_one_mul_subset hU
  obtain ⟨W₂, hW₂o, h1W₂, hW₂mul⟩ :=
    exists_open_nhds_one_mul_subset (hW₁o.mem_nhds h1W₁)
  let W : Set G := W₂ ∩ W₂⁻¹
  have hW_nhds : W ∈ 𝓝 (1 : G) :=
    inter_mem (hW₂o.mem_nhds h1W₂) (inv_mem_nhds_one G (hW₂o.mem_nhds h1W₂))
  obtain ⟨K, _, hKR⟩ := (isPrecompactSet_iff.mp hB) W hW_nhds
  let V : Set G := W ∩ ⋂ k ∈ K, (fun v : G ↦ k * v * k⁻¹) ⁻¹' W
  have hV_nhds : V ∈ 𝓝 (1 : G) := by
    refine inter_mem hW_nhds ((Filter.biInter_mem K.finite_toSet).mpr fun k _ ↦ ?_)
    exact (show ContinuousAt (fun v : G ↦ k * v * k⁻¹) 1 by fun_prop).preimage_mem_nhds
      (by simpa using hW_nhds)
  refine ⟨V, hV_nhds, fun b hbB v hvV ↦ ?_⟩
  rcases hKR hbB with ⟨w, hwW, k, hkK, rfl⟩
  have hkv : k * v * k⁻¹ ∈ W := mem_iInter₂.mp hvV.2 k hkK
  have hprod : (w * k) * v * (w * k)⁻¹ = w * (k * v * k⁻¹) * w⁻¹ := by group
  rw [hprod]
  have h12 : w * (k * v * k⁻¹) ∈ W₁ := hW₂mul (Set.mul_mem_mul hwW.1 hkv.1)
  have hwinv : w⁻¹ ∈ W₁ := by
    have hw2 : w⁻¹ ∈ W₂ := by simpa using hwW.2
    simpa using hW₂mul (Set.mul_mem_mul hw2 h1W₂)
  exact hW₁mul (Set.mul_mem_mul h12 hwinv)

/-- Every nonempty open precompact subsemigroup of a topological group $G$ is a closed subgroup of
$G$. -/
theorem theorem_2012_isClosed_subgroup_of_isOpen_isPrecompactSet_subsemigroup
    (S : Subsemigroup G) (hne : (S : Set G).Nonempty) (hopen : IsOpen (S : Set G))
    (hpre : IsPrecompactSet (S : Set G)) :
    (∃ H : Subgroup G, (H : Set G) = S) ∧ IsClosed (S : Set G) := by
  obtain ⟨H₀, hH₀_coe, hH₀_set, hH₀_pre⟩ :=
    prop_8102_topologicalClosure_subgroup_of_isPrecompactSet S hne hpre
  have h1S : (1 : G) ∈ S := by
    obtain ⟨s₀, hs₀⟩ := hne
    have hs₀_inv_cl : s₀⁻¹ ∈ closure (S : Set G) := by
      rw [← hH₀_coe]
      exact H₀.inv_mem (show s₀ ∈ (H₀ : Set G) from hH₀_coe.symm ▸ subset_closure hs₀)
    have hSinv_open : IsOpen (S : Set G)⁻¹ := hopen.inv
    have hne_inter : ((S : Set G) ∩ (S : Set G)⁻¹).Nonempty := by
      have := mem_closure_iff_nhds.mp hs₀_inv_cl (S : Set G)⁻¹
        (hSinv_open.mem_nhds (by simpa using hs₀))
      rcases this with ⟨a, ha_inv, ha_S⟩
      exact ⟨a, ha_S, ha_inv⟩
    obtain ⟨a, haS, haSinv⟩ := hne_inter
    have ha1 : a⁻¹ ∈ S := Set.mem_inv.mp haSinv
    simpa using S.mul_mem haS ha1
  let K : Subgroup H₀ :=
    { carrier := Subtype.val ⁻¹' ((S : Set G) ∩ (S : Set G)⁻¹)
      one_mem' := ⟨h1S, by simpa using h1S⟩
      mul_mem' := fun {a b} ha hb ↦
        ⟨S.mul_mem ha.1 hb.1, by
          change (a.1 * b.1)⁻¹ ∈ S
          rw [mul_inv_rev]
          exact S.mul_mem (by simpa using hb.2) (by simpa using ha.2)⟩
      inv_mem' := fun {a} ha ↦
        ⟨by simpa using ha.2, by simpa using ha.1⟩ }
  let H : Subgroup H₀ :=
    { carrier := { x : H₀ | ∀ s : H₀, s⁻¹ * x * s ∈ K }
      one_mem' := fun s ↦ by simp
      mul_mem' := fun {x y} hx hy s ↦ by
        have heq : s⁻¹ * (x * y) * s = (s⁻¹ * x * s) * (s⁻¹ * y * s) := by group
        rw [heq]
        exact K.mul_mem (hx s) (hy s)
      inv_mem' := fun {x} hx s ↦ by
        have heq : s⁻¹ * x⁻¹ * s = (s⁻¹ * x * s)⁻¹ := by group
        rw [heq]
        exact K.inv_mem (hx s) }
  have hH_normal : H.Normal := ⟨fun n hn g s ↦ by
    have heq : s⁻¹ * (g * n * g⁻¹) * s = (g⁻¹ * s)⁻¹ * n * (g⁻¹ * s) := by group
    rw [heq]
    exact hn (g⁻¹ * s)⟩
  have hK_nhds_G : ((S : Set G) ∩ (S : Set G)⁻¹) ∈ 𝓝 (1 : G) :=
    (hopen.inter hopen.inv).mem_nhds ⟨h1S, by simpa using h1S⟩
  obtain ⟨V, hV_nhds, hV_conj⟩ :=
    lemma_143_exists_nhds_one_conj_subset_of_isPrecompactSet hH₀_set hK_nhds_G
  have hV_sub_H : Subtype.val ⁻¹' V ⊆ (H : Set H₀) := by
    intro x hx s
    change (s.1⁻¹ * x.1 * s.1) ∈ (S : Set G) ∩ (S : Set G)⁻¹
    have hs_mem : s.1⁻¹ ∈ (H₀ : Set G) := H₀.inv_mem s.2
    simpa [inv_inv] using hV_conj s.1⁻¹ hs_mem x.1 hx
  have hH_nhds : (H : Set H₀) ∈ 𝓝 (1 : H₀) :=
    Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (by simpa using hV_nhds)) hV_sub_H
  have hH_open : IsOpen (H : Set H₀) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hmul : (fun y : H₀ ↦ x⁻¹ * y) ⁻¹' (H : Set H₀) = (H : Set H₀) := by
      ext y
      simp only [mem_preimage, SetLike.mem_coe]
      exact ⟨fun hy ↦ by simpa using H.mul_mem hx hy, fun hy ↦ H.mul_mem (H.inv_mem hx) hy⟩
    rw [← hmul]
    exact (continuous_const_mul x⁻¹).continuousAt.preimage_mem_nhds (by simpa using hH_nhds)
  let Q := H₀ ⧸ H
  let π : H₀ →* Q := QuotientGroup.mk' H
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective H
  have hQ_disc : DiscreteTopology Q := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro q
    obtain ⟨x, rfl⟩ := hπ_surj q
    have himg_eq : π '' ((Homeomorph.mulLeft x) '' (H : Set H₀)) = {π x} := by
      ext y
      simp only [mem_image, Homeomorph.coe_mulLeft, SetLike.mem_coe, mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
        change QuotientGroup.mk (x * h) = QuotientGroup.mk x
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h).mpr hh, mul_one]
      · rintro rfl
        exact ⟨x * 1, ⟨1, H.one_mem, rfl⟩, by simp⟩
    rw [← himg_eq]
    exact QuotientGroup.isOpenQuotientMap_mk.isOpenMap _
      ((Homeomorph.mulLeft x).isOpenMap _ hH_open)
  have hQ_pre : TopologicalGroup.IsPrecompact Q :=
    hH₀_pre.of_surjective hπ_cont hπ_surj
  have hQ_fin : Finite Q := by
    obtain ⟨F, hF⟩ := hQ_pre.exists_finset_cover {(1 : Q)}
      ((isOpen_discrete _).mem_nhds (mem_singleton (1 : Q)))
    have hsub : (Set.univ : Set Q) ⊆ (F : Set Q) := by
      intro q _
      obtain ⟨g, hg, v, hv, hgv⟩ := mem_iUnion₂.mp (hF.symm ▸ mem_univ q)
      have hv1 : v = 1 := mem_singleton_iff.mp hv
      have hgq : g = q := by simpa [hv1, smul_eq_mul] using hgv
      exact hgq ▸ hg
    exact Set.finite_univ_iff.mp (F.finite_toSet.subset hsub)
  let S₀ : Submonoid H₀ :=
    { carrier := Subtype.val ⁻¹' (S : Set G)
      one_mem' := h1S
      mul_mem' := fun {a b} ha hb ↦ S.mul_mem ha hb }
  let Sbar : Submonoid Q := S₀.map π
  have hSbar_inv : ∀ y ∈ Sbar, y⁻¹ ∈ Sbar := fun y hy ↦ by
    let _ : Fintype Q := Fintype.ofFinite Q
    have hord : 0 < orderOf y := orderOf_pos y
    have hpow : y ^ (orderOf y - 1) ∈ Sbar := Sbar.pow_mem hy (orderOf y - 1)
    have hinv_eq : y⁻¹ = y ^ (orderOf y - 1) := by
      apply mul_right_cancel (b := y)
      rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one]
    exact hinv_eq ▸ hpow
  have hS_inv : ∀ s ∈ S, s⁻¹ ∈ S := fun s hs ↦ by
    let s₀ : H₀ := ⟨s, show s ∈ (H₀ : Set G) from hH₀_coe.symm ▸ subset_closure hs⟩
    have hs₀S : s₀ ∈ S₀ := hs
    have hsinv_bar : π (s₀⁻¹) ∈ Sbar := by
      rw [map_inv]
      exact hSbar_inv (π s₀) ⟨s₀, hs₀S, rfl⟩
    obtain ⟨x₀, hx₀S, hx₀_eq⟩ := hsinv_bar
    have hmem_H : x₀⁻¹ * s₀⁻¹ ∈ H := by
      rw [← QuotientGroup.eq_one_iff]
      change π (x₀⁻¹ * s₀⁻¹) = 1
      rw [map_mul, map_inv, hx₀_eq, inv_mul_cancel]
    have hmem_K : s₀⁻¹ * x₀⁻¹ ∈ K := by
      have hk := hmem_H x₀⁻¹
      have heq : (x₀⁻¹)⁻¹ * (x₀⁻¹ * s₀⁻¹) * x₀⁻¹ = s₀⁻¹ * x₀⁻¹ := by group
      rwa [heq] at hk
    have hmem_S₀ : s₀⁻¹ * x₀⁻¹ ∈ S₀ := hmem_K.1
    have hmul : (s₀⁻¹ * x₀⁻¹) * x₀ ∈ S₀ := S₀.mul_mem hmem_S₀ hx₀S
    have hsimp : (s₀⁻¹ * x₀⁻¹) * x₀ = s₀⁻¹ := by group
    have hmem : s₀⁻¹ ∈ S₀ := hsimp ▸ hmul
    exact hmem
  obtain ⟨H_sub, hH_sub⟩ := (Subsemigroup.isSubgroup_iff S).mpr ⟨h1S, hS_inv⟩
  exact ⟨⟨H_sub, hH_sub⟩, hH_sub ▸ H_sub.isClosed_of_isOpen (hH_sub.symm ▸ hopen)⟩

end PrecompactLemmas

section NonOpenExample

/-- In `UnitAddCircle` ($\mathbb{R}/\mathbb{Z}$), the additive subsemigroup
$(\mathbb{Z} + \sqrt{2}\mathbb{N}^+)/\mathbb{Z}$ is nonempty and precompact, yet neither open nor
an additive subgroup. -/
theorem example_158_non_open_precompact_subsemigroup :
    ∃ S : AddSubsemigroup UnitAddCircle,
      (S : Set UnitAddCircle).Nonempty ∧
      IsPrecompactAddSet (S : Set UnitAddCircle) ∧
      ¬ (∃ H : AddSubgroup UnitAddCircle, (H : Set UnitAddCircle) = S) ∧
      ¬ IsOpen (S : Set UnitAddCircle) := by
  let S : AddSubsemigroup UnitAddCircle :=
    { carrier := { y : UnitAddCircle | ∃ n : ℕ, 0 < n ∧ y = ((n : ℝ) * Real.sqrt 2 : ℝ) }
      add_mem' := by
        rintro _ _ ⟨n, hn, rfl⟩ ⟨m, hm, rfl⟩
        refine ⟨n + m, Nat.add_pos_left hn m, ?_⟩
        push_cast
        rw [add_mul, QuotientAddGroup.mk_add] }
  have hne : (S : Set UnitAddCircle).Nonempty :=
    ⟨((1 : ℕ) : ℝ) * Real.sqrt 2, 1, Nat.one_pos, rfl⟩
  have hpre : IsPrecompactAddSet (S : Set UnitAddCircle) :=
    (IsCompact.isPrecompactSet_add isCompact_univ).mono (Set.subset_univ _)
  have hnot_grp : ¬ ∃ H : AddSubgroup UnitAddCircle, (H : Set UnitAddCircle) = S := by
    rintro ⟨H, hH⟩
    have h0S : (0 : UnitAddCircle) ∈ S := by
      change (0 : UnitAddCircle) ∈ (S : Set UnitAddCircle)
      rw [← hH]
      exact H.zero_mem
    rcases h0S with ⟨n, hn, hn_eq⟩
    have hmem : (n : ℝ) * Real.sqrt 2 ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      (QuotientAddGroup.eq_zero_iff _).mp hn_eq.symm
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hrat : Real.sqrt 2 = (m : ℝ) / (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hm' : (m : ℝ) = (n : ℝ) * Real.sqrt 2 := by simpa using hm
      field_simp [hn0]
      linarith
    exact irrational_sqrt_two ⟨(m : ℚ) / (n : ℚ), by push_cast; exact hrat.symm⟩
  have hnot_open : ¬ IsOpen (S : Set UnitAddCircle) := by
    intro hopen
    let f : ℝ → UnitAddCircle := fun x ↦ (x : UnitAddCircle)
    have hf_cont : Continuous f := continuous_quotient_mk'
    have h1S : f (Real.sqrt 2) ∈ S := ⟨1, Nat.one_pos, by simp [f]⟩
    have hpre_open : IsOpen (f ⁻¹' (S : Set UnitAddCircle)) := hopen.preimage hf_cont
    obtain ⟨δ, hδpos, hδball⟩ :=
      Metric.isOpen_iff.mp hpre_open (Real.sqrt 2) h1S
    let r : ℝ := min δ (1 / 4)
    have hrpos : 0 < r := lt_min hδpos (by norm_num)
    have hS_cnt : (S : Set UnitAddCircle).Countable := by
      refine (countable_range (fun n : ℕ ↦ ((n : ℝ) * Real.sqrt 2 : UnitAddCircle))).mono ?_
      rintro _ ⟨n, -, rfl⟩
      exact mem_range_self n
    have hinj : Set.InjOn f (Metric.ball (Real.sqrt 2) r) := by
      intro x hx y hy hxy
      have hsub : x - y ∈ AddSubgroup.zmultiples (1 : ℝ) := by
        rw [← QuotientAddGroup.eq_zero_iff]
        change (x : UnitAddCircle) - (y : UnitAddCircle) = 0
        rw [sub_eq_zero]
        exact hxy
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
      have hdist : |x - y| < 1 / 2 := by
        have hx' : |x - Real.sqrt 2| < r := by simpa [Real.dist_eq] using hx
        have hy' : |y - Real.sqrt 2| < r := by simpa [Real.dist_eq] using hy
        have hrle : r ≤ 1 / 4 := min_le_right _ _
        calc |x - y| = |(x - Real.sqrt 2) - (y - Real.sqrt 2)| := by ring_nf
          _ ≤ |x - Real.sqrt 2| + |y - Real.sqrt 2| := abs_sub _ _
          _ < r + r := add_lt_add hx' hy'
          _ ≤ 1 / 4 + 1 / 4 := add_le_add hrle hrle
          _ = 1 / 2 := by norm_num
      have hm_eq : x - y = (m : ℝ) := by simpa using hm.symm
      rw [hm_eq] at hdist
      have hm0 : m = 0 := by
        by_contra hne0
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne0
        linarith
      subst hm0
      exact sub_eq_zero.mp (by simpa using hm_eq)
    have hball_sub : f '' Metric.ball (Real.sqrt 2) r ⊆ (S : Set UnitAddCircle) := by
      rintro _ ⟨x, hx, rfl⟩
      exact hδball (Metric.ball_subset_ball (min_le_left _ _) hx)
    have hball_cnt : (Metric.ball (Real.sqrt 2) r).Countable := by
      have hS_sub_cnt : Countable (S : Set UnitAddCircle) := hS_cnt.to_subtype
      have hcnt_sub : Countable (Metric.ball (Real.sqrt 2) r) :=
        @Function.Injective.countable _ _ hS_sub_cnt
          (fun x : Metric.ball (Real.sqrt 2) r ↦
            (⟨f x.1, hball_sub ⟨x.1, x.2, rfl⟩⟩ : (S : Set UnitAddCircle)))
          (fun x y h ↦ Subtype.ext (hinj x.2 y.2 (congr_arg Subtype.val h)))
      exact countable_coe_iff.mp hcnt_sub
    have hcard : #(Metric.ball (Real.sqrt 2) r) = Cardinal.continuum := by
      rw [Real.ball_eq_Ioo]
      exact Cardinal.mk_Ioo_real (by linarith)
    have hle : #(Metric.ball (Real.sqrt 2) r) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hball_cnt
    exact (not_le_of_gt Cardinal.aleph0_lt_continuum) (hcard ▸ hle)
  exact ⟨S, hne, hpre, hnot_grp, hnot_open⟩

end NonOpenExample

section Cellularity

/-- Every compact topological group has countable cellularity (the Suslin property), via Haar
measure. -/
theorem hasSuslinProperty_of_compactSpace_t2_group (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] : HasSuslinProperty K := by
  rw [hasSuslinProperty_iff, cellularity_def]
  refine csSup_le (nonempty_cellularity_set K) ?_
  rintro κ ⟨C, hC, rfl⟩
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts K :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : MeasureTheory.Measure K := MeasureTheory.Measure.haarMeasure K₀
  have hμ_univ : μ Set.univ = 1 := MeasureTheory.Measure.haarMeasure_self
  let C_n : ℕ → Set (Set K) := fun n ↦ {U ∈ C | (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) ≤ μ U}
  have hC_cov : C ⊆ ⋃ n : ℕ, C_n n := by
    intro U hUC
    have hpos : 0 < μ U := (hC.isOpen hUC).measure_pos μ (hC.nonempty hUC)
    have hlt_top : μ U < ⊤ :=
      (MeasureTheory.measure_mono (Set.subset_univ U)).trans_lt (by rw [hμ_univ]; simp)
    have hrpos : 0 < (μ U).toReal := ENNReal.toReal_pos hpos.ne' hlt_top.ne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hrpos
    refine mem_iUnion.mpr ⟨n, hUC, ?_⟩
    rw [← ENNReal.ofReal_toReal hlt_top.ne]
    have hofReal : (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one]
      congr 1
      norm_cast
    rw [hofReal]
    exact ENNReal.ofReal_le_ofReal hn.le
  have hCn_fin : ∀ n : ℕ, (C_n n).Finite := fun n ↦ by
    by_contra hinf
    obtain ⟨F, hFC, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
    have hdisj : (F : Set (Set K)).PairwiseDisjoint id := fun U hU V hV huv ↦
      hC.pairwiseDisjoint (hFC hU).1 (hFC hV).1 huv
    have hmeas : ∀ U ∈ F, MeasurableSet U := fun U hU ↦ (hC.isOpen (hFC hU).1).measurableSet
    have hbi : μ (⋃ U ∈ F, U) = ∑ U ∈ F, μ U :=
      MeasureTheory.measure_biUnion_finset hdisj hmeas
    have hsum_le : (F.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) ≤ μ (⋃ U ∈ F, U) := by
      rw [hbi]
      calc (F.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1))
          = ∑ _U ∈ F, ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) := by simp [nsmul_eq_mul]
        _ ≤ ∑ U ∈ F, μ U := Finset.sum_le_sum fun U hU ↦ (hFC hU).2
    have hle1 : (F.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) ≤ 1 :=
      hsum_le.trans ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq hμ_univ)
    rw [hFcard, mul_one_div, ENNReal.div_le_iff (by simp) (by simp), one_mul] at hle1
    have hnat : n + 2 ≤ n + 1 := by exact_mod_cast hle1
    omega
  have hC_cnt : C.Countable := (countable_iUnion fun n ↦ (hCn_fin n).countable).mono hC_cov
  exact Cardinal.mk_le_aleph0_iff.mpr hC_cnt.to_subtype

/-- Every precompact $T_2$ topological group has countable cellularity (the Suslin property),
since it embeds as a dense subgroup of its compact $T_2$ Raïkov completion. -/
theorem hasSuslinProperty_of_isPrecompact_t2_group (H : Type*) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [TopologicalGroup.IsPrecompact H] :
    HasSuslinProperty H := by
  have hK : HasSuslinProperty (RaikovCompletion H) :=
    hasSuslinProperty_of_compactSpace_t2_group (RaikovCompletion H)
  have hrange : HasSuslinProperty (Set.range (RaikovCompletion.coeHom H)) :=
    ((RaikovCompletion.denseRange_coeHom H).hasSuslinProperty_subtype_iff).mpr hK
  let e : H ≃ₜ Set.range (RaikovCompletion.coeHom H) :=
    (RaikovCompletion.isEmbedding_coeHom H).toHomeomorph
  exact (Homeomorph.hasSuslinProperty_iff e).mpr hrange

/-- Every nonempty precompact subsemigroup of a $T_2$ topological group $G$ has countable
cellularity. -/
theorem cor_1212_hasSuslinProperty_of_isPrecompactSet_subsemigroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (S : Subsemigroup G)
    (hne : (S : Set G).Nonempty) (hpre : IsPrecompactSet (S : Set G)) :
    HasSuslinProperty (S : Set G) := by
  obtain ⟨H, hH_coe, -, hH_pre⟩ :=
    prop_8102_topologicalClosure_subgroup_of_isPrecompactSet S hne hpre
  have : TopologicalGroup.IsPrecompact H := hH_pre
  have hH_suslin : HasSuslinProperty H := hasSuslinProperty_of_isPrecompact_t2_group H
  let S₀ : Set H := Subtype.val ⁻¹' (S : Set G)
  have hS₀_dense : Dense S₀ := by
    rw [dense_iff_closure_eq]
    ext ⟨x, hx⟩
    simp only [mem_univ, iff_true]
    have hcl : closure S₀ = Subtype.val ⁻¹' closure ((Subtype.val : H → G) '' S₀) :=
      IsInducing.subtypeVal.closure_eq_preimage_closure_image S₀
    have himg : (Subtype.val : H → G) '' S₀ = (S : Set G) := by
      ext y
      simp only [S₀, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hy⟩ ↦ hy,
        fun hy ↦ ⟨show y ∈ (H : Set G) from hH_coe.symm ▸ subset_closure hy, hy⟩⟩
    rw [hcl, himg, mem_preimage, ← hH_coe]
    exact hx
  have hS₀_suslin : HasSuslinProperty S₀ :=
    (hS₀_dense.hasSuslinProperty_subtype_iff).mpr hH_suslin
  let e : (S : Set G) ≃ₜ S₀ :=
    { toFun := fun x ↦ ⟨⟨x.1, show x.1 ∈ (H : Set G) from hH_coe.symm ▸ subset_closure x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact (Homeomorph.hasSuslinProperty_iff e).mpr hS₀_suslin

/-- Every open pseudocompact submonoid of a $T_2$ topological group $G$ has countable
cellularity. -/
theorem cor_1212_hasSuslinProperty_of_isOpen_isPseudocompact_submonoid {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (S : Submonoid G)
    (hopen : IsOpen (S : Set G)) [IsPseudocompact (S : Set G)] :
    HasSuslinProperty (S : Set G) :=
  cor_1212_hasSuslinProperty_of_isPrecompactSet_subsemigroup S.toSubsemigroup
    ⟨1, S.one_mem⟩ (lemma_810_isPrecompactSet_of_isOpen_isPseudocompact_submonoid S hopen)

/-- Since every Tychonoff countably compact space is pseudocompact, every open countably compact
submonoid of a $T_2$ topological group $G$ has countable cellularity. -/
theorem remark_164_hasSuslinProperty_of_isOpen_countablyCompact_submonoid {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (S : Submonoid G)
    (hopen : IsOpen (S : Set G)) [CountablyCompactSpace (S : Set G)] :
    HasSuslinProperty (S : Set G) :=
  cor_1212_hasSuslinProperty_of_isOpen_isPseudocompact_submonoid S hopen

end Cellularity

end Papers.arxiv_2012_10570
