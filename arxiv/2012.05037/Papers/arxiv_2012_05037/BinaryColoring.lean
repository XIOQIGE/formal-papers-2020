module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Tamás Schwarcz, "Rainbow
   and monochromatic circuits and cuts in binary matroids", arXiv:2012.05037,
   https://arxiv.org/abs/2012.05037v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05037.Basic
public import Papers.arxiv_2012_05037.RankLossGraph

import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
import PaperLib.Combinatorics.ExtremalGraphTheory.RegularGirth
import PaperLib.Combinatorics.Matroid.UniformTutte
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rainbow and Monochromatic Circuits and Cuts in Binary Matroids

Main theorems formalized under standard Lean axioms for binary matroid colorings:

* **Alternative theorems and binary characterization**: rainbow circuit vs. monochromatic cut
  alternative and its dual (`IsBinary.not_isRainbowCircuitFree_or_exists_monochromatic_isCocircuit`,
  `IsBinary.not_isRainbowCutFree_or_exists_monochromatic_isCircuit`), color-class cut/circuit
  corollaries (`IsBinary.exists_colorClass_isCocircuit_of_isRainbowCircuitFree`,
  `IsBinary.exists_colorClass_isCircuit_of_isRainbowCutFree`), standardness of rank-preserving
  rainbow circuit-free colorings (`IsBinary.isStandardColoring_of_isRainbowCircuitFree`,
  `IsBinary.exists_parallelClass_colorClass_of_isRainbowCircuitFree`), and the complete standard
  coloring characterization of binary matroids (`isBinary_iff_forall_isStandardColoring`).
* **Greene–Magnanti and locally strongly base-orderable pairs**: re-export of Greene–Magnanti
  partition basis exchange (`greene_magnanti_partition_exchange`), local strong base orderability
  (`IsLocallyStronglyBaseOrderable`), and its binary standard-coloring characterization
  (`IsBinary.isLocallyStronglyBaseOrderable_iff_exists_isStandardColoring`,
  `IsBinary.not_isLocallyStronglyBaseOrderable_of_disjoint_simple`).
* **Covering number reductions and cographic rank-loss constructions**: coloring bridge to the
  Bérczi–Schwarcz–Yamaguchi partition-reduction conjecture
  (`bercziSchwarczYamaguchiPartitionReductionConjecture_iff_isRainbowCircuitFree`), arbitrarily
  large color classes in rank-preserving cographic colorings
  (`exists_two_colorable_isBinary_rankPreserving_large_colorClass`), and unavoidable
  constant-fraction rank loss (`⌈(6/7) r⌉`) for bounded color classes of size at most `3`
  (`exists_two_colorable_connected_isBinary_rank_loss`).

## Source correspondence

In `binary_matroids.tex`:
* Section 3.2: , ,
  .
* Section 3.3: .
* Section 4.1: , `\eqref{eq:sbo}`, .
* Section 4.2: , , `\corrank`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Function
open scoped BigOperators Matroid

namespace Papers.arxiv_2012_05037

/-! ### 1. Alternative Theorems and Standard Coloring Characterization of Binary Matroids -/

section RainbowAlternative

variable {α γ : Type*}

private lemma coloringPartitionMatroid_isCocircuit_colorClass {M : Matroid α} [M.Finite]
    {c : α → γ} {k₀ : γ} (hk₀ : k₀ ∈ c '' M.E) :
    (coloringPartitionMatroid M c).IsCocircuit (colorClass M c k₀) := by
  let N := coloringPartitionMatroid M c
  let K := colorClass M c k₀
  let H := N.E \ K
  have hKE : K ⊆ N.E := colorClass_subset_ground M c k₀
  have hc_img : c '' M.E = insert k₀ (c '' H) := by
    ext k; simp only [mem_insert_iff, mem_image, H, mem_sdiff]
    refine ⟨?_, fun h ↦ h.elim (fun h ↦ h ▸ hk₀) fun ⟨e, ⟨heE, _⟩, hce⟩ ↦ ⟨e, heE, hce⟩⟩
    rintro ⟨e, heE, rfl⟩
    by_cases he : c e = k₀
    · exact Or.inl he
    · exact Or.inr ⟨e, ⟨heE, fun hxK ↦ he hxK.2⟩, rfl⟩
  have hk₀_not : k₀ ∉ c '' H := by rintro ⟨e, ⟨heE, hne⟩, rfl⟩; exact hne ⟨heE, rfl⟩
  have hH_flat : N.IsFlat H := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_) (N.subset_closure H sdiff_subset)
    have hxE : x ∈ N.E := N.mem_ground_of_mem_closure hx
    by_contra hxH
    have hxK : x ∈ K := by
      have : x ∈ N.E \ H := ⟨hxE, hxH⟩
      rwa [sdiff_sdiff_cancel_left hKE] at this
    have hcx : c x = k₀ := hxK.2
    have hrk_eq := (N.mem_closure_iff_rk_insert_eq (N.isRkFinite_set H) hxE).mp hx
    have h1 : N.rk H = (c '' H).ncard := coloringPartitionMatroid_rk_eq sdiff_subset
    have h2 : N.rk (insert x H) = (c '' insert x H).ncard :=
      coloringPartitionMatroid_rk_eq (insert_subset hxE sdiff_subset)
    rw [h1, h2, Set.image_insert_eq, hcx,
      Set.ncard_insert_of_notMem hk₀_not (M.ground_finite.sdiff.image c)] at hrk_eq
    omega
  have hH_hyp : N.IsHyperplane H := by
    rw [Matroid.isHyperplane_iff_rk_add_one_eq_rank]
    refine ⟨hH_flat, ?_⟩
    have hrkH : N.rk H = (c '' H).ncard := coloringPartitionMatroid_rk_eq sdiff_subset
    rw [hrkH, ← N.rk_ground, coloringPartitionMatroid_ground,
      coloringPartitionMatroid_rk_eq Subset.rfl, hc_img,
      Set.ncard_insert_of_notMem hk₀_not (M.ground_finite.sdiff.image c)]
  exact (Matroid.isCocircuit_iff_compl_isHyperplane.mpr ⟨hH_hyp, hKE⟩)

private lemma exists_rainbow_subset_image_eq' {c : α → γ} (X : Set α) :
    ∃ I ⊆ X, IsRainbowSet c I ∧ c '' I = c '' X := by
  classical
  let pick : c '' X → α := fun y ↦ Classical.choose y.2
  have hpick (y : c '' X) : pick y ∈ X ∧ c (pick y) = y.1 := Classical.choose_spec y.2
  refine ⟨Set.range pick, by rintro _ ⟨y, rfl⟩; exact (hpick y).1, ?_,
    Subset.antisymm (Set.image_mono (by rintro _ ⟨y, rfl⟩; exact (hpick y).1)) ?_⟩
  · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ heq
    exact congr_arg pick (Subtype.ext ((hpick y₁).2.symm.trans (heq.trans (hpick y₂).2)))
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨pick ⟨c x, x, hx, rfl⟩, ⟨⟨c x, x, hx, rfl⟩, rfl⟩, (hpick ⟨c x, x, hx, rfl⟩).2⟩

private lemma indep_isBase_of_ncard_eq_rank {M : Matroid α} [M.Finite] {B : Set α}
    (hB : M.Indep B) (hcard : B.ncard = M.rank) : M.IsBase B :=
  Matroid.Indep.isBase_of_maximal hB fun J hJ hBJ ↦ by
    have hle : J.ncard ≤ B.ncard := by
      rw [hcard, ← Matroid.Indep.rk_eq_ncard hJ]
      exact M.rk_le_rank J
    exact Set.eq_of_subset_of_ncard_le hBJ hle
      (M.set_finite J (Matroid.Indep.subset_ground hJ))

private lemma exists_monochromatic_isCocircuit_of_isBinary_aux :
    ∀ (n : ℕ) {α γ : Type*} (M : Matroid α) [M.Finite] [M.Nonempty], M.IsBinary →
      ∀ (c : α → γ), IsRainbowCircuitFree M c → numColors M c = M.rank → M.E.ncard = n →
      ∃ K : Set α, M.IsCocircuit K ∧ IsMonochromaticSet c K := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α γ M _ _ hM c hrcf hnum hn
    let N := coloringPartitionMatroid M c
    have hN_fin : N.Finite := inferInstance
    have hN_ll : N.Loopless := coloringPartitionMatroid_loopless M c
    have hN_bin : N.IsBinary := (coloringPartitionMatroid_isUnitPartitionMatroid M c).isBinary
    have hred : N.IsReduction M :=
      isRainbowCircuitFree_iff_coloringPartitionMatroid_isReduction.mp hrcf
    have hrank : N.rank = M.rank := (coloringPartitionMatroid_rank_eq_numColors M c).trans hnum
    have herank : N.eRank = M.eRank := by
      rw [← N.cast_rank_eq, ← M.cast_rank_eq, hrank]
    have hrp : N.IsRankPreservingReduction M := ⟨hred, herank⟩
    by_cases hNM : N = M
    · obtain ⟨e₀, he₀⟩ := M.ground_nonempty
      refine ⟨colorClass M c (c e₀), ?_, colorClass_isMonochromaticSet M c (c e₀)⟩
      rw [← hNM]
      exact coloringPartitionMatroid_isCocircuit_colorClass ⟨e₀, he₀, rfl⟩
    · obtain ⟨F, hFflat, hFne, hFssub, hNS, _⟩ :=
        hM.exists_proper_isFlat_isRankPreservingReduction hN_bin hrp hNM
      have hFE : F ⊆ M.E := hFflat.subset_ground
      have hdisj : Disjoint (M ↾ F).E (M ／ F).E := by
        rw [Matroid.restrict_ground_eq, Matroid.contract_ground]; exact disjoint_sdiff_right
      let S : Matroid α := (M ↾ F).disjointSum (M ／ F) hdisj
      change N.IsRankPreservingReduction S at hNS
      have hC_ne : (M.E \ F).Nonempty := Set.exists_of_ssubset hFssub
      have hC_fin : (M ／ F).Finite := ⟨M.ground_finite.sdiff⟩
      have hC_nonempty : (M ／ F).Nonempty := ⟨hC_ne⟩
      have hC_bin : (M ／ F).IsBinary := hM.contract F
      have hC_rcf : IsRainbowCircuitFree (M ／ F) c := by
        rw [isRainbowCircuitFree_iff_forall_isRainbowSet_indep]
        intro I hIC hrb
        rw [Matroid.contract_ground] at hIC
        have hNI : N.Indep I := coloringPartitionMatroid_indep_iff.mpr ⟨hIC.trans sdiff_subset, hrb⟩
        have hSI : S.Indep I := hNS.isReduction.2 I hNI
        rw [Matroid.disjointSum_indep_iff, Matroid.contract_ground] at hSI
        rw [inter_eq_self_of_subset_left hIC] at hSI
        exact hSI.2.1
      have hC_card_lt : (M ／ F).E.ncard < n := by
        rw [Matroid.contract_ground, ← hn]
        refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun hEq ↦ ?_⟩)
          M.ground_finite
        obtain ⟨x, hxF⟩ := hFne
        exact (hEq ▸ hFE hxF).2 hxF
      have hF_le : (c '' F).ncard ≤ M.rk F := by
        obtain ⟨I, hIF, hrb, himg⟩ := exists_rainbow_subset_image_eq' (c := c) F
        have hNI : N.Indep I := coloringPartitionMatroid_indep_iff.mpr ⟨hIF.trans hFE, hrb⟩
        have hSI : S.Indep I := hNS.isReduction.2 I hNI
        rw [Matroid.disjointSum_indep_iff, Matroid.restrict_ground_eq] at hSI
        rw [inter_eq_self_of_subset_left hIF] at hSI
        have hMI : M.Indep I := hSI.1.of_restrict
        rw [← himg, Set.InjOn.ncard_image hrb, ← hMI.rk_eq_ncard]
        exact M.rk_mono hIF
      have hC_le : numColors (M ／ F) c ≤ (M ／ F).rank := hC_rcf.numColors_le_rank
      have hrk_sum : M.rk F + (M ／ F).rank = M.rank := by
        have h := M.contract_rk_add_rk_eq F (M.E \ F)
        rw [Set.union_comm, Set.union_sdiff_cancel hFE, Matroid.rk_ground,
          ← Matroid.contract_ground (M := M) (C := F), Matroid.rk_ground, add_comm] at h
        exact h
      have hE_le : numColors M c ≤ (c '' F).ncard + numColors (M ／ F) c := by
        rw [numColors_def, numColors_def, Matroid.contract_ground]
        conv_lhs => rw [← Set.union_sdiff_cancel hFE, Set.image_union]
        exact Set.ncard_union_le _ _
      have hC_num : numColors (M ／ F) c = (M ／ F).rank := by omega
      obtain ⟨K, hKC, hKmono⟩ :=
        ih (M ／ F).E.ncard hC_card_lt (M ／ F) hC_bin c hC_rcf hC_num rfl
      exact ⟨K, (Matroid.contract_isCocircuit_iff.mp hKC).1, hKmono⟩

/-- **Alternative Theorem for Binary Matroid Colorings (Circuit vs. Cut)**: if `M` is a finite,
nonempty binary matroid and `c` colors `M.E` with `M.rank` colors, then `M` either contains a
rainbow circuit or a monochromatic cocircuit (cut). -/
theorem IsBinary.not_isRainbowCircuitFree_or_exists_monochromatic_isCocircuit
    {M : Matroid α} [M.Finite] [M.Nonempty] (hM : M.IsBinary)
    {c : α → γ} (hnum : numColors M c = M.rank) :
    ¬ IsRainbowCircuitFree M c ∨ ∃ K : Set α, M.IsCocircuit K ∧ IsMonochromaticSet c K := by
  by_cases hrcf : IsRainbowCircuitFree M c
  · exact Or.inr (exists_monochromatic_isCocircuit_of_isBinary_aux M.E.ncard M hM c hrcf hnum rfl)
  · exact Or.inl hrcf

/-- **Alternative Theorem for Binary Matroid Colorings (Cut vs. Circuit, Dual Form)**: if `M` is a
finite, nonempty binary matroid and `c` colors `M.E` with `M.E.ncard - M.rank` colors, then `M`
either contains a rainbow cocircuit (cut) or a monochromatic circuit. -/
theorem IsBinary.not_isRainbowCutFree_or_exists_monochromatic_isCircuit
    {M : Matroid α} [M.Finite] [M.Nonempty] (hM : M.IsBinary)
    {c : α → γ} (hnum : numColors M c = M.E.ncard - M.rank) :
    ¬ IsRainbowCutFree M c ∨ ∃ C : Set α, M.IsCircuit C ∧ IsMonochromaticSet c C := by
  have hdual_rank : M✶.rank = M.E.ncard - M.rank := by
    have h := M.rank_add_dual_rank; omega
  have hnum' : numColors M✶ c = M✶.rank := by rw [numColors_dual, hdual_rank, hnum]
  rcases IsBinary.not_isRainbowCircuitFree_or_exists_monochromatic_isCocircuit hM.dual hnum' with
    h | h
  · exact Or.inl (by rwa [isRainbowCutFree_iff_dual_isRainbowCircuitFree])
  · obtain ⟨C, hC, hmono⟩ := h
    exact Or.inr ⟨C, Matroid.dual_isCocircuit_iff.mp hC, hmono⟩

/-- **Monochromatic-Cut Color Class Corollary**: if a finite, nonempty binary matroid `M` has a
rainbow circuit-free coloring `c` using `M.rank` colors, then at least one nonempty color class of
`c` is a cocircuit (cut) of `M`. -/
theorem IsBinary.exists_colorClass_isCocircuit_of_isRainbowCircuitFree
    {M : Matroid α} [M.Finite] [M.Nonempty] (hM : M.IsBinary)
    {c : α → γ} (hrcf : IsRainbowCircuitFree M c) (hnum : numColors M c = M.rank) :
    ∃ k ∈ c '' M.E, M.IsCocircuit (colorClass M c k) := by
  have hK :=
    (IsBinary.not_isRainbowCircuitFree_or_exists_monochromatic_isCocircuit hM hnum).resolve_left
      (not_not.mpr hrcf)
  obtain ⟨K, hKcoc, hKmono⟩ := hK
  obtain ⟨k, hKsub⟩ :=
    (isMonochromaticSet_iff_exists_subset_colorClass hKcoc.subset_ground).mp hKmono
  have hk_mem : k ∈ c '' M.E := by
    obtain ⟨e, heK⟩ := hKcoc.nonempty
    exact ⟨e, (hKsub heK).1, (hKsub heK).2⟩
  refine ⟨k, hk_mem, ?_⟩
  suffices hEq : K = colorClass M c k by rwa [← hEq]
  refine Subset.antisymm hKsub (fun e he_cl ↦ by_contra fun heK ↦ ?_)
  have himg_eq : c '' (M.E \ K) = c '' M.E := by
    refine Subset.antisymm (Set.image_mono sdiff_subset) ?_
    rintro k' ⟨x, hxE, rfl⟩
    by_cases hck : c x = k
    · exact ⟨e, ⟨he_cl.1, heK⟩, he_cl.2.trans hck.symm⟩
    · exact ⟨x, ⟨hxE, fun hxK ↦ hck (hKsub hxK).2⟩, rfl⟩
  obtain ⟨B, hBsub, hBrb, hBimg⟩ := exists_rainbow_subset_image_eq' (c := c) (M.E \ K)
  have hB_ind : M.Indep B := hrcf.indep_of_isRainbowSet (hBsub.trans sdiff_subset) hBrb
  have hB_card : B.ncard = M.rank := by
    rw [← Set.InjOn.ncard_image hBrb, hBimg, himg_eq, ← numColors_def, hnum]
  have hH_compl : M.IsHyperplane (M.E \ K) :=
    (Matroid.isCocircuit_iff_compl_isHyperplane.mp hKcoc).1
  have hrk_compl : M.rk (M.E \ K) + 1 = M.rank :=
    (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH_compl).2
  have hle_rk : B.ncard ≤ M.rk (M.E \ K) := by
    rw [← Matroid.Indep.rk_eq_ncard hB_ind]
    exact M.rk_mono hBsub
  omega

/-- **Monochromatic-Circuit Color Class Corollary (Dual Form)**: if a finite, nonempty binary
matroid `M` has a rainbow cut-free coloring `c` using `M.E.ncard - M.rank` colors, then at least
one nonempty color class of `c` is a circuit of `M`. -/
theorem IsBinary.exists_colorClass_isCircuit_of_isRainbowCutFree
    {M : Matroid α} [M.Finite] [M.Nonempty] (hM : M.IsBinary)
    {c : α → γ} (hrcutf : IsRainbowCutFree M c) (hnum : numColors M c = M.E.ncard - M.rank) :
    ∃ k ∈ c '' M.E, M.IsCircuit (colorClass M c k) := by
  have hdual_rank : M✶.rank = M.E.ncard - M.rank := by
    have h := M.rank_add_dual_rank; omega
  have hnum' : numColors M✶ c = M✶.rank := by rw [numColors_dual, hdual_rank, hnum]
  obtain ⟨k, hk, hcoc⟩ := IsBinary.exists_colorClass_isCocircuit_of_isRainbowCircuitFree hM.dual
    (isRainbowCutFree_iff_dual_isRainbowCircuitFree.mp hrcutf) hnum'
  exact ⟨k, hk, Matroid.dual_isCocircuit_iff.mp hcoc⟩

private lemma isFlat_of_restrict_isFlat {M : Matroid α} {R F : Set α}
    (hR : M.IsFlat R) (hF : (M ↾ R).IsFlat F) : M.IsFlat F := by
  have hFR : F ⊆ R := hF.subset_ground
  have hRE : R ⊆ M.E := hR.subset_ground
  rw [Matroid.isFlat_iff_closure_eq]
  refine Subset.antisymm ?_ (M.subset_closure F (hFR.trans hRE))
  have hcl_sub : M.closure F ⊆ R := by
    rw [← hR.closure]; exact M.closure_subset_closure hFR
  have hres_cl : (M ↾ R).closure F = M.closure F ∩ R := M.restrict_closure_eq hFR hRE
  rw [hF.closure, Set.inter_eq_self_of_subset_left hcl_sub] at hres_cl
  exact hres_cl.symm.subset

private lemma isBinary_isStandardColoring_aux :
    ∀ (r : ℕ) {α γ : Type*} (M : Matroid α) [M.Finite], M.IsBinary →
      ∀ (c : α → γ), IsRainbowCircuitFree M c → IsRankPreservingColoring M c →
      M.rank = r → IsStandardColoring M c := by
  intro r
  induction r with
  | zero =>
    intro α γ M _ _ c hrcf hrp hr
    have _ : M.Loopless := hrcf.loopless
    have hE_empty : M.E = ∅ := by
      by_contra hne
      obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have h1 : 1 ≤ M.rk {e} := by
        rw [(M.isNonloop_of_loopless he).indep.rk_eq_ncard, Set.ncard_singleton]
      have h2 := M.rk_le_rank {e}
      omega
    have hbot : ∀ i : Fin M.rank, False := fun i ↦ Nat.not_lt_zero i.1 (hr ▸ i.2)
    refine ⟨fun i ↦ (hbot i).elim, fun i ↦ (hbot i).elim, ?_,
      fun i ↦ (hbot i).elim, ?_, fun i ↦ (hbot i).elim⟩
    · ext y; simp only [mem_range, mem_image, hE_empty, mem_empty_iff_false, false_and,
        exists_false, iff_false, not_exists]
      exact fun i _ ↦ (hbot i).elim
    · ext x; simp only [mem_iUnion, hE_empty, mem_empty_iff_false, iff_false, not_exists]
      exact fun i _ ↦ (hbot i).elim
  | succ r ih =>
    intro α γ M _ hM c hrcf hrp hr
    have _ : M.Loopless := hrcf.loopless
    have hE_ne : M.E.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0 : M.rank = 0 := by rw [← M.rk_ground, hemp, M.rk_empty]
      omega
    have _ : M.Nonempty := ⟨hE_ne⟩
    have hnum : numColors M c = M.rank := hrp
    obtain ⟨k_top, hk_top_mem, hcoc⟩ :=
      IsBinary.exists_colorClass_isCocircuit_of_isRainbowCircuitFree hM hrcf hnum
    let R : Set α := M.E \ colorClass M c k_top
    have hH : M.IsHyperplane R := (Matroid.isCocircuit_iff_compl_isHyperplane.mp hcoc).1
    have hRE : R ⊆ M.E := hH.subset_ground
    have hrkR : M.rk R + 1 = M.rank := (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
    have hMR_fin : (M ↾ R).Finite := ⟨M.set_finite R hRE⟩
    have hMR_ll : (M ↾ R).Loopless := Matroid.loopless_iff_forall_isNonloop.mpr fun e he ↦
      Matroid.restrict_isNonloop_iff.mpr ⟨M.isNonloop_of_loopless (hRE he), he⟩
    have hMR_bin : (M ↾ R).IsBinary := hM.restrict hRE
    have hMR_rcf : IsRainbowCircuitFree (M ↾ R) c := hrcf.restrict hRE
    have hMR_rank : (M ↾ R).rank = r := by
      rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, M.restrict_rk_eq Subset.rfl]; omega
    have hc_img_split : c '' M.E = insert k_top (c '' R) := by
      ext k; simp only [mem_insert_iff, mem_image, R, mem_sdiff]
      refine ⟨?_, fun h ↦ h.elim (fun h ↦ h ▸ hk_top_mem) fun ⟨e, ⟨heE, _⟩, hce⟩ ↦ ⟨e, heE, hce⟩⟩
      rintro ⟨e, heE, rfl⟩
      by_cases he : c e = k_top
      · exact Or.inl he
      · exact Or.inr ⟨e, ⟨heE, fun hxK ↦ he hxK.2⟩, rfl⟩
    have hk_top_not_R : k_top ∉ c '' R := by rintro ⟨e, ⟨heE, hne⟩, rfl⟩; exact hne ⟨heE, rfl⟩
    have hMR_rp : IsRankPreservingColoring (M ↾ R) c := by
      rw [isRankPreservingColoring_def, numColors_restrict, hMR_rank]
      have hcard := congr_arg Set.ncard hc_img_split
      rw [Set.ncard_insert_of_notMem hk_top_not_R ((M.set_finite R hRE).image c),
        ← numColors_def, hnum, hr] at hcard
      omega
    obtain ⟨k0, hk0inj, hk0range, hflat0⟩ :=
      isStandardColoring_iff_isFlat.mp (ih (M ↾ R) hMR_bin c hMR_rcf hMR_rp hMR_rank)
    let k' : Fin r → γ := fun a ↦ k0 (Fin.cast hMR_rank.symm a)
    have hk'inj : Function.Injective k' := fun a₁ a₂ heq ↦
      Fin.cast_injective hMR_rank.symm (hk0inj heq)
    have hk'range : Set.range k' = c '' R := by
      rw [← Matroid.restrict_ground_eq (M := M) (R := R), ← hk0range]
      ext y; simp only [mem_range, k']
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨Fin.cast hMR_rank.symm a, ha⟩,
        fun ⟨b, hb⟩ ↦ ⟨Fin.cast hMR_rank b, by simpa using hb⟩⟩
    have hflat' : ∀ a : Fin r, (M ↾ R).IsFlat (⋃ b ≤ a, colorClass (M ↾ R) c (k' b)) :=
      fun a ↦ by
        have hEq : (⋃ b ≤ a, colorClass (M ↾ R) c (k' b)) =
            ⋃ b ≤ Fin.cast hMR_rank.symm a, colorClass (M ↾ R) c (k0 b) := by
          ext x; simp only [mem_iUnion, exists_prop]
          refine ⟨fun ⟨b, hba, hx⟩ ↦ ⟨Fin.cast hMR_rank.symm b, hba, hx⟩,
            fun ⟨b, hba, hx⟩ ↦ ⟨Fin.cast hMR_rank b, hba, by simpa [k'] using hx⟩⟩
        rw [hEq]
        exact hflat0 (Fin.cast hMR_rank.symm a)
    let k : Fin M.rank → γ := fun i ↦
      if hi : i.1 < r then k' ⟨i.1, hi⟩ else k_top
    have hk_castSucc (a : Fin r) : k ⟨a.1, by omega⟩ = k' a := by simp [k, a.2]
    have hk_last : k ⟨r, by omega⟩ = k_top := by simp [k]
    have hk_inj : Function.Injective k := fun i₁ i₂ heq ↦ by
      by_cases h₁ : i₁.1 < r <;> by_cases h₂ : i₂.1 < r
      · simp only [k, h₁, h₂, ↓reduceDIte] at heq
        exact Fin.ext (Fin.mk.inj (hk'inj heq))
      · simp only [k, h₁, h₂, ↓reduceDIte] at heq
        exact False.elim (hk_top_not_R (hk'range ▸ heq ▸ mem_range_self _))
      · simp only [k, h₁, h₂, ↓reduceDIte] at heq
        exact False.elim (hk_top_not_R (hk'range ▸ heq.symm ▸ mem_range_self _))
      · exact Fin.ext (by have := i₁.2; have := i₂.2; omega)
    have hk_range : Set.range k = c '' M.E := by
      rw [hc_img_split]; ext y; simp only [mem_range, mem_insert_iff]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.1 < r
        · simp only [k, hi, ↓reduceDIte]; exact Or.inr (hk'range ▸ mem_range_self _)
        · simp [k, hi]
      · rintro (rfl | hy)
        · exact ⟨⟨r, by omega⟩, hk_last⟩
        · obtain ⟨a, ha⟩ := hk'range.symm.subset hy
          exact ⟨⟨a.1, by omega⟩, (hk_castSucc a).trans ha⟩
    refine isStandardColoring_iff_isFlat.mpr ⟨k, hk_inj, hk_range, fun i ↦ ?_⟩
    by_cases hi : i.1 < r
    · let a : Fin r := ⟨i.1, hi⟩
      have hU_eq : (⋃ j ≤ i, colorClass M c (k j)) = ⋃ b ≤ a, colorClass (M ↾ R) c (k' b) := by
        ext x; simp only [mem_iUnion, exists_prop]
        constructor
        · rintro ⟨j, hji, hx⟩
          have hjr : j.1 < r := lt_of_le_of_lt hji hi
          refine ⟨⟨j.1, hjr⟩, hji, ?_⟩
          rw [hk_castSucc ⟨j.1, hjr⟩] at hx
          have hxk : c x ∈ c '' R := by rw [hx.2, ← hk'range]; exact mem_range_self _
          have hxk_ne : c x ≠ k_top := fun h ↦ hk_top_not_R (h ▸ hxk)
          exact ⟨⟨hx.1, fun hxK ↦ hxk_ne hxK.2⟩, hx.2⟩
        · rintro ⟨b, hba, hxR, hcx⟩
          refine ⟨⟨b.1, by omega⟩, hba, hRE hxR, ?_⟩
          rwa [hk_castSucc b]
      rw [hU_eq]
      exact isFlat_of_restrict_isFlat hH.isFlat (hflat' a)
    · have hir : i.1 = r := by have := i.2; omega
      have hU_eq : (⋃ j ≤ i, colorClass M c (k j)) = M.E := by
        refine Subset.antisymm (iUnion₂_subset fun j _ ↦ colorClass_subset_ground M c (k j))
          fun x hxE ↦ ?_
        obtain ⟨j, hj⟩ := hk_range.symm.subset ⟨x, hxE, rfl⟩
        exact mem_iUnion₂.mpr ⟨j, by have := j.2; omega, hxE, hj.symm⟩
      rw [hU_eq]; exact M.ground_isFlat

/-- **Binary Rank-Preserving Rainbow Circuit-Free Colorings Are Standard**: every rainbow
circuit-free coloring of a finite binary matroid `M` using `M.rank` colors is standard. -/
theorem IsBinary.isStandardColoring_of_isRainbowCircuitFree
    {M : Matroid α} [M.Finite] (hM : M.IsBinary) {c : α → γ}
    (hrcf : IsRainbowCircuitFree M c) (hrp : IsRankPreservingColoring M c) :
    IsStandardColoring M c :=
  isBinary_isStandardColoring_aux M.rank M hM c hrcf hrp rfl

/-- **Parallel Color Class in Binary Rank-Preserving Colorings**: if a finite binary matroid `M`
of positive rank is colored with `M.rank` colors without a rainbow circuit, then at least one
nonempty color class is a parallel class of `M`. -/
theorem IsBinary.exists_parallelClass_colorClass_of_isRainbowCircuitFree
    {M : Matroid α} [M.Finite] (hM : M.IsBinary) {c : α → γ}
    (hrcf : IsRainbowCircuitFree M c) (hrp : IsRankPreservingColoring M c) (hr : 0 < M.rank) :
    ∃ k ∈ c '' M.E, ∃ e ∈ colorClass M c k, colorClass M c k = M.parallelClass e := by
  have _ : M.Loopless := hrcf.loopless
  exact (IsBinary.isStandardColoring_of_isRainbowCircuitFree hM hrcf
    hrp).exists_parallelClass_colorClass hr

/-- **Standard-Coloring Characterization of Binary Matroids**: a finite loopless matroid `M` is
binary if and only if every rainbow circuit-free `ℕ`-coloring of `M` with `M.rank` colors is
standard. -/
theorem isBinary_iff_forall_isStandardColoring {M : Matroid α} [M.Finite] [M.Loopless] :
    M.IsBinary ↔ ∀ c : α → ℕ, IsRainbowCircuitFree M c → IsRankPreservingColoring M c →
      IsStandardColoring M c := by
  refine ⟨fun hM c hrcf hrp ↦ IsBinary.isStandardColoring_of_isRainbowCircuitFree hM hrcf hrp,
    fun h ↦ ?_⟩
  by_contra hnb
  obtain ⟨c, hrcf, hrp, hnstd⟩ := exists_nonstandard_coloring_of_not_isBinary hnb
  exact hnstd (h c hrcf hrp)

/-- Universe-polymorphic (`Type`) formulation of `isBinary_iff_forall_isStandardColoring`. -/
theorem isBinary_iff_forall_isStandardColoring_type {M : Matroid α} [M.Finite] [M.Loopless] :
    M.IsBinary ↔ ∀ {δ : Type} (c : α → δ), IsRainbowCircuitFree M c → IsRankPreservingColoring M c →
      IsStandardColoring M c :=
  ⟨fun hM _ _ hrcf hrp ↦ IsBinary.isStandardColoring_of_isRainbowCircuitFree hM hrcf hrp,
    fun h ↦ isBinary_iff_forall_isStandardColoring.mpr (h (δ := ℕ))⟩

end RainbowAlternative

/-! ### 2. Greene–Magnanti Exchange and Locally Strongly Base-Orderable Basis Pairs -/

section LocallyStronglyBaseOrderable

variable {α : Type*}

/-- **Greene–Magnanti Partition Basis Exchange** (re-exported for paper correspondence): for any
two bases `B₁, B₂` of a finite-rank matroid `M` and any partition `{X i | i : ι}` of `B₁`, there
exists a partition `{Y i | i : ι}` of `B₂` such that `(B₁ \ X i) ∪ Y i` is a base of `M` for
every `i`. -/
theorem greene_magnanti_partition_exchange {ι : Type*} [Finite ι] {M : Matroid α}
    [M.RankFinite] {B₁ B₂ : Set α} (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    {X : ι → Set α} (hXdisj : Pairwise (Disjoint on X)) (hXcov : ⋃ i, X i = B₁) :
    ∃ Y : ι → Set α, Pairwise (Disjoint on Y) ∧ ⋃ i, Y i = B₂ ∧
      ∀ i, M.IsBase ((B₁ \ X i) ∪ Y i) :=
  hB₁.exists_partition_exchange hB₂ hXdisj hXcov

/-- Two bases `B₁` and `B₂` of a matroid `M` are *locally strongly base orderable* if there exists
a bijection `φ : α → α` from `B₁` onto `B₂` (`Set.BijOn φ B₁ B₂`) such that `(B₁ \ X) ∪ φ '' X`
is a base of `M` for every subset `X ⊆ B₁`. -/
def IsLocallyStronglyBaseOrderable (M : Matroid α) (B₁ B₂ : Set α) : Prop :=
  M.IsBase B₁ ∧ M.IsBase B₂ ∧
    ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧ ∀ ⦃X : Set α⦄, X ⊆ B₁ → M.IsBase ((B₁ \ X) ∪ φ '' X)

lemma isLocallyStronglyBaseOrderable_def (M : Matroid α) (B₁ B₂ : Set α) :
    IsLocallyStronglyBaseOrderable M B₁ B₂ ↔ M.IsBase B₁ ∧ M.IsBase B₂ ∧
      ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧ ∀ ⦃X : Set α⦄, X ⊆ B₁ → M.IsBase ((B₁ \ X) ∪ φ '' X) :=
  Iff.rfl

@[grind =] theorem isLocallyStronglyBaseOrderable_iff {M : Matroid α} {B₁ B₂ : Set α} :
    IsLocallyStronglyBaseOrderable M B₁ B₂ ↔ M.IsBase B₁ ∧ M.IsBase B₂ ∧
      ∃ φ : α → α, Set.BijOn φ B₁ B₂ ∧ ∀ ⦃X : Set α⦄, X ⊆ B₁ → M.IsBase ((B₁ \ X) ∪ φ '' X) :=
  Iff.rfl

/-- Characterization of `IsLocallyStronglyBaseOrderable` in terms of a bundled equivalence
`φ : B₁ ≃ B₂`. -/
theorem isLocallyStronglyBaseOrderable_iff_equiv {M : Matroid α} {B₁ B₂ : Set α} :
    IsLocallyStronglyBaseOrderable M B₁ B₂ ↔ M.IsBase B₁ ∧ M.IsBase B₂ ∧
      ∃ φ : B₁ ≃ B₂, ∀ X : Set B₁, M.IsBase ((B₁ \ ((↑) '' X)) ∪ (↑) '' (φ '' X)) := by
  classical
  refine ⟨fun ⟨hB₁, hB₂, φ, hbij, hstrong⟩ ↦ ⟨hB₁, hB₂, hbij.equiv φ, fun X ↦ ?_⟩,
    fun ⟨hB₁, hB₂, ψ, hψ⟩ ↦ ⟨hB₁, hB₂, fun a ↦ if ha : a ∈ B₁ then (ψ ⟨a, ha⟩ : α) else a,
      ?_, fun X hX ↦ ?_⟩⟩
  · have himg : (↑) '' ((hbij.equiv φ) '' X) = φ '' ((↑) '' X) := by
      ext b
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨hbij.equiv φ x, ⟨x, hx, rfl⟩, rfl⟩⟩
    rw [himg]
    exact hstrong (by rintro _ ⟨x, _, rfl⟩; exact x.2)
  · refine ⟨fun a ha ↦ by simp [ha], fun a ha b hb hab ↦ ?_, fun b hb ↦ ?_⟩
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact congrArg Subtype.val (ψ.injective (Subtype.ext hab))
    · exact ⟨(ψ.symm ⟨b, hb⟩).1, (ψ.symm ⟨b, hb⟩).2, by simp⟩
  · have hcoe : (↑) '' (Subtype.val ⁻¹' X : Set B₁) = X := by
      ext x; simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hX hx, hx⟩⟩
    have himg : (fun a ↦ if ha : a ∈ B₁ then (ψ ⟨a, ha⟩ : α) else a) '' X =
        (↑) '' (ψ '' (Subtype.val ⁻¹' X : Set B₁)) := by
      ext b; simp only [mem_image, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨a, haX, hab⟩ ↦ ⟨_, (ψ ⟨a, hX haX⟩).2, ⟨a, hX haX, haX, rfl⟩, by
          simpa [hX haX] using hab⟩,
        fun ⟨_, _, ⟨a, haB₁, haX, hψa⟩, hab⟩ ↦ ⟨a, haX, by
          simp only [haB₁, ↓reduceDIte]; exact (congrArg Subtype.val hψa).trans hab⟩⟩
    have hres := hψ (Subtype.val ⁻¹' X)
    rwa [hcoe, ← himg] at hres

/-- A matroid `M` is strongly base-orderable if and only if every pair of bases of `M` is locally
strongly base orderable. -/
theorem isStronglyBaseOrderable_iff_forall_isLocallyStronglyBaseOrderable {M : Matroid α} :
    M.IsStronglyBaseOrderable ↔
      ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ → IsLocallyStronglyBaseOrderable M B₁ B₂ :=
  ⟨fun h _ _ hB₁ hB₂ ↦ ⟨hB₁, hB₂, h hB₁ hB₂⟩, fun h _ _ hB₁ hB₂ ↦ (h hB₁ hB₂).2.2⟩

private lemma bijOn_fix_inter_of_isLocallyStronglyBaseOrderable {M : Matroid α} {B₁ B₂ : Set α}
    (hB₁ : M.IsBase B₁) {φ : α → α} (hbij : Set.BijOn φ B₁ B₂)
    (hstrong : ∀ ⦃X : Set α⦄, X ⊆ B₁ → M.IsBase ((B₁ \ X) ∪ φ '' X)) :
    ∀ z ∈ B₁ ∩ B₂, φ z = z := by
  intro z ⟨hz₁, hz₂⟩
  obtain ⟨x, hx₁, hfx⟩ := hbij.surjOn hz₂
  by_contra hne
  have hxz : x ≠ z := fun h ↦ hne (h ▸ hfx)
  have hbase := hstrong (singleton_subset_iff.mpr hx₁)
  rw [image_singleton, hfx] at hbase
  have hsub : (B₁ \ {x}) ∪ {z} ⊂ B₁ := by
    refine ssubset_iff_subset_ne.mpr ⟨union_subset sdiff_subset (singleton_subset_iff.mpr hz₁), ?_⟩
    intro hEq
    have hx_mem : x ∈ (B₁ \ {x}) ∪ {z} := hEq.symm ▸ hx₁
    exact hx_mem.elim (fun h ↦ h.2 rfl) hxz
  exact hsub.ne (hbase.eq_of_subset_isBase hB₁ hsub.subset)

private lemma rank_contract_inter_bases {M : Matroid α} {B₁ B₂ : Set α}
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) :
    (M ／ (B₁ ∩ B₂)).rank = (B₁ \ B₂).ncard ∧ (M ／ (B₁ ∩ B₂)).IsBase (B₁ \ B₂) ∧
      (M ／ (B₁ ∩ B₂)).IsBase (B₂ \ B₁) := by
  have hind : M.Indep (B₁ ∩ B₂) := hB₁.indep.subset inter_subset_left
  have hbase₁ : (M ／ (B₁ ∩ B₂)).IsBase (B₁ \ B₂) := by
    rw [hind.contract_isBase_iff]
    refine ⟨?_, disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.2⟩
    have heq : (B₁ \ B₂) ∪ (B₁ ∩ B₂) = B₁ := by
      ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
    rwa [heq]
  have hbase₂ : (M ／ (B₁ ∩ B₂)).IsBase (B₂ \ B₁) := by
    rw [hind.contract_isBase_iff]
    refine ⟨?_, disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.1⟩
    have heq : (B₂ \ B₁) ∪ (B₁ ∩ B₂) = B₂ := by
      ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
    rwa [heq]
  exact ⟨hbase₁.ncard_eq_rank.symm, hbase₁, hbase₂⟩

private lemma prefix_union_ncard_eq_two_mul_of_pair {M : Matroid α} [M.Finite]
    {k : Fin M.rank → ℕ} {c : α → ℕ}
    (hdisj : Pairwise (Disjoint on fun i ↦ colorClass M c (k i)))
    (hcard2 : ∀ i : Fin M.rank, (colorClass M c (k i)).ncard = 2)
    (i : Fin M.rank) :
    (⋃ j ≤ i, colorClass M c (k j)).ncard = 2 * (i.1 + 1) := by
  have hfin : ∀ j : Fin M.rank, (colorClass M c (k j)).Finite :=
    fun j ↦ M.ground_finite.subset (colorClass_subset_ground M c (k j))
  have hrec (m : ℕ) (hm : m < M.rank) :
      (⋃ j ≤ (⟨m, hm⟩ : Fin M.rank), colorClass M c (k j)).ncard = 2 * (m + 1) := by
    induction m with
    | zero =>
      have hu : (⋃ j ≤ (⟨0, hm⟩ : Fin M.rank), colorClass M c (k j)) =
          colorClass M c (k ⟨0, hm⟩) := by
        ext x; simp only [mem_iUnion, exists_prop, Fin.le_def]
        exact ⟨fun ⟨j, hj, hx⟩ ↦ (Fin.ext (Nat.le_zero.mp hj) : j = ⟨0, hm⟩) ▸ hx,
          fun hx ↦ ⟨⟨0, hm⟩, le_rfl, hx⟩⟩
      rw [hu, hcard2 ⟨0, hm⟩]
    | succ m ih =>
      have hu : (⋃ j ≤ (⟨m + 1, hm⟩ : Fin M.rank), colorClass M c (k j)) =
          (⋃ j ≤ (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin M.rank), colorClass M c (k j)) ∪
            colorClass M c (k ⟨m + 1, hm⟩) := by
        ext x; simp only [mem_union, mem_iUnion, exists_prop, Fin.le_def]
        refine ⟨fun ⟨j, hj, hx⟩ ↦ ?_, fun h ↦ h.elim
          (fun ⟨j, hj, hx⟩ ↦ ⟨j, le_trans hj (Nat.le_succ m), hx⟩)
          (fun hx ↦ ⟨⟨m + 1, hm⟩, le_rfl, hx⟩)⟩
        rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, hx⟩
        · exact Or.inr ((Fin.ext heq : j = ⟨m + 1, hm⟩) ▸ hx)
      have hd : Disjoint (⋃ j ≤ (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin M.rank), colorClass M c (k j))
          (colorClass M c (k ⟨m + 1, hm⟩)) := by
        refine disjoint_iUnion₂_left.mpr fun j hj ↦ hdisj (fun heq ↦ ?_)
        have hv : j.1 = m + 1 := congrArg Fin.val heq
        have hj_le : j.1 ≤ m := hj
        omega
      rw [hu, Set.ncard_union_eq hd (M.ground_finite.subset
        (iUnion₂_subset fun j _ ↦ colorClass_subset_ground M c (k j)))
        (hfin ⟨m + 1, hm⟩), ih (Nat.lt_of_succ_lt hm), hcard2 ⟨m + 1, hm⟩]
      omega
  exact hrec i.1 i.2

/-- **Locally Strongly Base-Orderable Basis-Pair Characterization**: let `M` be a finite binary
matroid with bases `B₁, B₂` such that `M.E = B₁ ∪ B₂`. Then `B₁` and `B₂` are locally strongly
base orderable if and only if `M ／ (B₁ ∩ B₂)` has a standard coloring whose nonempty color classes
each have size `2`. -/
theorem IsBinary.isLocallyStronglyBaseOrderable_iff_exists_isStandardColoring
    {M : Matroid α} [M.Finite] (hM : M.IsBinary) {B₁ B₂ : Set α}
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) (hE : M.E = B₁ ∪ B₂) :
    IsLocallyStronglyBaseOrderable M B₁ B₂ ↔
      ∃ c : α → ℕ, IsStandardColoring (M ／ (B₁ ∩ B₂)) c ∧
        ∀ k ∈ c '' (M ／ (B₁ ∩ B₂)).E, (colorClass (M ／ (B₁ ∩ B₂)) c k).ncard = 2 := by
  classical
  let M' := M ／ (B₁ ∩ B₂)
  have hM'_fin : M'.Finite := ⟨M.ground_finite.sdiff⟩
  have hM'_bin : M'.IsBinary := hM.contract (B₁ ∩ B₂)
  obtain ⟨hrank', hB₁', hB₂'⟩ := rank_contract_inter_bases hB₁ hB₂
  have hE' : M'.E = (B₁ \ B₂) ∪ (B₂ \ B₁) := by
    rw [Matroid.contract_ground, hE]; ext x
    simp only [mem_sdiff, mem_union, mem_inter_iff]; tauto
  have hdisjB : Disjoint (B₁ \ B₂) (B₂ \ B₁) :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.1
  have hind_inter : M.Indep (B₁ ∩ B₂) := hB₁.indep.subset inter_subset_left
  constructor
  · rintro ⟨_, _, φ, hbij, hstrong⟩
    have hfix := bijOn_fix_inter_of_isLocallyStronglyBaseOrderable hB₁ hbij hstrong
    have hbij' : Set.BijOn φ (B₁ \ B₂) (B₂ \ B₁) := by
      refine ⟨fun a ⟨ha₁, ha₂⟩ ↦ ⟨hbij.mapsTo ha₁, fun h1 ↦ ?_⟩,
        hbij.injOn.mono sdiff_subset, fun b ⟨hb₂, hb₁⟩ ↦ ?_⟩
      · have hfz : φ (φ a) = φ a := hfix (φ a) ⟨h1, hbij.mapsTo ha₁⟩
        have haeq : φ a = a := hbij.injOn h1 ha₁ hfz
        exact ha₂ (haeq ▸ hbij.mapsTo ha₁)
      · obtain ⟨a, ha₁, rfl⟩ := hbij.surjOn hb₂
        exact ⟨a, ⟨ha₁, fun ha₂ ↦ hb₁ ((hfix a ⟨ha₁, ha₂⟩).symm ▸ ha₁)⟩, rfl⟩
    let ψ := hbij'.equiv φ
    have hc₀_ready : ∃ c₀ : α → α, IsRainbowCircuitFree M' c₀ ∧
        IsRankPreservingColoring M' c₀ ∧
        ∀ k ∈ c₀ '' M'.E, (colorClass M' c₀ k).ncard = 2 := by
      let c₁ : α → α := fun e ↦
        if he : e ∈ B₁ \ B₂ then e else if he₂ : e ∈ B₂ \ B₁ then (ψ.symm ⟨e, he₂⟩).1 else e
      have hc₁_left {x : α} (hx : x ∈ B₁ \ B₂) : c₁ x = x := by
        simp only [c₁, hx, ↓reduceDIte]
      have hc₁_right {y : α} (hy : y ∈ B₂ \ B₁) :
          c₁ y = (ψ.symm ⟨y, hy⟩).1 := by
        have hny : y ∉ B₁ \ B₂ := fun h ↦ hy.2 h.1
        simp only [c₁, hny, hy, ↓reduceDIte]
      have hc₁_img : c₁ '' M'.E = B₁ \ B₂ := by
        ext x; simp only [mem_image, hE', mem_union]
        refine ⟨?_, fun hx ↦ ⟨x, Or.inl hx, hc₁_left hx⟩⟩
        rintro ⟨e, he | he, rfl⟩
        · rwa [hc₁_left he]
        · rw [hc₁_right he]; exact (ψ.symm ⟨e, he⟩).2
      have hc₁_class {x : α} (hx : x ∈ B₁ \ B₂) : colorClass M' c₁ x = {x, φ x} := by
        ext e; simp only [mem_colorClass_iff, hE', mem_union, mem_insert_iff, mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨he | he, hce⟩
          · exact Or.inl ((hc₁_left he).symm.trans hce)
          · rw [hc₁_right he] at hce
            have hsub : ψ.symm ⟨e, he⟩ = ⟨x, hx⟩ := Subtype.ext hce
            have he_eq := congrArg (fun t : ↑(B₂ \ B₁) ↦ t.1) ((Equiv.symm_apply_eq ψ).mp hsub)
            exact Or.inr he_eq
        · rintro (rfl | rfl)
          · exact ⟨Or.inl hx, hc₁_left hx⟩
          · have hφx : φ x ∈ B₂ \ B₁ := hbij'.mapsTo hx
            refine ⟨Or.inr hφx, ?_⟩
            rw [hc₁_right hφx]
            exact congrArg Subtype.val (ψ.symm_apply_apply ⟨x, hx⟩)
      have hrcf₁ : IsRainbowCircuitFree M' c₁ :=
        isRainbowCircuitFree_iff_forall_isRainbowSet_indep.mpr fun I hIE hrb ↦ by
          let Y : Set α := {x ∈ B₁ \ B₂ | φ x ∈ I}
          have hYB : Y ⊆ B₁ := fun _ hx ↦ hx.1.1
          have hBaseM := hstrong hYB
          have hinter_sub : B₁ ∩ B₂ ⊆ (B₁ \ Y) ∪ φ '' Y := fun z hz ↦
            Or.inl ⟨hz.1, fun hzY ↦ hzY.1.2 hz.2⟩
          have hBaseM' : M'.IsBase (((B₁ \ Y) ∪ φ '' Y) \ (B₁ ∩ B₂)) := by
            rw [hind_inter.contract_isBase_iff]
            refine ⟨?_, disjoint_sdiff_left⟩
            rwa [Set.sdiff_union_of_subset hinter_sub]
          refine hBaseM'.indep.subset fun e heI ↦ ?_
          have heE := hIE heI
          rw [hE'] at heE
          rcases heE with he₁ | he₂
          · refine ⟨Or.inl ⟨he₁.1, fun heY ↦ ?_⟩, fun h ↦ he₁.2 h.2⟩
            have hφe_mem : φ e ∈ I := heY.2
            have hce_eq : c₁ e = c₁ (φ e) := by
              rw [hc₁_left he₁, hc₁_right (hbij'.mapsTo he₁)]
              exact (congrArg Subtype.val (ψ.symm_apply_apply ⟨e, he₁⟩)).symm
            have he_eq : e = φ e := hrb heI hφe_mem hce_eq
            exact (hbij'.mapsTo he₁).2 (he_eq ▸ he₁.1)
          · let x := (ψ.symm ⟨e, he₂⟩).1
            have hx_mem : x ∈ B₁ \ B₂ := (ψ.symm ⟨e, he₂⟩).2
            have hφx : φ x = e := congrArg Subtype.val (ψ.apply_symm_apply ⟨e, he₂⟩)
            exact ⟨Or.inr ⟨x, ⟨hx_mem, hφx.symm ▸ heI⟩, hφx⟩, fun h ↦ he₂.2 h.1⟩
      have hrp₁ : IsRankPreservingColoring M' c₁ := by
        rw [isRankPreservingColoring_def, numColors_def, hc₁_img, hrank']
      refine ⟨c₁, hrcf₁, hrp₁, fun k hk ↦ ?_⟩
      rw [hc₁_img] at hk
      have hne : k ≠ φ k := fun h ↦ (hbij'.mapsTo hk).2 (h ▸ hk.1)
      rw [hc₁_class hk, Set.ncard_pair hne]
    obtain ⟨c₁, hrcf₁, hrp₁, hcard₁⟩ := hc₀_ready
    have hfin : (c₁ '' M'.E).Finite := M'.ground_finite.image c₁
    let U : Finset α := hfin.toFinset
    let f : α → ℕ := fun y ↦ if hy : y ∈ U then (U.equivFin ⟨y, hy⟩).1 else 0
    have hf : Set.InjOn f (c₁ '' M'.E) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      have h₁ : y₁ ∈ U := hfin.mem_toFinset.mpr hy₁
      have h₂ : y₂ ∈ U := hfin.mem_toFinset.mpr hy₂
      simp only [f, h₁, h₂, ↓reduceDIte] at heq
      exact Subtype.ext_iff.mp (U.equivFin.injective (Fin.ext heq))
    let c : α → ℕ := f ∘ c₁
    have hrcf : IsRainbowCircuitFree M' c := fun _ hC hrb ↦
      hrcf₁ hC (fun x hx y hy hxy ↦ hrb hx hy (congrArg f hxy))
    have hrp : IsRankPreservingColoring M' c := by
      rw [isRankPreservingColoring_def, numColors_comp_of_injOn hf]; exact hrp₁
    have hstd := IsBinary.isStandardColoring_of_isRainbowCircuitFree hM'_bin hrcf hrp
    refine ⟨c, hstd, fun n hn ↦ ?_⟩
    obtain ⟨e, heE, rfl⟩ := hn
    have hcl_eq : colorClass M' c (f (c₁ e)) = colorClass M' c₁ (c₁ e) := by
      ext z; simp only [mem_colorClass_iff, c, Function.comp_apply]
      exact ⟨fun ⟨hzE, hfz⟩ ↦ ⟨hzE, hf (mem_image_of_mem c₁ hzE) (mem_image_of_mem c₁ heE) hfz⟩,
        fun ⟨hzE, hcz⟩ ↦ ⟨hzE, congrArg f hcz⟩⟩
    change (colorClass M' c (f (c₁ e))).ncard = 2
    rw [hcl_eq]
    exact hcard₁ (c₁ e) ⟨e, heE, rfl⟩
  · rintro ⟨c, hstd, hcard2⟩
    have hstd_orig : IsStandardColoring M' c := hstd
    have _ : M'.Loopless := IsStandardColoring.loopless hstd
    obtain ⟨_, k, hkinj, hkrange, hpref_rk_eq⟩ := isStandardColoring_iff_rk.mp hstd_orig
    have hk_card2 : ∀ j : Fin M'.rank, (colorClass M' c (k j)).ncard = 2 := fun j ↦
      hcard2 (k j) (hkrange ▸ mem_range_self j)
    have hdisj : Pairwise (Disjoint on fun j ↦ colorClass M' c (k j)) := fun j₁ j₂ hne ↦
      disjoint_left.mpr fun _ h₁ h₂ ↦ hne (hkinj (h₁.2.symm.trans h₂.2))
    have hfinS : ∀ j : Fin M'.rank, (colorClass M' c (k j)).Finite :=
      fun j ↦ M'.ground_finite.subset (colorClass_subset_ground M' c (k j))
    have hpref_hit (i : Fin M'.rank) :
        (B₁ \ B₂ ∩ (⋃ j ≤ i, colorClass M' c (k j))).ncard = i.1 + 1 ∧
        (B₂ \ B₁ ∩ (⋃ j ≤ i, colorClass M' c (k j))).ncard = i.1 + 1 := by
      let U : Set α := ⋃ j ≤ i, colorClass M' c (k j)
      have hUE : U ⊆ M'.E := iUnion₂_subset fun j _ ↦ colorClass_subset_ground M' c (k j)
      have hU_fin : U.Finite := M'.ground_finite.subset hUE
      have hsplit : U = (B₁ \ B₂ ∩ U) ∪ (B₂ \ B₁ ∩ U) := by
        rw [← Set.union_inter_distrib_right, ← hE', Set.inter_eq_self_of_subset_right hUE]
      have hd_int : Disjoint (B₁ \ B₂ ∩ U) (B₂ \ B₁ ∩ U) :=
        hdisjB.mono inter_subset_left inter_subset_left
      have hsum_card : (B₁ \ B₂ ∩ U).ncard + (B₂ \ B₁ ∩ U).ncard = 2 * (i.1 + 1) := by
        rw [← Set.ncard_union_eq hd_int (hU_fin.inter_of_right _) (hU_fin.inter_of_right _),
          ← hsplit, prefix_union_ncard_eq_two_mul_of_pair hdisj hk_card2 i]
      have hle₁ : (B₁ \ B₂ ∩ U).ncard ≤ i.1 + 1 := by
        have hindU := hB₁'.indep.subset (inter_subset_left (s := B₁ \ B₂) (t := U))
        rw [← Matroid.Indep.rk_eq_ncard hindU, ← hpref_rk_eq i]
        exact M'.rk_mono (inter_subset_right : B₁ \ B₂ ∩ U ⊆ U)
      have hle₂ : (B₂ \ B₁ ∩ U).ncard ≤ i.1 + 1 := by
        have hindU := hB₂'.indep.subset (inter_subset_left (s := B₂ \ B₁) (t := U))
        rw [← Matroid.Indep.rk_eq_ncard hindU, ← hpref_rk_eq i]
        exact M'.rk_mono (inter_subset_right : B₂ \ B₁ ∩ U ⊆ U)
      change (B₁ \ B₂ ∩ U).ncard = i.1 + 1 ∧ (B₂ \ B₁ ∩ U).ncard = i.1 + 1
      omega
    have hhit_each (j : Fin M'.rank) :
        (B₁ \ B₂ ∩ colorClass M' c (k j)).ncard = 1 ∧
        (B₂ \ B₁ ∩ colorClass M' c (k j)).ncard = 1 := by
      rcases j with ⟨m, hm⟩
      rcases m with _ | m
      · have hu : (⋃ t ≤ (⟨0, hm⟩ : Fin M'.rank), colorClass M' c (k t)) =
            colorClass M' c (k ⟨0, hm⟩) := by
          ext x; simp only [mem_iUnion, exists_prop, Fin.le_def]
          exact ⟨fun ⟨t, ht, hx⟩ ↦ (Fin.ext (Nat.le_zero.mp ht) : t = ⟨0, hm⟩) ▸ hx,
            fun hx ↦ ⟨⟨0, hm⟩, le_rfl, hx⟩⟩
        have h0 := hpref_hit ⟨0, hm⟩
        rwa [hu] at h0
      · let i_prev : Fin M'.rank := ⟨m, Nat.lt_of_succ_lt hm⟩
        let i_curr : Fin M'.rank := ⟨m + 1, hm⟩
        have hu : (⋃ t ≤ i_curr, colorClass M' c (k t)) =
            (⋃ t ≤ i_prev, colorClass M' c (k t)) ∪ colorClass M' c (k i_curr) := by
          ext x; simp only [mem_union, mem_iUnion, exists_prop, Fin.le_def]
          refine ⟨fun ⟨t, ht, hx⟩ ↦ ?_, fun h ↦ h.elim
            (fun ⟨t, ht, hx⟩ ↦ ⟨t, le_trans ht (Nat.le_succ m), hx⟩)
            (fun hx ↦ ⟨i_curr, le_rfl, hx⟩)⟩
          rcases Nat.lt_or_eq_of_le ht with hlt | heq
          · exact Or.inl ⟨t, Nat.lt_succ_iff.mp hlt, hx⟩
          · exact Or.inr ((Fin.ext heq : t = i_curr) ▸ hx)
        have hd : Disjoint (⋃ t ≤ i_prev, colorClass M' c (k t)) (colorClass M' c (k i_curr)) := by
          refine disjoint_iUnion₂_left.mpr fun t ht ↦ hdisj (fun heq ↦ ?_)
          have hv : t.1 = m + 1 := congrArg Fin.val heq
          have htle : t.1 ≤ m := ht
          omega
        have hprev := hpref_hit i_prev
        have hcurr := hpref_hit i_curr
        have hd₁ : Disjoint (B₁ \ B₂ ∩ ⋃ t ≤ i_prev, colorClass M' c (k t))
            (B₁ \ B₂ ∩ colorClass M' c (k i_curr)) :=
          hd.mono inter_subset_right inter_subset_right
        have hd₂ : Disjoint (B₂ \ B₁ ∩ ⋃ t ≤ i_prev, colorClass M' c (k t))
            (B₂ \ B₁ ∩ colorClass M' c (k i_curr)) :=
          hd.mono inter_subset_right inter_subset_right
        have hs₁ : (B₁ \ B₂ ∩ ⋃ t ≤ i_curr, colorClass M' c (k t)) =
            (B₁ \ B₂ ∩ ⋃ t ≤ i_prev, colorClass M' c (k t)) ∪
              (B₁ \ B₂ ∩ colorClass M' c (k i_curr)) := by rw [hu, Set.inter_union_distrib_left]
        have hs₂ : (B₂ \ B₁ ∩ ⋃ t ≤ i_curr, colorClass M' c (k t)) =
            (B₂ \ B₁ ∩ ⋃ t ≤ i_prev, colorClass M' c (k t)) ∪
              (B₂ \ B₁ ∩ colorClass M' c (k i_curr)) := by rw [hu, Set.inter_union_distrib_left]
        have hfin_prev : (⋃ t ≤ i_prev, colorClass M' c (k t)).Finite :=
          M'.ground_finite.subset (iUnion₂_subset fun t _ ↦ colorClass_subset_ground M' c (k t))
        rw [hs₁, Set.ncard_union_eq hd₁ (hfin_prev.inter_of_right _)
          ((hfinS i_curr).inter_of_right _)] at hcurr
        rw [hs₂, Set.ncard_union_eq hd₂ (hfin_prev.inter_of_right _)
          ((hfinS i_curr).inter_of_right _)] at hcurr
        have hip : i_prev.1 = m := rfl
        have hic : i_curr.1 = m + 1 := rfl
        change (B₁ \ B₂ ∩ colorClass M' c (k i_curr)).ncard = 1 ∧
          (B₂ \ B₁ ∩ colorClass M' c (k i_curr)).ncard = 1
        omega
    have hex₁ (j : Fin M'.rank) : ∃ x, B₁ \ B₂ ∩ colorClass M' c (k j) = {x} :=
      Set.ncard_eq_one.mp (hhit_each j).1
    have hex₂ (j : Fin M'.rank) : ∃ y, B₂ \ B₁ ∩ colorClass M' c (k j) = {y} :=
      Set.ncard_eq_one.mp (hhit_each j).2
    let x1 : Fin M'.rank → α := fun j ↦ (hex₁ j).choose
    let x2 : Fin M'.rank → α := fun j ↦ (hex₂ j).choose
    have hx1_eq (j : Fin M'.rank) : B₁ \ B₂ ∩ colorClass M' c (k j) = {x1 j} :=
      (hex₁ j).choose_spec
    have hx2_eq (j : Fin M'.rank) : B₂ \ B₁ ∩ colorClass M' c (k j) = {x2 j} :=
      (hex₂ j).choose_spec
    have hx1_mem (j : Fin M'.rank) : x1 j ∈ B₁ \ B₂ ∩ colorClass M' c (k j) := by
      rw [hx1_eq j]; exact mem_singleton _
    have hx2_mem (j : Fin M'.rank) : x2 j ∈ B₂ \ B₁ ∩ colorClass M' c (k j) := by
      rw [hx2_eq j]; exact mem_singleton _
    have hx1_uniq (j : Fin M'.rank) {a : α} (ha : a ∈ B₁ \ B₂ ∩ colorClass M' c (k j)) :
        a = x1 j := by
      rw [hx1_eq j, mem_singleton_iff] at ha; exact ha
    have hx2_uniq (j : Fin M'.rank) {b : α} (hb : b ∈ B₂ \ B₁ ∩ colorClass M' c (k j)) :
        b = x2 j := by
      rw [hx2_eq j, mem_singleton_iff] at hb; exact hb
    have hx1_inj : Function.Injective x1 := fun j₁ j₂ h ↦ by_contra fun hne ↦
      (hdisj hne).le_bot ⟨(hx1_mem j₁).2, h ▸ (hx1_mem j₂).2⟩
    have hx2_inj : Function.Injective x2 := fun j₁ j₂ h ↦ by_contra fun hne ↦
      (hdisj hne).le_bot ⟨(hx2_mem j₁).2, h ▸ (hx2_mem j₂).2⟩
    have hx1_range : Set.range x1 = B₁ \ B₂ := by
      refine Subset.antisymm (by rintro _ ⟨j, rfl⟩; exact (hx1_mem j).1) fun a ha ↦ ?_
      have haE : a ∈ M'.E := hE' ▸ Or.inl ha
      obtain ⟨j, hj⟩ := hkrange.symm.subset ⟨a, haE, rfl⟩
      exact ⟨j, (hx1_uniq j ⟨ha, haE, hj.symm⟩).symm⟩
    have hx2_range : Set.range x2 = B₂ \ B₁ := by
      refine Subset.antisymm (by rintro _ ⟨j, rfl⟩; exact (hx2_mem j).1) fun b hb ↦ ?_
      have hbE : b ∈ M'.E := hE' ▸ Or.inr hb
      obtain ⟨j, hj⟩ := hkrange.symm.subset ⟨b, hbE, rfl⟩
      exact ⟨j, (hx2_uniq j ⟨hb, hbE, hj.symm⟩).symm⟩
    let φ : α → α := fun e ↦
      if he : ∃ j : Fin M'.rank, x1 j = e then x2 (Classical.choose he) else e
    have hφ_x1 (j : Fin M'.rank) : φ (x1 j) = x2 j := by
      have hex : ∃ t : Fin M'.rank, x1 t = x1 j := ⟨j, rfl⟩
      simp only [φ, hex, ↓reduceDIte]
      rw [hx1_inj (Classical.choose_spec hex)]
    have hφ_not {e : α} (he : e ∉ B₁ \ B₂) : φ e = e := by
      have hnex : ¬ ∃ j : Fin M'.rank, x1 j = e := fun h ↦ he (hx1_range ▸ h)
      simp [φ, hnex]
    refine ⟨hB₁, hB₂, φ, ⟨?_, ?_, ?_⟩, fun X hX ↦ ?_⟩
    · intro a ha₁
      by_cases ha₂ : a ∈ B₂
      · rw [hφ_not (fun h ↦ h.2 ha₂)]; exact ha₂
      · obtain ⟨j, rfl⟩ := hx1_range.symm.subset ⟨ha₁, ha₂⟩
        rw [hφ_x1 j]; exact (hx2_mem j).1.1
    · intro a₁ ha₁ a₂ ha₂ heq
      by_cases h₁ : a₁ ∈ B₁ \ B₂ <;> by_cases h₂ : a₂ ∈ B₁ \ B₂
      · obtain ⟨j₁, rfl⟩ := hx1_range.symm.subset h₁
        obtain ⟨j₂, rfl⟩ := hx1_range.symm.subset h₂
        rw [hφ_x1 j₁, hφ_x1 j₂] at heq
        rw [hx2_inj heq]
      · obtain ⟨j₁, rfl⟩ := hx1_range.symm.subset h₁
        rw [hφ_x1 j₁, hφ_not h₂] at heq
        exact False.elim ((hx2_mem j₁).1.2 (heq ▸ ha₂))
      · obtain ⟨j₂, rfl⟩ := hx1_range.symm.subset h₂
        rw [hφ_not h₁, hφ_x1 j₂] at heq
        exact False.elim ((hx2_mem j₂).1.2 (heq.symm ▸ ha₁))
      · rwa [hφ_not h₁, hφ_not h₂] at heq
    · intro b hb₂
      by_cases hb₁ : b ∈ B₁
      · exact ⟨b, hb₁, hφ_not (fun h ↦ h.2 hb₂)⟩
      · obtain ⟨j, rfl⟩ := hx2_range.symm.subset ⟨hb₂, hb₁⟩
        exact ⟨x1 j, (hx1_mem j).1.1, hφ_x1 j⟩
    · let T : Set α := ((B₁ \ X) ∪ φ '' X) \ (B₁ ∩ B₂)
      have hTE : T ⊆ M'.E := fun e he ↦ by
        rw [Matroid.contract_ground, hE]
        refine ⟨?_, he.2⟩
        rcases he.1 with h | ⟨a, haX, rfl⟩
        · exact Or.inl h.1
        · by_cases ha₂ : a ∈ B₂
          · rw [hφ_not (fun h ↦ h.2 ha₂)]; exact Or.inl (hX haX)
          · obtain ⟨j, rfl⟩ := hx1_range.symm.subset ⟨hX haX, ha₂⟩
            rw [hφ_x1 j]; exact Or.inr (hx2_mem j).1.1
      have hT_rb : IsRainbowSet c T := by
        intro e₁ he₁ e₂ he₂ hce
        obtain ⟨j₁, hj₁⟩ := hkrange.symm.subset ⟨e₁, hTE he₁, rfl⟩
        obtain ⟨j₂, hj₂⟩ := hkrange.symm.subset ⟨e₂, hTE he₂, rfl⟩
        have heq_j : j₁ = j₂ := hkinj (hj₁.trans (hce.trans hj₂.symm))
        subst heq_j
        have hmem_T (e : α) (he : e ∈ T) (hce_eq : c e = k j₁) : e = x1 j₁ ∨ e = x2 j₁ := by
          have heE := hTE he
          have heE' := heE
          rw [hE'] at heE
          rcases heE with he1 | he2
          · exact Or.inl (hx1_uniq j₁ ⟨he1, heE', hce_eq⟩)
          · exact Or.inr (hx2_uniq j₁ ⟨he2, heE', hce_eq⟩)
        have hnot_both : ¬ (x1 j₁ ∈ T ∧ x2 j₁ ∈ T) := by
          rintro ⟨hT1, hT2⟩
          rcases hT1.1 with ⟨_, hx1_X⟩ | ⟨a, haX, ha_eq⟩
          · rcases hT2.1 with ⟨hx2_B₁, _⟩ | ⟨a, haX, ha_eq⟩
            · exact (hx2_mem j₁).1.2 hx2_B₁
            · by_cases ha₂ : a ∈ B₂
              · rw [hφ_not (fun h ↦ h.2 ha₂)] at ha_eq
                exact (hx2_mem j₁).1.2 (ha_eq ▸ hX haX)
              · obtain ⟨j', rfl⟩ := hx1_range.symm.subset ⟨hX haX, ha₂⟩
                rw [hφ_x1 j'] at ha_eq
                have hj'_eq : j' = j₁ := hx2_inj ha_eq
                exact hx1_X (hj'_eq ▸ haX)
          · by_cases ha₂ : a ∈ B₂
            · rw [hφ_not (fun h ↦ h.2 ha₂)] at ha_eq
              exact (hx1_mem j₁).1.2 (ha_eq.symm ▸ ha₂)
            · obtain ⟨j', rfl⟩ := hx1_range.symm.subset ⟨hX haX, ha₂⟩
              rw [hφ_x1 j'] at ha_eq
              exact (hx1_mem j₁).1.2 (ha_eq ▸ (hx2_mem j').1.1)
        rcases hmem_T e₁ he₁ hj₁.symm with rfl | rfl <;>
          rcases hmem_T e₂ he₂ hj₂.symm with rfl | rfl
        · rfl
        · exact False.elim (hnot_both ⟨he₁, he₂⟩)
        · exact False.elim (hnot_both ⟨he₂, he₁⟩)
        · rfl
      have hT_ind : M'.Indep T :=
        (IsStandardColoring.isRainbowCircuitFree hstd_orig).indep_of_isRainbowSet hTE hT_rb
      have hT_card : T.ncard = M'.rank := by
        have hT_img : c '' T = c '' M'.E := by
          refine Subset.antisymm (Set.image_mono hTE) ?_
          intro n hn
          obtain ⟨j, hj⟩ := hkrange.symm.subset hn
          rw [← hj]
          by_cases hx1X : x1 j ∈ X
          · refine ⟨x2 j, ⟨Or.inr ⟨x1 j, hx1X, hφ_x1 j⟩, fun h ↦ (hx2_mem j).1.2 h.1⟩, ?_⟩
            exact (hx2_mem j).2.2
          · refine ⟨x1 j, ⟨Or.inl ⟨(hx1_mem j).1.1, hx1X⟩, fun h ↦ (hx1_mem j).1.2 h.2⟩, ?_⟩
            exact (hx1_mem j).2.2
        rw [← Set.InjOn.ncard_image hT_rb, hT_img, ← numColors_def,
          IsStandardColoring.isRankPreservingColoring hstd_orig]
      have hT_base : M'.IsBase T := indep_isBase_of_ncard_eq_rank hT_ind hT_card
      rw [hind_inter.contract_isBase_iff] at hT_base
      have hsub_inter : B₁ ∩ B₂ ⊆ (B₁ \ X) ∪ φ '' X := fun z ⟨hz₁, hz₂⟩ ↦ by
        by_cases hzX : z ∈ X
        · exact Or.inr ⟨z, hzX, hφ_not (fun h ↦ h.2 hz₂)⟩
        · exact Or.inl ⟨hz₁, hzX⟩
      have hT_eq : T ∪ (B₁ ∩ B₂) = (B₁ \ X) ∪ φ '' X := Set.sdiff_union_of_subset hsub_inter
      rw [hT_eq] at hT_base
      exact hT_base.1

/-- **No Locally Strongly Base-Orderable Disjoint Bases in Simple Binary Matroids**: if `M` is a
finite, nonempty simple binary matroid with disjoint bases `B₁, B₂` covering `M.E`, then `B₁` and
`B₂` are not locally strongly base orderable. -/
theorem IsBinary.not_isLocallyStronglyBaseOrderable_of_disjoint_simple
    {M : Matroid α} [M.Finite] [M.Nonempty] [M.Simple] (hM : M.IsBinary)
    {B₁ B₂ : Set α} (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hE : M.E = B₁ ∪ B₂) (hdisj : Disjoint B₁ B₂) :
    ¬ IsLocallyStronglyBaseOrderable M B₁ B₂ := by
  intro hlsbo
  rw [IsBinary.isLocallyStronglyBaseOrderable_iff_exists_isStandardColoring hM hB₁ hB₂ hE,
    hdisj.inter_eq, Matroid.contract_empty] at hlsbo
  obtain ⟨c, hstd, hcard2⟩ := hlsbo
  have hr_pos : 0 < M.rank := by
    obtain ⟨e, heE⟩ := M.ground_nonempty
    have h1 : 1 ≤ M.rk {e} := by
      rw [(M.isNonloop_of_loopless heE).indep.rk_eq_ncard, Set.ncard_singleton]
    exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (M.rk_le_rank {e}))
  obtain ⟨k, hk_mem, e, he_mem, heq⟩ :=
    IsStandardColoring.exists_parallelClass_colorClass hstd hr_pos
  rw [Matroid.parallelClass_eq_singleton_of_simple he_mem.1] at heq
  have h2 := hcard2 k hk_mem
  rw [heq, Set.ncard_singleton] at h2
  omega

end LocallyStronglyBaseOrderable

/-! ### 3. Partition-Reduction Conjecture, Large Color Classes, and Rank Loss -/

section CoveringAndRankLoss

/-- **Coloring–Reduction Equivalence for Bérczi–Schwarcz–Yamaguchi Conjecture**:
`Matroid.BercziSchwarczYamaguchiPartitionReductionConjecture` holds if and only if every finite
`k`-colorable matroid `M` admits a rainbow circuit-free coloring in which every color class has size
at most `2 * k`. -/
theorem bercziSchwarczYamaguchiPartitionReductionConjecture_iff_isRainbowCircuitFree :
    Matroid.BercziSchwarczYamaguchiPartitionReductionConjecture ↔
      ∀ ⦃α : Type⦄ (M : Matroid α) [M.Finite] (k : ℕ), M.Colorable k →
        ∃ c : α → ℕ, IsRainbowCircuitFree M c ∧ ∀ j : ℕ, (colorClass M c j).ncard ≤ 2 * k := by
  classical
  rw [Matroid.bercziSchwarczYamaguchiPartitionReductionConjecture_iff_isUnitPartitionMatroid]
  refine ⟨fun h α M _ k hcol ↦ ?_, fun h α M _ k hcol ↦ ?_⟩
  · obtain ⟨N, hred, hU, hcolN⟩ := h M k hcol
    obtain ⟨c₀, hrcf₀, rfl⟩ := exists_coloring_of_isUnitPartitionMatroid_isReduction hU hred
    have hfin : (c₀ '' M.E).Finite := M.ground_finite.image c₀
    let U : Finset (Set α) := hfin.toFinset
    let f : Set α → ℕ := fun S ↦ if hS : S ∈ U then (U.equivFin ⟨S, hS⟩).1 else 0
    have hf : Set.InjOn f (c₀ '' M.E) := fun S₁ h₁ S₂ h₂ heq ↦ by
      have hm₁ : S₁ ∈ U := hfin.mem_toFinset.mpr h₁
      have hm₂ : S₂ ∈ U := hfin.mem_toFinset.mpr h₂
      simp only [f, hm₁, hm₂, ↓reduceDIte] at heq
      exact Subtype.ext_iff.mp (U.equivFin.injective (Fin.ext heq))
    let c : α → ℕ := f ∘ c₀
    have hrcf : IsRainbowCircuitFree M c := fun _ hC hrb ↦
      hrcf₀ hC (fun x hx y hy hxy ↦ hrb hx hy (congrArg f hxy))
    refine ⟨c, hrcf, fun j ↦ ?_⟩
    by_cases hj_ne : (colorClass M c j).Nonempty
    · obtain ⟨e₀, he₀E, hce₀⟩ := hj_ne
      have hcl_eq : colorClass M c j = colorClass M c₀ (c₀ e₀) := by
        ext e; simp only [mem_colorClass_iff, c, Function.comp_apply]
        exact ⟨fun ⟨heE, hfe⟩ ↦ ⟨heE, hf (mem_image_of_mem c₀ heE) (mem_image_of_mem c₀ he₀E)
            (hfe.trans hce₀.symm)⟩,
          fun ⟨heE, hce⟩ ↦ ⟨heE, (congrArg f hce).trans hce₀⟩⟩
      rw [hcl_eq]
      obtain ⟨Is, hIs, hcov⟩ := hcolN
      have hcov' : colorClass M c₀ (c₀ e₀) ⊆
          ⋃ i : Fin (2 * k), (Is i ∩ colorClass M c₀ (c₀ e₀)) :=
        fun e he ↦ let ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ he.1); mem_iUnion.mpr ⟨i, hi, he⟩
      have hle_sum : (colorClass M c₀ (c₀ e₀)).ncard ≤
          ∑ i : Fin (2 * k), (Is i ∩ colorClass M c₀ (c₀ e₀)).ncard := by
        have hfin_i : ∀ i : Fin (2 * k), (Is i ∩ colorClass M c₀ (c₀ e₀)).Finite :=
          fun i ↦ M.ground_finite.subset
            (inter_subset_right.trans (colorClass_subset_ground M c₀ _))
        refine (Set.ncard_le_ncard hcov' (Set.finite_iUnion hfin_i)).trans ?_
        clear hcov'
        suffices ∀ n (F : Fin n → Set α), (∀ i, (F i).Finite) →
            (⋃ i, F i).ncard ≤ ∑ i, (F i).ncard from this (2 * k) _ hfin_i
        intro n F hFn
        induction n with
        | zero => simp
        | succ n ih =>
          have hu : (⋃ i : Fin (n + 1), F i) = F 0 ∪ ⋃ i : Fin n, F i.succ := by
            ext x; simp [Fin.exists_fin_succ]
          rw [hu, Fin.sum_univ_succ]
          exact (Set.ncard_union_le _ _).trans
            (Nat.add_le_add_left (ih (fun i ↦ F i.succ) (fun i ↦ hFn i.succ)) _)
      have hterm (i : Fin (2 * k)) : (Is i ∩ colorClass M c₀ (c₀ e₀)).ncard ≤ 1 := by
        have hi := coloringPartitionMatroid_indep_iff.mp (hIs i)
        exact (Set.ncard_le_one (M.ground_finite.subset
          (inter_subset_right.trans (colorClass_subset_ground M c₀ _)))).mpr
          fun _ hx₁ _ hx₂ ↦ hi.2 hx₁.1 hx₂.1 (hx₁.2.2.trans hx₂.2.2.symm)
      calc (colorClass M c₀ (c₀ e₀)).ncard
          ≤ ∑ i : Fin (2 * k), (Is i ∩ colorClass M c₀ (c₀ e₀)).ncard := hle_sum
        _ ≤ ∑ _i : Fin (2 * k), 1 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 * k := by simp
    · rw [Set.not_nonempty_iff_eq_empty.mp hj_ne, Set.ncard_empty]; exact Nat.zero_le _
  · obtain ⟨c, hrcf, hclass⟩ := h M k hcol
    let N := coloringPartitionMatroid M c
    have hN_fin : N.Finite := inferInstance
    have hU : N.IsUnitPartitionMatroid := coloringPartitionMatroid_isUnitPartitionMatroid M c
    have hred : N.IsReduction M :=
      isRainbowCircuitFree_iff_coloringPartitionMatroid_isReduction.mp hrcf
    have hcolN : N.Colorable (2 * k) := hU.colorable_of_block_ncard_le fun B hBE hrk1 ↦ by
      by_cases hBne : B.Nonempty
      · obtain ⟨e₀, he₀⟩ := hBne
        have hB_sub : B ⊆ colorClass M c (c e₀) := fun e he ↦ ⟨hBE he, by_contra fun hne ↦ by
          have hpair : N.Indep {e₀, e} := coloringPartitionMatroid_indep_iff.mpr
            ⟨Set.pair_subset (hBE he₀) (hBE he), fun x hx y hy hxy ↦ by
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · rfl
              · exact (hne hxy.symm).elim
              · exact (hne hxy).elim
              · rfl⟩
          have h2 : (2 : ℕ∞) ≤ ({e₀, e} : Set α).encard := by
            rw [Set.encard_pair (fun h ↦ hne (congrArg c h.symm))]
          have hle := h2.trans
            ((hpair.encard_le_eRk_of_subset (Set.pair_subset he₀ he)).trans hrk1)
          exact (by decide : ¬ ((2 : ℕ∞) ≤ 1)) hle⟩
        exact (Set.ncard_le_ncard hB_sub
          (M.ground_finite.subset (colorClass_subset_ground M c (c e₀)))).trans (hclass (c e₀))
      · rw [Set.not_nonempty_iff_eq_empty.mp hBne, Set.ncard_empty]; exact Nat.zero_le _
    exact ⟨N, hred, hU, hcolN⟩

private lemma exists_connected_hasSpanningTreePacking_two_le_egirth {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : SimpleGraph U) (_ : DecidableRel G.Adj),
      2 ≤ Fintype.card U ∧ G.Connected ∧ G.HasSpanningTreePacking 2 ∧ (ℓ : ℕ∞) ≤ G.egirth := by
  classical
  obtain ⟨m, hm_pos, -, G₀, hdec₀, hreg₀, hgirth₀⟩ :=
    SimpleGraph.exists_erdos_sachs (by omega : 2 ≤ 6) hℓ
  let P : Finset (Fin m) → Prop :=
    fun U ↦ 2 * (U.card - 1) < (G₀.induce (U : Set (Fin m))).edgeFinset.card
  have hP_univ : P Finset.univ := by
    let hiso : G₀.induce ((Finset.univ : Finset (Fin m)) : Set (Fin m)) ≃g G₀ :=
      { toFun := fun x ↦ x.1
        invFun := fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hcard_eq : (G₀.induce ((Finset.univ : Finset (Fin m)) : Set (Fin m))).edgeFinset.card =
        G₀.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
        SimpleGraph.coe_edgeFinset]
      refine Set.ncard_congr (fun e _ ↦ e.map hiso) ?_ ?_ ?_
      · intro e he; induction e using Sym2.inductionOn with | _ a b =>
        exact hiso.map_adj_iff.mpr he
      · intro e₁ e₂ _ _ h; exact Sym2.map.injective hiso.injective h
      · intro e he; induction e using Sym2.inductionOn with | _ a b =>
        exact ⟨s(hiso.symm a, hiso.symm b), hiso.symm.map_adj_iff.mpr he, by simp⟩
    have hdeg_sum : 2 * G₀.edgeFinset.card = 6 * m := by
      rw [← G₀.sum_degrees_eq_twice_card_edges]
      calc ∑ v : Fin m, G₀.degree v = ∑ _v : Fin m, 6 :=
            Finset.sum_congr rfl fun v _ ↦ hreg₀ v
        _ = 6 * m := by simp [mul_comm]
    dsimp only [P]
    rw [hcard_eq, Finset.card_univ, Fintype.card_fin]
    omega
  let S : Finset (Finset (Fin m)) := Finset.univ.filter P
  have hS_ne : S.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_univ⟩⟩
  obtain ⟨U, hUS, hUmin⟩ := Finset.exists_min_image S Finset.card hS_ne
  have hPU : P U := (Finset.mem_filter.mp hUS).2
  have hU_card : 2 ≤ U.card := by
    by_contra hlt
    have hle1 : U.card ≤ 1 := by omega
    have hemp : (G₀.induce (U : Set (Fin m))).edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.inductionOn with | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
        have haU : a.1 ∈ U := a.2; have hbU : b.1 ∈ U := b.2
        exact he.ne (Finset.card_le_one.mp hle1 _ haU _ hbU)
    dsimp only [P] at hPU
    rw [hemp, Finset.card_empty] at hPU
    omega
  let G : SimpleGraph U := G₀.induce (U : Set (Fin m))
  have hsub_le : ∀ (T : Finset U), T.Nonempty → T.card < U.card →
      (G.induce (T : Set U)).edgeFinset.card ≤ 2 * (T.card - 1) := by
    intro T hTne hTlt
    let T' : Finset (Fin m) := T.image Subtype.val
    have hT'_card : T'.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
    have hnotP : ¬ P T' := fun hPT' ↦ by
      have hle := hUmin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPT'⟩)
      omega
    have hcard_eq : (G.induce (T : Set U)).edgeFinset.card =
        (G₀.induce (T' : Set (Fin m))).edgeFinset.card := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
        SimpleGraph.coe_edgeFinset]
      let fwd : ↥(T : Set U) → ↥(T' : Set (Fin m)) := fun x ↦ ⟨x.1.1, by simp [T']⟩
      have hfwd_inj : Function.Injective fwd := fun x₁ x₂ h ↦ by
        have hv : x₁.1.1 = x₂.1.1 := congrArg (fun z : ↥(T' : Set (Fin m)) ↦ z.1) h
        exact Subtype.ext (Subtype.ext hv)
      have hfwd_surj : Function.Surjective fwd := fun y ↦ by
        obtain ⟨z, hzT, hz⟩ := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
        exact ⟨⟨z, hzT⟩, Subtype.ext hz⟩
      let f : ↥(T : Set U) ≃ ↥(T' : Set (Fin m)) :=
        Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩
      refine Set.ncard_congr (fun e _ ↦ e.map f) ?_ ?_ ?_
      · intro e he; induction e using Sym2.inductionOn with | _ a b =>
        simpa [SimpleGraph.mem_edgeSet, G, f, fwd] using he
      · intro e₁ e₂ _ _ h; exact Sym2.map.injective f.injective h
      · intro e he; induction e using Sym2.inductionOn with | _ a b =>
        refine ⟨s(f.symm a, f.symm b), ?_, by simp⟩
        have ha' : (f.symm a).1.1 = a.1 :=
          congrArg (fun z : ↥(T' : Set (Fin m)) ↦ z.1) (f.apply_symm_apply a)
        have hb' : (f.symm b).1.1 = b.1 :=
          congrArg (fun z : ↥(T' : Set (Fin m)) ↦ z.1) (f.apply_symm_apply b)
        change G₀.Adj (f.symm a).1.1 (f.symm b).1.1
        rwa [ha', hb']
    dsimp only [P] at hnotP
    rw [hcard_eq, ← hT'_card]; omega
  have hG_card : 2 * (Fintype.card U - 1) < G.edgeFinset.card := by
    simpa [G, Fintype.card_coe] using hPU
  have hG_egirth : (ℓ : ℕ∞) ≤ G.egirth := by
    rw [SimpleGraph.le_egirth]
    intro a w hw
    let emb : G →g G₀ := (SimpleGraph.Embedding.induce (G := G₀) (U : Set (Fin m))).toHom
    have hw_cyc : (w.map emb).IsCycle :=
      hw.map (SimpleGraph.Embedding.induce (G := G₀) (U : Set (Fin m))).injective
    simpa only [SimpleGraph.Walk.length_map] using
      SimpleGraph.le_egirth.mp hgirth₀ (emb a) (w.map emb) hw_cyc
  have hG_cut_pos : ∀ S : Finset U, S.Nonempty → Sᶜ.Nonempty →
      1 ≤ (G.edgeBoundaryFinset S).card := by
    intro S hSne hScne
    have hcard_sum : S.card + Sᶜ.card = Fintype.card U := by
      rw [add_comm]; exact Finset.card_compl_add_card S
    have hS_lt : S.card < Fintype.card U := by
      have hpos : 0 < Sᶜ.card := Finset.card_pos.mpr hScne; omega
    have hSc_lt : Sᶜ.card < Fintype.card U := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hSne; omega
    have h1 := G.sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset S
    have h2 := G.sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset Sᶜ
    have hdeg_split : ∑ v ∈ S, G.degree v + ∑ v ∈ Sᶜ, G.degree v = 2 * G.edgeFinset.card := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      simpa using Finset.sum_add_sum_compl S (fun v ↦ G.degree v)
    have hbd_eq : (G.edgeBoundaryFinset Sᶜ).card = (G.edgeBoundaryFinset S).card :=
      congrArg Finset.card (G.edgeBoundaryFinset_compl S)
    have hsub1 := hsub_le S hSne (by simpa [Fintype.card_coe] using hS_lt)
    have hsub2 := hsub_le Sᶜ hScne (by simpa [Fintype.card_coe] using hSc_lt)
    omega
  have hG_conn : G.Connected := by
    have hneU : Nonempty U := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; omega)
    obtain ⟨u₀⟩ := hneU
    refine (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨u₀, fun v ↦ ?_⟩
    by_contra hnr
    let S : Finset U := Finset.univ.filter (fun w ↦ G.Reachable u₀ w)
    have hSne : S.Nonempty := ⟨u₀, by simp [S]⟩
    have hScne : Sᶜ.Nonempty := ⟨v, by simp [S, hnr]⟩
    have hbd_empty : G.edgeBoundaryFinset S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.inductionOn with | _ x y =>
        rw [SimpleGraph.sym2_mem_edgeBoundaryFinset_iff] at he
        rcases he with ⟨hadj, (⟨hx, hy⟩ | ⟨hy, hx⟩)⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact hy (hx.trans hadj.reachable)
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact hx (hy.trans hadj.symm.reachable)
    have h1 := hG_cut_pos S hSne hScne
    rw [hbd_empty, Finset.card_empty] at h1
    omega
  have hG_pack : G.HasSpanningTreePacking 2 := by
    rw [hG_conn.hasSpanningTreePacking_iff_forall_finpartition]
    intro π
    by_cases h1 : π.parts.card ≤ 1
    · have : π.parts.card - 1 = 0 := by omega
      rw [this, mul_zero]; exact Nat.zero_le _
    · have hpart_le : ∀ P ∈ π.parts,
          (G.induce (P : Set U)).edgeFinset.card ≤ 2 * (P.card - 1) := fun P hP ↦ by
        have hPne := π.nonempty_of_mem_parts hP
        have hPlt : P.card < U.card := by
          obtain ⟨Q, hQ, hQP⟩ := Finset.exists_mem_ne (by omega : 1 < π.parts.card) P
          have hdisj : Disjoint P Q := π.supIndep.pairwiseDisjoint hP hQ hQP.symm
          obtain ⟨q, hq⟩ := π.nonempty_of_mem_parts hQ
          have hP_ssub : P ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hEq ↦
            Finset.disjoint_right.mp hdisj hq (hEq ▸ Finset.mem_univ q)
          have hlt := Finset.card_lt_card hP_ssub
          rwa [Finset.card_univ, Fintype.card_coe] at hlt
        exact hsub_le P hPne hPlt
      have hsum_parts : ∑ P ∈ π.parts, P.card = Fintype.card U := by
        rw [← Finset.card_univ]
        conv_rhs => rw [← π.biUnion_parts]
        rw [Finset.card_biUnion π.supIndep.pairwiseDisjoint]
        rfl
      have hsum_ind := G.card_crossingEdgeFinset_add_sum_card_induce π
      have hsum_bd : ∑ P ∈ π.parts, (G.induce (P : Set U)).edgeFinset.card +
          2 * π.parts.card ≤ 2 * Fintype.card U := by
        calc ∑ P ∈ π.parts, (G.induce (P : Set U)).edgeFinset.card + 2 * π.parts.card
            ≤ ∑ P ∈ π.parts, 2 * (P.card - 1) + 2 * π.parts.card :=
              Nat.add_le_add_right (Finset.sum_le_sum hpart_le) _
          _ = ∑ P ∈ π.parts, (2 * (P.card - 1) + 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm π.parts.card 2]
          _ = ∑ P ∈ π.parts, (2 * P.card) := Finset.sum_congr rfl fun P hP ↦ by
              have hpos : 1 ≤ P.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hP)
              omega
          _ = 2 * ∑ P ∈ π.parts, P.card := (Finset.mul_sum _ _ _).symm
          _ = 2 * Fintype.card U := by rw [hsum_parts]
      omega
  refine ⟨U, inferInstance, inferInstance, G, inferInstance, ?_, hG_conn, hG_pack, hG_egirth⟩
  rwa [Fintype.card_coe]

/-- **Obstruction to Bounded Rank-Preserving Binary Colorings**: for every integer `g`, there
exists a `2`-coverable finite binary matroid `M` of positive rank such that in every
rank-preserving rainbow circuit-free coloring of `M`, at least one color class has size at least
`g`. -/
theorem exists_two_colorable_isBinary_rankPreserving_large_colorClass (g : ℕ) :
    ∃ (α : Type) (M : Matroid α), M.Finite ∧ M.Nonempty ∧ M.IsBinary ∧ M.Colorable 2 ∧
      0 < M.rank ∧ ∀ {γ : Type*} (c : α → γ), IsRainbowCircuitFree M c →
        IsRankPreservingColoring M c → ∃ k ∈ c '' M.E, g ≤ (colorClass M c k).ncard := by
  let ℓ := max 3 g
  obtain ⟨U, _, _, G, _, hU2, hGconn, hGpack, hGgirth⟩ :=
    exists_connected_hasSpanningTreePacking_two_le_egirth (by omega : 3 ≤ ℓ)
  obtain ⟨Ts, hTs_tree, hTs_disj⟩ :=
    (SimpleGraph.hasSpanningTreePacking_iff_exists_pairwiseDisjoint_isSpanningTree G 2).mp hGpack
  let M : Matroid (Sym2 U) := G.graphicMatroid✶
  have hM_fin : M.Finite := by
    have := graphicMatroid_finite G; infer_instance
  have hM_bin : M.IsBinary := graphicMatroid_dual_isBinary G
  have hT0_base : G.graphicMatroid.IsBase (Ts 0) :=
    hGconn.graphicMatroid_isBase_iff_isSpanningTree.mpr (hTs_tree 0)
  have hT1_base : G.graphicMatroid.IsBase (Ts 1) :=
    hGconn.graphicMatroid_isBase_iff_isSpanningTree.mpr (hTs_tree 1)
  have hB0 : M.IsBase (G.edgeSet \ Ts 0) := hT0_base.compl_isBase_dual
  have hB1 : M.IsBase (G.edgeSet \ Ts 1) := hT1_base.compl_isBase_dual
  have hM_col2 : M.Colorable 2 := by
    refine ⟨![G.edgeSet \ Ts 0, G.edgeSet \ Ts 1], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact hB0.indep
      · exact hB1.indep
    · ext e; simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mem_iUnion, mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left And.left, fun heG ↦
        (em (e ∈ Ts 0)).elim
          (fun h0 ↦ Or.inr ⟨heG, fun h1 ↦ (hTs_disj (by decide)).le_bot ⟨h0, h1⟩⟩)
          fun h0 ↦ Or.inl ⟨heG, h0⟩⟩
  have hT1_sub : Ts 1 ⊆ G.edgeSet \ Ts 0 :=
    subset_sdiff.mpr ⟨hT1_base.subset_ground, (hTs_disj (by decide)).symm⟩
  have hT1_card : (Ts 1).ncard = Fintype.card U - 1 := by
    classical
    let F : Finset (Sym2 U) := (Set.toFinite (Ts 1)).toFinset
    have hF : (F : Set (Sym2 U)) = Ts 1 := Set.Finite.coe_toFinset _
    rw [← hF, Set.ncard_coe_finset]
    exact (hF ▸ hTs_tree 1).card_eq
  have hM_rank_pos : 0 < M.rank := by
    have hle := Set.ncard_le_ncard hT1_sub (Set.toFinite (G.edgeSet \ Ts 0))
    rw [hT1_card, hB0.ncard_eq_rank] at hle; omega
  have hM_nonempty : M.Nonempty := by
    have hne0 : (G.edgeSet \ Ts 0).ncard ≠ 0 := by rw [hB0.ncard_eq_rank]; omega
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hne0
    exact ⟨⟨e, he.1⟩⟩
  refine ⟨Sym2 U, M, hM_fin, hM_nonempty, hM_bin, hM_col2, hM_rank_pos,
    fun {γ} c hrcf hrp ↦ ?_⟩
  obtain ⟨k, hk_mem, hK_coc⟩ :=
    IsBinary.exists_colorClass_isCocircuit_of_isRainbowCircuitFree hM_bin hrcf hrp
  have hK_circ : G.graphicMatroid.IsCircuit (colorClass M c k) :=
    Matroid.dual_isCocircuit_iff.mp hK_coc
  have hnot_acyc : ¬ (SimpleGraph.fromEdgeSet (colorClass M c k)).IsAcyclic := fun hacyc ↦
    hK_circ.not_indep ((SimpleGraph.graphicMatroid_indep_iff G).mpr ⟨hK_circ.subset_ground, hacyc⟩)
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle] at hnot_acyc
  push Not at hnot_acyc
  obtain ⟨v, w, hw⟩ := hnot_acyc
  have hleG : SimpleGraph.fromEdgeSet (colorClass M c k) ≤ G :=
    fun _ _ huv ↦ hK_circ.subset_ground ((SimpleGraph.fromEdgeSet_adj _).mp huv).1
  let wG : G.Walk v v := w.mapLe hleG
  have hwG : wG.IsCycle := hw.mapLe hleG
  have hlen_ge : ℓ ≤ wG.length := by
    have h := SimpleGraph.le_egirth.mp hGgirth v wG hwG
    exact Nat.cast_le.mp h
  have hedges_sub : (wG.edges.toFinset : Set (Sym2 U)) ⊆ colorClass M c k := by
    intro e he
    have hm := w.edges_subset_edgeSet (by
      simpa [wG, SimpleGraph.Walk.edges_mapLe_eq_edges] using List.mem_toFinset.mp he)
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hm
    exact hm.1
  have hcard_edges : wG.length = wG.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hwG.edges_nodup, wG.length_edges]
  have hle_ncard : wG.edges.toFinset.card ≤ (colorClass M c k).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hedges_sub (Set.toFinite _)
  exact ⟨k, hk_mem, by omega⟩

private lemma two_colorable_connected_isBinary_rank_loss_small {r : ℕ} (hr : 0 < r) (hr6 : r ≤ 6) :
    ∃ (α : Type) (M : Matroid α), M.Finite ∧ M.Connected ∧ M.IsBinary ∧ M.Colorable 2 ∧
      M.rank = r ∧ ∀ {γ : Type*} (c : α → γ), IsRainbowCircuitFree M c →
        (∀ k, (colorClass M c k).ncard ≤ 3) → numColors M c ≤ Nat.ceil ((6 : ℝ) / 7 * (r : ℝ)) := by
  let M : Matroid (Fin (r + 1)) := Matroid.unif r (r + 1)
  have hM_fin : M.Finite := inferInstance
  have hM_conn : M.Connected := Matroid.unif_connected_iff.mpr (Or.inr ⟨hr, Nat.lt_succ_self r⟩)
  have hM_bin : M.IsBinary := by
    have hdual : M = (Matroid.unif 1 (r + 1))✶ := by
      rw [Matroid.unif_dual_eq (by omega : 1 ≤ r + 1), Nat.add_sub_cancel]
    have hP : Pairwise (Disjoint on fun _ : Unit ↦ (univ : Set (Fin (r + 1)))) :=
      fun _ _ h ↦ (h rfl).elim
    have hcov : (univ : Set (Fin (r + 1))) ⊆ ⋃ _ : Unit, univ := fun x hx ↦ mem_iUnion.mpr ⟨(), hx⟩
    have hU1 : Matroid.unif 1 (r + 1) =
        Matroid.partitionMatroid univ (fun _ : Unit ↦ univ) (fun _ ↦ 1) hP := by
      refine Matroid.ext_indep rfl fun I _ ↦ ?_
      rw [Matroid.unif_indep_iff, Matroid.partitionMatroid_indep_iff_of_subset hcov]
      simp
    have hbin1 : (Matroid.unif 1 (r + 1)).IsBinary :=
      hU1 ▸ Matroid.partitionMatroid_one_isBinary _ _ hP
    rw [hdual]; exact hbin1.dual
  have hM_col2 : M.Colorable 2 := by
    let I₀ : Set (Fin (r + 1)) := {i | i.1 < r}
    let I₁ : Set (Fin (r + 1)) := {⟨r, Nat.lt_succ_self r⟩}
    refine ⟨![I₀, I₁], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change M.Indep I₀
        rw [Matroid.unif_indep_iff]
        have hI₀_sub : I₀ ⊆ (Finset.univ.filter (fun x : Fin (r + 1) ↦ x.1 < r) : Set _) :=
          fun _ h ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hcard : (Finset.univ.filter (fun x : Fin (r + 1) ↦ x.1 < r)).card ≤ r := by
          have hsub_fin : Finset.univ.filter (fun x : Fin (r + 1) ↦ x.1 < r) =
              Finset.image (Fin.castSucc : Fin r → Fin (r + 1)) Finset.univ := by
            ext ⟨m, hm⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hlt ↦ ⟨⟨m, hlt⟩, rfl⟩, fun ⟨⟨a, ha⟩, heq⟩ ↦ by
              have : a = m := Fin.mk.inj heq; omega⟩
          rw [hsub_fin, Finset.card_image_of_injective _ (Fin.castSucc_injective r),
            Finset.card_univ, Fintype.card_fin]
        calc I₀.encard
            ≤ (Finset.univ.filter (fun x : Fin (r + 1) ↦ x.1 < r) : Set (Fin (r + 1))).encard :=
              Set.encard_le_encard hI₀_sub
          _ ≤ (r : ℕ∞) := by
              rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr hcard
      · change M.Indep I₁
        rw [Matroid.unif_indep_iff, Set.encard_singleton]
        exact_mod_cast hr
    · ext ⟨m, hm⟩
      simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Fin.ext (by simpa using heq))
  have hM_rank : M.rank = r := by
    rw [Matroid.unif_rank_eq r (r + 1)]; exact min_eq_right (by omega)
  refine ⟨Fin (r + 1), M, hM_fin, hM_conn, hM_bin, hM_col2, hM_rank,
    fun {γ} c hrcf _ ↦ ?_⟩
  have hle_r : numColors M c ≤ r := hrcf.numColors_le_rank.trans_eq hM_rank
  have hr_le_ceil : r ≤ Nat.ceil ((6 : ℝ) / 7 * (r : ℝ)) := by
    rw [← Nat.lt_add_one_iff]
    by_contra! hlt
    have hceil_le : Nat.ceil ((6 : ℝ) / 7 * (r : ℝ)) ≤ r - 1 := by omega
    have hreal : (6 : ℝ) / 7 * (r : ℝ) ≤ (r - 1 : ℕ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hr
    rw [hcast] at hreal
    have hr6' : (r : ℝ) ≤ 6 := by exact_mod_cast hr6
    linarith
  exact hle_r.trans hr_le_ceil

/-- **Constant-Fraction Rank Loss with Color Classes of Size at Most `3`**: for every positive
integer `r`, there exists a `2`-coverable connected finite binary matroid `M` of rank `r` such that
any rainbow circuit-free coloring of `M` whose color classes each have size at most `3` uses at
most `⌈(6/7) · r⌉` colors. -/
theorem exists_two_colorable_connected_isBinary_rank_loss {r : ℕ} (hr : 0 < r) :
    ∃ (α : Type) (M : Matroid α), M.Finite ∧ M.Connected ∧ M.IsBinary ∧ M.Colorable 2 ∧
      M.rank = r ∧ ∀ {γ : Type*} (c : α → γ), IsRainbowCircuitFree M c →
        (∀ k, (colorClass M c k).ncard ≤ 3) → numColors M c ≤ Nat.ceil ((6 : ℝ) / 7 * (r : ℝ)) := by
  by_cases hr6 : r ≤ 6
  · exact two_colorable_connected_isBinary_rank_loss_small hr hr6
  · let q : ℕ := r / 7
    let j : ℕ := r % 7 + 1
    have hq : 1 ≤ q := Nat.div_pos (by omega) (by omega)
    have hj1 : 1 ≤ j := by omega
    have hj7 : j ≤ 7 := by have := Nat.mod_lt r (by omega : 0 < 7); omega
    have hr_eq : 7 * q + j - 1 = r := by
      have hdiv := Nat.div_add_mod r 7
      dsimp only [q, j]; omega
    let M := rankLossMatroid q j
    refine ⟨Sym2 (RankLossVertex q j), M, rankLossMatroid_finite q j,
      rankLossMatroid_connected hq, rankLossMatroid_isBinary q j,
      rankLossMatroid_colorable_two hq, (rank_rankLossMatroid hq).trans hr_eq,
      fun {γ} c hrcf hclass ↦ ?_⟩
    have hbounds := numColors_bounds_of_isRainbowCircuitFree (M := M) (g := 4) (by omega)
      (𝒞 := rankLossCuts q j) (fun _ hC ↦ isCircuit_of_mem_rankLossCuts hq hC)
      (fun i _ hi X _ hX ↦ ncard_rankLossCuts_two_le_inter_le_eq (by omega) hX)
      hrcf hclass
    have hnum_le : numColors M c ≤ 6 * q + j - 1 := by
      have h1 := hbounds.2.2.2
      rw [ncard_ground_rankLossMatroid hq, ncard_rankLossCuts hq] at h1
      omega
    have hceil_ge : 6 * q + j - 1 ≤ Nat.ceil ((6 : ℝ) / 7 * (r : ℝ)) := by
      by_contra! hlt
      have hceil_le : Nat.ceil ((6 : ℝ) / 7 * (r : ℝ)) ≤ 6 * q + j - 2 := by omega
      have hreal : (6 : ℝ) / 7 * (r : ℝ) ≤ ((6 * q + j - 2 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
      have hr_cast : (r : ℝ) = 7 * (q : ℝ) + (j : ℝ) - 1 := by
        have h := congrArg (Nat.cast (R := ℝ)) hr_eq
        push_cast [show 1 ≤ 7 * q + j by omega] at h; exact h.symm
      have hsub_cast : ((6 * q + j - 2 : ℕ) : ℝ) = 6 * (q : ℝ) + (j : ℝ) - 2 := by
        have h2 : 2 ≤ 6 * q + j := by omega
        rw [Nat.cast_sub h2]; push_cast; rfl
      rw [hr_cast, hsub_cast] at hreal
      have hj7' : (j : ℝ) ≤ 7 := by exact_mod_cast hj7
      linarith
    exact hnum_le.trans hceil_ge

end CoveringAndRankLoss

end Papers.arxiv_2012_05037
