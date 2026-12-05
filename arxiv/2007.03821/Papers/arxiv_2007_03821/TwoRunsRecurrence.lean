module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Nabawanda, F. Rakotondrajao, A. S.
   Bamunoba, "Run Distribution Over Flattened Partitions", arXiv:2007.03821 (v1),
   https://arxiv.org/abs/2007.03821v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03821.PermOps

/-!
# First-Two-Elements Recurrence for Flattened Partitions

Formalizes Theorem  (Equation `\eqref{oli}`) from Section 2.1 of
`main.tex` (`arXiv:2007.03821v1`), under standard Lean axioms,
by splitting flattened partitions over `[n + 2]` according to whether `1` and `2` belong to the
same run (`σ 1 = 1` in 0-indexed `Fin (n + 2)`) or to different runs (`σ 1 ≠ 1`).

## Main declarations

- `Papers.arxiv_2007_03821.card_same_first_run_eq`: enumerates flattened partitions in
  `flattenedPermsRuns (n + 2) k` with `1` and `2` in the same run (`flattenedCount (n + 1) k`).
- `Papers.arxiv_2007_03821.card_diff_first_run_eq`: enumerates flattened partitions in
  `flattenedPermsRuns (n + 2) k` with `1` and `2` in different runs.
- `Papers.arxiv_2007_03821.flattenedCount_succ_succ`: the recurrence
  `f_{n+2, k} = f_{n+1, k} + ∑ i ∈ Icc 1 n, n.choose i * f_{n+1-i, k-1}` for `1 ≤ k`
  (Theorem , generalizing `1 ≤ k ≤ n`).

## Source correspondence

- `main.tex` (v1), Section 2.1,
  Theorem  / Equation `\eqref{oli}` (`main.tex` lines 285–298).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2007_03821

open Equiv (Perm)
open Finset

private lemma isRunStartAt_blockStandardize_pos_iff {n : ℕ} (σ : Perm (Fin n)) (p m : ℕ)
    (hpm : p + m ≤ n) {a : Fin m} (ha : 0 < a.val) :
    IsRunStartAt (σ.blockStandardize p m hpm) a ↔ IsRunStartAt σ ⟨p + a.val, by omega⟩ := by
  have ha_lt := a.isLt
  rw [isRunStartAt_iff, isRunStartAt_iff]
  have hpa : 0 < p + a.val := by omega
  have heq : (⟨(⟨p + a.val, by omega⟩ : Fin n).val - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩ : Fin n) =
      ⟨p + (a.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
  constructor
  · rintro (hz | ⟨_, hdec⟩)
    · omega
    · refine Or.inr ⟨hpa, ?_⟩
      rw [heq]
      exact (Equiv.Perm.blockStandardize_lt_iff σ p m hpm a ⟨a.val - 1, by omega⟩).mp hdec
  · rintro (hz | ⟨_, hdec⟩)
    · dsimp at hz; omega
    · refine Or.inr ⟨ha, ?_⟩
      rw [heq] at hdec
      exact (Equiv.Perm.blockStandardize_lt_iff σ p m hpm a ⟨a.val - 1, by omega⟩).mpr hdec

private lemma isFlattened_blockStandardize_of_isRunStartAt {n : ℕ} {σ : Perm (Fin n)}
    (hσ : IsFlattened σ) {p m : ℕ} (hpm : p + m ≤ n) (hp_lt : p < n)
    (hp : IsRunStartAt σ ⟨p, hp_lt⟩) :
    IsFlattened (σ.blockStandardize p m hpm) := by
  rw [isFlattened_iff]
  intro i j hij hi hj
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  have hjpos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hij)
  have hri : IsRunStartAt σ ⟨p + i.val, by omega⟩ := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · convert hp using 1
      exact Fin.ext (by dsimp; omega)
    · exact (isRunStartAt_blockStandardize_pos_iff σ p m hpm hipos).mp hi
  have hrj : IsRunStartAt σ ⟨p + j.val, by omega⟩ :=
    (isRunStartAt_blockStandardize_pos_iff σ p m hpm hjpos).mp hj
  have hlt := (isFlattened_iff σ).mp hσ ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩
    (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hij; omega)) hri hrj
  exact (Equiv.Perm.blockStandardize_lt_iff σ p m hpm i j).mpr hlt

private lemma prefixCombine_empty_recover {n : ℕ} {σ : Perm (Fin (n + 2))}
    (hσ : IsFlattened σ) (h1 : σ ⟨1, by omega⟩ = ⟨1, by omega⟩) :
    let τ := σ.blockStandardize 1 (n + 1) (by omega)
    let E : Finset (Fin (n + 2)) := ∅
    IsFlattened τ ∧
      prefixCombine (by omega : n + 1 < n + 2) E (Finset.notMem_empty _) (by simp [E]) τ =
        σ := by
  intro τ E
  have h0_eq : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := apply_zero_of_isFlattened hσ
  have hm_lt : n + 1 < n + 2 := by omega
  have h0_not : (⟨0, Nat.zero_lt_of_lt hm_lt⟩ : Fin (n + 2)) ∉ E := Finset.notMem_empty _
  have hS_card : E.card = n + 2 - 1 - (n + 1) := by simp [E]
  let Ac : Finset (Fin (n + 2)) := (insert (⟨0, Nat.zero_lt_of_lt hm_lt⟩ : Fin (n + 2)) E)ᶜ
  have hAc := card_compl_insert_zero hm_lt h0_not hS_card
  let f : Fin (n + 1) → Fin (n + 2) := fun j ↦ σ ⟨1 + j.val, by omega⟩
  have hf_inj : Function.Injective f := fun a b h ↦ by
    have hv := congrArg Fin.val (σ.injective h); dsimp [f] at hv; exact Fin.ext (by omega)
  have hAc_img : Finset.univ.image f = Ac := by
    ext x
    simp only [Ac, E, Finset.mem_compl, Finset.mem_insert, Finset.notMem_empty, or_false,
      Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨j, rfl⟩ heq
      have hv := congrArg Fin.val (σ.injective (heq.trans h0_eq.symm))
      dsimp at hv; omega
    · intro hne
      have hp : 0 < (σ.symm x).val := by
        by_contra hle
        have hp0 : σ.symm x = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hne ((σ.apply_symm_apply x).symm.trans ((congrArg σ hp0).trans h0_eq))
      refine ⟨⟨(σ.symm x).val - 1, by have := (σ.symm x).isLt; omega⟩, ?_⟩
      rw [show (⟨1 + ((σ.symm x).val - 1), by have := (σ.symm x).isLt; omega⟩ : Fin (n + 2)) =
        σ.symm x from Fin.ext (by dsimp; omega), σ.apply_symm_apply]
  have hcomb : prefixCombine hm_lt E h0_not hS_card τ = σ := by
    ext x
    have hx_lt : x.val < n + 2 := x.isLt
    by_cases hx : x.val < 1
    · have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by change x.val = 0; omega)
      rw [hx0, prefixCombine_zero, h0_eq]
    · have hx_ge : n + 2 - (n + 1) ≤ x.val := by omega
      rw [prefixCombine_apply_ge hm_lt E h0_not hS_card τ hx_ge]
      let g : Perm (Fin (n + 1)) :=
        Equiv.ofBijective (fun j ↦ (Ac.orderIsoOfFin hAc).symm
          ⟨f j, hAc_img ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩) <| by
          rw [Nat.bijective_iff_injective_and_card]
          exact ⟨fun _ _ h ↦
              hf_inj (congrArg Subtype.val ((Ac.orderIsoOfFin hAc).symm.injective h)),
            rfl⟩
      have hg : g = τ :=
        Equiv.Perm.standardize_eq_of_isOrderIsomorphic hf_inj fun _ _ ↦
          (Ac.orderIsoOfFin hAc).symm.lt_iff_lt
      have hk := congrArg (fun y ↦ (Ac.orderIsoOfFin hAc y : Fin (n + 2)))
        (congrArg (fun p : Perm (Fin (n + 1)) ↦ p ⟨x.val - (n + 2 - (n + 1)), by omega⟩) hg.symm)
      have hfk : (Ac.orderIsoOfFin hAc (g ⟨x.val - (n + 2 - (n + 1)), by omega⟩) : Fin (n + 2)) =
          f ⟨x.val - (n + 2 - (n + 1)), by omega⟩ :=
        congrArg Subtype.val ((Ac.orderIsoOfFin hAc).apply_symm_apply _)
      rw [hfk] at hk
      exact congrArg Fin.val (hk.trans (congrArg σ (Fin.ext (by dsimp; omega))))
  refine ⟨?_, hcomb⟩
  rw [isFlattened_iff]
  intro i j hij hi hj
  have hi_lt : i.val < n + 1 := i.isLt
  have hj_lt : j.val < n + 1 := j.isLt
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hi_eq : i = ⟨0, Nat.succ_pos n⟩ := Fin.ext hi0
    rw [hi_eq, Equiv.Perm.blockStandardize_lt_iff]
    change σ ⟨1, by omega⟩ < σ ⟨1 + j.val, by omega⟩
    rw [h1]
    have hjpos : 0 < j.val := by have := Fin.lt_def.mp hij; omega
    have hv0 : (σ ⟨1 + j.val, by omega⟩).val ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val (σ.injective ((Fin.ext h).trans h0_eq.symm))
      dsimp only at hv; omega
    have hv1 : (σ ⟨1 + j.val, by omega⟩).val ≠ 1 := fun h ↦ by
      have hv := congrArg Fin.val (σ.injective ((Fin.ext h).trans h1.symm))
      dsimp only at hv; omega
    exact Fin.lt_def.mpr (show 1 < (σ ⟨1 + j.val, by omega⟩).val by omega)
  · have hjpos : 0 < j.val := hipos.trans (Fin.lt_def.mp hij)
    have hri := (isRunStartAt_blockStandardize_pos_iff σ 1 (n + 1) (by omega) hipos).mp hi
    have hrj := (isRunStartAt_blockStandardize_pos_iff σ 1 (n + 1) (by omega) hjpos).mp hj
    exact (Equiv.Perm.blockStandardize_lt_iff σ 1 (n + 1) (by omega) i j).mpr <|
      (isFlattened_iff σ).mp hσ _ _
        (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hij; omega)) hri hrj

/-- Number of flattened partitions in `flattenedPermsRuns (n + 2) k` whose first two values
(`0` and `1` in 0-indexed `Fin (n + 2)`) lie in the same run (`σ 1 = 1`). -/
theorem card_same_first_run_eq (n k : ℕ) :
    ((flattenedPermsRuns (n + 2) k).filter
      (fun σ ↦ σ ⟨1, by omega⟩ = ⟨1, by omega⟩)).card = flattenedCount (n + 1) k := by
  rw [flattenedCount_def]
  symm
  let E : Finset (Fin (n + 2)) := ∅
  have hm_lt : n + 1 < n + 2 := by omega
  have h0_not : (⟨0, Nat.zero_lt_of_lt hm_lt⟩ : Fin (n + 2)) ∉ E := Finset.notMem_empty _
  have hS_card : E.card = n + 2 - 1 - (n + 1) := by simp [E]
  have hinit : E = initRunSubset (n + 2) (n + 2 - 1 - (n + 1)) := by
    ext x
    simp only [E, Finset.notMem_empty, mem_initRunSubset_iff, false_iff]
    omega
  refine Finset.card_bij (fun τ _ ↦ prefixCombine hm_lt E h0_not hS_card τ) ?_ ?_ ?_
  · intro τ hτ
    have hτf := ((mem_flattenedPermsRuns_iff τ).mp hτ).1
    have hτr := ((mem_flattenedPermsRuns_iff τ).mp hτ).2
    rw [Finset.mem_filter, mem_flattenedPermsRuns_iff]
    refine ⟨⟨isFlattened_prefixCombine hm_lt E h0_not hS_card hτf, ?_⟩, ?_⟩
    · rw [runCount_prefixCombine_of_eq hm_lt (by omega) E h0_not hS_card hτf hinit, hτr]
    · rw [prefixCombine_apply_ge hm_lt E h0_not hS_card τ (i := ⟨1, by omega⟩)
        (by change n + 2 - (n + 1) ≤ 1; omega)]
      have hτ0 : τ ⟨1 - (n + 2 - (n + 1)), by omega⟩ = ⟨0, Nat.succ_pos n⟩ := by
        rw [show (⟨1 - (n + 2 - (n + 1)), by omega⟩ : Fin (n + 1)) = 0 from
          Fin.ext (by dsimp; omega)]
        exact apply_zero_of_isFlattened hτf
      rw [hτ0]
      let Ac : Finset (Fin (n + 2)) :=
        (insert (⟨0, Nat.zero_lt_of_lt hm_lt⟩ : Fin (n + 2)) E)ᶜ
      have hAc : Ac.card = n + 1 := card_compl_insert_zero hm_lt h0_not hS_card
      have h1Ac : (⟨1, by omega⟩ : Fin (n + 2)) ∈ Ac := by
        simp only [Ac, E, Finset.mem_compl, Finset.mem_insert, Finset.notMem_empty, or_false]
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv; omega
      let z0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
      have hle : (Ac.orderIsoOfFin hAc z0 : Fin (n + 2)) ≤ ⟨1, by omega⟩ := by
        have hm := (Ac.orderIsoOfFin hAc).monotone
          (Fin.le_def.mpr (Nat.zero_le _) : z0 ≤ (Ac.orderIsoOfFin hAc).symm ⟨⟨1, by omega⟩, h1Ac⟩)
        simpa using Subtype.coe_le_coe.mpr hm
      have hne0 : (Ac.orderIsoOfFin hAc z0 : Fin (n + 2)) ≠ ⟨0, by omega⟩ := by
        have hmem := (Ac.orderIsoOfFin hAc z0).2
        simp only [Ac, E, Finset.mem_compl, Finset.mem_insert, Finset.notMem_empty,
          or_false] at hmem
        exact hmem
      have hv0 : (Ac.orderIsoOfFin hAc z0 : Fin (n + 2)).val ≠ 0 :=
        fun h ↦ hne0 (Fin.ext h)
      have hvle : (Ac.orderIsoOfFin hAc z0 : Fin (n + 2)).val ≤ 1 := Fin.le_def.mp hle
      exact Fin.ext (show (Ac.orderIsoOfFin hAc z0 : Fin (n + 2)).val = 1 by omega)
  · intro τ₁ _ τ₂ _ heq
    have hb := congrArg
      (fun σ : Perm (Fin (n + 2)) ↦ σ.blockStandardize (n + 2 - (n + 1)) (n + 1) (by omega)) heq
    rwa [blockStandardize_prefixCombine hm_lt E h0_not hS_card τ₁,
      blockStandardize_prefixCombine hm_lt E h0_not hS_card τ₂] at hb
  · intro σ hσ
    rw [Finset.mem_filter, mem_flattenedPermsRuns_iff] at hσ
    obtain ⟨⟨hσf, hσr⟩, hσ1⟩ := hσ
    obtain ⟨hτf, hcomb⟩ := prefixCombine_empty_recover hσf hσ1
    refine ⟨σ.blockStandardize 1 (n + 1) (by omega), ?_, hcomb⟩
    rw [mem_flattenedPermsRuns_iff]
    refine ⟨hτf, ?_⟩
    have hrc := runCount_prefixCombine_of_eq hm_lt (by omega) E h0_not hS_card hτf hinit
    rw [hcomb] at hrc
    exact hrc.symm.trans hσr

private lemma card_upperFinset (n : ℕ) :
    (Finset.univ.filter (fun x : Fin (n + 2) ↦ 2 ≤ x.val)).card = n := by
  have heq : Finset.univ.filter (fun x : Fin (n + 2) ↦ 2 ≤ x.val) =
      Finset.univ.image (fun j : Fin n ↦ (⟨j.val + 2, by omega⟩ : Fin (n + 2))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hx ↦ ⟨⟨x.val - 2, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      fun ⟨j, hj⟩ ↦ by rw [← hj]; dsimp; omega⟩
  rw [heq, Finset.card_image_of_injective _ fun a b h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega), Finset.card_fin]

/-- Number of flattened partitions in `flattenedPermsRuns (n + 2) k` whose first two values
(`0` and `1` in 0-indexed `Fin (n + 2)`) lie in different runs (`σ 1 ≠ 1`), for `2 ≤ k`. -/
theorem card_diff_first_run_eq (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ((flattenedPermsRuns (n + 2) k).filter
      (fun σ ↦ σ ⟨1, by omega⟩ ≠ ⟨1, by omega⟩)).card =
      ∑ i ∈ Finset.Icc 1 n, n.choose i * flattenedCount (n + 1 - i) (k - 1) := by
  let U : Finset (Fin (n + 2)) := Finset.univ.filter (fun x : Fin (n + 2) ↦ 2 ≤ x.val)
  let T : Finset (Σ m : ℕ, Finset (Fin (n + 2)) × Perm (Fin m)) :=
    (Finset.Icc 1 n).sigma fun m ↦ (U.powersetCard (n + 1 - m)) ×ˢ flattenedPermsRuns m (k - 1)
  have hT_card :
      T.card = ∑ i ∈ Finset.Icc 1 n, n.choose i * flattenedCount (n + 1 - i) (k - 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_bij (fun m _ ↦ n + 1 - m) ?_ ?_ ?_ ?_
    · intro m hm
      have hm' := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := Finset.mem_Icc.mp hm₁
      have h2 := Finset.mem_Icc.mp hm₂
      omega
    · intro i hi
      have hi' := Finset.mem_Icc.mp hi
      exact ⟨n + 1 - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      have hm' := Finset.mem_Icc.mp hm
      rw [Finset.card_product, Finset.card_powersetCard, card_upperFinset, flattenedCount_def,
        show n + 1 - (n + 1 - m) = m by omega]
  rw [← hT_card]
  symm
  let buildPerm : ∀ p ∈ T, Perm (Fin (n + 2)) := fun p hp ↦
    have hm : 1 ≤ p.1 ∧ p.1 ≤ n := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
    have hSp : p.2.1 ∈ U.powersetCard (n + 1 - p.1) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).1
    have h0 : (⟨0, by omega⟩ : Fin (n + 2)) ∉ p.2.1 := fun hmem ↦ by
      have hU := (Finset.mem_powersetCard.mp hSp).1 hmem
      simp [U] at hU
    have hSc : p.2.1.card = n + 2 - 1 - p.1 := (Finset.mem_powersetCard.mp hSp).2
    prefixCombine (by omega : p.1 < n + 2) p.2.1 h0 hSc p.2.2
  refine Finset.card_bij buildPerm ?_ ?_ ?_
  · rintro ⟨m, S, τ⟩ hp
    dsimp only [buildPerm]
    have hm : 1 ≤ m ∧ m ≤ n := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
    have hSp : S ∈ U.powersetCard (n + 1 - m) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).1
    have hτ : τ ∈ flattenedPermsRuns m (k - 1) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).2
    have hSU : S ⊆ U := (Finset.mem_powersetCard.mp hSp).1
    have hSc : S.card = n + 2 - 1 - m := (Finset.mem_powersetCard.mp hSp).2
    have hm_lt : m < n + 2 := by omega
    have h0 : (⟨0, Nat.zero_lt_of_lt hm_lt⟩ : Fin (n + 2)) ∉ S := fun hmem ↦ by
      have hU := hSU hmem; simp [U] at hU
    have hne : S ≠ initRunSubset (n + 2) (n + 2 - 1 - m) := fun heq ↦ by
      have h1mem : (⟨1, by omega⟩ : Fin (n + 2)) ∈ initRunSubset (n + 2) (n + 2 - 1 - m) := by
        rw [mem_initRunSubset_iff]
        exact ⟨by simp, by change 1 ≤ n + 2 - 1 - m; omega⟩
      rw [← heq] at h1mem
      have h1U := hSU h1mem
      simp [U] at h1U
    have hτf := ((mem_flattenedPermsRuns_iff τ).mp hτ).1
    have hτr := ((mem_flattenedPermsRuns_iff τ).mp hτ).2
    rw [Finset.mem_filter, mem_flattenedPermsRuns_iff]
    refine ⟨⟨isFlattened_prefixCombine hm_lt S h0 hSc hτf, ?_⟩, ?_⟩
    · rw [runCount_prefixCombine_of_ne hm_lt hm.1 S h0 hSc hτf hne, hτr]; omega
    · intro h1eq
      have himg := prefixCombine_image_prefix hm_lt S h0 hSc τ
      have hmem_img : prefixCombine hm_lt S h0 hSc τ ⟨1, by omega⟩ ∈
          Finset.univ.image (fun j : Fin (n + 2 - 1 - m) ↦
            prefixCombine hm_lt S h0 hSc τ ⟨j.val + 1, by omega⟩) :=
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      have hmemS : prefixCombine hm_lt S h0 hSc τ ⟨1, by omega⟩ ∈ S :=
        (Finset.ext_iff.mp himg _).mp hmem_img
      have h1S : (⟨1, by omega⟩ : Fin (n + 2)) ∈ S := h1eq ▸ hmemS
      have h1U := hSU h1S
      simp [U] at h1U
  · rintro ⟨m₁, S₁, τ₁⟩ hp₁ ⟨m₂, S₂, τ₂⟩ hp₂ heq
    dsimp only [buildPerm] at heq
    have hm₁ : 1 ≤ m₁ ∧ m₁ ≤ n := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).1
    have hm₂ : 1 ≤ m₂ ∧ m₂ ≤ n := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₂).1
    have hSp₁ : S₁ ∈ U.powersetCard (n + 1 - m₁) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp₁).2).1
    have hSp₂ : S₂ ∈ U.powersetCard (n + 1 - m₂) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp₂).2).1
    have hτ₁ : τ₁ ∈ flattenedPermsRuns m₁ (k - 1) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp₁).2).2
    have hτ₂ : τ₂ ∈ flattenedPermsRuns m₂ (k - 1) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp₂).2).2
    have hne₁ : S₁ ≠ initRunSubset (n + 2) (n + 2 - 1 - m₁) := fun h ↦ by
      have h1mem : (⟨1, by omega⟩ : Fin (n + 2)) ∈ initRunSubset (n + 2) (n + 2 - 1 - m₁) :=
        (mem_initRunSubset_iff _).mpr ⟨by simp, by change 1 ≤ n + 2 - 1 - m₁; omega⟩
      rw [← h] at h1mem
      have h1U := (Finset.mem_powersetCard.mp hSp₁).1 h1mem
      simp [U] at h1U
    have hne₂ : S₂ ≠ initRunSubset (n + 2) (n + 2 - 1 - m₂) := fun h ↦ by
      have h1mem : (⟨1, by omega⟩ : Fin (n + 2)) ∈ initRunSubset (n + 2) (n + 2 - 1 - m₂) :=
        (mem_initRunSubset_iff _).mpr ⟨by simp, by change 1 ≤ n + 2 - 1 - m₂; omega⟩
      rw [← h] at h1mem
      have h1U := (Finset.mem_powersetCard.mp hSp₂).1 h1mem
      simp [U] at h1U
    have hτf₁ := ((mem_flattenedPermsRuns_iff τ₁).mp hτ₁).1
    have hτf₂ := ((mem_flattenedPermsRuns_iff τ₂).mp hτ₂).1
    have h0₁ : (⟨0, Nat.zero_lt_of_lt (by omega : m₁ < n + 2)⟩ : Fin (n + 2)) ∉ S₁ :=
      fun hmem ↦ by have hU := (Finset.mem_powersetCard.mp hSp₁).1 hmem; simp [U] at hU
    have h0₂ : (⟨0, Nat.zero_lt_of_lt (by omega : m₂ < n + 2)⟩ : Fin (n + 2)) ∉ S₂ :=
      fun hmem ↦ by have hU := (Finset.mem_powersetCard.mp hSp₂).1 hmem; simp [U] at hU
    have hS₁ : S₁.card = n + 2 - 1 - m₁ := (Finset.mem_powersetCard.mp hSp₁).2
    have hS₂ : S₂.card = n + 2 - 1 - m₂ := (Finset.mem_powersetCard.mp hSp₂).2
    have h2₁ : 2 ≤ runCount (prefixCombine (by omega : m₁ < n + 2) S₁ h0₁ hS₁ τ₁) := by
      rw [runCount_prefixCombine_of_ne _ hm₁.1 S₁ h0₁ hS₁ hτf₁ hne₁,
        ((mem_flattenedPermsRuns_iff τ₁).mp hτ₁).2]; omega
    have h2₂ : 2 ≤ runCount (prefixCombine (by omega : m₂ < n + 2) S₂ h0₂ hS₂ τ₂) := by
      rw [runCount_prefixCombine_of_ne _ hm₂.1 S₂ h0₂ hS₂ hτf₂ hne₂,
        ((mem_flattenedPermsRuns_iff τ₂).mp hτ₂).2]; omega
    have hr₁ := secondRunStart_prefixCombine (by omega : m₁ < n + 2) hm₁.1 S₁ h0₁ hS₁ hτf₁ hne₁ h2₁
    have hr₂ := secondRunStart_prefixCombine (by omega : m₂ < n + 2) hm₂.1 S₂ h0₂ hS₂ hτf₂ hne₂ h2₂
    have hsec_eq :
        (secondRunStart (prefixCombine (by omega : m₁ < n + 2) S₁ h0₁ hS₁ τ₁) h2₁).val =
          (secondRunStart (prefixCombine (by omega : m₂ < n + 2) S₂ h0₂ hS₂ τ₂) h2₂).val := by
      congr 1
      exact le_antisymm
        (secondRunStart_le _ h2₁ (zero_lt_secondRunStart _ h2₂)
          (heq.symm ▸ secondRunStart_isRunStartAt _ h2₂))
        (secondRunStart_le _ h2₂ (zero_lt_secondRunStart _ h2₁)
          (heq ▸ secondRunStart_isRunStartAt _ h2₁))
    rw [hr₁, hr₂] at hsec_eq
    dsimp only at hsec_eq
    have hm_eq : m₁ = m₂ := by omega
    subst hm_eq
    have hS_eq : S₁ = S₂ := by
      calc
        S₁ = Finset.univ.image (fun j : Fin (n + 2 - 1 - m₁) ↦
            prefixCombine (by omega : m₁ < n + 2) S₁ h0₁ hS₁ τ₁ ⟨j.val + 1, by omega⟩) :=
          (prefixCombine_image_prefix (by omega : m₁ < n + 2) S₁ h0₁ hS₁ τ₁).symm
        _ = Finset.univ.image (fun j : Fin (n + 2 - 1 - m₁) ↦
            prefixCombine (by omega : m₁ < n + 2) S₂ h0₂ hS₂ τ₂ ⟨j.val + 1, by omega⟩) := by
          rw [heq]
        _ = S₂ := prefixCombine_image_prefix (by omega : m₁ < n + 2) S₂ h0₂ hS₂ τ₂
    subst hS_eq
    have hτ_eq : τ₁ = τ₂ := by
      calc
        τ₁ = (prefixCombine (by omega : m₁ < n + 2) S₁ h0₁ hS₁ τ₁).blockStandardize
            (n + 2 - m₁) m₁ (by omega) :=
          (blockStandardize_prefixCombine (by omega : m₁ < n + 2) S₁ h0₁ hS₁ τ₁).symm
        _ = (prefixCombine (by omega : m₁ < n + 2) S₁ h0₂ hS₂ τ₂).blockStandardize
            (n + 2 - m₁) m₁ (by omega) := by
          rw [heq]
        _ = τ₂ := blockStandardize_prefixCombine (by omega : m₁ < n + 2) S₁ h0₂ hS₂ τ₂
    subst hτ_eq
    rfl
  · intro σ hσ
    rw [Finset.mem_filter, mem_flattenedPermsRuns_iff] at hσ
    obtain ⟨⟨hσf, hσr⟩, hσ1⟩ := hσ
    have h2 : 2 ≤ runCount σ := by omega
    let r := secondRunStart σ h2
    have hr2 : 2 ≤ r.val := two_le_secondRunStart hσf h2
    have hr_lt : r.val < n + 2 := r.isLt
    let m := n + 2 - r.val
    have hm_val : m = n + 2 - r.val := rfl
    have hm : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let S := Finset.univ.image
      (fun j : Fin (n + 2 - 1 - m) ↦
        σ ⟨j.val + 1, by have := j.isLt; omega⟩)
    have h0_eq : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := apply_zero_of_isFlattened hσf
    have hSU : S ⊆ U := by
      intro x hx
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨j, rfl⟩
      have hj_lt : j.val < n + 2 - 1 - m := j.isLt
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt2
      have hne0 : (σ ⟨j.val + 1, by omega⟩).val ≠ 0 := fun hv ↦ by
        have hinj := congrArg Fin.val (σ.injective ((Fin.ext hv).trans h0_eq.symm))
        dsimp only at hinj; omega
      have hval1 : (σ ⟨j.val + 1, by omega⟩).val = 1 := by omega
      have hv1 : σ ⟨j.val + 1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hval1
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · exact hσ1 ((congrArg σ (Fin.ext (by dsimp only; omega))).trans hv1)
      · have hmono : σ ⟨1, by omega⟩ < σ ⟨j.val + 1, by omega⟩ :=
          apply_lt_of_forall_not_isRunStartAt σ
            (Fin.lt_def.mpr (show 1 < j.val + 1 by omega))
            fun q hq1 hqj hqrun ↦ by
              have hq_pos : 0 < q.val := by have := Fin.lt_def.mp hq1; dsimp at this; omega
              have hqr : q.val < r.val := by
                have := Fin.le_def.mp hqj; dsimp at this; omega
              exact absurd (Fin.le_def.mp (secondRunStart_le σ h2 hq_pos hqrun)) (by omega)
        rw [hv1] at hmono
        have hlt1 : (σ ⟨1, by omega⟩).val < 1 := Fin.lt_def.mp hmono
        have hv0' : (σ ⟨1, by omega⟩).val ≠ 0 := fun hv ↦ by
          have hinj := congrArg Fin.val (σ.injective ((Fin.ext hv).trans h0_eq.symm))
          dsimp only at hinj; omega
        omega
    have hScard : S.card = n + 1 - m := by
      rw [Finset.card_image_of_injective _ fun a b h ↦ by
        have hv := congrArg Fin.val (σ.injective h); dsimp at hv; exact Fin.ext (by omega),
        Finset.card_fin]
      omega
    have hSp : S ∈ U.powersetCard (n + 1 - m) := Finset.mem_powersetCard.mpr ⟨hSU, hScard⟩
    let τ : Perm (Fin m) := σ.blockStandardize (n + 2 - m) m (by omega)
    have hτf : IsFlattened τ :=
      isFlattened_blockStandardize_of_isRunStartAt hσf (by omega) (by omega) <| by
        convert secondRunStart_isRunStartAt σ h2 using 1
        exact Fin.ext (by dsimp; omega)
    have h0_not : (⟨0, Nat.zero_lt_of_lt (by omega : m < n + 2)⟩ : Fin (n + 2)) ∉ S :=
      fun hmem ↦ by have hU := hSU hmem; simp [U] at hU
    have hS_len : S.card = n + 2 - 1 - m := by rw [hScard]; omega
    have hcomb : prefixCombine (by omega : m < n + 2) S h0_not hS_len τ = σ :=
      prefixCombine_secondRunStart_recover hσf h2
    have hne : S ≠ initRunSubset (n + 2) (n + 2 - 1 - m) := fun heq ↦ by
      have h1mem : (⟨1, by omega⟩ : Fin (n + 2)) ∈ initRunSubset (n + 2) (n + 2 - 1 - m) :=
        (mem_initRunSubset_iff _).mpr ⟨by simp, by change 1 ≤ n + 2 - 1 - m; omega⟩
      rw [← heq] at h1mem
      have h1U := hSU h1mem
      simp [U] at h1U
    have hrc := runCount_prefixCombine_of_ne (by omega : m < n + 2)
      (Finset.mem_Icc.mp hm).1 S h0_not hS_len hτf hne
    rw [hcomb, hσr] at hrc
    have hτ_mem : τ ∈ flattenedPermsRuns m (k - 1) :=
      (mem_flattenedPermsRuns_iff τ).mpr ⟨hτf, by omega⟩
    exact ⟨⟨m, S, τ⟩, Finset.mem_sigma.mpr ⟨hm, Finset.mem_product.mpr ⟨hSp, hτ_mem⟩⟩, hcomb⟩

/-- **Theorem  (`\eqref{oli}`)**: for all `n : ℕ` and `1 ≤ k`,
`f_{n+2, k} = f_{n+1, k} + ∑ i ∈ Icc 1 n, n.choose i * f_{n+1-i, k-1}`
(generalizing the source's `1 ≤ k ≤ n` hypothesis). -/
theorem flattenedCount_succ_succ (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    flattenedCount (n + 2) k =
      flattenedCount (n + 1) k +
        ∑ i ∈ Finset.Icc 1 n, n.choose i * flattenedCount (n + 1 - i) (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [flattenedCount_one_right (by omega), flattenedCount_one_right (by omega),
      Finset.sum_eq_zero (fun i hi ↦ by
        have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
        rw [Nat.sub_self, flattenedCount_zero_right (by omega), mul_zero]),
      add_zero]
  · have hpart : flattenedCount (n + 2) k =
        ((flattenedPermsRuns (n + 2) k).filter (fun σ ↦ σ ⟨1, by omega⟩ = ⟨1, by omega⟩)).card +
          ((flattenedPermsRuns (n + 2) k).filter
            (fun σ ↦ σ ⟨1, by omega⟩ ≠ ⟨1, by omega⟩)).card := by
      rw [flattenedCount_def, ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
        Finset.filter_union_filter_not_eq]
    rw [hpart, card_same_first_run_eq, card_diff_first_run_eq n hk2]

end Papers.arxiv_2007_03821
