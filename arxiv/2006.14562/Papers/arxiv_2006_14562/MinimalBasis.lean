module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "A new class of
   minimal asymptotic bases", arXiv:2006.14562 (v1), https://arxiv.org/abs/2006.14562v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_14562.GAdicBasis

import Papers.arxiv_2006_14562.AsymptoticBasis
import Papers.arxiv_2006_14562.PrefixInequality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A New Class of Minimal Asymptotic Bases

This module formalizes Theorem 3 and Corollary 1 from Section 2 of Melvyn B. Nathanson,
*A new class of minimal asymptotic bases* (`arXiv:2006.14562v1`).

## Main declarations

- `isMinimalAsymptoticAddBasisOfOrder_gAdicPartitionBasis`,
  `isMinimalAsymptoticAddBasisOfOrder_gAdicPartitionBasis_nat`: proving that
  `gAdicPartitionBasis g W` is a minimal asymptotic additive basis of order `h ≥ 2` whenever
  every part `W i` contains infinitely many integer intervals `[m - t + 1, m]` of length
  `t ≥ 1 + Real.log h / Real.log 2`.
- `isMinimalAsymptoticAddBasisOfOrder_two_of_consecutive`: `h = 2` specialization proving that
  `gAdicSet g W₀ ∪ gAdicSet g W₁` is a minimal asymptotic additive basis of order `2` whenever
  both parts of a `2`-partition of `ℕ` contain infinitely many pairs of consecutive integers.

## Source correspondence

- `main.tex` (`arXiv:2006.14562v1`, Section 2):
  - Theorem :
    `isMinimalAsymptoticAddBasisOfOrder_gAdicPartitionBasis`,
    `isMinimalAsymptoticAddBasisOfOrder_gAdicPartitionBasis_nat`.
  - Corollary (lines 679–692): `isMinimalAsymptoticAddBasisOfOrder_two_of_consecutive`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2006_14562

open PaperLib
open scoped Pointwise

/-! ### Minimal $\mathcal{G}$-adic Asymptotic Bases of Order `h` -/

section MinimalBasisTheorem

private lemma two_pow_pred_ge_of_log_le {h t : ℕ} (hh : 2 ≤ h) (ht2 : 2 ≤ t)
    (ht : 1 + Real.log (h : ℝ) / Real.log 2 ≤ (t : ℝ)) : h ≤ 2 ^ (t - 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have ht_sub : Real.log (h : ℝ) / Real.log 2 ≤ ((t - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    linarith
  have hmul : Real.log (h : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp ht_sub
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (t - 1) := by positivity
  have hlog_pow : Real.log (h : ℝ) ≤ Real.log ((2 : ℝ) ^ (t - 1)) := by
    rwa [Real.log_pow]
  have hreal : (h : ℝ) ≤ (2 : ℝ) ^ (t - 1) := (Real.log_le_log_iff hh_pos hpow_pos).mp hlog_pow
  exact_mod_cast hreal

private lemma witness_parts_disjoint {h M₀ : ℕ} {W : Fin h → Set ℕ} {S : Fin h → Finset ℕ}
    (hS : ∀ i j, j ∈ S i ↔ j < M₀ ∧ j ∈ W i) (hW : IsPartition h W)
    {i₀ : Fin h} {F₀ : Finset ℕ} (hF₀W : (F₀ : Set ℕ) ⊆ W i₀) {M : Fin h → ℕ}
    (hM_mem_W : ∀ i, M i ∈ W i) :
    ∀ i ∈ Finset.univ.erase i₀, Disjoint F₀ (insert (M i) (S i)) := by
  intro i hi
  have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
  rw [Finset.disjoint_left]
  intro j hjF hjI
  have hj0 : j ∈ W i₀ := hF₀W hjF
  have hji : j ∈ W i := by
    rw [Finset.mem_insert] at hjI
    rcases hjI with rfl | hjS
    · exact hM_mem_W i
    · exact ((hS i j).mp hjS).2
  exact Set.disjoint_left.mp (hW.disjoint hne.symm) hj0 hji

private lemma witness_biUnion_pairwiseDisjoint {h : ℕ} {W : Fin h → Set ℕ} {S : Fin h → Finset ℕ}
    (hS_sub : ∀ i j, j ∈ S i → j ∈ W i) (hW : IsPartition h W)
    (i₀ : Fin h) {M : Fin h → ℕ} (hM_mem_W : ∀ i, M i ∈ W i) :
    ((Finset.univ.erase i₀ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint
      (fun i ↦ insert (M i) (S i)) := by
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro r hri hrj
  have hrWi : r ∈ W i := by
    rw [Finset.mem_insert] at hri
    rcases hri with rfl | hrS
    · exact hM_mem_W i
    · exact hS_sub i r hrS
  have hrWj : r ∈ W j := by
    rw [Finset.mem_insert] at hrj
    rcases hrj with rfl | hrS
    · exact hM_mem_W j
    · exact hS_sub j r hrS
  exact Set.disjoint_left.mp (hW.disjoint hij) hrWi hrWj

private lemma witness_aSeq_mem_and_rep {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {h t : ℕ}
    {W : Fin h → Set ℕ} (hW : IsPartition h W) {i₀ : Fin h} {a : ℕ}
    (ha : a ∈ gAdicPartitionBasis g W) {F₀ : Finset ℕ} (hF₀_ne : F₀.Nonempty)
    (hF₀W : (F₀ : Set ℕ) ⊆ W i₀) {x₀ : ℕ → ℕ}
    (hx₀ : ∀ j ∈ F₀, 1 ≤ x₀ j ∧ x₀ j ≤ Nat.GAdic.quotBase g j - 1)
    (ha_eq : ∑ j ∈ F₀, x₀ j * g j = a) {M : Fin h → ℕ}
    (hM_gt : ∀ i, F₀.max' hF₀_ne + t < M i) (hM_mem_W : ∀ i, M i ∈ W i)
    {S : Fin h → Finset ℕ} (hS : ∀ i j, j ∈ S i ↔ j < F₀.max' hF₀_ne ∧ j ∈ W i)
    {aSeq : Fin h → ℕ}
    (haSeq : ∀ i, aSeq i =
      if i = i₀ then a else (∑ j ∈ S i, (Nat.GAdic.quotBase g j - 1) * g j) + g (M i))
    {zn : ℕ → ℕ} (hzn_F₀ : ∀ j ∈ F₀, zn j = x₀ j)
    (hzn_S : ∀ i ∈ Finset.univ.erase i₀, ∀ j ∈ S i, zn j = Nat.GAdic.quotBase g j - 1)
    (hzn_M : ∀ i ∈ Finset.univ.erase i₀, zn (M i) = 1) :
    (∀ i : Fin h, aSeq i ∈ gAdicPartitionBasis g W) ∧
      IsGAdicFinsetRep g (∑ i : Fin h, aSeq i)
        (F₀ ∪ (Finset.univ.erase i₀).biUnion (fun i ↦ insert (M i) (S i))) zn := by
  classical
  let M₀ : ℕ := F₀.max' hF₀_ne
  let cMax : ℕ → ℕ := fun j ↦ Nat.GAdic.quotBase g j - 1
  let Fn : Finset ℕ := F₀ ∪ (Finset.univ.erase i₀).biUnion (fun i ↦ insert (M i) (S i))
  have hM₀_mem : M₀ ∈ F₀ := Finset.max'_mem F₀ hF₀_ne
  have haSeq_mem : ∀ i : Fin h, aSeq i ∈ gAdicPartitionBasis g W := by
    intro i
    rw [haSeq i]
    split_ifs with hi
    · exact ha
    · refine mem_gAdicPartitionBasis_iff.mpr ⟨i, ?_⟩
      let Fi : Finset ℕ := insert (M i) (S i)
      let xi : ℕ → ℕ := fun j ↦ if j = M i then 1 else cMax j
      have hMi_not : M i ∉ S i := by
        intro hmem
        have hlt := ((hS i (M i)).mp hmem).1
        have hgt := hM_gt i
        omega
      have hsum_i : ∑ j ∈ Fi, xi j * g j = (∑ j ∈ S i, cMax j * g j) + g (M i) := by
        rw [Finset.sum_insert hMi_not]
        have h1 : xi (M i) * g (M i) = g (M i) := by simp [xi]
        have hrest : ∑ j ∈ S i, xi j * g j = ∑ j ∈ S i, cMax j * g j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ M i := fun hjeq ↦ hMi_not (hjeq ▸ hj)
          simp [xi, hne]
        rw [h1, hrest, add_comm]
      refine mem_gAdicSet_iff.mpr ⟨Fi, Finset.insert_nonempty _ _, fun j hj ↦ ?_, xi, ?_, hsum_i⟩
      · rw [Finset.mem_coe, Finset.mem_insert] at hj
        rcases hj with rfl | hjS
        · exact hM_mem_W i
        · exact ((hS i j).mp hjS).2
      · intro j hj
        rw [Finset.mem_insert] at hj
        have hq : 2 ≤ Nat.GAdic.quotBase g j := hg.two_le_quotBase j
        dsimp [xi]
        split_ifs
        · exact ⟨le_rfl, by omega⟩
        · exact ⟨by dsimp [cMax]; omega, le_rfl⟩
  have hS_sub : ∀ i j, j ∈ S i → j ∈ W i := fun i j hj ↦ ((hS i j).mp hj).2
  have hFn_parts_disj := witness_parts_disjoint hS hW hF₀W hM_mem_W
  have hbi_disj := witness_biUnion_pairwiseDisjoint hS_sub hW i₀ hM_mem_W
  have hFn_ne : Fn.Nonempty := ⟨M₀, Finset.mem_union_left _ hM₀_mem⟩
  have hzn_bd : ∀ j ∈ Fn, 1 ≤ zn j ∧ zn j ≤ Nat.GAdic.quotBase g j - 1 := by
    intro j hj
    have hq : 2 ≤ Nat.GAdic.quotBase g j := hg.two_le_quotBase j
    rw [Finset.mem_union, Finset.mem_biUnion] at hj
    rcases hj with hjF₀ | ⟨i, hi, hjI⟩
    · rw [hzn_F₀ j hjF₀]
      exact hx₀ j hjF₀
    · rw [Finset.mem_insert] at hjI
      rcases hjI with rfl | hjS
      · rw [hzn_M i hi]
        exact ⟨le_rfl, by omega⟩
      · rw [hzn_S i hi j hjS]
        exact ⟨by omega, le_rfl⟩
  have hFn_sum : ∑ j ∈ Fn, zn j * g j = ∑ i : Fin h, aSeq i := by
    have hdisj_top : Disjoint F₀ ((Finset.univ.erase i₀).biUnion fun i ↦ insert (M i) (S i)) := by
      rw [Finset.disjoint_left]
      intro j hjF hjb
      obtain ⟨i, hi, hjI⟩ := Finset.mem_biUnion.mp hjb
      exact Finset.disjoint_left.mp (hFn_parts_disj i hi) hjF hjI
    rw [Finset.sum_union hdisj_top, Finset.sum_biUnion hbi_disj]
    have hpart0 : ∑ j ∈ F₀, zn j * g j = aSeq i₀ := by
      calc
        ∑ j ∈ F₀, zn j * g j = ∑ j ∈ F₀, x₀ j * g j :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hzn_F₀ j hj]
        _ = a := ha_eq
        _ = aSeq i₀ := by simp [haSeq i₀]
    have hparti : ∀ i ∈ Finset.univ.erase i₀,
        ∑ j ∈ insert (M i) (S i), zn j * g j = aSeq i := by
      intro i hi
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hMi_not : M i ∉ S i := by
        intro hmem
        have hlt := ((hS i (M i)).mp hmem).1
        have hgt := hM_gt i
        omega
      rw [Finset.sum_insert hMi_not]
      have htermM : zn (M i) * g (M i) = g (M i) := by rw [hzn_M i hi, one_mul]
      have hsumS : ∑ j ∈ S i, zn j * g j = ∑ j ∈ S i, cMax j * g j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hzn_S i hi j hj]
      rw [htermM, hsumS, haSeq i]
      simp only [hne, ↓reduceIte]
      rw [add_comm]
    rw [hpart0, Finset.sum_congr rfl hparti]
    exact Finset.add_sum_erase Finset.univ aSeq (Finset.mem_univ i₀)
  exact ⟨haSeq_mem, hFn_ne, hzn_bd, hFn_sum⟩

private lemma witness_k_surj_ne {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {h t : ℕ}
    (ht2 : 2 ≤ t) (ht_pow : h ≤ 2 ^ (t - 1)) {W : Fin h → Set ℕ} (hW : IsPartition h W)
    {M₀ n : ℕ} {i₀ : Fin h} {M : Fin h → ℕ} (hM_gt : ∀ i, M₀ + t < M i)
    (hM_Icc : ∀ i, Set.Icc (M i + 1 - t) (M i) ⊆ W i) {Fn : Finset ℕ} {zn : ℕ → ℕ}
    (hFn_rep : IsGAdicFinsetRep g n Fn zn) (hMs_mem : ∀ s ≠ i₀, M s ∈ Fn)
    {k : Fin h → Fin h} {E : Fin h → Finset ℕ} {y : Fin h → ℕ → ℕ}
    (hEW : ∀ m, (E m : Set ℕ) ⊆ W (k m))
    (hy : ∀ m j, j ∈ E m → 1 ≤ y m j ∧ y m j ≤ Nat.GAdic.quotBase g j - 1)
    (hb_sum : ∑ m : Fin h, ∑ j ∈ E m, y m j * g j = n) :
    ∀ s : Fin h, s ≠ i₀ → ∃ m : Fin h, k m = s := by
  classical
  intro s hs_ne
  by_contra hnone
  push Not at hnone
  let E' : Fin h → Finset ℕ := fun m ↦ (E m).filter (fun j ↦ j ≤ M s - t)
  let E'' : Fin h → Finset ℕ := fun m ↦ (E m).filter (fun j ↦ M s + 1 ≤ j)
  let b' : Fin h → ℕ := fun m ↦ ∑ j ∈ E' m, y m j * g j
  let b'' : Fin h → ℕ := fun m ↦ ∑ j ∈ E'' m, y m j * g j
  have hMs_ge_t : t ≤ M s := le_trans (Nat.le_add_left t M₀) (hM_gt s).le
  have hb_split : ∀ m, ∑ j ∈ E m, y m j * g j = b' m + b'' m := by
    intro m
    have hdisj : Disjoint (E' m) (E'' m) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      omega
    have hunion : E' m ∪ E'' m = E m := by
      ext j
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hj
        by_cases hj_lo : j ≤ M s - t
        · exact Or.inl ⟨hj, hj_lo⟩
        · refine Or.inr ⟨hj, ?_⟩
          by_contra hj_hi
          have hj_Icc : j ∈ Set.Icc (M s + 1 - t) (M s) := by
            rw [Set.mem_Icc]
            omega
          exact Set.disjoint_left.mp (hW.disjoint (hnone m)) (hEW m hj) (hM_Icc s hj_Icc)
    rw [← hunion, Finset.sum_union hdisj]
  have hb'_lt : ∀ m : Fin h, b' m < g (M s - t + 1) := by
    intro m
    refine sum_finset_lt_of_le hg (fun j hj ↦ (Finset.mem_filter.mp hj).2) fun j hj ↦ ?_
    have hq : 2 ≤ Nat.GAdic.quotBase g j := hg.two_le_quotBase j
    have hle := (hy m j (Finset.mem_filter.mp hj).1).2
    omega
  let n' : ℕ := ∑ m : Fin h, b' m
  let n'' : ℕ := ∑ m : Fin h, b'' m
  have hn'_lt_g : n' < g (M s) := by
    have hn'_lt_mul : n' < h * g (M s - t + 1) := by
      calc
        n' < ∑ _m : Fin h, g (M s - t + 1) :=
          Finset.sum_lt_sum_of_nonempty ⟨i₀, Finset.mem_univ i₀⟩ fun m _ ↦ hb'_lt m
        _ = h * g (M s - t + 1) := by simp
    have hshift : (M s - t + 1) + (t - 1) = M s := by omega
    have hstep := gAdic_mul_two_pow_le_add hg (M s - t + 1) (t - 1)
    rw [hshift] at hstep
    calc
      n' < h * g (M s - t + 1) := hn'_lt_mul
      _ ≤ 2 ^ (t - 1) * g (M s - t + 1) := Nat.mul_le_mul_right _ ht_pow
      _ ≤ g (M s) := hstep
  have hdvd_n'' : g (M s + 1) ∣ n'' := by
    refine Finset.dvd_sum fun m _ ↦ Finset.dvd_sum fun j hj ↦ ?_
    have hj_ge : M s + 1 ≤ j := (Finset.mem_filter.mp hj).2
    exact dvd_mul_of_dvd_right (hg.dvd_of_le hj_ge) (y m j)
  obtain ⟨q, hq⟩ := hdvd_n''
  have hn_decomp : n = n' + q * g (M s + 1) := by
    calc
      n = ∑ m : Fin h, ∑ j ∈ E m, y m j * g j := hb_sum.symm
      _ = ∑ m : Fin h, (b' m + b'' m) := Finset.sum_congr rfl fun m _ ↦ hb_split m
      _ = n' + n'' := Finset.sum_add_distrib
      _ = n' + q * g (M s + 1) := by rw [hq, mul_comm]
  have hdig_zero : Nat.GAdic.digit g n (M s) = 0 := by
    rw [hn_decomp, hg.digit_add_mul (Nat.lt_succ_self (M s))]
    exact hg.digit_eq_zero_of_lt hn'_lt_g
  have hdig_ne : Nat.GAdic.digit g n (M s) ≠ 0 :=
    (gAdicFinsetRep_mem_iff_digit_ne_zero hg hFn_rep (M s)).mp (hMs_mem s hs_ne)
  exact hdig_ne hdig_zero

private lemma witness_k_hits_i0 {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {h t : ℕ}
    {W : Fin h → Set ℕ} (hW : IsPartition h W) {i₀ : Fin h} {a : ℕ} {F₀ : Finset ℕ}
    (hF₀_ne : F₀.Nonempty) (hF₀W : (F₀ : Set ℕ) ⊆ W i₀) {x₀ : ℕ → ℕ}
    (ha_eq : ∑ j ∈ F₀, x₀ j * g j = a) (ha_lo : g (F₀.max' hF₀_ne) ≤ a) {M : Fin h → ℕ}
    (hM_gt : ∀ i, F₀.max' hF₀_ne + t < M i) (hM_mem_W : ∀ i, M i ∈ W i)
    {S : Fin h → Finset ℕ} (hS : ∀ i j, j ∈ S i ↔ j < F₀.max' hF₀_ne ∧ j ∈ W i)
    {zn : ℕ → ℕ}
    (hzn_bd : ∀ j ∈ F₀ ∪ (Finset.univ.erase i₀).biUnion (fun i ↦ insert (M i) (S i)),
      1 ≤ zn j ∧ zn j ≤ Nat.GAdic.quotBase g j - 1)
    (hzn_F₀ : ∀ j ∈ F₀, zn j = x₀ j)
    (hzn_lower : ∀ i ∈ Finset.univ.erase i₀, ∀ j ∈ S i,
      zn j = Nat.GAdic.quotBase g j - 1)
    {k : Fin h → Fin h} {E : Fin h → Finset ℕ} {y : Fin h → ℕ → ℕ}
    (hEW : ∀ m, (E m : Set ℕ) ⊆ W (k m))
    (hy : ∀ m j, j ∈ E m → 1 ≤ y m j ∧ y m j ≤ Nat.GAdic.quotBase g j - 1)
    (hSigma_eq : ∑ j ∈ F₀ ∪ (Finset.univ.erase i₀).biUnion (fun i ↦ insert (M i) (S i)),
        zn j * g j = ∑ m : Fin h, ∑ j ∈ E m, y m j * g j)
    (hStepA : ∀ s : Fin h, s ≠ i₀ → ∃ m : Fin h, k m = s) :
    ∃ m : Fin h, k m = i₀ := by
  classical
  have hh_pos : 0 < h := i₀.pos
  let M₀ : ℕ := F₀.max' hF₀_ne
  let cMax : ℕ → ℕ := fun j ↦ Nat.GAdic.quotBase g j - 1
  let Fn : Finset ℕ := F₀ ∪ (Finset.univ.erase i₀).biUnion (fun i ↦ insert (M i) (S i))
  by_contra hk_not0
  push Not at hk_not0
  let σ : Fin h → Fin h := fun s ↦ if hs : s = i₀ then i₀ else (hStepA s hs).choose
  have hσ_spec : ∀ s ∈ Finset.univ.erase i₀, k (σ s) = s := fun s hs ↦ by
    have hne : s ≠ i₀ := (Finset.mem_erase.mp hs).1
    simp only [σ, hne, ↓reduceDIte]
    exact (hStepA s hne).choose_spec
  have hσ_inj : ((Finset.univ.erase i₀ : Finset (Fin h)) : Set (Fin h)).InjOn σ := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [← hσ_spec s₁ hs₁, ← hσ_spec s₂ hs₂, heq]
  let Iimg : Finset (Fin h) := (Finset.univ.erase i₀).image σ
  have hIimg_card : Iimg.card = h - 1 := by
    rw [Finset.card_image_of_injOn hσ_inj, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  have hm0_ex : ∃ m₀ : Fin h, m₀ ∉ Iimg := by
    by_contra hsub
    push Not at hsub
    have hcard_le : (Finset.univ : Finset (Fin h)).card ≤ Iimg.card :=
      Finset.card_le_card fun m _ ↦ hsub m
    rw [Finset.card_univ, Fintype.card_fin] at hcard_le
    omega
  obtain ⟨m₀, hm₀⟩ := hm0_ex
  have hM₀_mem : M₀ ∈ F₀ := Finset.max'_mem F₀ hF₀_ne
  have hM₀_Fn : M₀ ∈ Fn := Finset.mem_union_left _ hM₀_mem
  have hineq :
      ∑ j ∈ Fn.filter (· ≤ M₀), zn j * g j ≤
        ∑ m : Fin h, ∑ j ∈ (E m).filter (· ≤ M₀), y m j * g j :=
    sum_filter_finset_le_sum_sigma_of_eq hg hzn_bd hSigma_eq hM₀_Fn
  have hS_sub : ∀ i j, j ∈ S i → j ∈ W i := fun i j hj ↦ ((hS i j).mp hj).2
  have hFn_parts_disj := witness_parts_disjoint hS hW hF₀W hM_mem_W
  have hbi_disj := witness_biUnion_pairwiseDisjoint hS_sub hW i₀ hM_mem_W
  have hlhs_eq :
      ∑ j ∈ Fn.filter (· ≤ M₀), zn j * g j =
        a + ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ S i, cMax j * g j := by
    have hFn_sub : Fn.filter (· ≤ M₀) = F₀ ∪ (Finset.univ.erase i₀).biUnion S := by
      ext j
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_biUnion]
      constructor
      · rintro ⟨hjF₀ | ⟨i, hi, hjI⟩, hjle⟩
        · exact Or.inl hjF₀
        · rw [Finset.mem_insert] at hjI
          rcases hjI with rfl | hjS
          · have hgt := hM_gt i
            omega
          · exact Or.inr ⟨i, hi, hjS⟩
      · rintro (hjF₀ | ⟨i, hi, hjS⟩)
        · exact ⟨Or.inl hjF₀, Finset.le_max' F₀ j hjF₀⟩
        · refine ⟨Or.inr ⟨i, hi, Finset.mem_insert_of_mem hjS⟩, ?_⟩
          have hjlt : j < M₀ := ((hS i j).mp hjS).1
          omega
    have hdisj_S : Disjoint F₀ ((Finset.univ.erase i₀).biUnion S) := by
      rw [Finset.disjoint_left]
      intro j hjF hjb
      obtain ⟨i, hi, hjS⟩ := Finset.mem_biUnion.mp hjb
      exact Finset.disjoint_left.mp
        ((hFn_parts_disj i hi).mono_right (Finset.subset_insert _ _)) hjF hjS
    have hbi_S_disj : ((Finset.univ.erase i₀ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint
        S := fun i hi j hj hij ↦
      (hbi_disj hi hj hij).mono (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    rw [hFn_sub, Finset.sum_union hdisj_S, Finset.sum_biUnion hbi_S_disj]
    have hpart0 : ∑ j ∈ F₀, zn j * g j = a :=
      (Finset.sum_congr rfl fun j hj ↦ by rw [hzn_F₀ j hj]).trans ha_eq
    have hparti : ∀ i ∈ Finset.univ.erase i₀,
        ∑ j ∈ S i, zn j * g j = ∑ j ∈ S i, cMax j * g j := fun i hi ↦
      Finset.sum_congr rfl fun j hj ↦ by rw [hzn_lower i hi j hj]
    rw [hpart0, Finset.sum_congr rfl hparti]
  have hM₀_W : M₀ ∈ W i₀ := hF₀W hM₀_mem
  have hM₀_not_E : ∀ m, M₀ ∉ E m := fun m hmem ↦
    Set.disjoint_left.mp (hW.disjoint (hk_not0 m)) (hEW m hmem) hM₀_W
  have hEm_lt : ∀ m, (E m).filter (· ≤ M₀) = (E m).filter (· < M₀) := fun m ↦ by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj, hjle⟩
      rcases lt_or_eq_of_le hjle with hjlt | rfl
      · exact ⟨hj, hjlt⟩
      · exact absurd hj (hM₀_not_E m)
    · rintro ⟨hj, hjlt⟩
      exact ⟨hj, hjlt.le⟩
  have hm0_lt : ∑ j ∈ (E m₀).filter (· ≤ M₀), y m₀ j * g j < a := by
    rw [hEm_lt m₀]
    have hlt_g : ∑ j ∈ (E m₀).filter (· < M₀), y m₀ j * g j < g M₀ := by
      refine sum_finset_lt_of_lt hg (fun j hj ↦ (Finset.mem_filter.mp hj).2) fun j hj ↦ ?_
      have hq : 2 ≤ Nat.GAdic.quotBase g j := hg.two_le_quotBase j
      have hle := (hy m₀ j (Finset.mem_filter.mp hj).1).2
      omega
    exact hlt_g.trans_le ha_lo
  have hrest_le : ∀ i ∈ Finset.univ.erase i₀,
      ∑ j ∈ (E (σ i)).filter (· ≤ M₀), y (σ i) j * g j ≤ ∑ j ∈ S i, cMax j * g j := by
    intro i hi
    rw [hEm_lt (σ i)]
    have hsub : (E (σ i)).filter (· < M₀) ⊆ S i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      refine (hS i j).mpr ⟨hj.2, ?_⟩
      rw [← hσ_spec i hi]
      exact hEW (σ i) hj.1
    have hle_sum :
        ∑ j ∈ (E (σ i)).filter (· < M₀), y (σ i) j * g j ≤
          ∑ j ∈ (E (σ i)).filter (· < M₀), cMax j * g j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact Nat.mul_le_mul_right (g j) (hy (σ i) j (Finset.mem_filter.mp hj).1).2
    exact hle_sum.trans (Finset.sum_le_sum_of_subset hsub)
  have hrhs_split :
      ∑ m : Fin h, ∑ j ∈ (E m).filter (· ≤ M₀), y m j * g j =
        (∑ j ∈ (E m₀).filter (· ≤ M₀), y m₀ j * g j) +
          ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ (E (σ i)).filter (· ≤ M₀), y (σ i) j * g j := by
    have hinsert : insert m₀ Iimg = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hm₀, hIimg_card, Fintype.card_fin]
      omega
    nth_rw 1 [← hinsert]
    rw [Finset.sum_insert hm₀, Finset.sum_image hσ_inj]
  have hrhs_lt :
      ∑ m : Fin h, ∑ j ∈ (E m).filter (· ≤ M₀), y m j * g j <
        a + ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ S i, cMax j * g j := by
    rw [hrhs_split]
    exact Nat.add_lt_add_of_lt_of_le hm0_lt (Finset.sum_le_sum hrest_le)
  omega

private lemma witness_eval_i0_eq {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {h n a : ℕ}
    {W : Fin h → Set ℕ} (hW : IsPartition h W) {i₀ : Fin h} {F₀ : Finset ℕ}
    (hF₀W : (F₀ : Set ℕ) ⊆ W i₀) {x₀ : ℕ → ℕ} (ha_eq : ∑ j ∈ F₀, x₀ j * g j = a)
    {M : Fin h → ℕ} (hM_mem_W : ∀ i, M i ∈ W i) {S : Fin h → Finset ℕ}
    (hS_sub : ∀ i j, j ∈ S i → j ∈ W i) {zn : ℕ → ℕ} (hzn_F₀ : ∀ j ∈ F₀, zn j = x₀ j)
    (hFn_rep : IsGAdicFinsetRep g n
      (F₀ ∪ (Finset.univ.erase i₀).biUnion (fun i ↦ insert (M i) (S i))) zn)
    {k : Fin h → Fin h} (hk_bij : Function.Bijective k) {m_i0 : Fin h} (hm_i0 : k m_i0 = i₀)
    {E : Fin h → Finset ℕ} (hE_ne : ∀ m, (E m).Nonempty)
    (hEW : ∀ m, (E m : Set ℕ) ⊆ W (k m)) {y : Fin h → ℕ → ℕ}
    (hy : ∀ m j, j ∈ E m → 1 ≤ y m j ∧ y m j ≤ Nat.GAdic.quotBase g j - 1)
    (hSigma_sum : ∑ m : Fin h, ∑ j ∈ E m, y m j * g j = n) :
    ∑ j ∈ E m_i0, y m_i0 j * g j = a := by
  classical
  let Fn : Finset ℕ := F₀ ∪ (Finset.univ.erase i₀).biUnion (fun i ↦ insert (M i) (S i))
  have hE_disj : ((Finset.univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint E := by
    intro m₁ _ m₂ _ hmne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hkne : k m₁ ≠ k m₂ := fun heq ↦ hmne (hk_bij.injective heq)
    exact Set.disjoint_left.mp (hW.disjoint hkne) (hEW m₁ hj1) (hEW m₂ hj2)
  let Eall : Finset ℕ := Finset.univ.biUnion E
  have hj_uniq : ∀ j ∈ Eall, ∃ m : Fin h, j ∈ E m := fun j hj ↦ by
    obtain ⟨m, _, hjm⟩ := Finset.mem_biUnion.mp hj
    exact ⟨m, hjm⟩
  let yall : ℕ → ℕ := fun j ↦ if hj : j ∈ Eall then y (hj_uniq j hj).choose j else 0
  have hEall_rep : IsGAdicFinsetRep g n Eall yall := by
    refine ⟨⟨_, Finset.mem_biUnion.mpr ⟨m_i0, Finset.mem_univ _, (hE_ne m_i0).choose_spec⟩⟩,
      fun j hj ↦ ?_, ?_⟩
    · simp only [yall, hj, ↓reduceDIte]
      exact hy _ j (hj_uniq j hj).choose_spec
    · rw [Finset.sum_biUnion
        (fun m₁ _ m₂ _ hne ↦ hE_disj (Finset.mem_univ m₁) (Finset.mem_univ m₂) hne)]
      calc
        ∑ m : Fin h, ∑ j ∈ E m, yall j * g j
            = ∑ m : Fin h, ∑ j ∈ E m, y m j * g j := by
              refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
              have hjall : j ∈ Eall := Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hj⟩
              have hm_eq : (hj_uniq j hjall).choose = m := by
                by_contra hne
                exact Finset.disjoint_left.mp
                  (hE_disj (Finset.mem_univ _) (Finset.mem_univ m) hne)
                  (hj_uniq j hjall).choose_spec hj
              simp [yall, hjall, hm_eq]
        _ = n := hSigma_sum
  obtain ⟨hEeq, hy_eq⟩ := gAdicFinsetRep_unique hg hFn_rep hEall_rep
  have hFn_eq : Fn = Eall := hEeq
  have hE_i0_eq : E m_i0 = F₀ := by
    ext j
    constructor
    · intro hj
      have hjEall : j ∈ Eall := Finset.mem_biUnion.mpr ⟨m_i0, Finset.mem_univ m_i0, hj⟩
      have hjFn : j ∈ Fn := hFn_eq ▸ hjEall
      rw [Finset.mem_union, Finset.mem_biUnion] at hjFn
      rcases hjFn with hjF₀ | ⟨i, hi, hjI⟩
      · exact hjF₀
      · exfalso
        have hj0 : j ∈ W i₀ := hm_i0 ▸ hEW m_i0 hj
        have hji : j ∈ W i := by
          rw [Finset.mem_insert] at hjI
          rcases hjI with rfl | hjS
          · exact hM_mem_W i
          · exact hS_sub i j hjS
        exact Set.disjoint_left.mp (hW.disjoint (Finset.mem_erase.mp hi).1) hji hj0
    · intro hjF₀
      have hjFn : j ∈ Fn := Finset.mem_union_left _ hjF₀
      have hjEall : j ∈ Eall := hFn_eq.symm ▸ hjFn
      obtain ⟨m, _, hjm⟩ := Finset.mem_biUnion.mp hjEall
      have hm_eq : m = m_i0 := by
        apply hk_bij.injective
        by_contra hne
        exact Set.disjoint_left.mp (hW.disjoint (hm_i0.symm ▸ hne)) (hEW m hjm) (hF₀W hjF₀)
      rwa [hm_eq] at hjm
  rw [← ha_eq, hE_i0_eq]
  refine Finset.sum_congr rfl fun j hjF₀ ↦ ?_
  have hjFn : j ∈ Fn := Finset.mem_union_left _ hjF₀
  have hjEall : j ∈ Eall := hFn_eq.symm ▸ hjFn
  have hm_eq : (hj_uniq j hjEall).choose = m_i0 := by
    by_contra hne
    exact Finset.disjoint_left.mp (hE_disj (Finset.mem_univ _) (Finset.mem_univ m_i0) hne)
      (hj_uniq j hjEall).choose_spec (hE_i0_eq ▸ hjF₀)
  have hyall : yall j = y m_i0 j := by simp [yall, hjEall, hm_eq]
  rw [← hyall, ← hy_eq j hjFn, hzn_F₀ j hjF₀]

private lemma exists_witness_essentialSumset {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {h t : ℕ} (hh : 2 ≤ h) (ht2 : 2 ≤ t) (ht_pow : h ≤ 2 ^ (t - 1))
    {W : Fin h → Set ℕ} (hW : IsPartition h W)
    (hM : ∀ i : Fin h, ∃ M : Set ℕ, M.Infinite ∧
      ∀ m ∈ M, 0 < m ∧ t ≤ m + 1 ∧ Set.Icc (m + 1 - t) m ⊆ W i)
    {a : ℕ} (ha : a ∈ gAdicPartitionBasis g W) (N : ℕ) :
    ∃ n ∈ (gAdicPartitionBasis g W).essentialSumset h a, N < n := by
  classical
  let A : Set ℕ := gAdicPartitionBasis g W
  obtain ⟨i₀, ha_i0⟩ := mem_gAdicPartitionBasis_iff.mp ha
  obtain ⟨F₀, hF₀_ne, hF₀W, x₀, hx₀, ha_eq⟩ := mem_gAdicSet_iff.mp ha_i0
  let M₀ : ℕ := F₀.max' hF₀_ne
  have ha_bounds : g M₀ ≤ a ∧ a < g (M₀ + 1) := by
    rw [← ha_eq]
    exact (gAdic_le_and_lt_succ_iff_max'_eq hg hF₀_ne hx₀ M₀).mpr rfl
  let i₁ : Fin h := if hi : i₀.1 = 0 then ⟨1, hh⟩ else ⟨0, by omega⟩
  have hi₁_ne : i₁ ≠ i₀ := by
    dsimp [i₁]
    split_ifs with hi
    · intro heq
      have h1 : (1 : ℕ) = 0 := (congrArg Fin.val heq).trans hi
      omega
    · intro heq
      exact hi (congrArg Fin.val heq).symm
  have hchoose_M : ∀ i : Fin h, ∃ m : ℕ, max (M₀ + t) N < m ∧
      0 < m ∧ t ≤ m + 1 ∧ Set.Icc (m + 1 - t) m ⊆ W i := by
    intro i
    obtain ⟨Mi, hMi_inf, hMi_prop⟩ := hM i
    obtain ⟨m, hm_mem, hm_gt⟩ := hMi_inf.exists_gt (max (M₀ + t) N)
    exact ⟨m, hm_gt, hMi_prop m hm_mem⟩
  let M : Fin h → ℕ := fun i ↦ (hchoose_M i).choose
  have hM_gt : ∀ i, M₀ + t < M i := fun i ↦
    lt_of_le_of_lt (le_max_left _ _) (hchoose_M i).choose_spec.1
  have hM_Icc : ∀ i, Set.Icc (M i + 1 - t) (M i) ⊆ W i :=
    fun i ↦ (hchoose_M i).choose_spec.2.2.2
  have hM_mem_W : ∀ i, M i ∈ W i := fun i ↦ by
    apply hM_Icc i
    rw [Set.mem_Icc]
    have hgt : M₀ + t < M i := hM_gt i
    exact ⟨by omega, le_rfl⟩
  let S : Fin h → Finset ℕ := fun i ↦ (Finset.range M₀).filter (· ∈ W i)
  have hS : ∀ i j, j ∈ S i ↔ j < M₀ ∧ j ∈ W i := fun i j ↦ by
    simp [S]
  have hS_sub : ∀ i j, j ∈ S i → j ∈ W i := fun i j hj ↦ ((hS i j).mp hj).2
  let cMax : ℕ → ℕ := fun j ↦ Nat.GAdic.quotBase g j - 1
  let aSeq : Fin h → ℕ := fun i ↦ if i = i₀ then a else (∑ j ∈ S i, cMax j * g j) + g (M i)
  let n : ℕ := ∑ i : Fin h, aSeq i
  let Fn : Finset ℕ := F₀ ∪ (Finset.univ.erase i₀).biUnion (fun i ↦ insert (M i) (S i))
  let zn : ℕ → ℕ := fun j ↦ if j ∈ W i₀ then x₀ j else if j < M₀ then cMax j else 1
  have hzn_F₀ : ∀ j ∈ F₀, zn j = x₀ j := fun j hj ↦ by simp [zn, hF₀W hj]
  have hzn_S : ∀ i ∈ Finset.univ.erase i₀, ∀ j ∈ S i, zn j = cMax j := fun i hi j hj ↦ by
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hj_lt : j < M₀ := ((hS i j).mp hj).1
    have hj_not0 : j ∉ W i₀ := fun h0 ↦ Set.disjoint_left.mp (hW.disjoint hne)
      ((hS i j).mp hj).2 h0
    simp [zn, hj_not0, hj_lt]
  have hzn_M : ∀ i ∈ Finset.univ.erase i₀, zn (M i) = 1 := fun i hi ↦ by
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hgt := hM_gt i
    have hMi_not0 : M i ∉ W i₀ := fun h0 ↦ Set.disjoint_left.mp (hW.disjoint hne)
      (hM_mem_W i) h0
    have hMi_nlt : ¬ M i < M₀ := by omega
    simp [zn, hMi_not0, hMi_nlt]
  obtain ⟨haSeq_mem, hFn_rep⟩ := witness_aSeq_mem_and_rep hg hW ha hF₀_ne hF₀W hx₀ ha_eq
    hM_gt hM_mem_W hS (fun i ↦ rfl) hzn_F₀ hzn_S hzn_M
  have hn_mem : n ∈ h • A := (Set.mem_nsmul_iff_exists_fin_sum A h n).mpr ⟨aSeq, haSeq_mem, rfl⟩
  have hn_gt : N < n := by
    have hM_gtN : N < M i₁ :=
      lt_of_le_of_lt (le_max_right _ _) (hchoose_M i₁).choose_spec.1
    have hlt_pow : M i₁ < 2 ^ M i₁ := Nat.lt_two_pow_self
    have hpow_le : 2 ^ M i₁ ≤ g (M i₁) := hg.two_pow_le (M i₁)
    have hg_le_ai1 : g (M i₁) ≤ aSeq i₁ := by
      simp only [aSeq, hi₁_ne, ↓reduceIte]
      omega
    have hai1_le_n : aSeq i₁ ≤ n :=
      Finset.single_le_sum (f := aSeq) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₁)
    omega
  refine ⟨n, ⟨hn_mem, fun hn_del ↦ ?_⟩, hn_gt⟩
  obtain ⟨b, hb_del, hb_sum⟩ := (Set.mem_nsmul_iff_exists_fin_sum (A \ {a}) h n).mp hn_del
  have hb_rep : ∀ m : Fin h, ∃ km : Fin h, ∃ Em : Finset ℕ, Em.Nonempty ∧
      (Em : Set ℕ) ⊆ W km ∧ ∃ ym : ℕ → ℕ,
        (∀ j ∈ Em, 1 ≤ ym j ∧ ym j ≤ Nat.GAdic.quotBase g j - 1) ∧
          ∑ j ∈ Em, ym j * g j = b m := by
    intro m
    obtain ⟨km, hkm⟩ := mem_gAdicPartitionBasis_iff.mp (hb_del m).1
    obtain ⟨Em, hEm_ne, hEmW, ym, hym, hsum_m⟩ := mem_gAdicSet_iff.mp hkm
    exact ⟨km, Em, hEm_ne, hEmW, ym, hym, hsum_m⟩
  let k : Fin h → Fin h := fun m ↦ (hb_rep m).choose
  let E : Fin h → Finset ℕ := fun m ↦ (hb_rep m).choose_spec.choose
  have hE_ne : ∀ m, (E m).Nonempty := fun m ↦ (hb_rep m).choose_spec.choose_spec.1
  have hEW : ∀ m, (E m : Set ℕ) ⊆ W (k m) := fun m ↦ (hb_rep m).choose_spec.choose_spec.2.1
  let y : Fin h → ℕ → ℕ := fun m ↦ (hb_rep m).choose_spec.choose_spec.2.2.choose
  have hy : ∀ m j, j ∈ E m → 1 ≤ y m j ∧ y m j ≤ Nat.GAdic.quotBase g j - 1 :=
    fun m j hj ↦ (hb_rep m).choose_spec.choose_spec.2.2.choose_spec.1 j hj
  have hb_eq : ∀ m, ∑ j ∈ E m, y m j * g j = b m :=
    fun m ↦ (hb_rep m).choose_spec.choose_spec.2.2.choose_spec.2
  have hSigma_sum : ∑ m : Fin h, ∑ j ∈ E m, y m j * g j = n :=
    (Finset.sum_congr rfl fun m _ ↦ hb_eq m).trans hb_sum
  have hMs_mem : ∀ s ≠ i₀, M s ∈ Fn := fun s hs_ne ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_erase.mpr ⟨hs_ne, Finset.mem_univ s⟩, Finset.mem_insert_self _ _⟩)
  have hStepA : ∀ s : Fin h, s ≠ i₀ → ∃ m : Fin h, k m = s :=
    witness_k_surj_ne hg ht2 ht_pow hW hM_gt hM_Icc hFn_rep hMs_mem hEW hy hSigma_sum
  have hStepB : ∃ m : Fin h, k m = i₀ :=
    witness_k_hits_i0 hg hW hF₀_ne hF₀W ha_eq ha_bounds.1 hM_gt hM_mem_W hS hFn_rep.2.1
      hzn_F₀ hzn_S hEW hy (hFn_rep.2.2.trans hSigma_sum.symm) hStepA
  have hk_surj : Function.Surjective k := fun s ↦ by
    by_cases hs : s = i₀
    · exact hs ▸ hStepB
    · exact hStepA s hs
  have hk_bij : Function.Bijective k :=
    (Fintype.bijective_iff_surjective_and_card k).mpr ⟨hk_surj, rfl⟩
  obtain ⟨m_i0, hm_i0⟩ := hStepB
  have hbm_eq_a : b m_i0 = a := (hb_eq m_i0).symm.trans
    (witness_eval_i0_eq hg hW hF₀W ha_eq hM_mem_W hS_sub hzn_F₀ hFn_rep hk_bij hm_i0 hE_ne hEW hy
      hSigma_sum)
  exact (hb_del m_i0).2 hbm_eq_a

/-- Let `h ≥ 2` and let `t : ℤ` satisfy `t ≥ 1 + Real.log h / Real.log 2`. Suppose `W` is a
partition of `ℕ` such that every part `W i` contains intervals `[m - t + 1, m]` for infinitely
many positive integers `m`. Then `gAdicPartitionBasis g W` is a minimal asymptotic additive basis
of order `h` for every $\mathcal{G}$-adic sequence `g`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_gAdicPartitionBasis {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {h : ℕ} (hh : 2 ≤ h) {t : ℤ} (ht : 1 + Real.log (h : ℝ) / Real.log 2 ≤ (t : ℝ))
    {W : Fin h → Set ℕ} (hW : IsPartition h W)
    (hM : ∀ i : Fin h, ∃ M : Set ℕ, M.Infinite ∧
      ∀ m ∈ M, 0 < m ∧ t - 1 ≤ (m : ℤ) ∧
        ∀ x : ℕ, (m : ℤ) - t + 1 ≤ (x : ℤ) → x ≤ m → x ∈ W i) :
    (gAdicPartitionBasis g W).IsMinimalAsymptoticAddBasisOfOrder h := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (h : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hh)
  have hdiv_ge : 1 ≤ Real.log (h : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (by simpa using hlog_ge)
  have htR : (2 : ℝ) ≤ (t : ℝ) := by linarith
  have ht2 : (2 : ℤ) ≤ t := by exact_mod_cast htR
  let tNat : ℕ := t.toNat
  have htNat_eq : (tNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
  have htNat2 : 2 ≤ tNat := by omega
  have htNatR : 1 + Real.log (h : ℝ) / Real.log 2 ≤ (tNat : ℝ) := by
    have : ((tNat : ℤ) : ℝ) = (t : ℝ) := by rw [htNat_eq]
    simpa only [Int.cast_natCast] using ht.trans_eq this.symm
  have ht_pow : h ≤ 2 ^ (tNat - 1) := two_pow_pred_ge_of_log_le hh htNat2 htNatR
  have hM_nat : ∀ i : Fin h, ∃ M : Set ℕ, M.Infinite ∧
      ∀ m ∈ M, 0 < m ∧ tNat ≤ m + 1 ∧ Set.Icc (m + 1 - tNat) m ⊆ W i := by
    intro i
    obtain ⟨M, hMinf, hMprop⟩ := hM i
    refine ⟨M, hMinf, fun m hm ↦ ?_⟩
    obtain ⟨hm0, hm_ge, hm_sub⟩ := hMprop m hm
    refine ⟨hm0, by omega, fun x hx ↦ ?_⟩
    rw [Set.mem_Icc] at hx
    exact hm_sub x (by omega) hx.2
  rw [Set.isMinimalAsymptoticAddBasisOfOrder_iff_infinite_essentialSumset]
  refine ⟨isAsymptoticAddBasisOfOrder_gAdicPartitionBasis hg hh hW, fun a ha ↦ ?_⟩
  exact Set.infinite_of_forall_exists_gt fun N ↦
    exists_witness_essentialSumset hg hh htNat2 ht_pow hW hM_nat ha N

/-- Natural-number parameter variant for minimal $\mathcal{G}$-adic partition bases (`t : ℕ`). -/
theorem isMinimalAsymptoticAddBasisOfOrder_gAdicPartitionBasis_nat {g : ℕ → ℕ}
    (hg : Nat.GAdic.IsSeq g) {h t : ℕ} (hh : 2 ≤ h)
    (ht : 1 + Real.log (h : ℝ) / Real.log 2 ≤ (t : ℝ))
    {W : Fin h → Set ℕ} (hW : IsPartition h W)
    (hM : ∀ i : Fin h, ∃ M : Set ℕ, M.Infinite ∧
      ∀ m ∈ M, 0 < m ∧ t ≤ m + 1 ∧ Set.Icc (m + 1 - t) m ⊆ W i) :
    (gAdicPartitionBasis g W).IsMinimalAsymptoticAddBasisOfOrder h := by
  refine isMinimalAsymptoticAddBasisOfOrder_gAdicPartitionBasis hg hh (t := (t : ℤ))
    (by exact_mod_cast ht) hW fun i ↦ ?_
  obtain ⟨M, hMinf, hMprop⟩ := hM i
  refine ⟨M, hMinf, fun m hm ↦ ?_⟩
  obtain ⟨hm0, hm_ge, hm_sub⟩ := hMprop m hm
  refine ⟨hm0, by omega, fun x hx1 hx2 ↦ hm_sub ?_⟩
  rw [Set.mem_Icc]
  exact ⟨by omega, hx2⟩

/-- If `W₀, W₁` partition `ℕ` and each part contains infinitely many pairs of consecutive
integers, then `gAdicSet g W₀ ∪ gAdicSet g W₁` is a minimal asymptotic additive basis of order
`2` for every $\mathcal{G}$-adic sequence `g`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_two_of_consecutive {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {W₀ W₁ : Set ℕ} (hW : IsPartition 2 ![W₀, W₁])
    (hcon₀ : {m : ℕ | m ∈ W₀ ∧ m + 1 ∈ W₀}.Infinite)
    (hcon₁ : {m : ℕ | m ∈ W₁ ∧ m + 1 ∈ W₁}.Infinite) :
    (gAdicSet g W₀ ∪ gAdicSet g W₁).IsMinimalAsymptoticAddBasisOfOrder 2 := by
  have hunion : gAdicSet g W₀ ∪ gAdicSet g W₁ = gAdicPartitionBasis g ![W₀, W₁] := by
    ext n
    simp [gAdicPartitionBasis_def, Fin.exists_fin_two]
  rw [hunion]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have ht : 1 + Real.log ((2 : ℕ) : ℝ) / Real.log 2 ≤ ((2 : ℤ) : ℝ) := by
    push_cast
    rw [div_self hlog2_ne]
    norm_num
  refine isMinimalAsymptoticAddBasisOfOrder_gAdicPartitionBasis hg le_rfl ht hW fun i ↦ ?_
  fin_cases i
  · refine ⟨(· + 1) '' {m : ℕ | m ∈ W₀ ∧ m + 1 ∈ W₀},
      hcon₀.image (fun _ _ h ↦ by omega), ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨Nat.succ_pos k, by dsimp only; omega, fun x hx1 hx2 ↦ ?_⟩
    dsimp only at hx1 hx2
    have hx_cases : x = k ∨ x = k + 1 := by omega
    rcases hx_cases with rfl | rfl
    · exact hk.1
    · exact hk.2
  · refine ⟨(· + 1) '' {m : ℕ | m ∈ W₁ ∧ m + 1 ∈ W₁},
      hcon₁.image (fun _ _ h ↦ by omega), ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨Nat.succ_pos k, by dsimp only; omega, fun x hx1 hx2 ↦ ?_⟩
    dsimp only at hx1 hx2
    have hx_cases : x = k ∨ x = k + 1 := by omega
    rcases hx_cases with rfl | rfl
    · exact hk.1
    · exact hk.2

end MinimalBasisTheorem

end Papers.arxiv_2006_14562
