module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Bibekananda Maji, "Generalization of five q-series identities of Ramanujan and unexplored
   weighted partition identities", arXiv:2011.07767, https://arxiv.org/abs/2011.07767, DOI:
   https://doi.org/10.1007/s11139-021-00529-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07767.BivariateAGL
public import Papers.arxiv_2011_07767.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Andrews--Garvan--Liang `(1.10)` Generating Function for `ffwWeight`

This module establishes the generating function identity `andrews_garvan_liang_ffw` (`(1.10)`)
from Section 1 of `arXiv:2011.07767` under standard Lean axioms:

- **Combinatorial $q$-series expansion (`andrews_garvan_liang_ffw_part1`)**:
  Identifies `∑' n, (-1)^n q^{(n+1)(n+2)/2} / ((1 - c q^{n+1})(q; q)_{n+1})` with the
  generating function of `ffwWeight c (m + 1)` via `compactPartitions`, `equivLargestPartEq`,
  `sum_compactPartitions_eq_sum_distincts`, and `partMult_conjugate_largestPart`.
- **Infinite-product form (`andrews_garvan_liang_ffw`, `(1.10)`)**:
  Specializes `theorem_2_2` at `z = d = 1` (using `euler_qPochhammerInf_alt` at `c = 0` and
  `qBinomial_tsum` for `c ≠ 0, c ≠ 1`).

## Main declarations

- `Papers.«arxiv-2011.07767».andrews_garvan_liang_ffw`

## Source correspondence

Source file: `main.tex`:
- Section 1 (`L236–244`): eq. `\eqref{ffwz}` (`(1.10)`).
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Combinatorial expansion and Andrews--Garvan--Liang identity `(1.10)` -/

private noncomputable def compactTupleEquiv :
    (Σ L : ℕ, (Fin (L + 1) → ℕ)) ≃
      (Σ m : ℕ, {p : (m + 1).Partition // p ∈ compactPartitions (m + 1)}) :=
  let φ₁ : (Σ L : ℕ, (Fin (L + 1) → ℕ)) →
      {x : (n : ℕ) × n.Partition // x.2 ∈ compactPartitions x.1} := fun ⟨L, k⟩ ↦
    let κ : Fin (L + 1) → ℕ := fun i ↦ k i + 1
    let x := (equivLargestPartEq L).symm ⟨κ, Nat.succ_pos _⟩
    ⟨⟨x.1, x.2.1⟩, (mem_compactPartitions_iff_equivLargestPartEq L x).mpr fun i ↦ by
      rw [Equiv.apply_symm_apply]; exact Nat.succ_pos _⟩
  let φ₂ : (Σ m : ℕ, {p : (m + 1).Partition // p ∈ compactPartitions (m + 1)}) →
      {x : (n : ℕ) × n.Partition // x.2 ∈ compactPartitions x.1} :=
    fun ⟨m, ⟨p, hp⟩⟩ ↦ ⟨⟨m + 1, p⟩, hp⟩
  have h1 : Function.Bijective φ₁ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨L₁, k₁⟩ ⟨L₂, k₂⟩ h
      have hp : ((equivLargestPartEq L₁).symm ⟨fun i ↦ k₁ i + 1, Nat.succ_pos _⟩).2.1.parts =
          ((equivLargestPartEq L₂).symm ⟨fun i ↦ k₂ i + 1, Nat.succ_pos _⟩).2.1.parts := by
        have h' := congrArg (fun x ↦ x.1.2.parts) h; simpa [φ₁] using h'
      have hL : L₁ = L₂ := by
        have hLp := congrArg Multiset.card (congrArg id hp)
        have h1 :
            ((equivLargestPartEq L₁).symm ⟨fun i ↦ k₁ i + 1, Nat.succ_pos _⟩).2.1.largestPart =
              L₁ + 1 := ((equivLargestPartEq L₁).symm _).2.2
        have h2 :
            ((equivLargestPartEq L₂).symm ⟨fun i ↦ k₂ i + 1, Nat.succ_pos _⟩).2.1.largestPart =
              L₂ + 1 := ((equivLargestPartEq L₂).symm _).2.2
        have hp_eq : ∀ {a b : ℕ} {pa : a.Partition} {pb : b.Partition},
            pa.parts = pb.parts → pa.largestPart = pb.largestPart := by
          intro a b pa pb hab; simp only [Nat.Partition.largestPart_def, hab]
        have := hp_eq hp; omega
      subst hL
      congr 1; funext i
      have hc := congrArg (fun s : Multiset ℕ ↦ s.count (i.1 + 1)) hp
      simp only [equivLargestPartEq_symm_snd_parts, count_parts_partitionOfTuple] at hc
      omega
    · rintro ⟨⟨n, p⟩, hp⟩
      have hn : 0 < n := pos_of_mem_compactPartitions hp
      have hLp : 1 ≤ p.largestPart := Nat.Partition.largestPart_pos hn p
      set L := p.largestPart - 1
      have hL : p.largestPart = L + 1 := (Nat.sub_add_cancel hLp).symm
      set κ := (equivLargestPartEq L ⟨n, ⟨p, hL⟩⟩).1
      have hκ : ∀ i : Fin (L + 1), 1 ≤ κ i :=
        (mem_compactPartitions_iff_equivLargestPartEq L ⟨n, ⟨p, hL⟩⟩).mp hp
      refine ⟨⟨L, fun i ↦ κ i - 1⟩, ?_⟩
      have heq_sub : (⟨fun i ↦ κ i - 1 + 1, Nat.succ_pos _⟩ :
          {k : Fin (L + 1) → ℕ // 1 ≤ k (Fin.last L)}) =
          equivLargestPartEq L ⟨n, ⟨p, hL⟩⟩ := by
        ext i; exact Nat.sub_add_cancel (hκ i)
      have hsymm := congrArg (equivLargestPartEq L).symm heq_sub
      rw [Equiv.symm_apply_apply] at hsymm
      apply Subtype.ext
      change (⟨((equivLargestPartEq L).symm _).1, ((equivLargestPartEq L).symm _).2.1⟩ :
        (m : ℕ) × m.Partition) = ⟨n, p⟩
      rw [hsymm]
  have h2 : Function.Bijective φ₂ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨m₁, ⟨p₁, hp₁⟩⟩ ⟨m₂, ⟨p₂, hp₂⟩⟩ h
      simp only [φ₂, Subtype.mk.injEq, Sigma.mk.injEq] at h
      obtain ⟨hm, hp⟩ := h
      obtain rfl : m₁ = m₂ := Nat.succ.inj hm
      simp only [heq_eq_eq] at hp; subst hp; rfl
    · rintro ⟨⟨n, p⟩, hp⟩
      have hn : 0 < n := pos_of_mem_compactPartitions hp
      rcases n with _ | m
      · exact absurd hn (lt_irrefl 0)
      · exact ⟨⟨m, ⟨p, hp⟩⟩, rfl⟩
  (Equiv.ofBijective φ₁ h1).trans (Equiv.ofBijective φ₂ h2).symm

private def aglTerm (c q : ℂ) (L : ℕ) (i : Fin (L + 1)) (k : ℕ) : ℂ :=
  if i = Fin.last L then (∑ j ∈ Finset.range (k + 1), c ^ j) * q ^ ((L + 1) * (k + 1))
  else q ^ ((i.1 + 1) * (k + 1))

private def aglG (c q : ℂ) (s : Σ L : ℕ, (Fin (L + 1) → ℕ)) : ℂ :=
  (-1 : ℂ) ^ s.1 * ∏ i : Fin (s.1 + 1), aglTerm c q s.1 i (s.2 i)

private lemma aglTerm_last_bd {c q : ℂ} (hq : ‖q‖ < 1) (L k : ℕ) :
    ‖(∑ j ∈ Finset.range (k + 1), c ^ j) * q ^ ((L + 1) * (k + 1))‖ ≤
      ((k + 1 : ℕ) : ℝ) * (max ‖c * q‖ ‖q‖) ^ (k + 1) := by
  set ρ : ℝ := max ‖c * q‖ ‖q‖
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (g := fun _ ↦ ρ ^ (k + 1)) fun j hj ↦ ?_).trans_eq ?_
  · have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hq_exp : ‖q‖ ^ ((L + 1) * (k + 1)) ≤ ‖q‖ ^ (k + 1) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_left _ (Nat.succ_pos L))
    calc ‖c ^ j‖ * ‖q ^ ((L + 1) * (k + 1))‖ = ‖c‖ ^ j * ‖q‖ ^ ((L + 1) * (k + 1)) := by
          rw [norm_pow, norm_pow]
      _ ≤ ‖c‖ ^ j * ‖q‖ ^ (k + 1) := by gcongr
      _ = ‖c * q‖ ^ j * ‖q‖ ^ (k + 1 - j) := by
          rw [norm_mul, mul_pow, mul_assoc, ← pow_add, show j + (k + 1 - j) = k + 1 by omega]
      _ ≤ ρ ^ j * ρ ^ (k + 1 - j) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
            (by positivity) (by positivity)
      _ = ρ ^ (k + 1) := by rw [← pow_add, show j + (k + 1 - j) = k + 1 by omega]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma aglLast_summable {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (max ‖c * q‖ ‖q‖) ^ (k + 1) := by
  set ρ : ℝ := max ‖c * q‖ ‖q‖
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg q) (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt hcq hq
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (by rw [Real.norm_of_nonneg hρ0]; exact hρ1))
  simpa [pow_one] using h

private lemma aglTerm_summable_norm {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) : Summable fun k : ℕ ↦ ‖aglTerm c q L i k‖ := by
  dsimp only [aglTerm]; split_ifs
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (aglTerm_last_bd hq L) (aglLast_summable hq hcq)
  · have hq_lt : ‖q ^ (i.1 + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    exact ((summable_geometric_of_lt_one (norm_nonneg _) hq_lt).mul_left ‖q ^ (i.1 + 1)‖).congr
      fun k ↦ by
        rw [norm_pow, norm_pow, ← pow_mul, ← pow_add,
          show (i.1 + 1) + (i.1 + 1) * k = (i.1 + 1) * (k + 1) by ring]

private lemma aglTerm_tsum {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) :
    (∑' k : ℕ, aglTerm c q L i k) =
      if i = Fin.last L then q ^ (L + 1) / ((1 - c * q ^ (L + 1)) * (1 - q ^ (L + 1)))
      else q ^ (i.1 + 1) / (1 - q ^ (i.1 + 1)) := by
  dsimp only [aglTerm]; split_ifs with hi
  · have hcqL : ‖c * q ^ (L + 1)‖ < 1 := by
      rw [pow_succ', ← mul_assoc]; exact norm_mul_pow_lt_one hq hcq L
    have hqL : ‖q ^ (L + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    have hS1 : Summable fun r : ℕ ↦ ‖(c * q ^ (L + 1)) ^ r‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hcqL
    have hS2 : Summable fun s : ℕ ↦ ‖q ^ ((L + 1) * (s + 1))‖ := by
      have : (fun s : ℕ ↦ ‖q ^ ((L + 1) * (s + 1))‖) =
          fun s : ℕ ↦ ‖q ^ (L + 1)‖ * ‖q ^ (L + 1)‖ ^ s := by
        ext s; rw [pow_mul, norm_pow, pow_succ']
      rw [this]; exact (summable_geometric_of_lt_one (norm_nonneg _) hqL).mul_left _
    have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hS1 hS2
    have hts1 : (∑' r : ℕ, (c * q ^ (L + 1)) ^ r) = (1 - c * q ^ (L + 1))⁻¹ :=
      tsum_geometric_of_norm_lt_one hcqL
    have hts2 : (∑' s : ℕ, q ^ ((L + 1) * (s + 1))) = q ^ (L + 1) * (1 - q ^ (L + 1))⁻¹ := by
      rw [show (fun s : ℕ ↦ q ^ ((L + 1) * (s + 1))) =
          fun s ↦ q ^ (L + 1) * (q ^ (L + 1)) ^ s by
        ext s; rw [pow_mul, pow_succ'], tsum_mul_left, tsum_geometric_of_norm_lt_one hqL]
    rw [hts1, hts2] at hmul
    rw [show q ^ (L + 1) / ((1 - c * q ^ (L + 1)) * (1 - q ^ (L + 1))) =
        (1 - c * q ^ (L + 1))⁻¹ * (q ^ (L + 1) * (1 - q ^ (L + 1))⁻¹) by
      rw [div_eq_mul_inv, mul_inv]; ring, hmul]
    refine tsum_congr fun k ↦ ?_
    calc (∑ r ∈ Finset.range (k + 1), c ^ r) * q ^ ((L + 1) * (k + 1))
        = ∑ r ∈ Finset.range (k + 1), c ^ r * q ^ ((L + 1) * (k + 1)) := Finset.sum_mul ..
      _ = ∑ r ∈ Finset.range (k + 1),
            (c * q ^ (L + 1)) ^ r * q ^ ((L + 1) * (k - r + 1)) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [mul_pow, mul_assoc]; congr 1
          rw [← pow_mul, ← pow_add, ← mul_add, show r + (k - r + 1) = k + 1 by omega]
  · have hq_lt : ‖q ^ (i.1 + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    rw [show (fun k : ℕ ↦ q ^ ((i.1 + 1) * (k + 1))) =
        fun k ↦ q ^ (i.1 + 1) * (q ^ (i.1 + 1)) ^ k by
      ext k; rw [pow_mul, pow_succ'], tsum_mul_left, tsum_geometric_of_norm_lt_one hq_lt,
      div_eq_mul_inv]

private lemma agl_L_eq {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) (L : ℕ) :
    (-1 : ℂ) ^ L * q ^ ((L + 1) * (L + 2) / 2) /
        ((1 - c * q ^ (L + 1)) * TauCeti.qPochhammer q q (L + 1)) =
      ∑' k : Fin (L + 1) → ℕ, aglG c q ⟨L, k⟩ := by
  simp only [aglG]
  rw [tsum_mul_left, ← TauCeti.prod_tsum_of_summable_norm (aglTerm_summable_norm hq hcq L)]
  have hprod :
      (∏ i : Fin (L + 1), ∑' k : ℕ, aglTerm c q L i k) =
        q ^ ((L + 1) * (L + 2) / 2) /
          ((1 - c * q ^ (L + 1)) * TauCeti.qPochhammer q q (L + 1)) := by
    rw [Finset.prod_congr rfl fun i _ ↦ aglTerm_tsum hq hcq L i, Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc]
    have hq_prod :
        (∏ i : Fin L, q ^ (i.1 + 1) / (1 - q ^ (i.1 + 1))) *
            (q ^ (L + 1) / ((1 - c * q ^ (L + 1)) * (1 - q ^ (L + 1)))) =
          (∏ i : Fin (L + 1), q ^ (i.1 + 1)) /
            ((1 - c * q ^ (L + 1)) * ∏ i : Fin (L + 1), (1 - q ^ (i.1 + 1))) := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [Finset.prod_div_distrib, div_mul_div_comm,
        mul_left_comm (∏ x : Fin L, (1 - q ^ (x.1 + 1))) (1 - c * q ^ (L + 1))]
    rw [hq_prod, Finset.prod_pow_eq_pow_sum, sum_fin_succ_eq_tri L,
      TauCeti.qPochhammer_def, Fin.prod_univ_eq_prod_range (fun k ↦ 1 - q ^ (k + 1)) (L + 1)]
    congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [pow_succ']
  rw [hprod]; ring

private lemma aglTerm_norm_tsum_le {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) :
    (∑' k : ℕ, ‖aglTerm c q L i k‖) ≤
      (if i = Fin.last L then (1 - ‖c * q‖)⁻¹ else 1) *
        (‖q‖ ^ (i.1 + 1) / (1 - ‖q‖ ^ (i.1 + 1))) := by
  dsimp only [aglTerm]; split_ifs with hi
  · subst hi; simp only [Fin.val_last]
    have hcqL : ‖c * q ^ (L + 1)‖ ≤ ‖c * q‖ := by
      rw [pow_succ', ← mul_assoc, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)
    have hcqL1 : ‖c * q ^ (L + 1)‖ < 1 := hcqL.trans_lt hcq
    have hqL1 : ‖q‖ ^ (L + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    have hS1 : Summable fun r : ℕ ↦ ‖‖c * q ^ (L + 1)‖ ^ r‖ := by
      simpa [norm_pow, Real.norm_of_nonneg (norm_nonneg _)] using
        summable_geometric_of_lt_one (norm_nonneg _) hcqL1
    have hS2 : Summable fun s : ℕ ↦ ‖(‖q‖ ^ (L + 1)) ^ (s + 1)‖ := by
      have : (fun s : ℕ ↦ ‖(‖q‖ ^ (L + 1)) ^ (s + 1)‖) =
          fun s ↦ ‖q‖ ^ (L + 1) * (‖q‖ ^ (L + 1)) ^ s := by
        ext s; rw [Real.norm_of_nonneg (by positivity), pow_succ']
      rw [this]; exact (summable_geometric_of_lt_one (by positivity) hqL1).mul_left _
    have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hS1 hS2
    have hts1 : (∑' r : ℕ, ‖c * q ^ (L + 1)‖ ^ r) = (1 - ‖c * q ^ (L + 1)‖)⁻¹ :=
      tsum_geometric_of_lt_one (norm_nonneg _) hcqL1
    have hts2 : (∑' s : ℕ, (‖q‖ ^ (L + 1)) ^ (s + 1)) =
        ‖q‖ ^ (L + 1) / (1 - ‖q‖ ^ (L + 1)) := by
      rw [show (fun s : ℕ ↦ (‖q‖ ^ (L + 1)) ^ (s + 1)) =
          fun s ↦ ‖q‖ ^ (L + 1) * (‖q‖ ^ (L + 1)) ^ s by ext s; rw [pow_succ'],
        tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hqL1, div_eq_mul_inv]
    rw [hts1, hts2] at hmul
    have hterm_le : ∀ k : ℕ,
        ‖(∑ j ∈ Finset.range (k + 1), c ^ j) * q ^ ((L + 1) * (k + 1))‖ ≤
          ∑ r ∈ Finset.range (k + 1),
            ‖c * q ^ (L + 1)‖ ^ r * (‖q‖ ^ (L + 1)) ^ (k - r + 1) := by
      intro k; rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [norm_pow, norm_pow, norm_mul, norm_pow, mul_pow, mul_assoc]
      refine le_of_eq ?_; congr 1
      rw [← pow_mul ‖q‖ (L + 1) r, ← pow_mul ‖q‖ (L + 1) (k - r + 1), ← pow_add, ← mul_add,
        show r + (k - r + 1) = k + 1 by omega]
    set ρ : ℝ := max ‖c * q‖ ‖q‖
    have hsum_term : Summable fun k : ℕ ↦
        ∑ r ∈ Finset.range (k + 1),
          ‖c * q ^ (L + 1)‖ ^ r * (‖q‖ ^ (L + 1)) ^ (k - r + 1) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
        (fun k ↦ ?_) (aglLast_summable hq hcq)
      refine (Finset.sum_le_sum (g := fun _ ↦ ρ ^ (k + 1)) fun r hr ↦ ?_).trans_eq ?_
      · have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        calc ‖c * q ^ (L + 1)‖ ^ r * (‖q‖ ^ (L + 1)) ^ (k - r + 1)
            ≤ ‖c * q ^ (L + 1)‖ ^ r * ‖q‖ ^ (k - r + 1) := by
              gcongr; simpa using pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_add_left 1 L)
          _ ≤ ρ ^ r * ρ ^ (k - r + 1) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
                (hcqL.trans (le_max_left _ _)) _)
                (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
                (by positivity) (by positivity)
          _ = ρ ^ (k + 1) := by rw [← pow_add, show r + (k - r + 1) = k + 1 by omega]
      · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rfl
    refine ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      hterm_le hsum_term).tsum_le_tsum hterm_le hsum_term).trans ?_
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sub_pos.mpr hcq) (sub_le_sub_left hcqL 1))
      (div_nonneg (pow_nonneg (norm_nonneg q) (L + 1)) (sub_pos.mpr hqL1).le)
  · have hq_lt : ‖q‖ ^ (i.1 + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    rw [one_mul, show (fun k : ℕ ↦ ‖q ^ ((i.1 + 1) * (k + 1))‖) =
        fun k ↦ ‖q‖ ^ (i.1 + 1) * (‖q‖ ^ (i.1 + 1)) ^ k by
      ext k; rw [norm_pow, pow_mul, pow_succ'],
      tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq_lt, div_eq_mul_inv]

private lemma aglG_summable {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable (aglG c q) := by
  have hq_norm_ne : ∀ k : ℕ, (‖q‖ : ℂ) * (‖q‖ : ℂ) ^ k ≠ 1 :=
    mul_pow_ne_one_of_norm_lt_one (by simpa using hq) (by simpa using hq)
  obtain ⟨Lq, hLq_pos, hLq⟩ := exists_pos_le_norm_qPochhammer (by simpa using hq) hq_norm_ne
  refine Summable.of_norm ?_
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun L ↦ ?_, ?_⟩
  · simpa [aglG, norm_mul, norm_pow, norm_neg, norm_one] using
      TauCeti.summable_norm_prod_of_summable_norm (aglTerm_summable_norm hq hcq L)
  · have hL_bd : ∀ L : ℕ,
        (∑' k : Fin (L + 1) → ℕ, ‖aglG c q ⟨L, k⟩‖) ≤ ((1 - ‖c * q‖)⁻¹ / Lq) * ‖q‖ ^ (L + 1) := by
      intro L
      have hnorm_eq : (∑' k : Fin (L + 1) → ℕ, ‖aglG c q ⟨L, k⟩‖) =
          ∏ i : Fin (L + 1), ∑' k : ℕ, ‖aglTerm c q L i k‖ := by
        have h1 : (fun k : Fin (L + 1) → ℕ ↦ ‖aglG c q ⟨L, k⟩‖) =
            fun k ↦ ∏ i : Fin (L + 1), ‖aglTerm c q L i (k i)‖ := by
          ext k; simp [aglG, norm_pow, norm_prod]
        rw [h1, ← TauCeti.prod_tsum_of_summable_norm
          (fun i ↦ (aglTerm_summable_norm hq hcq L i).norm)]
      rw [hnorm_eq]
      refine (Finset.prod_le_prod₀ (fun i _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        fun i _ ↦ aglTerm_norm_tsum_le hq hcq L i).trans ?_
      rw [Finset.prod_mul_distrib,
        Finset.prod_ite_eq' Finset.univ (Fin.last L) fun _ ↦ (1 - ‖c * q‖)⁻¹,
        Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_fin_succ_eq_tri L]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hq_poch : Lq ≤ ∏ i : Fin (L + 1), (1 - ‖q‖ ^ (i.1 + 1)) := by
        have heq_norm :
            ‖TauCeti.qPochhammer (‖q‖ : ℂ) (‖q‖ : ℂ) (L + 1)‖ =
              ∏ i : Fin (L + 1), (1 - ‖q‖ ^ (i.1 + 1)) := by
          rw [TauCeti.qPochhammer_def,
            Fin.prod_univ_eq_prod_range (fun k ↦ 1 - ‖q‖ ^ (k + 1)) (L + 1), norm_prod]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [show (1 : ℂ) - (‖q‖ : ℂ) * (‖q‖ : ℂ) ^ i =
              ((1 - ‖q‖ ^ (i + 1) : ℝ) : ℂ) by push_cast; rw [pow_succ'],
            Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))]
        exact heq_norm ▸ hLq (L + 1)
      have htri_le : ‖q‖ ^ ((L + 1) * (L + 2) / 2) ≤ ‖q‖ ^ (L + 1) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le
          (Nat.le_div_iff_mul_le (by norm_num) |>.mpr (Nat.mul_le_mul_left (L + 1) (by omega)))
      calc (1 - ‖c * q‖)⁻¹ *
              (‖q‖ ^ ((L + 1) * (L + 2) / 2) / ∏ i : Fin (L + 1), (1 - ‖q‖ ^ (i.1 + 1)))
          ≤ (1 - ‖c * q‖)⁻¹ * (‖q‖ ^ (L + 1) / Lq) := by
            have h1cq_pos : 0 ≤ (1 - ‖c * q‖)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hcq).le
            exact mul_le_mul_of_nonneg_left (div_le_div₀ (pow_nonneg (norm_nonneg q) _) htri_le
              hLq_pos hq_poch) h1cq_pos
        _ = (1 - ‖c * q‖)⁻¹ / Lq * ‖q‖ ^ (L + 1) := by ring
    exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hL_bd
      (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖).congr
        (fun L ↦ by rw [pow_succ']) |>.mul_left _)

private lemma aglG_compact_term {c q : ℂ} {m : ℕ} (p : (m + 1).Partition)
    (hp : p ∈ compactPartitions (m + 1)) :
    aglG c q (compactTupleEquiv.symm ⟨m, ⟨p, hp⟩⟩) =
      ((-1 : ℂ) ^ (p.largestPart - 1) *
        ∑ j ∈ Finset.range (partMult p p.largestPart), c ^ j) * q ^ (m + 1) := by
  have hLp : 1 ≤ p.largestPart := Nat.Partition.largestPart_pos (Nat.succ_pos m) p
  set L := p.largestPart - 1
  have hL : p.largestPart = L + 1 := (Nat.sub_add_cancel hLp).symm
  have hmult_pos : ∀ i : Fin (L + 1), 1 ≤ partMult p (i.1 + 1) := fun i ↦ by
    have hmem := (isCompactPartition_iff.mp (mem_compactPartitions.mp hp)).2 (i.1 + 1)
      (by omega) (by omega)
    exact partMult_pos_iff.mpr hmem
  have hcm : compactTupleEquiv.symm ⟨m, ⟨p, hp⟩⟩ = ⟨L, fun i ↦ partMult p (i.1 + 1) - 1⟩ := by
    rw [Equiv.symm_apply_eq]
    dsimp only [compactTupleEquiv, Equiv.trans_apply]
    rw [Equiv.eq_symm_apply]
    apply Subtype.ext
    have hk_eq :
        (⟨fun i : Fin (L + 1) ↦ partMult p (i.1 + 1) - 1 + 1, Nat.succ_pos _⟩ :
          {κ : Fin (L + 1) → ℕ // 1 ≤ κ (Fin.last L)}) =
          equivLargestPartEq L ⟨m + 1, ⟨p, hL⟩⟩ := by
      ext i; dsimp; rw [equivLargestPartEq_apply_val]; exact Nat.sub_add_cancel (hmult_pos i)
    have hx_eq := congrArg (equivLargestPartEq L).symm hk_eq
    rw [Equiv.symm_apply_apply] at hx_eq
    change (⟨m + 1, p⟩ : (n : ℕ) × n.Partition) =
      ⟨((equivLargestPartEq L).symm
          ⟨fun i ↦ partMult p (i.1 + 1) - 1 + 1, Nat.succ_pos _⟩).1,
        ((equivLargestPartEq L).symm
          ⟨fun i ↦ partMult p (i.1 + 1) - 1 + 1, Nat.succ_pos _⟩).2.1⟩
    rw [hx_eq]
  rw [hcm]
  dsimp only [aglG]
  have hprod_f :
      (∏ i : Fin (L + 1), aglTerm c q L i (partMult p (i.1 + 1) - 1)) =
        (∑ j ∈ Finset.range (partMult p p.largestPart), c ^ j) * q ^ (m + 1) := by
    have hsplit : ∀ i : Fin (L + 1),
        aglTerm c q L i (partMult p (i.1 + 1) - 1) =
          (if i = Fin.last L then ∑ j ∈ Finset.range (partMult p p.largestPart), c ^ j
           else 1) * q ^ ((i.1 + 1) * partMult p (i.1 + 1)) := fun i ↦ by
      have hpos : 1 ≤ partMult p (i.1 + 1) := hmult_pos i
      dsimp only [aglTerm]
      split_ifs with hi
      · subst hi
        simp only [Fin.val_last] at hpos ⊢
        rw [Nat.sub_add_cancel hpos, hL]
      · rw [one_mul, Nat.sub_add_cancel hpos]
    rw [Finset.prod_congr rfl fun i _ ↦ hsplit i, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ (Fin.last L)
        (fun _ ↦ ∑ j ∈ Finset.range (partMult p p.largestPart), c ^ j),
      Finset.prod_pow_eq_pow_sum]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 2
    have hIcc :
        (∑ i : Fin (L + 1), (i.1 + 1) * partMult p (i.1 + 1)) =
          ∑ j ∈ Finset.Icc 1 (L + 1), j * partMult p j := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (j + 1) * partMult p (j + 1)) (L + 1),
        ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp [add_comm]
    rw [hIcc, sum_mul_partMult_Icc p (by omega)]
  rw [hprod_f]; ring

private lemma andrews_garvan_liang_ffw_part1 {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    (∑' m : ℕ, ffwWeight c (m + 1) * q ^ (m + 1)) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
        ((1 - c * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)) := by
  have hG_sum := aglG_summable hq hcq
  symm
  calc (∑' L : ℕ, (-1 : ℂ) ^ L * q ^ ((L + 1) * (L + 2) / 2) /
          ((1 - c * q ^ (L + 1)) * TauCeti.qPochhammer q q (L + 1)))
      = ∑' s : (Σ L : ℕ, (Fin (L + 1) → ℕ)), aglG c q s := by
        rw [tsum_congr (agl_L_eq hq hcq)]
        exact (hG_sum.tsum_sigma' fun _ ↦ hG_sum.comp_injective sigma_mk_injective).symm
    _ = ∑' t : (Σ m : ℕ, {p : (m + 1).Partition // p ∈ compactPartitions (m + 1)}),
          aglG c q (compactTupleEquiv.symm t) := (Equiv.tsum_eq compactTupleEquiv.symm _).symm
    _ = ∑' m : ℕ, ∑' p : {p : (m + 1).Partition // p ∈ compactPartitions (m + 1)},
          aglG c q (compactTupleEquiv.symm ⟨m, p⟩) :=
        (compactTupleEquiv.symm.summable_iff.mpr hG_sum).tsum_sigma' fun _ ↦ Summable.of_finite
    _ = ∑' m : ℕ, ffwWeight c (m + 1) * q ^ (m + 1) := by
        refine tsum_congr fun m ↦ ?_
        rw [tsum_fintype]
        let g : (m + 1).Partition → ℂ := fun p ↦
          if hp : p ∈ compactPartitions (m + 1) then
            aglG c q (compactTupleEquiv.symm ⟨m, ⟨p, hp⟩⟩) else 0
        have hg_coe :
            (∑ p : {p : (m + 1).Partition // p ∈ compactPartitions (m + 1)},
              aglG c q (compactTupleEquiv.symm ⟨m, p⟩)) = ∑ p ∈ compactPartitions (m + 1), g p := by
          rw [← Finset.sum_coe_sort (compactPartitions (m + 1))]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [g, p.2, ↓reduceDIte]
        rw [hg_coe, Finset.sum_congr rfl fun p hp ↦ by
          simp only [g, hp, ↓reduceDIte]; exact aglG_compact_term p hp, ← Finset.sum_mul]
        congr 1
        rw [ffwWeight_apply, sum_compactPartitions_eq_sum_distincts (Nat.succ_pos m)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [partMult_conjugate_largestPart, Nat.Partition.largestPart_conjugate]

/-- **Equation `(1.10)`**: Andrews--Garvan--Liang generating function identity for `ffwWeight`. -/
theorem andrews_garvan_liang_ffw {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    ((∑' m : ℕ, ffwWeight c (m + 1) * q ^ (m + 1)) =
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
          ((1 - c * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) ∧
      (c ≠ 1 →
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
          ((1 - c * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) =
          (1 - c)⁻¹ * (1 - TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q)) := by
  refine ⟨andrews_garvan_liang_ffw_part1 hq hcq, fun hc1 ↦ ?_⟩
  by_cases hc0 : c = 0
  · subst hc0
    have heu := euler_qPochhammerInf_alt (1 : ℂ) hq
    have hsum :
        Summable fun n : ℕ ↦
          (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n := by
      refine (QCalculus.summable_norm_euler_qPochhammerInf hq q).of_norm.congr fun n ↦ ?_
      rw [← choose_two_add_self n, pow_add]; ring
    rw [hsum.tsum_eq_zero_add] at heu
    simp only [pow_zero, Nat.zero_div, mul_one, TauCeti.qPochhammer_zero, div_one,
      zero_mul, TauCeti.qPochhammerInf_zero_left, sub_zero, inv_one, one_mul] at heu ⊢
    have hneg :
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
            TauCeti.qPochhammer q q (n + 1)) =
          -(∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
            TauCeti.qPochhammer q q (n + 1)) := by
      rw [← tsum_neg]; refine tsum_congr fun n ↦ ?_
      rw [pow_succ']; ring
    rw [hneg]; linear_combination -heu
  · have hz1 : ∀ k : ℕ, 1 ≤ k → 1 - (1 : ℂ) * q ^ k ≠ 0 := fun k hk ↦ by
      rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
      rw [one_mul, pow_succ']; exact one_sub_mul_pow_ne_zero hq hq j
    have h22 := theorem_2_2 (c := c) (d := 1) (q := q) (z := 1) hq hcq hc0 one_ne_zero hz1
    have hL :
        (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * TauCeti.qPochhammer (c / 1) q (n + 1) *
            (1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
            (TauCeti.qPochhammer ((1 : ℂ) * q) q (n + 1) *
              TauCeti.qPochhammer (c * q) q (n + 1))) =
          -(1 - c) * ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
            ((1 - c * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)) := by
      rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      have hcqn := qPochhammer_ne_zero_of_norm_lt_one hq hcq n
      have hcq1 : 1 - c * q ^ (n + 1) ≠ 0 := by
        rw [pow_succ', ← mul_assoc]; exact one_sub_mul_pow_ne_zero hq hcq n
      have hqn1 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)
      have hrat := qPochhammer_ratio_succ c q n hcqn hcq1
      simp only [div_one, one_pow, mul_one, one_mul]
      rw [pow_succ' (-1 : ℂ) n]
      calc _ = -((-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) / TauCeti.qPochhammer q q (n + 1)) *
              (TauCeti.qPochhammer c q (n + 1) / TauCeti.qPochhammer (c * q) q (n + 1)) := by ring
        _ = _ := by rw [hrat]; field_simp [hcq1, hqn1]
    have hR :
        ((1 : ℂ) * (c - 1) / c) *
            (∑' n : ℕ, TauCeti.qPochhammer ((1 : ℂ) * 1 * q / c) q n * (c * q) ^ (n + 1) /
              TauCeti.qPochhammer ((1 : ℂ) * q) q (n + 1)) =
          TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q - 1 := by
      have hbin := qBinomial_tsum c⁻¹ hq hcq
      rw [show c⁻¹ * (c * q) = q by field_simp [hc0]] at hbin
      have hsum_bin :
          Summable fun n : ℕ ↦
            TauCeti.qPochhammer c⁻¹ q n / TauCeti.qPochhammer q q n * (c * q) ^ n := by
        obtain ⟨Lq, hLq_pos, hLq⟩ :=
          exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
        set Eci := Real.exp (‖c⁻¹‖ / (1 - ‖q‖))
        refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          ((summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left (Eci / Lq))).of_norm
        rw [norm_mul, norm_div, norm_pow]
        have h1 : ‖TauCeti.qPochhammer c⁻¹ q n‖ ≤ Eci := QCalculus.norm_qPochhammer_le_exp _ hq n
        calc ‖TauCeti.qPochhammer c⁻¹ q n‖ / ‖TauCeti.qPochhammer q q n‖ * ‖c * q‖ ^ n
            ≤ (Eci / Lq) * ‖c * q‖ ^ n :=
              mul_le_mul_of_nonneg_right
                (div_le_div₀ (by positivity) h1 hLq_pos (hLq n)) (by positivity)
          _ = _ := by ring
      rw [hsum_bin.tsum_eq_zero_add] at hbin
      simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one] at hbin
      have hshift :
          ((1 : ℂ) * (c - 1) / c) *
              (∑' n : ℕ, TauCeti.qPochhammer ((1 : ℂ) * 1 * q / c) q n * (c * q) ^ (n + 1) /
                TauCeti.qPochhammer ((1 : ℂ) * q) q (n + 1)) =
            ∑' n : ℕ, TauCeti.qPochhammer c⁻¹ q (n + 1) /
              TauCeti.qPochhammer q q (n + 1) * (c * q) ^ (n + 1) := by
        rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
        rw [TauCeti.qPochhammer_succ_left c⁻¹ q n,
          show c⁻¹ * q = (1 : ℂ) * 1 * q / c by field_simp [hc0],
          show (1 : ℂ) * (c - 1) / c = 1 - c⁻¹ by field_simp [hc0], one_mul]
        ring
      rw [hshift]; linear_combination hbin
    rw [hL, hR] at h22
    have h1c : (1 - c : ℂ) ≠ 0 := sub_ne_zero.mpr hc1.symm
    field_simp [h1c]; linear_combination -h22


end Papers.arxiv_2011_07767
