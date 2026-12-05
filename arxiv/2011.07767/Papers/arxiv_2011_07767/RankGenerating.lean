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

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Theorem 2.3 (Andrews's Identity) and Dyson's Rank Generating Function `(2.4)`

This module establishes Andrews's two-variable identity `theorem_2_3` (`(2.3)`) and Dyson's rank
generating function `rank_gen_function` (`(2.4)`) from Section 2 of `arXiv:2011.07767` under
standard Lean axioms:

- **Andrews's two-variable identity (`theorem_2_3`, `(2.3)`)**:
  Derived from `theorem_2_2` by letting `d → 0` via dominated convergence along `posDivSeq 1`.
- **Rank counting function (`rankCount`) and generating function (`rank_gen_function`, `(2.4)`)**:
  Defines `rankCount m n` for partitions of `n` with `partitionRank p = m`, proves
  `rankCount_eq_zero_of_lt`, and connects `theorem_2_3` at `c = z⁻¹` to `rankCount` via
  `equivLargestPartEq` and `partitionRank_conjugate`.

## Main declarations

- `Papers.«arxiv-2011.07767».theorem_2_3`
- `Papers.«arxiv-2011.07767».rankCount`
- `Papers.«arxiv-2011.07767».rankCount_def`
- `Papers.«arxiv-2011.07767».rankCount_apply`
- `Papers.«arxiv-2011.07767».rankCount_eq_zero_of_lt`
- `Papers.«arxiv-2011.07767».rank_gen_function`

## Source correspondence

Source file: `main.tex`:
- Section 2 (`L290–305`): Theorem `\ref{2-var_rank generating}` (`(2.3)`) and
  `\eqref{rank_gen_function}` (`(2.4)`).
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Section 2: Theorem 2.3 and Rank Generating Function `(2.4)` -/

/-- **Theorem 2.3 (`(2.3)`)**: Two-variable $q$-series identity of Andrews. -/
theorem theorem_2_3 {c q z : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1)
    (hz : ∀ k : ℕ, 1 ≤ k → 1 - z * q ^ k ≠ 0) :
    (∑' n : ℕ, z ^ (n + 1) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
      z * ∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1) := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  set u : ℕ → ℂ := posDivSeq 1
  have hu_ne : ∀ k : ℕ, u k ≠ 0 := posDivSeq_ne_zero one_pos
  have hu_le : ∀ k : ℕ, ‖u k‖ ≤ 1 := norm_posDivSeq_le one_pos
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds 0) := tendsto_posDivSeq 1
  have hzq_ne : ∀ j : ℕ, (z * q) * q ^ j ≠ 1 := fun j h1 ↦ by
    rw [mul_assoc, ← pow_succ'] at h1; exact hz (j + 1) (by omega) (by rw [h1, sub_self])
  obtain ⟨Lzq, hLzq_pos, hLzq⟩ := exists_pos_le_norm_qPochhammer hq hzq_ne
  obtain ⟨Lcq, hLcq_pos, hLcq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hcq)
  have hL_tend :
      Filter.Tendsto
        (fun k : ℕ ↦ ∑' n : ℕ, (-z) ^ (n + 1) * TauCeti.qPochhammer (c / u k) q (n + 1) *
          (u k) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
          (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)))
        Filter.atTop
        (nhds (∑' n : ℕ, z ^ (n + 1) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ ↦
        (1 / (Lzq * Lcq)) * ((‖z‖ * (1 + ‖c‖)) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)))
      ((summable_pow_mul_tri (norm_nonneg q) hq (‖z‖ * (1 + ‖c‖)) (by positivity)).mul_left _)
      (fun n ↦ ?_) (Filter.Eventually.of_forall fun k n ↦ ?_)
    · have hprod_lim :
          Filter.Tendsto (fun k : ℕ ↦ TauCeti.qPochhammer (c / u k) q (n + 1) * (u k) ^ (n + 1))
            Filter.atTop (nhds ((-c) ^ (n + 1) * q ^ ((n + 1).choose 2))) := by
        have hcongr :
            (fun k : ℕ ↦ TauCeti.qPochhammer (c / u k) q (n + 1) * (u k) ^ (n + 1)) =
              fun k : ℕ ↦ ∏ j ∈ Finset.range (n + 1), (u k - c * q ^ j) := by
          ext k; exact qPochhammer_div_mul_pow (hu_ne k) (n + 1)
        rw [hcongr, ← prod_neg_mul_pow c q (n + 1)]
        exact tendsto_finsetProd _ fun j _ ↦ hu_tend.sub_const _
      have hterm_eq :
          (fun k : ℕ ↦ (-z) ^ (n + 1) * TauCeti.qPochhammer (c / u k) q (n + 1) *
              (u k) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
              (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
            fun k : ℕ ↦ (-z) ^ (n + 1) *
              (TauCeti.qPochhammer (c / u k) q (n + 1) * (u k) ^ (n + 1)) *
              q ^ ((n + 1) * (n + 2) / 2) /
              (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) := by
        ext k; ring
      have hlim_eq :
          (-z) ^ (n + 1) * ((-c) ^ (n + 1) * q ^ ((n + 1).choose 2)) *
              q ^ ((n + 1) * (n + 2) / 2) =
            z ^ (n + 1) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) := by
        calc (-z) ^ (n + 1) * ((-c) ^ (n + 1) * q ^ ((n + 1).choose 2)) *
                q ^ ((n + 1) * (n + 2) / 2)
            = ((-z) * (-c)) ^ (n + 1) *
                (q ^ ((n + 1).choose 2) * q ^ ((n + 1).choose 2 + (n + 1))) := by
              rw [mul_pow, choose_two_add_self (n + 1)]; ring
          _ = z ^ (n + 1) * c ^ (n + 1) * q ^ (2 * (n + 1).choose 2 + (n + 1)) := by
              rw [neg_mul_neg, mul_pow, ← pow_add,
                show (n + 1).choose 2 + ((n + 1).choose 2 + (n + 1)) =
                  2 * (n + 1).choose 2 + (n + 1) by omega]
          _ = z ^ (n + 1) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) := by
              rw [two_mul_choose_two_add_self (n + 1)]
      rw [hterm_eq, ← hlim_eq]
      exact (((tendsto_const_nhds.mul hprod_lim).mul_const _).div_const _)
    · rw [show (-z) ^ (n + 1) * TauCeti.qPochhammer (c / u k) q (n + 1) * (u k) ^ (n + 1) *
            q ^ ((n + 1) * (n + 2) / 2) /
            (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) =
          (-z) ^ (n + 1) * (∏ j ∈ Finset.range (n + 1), (u k - c * q ^ j)) *
            q ^ ((n + 1) * (n + 2) / 2) /
            (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) by
        rw [← qPochhammer_div_mul_pow (hu_ne k) (n + 1)]; ring]
      rw [norm_div, norm_mul, norm_mul, norm_mul (TauCeti.qPochhammer (z * q) q (n + 1)),
        norm_pow, norm_neg, norm_pow, norm_prod]
      have hprod_le :
          (∏ j ∈ Finset.range (n + 1), ‖u k - c * q ^ j‖) ≤ (1 + ‖c‖) ^ (n + 1) := by
        calc (∏ j ∈ Finset.range (n + 1), ‖u k - c * q ^ j‖)
            ≤ ∏ _j ∈ Finset.range (n + 1), (1 + ‖c‖) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
              have hqj : ‖q‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
              calc ‖u k - c * q ^ j‖ ≤ ‖u k‖ + ‖c * q ^ j‖ := norm_sub_le _ _
                _ = ‖u k‖ + ‖c‖ * ‖q‖ ^ j := by rw [norm_mul, norm_pow]
                _ ≤ 1 + ‖c‖ * 1 := by gcongr; exact hu_le k
                _ = 1 + ‖c‖ := by ring
          _ = (1 + ‖c‖) ^ (n + 1) := by simp
      calc _ ≤ (‖z‖ ^ (n + 1) * (1 + ‖c‖) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) /
              (Lzq * Lcq) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (by positivity))
              (mul_pos hLzq_pos hLcq_pos)
              (mul_le_mul (hLzq _) (hLcq _) hLcq_pos.le (norm_nonneg _))
        _ = _ := by rw [← mul_pow]; ring
  have hR_sum_tend :
      Filter.Tendsto
        (fun k : ℕ ↦ ∑' n : ℕ, TauCeti.qPochhammer (z * u k * q / c) q n * (c * q) ^ (n + 1) /
          TauCeti.qPochhammer (z * q) q (n + 1))
        Filter.atTop
        (nhds (∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1))) := by
    set Ez := Real.exp (‖z * q / c‖ / (1 - ‖q‖))
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ ↦ (Ez * ‖c * q‖ / Lzq) * ‖c * q‖ ^ n)
      ((summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left _) (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun k n ↦ ?_)
    · have hp : Filter.Tendsto (fun k : ℕ ↦ TauCeti.qPochhammer (z * u k * q / c) q n)
          Filter.atTop (nhds 1) := by
        simpa [show ∀ k, u k * (z * q / c) = z * u k * q / c by intro k; ring] using
          tendsto_qPochhammer_zero hu_tend (z * q / c) q n
      simpa using (hp.mul_const _).div_const _
    · rw [norm_div, norm_mul, norm_pow, pow_succ']
      have h1 : ‖TauCeti.qPochhammer (z * u k * q / c) q n‖ ≤ Ez :=
        norm_qPochhammer_le_exp_of_le hq (by
          rw [show z * u k * q / c = u k * (z * q / c) by ring, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hu_le k)) n
      calc _ ≤ (Ez * (‖c * q‖ * ‖c * q‖ ^ n)) / Lzq :=
            div_le_div₀ (by positivity) (by gcongr) hLzq_pos (hLzq _)
        _ = _ := by ring
  have hpref_tend : Filter.Tendsto (fun k : ℕ ↦ z * (c - u k) / c) Filter.atTop (nhds z) := by
    have h : Filter.Tendsto (fun k : ℕ ↦ z * (c - u k) / c) Filter.atTop
        (nhds (z * (c - 0) / c)) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hu_tend)).div_const c
    have hval : z * (c - 0) / c = z := by field_simp [hc0]; ring
    rwa [hval] at h
  exact tendsto_nhds_unique
    (hL_tend.congr fun k ↦ theorem_2_2 hq hcq hc0 (hu_ne k) hz)
    (hpref_tend.mul hR_sum_tend)

/-- Number $N(m, n)$ of integer partitions of $n$ with Dyson rank `partitionRank p = m`. -/
def rankCount (m : ℤ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : n.Partition ↦ partitionRank p = m).card

theorem rankCount_def :
    rankCount = fun m n ↦ (Finset.univ.filter fun p : n.Partition ↦ partitionRank p = m).card := by
  rfl

@[simp]
theorem rankCount_apply (m : ℤ) (n : ℕ) :
    rankCount m n = (Finset.univ.filter fun p : n.Partition ↦ partitionRank p = m).card := by
  rfl

/-- For `n < m.natAbs`, no partition of `n` has Dyson rank `m`, so `rankCount m n = 0`. -/
theorem rankCount_eq_zero_of_lt {m : ℤ} {n : ℕ} (h : n < m.natAbs) : rankCount m n = 0 := by
  rw [rankCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hL : p.largestPart ≤ n := Nat.Partition.largestPart_le p
  have hC : p.parts.card ≤ n := p.card_parts_le
  have hr : (partitionRank p).natAbs ≤ n := by rw [partitionRank_apply]; omega
  omega

private noncomputable def rankTupleEquiv :
    (Σ L : ℕ, (Fin (L + 1) → ℕ)) ≃ (Σ m : ℕ, (m + 1).Partition) :=
  let φ₁ : (Σ L : ℕ, (Fin (L + 1) → ℕ)) → {x : (n : ℕ) × n.Partition // 0 < x.1} :=
    fun ⟨L, k⟩ ↦
      let κ : Fin (L + 1) → ℕ := fun i ↦ if i = Fin.last L then k i + 1 else k i
      let x := (equivLargestPartEq L).symm ⟨κ, by simp [κ]⟩
      ⟨⟨x.1, x.2.1⟩, by
        have hx1 : x.1 = tupleWeight L κ := by simp only [x, equivLargestPartEq_symm_fst]
        rw [hx1, tupleWeight_apply]
        have hpos : 0 < ((Fin.last L).1 + 1) * κ (Fin.last L) := by simp [κ]
        exact hpos.trans_le
          (Finset.single_le_sum (f := fun i : Fin (L + 1) ↦ (i.1 + 1) * κ i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last L)))⟩
  let φ₂ : (Σ m : ℕ, (m + 1).Partition) → {x : (n : ℕ) × n.Partition // 0 < x.1} :=
    fun ⟨m, p⟩ ↦ ⟨⟨m + 1, p⟩, Nat.succ_pos m⟩
  have h1 : Function.Bijective φ₁ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨L₁, k₁⟩ ⟨L₂, k₂⟩ h
      have hp :
          ((equivLargestPartEq L₁).symm ⟨fun i ↦ if i = Fin.last L₁ then k₁ i + 1 else k₁ i,
              by simp⟩).2.1.parts =
            ((equivLargestPartEq L₂).symm ⟨fun i ↦ if i = Fin.last L₂ then k₂ i + 1 else k₂ i,
              by simp⟩).2.1.parts := by
        have h' := congrArg (fun x ↦ x.1.2.parts) h; simpa [φ₁] using h'
      have hL : L₁ = L₂ := by
        have h1' :
            ((equivLargestPartEq L₁).symm ⟨fun i ↦ if i = Fin.last L₁ then k₁ i + 1 else k₁ i,
              by simp⟩).2.1.largestPart = L₁ + 1 := ((equivLargestPartEq L₁).symm _).2.2
        have h2' :
            ((equivLargestPartEq L₂).symm ⟨fun i ↦ if i = Fin.last L₂ then k₂ i + 1 else k₂ i,
              by simp⟩).2.1.largestPart = L₂ + 1 := ((equivLargestPartEq L₂).symm _).2.2
        have hp_eq : ∀ {a b : ℕ} {pa : a.Partition} {pb : b.Partition},
            pa.parts = pb.parts → pa.largestPart = pb.largestPart := by
          intro a b pa pb hab; simp only [Nat.Partition.largestPart_def, hab]
        have := hp_eq hp; omega
      subst hL
      congr 1; funext i
      have hc := congrArg (fun s : Multiset ℕ ↦ s.count (i.1 + 1)) hp
      simp only [equivLargestPartEq_symm_snd_parts, count_parts_partitionOfTuple] at hc
      split_ifs at hc <;> omega
    · rintro ⟨⟨n, p⟩, hn⟩
      have hLp : 1 ≤ p.largestPart := Nat.Partition.largestPart_pos hn p
      set L := p.largestPart - 1
      have hL : p.largestPart = L + 1 := (Nat.sub_add_cancel hLp).symm
      set κ := (equivLargestPartEq L ⟨n, ⟨p, hL⟩⟩).1
      have hκ_last : 1 ≤ κ (Fin.last L) := (equivLargestPartEq L ⟨n, ⟨p, hL⟩⟩).2
      let k : Fin (L + 1) → ℕ := fun i ↦ if i = Fin.last L then κ i - 1 else κ i
      refine ⟨⟨L, k⟩, ?_⟩
      have heq_sub :
          (⟨fun i : Fin (L + 1) ↦ if i = Fin.last L then k i + 1 else k i, by simp⟩ :
            {κ' : Fin (L + 1) → ℕ // 1 ≤ κ' (Fin.last L)}) =
            equivLargestPartEq L ⟨n, ⟨p, hL⟩⟩ := by
        apply Subtype.ext; funext i; dsimp only [k]; split_ifs with hi
        · exact Nat.sub_add_cancel (hi ▸ hκ_last)
        · rfl
      have hsymm := congrArg (equivLargestPartEq L).symm heq_sub
      rw [Equiv.symm_apply_apply] at hsymm
      apply Subtype.ext
      change (⟨((equivLargestPartEq L).symm _).1, ((equivLargestPartEq L).symm _).2.1⟩ :
        (m : ℕ) × m.Partition) = ⟨n, p⟩
      rw [hsymm]
  have h2 : Function.Bijective φ₂ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨m₁, p₁⟩ ⟨m₂, p₂⟩ h
      simp only [φ₂, Subtype.mk.injEq, Sigma.mk.injEq] at h
      obtain ⟨hm, hp⟩ := h
      obtain rfl : m₁ = m₂ := Nat.succ.inj hm
      simp only [heq_eq_eq] at hp; subst hp; rfl
    · rintro ⟨⟨n, p⟩, hn⟩
      rcases n with _ | m
      · exact absurd hn (lt_irrefl 0)
      · exact ⟨⟨m, p⟩, rfl⟩
  (Equiv.ofBijective φ₁ h1).trans (Equiv.ofBijective φ₂ h2).symm

private def rankTerm (q z : ℂ) (L : ℕ) (i : Fin (L + 1)) (k : ℕ) : ℂ :=
  if i = Fin.last L then z ^ k * q ^ ((L + 1) * (k + 1)) else z ^ k * q ^ ((i.1 + 1) * k)

private noncomputable def rankG (q z : ℂ) (s : Σ L : ℕ, (Fin (L + 1) → ℕ)) : ℂ :=
  z ^ (-(s.1 : ℤ)) * ∏ i : Fin (s.1 + 1), rankTerm q z s.1 i (s.2 i)

private lemma rankTerm_summable_norm {q z : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) : Summable fun k : ℕ ↦ ‖rankTerm q z L i k‖ := by
  have hzq_i : ‖z‖ * ‖q‖ ^ (i.1 + 1) < 1 := by
    rw [pow_succ', ← mul_assoc, ← norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg (z * q))
      (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hzq
  dsimp only [rankTerm]; split_ifs with hi
  · subst hi; simp only [Fin.val_last] at hzq_i
    have h1 : (fun k : ℕ ↦ ‖z ^ k * q ^ ((L + 1) * (k + 1))‖) =
        fun k : ℕ ↦ ‖q‖ ^ (L + 1) * (‖z‖ * ‖q‖ ^ (L + 1)) ^ k := by
      ext k; rw [norm_mul, norm_pow, norm_pow, mul_pow, pow_mul, pow_succ']; ring
    rw [h1]; exact (summable_geometric_of_lt_one (by positivity) hzq_i).mul_left _
  · have h1 : (fun k : ℕ ↦ ‖z ^ k * q ^ ((i.1 + 1) * k)‖) =
        fun k : ℕ ↦ (‖z‖ * ‖q‖ ^ (i.1 + 1)) ^ k := by
      ext k; rw [norm_mul, norm_pow, norm_pow, mul_pow, pow_mul]
    rw [h1]; exact summable_geometric_of_lt_one (by positivity) hzq_i

private lemma rankTerm_tsum {q z : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) :
    (∑' k : ℕ, rankTerm q z L i k) =
      if i = Fin.last L then q ^ (L + 1) / (1 - z * q ^ (L + 1))
      else 1 / (1 - z * q ^ (i.1 + 1)) := by
  have hzq_i : ‖z * q ^ (i.1 + 1)‖ < 1 := by
    rw [pow_succ', ← mul_assoc]; exact norm_mul_pow_lt_one hq hzq i.1
  dsimp only [rankTerm]; split_ifs with hi
  · subst hi; simp only [Fin.val_last] at hzq_i
    have h1 : (fun k : ℕ ↦ z ^ k * q ^ ((L + 1) * (k + 1))) =
        fun k : ℕ ↦ q ^ (L + 1) * (z * q ^ (L + 1)) ^ k := by
      ext k; rw [mul_pow, pow_mul, pow_succ']; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_norm_lt_one hzq_i, div_eq_mul_inv]
  · have h1 : (fun k : ℕ ↦ z ^ k * q ^ ((i.1 + 1) * k)) =
        fun k : ℕ ↦ (z * q ^ (i.1 + 1)) ^ k := by
      ext k; rw [mul_pow, pow_mul]
    rw [h1, tsum_geometric_of_norm_lt_one hzq_i, one_div]

private lemma rank_L_eq {q z : ℂ} (hq : ‖q‖ < 1) (hz0 : z ≠ 0) (hzq : ‖z * q‖ < 1) (L : ℕ) :
    z * (q / z) ^ (L + 1) / TauCeti.qPochhammer (z * q) q (L + 1) =
      ∑' k : Fin (L + 1) → ℕ, rankG q z ⟨L, k⟩ := by
  simp only [rankG]
  rw [tsum_mul_left, ← TauCeti.prod_tsum_of_summable_norm (rankTerm_summable_norm hq hzq L)]
  have hprod :
      (∏ i : Fin (L + 1), ∑' k : ℕ, rankTerm q z L i k) =
        q ^ (L + 1) / TauCeti.qPochhammer (z * q) q (L + 1) := by
    rw [Finset.prod_congr rfl fun i _ ↦ rankTerm_tsum hq hzq L i, Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc]
    have hsplit :
        (∏ i : Fin L, 1 / (1 - z * q ^ (i.1 + 1))) * (q ^ (L + 1) / (1 - z * q ^ (L + 1))) =
          q ^ (L + 1) / ∏ i : Fin (L + 1), (1 - z * q ^ (i.1 + 1)) := by
      rw [Fin.prod_univ_castSucc, Finset.prod_div_distrib, Finset.prod_const_one,
        div_mul_div_comm, one_mul]
      simp only [Fin.val_castSucc, Fin.val_last]
    have hden :
        (∏ k ∈ Finset.range (L + 1), (1 - z * q ^ (k + 1))) =
          ∏ k ∈ Finset.range (L + 1), (1 - z * q * q ^ k) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [mul_assoc, ← pow_succ']
    rw [hsplit, TauCeti.qPochhammer_def,
      Fin.prod_univ_eq_prod_range (fun k ↦ 1 - z * q ^ (k + 1)) (L + 1), hden]
  rw [hprod, zpow_neg, zpow_natCast, div_pow]
  field_simp [hz0]; ring

private lemma rankG_summable {q z : ℂ} (hq : ‖q‖ < 1) (hz0 : z ≠ 0) (hqz : ‖q / z‖ < 1)
    (hzq : ‖z * q‖ < 1) : Summable (rankG q z) := by
  have hzq_norm_ne : ∀ k : ℕ, ((‖z‖ * ‖q‖ : ℝ) : ℂ) * (‖q‖ : ℂ) ^ k ≠ 1 := by
    intro k hk
    have hnorm := congrArg norm hk
    simp only [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg q)),
      Real.norm_of_nonneg (norm_nonneg q), norm_one] at hnorm
    have hle : ‖z‖ * ‖q‖ * ‖q‖ ^ k ≤ ‖z * q‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
    linarith
  obtain ⟨Lzq', hLzq'_pos, hLzq'⟩ := exists_pos_le_norm_qPochhammer (by simpa using hq) hzq_norm_ne
  refine Summable.of_norm ?_
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun L ↦ ?_, ?_⟩
  · exact ((TauCeti.summable_norm_prod_of_summable_norm (rankTerm_summable_norm hq hzq L)).mul_left
      ‖z ^ (-(L : ℤ))‖).congr fun k ↦ by simp [rankG, norm_prod]
  · have hL_eq_norm : ∀ L : ℕ,
        (∑' k : Fin (L + 1) → ℕ, ‖rankG q z ⟨L, k⟩‖) ≤
          (‖z‖ * ‖q / z‖ / Lzq') * ‖q / z‖ ^ L := fun L ↦ by
      have hnorm_eq : (∑' k : Fin (L + 1) → ℕ, ‖rankG q z ⟨L, k⟩‖) =
          ‖z ^ (-(L : ℤ))‖ * ∏ i : Fin (L + 1), ∑' k : ℕ, ‖rankTerm q z L i k‖ := by
        have h1 : (fun k : Fin (L + 1) → ℕ ↦ ‖rankG q z ⟨L, k⟩‖) =
            fun k ↦ ‖z ^ (-(L : ℤ))‖ * ∏ i : Fin (L + 1), ‖rankTerm q z L i (k i)‖ := by
          ext k; simp [rankG, norm_prod]
        rw [h1, tsum_mul_left,
          ← TauCeti.prod_tsum_of_summable_norm (fun i ↦ (rankTerm_summable_norm hq hzq L i).norm)]
      have hi_tsum : ∀ i : Fin (L + 1),
          (∑' k : ℕ, ‖rankTerm q z L i k‖) =
            if i = Fin.last L then ‖q‖ ^ (L + 1) / (1 - ‖z‖ * ‖q‖ ^ (L + 1))
            else 1 / (1 - ‖z‖ * ‖q‖ ^ (i.1 + 1)) := fun i ↦ by
        have hzq_i : ‖z‖ * ‖q‖ ^ (i.1 + 1) < 1 := by
          rw [pow_succ', ← mul_assoc, ← norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg (z * q))
            (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hzq
        dsimp only [rankTerm]; split_ifs with hi
        · subst hi; simp only [Fin.val_last] at hzq_i
          have h1 : (fun k : ℕ ↦ ‖z ^ k * q ^ ((L + 1) * (k + 1))‖) =
              fun k : ℕ ↦ ‖q‖ ^ (L + 1) * (‖z‖ * ‖q‖ ^ (L + 1)) ^ k := by
            ext k; rw [norm_mul, norm_pow, norm_pow, mul_pow, pow_mul, pow_succ']; ring
          rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hzq_i, div_eq_mul_inv]
        · have h1 : (fun k : ℕ ↦ ‖z ^ k * q ^ ((i.1 + 1) * k)‖) =
              fun k : ℕ ↦ (‖z‖ * ‖q‖ ^ (i.1 + 1)) ^ k := by
            ext k; rw [norm_mul, norm_pow, norm_pow, mul_pow, pow_mul]
          rw [h1, tsum_geometric_of_lt_one (by positivity) hzq_i, one_div]
      have hprod_norm :
          (∏ i : Fin (L + 1), ∑' k : ℕ, ‖rankTerm q z L i k‖) =
            ‖q‖ ^ (L + 1) / ∏ i : Fin (L + 1), (1 - ‖z‖ * ‖q‖ ^ (i.1 + 1)) := by
        rw [Finset.prod_congr rfl fun i _ ↦ hi_tsum i, Fin.prod_univ_castSucc]
        simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc]
        rw [Fin.prod_univ_castSucc, Finset.prod_div_distrib, Finset.prod_const_one,
          div_mul_div_comm, one_mul]
        simp only [Fin.val_castSucc, Fin.val_last]
      have hpoch_ge : Lzq' ≤ ∏ i : Fin (L + 1), (1 - ‖z‖ * ‖q‖ ^ (i.1 + 1)) := by
        have heq_norm :
            ‖TauCeti.qPochhammer ((‖z‖ * ‖q‖ : ℝ) : ℂ) (‖q‖ : ℂ) (L + 1)‖ =
              ∏ i : Fin (L + 1), (1 - ‖z‖ * ‖q‖ ^ (i.1 + 1)) := by
          rw [TauCeti.qPochhammer_def, norm_prod,
            Fin.prod_univ_eq_prod_range (fun k ↦ 1 - ‖z‖ * ‖q‖ ^ (k + 1)) (L + 1)]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hle : ‖z‖ * ‖q‖ ^ (i + 1) ≤ 1 := by
            rw [pow_succ', ← mul_assoc, ← norm_mul]
            exact ((mul_le_of_le_one_right (norm_nonneg (z * q))
              (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hzq).le
          rw [show (1 : ℂ) - ((‖z‖ * ‖q‖ : ℝ) : ℂ) * (‖q‖ : ℂ) ^ i =
              ((1 - ‖z‖ * ‖q‖ ^ (i + 1) : ℝ) : ℂ) by push_cast; rw [pow_succ']; ring,
            Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hle)]
        exact heq_norm ▸ hLzq' (L + 1)
      rw [hnorm_eq, hprod_norm, norm_zpow, zpow_neg, zpow_natCast]
      have hpow_eq : (‖z‖ ^ L)⁻¹ * ‖q‖ ^ (L + 1) = ‖z‖ * ‖q / z‖ * ‖q / z‖ ^ L := by
        rw [mul_assoc ‖z‖, ← pow_succ', norm_div, div_pow]
        have hz_norm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
        field_simp [hz_norm_ne]; ring
      calc (‖z‖ ^ L)⁻¹ * (‖q‖ ^ (L + 1) / ∏ i : Fin (L + 1), (1 - ‖z‖ * ‖q‖ ^ (i.1 + 1)))
          = ((‖z‖ ^ L)⁻¹ * ‖q‖ ^ (L + 1)) /
              ∏ i : Fin (L + 1), (1 - ‖z‖ * ‖q‖ ^ (i.1 + 1)) := by ring
        _ ≤ (‖z‖ * ‖q / z‖ * ‖q / z‖ ^ L) / Lzq' := by
            rw [hpow_eq]; exact div_le_div_of_nonneg_left (by positivity) hLzq'_pos hpoch_ge
        _ = _ := by ring
    exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hL_eq_norm
      ((summable_geometric_of_lt_one (norm_nonneg _) hqz).mul_left _)

private lemma rankG_partition_term {q z : ℂ} (hz0 : z ≠ 0) {m : ℕ} (p : (m + 1).Partition) :
    rankG q z (rankTupleEquiv.symm ⟨m, p⟩) = z ^ (partitionRank p.conjugate) * q ^ (m + 1) := by
  have hLp : 1 ≤ p.largestPart := Nat.Partition.largestPart_pos (Nat.succ_pos m) p
  set L := p.largestPart - 1
  have hL : p.largestPart = L + 1 := (Nat.sub_add_cancel hLp).symm
  let k : Fin (L + 1) → ℕ := fun i ↦
    if i = Fin.last L then partMult p (i.1 + 1) - 1 else partMult p (i.1 + 1)
  have hpm_last : 1 ≤ partMult p (L + 1) := by
    have hmem := Nat.Partition.largestPart_mem_parts (Nat.succ_pos m) p
    rw [hL] at hmem; exact partMult_pos_iff.mpr hmem
  have hcm : rankTupleEquiv.symm ⟨m, p⟩ = ⟨L, k⟩ := by
    rw [Equiv.symm_apply_eq]
    dsimp only [rankTupleEquiv, Equiv.trans_apply]
    rw [Equiv.eq_symm_apply]
    apply Subtype.ext
    have hk_eq :
        (⟨fun i : Fin (L + 1) ↦ if i = Fin.last L then k i + 1 else k i, by simp⟩ :
          {κ : Fin (L + 1) → ℕ // 1 ≤ κ (Fin.last L)}) =
          equivLargestPartEq L ⟨m + 1, ⟨p, hL⟩⟩ := by
      ext i; dsimp only [k]; split_ifs with hi
      · subst hi
        dsimp
        simp only [Fin.val_last, equivLargestPartEq_apply_val]
        exact Nat.sub_add_cancel hpm_last
      · rw [equivLargestPartEq_apply_val]
    have hx_eq := congrArg (equivLargestPartEq L).symm hk_eq
    rw [Equiv.symm_apply_apply] at hx_eq
    change (⟨m + 1, p⟩ : (n : ℕ) × n.Partition) =
      ⟨((equivLargestPartEq L).symm _).1, ((equivLargestPartEq L).symm _).2.1⟩
    rw [hx_eq]
  rw [hcm]
  dsimp only [rankG]
  have hprod_f :
      (∏ i : Fin (L + 1), rankTerm q z L i (k i)) =
        z ^ (∑ i : Fin (L + 1), k i) * q ^ (m + 1) := by
    have hsplit : ∀ i : Fin (L + 1),
        rankTerm q z L i (k i) =
          z ^ (k i) * q ^ ((i.1 + 1) * partMult p (i.1 + 1)) := fun i ↦ by
      dsimp only [rankTerm, k]; split_ifs with hi
      · subst hi; simp only [Fin.val_last]; rw [Nat.sub_add_cancel hpm_last]
      · rfl
    rw [Finset.prod_congr rfl fun i _ ↦ hsplit i, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    congr 2
    have hIcc :
        (∑ i : Fin (L + 1), (i.1 + 1) * partMult p (i.1 + 1)) =
          ∑ j ∈ Finset.Icc 1 (L + 1), j * partMult p j := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (j + 1) * partMult p (j + 1)) (L + 1),
        ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp [add_comm]
    rw [hIcc, sum_mul_partMult_Icc p (by omega)]
  have hsum_k : (∑ i : Fin (L + 1), k i) + 1 = p.parts.card := by
    rw [Fin.sum_univ_castSucc]
    have hlast : k (Fin.last L) = partMult p (L + 1) - 1 := by
      simp only [k, ↓reduceIte, Fin.val_last]
    have hcs : ∀ j : Fin L, k j.castSucc = partMult p (j.1 + 1) := fun j ↦ by
      simp only [k, Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc]
    have hpm_split : (∑ i : Fin (L + 1), partMult p (i.1 + 1)) =
        (∑ j : Fin L, partMult p (j.1 + 1)) + partMult p (L + 1) := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hIcc :
        (∑ j ∈ Finset.range (L + 1), partMult p (j + 1)) =
          ∑ j ∈ Finset.Icc 1 (L + 1), partMult p j := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]; simp [add_comm]
    rw [Finset.sum_congr rfl fun j _ ↦ hcs j, hlast, add_assoc,
      Nat.sub_add_cancel hpm_last, ← hpm_split,
      Fin.sum_univ_eq_sum_range (fun j ↦ partMult p (j + 1)) (L + 1),
      hIcc, sum_partMult_Icc p (by omega)]
  have hrank :
      ((∑ i : Fin (L + 1), k i : ℕ) : ℤ) - (L : ℤ) = partitionRank p.conjugate := by
    rw [partitionRank_conjugate, partitionRank_apply]
    omega
  rw [hprod_f, ← mul_assoc, ← zpow_natCast z, ← zpow_add₀ hz0,
    show -(L : ℤ) + ((∑ i : Fin (L + 1), k i : ℕ) : ℤ) =
      ((∑ i : Fin (L + 1), k i : ℕ) : ℤ) - (L : ℤ) by ring,
    hrank]

private lemma rank_gen_function_part1 {q z : ℂ} (hq : ‖q‖ < 1) (hz0 : z ≠ 0) (hqz : ‖q / z‖ < 1)
    (hzq_ne : ∀ k : ℕ, 1 ≤ k → 1 - z * q ^ k ≠ 0) :
    (∑' n : ℕ, q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (z⁻¹ * q) q (n + 1))) =
      ∑' n : ℕ, z * (q / z) ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1) := by
  have hczq : ‖z⁻¹ * q‖ < 1 := by simpa [div_eq_inv_mul] using hqz
  have h23 := theorem_2_3 (c := z⁻¹) (q := q) (z := z) hq hczq hzq_ne
  have hL :
      (∑' n : ℕ, z ^ (n + 1) * (z⁻¹) ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (z⁻¹ * q) q (n + 1))) =
        ∑' n : ℕ, q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (z⁻¹ * q) q (n + 1)) := by
    refine tsum_congr fun n ↦ ?_
    rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow, one_mul]
  have hR :
      z * (∑' n : ℕ, (z⁻¹ * q) ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1)) =
        ∑' n : ℕ, z * (q / z) ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [div_eq_inv_mul, div_eq_mul_inv]; ring
  rw [hL, hR] at h23; exact h23

/-- **Equation `(2.4)`**: Generating function for Dyson's rank `rankCount`. -/
theorem rank_gen_function {q z : ℂ} (hq : ‖q‖ < 1) (hz0 : z ≠ 0) (hqz : ‖q / z‖ < 1)
    (hzq_ne : ∀ k : ℕ, 1 ≤ k → 1 - z * q ^ k ≠ 0) :
    ((∑' n : ℕ, q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (z⁻¹ * q) q (n + 1))) =
      ∑' n : ℕ, z * (q / z) ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1)) ∧
    (‖z * q‖ < 1 →
      (∑' n : ℕ, q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (z⁻¹ * q) q (n + 1))) =
        ∑' n : ℕ, (∑' m : ℤ, (rankCount m (n + 1) : ℂ) * z ^ m) * q ^ (n + 1)) := by
  have hpart1 := rank_gen_function_part1 hq hz0 hqz hzq_ne
  refine ⟨hpart1, fun hzq ↦ ?_⟩
  rw [hpart1]
  have hG_sum := rankG_summable hq hz0 hqz hzq
  calc (∑' L : ℕ, z * (q / z) ^ (L + 1) / TauCeti.qPochhammer (z * q) q (L + 1))
      = ∑' s : (Σ L : ℕ, (Fin (L + 1) → ℕ)), rankG q z s := by
        rw [tsum_congr (rank_L_eq hq hz0 hzq)]
        exact (hG_sum.tsum_sigma' fun _ ↦ hG_sum.comp_injective sigma_mk_injective).symm
    _ = ∑' t : (Σ m : ℕ, (m + 1).Partition), rankG q z (rankTupleEquiv.symm t) :=
        (Equiv.tsum_eq rankTupleEquiv.symm _).symm
    _ = ∑' m : ℕ, ∑' p : (m + 1).Partition, rankG q z (rankTupleEquiv.symm ⟨m, p⟩) :=
        (rankTupleEquiv.symm.summable_iff.mpr hG_sum).tsum_sigma' fun _ ↦ Summable.of_finite
    _ = ∑' m : ℕ, (∑' r : ℤ, (rankCount r (m + 1) : ℂ) * z ^ r) * q ^ (m + 1) := by
        refine tsum_congr fun m ↦ ?_
        rw [tsum_fintype,
          Finset.sum_congr rfl fun p _ ↦ rankG_partition_term hz0 p, ← Finset.sum_mul]
        congr 1
        have hconj_sum :
            (∑ p : (m + 1).Partition, z ^ partitionRank p.conjugate) =
              ∑ p : (m + 1).Partition, z ^ partitionRank p :=
          Equiv.sum_comp (Equiv.mk Nat.Partition.conjugate Nat.Partition.conjugate
            conjugate_conjugate conjugate_conjugate) (fun p ↦ z ^ partitionRank p)
        rw [hconj_sum]
        have htsum_fin :
            (∑' r : ℤ, (rankCount r (m + 1) : ℂ) * z ^ r) =
              ∑ r ∈ Finset.Icc (-(m + 1 : ℤ)) (m + 1 : ℤ), (rankCount r (m + 1) : ℂ) * z ^ r := by
          refine tsum_eq_sum fun r hr ↦ ?_
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr
          have hlt : m + 1 < r.natAbs := by omega
          rw [rankCount_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
        rw [htsum_fin]
        have hmaps : ∀ p ∈ (Finset.univ : Finset (m + 1).Partition),
            partitionRank p ∈ Finset.Icc (-(m + 1 : ℤ)) (m + 1 : ℤ) := by
          intro p _
          have hL : p.largestPart ≤ m + 1 := Nat.Partition.largestPart_le p
          have hC : p.parts.card ≤ m + 1 := p.card_parts_le
          rw [Finset.mem_Icc, partitionRank_apply]; omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps fun p ↦ z ^ partitionRank p]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
          Finset.sum_const, nsmul_eq_mul, rankCount_apply]

end Papers.arxiv_2011_07767
