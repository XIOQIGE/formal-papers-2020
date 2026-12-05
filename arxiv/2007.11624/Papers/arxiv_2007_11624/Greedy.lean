module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Meister, Simon C. Benjamin, Earl T.
   Campbell, "Tailoring Term Truncations for Electronic Structure Calculations Using a Linear
   Combination of Unitaries", arXiv:2007.11624, https://arxiv.org/abs/2007.11624, DOI:
   https://doi.org/10.22331/q-2022-02-02-637. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_11624.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Greedy Insertion Strategy and Uniform-Weight Optimality (`arXiv:2007.11624`)

This module formalizes Section 2.5 ("Insertion strategy", `eq:insert_condition`,
`main.tex:252–258`), the uniform-weight equivalence observation in Section 3 (`main.tex:261`), and
the worst-case uniform-weight optimality claim in Lemma 8 (`main.tex:1184`) of Meister, Benjamin,
and Campbell (`arXiv:2007.11624`):

- Exact gain formula `LCUHamiltonian.insertionGain` (`eq:insert_condition`, `main.tex:255`),
  matching both the finite difference `ε_{L_vec} - ε_{L_vec + e_k}` and the infinite series.
- Deterministic greedy insertion algorithm `LCUHamiltonian.greedyTruncation`.
- Uniform-weight equivalence (`greedyTruncation_uniform_eq_full`, `main.tex:261`): for equal
  weights `α_ℓ = c`, the greedy algorithm reproduces `Truncation.full L n` at cost `n * L`.
- Uniform-weight global optimality (`errorBound_full_le_of_uniform`, `main.tex:1184`): for equal
  weights `α_ℓ = c`, `Truncation.full L n` globally minimizes `errorBound` among all truncations
  of cost `≤ n * L`.
-/

public section

namespace Papers.arxiv_2007_11624

open scoped BigOperators

section GreedyInsertion

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable {L : ℕ}

/-- **Insertion gain (`eq:insert_condition`, `main.tex:255`)**:
exact increase in `s_{L_vec}(t)` (and exact decrease in `ε_{L_vec}` at `t = t_∞`) obtained by
incrementing `L_{k+1}` (0-based `τ.entry k`) by `1`, or `0` if `τ.entry k = L`. -/
noncomputable def LCUHamiltonian.insertionGain (H : LCUHamiltonian ℋ L) (τ : Truncation L)
    (t : ℝ) (k : ℕ) : ℝ :=
  if hk : τ.entry k < L then
    ∑ ν ∈ Finset.Icc (k + 1) (τ.inc k hk).activeOrder,
      (t ^ ν / (ν.factorial : ℝ)) * H.coeff ⟨τ.entry k, hk⟩ *
        ∏ j ∈ (Finset.range ν).erase k, H.partialWeight (τ.entry j)
  else 0

/-- If `τ.entry m = 0`, then `τ.activeOrder ≤ m`. -/
theorem Truncation.activeOrder_le_of_entry_eq_zero {τ : Truncation L} {m : ℕ}
    (hm : τ.entry m = 0) : τ.activeOrder ≤ m := by
  by_contra hlt
  push Not at hlt
  have hpos := τ.pos_of_lt_activeOrder hlt
  omega

/-- Incrementing `τ` at `k` never decreases `activeOrder`. -/
theorem Truncation.activeOrder_le_inc (τ : Truncation L) (k : ℕ) (hk : τ.entry k < L) :
    τ.activeOrder ≤ (τ.inc k hk).activeOrder := by
  by_contra hlt
  push Not at hlt
  have h0 := (τ.inc k hk).entry_activeOrder
  rw [τ.inc_entry] at h0
  have hpos := τ.pos_of_lt_activeOrder hlt
  omega

/-- **Exact gain identity for Eq. (17) (`eq:insert_condition`, `main.tex:253–256`)**:
incrementing `τ.entry k` by `1` increases `s_{L_vec}(t)` by `H.insertionGain τ t k`. -/
theorem LCUHamiltonian.normConst_inc_sub_eq_insertionGain (H : LCUHamiltonian ℋ L)
    (τ : Truncation L) (t : ℝ) (k : ℕ) (hk : τ.entry k < L) :
    H.normConst (τ.inc k hk) t - H.normConst τ t = H.insertionGain τ t k := by
  set M := (τ.inc k hk).activeOrder
  have hle : τ.activeOrder ≤ M := τ.activeOrder_le_inc k hk
  rw [H.normConst_eq_sum_range (τ.inc k hk) t le_rfl, H.normConst_eq_sum_range τ t hle]
  unfold LCUHamiltonian.insertionGain
  simp only [hk, dite_true]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ ν ∈ Finset.range (M + 1),
      (t ^ ν / (ν.factorial : ℝ)) * H.weightProd (τ.inc k hk) ν -
        (t ^ ν / (ν.factorial : ℝ)) * H.weightProd τ ν =
      if k + 1 ≤ ν then
        (t ^ ν / (ν.factorial : ℝ)) * H.coeff ⟨τ.entry k, hk⟩ *
          ∏ j ∈ (Finset.range ν).erase k, H.partialWeight (τ.entry j)
      else 0 := fun ν _ ↦ by
    by_cases hkn : k + 1 ≤ ν
    · simp only [hkn, ite_true]
      have hk_mem : k ∈ Finset.range ν := Finset.mem_range.mpr (by omega)
      rw [← mul_sub, H.weightProd_eq, H.weightProd_eq,
        ← Finset.mul_prod_erase (Finset.range ν) _ hk_mem,
        ← Finset.mul_prod_erase (Finset.range ν) _ hk_mem]
      have hprod_eq : ∏ j ∈ (Finset.range ν).erase k, H.partialWeight ((τ.inc k hk).entry j) =
          ∏ j ∈ (Finset.range ν).erase k, H.partialWeight (τ.entry j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : k ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp only [τ.inc_entry, hne, ite_false, add_zero]
      rw [hprod_eq, ← sub_mul, τ.inc_entry]
      simp only [ite_true]
      rw [H.partialWeight_succ hk, add_sub_cancel_left]
      ring
    · simp only [hkn, ite_false]
      have hwp : H.weightProd (τ.inc k hk) ν = H.weightProd τ ν := by
        rw [H.weightProd_eq, H.weightProd_eq]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hlt : j < ν := Finset.mem_range.mp hj
        have hne : k ≠ j := by omega
        simp only [τ.inc_entry, hne, ite_false, add_zero]
      rw [hwp, sub_self]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext ν
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

/-- Exact error-bound decrease from Eq. (17):
`ε_{L_vec} - ε_{L_vec + e_k} = H.insertionGain τ t_∞ k`. -/
theorem LCUHamiltonian.errorBound_sub_inc_eq_insertionGain (H : LCUHamiltonian ℋ L)
    (τ : Truncation L) (k : ℕ) (hk : τ.entry k < L) :
    H.errorBound τ - H.errorBound (τ.inc k hk) = H.insertionGain τ H.timeStepInfty k := by
  rw [H.errorBound_eq, H.errorBound_eq]
  linarith [H.normConst_inc_sub_eq_insertionGain τ H.timeStepInfty k hk]

/-- Infinite-series form of `insertionGain` matching `eq:insert_condition` (`main.tex:255`). -/
theorem LCUHamiltonian.insertionGain_eq_tsum (H : LCUHamiltonian ℋ L) (τ : Truncation L)
    (t : ℝ) (k : ℕ) (hk : τ.entry k < L) :
    H.insertionGain τ t k =
      ∑' ν : ℕ, if k + 1 ≤ ν then
        (t ^ ν / (ν.factorial : ℝ)) * H.coeff ⟨τ.entry k, hk⟩ *
          ∏ j ∈ (Finset.range ν).erase k, H.partialWeight (τ.entry j)
      else 0 := by
  set M := (τ.inc k hk).activeOrder
  rw [tsum_eq_sum (s := Finset.Icc (k + 1) M)]
  · unfold LCUHamiltonian.insertionGain
    simp only [hk, dite_true]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    simp [(Finset.mem_Icc.mp hν).1]
  · intro ν hν
    by_cases hkn : k + 1 ≤ ν
    · simp only [hkn, ite_true]
      have hgt : M < ν := by
        simp only [Finset.mem_Icc] at hν
        omega
      have hM_ne : M ≠ k := by
        intro heq
        have h0 : (τ.inc k hk).entry M = 0 := (τ.inc k hk).entry_activeOrder
        simp only [heq, τ.inc_entry, ite_true] at h0
        omega
      have hM_mem : M ∈ (Finset.range ν).erase k :=
        Finset.mem_erase.mpr ⟨hM_ne, Finset.mem_range.mpr hgt⟩
      have hτM : τ.entry M = 0 := by
        have h0 : (τ.inc k hk).entry M = 0 := (τ.inc k hk).entry_activeOrder
        simp only [τ.inc_entry, hM_ne.symm, ite_false, add_zero] at h0
        exact h0
      have hprod0 : ∏ j ∈ (Finset.range ν).erase k, H.partialWeight (τ.entry j) = 0 :=
        Finset.prod_eq_zero hM_mem (by simp [hτM])
      rw [hprod0, mul_zero]
    · simp [hkn]

/-- `insertionGain` is nonnegative whenever `t ≥ 0`. -/
theorem LCUHamiltonian.insertionGain_nonneg (H : LCUHamiltonian ℋ L) (τ : Truncation L)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ H.insertionGain τ t k := by
  unfold LCUHamiltonian.insertionGain
  split_ifs with hk
  · refine Finset.sum_nonneg fun ν _ ↦ mul_nonneg
      (mul_nonneg (div_nonneg (pow_nonneg ht ν) (by positivity)) (le_of_lt (H.coeff_pos _)))
      (Finset.prod_nonneg fun j _ ↦ H.partialWeight_nonneg _)
  · exact le_rfl

/-- `insertionGain` vanishes for any index strictly above `τ.activeOrder`. -/
theorem LCUHamiltonian.insertionGain_eq_zero_of_gt_activeOrder (H : LCUHamiltonian ℋ L)
    (τ : Truncation L) (t : ℝ) {k : ℕ} (hk : τ.activeOrder < k) :
    H.insertionGain τ t k = 0 := by
  unfold LCUHamiltonian.insertionGain
  split_ifs with hlt
  · refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hkn : k + 1 ≤ ν := (Finset.mem_Icc.mp hν).1
    have hmem : τ.activeOrder ∈ (Finset.range ν).erase k :=
      Finset.mem_erase.mpr ⟨ne_of_lt hk, Finset.mem_range.mpr (by omega)⟩
    have hprod0 : ∏ j ∈ (Finset.range ν).erase k, H.partialWeight (τ.entry j) = 0 :=
      Finset.prod_eq_zero hmem (by simp)
    rw [hprod0, mul_zero]
  · rfl

/-- Candidate indices `k ≤ τ.activeOrder` that can still be incremented (`τ.entry k < L`). -/
private noncomputable def greedyCands (τ : Truncation L) : Finset ℕ := by
  classical
  exact (Finset.range (τ.activeOrder + 1)).filter fun k ↦ τ.entry k < L

private theorem greedyCands_nonempty (τ : Truncation L) (hL : 0 < L) :
    (greedyCands τ).Nonempty := by
  classical
  refine ⟨τ.activeOrder, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩⟩
  simpa using hL

private theorem exists_greedyIndex (H : LCUHamiltonian ℋ L) (hL : 0 < L) (τ : Truncation L) :
    ∃ k : ℕ, k ∈ greedyCands τ ∧
      ∀ j ∈ greedyCands τ,
        H.insertionGain τ H.timeStepInfty j ≤ H.insertionGain τ H.timeStepInfty k := by
  classical
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (greedyCands τ)
    (fun j ↦ H.insertionGain τ H.timeStepInfty j) (greedyCands_nonempty τ hL)
  exact ⟨k, hk, hmax⟩

/-- Deterministic greedy insertion index (`main.tex:253–257`): the smallest index `k` with
`τ.entry k < L` maximizing `H.insertionGain τ H.timeStepInfty k`. -/
noncomputable def LCUHamiltonian.greedyIndex (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    (τ : Truncation L) : ℕ := by
  classical
  exact Nat.find (exists_greedyIndex H hL τ)

/-- The greedy index satisfies `τ.entry (greedyIndex H hL τ) < L`. -/
theorem LCUHamiltonian.greedyIndex_lt (H : LCUHamiltonian ℋ L) (hL : 0 < L) (τ : Truncation L) :
    τ.entry (H.greedyIndex hL τ) < L := by
  classical
  have h := (Nat.find_spec (exists_greedyIndex H hL τ)).1
  exact (Finset.mem_filter.mp h).2

/-- The greedy index maximizes `insertionGain` over ALL orders `j : ℕ` (`eq:insert_condition`). -/
theorem LCUHamiltonian.greedyIndex_maximizes (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    (τ : Truncation L) (j : ℕ) :
    H.insertionGain τ H.timeStepInfty j ≤
      H.insertionGain τ H.timeStepInfty (H.greedyIndex hL τ) := by
  classical
  have hspec := Nat.find_spec (exists_greedyIndex H hL τ)
  by_cases hj_le : j ≤ τ.activeOrder
  · by_cases hj_lt : τ.entry j < L
    · exact hspec.2 j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj_lt⟩)
    · have h0 : H.insertionGain τ H.timeStepInfty j = 0 := by
        unfold LCUHamiltonian.insertionGain; simp only [hj_lt, dite_false]
      rw [h0]
      exact H.insertionGain_nonneg τ (le_of_lt (H.timeStepInfty_pos hL)) _
  · rw [H.insertionGain_eq_zero_of_gt_activeOrder τ _ (by omega)]
    exact H.insertionGain_nonneg τ (le_of_lt (H.timeStepInfty_pos hL)) _

/-- One step of the greedy insertion algorithm (`main.tex:257`). -/
noncomputable def LCUHamiltonian.greedyStep (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    (τ : Truncation L) : Truncation L :=
  τ.inc (H.greedyIndex hL τ) (H.greedyIndex_lt hL τ)

/-- The `C`-gate truncation produced by `C` iterations of the greedy insertion strategy starting
from `Truncation.zero L` (`main.tex:257`). -/
noncomputable def LCUHamiltonian.greedyTruncation (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    (C : ℕ) : Truncation L :=
  (H.greedyStep hL)^[C] (Truncation.zero L)

/-- After `C` greedy steps, the truncation cost is exactly `C`. -/
@[simp]
theorem LCUHamiltonian.cost_greedyTruncation (H : LCUHamiltonian ℋ L) (hL : 0 < L) (C : ℕ) :
    (H.greedyTruncation hL C).cost = C := by
  induction C with
  | zero => simp [LCUHamiltonian.greedyTruncation]
  | succ C ih =>
    rw [LCUHamiltonian.greedyTruncation, Function.iterate_succ_apply']
    change (H.greedyStep hL (H.greedyTruncation hL C)).cost = C + 1
    rw [LCUHamiltonian.greedyStep, Truncation.cost_inc, ih]

/-- Intermediate staircase truncation `(L, …, L, r, 0, …)` with `n` full orders and `r ≤ L`
terms at order `n`. -/
private noncomputable def staircaseTrunc (L n r : ℕ) (hr : r ≤ L) : Truncation L where
  entry := by
    classical
    exact Finsupp.onFinset (Finset.range (n + 1))
      (fun k ↦ if k < n then L else if k = n then r else 0)
      (fun k hk ↦ by
        simp only [Finset.mem_range]
        by_contra h
        push Not at h
        have h1 : ¬ k < n := by omega
        have h2 : k ≠ n := by omega
        simp [h1, h2] at hk)
  le_bound k := by
    classical
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> omega

private theorem staircaseTrunc_entry (L n r : ℕ) (hr : r ≤ L) (k : ℕ) :
    (staircaseTrunc L n r hr).entry k = if k < n then L else if k = n then r else 0 := by
  classical
  simp [staircaseTrunc]

private theorem staircaseTrunc_zero_eq_full (L n : ℕ) :
    staircaseTrunc L n 0 (Nat.zero_le L) = Truncation.full L n := by
  ext k
  rw [staircaseTrunc_entry, Truncation.full_entry]
  split_ifs <;> rfl

private theorem staircaseTrunc_inc_eq {L n r : ℕ} (hr : r < L) :
    (staircaseTrunc L n r (le_of_lt hr)).inc n
      (by rw [staircaseTrunc_entry]; simp [hr]) =
      staircaseTrunc L n (r + 1) (Nat.succ_le_of_lt hr) := by
  ext k
  rw [Truncation.inc_entry, staircaseTrunc_entry, staircaseTrunc_entry]
  by_cases hkn : k < n
  · have hne : n ≠ k := by omega
    simp [hkn, hne]
  · by_cases heq : k = n
    · subst heq; simp
    · have hne : n ≠ k := fun h ↦ heq h.symm
      simp [hkn, heq, hne]

private theorem staircaseTrunc_full_eq_succ (L n : ℕ) :
    staircaseTrunc L n L le_rfl = staircaseTrunc L (n + 1) 0 (Nat.zero_le L) := by
  ext k
  rw [staircaseTrunc_entry, staircaseTrunc_entry]
  by_cases hkn : k < n
  · have hkn1 : k < n + 1 := by omega
    simp [hkn, hkn1]
  · by_cases heq : k = n
    · subst heq; simp
    · have hkn1 : ¬ k < n + 1 := by omega
      by_cases h2 : k = n + 1
      · subst h2; simp
      · simp [hkn, heq, hkn1, h2]

/-- **Section 3 uniform-weight equivalence (`main.tex:261`)**:
for any Hamiltonian with equal term weights `α_ℓ = c`, the greedy insertion strategy fills each
order sequentially and reproduces the Berry–Childs full-order truncation `Truncation.full L n`
whenever `C = n * L`. -/
theorem LCUHamiltonian.greedyTruncation_uniform_eq_full (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    {c : ℝ} (hunif : ∀ ℓ : Fin L, H.coeff ℓ = c) (n : ℕ) :
    H.greedyTruncation hL (n * L) = Truncation.full L n := by
  have hc_pos : 0 < c := by rw [← hunif ⟨0, hL⟩]; exact H.coeff_pos _
  have hΛ : H.totalWeight = (L : ℝ) * c := by
    rw [H.totalWeight_eq]
    simp [hunif]
  have hpw : ∀ m ≤ L, H.partialWeight m = (m : ℝ) * c := fun m hm ↦ by
    rw [H.partialWeight_eq]
    have hcard : (Finset.univ.filter fun ℓ : Fin L ↦ (ℓ : ℕ) < m).card = m := by
      have hbi : Finset.univ.filter (fun ℓ : Fin L ↦ (ℓ : ℕ) < m) =
          (Finset.univ : Finset (Fin m)).map
            ⟨fun i : Fin m ↦ ⟨i.1, lt_of_lt_of_le i.2 hm⟩,
             fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hlt; exact ⟨⟨ℓ.1, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨i, hi⟩; rw [← hi]; exact i.2
      rw [hbi, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_filter]
    simp [hunif, hcard]
  have hstep_stair : ∀ (q r : ℕ) (hr : r < L),
      H.greedyStep hL (staircaseTrunc L q r (le_of_lt hr)) =
        staircaseTrunc L q (r + 1) (Nat.succ_le_of_lt hr) := fun q r hr ↦ by
    set τ := staircaseTrunc L q r (le_of_lt hr)
    have hτq : τ.entry q = r := by rw [staircaseTrunc_entry]; simp
    have hq_lt : τ.entry q < L := by omega
    have hgain_q : H.insertionGain τ H.timeStepInfty q =
        (Real.log 2) ^ (q + 1) / (((q + 1).factorial : ℝ) * (L : ℝ)) := by
      rw [← H.normConst_inc_sub_eq_insertionGain τ H.timeStepInfty q hq_lt]
      have hinc_eq : τ.inc q hq_lt = staircaseTrunc L q (r + 1) (Nat.succ_le_of_lt hr) :=
        staircaseTrunc_inc_eq hr
      have hact_le : τ.activeOrder ≤ q + 1 :=
        Truncation.activeOrder_le_of_entry_eq_zero (by rw [staircaseTrunc_entry]; simp)
      have hact_inc_le : (τ.inc q hq_lt).activeOrder ≤ q + 1 :=
        Truncation.activeOrder_le_of_entry_eq_zero (by rw [hinc_eq, staircaseTrunc_entry]; simp)
      rw [H.normConst_eq_sum_range (τ.inc q hq_lt) _ hact_inc_le,
        H.normConst_eq_sum_range τ _ hact_le, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single (q + 1)]
      · have hwp1 : H.weightProd (τ.inc q hq_lt) (q + 1) =
            (((L : ℝ) * c) ^ q) * (((r + 1 : ℕ) : ℝ) * c) := by
          rw [H.weightProd_eq, Finset.prod_range_succ, hinc_eq, staircaseTrunc_entry]
          simp only [lt_irrefl, ite_false, ite_true, hpw (r + 1) (Nat.succ_le_of_lt hr)]
          congr 1
          calc
            ∏ j ∈ Finset.range q, H.partialWeight ((staircaseTrunc L q (r + 1) _).entry j)
                = ∏ _j ∈ Finset.range q, ((L : ℝ) * c) := by
                  refine Finset.prod_congr rfl fun j hj ↦ ?_
                  simp only [staircaseTrunc_entry, Finset.mem_range.mp hj, ite_true, hpw L le_rfl]
            _ = ((L : ℝ) * c) ^ q := by simp
        have hwp2 : H.weightProd τ (q + 1) = (((L : ℝ) * c) ^ q) * ((r : ℝ) * c) := by
          rw [H.weightProd_eq, Finset.prod_range_succ, hτq, hpw r (le_of_lt hr)]
          congr 1
          calc
            ∏ j ∈ Finset.range q, H.partialWeight (τ.entry j)
                = ∏ _j ∈ Finset.range q, ((L : ℝ) * c) := by
                  refine Finset.prod_congr rfl fun j hj ↦ ?_
                  simp only [τ, staircaseTrunc_entry, Finset.mem_range.mp hj, ite_true,
                    hpw L le_rfl]
            _ = ((L : ℝ) * c) ^ q := by simp
        rw [hwp1, hwp2, H.timeStepInfty_eq, hΛ, div_pow, mul_pow, mul_pow]
        push_cast
        have hLc_ne : (L : ℝ) * c ≠ 0 := by positivity
        have hL_ne : (L : ℝ) ≠ 0 := by positivity
        have hc_ne : c ≠ 0 := ne_of_gt hc_pos
        field_simp [hLc_ne, hL_ne, hc_ne]
        ring
      · intro k hk hne
        have hlt : k ≤ q := by simp only [Finset.mem_range] at hk; omega
        have hwp : H.weightProd (τ.inc q hq_lt) k = H.weightProd τ k := by
          rw [H.weightProd_eq, H.weightProd_eq]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjn : j < q := lt_of_lt_of_le (Finset.mem_range.mp hj) hlt
          simp only [τ.inc_entry, ne_of_gt hjn, ite_false, add_zero]
        rw [hwp, sub_self]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
    have hgain_lt : ∀ j : ℕ, j ≠ q →
        H.insertionGain τ H.timeStepInfty j < H.insertionGain τ H.timeStepInfty q := by
      intro j hne
      have hpos_q : 0 < H.insertionGain τ H.timeStepInfty q := by
        rw [hgain_q]
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        positivity
      by_cases hjl : j < q
      · have h0 : H.insertionGain τ H.timeStepInfty j = 0 := by
          unfold LCUHamiltonian.insertionGain
          have hnot : ¬ τ.entry j < L := by
            simp only [τ, staircaseTrunc_entry, hjl, ite_true]; omega
          simp only [hnot, dite_false]
        linarith
      · by_cases hj1 : j = q + 1
        · subst hj1
          have hj_lt : τ.entry (q + 1) < L := by rw [staircaseTrunc_entry]; simp [hL]
          rw [H.insertionGain_eq_tsum τ H.timeStepInfty (q + 1) hj_lt]
          have hsum_single :
              (∑' ν : ℕ, if q + 2 ≤ ν then
                (H.timeStepInfty ^ ν / (ν.factorial : ℝ)) * H.coeff ⟨τ.entry (q + 1), hj_lt⟩ *
                  ∏ i ∈ (Finset.range ν).erase (q + 1), H.partialWeight (τ.entry i)
              else 0) =
              (H.timeStepInfty ^ (q + 2) / ((q + 2).factorial : ℝ)) * c *
                ∏ i ∈ (Finset.range (q + 2)).erase (q + 1), H.partialWeight (τ.entry i) := by
            rw [tsum_eq_single (q + 2)]
            · simp [hunif]
            · intro ν hν
              by_cases hge : q + 2 ≤ ν
              · simp only [hge, ite_true]
                have hgt : q + 2 < ν := by omega
                have hmem : q + 2 ∈ (Finset.range ν).erase (q + 1) :=
                  Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hgt⟩
                have h0 : τ.entry (q + 2) = 0 := by rw [staircaseTrunc_entry]; simp
                have hprod0 : ∏ i ∈ (Finset.range ν).erase (q + 1),
                    H.partialWeight (τ.entry i) = 0 :=
                  Finset.prod_eq_zero hmem (by simp [h0])
                rw [hprod0, mul_zero]
              · simp [hge]
          rw [hsum_single]
          have herase : (Finset.range (q + 2)).erase (q + 1) = Finset.range (q + 1) := by
            ext i; simp only [Finset.mem_erase, Finset.mem_range]; omega
          rw [herase, Finset.prod_range_succ, hτq, hpw r (le_of_lt hr)]
          have hpref : ∏ i ∈ Finset.range q, H.partialWeight (τ.entry i) =
              ((L : ℝ) * c) ^ q := by
            calc
              ∏ i ∈ Finset.range q, H.partialWeight (τ.entry i)
                  = ∏ _i ∈ Finset.range q, ((L : ℝ) * c) := by
                    refine Finset.prod_congr rfl fun i hi ↦ ?_
                    simp only [τ, staircaseTrunc_entry, Finset.mem_range.mp hi, ite_true,
                      hpw L le_rfl]
              _ = ((L : ℝ) * c) ^ q := by simp
          rw [hgain_q, hpref, H.timeStepInfty_eq, hΛ]
          have hval : (Real.log 2 / ((L : ℝ) * c)) ^ (q + 2) / ((q + 2).factorial : ℝ) * c *
              (((L : ℝ) * c) ^ q * ((r : ℝ) * c)) =
              ((Real.log 2) ^ (q + 1) / (((q + 1).factorial : ℝ) * (L : ℝ))) *
                ((Real.log 2 / ((q + 2 : ℕ) : ℝ)) * ((r : ℝ) / (L : ℝ))) := by
            rw [Nat.factorial_succ (q + 1), Nat.cast_mul, pow_succ (Real.log 2 / _),
              pow_succ (Real.log 2 / _), pow_succ (Real.log 2), div_pow, mul_pow]
            have hLc_ne : (L : ℝ) * c ≠ 0 := by positivity
            have hL_ne : (L : ℝ) ≠ 0 := by positivity
            have hc_ne : c ≠ 0 := ne_of_gt hc_pos
            have hq2_ne : ((q + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            have hqf_ne : ((q + 1).factorial : ℝ) ≠ 0 := by positivity
            field_simp [hLc_ne, hL_ne, hc_ne, hq2_ne, hqf_ne]
          rw [hval]
          have hfac_lt : (Real.log 2 / ((q + 2 : ℕ) : ℝ)) * ((r : ℝ) / (L : ℝ)) < 1 := by
            have h1 : Real.log 2 / ((q + 2 : ℕ) : ℝ) < 1 := by
              rw [div_lt_one (by positivity)]
              have hq2 : (2 : ℝ) ≤ ((q + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ q + 2 by omega)
              linarith [Real.log_two_lt_d9]
            have h2 : (r : ℝ) / (L : ℝ) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact_mod_cast le_of_lt hr
            have h1_nn : 0 < Real.log 2 / ((q + 2 : ℕ) : ℝ) := by
              have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
            have h2_nn : 0 ≤ (r : ℝ) / (L : ℝ) := by positivity
            nlinarith
          have hpos_base : 0 < (Real.log 2) ^ (q + 1) / (((q + 1).factorial : ℝ) * (L : ℝ)) := by
            have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
          nlinarith
        · have hgt : τ.activeOrder < j := by
            have hact_le : τ.activeOrder ≤ q + 1 :=
              Truncation.activeOrder_le_of_entry_eq_zero (by rw [staircaseTrunc_entry]; simp)
            omega
          rw [H.insertionGain_eq_zero_of_gt_activeOrder τ _ hgt]
          exact hpos_q
    have hidx : H.greedyIndex hL τ = q := by
      by_contra hne
      have hlt := hgain_lt (H.greedyIndex hL τ) hne
      have hmax := H.greedyIndex_maximizes hL τ q
      linarith
    unfold LCUHamiltonian.greedyStep
    have hinc_eq : τ.inc (H.greedyIndex hL τ) (H.greedyIndex_lt hL τ) = τ.inc q hq_lt := by
      ext k
      simp only [Truncation.inc_entry, hidx]
    rw [hinc_eq]
    exact staircaseTrunc_inc_eq hr
  have hmain : ∀ C : ℕ,
      H.greedyTruncation hL C =
        staircaseTrunc L (C / L) (C % L) (le_of_lt (Nat.mod_lt C hL)) := by
    intro C
    induction C with
    | zero =>
      simp only [LCUHamiltonian.greedyTruncation, Function.iterate_zero, id_eq,
        Nat.zero_div, Nat.zero_mod]
      ext k
      rw [staircaseTrunc_entry, Truncation.zero_entry]
      simp
    | succ C ih =>
      rw [LCUHamiltonian.greedyTruncation, Function.iterate_succ_apply']
      change H.greedyStep hL (H.greedyTruncation hL C) = _
      rw [ih, hstep_stair (C / L) (C % L) (Nat.mod_lt C hL)]
      have hdm : C = L * (C / L) + C % L := (Nat.div_add_mod C L).symm
      by_cases hwrap : C % L + 1 = L
      · have hC1 : C + 1 = L * (C / L + 1) := by
          calc C + 1 = L * (C / L) + (C % L + 1) := by omega
            _ = L * (C / L) + L := by rw [hwrap]
            _ = L * (C / L + 1) := by ring
        have hdiv : (C + 1) / L = C / L + 1 := by
          rw [hC1, Nat.mul_div_right _ hL]
        have hmod : (C + 1) % L = 0 := by
          rw [hC1, Nat.mul_mod_right]
        ext k
        have h1 := staircaseTrunc_full_eq_succ L (C / L)
        have h2 : staircaseTrunc L (C / L) (C % L + 1) (Nat.succ_le_of_lt (Nat.mod_lt C hL)) =
            staircaseTrunc L (C / L) L le_rfl := by
          ext j; simp [staircaseTrunc_entry, hwrap]
        rw [h2, h1, staircaseTrunc_entry, staircaseTrunc_entry, hdiv, hmod]
      · have hlt_mod : C % L + 1 < L := lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.mod_lt C hL)) hwrap
        have hC1 : C + 1 = L * (C / L) + (C % L + 1) := by omega
        have hdiv : (C + 1) / L = C / L := by
          rw [hC1, Nat.mul_add_div hL, Nat.div_eq_of_lt hlt_mod, add_zero]
        have hmod : (C + 1) % L = C % L + 1 := by
          rw [hC1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_mod]
        ext k
        simp [staircaseTrunc_entry, hdiv, hmod]
  rw [hmain (n * L)]
  have hdiv : n * L / L = n := Nat.mul_div_cancel n hL
  have hmod : n * L % L = 0 := Nat.mul_mod_left n L
  ext k
  rw [staircaseTrunc_entry, Truncation.full_entry, hdiv, hmod]
  split_ifs <;> rfl

/-- **Uniform-weight global optimality of `Truncation.full L n` (`main.tex:1184`)**:
for any Hamiltonian with equal weights `α_ℓ = c`, every truncation `τ` of cost `τ.cost ≤ n * L`
has `fullErrorBound n ≤ H.errorBound τ`. -/
theorem LCUHamiltonian.errorBound_full_le_of_uniform (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    {c : ℝ} (hunif : ∀ ℓ : Fin L, H.coeff ℓ = c) (n : ℕ) (τ : Truncation L)
    (hcost : τ.cost ≤ n * L) :
    LCUHamiltonian.fullErrorBound n ≤ H.errorBound τ := by
  have hc_pos : 0 < c := by rw [← hunif ⟨0, hL⟩]; exact H.coeff_pos _
  have hΛ : H.totalWeight = (L : ℝ) * c := by
    rw [H.totalWeight_eq]; simp [hunif]
  have hpw : ∀ m ≤ L, H.partialWeight m = (m : ℝ) * c := fun m hm ↦ by
    rw [H.partialWeight_eq]
    have hcard : (Finset.univ.filter fun ℓ : Fin L ↦ (ℓ : ℕ) < m).card = m := by
      have hbi : Finset.univ.filter (fun ℓ : Fin L ↦ (ℓ : ℕ) < m) =
          (Finset.univ : Finset (Fin m)).map
            ⟨fun i : Fin m ↦ ⟨i.1, lt_of_lt_of_le i.2 hm⟩,
             fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hlt; exact ⟨⟨ℓ.1, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨i, hi⟩; rw [← hi]; exact i.2
      rw [hbi, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_filter]
    simp [hunif, hcard]
  have hnorm_formula : ∀ σ : Truncation L, ∀ M : ℕ, σ.activeOrder ≤ M →
      H.normConst σ H.timeStepInfty =
        ∑ k ∈ Finset.range (M + 1),
          ((Real.log 2) ^ k / (k.factorial : ℝ)) *
            ∏ j ∈ Finset.range k, ((σ.entry j : ℝ) / (L : ℝ)) := fun σ M hM ↦ by
    rw [H.normConst_eq_sum_range σ H.timeStepInfty hM]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [H.weightProd_eq, H.timeStepInfty_eq, hΛ, div_pow, div_div,
      mul_comm (((L : ℝ) * c) ^ k) (k.factorial : ℝ), ← div_div, div_mul_eq_mul_div,
      mul_div_assoc]
    congr 1
    have hpow : (((L : ℝ) * c) ^ k) = ∏ _j ∈ Finset.range k, ((L : ℝ) * c) := by simp
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hpw (σ.entry j) (σ.le_bound j)]
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    field_simp [hc_ne]
  suffices h : ∀ (P : ℕ) (σ : Truncation L),
      (σ.entry.sum fun j m ↦ j * m) = P → σ.cost ≤ n * L →
      H.normConst σ H.timeStepInfty ≤ H.normConst (Truncation.full L n) H.timeStepInfty by
    rw [← H.errorBound_full hL n, H.errorBound_eq, H.errorBound_eq]
    linarith [h _ τ rfl hcost]
  intro P
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    intro σ hP hσcost
    by_cases hdom : ∀ j : ℕ, σ.entry j ≤ (Truncation.full L n).entry j
    · have hM : σ.activeOrder ≤ n :=
        Truncation.activeOrder_le_of_entry_eq_zero (by
          have h := hdom n
          simp only [Truncation.full_entry, lt_irrefl, ite_false] at h
          omega)
      rw [hnorm_formula σ n hM, hnorm_formula (Truncation.full L n) n
        (le_of_eq (Truncation.activeOrder_full hL n))]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦
          div_le_div_of_nonneg_right (by exact_mod_cast hdom j) (by positivity))
        (by have : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num)); positivity)
    · push Not at hdom
      obtain ⟨b₀, hb₀⟩ := hdom
      have hb₀_ge : n ≤ b₀ := by
        by_contra hlt
        push Not at hlt
        simp only [Truncation.full_entry, hlt, ite_true] at hb₀
        have := σ.le_bound b₀
        omega
      have hb₀_pos : 0 < σ.entry b₀ := by
        have hnot : ¬ b₀ < n := by omega
        simp only [Truncation.full_entry, hnot, ite_false] at hb₀
        exact hb₀
      have hsupp_ne : σ.entry.support.Nonempty := ⟨b₀, Finsupp.mem_support_iff.mpr (by omega)⟩
      set b : ℕ := σ.entry.support.max' hsupp_ne
      have hb_ge : n ≤ b := le_trans hb₀_ge (Finset.le_max' _ _
        (Finsupp.mem_support_iff.mpr (by omega)))
      have hb_pos : 0 < σ.entry b :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp_ne))
      have hb_zero_after : ∀ j, b < j → σ.entry j = 0 := fun j hj ↦ by
        by_contra hne
        have hle := Finset.le_max' _ j (Finsupp.mem_support_iff.mpr hne)
        omega
      have hex_a : ∃ a < n, σ.entry a < L := by
        by_contra hall
        push Not at hall
        have hsum_ge : n * L + 1 ≤ σ.cost := by
          classical
          have hsub : insert b (Finset.range n) ⊆ σ.entry.support := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hjr
            · exact Finset.max'_mem _ hsupp_ne
            · have hge := hall j (Finset.mem_range.mp hjr)
              exact Finsupp.mem_support_iff.mpr (by omega)
          have hb_not : b ∉ Finset.range n := by rw [Finset.mem_range]; omega
          calc
            n * L + 1 = (∑ _j ∈ Finset.range n, L) + 1 := by simp [Finset.sum_const]
            _ ≤ (∑ j ∈ Finset.range n, σ.entry j) + σ.entry b := by
              have hs : ∑ _j ∈ Finset.range n, L ≤ ∑ j ∈ Finset.range n, σ.entry j :=
                Finset.sum_le_sum fun j hj ↦ hall j (Finset.mem_range.mp hj)
              omega
            _ = ∑ j ∈ insert b (Finset.range n), σ.entry j := by
              rw [Finset.sum_insert hb_not]; omega
            _ ≤ ∑ j ∈ σ.entry.support, σ.entry j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
            _ = σ.cost := (Truncation.cost_eq σ).symm
        omega
      obtain ⟨a, ha_lt_n, ha_lt_L⟩ := hex_a
      have hab : a < b := lt_of_lt_of_le ha_lt_n hb_ge
      let σ' : Truncation L := {
        entry := by
          classical
          exact Finsupp.onFinset (insert a σ.entry.support)
            (fun j ↦ if j = a then σ.entry a + 1 else if j = b then σ.entry b - 1 else σ.entry j)
            (fun j hj ↦ by
              by_cases hja : j = a
              · subst hja; exact Finset.mem_insert_self _ _
              · by_cases hjb : j = b
                · subst hjb; exact Finset.mem_insert_of_mem (Finset.max'_mem _ hsupp_ne)
                · simp only [hja, hjb, ite_false] at hj
                  exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hj))
        le_bound := fun j ↦ by
          classical
          simp only [Finsupp.onFinset_apply]
          split_ifs with h1 h2
          · omega
          · have := σ.le_bound b; omega
          · exact σ.le_bound j
      }
      have hσ'_entry : ∀ j, σ'.entry j =
          if j = a then σ.entry a + 1 else if j = b then σ.entry b - 1 else σ.entry j := fun j ↦ by
        classical
        simp [σ']
      have hσ'_cost : σ'.cost = σ.cost := by
        classical
        have hS : σ.entry.support ⊆ insert a σ.entry.support := Finset.subset_insert _ _
        have hS' : σ'.entry.support ⊆ insert a σ.entry.support := by
          intro j hj
          rw [Finsupp.mem_support_iff, hσ'_entry] at hj
          by_cases hja : j = a
          · subst hja; exact Finset.mem_insert_self _ _
          · by_cases hjb : j = b
            · subst hjb; exact Finset.mem_insert_of_mem (Finset.max'_mem _ hsupp_ne)
            · simp only [hja, hjb, ite_false] at hj
              exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hj)
        have h1 : σ'.cost = ∑ j ∈ insert a σ.entry.support, σ'.entry j := by
          rw [Truncation.cost_eq]
          exact Finsupp.sum_of_support_subset _ hS' _ (fun _ _ ↦ rfl)
        have h2 : σ.cost = ∑ j ∈ insert a σ.entry.support, σ.entry j := by
          rw [Truncation.cost_eq]
          exact Finsupp.sum_of_support_subset _ hS _ (fun _ _ ↦ rfl)
        rw [h1, h2]
        have ha_mem : a ∈ insert a σ.entry.support := Finset.mem_insert_self _ _
        have hb_mem : b ∈ (insert a σ.entry.support).erase a :=
          Finset.mem_erase.mpr ⟨ne_of_gt hab, Finset.mem_insert_of_mem (Finset.max'_mem _ hsupp_ne)⟩
        rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ ha_mem,
          ← Finset.add_sum_erase _ _ hb_mem, ← Finset.add_sum_erase _ _ hb_mem]
        have hrest : ∑ j ∈ ((insert a σ.entry.support).erase a).erase b, σ'.entry j =
            ∑ j ∈ ((insert a σ.entry.support).erase a).erase b, σ.entry j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
          have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp only [hσ'_entry, hja, hjb, ite_false]
        rw [hrest]
        simp only [hσ'_entry a, ite_true, hσ'_entry b, ne_of_gt hab, ite_false]
        omega
      have hP' : (σ'.entry.sum fun j m ↦ j * m) < P := by
        classical
        rw [← hP]
        have hS : σ.entry.support ⊆ insert a σ.entry.support := Finset.subset_insert _ _
        have hS' : σ'.entry.support ⊆ insert a σ.entry.support := by
          intro j hj
          rw [Finsupp.mem_support_iff, hσ'_entry] at hj
          by_cases hja : j = a
          · subst hja; exact Finset.mem_insert_self _ _
          · by_cases hjb : j = b
            · subst hjb; exact Finset.mem_insert_of_mem (Finset.max'_mem _ hsupp_ne)
            · simp only [hja, hjb, ite_false] at hj
              exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hj)
        have h1 : (σ'.entry.sum fun j m ↦ j * m) =
            ∑ j ∈ insert a σ.entry.support, j * σ'.entry j :=
          Finsupp.sum_of_support_subset _ hS' _ (fun _ _ ↦ by simp)
        have h2 : (σ.entry.sum fun j m ↦ j * m) =
            ∑ j ∈ insert a σ.entry.support, j * σ.entry j :=
          Finsupp.sum_of_support_subset _ hS _ (fun _ _ ↦ by simp)
        rw [h1, h2]
        have ha_mem : a ∈ insert a σ.entry.support := Finset.mem_insert_self _ _
        have hb_mem : b ∈ (insert a σ.entry.support).erase a :=
          Finset.mem_erase.mpr ⟨ne_of_gt hab, Finset.mem_insert_of_mem (Finset.max'_mem _ hsupp_ne)⟩
        rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ ha_mem,
          ← Finset.add_sum_erase _ _ hb_mem, ← Finset.add_sum_erase _ _ hb_mem]
        have hrest : ∑ j ∈ ((insert a σ.entry.support).erase a).erase b, j * σ'.entry j =
            ∑ j ∈ ((insert a σ.entry.support).erase a).erase b, j * σ.entry j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
          have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp only [hσ'_entry, hja, hjb, ite_false]
        rw [hrest]
        simp only [hσ'_entry a, ite_true, hσ'_entry b, ne_of_gt hab, ite_false]
        have hmul_b : b * (σ.entry b - 1) + b = b * σ.entry b := by
          cases h : σ.entry b with
          | zero => omega
          | succ m => simp [Nat.mul_succ]
        nlinarith
      have hstep_le : H.normConst σ H.timeStepInfty ≤ H.normConst σ' H.timeStepInfty := by
        have hact1 : σ.activeOrder ≤ b + 1 :=
          Truncation.activeOrder_le_of_entry_eq_zero (hb_zero_after (b + 1) (Nat.lt_succ_self b))
        have hact2 : σ'.activeOrder ≤ b + 1 :=
          Truncation.activeOrder_le_of_entry_eq_zero (by
            have h1 : b + 1 ≠ a := by omega
            have h2 : b + 1 ≠ b := by omega
            simp only [hσ'_entry, h1, h2, ite_false]
            exact hb_zero_after (b + 1) (Nat.lt_succ_self b))
        rw [hnorm_formula σ (b + 1) hact1, hnorm_formula σ' (b + 1) hact2]
        rw [← sub_nonneg, ← Finset.sum_sub_distrib]
        set p_a : ℝ := ∏ j ∈ Finset.range a, ((σ.entry j : ℝ) / (L : ℝ))
        have hpa_nn : 0 ≤ p_a := Finset.prod_nonneg fun _ _ ↦ by positivity
        have hgain_a1 :
            ((Real.log 2) ^ (a + 1) / ((a + 1).factorial : ℝ)) *
                (∏ j ∈ Finset.range (a + 1), ((σ'.entry j : ℝ) / (L : ℝ))) -
              ((Real.log 2) ^ (a + 1) / ((a + 1).factorial : ℝ)) *
                (∏ j ∈ Finset.range (a + 1), ((σ.entry j : ℝ) / (L : ℝ))) =
            ((Real.log 2) ^ (a + 1) / ((a + 1).factorial : ℝ)) * ((1 : ℝ) / (L : ℝ)) * p_a := by
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          have hpref : ∏ j ∈ Finset.range a, ((σ'.entry j : ℝ) / (L : ℝ)) = p_a := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hlt : j < a := Finset.mem_range.mp hj
            have hjb : j ≠ b := by omega
            simp only [hσ'_entry, ne_of_lt hlt, hjb, ite_false]
          rw [hpref]
          simp only [hσ'_entry a, ite_true]
          push_cast
          ring
        have hloss_b1 :
            -(((Real.log 2) ^ (b + 1) / ((b + 1).factorial : ℝ)) * ((1 : ℝ) / (L : ℝ)) * p_a) ≤
            ((Real.log 2) ^ (b + 1) / ((b + 1).factorial : ℝ)) *
                (∏ j ∈ Finset.range (b + 1), ((σ'.entry j : ℝ) / (L : ℝ))) -
              ((Real.log 2) ^ (b + 1) / ((b + 1).factorial : ℝ)) *
                (∏ j ∈ Finset.range (b + 1), ((σ.entry j : ℝ) / (L : ℝ))) := by
          have ha_mem : a ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by omega)
          have hb_mem : b ∈ (Finset.range (b + 1)).erase a :=
            Finset.mem_erase.mpr ⟨ne_of_gt hab, Finset.mem_range.mpr (Nat.lt_succ_self b)⟩
          set Q : ℝ := ∏ j ∈ ((Finset.range (b + 1)).erase a).erase b,
            ((σ.entry j : ℝ) / (L : ℝ))
          have hQ_eq : ∏ j ∈ ((Finset.range (b + 1)).erase a).erase b,
              ((σ'.entry j : ℝ) / (L : ℝ)) = Q := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
            have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp only [hσ'_entry, hja, hjb, ite_false]
          have hprod1 : ∏ j ∈ Finset.range (b + 1), ((σ'.entry j : ℝ) / (L : ℝ)) =
              (((σ.entry a + 1 : ℕ) : ℝ) / (L : ℝ)) *
                (((σ.entry b - 1 : ℕ) : ℝ) / (L : ℝ)) * Q := by
            rw [← Finset.mul_prod_erase _ _ ha_mem, ← Finset.mul_prod_erase _ _ hb_mem, hQ_eq]
            simp only [hσ'_entry a, ite_true, hσ'_entry b, ne_of_gt hab, ite_false]
            ring
          have hprod2 : ∏ j ∈ Finset.range (b + 1), ((σ.entry j : ℝ) / (L : ℝ)) =
              ((σ.entry a : ℝ) / (L : ℝ)) * ((σ.entry b : ℝ) / (L : ℝ)) * Q := by
            rw [← Finset.mul_prod_erase _ _ ha_mem, ← Finset.mul_prod_erase _ _ hb_mem]
            ring
          have hQ_nn : 0 ≤ Q := Finset.prod_nonneg fun _ _ ↦ by positivity
          have hQ_le : Q ≤ p_a := by
            have hsub : Finset.range a ⊆ ((Finset.range (b + 1)).erase a).erase b := by
              intro j hj
              have hlt := Finset.mem_range.mp hj
              exact Finset.mem_erase.mpr ⟨by omega,
                Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_range.mpr (by omega)⟩⟩
            have hsplit : Q = p_a * ∏ j ∈ (((Finset.range (b + 1)).erase a).erase b) \
                Finset.range a, ((σ.entry j : ℝ) / (L : ℝ)) := by
              dsimp only [Q, p_a]
              rw [← Finset.prod_sdiff hsub, mul_comm]
            rw [hsplit]
            refine mul_le_of_le_one_right hpa_nn (Finset.prod_le_one₀ (fun j _ ↦ by positivity)
              fun j _ ↦ ?_)
            rw [div_le_one (by positivity)]
            exact_mod_cast σ.le_bound j
          have hdiff_ge : -((1 : ℝ) / (L : ℝ)) ≤
              (((σ.entry a + 1 : ℕ) : ℝ) / (L : ℝ)) * (((σ.entry b - 1 : ℕ) : ℝ) / (L : ℝ)) -
                ((σ.entry a : ℝ) / (L : ℝ)) * ((σ.entry b : ℝ) / (L : ℝ)) := by
            have hcast_b : ((σ.entry b - 1 : ℕ) : ℝ) = (σ.entry b : ℝ) - 1 := by
              exact_mod_cast Nat.cast_sub hb_pos
            rw [hcast_b]
            push_cast
            have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
            have hxa_le : (σ.entry a : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast ha_lt_L
            have hxb_ge : (1 : ℝ) ≤ (σ.entry b : ℝ) := by exact_mod_cast hb_pos
            have hnum : -(L : ℝ) ≤ (σ.entry b : ℝ) - (σ.entry a : ℝ) - 1 := by linarith
            have halg : (((σ.entry a : ℝ) + 1) / (L : ℝ)) * (((σ.entry b : ℝ) - 1) / (L : ℝ)) -
                ((σ.entry a : ℝ) / (L : ℝ)) * ((σ.entry b : ℝ) / (L : ℝ)) =
                ((σ.entry b : ℝ) - (σ.entry a : ℝ) - 1) / ((L : ℝ) ^ 2) := by
              field_simp [ne_of_gt hL_pos]; ring
            rw [halg, show -((1 : ℝ) / (L : ℝ)) = -(L : ℝ) / ((L : ℝ) ^ 2) by
              field_simp [ne_of_gt hL_pos]]
            exact div_le_div_of_nonneg_right hnum (by positivity)
          rw [hprod1, hprod2, ← mul_sub, ← sub_mul]
          have hcoeff_nn : 0 ≤ (Real.log 2) ^ (b + 1) / ((b + 1).factorial : ℝ) := by
            have : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num)); positivity
          calc
            -(((Real.log 2) ^ (b + 1) / ((b + 1).factorial : ℝ)) * ((1 : ℝ) / (L : ℝ)) * p_a)
                = ((Real.log 2) ^ (b + 1) / ((b + 1).factorial : ℝ)) *
                    (-((1 : ℝ) / (L : ℝ)) * p_a) := by ring
            _ ≤ ((Real.log 2) ^ (b + 1) / ((b + 1).factorial : ℝ)) *
                  (-((1 : ℝ) / (L : ℝ)) * Q) := by
                refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
                nlinarith [show (0 : ℝ) < 1 / (L : ℝ) by positivity]
            _ ≤ ((Real.log 2) ^ (b + 1) / ((b + 1).factorial : ℝ)) *
                  (((((σ.entry a + 1 : ℕ) : ℝ) / (L : ℝ)) *
                      (((σ.entry b - 1 : ℕ) : ℝ) / (L : ℝ)) -
                    ((σ.entry a : ℝ) / (L : ℝ)) * ((σ.entry b : ℝ) / (L : ℝ))) * Q) := by
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff_ge hQ_nn)
                  hcoeff_nn
        have hother_nn : ∀ k ∈ Finset.range (b + 2), k ≠ a + 1 → k ≠ b + 1 →
            0 ≤ ((Real.log 2) ^ k / (k.factorial : ℝ)) *
                (∏ j ∈ Finset.range k, ((σ'.entry j : ℝ) / (L : ℝ))) -
              ((Real.log 2) ^ k / (k.factorial : ℝ)) *
                (∏ j ∈ Finset.range k, ((σ.entry j : ℝ) / (L : ℝ))) := fun k hk _ hkb ↦ by
          have hk_le : k ≤ b := by simp only [Finset.mem_range] at hk; omega
          rw [← mul_sub]
          refine mul_nonneg
            (by have : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num)); positivity) ?_
          rw [sub_nonneg]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
          have hjb : j ≠ b := by have := Finset.mem_range.mp hj; omega
          simp only [hσ'_entry, hjb, ite_false]
          split_ifs with hja
          · subst hja
            exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
          · exact le_rfl
        have ha1_mem : a + 1 ∈ Finset.range (b + 2) := Finset.mem_range.mpr (by omega)
        have hb1_mem : b + 1 ∈ (Finset.range (b + 2)).erase (a + 1) :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
        rw [← Finset.add_sum_erase _ _ ha1_mem, ← Finset.add_sum_erase _ _ hb1_mem]
        have hrest_nn : 0 ≤ ∑ k ∈ ((Finset.range (b + 2)).erase (a + 1)).erase (b + 1),
            (((Real.log 2) ^ k / (k.factorial : ℝ)) *
                (∏ j ∈ Finset.range k, ((σ'.entry j : ℝ) / (L : ℝ))) -
              ((Real.log 2) ^ k / (k.factorial : ℝ)) *
                (∏ j ∈ Finset.range k, ((σ.entry j : ℝ) / (L : ℝ)))) :=
          Finset.sum_nonneg fun k hk ↦ hother_nn k
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
            (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            (Finset.mem_erase.mp hk).1
        have hcoeff_dec : (Real.log 2) ^ (b + 1) / ((b + 1).factorial : ℝ) ≤
            (Real.log 2) ^ (a + 1) / ((a + 1).factorial : ℝ) := by
          have hstep_dec : ∀ m : ℕ, (Real.log 2) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
              (Real.log 2) ^ m / (m.factorial : ℝ) := fun m ↦ by
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm ((m + 1 : ℕ) : ℝ),
              mul_div_mul_comm]
            have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
            refine mul_le_of_le_one_right (by positivity) ?_
            rw [div_le_one (by positivity)]
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            linarith [Real.log_two_lt_d9]
          have hanti : Antitone (fun m : ℕ ↦ (Real.log 2) ^ m / (m.factorial : ℝ)) :=
            antitone_nat_of_succ_le hstep_dec
          exact hanti (by omega)
        have hpair_nn :
            0 ≤ ((Real.log 2) ^ (a + 1) / ((a + 1).factorial : ℝ)) * ((1 : ℝ) / (L : ℝ)) * p_a -
              ((Real.log 2) ^ (b + 1) / ((b + 1).factorial : ℝ)) * ((1 : ℝ) / (L : ℝ)) * p_a := by
          have hfac_nn : 0 ≤ ((1 : ℝ) / (L : ℝ)) * p_a := by positivity
          nlinarith
        linarith
      exact le_trans hstep_le (ih _ hP' σ' rfl (by omega))

end GreedyInsertion

end Papers.arxiv_2007_11624

end
