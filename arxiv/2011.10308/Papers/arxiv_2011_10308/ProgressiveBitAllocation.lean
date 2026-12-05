module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Dai, Jinnan Piao, Kai Niu,
   "Progressive Rate-Filling: A Framework for Agile Construction of Multilevel Polar-Coded
   Modulation", arXiv:2011.10308 (v1), https://arxiv.org/abs/2011.10308. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2011_10308.ModulationPartition

/-!
# Progressive Rate-Filling Bit Allocation Algorithm for Multilevel Polar-Coded Modulation

This module formalizes Algorithm 1 (Section III-A, `WCL2020.tex:186-209`)
of Dai, Piao, and Niu, *Progressive Rate-Filling: A Framework for Agile Construction of Multilevel
Polar-Coded Modulation* (`arXiv:2011.10308v1`):

- Antitone sorting permutation existence (`exists_antitone_perm`).
- Progressive ceiling-based component bit allocation (`progressiveStepBits`,
  `progressivePrefixBitSum`, `progressiveSortedBits`, `progressiveAllocatedBits`).
- Exact integer and natural-number bit-sum conservation $\sum_{k=1}^m K_k = K$ across the full
  MLC-PCM capacity regime $0 \le K \le N \sum_{k=1}^m w_k \le m N$ and per-component blocklength
  bounds $K_k \le N$.
- Component polar code information set construction (`progressiveInfoSets`,
  `exists_rfIProgressiveInfoSets`).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_10308

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Progressive rate-filling bit allocation and exact conservation -/

section ProgressiveRateFillingAlgorithm

/-- Single-step ceiling bit allocation from remaining bits, current weight, and tail sum. -/
@[expose] def progressiveStepBits (remBits : ℤ) (wCur wRemSum : ℝ) : ℤ :=
  ⌈(remBits : ℝ) * (wCur / wRemSum)⌉

/-- Definitional unfolding of `progressiveStepBits`. -/
lemma progressiveStepBits_def (remBits : ℤ) (wCur wRemSum : ℝ) :
    progressiveStepBits remBits wCur wRemSum = ⌈(remBits : ℝ) * (wCur / wRemSum)⌉ := rfl

/-- At the final positive-weight step where `wCur = wRemSum ≠ 0`, all remaining bits are
allocated. -/
theorem progressiveStepBits_self (remBits : ℤ) {wCur wRemSum : ℝ} (hw : wRemSum ≠ 0)
    (heq : wCur = wRemSum) : progressiveStepBits remBits wCur wRemSum = remBits := by
  rw [progressiveStepBits_def, heq, div_self hw, mul_one, Int.ceil_intCast]

/-- Nonnegativity of `progressiveStepBits` under nonnegative inputs. -/
theorem progressiveStepBits_nonneg {remBits : ℤ} {wCur wRemSum : ℝ} (hrem : 0 ≤ remBits)
    (hwc : 0 ≤ wCur) (hwr : 0 ≤ wRemSum) : 0 ≤ progressiveStepBits remBits wCur wRemSum :=
  Int.ceil_nonneg (mul_nonneg (by exact_mod_cast hrem) (div_nonneg hwc hwr))

/-- Single-step bit allocation never exceeds `remBits` under `wCur ≤ wRemSum`, `0 ≤ wRemSum`. -/
theorem progressiveStepBits_le {remBits : ℤ} {wCur wRemSum : ℝ} (hrem : 0 ≤ remBits)
    (hle : wCur ≤ wRemSum) (hwr : 0 ≤ wRemSum) :
    progressiveStepBits remBits wCur wRemSum ≤ remBits := by
  rw [progressiveStepBits_def, Int.ceil_le]
  rcases eq_or_lt_of_le hwr with rfl | hpos
  · simp [hrem]
  · exact mul_le_of_le_one_right (by exact_mod_cast hrem) ((div_le_one hpos).mpr hle)

/-- Sum of weights over sorted positions `s : Fin m` with `t ≤ s.val`. -/
@[expose] def tailWeightSum {m : ℕ} (w : Fin m → ℝ) (order : Fin m ≃ Fin m) (t : ℕ) : ℝ :=
  ∑ s : Fin m with t ≤ s.val, w (order s)

/-- Definitional unfolding of `tailWeightSum`. -/
lemma tailWeightSum_def {m : ℕ} (w : Fin m → ℝ) (order : Fin m ≃ Fin m) (t : ℕ) :
    tailWeightSum w order t = ∑ s : Fin m with t ≤ s.val, w (order s) := rfl

/-- Nonnegativity of `tailWeightSum` when all weights are nonnegative. -/
theorem tailWeightSum_nonneg {m : ℕ} {w : Fin m → ℝ} (hw : ∀ k, 0 ≤ w k)
    (order : Fin m ≃ Fin m) (t : ℕ) : 0 ≤ tailWeightSum w order t :=
  Finset.sum_nonneg fun s _ ↦ hw (order s)

/-- Each weight `w (order t)` is bounded above by `tailWeightSum w order t.val`. -/
theorem weight_le_tailWeightSum {m : ℕ} {w : Fin m → ℝ} (hw : ∀ k, 0 ≤ w k)
    (order : Fin m ≃ Fin m) (t : Fin m) : w (order t) ≤ tailWeightSum w order t.val :=
  Finset.single_le_sum (fun s _ ↦ hw (order s))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_rfl⟩)

/-- At `t = 0`, `tailWeightSum w order 0` equals the total weight sum `∑ k, w k`. -/
theorem tailWeightSum_zero {m : ℕ} (w : Fin m → ℝ) (order : Fin m ≃ Fin m) :
    tailWeightSum w order 0 = ∑ k : Fin m, w k := by
  have hall : (Finset.univ.filter fun s : Fin m ↦ 0 ≤ s.val) = Finset.univ := by ext s; simp
  rw [tailWeightSum_def, hall, Equiv.sum_comp order w]

/-- For `m ≤ r`, `tailWeightSum w order r = 0`. -/
theorem tailWeightSum_eq_zero_of_ge {m : ℕ} (w : Fin m → ℝ) (order : Fin m ≃ Fin m)
    {r : ℕ} (hr : m ≤ r) : tailWeightSum w order r = 0 := by
  have hemp : (Finset.univ.filter fun s : Fin m ↦ r ≤ s.val) = ∅ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [tailWeightSum_def, hemp, Finset.sum_empty]

/-- One-step tail-sum decomposition for `t < m`. -/
theorem tailWeightSum_eq_add_succ {m : ℕ} (w : Fin m → ℝ) (order : Fin m ≃ Fin m)
    {t : ℕ} (ht : t < m) :
    tailWeightSum w order t = w (order ⟨t, ht⟩) + tailWeightSum w order (t + 1) := by
  let t0 : Fin m := ⟨t, ht⟩
  have hins : (Finset.univ.filter fun s : Fin m ↦ t ≤ s.val) =
      insert t0 (Finset.univ.filter fun s : Fin m ↦ t + 1 ≤ s.val) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, t0]; omega
  rw [tailWeightSum_def, tailWeightSum_def, hins, Finset.sum_insert (by simp [t0])]

/-- At step `m - 1` (`0 < m`), `tailWeightSum` collapses to the last sorted weight. -/
theorem tailWeightSum_last {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) (order : Fin m ≃ Fin m) :
    tailWeightSum w order (m - 1) = w (order ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) := by
  rw [tailWeightSum_eq_add_succ w order (Nat.sub_lt hm Nat.one_pos),
    tailWeightSum_eq_zero_of_ge w order (by omega), add_zero]

/-- Cumulative bits allocated during the first `t` steps of progressive rate-filling. -/
@[expose] def progressivePrefixBitSum {m : ℕ} (K : ℤ) (w : Fin m → ℝ) (order : Fin m ≃ Fin m) :
    ℕ → ℤ
  | 0 => 0
  | t + 1 => if ht : t < m then progressivePrefixBitSum K w order t + progressiveStepBits
      (K - progressivePrefixBitSum K w order t) (w (order ⟨t, ht⟩)) (tailWeightSum w order t)
    else progressivePrefixBitSum K w order t

/-- Base case of `progressivePrefixBitSum` at `0`. -/
@[simp] theorem progressivePrefixBitSum_zero {m : ℕ} (K : ℤ) (w : Fin m → ℝ)
    (order : Fin m ≃ Fin m) : progressivePrefixBitSum K w order 0 = 0 := rfl

/-- Step recurrence of `progressivePrefixBitSum` when `t < m`. -/
theorem progressivePrefixBitSum_succ_of_lt {m : ℕ} (K : ℤ) (w : Fin m → ℝ)
    (order : Fin m ≃ Fin m) {t : ℕ} (ht : t < m) :
    progressivePrefixBitSum K w order (t + 1) = progressivePrefixBitSum K w order t +
      progressiveStepBits (K - progressivePrefixBitSum K w order t) (w (order ⟨t, ht⟩))
        (tailWeightSum w order t) := by
  rw [progressivePrefixBitSum, dite_eq_left ht]

/-- Information bits allocated to the `t`-th sorted component polar code (`t : Fin m`). -/
@[expose] def progressiveSortedBits {m : ℕ} (K : ℤ) (w : Fin m → ℝ) (order : Fin m ≃ Fin m)
    (t : Fin m) : ℤ :=
  progressiveStepBits (K - progressivePrefixBitSum K w order t.val) (w (order t))
    (tailWeightSum w order t.val)

/-- Definitional unfolding of `progressiveSortedBits`. -/
lemma progressiveSortedBits_def {m : ℕ} (K : ℤ) (w : Fin m → ℝ) (order : Fin m ≃ Fin m)
    (t : Fin m) : progressiveSortedBits K w order t = progressiveStepBits
      (K - progressivePrefixBitSum K w order t.val) (w (order t))
      (tailWeightSum w order t.val) := rfl

/-- Information bits allocated to the `k`-th component polar code (`k : Fin m`). -/
@[expose] def progressiveAllocatedBits {m : ℕ} (K : ℤ) (w : Fin m → ℝ) (order : Fin m ≃ Fin m)
    (k : Fin m) : ℤ :=
  progressiveSortedBits K w order (order.symm k)

/-- Definitional unfolding of `progressiveAllocatedBits`. -/
lemma progressiveAllocatedBits_def {m : ℕ} (K : ℤ) (w : Fin m → ℝ) (order : Fin m ≃ Fin m)
    (k : Fin m) :
    progressiveAllocatedBits K w order k = progressiveSortedBits K w order (order.symm k) := rfl

/-- Advancing `progressivePrefixBitSum` across step `t : Fin m` adds `progressiveSortedBits`. -/
theorem progressivePrefixBitSum_succ_fin {m : ℕ} (K : ℤ) (w : Fin m → ℝ)
    (order : Fin m ≃ Fin m) (t : Fin m) : progressivePrefixBitSum K w order (t.val + 1) =
      progressivePrefixBitSum K w order t.val + progressiveSortedBits K w order t := by
  rw [progressivePrefixBitSum_succ_of_lt K w order t.isLt, progressiveSortedBits_def]

/-- For `r ≤ m`, `progressivePrefixBitSum K w order r` equals the partial sum over `t.val < r`. -/
theorem sum_progressiveSortedBits_lt {m : ℕ} (K : ℤ) (w : Fin m → ℝ) (order : Fin m ≃ Fin m)
    {r : ℕ} (hr : r ≤ m) :
    (∑ t : Fin m with t.val < r, progressiveSortedBits K w order t) =
      progressivePrefixBitSum K w order r := by
  induction r with
  | zero =>
    rw [show (Finset.univ.filter fun t : Fin m ↦ t.val < 0) = ∅ by ext t; simp,
      Finset.sum_empty, progressivePrefixBitSum_zero]
  | succ r ih =>
    have hrm : r < m := by omega
    let t0 : Fin m := ⟨r, hrm⟩
    have hins : (Finset.univ.filter fun t : Fin m ↦ t.val < r + 1) =
        insert t0 (Finset.univ.filter fun t : Fin m ↦ t.val < r) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, t0]; omega
    rw [hins, Finset.sum_insert (by simp [t0]), ih hrm.le,
      progressivePrefixBitSum_succ_fin K w order t0, add_comm]

/-- Exact progressive ceiling-allocation recurrence for `progressiveSortedBits`. -/
theorem progressiveSortedBits_eq {m : ℕ} (K : ℤ) (w : Fin m → ℝ) (order : Fin m ≃ Fin m)
    (t : Fin m) : progressiveSortedBits K w order t = ⌈((K : ℝ) -
      ∑ t' : Fin m with t'.val < t.val, (progressiveSortedBits K w order t' : ℝ)) *
      (w (order t) / ∑ t' : Fin m with t.val ≤ t'.val, w (order t'))⌉ := by
  rw [progressiveSortedBits_def, progressiveStepBits_def, tailWeightSum_def,
    ← sum_progressiveSortedBits_lt K w order t.isLt.le, Int.cast_sub, Int.cast_sum]

/-- At the last sorted step `⟨m - 1, _⟩`, `progressiveSortedBits` allocates all remaining bits. -/
theorem progressiveSortedBits_last {m : ℕ} (hm : 0 < m) (K : ℤ) (w : Fin m → ℝ)
    (order : Fin m ≃ Fin m) (hlast : w (order ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) ≠ 0) :
    progressiveSortedBits K w order ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ =
      K - progressivePrefixBitSum K w order (m - 1) := by
  rw [progressiveSortedBits_def, tailWeightSum_last hm w order]
  exact progressiveStepBits_self _ hlast rfl

/-- Existence of a sorting permutation `order : Fin m ≃ Fin m` placing `w ∘ order` in
nonincreasing order (Step 4 of Algorithm 1). -/
theorem exists_antitone_perm {m : ℕ} (w : Fin m → ℝ) :
    ∃ order : Fin m ≃ Fin m, Antitone (w ∘ order) := by
  induction m with
  | zero => exact ⟨Equiv.refl (Fin 0), fun i _ _ ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨kMax, _, hkMax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
    let σ₀ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 kMax
    obtain ⟨order', hanti'⟩ := ih fun j : Fin m ↦ w (σ₀ j.succ)
    let σ₁ : Fin (m + 1) ≃ Fin (m + 1) :=
      { toFun := Fin.cases 0 fun j ↦ (order' j).succ
        invFun := Fin.cases 0 fun j ↦ (order'.symm j).succ
        left_inv := fun i ↦ by refine Fin.cases rfl (fun j ↦ ?_) i; simp
        right_inv := fun i ↦ by refine Fin.cases rfl (fun j ↦ ?_) i; simp }
    refine ⟨σ₁.trans σ₀, fun a b ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · intro _; dsimp [σ₁, σ₀]; rw [Equiv.swap_apply_left]; exact hkMax _ (Finset.mem_univ _)
    · refine Fin.cases ?_ (fun j ↦ ?_) b
      · intro h0; have hval : i.succ.val ≤ (0 : Fin (m + 1)).val := h0; simp at hval
      · intro hij; dsimp [σ₁]; exact hanti' (Fin.succ_le_succ_iff.mp hij)

/-- Exact bit-sum conservation across sorted subchannels for `0 < m` and nonzero final weight. -/
theorem sum_progressiveSortedBits_eq {m : ℕ} (hm : 0 < m) (K : ℤ) (w : Fin m → ℝ)
    (order : Fin m ≃ Fin m) (hlast : w (order ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) ≠ 0) :
    (∑ t : Fin m, progressiveSortedBits K w order t) = K := by
  have hall : (Finset.univ.filter fun t : Fin m ↦ t.val < m) = Finset.univ := by ext t; simp
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hpref_m : progressivePrefixBitSum K w order m =
      progressivePrefixBitSum K w order (lastIdx.val + 1) := by congr 1; dsimp [lastIdx]; omega
  rw [← hall, sum_progressiveSortedBits_lt K w order le_rfl, hpref_m,
    progressivePrefixBitSum_succ_fin, progressiveSortedBits_last hm K w order hlast]; ring

/-- Exact bit-sum conservation across component polar codes for `0 < m`, nonzero final weight. -/
theorem sum_progressiveAllocatedBits_eq {m : ℕ} (hm : 0 < m) (K : ℤ) (w : Fin m → ℝ)
    (order : Fin m ≃ Fin m) (hlast : w (order ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) ≠ 0) :
    (∑ k : Fin m, progressiveAllocatedBits K w order k) = K := by
  simp_rw [progressiveAllocatedBits_def]; rw [Equiv.sum_comp order.symm]
  exact sum_progressiveSortedBits_eq hm K w order hlast

private lemma progressivePrefixBitSum_eq_of_tailWeightSum_eq_zero {m : ℕ} (K : ℤ)
    {w : Fin m → ℝ} (hw : ∀ k, 0 ≤ w k) (order : Fin m ≃ Fin m)
    (hpos : 0 < ∑ k : Fin m, w k) {r : ℕ} (hr : r ≤ m) (hzero : tailWeightSum w order r = 0) :
    progressivePrefixBitSum K w order r = K := by
  induction r with
  | zero => rw [tailWeightSum_zero] at hzero; linarith
  | succ r ih =>
    have hrm : r < m := by omega
    rw [progressivePrefixBitSum_succ_of_lt K w order hrm]
    rcases eq_or_lt_of_le (tailWeightSum_nonneg hw order r) with hr0 | hrpos
    · have hw0 : w (order ⟨r, hrm⟩) = 0 :=
        le_antisymm ((weight_le_tailWeightSum hw order ⟨r, hrm⟩).trans hr0.symm.le) (hw _)
      rw [ih hrm.le hr0.symm, hw0, ← hr0, progressiveStepBits_def]; simp
    · have hcur : w (order ⟨r, hrm⟩) = tailWeightSum w order r := by
        rw [tailWeightSum_eq_add_succ w order hrm, hzero, add_zero]
      rw [progressiveStepBits_self _ hrpos.ne' hcur]; ring

/-- Exact bit-sum conservation across sorted subchannels for any antitone nonnegative weights with
strictly positive total weight (allowing trailing zero-capacity subchannels). -/
theorem sum_progressiveSortedBits_eq_of_antitone {m : ℕ} (K : ℤ) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) {order : Fin m ≃ Fin m} (hanti : Antitone (w ∘ order))
    (hpos : 0 < ∑ k : Fin m, w k) :
    (∑ t : Fin m, progressiveSortedBits K w order t) = K := by
  have hm : 0 < m := by
    by_contra hm0; have : m = 0 := by omega
    subst this; simp at hpos
  have hw0_pos : 0 < w (order ⟨0, hm⟩) := by
    by_contra hle
    have h0 : w (order ⟨0, hm⟩) = 0 := le_antisymm (not_lt.mp hle) (hw _)
    have hall0 : ∑ k : Fin m, w k = 0 := by
      rw [← Equiv.sum_comp order w]
      exact Finset.sum_eq_zero fun t _ ↦ le_antisymm ((hanti (Nat.zero_le t.val)).trans h0.le)
        (hw _)
    linarith
  have _ := hw0_pos
  have hall : (Finset.univ.filter fun t : Fin m ↦ t.val < m) = Finset.univ := by ext t; simp
  rw [← hall, sum_progressiveSortedBits_lt K w order le_rfl]
  exact progressivePrefixBitSum_eq_of_tailWeightSum_eq_zero K hw order hpos le_rfl
    (tailWeightSum_eq_zero_of_ge w order le_rfl)

/-- Exact bit-sum conservation across component polar codes for any antitone nonnegative weights
with strictly positive total weight. -/
theorem sum_progressiveAllocatedBits_eq_of_antitone {m : ℕ} (K : ℤ) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) {order : Fin m ≃ Fin m} (hanti : Antitone (w ∘ order))
    (hpos : 0 < ∑ k : Fin m, w k) :
    (∑ k : Fin m, progressiveAllocatedBits K w order k) = K := by
  simp_rw [progressiveAllocatedBits_def]; rw [Equiv.sum_comp order.symm]
  exact sum_progressiveSortedBits_eq_of_antitone K hw hanti hpos

/-- Prefix sums remain in `[0, K]` at every step when `0 ≤ K` and all weights are nonnegative. -/
theorem progressivePrefixBitSum_nonneg_and_le {m : ℕ} {K : ℤ} (hK : 0 ≤ K) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) (order : Fin m ≃ Fin m) (r : ℕ) :
    0 ≤ progressivePrefixBitSum K w order r ∧ progressivePrefixBitSum K w order r ≤ K := by
  induction r with
  | zero => exact ⟨le_rfl, hK⟩
  | succ r ih =>
    by_cases hr : r < m
    · rw [progressivePrefixBitSum_succ_of_lt K w order hr]
      have hrem := sub_nonneg.mpr ih.2
      have hnn := progressiveStepBits_nonneg hrem (hw (order ⟨r, hr⟩))
        (tailWeightSum_nonneg hw order r)
      have hle := progressiveStepBits_le hrem (weight_le_tailWeightSum hw order ⟨r, hr⟩)
        (tailWeightSum_nonneg hw order r)
      exact ⟨add_nonneg ih.1 hnn, by linarith⟩
    · rw [progressivePrefixBitSum, dite_eq_right hr]; exact ih

/-- Nonnegativity of sorted bit allocations when `0 ≤ K` and weights are nonnegative. -/
theorem progressiveSortedBits_nonneg {m : ℕ} {K : ℤ} (hK : 0 ≤ K) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) (order : Fin m ≃ Fin m) (t : Fin m) :
    0 ≤ progressiveSortedBits K w order t :=
  progressiveStepBits_nonneg (sub_nonneg.mpr (progressivePrefixBitSum_nonneg_and_le hK hw order
    t.val).2) (hw (order t)) (tailWeightSum_nonneg hw order t.val)

/-- Upper bound `progressiveSortedBits K w order t ≤ K`. -/
theorem progressiveSortedBits_le {m : ℕ} {K : ℤ} (hK : 0 ≤ K) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) (order : Fin m ≃ Fin m) (t : Fin m) :
    progressiveSortedBits K w order t ≤ K := by
  have hpref := progressivePrefixBitSum_nonneg_and_le hK hw order t.val
  have hstep := progressiveStepBits_le (sub_nonneg.mpr hpref.2)
    (weight_le_tailWeightSum hw order t) (tailWeightSum_nonneg hw order t.val)
  linarith [progressiveSortedBits_def K w order t, hpref.1]

/-- Nonnegativity of component bit allocations when `0 ≤ K` and weights are nonnegative. -/
theorem progressiveAllocatedBits_nonneg {m : ℕ} {K : ℤ} (hK : 0 ≤ K) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) (order : Fin m ≃ Fin m) (k : Fin m) :
    0 ≤ progressiveAllocatedBits K w order k :=
  progressiveSortedBits_nonneg hK hw order (order.symm k)

/-- Upper bound `progressiveAllocatedBits K w order k ≤ K`. -/
theorem progressiveAllocatedBits_le {m : ℕ} {K : ℤ} (hK : 0 ≤ K) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) (order : Fin m ≃ Fin m) (k : Fin m) :
    progressiveAllocatedBits K w order k ≤ K :=
  progressiveSortedBits_le hK hw order (order.symm k)

/-- Full MLC-PCM regime invariant: whenever `K ≤ N * ∑ k, w k` for nonnegative weights,
`K - progressivePrefixBitSum K w order r ≤ N * tailWeightSum w order r`. -/
theorem progressivePrefixBitSum_sub_le_mul_tailWeightSum {m : ℕ} (N K : ℕ) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) (order : Fin m ≃ Fin m)
    (hKN : (K : ℝ) ≤ (N : ℝ) * ∑ k : Fin m, w k) (r : ℕ) :
    ((K : ℤ) - progressivePrefixBitSum (K : ℤ) w order r : ℝ) ≤
      (N : ℝ) * tailWeightSum w order r := by
  induction r with
  | zero =>
    rw [progressivePrefixBitSum_zero, Int.cast_zero, sub_zero, Int.cast_natCast, tailWeightSum_zero]
    exact hKN
  | succ r ih =>
    by_cases hr : r < m
    · rw [progressivePrefixBitSum_succ_of_lt (K : ℤ) w order hr, Int.cast_add,
        progressiveStepBits_def]
      set rem : ℤ := (K : ℤ) - progressivePrefixBitSum (K : ℤ) w order r
      set wc : ℝ := w (order ⟨r, hr⟩)
      set wr : ℝ := tailWeightSum w order r
      set wr' : ℝ := tailWeightSum w order (r + 1)
      have hceil : (rem : ℝ) * (wc / wr) ≤ (⌈(rem : ℝ) * (wc / wr)⌉ : ℝ) := Int.le_ceil _
      have hdecomp : wr = wc + wr' := tailWeightSum_eq_add_succ w order hr
      have hwr'_nn : 0 ≤ wr' := tailWeightSum_nonneg hw order (r + 1)
      have hrem_cast : (rem : ℝ) =
          ((K : ℤ) : ℝ) - (progressivePrefixBitSum (K : ℤ) w order r : ℝ) := Int.cast_sub _ _
      rcases eq_or_lt_of_le (tailWeightSum_nonneg hw order r) with hwr0 | hwrpos
      · have hwr0' : wr = 0 := hwr0.symm
        have hrem0 : (rem : ℝ) ≤ 0 := by simpa [rem, wr, hwr0', hrem_cast] using ih
        have hwr'0 : wr' = 0 := by linarith [hw (order ⟨r, hr⟩)]
        rw [hwr'0, mul_zero]
        have h2 : (rem : ℝ) * (wc / wr) = 0 := by simp [hwr0']
        linarith
      · have hratio : (rem : ℝ) - (rem : ℝ) * (wc / wr) = (rem : ℝ) * (wr' / wr) := by
          have h1 : (rem : ℝ) * (wc / wr) + (rem : ℝ) * (wr' / wr) =
              (rem : ℝ) * ((wc + wr') / wr) := by ring
          rw [← hdecomp, div_self hwrpos.ne', mul_one] at h1
          linarith
        have hmul : (rem : ℝ) * (wr' / wr) ≤ (N : ℝ) * wr * (wr' / wr) :=
          mul_le_mul_of_nonneg_right (by rw [hrem_cast]; exact ih) (div_nonneg hwr'_nn hwrpos.le)
        have hcancel : (N : ℝ) * wr * (wr' / wr) = (N : ℝ) * wr' := by
          rw [mul_assoc, mul_div_cancel₀ _ hwrpos.ne']
        linarith
    · rw [progressivePrefixBitSum, dite_eq_right hr,
        tailWeightSum_eq_zero_of_ge w order (by omega : m ≤ r + 1)]
      rwa [tailWeightSum_eq_zero_of_ge w order (by omega : m ≤ r)] at ih

/-- Exact integer bit-sum conservation across the full MLC-PCM capacity regime
`K ≤ N * ∑ k, w k`. -/
theorem sum_progressiveAllocatedBits_eq_of_le_mul_sum {m : ℕ} (N K : ℕ) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) (order : Fin m ≃ Fin m)
    (hKN : (K : ℝ) ≤ (N : ℝ) * ∑ k : Fin m, w k) :
    (∑ k : Fin m, progressiveAllocatedBits (K : ℤ) w order k) = (K : ℤ) := by
  have hinv := progressivePrefixBitSum_sub_le_mul_tailWeightSum N K hw order hKN m
  rw [tailWeightSum_eq_zero_of_ge w order le_rfl, mul_zero, sub_nonpos, Int.cast_le] at hinv
  have hpref_eq : progressivePrefixBitSum (K : ℤ) w order m = (K : ℤ) :=
    le_antisymm (progressivePrefixBitSum_nonneg_and_le (Int.natCast_nonneg K) hw order m).2 hinv
  have hall : (Finset.univ.filter fun t : Fin m ↦ t.val < m) = Finset.univ := by ext t; simp
  simp_rw [progressiveAllocatedBits_def]
  rw [Equiv.sum_comp order.symm, ← hall, sum_progressiveSortedBits_lt (K : ℤ) w order le_rfl,
    hpref_eq]

/-- Exact natural-number bit-sum conservation across the full MLC-PCM capacity regime
`K ≤ N * ∑ k, w k`. -/
theorem sum_toNat_progressiveAllocatedBits_eq_of_le_mul_sum {m : ℕ} (N K : ℕ) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) (order : Fin m ≃ Fin m)
    (hKN : (K : ℝ) ≤ (N : ℝ) * ∑ k : Fin m, w k) :
    (∑ k : Fin m, (progressiveAllocatedBits (K : ℤ) w order k).toNat) = K := by
  have hcast : ((∑ k : Fin m, (progressiveAllocatedBits (K : ℤ) w order k).toNat : ℕ) : ℤ) =
      (K : ℤ) := by
    rw [Nat.cast_sum]
    simp_rw [fun k ↦ Int.toNat_of_nonneg
      (progressiveAllocatedBits_nonneg (Int.natCast_nonneg K) hw order k)]
    exact sum_progressiveAllocatedBits_eq_of_le_mul_sum N K hw order hKN
  exact Int.ofNat.inj hcast

/-- Per-component blocklength bound `(progressiveAllocatedBits (K : ℤ) w order k).toNat ≤ N`
across the full MLC-PCM capacity regime `0 ≤ K ≤ N * ∑ k, w k ≤ m * N` whenever `0 ≤ w k ≤ 1`. -/
theorem toNat_progressiveAllocatedBits_le_of_le_mul_sum {m : ℕ} (N K : ℕ) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1) (order : Fin m ≃ Fin m)
    (hKN : (K : ℝ) ≤ (N : ℝ) * ∑ k : Fin m, w k) (k : Fin m) :
    (progressiveAllocatedBits (K : ℤ) w order k).toNat ≤ N := by
  refine Int.toNat_le.mpr ?_
  rw [progressiveAllocatedBits_def, progressiveSortedBits_def, progressiveStepBits_def,
    Int.ceil_le, Int.cast_natCast]
  set t : Fin m := order.symm k
  have hinv := progressivePrefixBitSum_sub_le_mul_tailWeightSum N K hw order hKN t.val
  set rem : ℤ := (K : ℤ) - progressivePrefixBitSum (K : ℤ) w order t.val
  set wc : ℝ := w (order t)
  set wr : ℝ := tailWeightSum w order t.val
  rcases eq_or_lt_of_le (tailWeightSum_nonneg hw order t.val) with hwr0 | hwrpos
  · simp [wr, ← hwr0]
  · have hmul : (rem : ℝ) * (wc / wr) ≤ (N : ℝ) * wr * (wc / wr) :=
      mul_le_mul_of_nonneg_right (by rw [Int.cast_sub]; exact hinv)
        (div_nonneg (hw (order t)) hwrpos.le)
    have hcancel : (N : ℝ) * wr * (wc / wr) = (N : ℝ) * wc := by
      rw [mul_assoc, mul_div_cancel₀ _ hwrpos.ne']
    have hw_le : (N : ℝ) * wc ≤ (N : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg N) (hw1 (order t))
    linarith

/-- Component polar code information sets $\mathcal{A}_1, \dots, \mathcal{A}_m \subseteq
\mathrm{Fin}\,N$ constructed by selecting the top
`(progressiveAllocatedBits (K : ℤ) w order k).toNat` most reliable indices under
`polarSeq : Fin N ↪ Fin N` (Algorithm 1, line 204). -/
@[expose] def progressiveInfoSets {m : ℕ} (N K : ℕ) (w : Fin m → ℝ) (order : Fin m ≃ Fin m)
    (polarSeq : Fin N ↪ Fin N) : Fin m → Finset (Fin N) :=
  fun k ↦ (Finset.univ.filter fun i : Fin N ↦
    i.val < (progressiveAllocatedBits (K : ℤ) w order k).toNat).image polarSeq

/-- Definitional unfolding of `progressiveInfoSets`. -/
lemma progressiveInfoSets_def {m : ℕ} (N K : ℕ) (w : Fin m → ℝ) (order : Fin m ≃ Fin m)
    (polarSeq : Fin N ↪ Fin N) (k : Fin m) :
    progressiveInfoSets N K w order polarSeq k = (Finset.univ.filter fun i : Fin N ↦
      i.val < (progressiveAllocatedBits (K : ℤ) w order k).toNat).image polarSeq := rfl

private lemma card_filter_lt_fin {N c : ℕ} (hc : c ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.val < c).card = c := by
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < c
  let e : Fin c ≃ ↥S := ⟨fun j ↦ ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩,
    fun i ↦ ⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩, fun _ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  rw [← Fintype.card_coe S, ← Fintype.card_congr e, Fintype.card_fin]

/-- Each component polar code receives `(progressiveAllocatedBits (K : ℤ) w order k).toNat`
information bits whenever that count is at most `N`. -/
theorem componentInfoBits_progressiveInfoSets_eq {m : ℕ} (N K : ℕ) (w : Fin m → ℝ)
    (order : Fin m ≃ Fin m) (polarSeq : Fin N ↪ Fin N) (k : Fin m)
    (hle : (progressiveAllocatedBits (K : ℤ) w order k).toNat ≤ N) :
    (progressiveInfoSets N K w order polarSeq k).card =
      (progressiveAllocatedBits (K : ℤ) w order k).toNat := by
  rw [progressiveInfoSets_def, Finset.card_image_of_injective _ polarSeq.injective]
  exact card_filter_lt_fin hle

/-- Across the full MLC-PCM capacity regime `0 ≤ K ≤ N * ∑ k, w k` with `0 ≤ w k ≤ 1`,
`progressiveInfoSets` allocates `totalInfoBits = K` total information bits. -/
theorem totalInfoBits_progressiveInfoSets_eq_of_le_mul_sum {m : ℕ} (N K : ℕ) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1) (order : Fin m ≃ Fin m)
    (hKN : (K : ℝ) ≤ (N : ℝ) * ∑ k : Fin m, w k) (polarSeq : Fin N ↪ Fin N) :
    totalInfoBits (progressiveInfoSets N K w order polarSeq) = K := by
  rw [totalInfoBits_def]
  simp_rw [fun k ↦ componentInfoBits_progressiveInfoSets_eq N K w order polarSeq k
    (toNat_progressiveAllocatedBits_le_of_le_mul_sum N K hw hw1 order hKN k)]
  exact sum_toNat_progressiveAllocatedBits_eq_of_le_mul_sum N K hw order hKN

/-- Existence of a sorted progressive rate-filling construction achieving `totalInfoBits = K`
for any weights `0 ≤ w k ≤ 1` with `K ≤ N * ∑ k, w k`. -/
theorem exists_progressiveInfoSets_of_antitone {m : ℕ} (N K : ℕ) {w : Fin m → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1)
    (hKN : (K : ℝ) ≤ (N : ℝ) * ∑ k : Fin m, w k) (polarSeq : Fin N ↪ Fin N) :
    ∃ order : Fin m ≃ Fin m, Antitone (w ∘ order) ∧
      totalInfoBits (progressiveInfoSets N K w order polarSeq) = K := by
  obtain ⟨order, hanti⟩ := exists_antitone_perm w
  exact ⟨order, hanti,
    totalInfoBits_progressiveInfoSets_eq_of_le_mul_sum N K hw hw1 order hKN polarSeq⟩

/-- Existence of an RF-I progressive rate-filling construction for surrogate channel `Wbar` and
bijective labeling `φ : (Fin m → ZMod 2) ≃ X` whenever `K ≤ N * I(Wbar)`. -/
theorem exists_rfIProgressiveInfoSets {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {m : ℕ} (Wbar : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) ≃ X) (N K : ℕ)
    (hKN : (K : ℝ) ≤ (N : ℝ) * symCapacity Wbar) (polarSeq : Fin N ↪ Fin N) :
    ∃ order : Fin m ≃ Fin m,
      Antitone ((fun k : Fin m ↦ symCapacity (bitSubchannel Wbar φ k)) ∘ order) ∧
      totalInfoBits (progressiveInfoSets N K
        (fun k : Fin m ↦ symCapacity (bitSubchannel Wbar φ k)) order polarSeq) = K := by
  have hsum := sum_bitSubchannel_symCapacity_eq Wbar φ
  exact exists_progressiveInfoSets_of_antitone N K
    (fun k ↦ symCapacity_nonneg (bitSubchannel Wbar φ k))
    (fun k ↦ symCapacity_le_one (bitSubchannel Wbar φ k)) (by rwa [hsum]) polarSeq

end ProgressiveRateFillingAlgorithm


end Papers.arxiv_2011_10308

end
