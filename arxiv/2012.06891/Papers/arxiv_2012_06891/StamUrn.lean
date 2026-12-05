module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Fixed
   points of a random restricted growth sequence", arXiv:2012.06891v1,
   https://arxiv.org/abs/2012.06891. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06891.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Embedding.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Stam's Urn Algorithm and Uniform Generation of Restricted Growth Sequences

This module formalizes Stam's randomized urn-and-box generator for uniformly random set partitions
and restricted growth sequences, together with conditional transition probabilities, occupied-box
recurrences, closed-form Stirling distributions, and stepwise box-label laws from Section 3 of
Toufik Mansour and Reza Rastegar, *Fixed points of a random restricted growth
sequence* (`arXiv:2012.06891v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_06891.stamBoxWeight`, `Papers.arxiv_2012_06891.hasSum_stamBoxWeight`,
  `Papers.arxiv_2012_06891.stamBoxPMF`: Stam's box-count distribution $\mu_n$.
- `Papers.arxiv_2012_06891.ballPlacementPMF`, `Papers.arxiv_2012_06891.occupiedBoxes`,
  `Papers.arxiv_2012_06891.numOccupied`, `Papers.arxiv_2012_06891.stamOccupiedCount`,
  `Papers.arxiv_2012_06891.stamPartition`, `Papers.arxiv_2012_06891.stamRGS`,
  `Papers.arxiv_2012_06891.stamLabel`, `Papers.arxiv_2012_06891.stamLabel_empty_step`,
  `Papers.arxiv_2012_06891.stamLabel_occupied_step`,
  `Papers.arxiv_2012_06891.numFixedPoints_stamRGS_eq_sup_occupied`,
  `Papers.arxiv_2012_06891.numFixedPoints_stamRGS_eq_sup_strictMono_label`:
  ball-placement model, stepwise laws, and $\mathcal{J}$ characterizations.
- `Papers.arxiv_2012_06891.condProbOccupied`, `Papers.arxiv_2012_06891.condProbOccupiedJoint`,
  `Papers.arxiv_2012_06891.condProbOccupied_step_succ_div`,
  `Papers.arxiv_2012_06891.condProbOccupied_step_same_div`,
  `Papers.arxiv_2012_06891.condProbOccupied_recurrence`,
  `Papers.arxiv_2012_06891.condProbOccupied_eq_stirling_mul_descFactorial`,
  `Papers.arxiv_2012_06891.condProbLabelGivenOccupied_eq`: Markov transitions and closed forms.
- `Papers.arxiv_2012_06891.stamAlgorithmPMF`, `Papers.arxiv_2012_06891.card_filter_stamRGS_eq`,
  `Papers.arxiv_2012_06891.stamAlgorithmPMF_eq_uniformRGSPMF`: Stam's uniformity theorem.

## Source correspondence & errata

Source file: `main.tex` (`arXiv:2012.06891v1`), lines 381–485.
Source discrepancies: None in this section.
-/

public section

open scoped Finset Nat ENNReal

namespace Papers.arxiv_2012_06891

open Combinatorics

/-! ### Stam's Box-Count Distribution $\mu_n$ -/

/-- Real probability weight $\mu_n(m) = \frac{m^n}{m! \, e B_n}$ for Stam's box count. -/
noncomputable def stamBoxWeight (n m : ℕ) : ℝ :=
  (m : ℝ) ^ n / ((m ! : ℝ) * Real.exp 1 * (n.bell : ℝ))
/-- Definitional unfolding of `stamBoxWeight`. -/
theorem stamBoxWeight_def (n m : ℕ) :
    stamBoxWeight n m = (m : ℝ) ^ n / ((m ! : ℝ) * Real.exp 1 * (n.bell : ℝ)) := by rfl
/-- For `1 ≤ n`, Stam's box-count weight at `m = 0` vanishes. -/
@[simp] theorem stamBoxWeight_zero_of_pos {n : ℕ} (hn : 1 ≤ n) : stamBoxWeight n 0 = 0 := by
  rw [stamBoxWeight_def, Nat.cast_zero, zero_pow (by omega), zero_div]
/-- Stam's box-count weights are nonnegative. -/
theorem stamBoxWeight_nonneg (n m : ℕ) : 0 ≤ stamBoxWeight n m := by
  rw [stamBoxWeight_def]; positivity

/-- Dobiński's identity implies that `stamBoxWeight n` sums to `1` over `m : ℕ`. -/
theorem hasSum_stamBoxWeight (n : ℕ) : HasSum (stamBoxWeight n) 1 := by
  have hd := (Real.hasSum_pow_div_factorial_bell n).div_const (Real.exp 1 * (n.bell : ℝ))
  rw [div_self (mul_ne_zero (Real.exp_ne_zero 1) (Nat.cast_ne_zero.2 (bell_pos n).ne'))] at hd
  exact hd.congr_fun fun m ↦ by rw [stamBoxWeight_def, div_div, mul_assoc]

/-- Stam's box-count probability mass function $\mu_n$ on `ℕ`, supported on `m ≥ 1` for `1 ≤ n`. -/
noncomputable def stamBoxPMF (n : ℕ) (hn : 1 ≤ n) : PMF ℕ :=
  ⟨fun m ↦ if m = 0 then 0 else ENNReal.ofReal (stamBoxWeight n m), by
    have hc : (fun m : ℕ ↦ if m = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (stamBoxWeight n m)) =
        fun m ↦ ENNReal.ofReal (stamBoxWeight n m) := by
      ext m; split_ifs with hm
      · subst hm; rw [stamBoxWeight_zero_of_pos hn, ENNReal.ofReal_zero]
      · rfl
    rw [hc, CompleteLattice.summable.hasSum_iff,
      ← ENNReal.ofReal_tsum_of_nonneg (stamBoxWeight_nonneg n) (hasSum_stamBoxWeight n).summable,
      (hasSum_stamBoxWeight n).tsum_eq, ENNReal.ofReal_one]⟩
/-- Stam's box-count distribution assigns zero probability to `m = 0`. -/
@[simp] theorem stamBoxPMF_zero (n : ℕ) (hn : 1 ≤ n) : stamBoxPMF n hn 0 = 0 := by rfl
/-- Evaluation of `stamBoxPMF` as `ENNReal.ofReal (stamBoxWeight n m)` for every `m : ℕ`. -/
theorem stamBoxPMF_apply (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    stamBoxPMF n hn m = ENNReal.ofReal (stamBoxWeight n m) := by
  change (if m = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (stamBoxWeight n m)) = _
  split_ifs with hm
  · subst hm; rw [stamBoxWeight_zero_of_pos hn, ENNReal.ofReal_zero]
  · rfl
/-- Real probability mass `(stamBoxPMF n hn m).toReal = stamBoxWeight n m`. -/
@[simp] theorem toReal_stamBoxPMF_apply (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    (stamBoxPMF n hn m).toReal = stamBoxWeight n m := by
  rw [stamBoxPMF_apply, ENNReal.toReal_ofReal (stamBoxWeight_nonneg n m)]

/-! ### Uniform Ball Placement, Occupied Boxes $N_s$, and Sequential Box Labels $X_i$ -/

/-- Conditional uniform probability mass function $P_m$ on placements `ω : Fin n → Fin m`. -/
noncomputable def ballPlacementPMF (n m : ℕ) (hm : 1 ≤ m) : PMF (Fin n → Fin m) :=
  PMF.ofFintype (fun _ ↦ (((m ^ n : ℕ) : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.2 (Nat.pow_pos hm).ne') (ENNReal.natCast_ne_top _))
/-- Pointwise `ℝ≥0∞` mass `((m ^ n : ℕ) : ℝ≥0∞)⁻¹` under `ballPlacementPMF`. -/
@[simp] theorem ballPlacementPMF_apply (n m : ℕ) (hm : 1 ≤ m) (ω : Fin n → Fin m) :
    ballPlacementPMF n m hm ω = (((m ^ n : ℕ) : ℝ≥0∞))⁻¹ := by rfl
/-- Pointwise real probability `1 / m ^ n` under `ballPlacementPMF`. -/
theorem toReal_ballPlacementPMF_apply (n m : ℕ) (hm : 1 ≤ m) (ω : Fin n → Fin m) :
    (ballPlacementPMF n m hm ω).toReal = 1 / (m : ℝ) ^ n := by
  rw [ballPlacementPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div]

private lemma map_ballPlacementPMF_apply {α : Type*} {n m : ℕ} (hm : 1 ≤ m)
    (f : (Fin n → Fin m) → α) [DecidableEq α] (a : α) :
    (ballPlacementPMF n m hm).map f a =
      (#(Finset.univ.filter fun ω : Fin n → Fin m ↦ f ω = a) : ℝ≥0∞) *
        (((m ^ n : ℕ) : ℝ≥0∞))⁻¹ := by
  rw [PMF.map_apply, tsum_fintype]; simp only [ballPlacementPMF_apply]; rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter fun ω : Fin n → Fin m ↦ a = f ω) =
      Finset.univ.filter fun ω : Fin n → Fin m ↦ f ω = a := by ext ω; simp [eq_comm]
  rw [hf, Finset.sum_const, nsmul_eq_mul]

private lemma toReal_map_ballPlacementPMF_apply {α : Type*} {n m : ℕ} (hm : 1 ≤ m)
    (f : (Fin n → Fin m) → α) [DecidableEq α] (a : α) :
    ((ballPlacementPMF n m hm).map f a).toReal =
      (#(Finset.univ.filter fun ω : Fin n → Fin m ↦ f ω = a) : ℝ) / (m : ℝ) ^ n := by
  rw [map_ballPlacementPMF_apply hm f a, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, div_eq_mul_inv]

/-- The set of boxes occupied after placing balls `0, ..., i` under `ω : Fin n → Fin m`. -/
def occupiedBoxes {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter (· ≤ i)).image ω
/-- Definitional unfolding of `occupiedBoxes`. -/
theorem occupiedBoxes_def {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) :
    occupiedBoxes ω i = (Finset.univ.filter (· ≤ i)).image ω := by rfl

/-- Number of nonempty boxes right after placing ball `i : Fin n` ($N_{i.1 + 1}$). -/
def numOccupied {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) : ℕ := #(occupiedBoxes ω i)
/-- Definitional unfolding of `numOccupied`. -/
theorem numOccupied_def {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) :
    numOccupied ω i = #(occupiedBoxes ω i) := by rfl

/-- Number $N_s(\omega)$ of nonempty boxes after the first `s` balls have been placed. -/
def stamOccupiedCount {n m : ℕ} (ω : Fin n → Fin m) (s : ℕ) : ℕ :=
  #((Finset.univ.filter (fun j : Fin n ↦ j.1 < s)).image ω)
/-- Definitional unfolding of `stamOccupiedCount`. -/
theorem stamOccupiedCount_def {n m : ℕ} (ω : Fin n → Fin m) (s : ℕ) :
    stamOccupiedCount ω s = #((Finset.univ.filter (fun j : Fin n ↦ j.1 < s)).image ω) := by rfl
/-- Before any balls are placed (`s = 0`), zero boxes are occupied. -/
@[simp] theorem stamOccupiedCount_zero {n m : ℕ} (ω : Fin n → Fin m) :
    stamOccupiedCount ω 0 = 0 := by simp [stamOccupiedCount_def]
/-- `numOccupied ω i` agrees with `stamOccupiedCount ω (i.1 + 1)`. -/
theorem numOccupied_eq_stamOccupiedCount {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) :
    numOccupied ω i = stamOccupiedCount ω (i.1 + 1) := by
  rw [numOccupied_def, occupiedBoxes_def, stamOccupiedCount_def]
  exact congrArg Finset.card (congrArg (Finset.image ω) (by ext j; simp))

/-- After placing the first ball (`s = 1`, `1 ≤ n`), `stamOccupiedCount ω 1 = 1` ($N_1 = 1$). -/
@[simp] theorem stamOccupiedCount_one {n m : ℕ} (hn : 1 ≤ n) (ω : Fin n → Fin m) :
    stamOccupiedCount ω 1 = 1 := by
  rw [stamOccupiedCount_def]
  have hf : Finset.univ.filter (fun j : Fin n ↦ j.1 < 1) = {⟨0, hn⟩} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  rw [hf, Finset.image_singleton, Finset.card_singleton]

/-- After all `n` balls are placed, `stamOccupiedCount ω n` equals `#(Finset.univ.image ω)`. -/
theorem stamOccupiedCount_self {n m : ℕ} (ω : Fin n → Fin m) :
    stamOccupiedCount ω n = #(Finset.univ.image ω) := by
  rw [stamOccupiedCount_def]
  exact congrArg Finset.card (congrArg (Finset.image ω) (by ext j; simp))

private lemma card_filter_val_lt {n s : ℕ} (hs : s ≤ n) :
    #(Finset.univ.filter fun j : Fin n ↦ j.1 < s) = s :=
  (Finset.card_bij (fun j _ ↦ j.1)
    (fun _ hj ↦ Finset.mem_range.2 (Finset.mem_filter.1 hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun k hk ↦ ⟨⟨k, (Finset.mem_range.1 hk).trans_le hs⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hk⟩, rfl⟩).trans
    (Finset.card_range s)

/-- The number of occupied boxes after `s` placements is at most `s` ($N_s \le s$). -/
theorem stamOccupiedCount_le_self {n m : ℕ} (ω : Fin n → Fin m) (s : ℕ) :
    stamOccupiedCount ω s ≤ s := by
  rw [stamOccupiedCount_def]; rcases le_or_gt s n with hs | hs
  · exact Finset.card_image_le.trans_eq (card_filter_val_lt hs)
  · exact (Finset.card_image_le.trans (Finset.card_le_univ _)).trans (by simp; omega)

/-- The number of occupied boxes is at most the total number `m` of boxes ($N_s \le m$). -/
theorem stamOccupiedCount_le_boxes {n m : ℕ} (ω : Fin n → Fin m) (s : ℕ) :
    stamOccupiedCount ω s ≤ m := by
  rw [stamOccupiedCount_def]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- For `1 ≤ n` and `1 ≤ s`, at least one box is occupied ($1 \le N_s$). -/
theorem one_le_stamOccupiedCount {n m s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (ω : Fin n → Fin m) :
    1 ≤ stamOccupiedCount ω s := by
  rw [stamOccupiedCount_def, Finset.one_le_card]
  exact ⟨ω ⟨0, hn⟩, Finset.mem_image.2 ⟨⟨0, hn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩, rfl⟩⟩

private lemma image_lt_succ_eq_insert {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1 + 1)).image ω =
      insert (ω i) ((Finset.univ.filter (· < i)).image ω) := by
  rw [← Finset.image_insert]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
    Fin.lt_def]; omega

/-- Fiber set partition of `Finset.univ : Finset (Fin n)` induced by `ω : Fin n → Fin m`. -/
def stamPartition {n m : ℕ} (ω : Fin n → Fin m) : Finpartition (Finset.univ : Finset (Fin n)) where
  parts := (Finset.univ.image ω).image fun b ↦ Finset.univ.filter fun j ↦ ω j = b
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    exact Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ hne
      (by rw [← (Finset.mem_filter.1 hx₁).2, (Finset.mem_filter.1 hx₂).2])
  sup_parts := by
    ext j; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, exists_exists_eq_and]; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨j, rfl⟩⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨b, hb, hemp⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    have hmem : j ∈ Finset.univ.filter (fun r : Fin n ↦ ω r = ω j) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩
    exact Finset.ne_empty_of_mem hmem hemp

/-- The block of `stamPartition ω` containing ball `i` is `{j : Fin n | ω j = ω i}`. -/
@[simp] theorem stamPartition_part {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) :
    (stamPartition ω).part i = Finset.univ.filter fun j ↦ ω j = ω i :=
  (stamPartition ω).part_eq_of_mem
    (Finset.mem_image.2 ⟨ω i, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)

/-- The number of blocks in `stamPartition ω` equals `#(Finset.univ.image ω)`. -/
@[simp] theorem card_parts_stamPartition {n m : ℕ} (ω : Fin n → Fin m) :
    #(stamPartition ω).parts = #(Finset.univ.image ω) := by
  refine Finset.card_image_of_injOn fun b₁ hb₁ b₂ _ heq ↦ ?_
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hb₁
  have hj₁ : j ∈ Finset.univ.filter (fun r : Fin n ↦ ω r = b₁) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
  rw [heq] at hj₁; exact hj.symm.trans (Finset.mem_filter.1 hj₁).2

/-- The $0$-based restricted growth sequence produced by Stam's box-labeling rule on `ω`. -/
noncomputable def stamRGS {n m : ℕ} (ω : Fin n → Fin m) : RestrictedGrowthSeq n :=
  Finpartition.equivRestrictedGrowthSeq n (stamPartition ω)
/-- Definitional unfolding of `stamRGS`. -/
theorem stamRGS_def {n m : ℕ} (ω : Fin n → Fin m) :
    stamRGS ω = Finpartition.equivRestrictedGrowthSeq n (stamPartition ω) := by rfl

/-- The $1$-based sequential box label $X_{i+1}$ assigned to ball `i : Fin n`. -/
noncomputable def stamLabel {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) : ℕ :=
  (stamRGS ω).oneBased i
/-- Definitional unfolding of `stamLabel`. -/
theorem stamLabel_def {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) :
    stamLabel ω i = (stamRGS ω).oneBased i := by rfl
/-- `stamLabel ω i` equals `stamRGS ω i + 1`. -/
@[simp] theorem stamLabel_apply {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) :
    stamLabel ω i = stamRGS ω i + 1 := by rw [stamLabel_def, RestrictedGrowthSeq.oneBased_apply]

/-- Ball `i` belongs to $0$-based block `k` of `stamRGS ω` iff `k` occupied boxes received their
first ball strictly before box `ω i` did. -/
theorem stamRGS_apply_eq_iff {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) (k : ℕ) :
    stamRGS ω i = k ↔
      #((Finset.univ.image ω).filter fun b ↦
        (Finset.univ.filter fun r : Fin n ↦ ω r = b).min <
          (Finset.univ.filter fun r : Fin n ↦ ω r = ω i).min) = k := by
  rw [stamRGS_def, Finpartition.equivRestrictedGrowthSeq_apply_apply, stamPartition_part]
  refine Eq.to_iff (congrArg (· = k) (Eq.symm (Finset.card_bij
    (fun b _ ↦ Finset.univ.filter fun r : Fin n ↦ ω r = b)
    (fun b hb ↦ Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨b, (Finset.mem_filter.1 hb).1, rfl⟩,
      (Finset.mem_filter.1 hb).2⟩) ?_ fun B hB ↦ ?_)))
  · intro b₁ hb₁ b₂ _ heq
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hb₁).1
    have hj₁ : j ∈ Finset.univ.filter (fun r : Fin n ↦ ω r = b₁) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
    rw [heq] at hj₁; exact hj.symm.trans (Finset.mem_filter.1 hj₁).2
  · obtain ⟨b, hb_img, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hB).1
    exact ⟨b, Finset.mem_filter.2 ⟨hb_img, (Finset.mem_filter.1 hB).2⟩, rfl⟩

/-- Two balls `i` and `j` receive the same $0$-based block index in `stamRGS ω` iff `ω i = ω j`. -/
theorem stamRGS_eq_stamRGS_iff {n m : ℕ} (ω : Fin n → Fin m) (i j : Fin n) :
    stamRGS ω i = stamRGS ω j ↔ ω i = ω j := by
  have hp : ((Finpartition.equivRestrictedGrowthSeq n).symm (stamRGS ω)).part j =
      (stamPartition ω).part j := by rw [stamRGS_def, Equiv.symm_apply_apply]
  rw [Finpartition.equivRestrictedGrowthSeq_symm_part, stamPartition_part] at hp
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.1 hp i

/-- Two balls `i` and `j` receive the same $1$-based box label $X$ iff `ω i = ω j`. -/
theorem stamLabel_eq_stamLabel_iff {n m : ℕ} (ω : Fin n → Fin m) (i j : Fin n) :
    stamLabel ω i = stamLabel ω j ↔ ω i = ω j := by
  rw [stamLabel_apply, stamLabel_apply, add_right_cancel_iff, stamRGS_eq_stamRGS_iff]

/-- Characterization of `stamRGS ω = π` by kernel equality `ω i = ω j ↔ π i = π j`. -/
theorem stamRGS_eq_iff {n m : ℕ} (ω : Fin n → Fin m) (π : RestrictedGrowthSeq n) :
    stamRGS ω = π ↔ ∀ i j : Fin n, (ω i = ω j ↔ π i = π j) := by
  refine ⟨fun h i j ↦ h ▸ (stamRGS_eq_stamRGS_iff ω i j).symm, fun hker ↦ ?_⟩
  rw [stamRGS_def]; refine (Finpartition.equivRestrictedGrowthSeq n).symm.injective ?_
  rw [Equiv.symm_apply_apply]
  have hp : ∀ i : Fin n,
      (stamPartition ω).part i = ((Finpartition.equivRestrictedGrowthSeq n).symm π).part i := by
    intro i; rw [stamPartition_part, Finpartition.equivRestrictedGrowthSeq_symm_part]
    ext j; simp [hker j i]
  refine Finpartition.ext (Finset.ext fun B ↦ ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩)
  · obtain ⟨i, hi⟩ := (stamPartition ω).nonempty_of_mem_parts hB
    rw [← (stamPartition ω).part_eq_of_mem hB hi, hp i]
    exact ((Finpartition.equivRestrictedGrowthSeq n).symm π).part_mem.2 (Finset.mem_univ i)
  · obtain ⟨i, hi⟩ := ((Finpartition.equivRestrictedGrowthSeq n).symm π).nonempty_of_mem_parts hB
    rw [← ((Finpartition.equivRestrictedGrowthSeq n).symm π).part_eq_of_mem hB hi, ← hp i]
    exact (stamPartition ω).part_mem.2 (Finset.mem_univ i)

private lemma stamRGS_prefix {n m k : ℕ} (hk : k ≤ n) (ω : Fin n → Fin m) (r : Fin k) :
    stamRGS ω (Fin.castLE hk r) = stamRGS (fun j : Fin k ↦ ω (Fin.castLE hk j)) r := by
  let π' : RestrictedGrowthSeq k := ⟨fun j ↦ stamRGS ω (Fin.castLE hk j), fun j ↦
    ((stamRGS ω).isRestrictedGrowth (Fin.castLE hk j)).trans (Finset.sup_le fun s hs ↦ by
      have hsj : s.1 < j.1 := Fin.lt_def.1 (Finset.mem_filter.1 hs).2
      let s' : Fin k := ⟨s.1, hsj.trans j.isLt⟩
      exact Finset.le_sup (f := fun t : Fin k ↦ stamRGS ω (Fin.castLE hk t) + 1)
        (Finset.mem_filter.2 ⟨Finset.mem_univ s', (Fin.lt_def.2 hsj : s' < j)⟩))⟩
  have heq : stamRGS (fun j : Fin k ↦ ω (Fin.castLE hk j)) = π' :=
    (stamRGS_eq_iff _ π').2 fun r₁ r₂ ↦ (stamRGS_eq_stamRGS_iff ω _ _).symm
  exact (DFunLike.congr_fun heq r).symm

/-- The number of blocks of `stamRGS ω` equals the final occupied box count $N_n(\omega)$. -/
@[simp] theorem numBlocks_stamRGS {n m : ℕ} (ω : Fin n → Fin m) :
    (stamRGS ω).numBlocks = stamOccupiedCount ω n := by
  rw [stamRGS_def, Finpartition.numBlocks_equivRestrictedGrowthSeq, card_parts_stamPartition,
    stamOccupiedCount_self]

/-- Empty-box transition law: if ball `i` lands in a box not occupied by any `j < i`, then
$X_{i+1} = N_i + 1$ and $N_{i+1} = N_i + 1$. -/
theorem stamLabel_empty_step {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n)
    (hemp : ω i ∉ (Finset.univ.filter (· < i)).image ω) :
    stamLabel ω i = stamOccupiedCount ω i.1 + 1 ∧
      stamOccupiedCount ω (i.1 + 1) = stamOccupiedCount ω i.1 + 1 := by
  have hflt : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) = Finset.univ.filter (· < i) := by
    ext j; simp
  refine ⟨?_, by rw [stamOccupiedCount_def, image_lt_succ_eq_insert,
    Finset.card_insert_of_notMem hemp, stamOccupiedCount_def, hflt]⟩
  rw [stamLabel_apply, add_right_cancel_iff]
  refine (stamRGS_apply_eq_iff ω i (stamOccupiedCount ω i.1)).2 ?_
  let fi := Finset.univ.filter fun r : Fin n ↦ ω r = ω i
  have hfi : fi.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
  have hmin : fi.min = (i : WithTop (Fin n)) := by
    rw [← Finset.coe_min' hfi]
    exact congrArg (fun x : Fin n ↦ (x : WithTop (Fin n)))
      (le_antisymm (Finset.min'_le fi i (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩))
        (Finset.le_min' fi hfi i fun r hr ↦ not_lt.1 fun hlt ↦ hemp
          (Finset.mem_image.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hlt⟩,
            (Finset.mem_filter.1 hr).2⟩)))
  rw [stamOccupiedCount_def, hflt]; congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨r₀, hr₀⟩, hm⟩ ↦ ?_, fun ⟨r, hri, hrb⟩ ↦ ?_⟩
  · let fb := Finset.univ.filter fun r : Fin n ↦ ω r = b
    have hfb : fb.Nonempty := ⟨r₀, Finset.mem_filter.2 ⟨Finset.mem_univ r₀, hr₀⟩⟩
    rw [hmin, ← Finset.coe_min' hfb, WithTop.coe_lt_coe] at hm
    exact ⟨fb.min' hfb, hm, (Finset.mem_filter.1 (fb.min'_mem hfb)).2⟩
  · subst hrb; let fb := Finset.univ.filter fun s : Fin n ↦ ω s = ω r
    have hfb : fb.Nonempty := ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, rfl⟩⟩
    refine ⟨⟨r, rfl⟩, ?_⟩; rw [hmin, ← Finset.coe_min' hfb, WithTop.coe_lt_coe]
    exact (Finset.min'_le fb r (Finset.mem_filter.2 ⟨Finset.mem_univ r, rfl⟩)).trans_lt hri

/-- Previously-occupied-box transition law: if ball `i` lands in a box occupied before `i`, then
there is a first ball `j < i` in box `ω i`, and $X_{i+1} = X_{j+1}$ while $N_{i+1} = N_i$. -/
theorem stamLabel_occupied_step {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n)
    (hocc : ω i ∈ (Finset.univ.filter (· < i)).image ω) :
    stamOccupiedCount ω (i.1 + 1) = stamOccupiedCount ω i.1 ∧
      ∃ j : Fin n, j < i ∧ ω j = ω i ∧ (∀ r : Fin n, r < j → ω r ≠ ω i) ∧
        stamLabel ω i = stamLabel ω j := by
  have hflt : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) = Finset.univ.filter (· < i) := by
    ext j; simp
  refine ⟨by rw [stamOccupiedCount_def, image_lt_succ_eq_insert, Finset.insert_eq_of_mem hocc,
    stamOccupiedCount_def, hflt], ?_⟩
  obtain ⟨r₀, hr₀lt, hr₀eq⟩ := Finset.mem_image.1 hocc
  let S := Finset.univ.filter fun r : Fin n ↦ ω r = ω i
  have hS : S.Nonempty := ⟨r₀, Finset.mem_filter.2 ⟨Finset.mem_univ r₀, hr₀eq⟩⟩
  let j := S.min' hS
  have hj : ω j = ω i := (Finset.mem_filter.1 (S.min'_mem hS)).2
  exact ⟨j, (Finset.min'_le S r₀ (Finset.mem_filter.2 ⟨Finset.mem_univ r₀, hr₀eq⟩)).trans_lt
      (Finset.mem_filter.1 hr₀lt).2, hj,
    fun r hr hreq ↦ hr.not_ge (Finset.min'_le S r (Finset.mem_filter.2 ⟨Finset.mem_univ r, hreq⟩)),
    (stamLabel_eq_stamLabel_iff ω i j).2 hj.symm⟩

/-- Monotonicity of `stamOccupiedCount ω s` in the prefix length `s`. -/
theorem stamOccupiedCount_mono {n m : ℕ} (ω : Fin n → Fin m) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    stamOccupiedCount ω s₁ ≤ stamOccupiedCount ω s₂ :=
  Finset.card_le_card (Finset.image_subset_image fun j hj ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ j, (Finset.mem_filter.1 hj).2.trans_le h⟩)

private lemma stamOccupiedCount_succ_le {n m : ℕ} (ω : Fin n → Fin m) {s : ℕ} (hs : s < n) :
    stamOccupiedCount ω (s + 1) ≤ stamOccupiedCount ω s + 1 := by
  let is : Fin n := ⟨s, hs⟩
  by_cases hocc : ω is ∈ (Finset.univ.filter (· < is)).image ω
  · have h := (stamLabel_occupied_step ω is hocc).1; dsimp [is] at h; omega
  · have h := (stamLabel_empty_step ω is hocc).2; dsimp [is] at h; omega

/-- Prefix equivalence between `stamOccupiedCount ω s = s` and all first `s` positions of
`stamRGS ω` being fixed points (`s ≤ n`). -/
theorem le_numFixedPoints_stamRGS_iff {n m s : ℕ} (hs : s ≤ n) (ω : Fin n → Fin m) :
    s ≤ numFixedPoints (stamRGS ω) ↔ stamOccupiedCount ω s = s := by
  have hle : s ≤ numFixedPoints (stamRGS ω) ↔ ∀ i : Fin n, i.1 < s → stamRGS ω i = i.1 := by
    refine ⟨fun h i hi ↦ (apply_eq_coe_iff_lt_numFixedPoints (stamRGS ω) i).2 (hi.trans_le h),
      fun h ↦ ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · exact Nat.zero_le _
    · have hm := (apply_eq_coe_iff_lt_numFixedPoints (stamRGS ω) ⟨s - 1, by omega⟩).1
        (h ⟨s - 1, by omega⟩ (by dsimp; omega))
      dsimp at hm; omega
  rw [hle]
  let S := Finset.univ.filter fun j : Fin n ↦ j.1 < s
  have hS : #S = s := card_filter_val_lt hs
  refine ⟨fun hfix ↦ ?_, fun hocc i hi ↦ ?_⟩
  · change #(S.image ω) = s; rw [← hS]
    refine Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ heq ↦ Fin.ext ?_
    have hrg := (stamRGS_eq_stamRGS_iff ω i₁ i₂).2 heq
    rwa [hfix i₁ (Finset.mem_filter.1 hi₁).2, hfix i₂ (Finset.mem_filter.1 hi₂).2] at hrg
  · have hinj : Set.InjOn ω (S : Set (Fin n)) := by
      rw [← Finset.card_image_iff]; simpa only [stamOccupiedCount_def, hS] using hocc
    have hsub : ((Finset.univ.filter fun j : Fin n ↦ j.1 < i.1) : Set (Fin n)) ⊆ S :=
      fun j hj ↦ Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ j, (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2.trans hi⟩)
    have hcnt : stamOccupiedCount ω i.1 = i.1 := by
      rw [stamOccupiedCount_def, Finset.card_image_of_injOn (hinj.mono hsub),
        card_filter_val_lt i.isLt.le]
    have hemp : ω i ∉ (Finset.univ.filter (· < i)).image ω := fun himg ↦ by
      obtain ⟨j, hjlt, hjeq⟩ := Finset.mem_image.1 himg
      have hji : j < i := (Finset.mem_filter.1 hjlt).2
      exact hji.ne (hinj (Finset.mem_filter.2 ⟨Finset.mem_univ j, (Fin.lt_def.1 hji).trans hi⟩)
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) hjeq)
    have hlbl := (stamLabel_empty_step ω i hemp).1
    rw [stamLabel_apply, hcnt, add_right_cancel_iff] at hlbl; exact hlbl

/-- For `1 ≤ j < n`, `stamRGS ω` has `j` fixed points iff $N_j(\omega) = j$ and
$N_{j+1}(\omega) = j$. -/
theorem numFixedPoints_stamRGS_eq_iff_of_lt {n m j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (ω : Fin n → Fin m) :
    numFixedPoints (stamRGS ω) = j ↔
      stamOccupiedCount ω j = j ∧ stamOccupiedCount ω (j + 1) = j := by
  let _ := hj1
  have h1 := le_numFixedPoints_stamRGS_iff hjn.le ω
  have h2 := le_numFixedPoints_stamRGS_iff (show j + 1 ≤ n by omega) ω
  have hstep := stamOccupiedCount_succ_le ω hjn
  have hmono := stamOccupiedCount_mono ω (show j ≤ j + 1 by omega)
  refine ⟨fun heq ↦ ?_, fun ⟨hj_eq, hj1_eq⟩ ↦ ?_⟩
  · rw [heq] at h1 h2
    have hnot : stamOccupiedCount ω (j + 1) ≠ j + 1 := fun h ↦ by have := h2.2 h; omega
    exact ⟨h1.1 le_rfl, by omega⟩
  · have hge := h1.2 hj_eq
    have hlt : ¬ j + 1 ≤ numFixedPoints (stamRGS ω) := fun h ↦ by have := h2.1 h; omega
    omega

/-- `stamRGS ω` has `n` fixed points iff all `n` balls land in distinct boxes
($N_n(\omega) = n$). -/
theorem numFixedPoints_stamRGS_eq_self_iff {n m : ℕ} (ω : Fin n → Fin m) :
    numFixedPoints (stamRGS ω) = n ↔ stamOccupiedCount ω n = n := by
  rw [← le_numFixedPoints_stamRGS_iff le_rfl ω]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (numFixedPoints_le _) h⟩

/-- Occupied-prefix characterization of $\mathcal{J} = \min(n, \max\{j \mid N_j = j\})$ for
`1 ≤ n`: `numFixedPoints (stamRGS ω)` equals the largest `1 ≤ j ≤ n` with `N_j(ω) = j`. -/
theorem numFixedPoints_stamRGS_eq_sup_occupied {n m : ℕ} (hn : 1 ≤ n) (ω : Fin n → Fin m) :
    numFixedPoints (stamRGS ω) =
      ((Finset.Icc 1 n).filter fun j ↦ stamOccupiedCount ω j = j).sup id := by
  refine le_antisymm ?_ (Finset.sup_le fun j hj ↦ ?_)
  · have hmem : numFixedPoints (stamRGS ω) ∈
        (Finset.Icc 1 n).filter fun j ↦ stamOccupiedCount ω j = j := by
      have h1 : 1 ≤ numFixedPoints (stamRGS ω) := one_le_numFixedPoints hn (stamRGS ω)
      have hn' : numFixedPoints (stamRGS ω) ≤ n := numFixedPoints_le (stamRGS ω)
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, hn'⟩,
        (le_numFixedPoints_stamRGS_iff hn' ω).1 le_rfl⟩
    exact Finset.le_sup (f := id) hmem
  · obtain ⟨hj_icc, hj_occ⟩ := Finset.mem_filter.1 hj
    exact (le_numFixedPoints_stamRGS_iff (Finset.mem_Icc.1 hj_icc).2 ω).2 hj_occ

/-- Strictly-increasing label-prefix characterization of
$\mathcal{J} = \min(n, \max\{j \mid X_1 < \cdots < X_j\})$ for `1 ≤ n`. -/
theorem numFixedPoints_stamRGS_eq_sup_strictMono_label {n m : ℕ} (hn : 1 ≤ n)
    (ω : Fin n → Fin m) :
    numFixedPoints (stamRGS ω) =
      ((Finset.Icc 1 n).filter fun j ↦
        ∀ a b : Fin n, a < b → b.1 < j → stamLabel ω a < stamLabel ω b).sup id := by
  refine le_antisymm ?_ (Finset.sup_le fun j hj ↦ ?_)
  · have hmem : numFixedPoints (stamRGS ω) ∈
        (Finset.Icc 1 n).filter fun j ↦
          ∀ a b : Fin n, a < b → b.1 < j → stamLabel ω a < stamLabel ω b := by
      have h1 : 1 ≤ numFixedPoints (stamRGS ω) := one_le_numFixedPoints hn (stamRGS ω)
      have hn' : numFixedPoints (stamRGS ω) ≤ n := numFixedPoints_le (stamRGS ω)
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, hn'⟩, fun a b hab hb ↦ ?_⟩
      have ha_eq : stamRGS ω a = a.1 :=
        (apply_eq_coe_iff_lt_numFixedPoints (stamRGS ω) a).2 ((Fin.lt_def.1 hab).trans hb)
      have hb_eq : stamRGS ω b = b.1 :=
        (apply_eq_coe_iff_lt_numFixedPoints (stamRGS ω) b).2 hb
      rw [stamLabel_apply, stamLabel_apply, ha_eq, hb_eq]
      exact Nat.add_lt_add_right (Fin.lt_def.1 hab) 1
    exact Finset.le_sup (f := id) hmem
  · obtain ⟨hj_icc, hj_mono⟩ := Finset.mem_filter.1 hj
    have hj_le : j ≤ n := (Finset.mem_Icc.1 hj_icc).2
    refine (le_numFixedPoints_stamRGS_iff hj_le ω).2 ?_
    rw [stamOccupiedCount_def]
    have hinj : Set.InjOn ω ((Finset.univ.filter fun r : Fin n ↦ r.1 < j) : Set (Fin n)) := by
      intro a ha b hb heq
      have ha' : a.1 < j := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
      have hb' : b.1 < j := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
      have hlbl : stamLabel ω a = stamLabel ω b := (stamLabel_eq_stamLabel_iff ω a b).2 heq
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact absurd hlbl (hj_mono a b hab hb').ne
      · rfl
      · exact absurd hlbl.symm (hj_mono b a hba ha').ne
    rw [Finset.card_image_of_injOn hinj, card_filter_val_lt hj_le]

/-! ### Conditional Probabilities $P_m$, Recurrence for $\alpha_{i,t}(m)$, and Closed Form -/

private lemma image_lt_update {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) (b : Fin m) :
    (Finset.univ.filter (· < i)).image (Function.update ω i b) =
      (Finset.univ.filter (· < i)).image ω :=
  Finset.image_congr fun j hj ↦ by
    have hne : j ≠ i := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2.ne; simp [hne]

private lemma stamOccupiedCount_update_eq {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) (b : Fin m) :
    stamOccupiedCount (Function.update ω i b) i.1 = stamOccupiedCount ω i.1 := by
  have hf : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) = Finset.univ.filter (· < i) := by
    ext j; simp
  rw [stamOccupiedCount_def, stamOccupiedCount_def, hf, image_lt_update]

private lemma stamOccupiedCount_update_succ {n m : ℕ} (ω : Fin n → Fin m) (i : Fin n) (b : Fin m) :
    stamOccupiedCount (Function.update ω i b) (i.1 + 1) =
      #(insert b ((Finset.univ.filter (· < i)).image ω)) := by
  rw [stamOccupiedCount_def, image_lt_succ_eq_insert, Function.update_self, image_lt_update]

private lemma condProb_update_ratio {n m c : ℕ} (i : Fin n) (hm : 1 ≤ m)
    (P₁ P₀ : (Fin n → Fin m) → Prop) [DecidablePred P₁] [DecidablePred P₀]
    (himp : ∀ ω, P₁ ω → P₀ ω) (hP₀ : ∀ ω b, P₀ (Function.update ω i b) ↔ P₀ ω)
    (hcard : ∀ ω, P₀ ω → #(Finset.univ.filter fun b : Fin m ↦ P₁ (Function.update ω i b)) = c) :
    (#(Finset.univ.filter P₁) : ℝ) / (m : ℝ) ^ n =
      ((c : ℝ) / (m : ℝ)) * ((#(Finset.univ.filter P₀) : ℝ) / (m : ℝ) ^ n) := by
  have hbij : #((Finset.univ.filter P₁) ×ˢ (Finset.univ : Finset (Fin m))) =
      #((Finset.univ.filter P₀).sigma fun ω ↦
        Finset.univ.filter fun b : Fin m ↦ P₁ (Function.update ω i b)) :=
    Finset.card_bij (fun p _ ↦ ⟨Function.update p.1 i p.2, p.1 i⟩)
      (fun ⟨ω, b⟩ hp ↦ by
        have h1 : P₁ ω := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
        refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hP₀ ω b).2 (himp ω h1)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h1⟩⟩)
      (fun ⟨ω₁, b₁⟩ _ ⟨ω₂, b₂⟩ _ heq ↦ by
        obtain ⟨hupd, hval⟩ := Sigma.mk.inj_iff.1 heq
        have hval' : ω₁ i = ω₂ i := eq_of_heq hval
        have hb : b₁ = b₂ := by have := congrFun hupd i; simpa using this
        have hω : ω₁ = ω₂ := by
          calc ω₁ = Function.update (Function.update ω₁ i b₁) i (ω₁ i) := by simp
            _ = Function.update (Function.update ω₂ i b₂) i (ω₂ i) := by rw [hupd, hval']
            _ = ω₂ := by simp
        exact Prod.ext hω hb)
      (fun ⟨ω, b⟩ hs ↦ by
        obtain ⟨_, h1⟩ := Finset.mem_sigma.1 hs
        exact ⟨(Function.update ω i b, ω i), Finset.mem_product.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h1).2⟩, Finset.mem_univ _⟩,
          Sigma.ext (by simp) (heq_of_eq (by simp))⟩)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_sigma,
    Finset.sum_congr rfl fun ω hω ↦ hcard ω (Finset.mem_filter.1 hω).2, Finset.sum_const,
    nsmul_eq_mul] at hbij
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm_pow0 : (m : ℝ) ^ n ≠ 0 := by positivity
  have hreal : (#(Finset.univ.filter P₁) : ℝ) * (m : ℝ) =
      (c : ℝ) * (#(Finset.univ.filter P₀) : ℝ) := by
    rw [mul_comm (c : ℝ)]
    exact_mod_cast hbij
  field_simp [hm0, hm_pow0]; linear_combination hreal

/-- Conditional probability $\alpha_{s,t}(m) = P_m(N_s = t)$ that `t` boxes are nonempty after `s`
balls are placed uniformly into `m` boxes. -/
noncomputable def condProbOccupied (n m s t : ℕ) : ℝ :=
  (#(Finset.univ.filter fun ω : Fin n → Fin m ↦ stamOccupiedCount ω s = t) : ℝ) / (m : ℝ) ^ n
/-- Definitional unfolding of `condProbOccupied`. -/
theorem condProbOccupied_def (n m s t : ℕ) :
    condProbOccupied n m s t =
      (#(Finset.univ.filter fun ω : Fin n → Fin m ↦ stamOccupiedCount ω s = t) : ℝ) /
        (m : ℝ) ^ n := by rfl
/-- `condProbOccupied` agrees with the pushforward probability mass under `ballPlacementPMF`. -/
theorem condProbOccupied_eq_toReal_map {n m : ℕ} (hm : 1 ≤ m) (s t : ℕ) :
    condProbOccupied n m s t =
      ((ballPlacementPMF n m hm).map (fun ω ↦ stamOccupiedCount ω s) t).toReal :=
  (toReal_map_ballPlacementPMF_apply hm (fun ω ↦ stamOccupiedCount ω s) t).symm

/-- Joint conditional probability $P_m(N_{s_1} = t_1, N_{s_2} = t_2)$ under `ballPlacementPMF`. -/
noncomputable def condProbOccupiedJoint (n m s₁ t₁ s₂ t₂ : ℕ) : ℝ :=
  (#(Finset.univ.filter fun ω : Fin n → Fin m ↦
      stamOccupiedCount ω s₁ = t₁ ∧ stamOccupiedCount ω s₂ = t₂) : ℝ) / (m : ℝ) ^ n
/-- Definitional unfolding of `condProbOccupiedJoint`. -/
theorem condProbOccupiedJoint_def (n m s₁ t₁ s₂ t₂ : ℕ) :
    condProbOccupiedJoint n m s₁ t₁ s₂ t₂ =
      (#(Finset.univ.filter fun ω : Fin n → Fin m ↦
          stamOccupiedCount ω s₁ = t₁ ∧ stamOccupiedCount ω s₂ = t₂) : ℝ) / (m : ℝ) ^ n := by rfl
/-- `condProbOccupiedJoint` agrees with the joint pushforward mass under `ballPlacementPMF`. -/
theorem condProbOccupiedJoint_eq_toReal_map {n m : ℕ} (hm : 1 ≤ m) (s₁ t₁ s₂ t₂ : ℕ) :
    condProbOccupiedJoint n m s₁ t₁ s₂ t₂ =
      ((ballPlacementPMF n m hm).map
        (fun ω ↦ (stamOccupiedCount ω s₁, stamOccupiedCount ω s₂)) (t₁, t₂)).toReal := by
  rw [toReal_map_ballPlacementPMF_apply hm]; simp [condProbOccupiedJoint_def]
/-- Symmetry of `condProbOccupiedJoint` in its two event arguments. -/
theorem condProbOccupiedJoint_comm (n m s₁ t₁ s₂ t₂ : ℕ) :
    condProbOccupiedJoint n m s₁ t₁ s₂ t₂ = condProbOccupiedJoint n m s₂ t₂ s₁ t₁ := by
  simp only [condProbOccupiedJoint_def, and_comm]

/-- Multiplicative step identity $P_m(N_{i+1} = t + 1, N_i = t) = \frac{m - t}{m} P_m(N_i = t)$
for `i < n`, `1 ≤ m`, and `t ≤ m`. -/
theorem condProbOccupiedJoint_step_succ {n m i t : ℕ} (hi : i < n) (hm : 1 ≤ m) (htm : t ≤ m) :
    condProbOccupiedJoint n m (i + 1) (t + 1) i t =
      (((m : ℝ) - (t : ℝ)) / (m : ℝ)) * condProbOccupied n m i t := by
  let i' : Fin n := ⟨i, hi⟩
  rw [condProbOccupiedJoint_def, condProbOccupied_def, ← Nat.cast_sub htm]
  refine condProb_update_ratio i' hm _ _ (fun _ h ↦ h.2)
    (fun ω b ↦ by rw [stamOccupiedCount_update_eq ω i' b]) fun ω hω ↦ ?_
  have hf : Finset.univ.filter (fun j : Fin n ↦ j.1 < i) = Finset.univ.filter (· < i') := by
    ext j; simp [i', Fin.lt_def]
  have hS : #((Finset.univ.filter (· < i')).image ω) = t := by
    rwa [stamOccupiedCount_def, hf] at hω
  have hflt : (Finset.univ.filter fun b : Fin m ↦
      stamOccupiedCount (Function.update ω i' b) (i + 1) = t + 1 ∧
        stamOccupiedCount (Function.update ω i' b) i = t) =
      Finset.univ \ (Finset.univ.filter (· < i')).image ω := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    rw [stamOccupiedCount_update_succ ω i' b, stamOccupiedCount_update_eq ω i' b, hω]
    exact ⟨fun ⟨h1, _⟩ hb ↦ by rw [Finset.insert_eq_of_mem hb, hS] at h1; omega,
      fun hb ↦ ⟨by rw [Finset.card_insert_of_notMem hb, hS], rfl⟩⟩
  rw [hflt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    hS]

/-- Multiplicative step identity $P_m(N_{i+1} = t, N_i = t) = \frac{t}{m} P_m(N_i = t)$ for
`i < n` and `1 ≤ m`. -/
theorem condProbOccupiedJoint_step_same {n m i t : ℕ} (hi : i < n) (hm : 1 ≤ m) :
    condProbOccupiedJoint n m (i + 1) t i t =
      ((t : ℝ) / (m : ℝ)) * condProbOccupied n m i t := by
  let i' : Fin n := ⟨i, hi⟩
  rw [condProbOccupiedJoint_def, condProbOccupied_def]
  refine condProb_update_ratio i' hm _ _ (fun _ h ↦ h.2)
    (fun ω b ↦ by rw [stamOccupiedCount_update_eq ω i' b]) fun ω hω ↦ ?_
  have hf : Finset.univ.filter (fun j : Fin n ↦ j.1 < i) = Finset.univ.filter (· < i') := by
    ext j; simp [i', Fin.lt_def]
  have hS : #((Finset.univ.filter (· < i')).image ω) = t := by
    rwa [stamOccupiedCount_def, hf] at hω
  have hflt : (Finset.univ.filter fun b : Fin m ↦
      stamOccupiedCount (Function.update ω i' b) (i + 1) = t ∧
        stamOccupiedCount (Function.update ω i' b) i = t) =
      (Finset.univ.filter (· < i')).image ω := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [stamOccupiedCount_update_succ ω i' b, stamOccupiedCount_update_eq ω i' b, hω]
    exact ⟨fun ⟨h1, _⟩ ↦ by by_contra hb; rw [Finset.card_insert_of_notMem hb, hS] at h1; omega,
      fun hb ↦ ⟨by rw [Finset.insert_eq_of_mem hb, hS], rfl⟩⟩
  rw [hflt, hS]

/-- Strict positivity of $P_m(N_i = t)$ throughout `1 ≤ t ≤ min i m` (`1 ≤ i ≤ n`, `1 ≤ m`). -/
theorem condProbOccupied_pos {n m i t : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (hm : 1 ≤ m)
    (ht1 : 1 ≤ t) (hti : t ≤ i) (htm : t ≤ m) :
    0 < condProbOccupied n m i t := by
  let _ := hi1; rw [condProbOccupied_def]
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨fun r ↦ ⟨min r.1 (t - 1), by omega⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩)) (by positivity)
  rw [stamOccupiedCount_def]
  have himg : (Finset.univ.filter (fun j : Fin n ↦ j.1 < i)).image
      (fun r : Fin n ↦ (⟨min r.1 (t - 1), by omega⟩ : Fin m)) =
      Finset.univ.filter (fun b : Fin m ↦ b.1 < t) := by
    ext b; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, _, hj⟩ ↦ by subst hj; dsimp; omega,
      fun hbt ↦ ⟨⟨b.1, by omega⟩, by dsimp; omega, Fin.ext (by dsimp; omega)⟩⟩
  rw [himg, card_filter_val_lt htm]

/-- Conditional transition probability $P_m(N_{i+1} = t + 1 \mid N_i = t) = \frac{m - t}{m}$. -/
theorem condProbOccupied_step_succ_div {n m i t : ℕ} (hi1 : 1 ≤ i) (hi : i < n) (hm : 1 ≤ m)
    (ht1 : 1 ≤ t) (hti : t ≤ i) (htm : t ≤ m) :
    condProbOccupiedJoint n m (i + 1) (t + 1) i t / condProbOccupied n m i t =
      ((m : ℝ) - (t : ℝ)) / (m : ℝ) := by
  rw [condProbOccupiedJoint_step_succ hi hm htm,
    mul_div_cancel_right₀ _ (condProbOccupied_pos hi1 hi.le hm ht1 hti htm).ne']

/-- Conditional transition probability $P_m(N_{i+1} = t \mid N_i = t) = \frac{t}{m}$. -/
theorem condProbOccupied_step_same_div {n m i t : ℕ} (hi1 : 1 ≤ i) (hi : i < n) (hm : 1 ≤ m)
    (ht1 : 1 ≤ t) (hti : t ≤ i) (htm : t ≤ m) :
    condProbOccupiedJoint n m (i + 1) t i t / condProbOccupied n m i t =
      (t : ℝ) / (m : ℝ) := by
  rw [condProbOccupiedJoint_step_same hi hm,
    mul_div_cancel_right₀ _ (condProbOccupied_pos hi1 hi.le hm ht1 hti htm).ne']

/-- Total-probability decomposition
$P_m(N_i = t) = P_m(N_i = t, N_{i-1} = t - 1) + P_m(N_i = t, N_{i-1} = t)$. -/
theorem condProbOccupied_eq_add_joint {n m i t : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (ht1 : 1 ≤ t) :
    condProbOccupied n m i t =
      condProbOccupiedJoint n m i t (i - 1) (t - 1) +
        condProbOccupiedJoint n m i t (i - 1) t := by
  rw [condProbOccupied_def, condProbOccupiedJoint_def, condProbOccupiedJoint_def, ← add_div]
  congr 1; norm_cast
  have hp : (Finset.univ.filter fun ω : Fin n → Fin m ↦ stamOccupiedCount ω i = t) =
      (Finset.univ.filter fun ω : Fin n → Fin m ↦
          stamOccupiedCount ω i = t ∧ stamOccupiedCount ω (i - 1) = t - 1) ∪
        (Finset.univ.filter fun ω : Fin n → Fin m ↦
          stamOccupiedCount ω i = t ∧ stamOccupiedCount ω (i - 1) = t) := by
    ext ω; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hω ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hm := stamOccupiedCount_mono ω (show i - 1 ≤ i by omega)
    have hs := stamOccupiedCount_succ_le ω (show i - 1 < n by omega)
    rw [show i - 1 + 1 = i by omega] at hs; omega
  rw [hp, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.2 fun ω h₁ h₂ ↦ ?_
  have := (Finset.mem_filter.1 h₁).2.2; have := (Finset.mem_filter.1 h₂).2.2; omega

/-- Vanishing of $\alpha_{i,t}(m) = P_m(N_i = t)$ when `t > i` or `t > m`. -/
theorem condProbOccupied_eq_zero_of_gt {n m i t : ℕ} (h : i < t ∨ m < t) :
    condProbOccupied n m i t = 0 := by
  rw [condProbOccupied_def]
  have hf : (Finset.univ.filter fun ω : Fin n → Fin m ↦ stamOccupiedCount ω i = t) = ∅ := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := stamOccupiedCount_le_self ω i; have := stamOccupiedCount_le_boxes ω i; omega
  simp [hf]

/-- Vanishing of $P_m(N_i = 0)$ for `1 ≤ i ≤ n`. -/
theorem condProbOccupied_zero_right {n m i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    condProbOccupied n m i 0 = 0 := by
  rw [condProbOccupied_def]; rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Finset.eq_empty_of_forall_notMem fun (ω : Fin n → Fin 0) _ ↦
      Nat.not_lt_zero _ (ω ⟨0, by omega⟩).isLt]
  · have hf : (Finset.univ.filter fun ω : Fin n → Fin m ↦ stamOccupiedCount ω i = 0) = ∅ := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      have := one_le_stamOccupiedCount (by omega) hi1 ω; omega
    simp [hf]

/-- Single-box probability $\alpha_{i,1}(m) = \frac{1}{m^{i - 1}}$ for `1 ≤ i ≤ n` and `1 ≤ m`. -/
theorem condProbOccupied_one_right {n m i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (hm : 1 ≤ m) :
    condProbOccupied n m i 1 = 1 / (m : ℝ) ^ (i - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1; clear hi1
  induction k with
  | zero =>
    rw [Nat.zero_add, Nat.sub_self, pow_zero, div_one, condProbOccupied_def]
    have hu : (Finset.univ.filter fun ω : Fin n → Fin m ↦ stamOccupiedCount ω 1 = 1) =
        Finset.univ := by ext ω; simp [stamOccupiedCount_one hin]
    rw [hu, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    exact div_self (by positivity)
  | succ k ih =>
    have hk1 : k + 1 < n := by omega
    rw [condProbOccupied_eq_add_joint (by omega) hin le_rfl]
    have hz : condProbOccupiedJoint n m (k + 1 + 1) 1 (k + 1) 0 = 0 := by
      have hs := condProbOccupiedJoint_step_succ hk1 hm (Nat.zero_le m)
      rw [condProbOccupied_zero_right (by omega) hk1.le, mul_zero] at hs; exact hs
    rw [Nat.add_sub_cancel, Nat.sub_self, hz, zero_add, condProbOccupiedJoint_step_same hk1 hm,
      ih hk1.le]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [Nat.add_sub_cancel, Nat.cast_one]; field_simp [hm0]; ring

/-- Two-term Markov recurrence
$\alpha_{i,t}(m) = \frac{t}{m}\alpha_{i-1,t}(m) + \frac{m - t + 1}{m}\alpha_{i-1,t-1}(m)$ for
`2 ≤ t ≤ m` and `t ≤ i ≤ n`. -/
theorem condProbOccupied_recurrence {n m i t : ℕ} (hin : i ≤ n) (ht2 : 2 ≤ t) (hti : t ≤ i)
    (htm : t ≤ m) :
    condProbOccupied n m i t =
      ((t : ℝ) / (m : ℝ)) * condProbOccupied n m (i - 1) t +
        (((m : ℝ) - (t : ℝ) + 1) / (m : ℝ)) * condProbOccupied n m (i - 1) (t - 1) := by
  have hm : 1 ≤ m := by omega
  have hi_lt : i - 1 < n := by omega
  rw [condProbOccupied_eq_add_joint (by omega) hin (by omega)]
  have h1 : condProbOccupiedJoint n m i t (i - 1) (t - 1) =
      (((m : ℝ) - (t : ℝ) + 1) / (m : ℝ)) * condProbOccupied n m (i - 1) (t - 1) := by
    have hs := condProbOccupiedJoint_step_succ (i := i - 1) (t := t - 1) hi_lt hm (by omega)
    rw [show i - 1 + 1 = i by omega, show t - 1 + 1 = t by omega,
      Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hs
    exact hs.trans (by ring)
  have h2 : condProbOccupiedJoint n m i t (i - 1) t =
      ((t : ℝ) / (m : ℝ)) * condProbOccupied n m (i - 1) t := by
    have hs := condProbOccupiedJoint_step_same (i := i - 1) (t := t) hi_lt hm
    rwa [show i - 1 + 1 = i by omega] at hs
  rw [h1, h2, add_comm]

private lemma stirlingSecond_one_right_of_pos {i : ℕ} (hi : 1 ≤ i) : i.stirlingSecond 1 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; clear hi
  induction k with
  | zero => exact Nat.stirlingSecond_self 1
  | succ k ih =>
    rw [Nat.stirlingSecond_succ_left (k + 1) 1 one_ne_zero, ih, Nat.sub_self,
      Nat.stirlingSecond_succ_zero]

private lemma cast_descFactorial_eq_div {m t : ℕ} (htm : t ≤ m) :
    (m.descFactorial t : ℝ) = (m ! : ℝ) / ((m - t)! : ℝ) := by
  have hfac := congrArg (fun x : ℕ ↦ (x : ℝ)) (Nat.factorial_mul_descFactorial htm)
  push_cast at hfac
  exact (eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))).2 (by linarith)

/-- Closed-form Stirling and falling-factorial formula
$P_m(N_i = t) = \frac{S_{i,t} \, m^{\underline{t}}}{m^i}$ for `1 ≤ i ≤ n`, `1 ≤ m`, and all
`t : ℕ`. -/
theorem condProbOccupied_eq_stirling_mul_descFactorial {n m i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hm : 1 ≤ m) (t : ℕ) :
    condProbOccupied n m i t =
      (i.stirlingSecond t : ℝ) * (m.descFactorial t : ℝ) / (m : ℝ) ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1; clear hi1
  induction k generalizing t with
  | zero =>
    rw [Nat.zero_add]; rcases t with _ | _ | t'
    · rw [condProbOccupied_zero_right le_rfl hin, Nat.stirlingSecond_succ_zero, Nat.cast_zero,
        zero_mul, zero_div]
    · rw [condProbOccupied_one_right le_rfl hin hm, Nat.sub_self, pow_zero, div_one,
        Nat.stirlingSecond_self, Nat.descFactorial_one, pow_one, Nat.cast_one, one_mul]
      exact (div_self (Nat.cast_ne_zero.2 (by omega))).symm
    · rw [condProbOccupied_eq_zero_of_gt (Or.inl (by omega)),
        Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_div]
  | succ k ih =>
    have hk_le : k + 1 ≤ n := by omega
    rcases t with _ | _ | t'
    · rw [condProbOccupied_zero_right (by omega) hin, Nat.stirlingSecond_succ_zero, Nat.cast_zero,
        zero_mul, zero_div]
    · rw [condProbOccupied_one_right (by omega) hin hm,
        stirlingSecond_one_right_of_pos (by omega), Nat.descFactorial_one, Nat.cast_one, one_mul]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simp only [Nat.add_sub_cancel]; field_simp [hm0]; ring
    · by_cases htm : t' + 2 ≤ m
      · by_cases hti : t' + 2 ≤ k + 1 + 1
        · rw [condProbOccupied_recurrence hin (by omega) hti htm]
          simp only [Nat.add_sub_cancel, show t' + 2 - 1 = t' + 1 by omega]
          rw [ih (t' + 2) hk_le, ih (t' + 1) hk_le]
          have hd := congrArg (fun x : ℕ ↦ (x : ℝ)) (Nat.descFactorial_succ m (t' + 1))
          push_cast [show t' + 1 ≤ m by omega] at hd
          have hdesc : ((m : ℝ) - ((t' + 2 : ℕ) : ℝ) + 1) * (m.descFactorial (t' + 1) : ℝ) =
              (m.descFactorial (t' + 2) : ℝ) := by push_cast; linarith
          have hst : ((k + 1 + 1).stirlingSecond (t' + 2) : ℝ) =
              ((t' + 2 : ℕ) : ℝ) * ((k + 1).stirlingSecond (t' + 2) : ℝ) +
                ((k + 1).stirlingSecond (t' + 1) : ℝ) := by
            exact_mod_cast Nat.stirlingSecond_succ_left (k + 1) (t' + 2) (by omega)
          rw [hst, ← hdesc, pow_succ]; ring
        · rw [condProbOccupied_eq_zero_of_gt (Or.inl (by omega)),
            Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_div]
      · rw [condProbOccupied_eq_zero_of_gt (Or.inr (by omega)),
          Nat.descFactorial_eq_zero_iff_lt.2 (by omega), Nat.cast_zero, mul_zero, zero_div]

/-- Factorial ratio closed form $P_m(N_i = t) = \frac{S_{i,t}}{m^i} \frac{m!}{(m - t)!}$ for
`1 ≤ i ≤ n`, `1 ≤ m`, and `t ≤ m`. -/
theorem condProbOccupied_eq_stirling_mul_factorial_div {n m i t : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hm : 1 ≤ m) (htm : t ≤ m) :
    condProbOccupied n m i t =
      ((i.stirlingSecond t : ℝ) / (m : ℝ) ^ i) * ((m ! : ℝ) / ((m - t).factorial : ℝ)) := by
  rw [condProbOccupied_eq_stirling_mul_descFactorial hi1 hin hm t, cast_descFactorial_eq_div htm]
  ring

/-! ### Conditional Box-Label Transition $P_m(X_{i+1} = \ell \mid N_i = t)$ -/

/-- Joint conditional probability $P_m(X_{i.1 + 1} = \ell, N_{i.1} = t)$ under
`ballPlacementPMF`. -/
noncomputable def condProbLabelJoint (n m : ℕ) (i : Fin n) (l t : ℕ) : ℝ :=
  (#(Finset.univ.filter fun ω : Fin n → Fin m ↦
      stamLabel ω i = l ∧ stamOccupiedCount ω i.1 = t) : ℝ) / (m : ℝ) ^ n
/-- Definitional unfolding of `condProbLabelJoint`. -/
theorem condProbLabelJoint_def (n m : ℕ) (i : Fin n) (l t : ℕ) :
    condProbLabelJoint n m i l t =
      (#(Finset.univ.filter fun ω : Fin n → Fin m ↦
          stamLabel ω i = l ∧ stamOccupiedCount ω i.1 = t) : ℝ) / (m : ℝ) ^ n := by rfl
/-- `condProbLabelJoint` agrees with the pushforward probability mass under `ballPlacementPMF`. -/
theorem condProbLabelJoint_eq_toReal_map {n m : ℕ} (hm : 1 ≤ m) (i : Fin n) (l t : ℕ) :
    condProbLabelJoint n m i l t =
      ((ballPlacementPMF n m hm).map
        (fun ω ↦ (stamLabel ω i, stamOccupiedCount ω i.1)) (l, t)).toReal := by
  rw [toReal_map_ballPlacementPMF_apply hm]; simp [condProbLabelJoint_def]

/-- Conditional probability $P_m(X_{i.1 + 1} = \ell \mid N_{i.1} = t)$ of the box label assigned
to ball `i : Fin n` given `N_{i.1} = t`. -/
noncomputable def condProbLabelGivenOccupied (n m : ℕ) (i : Fin n) (l t : ℕ) : ℝ :=
  condProbLabelJoint n m i l t / condProbOccupied n m i.1 t
/-- Definitional unfolding of `condProbLabelGivenOccupied`. -/
theorem condProbLabelGivenOccupied_def (n m : ℕ) (i : Fin n) (l t : ℕ) :
    condProbLabelGivenOccupied n m i l t =
      condProbLabelJoint n m i l t / condProbOccupied n m i.1 t := by rfl

/-- Conditional distribution of $X_{i+1}$ given $N_i = t$: for `1 ≤ i < n`, `1 ≤ m`, and
`1 ≤ t ≤ min i m`, $P_m(X_{i+1} = \ell \mid N_i = t)$ equals `1 / m` for `1 ≤ l ≤ t`,
`(m - t) / m` for `l = t + 1`, and `0` otherwise. -/
theorem condProbLabelGivenOccupied_eq {n m : ℕ} (hm : 1 ≤ m) (i : Fin n) (hi : 1 ≤ i.1)
    {t : ℕ} (ht1 : 1 ≤ t) (hti : t ≤ i.1) (htm : t ≤ m) (l : ℕ) :
    condProbLabelGivenOccupied n m i l t =
      if 1 ≤ l ∧ l ≤ t then 1 / (m : ℝ)
      else if l = t + 1 then ((m : ℝ) - (t : ℝ)) / (m : ℝ) else 0 := by
  have hpos := condProbOccupied_pos hi i.isLt.le hm ht1 hti htm
  let c : ℕ := if 1 ≤ l ∧ l ≤ t then 1 else if l = t + 1 then m - t else 0
  have hjoint : condProbLabelJoint n m i l t =
      ((c : ℝ) / (m : ℝ)) * condProbOccupied n m i.1 t := by
    rw [condProbLabelJoint_def, condProbOccupied_def]
    refine condProb_update_ratio i hm _ _ (fun _ h ↦ h.2)
      (fun ω b ↦ by rw [stamOccupiedCount_update_eq ω i b]) fun ω hω ↦ ?_
    let u : Fin i.1 → Fin m := fun r ↦ ω (Fin.castLE i.isLt.le r)
    have himg : (Finset.univ.filter (· < i)).image ω = Finset.univ.image u := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, u]
      exact ⟨fun ⟨j, hji, hjx⟩ ↦ ⟨⟨j.1, Fin.lt_def.1 hji⟩, hjx⟩,
        fun ⟨r, hrx⟩ ↦ ⟨Fin.castLE i.isLt.le r, Fin.lt_def.2 r.isLt, hrx⟩⟩
    have hf_lt : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) = Finset.univ.filter (· < i) := by
      ext j; simp
    have hu_card : #(Finset.univ.image u) = t := by
      rwa [stamOccupiedCount_def, hf_lt, himg] at hω
    have hnumB : (stamRGS u).numBlocks = t := by
      rw [numBlocks_stamRGS, stamOccupiedCount_self, hu_card]
    have hval_in : ∀ r : Fin i.1, stamLabel (Function.update ω i (u r)) i = stamRGS u r + 1 :=
      fun r ↦ by
        let ω' := Function.update ω i (u r)
        have hne : Fin.castLE i.isLt.le r ≠ i := Fin.ne_of_lt (Fin.lt_def.2 r.isLt)
        have hωr : ω' i = ω' (Fin.castLE i.isLt.le r) := by simp [ω', u, hne]
        have hpre : (fun j : Fin i.1 ↦ ω' (Fin.castLE i.isLt.le j)) = u :=
          funext fun j ↦ Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.2 j.isLt)) (u r) ω
        rw [(stamLabel_eq_stamLabel_iff ω' i _).2 hωr, stamLabel_apply,
          stamRGS_prefix i.isLt.le ω' r, hpre]
    have hval_out : ∀ {b : Fin m}, b ∉ Finset.univ.image u →
        stamLabel (Function.update ω i b) i = t + 1 := fun {b} hb ↦ by
      have hb' : Function.update ω i b i ∉
          (Finset.univ.filter (· < i)).image (Function.update ω i b) := by
        rwa [Function.update_self, image_lt_update, himg]
      rw [(stamLabel_empty_step _ i hb').1, stamOccupiedCount_update_eq, hω]
    have hsimp : (Finset.univ.filter fun b : Fin m ↦
        stamLabel (Function.update ω i b) i = l ∧
          stamOccupiedCount (Function.update ω i b) i.1 = t) =
        Finset.univ.filter fun b : Fin m ↦ stamLabel (Function.update ω i b) i = l := by
      ext b; simp [stamOccupiedCount_update_eq, hω]
    rw [hsimp]; dsimp only [c]; split_ifs with hlt hsucc
    · have hmem : l - 1 ∈ Finset.univ.image (stamRGS u) := by
        rw [(stamRGS u).image_eq_range_numBlocks, hnumB, Finset.mem_range]; omega
      obtain ⟨r₀, -, hr₀⟩ := Finset.mem_image.1 hmem
      have hflt : (Finset.univ.filter fun b : Fin m ↦
          stamLabel (Function.update ω i b) i = l) = {u r₀} := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hbl ↦ ?_, fun hb ↦ by subst hb; rw [hval_in r₀, hr₀]; omega⟩
        by_cases hbu : b ∈ Finset.univ.image u
        · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hbu
          rw [hval_in r] at hbl; exact (stamRGS_eq_stamRGS_iff u r r₀).1 (by omega)
        · rw [hval_out hbu] at hbl; omega
      rw [hflt, Finset.card_singleton]
    · subst hsucc
      have hflt : (Finset.univ.filter fun b : Fin m ↦
          stamLabel (Function.update ω i b) i = t + 1) = Finset.univ \ Finset.univ.image u := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        refine ⟨fun hbl hbu ↦ ?_, fun hbu ↦ hval_out hbu⟩
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hbu
        rw [hval_in r] at hbl; have := (stamRGS u).apply_lt_numBlocks r; omega
      rw [hflt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hu_card]
    · have hflt : (Finset.univ.filter fun b : Fin m ↦
          stamLabel (Function.update ω i b) i = l) = ∅ := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        by_cases hbu : b ∈ Finset.univ.image u
        · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hbu
          rw [hval_in r]; have := (stamRGS u).apply_lt_numBlocks r; omega
        · rw [hval_out hbu]; omega
      rw [hflt, Finset.card_empty]
  rw [condProbLabelGivenOccupied_def, hjoint, mul_div_cancel_right₀ _ hpos.ne']
  dsimp [c]; split_ifs <;> simp [Nat.cast_sub htm]

/-! ### Stam's Uniformity Theorem and Fixed-Point Event Helpers -/

/-- Stam's full randomized restricted-growth-sequence generator: draw `M ~ stamBoxPMF n hn` and
place `n` balls uniformly into `M` boxes, outputting `stamRGS ω`. -/
noncomputable def stamAlgorithmPMF (n : ℕ) (hn : 1 ≤ n) : PMF (RestrictedGrowthSeq n) :=
  (stamBoxPMF n hn).bind fun m ↦
    if hm : 1 ≤ m then (ballPlacementPMF n m hm).map stamRGS else PMF.pure (constZeroRGS n)
/-- Definitional unfolding of `stamAlgorithmPMF`. -/
theorem stamAlgorithmPMF_def (n : ℕ) (hn : 1 ≤ n) :
    stamAlgorithmPMF n hn =
      (stamBoxPMF n hn).bind fun m ↦
        if hm : 1 ≤ m then (ballPlacementPMF n m hm).map stamRGS
        else PMF.pure (constZeroRGS n) := by rfl

/-- For every `π : RestrictedGrowthSeq n` with `k = π.numBlocks` and every `m : ℕ`, the number of
ball placements `ω : Fin n → Fin m` producing `stamRGS ω = π` equals `m.descFactorial k`. -/
theorem card_filter_stamRGS_eq (m : ℕ) {n : ℕ} (π : RestrictedGrowthSeq n) :
    #(Finset.univ.filter fun ω : Fin n → Fin m ↦ stamRGS ω = π) =
      m.descFactorial π.numBlocks := by
  classical
  have hrep : ∀ c : Fin π.numBlocks, ∃ i : Fin n, π i = c.1 := fun c ↦ by
    have hmem : c.1 ∈ Finset.univ.image π := by
      rw [π.image_eq_range_numBlocks]; exact Finset.mem_range.2 c.isLt
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem; exact ⟨i, hi⟩
  choose rep hrep_eq using hrep
  let e : {ω : Fin n → Fin m // stamRGS ω = π} ≃ (Fin π.numBlocks ↪ Fin m) :=
    { toFun := fun ω ↦ ⟨fun c ↦ ω.1 (rep c), fun c₁ c₂ heq ↦ by
        have hπ := ((stamRGS_eq_iff ω.1 π).1 ω.2 (rep c₁) (rep c₂)).1 heq
        rw [hrep_eq c₁, hrep_eq c₂] at hπ; exact Fin.ext hπ⟩
      invFun := fun ι ↦ ⟨fun i ↦ ι ⟨π i, π.apply_lt_numBlocks i⟩,
        (stamRGS_eq_iff _ π).2 fun i j ↦ by simp [Fin.ext_iff]⟩
      left_inv := fun ω ↦ Subtype.ext (funext fun i ↦
        ((stamRGS_eq_iff ω.1 π).1 ω.2 _ i).2 (hrep_eq ⟨π i, π.apply_lt_numBlocks i⟩))
      right_inv := fun ι ↦ Function.Embedding.ext fun c ↦ congrArg ι (Fin.ext (hrep_eq c)) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin]

/-- Stam's uniformity theorem: for `1 ≤ n`, Stam's two-stage urn generator produces the exact
uniform probability distribution `uniformRGSPMF n` on `RestrictedGrowthSeq n`. -/
theorem stamAlgorithmPMF_eq_uniformRGSPMF (n : ℕ) (hn : 1 ≤ n) :
    stamAlgorithmPMF n hn = uniformRGSPMF n := by
  ext π; rw [stamAlgorithmPMF_def, PMF.bind_apply, uniformRGSPMF_apply]
  let k := π.numBlocks
  have hk_pos : 0 < k := (π.numBlocks_pos_iff).2 hn
  have hterm : ∀ m : ℕ,
      stamBoxPMF n hn m *
          (if hm : 1 ≤ m then (ballPlacementPMF n m hm).map stamRGS
           else PMF.pure (constZeroRGS n)) π =
        ENNReal.ofReal (((m.descFactorial k : ℝ) / (m ! : ℝ)) /
          (Real.exp 1 * (n.bell : ℝ))) := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [stamBoxPMF_zero, zero_mul, Nat.descFactorial_eq_zero_iff_lt.2 hk_pos, Nat.cast_zero,
        zero_div, zero_div, ENNReal.ofReal_zero]
    · have hm1 : 1 ≤ m := hm_pos
      simp only [hm1, ↓reduceDIte, stamBoxPMF_apply]
      have hmap : (ballPlacementPMF n m hm1).map stamRGS π =
          ENNReal.ofReal ((m.descFactorial k : ℝ) / (m : ℝ) ^ n) := by
        rw [map_ballPlacementPMF_apply hm1 stamRGS π, card_filter_stamRGS_eq m π,
          ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
          ← Nat.cast_pow, ENNReal.ofReal_natCast, div_eq_mul_inv]
      rw [hmap, ← ENNReal.ofReal_mul (stamBoxWeight_nonneg n m), stamBoxWeight_def]; congr 1
      have hm_pow_ne : (m : ℝ) ^ n ≠ 0 := by positivity
      have hm_fac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      have hbell_ne : (n.bell : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (bell_pos n).ne'
      field_simp [hm_pow_ne, hm_fac_ne, Real.exp_ne_zero 1, hbell_ne]
  rw [tsum_congr hterm]
  have hsum_desc : HasSum (fun m : ℕ ↦ (m.descFactorial k : ℝ) / (m ! : ℝ)) (Real.exp 1) := by
    have h0 := Real.hasSum_sub_factorial_pow_bell 0 k
    have hrhs : Real.exp 1 * ∑ l ∈ Finset.range (0 + 1),
        (Nat.choose 0 l : ℝ) * (k : ℝ) ^ (0 - l) * (l.bell : ℝ) = Real.exp 1 := by simp
    rw [hrhs] at h0; refine h0.congr_fun fun m ↦ ?_
    split_ifs with hmk
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 hmk, Nat.cast_zero, zero_div]
    · rw [cast_descFactorial_eq_div (not_lt.1 hmk), div_right_comm,
        div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)), pow_zero]
  have hsum_full : HasSum
      (fun m : ℕ ↦ ((m.descFactorial k : ℝ) / (m ! : ℝ)) / (Real.exp 1 * (n.bell : ℝ)))
      (1 / (n.bell : ℝ)) := by
    have hd := hsum_desc.div_const (Real.exp 1 * (n.bell : ℝ))
    rwa [← div_div, div_self (Real.exp_ne_zero 1)] at hd
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_full.summable,
    hsum_full.tsum_eq, one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (bell_pos n)),
    ENNReal.ofReal_natCast]

/-- Conditional probability $P_m(N_n = n)$ equals `m.descFactorial n / m ^ n`. -/
theorem condProbOccupied_self {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    condProbOccupied n m n n = (m.descFactorial n : ℝ) / (m : ℝ) ^ n := by
  rw [condProbOccupied_eq_stirling_mul_descFactorial hn le_rfl hm n, Nat.stirlingSecond_self,
    Nat.cast_one, one_mul]
/-- When `m < n`, $P_m(N_n = n) = 0$. -/
theorem condProbOccupied_self_of_lt {n m : ℕ} (hmn : m < n) : condProbOccupied n m n n = 0 :=
  condProbOccupied_eq_zero_of_gt (Or.inr hmn)
/-- When `n ≤ m` and `1 ≤ n`, $P_m(N_n = n) = \frac{m!}{(m - n)! \, m^n}$. -/
theorem condProbOccupied_self_of_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    condProbOccupied n m n n = (m ! : ℝ) / (((m - n).factorial : ℝ) * (m : ℝ) ^ n) := by
  rw [condProbOccupied_eq_stirling_mul_factorial_div hn le_rfl (hn.trans hnm) hnm,
    Nat.stirlingSecond_self, Nat.cast_one]; ring

/-- Joint probability $P_m(N_j = j, N_{j+1} = j) = \frac{j \, m^{\underline{j}}}{m^{j+1}}$ for
`1 ≤ j < n` and `1 ≤ m`. -/
theorem condProbOccupiedJoint_eq_self_succ {n m j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hm : 1 ≤ m) :
    condProbOccupiedJoint n m j j (j + 1) j =
      (j : ℝ) * (m.descFactorial j : ℝ) / (m : ℝ) ^ (j + 1) := by
  rw [condProbOccupiedJoint_comm, condProbOccupiedJoint_step_same hjn hm,
    condProbOccupied_eq_stirling_mul_descFactorial hj1 hjn.le hm j, Nat.stirlingSecond_self,
    Nat.cast_one, one_mul, pow_succ]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp [hm0]

/-- At `j = 1` (`1 < n`, `1 ≤ m`), $P_m(N_1 = 1, N_2 = 1) = \frac{1}{m}$. -/
theorem condProbOccupiedJoint_one_two {n m : ℕ} (hn : 1 < n) (hm : 1 ≤ m) :
    condProbOccupiedJoint n m 1 1 2 1 = 1 / (m : ℝ) := by
  rw [condProbOccupiedJoint_eq_self_succ le_rfl hn hm, Nat.descFactorial_one, Nat.cast_one,
    one_mul, sq]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp [hm0]

/-- When `m < j`, $P_m(N_j = j, N_{j+1} = j) = 0$. -/
theorem condProbOccupiedJoint_eq_zero_of_lt {n m j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hm : 1 ≤ m)
    (hmj : m < j) :
    condProbOccupiedJoint n m j j (j + 1) j = 0 := by
  rw [condProbOccupiedJoint_eq_self_succ hj1 hjn hm, Nat.descFactorial_eq_zero_iff_lt.2 hmj,
    Nat.cast_zero, mul_zero, zero_div]

/-- Product-of-transitions form
$P_m(N_j = j, N_{j+1} = j) = \frac{j}{m} \prod_{s=1}^{j-1} \frac{m - s}{m}$ for `1 ≤ j < n` and
`j ≤ m`. -/
theorem condProbOccupiedJoint_eq_prod {n m j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hjm : j ≤ m) :
    condProbOccupiedJoint n m j j (j + 1) j =
      ((j : ℝ) / (m : ℝ)) * ∏ s ∈ Finset.Ico 1 j, (((m : ℝ) - (s : ℝ)) / (m : ℝ)) := by
  rw [condProbOccupiedJoint_eq_self_succ hj1 hjn (hj1.trans hjm)]
  have hp : ∀ r ≤ m, 1 ≤ r →
      (∏ s ∈ Finset.Ico 1 r, (((m : ℝ) - (s : ℝ)) / (m : ℝ))) =
        (m.descFactorial r : ℝ) / (m : ℝ) ^ r := by
    intro r hr h1r; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h1r; clear h1r
    induction d with
    | zero =>
      simp only [Nat.zero_add, Finset.Ico_self, Finset.prod_empty, Nat.descFactorial_one, pow_one]
      exact (div_self (Nat.cast_ne_zero.2 (by omega))).symm
    | succ d ih =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ d + 1), ih (by omega)]
      have hd := congrArg (fun x : ℕ ↦ (x : ℝ)) (Nat.descFactorial_succ m (d + 1))
      push_cast [show d + 1 ≤ m by omega] at hd ⊢; rw [hd, pow_succ]; ring
  rw [hp j hjm hj1, pow_succ]; ring

/-- Factorial form $P_m(N_j = j, N_{j+1} = j) = \frac{j \, m!}{(m - j)! \, m^{j+1}}$ for
`1 ≤ j < n` and `j ≤ m`. -/
theorem condProbOccupiedJoint_eq_factorial_div {n m j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (hjm : j ≤ m) :
    condProbOccupiedJoint n m j j (j + 1) j =
      (j : ℝ) * (m ! : ℝ) / (((m - j).factorial : ℝ) * (m : ℝ) ^ (j + 1)) := by
  rw [condProbOccupiedJoint_eq_self_succ hj1 hjn (hj1.trans hjm), cast_descFactorial_eq_div hjm]
  ring

end Papers.arxiv_2012_06891
