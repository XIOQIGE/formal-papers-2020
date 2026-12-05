module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Achieving positive
   rates with predetermined dictionaries", arXiv:2012.10897 (v1),
   https://arxiv.org/abs/2012.10897v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10897.TypicalSets
public import Papers.arxiv_2012_10897.ConflictSetDecoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# General Discrete Memoryless Channels with Predetermined Dictionaries

Formalization of the good input typical set `A_{n,4}(δ)`, its probability and cardinality lower
bounds, the typical-slice and conflict-set fiber cardinality bounds, maximum decoding error
probability on finite codes, the bridge to `InformationTheory.maxBlockError`, positive-rate
dictionary achievability for arbitrary stationary discrete memoryless channels, and the
unrestricted rate achievability corollary `InformationTheory.IsAchievableMaxRate`.

All results are proved under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2012_10897.goodInputFinset`: the good input typical set `A_{n,4}(δ)`.
* `Papers.arxiv_2012_10897.prob_goodInputFinset_ge`: `P(A_{n,4}(δ)) ≥ 1 - δ` for large `n`.
* `Papers.arxiv_2012_10897.card_goodInputFinset_ge`: `#A_{n,4}(δ) ≥ |X|^{n (H(X) - 2δ)}`.
* `Papers.arxiv_2012_10897.card_typicalSlice_le`: `#D_n(x, δ) ≤ |X|^{n (H(Y|X) + 2δ)}`.
* `Papers.arxiv_2012_10897.card_conflict_typicalSlice_le`: conflict-fiber cardinality bound
  `≤ |X|^{n (H(X|Y) + 2δ)}`.
* `Papers.arxiv_2012_10897.generalChannelError`,
  `Papers.arxiv_2012_10897.generalChannelError_eq_maxBlockError`: worst-case decoding error and
  its equivalence with `InformationTheory.maxBlockError`.
* `Papers.arxiv_2012_10897.general_channel_positive_rate_achievable`: predetermined-dictionary
  positive-rate achievability on general stationary discrete memoryless channels.
* `Papers.arxiv_2012_10897.general_channel_unrestricted_achievable`: unrestricted
  maximum-error rate achievability up to `H(X) - H(Y|X) - H(X|Y)`.
-/

public section

namespace Papers.arxiv_2012_10897

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory Filter MeasureTheory

/-! ### Good input typical set `A_{n,4}(δ)` and probability/cardinality bounds -/

section GoodInputSet

private lemma toReal_pi_channelJointPMF_eq {X Y : Type*} (pX : PMF X) (W : DiscreteChannel X Y)
    (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) (fun i ↦ (x i, y i))).toReal =
      (PMF.pi (fun _ : Fin n ↦ pX) x).toReal * (dmcExtend n W x y).toReal := by
  rw [PMF.pi_apply, PMF.pi_apply, dmcExtend_apply, PMF.pi_apply]
  simp_rw [channelJointPMF_apply]
  rw [Finset.prod_mul_distrib, ENNReal.toReal_mul]

private lemma sum_pi_channelJointPMF_fst_eq {X Y : Type*} [Fintype X] (pX : PMF X)
    (W : DiscreteChannel X Y) (n : ℕ) (y : Fin n → Y) :
    (∑ x : Fin n → X,
      (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) (fun i ↦ (x i, y i))).toReal) =
      (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pX W) y).toReal := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod]
  rw [← Fintype.prod_sum fun (i : Fin n) (x_i : X) ↦
    (channelJointPMF pX W (x_i, y i)).toReal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toReal_channelOutputPMF_apply]
  refine Finset.sum_congr rfl fun x_i _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul]

/-- The good input typical set `A_{n,4}(δ)` consisting of marginally typical input words
`x ∈ A_{n,1}(δ)` whose conditional typical slice `D_n(x, δ)` carries conditional probability mass
at least `1 - δ`. -/
def goodInputFinset {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) (n : ℕ) (δ : ℝ) : Finset (Fin n → X) :=
  (margTypicalFinset (Fintype.card X) n pX δ).filter fun x ↦
    1 - δ ≤ ∑ y ∈ typicalSlice pX W n δ x, (dmcExtend n W x y).toReal

/-- Definitional unfolding of `goodInputFinset`. -/
lemma goodInputFinset_def {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) (n : ℕ) (δ : ℝ) :
    goodInputFinset pX W n δ =
      (margTypicalFinset (Fintype.card X) n pX δ).filter fun x ↦
        1 - δ ≤ ∑ y ∈ typicalSlice pX W n δ x, (dmcExtend n W x y).toReal := by
  rfl

/-- Membership characterization for `goodInputFinset`. -/
@[simp] theorem mem_goodInputFinset_iff {X Y : Type*} [Fintype X] [Fintype Y] {pX : PMF X}
    {W : DiscreteChannel X Y} {n : ℕ} {δ : ℝ} {x : Fin n → X} :
    x ∈ goodInputFinset pX W n δ ↔
      x ∈ margTypicalFinset (Fintype.card X) n pX δ ∧
        1 - δ ≤ ∑ y ∈ typicalSlice pX W n δ x, (dmcExtend n W x y).toReal := by
  rw [goodInputFinset_def, Finset.mem_filter]

/-- Every element of `goodInputFinset pX W n δ` lies in `margTypicalFinset (Fintype.card X) n pX
δ`. -/
theorem goodInputFinset_subset_margTypicalFinset {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) (n : ℕ) (δ : ℝ) :
    goodInputFinset pX W n δ ⊆ margTypicalFinset (Fintype.card X) n pX δ := by
  intro x hx
  exact (mem_goodInputFinset_iff.mp hx).1

/-- For `2 ≤ Fintype.card X` and `0 < δ`, the input typical set `goodInputFinset pX W n δ` carries
probability mass at least `1 - δ` for all sufficiently large `n`. -/
theorem prob_goodInputFinset_ge {X Y : Type*} [Fintype X] [Fintype Y]
    (hX : 2 ≤ Fintype.card X) (pX : PMF X) (W : DiscreteChannel X Y) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      1 - δ ≤ ∑ x ∈ goodInputFinset pX W n δ, (PMF.pi (fun _ : Fin n ↦ pX) x).toReal := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · refine Eventually.of_forall fun n ↦ ?_
    have hnn : 0 ≤ ∑ x ∈ goodInputFinset pX W n δ, (PMF.pi (fun _ : Fin n ↦ pX) x).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    linarith
  · have hδ1' : 0 ≤ 1 - δ := sub_nonneg.mpr (le_of_not_ge hδ1)
    filter_upwards [prob_typicalPairFinset_ge hX pX W hδ] with n hn
    let A1 := margTypicalFinset (Fintype.card X) n pX δ
    let A4 := goodInputFinset pX W n δ
    let p : (Fin n → X) → ℝ := fun x ↦ (PMF.pi (fun _ : Fin n ↦ pX) x).toReal
    let S : (Fin n → X) → ℝ := fun x ↦
      ∑ y ∈ typicalSlice pX W n δ x, (dmcExtend n W x y).toReal
    have hp_nn : ∀ x, 0 ≤ p x := fun _ ↦ ENNReal.toReal_nonneg
    have hS_le_one : ∀ x, S x ≤ 1 := fun x ↦
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
        (dmcExtend n W x).sum_toReal_eq_one
    have hsplit : (∑ x ∈ A1, p x * S x) = (∑ x ∈ A4, p x * S x) + ∑ x ∈ A1 \ A4, p x * S x := by
      have hs := Finset.sum_sdiff (goodInputFinset_subset_margTypicalFinset pX W n δ)
        (f := fun x ↦ p x * S x)
      dsimp only [A1, A4] at hs ⊢
      linarith
    have hjoint_eq :
        (∑ z ∈ typicalPairFinset pX W n δ,
          (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) z).toReal) = ∑ x ∈ A1, p x * S x := by
      rw [← sum_typicalSlice_eq_sum_typicalPairFinset pX W n δ]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [p, S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      exact toReal_pi_channelJointPMF_eq pX W n x y
    have hL1 : ∑ x ∈ A4, p x * S x ≤ ∑ x ∈ A4, p x := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      exact mul_le_of_le_one_right (hp_nn x) (hS_le_one x)
    have hL2 : ∑ x ∈ A1 \ A4, p x * S x ≤ (1 - δ) * ∑ x ∈ A1 \ A4, p x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx4⟩
      have hlt : S x < 1 - δ := by
        by_contra hge
        exact hx4 (mem_goodInputFinset_iff.mpr ⟨hx1, not_lt.mp hge⟩)
      rw [mul_comm (1 - δ) (p x)]
      exact mul_le_mul_of_nonneg_left hlt.le (hp_nn x)
    have hcompl_le : ∑ x ∈ A1 \ A4, p x ≤ 1 - ∑ x ∈ A4, p x := by
      have hsub : A1 \ A4 ⊆ Finset.univ \ A4 := fun x hx ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      have h1 : ∑ x ∈ A1 \ A4, p x ≤ ∑ x ∈ Finset.univ \ A4, p x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hp_nn _
      have h2 : (∑ x ∈ Finset.univ \ A4, p x) + ∑ x ∈ A4, p x = 1 := by
        rw [Finset.sum_sdiff (Finset.subset_univ A4)]
        exact (PMF.pi fun _ : Fin n ↦ pX).sum_toReal_eq_one
      linarith
    have hcomb : 1 - δ ^ 2 ≤ (∑ x ∈ A4, p x) + (1 - δ) * (1 - ∑ x ∈ A4, p x) := by
      have hmul : (1 - δ) * ∑ x ∈ A1 \ A4, p x ≤ (1 - δ) * (1 - ∑ x ∈ A4, p x) :=
        mul_le_mul_of_nonneg_left hcompl_le hδ1'
      linarith [hn, hjoint_eq, hsplit, hL1, hL2, hmul]
    have hmul_le : δ * (1 - ∑ x ∈ A4, p x) ≤ δ * δ := by linarith
    have hdiv : 1 - ∑ x ∈ A4, p x ≤ δ := le_of_mul_le_mul_left hmul_le hδ
    change 1 - δ ≤ ∑ x ∈ A4, p x
    linarith

/-- For `2 ≤ Fintype.card X`, `0 < δ < 1`, the cardinality of `goodInputFinset pX W n δ` is at
least `|X|^{n (H_{|X|}(p_X) - 2δ)}` for all sufficiently large `n`. -/
theorem card_goodInputFinset_ge {X Y : Type*} [Fintype X] [Fintype Y]
    (hX : 2 ≤ Fintype.card X) (pX : PMF X) (W : DiscreteChannel X Y)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ (n : ℕ) in atTop,
      (Fintype.card X : ℝ) ^ ((n : ℝ) * (pmfEntropyBase (Fintype.card X) pX - 2 * δ)) ≤
        ((goodInputFinset pX W n δ).card : ℝ) := by
  let N := Fintype.card X
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hbase_gt1 : 1 < (N : ℝ) ^ δ := Real.one_lt_rpow hN_gt1 hδ0
  have htend : Tendsto (fun n : ℕ ↦ (N : ℝ) ^ ((n : ℝ) * δ)) atTop atTop := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt hbase_gt1
    refine ht.congr fun n ↦ ?_
    rw [← Real.rpow_natCast ((N : ℝ) ^ δ) n, ← Real.rpow_mul hN_pos.le, mul_comm]
  have h1sub_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hpow_ge : ∀ᶠ (n : ℕ) in atTop, (1 - δ)⁻¹ ≤ (N : ℝ) ^ ((n : ℝ) * δ) :=
    tendsto_atTop.mp htend (1 - δ)⁻¹
  filter_upwards [prob_goodInputFinset_ge hX pX W hδ0, hpow_ge] with n hprob hpow
  have hsum_le :
      (∑ x ∈ goodInputFinset pX W n δ, (PMF.pi (fun _ : Fin n ↦ pX) x).toReal) ≤
        ((goodInputFinset pX W n δ).card : ℝ) *
          (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N pX - δ)) := by
    calc ∑ x ∈ goodInputFinset pX W n δ, (PMF.pi (fun _ : Fin n ↦ pX) x).toReal
        ≤ ∑ _x ∈ goodInputFinset pX W n δ,
            (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N pX - δ)) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          exact (mem_margTypicalFinset_iff.mp
            (goodInputFinset_subset_margTypicalFinset pX W n δ hx)).2
      _ = ((goodInputFinset pX W n δ).card : ℝ) *
            (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N pX - δ)) := by
          simp
  have hprod_ge_one : 1 ≤ (1 - δ) * (N : ℝ) ^ ((n : ℝ) * δ) := by
    have hmul := mul_le_mul_of_nonneg_left hpow h1sub_pos.le
    rwa [mul_inv_cancel₀ h1sub_pos.ne'] at hmul
  have hpow1_pos : 0 < (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - 2 * δ)) :=
    Real.rpow_pos_of_pos hN_pos _
  have hpow2_pos : 0 < (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - δ)) :=
    Real.rpow_pos_of_pos hN_pos _
  calc (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - 2 * δ))
      = 1 * (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - 2 * δ)) := (one_mul _).symm
    _ ≤ ((1 - δ) * (N : ℝ) ^ ((n : ℝ) * δ)) *
          (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - 2 * δ)) :=
        mul_le_mul_of_nonneg_right hprod_ge_one hpow1_pos.le
    _ = (1 - δ) * ((N : ℝ) ^ ((n : ℝ) * δ) *
          (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - 2 * δ))) := by ring
    _ = (1 - δ) * (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - δ)) := by
        congr 1
        rw [← Real.rpow_add hN_pos]
        congr 1
        ring
    _ ≤ ((goodInputFinset pX W n δ).card : ℝ) *
          (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N pX - δ)) *
          (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - δ)) :=
        mul_le_mul_of_nonneg_right (hprob.trans hsum_le) hpow2_pos.le
    _ = ((goodInputFinset pX W n δ).card : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hN_pos, neg_mul, neg_add_cancel, Real.rpow_zero, mul_one]

end GoodInputSet

/-! ### Conditional typical-slice and conflict-set fiber cardinality bounds -/

section FiberBounds

/-- For `2 ≤ Fintype.card X` and `x ∈ A_{n,1}(δ)`, the conditional typical slice `D_n(x, δ)` has
cardinality at most `|X|^{n (H(Y | X) + 2δ)}`. -/
theorem card_typicalSlice_le {X Y : Type*} [Fintype X] [Fintype Y]
    (hX : 2 ≤ Fintype.card X) (pX : PMF X) (W : DiscreteChannel X Y) (n : ℕ) (δ : ℝ)
    {x : Fin n → X} (hx : x ∈ margTypicalFinset (Fintype.card X) n pX δ) :
    ((typicalSlice pX W n δ x).card : ℝ) ≤
      (Fintype.card X : ℝ) ^ ((n : ℝ) * (condEntropyYGivenXBase pX W + 2 * δ)) := by
  let N := Fintype.card X
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hx_hi : (PMF.pi (fun _ : Fin n ↦ pX) x).toReal ≤
      (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N pX - δ)) :=
    (mem_margTypicalFinset_iff.mp hx).2
  have hy_lb : ∀ y ∈ typicalSlice pX W n δ x,
      (N : ℝ) ^ (-(n : ℝ) * (condEntropyYGivenXBase pX W + 2 * δ)) ≤
        (dmcExtend n W x y).toReal := fun y hy ↦ by
    have hjoint : (fun i ↦ (x i, y i)) ∈
        margTypicalFinset N n (channelJointPMF pX W) δ :=
      (mem_typicalPairFinset_iff.mp (mem_typicalSlice_iff_mem_typicalPairFinset.mp hy)).2.2
    have hxy_lo : (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N (channelJointPMF pX W) + δ)) ≤
        (PMF.pi (fun _ : Fin n ↦ pX) x).toReal * (dmcExtend n W x y).toReal := by
      rw [← toReal_pi_channelJointPMF_eq]
      exact (mem_margTypicalFinset_iff.mp hjoint).1
    have hxy_hi : (PMF.pi (fun _ : Fin n ↦ pX) x).toReal * (dmcExtend n W x y).toReal ≤
        (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N pX - δ)) * (dmcExtend n W x y).toReal :=
      mul_le_mul_of_nonneg_right hx_hi ENNReal.toReal_nonneg
    have hscale_pos : 0 < (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - δ)) :=
      Real.rpow_pos_of_pos hN_pos _
    have hmul := mul_le_mul_of_nonneg_left (hxy_lo.trans hxy_hi) hscale_pos.le
    have hlhs : (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - δ)) *
          (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N (channelJointPMF pX W) + δ)) =
        (N : ℝ) ^ (-(n : ℝ) * (condEntropyYGivenXBase pX W + 2 * δ)) := by
      rw [← Real.rpow_add hN_pos, condEntropyYGivenXBase_def]
      congr 1
      ring
    have hrhs : (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - δ)) *
          ((N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N pX - δ)) * (dmcExtend n W x y).toReal) =
        (dmcExtend n W x y).toReal := by
      rw [← mul_assoc, ← Real.rpow_add hN_pos, neg_mul, add_neg_cancel, Real.rpow_zero, one_mul]
    rwa [hlhs, hrhs] at hmul
  have hsum_lb :
      ((typicalSlice pX W n δ x).card : ℝ) *
          (N : ℝ) ^ (-(n : ℝ) * (condEntropyYGivenXBase pX W + 2 * δ)) ≤
        1 := by
    calc ((typicalSlice pX W n δ x).card : ℝ) *
            (N : ℝ) ^ (-(n : ℝ) * (condEntropyYGivenXBase pX W + 2 * δ))
        = ∑ _y ∈ typicalSlice pX W n δ x,
            (N : ℝ) ^ (-(n : ℝ) * (condEntropyYGivenXBase pX W + 2 * δ)) := by simp
      _ ≤ ∑ y ∈ typicalSlice pX W n δ x, (dmcExtend n W x y).toReal :=
          Finset.sum_le_sum hy_lb
      _ ≤ ∑ y : Fin n → Y, (dmcExtend n W x y).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
      _ = 1 := (dmcExtend n W x).sum_toReal_eq_one
  have hpos : 0 < (N : ℝ) ^ ((n : ℝ) * (condEntropyYGivenXBase pX W + 2 * δ)) :=
    Real.rpow_pos_of_pos hN_pos _
  have hmul := mul_le_mul_of_nonneg_right hsum_lb hpos.le
  rw [mul_assoc, ← Real.rpow_add hN_pos, neg_mul, neg_add_cancel, Real.rpow_zero, mul_one,
    one_mul] at hmul
  exact hmul

/-- For `2 ≤ Fintype.card X`, any dictionary `D_n : Finset (Fin n → X)`, and any output word
`y ∈ A_{n,2}(δ)`, the conflict fiber `{x ∈ D_n | y ∈ D_n(x, δ)}` has cardinality at most
`|X|^{n (H(X | Y) + 2δ)}`. -/
theorem card_conflict_typicalSlice_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (hX : 2 ≤ Fintype.card X) (pX : PMF X) (W : DiscreteChannel X Y) (n : ℕ) (δ : ℝ)
    (D_n : Finset (Fin n → X)) {y : Fin n → Y}
    (hy : y ∈ margTypicalFinset (Fintype.card X) n (channelOutputPMF pX W) δ) :
    ((D_n.filter fun x ↦ y ∈ typicalSlice pX W n δ x).card : ℝ) ≤
      (Fintype.card X : ℝ) ^ ((n : ℝ) * (condEntropyXGivenYBase pX W + 2 * δ)) := by
  let N := Fintype.card X
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let C_y : Finset (Fin n → X) := D_n.filter fun x ↦ y ∈ typicalSlice pX W n δ x
  have hterm_lb : ∀ x ∈ C_y,
      (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N (channelJointPMF pX W) + δ)) ≤
        (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) (fun i ↦ (x i, y i))).toReal :=
    fun x hx ↦ by
      have hy_slice : y ∈ typicalSlice pX W n δ x :=
        (Finset.mem_filter.mp hx).2
      have hjoint : (fun i ↦ (x i, y i)) ∈
          margTypicalFinset N n (channelJointPMF pX W) δ :=
        (mem_typicalPairFinset_iff.mp
          (mem_typicalSlice_iff_mem_typicalPairFinset.mp hy_slice)).2.2
      exact (mem_margTypicalFinset_iff.mp hjoint).1
  have hsum_le :
      (C_y.card : ℝ) *
          (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N (channelJointPMF pX W) + δ)) ≤
        (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N (channelOutputPMF pX W) - δ)) := by
    calc (C_y.card : ℝ) *
            (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N (channelJointPMF pX W) + δ))
        = ∑ _x ∈ C_y,
            (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N (channelJointPMF pX W) + δ)) := by simp
      _ ≤ ∑ x ∈ C_y,
            (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) (fun i ↦ (x i, y i))).toReal :=
          Finset.sum_le_sum hterm_lb
      _ ≤ ∑ x : Fin n → X,
            (PMF.pi (fun _ : Fin n ↦ channelJointPMF pX W) (fun i ↦ (x i, y i))).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
      _ = (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pX W) y).toReal :=
          sum_pi_channelJointPMF_fst_eq pX W n y
      _ ≤ (N : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase N (channelOutputPMF pX W) - δ)) :=
          (mem_margTypicalFinset_iff.mp hy).2
  have hpos : 0 < (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N (channelJointPMF pX W) + δ)) :=
    Real.rpow_pos_of_pos hN_pos _
  have hmul := mul_le_mul_of_nonneg_right hsum_le hpos.le
  rw [mul_assoc, ← Real.rpow_add hN_pos, neg_mul, neg_add_cancel, Real.rpow_zero, mul_one,
    ← Real.rpow_add hN_pos] at hmul
  refine hmul.trans_eq ?_
  rw [condEntropyXGivenYBase_def]
  congr 1
  ring

end FiberBounds

/-! ### General channel block decoding error and `maxBlockError` bridge -/

section ChannelError

private def classicalCodewordError {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y) (n : ℕ)
    (C : Finset (Fin n → X)) (g : (Fin n → Y) → C) (x : Fin n → X) : ℝ := by
  classical
  exact ∑ y : Fin n → Y, if (g y : Fin n → X) ≠ x then (dmcExtend n W x y).toReal else 0

private lemma classicalCodewordError_def {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y)
    (n : ℕ) (C : Finset (Fin n → X)) (g : (Fin n → Y) → C) (x : Fin n → X) :
    classicalCodewordError W n C g x = by
      classical
      exact ∑ y : Fin n → Y,
        if (g y : Fin n → X) ≠ x then (dmcExtend n W x y).toReal else 0 := by
  rfl

private lemma classicalCodewordError_eq {X Y : Type*} [Fintype Y] [DecidableEq X]
    (W : DiscreteChannel X Y) (n : ℕ) (C : Finset (Fin n → X)) (g : (Fin n → Y) → C)
    (x : Fin n → X) :
    classicalCodewordError W n C g x =
      ∑ y : Fin n → Y, if (g y : Fin n → X) ≠ x then (dmcExtend n W x y).toReal else 0 := by
  rw [classicalCodewordError_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> rfl

/-- Maximum decoding error probability over codewords `x ∈ C` when communicating through
`dmcExtend n W` with code `C : Finset (Fin n → X)` and decoder `g : (Fin n → Y) → C`. -/
def generalChannelError {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y) (n : ℕ)
    (C : Finset (Fin n → X)) (hC : C.Nonempty) (g : (Fin n → Y) → C) : ℝ := by
  classical
  exact C.sup' hC fun x ↦
    ∑ y : Fin n → Y, if (g y : Fin n → X) ≠ x then (dmcExtend n W x y).toReal else 0

/-- Definitional unfolding of `generalChannelError`. -/
lemma generalChannelError_def {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y) (n : ℕ)
    (C : Finset (Fin n → X)) (hC : C.Nonempty) (g : (Fin n → Y) → C) :
    generalChannelError W n C hC g = by
      classical
      exact C.sup' hC fun x ↦
        ∑ y : Fin n → Y, if (g y : Fin n → X) ≠ x then (dmcExtend n W x y).toReal else 0 := by
  rfl

private lemma generalChannelError_eq_sup' {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y)
    (n : ℕ) (C : Finset (Fin n → X)) (hC : C.Nonempty) (g : (Fin n → Y) → C) :
    generalChannelError W n C hC g = C.sup' hC (classicalCodewordError W n C g) := by
  rfl

/-- Each codeword's decoding error probability is bounded above by `generalChannelError`. -/
theorem le_generalChannelError {X Y : Type*} [Fintype Y] [DecidableEq X]
    (W : DiscreteChannel X Y) (n : ℕ) {C : Finset (Fin n → X)} (hC : C.Nonempty)
    (g : (Fin n → Y) → C) {x : Fin n → X} (hx : x ∈ C) :
    (∑ y : Fin n → Y,
      if (g y : Fin n → X) ≠ x then (dmcExtend n W x y).toReal else 0) ≤
      generalChannelError W n C hC g := by
  rw [generalChannelError_eq_sup', ← classicalCodewordError_eq]
  exact Finset.le_sup' (classicalCodewordError W n C g) hx

/-- `generalChannelError W n C hC g` is always nonnegative. -/
theorem generalChannelError_nonneg {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y) (n : ℕ)
    (C : Finset (Fin n → X)) (hC : C.Nonempty) (g : (Fin n → Y) → C) :
    0 ≤ generalChannelError W n C hC g := by
  classical
  let x : Fin n → X := hC.choose
  have hx : x ∈ C := hC.choose_spec
  have h0 : 0 ≤ ∑ y : Fin n → Y,
      if (g y : Fin n → X) ≠ x then (dmcExtend n W x y).toReal else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  exact h0.trans (le_generalChannelError W n hC g hx)

/-- Non-strict upper-bound characterization for `generalChannelError`. -/
@[simp] theorem generalChannelError_le_iff {X Y : Type*} [Fintype Y] [DecidableEq X]
    (W : DiscreteChannel X Y) (n : ℕ) (C : Finset (Fin n → X)) (hC : C.Nonempty)
    (g : (Fin n → Y) → C) {r : ℝ} :
    generalChannelError W n C hC g ≤ r ↔
      ∀ x ∈ C, (∑ y : Fin n → Y,
        if (g y : Fin n → X) ≠ x then (dmcExtend n W x y).toReal else 0) ≤ r := by
  rw [generalChannelError_eq_sup', Finset.sup'_le_iff]
  simp_rw [classicalCodewordError_eq]

/-- Strict upper-bound characterization for `generalChannelError`. -/
@[simp] theorem generalChannelError_lt_iff {X Y : Type*} [Fintype Y] [DecidableEq X]
    (W : DiscreteChannel X Y) (n : ℕ) (C : Finset (Fin n → X)) (hC : C.Nonempty)
    (g : (Fin n → Y) → C) {r : ℝ} :
    generalChannelError W n C hC g < r ↔
      ∀ x ∈ C, (∑ y : Fin n → Y,
        if (g y : Fin n → X) ≠ x then (dmcExtend n W x y).toReal else 0) < r := by
  rw [generalChannelError_eq_sup', Finset.sup'_lt_iff]
  simp_rw [classicalCodewordError_eq]

/-- Bridge equating `generalChannelError` on a finite code `C` with
`InformationTheory.maxBlockError` on the induced `InformationTheory.ChannelBlockCode` along any
bijection `e : C ≃ Fin M`. -/
theorem generalChannelError_eq_maxBlockError {X Y : Type*} [Fintype Y]
    (W : DiscreteChannel X Y) (n : ℕ) (C : Finset (Fin n → X)) (hC : C.Nonempty)
    (g : (Fin n → Y) → C) {M : ℕ} (e : C ≃ Fin M) :
    generalChannelError W n C hC g =
      maxBlockError W ⟨fun m ↦ (e.symm m : Fin n → X), fun y ↦ e (g y)⟩ := by
  classical
  let bc : ChannelBlockCode X Y n M := ⟨fun m ↦ (e.symm m : Fin n → X), fun y ↦ e (g y)⟩
  let x₀ : C := ⟨hC.choose, hC.choose_spec⟩
  have hM : 0 < M := Fin.pos (e x₀)
  have hcw : ∀ m : Fin M,
      codeWordError W bc m =
        ∑ y : Fin n → Y,
          if (g y : Fin n → X) ≠ (e.symm m : Fin n → X) then
            (dmcExtend n W (e.symm m : Fin n → X) y).toReal
          else 0 := fun m ↦ by
    rw [codeWordError_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hiff : bc.decoder y ≠ m ↔ (g y : Fin n → X) ≠ (e.symm m : Fin n → X) := by
      change e (g y) ≠ m ↔ (g y : Fin n → X) ≠ (e.symm m : Fin n → X)
      rw [ne_eq, ne_eq, ← e.symm.apply_eq_iff_eq, e.symm_apply_apply, Subtype.coe_inj]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  refine le_antisymm ?_ ?_
  · rw [generalChannelError_le_iff]
    intro x hx
    let m : Fin M := e ⟨x, hx⟩
    have hm_enc : (e.symm m : Fin n → X) = x := by
      simp [m]
    have hcw_m : codeWordError W bc m =
        ∑ y : Fin n → Y,
          if (g y : Fin n → X) ≠ x then (dmcExtend n W x y).toReal else 0 := by
      simpa only [hm_enc] using hcw m
    rw [← hcw_m]
    exact codeWordError_le_maxBlockError W bc m
  · rw [maxBlockError_le_iff W bc hM]
    intro m
    rw [hcw m]
    exact le_generalChannelError W n hC g (e.symm m).2

/-- Converse bridge equating `InformationTheory.maxBlockError` of an injective
`ChannelBlockCode` with `generalChannelError` on its image code. -/
theorem maxBlockError_eq_generalChannelError {X Y : Type*} [Fintype Y] [DecidableEq X]
    (W : DiscreteChannel X Y) {n M : ℕ} (C : ChannelBlockCode X Y n M)
    (hM : 0 < M) (h_inj : Function.Injective C.encoder) :
    maxBlockError W C =
      generalChannelError W n (Finset.univ.image C.encoder)
        ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩).image C.encoder)
        (fun y ↦ ⟨C.encoder (C.decoder y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) := by
  let Cset : Finset (Fin n → X) := Finset.univ.image C.encoder
  have hC : Cset.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩).image C.encoder
  let g : (Fin n → Y) → Cset :=
    fun y ↦ ⟨C.encoder (C.decoder y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hcw : ∀ m : Fin M,
      codeWordError W C m =
        ∑ y : Fin n → Y,
          if (g y : Fin n → X) ≠ C.encoder m then (dmcExtend n W (C.encoder m) y).toReal else 0 :=
    fun m ↦ by
      rw [codeWordError_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hiff : C.decoder y ≠ m ↔ (g y : Fin n → X) ≠ C.encoder m := by
        change C.decoder y ≠ m ↔ C.encoder (C.decoder y) ≠ C.encoder m
        exact not_congr h_inj.eq_iff.symm
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
  refine le_antisymm ?_ ?_
  · rw [maxBlockError_le_iff W C hM]
    intro m
    rw [hcw m]
    exact le_generalChannelError W n hC g (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  · rw [generalChannelError_le_iff]
    intro x hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
    rw [← hcw m]
    exact codeWordError_le_maxBlockError W C m

end ChannelError

/-! ### Positive-rate achievability on general stationary channels -/

section MainTheorem

private lemma measureReal_pi_eval_mem {ι α : Type*} [Fintype ι] [Finite α]
    [MeasurableSpace (ι → α)] [MeasurableSingletonClass (ι → α)]
    (μ : ι → PMF α) (x : ι) (T : Finset α) :
    (PMF.pi μ).toMeasure.real {ω : ι → α | ω x ∈ (T : Set α)} = ∑ y ∈ T, (μ x y).toReal := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  rw [measureReal_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun ω _ ↦ ne_top_of_le_ne_top ((PMF.pi μ).apply_ne_top ω)
      (Set.indicator_le_self _ _ ω)]
  have hite :
      (∑ ω : ι → α, ({ω : ι → α | ω x ∈ (T : Set α)}.indicator (⇑(PMF.pi μ)) ω).toReal) =
        ∑ ω : ι → α, if ω x ∈ T then (PMF.pi μ ω).toReal else 0 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω x ∈ T
    · simp [Set.indicator_of_mem, hω]
    · simp [Set.indicator_of_notMem, hω]
  rw [hite]
  let eqv := (Equiv.piSplitAt x (fun _ : ι ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hsplit : ∀ (y : α) (rest : {k : ι // k ≠ x} → α),
      (if eqv (y, rest) x ∈ T then (PMF.pi μ (eqv (y, rest))).toReal else 0) =
        (if y ∈ T then (μ x y).toReal else 0) *
          (PMF.pi (fun k : {k : ι // k ≠ x} ↦ μ k.1) rest).toReal := fun y rest ↦ by
    have hxy : eqv (y, rest) x = y := by simp [eqv]
    have hpi : (PMF.pi μ (eqv (y, rest))).toReal =
        (μ x y).toReal * (PMF.pi (fun k : {k : ι // k ≠ x} ↦ μ k.1) rest).toReal := by
      rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), hxy]
      congr 1
      rw [← Finset.prod_coe_sort (Finset.univ.erase x)]
      let esub : ↥(Finset.univ.erase x) ≃ {k : ι // k ≠ x} :=
        { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
          invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← esub.symm.prod_comp]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk : eqv (y, rest) k.1 = rest k := by simp [eqv, k.2]
      change (μ k.1 (eqv (y, rest) k.1)).toReal = (μ k.1 (rest k)).toReal
      rw [hk]
    rw [hxy, hpi]
    split_ifs <;> ring
  simp_rw [hsplit, ← Finset.mul_sum,
    (PMF.pi (fun k : {k : ι // k ≠ x} ↦ μ k.1)).sum_toReal_eq_one, mul_one,
    ← Finset.sum_filter]
  congr 1
  ext y
  simp

/-- **Positive-rate dictionary achievability on general stationary channels**: for a stationary
discrete memoryless channel `W : DiscreteChannel X Y`, input distribution `pX : PMF X`,
`0 < α ≤ H_{|X|}(pX)`, and `ε > 0`, for all sufficiently large blocklengths `n` there exists a
good input set `B_n` of cardinality at least `|X|^{n (H(X) - 2ε)}` such that every dictionary
`D_n ⊆ B_n` of size at least `⌊|X|^{n (α - 2ε)}⌋` contains, for every positive rate
`R < α - H(Y | X) - H(X | Y) - 7ε`, a code `C_n ⊆ D_n` of size `⌈|X|^{nR}⌉` and a decoder `g_n`
with maximum decoding error probability strictly less than `ε`. -/
theorem general_channel_positive_rate_achievable {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) {α : ℝ} (hα0 : 0 < α)
    (hαH : α ≤ pmfEntropyBase (Fintype.card X) pX) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop,
      ∃ B_n : Finset (Fin n → X),
        (Fintype.card X : ℝ) ^ ((n : ℝ) * (pmfEntropyBase (Fintype.card X) pX - 2 * ε)) ≤
            (B_n.card : ℝ) ∧
          ∀ D_n ⊆ B_n,
            Nat.floor ((Fintype.card X : ℝ) ^ ((n : ℝ) * (α - 2 * ε))) ≤ D_n.card →
            ∀ R : ℝ, 0 < R →
              R < α - condEntropyYGivenXBase pX W - condEntropyXGivenYBase pX W - 7 * ε →
              ∃ (C_n : Finset (Fin n → X)) (hC : C_n.Nonempty) (g_n : (Fin n → Y) → C_n),
                C_n ⊆ D_n ∧
                  C_n.card = Nat.ceil ((Fintype.card X : ℝ) ^ ((n : ℝ) * R)) ∧
                  generalChannelError W n C_n hC g_n < ε := by
  classical
  let N := Fintype.card X
  have hH_pos : 0 < pmfEntropyBase N pX := lt_of_lt_of_le hα0 hαH
  have hX : 2 ≤ N := card_ge_two_of_zero_lt_pmfEntropyBase hH_pos
  have hX_ne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hY_ne : Nonempty Y :=
    let ⟨y₀, _⟩ := (W (Classical.arbitrary X)).support_nonempty
    ⟨y₀⟩
  have hH_le1 : pmfEntropyBase N pX ≤ 1 := pmfEntropyBase_le_one hX pX
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  by_cases hε_ge : 1 / 7 ≤ ε
  · refine Eventually.of_forall fun n ↦ ?_
    refine ⟨Finset.univ, ?_, fun D_n _ _ R hR0 hR_lt ↦ ?_⟩
    · have hexp_le : (n : ℝ) * (pmfEntropyBase N pX - 2 * ε) ≤ (n : ℝ) := by
        have h1 : pmfEntropyBase N pX - 2 * ε ≤ 1 := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - 2 * ε))
          ≤ (N : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_gt1.le hexp_le
        _ = (N : ℝ) ^ n := Real.rpow_natCast _ n
        _ = ((Finset.univ : Finset (Fin n → X)).card : ℝ) := by
            simp [Finset.card_univ, Fintype.card_fin, N]
    · have hHYX : 0 ≤ condEntropyYGivenXBase pX W := condEntropyYGivenXBase_nonneg pX W
      have hHXY : 0 ≤ condEntropyXGivenYBase pX W := condEntropyXGivenYBase_nonneg pX W
      exfalso
      linarith
  · have hε_lt : ε < 1 / 7 := lt_of_not_ge hε_ge
    let δ : ℝ := ε / 2
    have hδ0 : 0 < δ := half_pos hε
    have hδ1 : δ < 1 := by dsimp [δ]; linarith
    have hpow_3ε : ∀ᶠ (n : ℕ) in atTop, (4 : ℝ) ≤ (N : ℝ) ^ ((n : ℝ) * (3 * ε)) := by
      have hbase : 1 < (N : ℝ) ^ (3 * ε) := Real.one_lt_rpow hN_gt1 (by linarith)
      have ht := tendsto_pow_atTop_atTop_of_one_lt hbase
      have ht' : Tendsto (fun n : ℕ ↦ (N : ℝ) ^ ((n : ℝ) * (3 * ε))) atTop atTop :=
        ht.congr fun n ↦ by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (3 * ε)) n, ← Real.rpow_mul hN_pos.le, mul_comm]
      exact tendsto_atTop.mp ht' 4
    have hpow_5ε : ∀ᶠ (n : ℕ) in atTop, (2 : ℝ) ≤ (N : ℝ) ^ ((n : ℝ) * (5 * ε)) := by
      have hbase : 1 < (N : ℝ) ^ (5 * ε) := Real.one_lt_rpow hN_gt1 (by linarith)
      have ht := tendsto_pow_atTop_atTop_of_one_lt hbase
      have ht' : Tendsto (fun n : ℕ ↦ (N : ℝ) ^ ((n : ℝ) * (5 * ε))) atTop atTop :=
        ht.congr fun n ↦ by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (5 * ε)) n, ← Real.rpow_mul hN_pos.le, mul_comm]
      exact tendsto_atTop.mp ht' 2
    filter_upwards [card_goodInputFinset_ge hX pX W hδ0 hδ1, hpow_3ε, hpow_5ε] with
      n hcard_Bn h4 h2
    let B_n : Finset (Fin n → X) := goodInputFinset pX W n δ
    refine ⟨B_n, ?_, fun D_n hDn_sub hDn_card R hR0 hR_lt ↦ ?_⟩
    · have hexp_le : (n : ℝ) * (pmfEntropyBase N pX - 2 * ε) ≤
          (n : ℝ) * (pmfEntropyBase N pX - 2 * δ) := by
        have h1 : pmfEntropyBase N pX - 2 * ε ≤ pmfEntropyBase N pX - 2 * δ := by
          dsimp [δ]; linarith
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      exact (Real.rpow_le_rpow_of_exponent_le hN_gt1.le hexp_le).trans hcard_Bn
    · have hHYX : 0 ≤ condEntropyYGivenXBase pX W := condEntropyYGivenXBase_nonneg pX W
      have hHXY : 0 ≤ condEntropyXGivenYBase pX W := condEntropyXGivenYBase_nonneg pX W
      have h5ε_le : 5 * ε ≤ α - 2 * ε := by linarith
      have hpow_α2ε_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((n : ℝ) * (α - 2 * ε)) := by
        refine h2.trans (Real.rpow_le_rpow_of_exponent_le hN_gt1.le ?_)
        exact mul_le_mul_of_nonneg_left h5ε_le (Nat.cast_nonneg _)
      have hDn_ge2 : 2 ≤ D_n.card := by
        have hfloor2 : 2 ≤ Nat.floor ((N : ℝ) ^ ((n : ℝ) * (α - 2 * ε))) :=
          Nat.le_floor (by exact_mod_cast hpow_α2ε_ge2)
        exact hfloor2.trans hDn_card
      have hDn_ne : D_n.Nonempty := Finset.card_pos.mp (by omega)
      have hDn_real_lb :
          (1 / 2 : ℝ) * (N : ℝ) ^ ((n : ℝ) * (α - 2 * ε)) ≤ (D_n.card : ℝ) := by
        have hfloor_gt : (N : ℝ) ^ ((n : ℝ) * (α - 2 * ε)) - 1 <
            (Nat.floor ((N : ℝ) ^ ((n : ℝ) * (α - 2 * ε))) : ℝ) :=
          Nat.sub_one_lt_floor _
        have hDn_cast : (Nat.floor ((N : ℝ) ^ ((n : ℝ) * (α - 2 * ε))) : ℝ) ≤ (D_n.card : ℝ) := by
          exact_mod_cast hDn_card
        linarith
      let Ω : Type _ := ↥D_n → (Fin n → Y)
      let _ : MeasurableSpace (Fin n → Y) := ⊤
      let _ : MeasurableSpace Ω := ⊤
      have _ : MeasurableSingletonClass (Fin n → Y) := ⟨fun _ ↦ trivial⟩
      have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
      let μ : ↥D_n → PMF (Fin n → Y) := fun x ↦ dmcExtend n W x.1
      let P : Measure Ω := (PMF.pi μ).toMeasure
      let θ : ↥D_n → Ω → (Fin n → Y) := fun x ω ↦ ω x
      have hθ : ∀ x : ↥D_n, Measurable (θ x) := fun _ ↦ measurable_from_top
      let D : ↥D_n → Finset (Fin n → Y) := fun x ↦ typicalSlice pX W n δ x.1
      have hD_prob : ∀ x : ↥D_n, 1 - δ ≤ P.real {ω | θ x ω ∈ (D x : Set (Fin n → Y))} :=
        fun x ↦ by
          dsimp [P, θ, D]
          rw [measureReal_pi_eval_mem μ x (typicalSlice pX W n δ x.1)]
          exact (mem_goodInputFinset_iff.mp (hDn_sub x.2)).2
      let M : ℕ := Nat.ceil ((N : ℝ) ^ ((n : ℝ) * R))
      have hM1 : 1 ≤ M := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _)
      have hNR_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((n : ℝ) * R) :=
        Real.one_le_rpow hN_gt1.le (mul_nonneg (Nat.cast_nonneg _) hR0.le)
      have hM_lt : (M : ℝ) < 2 * (N : ℝ) ^ ((n : ℝ) * R) := by
        have hceil := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hN_pos ((n : ℝ) * R)).le
        linarith
      have hdL_le :
          (maxProbableCard D : ℝ) ≤ (N : ℝ) ^ ((n : ℝ) * (condEntropyYGivenXBase pX W + ε)) := by
        have h_each : ∀ x : ↥D_n,
            ((D x).card : ℝ) ≤ (N : ℝ) ^ ((n : ℝ) * (condEntropyYGivenXBase pX W + ε)) := by
          intro x
          have hx_A1 : x.1 ∈ margTypicalFinset N n pX δ :=
            goodInputFinset_subset_margTypicalFinset pX W n δ (hDn_sub x.2)
          have hcard := card_typicalSlice_le hX pX W n δ hx_A1
          rwa [show 2 * δ = ε by dsimp [δ]; ring] at hcard
        obtain ⟨x₀⟩ := Finset.Nonempty.to_subtype hDn_ne
        have _ : Nonempty ↥D_n := ⟨x₀⟩
        obtain ⟨x_max, _, hx_max⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
          (fun x : ↥D_n ↦ (D x).card)
        have hmax_eq : maxProbableCard D = (D x_max).card := by
          rw [maxProbableCard_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
          exact hx_max
        rw [hmax_eq]
        exact h_each x_max
      have hdR_le :
          (maxConflictCard D : ℝ) ≤ (N : ℝ) ^ ((n : ℝ) * (condEntropyXGivenYBase pX W + ε)) := by
        have h_each : ∀ y : Fin n → Y,
            ((conflictSet D y).card : ℝ) ≤
              (N : ℝ) ^ ((n : ℝ) * (condEntropyXGivenYBase pX W + ε)) := by
          intro y
          by_cases hy : y ∈ margTypicalFinset N n (channelOutputPMF pX W) δ
          · have hsub_eq :
                (conflictSet D y).map (Function.Embedding.subtype _) =
                  D_n.filter fun x ↦ y ∈ typicalSlice pX W n δ x := by
              ext x
              simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
                mem_conflictSet, Finset.mem_filter, D]
              constructor
              · rintro ⟨x', hx', hy', rfl⟩
                exact ⟨hx', hy'⟩
              · rintro ⟨hx', hy'⟩
                exact ⟨x, hx', hy', rfl⟩
            have hcard_eq : (conflictSet D y).card =
                (D_n.filter fun x ↦ y ∈ typicalSlice pX W n δ x).card := by
              rw [← Finset.card_map (Function.Embedding.subtype _), hsub_eq]
            rw [hcard_eq]
            have hcard := card_conflict_typicalSlice_le hX pX W n δ D_n hy
            rwa [show 2 * δ = ε by dsimp [δ]; ring] at hcard
          · have h_empty : conflictSet D y = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              rw [mem_conflictSet] at hx
              exact hy (typicalSlice_subset_margTypicalFinset pX W n δ x.1 hx)
            rw [h_empty, Finset.card_empty, Nat.cast_zero]
            exact (Real.rpow_pos_of_pos hN_pos _).le
        obtain ⟨y_max, _, hy_max⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
          (fun y : Fin n → Y ↦ (conflictSet D y).card)
        have hmax_eq : maxConflictCard D = (conflictSet D y_max).card := by
          rw [maxConflictCard_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
          exact hy_max
        rw [hmax_eq]
        exact h_each y_max
      have hd_pos : 0 < (maxProbableCard D : ℝ) * (maxConflictCard D : ℝ) := by
        obtain ⟨x₀, hx₀⟩ := hDn_ne
        let x₀' : ↥D_n := ⟨x₀, hx₀⟩
        have hsum_pos : 0 < ∑ y ∈ D x₀', (dmcExtend n W x₀ y).toReal := by
          have hprob := (mem_goodInputFinset_iff.mp (hDn_sub hx₀)).2
          have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
          exact lt_of_lt_of_le h1δ hprob
        have hDx₀_ne : (D x₀').Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          simp [hemp] at hsum_pos
        obtain ⟨y₀, hy₀⟩ := hDx₀_ne
        have hdL_pos : 0 < maxProbableCard D :=
          lt_of_lt_of_le (Finset.card_pos.mpr ⟨y₀, hy₀⟩) (card_le_maxProbableCard D x₀')
        have hdR_pos : 0 < maxConflictCard D :=
          lt_of_lt_of_le (Finset.card_pos.mpr ⟨x₀', mem_conflictSet.mpr hy₀⟩)
            (card_conflictSet_le_maxConflictCard D y₀)
        exact mul_pos (Nat.cast_pos.mpr hdL_pos) (Nat.cast_pos.mpr hdR_pos)
      have hM_mul_lt :
          (M : ℝ) * ((maxProbableCard D : ℝ) * (maxConflictCard D : ℝ)) <
            (Fintype.card ↥D_n : ℝ) := by
        have hprod_bound :
            (maxProbableCard D : ℝ) * (maxConflictCard D : ℝ) ≤
              (N : ℝ) ^ ((n : ℝ) * (condEntropyYGivenXBase pX W + ε)) *
                (N : ℝ) ^ ((n : ℝ) * (condEntropyXGivenYBase pX W + ε)) :=
          mul_le_mul hdL_le hdR_le (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hN_pos _).le
        have hstep1 :
            (M : ℝ) * ((maxProbableCard D : ℝ) * (maxConflictCard D : ℝ)) <
              (2 * (N : ℝ) ^ ((n : ℝ) * R)) *
                ((N : ℝ) ^ ((n : ℝ) * (condEntropyYGivenXBase pX W + ε)) *
                  (N : ℝ) ^ ((n : ℝ) * (condEntropyXGivenYBase pX W + ε))) :=
          (mul_lt_mul_of_pos_right hM_lt hd_pos).trans_le
            (mul_le_mul_of_nonneg_left hprod_bound (by positivity))
        have h_expgap : 3 * ε ≤
            (α - 2 * ε) - (R + (condEntropyYGivenXBase pX W + ε) +
              (condEntropyXGivenYBase pX W + ε)) := by
          linarith
        have hpow_ge4 :
            4 ≤ (N : ℝ) ^ ((n : ℝ) *
              ((α - 2 * ε) - (R + (condEntropyYGivenXBase pX W + ε) +
                (condEntropyXGivenYBase pX W + ε)))) :=
          h4.trans (Real.rpow_le_rpow_of_exponent_le hN_gt1.le
            (mul_le_mul_of_nonneg_left h_expgap (Nat.cast_nonneg _)))
        have hstep2 :
            (2 * (N : ℝ) ^ ((n : ℝ) * R)) *
                ((N : ℝ) ^ ((n : ℝ) * (condEntropyYGivenXBase pX W + ε)) *
                  (N : ℝ) ^ ((n : ℝ) * (condEntropyXGivenYBase pX W + ε))) ≤
              (1 / 2 : ℝ) * (N : ℝ) ^ ((n : ℝ) * (α - 2 * ε)) := by
          have hpos_lhs : 0 < (N : ℝ) ^ ((n : ℝ) * (R + (condEntropyYGivenXBase pX W + ε) +
              (condEntropyXGivenYBase pX W + ε))) := Real.rpow_pos_of_pos hN_pos _
          have hmul := mul_le_mul_of_nonneg_right hpow_ge4 hpos_lhs.le
          have hexp_add :
              (N : ℝ) ^ ((n : ℝ) * ((α - 2 * ε) - (R + (condEntropyYGivenXBase pX W + ε) +
                (condEntropyXGivenYBase pX W + ε)))) *
                  (N : ℝ) ^ ((n : ℝ) * (R + (condEntropyYGivenXBase pX W + ε) +
                    (condEntropyXGivenYBase pX W + ε))) =
                (N : ℝ) ^ ((n : ℝ) * (α - 2 * ε)) := by
            rw [← Real.rpow_add hN_pos]
            congr 1
            ring
          have hlhs_eq :
              (2 * (N : ℝ) ^ ((n : ℝ) * R)) *
                  ((N : ℝ) ^ ((n : ℝ) * (condEntropyYGivenXBase pX W + ε)) *
                    (N : ℝ) ^ ((n : ℝ) * (condEntropyXGivenYBase pX W + ε))) =
                2 * (N : ℝ) ^ ((n : ℝ) * (R + (condEntropyYGivenXBase pX W + ε) +
                  (condEntropyXGivenYBase pX W + ε))) := by
            rw [mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 2
            ring
          rw [hexp_add] at hmul
          rw [hlhs_eq]
          linarith
        have hstep3 :
            (1 / 2 : ℝ) * (N : ℝ) ^ ((n : ℝ) * (α - 2 * ε)) ≤ (Fintype.card ↥D_n : ℝ) := by
          simpa [Fintype.card_coe] using hDn_real_lb
        exact hstep1.trans_le (hstep2.trans hstep3)
      have hM_div : (M : ℝ) < (Fintype.card ↥D_n : ℝ) /
          ((maxProbableCard D : ℝ) * (maxConflictCard D : ℝ)) :=
        (lt_div_iff₀ hd_pos).mpr hM_mul_lt
      obtain ⟨C₀, hC₀_ne, g₀, hC₀_card, hC₀_err⟩ :=
        conflict_set_decoding_le P θ hθ D hD_prob hM1 hM_div
      let C_n : Finset (Fin n → X) := C₀.map (Function.Embedding.subtype _)
      have hC_sub : C_n ⊆ D_n := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨z, _, rfl⟩
        exact z.2
      have hC_card : C_n.card = M := by
        rw [Finset.card_map, hC₀_card]
      have hC_ne : C_n.Nonempty := hC₀_ne.map
      let g_n : (Fin n → Y) → C_n := fun y ↦
        ⟨(g₀ y : ↥D_n).1, Finset.mem_map.mpr ⟨(g₀ y).1, (g₀ y).2, rfl⟩⟩
      refine ⟨C_n, hC_ne, g_n, hC_sub, hC_card, ?_⟩
      rw [generalChannelError_lt_iff]
      intro x hxC
      rcases Finset.mem_map.mp hxC with ⟨z, hzC₀, hzx⟩
      have hx_eq : x = z.1 := hzx.symm
      rw [hx_eq]
      have hcw_eq :
          (∑ y : Fin n → Y,
            if (g_n y : Fin n → X) ≠ z.1 then (dmcExtend n W z.1 y).toReal else 0) =
            P.real {ω | (g₀ (θ z ω) : ↥D_n) ≠ z} := by
        let T : Finset (Fin n → Y) := Finset.univ.filter fun y ↦ (g₀ y : ↥D_n) ≠ z
        have hset_eq :
            {ω : Ω | (g₀ (θ z ω) : ↥D_n) ≠ z} = {ω : Ω | ω z ∈ (T : Set (Fin n → Y))} := by
          ext ω
          simp [T, θ]
        have heq_sum :
            (∑ y : Fin n → Y,
              if (g_n y : Fin n → X) ≠ z.1 then (dmcExtend n W z.1 y).toReal else 0) =
              ∑ y ∈ T, (μ z y).toReal := by
          have hfilter :
              (∑ y : Fin n → Y,
                if (g_n y : Fin n → X) ≠ z.1 then (dmcExtend n W z.1 y).toReal else 0) =
                ∑ y ∈ T, (dmcExtend n W z.1 y).toReal := by
            rw [← Finset.sum_filter]
            congr 1
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, g_n, ne_eq,
              Subtype.coe_inj]
          exact hfilter
        rw [hset_eq, measureReal_pi_eval_mem μ z T, heq_sum]
      have herr_le : P.real {ω | (g₀ (θ z ω) : ↥D_n) ≠ z} ≤ δ :=
        (le_conflictChannelError P θ hC₀_ne g₀ hzC₀).trans hC₀_err
      rw [hcw_eq]
      have hδε : δ < ε := by dsimp [δ]; linarith
      exact herr_le.trans_lt hδε

/-- **Unrestricted achievability corollary**: every base-`|X|` rate
`0 < R < H(X) - H(Y | X) - H(X | Y)` converts to an unrestricted maximum-error achievable bit rate
`R * log₂ |X|` (`InformationTheory.IsAchievableMaxRate`) by setting `α = H(X)` and `D_n = B_n`. -/
theorem general_channel_unrestricted_achievable {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) {R : ℝ} (hR0 : 0 < R)
    (hR_lt : R < pmfEntropyBase (Fintype.card X) pX -
      condEntropyYGivenXBase pX W - condEntropyXGivenYBase pX W) :
    IsAchievableMaxRate W (R * Real.logb 2 (Fintype.card X)) := by
  classical
  let N := Fintype.card X
  have hHYX : 0 ≤ condEntropyYGivenXBase pX W := condEntropyYGivenXBase_nonneg pX W
  have hHXY : 0 ≤ condEntropyXGivenYBase pX W := condEntropyXGivenYBase_nonneg pX W
  have hH_pos : 0 < pmfEntropyBase N pX := by linarith
  have hX : 2 ≤ N := card_ge_two_of_zero_lt_pmfEntropyBase hH_pos
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogb_pos : 0 < Real.logb 2 (N : ℝ) := Real.logb_pos (by norm_num) hN_gt1
  have hRbit_nn : 0 ≤ R * Real.logb 2 (N : ℝ) := mul_nonneg hR0.le hlogb_pos.le
  let M : ℕ → ℕ := fun n ↦ Nat.ceil ((N : ℝ) ^ ((n : ℝ) * R))
  have hM_pos : ∀ n : ℕ, 1 ≤ M n := fun n ↦
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _)
  let gap : ℝ :=
    pmfEntropyBase N pX - condEntropyYGivenXBase pX W - condEntropyXGivenYBase pX W - R
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  have h_ev : ∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ C : ChannelBlockCode X Y n (M n), maxBlockError W C < 1 / ((k : ℝ) + 1) := by
    intro k
    let ε_k : ℝ := min (gap / 8) (1 / ((k : ℝ) + 1))
    have hεk_pos : 0 < ε_k := lt_min (by positivity) (by positivity)
    have hεk_le : ε_k ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
    have hR_k : R < pmfEntropyBase N pX - condEntropyYGivenXBase pX W -
        condEntropyXGivenYBase pX W - 7 * ε_k := by
      have h7 : 7 * ε_k ≤ 7 * (gap / 8) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      dsimp [gap] at h7 ⊢
      linarith
    have hthm := general_channel_positive_rate_achievable pX W hH_pos le_rfl hεk_pos
    rw [eventually_atTop] at hthm
    obtain ⟨n₀, hn₀⟩ := hthm
    refine ⟨n₀, fun n hn ↦ ?_⟩
    obtain ⟨B_n, hB_card, hB_prop⟩ := hn₀ n hn
    have hfloor_le :
        Nat.floor ((N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - 2 * ε_k))) ≤ B_n.card := by
      have h1 : (Nat.floor ((N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - 2 * ε_k))) : ℝ) ≤
          (N : ℝ) ^ ((n : ℝ) * (pmfEntropyBase N pX - 2 * ε_k)) :=
        Nat.floor_le (Real.rpow_pos_of_pos hN_pos _).le
      exact_mod_cast h1.trans hB_card
    obtain ⟨C_n, hC_ne, g_n, _, hC_card, hC_err⟩ :=
      hB_prop B_n Finset.Subset.rfl hfloor_le R hR0 hR_k
    let e : C_n ≃ Fin (M n) := (Fintype.equivFin C_n).trans
      (Equiv.cast (congrArg Fin ((Fintype.card_coe C_n).trans hC_card)))
    refine ⟨⟨fun m ↦ (e.symm m : Fin n → X), fun y ↦ e (g_n y)⟩, ?_⟩
    rw [← generalChannelError_eq_maxBlockError W n C_n hC_ne g_n e]
    exact hC_err.trans_le hεk_le
  let P : ℕ → ℕ → Prop := fun n k ↦
    ∃ C : ChannelBlockCode X Y n (M n), maxBlockError W C < 1 / ((k : ℝ) + 1)
  have h_def_x : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  let x₀ : X := Classical.arbitrary X
  let defaultCode : ∀ n, ChannelBlockCode X Y n (M n) := fun n ↦
    ⟨fun _ _ ↦ x₀, fun _ ↦ ⟨0, hM_pos n⟩⟩
  let C : ∀ n, ChannelBlockCode X Y n (M n) := fun n ↦
    let K : Finset ℕ := (Finset.range (n + 1)).filter (P n)
    if hK : K.Nonempty then
      Classical.choose ((Finset.mem_filter.mp (K.max'_mem hK)).2)
    else
      defaultCode n
  refine isAchievableMaxRate_iff.mpr ⟨hRbit_nn, M, C, fun n hn1 ↦ ⟨hM_pos n, ?_⟩, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow_le : (N : ℝ) ^ ((n : ℝ) * R) ≤ (M n : ℝ) := Nat.le_ceil _
    have hlog_le : Real.log ((N : ℝ) ^ ((n : ℝ) * R)) ≤ Real.log (M n : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hpow_le
    rw [Real.log_rpow hN_pos] at hlog_le
    have hlogb_le : (n : ℝ) * R * Real.logb 2 (N : ℝ) ≤ Real.logb 2 (M n : ℝ) := by
      rw [Real.logb, Real.logb, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog_le hlog2_pos.le
    rw [le_div_iff₀ hn_pos]
    linarith
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
    obtain ⟨n₀, hn₀⟩ := h_ev k
    refine ⟨max k n₀, fun n hn ↦ ?_⟩
    have hnk : k ≤ n := le_trans (le_max_left _ _) hn
    have hnn₀ : n₀ ≤ n := le_trans (le_max_right _ _) hn
    let K : Finset ℕ := (Finset.range (n + 1)).filter (P n)
    have hk_mem : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn₀ n hnn₀⟩
    have hK_ne : K.Nonempty := ⟨k, hk_mem⟩
    let k_max : ℕ := K.max' hK_ne
    have hk_le : k ≤ k_max := Finset.le_max' K k hk_mem
    have hC_def : C n = Classical.choose ((Finset.mem_filter.mp (K.max'_mem hK_ne)).2) := by
      dsimp only [C]
      split_ifs with hK
      · rfl
      · exact absurd hK_ne hK
    have hspec : maxBlockError W (C n) < 1 / ((k_max : ℝ) + 1) := by
      rw [hC_def]
      exact Classical.choose_spec ((Finset.mem_filter.mp (K.max'_mem hK_ne)).2)
    have hdiv_le : 1 / ((k_max : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hk_cast : (k : ℝ) ≤ (k_max : ℝ) := by exact_mod_cast hk_le
      linarith
    have herr_nn : 0 ≤ maxBlockError W (C n) := maxBlockError_nonneg W (C n) (hM_pos n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn]
    exact hspec.trans_le hdiv_le |>.trans hk

/-- **Predetermined-dictionary `F`-achievability corollary** (Section 3, following Theorem 2):
for any `0 < α ≤ H(X)` and any rate `0 < R < α - H(Y | X) - H(X | Y)`, for every target error
`η > 0` there exists `ε > 0` such that for all sufficiently large `n`, any dictionary `D_n ⊆ B_n`
of size at least `⌊|X|^{n(α - 2ε)}⌋` contains a code `C_n ⊆ D_n` of size `⌈|X|^{nR}⌉` with
maximum decoding error probability strictly less than `η`. -/
theorem general_channel_dictionary_rate_achievable {X Y : Type*} [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) {α : ℝ} (hα0 : 0 < α)
    (hαH : α ≤ pmfEntropyBase (Fintype.card X) pX)
    {R : ℝ} (hR0 : 0 < R)
    (hR_lt : R < α - condEntropyYGivenXBase pX W - condEntropyXGivenYBase pX W)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ᶠ (n : ℕ) in atTop,
      ∃ B_n : Finset (Fin n → X),
        (Fintype.card X : ℝ) ^ ((n : ℝ) * (pmfEntropyBase (Fintype.card X) pX - 2 * ε)) ≤
            (B_n.card : ℝ) ∧
          ∀ D_n ⊆ B_n,
            Nat.floor ((Fintype.card X : ℝ) ^ ((n : ℝ) * (α - 2 * ε))) ≤ D_n.card →
            ∃ (C_n : Finset (Fin n → X)) (hC : C_n.Nonempty) (g_n : (Fin n → Y) → C_n),
              C_n ⊆ D_n ∧
                C_n.card = Nat.ceil ((Fintype.card X : ℝ) ^ ((n : ℝ) * R)) ∧
                generalChannelError W n C_n hC g_n < η := by
  let gap : ℝ := α - condEntropyYGivenXBase pX W - condEntropyXGivenYBase pX W - R
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let ε : ℝ := min (η / 2) (gap / 8)
  have hε : 0 < ε := lt_min (half_pos hη) (by positivity)
  have hε_lt_η : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hR_ε : R < α - condEntropyYGivenXBase pX W - condEntropyXGivenYBase pX W - 7 * ε := by
    have h7 : 7 * ε ≤ 7 * (gap / 8) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    dsimp [gap] at h7 ⊢
    linarith
  refine ⟨ε, hε, ?_⟩
  filter_upwards [general_channel_positive_rate_achievable pX W hα0 hαH hε] with n ⟨B_n, hB_card,
    hB⟩
  refine ⟨B_n, hB_card, fun D_n hDn_sub hDn_card ↦ ?_⟩
  obtain ⟨C_n, hC, g_n, hC_sub, hC_card, hC_err⟩ := hB D_n hDn_sub hDn_card R hR0 hR_ε
  exact ⟨C_n, hC, g_n, hC_sub, hC_card, hC_err.trans hε_lt_η⟩

/-- Concrete non-vacuity witness for `general_channel_positive_rate_achievable` on a nontrivial
`4`-ary channel (`X = Y = Fin 4`, uniform input `H(X) = 1`, `α = 3 / 4 < H(X)`, and a noisy
channel with positive achievable rate). -/
theorem exists_nontrivial_general_channel_witness :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (pX : PMF X) (W : DiscreteChannel X Y) (α ε R : ℝ),
      2 ≤ Fintype.card X ∧
      0 < α ∧
      α < pmfEntropyBase (Fintype.card X) pX ∧
      0 < ε ∧
      0 < R ∧
      R < α - condEntropyYGivenXBase pX W - condEntropyXGivenYBase pX W - 7 * ε ∧
      ∀ᶠ (n : ℕ) in atTop,
        ∃ B_n : Finset (Fin n → X),
          (Fintype.card X : ℝ) ^ ((n : ℝ) * (pmfEntropyBase (Fintype.card X) pX - 2 * ε)) ≤
              (B_n.card : ℝ) ∧
            ∀ D_n ⊆ B_n,
              Nat.floor ((Fintype.card X : ℝ) ^ ((n : ℝ) * (α - 2 * ε))) ≤ D_n.card →
              ∃ (C_n : Finset (Fin n → X)) (hC : C_n.Nonempty) (g_n : (Fin n → Y) → C_n),
                C_n ⊆ D_n ∧
                  C_n.card = Nat.ceil ((Fintype.card X : ℝ) ^ ((n : ℝ) * R)) ∧
                  generalChannelError W n C_n hC g_n < ε := by
  let pX : PMF (Fin 4) := PMF.uniformFintype (Fin 4)
  let W : DiscreteChannel (Fin 4) (Fin 4) := fun x ↦ PMF.pure x
  have hHX : pmfEntropyBase (Fintype.card (Fin 4)) pX = 1 := by
    rw [Fintype.card_fin, pmfEntropyBase_def]
    have hlog4 : Real.log (4 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hsum : (∑ x : Fin 4, Real.negMulLog (pX x).toReal) = Real.log 4 := by
      have hp : ∀ x : Fin 4, (pX x).toReal = 1 / 4 := fun x ↦ by
        simp [pX, PMF.uniformFintype_apply, Fintype.card_fin]
      simp_rw [hp, Real.negMulLog_def]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hinv : -Real.log (1 / 4 : ℝ) = Real.log 4 := by
        rw [← Real.log_inv]; norm_num
      calc (4 : ℝ) * (-(1 / 4 : ℝ) * Real.log (1 / 4))
          = -Real.log (1 / 4 : ℝ) := by ring
        _ = Real.log 4 := hinv
    rw [hsum, Nat.cast_ofNat, div_self hlog4]
  have hHYX : condEntropyYGivenXBase pX W = 0 := by
    rw [condEntropyYGivenXBase_eq_sum]
    have hzero : ∀ x : Fin 4, (pX x).toReal * pmfShannonEntropyReal (W x) = 0 := fun x ↦ by
      simp [W, pmfShannonEntropyReal_pure]
    simp [hzero]
  have hHXY : condEntropyXGivenYBase pX W = 0 := by
    have hY_eq : channelOutputPMF pX W = pX := by
      ext y
      simp [channelOutputPMF_def, W, PMF.bind_pure]
    have hJ_eq : channelJointPMF pX W = pX.map fun x ↦ (x, x) := by
      ext ⟨x, y⟩
      simp only [channelJointPMF_def, W, PMF.map_apply, PMF.bind_apply, PMF.pure_apply,
        Prod.mk.injEq]
      refine tsum_congr fun a ↦ ?_
      rw [tsum_eq_single a (fun b hb ↦ by simp [hb])]
      by_cases hxa : x = a <;> by_cases hya : y = a <;> simp [hxa, hya]
    rw [condEntropyXGivenYBase_def, hY_eq, hJ_eq, pmfEntropyBase_def, pmfEntropyBase_def,
      ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), sub_self]
  let α : ℝ := 3 / 4
  let ε : ℝ := 1 / 32
  let R : ℝ := 1 / 4
  have hα0 : 0 < α := by dsimp [α]; norm_num
  have hαH : α < pmfEntropyBase (Fintype.card (Fin 4)) pX := by rw [hHX]; dsimp [α]; norm_num
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hR0 : 0 < R := by dsimp [R]; norm_num
  have hR_lt : R < α - condEntropyYGivenXBase pX W - condEntropyXGivenYBase pX W - 7 * ε := by
    rw [hHYX, hHXY]; dsimp [α, ε, R]; norm_num
  refine ⟨Fin 4, Fin 4, inferInstance, inferInstance, pX, W, α, ε, R,
    by simp, hα0, hαH, hε, hR0, hR_lt, ?_⟩
  filter_upwards [general_channel_positive_rate_achievable pX W hα0 hαH.le hε] with n ⟨B_n, hB_c,
    hB⟩
  exact ⟨B_n, hB_c, fun D_n hDn_sub hDn_card ↦ hB D_n hDn_sub hDn_card R hR0 hR_lt⟩

end MainTheorem

end

end Papers.arxiv_2012_10897
