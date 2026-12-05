module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themis Matsoukas, "The Smoluchowski
   Ensemble: Statistical Mechanics of Aggregation", arXiv:2009.07017 (v1),
   https://arxiv.org/abs/2009.07017, DOI: https://doi.org/10.3390/e22101181. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_07017.SumProdKernels

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gibbs-Kernel Uniqueness and $M$/$N$-Ratio Scaling Limits

This module formalizes the affine-linear-combination Gibbs kernels, the uniqueness/characterization
of the strict Gibbs condition (Eq. (72)), and the exact discrete $M$-ratios and
scaling limits ($\beta$ and $q$) for the sum and product kernels in Themis Matsoukas,
*The Smoluchowski Ensemble: Statistical Mechanics of Aggregation* (`arXiv:2009.07017v1`, *Entropy*
2020, 22(10), 1181) under standard Lean axioms.

## Main declarations

- Gibbs condition and linear combinations: `meanKernel_linearComb_eq`,
  `meanEnsembleKernel_linearComb_eq`, `linearComb_satisfies_gibbsCondition`,
  `partitionFn_linearComb_eq`, `partitionFn_linearComb_eq_gibbsPartitionFn`,
  `ensembleProb_linearComb_eq_gibbsEnsembleProb`, `meanClusterCount_sub_parent_linearComb`,
  `eq_meanEnsembleKernel_iff_meanKernel_const`, `meanKernel_const_iff_exists_linearComb`,
  `gibbsCondition_iff_exists_linearComb`.
- Exact $M$-ratios and thermodynamic scaling limits: `sumPartitionFn_ratio_M`,
  `prodPartitionFn_ratio_M`, `tendsto_log_sumPartitionFn_ratio_M`, `tendsto_sumPartitionFn_ratio_M`,
  `tendsto_sumPartitionFn_ratio_N`, `tendsto_log_prodPartitionFn_ratio_M`,
  `tendsto_prodPartitionFn_ratio_M`, `tendsto_prodPartitionFn_ratio_N`.

## Source correspondence

All references are to `arXiv:2009.07017v1` (`arxiv.tex`):
- Chapter 5, §5 (Eqs. (56)–(57), lines 920–938) & §5.3 (Eq. (72), lines 1146–1156):
  `meanKernel_linearComb_eq`, `linearComb_satisfies_gibbsCondition`, `partitionFn_linearComb_eq`,
  `meanKernel_const_iff_exists_linearComb`, `gibbsCondition_iff_exists_linearComb`.
- Chapter 5, §5.2–§5.3 & Table 3 (Eqs. (68)–(69), (79)–(80), lines 1052–1059, 1121–1126,
  1248–1251): `sumPartitionFn_ratio_M`, `prodPartitionFn_ratio_M`, and scaling limits for $\beta$
  and $q$.

## Formalization notes

- Formalization Note 10 in `README.md` (`## Formalization Notes`): omitted $\log$ in Eq. (68)
  (lines 1052–1055) and Eq. (79) (line 1249), and $\theta - 2\log\theta$ vs $2\theta - \log\theta$
  at line 1249 (counterexample in `ContinuousLimit.lean`, repaired $M$-ratio scaling limits proved
  here).
-/

public section

namespace Papers.arxiv_2009_07017

noncomputable section

open Finset
open scoped Nat Topology

private lemma fac_ne_zero (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma nat_ne_zero {n : ℕ} (hn : 0 < n) : (n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)

/-! ### Section 1: Linear Combinations and Uniqueness of the Gibbs Condition -/

private lemma parentRate_eq_of_rate_eq {K₁ K₂ : AggKernel}
    (hK : ∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j → K₁.rate i j = K₂.rate i j)
    {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (n : FeasibleDist M N) :
    parentRate K₁ n.1 = parentRate K₂ n.1 := by
  have hsupp := n.support_subset_Icc_one_M hN hNM
  rw [parentRate_eq_half_ordered_sum K₁ hsupp, parentRate_eq_half_ordered_sum K₂ hsupp]
  congr 1
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [hK (mem_Icc.mp ha).1 (mem_Icc.mp hb).1]

/-- Exact Gibbs condition for affine linear combinations of the constant and sum kernels:
for every $\mathbf{n} \in \mathcal{E}_{M,N}$ ($2 \le N \le M$),
$K(\mathbf{n}) = (1 - t) + t \frac{M}{N}$. -/
theorem meanKernel_linearComb_eq {t : ℝ} (ht : 0 ≤ t) {M N : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (n : FeasibleDist M N) :
    meanKernel (AggKernel.linearComb t ht) N n.1 = (1 - t) + t * ((M : ℝ) / (N : ℝ)) := by
  have hsupp := n.support_subset_Icc_one_M (by omega) hNM
  have hN0 : (N : ℝ) ≠ 0 := nat_ne_zero (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN; linarith
  have hR_sum : parentRate AggKernel.sum n.1 =
      ((N : ℝ) * ((N : ℝ) - 1) / 2) * ((M : ℝ) / (N : ℝ)) := by
    have hK := meanKernel_sum_eq hN hNM n
    rw [meanKernel_def] at hK; rw [← hK]; field_simp [hN0, hN1]
  have hR_const : parentRate AggKernel.const n.1 = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    parentRate_const n (by omega) hNM
  have hR_lin : parentRate (AggKernel.linearComb t ht) n.1 =
      (1 - t) * parentRate AggKernel.const n.1 + t * parentRate AggKernel.sum n.1 := by
    rw [parentRate_eq_half_ordered_sum (AggKernel.linearComb t ht) hsupp,
      parentRate_eq_half_ordered_sum AggKernel.const hsupp,
      parentRate_eq_half_ordered_sum AggKernel.sum hsupp]
    have hinner : ∀ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M,
        (AggKernel.linearComb t ht).rate a b * (n.1 a : ℝ) *
          ((n.1 b : ℝ) - if a = b then 1 else 0) =
        (1 - t) * ∑ b ∈ Icc 1 M, AggKernel.const.rate a b * (n.1 a : ℝ) *
          ((n.1 b : ℝ) - if a = b then 1 else 0) +
        t * ∑ b ∈ Icc 1 M, AggKernel.sum.rate a b * (n.1 a : ℝ) *
          ((n.1 b : ℝ) - if a = b then 1 else 0) := fun a _ ↦ by
      simp_rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [AggKernel.linearComb_rate, AggKernel.const_rate, AggKernel.sum_rate]; ring
    rw [sum_congr rfl hinner, sum_add_distrib, ← mul_sum, ← mul_sum]; ring
  rw [meanKernel_def, hR_lin, hR_const, hR_sum]; field_simp [hN0, hN1]

/-- Ensemble mean kernel $\langle K \rangle_{M,N} = (1 - t) + t \frac{M}{N}$ for
`AggKernel.linearComb t ht`. -/
theorem meanEnsembleKernel_linearComb_eq {t : ℝ} (ht : 0 ≤ t) {M N : ℕ} (hN : 2 ≤ N)
    (hNM : N ≤ M) :
    meanEnsembleKernel (AggKernel.linearComb t ht) M N = (1 - t) + t * ((M : ℝ) / (N : ℝ)) := by
  rw [meanEnsembleKernel_def,
    sum_congr rfl fun n _ ↦ by rw [meanKernel_linearComb_eq ht hN hNM n],
    ← sum_mul, sum_ensembleProb_eq_one (AggKernel.linearComb t ht) (by omega) hNM, one_mul]

/-- Every normalized linear combination `AggKernel.linearComb t ht` satisfies the strict Gibbs
condition $\langle K \rangle_{M,N} = K(\mathbf{n})$ across all feasible distributions
($2 \le N \le M$). -/
theorem linearComb_satisfies_gibbsCondition {t : ℝ} (ht : 0 ≤ t) {M N : ℕ} (hN : 2 ≤ N)
    (hNM : N ≤ M) (n : FeasibleDist M N) :
    meanKernel (AggKernel.linearComb t ht) N n.1 =
      meanEnsembleKernel (AggKernel.linearComb t ht) M N := by
  rw [meanKernel_linearComb_eq ht hN hNM n, meanEnsembleKernel_linearComb_eq ht hN hNM]

/-- Closed-form product partition function for any normalized linear combination of the constant
and sum kernels:
$\Omega_{M,N} = \binom{M-1}{N-1} \prod_{\gamma=0}^{M-N-1}
\left((1 - t) + t \frac{M}{M - \gamma}\right)$. -/
theorem partitionFn_linearComb_eq {t : ℝ} (ht : 0 ≤ t) {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    partitionFn (AggKernel.linearComb t ht) M N = (unbiasedPartitionFn M N : ℝ) *
      ∏ γ ∈ range (M - N), ((1 - t) + t * ((M : ℝ) / ((M - γ : ℕ) : ℝ))) := by
  rw [partitionFn_eq_unbiased_mul_prod_meanKernel (AggKernel.linearComb t ht) hN hNM]
  congr 1
  refine prod_congr rfl fun γ hγ ↦ ?_
  have hγ_lt : γ < M - N := mem_range.mp hγ
  exact meanEnsembleKernel_linearComb_eq ht (by omega) (by omega)

/-- Product-form Gibbs partition function identity for `AggKernel.linearComb t ht` via the
canonical cluster-weight recursion `gibbsClusterWeightRec`. -/
theorem partitionFn_linearComb_eq_gibbsPartitionFn {t : ℝ} (ht : 0 ≤ t) {M N : ℕ}
    (hN : 1 ≤ N) (hNM : N ≤ M) :
    partitionFn (AggKernel.linearComb t ht) M N =
      gibbsPartitionFn (gibbsClusterWeightRec (AggKernel.linearComb t ht)) M N :=
  partitionFn_eq_gibbsPartitionFn_of_isGibbsClusterWeight
    (isGibbsClusterWeight_gibbsClusterWeightRec (AggKernel.linearComb t ht)) hN hNM

/-- Product-form Gibbs ensemble probability identity for `AggKernel.linearComb t ht`. -/
theorem ensembleProb_linearComb_eq_gibbsEnsembleProb {t : ℝ} (ht : 0 ≤ t) {M N : ℕ}
    (hN : 1 ≤ N) (hNM : N ≤ M) (n : FeasibleDist M N) :
    ensembleProb (AggKernel.linearComb t ht) M N n =
      gibbsEnsembleProb (gibbsClusterWeightRec (AggKernel.linearComb t ht)) M N n :=
  ensembleProb_eq_gibbsEnsembleProb_of_isGibbsClusterWeight
    (isGibbsClusterWeight_gibbsClusterWeightRec (AggKernel.linearComb t ht)) hN hNM n

/-- Unconditional discrete Smoluchowski evolution for any normalized linear combination
`AggKernel.linearComb t ht`. -/
theorem meanClusterCount_sub_parent_linearComb {t : ℝ} (ht : 0 ≤ t) {M N : ℕ} (hN : 1 ≤ N)
    (hNM : N + 1 ≤ M) (k : ℕ) :
    meanClusterCount (AggKernel.linearComb t ht) M N k -
        meanClusterCount (AggKernel.linearComb t ht) M (N + 1) k =
      (2 / ((N : ℝ) * (N + 1) * meanEnsembleKernel (AggKernel.linearComb t ht) M (N + 1))) *
        ∑ n' ∈ ensembleFinset M (N + 1),
          ensembleProb (AggKernel.linearComb t ht) M (N + 1) n' *
            discreteSmoluchowskiStep (AggKernel.linearComb t ht) M n'.1 k := by
  have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := nat_ne_zero (by omega)
  have hN_sub_ne : ((N + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
    push_cast; rw [add_sub_cancel_right]; exact nat_ne_zero (by omega : 0 < N)
  have hunif : ∀ n' ∈ ensembleFinset M (N + 1),
      parentRate (AggKernel.linearComb t ht) n'.1 =
        meanParentRate (AggKernel.linearComb t ht) M (N + 1) := by
    intro n' _
    have hK := linearComb_satisfies_gibbsCondition ht (M := M) (N := N + 1) (by omega) hNM n'
    rw [meanKernel_def] at hK
    have hR : parentRate (AggKernel.linearComb t ht) n'.1 =
        (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) / 2) *
          meanEnsembleKernel (AggKernel.linearComb t ht) M (N + 1) := by
      rw [← hK]; field_simp [hN1_ne, hN_sub_ne]
    rw [hR, meanParentRate_eq_mul_meanEnsembleKernel (AggKernel.linearComb t ht) M (N + 1)
      (by omega)]
  simpa only [discreteSmoluchowskiStep_def] using
    meanClusterCount_sub_parent (AggKernel.linearComb t ht) hN hNM k hunif

/-- Equivalence between agreeing with the ensemble mean kernel on all $\mathbf{n} \in
\mathcal{E}_{M,N}$ and constancy of $K(\mathbf{n})$ across $\mathcal{E}_{M,N}$. -/
theorem eq_meanEnsembleKernel_iff_meanKernel_const (K : AggKernel) {M N : ℕ} (hN : 1 ≤ N)
    (hNM : N ≤ M) :
    (∀ n : FeasibleDist M N, meanKernel K N n.1 = meanEnsembleKernel K M N) ↔
      ∀ n₁ n₂ : FeasibleDist M N, meanKernel K N n₁.1 = meanKernel K N n₂.1 := by
  refine ⟨fun h n₁ n₂ ↦ (h n₁).trans (h n₂).symm, fun h n ↦ ?_⟩
  rw [meanEnsembleKernel_def, sum_congr rfl fun n' _ ↦ by rw [h n' n], ← sum_mul,
    sum_ensembleProb_eq_one K hN hNM, one_mul]

private def twoClusterDist {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : FeasibleDist (i + j) 2 :=
  ⟨Finsupp.single i 1 + Finsupp.single j 1,
    by simp [show i ≠ 0 by omega, show j ≠ 0 by omega],
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
       simp [Finsupp.sum_single_index],
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
       simp [Finsupp.sum_single_index]⟩

private def threeClusterDist {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    FeasibleDist (a + b + c) 3 :=
  ⟨Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1,
    by simp [show a ≠ 0 by omega, show b ≠ 0 by omega, show c ≠ 0 by omega],
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
         Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
       simp [Finsupp.sum_single_index],
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ Nat.mul_add _ _ _),
         Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
       simp [Finsupp.sum_single_index]⟩

private lemma sum_Icc_single_mul {M i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M) (g : ℕ → ℝ) :
    ∑ x ∈ Icc 1 M, ((Finsupp.single i 1 x : ℕ) : ℝ) * g x = g i := by
  have hi : i ∈ Icc 1 M := mem_Icc.mpr ⟨hi1, hiM⟩
  rw [← add_sum_erase _ _ hi, Finsupp.single_eq_same, Nat.cast_one, one_mul]
  refine add_eq_left.mpr (sum_eq_zero fun x hx ↦ ?_)
  rw [Finsupp.single_eq_of_ne (mem_erase.mp hx).1, Nat.cast_zero, zero_mul]

private lemma sum_Icc_twoCluster {M i j : ℕ} (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (hiM : i ≤ M)
    (hjM : j ≤ M) (g : ℕ → ℝ) :
    ∑ x ∈ Icc 1 M, (((twoClusterDist hi1 hj1).1 x : ℕ) : ℝ) * g x = g i + g j := by
  have hterm : ∀ x : ℕ, (((twoClusterDist hi1 hj1).1 x : ℕ) : ℝ) * g x =
      ((Finsupp.single i 1 x : ℕ) : ℝ) * g x + ((Finsupp.single j 1 x : ℕ) : ℝ) * g x := by
    intro x
    simp only [twoClusterDist, Finsupp.coe_add, Pi.add_apply, Nat.cast_add]; ring
  simp_rw [hterm, sum_add_distrib, sum_Icc_single_mul hi1 hiM, sum_Icc_single_mul hj1 hjM]

private lemma sum_Icc_threeCluster {M a b c : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (haM : a ≤ M) (hbM : b ≤ M) (hcM : c ≤ M) (g : ℕ → ℝ) :
    ∑ x ∈ Icc 1 M, (((threeClusterDist ha1 hb1 hc1).1 x : ℕ) : ℝ) * g x = g a + g b + g c := by
  have hterm : ∀ x : ℕ, (((threeClusterDist ha1 hb1 hc1).1 x : ℕ) : ℝ) * g x =
      ((Finsupp.single a 1 x : ℕ) : ℝ) * g x + ((Finsupp.single b 1 x : ℕ) : ℝ) * g x +
        ((Finsupp.single c 1 x : ℕ) : ℝ) * g x := by
    intro x
    simp only [threeClusterDist, Finsupp.coe_add, Pi.add_apply, Nat.cast_add]; ring
  simp_rw [hterm, sum_add_distrib, sum_Icc_single_mul ha1 haM, sum_Icc_single_mul hb1 hbM,
    sum_Icc_single_mul hc1 hcM]

private lemma meanKernel_twoClusterDist (K : AggKernel) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    meanKernel K 2 (twoClusterDist hi hj).1 = K.rate i j := by
  have hsupp := (twoClusterDist hi hj).support_subset_Icc_one_M (by decide) (by omega)
  have hR : parentRate K (twoClusterDist hi hj).1 = K.rate i j := by
    rw [parentRate_eq_half_ordered_sum K hsupp]
    have hinner : ∀ x ∈ Icc 1 (i + j),
        ∑ y ∈ Icc 1 (i + j), K.rate x y * ((twoClusterDist hi hj).1 x : ℝ) *
          (((twoClusterDist hi hj).1 y : ℝ) - if x = y then 1 else 0) =
        ((twoClusterDist hi hj).1 x : ℝ) * (K.rate x i + K.rate x j - K.rate x x) := by
      intro x hx
      have hsum_y : ∑ y ∈ Icc 1 (i + j), K.rate x y *
          (((twoClusterDist hi hj).1 y : ℝ) - if x = y then 1 else 0) =
          K.rate x i + K.rate x j - K.rate x x := by
        simp_rw [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq,
          ite_eq_left_iff.mpr fun h ↦ absurd hx h]
        have hy := sum_Icc_twoCluster (M := i + j) hi hj (by omega) (by omega)
          (fun y ↦ K.rate x y)
        simp_rw [mul_comm (K.rate x _)]
        rw [hy]
      rw [← hsum_y, mul_sum]
      refine sum_congr rfl fun y _ ↦ by ring
    rw [sum_congr rfl hinner,
      sum_Icc_twoCluster (M := i + j) hi hj (by omega) (by omega)
        (fun x ↦ K.rate x i + K.rate x j - K.rate x x),
      K.symm j i]
    ring
  rw [meanKernel_def, hR]; norm_num

private lemma meanKernel_threeClusterDist (K : AggKernel) {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    meanKernel K 3 (threeClusterDist ha hb hc).1 =
      (K.rate a b + K.rate a c + K.rate b c) / 3 := by
  have hsupp := (threeClusterDist ha hb hc).support_subset_Icc_one_M (by decide) (by omega)
  have hR : parentRate K (threeClusterDist ha hb hc).1 =
      K.rate a b + K.rate a c + K.rate b c := by
    rw [parentRate_eq_half_ordered_sum K hsupp]
    have hinner : ∀ x ∈ Icc 1 (a + b + c),
        ∑ y ∈ Icc 1 (a + b + c), K.rate x y * ((threeClusterDist ha hb hc).1 x : ℝ) *
          (((threeClusterDist ha hb hc).1 y : ℝ) - if x = y then 1 else 0) =
        ((threeClusterDist ha hb hc).1 x : ℝ) *
          (K.rate x a + K.rate x b + K.rate x c - K.rate x x) := by
      intro x hx
      have hsum_y : ∑ y ∈ Icc 1 (a + b + c), K.rate x y *
          (((threeClusterDist ha hb hc).1 y : ℝ) - if x = y then 1 else 0) =
          K.rate x a + K.rate x b + K.rate x c - K.rate x x := by
        simp_rw [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq,
          ite_eq_left_iff.mpr fun h ↦ absurd hx h]
        have hy := sum_Icc_threeCluster (M := a + b + c) ha hb hc
          (by omega) (by omega) (by omega) (fun y ↦ K.rate x y)
        simp_rw [mul_comm (K.rate x _)]
        rw [hy]
      rw [← hsum_y, mul_sum]
      refine sum_congr rfl fun y _ ↦ by ring
    rw [sum_congr rfl hinner,
      sum_Icc_threeCluster (M := a + b + c) ha hb hc (by omega) (by omega) (by omega)
        (fun x ↦ K.rate x a + K.rate x b + K.rate x c - K.rate x x),
      K.symm b a, K.symm c a, K.symm c b]
    ring
  rw [meanKernel_def, hR]; ring

private lemma feasibleDist_cast_coe {M M' N : ℕ} (h : M = M') (d : FeasibleDist M N) :
    (h ▸ d).1 = d.1 := by
  subst h; rfl

/-- Uniqueness / characterization of Gibbs kernels (`arxiv.tex:1156`, Eq. (72)): a normalized
kernel `K` has constant mean kernel $K(\mathbf{n}_1) = K(\mathbf{n}_2)$ across every feasible
ensemble $\mathcal{E}_{M,N}$ ($2 \le N \le M$) if and only if $K$ is a non-negative affine linear
combination $K_{i,j} = (1 - t) + t \frac{i+j}{2}$ ($t \ge 0$) of the constant and sum kernels. -/
theorem meanKernel_const_iff_exists_linearComb (K : AggKernel) :
    (∀ M N : ℕ, 2 ≤ N → N ≤ M → ∀ n₁ n₂ : FeasibleDist M N,
      meanKernel K N n₁.1 = meanKernel K N n₂.1) ↔
    ∃ (t : ℝ) (ht : 0 ≤ t), ∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j →
      K.rate i j = (AggKernel.linearComb t ht).rate i j := by
  constructor
  · intro hconst
    let f : ℕ → ℝ := fun m ↦ K.rate 1 (m - 1)
    have hsum_only : ∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j → K.rate i j = f (i + j) := by
      intro i j hi hj
      have hm : 1 + (i + j - 1) = i + j := by omega
      let d₂ : FeasibleDist (i + j) 2 :=
        hm ▸ twoClusterDist (i := 1) (j := i + j - 1) le_rfl (by omega)
      have h2 := hconst (i + j) 2 le_rfl (by omega) (twoClusterDist hi hj) d₂
      have hd₂ : d₂.1 = (twoClusterDist (i := 1) (j := i + j - 1) le_rfl (by omega)).1 :=
        feasibleDist_cast_coe hm _
      rw [meanKernel_twoClusterDist, hd₂, meanKernel_twoClusterDist] at h2
      simpa only [f, Nat.add_sub_cancel] using h2
    have hf2 : f 2 = 1 := by simp [f, K.norm_one_one]
    have hdiff : ∀ s : ℕ, 2 ≤ s → f (s + 2) - f (s + 1) = f 3 - f 2 := by
      intro s hs
      have hm1 : 1 + 1 + (s + 1) = s + 3 := by omega
      have hm2 : 1 + 2 + s = s + 3 := by omega
      let d₁ : FeasibleDist (s + 3) 3 :=
        hm1 ▸ threeClusterDist (a := 1) (b := 1) (c := s + 1) le_rfl le_rfl (by omega)
      let d₂ : FeasibleDist (s + 3) 3 :=
        hm2 ▸ threeClusterDist (a := 1) (b := 2) (c := s) le_rfl (by decide) (by omega)
      have h3 := hconst (s + 3) 3 (by decide) (by omega) d₁ d₂
      have hd₁ : d₁.1 =
          (threeClusterDist (a := 1) (b := 1) (c := s + 1) le_rfl le_rfl (by omega)).1 :=
        feasibleDist_cast_coe hm1 _
      have hd₂ : d₂.1 =
          (threeClusterDist (a := 1) (b := 2) (c := s) le_rfl (by decide) (by omega)).1 :=
        feasibleDist_cast_coe hm2 _
      rw [hd₁, hd₂, meanKernel_threeClusterDist, meanKernel_threeClusterDist] at h3
      have h11 : K.rate 1 1 = f 2 := hsum_only le_rfl le_rfl
      have h1s1 : K.rate 1 (s + 1) = f (s + 2) := by
        rw [hsum_only (i := 1) (j := s + 1) le_rfl (by omega), show 1 + (s + 1) = s + 2 by omega]
      have h12 : K.rate 1 2 = f 3 := hsum_only le_rfl (by decide)
      have h1s : K.rate 1 s = f (s + 1) := by
        simpa [add_comm] using hsum_only (i := 1) (j := s) le_rfl (by omega)
      have h2s : K.rate 2 s = f (s + 2) := by
        simpa [add_comm] using hsum_only (i := 2) (j := s) (by decide) (by omega)
      rw [h11, h1s1, h12, h1s, h2s] at h3
      linarith
    let t : ℝ := 2 * (f 3 - f 2)
    have hlin : ∀ k : ℕ, f (k + 2) = 1 + (k : ℝ) * (t / 2) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        rcases k with _ | _ | k
        · simp [hf2]
        · dsimp only [t]; linarith [hf2]
        · have hrec := hdiff (k + 2) (by omega)
          have hk1 := ih (k + 1) (by omega)
          push_cast at hk1 ⊢
          dsimp only [t] at hk1 ⊢
          linarith
    have ht : 0 ≤ t := by
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_gt (-2 / t)
      have hkt : (k : ℝ) * (t / 2) < -1 := by
        have hlt2 : t / 2 < 0 := by linarith
        calc (k : ℝ) * (t / 2) < (-2 / t) * (t / 2) := mul_lt_mul_of_neg_right hk hlt2
          _ = -1 := by field_simp [hlt.ne]
      have hrate_neg : K.rate 1 (k + 1) < 0 := by
        have h1 : K.rate 1 (k + 1) = f (k + 2) := by
          rw [hsum_only (i := 1) (j := k + 1) le_rfl (by omega), show 1 + (k + 1) = k + 2 by omega]
        rw [h1, hlin k]
        linarith
      exact absurd (K.pos le_rfl (by omega : 1 ≤ k + 1)) (not_lt_of_ge hrate_neg.le)
    refine ⟨t, ht, fun {i j} hi hj ↦ ?_⟩
    have hij : 2 ≤ i + j := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hij
    have hk_real : (k : ℝ) = (i : ℝ) + (j : ℝ) - 2 := by
      have hcast : (k : ℝ) + 2 = (i : ℝ) + (j : ℝ) := by exact_mod_cast hk.symm
      linarith
    rw [hsum_only hi hj, hk, hlin k, hk_real, AggKernel.linearComb_rate]; ring
  · rintro ⟨t, ht, hrate⟩ M N hN hNM n₁ n₂
    have hm₁ : meanKernel K N n₁.1 = meanKernel (AggKernel.linearComb t ht) N n₁.1 := by
      simp only [meanKernel_def, parentRate_eq_of_rate_eq hrate (by omega) hNM n₁]
    have hm₂ : meanKernel K N n₂.1 = meanKernel (AggKernel.linearComb t ht) N n₂.1 := by
      simp only [meanKernel_def, parentRate_eq_of_rate_eq hrate (by omega) hNM n₂]
    rw [hm₁, hm₂, meanKernel_linearComb_eq ht hN hNM n₁, meanKernel_linearComb_eq ht hN hNM n₂]

/-- Equivalent form of Gibbs-kernel uniqueness in terms of Eq. (72):
$\langle K \rangle_{M,N} = K(\mathbf{n})$ for all $2 \le N \le M$ and $\mathbf{n} \in
\mathcal{E}_{M,N}$ if and only if $K$ is a non-negative affine linear combination of the constant
and sum kernels. -/
theorem gibbsCondition_iff_exists_linearComb (K : AggKernel) :
    (∀ M N : ℕ, 2 ≤ N → N ≤ M → ∀ n : FeasibleDist M N,
      meanKernel K N n.1 = meanEnsembleKernel K M N) ↔
    ∃ (t : ℝ) (ht : 0 ≤ t), ∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j →
      K.rate i j = (AggKernel.linearComb t ht).rate i j := by
  have heq : (∀ M N : ℕ, 2 ≤ N → N ≤ M → ∀ n : FeasibleDist M N,
        meanKernel K N n.1 = meanEnsembleKernel K M N) ↔
      (∀ M N : ℕ, 2 ≤ N → N ≤ M → ∀ n₁ n₂ : FeasibleDist M N,
        meanKernel K N n₁.1 = meanKernel K N n₂.1) :=
    ⟨fun h M N hN hNM ↦
        (eq_meanEnsembleKernel_iff_meanKernel_const K (by omega) hNM).mp (h M N hN hNM),
     fun h M N hN hNM ↦
        (eq_meanEnsembleKernel_iff_meanKernel_const K (by omega) hNM).mpr (h M N hN hNM)⟩
  exact heq.trans (meanKernel_const_iff_exists_linearComb K)

/-! ### Section 2: Exact $M$-Ratios and Scaling Limits for the Sum and Product Kernels -/

private lemma partitionFn_M_ratio_core {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (p : ℕ) :
    ((N.factorial : ℝ) * (((M + 1 : ℕ) : ℝ) ^ (M + 1 - N) / ((M + 1).factorial : ℝ))) ^ p *
      (M.choose (N - 1) : ℝ) /
    (((N.factorial : ℝ) * ((M : ℝ) ^ (M - N) / (M.factorial : ℝ))) ^ p *
      ((M - 1).choose (N - 1) : ℝ)) =
    (1 + 1 / (M : ℝ)) ^ (p * (M - N)) * ((M : ℝ) / ((M : ℝ) - (N : ℝ) + 1)) := by
  have hM0 : (M : ℝ) ≠ 0 := nat_ne_zero (by omega)
  have hM1_ne : (M : ℝ) + 1 ≠ 0 := by positivity
  have hden_ne : (M : ℝ) - (N : ℝ) + 1 ≠ 0 := by
    have : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM; linarith
  have hch_ne : (((M - 1).choose (N - 1) : ℕ) : ℝ) ≠ 0 :=
    nat_ne_zero (Nat.choose_pos (by omega))
  have hfac_M : ((M + 1).factorial : ℝ) = ((M : ℝ) + 1) * (M.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ M
  have hM1pow : ((M + 1 : ℕ) : ℝ) ^ (M + 1 - N) =
      ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (M - N) := by
    rw [show M + 1 - N = (M - N) + 1 by omega, pow_succ', Nat.cast_add, Nat.cast_one]
  have hch_eq : (M.choose (N - 1) : ℝ) * ((M : ℝ) - (N : ℝ) + 1) =
      (M : ℝ) * ((M - 1).choose (N - 1) : ℝ) := by
    have h1 := Nat.choose_succ_right_eq M (N - 1)
    have h2 := Nat.add_one_mul_choose_eq (M - 1) (N - 1)
    rw [show N - 1 + 1 = N by omega, show M - (N - 1) = M - N + 1 by omega] at h1
    rw [show M - 1 + 1 = M by omega, show N - 1 + 1 = N by omega] at h2
    have hnat : M.choose (N - 1) * (M - N + 1) = M * (M - 1).choose (N - 1) := by linarith
    have hcast : (M.choose (N - 1) : ℝ) * ((M - N + 1 : ℕ) : ℝ) =
        (M : ℝ) * ((M - 1).choose (N - 1) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_add, Nat.cast_sub hNM, Nat.cast_one] at hcast
  have hM_choose : (M.choose (N - 1) : ℝ) =
      (M : ℝ) * ((M - 1).choose (N - 1) : ℝ) / ((M : ℝ) - (N : ℝ) + 1) :=
    (eq_div_iff hden_ne).mpr hch_eq
  have he1 : ((M : ℝ) ^ (M - N)) ^ p = (M : ℝ) ^ (p * (M - N)) := by
    rw [← pow_mul, Nat.mul_comm]
  have he2 : (((M : ℝ) + 1) ^ (M - N)) ^ p = ((M : ℝ) + 1) ^ (p * (M - N)) := by
    rw [← pow_mul, Nat.mul_comm]
  have h1m : 1 + 1 / (M : ℝ) = ((M : ℝ) + 1) / (M : ℝ) := by field_simp [hM0]
  rw [h1m, hM_choose, hfac_M, hM1pow]
  simp only [mul_pow, div_pow]
  rw [pow_mul', pow_mul', he1, he2]
  field_simp [fac_ne_zero N, fac_ne_zero M, hM0, hM1_ne, hden_ne, hch_ne]

/-- Discrete partition ratio in $M$ for the sum kernel:
$\Omega_{M+1,N} / \Omega_{M,N} = (1 + 1/M)^{M - N} \cdot \frac{M}{M - N + 1}$ (`arxiv.tex:1053`).
-/
theorem sumPartitionFn_ratio_M {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    sumPartitionFn (M + 1) N / sumPartitionFn M N =
      (1 + 1 / (M : ℝ)) ^ (M - N) * ((M : ℝ) / ((M : ℝ) - (N : ℝ) + 1)) := by
  simpa only [sumPartitionFn_def, Nat.add_sub_cancel, pow_one, one_mul] using
    partitionFn_M_ratio_core hN hNM 1

/-- Discrete partition ratio in $M$ for the product kernel:
$\Omega_{M+1,N} / \Omega_{M,N} = (1 + 1/M)^{2(M - N)} \cdot \frac{M}{M - N + 1}$
(`arxiv.tex:1249`). -/
theorem prodPartitionFn_ratio_M {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    prodPartitionFn (M + 1) N / prodPartitionFn M N =
      (1 + 1 / (M : ℝ)) ^ (2 * (M - N)) * ((M : ℝ) / ((M : ℝ) - (N : ℝ) + 1)) := by
  simpa only [prodPartitionFn_def, Nat.add_sub_cancel] using partitionFn_M_ratio_core hN hNM 2

private lemma tendsto_one_add_div_pow_sub_log {M N : ℕ → ℕ}
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hNM : ∀ k, N k ≤ M k) {θ : ℝ}
    (hθ : Filter.Tendsto (fun k ↦ ((M k : ℝ) - (N k : ℝ)) / (M k : ℝ)) Filter.atTop (𝓝 θ))
    (c : ℕ) :
    Filter.Tendsto (fun k ↦ Real.log ((1 + 1 / (M k : ℝ)) ^ (c * (M k - N k))))
      Filter.atTop (𝓝 ((c : ℝ) * θ)) := by
  have hpow_exp : Filter.Tendsto (fun k ↦ (1 + 1 / (M k : ℝ)) ^ (M k))
      Filter.atTop (𝓝 (Real.exp 1)) := by
    have h := (Real.tendsto_one_add_div_pow_exp (1 : ℝ)).comp hM
    simpa [Function.comp_def] using h
  have hlog_exp : Filter.Tendsto (fun k ↦ Real.log ((1 + 1 / (M k : ℝ)) ^ (M k)))
      Filter.atTop (𝓝 1) := by
    have h := (Real.continuousAt_log (Real.exp_ne_zero 1)).tendsto.comp hpow_exp
    simpa [Function.comp_def, Real.log_exp] using h
  have hlim : Filter.Tendsto
      (fun k ↦ (c : ℝ) * (((M k : ℝ) - (N k : ℝ)) / (M k : ℝ)) *
        Real.log ((1 + 1 / (M k : ℝ)) ^ (M k)))
      Filter.atTop (𝓝 ((c : ℝ) * θ)) := by
    simpa [mul_one] using ((tendsto_const_nhds (x := (c : ℝ))).mul hθ).mul hlog_exp
  refine hlim.congr' ?_
  filter_upwards [hM (Filter.eventually_ge_atTop 1)] with k hkM
  have hkM1 : 1 ≤ M k := hkM
  have hMk_pos : (0 : ℝ) < (M k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1m_pos : 0 < 1 + 1 / (M k : ℝ) := by positivity
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_sub (hNM k)]
  field_simp [hMk_pos.ne']

private lemma tendsto_M_div_M_sub_N_add_one {M N : ℕ → ℕ}
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : Filter.Tendsto (fun k ↦ ((M k : ℝ) - (N k : ℝ)) / (M k : ℝ)) Filter.atTop (𝓝 θ)) :
    Filter.Tendsto (fun k ↦ (M k : ℝ) / ((M k : ℝ) - (N k : ℝ) + 1))
      Filter.atTop (𝓝 (1 / θ)) := by
  have hM_real : Filter.Tendsto (fun k ↦ (M k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have hinv_M : Filter.Tendsto (fun k ↦ 1 / (M k : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hM_real
  have hden : Filter.Tendsto (fun k ↦ ((M k : ℝ) - (N k : ℝ)) / (M k : ℝ) + 1 / (M k : ℝ))
      Filter.atTop (𝓝 θ) := by
    simpa [add_zero] using hθ.add hinv_M
  refine (tendsto_const_nhds.div hden hθ0.ne').congr' ?_
  filter_upwards [hM (Filter.eventually_ge_atTop 1)] with k hkM
  have hkM1 : 1 ≤ M k := hkM
  have hMk_ne : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]
  field_simp [hMk_ne]

private lemma tendsto_inv_N_atTop {M N : ℕ → ℕ}
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop)
    {θ : ℝ} (hθ1 : θ < 1)
    (hθ : Filter.Tendsto (fun k ↦ ((M k : ℝ) - (N k : ℝ)) / (M k : ℝ)) Filter.atTop (𝓝 θ)) :
    Filter.Tendsto (fun k ↦ 1 / (N k : ℝ)) Filter.atTop (𝓝 0) := by
  have hM_real : Filter.Tendsto (fun k ↦ (M k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have hNM_div : Filter.Tendsto (fun k ↦ (N k : ℝ) / (M k : ℝ)) Filter.atTop (𝓝 (1 - θ)) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hθ).congr' ?_
    filter_upwards [hM (Filter.eventually_ge_atTop 1)] with k hkM
    have hkM1 : 1 ≤ M k := hkM
    have hMk_ne : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hMk_ne]; ring
  have hN_real : Filter.Tendsto (fun k ↦ (N k : ℝ)) Filter.atTop Filter.atTop := by
    refine (hNM_div.pos_mul_atTop (sub_pos.mpr hθ1) hM_real).congr' ?_
    filter_upwards [hM (Filter.eventually_ge_atTop 1)] with k hkM
    have hkM1 : 1 ≤ M k := hkM
    have hMk_ne : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hMk_ne]
  exact tendsto_const_nhds.div_atTop hN_real

/-- Scaling limit of $\log(\Omega_{M+1,N}/\Omega_{M,N}) \to \theta - \log \theta = \beta$
for the sum kernel as $M \to \infty$ with $(M - N)/M \to \theta \in (0, 1)$. -/
theorem tendsto_log_sumPartitionFn_ratio_M {M N : ℕ → ℕ}
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hN : ∀ k, 1 ≤ N k) (hNM : ∀ k, N k ≤ M k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hlim : Filter.Tendsto (fun k ↦ ((M k : ℝ) - (N k : ℝ)) / (M k : ℝ)) Filter.atTop (𝓝 θ)) :
    Filter.Tendsto (fun k ↦ Real.log (sumPartitionFn (M k + 1) (N k) / sumPartitionFn (M k) (N k)))
      Filter.atTop (𝓝 (θ - Real.log θ)) := by
  have h1 := tendsto_one_add_div_pow_sub_log hM hNM hlim 1
  have h2 := (Real.continuousAt_log (one_div_pos.mpr hθ.1).ne').tendsto.comp
    (tendsto_M_div_M_sub_N_add_one hM hθ.1 hlim)
  have hadd := h1.add h2
  have hval : ((1 : ℕ) : ℝ) * θ + Real.log (1 / θ) = θ - Real.log θ := by
    rw [Nat.cast_one, one_mul, one_div, Real.log_inv]; ring
  rw [hval] at hadd
  refine hadd.congr' ?_
  filter_upwards [hM (Filter.eventually_ge_atTop 1)] with k hkM
  have hkM1 : 1 ≤ M k := hkM
  have hMk_pos : (0 : ℝ) < (M k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1m_pos : 0 < (1 + 1 / (M k : ℝ)) ^ (1 * (M k - N k)) := by positivity
  have hq_pos : 0 < (M k : ℝ) / ((M k : ℝ) - (N k : ℝ) + 1) := by
    have : (N k : ℝ) ≤ (M k : ℝ) := Nat.cast_le.mpr (hNM k)
    exact div_pos hMk_pos (by linarith)
  rw [sumPartitionFn_ratio_M (hN k) (hNM k)]
  simpa only [Function.comp_def, one_mul] using (Real.log_mul h1m_pos.ne' hq_pos.ne').symm

/-- Scaling limit of the unlogged sum-kernel $M$-ratio:
$\Omega_{M+1,N} / \Omega_{M,N} \to e^\theta / \theta$ (`arxiv.tex:1053–1055`). -/
theorem tendsto_sumPartitionFn_ratio_M {M N : ℕ → ℕ}
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hN : ∀ k, 1 ≤ N k) (hNM : ∀ k, N k ≤ M k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hlim : Filter.Tendsto (fun k ↦ ((M k : ℝ) - (N k : ℝ)) / (M k : ℝ)) Filter.atTop (𝓝 θ)) :
    Filter.Tendsto (fun k ↦ sumPartitionFn (M k + 1) (N k) / sumPartitionFn (M k) (N k))
      Filter.atTop (𝓝 (Real.exp θ / θ)) := by
  have hlog := tendsto_log_sumPartitionFn_ratio_M hM hN hNM hθ hlim
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  have hexp_val : Real.exp (θ - Real.log θ) = Real.exp θ / θ := by
    rw [Real.exp_sub, Real.exp_log hθ.1]
  rw [hexp_val] at hexp
  refine hexp.congr' ?_
  filter_upwards [hM (Filter.eventually_ge_atTop 1)] with k hkM
  have hkM1 : 1 ≤ M k := hkM
  have hMk_pos : (0 : ℝ) < (M k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < (M k : ℝ) / ((M k : ℝ) - (N k : ℝ) + 1) := by
    have : (N k : ℝ) ≤ (M k : ℝ) := Nat.cast_le.mpr (hNM k)
    exact div_pos hMk_pos (by linarith)
  have hr_pos : 0 < sumPartitionFn (M k + 1) (N k) / sumPartitionFn (M k) (N k) := by
    rw [sumPartitionFn_ratio_M (hN k) (hNM k)]
    exact mul_pos (by positivity) hq_pos
  exact Real.exp_log hr_pos

/-- Scaling limit of $\Omega_{M,N+1} / \Omega_{M,N} \to \theta = q$ for the sum kernel
(`arxiv.tex:1057`). -/
theorem tendsto_sumPartitionFn_ratio_N {M N : ℕ → ℕ}
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hN : ∀ k, 1 ≤ N k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hlim : Filter.Tendsto (fun k ↦ ((M k : ℝ) - (N k : ℝ)) / (M k : ℝ)) Filter.atTop (𝓝 θ)) :
    Filter.Tendsto (fun k ↦ sumPartitionFn (M k) (N k + 1) / sumPartitionFn (M k) (N k))
      Filter.atTop (𝓝 θ) := by
  have hinvN := tendsto_inv_N_atTop hM hθ.2 hlim
  have hprod : Filter.Tendsto
      (fun k ↦ (((M k : ℝ) - (N k : ℝ)) / (M k : ℝ)) * (1 + 1 / (N k : ℝ)))
      Filter.atTop (𝓝 θ) := by
    simpa using hlim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hinvN)
  have hlt : ∀ᶠ k in Filter.atTop, N k < M k := by
    filter_upwards [hlim (Ioi_mem_nhds hθ.1), hM (Filter.eventually_ge_atTop 1)] with k hk hMk
    have hMk1 : 1 ≤ M k := hMk
    have hMk_pos : (0 : ℝ) < (M k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : (0 : ℝ) < (M k : ℝ) - (N k : ℝ) := (div_pos_iff_of_pos_right hMk_pos).mp hk
    exact Nat.cast_lt.mp (by linarith : (N k : ℝ) < (M k : ℝ))
  refine hprod.congr' ?_
  filter_upwards [hlt, hM (Filter.eventually_ge_atTop 1)] with k hklt hkM
  have hkM1 : 1 ≤ M k := hkM
  have hNk := hN k
  rw [sumPartitionFn_ratio_N hNk hklt]
  have hMk_ne : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNk_ne : (N k : ℝ) ≠ 0 := nat_ne_zero (by omega)
  have hNk1_ne : (N k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hMk_ne, hNk_ne, hNk1_ne]

/-- Scaling limit of $\log(\Omega_{M+1,N}/\Omega_{M,N}) \to 2\theta - \log \theta = \beta$
for the product kernel (Table 3, `arxiv.tex:1122`, repairing Eq. (79), `arxiv.tex:1249`). -/
theorem tendsto_log_prodPartitionFn_ratio_M {M N : ℕ → ℕ}
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hN : ∀ k, 1 ≤ N k) (hNM : ∀ k, N k ≤ M k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hlim : Filter.Tendsto (fun k ↦ ((M k : ℝ) - (N k : ℝ)) / (M k : ℝ)) Filter.atTop (𝓝 θ)) :
    Filter.Tendsto
      (fun k ↦ Real.log (prodPartitionFn (M k + 1) (N k) / prodPartitionFn (M k) (N k)))
      Filter.atTop (𝓝 (2 * θ - Real.log θ)) := by
  have h1 := tendsto_one_add_div_pow_sub_log hM hNM hlim 2
  have h2 := (Real.continuousAt_log (one_div_pos.mpr hθ.1).ne').tendsto.comp
    (tendsto_M_div_M_sub_N_add_one hM hθ.1 hlim)
  have hadd := h1.add h2
  have hval : ((2 : ℕ) : ℝ) * θ + Real.log (1 / θ) = 2 * θ - Real.log θ := by
    rw [Nat.cast_ofNat, one_div, Real.log_inv]; ring
  rw [hval] at hadd
  refine hadd.congr' ?_
  filter_upwards [hM (Filter.eventually_ge_atTop 1)] with k hkM
  have hkM1 : 1 ≤ M k := hkM
  have hMk_pos : (0 : ℝ) < (M k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1m_pos : 0 < (1 + 1 / (M k : ℝ)) ^ (2 * (M k - N k)) := by positivity
  have hq_pos : 0 < (M k : ℝ) / ((M k : ℝ) - (N k : ℝ) + 1) := by
    have : (N k : ℝ) ≤ (M k : ℝ) := Nat.cast_le.mpr (hNM k)
    exact div_pos hMk_pos (by linarith)
  rw [prodPartitionFn_ratio_M (hN k) (hNM k)]
  simpa only [Function.comp_def] using (Real.log_mul h1m_pos.ne' hq_pos.ne').symm

/-- Scaling limit of the unlogged product-kernel $M$-ratio:
$\Omega_{M+1,N} / \Omega_{M,N} \to e^{2\theta} / \theta$. -/
theorem tendsto_prodPartitionFn_ratio_M {M N : ℕ → ℕ}
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hN : ∀ k, 1 ≤ N k) (hNM : ∀ k, N k ≤ M k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hlim : Filter.Tendsto (fun k ↦ ((M k : ℝ) - (N k : ℝ)) / (M k : ℝ)) Filter.atTop (𝓝 θ)) :
    Filter.Tendsto (fun k ↦ prodPartitionFn (M k + 1) (N k) / prodPartitionFn (M k) (N k))
      Filter.atTop (𝓝 (Real.exp (2 * θ) / θ)) := by
  have hlog := tendsto_log_prodPartitionFn_ratio_M hM hN hNM hθ hlim
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  have hexp_val : Real.exp (2 * θ - Real.log θ) = Real.exp (2 * θ) / θ := by
    rw [Real.exp_sub, Real.exp_log hθ.1]
  rw [hexp_val] at hexp
  refine hexp.congr' ?_
  filter_upwards [hM (Filter.eventually_ge_atTop 1)] with k hkM
  have hkM1 : 1 ≤ M k := hkM
  have hMk_pos : (0 : ℝ) < (M k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < (M k : ℝ) / ((M k : ℝ) - (N k : ℝ) + 1) := by
    have : (N k : ℝ) ≤ (M k : ℝ) := Nat.cast_le.mpr (hNM k)
    exact div_pos hMk_pos (by linarith)
  have hr_pos : 0 < prodPartitionFn (M k + 1) (N k) / prodPartitionFn (M k) (N k) := by
    rw [prodPartitionFn_ratio_M (hN k) (hNM k)]
    exact mul_pos (by positivity) hq_pos
  exact Real.exp_log hr_pos

/-- Scaling limit of $\Omega_{M,N+1} / \Omega_{M,N} \to \theta(1 - \theta) = q$ for the product
kernel (`arxiv.tex:1250`). -/
theorem tendsto_prodPartitionFn_ratio_N {M N : ℕ → ℕ}
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hN : ∀ k, 1 ≤ N k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hlim : Filter.Tendsto (fun k ↦ ((M k : ℝ) - (N k : ℝ)) / (M k : ℝ)) Filter.atTop (𝓝 θ)) :
    Filter.Tendsto (fun k ↦ prodPartitionFn (M k) (N k + 1) / prodPartitionFn (M k) (N k))
      Filter.atTop (𝓝 (θ * (1 - θ))) := by
  have hinvN := tendsto_inv_N_atTop hM hθ.2 hlim
  have hNM_div : Filter.Tendsto (fun k ↦ (N k : ℝ) / (M k : ℝ)) Filter.atTop (𝓝 (1 - θ)) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).congr' ?_
    filter_upwards [hM (Filter.eventually_ge_atTop 1)] with k hkM
    have hkM1 : 1 ≤ M k := hkM
    have hMk_ne : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hMk_ne]; ring
  have hprod : Filter.Tendsto
      (fun k ↦ (((M k : ℝ) - (N k : ℝ)) / (M k : ℝ)) * (1 + 1 / (N k : ℝ)) *
        (((N k : ℝ) / (M k : ℝ)) * (1 + 1 / (N k : ℝ))))
      Filter.atTop (𝓝 (θ * (1 - θ))) := by
    have h1 := hlim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hinvN)
    have h2 := hNM_div.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hinvN)
    simpa using h1.mul h2
  have hlt : ∀ᶠ k in Filter.atTop, N k < M k := by
    filter_upwards [hlim (Ioi_mem_nhds hθ.1), hM (Filter.eventually_ge_atTop 1)] with k hk hMk
    have hMk1 : 1 ≤ M k := hMk
    have hMk_pos : (0 : ℝ) < (M k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : (0 : ℝ) < (M k : ℝ) - (N k : ℝ) := (div_pos_iff_of_pos_right hMk_pos).mp hk
    exact Nat.cast_lt.mp (by linarith : (N k : ℝ) < (M k : ℝ))
  refine hprod.congr' ?_
  filter_upwards [hlt, hM (Filter.eventually_ge_atTop 1)] with k hklt hkM
  have hkM1 : 1 ≤ M k := hkM
  have hNk := hN k
  rw [prodPartitionFn_ratio_N hNk hklt]
  have hMk_ne : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNk_ne : (N k : ℝ) ≠ 0 := nat_ne_zero (by omega)
  have hNk1_ne : (N k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hMk_ne, hNk_ne, hNk1_ne]

end

end Papers.arxiv_2009_07017
