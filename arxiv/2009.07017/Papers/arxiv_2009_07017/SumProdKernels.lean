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

public import PaperLib.Analysis.SpecialFunctions.LambertWSeries
public import Papers.arxiv_2009_07017.GibbsKernels

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sum and Product Aggregation Kernels

This module formalizes the closed-form solutions for the sum kernel $K_{i,j} = (i + j) / 2$ and
product kernel $K_{i,j} = i j$ of Themis Matsoukas, *The Smoluchowski Ensemble: Statistical
Mechanics of Aggregation* (`arXiv:2009.07017v1`, *Entropy* 2020, 22(10), 1181) under standard Lean
axioms.

## Main declarations

- Sum kernel: `meanKernel_sum_eq`, `meanEnsembleKernel_sum_eq`, `meanClusterCount_sub_parent_sum`,
  `sumClusterWeight`, `isGibbsClusterWeight_sum`, `sumPartitionFn`, `partitionFn_sum_eq`,
  `gibbsPartitionFn_sum_eq`, `sumPartitionFn_ratio_N`, `sum_meanClusterCount_ratio`,
  `sum_ensemble_meanClusterCount_div_N`, `sum_ensemble_meanClusterCount_div_N_max`, `sumKernelMPD`,
  `hasSum_sumKernelMPD`, `hasSum_sumKernelMPD_mean`.
- Product kernel: `meanKernel_prod_eq_moments`, `prodClusterWeight`, `isGibbsClusterWeight_prod`,
  `partitionFn_prod_eq_gibbsPartitionFn`, `prodPartitionFn`,
  `prodPartitionFn_ne_partitionFn_example`, `prodPartitionFn_ratio_N`,
  `prod_quasiGibbs_meanClusterCount_ratio`, `prodKernelMPD`, `hasSum_prodKernelMPD`,
  `hasSum_prodKernelMPD_half`, `hasSum_prodKernelMPD_Ioc`, `hasSum_prodKernelMPD_mean`.

## Source correspondence

All references are to `arXiv:2009.07017v1` (`arxiv.tex`):
- Chapter 5, §5.2 (line 1004) & Table 3 (line 1133): Eq. (64) (line 1010), Eq. (65) (line 1019),
  Eq. (66) (line 1029), Eq. (67) (line 1039), Eq. (69) (line 1057), and repaired Eq. (70)
  (line 1066).
- Chapter 5, §5.3 (line 1143) & Table 3 (line 1134): Eq. (74) (line 1171), Eq. (75) (line 1180),
  Eq. (76) (line 1194), Eq. (77) (line 1204), repaired Eq. (78) (line 1213), Eq. (80) (line 1250),
  Eq. (81) (line 1258), and Table 3 footnote $\theta \le 1/2$ (line 1137).

## Formalization notes

- Formalization Notes 1 and 4 in `README.md` (`## Formalization Notes`): Eq. (70) / Table 3 sign
  $+k\theta$ vs $-k\theta$, and Eq. (78) exponents and factorial indices; counterexamples in
  `ContinuousLimit.lean`, repaired formulas proved here.
-/

public section

namespace Papers.arxiv_2009_07017

noncomputable section

open Finset
open scoped Nat Topology

private lemma ite_of_pos {P : Prop} [Decidable P] {α : Sort*} (h : P) (a b : α) :
    ite P a b = a := ite_eq_left_iff.mpr fun hp ↦ absurd h hp

private lemma ite_of_not {P : Prop} [Decidable P] {α : Sort*} (h : ¬ P) (a b : α) :
    ite P a b = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma fac_ne_zero (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma nat_ne_zero {n : ℕ} (hn : 0 < n) : (n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)

private lemma factorial_pred_real {n : ℕ} (hn : n ≠ 0) :
    (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
  exact_mod_cast (Nat.mul_factorial_pred hn).symm

private lemma choose_mul_fac_real {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private lemma pow_sub_one_mul_self (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    x * x ^ (n - 1) = x ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]

private lemma choose_succ_ratio_real {M N : ℕ} (hN : 1 ≤ N) (hNM : N < M) :
    ((M - 1).choose N : ℝ) * (N : ℝ) = ((M - 1).choose (N - 1) : ℝ) * ((M : ℝ) - (N : ℝ)) := by
  have h1 := Nat.choose_succ_right_eq (M - 1) (N - 1)
  rw [show N - 1 + 1 = N by omega, show M - 1 - (N - 1) = M - N by omega] at h1
  have hcast : ((M - 1).choose N : ℝ) * (N : ℝ) =
      ((M - 1).choose (N - 1) : ℝ) * ((M - N : ℕ) : ℝ) := by exact_mod_cast h1
  rwa [Nat.cast_sub (le_of_lt hNM)] at hcast

private lemma partitionFn_ratio_core {M N : ℕ} (hN : 1 ≤ N) (hNM : N < M) (p : ℕ) :
    (((N + 1).factorial : ℝ) * ((M : ℝ) ^ (M - (N + 1)) / (M.factorial : ℝ))) ^ p *
      ((M - 1).choose N : ℝ) /
    (((N.factorial : ℝ) * ((M : ℝ) ^ (M - N) / (M.factorial : ℝ))) ^ p *
      ((M - 1).choose (N - 1) : ℝ)) =
    (((M : ℝ) - (N : ℝ)) / (N : ℝ)) / (((M : ℝ) / ((N : ℝ) + 1)) ^ p) := by
  have hch_ne : (((M - 1).choose (N - 1) : ℕ) : ℝ) ≠ 0 :=
    nat_ne_zero (Nat.choose_pos (by omega))
  have hfac_succ : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ N
  have hMpow : (M : ℝ) ^ (M - N) = (M : ℝ) * (M : ℝ) ^ (M - (N + 1)) := by
    rw [← pow_succ', show M - (N + 1) + 1 = M - N by omega]
  rw [hfac_succ, hMpow]; simp only [mul_pow, div_pow]
  field_simp [fac_ne_zero N, fac_ne_zero M, nat_ne_zero (by omega : 0 < M),
    nat_ne_zero (by omega : 0 < N), (by positivity : (N : ℝ) + 1 ≠ 0), hch_ne]
  exact (mul_comm (N : ℝ) _).trans (choose_succ_ratio_real hN hNM)

private lemma choose_factorial_ratio_aux {M N k : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hk1 : 1 ≤ k) (hkM : k ≤ M - N) :
    ((M - k - 1).choose (N - 2) : ℝ) * ((M - N - k + 1).factorial : ℝ) *
      ((M - 1).factorial : ℝ) =
    ((M - 1).choose (N - 1) : ℝ) * ((M - N).factorial : ℝ) *
      ((N - 1 : ℕ) : ℝ) * ((M - k - 1).factorial : ℝ) := by
  have hlin : k + N ≤ M := by omega
  have hch1 := choose_mul_fac_real (by omega : N - 2 ≤ M - k - 1)
  rw [show M - k - 1 - (N - 2) = M - N - k + 1 by omega] at hch1
  have hch2 := choose_mul_fac_real (by omega : N - 1 ≤ M - 1)
  rw [show M - 1 - (N - 1) = M - N by omega] at hch2
  calc ((M - k - 1).choose (N - 2) : ℝ) * ((M - N - k + 1).factorial : ℝ) * ((M - 1).factorial : ℝ)
      = ((M - k - 1).choose (N - 2) : ℝ) * ((M - N - k + 1).factorial : ℝ) *
          (((M - 1).choose (N - 1) : ℝ) * ((N - 1).factorial : ℝ) * ((M - N).factorial : ℝ)) := by
        rw [hch2]
    _ = (((M - k - 1).choose (N - 2) : ℝ) * ((N - 2).factorial : ℝ) *
          ((M - N - k + 1).factorial : ℝ)) * ((N - 1 : ℕ) : ℝ) *
          ((M - 1).choose (N - 1) : ℝ) * ((M - N).factorial : ℝ) := by
        nth_rw 1 [factorial_pred_real (by omega : N - 1 ≠ 0), show N - 1 - 1 = N - 2 by omega]
        ring
    _ = ((M - 1).choose (N - 1) : ℝ) * ((M - N).factorial : ℝ) *
          ((N - 1 : ℕ) : ℝ) * ((M - k - 1).factorial : ℝ) := by rw [hch1]; ring

private lemma factorial_eq_mul_prod_range_sub (M : ℕ) :
    ∀ g ≤ M, (M.factorial : ℝ) = ((M - g).factorial : ℝ) *
      ∏ γ ∈ range g, ((M - γ : ℕ) : ℝ) := by
  intro g hg; induction g with
  | zero => simp
  | succ g ih =>
    rw [prod_range_succ, ih (by omega)]
    have hfac : ((M - g).factorial : ℝ) =
        ((M - g : ℕ) : ℝ) * ((M - (g + 1)).factorial : ℝ) := by
      have hsub : M - g = (M - (g + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]; push_cast; ring
    rw [hfac]; ring

/-! ### Section 1: Sum Kernel ($K_{i,j} = (i + j) / 2$) -/

/-- Exact Gibbs condition for the sum kernel: for every feasible distribution
$\mathbf{n} \in \mathcal{E}_{M,N}$ ($2 \le N \le M$), $K(\mathbf{n}) = M / N$. -/
theorem meanKernel_sum_eq {M N : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) (n : FeasibleDist M N) :
    meanKernel AggKernel.sum N n.1 = (M : ℝ) / (N : ℝ) := by
  have hsupp := n.support_subset_Icc_one_M (by omega) hNM
  have hcount := feasible_sum_count_Icc (by omega) hNM n
  have hmass := feasible_sum_mass_Icc (by omega) hNM n
  have hinner : ∀ a ∈ Icc 1 M,
      ∑ b ∈ Icc 1 M, AggKernel.sum.rate a b * (n.1 a : ℝ) *
        ((n.1 b : ℝ) - if a = b then 1 else 0) =
      (1 / 2) * (n.1 a : ℝ) * ((a : ℝ) * ((N : ℝ) - 2) + (M : ℝ)) := by
    intro a ha
    have hb1 : ∑ b ∈ Icc 1 M, ((n.1 b : ℝ) - if a = b then 1 else 0) = (N : ℝ) - 1 := by
      rw [sum_sub_distrib, hcount, sum_ite_eq, ite_of_pos ha]
    have hb2 : ∑ b ∈ Icc 1 M, (b : ℝ) * ((n.1 b : ℝ) - if a = b then 1 else 0) =
        (M : ℝ) - (a : ℝ) := by
      simp_rw [mul_sub, sum_sub_distrib, hmass, mul_ite, mul_one, mul_zero, sum_ite_eq,
        ite_of_pos ha]
    rw [show ∑ b ∈ Icc 1 M, AggKernel.sum.rate a b * (n.1 a : ℝ) *
          ((n.1 b : ℝ) - if a = b then 1 else 0) =
        ((1 / 2) * (n.1 a : ℝ)) *
          ((a : ℝ) * ∑ b ∈ Icc 1 M, ((n.1 b : ℝ) - if a = b then 1 else 0) +
           ∑ b ∈ Icc 1 M, (b : ℝ) * ((n.1 b : ℝ) - if a = b then 1 else 0)) by
      simp_rw [mul_add, mul_sum]; rw [← sum_add_distrib]
      refine sum_congr rfl fun b _ ↦ ?_; rw [AggKernel.sum_rate]; ring, hb1, hb2]; ring
  have hR : parentRate AggKernel.sum n.1 = (1 / 2) * (M : ℝ) * ((N : ℝ) - 1) := by
    rw [parentRate_eq_half_ordered_sum AggKernel.sum hsupp, sum_congr rfl hinner]
    simp_rw [show ∀ a : ℕ, (1 / 2) * (n.1 a : ℝ) * ((a : ℝ) * ((N : ℝ) - 2) + (M : ℝ)) =
      ((1 / 2) * ((N : ℝ) - 2)) * ((a : ℝ) * (n.1 a : ℝ)) + ((1 / 2) * (M : ℝ)) * (n.1 a : ℝ) by
      intro a; ring, sum_add_distrib, ← mul_sum, hmass, hcount]; ring
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN; linarith
  rw [meanKernel_def, hR]; field_simp [nat_ne_zero (by omega : 0 < N), hN1_ne]

/-- Ensemble mean kernel $\langle K \rangle_{M,N} = M / N$ for the sum kernel. -/
theorem meanEnsembleKernel_sum_eq {M N : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) :
    meanEnsembleKernel AggKernel.sum M N = (M : ℝ) / (N : ℝ) := by
  rw [meanEnsembleKernel_def, sum_congr rfl fun n _ ↦ by rw [meanKernel_sum_eq hN hNM n],
    ← sum_mul, sum_ensembleProb_eq_one AggKernel.sum (by omega) hNM, one_mul]

/-- Unconditional discrete Smoluchowski evolution for the sum kernel $K_{i,j} = (i + j) / 2$. -/
theorem meanClusterCount_sub_parent_sum {M N : ℕ} (hN : 1 ≤ N) (hNM : N + 1 ≤ M) (k : ℕ) :
    meanClusterCount AggKernel.sum M N k - meanClusterCount AggKernel.sum M (N + 1) k =
      (2 / ((N : ℝ) * (N + 1) * meanEnsembleKernel AggKernel.sum M (N + 1))) *
        ∑ n' ∈ ensembleFinset M (N + 1), ensembleProb AggKernel.sum M (N + 1) n' *
          discreteSmoluchowskiStep AggKernel.sum M n'.1 k := by
  have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := nat_ne_zero (by omega)
  have hN_sub_ne : ((N + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
    push_cast; rw [add_sub_cancel_right]; exact nat_ne_zero (by omega : 0 < N)
  have hunif : ∀ n' ∈ ensembleFinset M (N + 1),
      parentRate AggKernel.sum n'.1 = meanParentRate AggKernel.sum M (N + 1) := by
    intro n' _
    have hK := meanKernel_sum_eq (M := M) (N := N + 1) (by omega) hNM n'
    rw [meanKernel_def] at hK
    have hR : parentRate AggKernel.sum n'.1 =
        (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) / 2) * ((M : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
      rw [← hK]; field_simp [hN1_ne, hN_sub_ne]
    rw [hR, meanParentRate_eq_mul_meanEnsembleKernel AggKernel.sum M (N + 1) (by omega),
      meanEnsembleKernel_sum_eq (by omega) hNM]
  simpa only [discreteSmoluchowskiStep_def] using
    meanClusterCount_sub_parent AggKernel.sum hN hNM k hunif

/-- Abel--Cayley cluster weights $w_k = k^{k-1} / k!$ for the sum kernel. -/
def sumClusterWeight (k : ℕ) : ℝ := (k : ℝ) ^ (k - 1) / (k.factorial : ℝ)

lemma sumClusterWeight_def (k : ℕ) :
    sumClusterWeight k = (k : ℝ) ^ (k - 1) / (k.factorial : ℝ) := by
  unfold sumClusterWeight; rfl

private lemma sum_choose_pow_sub_one_real {i : ℕ} (hi : 2 ≤ i) :
    ∑ j ∈ Icc 1 (i - 1), (i.choose j : ℝ) * (j : ℝ) ^ (j - 1) * ((i - j : ℕ) : ℝ) ^ (i - j) =
      (i : ℝ) ^ i - (i : ℝ) ^ (i - 1) := by
  have hfull : (∑ j ∈ Icc 1 i, (i.choose j : ℝ) * (j : ℝ) ^ (j - 1) *
      ((i - j : ℕ) : ℝ) ^ (i - j)) = (i : ℝ) ^ i := by
    exact_mod_cast Nat.sum_choose_mul_pow_sub_one_eq_pow (by omega : 1 ≤ i)
  rw [show Icc 1 i = insert i (Icc 1 (i - 1)) by
    ext k; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp only [mem_Icc]; omega)]
    at hfull
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hfull
  linarith

private lemma sum_choose_pow_pow_sub_one_real {i : ℕ} (hi : 2 ≤ i) :
    ∑ j ∈ Icc 1 (i - 1), (i.choose j : ℝ) * (j : ℝ) ^ j * ((i - j : ℕ) : ℝ) ^ (i - j - 1) =
      (i : ℝ) ^ i - (i : ℝ) ^ (i - 1) := by
  have hfull : (∑ j ∈ Icc 1 (i - 1), (i.choose j : ℝ) * (j : ℝ) ^ j *
      ((i - j : ℕ) : ℝ) ^ (i - j - 1)) + (i : ℝ) ^ (i - 1) = (i : ℝ) ^ i := by
    exact_mod_cast Nat.sum_choose_mul_pow_mul_pow_sub_one (by omega : 1 ≤ i)
  linarith

/-- The Abel--Cayley weights $w_k = k^{k-1} / k!$ satisfy the Gibbs cluster-weight recursion
for the sum kernel $K_{i,j} = (i + j) / 2$. -/
theorem isGibbsClusterWeight_sum : IsGibbsClusterWeight AggKernel.sum sumClusterWeight := by
  rw [isGibbsClusterWeight_def]
  refine ⟨by norm_num [sumClusterWeight_def], fun i hi ↦ ?_⟩
  have hi1_ne : (i : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr hi; linarith
  have hterm : ∀ j ∈ Icc 1 (i - 1),
      sumClusterWeight (i - j) * sumClusterWeight j * AggKernel.sum.rate (i - j) j =
      (1 / (2 * (i.factorial : ℝ))) *
        ((i.choose j : ℝ) * (j : ℝ) ^ (j - 1) * ((i - j : ℕ) : ℝ) ^ (i - j) +
         (i.choose j : ℝ) * (j : ℝ) ^ j * ((i - j : ℕ) : ℝ) ^ (i - j - 1)) := by
    intro j hj; have ⟨hj1, hji⟩ := mem_Icc.mp hj
    have hch := choose_mul_fac_real (by omega : j ≤ i)
    simp only [sumClusterWeight_def]; rw [AggKernel.sum_rate]
    have h1 : (((i - j : ℕ) : ℝ) ^ (i - j - 1) / ((i - j).factorial : ℝ)) *
        ((j : ℝ) ^ (j - 1) / (j.factorial : ℝ)) * ((((i - j : ℕ) : ℝ) + (j : ℝ)) / 2) =
        (((((i - j : ℕ) : ℝ) * ((i - j : ℕ) : ℝ) ^ (i - j - 1)) * (j : ℝ) ^ (j - 1) +
          ((i - j : ℕ) : ℝ) ^ (i - j - 1) * ((j : ℝ) * (j : ℝ) ^ (j - 1))) /
          (2 * ((j.factorial : ℝ) * ((i - j).factorial : ℝ)))) := by ring
    rw [h1, pow_sub_one_mul_self _ (by omega : 1 ≤ i - j),
      pow_sub_one_mul_self _ (by omega : 1 ≤ j)]
    field_simp [fac_ne_zero i, fac_ne_zero (i - j), fac_ne_zero j]; rw [← hch]; ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_add_distrib, sum_choose_pow_sub_one_real hi,
    sum_choose_pow_pow_sub_one_real hi]
  simp only [sumClusterWeight_def]; rw [← pow_sub_one_mul_self (i : ℝ) (by omega : 1 ≤ i)]
  field_simp [hi1_ne, fac_ne_zero i]; ring

/-- Partition function for the sum kernel:
$\Omega_{M,N} = N! \frac{M^{M-N}}{M!} \binom{M-1}{N-1}$. -/
def sumPartitionFn (M N : ℕ) : ℝ :=
  (N.factorial : ℝ) * ((M : ℝ) ^ (M - N) / (M.factorial : ℝ)) * ((M - 1).choose (N - 1) : ℝ)

lemma sumPartitionFn_def (M N : ℕ) :
    sumPartitionFn M N =
      (N.factorial : ℝ) * ((M : ℝ) ^ (M - N) / (M.factorial : ℝ)) *
        ((M - 1).choose (N - 1) : ℝ) := by
  unfold sumPartitionFn; rfl

/-- Exact partition function identity `partitionFn AggKernel.sum M N = sumPartitionFn M N`
for all $1 \le N \le M$. -/
theorem partitionFn_sum_eq {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    partitionFn AggKernel.sum M N = sumPartitionFn M N := by
  rw [partitionFn_eq_unbiased_mul_prod_meanKernel AggKernel.sum hN hNM]
  have hprod : ∏ γ ∈ range (M - N), meanEnsembleKernel AggKernel.sum M (M - γ) =
      (M : ℝ) ^ (M - N) / ∏ γ ∈ range (M - N), ((M - γ : ℕ) : ℝ) := by
    rw [prod_congr rfl fun γ hγ ↦
      meanEnsembleKernel_sum_eq (by have := mem_range.mp hγ; omega) (by omega),
      prod_div_distrib, prod_const, card_range]
  have hfac := factorial_eq_mul_prod_range_sub M (M - N) (by omega)
  rw [Nat.sub_sub_self hNM] at hfac
  have hden_ne : (∏ γ ∈ range (M - N), ((M - γ : ℕ) : ℝ)) ≠ 0 := by
    rw [prod_ne_zero_iff]; intro γ hγ; exact nat_ne_zero (by have := mem_range.mp hγ; omega)
  rw [hprod, unbiasedPartitionFn_def, sumPartitionFn_def]
  field_simp [fac_ne_zero M, hden_ne]
  rw [hfac]; ring

/-- Exact equivalence `gibbsPartitionFn sumClusterWeight M N = sumPartitionFn M N`. -/
theorem gibbsPartitionFn_sum_eq {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    gibbsPartitionFn sumClusterWeight M N = sumPartitionFn M N :=
  Eq.trans
    (partitionFn_eq_gibbsPartitionFn_of_isGibbsClusterWeight isGibbsClusterWeight_sum hN hNM).symm
    (partitionFn_sum_eq hN hNM)

/-- Propagation ratio in $N$ for the sum-kernel partition function:
$\Omega_{M,N+1} / \Omega_{M,N} = \frac{(M - N) / N}{M / (N + 1)}$. -/
theorem sumPartitionFn_ratio_N {M N : ℕ} (hN : 1 ≤ N) (hNM : N < M) :
    sumPartitionFn M (N + 1) / sumPartitionFn M N =
      (((M : ℝ) - (N : ℝ)) / (N : ℝ)) / ((M : ℝ) / ((N : ℝ) + 1)) := by
  simpa only [sumPartitionFn_def, Nat.add_sub_cancel, pow_one] using
    partitionFn_ratio_core hN hNM 1

/-- Exact finite-size Gibbs mean distribution ratio for the sum kernel:
for all $2 \le N < M$ and $1 \le k \le M - N$,
$w_k \frac{\Omega_{M-k, N-1}}{\Omega_{M,N}} =
\frac{k^{k-1}}{k!} \frac{(M-k)^{M-N-k}}{M^{M-N-1}} \frac{(N-1)(M-N)!}{N(M-N-k+1)!}$. -/
theorem sum_meanClusterCount_ratio {M N k : ℕ} (hN : 2 ≤ N) (hNM : N < M)
    (hk1 : 1 ≤ k) (hkM : k ≤ M - N) :
    sumClusterWeight k * (sumPartitionFn (M - k) (N - 1) / sumPartitionFn M N) =
      sumClusterWeight k *
        (((M - k : ℕ) : ℝ) ^ (M - N - k) / (M : ℝ) ^ (M - N - 1)) *
        (((N - 1 : ℕ) : ℝ) * ((M - N).factorial : ℝ) /
          ((N : ℝ) * ((M - N - k + 1).factorial : ℝ))) := by
  simp only [sumPartitionFn_def, show N - 1 - 1 = N - 2 by omega]
  have hch2_ne : (((M - 1).choose (N - 1) : ℕ) : ℝ) ≠ 0 :=
    nat_ne_zero (Nat.choose_pos (by omega))
  have hMpow : (M : ℝ) ^ (M - N) = (M : ℝ) * (M : ℝ) ^ (M - N - 1) := by
    rw [← pow_succ', show M - N - 1 + 1 = M - N by omega]
  have hMkpow : ((M - k : ℕ) : ℝ) ^ (M - k - (N - 1)) =
      ((M - k : ℕ) : ℝ) * ((M - k : ℕ) : ℝ) ^ (M - N - k) := by
    rw [← pow_succ', show M - N - k + 1 = M - k - (N - 1) by omega]
  rw [factorial_pred_real (by omega : N ≠ 0), factorial_pred_real (by omega : M ≠ 0),
    factorial_pred_real (by omega : M - k ≠ 0), hMpow, hMkpow]
  field_simp [nat_ne_zero (by omega : 0 < N), fac_ne_zero (N - 1),
    nat_ne_zero (by omega : 0 < M), nat_ne_zero (by omega : 0 < M - k),
    fac_ne_zero (M - 1), fac_ne_zero (M - k - 1), fac_ne_zero (M - N - k + 1), hch2_ne]
  linear_combination sumClusterWeight k * choose_factorial_ratio_aux hN (le_of_lt hNM) hk1 hkM

/-- Exact master-equation mean distribution for the sum kernel ($2 \le N < M$,
$1 \le k \le M - N$). -/
theorem sum_ensemble_meanClusterCount_div_N {M N k : ℕ} (hN : 2 ≤ N) (hNM : N < M)
    (hk1 : 1 ≤ k) (hkM : k ≤ M - N) :
    meanClusterCount AggKernel.sum M N k / (N : ℝ) =
      sumClusterWeight k *
        (((M - k : ℕ) : ℝ) ^ (M - N - k) / (M : ℝ) ^ (M - N - 1)) *
        (((N - 1 : ℕ) : ℝ) * ((M - N).factorial : ℝ) /
          ((N : ℝ) * ((M - N - k + 1).factorial : ℝ))) := by
  rw [meanClusterCount_div_N_eq_of_isGibbsClusterWeight isGibbsClusterWeight_sum
      (by omega) (le_of_lt hNM) hk1 (by omega),
    gibbsPartitionFn_sum_eq (by omega) (by omega),
    gibbsPartitionFn_sum_eq (by omega) (le_of_lt hNM)]
  exact sum_meanClusterCount_ratio hN hNM hk1 hkM

/-- Boundary mean cluster count at maximum mass $k = M - N + 1$ for the sum kernel. -/
theorem sum_ensemble_meanClusterCount_div_N_max {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    meanClusterCount AggKernel.sum M N (M - N + 1) / (N : ℝ) =
      sumClusterWeight (M - N + 1) / sumPartitionFn M N := by
  rw [meanClusterCount_div_N_eq_of_isGibbsClusterWeight isGibbsClusterWeight_sum hN hNM
      (by omega) le_rfl,
    gibbsPartitionFn_sum_eq hN hNM]
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hemp0 : ensembleFinset 0 0 = {⟨0, rfl, rfl, rfl⟩} := by
      ext m; simp only [mem_ensembleFinset_iff, mem_singleton, true_iff]
      refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
      rcases eq_or_ne i 0 with rfl | hi0
      · exact m.apply_zero
      · by_contra hne
        have hle : m.1 i ≤ m.1.sum (fun j c ↦ j * c) :=
          (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hi0)).trans
            (Finset.single_le_sum (f := fun j ↦ j * m.1 j) (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hne))
        exact hne (Nat.le_zero.mp (hle.trans_eq m.sum_mass))
    have hZ0 : gibbsPartitionFn sumClusterWeight 0 0 = 1 := by
      rw [gibbsPartitionFn_def, hemp0, sum_singleton, show (0 : ℕ →₀ ℕ).multinomial = 1 by
        rw [Finsupp.multinomial_eq]; simp, gibbsSelectionFunctional_def]
      simp
    rw [show M - (M - 1 + 1) = 0 by omega, show (1 : ℕ) - 1 = 0 by rfl, hZ0, mul_one_div]
  · rw [show M - (M - N + 1) = N - 1 by omega, gibbsPartitionFn_sum_eq (by omega) le_rfl,
      sumPartitionFn_def, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one]
    have h1 : ((N - 1).factorial : ℝ) * (1 / ((N - 1).factorial : ℝ)) * 1 = 1 := by
      field_simp [fac_ne_zero (N - 1)]
    rw [h1, mul_one_div]

/-- Most probable cluster-size distribution for the sum kernel (with negative exponential
exponent $-k\theta$): $p_k^* = \frac{k^{k-1}}{k!} \theta^{k-1} e^{-k\theta}$ for $k \ge 1$ and
$0$ for $k = 0$. -/
def sumKernelMPD (θ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else sumClusterWeight k * θ ^ (k - 1) * Real.exp (-(k : ℝ) * θ)

lemma sumKernelMPD_def (θ : ℝ) (k : ℕ) :
    sumKernelMPD θ k =
      if k = 0 then 0 else sumClusterWeight k * θ ^ (k - 1) * Real.exp (-(k : ℝ) * θ) := by
  unfold sumKernelMPD; rfl

private lemma abs_mul_exp_neg_lt_exp_neg_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≠ 1) :
    |u * Real.exp (-u)| < Real.exp (-1) := by
  rw [abs_of_nonneg (mul_nonneg hu0 (Real.exp_pos _).le)]
  have h1 : u < Real.exp (u - 1) := by simpa using Real.add_one_lt_exp (sub_ne_zero.mpr hu1)
  calc u * Real.exp (-u) < Real.exp (u - 1) * Real.exp (-u) :=
        mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

private lemma neg_lambertW_neg_mul_exp_neg {u : ℝ} (hu1 : u ≤ 1) :
    -Real.lambertW (-(u * Real.exp (-u))) = u := by
  have hneg : -(u * Real.exp (-u)) = (-u) * Real.exp (-u) := by ring
  rw [hneg, Real.lambertW_mul_exp_self (by linarith : -1 ≤ -u), neg_neg]

private lemma sumKernelMPD_eq_treeSeriesTerm_div {θ : ℝ} (hθ : θ ≠ 0) (k : ℕ) :
    sumKernelMPD θ k = Real.treeSeriesTerm k (θ * Real.exp (-θ)) / θ := by
  cases k with
  | zero => simp [sumKernelMPD_def]
  | succ m =>
    rw [sumKernelMPD_def, ite_of_not (Nat.add_one_ne_zero m),
      Real.treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero m),
      Nat.add_sub_cancel, sumClusterWeight_def, Nat.add_sub_cancel, mul_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp ((m + 1 : ℕ) * -θ) = Real.exp (-((m + 1 : ℕ) : ℝ) * θ) := by
      congr 1; push_cast; ring
    rw [hexp, pow_succ θ m]; field_simp [hθ]

/-- Normalization $\sum_{k=1}^{\infty} p_k^* = 1$ of the Borel most probable distribution for the
sum kernel on $\theta \in (0, 1)$. -/
theorem hasSum_sumKernelMPD {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (sumKernelMPD θ) 1 := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hs := (Real.hasSum_treeSeriesTerm (abs_mul_exp_neg_lt_exp_neg_one hθ0.le hθ1.ne)).div_const θ
  rw [neg_lambertW_neg_mul_exp_neg hθ1.le, div_self hθ0.ne'] at hs
  exact hs.congr_fun fun k ↦ sumKernelMPD_eq_treeSeriesTerm_div hθ0.ne' k

/-- Exact mean cluster mass $\sum_{k=1}^{\infty} k p_k^* = 1 / (1 - \theta) = \bar{x}$ of the
Borel most probable distribution for the sum kernel on $\theta \in (0, 1)$. -/
theorem hasSum_sumKernelMPD_mean {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * sumKernelMPD θ k) (1 / (1 - θ)) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  set x := θ * Real.exp (-θ)
  have hx : |x| < Real.exp (-1) := abs_mul_exp_neg_lt_exp_neg_one hθ0.le hθ1.ne
  have hnonneg : ∀ k : ℕ, 0 ≤ (k : ℝ) * sumKernelMPD θ k := fun k ↦ by
    cases k with
    | zero => simp
    | succ m =>
      rw [sumKernelMPD_def, ite_of_not (Nat.add_one_ne_zero m), sumClusterWeight_def]; positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have ht := (Real.tendsto_deriv_treeSeriesPartialSum_inv hx).const_mul (Real.exp (-θ))
  have hlim : Real.exp (-θ) * (((1 + Real.lambertW (-x)) * Real.exp (Real.lambertW (-x)))⁻¹) =
      1 / (1 - θ) := by
    have hW : Real.lambertW (-x) = -θ := by
      have h := neg_lambertW_neg_mul_exp_neg (u := θ) hθ1.le; linarith
    rw [hW]; have h1 : 1 + -θ ≠ 0 := by linarith
    field_simp [h1, Real.exp_ne_zero (-θ)]; ring
  rw [hlim] at ht
  refine (ht.comp (Filter.tendsto_sub_atTop_nat 1)).congr fun M ↦ ?_
  rcases M with _ | M'
  · simp
  · simp only [Function.comp_apply, Nat.add_sub_cancel]
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, mul_sum]
    refine (sum_nbij' (· + 1) (· - 1)
      (fun k hk ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩)
      (fun m hm ↦ mem_range.mpr (by have := mem_Icc.mp hm; omega))
      (fun k _ ↦ Nat.add_sub_cancel k 1)
      (fun m hm ↦ Nat.sub_add_cancel (mem_Icc.mp hm).1) fun k _ ↦ ?_).symm
    rw [sumKernelMPD_eq_treeSeriesTerm_div hθ0.ne', Real.treeSeriesTerm_succ]
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    rw [hfac, pow_succ x k]
    field_simp [hθ0.ne', nat_ne_zero (Nat.succ_pos k), fac_ne_zero k]
    rw [Nat.add_sub_cancel]; simp only [Nat.cast_add, Nat.cast_one]; dsimp only [x]; ring

/-! ### Section 2: Product Kernel ($K_{i,j} = i j$) -/

/-- Exact moment identity for the product kernel: for every feasible distribution
$\mathbf{n} \in \mathcal{E}_{M,N}$ ($2 \le N \le M$),
$K(\mathbf{n}) = \frac{N}{N - 1} \left( \left(\frac{M}{N}\right)^2 -
\frac{\langle i^2 \rangle}{N} \right)$. -/
theorem meanKernel_prod_eq_moments {M N : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) (n : FeasibleDist M N) :
    meanKernel AggKernel.prod N n.1 =
      ((N : ℝ) / ((N : ℝ) - 1)) *
        (((M : ℝ) / (N : ℝ)) ^ 2 -
          (∑ i ∈ Icc 1 M, (i : ℝ) ^ 2 * (n.1 i : ℝ) / (N : ℝ)) / (N : ℝ)) := by
  have hsupp := n.support_subset_Icc_one_M (by omega) hNM
  have hmass := feasible_sum_mass_Icc (by omega) hNM n
  have hinner : ∀ a ∈ Icc 1 M,
      ∑ b ∈ Icc 1 M, AggKernel.prod.rate a b * (n.1 a : ℝ) *
        ((n.1 b : ℝ) - if a = b then 1 else 0) =
      (a : ℝ) * (n.1 a : ℝ) * ((M : ℝ) - (a : ℝ)) := by
    intro a ha
    rw [show ∑ b ∈ Icc 1 M, AggKernel.prod.rate a b * (n.1 a : ℝ) *
          ((n.1 b : ℝ) - if a = b then 1 else 0) =
        ((a : ℝ) * (n.1 a : ℝ)) *
          ∑ b ∈ Icc 1 M, (b : ℝ) * ((n.1 b : ℝ) - if a = b then 1 else 0) by
      rw [mul_sum]; refine sum_congr rfl fun b _ ↦ ?_; rw [AggKernel.prod_rate]; ring]
    congr 1
    simp_rw [mul_sub, sum_sub_distrib, hmass, mul_ite, mul_one, mul_zero, sum_ite_eq,
      ite_of_pos ha]
  have hR : parentRate AggKernel.prod n.1 =
      (1 / 2) * ((M : ℝ) ^ 2 - ∑ i ∈ Icc 1 M, (i : ℝ) ^ 2 * (n.1 i : ℝ)) := by
    rw [parentRate_eq_half_ordered_sum AggKernel.prod hsupp, sum_congr rfl hinner]
    simp_rw [show ∀ a : ℕ, (a : ℝ) * (n.1 a : ℝ) * ((M : ℝ) - (a : ℝ)) =
      (M : ℝ) * ((a : ℝ) * (n.1 a : ℝ)) - (a : ℝ) ^ 2 * (n.1 a : ℝ) by intro a; ring,
      sum_sub_distrib, ← mul_sum, hmass]; ring
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN; linarith
  rw [meanKernel_def, hR]; simp_rw [div_eq_mul_inv, ← sum_mul]
  field_simp [nat_ne_zero (by omega : 0 < N), hN1_ne]

/-- Cluster weights $w_k = 2^{k-1} k^{k-2} / k!$ for the product kernel. -/
def prodClusterWeight (k : ℕ) : ℝ := (2 : ℝ) ^ (k - 1) * (k : ℝ) ^ (k - 2) / (k.factorial : ℝ)

lemma prodClusterWeight_def (k : ℕ) :
    prodClusterWeight k = (2 : ℝ) ^ (k - 1) * (k : ℝ) ^ (k - 2) / (k.factorial : ℝ) := by
  unfold prodClusterWeight; rfl

private lemma sum_choose_pow_sub_one_pow_sub_one_real {i : ℕ} (hi : 2 ≤ i) :
    ∑ j ∈ Icc 1 (i - 1),
      (i.choose j : ℝ) * (j : ℝ) ^ (j - 1) * ((i - j : ℕ) : ℝ) ^ (i - j - 1) =
    2 * ((i : ℝ) - 1) * (i : ℝ) ^ (i - 2) := by
  have habel := abel_binomial_linear (R := ℝ) i 0 1
  simp only [zero_add, mul_one] at habel
  rw [show Icc 1 i = insert i (Icc 1 (i - 1)) by
    ext k; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp only [mem_Icc]; omega)]
    at habel
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at habel
  have hipow1 := pow_sub_one_mul_self (i : ℝ) (by omega : 1 ≤ i)
  have hipow2 := pow_sub_one_mul_self (i : ℝ) (by omega : 1 ≤ i - 1)
  rw [show i - 1 - 1 = i - 2 by omega] at hipow2
  rw [hipow1] at habel
  have hsplit : ∑ j ∈ Icc 1 (i - 1),
      (i.choose j : ℝ) * (j : ℝ) ^ (j - 1) * ((i - j : ℕ) : ℝ) ^ (i - j) =
      (i : ℝ) * (∑ j ∈ Icc 1 (i - 1),
        (i.choose j : ℝ) * (j : ℝ) ^ (j - 1) * ((i - j : ℕ) : ℝ) ^ (i - j - 1)) -
      (∑ j ∈ Icc 1 (i - 1),
        (i.choose j : ℝ) * (j : ℝ) ^ j * ((i - j : ℕ) : ℝ) ^ (i - j - 1)) := by
    rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun j hj ↦ ?_
    have ⟨hj1, hji⟩ := mem_Icc.mp hj
    calc (i.choose j : ℝ) * (j : ℝ) ^ (j - 1) * ((i - j : ℕ) : ℝ) ^ (i - j)
        = (i.choose j : ℝ) * (j : ℝ) ^ (j - 1) *
            (((i : ℝ) - (j : ℝ)) * ((i - j : ℕ) : ℝ) ^ (i - j - 1)) := by
          rw [← pow_sub_one_mul_self _ (by omega : 1 ≤ i - j), Nat.cast_sub (by omega : j ≤ i)]
      _ = (i : ℝ) * ((i.choose j : ℝ) * (j : ℝ) ^ (j - 1) * ((i - j : ℕ) : ℝ) ^ (i - j - 1)) -
            (i.choose j : ℝ) * ((j : ℝ) * (j : ℝ) ^ (j - 1)) * ((i - j : ℕ) : ℝ) ^ (i - j - 1) := by
          ring
      _ = (i : ℝ) * ((i.choose j : ℝ) * (j : ℝ) ^ (j - 1) * ((i - j : ℕ) : ℝ) ^ (i - j - 1)) -
            (i.choose j : ℝ) * (j : ℝ) ^ j * ((i - j : ℕ) : ℝ) ^ (i - j - 1) := by
          rw [pow_sub_one_mul_self (j : ℝ) (by omega : 1 ≤ j)]
  rw [hsplit, sum_choose_pow_pow_sub_one_real hi] at habel
  have hlin : (i : ℝ) * ∑ j ∈ Icc 1 (i - 1),
      (i.choose j : ℝ) * (j : ℝ) ^ (j - 1) * ((i - j : ℕ) : ℝ) ^ (i - j - 1) =
      2 * (i : ℝ) ^ i - 2 * (i : ℝ) ^ (i - 1) := by linarith
  apply mul_left_cancel₀ (nat_ne_zero (by omega : 0 < i))
  rw [hlin, ← hipow1, ← hipow2]; ring

/-- The cluster weights $w_k = 2^{k-1} k^{k-2} / k!$ satisfy the Gibbs cluster-weight recursion
for the product kernel $K_{i,j} = i j$. -/
theorem isGibbsClusterWeight_prod : IsGibbsClusterWeight AggKernel.prod prodClusterWeight := by
  rw [isGibbsClusterWeight_def]
  refine ⟨by norm_num [prodClusterWeight_def], fun i hi ↦ ?_⟩
  have hi1_ne : (i : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr hi; linarith
  have hterm : ∀ j ∈ Icc 1 (i - 1),
      prodClusterWeight (i - j) * prodClusterWeight j * AggKernel.prod.rate (i - j) j =
      ((2 : ℝ) ^ (i - 2) / (i.factorial : ℝ)) *
        ((i.choose j : ℝ) * (j : ℝ) ^ (j - 1) * ((i - j : ℕ) : ℝ) ^ (i - j - 1)) := by
    intro j hj; have ⟨hj1, hji⟩ := mem_Icc.mp hj
    have hch := choose_mul_fac_real (by omega : j ≤ i)
    have hp2 : (2 : ℝ) ^ (i - j - 1) * (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ (i - 2) := by
      rw [← pow_add, show i - j - 1 + (j - 1) = i - 2 by omega]
    have hp_j : (j : ℝ) * (j : ℝ) ^ (j - 2) = (j : ℝ) ^ (j - 1) := by
      rcases eq_or_lt_of_le hj1 with rfl | hgt
      · norm_num
      · rw [← pow_succ', show j - 2 + 1 = j - 1 by omega]
    have hp_ij : ((i - j : ℕ) : ℝ) * ((i - j : ℕ) : ℝ) ^ (i - j - 2) =
        ((i - j : ℕ) : ℝ) ^ (i - j - 1) := by
      rcases eq_or_lt_of_le (show 1 ≤ i - j by omega) with h1 | hgt
      · rw [← h1]; norm_num
      · rw [← pow_succ', show i - j - 2 + 1 = i - j - 1 by omega]
    simp only [prodClusterWeight_def]; rw [AggKernel.prod_rate]
    have hrearr : ((2 : ℝ) ^ (i - j - 1) * ((i - j : ℕ) : ℝ) ^ (i - j - 2) /
          ((i - j).factorial : ℝ)) *
        ((2 : ℝ) ^ (j - 1) * (j : ℝ) ^ (j - 2) / (j.factorial : ℝ)) *
        (((i - j : ℕ) : ℝ) * (j : ℝ)) =
        (((2 : ℝ) ^ (i - j - 1) * (2 : ℝ) ^ (j - 1)) * ((j : ℝ) * (j : ℝ) ^ (j - 2)) *
          (((i - j : ℕ) : ℝ) * ((i - j : ℕ) : ℝ) ^ (i - j - 2))) /
          ((j.factorial : ℝ) * ((i - j).factorial : ℝ)) := by ring
    rw [hrearr, hp2, hp_j, hp_ij]
    field_simp [fac_ne_zero i, fac_ne_zero (i - j), fac_ne_zero j]; rw [← hch]; ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_choose_pow_sub_one_pow_sub_one_real hi]
  have h2pow : (2 : ℝ) ^ (i - 2) * 2 = (2 : ℝ) ^ (i - 1) := by
    rw [← pow_succ, show i - 2 + 1 = i - 1 by omega]
  simp only [prodClusterWeight_def]; field_simp [hi1_ne, fac_ne_zero i]; rw [h2pow]

/-- Exact finite-size partition function equality `partitionFn AggKernel.prod M N =
gibbsPartitionFn prodClusterWeight M N` (following from `isGibbsClusterWeight_prod`). -/
theorem partitionFn_prod_eq_gibbsPartitionFn {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    partitionFn AggKernel.prod M N = gibbsPartitionFn prodClusterWeight M N :=
  partitionFn_eq_gibbsPartitionFn_of_isGibbsClusterWeight isGibbsClusterWeight_prod hN hNM

/-- Quasi-Gibbs asymptotic partition function for the product kernel:
$\Omega_{M,N} = \left(N! \frac{M^{M-N}}{M!}\right)^2 \binom{M-1}{N-1}$. -/
def prodPartitionFn (M N : ℕ) : ℝ :=
  ((N.factorial : ℝ) * ((M : ℝ) ^ (M - N) / (M.factorial : ℝ))) ^ 2 * ((M - 1).choose (N - 1) : ℝ)

lemma prodPartitionFn_def (M N : ℕ) :
    prodPartitionFn M N =
      ((N.factorial : ℝ) * ((M : ℝ) ^ (M - N) / (M.factorial : ℝ))) ^ 2 *
        ((M - 1).choose (N - 1) : ℝ) := by
  unfold prodPartitionFn; rfl

/-- Witness at `(M, N) = (4, 2)` showing that `prodPartitionFn` (using the asymptotic scaling
$(M/N)^2$) differs from the exact finite-size partition function `partitionFn AggKernel.prod 4 2`.
-/
theorem prodPartitionFn_ne_partitionFn_example :
    partitionFn AggKernel.prod 4 2 = 5 ∧ prodPartitionFn 4 2 = 16 / 3 := by
  have hZ_asymp : prodPartitionFn 4 2 = 16 / 3 := by rw [prodPartitionFn_def]; norm_num
  have hK4 : meanEnsembleKernel AggKernel.prod 4 4 = 1 := by
    rw [meanEnsembleKernel_def, ensembleFinset_self_eq_singleton 4, sum_singleton,
      ensembleProb_self, one_mul, meanKernel_prod_eq_moments (by norm_num) le_rfl (monomerDist 4)]
    have hsum1 : ∑ i ∈ Icc (1 : ℕ) 4, (i : ℝ) ^ 2 * ((monomerDist 4).1 i : ℝ) = 4 := by
      rw [show Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]
      simp [monomerDist_val]
    simp only [Nat.cast_ofNat]
    rw [show (∑ i ∈ Icc (1 : ℕ) 4, (i : ℝ) ^ 2 * ((monomerDist 4).1 i : ℝ) / 4) =
        (∑ i ∈ Icc (1 : ℕ) 4, (i : ℝ) ^ 2 * ((monomerDist 4).1 i : ℝ)) / 4 by rw [← sum_div],
      hsum1]
    norm_num
  have hK3 : meanEnsembleKernel AggKernel.prod 4 3 = 5 / 3 := by
    rw [meanEnsembleKernel_def]
    have hmean_eq : ∀ n : FeasibleDist 4 3,
        meanKernel AggKernel.prod 3 n.1 = 5 / 3 := fun n ↦ by
      have hsupp := n.support_subset_Icc
      have hsum3 : ∀ f : ℕ → ℝ, ∑ i ∈ Icc 1 2, f i = f 1 + f 2 := fun f ↦ by
        rw [show Icc (1 : ℕ) 2 = {1, 2} by decide]; simp
      have hhi : ∀ i : ℕ, 3 ≤ i → n.1 i = 0 := fun i hi ↦ Finsupp.notMem_support_iff.mp fun hs ↦ by
        have := (mem_Icc.mp (hsupp hs)).2; omega
      have hsupp2 : n.1.support ⊆ Icc 1 2 := fun i hi ↦ by
        have hi1 := (mem_Icc.mp (hsupp hi)).1
        by_contra hnot
        have hi3 : 3 ≤ i := by rw [mem_Icc] at hnot; omega
        exact Finsupp.mem_support_iff.mp hi (hhi i hi3)
      have hc : n.1 1 + n.1 2 = 3 := by
        have := (n.1.sum_of_support_subset hsupp2 (fun _ c ↦ c) (fun _ _ ↦ rfl)).symm.trans
          n.sum_count
        rwa [show Icc (1 : ℕ) 2 = {1, 2} by decide, sum_pair (by decide)] at this
      have hm : 1 * n.1 1 + 2 * n.1 2 = 4 := by
        have := (n.1.sum_of_support_subset hsupp2 (fun i c ↦ i * c)
          (fun _ _ ↦ by simp)).symm.trans n.sum_mass
        rwa [show Icc (1 : ℕ) 2 = {1, 2} by decide, sum_pair (by decide)] at this
      have hn1 : n.1 1 = 2 := by omega
      have hn2 : n.1 2 = 1 := by omega
      have hsq : ∑ i ∈ Icc (1 : ℕ) 4, (i : ℝ) ^ 2 * (n.1 i : ℝ) = 6 := by
        rw [show Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]
        simp only [mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
          not_false_eq_true, sum_insert, sum_singleton, Nat.cast_one, one_pow, one_mul,
          Nat.cast_ofNat, hn1, hn2, hhi 3 (by decide), hhi 4 (by decide)]
        norm_num
      rw [meanKernel_prod_eq_moments (by norm_num) (by norm_num) n]
      simp only [Nat.cast_ofNat]
      rw [← sum_div, hsq]; norm_num
    rw [sum_congr rfl fun n _ ↦ by rw [hmean_eq n], ← sum_mul,
      sum_ensembleProb_eq_one AggKernel.prod (by norm_num) (by norm_num), one_mul]
  have hZ : partitionFn AggKernel.prod 4 2 = 5 := by
    rw [partitionFn_eq_unbiased_mul_prod_meanKernel AggKernel.prod (by norm_num) (by norm_num),
      unbiasedPartitionFn_def, show (4 - 2 : ℕ) = 2 by rfl, prod_range_succ, prod_range_succ,
      prod_range_zero, one_mul, show 4 - 0 = 4 by rfl, show 4 - 1 = 3 by rfl, hK4, hK3]
    norm_num
  exact ⟨hZ, hZ_asymp⟩

/-- Propagation ratio in $N$ for the product-kernel partition function:
$\Omega_{M,N+1} / \Omega_{M,N} = \frac{(M - N) / N}{(M / (N + 1))^2}$. -/
theorem prodPartitionFn_ratio_N {M N : ℕ} (hN : 1 ≤ N) (hNM : N < M) :
    prodPartitionFn M (N + 1) / prodPartitionFn M N =
      (((M : ℝ) - (N : ℝ)) / (N : ℝ)) / (((M : ℝ) / ((N : ℝ) + 1)) ^ 2) := by
  simpa only [prodPartitionFn_def, Nat.add_sub_cancel] using partitionFn_ratio_core hN hNM 2

/-- Closed-form quasi-Gibbs mean distribution ratio for the product kernel: for all $2 \le N < M$
and $1 \le k \le M - N$,
$w_k \frac{\Omega_{M-k, N-1}}{\Omega_{M,N}} =
w_k \frac{(M-k)^{2(M-N-k)+1} M! (M-N)! (N-1)}{N^2 M^{2(M-N)-1} (M-k)! (M-N-k+1)!}$. -/
theorem prod_quasiGibbs_meanClusterCount_ratio {M N k : ℕ} (hN : 2 ≤ N) (hNM : N < M)
    (hk1 : 1 ≤ k) (hkM : k ≤ M - N) :
    prodClusterWeight k * (prodPartitionFn (M - k) (N - 1) / prodPartitionFn M N) =
      prodClusterWeight k *
        (((M - k : ℕ) : ℝ) ^ (2 * (M - N - k) + 1) * (M.factorial : ℝ) *
          ((M - N).factorial : ℝ) * ((N - 1 : ℕ) : ℝ)) /
        ((N : ℝ) ^ 2 * (M : ℝ) ^ (2 * (M - N) - 1) * ((M - k).factorial : ℝ) *
          ((M - N - k + 1).factorial : ℝ)) := by
  simp only [prodPartitionFn_def, show N - 1 - 1 = N - 2 by omega]
  have hch2_ne : (((M - 1).choose (N - 1) : ℕ) : ℝ) ≠ 0 :=
    nat_ne_zero (Nat.choose_pos (by omega))
  have hMpow : ((M : ℝ) ^ (M - N)) ^ 2 = (M : ℝ) * (M : ℝ) ^ (2 * (M - N) - 1) := by
    rw [← pow_mul, ← pow_succ', show 2 * (M - N) - 1 + 1 = (M - N) * 2 by omega]
  have hMkpow : (((M - k : ℕ) : ℝ) ^ (M - k - (N - 1))) ^ 2 =
      ((M - k : ℕ) : ℝ) * ((M - k : ℕ) : ℝ) ^ (2 * (M - N - k) + 1) := by
    rw [← pow_mul, ← pow_succ', show 2 * (M - N - k) + 1 + 1 = (M - k - (N - 1)) * 2 by omega]
  rw [mul_pow, mul_pow, div_pow, div_pow, factorial_pred_real (by omega : N ≠ 0),
    factorial_pred_real (by omega : M ≠ 0), factorial_pred_real (by omega : M - k ≠ 0),
    hMpow, hMkpow]
  field_simp [nat_ne_zero (by omega : 0 < N), fac_ne_zero (N - 1),
    nat_ne_zero (by omega : 0 < M), nat_ne_zero (by omega : 0 < M - k),
    fac_ne_zero (M - 1), fac_ne_zero (M - k - 1), fac_ne_zero (M - N - k + 1), hch2_ne]
  linear_combination prodClusterWeight k * choose_factorial_ratio_aux hN (le_of_lt hNM) hk1 hkM

/-- Most probable cluster-size distribution for the product kernel in the pre-gel regime
$\theta \in (0, 1/2)$ (with real exponent $k - 2$ at $k = 1$):
$p_1^* = \frac{e^{-2\theta}}{1-\theta}$ and
$p_k^* = \frac{(2 \theta k)^{k-2}}{k!} \frac{2 \theta}{1 - \theta} e^{-2 \theta k}$ for $k \ge 2$.
-/
def prodKernelMPD (θ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k = 1 then Real.exp (-2 * θ) / (1 - θ)
  else ((2 * θ * (k : ℝ)) ^ (k - 2) / (k.factorial : ℝ)) * (2 * θ / (1 - θ)) *
    Real.exp (-2 * θ * (k : ℝ))

lemma prodKernelMPD_def (θ : ℝ) (k : ℕ) :
    prodKernelMPD θ k =
      if k = 0 then 0
      else if k = 1 then Real.exp (-2 * θ) / (1 - θ)
      else ((2 * θ * (k : ℝ)) ^ (k - 2) / (k.factorial : ℝ)) * (2 * θ / (1 - θ)) *
        Real.exp (-2 * θ * (k : ℝ)) := by
  unfold prodKernelMPD; rfl

private def treeIntegralTerm (k : ℕ) (y : ℝ) : ℝ :=
  if k = 0 then 0 else ((k : ℝ) ^ (k - 2) / (k.factorial : ℝ)) * y ^ k

private lemma mul_treeIntegralTerm_eq (k : ℕ) (y : ℝ) :
    (k : ℝ) * treeIntegralTerm k y = Real.treeSeriesTerm k y := by
  cases k with
  | zero => simp [treeIntegralTerm]
  | succ m =>
    rw [treeIntegralTerm, ite_of_not (Nat.add_one_ne_zero m),
      Real.treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero m), Nat.add_sub_cancel]
    rcases m with _ | m
    · norm_num
    · rw [show m + 2 - 2 = m by omega, ← mul_assoc, mul_div_assoc', ← pow_succ']

private lemma summable_treeIntegralTerm {y : ℝ} (hy : |y| < Real.exp (-1)) :
    Summable fun k : ℕ ↦ treeIntegralTerm k y := by
  refine ((Real.summable_treeSeriesTerm hy).norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_).of_norm
  cases k with
  | zero => simp [treeIntegralTerm]
  | succ m =>
    rw [← mul_treeIntegralTerm_eq (m + 1) y, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.succ_pos m)

private lemma hasSum_treeIntegralTerm {y : ℝ} (hy : |y| < Real.exp (-1)) :
    HasSum (fun k : ℕ ↦ treeIntegralTerm k y)
      ((-Real.lambertW (-y)) - (1 / 2) * (-Real.lambertW (-y)) ^ 2) := by
  set T := ∑' k : ℕ, Real.treeSeriesTerm k y
  have hsn : Summable fun k : ℕ ↦ ‖Real.treeSeriesTerm k y‖ :=
    (Real.summable_treeSeriesTerm hy).norm
  have hanti : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n, Real.treeSeriesTerm kl.1 y * Real.treeSeriesTerm kl.2 y) =
      2 * Real.treeSeriesTerm n y - 2 * treeIntegralTerm n y := by
    intro n
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦
      Real.treeSeriesTerm k y * Real.treeSeriesTerm j y)]
    rcases n with _ | m
    · simp [treeIntegralTerm]
    · set N := m + 1
      rw [sum_range_succ, Nat.sub_self, Real.treeSeriesTerm_zero, mul_zero, add_zero,
        sum_range_succ', Real.treeSeriesTerm_zero, zero_mul, add_zero]
      have hsub : ∑ j ∈ range m,
          Real.treeSeriesTerm (j + 1) y * Real.treeSeriesTerm (N - (j + 1)) y =
          ∑ k ∈ Icc 1 (N - 1), Real.treeSeriesTerm k y * Real.treeSeriesTerm (N - k) y := by
        refine sum_nbij' (· + 1) (· - 1)
          (fun j hj ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩)
          (fun k hk ↦ mem_range.mpr (by have := mem_Icc.mp hk; omega))
          (fun _ _ ↦ Nat.add_sub_cancel _ 1)
          (fun k hk ↦ Nat.sub_add_cancel (mem_Icc.mp hk).1) fun _ _ ↦ rfl
      rw [hsub]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [N, treeIntegralTerm, Real.treeSeriesTerm_one]
      · have hterm : ∀ k ∈ Icc 1 (N - 1),
            Real.treeSeriesTerm k y * Real.treeSeriesTerm (N - k) y =
            (y ^ N / (N.factorial : ℝ)) *
              ((N.choose k : ℝ) * (k : ℝ) ^ (k - 1) * ((N - k : ℕ) : ℝ) ^ (N - k - 1)) := by
          intro k hk; have ⟨hk1, hkN⟩ := mem_Icc.mp hk
          rw [Real.treeSeriesTerm_of_ne_zero (by omega), Real.treeSeriesTerm_of_ne_zero (by omega)]
          have hch := choose_mul_fac_real (by omega : k ≤ N)
          have hypow : y ^ k * y ^ (N - k) = y ^ N := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          have hl : ((k : ℝ) ^ (k - 1) / (k.factorial : ℝ) * y ^ k) *
              (((N - k : ℕ) : ℝ) ^ (N - k - 1) / ((N - k).factorial : ℝ) * y ^ (N - k)) =
              ((k : ℝ) ^ (k - 1) * ((N - k : ℕ) : ℝ) ^ (N - k - 1)) * (y ^ k * y ^ (N - k)) /
                ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) := by ring
          rw [hl, hypow]; field_simp [fac_ne_zero N, fac_ne_zero k, fac_ne_zero (N - k)]
          rw [← hch]; ring
        rw [sum_congr rfl hterm, ← mul_sum, sum_choose_pow_sub_one_pow_sub_one_real (by omega),
          ← mul_treeIntegralTerm_eq N y, treeIntegralTerm, ite_of_not (by omega : N ≠ 0)]; ring
  have hsT := Real.summable_treeSeriesTerm hy
  have hsI := summable_treeIntegralTerm hy
  have htsum_eq : T * T = 2 * T - 2 * ∑' n : ℕ, treeIntegralTerm n y := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsn hsn, tsum_congr hanti,
      (hsT.mul_left 2).tsum_sub (hsI.mul_left 2), tsum_mul_left, tsum_mul_left]
  rw [← Real.tsum_treeSeriesTerm hy]
  have hval : ∑' n : ℕ, treeIntegralTerm n y = T - (1 / 2) * T ^ 2 := by linarith
  rw [← hval]; exact hsI.hasSum

private lemma prodKernelMPD_eq_treeIntegralTerm_div {θ : ℝ} (hθ0 : θ ≠ 0) (hθ1 : θ ≠ 1) (k : ℕ) :
    prodKernelMPD θ k =
      treeIntegralTerm k (2 * θ * Real.exp (-2 * θ)) / (2 * θ * (1 - θ)) := by
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ1.symm
  rcases k with _ | _ | m
  · simp [prodKernelMPD_def, treeIntegralTerm]
  · simp only [prodKernelMPD_def, ite_true, treeIntegralTerm]; norm_num; field_simp [hθ0, h1]
  · set n := m + 2
    rw [prodKernelMPD_def, ite_of_not (by omega : n ≠ 0), ite_of_not (by omega : n ≠ 1),
      treeIntegralTerm, ite_of_not (by omega : n ≠ 0)]
    have hpow1 : (2 * θ * (n : ℝ)) ^ (n - 2) =
        (2 * θ) ^ (n - 2) * (n : ℝ) ^ (n - 2) := mul_pow _ _ _
    have hpow2 : (2 * θ * Real.exp (-2 * θ)) ^ n =
        (2 * θ) ^ n * Real.exp (-2 * θ * (n : ℝ)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have h2pow : (2 * θ) ^ n = (2 * θ) ^ (n - 2) * (2 * θ) ^ 2 := by
      rw [← pow_add, show n - 2 + 2 = n by omega]
    rw [hpow1, hpow2, h2pow]; field_simp [hθ0, h1]

/-- Normalization $\sum_{k=1}^{\infty} p_k^* = 1$ of the product-kernel most probable distribution
in the pre-gel regime $\theta \in (0, 1/2)$. -/
theorem hasSum_prodKernelMPD {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasSum (prodKernelMPD θ) 1 := by
  obtain ⟨hθ0, hθhalf⟩ := hθ
  have hneg2 : -2 * θ = -(2 * θ) := by ring
  have hy : |2 * θ * Real.exp (-2 * θ)| < Real.exp (-1) := by
    rw [hneg2]; exact abs_mul_exp_neg_lt_exp_neg_one (by linarith) (by linarith)
  have hs := (hasSum_treeIntegralTerm hy).div_const (2 * θ * (1 - θ))
  have hW : -Real.lambertW (-(2 * θ * Real.exp (-2 * θ))) = 2 * θ := by
    rw [hneg2]; exact neg_lambertW_neg_mul_exp_neg (by linarith)
  rw [hW] at hs
  have hval : (2 * θ - (1 / 2) * (2 * θ) ^ 2) / (2 * θ * (1 - θ)) = 1 := by
    have h1 : 1 - θ ≠ 0 := by linarith
    field_simp [hθ0.ne', h1]
  rw [hval] at hs
  exact hs.congr_fun fun k ↦ prodKernelMPD_eq_treeIntegralTerm_div hθ0.ne' (by linarith) k

/-- Exact mean cluster mass $\sum_{k=1}^{\infty} k p_k^* = 1 / (1 - \theta) = \bar{x}$ of the
product-kernel most probable distribution in the pre-gel regime $\theta \in (0, 1/2)$. -/
theorem hasSum_prodKernelMPD_mean {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * prodKernelMPD θ k) (1 / (1 - θ)) := by
  obtain ⟨hθ0, hθhalf⟩ := hθ
  have hneg2 : -2 * θ = -(2 * θ) := by ring
  have hy : |2 * θ * Real.exp (-2 * θ)| < Real.exp (-1) := by
    rw [hneg2]; exact abs_mul_exp_neg_lt_exp_neg_one (by linarith) (by linarith)
  have hs := (Real.hasSum_treeSeriesTerm hy).div_const (2 * θ * (1 - θ))
  have hW : -Real.lambertW (-(2 * θ * Real.exp (-2 * θ))) = 2 * θ := by
    rw [hneg2]; exact neg_lambertW_neg_mul_exp_neg (by linarith)
  rw [hW] at hs
  have hval : 2 * θ / (2 * θ * (1 - θ)) = 1 / (1 - θ) := by
    have h1 : 1 - θ ≠ 0 := by linarith
    field_simp [hθ0.ne', h1]
  rw [hval] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [prodKernelMPD_eq_treeIntegralTerm_div hθ0.ne' (by linarith) k, mul_div_assoc',
    mul_treeIntegralTerm_eq]

private lemma treeIntegralTerm_nonneg {k : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ treeIntegralTerm k y := by
  cases k with
  | zero => simp [treeIntegralTerm]
  | succ m =>
    rw [treeIntegralTerm, ite_of_not (Nat.add_one_ne_zero m)]
    positivity

private lemma treeIntegralTerm_mono {k : ℕ} {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    treeIntegralTerm k y₁ ≤ treeIntegralTerm k y₂ := by
  cases k with
  | zero => simp [treeIntegralTerm]
  | succ m =>
    rw [treeIntegralTerm, ite_of_not (Nat.add_one_ne_zero m),
      treeIntegralTerm, ite_of_not (Nat.add_one_ne_zero m)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy₁ hy _) (by positivity)

private lemma continuous_treeIntegralTerm (k : ℕ) :
    Continuous (fun y : ℝ ↦ treeIntegralTerm k y) := by
  cases k with
  | zero => simp only [treeIntegralTerm, ↓reduceIte]; exact continuous_const
  | succ m =>
    simp_rw [treeIntegralTerm, ite_of_not (Nat.add_one_ne_zero m)]
    exact continuous_const.mul (continuous_pow _)

/-- Critical endpoint normalization $\sum_{k=1}^{\infty} p_k^* = 1$ of the product-kernel
most probable distribution at $\theta = 1 / 2$ (Table 3 footnote, `arxiv.tex:1137`). -/
theorem hasSum_prodKernelMPD_half : HasSum (prodKernelMPD (1 / 2)) 1 := by
  let y : ℝ → ℝ := fun θ ↦ 2 * θ * Real.exp (-2 * θ)
  have hy_half : y (1 / 2) = Real.exp (-1) := by simp [y]
  have hy_Ioo : ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      |y θ| < Real.exp (-1) ∧
        HasSum (fun k ↦ treeIntegralTerm k (y θ)) (2 * θ * (1 - θ)) := by
    intro θ hθ
    have hneg2 : -2 * θ = -(2 * θ) := by ring
    have hy_lt : |y θ| < Real.exp (-1) := by
      dsimp only [y]; rw [hneg2]
      exact abs_mul_exp_neg_lt_exp_neg_one (by linarith [hθ.1]) (by linarith [hθ.2])
    have hs := hasSum_treeIntegralTerm hy_lt
    have hW : -Real.lambertW (-(y θ)) = 2 * θ := by
      dsimp only [y]; rw [hneg2]; exact neg_lambertW_neg_mul_exp_neg (by linarith [hθ.2])
    rw [hW] at hs
    refine ⟨hy_lt, ?_⟩
    convert hs using 1; ring
  let θSeq : ℕ → ℝ := fun m ↦ 1 / 2 - 1 / ((m : ℝ) + 4)
  have hθSeq_mem : ∀ m : ℕ, θSeq m ∈ Set.Ioo (0 : ℝ) (1 / 2) := fun m ↦ by
    have hm4 : (4 : ℝ) ≤ (m : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hinv : 1 / ((m : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hm4
    have hpos : 0 < 1 / ((m : ℝ) + 4) := by positivity
    exact ⟨by dsimp [θSeq]; linarith, by dsimp [θSeq]; linarith⟩
  have hθSeq_lim : Filter.Tendsto θSeq Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 4)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa [θSeq] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv
  have hy_cont : Continuous y :=
    (continuous_const.mul continuous_id).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hy_lim : Filter.Tendsto (fun m : ℕ ↦ y (θSeq m)) Filter.atTop (𝓝 (Real.exp (-1))) := by
    rw [← hy_half]; exact (hy_cont.tendsto _).comp hθSeq_lim
  have hpart_le : ∀ N : ℕ, ∑ k ∈ range N, treeIntegralTerm k (Real.exp (-1)) ≤ 1 / 2 := by
    intro N
    have hsum_lim : Filter.Tendsto
        (fun m : ℕ ↦ ∑ k ∈ range N, treeIntegralTerm k (y (θSeq m)))
        Filter.atTop (𝓝 (∑ k ∈ range N, treeIntegralTerm k (Real.exp (-1)))) := by
      induction N with
      | zero => simp
      | succ N ih =>
        simp_rw [sum_range_succ]
        exact ih.add ((continuous_treeIntegralTerm N).tendsto _ |>.comp hy_lim)
    refine le_of_tendsto hsum_lim (Filter.Eventually.of_forall fun m ↦ ?_)
    have hmem := hθSeq_mem m
    obtain ⟨_, hs⟩ := hy_Ioo hmem
    have hy_nn : 0 ≤ y (θSeq m) := mul_nonneg (by linarith [hmem.1]) (Real.exp_pos _).le
    have hle_tsum : ∑ k ∈ range N, treeIntegralTerm k (y (θSeq m)) ≤
        ∑' k : ℕ, treeIntegralTerm k (y (θSeq m)) :=
      Summable.sum_le_tsum (range N) (fun k _ ↦ treeIntegralTerm_nonneg hy_nn) hs.summable
    rw [hs.tsum_eq] at hle_tsum
    have hhalf_ge : 2 * θSeq m * (1 - θSeq m) ≤ 1 / 2 := by
      nlinarith [sq_nonneg (1 - 2 * θSeq m)]
    exact hle_tsum.trans hhalf_ge
  have hs_half : Summable fun k : ℕ ↦ treeIntegralTerm k (Real.exp (-1)) :=
    summable_of_sum_range_le (fun k ↦ treeIntegralTerm_nonneg (Real.exp_pos _).le) hpart_le
  have htsum_le : ∑' k : ℕ, treeIntegralTerm k (Real.exp (-1)) ≤ 1 / 2 :=
    le_of_tendsto hs_half.tendsto_sum_tsum_nat (Filter.Eventually.of_forall hpart_le)
  have htsum_ge : 1 / 2 ≤ ∑' k : ℕ, treeIntegralTerm k (Real.exp (-1)) := by
    have hlim_val : Filter.Tendsto (fun m : ℕ ↦ 2 * θSeq m * (1 - θSeq m))
        Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
      have hc : (2 : ℝ) * (1 / 2) * (1 - 1 / 2) = 1 / 2 := by norm_num
      rw [← hc]
      exact ((tendsto_const_nhds.mul hθSeq_lim).mul (tendsto_const_nhds.sub hθSeq_lim))
    refine le_of_tendsto hlim_val (Filter.Eventually.of_forall fun m ↦ ?_)
    have hmem := hθSeq_mem m
    obtain ⟨hy_lt, hs⟩ := hy_Ioo hmem
    have hy_nn : 0 ≤ y (θSeq m) := mul_nonneg (by linarith [hmem.1]) (Real.exp_pos _).le
    have hy_le : y (θSeq m) ≤ Real.exp (-1) := (abs_lt.mp hy_lt).2.le
    calc 2 * θSeq m * (1 - θSeq m)
        = ∑' k : ℕ, treeIntegralTerm k (y (θSeq m)) := hs.tsum_eq.symm
      _ ≤ ∑' k : ℕ, treeIntegralTerm k (Real.exp (-1)) :=
          Summable.tsum_le_tsum (fun k ↦ treeIntegralTerm_mono hy_nn hy_le) hs.summable hs_half
  have htsum_eq : ∑' k : ℕ, treeIntegralTerm k (Real.exp (-1)) = 1 / 2 :=
    le_antisymm htsum_le htsum_ge
  have hs_12 : HasSum (fun k : ℕ ↦ treeIntegralTerm k (Real.exp (-1))) (1 / 2) := by
    rw [← htsum_eq]; exact hs_half.hasSum
  have hdiv := hs_12.div_const (2 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)))
  have h12 : (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) = 1 := by norm_num
  rw [h12] at hdiv
  refine hdiv.congr_fun fun k ↦ ?_
  have hprod := prodKernelMPD_eq_treeIntegralTerm_div (θ := 1 / 2) (by norm_num) (by norm_num) k
  simpa [show (2 : ℝ) * (1 / 2 : ℝ) * Real.exp (-2 * (1 / 2 : ℝ)) = Real.exp (-1) by norm_num]
    using hprod

/-- Normalization $\sum_{k=1}^{\infty} p_k^* = 1$ of the product-kernel most probable distribution
on the entire valid range $\theta \in (0, 1/2]$ (Table 3 footnote, `arxiv.tex:1137`). -/
theorem hasSum_prodKernelMPD_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    HasSum (prodKernelMPD θ) 1 := by
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · exact hasSum_prodKernelMPD_half
  · exact hasSum_prodKernelMPD ⟨hθ.1, hlt⟩

end

end Papers.arxiv_2009_07017
