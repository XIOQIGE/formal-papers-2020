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

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2009_07017.PartitionFn

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Gibbs Distributions and the Constant Kernel

This module formalizes product-form Gibbs selection functionals, the cluster-weight recursion, the
exact finite-size mean distribution identity, and the closed-form solution for the constant
aggregation kernel ($K_{i,j} = 1$) of Themis Matsoukas, *The Smoluchowski Ensemble: Statistical
Mechanics of Aggregation* (`arXiv:2009.07017v1`, *Entropy* 2020, 22(10), 1181) under standard Lean
axioms.

## Main declarations

- `gibbsSelectionFunctional`, `gibbsPartitionFn`, `gibbsEnsembleProb`: product-form Gibbs weights.
- `IsGibbsClusterWeight`, `isGibbsClusterWeight_pos`, `gibbsClusterWeightRec`,
  `isGibbsClusterWeight_gibbsClusterWeightRec`, `eq_gibbsClusterWeightRec_of_isGibbsClusterWeight`,
  `gibbsRecursion_satisfies_selectionEq`,
  `selectionFunctional_eq_gibbsSelectionFunctional_of_isGibbsClusterWeight`,
  `partitionFn_eq_gibbsPartitionFn_of_isGibbsClusterWeight`,
  `ensembleProb_eq_gibbsEnsembleProb_of_isGibbsClusterWeight`.
- `gibbs_mean_sum_eq`, `gibbs_meanClusterCount_div_N`,
  `meanClusterCount_div_N_eq_of_isGibbsClusterWeight`: exact finite-size mean distribution formula.
- `isGibbsClusterWeight_const`, `gibbsPartitionFn_const`, `partitionFn_const_eq`,
  `const_meanClusterCount_div_N`, `const_ensemble_meanClusterCount_div_N`,
  `gibbsPartitionFn_const_ratio_M`, `gibbsPartitionFn_const_ratio_N`, `constKernelMPD`,
  `hasSum_constKernelMPD`, `hasSum_constKernelMPD_mean`, `constContinuousMPD`,
  `integrableOn_constContinuousMPD`, `integrableOn_mul_constContinuousMPD`,
  `integral_constContinuousMPD`, `integral_mul_constContinuousMPD`,
  `tendsto_constKernelMPD_scaling`: constant-kernel discrete and continuous solutions.

## Source correspondence

All references are to `arXiv:2009.07017v1` (`arxiv.tex`):
- Chapter 5 (line 841): Eq. (49) (line 847), Eq. (51) (line 868), Eq. (52) (line 877), Eq. (54)
  (line 898), Eq. (55) (line 911).
- Chapter 5, §5.1 (line 943) & Table 3 (line 1132): Eq. (58) (line 949), Eq. (59) (line 960),
  Eqs. (60)–(61) (lines 971–977), repaired Eq. (62) (line 985), Eq. (63) (line 994).

## Formalization notes

- Formalization Notes 5 and 6 in `README.md` (`## Formalization Notes`): printed $n_k^* / k$ vs
  $n_k^* / N$ in Eq. (62) (line 986), and omitted $\log$ in constant-kernel $\beta$ in Eq. (60)
  (lines 971–974); counterexamples in `ContinuousLimit.lean`, repaired formulas proved here.
-/

public section

namespace Papers.arxiv_2009_07017

noncomputable section

open Finset MeasureTheory
open scoped Nat Topology

private lemma ite_of_pos {P : Prop} [Decidable P] {α : Sort*} (h : P) (a b : α) :
    ite P a b = a := ite_eq_left_iff.mpr fun hp ↦ absurd h hp

private lemma ite_of_not {P : Prop} [Decidable P] {α : Sort*} (h : ¬ P) (a b : α) :
    ite P a b = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma nat_ne_zero {n : ℕ} (hn : 0 < n) : (n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)

private lemma choose_succ_ratio_real {M N : ℕ} (hN : 1 ≤ N) (hNM : N < M) :
    ((M - 1).choose N : ℝ) * (N : ℝ) = ((M - 1).choose (N - 1) : ℝ) * ((M : ℝ) - (N : ℝ)) := by
  have h1 := Nat.choose_succ_right_eq (M - 1) (N - 1)
  rw [show N - 1 + 1 = N by omega, show M - 1 - (N - 1) = M - N by omega] at h1
  have hcast : ((M - 1).choose N : ℝ) * (N : ℝ) =
      ((M - 1).choose (N - 1) : ℝ) * ((M - N : ℕ) : ℝ) := by exact_mod_cast h1
  rwa [Nat.cast_sub (le_of_lt hNM)] at hcast

lemma feasible_sum_count_Icc {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (n : FeasibleDist M N) :
    ∑ i ∈ Icc 1 M, (n.1 i : ℝ) = (N : ℝ) := by
  exact_mod_cast (n.1.sum_of_support_subset (n.support_subset_Icc_one_M hN hNM)
    (fun _ c ↦ c) (fun _ _ ↦ rfl)).symm.trans n.sum_count

lemma feasible_sum_mass_Icc {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (n : FeasibleDist M N) :
    ∑ i ∈ Icc 1 M, (i : ℝ) * (n.1 i : ℝ) = (M : ℝ) := by
  exact_mod_cast (n.1.sum_of_support_subset (n.support_subset_Icc_one_M hN hNM)
    (fun i c ↦ i * c) (fun _ _ ↦ by simp)).symm.trans n.sum_mass

/-! ### Section 1: Gibbs Selection Functionals and Cluster Weight Recursion -/

/-- Product-form Gibbs selection functional $W(\mathbf{n}) = \prod_{i=1}^{M} w_i^{n_i}$. -/
def gibbsSelectionFunctional (w : ℕ → ℝ) (M : ℕ) (n : ℕ →₀ ℕ) : ℝ :=
  ∏ i ∈ Icc 1 M, w i ^ n i

lemma gibbsSelectionFunctional_def (w : ℕ → ℝ) (M : ℕ) (n : ℕ →₀ ℕ) :
    gibbsSelectionFunctional w M n = ∏ i ∈ Icc 1 M, w i ^ n i := by
  unfold gibbsSelectionFunctional; rfl

/-- Gibbs microcanonical partition function
$\Omega_{M,N} = \sum_{\mathbf{n} \in \mathcal{E}_{M,N}} \frac{N!}{\prod_i n_i!} W(\mathbf{n})$. -/
def gibbsPartitionFn (w : ℕ → ℝ) (M N : ℕ) : ℝ :=
  ∑ n ∈ ensembleFinset M N, (Finsupp.multinomial n.1 : ℝ) * gibbsSelectionFunctional w M n.1

lemma gibbsPartitionFn_def (w : ℕ → ℝ) (M N : ℕ) : gibbsPartitionFn w M N =
    ∑ n ∈ ensembleFinset M N, (Finsupp.multinomial n.1 : ℝ) * gibbsSelectionFunctional w M n.1 := by
  unfold gibbsPartitionFn; rfl

/-- Normalized Gibbs probability distribution
$P(\mathbf{n}) = \frac{N!}{\Omega_{M,N}} \prod_{i=1}^{M} \frac{w_i^{n_i}}{n_i!}$. -/
def gibbsEnsembleProb (w : ℕ → ℝ) (M N : ℕ) (n : FeasibleDist M N) : ℝ :=
  ((Finsupp.multinomial n.1 : ℝ) * gibbsSelectionFunctional w M n.1) / gibbsPartitionFn w M N

lemma gibbsEnsembleProb_def (w : ℕ → ℝ) (M N : ℕ) (n : FeasibleDist M N) :
    gibbsEnsembleProb w M N n =
      ((Finsupp.multinomial n.1 : ℝ) * gibbsSelectionFunctional w M n.1) /
        gibbsPartitionFn w M N := by
  unfold gibbsEnsembleProb; rfl

/-- Positivity of `gibbsSelectionFunctional w M n` when `w i > 0` for `1 ≤ i ≤ M`. -/
theorem gibbsSelectionFunctional_pos {w : ℕ → ℝ} {M : ℕ}
    (hw : ∀ i ∈ Icc 1 M, 0 < w i) (n : ℕ →₀ ℕ) : 0 < gibbsSelectionFunctional w M n := by
  rw [gibbsSelectionFunctional_def]; exact prod_pos fun i hi ↦ pow_pos (hw i hi) _

/-- Positivity of `gibbsPartitionFn w M N` for `1 ≤ N ≤ M` when `w i > 0` on `[1, M]`. -/
theorem gibbsPartitionFn_pos {w : ℕ → ℝ} {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (hw : ∀ i ∈ Icc 1 M, 0 < w i) : 0 < gibbsPartitionFn w M N := by
  obtain ⟨n₀⟩ := nonempty_feasibleDist hN hNM
  rw [gibbsPartitionFn_def]
  refine sum_pos (fun n _ ↦ mul_pos ?_ (gibbsSelectionFunctional_pos hw n.1))
    ⟨n₀, (mem_ensembleFinset_iff M N n₀).mpr trivial⟩
  exact Nat.cast_pos.mpr (by rw [Finsupp.multinomial_eq]; exact Nat.multinomial_pos _ _)

/-- Normalization `∑ n ∈ ensembleFinset M N, gibbsEnsembleProb w M N n = 1` whenever the partition
function is nonzero. -/
theorem sum_gibbsEnsembleProb_eq_one {w : ℕ → ℝ} {M N : ℕ} (hZ : gibbsPartitionFn w M N ≠ 0) :
    ∑ n ∈ ensembleFinset M N, gibbsEnsembleProb w M N n = 1 := by
  simp only [gibbsEnsembleProb_def, ← sum_div, ← gibbsPartitionFn_def, div_self hZ]

/-- Multiplicative stoichiometric balance for product-form weights under an admissible binary
merge `(a) + (b) → (a + b)` with `a + b ≤ M`. -/
theorem gibbsSelectionFunctional_merge_mul {w : ℕ → ℝ} {M a b : ℕ} {n' : ℕ →₀ ℕ}
    (hcm : CanMerge n' a b) (habM : a + b ≤ M) :
    gibbsSelectionFunctional w M n' * w (a + b) =
      gibbsSelectionFunctional w M (mergeDist n' a b) * (w a * w b) := by
  have hmerge := mergeDist_apply_int hcm
  rw [canMerge_iff] at hcm; rcases hcm with ⟨ha, hb, hab⟩
  set n := mergeDist n' a b
  have hpoint : ∀ i : ℕ, w i ^ n' i * (if i = a + b then w i else 1) =
      w i ^ n i * ((if i = a then w i else 1) * (if i = b then w i else 1)) := by
    intro i; have h0 := hmerge i
    by_cases hiab : i = a + b
    · have hia : i ≠ a := by omega
      have hib : i ≠ b := by omega
      rw [ite_of_pos hiab, ite_of_not hia, ite_of_not hib] at h0 ⊢
      rw [show n i = n' i + 1 by omega, pow_succ]; ring
    · rw [ite_of_not hiab] at h0 ⊢
      by_cases hia : i = a <;> by_cases hib : i = b
      · rw [ite_of_pos hia, ite_of_pos hib] at h0 ⊢
        rw [ite_of_pos (hia.symm.trans hib)] at hab
        rw [show n' i = n i + 2 by omega, pow_add, pow_two]; ring
      · rw [ite_of_pos hia, ite_of_not hib] at h0 ⊢
        rw [show n' i = n i + 1 by omega, pow_succ]; ring
      · rw [ite_of_not hia, ite_of_pos hib] at h0 ⊢
        rw [show n' i = n i + 1 by omega, pow_succ]; ring
      · rw [ite_of_not hia, ite_of_not hib] at h0 ⊢; rw [show n' i = n i by omega]; ring
  have hprod := prod_congr (rfl : Icc 1 M = Icc 1 M) fun i _ ↦ hpoint i
  simp only [prod_mul_distrib, prod_ite_eq', mem_Icc] at hprod
  have h1 : 1 ≤ a + b ∧ a + b ≤ M := ⟨by omega, habM⟩
  have h2 : 1 ≤ a ∧ a ≤ M := ⟨ha, by omega⟩
  have h3 : 1 ≤ b ∧ b ≤ M := ⟨hb, by omega⟩
  simpa only [gibbsSelectionFunctional_def, h1, h2, h3, and_self, ite_true] using hprod

/-- Stoichiometric ratio for product-form weights under `(a) + (b) → (a + b)`:
$W(\mathbf{n}') / W(\mathbf{n}) = w_a w_b / w_{a+b}$. -/
theorem gibbsSelectionFunctional_stoich_ratio {w : ℕ → ℝ} {M a b : ℕ} {n' : ℕ →₀ ℕ}
    (hcm : CanMerge n' a b) (habM : a + b ≤ M) (hw : ∀ i ∈ Icc 1 M, w i ≠ 0) :
    gibbsSelectionFunctional w M n' / gibbsSelectionFunctional w M (mergeDist n' a b) =
      (w a * w b) / w (a + b) := by
  have h' := hcm; rw [canMerge_iff] at h'
  have hab_ne : w (a + b) ≠ 0 := hw (a + b) (mem_Icc.mpr ⟨by omega, habM⟩)
  have hW_ne : gibbsSelectionFunctional w M (mergeDist n' a b) ≠ 0 := by
    rw [gibbsSelectionFunctional_def]
    exact prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero _ (hw i hi)
  rw [div_eq_div_iff hW_ne hab_ne]
  exact (gibbsSelectionFunctional_merge_mul hcm habM).trans (mul_comm _ _)

/-- Gibbs cluster-weight recursion: $w_1 = 1$ and
$w_i = \frac{1}{i - 1} \sum_{j=1}^{i-1} w_{i-j} w_j K_{i-j, j}$ for all $i \ge 2$. -/
def IsGibbsClusterWeight (K : AggKernel) (w : ℕ → ℝ) : Prop :=
  w 1 = 1 ∧ ∀ i : ℕ, 2 ≤ i →
    w i = (1 / ((i : ℝ) - 1)) * ∑ j ∈ Icc 1 (i - 1), w (i - j) * w j * K.rate (i - j) j

lemma isGibbsClusterWeight_def (K : AggKernel) (w : ℕ → ℝ) :
    IsGibbsClusterWeight K w ↔ w 1 = 1 ∧ ∀ i : ℕ, 2 ≤ i →
      w i = (1 / ((i : ℝ) - 1)) * ∑ j ∈ Icc 1 (i - 1), w (i - j) * w j * K.rate (i - j) j := by
  unfold IsGibbsClusterWeight; rfl

/-- Any sequence `w` solving the Gibbs cluster-weight recursion for a positive kernel `K` is
strictly positive for all cluster masses `i ≥ 1`. -/
theorem isGibbsClusterWeight_pos {K : AggKernel} {w : ℕ → ℝ} (hw : IsGibbsClusterWeight K w) :
    ∀ i : ℕ, 1 ≤ i → 0 < w i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases eq_or_lt_of_le hi with rfl | hi2
    · rw [hw.1]; exact zero_lt_one
    · rw [hw.2 i hi2]
      have h1i : (0 : ℝ) < (i : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr hi2; linarith
      refine mul_pos (one_div_pos.mpr h1i) (sum_pos (fun j hj ↦ ?_)
        ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
      obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
      exact mul_pos (mul_pos (ih (i - j) (by omega) (by omega)) (ih j (by omega) hj1))
        (K.pos (by omega) hj1)

/-- Canonical constructive solution of the Gibbs cluster-weight recursion (`IsGibbsClusterWeight K`)
by strong recursion on cluster mass `i` (`w 0 = 0`, `w 1 = 1`). -/
def gibbsClusterWeightRec (K : AggKernel) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (1 / (((n + 2 : ℕ) : ℝ) - 1)) *
      ∑ j ∈ (Icc 1 (n + 1)).attach,
        gibbsClusterWeightRec K ((n + 2) - j.1) * gibbsClusterWeightRec K j.1 *
          K.rate ((n + 2) - j.1) j.1
termination_by n => n
decreasing_by
  · have := (mem_Icc.mp j.2).1; omega
  · have := (mem_Icc.mp j.2).2; omega

@[simp] theorem gibbsClusterWeightRec_zero (K : AggKernel) :
    gibbsClusterWeightRec K 0 = 0 := by
  rw [gibbsClusterWeightRec]

@[simp] theorem gibbsClusterWeightRec_one (K : AggKernel) :
    gibbsClusterWeightRec K 1 = 1 := by
  rw [gibbsClusterWeightRec]

theorem gibbsClusterWeightRec_eq (K : AggKernel) {i : ℕ} (hi : 2 ≤ i) :
    gibbsClusterWeightRec K i = (1 / ((i : ℝ) - 1)) *
      ∑ j ∈ Icc 1 (i - 1), gibbsClusterWeightRec K (i - j) * gibbsClusterWeightRec K j *
        K.rate (i - j) j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [gibbsClusterWeightRec, show n + 2 - 1 = n + 1 by omega]
  congr 1
  exact sum_attach (Icc 1 (n + 1)) fun j ↦
    gibbsClusterWeightRec K (n + 2 - j) * gibbsClusterWeightRec K j * K.rate (n + 2 - j) j

/-- For every aggregation kernel `K`, `gibbsClusterWeightRec K` satisfies the Gibbs cluster-weight
recursion `IsGibbsClusterWeight K`. -/
theorem isGibbsClusterWeight_gibbsClusterWeightRec (K : AggKernel) :
    IsGibbsClusterWeight K (gibbsClusterWeightRec K) :=
  ⟨gibbsClusterWeightRec_one K, fun _ hi ↦ gibbsClusterWeightRec_eq K hi⟩

/-- Every solution of `IsGibbsClusterWeight K w` agrees with `gibbsClusterWeightRec K` for all
cluster masses `i ≥ 1`. -/
theorem eq_gibbsClusterWeightRec_of_isGibbsClusterWeight {K : AggKernel} {w : ℕ → ℝ}
    (hw : IsGibbsClusterWeight K w) :
    ∀ {i : ℕ}, 1 ≤ i → w i = gibbsClusterWeightRec K i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases eq_or_lt_of_le hi with rfl | hi2
    · rw [hw.1, gibbsClusterWeightRec_one]
    · rw [hw.2 i hi2, gibbsClusterWeightRec_eq K hi2]
      congr 1
      refine sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
      rw [ih (i - j) (by omega) (by omega), ih j (by omega) hj1]

/-- Every solution of the Gibbs cluster-weight recursion satisfies the selection-functional equation
for all feasible distributions $\mathbf{n} \in \mathcal{E}_{M,N}$ ($1 \le N < M$). -/
theorem gibbsRecursion_satisfies_selectionEq {K : AggKernel} {w : ℕ → ℝ}
    (hw_rec : IsGibbsClusterWeight K w) {M N : ℕ} (hN : 1 ≤ N) (hNM : N < M)
    (n : FeasibleDist M N) :
    ∑ i ∈ Icc 2 M, ((n.1 i : ℝ) / ((M : ℝ) - (N : ℝ))) *
      ∑ j ∈ Icc 1 (i - 1), (w (i - j) * w j / w i) * K.rate (i - j) j = 1 := by
  have hw_pos := isGibbsClusterWeight_pos hw_rec
  have hMN_ne : (M : ℝ) - (N : ℝ) ≠ 0 := by
    have : (N : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hNM; linarith
  have hinner : ∀ i ∈ Icc 2 M,
      ∑ j ∈ Icc 1 (i - 1), (w (i - j) * w j / w i) * K.rate (i - j) j = (i : ℝ) - 1 := by
    intro i hi; have hi2 : 2 ≤ i := (mem_Icc.mp hi).1
    have hi1_ne : (i : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr hi2; linarith
    have hsum : ∑ j ∈ Icc 1 (i - 1), w (i - j) * w j * K.rate (i - j) j = w i * ((i : ℝ) - 1) := by
      rw [hw_rec.2 i hi2]; field_simp [hi1_ne]
    simp_rw [div_mul_eq_mul_div, ← sum_div, hsum]; field_simp [(hw_pos i (by omega)).ne']
  rw [sum_congr rfl fun i hi ↦ by rw [hinner i hi]]
  have hIcc : Icc 1 M = insert 1 (Icc 2 M) := by ext k; simp only [mem_Icc, mem_insert]; omega
  have hsplit : ∑ i ∈ Icc 2 M, (n.1 i : ℝ) * ((i : ℝ) - 1) = (M : ℝ) - (N : ℝ) := by
    have hall : ∑ i ∈ Icc 1 M, (n.1 i : ℝ) * ((i : ℝ) - 1) = (M : ℝ) - (N : ℝ) := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib, mul_comm (n.1 _ : ℝ) (_ : ℝ),
        feasible_sum_mass_Icc hN (le_of_lt hNM) n, feasible_sum_count_Icc hN (le_of_lt hNM) n]
    rw [hIcc, sum_insert (by simp)] at hall
    simp only [Nat.cast_one, sub_self, mul_zero, zero_add] at hall; exact hall
  simp_rw [div_mul_eq_mul_div, ← sum_div, hsplit]; exact div_self hMN_ne

/-- Whenever `w` solves the Gibbs cluster-weight recursion for `K`, the recursive selection
functional equals the product-form Gibbs selection functional $W(\mathbf{n}) = \prod_i w_i^{n_i}$
on every feasible distribution in $\mathcal{E}_{M, M - g}$ ($g < M$). -/
theorem selectionFunctional_eq_gibbsSelectionFunctional_of_isGibbsClusterWeight
    {K : AggKernel} {w : ℕ → ℝ} (hw : IsGibbsClusterWeight K w) :
    ∀ {M g : ℕ}, g < M → ∀ n : FeasibleDist M (M - g),
      selectionFunctional K M g n.1 = gibbsSelectionFunctional w M n.1 := by
  intro M g hg
  induction g with
  | zero =>
    intro n
    have hmem : n ∈ ({monomerDist M} : Finset (FeasibleDist M M)) := by
      rw [← ensembleFinset_self_eq_singleton M]; exact (mem_ensembleFinset_iff M M n).mpr trivial
    have hn : n.1 = Finsupp.single 1 M := by
      have hmn : n = monomerDist M := Finset.mem_singleton.mp (by simpa using hmem)
      rw [hmn, monomerDist_val]
    rw [selectionFunctional_zero, hn, gibbsSelectionFunctional_def]
    symm; refine Finset.prod_eq_one fun i _ ↦ ?_
    rcases eq_or_ne i 1 with rfl | hi1
    · simp [hw.1]
    · rw [Finsupp.single_apply, ite_of_not hi1.symm, pow_zero]
  | succ g ih =>
    intro n
    let N := M - (g + 1)
    have hN : 1 ≤ N := by omega
    have hNM : N ≤ M := by omega
    have hMg : M - g = N + 1 := by omega
    have hw_pos := isGibbsClusterWeight_pos hw
    have hw_ne : ∀ i ∈ Icc 1 M, w i ≠ 0 := fun i hi ↦ (hw_pos i (mem_Icc.mp hi).1).ne'
    have hinner : ∀ i ∈ Icc 2 M, (n.1 i : ℝ) * ∑ j ∈ Icc 1 (i - 1),
        K.rate (i - j) j * selectionFunctional K M g (unmerge n.1 (i - j) j) =
        gibbsSelectionFunctional w M n.1 * ((n.1 i : ℝ) * ((i : ℝ) - 1)) := fun i hi ↦ by
      obtain ⟨hi2, hiM⟩ := mem_Icc.mp hi
      rcases Nat.eq_zero_or_pos (n.1 i) with hni0 | hni_pos
      · simp [hni0]
      · have hsum_j : ∑ j ∈ Icc 1 (i - 1), K.rate (i - j) j *
            selectionFunctional K M g (unmerge n.1 (i - j) j) =
            gibbsSelectionFunctional w M n.1 * ((i : ℝ) - 1) := by
          have hterm : ∀ j ∈ Icc 1 (i - 1), K.rate (i - j) j *
              selectionFunctional K M g (unmerge n.1 (i - j) j) =
              gibbsSelectionFunctional w M n.1 *
                (w (i - j) * w j / w i * K.rate (i - j) j) := fun j hj ↦ by
            obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
            have hab : (i - j) + j = i := Nat.sub_add_cancel (by omega)
            obtain ⟨hfeas, hcm, hmerge⟩ := unmerge_properties n (by omega) hj1 (hab.symm ▸ hni_pos)
            have hfeas' : (unmerge n.1 (i - j) j) 0 = 0 ∧
                (unmerge n.1 (i - j) j).sum (fun _ c ↦ c) = M - g ∧
                (unmerge n.1 (i - j) j).sum (fun k c ↦ k * c) = M := by
              rw [hMg]; exact hfeas
            have hW_sub := ih (by omega) ⟨unmerge n.1 (i - j) j, hfeas'⟩
            dsimp only at hW_sub
            have hratio := gibbsSelectionFunctional_stoich_ratio (w := w) hcm (hab.symm ▸ hiM) hw_ne
            rw [hmerge, hab, div_eq_iff (gibbsSelectionFunctional_pos
              (fun k hk ↦ hw_pos k (mem_Icc.mp hk).1) n.1).ne'] at hratio
            rw [hW_sub, hratio]; ring
          rw [sum_congr rfl hterm, ← mul_sum]; congr 1
          have hi1_ne : (i : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr hi2; linarith
          have hsum_w : ∑ j ∈ Icc 1 (i - 1), w (i - j) * w j * K.rate (i - j) j =
              w i * ((i : ℝ) - 1) := by
            rw [hw.2 i hi2]; field_simp [hi1_ne]
          simp_rw [div_mul_eq_mul_div, ← sum_div, hsum_w]
          field_simp [(hw_pos i (by omega)).ne']
        rw [hsum_j]; ring
    rw [selectionFunctional_succ, sum_congr rfl hinner, ← mul_sum]
    have hsplit : ∑ i ∈ Icc 2 M, (n.1 i : ℝ) * ((i : ℝ) - 1) = (g : ℝ) + 1 := by
      have hIcc : Icc 1 M = insert 1 (Icc 2 M) := by ext k; simp only [mem_Icc, mem_insert]; omega
      have hall : ∑ i ∈ Icc 1 M, (n.1 i : ℝ) * ((i : ℝ) - 1) = (M : ℝ) - (N : ℝ) := by
        simp_rw [mul_sub, mul_one, sum_sub_distrib, mul_comm (n.1 _ : ℝ) (_ : ℝ),
          feasible_sum_mass_Icc hN hNM n, feasible_sum_count_Icc hN hNM n]
      rw [hIcc, sum_insert (by simp)] at hall
      simp only [Nat.cast_one, sub_self, mul_zero, zero_add] at hall
      have hMN : (M : ℝ) - (N : ℝ) = (g : ℝ) + 1 := by
        have : M = N + (g + 1) := by omega
        rw [this]; push_cast; ring
      linarith
    rw [hsplit]
    have hg1 : (g : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hg1]

/-- Exact equality of `partitionFn` and `gibbsPartitionFn` whenever `w` solves
`IsGibbsClusterWeight K w`. -/
theorem partitionFn_eq_gibbsPartitionFn_of_isGibbsClusterWeight
    {K : AggKernel} {w : ℕ → ℝ} (hw : IsGibbsClusterWeight K w)
    {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    partitionFn K M N = gibbsPartitionFn w M N := by
  rw [partitionFn_def, gibbsPartitionFn_def]
  refine sum_congr rfl fun n _ ↦ ?_
  have hW := selectionFunctional_eq_gibbsSelectionFunctional_of_isGibbsClusterWeight hw
    (by omega : M - N < M) ⟨n.1, n.2.1, by rw [Nat.sub_sub_self hNM]; exact n.2.2.1, n.2.2.2⟩
  rw [multiplicity_def, hW]

/-- Exact equality of master-equation `ensembleProb` and `gibbsEnsembleProb` whenever `w` solves
`IsGibbsClusterWeight K w`. -/
theorem ensembleProb_eq_gibbsEnsembleProb_of_isGibbsClusterWeight
    {K : AggKernel} {w : ℕ → ℝ} (hw : IsGibbsClusterWeight K w)
    {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (n : FeasibleDist M N) :
    ensembleProb K M N n = gibbsEnsembleProb w M N n := by
  rw [← thermoProb_eq_ensembleProb K hN hNM n, thermoProb_def, gibbsEnsembleProb_def,
    partitionFn_eq_gibbsPartitionFn_of_isGibbsClusterWeight hw hN hNM, multiplicity_def]
  have hW := selectionFunctional_eq_gibbsSelectionFunctional_of_isGibbsClusterWeight hw
    (by omega : M - N < M) ⟨n.1, n.2.1, by rw [Nat.sub_sub_self hNM]; exact n.2.2.1, n.2.2.2⟩
  rw [hW]

private lemma nat_mul_multinomial_sub_single {f : ℕ →₀ ℕ} {N k : ℕ}
    (hsum : f.sum (fun _ c ↦ c) = N) (hk : 1 ≤ f k) :
    f k * f.multinomial = N * (finsuppSub f (Finsupp.single k 1)).multinomial := by
  set f' := finsuppSub f (Finsupp.single k 1)
  have hf'_apply : ∀ i : ℕ, f' i = f i - if i = k then 1 else 0 := fun i ↦ by
    simp [f', finsuppSub_apply, Finsupp.single_apply, eq_comm]
  have hsupp' : f'.support ⊆ f.support := fun i hi ↦ by
    rw [Finsupp.mem_support_iff] at hi ⊢; rw [hf'_apply] at hi; split_ifs at hi <;> omega
  have hk_mem : k ∈ f.support := Finsupp.mem_support_iff.mpr (by omega)
  have hsum_s' : ∑ i ∈ f.support, f' i = N - 1 := by
    rw [← add_sum_erase _ _ hk_mem, hf'_apply k]; simp only [ite_true]
    have herase : ∑ i ∈ f.support.erase k, f' i = ∑ i ∈ f.support.erase k, f i :=
      sum_congr rfl fun i hi ↦ by have hne : i ≠ k := (mem_erase.mp hi).1; simp [hf'_apply, hne]
    rw [herase]; have hN : ∑ i ∈ f.support, f i = N := hsum
    rw [← add_sum_erase _ _ hk_mem] at hN; omega
  have hprod_s : ∏ i ∈ f.support, (f i)! = f k * ∏ i ∈ f.support, (f' i)! := by
    rw [← mul_prod_erase _ _ hk_mem, ← mul_prod_erase _ (fun i ↦ (f' i)!) hk_mem, hf'_apply k]
    simp only [ite_true]
    have herase : ∏ i ∈ f.support.erase k, (f' i)! = ∏ i ∈ f.support.erase k, (f i)! :=
      prod_congr rfl fun i hi ↦ by have hne : i ≠ k := (mem_erase.mp hi).1; simp [hf'_apply, hne]
    rw [herase, ← mul_assoc, Nat.mul_factorial_pred (by omega : f k ≠ 0)]
  rw [Finsupp.multinomial_eq_of_support_subset (Finset.Subset.refl _),
    Finsupp.multinomial_eq_of_support_subset hsupp']
  have hs1 : ∑ i ∈ f.support, (⇑f) i = N := hsum
  have hs2 : ∑ i ∈ f.support, (⇑f') i = N - 1 := hsum_s'
  have hN1 : 1 ≤ N := by rw [← hs1]; exact sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨k, hk_mem, hk⟩
  have hspec1 := Nat.multinomial_spec f.support f
  have hspec2 := Nat.multinomial_spec f.support f'
  rw [hs1, hprod_s] at hspec1; rw [hs2] at hspec2
  rw [show N = (N - 1) + 1 by omega, Nat.factorial_succ] at hspec1
  apply Nat.mul_left_cancel (Nat.prod_factorial_pos _ _)
  calc (∏ i ∈ f.support, (f' i)!) * (f k * Nat.multinomial f.support f)
      = f k * (∏ i ∈ f.support, (f' i)!) * Nat.multinomial f.support f := by ring
    _ = ((N - 1) + 1) * ((∏ i ∈ f.support, (f' i)!) * Nat.multinomial f.support f') := by
        rw [hspec1, hspec2]
    _ = (∏ i ∈ f.support, (f' i)!) * (N * Nat.multinomial f.support f') := by
        rw [show N - 1 + 1 = N by omega]; ring

/-- Exact finite-size Gibbs unnormalized mean identity: for all
$1 \le N \le M$ and $1 \le k \le M - N + 1$,
$\sum_{\mathbf{n} \in \mathcal{E}_{M,N}} n_k \frac{N!}{\prod_i n_i!} W(\mathbf{n}) =
N w_k \Omega_{M-k, N-1}$. -/
theorem gibbs_mean_sum_eq (w : ℕ → ℝ) {M N k : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (hk1 : 1 ≤ k) (hkM : k ≤ M - N + 1) :
    ∑ n ∈ ensembleFinset M N,
      (n.1 k : ℝ) * ((Finsupp.multinomial n.1 : ℝ) * gibbsSelectionFunctional w M n.1) =
    (N : ℝ) * w k * gibbsPartitionFn w (M - k) (N - 1) := by
  have hk_le_M : k ≤ M := by omega
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [ensembleFinset_one_eq hNM, sum_singleton, Nat.sub_self, Nat.cast_one, one_mul,
      singleClusterDist_val]
    rcases eq_or_lt_of_le hk_le_M with rfl | hlt
    · have hsupp_s : (Finsupp.single k 1).support = {k} := by ext x; simp [eq_comm]
      have hmult1 : ((Finsupp.single k 1).multinomial : ℝ) = 1 := by
        rw [Finsupp.multinomial_eq, hsupp_s, Nat.multinomial_singleton, Nat.cast_one]
      have hW1 : gibbsSelectionFunctional w k (Finsupp.single k 1) = w k := by
        rw [gibbsSelectionFunctional_def,
          ← mul_prod_erase (Icc 1 k) _ (mem_Icc.mpr ⟨hk1, le_rfl⟩),
          Finsupp.single_eq_same, pow_one]
        have herase : ∏ i ∈ (Icc 1 k).erase k, w i ^ (Finsupp.single k 1) i = 1 :=
          prod_eq_one fun i hi ↦ by
            rw [Finsupp.single_eq_of_ne (mem_erase.mp hi).1, pow_zero]
        rw [herase, mul_one]
      have hemp0 : ensembleFinset 0 0 = {⟨0, rfl, rfl, rfl⟩} := by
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
      have hmult0 : ((0 : ℕ →₀ ℕ).multinomial : ℝ) = 1 := by rw [Finsupp.multinomial_eq]; simp
      have hW0 : gibbsSelectionFunctional w 0 0 = 1 := by
        rw [gibbsSelectionFunctional_def]; exact prod_eq_one fun _ _ ↦ pow_zero _
      rw [Finsupp.single_eq_same, hmult1, hW1, gibbsPartitionFn_def, Nat.sub_self, hemp0,
        sum_singleton]
      simp only [hmult0, hW0, Nat.cast_one, mul_one, one_mul]
    · have hemp : ensembleFinset (M - k) 0 = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro m _
        have hzero : m.1 = 0 := Finsupp.ext fun i ↦ by
          by_contra hne
          have hle : m.1 i ≤ m.1.sum (fun _ c ↦ c) :=
            Finset.single_le_sum (f := fun j ↦ m.1 j) (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hne)
          exact hne (Nat.le_zero.mp (hle.trans_eq m.sum_count))
        have hm := m.sum_mass; rw [hzero] at hm; simp at hm; omega
      rw [Finsupp.single_eq_of_ne hlt.ne, gibbsPartitionFn_def, hemp, sum_empty]; simp
  · have hrestrict :
        (∑ n ∈ ensembleFinset M N,
          (n.1 k : ℝ) * ((Finsupp.multinomial n.1 : ℝ) * gibbsSelectionFunctional w M n.1)) =
        ∑ n ∈ (ensembleFinset M N).filter (fun n ↦ 1 ≤ n.1 k),
          (n.1 k : ℝ) * ((Finsupp.multinomial n.1 : ℝ) * gibbsSelectionFunctional w M n.1) := by
      rw [sum_filter]; refine sum_congr rfl fun n _ ↦ ?_
      by_cases hk : 1 ≤ n.1 k
      · rw [ite_of_pos hk]
      · rw [ite_of_not hk, show n.1 k = 0 by omega]; simp
    have hsub_props : ∀ n : FeasibleDist M N, 1 ≤ n.1 k →
        (finsuppSub n.1 (Finsupp.single k 1)).sum (fun _ c ↦ c) = N - 1 ∧
        (finsuppSub n.1 (Finsupp.single k 1)).sum (fun i c ↦ i * c) = M - k := by
      intro n hk_pos; set f' := finsuppSub n.1 (Finsupp.single k 1)
      have hk_mem : k ∈ n.1.support := Finsupp.mem_support_iff.mpr (by omega)
      have hsupp' : f'.support ⊆ n.1.support := fun i hi ↦ by
        rw [Finsupp.mem_support_iff] at hi ⊢; simp only [f', finsuppSub_apply,
          Finsupp.single_apply] at hi; split_ifs at hi <;> omega
      refine ⟨?_, ?_⟩
      · rw [f'.sum_of_support_subset hsupp' (fun _ c ↦ c) (fun _ _ ↦ rfl),
          ← add_sum_erase _ _ hk_mem, finsuppSub_apply, Finsupp.single_eq_same]
        have herase : ∑ i ∈ n.1.support.erase k, f' i = ∑ i ∈ n.1.support.erase k, n.1 i :=
          sum_congr rfl fun i hi ↦ by
            have hne : i ≠ k := (mem_erase.mp hi).1; simp [f', finsuppSub_apply, hne]
        rw [herase]; have hc := n.sum_count; rw [Finsupp.sum, ← add_sum_erase _ _ hk_mem] at hc
        omega
      · rw [f'.sum_of_support_subset hsupp' (fun i c ↦ i * c) (fun _ _ ↦ by simp),
          ← add_sum_erase _ _ hk_mem, finsuppSub_apply, Finsupp.single_eq_same]
        have herase : ∑ i ∈ n.1.support.erase k, i * f' i = ∑ i ∈ n.1.support.erase k, i * n.1 i :=
          sum_congr rfl fun i hi ↦ by
            have hne : i ≠ k := (mem_erase.mp hi).1; simp [f', finsuppSub_apply, hne]
        rw [herase]; have hm := n.sum_mass; rw [Finsupp.sum, ← add_sum_erase _ _ hk_mem] at hm
        have hk_le_kn : k ≤ k * n.1 k := Nat.le_mul_of_pos_right k (by omega)
        rw [Nat.mul_sub_left_distrib, mul_one]; omega
    obtain ⟨m₀⟩ := nonempty_feasibleDist (by omega : 1 ≤ N - 1) (by omega : N - 1 ≤ M - k)
    have hsc : (Finsupp.single k 1).sum (fun _ c ↦ c) = 1 := Finsupp.sum_single_index rfl
    have hsm : (Finsupp.single k 1).sum (fun i c ↦ i * c) = k * 1 :=
      Finsupp.sum_single_index (mul_zero k)
    rw [hrestrict, gibbsPartitionFn_def, mul_sum]
    refine sum_nbij'
      (fun n ↦ if hk_pos : 1 ≤ n.1 k then
        ⟨finsuppSub n.1 (Finsupp.single k 1),
          ⟨by simp [finsuppSub_apply, n.apply_zero], (hsub_props n hk_pos).1,
            (hsub_props n hk_pos).2⟩⟩
        else m₀)
      (fun m ↦ ⟨m.1 + Finsupp.single k 1,
        ⟨by rw [Finsupp.coe_add, Pi.add_apply, m.apply_zero,
            Finsupp.single_eq_of_ne (Ne.symm (by omega : k ≠ 0))]; rfl,
         by have hadd : (m.1 + Finsupp.single k 1).sum (fun _ c ↦ c) =
                m.1.sum (fun _ c ↦ c) + (Finsupp.single k 1).sum (fun _ c ↦ c) :=
              Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
            rw [hadd, m.sum_count, hsc]; omega,
         by have hadd : (m.1 + Finsupp.single k 1).sum (fun i c ↦ i * c) =
                m.1.sum (fun i c ↦ i * c) + (Finsupp.single k 1).sum (fun i c ↦ i * c) :=
              Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun i b₁ b₂ ↦ Nat.mul_add i b₁ b₂)
            rw [hadd, m.sum_mass, hsm, mul_one]; omega⟩⟩)
      (fun _ _ ↦ (mem_ensembleFinset_iff _ _ _).mpr trivial)
      (fun _ _ ↦ mem_filter.mpr ⟨(mem_ensembleFinset_iff _ _ _).mpr trivial, by simp⟩)
      (fun n hn ↦ by
        have hk_pos : 1 ≤ n.1 k := (mem_filter.mp hn).2
        rw [dite_eq_left_of_eq_true (eq_true hk_pos)]
        refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
        simp only [finsuppSub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        split_ifs with h <;> subst_vars <;> omega)
      (fun m _ ↦ by
        have hk_pos : 1 ≤ ((m.1 + Finsupp.single k 1 : ℕ →₀ ℕ) k) := by simp
        rw [dite_eq_left_of_eq_true (eq_true hk_pos)]
        refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
        simp only [finsuppSub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        split_ifs with h <;> subst_vars <;> omega)
      (fun n hn ↦ by
        have hk_pos : 1 ≤ n.1 k := (mem_filter.mp hn).2
        rw [dite_eq_left_of_eq_true (eq_true hk_pos)]
        set f' := finsuppSub n.1 (Finsupp.single k 1)
        have hmult : (n.1 k : ℝ) * (n.1.multinomial : ℝ) = (N : ℝ) * (f'.multinomial : ℝ) := by
          exact_mod_cast nat_mul_multinomial_sub_single n.sum_count hk_pos
        obtain ⟨_, hm'⟩ := hsub_props n hk_pos
        have hf'_supp : f'.support ⊆ Icc 1 (M - k) := fun i hi ↦ by
          have hne : f' i ≠ 0 := Finsupp.mem_support_iff.mp hi
          have hi0 : i ≠ 0 := fun h0 ↦ by simp [f', finsuppSub_apply, h0, n.apply_zero] at hne
          have hle : i ≤ f'.sum (fun j c ↦ j * c) :=
            (Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero hne)).trans
              (Finset.single_le_sum (f := fun j ↦ j * f' j) (fun _ _ ↦ Nat.zero_le _) hi)
          exact mem_Icc.mpr ⟨by omega, hm' ▸ hle⟩
        have hW_eq : gibbsSelectionFunctional w M n.1 =
            w k * gibbsSelectionFunctional w (M - k) f' := by
          have hsub : Icc 1 (M - k) ⊆ Icc 1 M := Icc_subset_Icc_right (by omega)
          have hW_f' : gibbsSelectionFunctional w (M - k) f' = gibbsSelectionFunctional w M f' := by
            simp only [gibbsSelectionFunctional_def]
            refine prod_subset hsub fun i _ hnot ↦ ?_
            rw [Finsupp.notMem_support_iff.mp fun hs ↦ hnot (hf'_supp hs), pow_zero]
          rw [hW_f', gibbsSelectionFunctional_def, gibbsSelectionFunctional_def,
            ← mul_prod_erase (Icc 1 M) (fun i ↦ w i ^ n.1 i) (mem_Icc.mpr ⟨hk1, hk_le_M⟩),
            ← mul_prod_erase (Icc 1 M) (fun i ↦ w i ^ f' i) (mem_Icc.mpr ⟨hk1, hk_le_M⟩)]
          have hk_eq : n.1 k = f' k + 1 := by
            simp only [f', finsuppSub_apply, Finsupp.single_eq_same]; omega
          have herase :
              ∏ i ∈ (Icc 1 M).erase k, w i ^ n.1 i = ∏ i ∈ (Icc 1 M).erase k, w i ^ f' i :=
            prod_congr rfl fun i hi ↦ by
              have hne : i ≠ k := (mem_erase.mp hi).1; simp [f', finsuppSub_apply, hne]
          rw [hk_eq, pow_succ', herase]; ring
        rw [← mul_assoc, hmult, hW_eq]; ring)

/-- Exact finite-size Gibbs normalized mean distribution:
$\langle n_k \rangle / N = w_k \Omega_{M-k, N-1} / \Omega_{M,N}$. -/
theorem gibbs_meanClusterCount_div_N (w : ℕ → ℝ) {M N k : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (hk1 : 1 ≤ k) (hkM : k ≤ M - N + 1) :
    (∑ n ∈ ensembleFinset M N, (n.1 k : ℝ) * gibbsEnsembleProb w M N n) / (N : ℝ) =
      w k * (gibbsPartitionFn w (M - k) (N - 1) / gibbsPartitionFn w M N) := by
  simp only [gibbsEnsembleProb_def, mul_div_assoc', ← sum_div, gibbs_mean_sum_eq w hN hNM hk1 hkM]
  field_simp [nat_ne_zero (by omega : 0 < N)]

/-- Exact finite-size mean cluster count ratio for any kernel `K` solving
`IsGibbsClusterWeight K w` (combining the master-equation definition `meanClusterCount` with
the finite-size Gibbs mean identity). -/
theorem meanClusterCount_div_N_eq_of_isGibbsClusterWeight {K : AggKernel} {w : ℕ → ℝ}
    (hw : IsGibbsClusterWeight K w) {M N k : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (hk1 : 1 ≤ k) (hkM : k ≤ M - N + 1) :
    meanClusterCount K M N k / (N : ℝ) =
      w k * (gibbsPartitionFn w (M - k) (N - 1) / gibbsPartitionFn w M N) := by
  rw [meanClusterCount_def, sum_congr rfl fun n _ ↦ by
    rw [ensembleProb_eq_gibbsEnsembleProb_of_isGibbsClusterWeight hw hN hNM n]]
  exact gibbs_meanClusterCount_div_N w hN hNM hk1 hkM

/-! ### Section 2: Constant Kernel ($K_{i,j} = 1$) -/

/-- Unit cluster weights $w_i = 1$ solve the Gibbs recursion for the constant kernel
$K_{i,j} = 1$. -/
theorem isGibbsClusterWeight_const : IsGibbsClusterWeight AggKernel.const (fun _ ↦ 1) := by
  refine ⟨rfl, fun i hi ↦ ?_⟩
  have hi1_ne : (i : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr hi; linarith
  simp only [AggKernel.const_rate, mul_one, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  field_simp [hi1_ne]

private lemma hockey_stick_range (d m : ℕ) :
    ∑ i ∈ range d, (i + m).choose m = (d + m).choose (m + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih, show d + 1 + m = (d + m) + 1 by omega, Nat.choose_succ_succ, add_comm]

private lemma hockey_stick_Icc (d m : ℕ) :
    ∑ k ∈ Icc 1 d, (d + m - k).choose m = (d + m).choose (m + 1) := by
  rw [← hockey_stick_range]
  refine sum_nbij' (fun k ↦ d - k) (fun i ↦ d - i)
    (fun k hk ↦ mem_range.mpr (by have := mem_Icc.mp hk; omega))
    (fun i hi ↦ mem_Icc.mpr ⟨by have := mem_range.mp hi; omega, by omega⟩)
    (fun k hk ↦ by have := mem_Icc.mp hk; omega)
    (fun i hi ↦ by have := mem_range.mp hi; omega)
    fun k hk ↦ by have := mem_Icc.mp hk; congr 1; omega

/-- Exact unbiased partition function for the constant kernel:
$\Omega_{M,N} = \binom{M-1}{N-1}$ for all $1 \le N \le M$. -/
theorem gibbsPartitionFn_const {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    gibbsPartitionFn (fun _ ↦ 1) M N = ((M - 1).choose (N - 1) : ℝ) := by
  have hw1 : ∀ M' f, gibbsSelectionFunctional (fun _ ↦ 1) M' f = 1 := fun M' f ↦ by
    rw [gibbsSelectionFunctional_def]; exact prod_eq_one fun _ _ ↦ one_pow _
  induction N generalizing M with
  | zero => omega
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [zero_add, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
      have hsupp_s : (Finsupp.single M 1).support = {M} := by ext x; simp [eq_comm]
      rw [gibbsPartitionFn_def, ensembleFinset_one_eq hNM, sum_singleton, hw1, mul_one,
        singleClusterDist_val, Finsupp.multinomial_eq, hsupp_s, Nat.multinomial_singleton,
        Nat.cast_one]
    · have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := nat_ne_zero (by omega)
      have hinner : ∀ n : FeasibleDist M (N + 1),
          ∑ k ∈ Icc 1 (M - N), (n.1 k : ℝ) *
            ((n.1.multinomial : ℝ) * gibbsSelectionFunctional (fun _ ↦ 1) M n.1) =
          ((N + 1 : ℕ) : ℝ) *
            ((n.1.multinomial : ℝ) * gibbsSelectionFunctional (fun _ ↦ 1) M n.1) := by
        intro n
        have hsupp := n.support_subset_Icc
        have hsupp' : n.1.support ⊆ Icc 1 (M - N) := fun i hi ↦ by
          have := mem_Icc.mp (hsupp hi); exact mem_Icc.mpr ⟨by omega, by omega⟩
        have hsum_n : ∑ k ∈ Icc 1 (M - N), (n.1 k : ℝ) = ((N + 1 : ℕ) : ℝ) := by
          exact_mod_cast (n.1.sum_of_support_subset hsupp' (fun _ c ↦ c)
            (fun _ _ ↦ rfl)).symm.trans n.sum_count
        rw [← sum_mul, hsum_n]
      have hmid : ∑ k ∈ Icc 1 (M - N), ∑ n ∈ ensembleFinset M (N + 1),
          (n.1 k : ℝ) * ((n.1.multinomial : ℝ) * gibbsSelectionFunctional (fun _ ↦ 1) M n.1) =
          ∑ k ∈ Icc 1 (M - N), ((N + 1 : ℕ) : ℝ) * 1 * gibbsPartitionFn (fun _ ↦ 1) (M - k) N :=
        sum_congr rfl fun k hk ↦
          gibbs_mean_sum_eq (fun _ ↦ 1) (by omega) hNM (mem_Icc.mp hk).1
            (by have := (mem_Icc.mp hk).2; omega)
      rw [@Finset.sum_comm _ _ _ _ (Icc 1 (M - N)) (ensembleFinset M (N + 1))] at hmid
      simp_rw [hinner, ← mul_sum, ← gibbsPartitionFn_def, mul_one] at hmid
      have hih_sum : ∑ k ∈ Icc 1 (M - N), gibbsPartitionFn (fun _ ↦ 1) (M - k) N =
          ((M - 1).choose N : ℝ) := by
        rw [sum_congr rfl fun k hk ↦ ih (by omega) (by have := (mem_Icc.mp hk).2; omega)]
        norm_cast
        have hhs := hockey_stick_Icc (M - N) (N - 1)
        rw [show M - N + (N - 1) = M - 1 by omega, show (N - 1) + 1 = N by omega] at hhs
        rw [← hhs]; refine sum_congr rfl fun k hk ↦ ?_
        have := (mem_Icc.mp hk).2; congr 1; omega
      rw [hih_sum] at hmid
      have hres := mul_left_cancel₀ hN1_ne hmid
      rwa [Nat.add_sub_cancel]

/-- Exact unbiased partition function `partitionFn AggKernel.const M N = (M - 1).choose (N - 1)`.
-/
theorem partitionFn_const_eq {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    partitionFn AggKernel.const M N = ((M - 1).choose (N - 1) : ℝ) := by
  rw [partitionFn_eq_gibbsPartitionFn_of_isGibbsClusterWeight isGibbsClusterWeight_const hN hNM,
    gibbsPartitionFn_const hN hNM]

/-- Exact finite-size Gibbs mean distribution for the constant kernel:
$\langle n_k \rangle / N = \binom{M - k - 1}{N - 2} / \binom{M - 1}{N - 1}$. -/
theorem const_meanClusterCount_div_N {M N k : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hk1 : 1 ≤ k) (hkM : k ≤ M - N + 1) :
    (∑ n ∈ ensembleFinset M N, (n.1 k : ℝ) * gibbsEnsembleProb (fun _ ↦ 1) M N n) / (N : ℝ) =
      ((M - k - 1).choose (N - 2) : ℝ) / ((M - 1).choose (N - 1) : ℝ) := by
  rw [gibbs_meanClusterCount_div_N (fun _ ↦ 1) (by omega) hNM hk1 hkM, one_mul,
    gibbsPartitionFn_const (by omega : 1 ≤ N - 1) (by omega : N - 1 ≤ M - k),
    gibbsPartitionFn_const (by omega : 1 ≤ N) hNM, show N - 1 - 1 = N - 2 by omega]

/-- Exact master-equation finite-size mean distribution for the constant kernel:
`meanClusterCount AggKernel.const M N k / N = choose(M - k - 1, N - 2) / choose(M - 1, N - 1)`. -/
theorem const_ensemble_meanClusterCount_div_N {M N k : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hk1 : 1 ≤ k) (hkM : k ≤ M - N + 1) :
    meanClusterCount AggKernel.const M N k / (N : ℝ) =
      ((M - k - 1).choose (N - 2) : ℝ) / ((M - 1).choose (N - 1) : ℝ) := by
  rw [meanClusterCount_div_N_eq_of_isGibbsClusterWeight isGibbsClusterWeight_const
      (by omega) hNM hk1 hkM,
    one_mul, gibbsPartitionFn_const (by omega : 1 ≤ N - 1) (by omega : N - 1 ≤ M - k),
    gibbsPartitionFn_const (by omega : 1 ≤ N) hNM, show N - 1 - 1 = N - 2 by omega]

/-- Discrete partition ratio in $M$ for the constant kernel:
$\Omega_{M+1,N} / \Omega_{M,N} = M / (M - N + 1)$. -/
theorem gibbsPartitionFn_const_ratio_M {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    gibbsPartitionFn (fun _ ↦ 1) (M + 1) N / gibbsPartitionFn (fun _ ↦ 1) M N =
      (M : ℝ) / ((M : ℝ) - (N : ℝ) + 1) := by
  rw [gibbsPartitionFn_const hN (by omega), gibbsPartitionFn_const hN hNM, Nat.add_sub_cancel]
  have hch_ne : (((M - 1).choose (N - 1) : ℕ) : ℝ) ≠ 0 :=
    nat_ne_zero (Nat.choose_pos (by omega))
  have hden_ne : (M : ℝ) - (N : ℝ) + 1 ≠ 0 := by
    have : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM; linarith
  rw [div_eq_div_iff hch_ne hden_ne]
  have hnat : M.choose (N - 1) * (M - N + 1) = M * (M - 1).choose (N - 1) := by
    have h1 := Nat.choose_succ_right_eq M (N - 1)
    have h2 := Nat.add_one_mul_choose_eq (M - 1) (N - 1)
    rw [show N - 1 + 1 = N by omega, show M - (N - 1) = M - N + 1 by omega] at h1
    rw [show M - 1 + 1 = M by omega, show N - 1 + 1 = N by omega] at h2; linarith
  have hcast : (M.choose (N - 1) : ℝ) * ((M - N + 1 : ℕ) : ℝ) =
      (M : ℝ) * ((M - 1).choose (N - 1) : ℝ) := by exact_mod_cast hnat
  rwa [Nat.cast_add, Nat.cast_sub hNM, Nat.cast_one] at hcast

/-- Discrete partition ratio in $N$ for the constant kernel:
$\Omega_{M,N+1} / \Omega_{M,N} = (M - N) / N$. -/
theorem gibbsPartitionFn_const_ratio_N {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    gibbsPartitionFn (fun _ ↦ 1) M (N + 1) / gibbsPartitionFn (fun _ ↦ 1) M N =
      ((M : ℝ) - (N : ℝ)) / (N : ℝ) := by
  rcases eq_or_lt_of_le hNM with rfl | hlt
  · have hemp : ensembleFinset N (N + 1) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro n _
      have hc := n.sum_count; have hm := n.sum_mass
      have hle : n.1.sum (fun _ c ↦ c) ≤ n.1.sum (fun i c ↦ i * c) :=
        Finsupp.sum_le_sum fun i _ ↦ by
          rcases eq_or_ne i 0 with rfl | hi0
          · simp [n.apply_zero]
          · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hi0)
      omega
    rw [gibbsPartitionFn_def, hemp, sum_empty, zero_div, sub_self, zero_div]
  · rw [gibbsPartitionFn_const (by omega) hlt, gibbsPartitionFn_const hN hNM, Nat.succ_sub_one]
    have hch_ne : (((M - 1).choose (N - 1) : ℕ) : ℝ) ≠ 0 :=
      nat_ne_zero (Nat.choose_pos (by omega))
    rw [div_eq_div_iff hch_ne (nat_ne_zero (by omega : 0 < N))]
    exact (choose_succ_ratio_real hN hlt).trans (mul_comm _ _)

/-- Most probable cluster-size distribution for the constant kernel:
$p_k^* = (1 - \theta) \theta^{k-1}$. -/
def constKernelMPD (θ : ℝ) (k : ℕ) : ℝ := (1 - θ) * θ ^ (k - 1)

lemma constKernelMPD_def (θ : ℝ) (k : ℕ) :
    constKernelMPD θ k = (1 - θ) * θ ^ (k - 1) := by
  unfold constKernelMPD; rfl

/-- Normalization of the geometric MPD for the constant kernel on $\theta \in [0, 1)$. -/
theorem hasSum_constKernelMPD {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    HasSum (fun k : ℕ ↦ constKernelMPD θ (k + 1)) 1 := by
  have h1 : 1 - θ ≠ 0 := by linarith
  simpa [constKernelMPD_def, mul_inv_cancel₀ h1] using
    (hasSum_geometric_of_lt_one hθ0 hθ1).mul_left (1 - θ)

/-- Exact mean cluster mass $\sum_{k=1}^{\infty} k p_k^* = 1 / (1 - \theta) = \bar{x}$ for the
constant kernel on $\theta \in [0, 1)$. -/
theorem hasSum_constKernelMPD_mean {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * constKernelMPD θ (k + 1)) (1 / (1 - θ)) := by
  have h1 : 1 - θ ≠ 0 := by linarith
  have hnorm : ‖θ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hθ0]; exact hθ1
  have hcomb : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * θ ^ k) (θ / (1 - θ) ^ 2 + (1 - θ)⁻¹) := by
    simpa [Nat.cast_add, add_mul, one_mul] using
      (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add (hasSum_geometric_of_lt_one hθ0 hθ1)
  convert hcomb.mul_left (1 - θ) using 1
  · ext k; simp [constKernelMPD_def]; ring
  · field_simp [h1]; ring

/-- Continuous exponential most probable distribution $f(x) = e^{-x / \bar{x}} / \bar{x}$ for the
constant kernel. -/
def constContinuousMPD (xbar x : ℝ) : ℝ := Real.exp (-x / xbar) / xbar

lemma constContinuousMPD_def (xbar x : ℝ) :
    constContinuousMPD xbar x = Real.exp (-x / xbar) / xbar := by
  unfold constContinuousMPD; rfl

/-- Integrability of the continuous exponential MPD $f(x) = e^{-x/\bar{x}}/\bar{x}$ on $(0, \infty)$
for $\bar{x} > 0$. -/
theorem integrableOn_constContinuousMPD {xbar : ℝ} (hxbar : 0 < xbar) :
    IntegrableOn (constContinuousMPD xbar) (Set.Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-(1 / xbar) * x) / xbar) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -(1 / xbar))
      (neg_neg_of_pos (one_div_pos.mpr hxbar)) 0).div_const xbar
  refine MeasureTheory.IntegrableOn.congr_fun hint (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [constContinuousMPD_def]; congr 2; ring

/-- First-moment integrability of $x e^{-x/\bar{x}} / \bar{x}$ on $(0, \infty)$ for
$\bar{x} > 0$. -/
theorem integrableOn_mul_constContinuousMPD {xbar : ℝ} (hxbar : 0 < xbar) :
    IntegrableOn (fun x ↦ x * constContinuousMPD xbar x) (Set.Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ (t ^ ((2 : ℝ) - 1) * Real.exp (-((1 / xbar) * t))) / xbar)
      (Set.Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_two
      (one_div_pos.mpr hxbar)).div_const xbar
  refine MeasureTheory.IntegrableOn.congr_fun hint (fun x _ ↦ ?_) measurableSet_Ioi
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, constContinuousMPD_def]
  rw [show -((1 / xbar) * x) = -x / xbar by ring]; ring

/-- Normalization $\int_0^\infty f(x)\,dx = 1$ of the continuous constant-kernel MPD for
$\bar{x} > 0$. -/
theorem integral_constContinuousMPD {xbar : ℝ} (hxbar : 0 < xbar) :
    ∫ x in Set.Ioi (0 : ℝ), constContinuousMPD xbar x = 1 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one (one_div_pos.mpr hxbar)
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), constContinuousMPD xbar x =
      (1 / xbar) * ∫ x in Set.Ioi (0 : ℝ), x ^ ((1 : ℝ) - 1) * Real.exp (-((1 / xbar) * x)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [sub_self, Real.rpow_zero, one_mul, constContinuousMPD_def]
    rw [show -((1 / xbar) * x) = -x / xbar by ring]; ring
  rw [hcongr, h, Real.rpow_one, Real.Gamma_one]; field_simp [hxbar.ne']

/-- Mean $\int_0^\infty x f(x)\,dx = \bar{x}$ of the continuous constant-kernel MPD for
$\bar{x} > 0$. -/
theorem integral_mul_constContinuousMPD {xbar : ℝ} (hxbar : 0 < xbar) :
    ∫ x in Set.Ioi (0 : ℝ), x * constContinuousMPD xbar x = xbar := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_two (one_div_pos.mpr hxbar)
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), x * constContinuousMPD xbar x =
      (1 / xbar) * ∫ x in Set.Ioi (0 : ℝ), x ^ ((2 : ℝ) - 1) * Real.exp (-((1 / xbar) * x)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show -((1 / xbar) * x) = -x / xbar by ring]
    simp only [constContinuousMPD_def]; ring
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one]
  rw [hcongr, h, hG2]; field_simp [hxbar.ne']; simp [sq]

/-- Continuous scaling convergence of the geometric constant-kernel MPD: under mesh refinement
$\Delta x = x / m \to 0$ at fixed $\bar{x} > 0, x > 0$ (so $\theta_m = 1 - \Delta x / \bar{x}$), the
rescaled probability density converges to $e^{-x/\bar{x}}/\bar{x}$. -/
theorem tendsto_constKernelMPD_scaling {xbar x : ℝ} (hxbar : 0 < xbar) (hx : 0 < x) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((m : ℝ) / x) * constKernelMPD (1 - x / ((m : ℝ) * xbar)) (m + 1))
      Filter.atTop (𝓝 (constContinuousMPD xbar x)) := by
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (1 / xbar) * (1 + (-x / xbar) / (m : ℝ)) ^ m)
      Filter.atTop (𝓝 (constContinuousMPD xbar x)) := by
    rw [constContinuousMPD_def, show Real.exp (-x / xbar) / xbar =
      (1 / xbar) * Real.exp (-x / xbar) by ring]
    exact (Real.tendsto_one_add_div_pow_exp (-x / xbar)).const_mul (1 / xbar)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [constKernelMPD_def, Nat.add_sub_cancel]
  have h1 : 1 - (1 - x / ((m : ℝ) * xbar)) = x / ((m : ℝ) * xbar) := by ring
  have h2 : 1 - x / ((m : ℝ) * xbar) = 1 + (-x / xbar) / (m : ℝ) := by
    field_simp [hm_ne, hxbar.ne']; ring
  rw [h1, h2]; field_simp [hx.ne', hm_ne, hxbar.ne']

end

end Papers.arxiv_2009_07017
