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

public import Papers.arxiv_2009_07017.Ensemble

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Smoluchowski Ensemble: Transition Kinetics, Master Equation, and Discrete Smoluchowski Step

This module formalizes binary transition rates, total parent rates, the master equation for
microcanonical distribution probabilities, strict positivity and normalization, exact
generation-to-generation evolution of mean cluster counts, and the discrete mean-field Smoluchowski
equation for Themis Matsoukas, *The Smoluchowski Ensemble: Statistical Mechanics of Aggregation*
(`arXiv:2009.07017v1`, *Entropy* 2020, 22(10), 1181) under standard Lean axioms.

## Main declarations

- `transitionRate`, `parentRate`, `meanKernel`, `parentRate_eq_half_ordered_sum`, `parentRate_pos`.
- `ensembleProbByGen`, `ensembleProb`, `meanParentRate`, `meanEnsembleKernel`,
  `ensembleProb_pos_and_sum_eq_one`, `ensembleProb_pos`, `sum_ensembleProb_eq_one`.
- `meanClusterCount`, `discreteSmoluchowskiStep`, `meanClusterCount_sub_rateWeightedParent`,
  `meanClusterCount_sub_parent`, `meanClusterCount_sub_parent_const`,
  `singleParentOffspringProb`, `singleParentMeanCount`, `meanTimeStep`,
  `singleParentMeanCount_sub_div_dt`.

## Source correspondence

All references are to `arXiv:2009.07017v1` (`arxiv.tex`):
- Chapter 2, §2.1 (Eq. (5), line 204; Eqs. (6)–(7), lines 214, 223): `transitionRate`,
  `parentRate`, `meanKernel`.
- Chapter 2, §2.2 (line 288; Eq. (8), line 294; Eq. (9), line 304; Eq. (11), line 328):
  `ensembleProb`, `meanParentRate`, `meanEnsembleKernel`, `ensembleProb_pos`,
  `sum_ensembleProb_eq_one`.
- Chapter 2, §2.3 (Eq. (12), line 346; Eqs. (14)–(16), lines 367–399; Eq. (17), line 407) and
  Appendix A.1 (Eq. (A1), line 1829; Eq. (A3), line 1845; Eq. (A5), line 1862):
  `meanClusterCount`, `discreteSmoluchowskiStep`, `meanClusterCount_sub_rateWeightedParent`,
  `meanClusterCount_sub_parent`, `meanTimeStep`, `singleParentMeanCount_sub_div_dt`.

## Formalization notes

- Formalization Note 9 in `README.md` (`## Formalization Notes`): Eqs. (14) (lines 367–376), (16)
  (lines 392–399), and Appendix A.1, Eqs. (A5)–(A6) (lines 1861–1884) conflate the rate-weighted
  parent average with $\langle n'_k \rangle_{M,N+1}$ when $R(\mathbf{n}')$ is non-uniform; proved
  conditionally under `hunif` in `meanClusterCount_sub_parent`, unconditionally with rate
  weighting in `meanClusterCount_sub_rateWeightedParent`, and disproved without `hunif` in
  `ContinuousLimit.erratum_smoluchowski_unweighted_counterexample`.
-/

public section

namespace Papers.arxiv_2009_07017

noncomputable section

/-! ### Section 1: Transition Rates and Mean Kernel -/

/-- Unordered-pair transition rate
$R_{a,b}(\mathbf{n}') = K_{a,b} \frac{n'_a (n'_b - \delta_{a,b})}{1 + \delta_{a,b}}$. -/
def transitionRate (K : AggKernel) (n' : ℕ →₀ ℕ) (a b : ℕ) : ℝ :=
  K.rate a b * ((n' a : ℝ) * ((n' b : ℝ) - if a = b then 1 else 0)) /
    (1 + if a = b then 1 else 0)

lemma transitionRate_def (K : AggKernel) (n' : ℕ →₀ ℕ) (a b : ℕ) :
    transitionRate K n' a b =
      K.rate a b * ((n' a : ℝ) * ((n' b : ℝ) - if a = b then 1 else 0)) /
        (1 + if a = b then 1 else 0) := by
  unfold transitionRate; rfl

lemma transitionRate_symm (K : AggKernel) (n' : ℕ →₀ ℕ) (a b : ℕ) :
    transitionRate K n' a b = transitionRate K n' b a := by
  unfold transitionRate; rcases eq_or_ne a b with rfl | h; · rfl
  simp only [h, Ne.symm h, ↓reduceIte, K.symm a b]; ring

lemma transitionRate_pos_of_canMerge (K : AggKernel) {n' : ℕ →₀ ℕ} {a b : ℕ}
    (h : CanMerge n' a b) : 0 < transitionRate K n' a b := by
  rw [canMerge_iff] at h
  rcases h with ⟨ha, hb, hab⟩; unfold transitionRate; have hK := K.pos ha hb
  rcases eq_or_ne a b with rfl | heq
  · simp only [↓reduceIte] at hab ⊢; have : (2 : ℝ) ≤ (n' a : ℝ) := by exact_mod_cast hab
    exact div_pos (mul_pos hK (mul_pos (by linarith) (by linarith))) (by norm_num)
  · simp only [heq, ↓reduceIte] at hab ⊢
    have : (1 : ℝ) ≤ (n' a : ℝ) := by exact_mod_cast hab.1
    have : (1 : ℝ) ≤ (n' b : ℝ) := by exact_mod_cast hab.2
    exact div_pos (mul_pos hK (mul_pos (by linarith) (by linarith))) (by norm_num)

lemma transitionRate_eq_zero_of_not_canMerge (K : AggKernel) {n' : ℕ →₀ ℕ} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : ¬ CanMerge n' a b) : transitionRate K n' a b = 0 := by
  rw [canMerge_iff] at h
  unfold transitionRate; rcases eq_or_ne a b with rfl | heq
  · have : n' a < 2 := by by_contra hge; exact h ⟨ha, hb, by simp; omega⟩
    simp only [↓reduceIte]; interval_cases n' a <;> simp
  · have : ¬ (1 ≤ n' a ∧ 1 ≤ n' b) := fun h' ↦ h ⟨ha, hb, by simp [heq, h']⟩
    by_cases hna : n' a = 0; · simp [heq, hna]
    simp [heq, show n' b = 0 by omega]

lemma transitionRate_nonneg (K : AggKernel) (n' : ℕ →₀ ℕ) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) : 0 ≤ transitionRate K n' a b := by
  by_cases h : CanMerge n' a b
  · exact le_of_lt (transitionRate_pos_of_canMerge K h)
  · rw [transitionRate_eq_zero_of_not_canMerge K ha hb h]

/-- Total outgoing aggregation rate $R(\mathbf{n}') = \sum_{a \le b} R_{a,b}(\mathbf{n}')$. -/
def parentRate (K : AggKernel) (n' : ℕ →₀ ℕ) : ℝ :=
  ∑ a ∈ n'.support, ∑ b ∈ n'.support with a ≤ b, transitionRate K n' a b

lemma parentRate_def (K : AggKernel) (n' : ℕ →₀ ℕ) :
    parentRate K n' = ∑ a ∈ n'.support, ∑ b ∈ n'.support with a ≤ b, transitionRate K n' a b := by
  unfold parentRate; rfl

/-- Mean kernel $K(\mathbf{n}') = \frac{2}{N'(N'-1)} R(\mathbf{n}')$ in parent distribution
$\mathbf{n}'$ with $N'$ clusters. -/
def meanKernel (K : AggKernel) (N' : ℕ) (n' : ℕ →₀ ℕ) : ℝ :=
  2 * parentRate K n' / ((N' : ℝ) * ((N' : ℝ) - 1))

lemma meanKernel_def (K : AggKernel) (N' : ℕ) (n' : ℕ →₀ ℕ) :
    meanKernel K N' n' = 2 * parentRate K n' / ((N' : ℝ) * ((N' : ℝ) - 1)) := by
  unfold meanKernel; rfl

lemma parentRate_eq_Icc_sum (K : AggKernel) {M : ℕ} {n' : ℕ →₀ ℕ}
    (hsupp : n'.support ⊆ Finset.Icc 1 M) :
    parentRate K n' = ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M, transitionRate K n' a b := by
  unfold parentRate
  rw [Finset.sum_subset hsupp fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
    unfold transitionRate; simp [Finsupp.notMem_support_iff.mp ha]]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_subset (fun b hb ↦ ?_) (fun b hb_icc hb ↦ ?_)
  · rw [Finset.mem_filter] at hb
    exact Finset.mem_Icc.mpr ⟨hb.2, (Finset.mem_Icc.mp (hsupp hb.1)).2⟩
  · rw [Finset.mem_filter, not_and] at hb; by_cases hsb : b ∈ n'.support
    · exact absurd (Finset.mem_Icc.mp hb_icc).1 (hb hsb)
    · unfold transitionRate; rcases eq_or_ne a b with rfl | heq <;>
        simp [*, Finsupp.notMem_support_iff.mp hsb]

lemma unordered_sum_eq_half_ordered_sum {M : ℕ} {g : ℕ → ℕ → ℝ} (hg : ∀ a b, g a b = g b a) :
    (∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M, g a b / (1 + if a = b then 1 else 0)) =
      (1 / 2) * ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, g a b := by
  let S := Finset.Icc 1 M; let f := fun a b ↦ g a b / (1 + if a = b then 1 else 0)
  rw [Finset.sum_congr rfl fun a ha ↦ show ∑ b ∈ Finset.Icc a M, f a b =
      ∑ b ∈ S, if a ≤ b then f a b else 0 by
    have := (Finset.mem_Icc.mp ha).1; rw [← Finset.sum_filter]; congr 1; ext b
    simp only [S, Finset.mem_filter, Finset.mem_Icc]; omega]
  have h2 : (∑ a ∈ S, ∑ b ∈ S, if a ≤ b then f a b else 0) =
      ∑ a ∈ S, ∑ b ∈ S, if b ≤ a then f a b else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [f]; rw [hg b a]; rcases eq_or_ne a b with rfl | hne; · rfl
    simp [hne, Ne.symm hne]
  have hsum : (∑ a ∈ S, ∑ b ∈ S, if a ≤ b then f a b else 0) +
      (∑ a ∈ S, ∑ b ∈ S, if b ≤ a then f a b else 0) = ∑ a ∈ S, ∑ b ∈ S, g a b := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; dsimp only [f]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · simp [le_of_lt hlt, not_le_of_gt hlt, Nat.ne_of_lt hlt]
    · simp only [le_rfl, ↓reduceIte]; ring
    · simp [le_of_lt hgt, not_le_of_gt hgt, Nat.ne_of_gt hgt]
  linarith

/-- Rewriting the unordered-pair sum in `parentRate` as half the ordered double sum over
$[1, M]^2$. -/
theorem parentRate_eq_half_ordered_sum (K : AggKernel) {M : ℕ} {n' : ℕ →₀ ℕ}
    (hsupp : n'.support ⊆ Finset.Icc 1 M) : parentRate K n' =
      (1 / 2) * ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M,
        K.rate a b * (n' a : ℝ) * ((n' b : ℝ) - if a = b then 1 else 0) := by
  rw [parentRate_eq_Icc_sum K hsupp]; simp only [transitionRate]; simp_rw [← mul_assoc]
  exact unordered_sum_eq_half_ordered_sum fun a b ↦ by
    rcases eq_or_ne a b with rfl | h; · rfl
    simp only [h, Ne.symm h, ↓reduceIte, K.symm a b]; ring

/-- Every distribution with at least two clusters has strictly positive total aggregation rate. -/
theorem parentRate_pos (K : AggKernel) {M N' : ℕ} (n' : FeasibleDist M N') (hN' : 2 ≤ N') :
    0 < parentRate K n'.1 := by
  have h1 : ∀ {z : ℕ}, z ∈ n'.1.support → 1 ≤ z := fun hz ↦
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0, n'.apply_zero] at hz
  have h_le : ∀ {u v : ℕ}, u ∈ n'.1.support → v ∈ n'.1.support → u ≤ v →
      transitionRate K n'.1 u v ≤ parentRate K n'.1 := fun {u v} hu hv huv ↦
    le_trans (Finset.single_le_sum
      (fun z hz ↦ transitionRate_nonneg K n'.1 (h1 hu) (h1 (Finset.mem_filter.mp hz).1))
      (Finset.mem_filter.mpr ⟨hv, huv⟩))
      (Finset.single_le_sum (fun w hw ↦ Finset.sum_nonneg fun z hz ↦
        transitionRate_nonneg K n'.1 (h1 hw) (h1 (Finset.mem_filter.mp hz).1)) hu)
  have hsum : ∑ i ∈ n'.1.support, n'.1 i = N' := n'.sum_count
  by_cases hex : ∃ a ∈ n'.1.support, 2 ≤ n'.1 a
  · rcases hex with ⟨a, ha, ha2⟩
    exact lt_of_lt_of_le
      (transitionRate_pos_of_canMerge K ((canMerge_iff _ _ _).mpr ⟨h1 ha, h1 ha, by simp [ha2]⟩))
      (h_le ha ha le_rfl)
  · push Not at hex
    have hcard : 2 ≤ n'.1.support.card := by
      have hle := Finset.sum_le_sum fun i hi ↦ Nat.le_of_lt_succ (hex i hi)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
    have hd : ∀ {u v}, u ∈ n'.1.support → v ∈ n'.1.support → u < v → 0 < parentRate K n'.1 :=
      fun hu hv hlt ↦ lt_of_lt_of_le (transitionRate_pos_of_canMerge K ((canMerge_iff _ _ _).mpr
        ⟨h1 hu, h1 hv, by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_lt hlt))]
          exact ⟨Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp hu |>.bot_lt),
            Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp hv |>.bot_lt)⟩⟩))
        (h_le hu hv (le_of_lt hlt))
    rcases lt_or_gt_of_ne hxy with hlt | hgt; · exact hd hx hy hlt
    exact hd hy hx hgt

lemma parentRate_const {M N' : ℕ} (n' : FeasibleDist M N') (hN' : 1 ≤ N') (hN'M : N' ≤ M) :
    parentRate AggKernel.const n'.1 = (N' : ℝ) * ((N' : ℝ) - 1) / 2 := by
  have hsupp := n'.support_subset_Icc_one_M hN' hN'M
  rw [parentRate_eq_half_ordered_sum AggKernel.const hsupp]
  have hsum : ∑ a ∈ Finset.Icc 1 M, (n'.1 a : ℝ) = N' := by
    exact_mod_cast (Finsupp.sum_of_support_subset _ hsupp (fun _ c ↦ c) (fun _ _ ↦ rfl)).symm.trans
      n'.sum_count
  rw [Finset.sum_congr rfl fun a ha ↦ show
      ∑ b ∈ Finset.Icc 1 M, AggKernel.const.rate a b * (n'.1 a : ℝ) *
        ((n'.1 b : ℝ) - if a = b then 1 else 0) = (n'.1 a : ℝ) * ((N' : ℝ) - 1) by
    simp only [AggKernel.const_rate, one_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum, Finset.sum_ite_eq, ha, ↓reduceIte, mul_one], ← Finset.sum_mul, hsum]; ring

/-! ### Section 2: Master Equation and Probability Normalization -/

/-- Auxiliary downward recursion on multiplicity vectors `n : ℕ →₀ ℕ` indexed by `g = M - N`. -/
def ensembleProbByGen (K : AggKernel) (M : ℕ) : (g : ℕ) → (ℕ →₀ ℕ) → ℝ
  | 0, _ => 1
  | g + 1, n =>
    let N' := M - g; let P_prev := ensembleProbByGen K M g
    let R_avg := ∑ n' ∈ ensembleFinset M N', P_prev n'.1 * parentRate K n'.1
    ∑ n' ∈ ensembleFinset M N', P_prev n'.1 * ((∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
      if CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n then transitionRate K n'.1 a b else 0) / R_avg)

/-- Microcanonical ensemble probability $P(\mathbf{n})$ in $\mathcal{E}_{M,N}$ propagated downward
from $P(\mathbf{n}_0) = 1$ at $N = M$ via the master equation. -/
def ensembleProb (K : AggKernel) (M N : ℕ) (n : FeasibleDist M N) : ℝ :=
  if N ≤ M then ensembleProbByGen K M (M - N) n.1 else 0

lemma ensembleProb_def (K : AggKernel) (M N : ℕ) (n : FeasibleDist M N) :
    ensembleProb K M N n = if N ≤ M then ensembleProbByGen K M (M - N) n.1 else 0 := by
  unfold ensembleProb; rfl

/-- Mean outgoing reaction rate $\langle R \rangle_{M,N'}$ in $\mathcal{E}_{M,N'}$. -/
def meanParentRate (K : AggKernel) (M N' : ℕ) : ℝ :=
  ∑ n' ∈ ensembleFinset M N', ensembleProb K M N' n' * parentRate K n'.1

lemma meanParentRate_def (K : AggKernel) (M N' : ℕ) :
    meanParentRate K M N' =
      ∑ n' ∈ ensembleFinset M N', ensembleProb K M N' n' * parentRate K n'.1 := by
  unfold meanParentRate; rfl

/-- Ensemble mean kernel $\langle K \rangle_{M,N'}$ in $\mathcal{E}_{M,N'}$. -/
def meanEnsembleKernel (K : AggKernel) (M N' : ℕ) : ℝ :=
  ∑ n' ∈ ensembleFinset M N', ensembleProb K M N' n' * meanKernel K N' n'.1

lemma meanEnsembleKernel_def (K : AggKernel) (M N' : ℕ) :
    meanEnsembleKernel K M N' =
      ∑ n' ∈ ensembleFinset M N', ensembleProb K M N' n' * meanKernel K N' n'.1 := by
  unfold meanEnsembleKernel; rfl

lemma ensembleProb_self (K : AggKernel) (M : ℕ) (n : FeasibleDist M M) :
    ensembleProb K M M n = 1 := by
  simp [ensembleProb, ensembleProbByGen]

lemma ensembleProb_step (K : AggKernel) {M N : ℕ} (hNM : N + 1 ≤ M) (n : FeasibleDist M N) :
    ensembleProb K M N n = ∑ n' ∈ ensembleFinset M (N + 1), ensembleProb K M (N + 1) n' *
      ((∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
          if CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1 then transitionRate K n'.1 a b else 0) /
        meanParentRate K M (N + 1)) := by
  have h_prev : ∀ x : FeasibleDist M (N + 1),
      ensembleProbByGen K M (M - (N + 1)) x.1 = ensembleProb K M (N + 1) x := fun x ↦ by
    unfold ensembleProb; rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hNM hnot)]
  conv_lhs =>
    unfold ensembleProb
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (by omega : N ≤ M) hnot),
      show M - N = (M - (N + 1)) + 1 by omega, ensembleProbByGen,
      show M - (M - (N + 1)) = N + 1 by omega]
  simp only [h_prev]; rfl

/-- Every feasible distribution in $\mathcal{E}_{M,N}$ with $N < M$ has a valid parent in
$\mathcal{E}_{M,N+1}$ that reaches it via a binary merge `(a) + (b) → (a + b)`. -/
lemma exists_parent_merge {M N : ℕ} (n : FeasibleDist M N) (hN : 1 ≤ N) (hNM : N < M) :
    ∃ (n' : FeasibleDist M (N + 1)) (a b : ℕ), a ∈ Finset.Icc 1 M ∧ b ∈ Finset.Icc a M ∧
      CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1 := by
  have hex : ∃ c ∈ n.1.support, 2 ≤ c := by
    by_contra hall; push Not at hall
    have hle : ∑ i ∈ n.1.support, i * n.1 i ≤ ∑ i ∈ n.1.support, n.1 i :=
      Finset.sum_le_sum fun i hi ↦ by
        have hi0 : i ≠ 0 := fun h0 ↦ by simp [h0, n.apply_zero] at hi
        simp [show i = 1 by have := hall i hi; omega]
    have hm := n.sum_mass; have hc := n.sum_count; rw [Finsupp.sum] at hm hc; omega
  rcases hex with ⟨c, hc_supp, hc2⟩
  have hnc : 1 ≤ n.1 c := Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp hc_supp |>.bot_lt)
  have hc_le : c ≤ M := (Finset.mem_Icc.mp (n.support_subset_Icc_one_M hN (le_of_lt hNM) hc_supp)).2
  let a := 1; let b := c - 1
  let f : ℕ →₀ ℕ := finsuppSub n.1 (Finsupp.single c 1) + Finsupp.single a 1 + Finsupp.single b 1
  have hf_nat : ∀ k : ℕ, f k =
      (n.1 k - if k = c then 1 else 0) + (if k = a then 1 else 0) + (if k = b then 1 else 0) :=
    fun k ↦ by simp [f, finsuppSub_apply, Finsupp.single_apply, eq_comm, add_assoc]
  have hf_delta : ∀ k : ℕ, (f k : ℤ) = (n.1 k : ℤ) + (if k = a then 1 else 0) +
      (if k = b then 1 else 0) + (if k = c then (-1 : ℤ) else 0) := fun k ↦ by
    rw [hf_nat k]; rcases eq_or_ne k c with rfl | hkc <;>
      simp only [*, ↓reduceIte, Nat.sub_zero] <;> split_ifs <;> omega
  have hf0 : f 0 = 0 := by
    rw [hf_nat 0, n.apply_zero, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  have hsupp_f : f.support ⊆ n.1.support ∪ {a, b, c} := fun k hk ↦ by
    by_cases hka : k = a; · exact Finset.mem_union_right _ (by simp [hka])
    by_cases hkb : k = b; · exact Finset.mem_union_right _ (by simp [hkb])
    refine Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr fun hnk ↦
      Finsupp.mem_support_iff.mp hk ?_)
    rw [hf_nat k, hnk, ite_eq_right_iff.mpr (fun h ↦ absurd h hka),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hkb)]; omega
  set s := n.1.support ∪ {a, b, c}
  have ha_s : a ∈ s := Finset.mem_union_right _ (by simp)
  have hb_s : b ∈ s := Finset.mem_union_right _ (by simp)
  have hc_s : c ∈ s := Finset.mem_union_right _ (by simp)
  have hsub : n.1.support ⊆ s := Finset.subset_union_left
  have hsum_c : ((f.sum fun _ d ↦ d : ℕ) : ℤ) = ((n.1.sum fun _ d ↦ d : ℕ) : ℤ) + 1 := by
    rw [Finsupp.sum_of_support_subset f hsupp_f (fun _ d ↦ d) (fun _ _ ↦ rfl),
      Finsupp.sum_of_support_subset n.1 hsub (fun _ d ↦ d) (fun _ _ ↦ rfl),
      Nat.cast_sum, Nat.cast_sum]
    simp_rw [hf_delta]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' s a, Finset.sum_ite_eq' s b, Finset.sum_ite_eq' s c]
    simp only [ha_s, hb_s, hc_s, ↓reduceIte]; ring
  have hsum_m : ((f.sum fun i d ↦ i * d : ℕ) : ℤ) = ((n.1.sum fun i d ↦ i * d : ℕ) : ℤ) := by
    rw [Finsupp.sum_of_support_subset f hsupp_f (fun i d ↦ i * d) (fun _ _ ↦ by simp),
      Finsupp.sum_of_support_subset n.1 hsub (fun i d ↦ i * d) (fun _ _ ↦ by simp),
      Nat.cast_sum, Nat.cast_sum]
    simp only [Nat.cast_mul]
    rw [Finset.sum_congr rfl fun (k : ℕ) _ ↦ show (k : ℤ) * (f k : ℤ) = (k : ℤ) * (n.1 k : ℤ) +
        (if k = a then (k : ℤ) else 0) + (if k = b then (k : ℤ) else 0) -
        (if k = c then (k : ℤ) else 0) by
      rw [hf_delta k]; split_ifs <;> ring]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' s a, Finset.sum_ite_eq' s b, Finset.sum_ite_eq' s c]
    simp only [ha_s, hb_s, hc_s, ↓reduceIte]
    have hcab : (c : ℤ) = (a : ℤ) + (b : ℤ) := by dsimp [a, b]; omega
    linarith
  rw [n.sum_count] at hsum_c; rw [n.sum_mass] at hsum_m
  let n' : FeasibleDist M (N + 1) := ⟨f, hf0,
    Int.ofNat_inj.mp (by push_cast; omega), Int.ofNat_inj.mp hsum_m⟩
  have hcm : CanMerge n'.1 a b := by
    rw [canMerge_iff]; refine ⟨le_rfl, by omega, ?_⟩
    change if a = b then 2 ≤ f a else 1 ≤ f a ∧ 1 ≤ f b
    by_cases heq : a = b
    · simp only [heq, ↓reduceIte]; have h0 := hf_nat a; rw [heq] at h0
      simp only [↓reduceIte] at h0; omega
    · simp only [heq, ↓reduceIte]; have hfa := hf_nat a; have hfb := hf_nat b
      simp only [↓reduceIte] at hfa hfb; omega
  refine ⟨n', a, b, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    hcm, ?_⟩
  ext k; have h1 := mergeDist_apply_int hcm k; have h2 : (n'.1 k : ℤ) = _ := hf_delta k
  rw [show a + b = c by omega, h2] at h1; exact Int.ofNat_inj.mp (by split_ifs at h1 <;> omega)

private lemma sum_offspring_indicator (K : AggKernel) {M N : ℕ}
    (n' : FeasibleDist M (N + 1)) (a b : ℕ) (φ : (ℕ →₀ ℕ) → ℝ) :
    (∑ n ∈ ensembleFinset M N, φ n.1 * (if CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1
      then transitionRate K n'.1 a b else 0)) =
    if CanMerge n'.1 a b then φ (mergeDist n'.1 a b) * transitionRate K n'.1 a b else 0 := by
  by_cases hcm : CanMerge n'.1 a b
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcm h)]
    let out : FeasibleDist M N := ⟨mergeDist n'.1 a b, mergeDist_mem_feasible n' hcm⟩
    rw [Finset.sum_eq_single out (fun n _ hne ↦ by
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd (Subtype.ext hc.2.symm) hne, mul_zero])
      (fun hnot ↦ absurd ((mem_ensembleFinset_iff M N out).mpr trivial) hnot),
      ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hcm, rfl⟩ hnot]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcm)]
    simp only [hcm, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]

lemma sum_offspring_count_mul_rate (K : AggKernel) {M N : ℕ}
    (n' : FeasibleDist M (N + 1)) (φ : (ℕ →₀ ℕ) → ℝ) :
    (∑ n ∈ ensembleFinset M N, φ n.1 * ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
        if CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1 then transitionRate K n'.1 a b else 0) =
    ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
      if CanMerge n'.1 a b then φ (mergeDist n'.1 a b) * transitionRate K n'.1 a b else 0 := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ sum_offspring_indicator K n' a b φ

lemma sum_ensemble_weighted (K : AggKernel) (M N : ℕ) (c : ℝ) (φ : (ℕ →₀ ℕ) → ℝ) :
    (∑ n ∈ ensembleFinset M N, φ n.1 * ∑ n' ∈ ensembleFinset M (N + 1),
      ensembleProb K M (N + 1) n' * ((∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
        if CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1
        then transitionRate K n'.1 a b else 0) / c)) =
    (∑ n' ∈ ensembleFinset M (N + 1), ensembleProb K M (N + 1) n' *
      ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
        if CanMerge n'.1 a b then φ (mergeDist n'.1 a b) * transitionRate K n'.1 a b else 0) /
      c := by
  rw [Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [Finset.sum_congr rfl fun n _ ↦ show φ n.1 * (ensembleProb K M (N + 1) n' *
      ((∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
        if CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1
        then transitionRate K n'.1 a b else 0) / c)) =
    (ensembleProb K M (N + 1) n' / c) * (φ n.1 * ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
      if CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1
      then transitionRate K n'.1 a b else 0) by ring,
    ← Finset.mul_sum, sum_offspring_count_mul_rate (N := N) K n' φ]; ring

private lemma ensembleProb_ind_step (K : AggKernel) {M N : ℕ} (hN : 1 ≤ N) (hNM : N + 1 ≤ M)
    (ih_pos : ∀ n' : FeasibleDist M (N + 1), 0 < ensembleProb K M (N + 1) n') :
    (∀ n : FeasibleDist M N, 0 < ensembleProb K M N n) ∧
      ∑ n ∈ ensembleFinset M N, ensembleProb K M N n = 1 := by
  have hR_pos : 0 < meanParentRate K M (N + 1) := by
    obtain ⟨n₀⟩ := nonempty_feasibleDist (M := M) (N := N + 1) (by omega) hNM
    exact Finset.sum_pos (fun n' _ ↦ mul_pos (ih_pos n') (parentRate_pos K n' (by omega)))
      ⟨n₀, (mem_ensembleFinset_iff M (N + 1) n₀).mpr trivial⟩
  have h_nn : ∀ (n' : FeasibleDist M (N + 1)) (n : FeasibleDist M N) (a b : ℕ),
      0 ≤ if CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1
          then transitionRate K n'.1 a b else 0 := fun n' n a b ↦ by
    split_ifs with hc; · exact le_of_lt (transitionRate_pos_of_canMerge K hc.1)
    · exact le_rfl
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [ensembleProb_step K hNM n]
    obtain ⟨n'₀, a₀, b₀, ha₀, hb₀, hcm₀, hmerge₀⟩ := exists_parent_merge n hN (by omega)
    let term : FeasibleDist M (N + 1) → ℝ := fun n' ↦ ensembleProb K M (N + 1) n' *
      ((∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
          if CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1
          then transitionRate K n'.1 a b else 0) / meanParentRate K M (N + 1))
    have hterm : 0 < term n'₀ := by
      refine mul_pos (ih_pos n'₀) (div_pos (lt_of_lt_of_le (transitionRate_pos_of_canMerge K hcm₀)
        (le_trans ?_ (Finset.single_le_sum
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ h_nn n'₀ n a b) ha₀))) hR_pos)
      have h_at : (if CanMerge n'₀.1 a₀ b₀ ∧ mergeDist n'₀.1 a₀ b₀ = n.1
          then transitionRate K n'₀.1 a₀ b₀ else 0) = transitionRate K n'₀.1 a₀ b₀ :=
        ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hcm₀, hmerge₀⟩ hnot
      rw [← h_at]; exact Finset.single_le_sum (fun b _ ↦ h_nn n'₀ n a₀ b) hb₀
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := term)
      (fun n' _ ↦ mul_nonneg (le_of_lt (ih_pos n')) (div_nonneg
        (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ h_nn n' n a b) (le_of_lt hR_pos)))
      ((mem_ensembleFinset_iff M (N + 1) n'₀).mpr trivial))
  · simp_rw [ensembleProb_step K hNM]
    have h1 := sum_ensemble_weighted K M N (meanParentRate K M (N + 1)) (fun _ ↦ 1)
    simp only [one_mul] at h1; rw [h1, Finset.sum_congr rfl fun n' _ ↦ by
      rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ show
          (if CanMerge n'.1 a b then transitionRate K n'.1 a b else 0) = transitionRate K n'.1 a b
        by have ha1 := (Finset.mem_Icc.mp ha).1; split_ifs with hcm; · rfl
           exact (transitionRate_eq_zero_of_not_canMerge K ha1
             (le_trans ha1 (Finset.mem_Icc.mp hb).1) hcm).symm,
        ← parentRate_eq_Icc_sum K (n'.support_subset_Icc_one_M (by omega) hNM)]]
    exact div_self (ne_of_gt hR_pos)

/-- Simultaneous proof by downward induction from `N = M` that every feasible distribution in
$\mathcal{E}_{M,N}$ (`1 ≤ N ≤ M`) has strictly positive probability and that probabilities in each
generation sum to `1`. -/
theorem ensembleProb_pos_and_sum_eq_one (K : AggKernel) {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∀ n : FeasibleDist M N, 0 < ensembleProb K M N n) ∧
      ∑ n ∈ ensembleFinset M N, ensembleProb K M N n = 1 := by
  suffices hgen : ∀ g : ℕ, g < M →
      (∀ n : FeasibleDist M (M - g), 0 < ensembleProb K M (M - g) n) ∧
        ∑ n ∈ ensembleFinset M (M - g), ensembleProb K M (M - g) n = 1 by
    obtain ⟨hpos, hsum⟩ := hgen (M - N) (by omega)
    rw [Nat.sub_sub_self hNM] at hpos hsum; exact ⟨hpos, hsum⟩
  intro g hg; induction g with
  | zero =>
    simp only [Nat.sub_zero]
    exact ⟨fun _ ↦ by rw [ensembleProb_self]; exact zero_lt_one, by
      rw [ensembleFinset_self_eq_singleton M, Finset.sum_singleton, ensembleProb_self]⟩
  | succ g ih =>
    obtain ⟨ih_pos, _⟩ := ih (by omega)
    rw [show M - g = (M - (g + 1)) + 1 by omega] at ih_pos
    exact ensembleProb_ind_step K (by omega) (by omega) ih_pos

/-- Every feasible distribution in $\mathcal{E}_{M,N}$ (`1 ≤ N ≤ M`) has strictly positive
probability. -/
theorem ensembleProb_pos (K : AggKernel) {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (n : FeasibleDist M N) : 0 < ensembleProb K M N n :=
  (ensembleProb_pos_and_sum_eq_one K hN hNM).1 n

/-- Microcanonical ensemble probabilities in $\mathcal{E}_{M,N}$ (`1 ≤ N ≤ M`) sum to `1`. -/
theorem sum_ensembleProb_eq_one (K : AggKernel) {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∑ n ∈ ensembleFinset M N, ensembleProb K M N n = 1 :=
  (ensembleProb_pos_and_sum_eq_one K hN hNM).2

lemma meanParentRate_pos (K : AggKernel) {M N' : ℕ} (hN' : 2 ≤ N') (hN'M : N' ≤ M) :
    0 < meanParentRate K M N' := by
  obtain ⟨n₀⟩ := nonempty_feasibleDist (M := M) (N := N') (by omega) hN'M
  exact Finset.sum_pos
    (fun n' _ ↦ mul_pos (ensembleProb_pos K (by omega) hN'M n') (parentRate_pos K n' hN'))
    ⟨n₀, (mem_ensembleFinset_iff M N' n₀).mpr trivial⟩

lemma meanParentRate_eq_mul_meanEnsembleKernel (K : AggKernel) (M N' : ℕ) (hN' : 2 ≤ N') :
    meanParentRate K M N' = ((N' : ℝ) * (N' - 1) / 2) * meanEnsembleKernel K M N' := by
  unfold meanParentRate meanEnsembleKernel meanKernel
  have : (N' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : (N' : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ N' := Nat.ofNat_le_cast.mpr hN'; linarith
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; field_simp

lemma meanEnsembleKernel_pos (K : AggKernel) {M N' : ℕ} (hN' : 2 ≤ N') (hN'M : N' ≤ M) :
    0 < meanEnsembleKernel K M N' := by
  have hR := meanParentRate_pos K hN' hN'M
  rw [meanParentRate_eq_mul_meanEnsembleKernel K M N' hN'] at hR
  have : (0 : ℝ) < N' := Nat.cast_pos.mpr (by omega)
  have : (0 : ℝ) < (N' : ℝ) - 1 := by have : (2 : ℝ) ≤ N' := Nat.ofNat_le_cast.mpr hN'; linarith
  have : (0 : ℝ) < (N' : ℝ) * (N' - 1) / 2 := by positivity
  nlinarith

/-! ### Section 3: Mean Distribution and Discrete Smoluchowski Equation -/

/-- Ensemble mean number of $k$-mers $\langle n_k \rangle_{M,N} = \sum_{\mathbf{n} \in
\mathcal{E}_{M,N}} n_k P(\mathbf{n})$. -/
def meanClusterCount (K : AggKernel) (M N k : ℕ) : ℝ :=
  ∑ n ∈ ensembleFinset M N, (n.1 k : ℝ) * ensembleProb K M N n

lemma meanClusterCount_def (K : AggKernel) (M N k : ℕ) :
    meanClusterCount K M N k = ∑ n ∈ ensembleFinset M N, (n.1 k : ℝ) * ensembleProb K M N n := by
  unfold meanClusterCount; rfl

/-- Right-hand side of the discrete finite Smoluchowski coagulation equation. -/
def discreteSmoluchowskiStep (K : AggKernel) (M : ℕ) (n : ℕ →₀ ℕ) (k : ℕ) : ℝ :=
  (1 / 2) * ∑ j ∈ Finset.Icc 1 (k - 1),
    (n (k - j) : ℝ) * ((n j : ℝ) - if k - j = j then 1 else 0) * K.rate (k - j) j -
  ∑ j ∈ Finset.Icc 1 M, (n k : ℝ) * ((n j : ℝ) - if k = j then 1 else 0) * K.rate k j

lemma discreteSmoluchowskiStep_def (K : AggKernel) (M : ℕ) (n : ℕ →₀ ℕ) (k : ℕ) :
    discreteSmoluchowskiStep K M n k =
      (1 / 2) * ∑ j ∈ Finset.Icc 1 (k - 1),
        (n (k - j) : ℝ) * ((n j : ℝ) - if k - j = j then 1 else 0) * K.rate (k - j) j -
      ∑ j ∈ Finset.Icc 1 M, (n k : ℝ) * ((n j : ℝ) - if k = j then 1 else 0) * K.rate k j := by
  unfold discreteSmoluchowskiStep; rfl

private lemma collision_sum_eq_smoluchowskiStep (K : AggKernel) {M : ℕ} {n' : ℕ →₀ ℕ}
    (hsupp : n'.support ⊆ Finset.Icc 1 M) (k : ℕ) :
    (∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M, transitionRate K n' a b *
      ((if k = a + b then 1 else 0) - (if k = a then 1 else 0) - (if k = b then 1 else 0))) =
    discreteSmoluchowskiStep K M n' k := by
  let h : ℕ → ℕ → ℝ := fun a b ↦
    K.rate a b * (n' a : ℝ) * ((n' b : ℝ) - if a = b then 1 else 0)
  have hh_symm : ∀ a b, h a b = h b a := fun a b ↦ by
    dsimp only [h]; rcases eq_or_ne a b with rfl | heq; · rfl
    simp only [heq, Ne.symm heq, ↓reduceIte, K.symm a b]; ring
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ show
      transitionRate K n' a b * ((if k = a + b then 1 else 0) -
        (if k = a then 1 else 0) - (if k = b then 1 else 0)) =
      (h a b * ((if k = a + b then 1 else 0) - (if k = a then 1 else 0) -
        (if k = b then 1 else 0))) / (1 + if a = b then 1 else 0) by
      unfold transitionRate; dsimp only [h]; ring,
    unordered_sum_eq_half_ordered_sum fun a b ↦ by
      rw [hh_symm a b]; simp only [Nat.add_comm a b]; ring]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h_gain :
      (∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, h a b * (if k = a + b then 1 else 0)) =
      ∑ j ∈ Finset.Icc 1 (k - 1),
        (n' (k - j) : ℝ) * ((n' j : ℝ) - if k - j = j then 1 else 0) * K.rate (k - j) j := by
    let Nmax := max M k
    have hM_sub : Finset.Icc 1 M ⊆ Finset.Icc 1 Nmax :=
      Finset.Icc_subset_Icc_right (le_max_left _ _)
    have h_ext : ∀ a b : ℕ, (a ∉ Finset.Icc 1 M ∨ b ∉ Finset.Icc 1 M) → h a b = 0 :=
      fun a b hab ↦ by
        rcases hab with ha | hb
        · simp [h, Finsupp.notMem_support_iff.mp fun hs ↦ ha (hsupp hs)]
        · have hnb : n' b = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ hb (hsupp hs)
          by_cases heq : a = b <;> simp [h, hnb, heq]
    rw [Finset.sum_subset hM_sub fun a _ haM ↦ Finset.sum_eq_zero fun b _ ↦ by
        rw [h_ext a b (Or.inl haM), zero_mul],
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_subset hM_sub fun b _ hbM ↦ by
        rw [h_ext a b (Or.inr hbM), zero_mul], Finset.sum_comm]
    have hk_sub : Finset.Icc 1 (k - 1) ⊆ Finset.Icc 1 Nmax := Finset.Icc_subset_Icc_right (by omega)
    rw [← Finset.sum_subset hk_sub fun b hbN hbk ↦ Finset.sum_eq_zero fun a haN ↦ by
        have := (Finset.mem_Icc.mp hbN).1; have := (Finset.mem_Icc.mp haN).1
        simp only [Finset.mem_Icc] at hbk
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (by omega), mul_zero]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    rw [Finset.sum_eq_single (k - j)
      (fun _ _ _ ↦ by rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (by omega), mul_zero])
      (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot),
      ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : k = k - j + j) hnot]; dsimp only [h]; ring
  have h_loss1 : (∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, h a b * (if k = a then 1 else 0)) =
      ∑ j ∈ Finset.Icc 1 M, (n' k : ℝ) * ((n' j : ℝ) - if k = j then 1 else 0) * K.rate k j := by
    by_cases hkM : k ∈ Finset.Icc 1 M
    · rw [Finset.sum_eq_single k (fun a _ ha_ne ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (Ne.symm ha_ne), mul_zero])
        (fun hnot ↦ absurd hkM hnot)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [↓reduceIte, mul_one, h]; ring
    · have hnk : n' k = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ hkM (hsupp hs)
      rw [Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
        have hka : k ≠ a := fun hk ↦ hkM (hk ▸ ha)
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hka, mul_zero],
        Finset.sum_eq_zero fun _ _ ↦ by simp [hnk]]
  have h_loss2 : (∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, h a b * (if k = b then 1 else 0)) =
      ∑ j ∈ Finset.Icc 1 M, (n' k : ℝ) * ((n' j : ℝ) - if k = j then 1 else 0) * K.rate k j := by
    rw [Finset.sum_comm, show (∑ b ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 M,
        h a b * (if k = b then 1 else 0)) =
        ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, h a b * (if k = a then 1 else 0) from
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hh_symm a b], h_loss1]
  rw [h_gain, h_loss1, h_loss2]; unfold discreteSmoluchowskiStep; ring

private lemma sum_merge_k_rate (K : AggKernel) {M N : ℕ}
    (hNM : N + 1 ≤ M) (n' : FeasibleDist M (N + 1)) (k : ℕ) :
    (∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
      if CanMerge n'.1 a b then (mergeDist n'.1 a b k : ℝ) * transitionRate K n'.1 a b else 0) =
    parentRate K n'.1 * (n'.1 k : ℝ) + discreteSmoluchowskiStep K M n'.1 k := by
  have hsupp := n'.support_subset_Icc_one_M (by omega) hNM
  rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ show
      (if CanMerge n'.1 a b then (mergeDist n'.1 a b k : ℝ) * transitionRate K n'.1 a b else 0) =
        transitionRate K n'.1 a b * ((n'.1 k : ℝ) + (if k = a + b then 1 else 0) -
          (if k = a then 1 else 0) - (if k = b then 1 else 0)) by
      have ha1 := (Finset.mem_Icc.mp ha).1; by_cases hcm : CanMerge n'.1 a b
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcm h), mergeDist_apply_real hcm k]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcm),
          transitionRate_eq_zero_of_not_canMerge K ha1 (le_trans ha1 (Finset.mem_Icc.mp hb).1) hcm,
          zero_mul]]
  simp_rw [show ∀ a b : ℕ, transitionRate K n'.1 a b * ((n'.1 k : ℝ) +
      (if k = a + b then 1 else 0) - (if k = a then 1 else 0) - (if k = b then 1 else 0)) =
      (n'.1 k : ℝ) * transitionRate K n'.1 a b + transitionRate K n'.1 a b *
      ((if k = a + b then 1 else 0) - (if k = a then 1 else 0) - (if k = b then 1 else 0))
    from fun _ _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← parentRate_eq_Icc_sum K hsupp, collision_sum_eq_smoluchowskiStep K hsupp k]; ring

/-- Exact generation-to-generation balance for $\langle n_k \rangle_{M,N}$ under the master
equation. -/
theorem meanClusterCount_sub_rateWeightedParent (K : AggKernel) {M N : ℕ}
    (hN : 1 ≤ N) (hNM : N + 1 ≤ M) (k : ℕ) :
    meanClusterCount K M N k - (∑ n' ∈ ensembleFinset M (N + 1),
        ensembleProb K M (N + 1) n' * parentRate K n'.1 * (n'.1 k : ℝ)) /
        meanParentRate K M (N + 1) =
      (2 / ((N : ℝ) * (N + 1) * meanEnsembleKernel K M (N + 1))) * ∑ n' ∈ ensembleFinset M (N + 1),
        ensembleProb K M (N + 1) n' * discreteSmoluchowskiStep K M n'.1 k := by
  have hK_pos := meanEnsembleKernel_pos K (by omega) hNM
  have hRK : meanParentRate K M (N + 1) =
      ((N : ℝ) * (N + 1) / 2) * meanEnsembleKernel K M (N + 1) := by
    have h := meanParentRate_eq_mul_meanEnsembleKernel K M (N + 1) (by omega)
    rw [Nat.cast_succ N] at h; convert h using 2; ring
  have h_mean : meanClusterCount K M N k =
      (∑ n' ∈ ensembleFinset M (N + 1),
        ensembleProb K M (N + 1) n' * parentRate K n'.1 * (n'.1 k : ℝ)) /
        meanParentRate K M (N + 1) +
      (∑ n' ∈ ensembleFinset M (N + 1),
        ensembleProb K M (N + 1) n' * discreteSmoluchowskiStep K M n'.1 k) /
        meanParentRate K M (N + 1) := by
    unfold meanClusterCount; simp_rw [ensembleProb_step K hNM]
    rw [sum_ensemble_weighted K M N (meanParentRate K M (N + 1)) (fun m ↦ (m k : ℝ)),
      Finset.sum_congr rfl fun n' _ ↦ show
        ensembleProb K M (N + 1) n' * ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
          (if CanMerge n'.1 a b then (mergeDist n'.1 a b k : ℝ) * transitionRate K n'.1 a b
           else 0) =
        ensembleProb K M (N + 1) n' * parentRate K n'.1 * (n'.1 k : ℝ) +
          ensembleProb K M (N + 1) n' * discreteSmoluchowskiStep K M n'.1 k by
        rw [sum_merge_k_rate K hNM n' k]; ring, Finset.sum_add_distrib, add_div]
  rw [h_mean, add_sub_cancel_left, hRK]
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have : (N : ℝ) + 1 ≠ 0 := by positivity
  have : meanEnsembleKernel K M (N + 1) ≠ 0 := ne_of_gt hK_pos; field_simp

/-- Exact discrete Smoluchowski evolution whenever the parent total rate $R(\mathbf{n}')$
is uniform across $\mathcal{E}_{M,N+1}$ (such as the constant and sum kernels). -/
theorem meanClusterCount_sub_parent (K : AggKernel) {M N : ℕ}
    (hN : 1 ≤ N) (hNM : N + 1 ≤ M) (k : ℕ)
    (hunif : ∀ n' ∈ ensembleFinset M (N + 1), parentRate K n'.1 = meanParentRate K M (N + 1)) :
    meanClusterCount K M N k - meanClusterCount K M (N + 1) k =
      (2 / ((N : ℝ) * (N + 1) * meanEnsembleKernel K M (N + 1))) *
        ∑ n' ∈ ensembleFinset M (N + 1), ensembleProb K M (N + 1) n' *
          ((1 / 2) * ∑ j ∈ Finset.Icc 1 (k - 1),
            (n'.1 (k - j) : ℝ) * ((n'.1 j : ℝ) - if k - j = j then 1 else 0) * K.rate (k - j) j -
          ∑ j ∈ Finset.Icc 1 M,
            (n'.1 k : ℝ) * ((n'.1 j : ℝ) - if k = j then 1 else 0) * K.rate k j) := by
  have hR_ne : meanParentRate K M (N + 1) ≠ 0 := ne_of_gt (meanParentRate_pos K (by omega) hNM)
  have h_parent : (∑ n' ∈ ensembleFinset M (N + 1),
      ensembleProb K M (N + 1) n' * parentRate K n'.1 * (n'.1 k : ℝ)) /
      meanParentRate K M (N + 1) = meanClusterCount K M (N + 1) k := by
    rw [Finset.sum_congr rfl fun n' hn' ↦ show
        ensembleProb K M (N + 1) n' * parentRate K n'.1 * (n'.1 k : ℝ) =
        meanParentRate K M (N + 1) * ((n'.1 k : ℝ) * ensembleProb K M (N + 1) n') by
      rw [hunif n' hn']; ring, ← Finset.mul_sum, mul_div_cancel_left₀ _ hR_ne]; rfl
  rw [← h_parent]; exact meanClusterCount_sub_rateWeightedParent K hN hNM k

/-- Unconditional discrete Smoluchowski evolution for the constant kernel $K_{i,j} = 1$. -/
theorem meanClusterCount_sub_parent_const {M N : ℕ}
    (hN : 1 ≤ N) (hNM : N + 1 ≤ M) (k : ℕ) :
    meanClusterCount AggKernel.const M N k - meanClusterCount AggKernel.const M (N + 1) k =
      (2 / ((N : ℝ) * (N + 1) * meanEnsembleKernel AggKernel.const M (N + 1))) *
        ∑ n' ∈ ensembleFinset M (N + 1), ensembleProb AggKernel.const M (N + 1) n' *
          discreteSmoluchowskiStep AggKernel.const M n'.1 k := by
  refine meanClusterCount_sub_parent AggKernel.const hN hNM k fun n' _ ↦ ?_; unfold meanParentRate
  let c : ℝ := ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) / 2
  rw [parentRate_const n' (by omega) hNM, Finset.sum_congr rfl fun m _ ↦ show
      ensembleProb AggKernel.const M (N + 1) m * parentRate AggKernel.const m.1 =
      ensembleProb AggKernel.const M (N + 1) m * c by rw [parentRate_const m (by omega) hNM],
    ← Finset.sum_mul, sum_ensembleProb_eq_one AggKernel.const (by omega) hNM, one_mul]

/-- Offspring transition probability conditioned on a single parent distribution `nStar`. -/
def singleParentOffspringProb (K : AggKernel) (M N : ℕ) (nStar : FeasibleDist M (N + 1))
    (n : FeasibleDist M N) : ℝ :=
  (∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
    if CanMerge nStar.1 a b ∧ mergeDist nStar.1 a b = n.1
    then transitionRate K nStar.1 a b else 0) / parentRate K nStar.1

/-- Expected offspring $k$-mer count conditioned on a single parent distribution `nStar`. -/
def singleParentMeanCount (K : AggKernel) (M N : ℕ) (nStar : FeasibleDist M (N + 1)) (k : ℕ) : ℝ :=
  ∑ n ∈ ensembleFinset M N, (n.1 k : ℝ) * singleParentOffspringProb K M N nStar n

/-- Mean time step $\Delta t = \frac{2}{N(N+1) K(\mathbf{n}^*)}$ for a single parent state
$\mathbf{n}^* \in \mathcal{E}_{M,N+1}$. -/
def meanTimeStep (K : AggKernel) (N : ℕ) (nStar : ℕ →₀ ℕ) : ℝ :=
  2 / ((N : ℝ) * (N + 1) * meanKernel K (N + 1) nStar)

/-- Evaluating the single-step ensemble evolution at a single representative distribution
$\mathbf{n}^* \in \mathcal{E}_{M,N+1}$ yields the discrete Smoluchowski equation for every
aggregation kernel `K`. -/
theorem singleParentMeanCount_sub_div_dt (K : AggKernel) {M N : ℕ}
    (hN : 1 ≤ N) (hNM : N + 1 ≤ M) (nStar : FeasibleDist M (N + 1)) (k : ℕ) :
    (singleParentMeanCount K M N nStar k - (nStar.1 k : ℝ)) / meanTimeStep K N nStar.1 =
      discreteSmoluchowskiStep K M nStar.1 k := by
  have hR_ne : parentRate K nStar.1 ≠ 0 := ne_of_gt (parentRate_pos K nStar (by omega))
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have : (N : ℝ) + 1 ≠ 0 := by positivity
  have hdt : meanTimeStep K N nStar.1 = 1 / parentRate K nStar.1 := by
    unfold meanTimeStep meanKernel; rw [Nat.cast_succ N, add_sub_cancel_right]; field_simp
  have h_mean : singleParentMeanCount K M N nStar k =
      (nStar.1 k : ℝ) + discreteSmoluchowskiStep K M nStar.1 k / parentRate K nStar.1 := by
    unfold singleParentMeanCount singleParentOffspringProb
    simp_rw [← mul_div_assoc, ← Finset.sum_div,
      sum_offspring_count_mul_rate K nStar (fun m ↦ (m k : ℝ)), sum_merge_k_rate K hNM nStar k]
    field_simp
  rw [h_mean, add_sub_cancel_left, hdt]; field_simp

end

end Papers.arxiv_2009_07017
