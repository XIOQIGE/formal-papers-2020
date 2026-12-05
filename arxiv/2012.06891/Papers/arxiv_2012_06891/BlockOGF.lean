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

public import Papers.arxiv_2012_06891.WordDecomp
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Block Ordinary Generating Functions $Q_k(X; q)$ and Recurrence

This module formalizes the closed-form rational formulas and linear recurrence for the block
ordinary generating functions $Q_k(X; q)$ from Section 2 of Toufik Mansour and Reza Rastegar,
*Fixed points of a random restricted growth sequence* (`arXiv:2012.06891v1`), both in
`PowerSeries ℂ` and analytically on the convergence disk $k \|x\| < 1$.

## Main declarations

- `Papers.arxiv_2012_06891.ogfFixedPointsBlockSlice`,
  `Papers.arxiv_2012_06891.coeff_ogfFixedPointsBlockSlice`,
  `Papers.arxiv_2012_06891.ogfFixedPointsBlockSlice_self`,
  `Papers.arxiv_2012_06891.ogfFixedPointsBlockSlice_eq_of_lt`:
  generating function of $\{\pi \in \mathcal{R}_{n,k} : \mathcal{F}_\pi = i\}$ and its
  rational product formula $i X^{k+1} \prod_{j=i}^k (1 - j X)^{-1}$.
- `Papers.arxiv_2012_06891.ogfFixedPointsBlock_eq`,
  `Papers.arxiv_2012_06891.ogfFixedPointsBlock_zero`,
  `Papers.arxiv_2012_06891.summable_ogfFixedPointsBlockSeries`,
  `Papers.arxiv_2012_06891.ogfFixedPointsBlockSeries_eq`:
  rational closed form of $Q_k(X; q)$ in `PowerSeries ℂ` and on the disk $k \|x\| < 1$.
- `Papers.arxiv_2012_06891.ogfFixedPointsBlock_one`,
  `Papers.arxiv_2012_06891.one_sub_X_mul_ogfFixedPointsBlock_one`,
  `Papers.arxiv_2012_06891.ogfFixedPointsBlock_recurrence`,
  `Papers.arxiv_2012_06891.ogfFixedPointsBlockSeries_recurrence`:
  base case $Q_1(X; q) = q X (1 - X)^{-1}$ and linear recurrence
  $(1 - k X) Q_k(X; q) - X Q_{k-1}(X; q) = q^{k-1}(q - 1) X^k$.

## Source correspondence

Source file: `main.tex` (`arXiv:2012.06891v1`):
- Lines 320–333 (`\eqref{eqA1}`): rational formulas for the fixed-point slices of $Q_k(x; q)$,
  summation over $1 \le i \le k$, base case $Q_1(x; q)$, and recurrence for $Q_k(x; q)$.
-/

public section

open scoped Finset Nat ENNReal

namespace Papers.arxiv_2012_06891

open Combinatorics

/-! ### Closed Form of $Q_k(X; q)$ in `PowerSeries ℂ` and on the Analytic Disk -/

private lemma coeff_inv_one_sub_C_mul_X (c : ℂ) (n : ℕ) :
    PowerSeries.coeff n (1 - PowerSeries.C c * PowerSeries.X)⁻¹ = c ^ n := by
  suffices h : (1 - PowerSeries.C c * PowerSeries.X)⁻¹ = PowerSeries.mk (c ^ ·) by
    rw [h, PowerSeries.coeff_mk]
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp), mul_comm]
  ext m; rcases m with _ | m
  · simp
  · rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simp [pow_succ']

/-- Formal ordinary generating function $\sum_{n \ge 0} |\{\pi \in \mathcal{R}_{n,k} :
\mathcal{F}_\pi = i\}| X^n$ for a single fixed-point count $i$. -/
noncomputable def ogfFixedPointsBlockSlice (k i : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (#((rgsWithBlocks n k).filter fun π ↦ numFixedPoints π = i) : ℂ)

theorem ogfFixedPointsBlockSlice_def (k i : ℕ) :
    ogfFixedPointsBlockSlice k i =
      PowerSeries.mk fun n ↦
        (#((rgsWithBlocks n k).filter fun π ↦ numFixedPoints π = i) : ℂ) := by
  rfl

@[simp]
theorem coeff_ogfFixedPointsBlockSlice (k i n : ℕ) :
    PowerSeries.coeff n (ogfFixedPointsBlockSlice k i) =
      (#((rgsWithBlocks n k).filter fun π ↦ numFixedPoints π = i) : ℂ) :=
  PowerSeries.coeff_mk n _

/-- For $k \ge 1$, the fixed-point slice generating function at $i = k$ equals
$X^k (1 - k X)^{-1}$. -/
theorem ogfFixedPointsBlockSlice_self {k : ℕ} (hk : 1 ≤ k) :
    ogfFixedPointsBlockSlice k k =
      PowerSeries.X ^ k * (1 - PowerSeries.C (k : ℂ) * PowerSeries.X)⁻¹ := by
  ext n; rw [coeff_ogfFixedPointsBlockSlice, PowerSeries.coeff_X_pow_mul']
  split_ifs with hnk
  · rw [card_rgsWithBlocks_filter_numFixedPoints_eq_self hk hnk, coeff_inv_one_sub_C_mul_X]
    push_cast; rfl
  · simp [rgsWithBlocks_eq_empty_of_lt (show n < k by omega)]

/-- For $1 \le i < k$, the generating function of $\{\pi \in \mathcal{R}_{n,k} :
\mathcal{F}_\pi = i\}$ equals $i X^{k+1} \prod_{j=i}^k (1 - j X)^{-1}$ in `PowerSeries ℂ`. -/
theorem ogfFixedPointsBlockSlice_eq_of_lt {k i : ℕ} (hi : 1 ≤ i) (hik : i < k) :
    ogfFixedPointsBlockSlice k i =
      PowerSeries.C (i : ℂ) * PowerSeries.X ^ (k + 1) *
        ∏ j ∈ Finset.Icc i k, (1 - PowerSeries.C (j : ℂ) * PowerSeries.X)⁻¹ := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = i + d + 1 := ⟨k - i - 1, by omega⟩
  clear hik
  induction d with
  | zero =>
    rw [show Finset.Icc i (i + 0 + 1) = {i, i + 1} by ext j; simp; omega,
      Finset.prod_pair (by omega)]
    ext n; rcases n with _ | m
    · simp [rgsWithBlocks_eq_empty_of_lt (show 0 < i + 0 + 1 by omega)]
    · rw [coeff_ogfFixedPointsBlockSlice, Nat.add_zero,
        card_rgsWithBlocks_filter_succ_blocks hi (le_refl i), Nat.cast_sum,
        show PowerSeries.C (i : ℂ) * PowerSeries.X ^ (i + 2) *
          ((1 - PowerSeries.C (i : ℂ) * PowerSeries.X)⁻¹ *
            (1 - PowerSeries.C ((i + 1 : ℕ) : ℂ) * PowerSeries.X)⁻¹) =
          PowerSeries.X * ((PowerSeries.C (i : ℂ) * (PowerSeries.X ^ (i + 1) *
            (1 - PowerSeries.C (i : ℂ) * PowerSeries.X)⁻¹)) *
            (1 - PowerSeries.C ((i + 1 : ℕ) : ℂ) * PowerSeries.X)⁻¹) by ring,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q ↦
          PowerSeries.coeff p (PowerSeries.C (i : ℂ) * (PowerSeries.X ^ (i + 1) *
            (1 - PowerSeries.C (i : ℂ) * PowerSeries.X)⁻¹)) *
          PowerSeries.coeff q
            (1 - PowerSeries.C ((i + 1 : ℕ) : ℂ) * PowerSeries.X)⁻¹),
        show Finset.Ioo i (m + 1) = (Finset.range (m + 1)).filter (i + 1 ≤ ·) by
          ext p; simp; omega, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', coeff_inv_one_sub_C_mul_X]
      split_ifs with hip
      · rw [card_rgsWithBlocks_filter_numFixedPoints_eq_self hi (by omega),
          coeff_inv_one_sub_C_mul_X, show p - i = p - (i + 1) + 1 by omega, pow_succ']
        push_cast; ring
      · simp
  | succ d ih =>
    set k' := i + d + 1
    have hstep : ogfFixedPointsBlockSlice (k' + 1) i =
        PowerSeries.X * (ogfFixedPointsBlockSlice k' i *
          (1 - PowerSeries.C ((k' + 1 : ℕ) : ℂ) * PowerSeries.X)⁻¹) := by
      ext n; rcases n with _ | m
      · simp [rgsWithBlocks_eq_empty_of_lt (show 0 < k' + 1 by omega)]
      · rw [coeff_ogfFixedPointsBlockSlice, PowerSeries.coeff_succ_X_mul,
          card_rgsWithBlocks_filter_succ_blocks (by omega) (by omega), Nat.cast_sum,
          PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q ↦
            PowerSeries.coeff p (ogfFixedPointsBlockSlice k' i) *
              PowerSeries.coeff q
                (1 - PowerSeries.C ((k' + 1 : ℕ) : ℂ) * PowerSeries.X)⁻¹),
          ← Finset.sum_subset
            (fun p hp ↦ Finset.mem_range.2 (Finset.mem_Ioo.1 hp).2)]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [coeff_ogfFixedPointsBlockSlice, coeff_inv_one_sub_C_mul_X]; push_cast; rfl
        · intro p hp hnot
          have hle : p ≤ k' := by simp at hp hnot; omega
          rcases lt_or_eq_of_le hle with hlt | rfl
          · simp [rgsWithBlocks_eq_empty_of_lt hlt]
          · simp [rgsWithBlocks_diag_eq_singleton, show k' ≠ i by omega]
    change ogfFixedPointsBlockSlice (k' + 1) i =
      PowerSeries.C (i : ℂ) * PowerSeries.X ^ (k' + 2) *
        ∏ j ∈ Finset.Icc i (k' + 1), (1 - PowerSeries.C (j : ℂ) * PowerSeries.X)⁻¹
    rw [hstep, ih, show Finset.Icc i (k' + 1) = insert (k' + 1) (Finset.Icc i k') by
      ext j; simp; omega, Finset.prod_insert (by simp)]; ring

/-- Closed-form rational expression for `ogfFixedPointsBlock k q` in `PowerSeries ℂ` for every
$k \ge 1$ and $q \in \mathbb{C}$. -/
theorem ogfFixedPointsBlock_eq {k : ℕ} (hk : 1 ≤ k) (q : ℂ) :
    ogfFixedPointsBlock k q =
      PowerSeries.C (q ^ k) * PowerSeries.X ^ k *
        (1 - PowerSeries.C (k : ℂ) * PowerSeries.X)⁻¹ +
      ∑ i ∈ Finset.Ico 1 k,
        PowerSeries.C ((i : ℂ) * q ^ i) * PowerSeries.X ^ (k + 1) *
          ∏ j ∈ Finset.Icc i k, (1 - PowerSeries.C (j : ℂ) * PowerSeries.X)⁻¹ := by
  have hpart : ogfFixedPointsBlock k q =
      ∑ i ∈ Finset.Icc 1 k, PowerSeries.C (q ^ i) * ogfFixedPointsBlockSlice k i := by
    ext n; rw [coeff_ogfFixedPointsBlock, map_sum]
    simp_rw [PowerSeries.coeff_C_mul, coeff_ogfFixedPointsBlockSlice]
    rcases lt_or_ge n k with hlt | hnk
    · simp [rgsWithBlocks_eq_empty_of_lt hlt]
    · rw [← Finset.sum_fiberwise_of_maps_to (fun π hπ ↦ Finset.mem_Icc.2
        ⟨one_le_numFixedPoints (by omega) π,
          (mem_rgsWithBlocks.1 hπ) ▸ numFixedPoints_le_numBlocks π⟩)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconst : ∑ π ∈ (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = i),
          q ^ numFixedPoints π =
          ∑ _π ∈ (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = i), q ^ i :=
        Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.1 hπ).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hpart, show Finset.Icc 1 k = insert k (Finset.Ico 1 k) by ext i; simp; omega,
    Finset.sum_insert (by simp), ogfFixedPointsBlockSlice_self hk]
  congr 1; · ring
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [ogfFixedPointsBlockSlice_eq_of_lt (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2,
    map_mul, map_natCast]; ring

private def EvalAt (P : PowerSeries ℂ) (x v : ℂ) : Prop :=
  Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n P * x ^ n‖) ∧
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n P * x ^ n) v

private lemma evalAt_C (c x : ℂ) : EvalAt (PowerSeries.C c) x c := by
  have h0 : ∀ n ≠ 0, PowerSeries.coeff n (PowerSeries.C c) * x ^ n = 0 :=
    fun n hn ↦ by simp [PowerSeries.coeff_C, hn]
  exact ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦
    by simp [h0 n (Finset.notMem_singleton.1 hn)], by simpa using hasSum_single 0 h0⟩

private lemma evalAt_one (x : ℂ) : EvalAt 1 x 1 := by simpa using evalAt_C 1 x

private lemma evalAt_X (x : ℂ) : EvalAt PowerSeries.X x x := by
  have h1 : ∀ n ≠ 1, PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * x ^ n = 0 :=
    fun n hn ↦ by simp [PowerSeries.coeff_X, hn]
  exact ⟨summable_of_ne_finset_zero (s := {1}) fun n hn ↦
    by simp [h1 n (Finset.notMem_singleton.1 hn)], by simpa using hasSum_single 1 h1⟩

private lemma evalAt_add {P₁ P₂ : PowerSeries ℂ} {x v₁ v₂ : ℂ}
    (h₁ : EvalAt P₁ x v₁) (h₂ : EvalAt P₂ x v₂) : EvalAt (P₁ + P₂) x (v₁ + v₂) :=
  ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [map_add, add_mul]; exact norm_add_le _ _) (h₁.1.add h₂.1),
   (h₁.2.add h₂.2).congr_fun fun n ↦ by rw [map_add, add_mul]⟩

private lemma evalAt_sub {P₁ P₂ : PowerSeries ℂ} {x v₁ v₂ : ℂ}
    (h₁ : EvalAt P₁ x v₁) (h₂ : EvalAt P₂ x v₂) : EvalAt (P₁ - P₂) x (v₁ - v₂) :=
  ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [map_sub, sub_mul]; exact norm_sub_le _ _) (h₁.1.add h₂.1),
   (h₁.2.sub h₂.2).congr_fun fun n ↦ by rw [map_sub, sub_mul]⟩

private lemma evalAt_mul {P₁ P₂ : PowerSeries ℂ} {x v₁ v₂ : ℂ}
    (h₁ : EvalAt P₁ x v₁) (h₂ : EvalAt P₂ x v₂) : EvalAt (P₁ * P₂) x (v₁ * v₂) := by
  let f₁ : ℕ → ℂ := fun n ↦ PowerSeries.coeff n P₁ * x ^ n
  let f₂ : ℕ → ℂ := fun n ↦ PowerSeries.coeff n P₂ * x ^ n
  have hterm : ∀ n : ℕ, PowerSeries.coeff n (P₁ * P₂) * x ^ n =
      ∑ kl ∈ Finset.antidiagonal n, f₁ kl.1 * f₂ kl.2 := fun n ↦ by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kl hkl ↦ by
      dsimp [f₁, f₂]; rw [← Finset.mem_antidiagonal.1 hkl, pow_add]; ring
  let σ : (Σ n : ℕ, {kl // kl ∈ Finset.antidiagonal n}) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ s.2.1
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.2 rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hkl⟩⟩ ↦ by cases Finset.mem_antidiagonal.1 hkl; rfl
      right_inv := fun _ ↦ rfl }
  have hσ : Summable fun s : Σ n : ℕ, {kl // kl ∈ Finset.antidiagonal n} ↦
      ‖f₁ s.2.1.1‖ * ‖f₂ s.2.1.2‖ :=
    σ.summable_iff.2 (Summable.mul_of_nonneg h₁.1 h₂.1
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  have hnorm_sum :
      Summable fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n, ‖f₁ kl.1‖ * ‖f₂ kl.2‖ := by
    have hsig := (summable_sigma_of_nonneg
      (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 hσ
    refine hsig.2.congr fun n ↦ ?_
    rw [tsum_fintype]
    exact Finset.sum_attach (Finset.antidiagonal n) (fun kl ↦ ‖f₁ kl.1‖ * ‖f₂ kl.2‖)
  have hnorm : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (P₁ * P₂) * x ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [hterm n]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ le_of_eq (norm_mul _ _)))
      hnorm_sum
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h₁.1 h₂.1
  rw [h₁.2.tsum_eq, h₂.2.tsum_eq] at htsum
  exact ⟨hnorm, ((tsum_congr hterm).trans htsum.symm) ▸ hnorm.of_norm.hasSum⟩

private lemma evalAt_pow {P : PowerSeries ℂ} {x v : ℂ} (h : EvalAt P x v) :
    ∀ m : ℕ, EvalAt (P ^ m) x (v ^ m)
  | 0 => by simpa using evalAt_one x
  | m + 1 => pow_succ P m ▸ pow_succ v m ▸ evalAt_mul (evalAt_pow h m) h

private lemma evalAt_finset_sum {ι : Type*} (s : Finset ι) (P : ι → PowerSeries ℂ) (v : ι → ℂ)
    (x : ℂ) (h : ∀ i ∈ s, EvalAt (P i) x (v i)) : EvalAt (∑ i ∈ s, P i) x (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evalAt_C 0 x
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact evalAt_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma evalAt_finset_prod {ι : Type*} (s : Finset ι) (P : ι → PowerSeries ℂ) (v : ι → ℂ)
    (x : ℂ) (h : ∀ i ∈ s, EvalAt (P i) x (v i)) : EvalAt (∏ i ∈ s, P i) x (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evalAt_one x
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact evalAt_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma evalAt_inv_one_sub_C_mul_X {c x : ℂ} (hcx : ‖c * x‖ < 1) :
    EvalAt (1 - PowerSeries.C c * PowerSeries.X)⁻¹ x (1 - c * x)⁻¹ := by
  have hterm : ∀ n : ℕ,
      PowerSeries.coeff n (1 - PowerSeries.C c * PowerSeries.X)⁻¹ * x ^ n = (c * x) ^ n :=
    fun n ↦ by rw [coeff_inv_one_sub_C_mul_X, mul_pow]
  exact ⟨(summable_geometric_of_lt_one (norm_nonneg _) hcx).congr fun n ↦ by rw [hterm n, norm_pow],
    (hasSum_geometric_of_norm_lt_one hcx).congr_fun hterm⟩

/-! ### Block Recurrence for $Q_k(X; q)$ -/

/-- At $k = 0$, the block generating function $Q_0(X; q)$ equals $1$. -/
@[simp]
theorem ogfFixedPointsBlock_zero (q : ℂ) : ogfFixedPointsBlock 0 q = 1 := by
  ext n; rcases n with _ | n
  · rw [coeff_ogfFixedPointsBlock]
    have huniv : rgsWithBlocks 0 0 = Finset.univ := by
      ext π; simp [RestrictedGrowthSeq.numBlocks_zero]
    simp [huniv, RestrictedGrowthSeq.card_eq_bell]
  · simp [coeff_ogfFixedPointsBlock, rgsWithBlocks_zero_right_of_pos (Nat.succ_pos n)]

private lemma evalAt_ogfFixedPointsBlock {k : ℕ} {x : ℂ} (hkx : (k : ℝ) * ‖x‖ < 1) (q : ℂ) :
    EvalAt (ogfFixedPointsBlock k q) x
      (if k = 0 then 1
       else x ^ k * q ^ k / (1 - (k : ℂ) * x) +
         ∑ i ∈ Finset.Ico 1 k,
           (i : ℂ) * x ^ (k + 1) * q ^ i / ∏ j ∈ Finset.Icc i k, (1 - (j : ℂ) * x)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simpa [ogfFixedPointsBlock_zero] using evalAt_one x
  · simp only [hkpos.ne', ↓reduceIte]; rw [ogfFixedPointsBlock_eq hkpos q]
    have hdisk : ∀ j ≤ k, ‖(j : ℂ) * x‖ < 1 := fun j hj ↦ by
      rw [norm_mul, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) (norm_nonneg x)).trans_lt hkx
    refine evalAt_add ?_ (evalAt_finset_sum _ _ _ x fun i hi ↦ ?_)
    · convert evalAt_mul (evalAt_mul (evalAt_C (q ^ k) x) (evalAt_pow (evalAt_X x) k))
        (evalAt_inv_one_sub_C_mul_X (hdisk k (le_refl k))) using 1; ring
    · convert evalAt_mul (evalAt_mul (evalAt_C ((i : ℂ) * q ^ i) x)
        (evalAt_pow (evalAt_X x) (k + 1)))
        (evalAt_finset_prod (Finset.Icc i k) _ (fun j ↦ (1 - (j : ℂ) * x)⁻¹) x
          fun j hj ↦ evalAt_inv_one_sub_C_mul_X (hdisk j (Finset.mem_Icc.1 hj).2)) using 1
      rw [Finset.prod_inv_distrib]; ring

/-- On the open disk $k \|x\| < 1$, the analytic fixed-point block series
`ogfFixedPointsBlockSeries k x q` is summable. -/
theorem summable_ogfFixedPointsBlockSeries {k : ℕ} {x : ℂ} (hkx : (k : ℝ) * ‖x‖ < 1) (q : ℂ) :
    Summable fun n : ℕ ↦ (∑ π ∈ rgsWithBlocks n k, q ^ numFixedPoints π) * x ^ n :=
  (evalAt_ogfFixedPointsBlock hkx q).2.summable.congr fun n ↦ by rw [coeff_ogfFixedPointsBlock]

/-- Closed-form rational identity for the analytic generating function
`ogfFixedPointsBlockSeries k x q` on the convergence disk $k \|x\| < 1$ for $k \ge 1$. -/
theorem ogfFixedPointsBlockSeries_eq {k : ℕ} (hk : 1 ≤ k) {x : ℂ}
    (hkx : (k : ℝ) * ‖x‖ < 1) (q : ℂ) :
    ogfFixedPointsBlockSeries k x q =
      x ^ k * q ^ k / (1 - (k : ℂ) * x) +
        ∑ i ∈ Finset.Ico 1 k,
          (i : ℂ) * x ^ (k + 1) * q ^ i / ∏ j ∈ Finset.Icc i k, (1 - (j : ℂ) * x) := by
  rw [ogfFixedPointsBlockSeries_def]
  have hev := (evalAt_ogfFixedPointsBlock hkx q).2
  simp only [show k ≠ 0 by omega, ↓reduceIte] at hev
  exact (tsum_congr fun n ↦ by rw [coeff_ogfFixedPointsBlock]).symm.trans hev.tsum_eq

/-- At $k = 1$, $Q_1(X; q) = q X (1 - X)^{-1}$ in `PowerSeries ℂ`. -/
theorem ogfFixedPointsBlock_one (q : ℂ) :
    ogfFixedPointsBlock 1 q = PowerSeries.C q * PowerSeries.X * (1 - PowerSeries.X)⁻¹ := by
  simpa using ogfFixedPointsBlock_eq (le_refl 1) q

/-- Cleared-denominator identity $(1 - X) Q_1(X; q) = q X$ in `PowerSeries ℂ`. -/
theorem one_sub_X_mul_ogfFixedPointsBlock_one (q : ℂ) :
    (1 - PowerSeries.X) * ogfFixedPointsBlock 1 q = PowerSeries.C q * PowerSeries.X := by
  rw [ogfFixedPointsBlock_one, show (1 - PowerSeries.X) *
      (PowerSeries.C q * PowerSeries.X * (1 - PowerSeries.X)⁻¹) =
      PowerSeries.C q * PowerSeries.X * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) by ring,
    PowerSeries.mul_inv_cancel _ (by simp), mul_one]

/-- Linear recurrence $(1 - k X) Q_k(X; q) - X Q_{k-1}(X; q) = q^{k-1}(q - 1) X^k$ in
`PowerSeries ℂ` for every $k \ge 1$. -/
theorem ogfFixedPointsBlock_recurrence {k : ℕ} (hk : 1 ≤ k) (q : ℂ) :
    (1 - PowerSeries.C (k : ℂ) * PowerSeries.X) * ogfFixedPointsBlock k q -
      PowerSeries.X * ogfFixedPointsBlock (k - 1) q =
      PowerSeries.C (q ^ (k - 1) * (q - 1)) * PowerSeries.X ^ k := by
  have hinv : ∀ m : ℕ, (1 - PowerSeries.C (m : ℂ) * PowerSeries.X) *
      (1 - PowerSeries.C (m : ℂ) * PowerSeries.X)⁻¹ = 1 :=
    fun m ↦ PowerSeries.mul_inv_cancel _ (by simp)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.sub_self, ogfFixedPointsBlock_zero, mul_one, Nat.cast_one, map_one, one_mul,
      one_sub_X_mul_ogfFixedPointsBlock_one, pow_zero, pow_one, map_sub]; ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, ogfFixedPointsBlock_eq hk q,
      ogfFixedPointsBlock_eq (by omega) q, mul_add, Finset.mul_sum]
    have hfirst : (1 - PowerSeries.C ((m + 2 : ℕ) : ℂ) * PowerSeries.X) *
        (PowerSeries.C (q ^ (m + 2)) * PowerSeries.X ^ (m + 2) *
          (1 - PowerSeries.C ((m + 2 : ℕ) : ℂ) * PowerSeries.X)⁻¹) =
        PowerSeries.C (q ^ (m + 2)) * PowerSeries.X ^ (m + 2) := by
      linear_combination (PowerSeries.C (q ^ (m + 2)) * PowerSeries.X ^ (m + 2)) * hinv (m + 2)
    have hsum_simp : ∑ i ∈ Finset.Ico 1 (m + 2),
        (1 - PowerSeries.C ((m + 2 : ℕ) : ℂ) * PowerSeries.X) *
          (PowerSeries.C ((i : ℂ) * q ^ i) * PowerSeries.X ^ (m + 2 + 1) *
            ∏ j ∈ Finset.Icc i (m + 2), (1 - PowerSeries.C (j : ℂ) * PowerSeries.X)⁻¹) =
        ∑ i ∈ Finset.Ico 1 (m + 2),
          PowerSeries.C ((i : ℂ) * q ^ i) * PowerSeries.X ^ (m + 3) *
            ∏ j ∈ Finset.Icc i (m + 1), (1 - PowerSeries.C (j : ℂ) * PowerSeries.X)⁻¹ :=
      Finset.sum_congr rfl fun i hi ↦ by
        have := (Finset.mem_Ico.1 hi).2
        rw [show Finset.Icc i (m + 2) = insert (m + 2) (Finset.Icc i (m + 1)) by
            ext j; simp; omega,
          Finset.prod_insert (by simp)]
        linear_combination (PowerSeries.C ((i : ℂ) * q ^ i) * PowerSeries.X ^ (m + 3) *
          ∏ j ∈ Finset.Icc i (m + 1), (1 - PowerSeries.C (j : ℂ) * PowerSeries.X)⁻¹) *
          hinv (m + 2)
    have hsum_rhs : PowerSeries.X * ∑ i ∈ Finset.Ico 1 (m + 1),
        PowerSeries.C ((i : ℂ) * q ^ i) * PowerSeries.X ^ (m + 1 + 1) *
          ∏ j ∈ Finset.Icc i (m + 1), (1 - PowerSeries.C (j : ℂ) * PowerSeries.X)⁻¹ =
        ∑ i ∈ Finset.Ico 1 (m + 1),
          PowerSeries.C ((i : ℂ) * q ^ i) * PowerSeries.X ^ (m + 3) *
            ∏ j ∈ Finset.Icc i (m + 1), (1 - PowerSeries.C (j : ℂ) * PowerSeries.X)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfirst, hsum_simp, show Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
      ext i; simp; omega, Finset.sum_insert (by simp), Finset.Icc_self, Finset.prod_singleton,
      mul_add, hsum_rhs]
    simp only [map_mul, map_sub, map_pow, map_one]
    linear_combination -(PowerSeries.C q ^ (m + 1) * PowerSeries.X ^ (m + 2)) * hinv (m + 1)

/-- Analytic block recurrence $(1 - k x) Q_k(x; q) - x Q_{k-1}(x; q) = x^k q^{k-1}(q - 1)$
on the convergence disk $k \|x\| < 1$ for $k \ge 1$. -/
theorem ogfFixedPointsBlockSeries_recurrence {k : ℕ} (hk : 1 ≤ k) {x : ℂ}
    (hkx : (k : ℝ) * ‖x‖ < 1) (q : ℂ) :
    (1 - (k : ℂ) * x) * ogfFixedPointsBlockSeries k x q -
      x * ogfFixedPointsBlockSeries (k - 1) x q = x ^ k * q ^ (k - 1) * (q - 1) := by
  have eval_series : ∀ {r : ℕ}, (r : ℝ) * ‖x‖ < 1 →
      EvalAt (ogfFixedPointsBlock r q) x (ogfFixedPointsBlockSeries r x q) := fun {r} hr ↦ by
    obtain ⟨hn, hs⟩ := evalAt_ogfFixedPointsBlock hr q
    have heq : ogfFixedPointsBlockSeries r x q =
        ∑' n : ℕ, PowerSeries.coeff n (ogfFixedPointsBlock r q) * x ^ n := by
      rw [ogfFixedPointsBlockSeries_def]
      exact tsum_congr fun n ↦ by rw [coeff_ogfFixedPointsBlock]
    exact ⟨hn, heq ▸ hs.tsum_eq ▸ hs⟩
  have hkx' : ((k - 1 : ℕ) : ℝ) * ‖x‖ < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le k 1))
      (norm_nonneg x)).trans_lt hkx
  have hlhs := evalAt_sub
    (evalAt_mul
      (evalAt_sub (evalAt_one x) (evalAt_mul (evalAt_C (k : ℂ) x) (evalAt_X x)))
      (eval_series hkx))
    (evalAt_mul (evalAt_X x) (eval_series hkx'))
  rw [ogfFixedPointsBlock_recurrence hk q] at hlhs
  have hrhs :=
    evalAt_mul (evalAt_C (q ^ (k - 1) * (q - 1)) x) (evalAt_pow (evalAt_X x) k)
  linear_combination hlhs.2.unique hrhs.2

end Papers.arxiv_2012_06891
