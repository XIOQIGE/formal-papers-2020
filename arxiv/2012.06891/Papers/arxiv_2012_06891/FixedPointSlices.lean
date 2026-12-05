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

public import Papers.arxiv_2012_06891.BivariateEGF
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Fixed-Point Slice Generating Functions $R_m(x, y)$

This module formalizes the fixed-point slice exponential generating functions $R_m(x, y)$, the
power-series decomposition $R(x, y; q) = \sum_{m=0}^\infty R_m(x, y) q^m$, the $m = 0$ identity
$R_0(x, y) = 1$, and the explicit integral representation of $R_m(x, y)$ for all $m \ge 1$
(Corollary 1) from Toufik Mansour and Reza Rastegar, *Fixed points of a random restricted growth
sequence* (`arXiv:2012.06891v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_06891.egfFixedPointsSlice`,
  `Papers.arxiv_2012_06891.egfFixedPointsSlice_def`,
  `Papers.arxiv_2012_06891.egfFixedPointsSlice_eq_tsum_rgs`: fixed-point slice exponential
  generating function $R_m(x, y)$ and its sum over $\mathcal{R}_n$.
- `Papers.arxiv_2012_06891.summable_egfFixedPointsSlice`: summability of the series defining
  $R_m(x, y)$.
- `Papers.arxiv_2012_06891.egfFixedPointsSlice_zero`: $R_0(x, y) = 1$.
- `Papers.arxiv_2012_06891.hasSum_egfFixedPointsSlice`: slice decomposition
  $R(x, y; q) = \sum_{m=0}^\infty R_m(x, y) q^m$.
- `Papers.arxiv_2012_06891.egfFixedPointsSlice_eq_sub_integral`: Corollary 1 integral formula
  for $R_m(x, y)$ ($m \ge 1$).

## Source correspondence and errata

Source file: `main.tex` (`arXiv:2012.06891v1`), lines 249–260
(definition of $R_m(x, y)$ and Corollary 1):
- The display at `main.tex:251` omits the factorial denominator $1 / n!$, writing $x^n y^k$
  instead of $(x^n / n!) y^k$; `egfFixedPointsSlice` follows the prose ("exponential generating
  function") and Corollary 1 by including $1 / n!$.
- The prose at `main.tex:249` states that $\mathcal{R}_{n,0}$ is empty for $n \ge 0$, whereas for
  $n = 0$ the empty sequence lies in $\mathcal{R}_{0,0}$ ($S_{0,0} = 1$), yielding
  $R_0(x, y) = 1$.
-/

public section

open scoped Finset Nat ENNReal

namespace Papers.arxiv_2012_06891

open Combinatorics

/-- Exponential generating function $R_m(x, y)$ for restricted growth sequences in
$\mathcal{R}_{n,k}$ having exactly $m$ fixed points. -/
noncomputable def egfFixedPointsSlice (m : ℕ) (x y : ℝ) : ℝ :=
  ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1),
    ∑ _π ∈ (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = m), y ^ k) *
      (x ^ n / (n ! : ℝ))

/-- Unfolded definition of `egfFixedPointsSlice`. -/
theorem egfFixedPointsSlice_def (m : ℕ) (x y : ℝ) :
    egfFixedPointsSlice m x y =
      ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1),
        ∑ _π ∈ (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = m), y ^ k) *
          (x ^ n / (n ! : ℝ)) := by rfl

/-- Representation of `egfFixedPointsSlice m x y` as a single sum over $\pi \in \mathcal{R}_n$
with $\mathcal{F}_\pi = m$. -/
theorem egfFixedPointsSlice_eq_tsum_rgs (m : ℕ) (x y : ℝ) :
    egfFixedPointsSlice m x y =
      ∑' n : ℕ, (∑ π ∈ Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = m),
        y ^ π.numBlocks) * (x ^ n / (n ! : ℝ)) := by
  rw [egfFixedPointsSlice_def]
  refine tsum_congr fun n ↦ congrArg (· * _) ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
    (g := fun π : RestrictedGrowthSeq n ↦ π.numBlocks)
    (fun π _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le π.numBlocks_le))
    (fun π : RestrictedGrowthSeq n ↦ y ^ π.numBlocks)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = m)).filter
      (fun π ↦ π.numBlocks = k) = (rgsWithBlocks n k).filter (fun π ↦ numFixedPoints π = m) by
    ext π; simp [rgsWithBlocks_def, and_comm]]
  exact Finset.sum_congr rfl fun π hπ ↦ by rw [mem_rgsWithBlocks.1 (Finset.mem_filter.1 hπ).1]

/-- Summability of the exponential generating series defining `egfFixedPointsSlice m x y`. -/
theorem summable_egfFixedPointsSlice (m : ℕ) (x y : ℝ) :
    Summable fun n : ℕ ↦
      (∑ π ∈ Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = m),
        y ^ π.numBlocks) * (x ^ n / (n ! : ℝ)) := by
  refine Summable.of_norm_bounded (summable_egfFixedPoints |x| |y| 1) fun n ↦ ?_
  have hfac : |(n ! : ℝ)| = (n ! : ℝ) := abs_of_nonneg (Nat.cast_nonneg n !)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfac]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    |∑ π ∈ Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = m),
        y ^ π.numBlocks|
      ≤ ∑ π ∈ Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = m),
          |y ^ π.numBlocks| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ π ∈ Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = m),
          |y| ^ π.numBlocks * (1 : ℝ) ^ numFixedPoints π := by
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [abs_pow, one_pow, mul_one]
    _ ≤ ∑ π : RestrictedGrowthSeq n, |y| ^ π.numBlocks * (1 : ℝ) ^ numFixedPoints π :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity

/-- At $m = 0$, $R_0(x, y) = 1$. -/
@[simp]
theorem egfFixedPointsSlice_zero (x y : ℝ) : egfFixedPointsSlice 0 x y = 1 := by
  rw [egfFixedPointsSlice_eq_tsum_rgs, tsum_eq_single 0]
  · simp [RestrictedGrowthSeq.numBlocks_zero, RestrictedGrowthSeq.card_eq_bell]
  · intro n hn
    have hemp :
        Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = 0) = ∅ := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := one_le_numFixedPoints (Nat.pos_of_ne_zero hn) π
      omega
    simp [hemp]

/-- Power-series expansion $R(x, y; q) = \sum_{m=0}^\infty R_m(x, y) q^m$ for all $x, y, q \in
\mathbb{R}$. -/
theorem hasSum_egfFixedPointsSlice (x y q : ℝ) :
    HasSum (fun m : ℕ ↦ egfFixedPointsSlice m x y * q ^ m) (egfFixedPoints x y q) := by
  let F : ℕ × ℕ → ℝ := fun p ↦
    (∑ π ∈ Finset.univ.filter (fun π : RestrictedGrowthSeq p.2 ↦ numFixedPoints π = p.1),
      y ^ π.numBlocks) * (x ^ p.2 / (p.2 ! : ℝ)) * q ^ p.1
  have hvan : ∀ (n m : ℕ), m ∉ Finset.range (n + 1) → F (m, n) = 0 := fun n m hm ↦ by
    have hemp :
        Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = m) = ∅ := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      simp only [Finset.mem_range, not_lt] at hm
      have := numFixedPoints_le π
      omega
    simp [F, hemp]
  have hmaps : ∀ (n : ℕ), ∀ π ∈ (Finset.univ : Finset (RestrictedGrowthSeq n)),
      numFixedPoints π ∈ Finset.range (n + 1) :=
    fun n π _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (numFixedPoints_le π))
  have hF_abs_ne_top : (∑' p : ℕ × ℕ, ENNReal.ofReal |F p|) ≠ ⊤ := by
    rw [tsum_prod', tsum_comm]
    have hcol : ∀ n : ℕ, (∑' m : ℕ, ENNReal.ofReal |F (m, n)|) ≤
        ENNReal.ofReal ((∑ π : RestrictedGrowthSeq n,
          |y| ^ π.numBlocks * |q| ^ numFixedPoints π) * (|x| ^ n / (n ! : ℝ))) := fun n ↦ by
      rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun m hm ↦ by simp [hvan n m hm]),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.sum_fiberwise_of_maps_to (hmaps n)
        (fun π ↦ |y| ^ π.numBlocks * |q| ^ numFixedPoints π), Finset.sum_mul]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hfac : |(n ! : ℝ)| = (n ! : ℝ) := abs_of_nonneg (Nat.cast_nonneg n !)
      dsimp [F]
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_pow, hfac, mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun π hπ ↦ by rw [abs_pow, (Finset.mem_filter.1 hπ).2]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hcol)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
      (summable_egfFixedPoints |x| |y| |q|)]
    exact ENNReal.ofReal_ne_top
  have hF_sum : Summable F := Summable.of_norm <|
    (ENNReal.summable_toReal hF_abs_ne_top).congr fun p ↦ by
      rw [Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hfib_n : ∀ n : ℕ, HasSum (fun m : ℕ ↦ F (m, n))
      ((∑ π : RestrictedGrowthSeq n, y ^ π.numBlocks * q ^ numFixedPoints π) *
        (x ^ n / (n ! : ℝ))) := fun n ↦ by
    have heq : (∑ m ∈ Finset.range (n + 1), F (m, n)) =
        (∑ π : RestrictedGrowthSeq n, y ^ π.numBlocks * q ^ numFixedPoints π) *
          (x ^ n / (n ! : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (hmaps n)
        (fun π ↦ y ^ π.numBlocks * q ^ numFixedPoints π), Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [F]
      rw [mul_right_comm, Finset.sum_mul]
      refine congrArg (· * (x ^ n / (n ! : ℝ))) (Finset.sum_congr rfl fun π hπ ↦ ?_)
      rw [(Finset.mem_filter.1 hπ).2]
    exact heq ▸ hasSum_sum_of_ne_finset_zero (hvan n)
  have hswap : Summable (fun p : ℕ × ℕ ↦ F (p.2, p.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.2 hF_sum
  have htot : (∑' p : ℕ × ℕ, F (p.2, p.1)) = egfFixedPoints x y q :=
    (hswap.hasSum.prod_fiberwise hfib_n).unique
      (egfFixedPoints_eq_tsum_rgs x y q ▸ (summable_egfFixedPoints x y q).hasSum)
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff (f := F)).1 (htot ▸ hswap.hasSum) |>.prod_fiberwise
    fun m ↦ ?_
  rw [egfFixedPointsSlice_eq_tsum_rgs]
  exact ((summable_egfFixedPointsSlice m x y).hasSum.mul_right (q ^ m)).congr_fun fun _ ↦ rfl

private lemma eq_zero_of_hasSum_pow_zero {d : ℕ → ℝ} (hd : Summable fun m : ℕ ↦ |d m|)
    (hz : ∀ q : ℝ, 0 < q → q ≤ 1 → HasSum (fun m : ℕ ↦ d m * q ^ m) 0) : ∀ m : ℕ, d m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_contra hne
    have hpos : 0 < |d m| := abs_pos.2 hne
    have htail_abs : Summable fun k : ℕ ↦ |d (k + (m + 1))| := (summable_nat_add_iff (m + 1)).2 hd
    let M : ℝ := ∑' k : ℕ, |d (k + (m + 1))|
    have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ abs_nonneg _
    let q : ℝ := min 1 (|d m| / (2 * (M + 1)))
    have hq_pos : 0 < q := lt_min zero_lt_one (by positivity)
    have hq_le1 : q ≤ 1 := min_le_left _ _
    have hsplit := (hz q hq_pos hq_le1).summable.sum_add_tsum_nat_add (m + 1)
    rw [(hz q hq_pos hq_le1).tsum_eq, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun r hr ↦ by rw [ih r (Finset.mem_range.1 hr), zero_mul]), zero_add,
      show (∑' k : ℕ, d (k + (m + 1)) * q ^ (k + (m + 1))) =
        q ^ (m + 1) * ∑' k : ℕ, d (k + (m + 1)) * q ^ k by
          rw [← tsum_mul_left]
          exact tsum_congr fun k ↦ by rw [pow_add]; ring,
      pow_succ] at hsplit
    have htail_sum : Summable fun k : ℕ ↦ d (k + (m + 1)) * q ^ k :=
      Summable.of_norm_bounded htail_abs fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq_pos]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hq_pos.le hq_le1)
    have hdm_eq : d m = -(q * ∑' k : ℕ, d (k + (m + 1)) * q ^ k) :=
      mul_right_cancel₀ (pow_ne_zero m hq_pos.ne') (by linear_combination hsplit)
    have habs_dm : |d m| ≤ q * M := by
      rw [hdm_eq, abs_neg, abs_mul, abs_of_pos hq_pos]
      refine mul_le_mul_of_nonneg_left ?_ hq_pos.le
      have hn := norm_tsum_le_tsum_norm htail_sum.norm
      rw [Real.norm_eq_abs] at hn
      refine hn.trans (htail_sum.norm.tsum_le_tsum (fun k ↦ ?_) htail_abs)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq_pos]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hq_pos.le hq_le1)
    have hq_le : q ≤ |d m| / (2 * (M + 1)) := min_le_right _ _
    have hqM : q * (M + 1) ≤ |d m| / 2 :=
      (mul_le_mul_of_nonneg_right hq_le (by positivity)).trans_eq
        (by field_simp [show (M + 1 : ℝ) ≠ 0 by positivity])
    linarith

private noncomputable def sliceIntegralAux (r : ℕ) (x y : ℝ) : ℝ :=
  (1 / (r ! : ℝ)) * ∫ t in (0 : ℝ)..x,
    y ^ (r + 1) * t ^ r * Real.exp (y * (Real.exp (x - t) - 1) + ((r : ℝ) + 1) * (x - t))

private lemma hasSum_sliceIntegralAux (x y q : ℝ) :
    Summable (fun r : ℕ ↦ |sliceIntegralAux r x y * q ^ r|) ∧
      HasSum (fun r : ℕ ↦ sliceIntegralAux r x y * q ^ r)
        (∫ t in (0 : ℝ)..x, y * Real.exp (x - t + (1 + q * t) * y * Real.exp (x - t) - y)) := by
  let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc 0 x, isCompact_uIcc⟩
  let C₀ : ℝ := |y| * Real.exp (|y| * (Real.exp |x| + 1) + |x|)
  let B : ℝ := |q| * |x| * |y| * Real.exp |x|
  let f : ℕ → C(ℝ, ℝ) := fun r ↦ ⟨fun t ↦ (q ^ r / (r ! : ℝ)) * (y ^ (r + 1) * t ^ r *
    Real.exp (y * (Real.exp (x - t) - 1) + ((r : ℝ) + 1) * (x - t))), by fun_prop⟩
  have hf_eq : ∀ (r : ℕ) (t : ℝ), f r t =
      (y * Real.exp (y * (Real.exp (x - t) - 1) + (x - t))) *
        ((q * t * y * Real.exp (x - t)) ^ r / (r ! : ℝ)) := fun r t ↦ by
    change (q ^ r / (r ! : ℝ)) * (y ^ (r + 1) * t ^ r *
      Real.exp (y * (Real.exp (x - t) - 1) + ((r : ℝ) + 1) * (x - t))) = _
    rw [show y * (Real.exp (x - t) - 1) + ((r : ℝ) + 1) * (x - t) =
      (y * (Real.exp (x - t) - 1) + (x - t)) + (r : ℝ) * (x - t) by ring,
      Real.exp_add, Real.exp_nat_mul, pow_succ]
    ring
  have hf_bound : ∀ (r : ℕ), ∀ t ∈ Set.uIcc 0 x, |f r t| ≤ C₀ * (B ^ r / (r ! : ℝ)) := by
    intro r t ht
    rw [Set.mem_uIcc] at ht
    have ht_abs : |t| ≤ |x| := by
      rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> cases abs_cases x <;> cases abs_cases t <;> linarith
    have hxt_le : x - t ≤ |x| := by
      rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> cases abs_cases x <;> linarith
    have hg0 : |y * Real.exp (y * (Real.exp (x - t) - 1) + (x - t))| ≤ C₀ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg y)
      have hy_le : y * (Real.exp (x - t) - 1) ≤ |y| * |Real.exp (x - t) - 1| := by
        rw [← abs_mul]; exact le_abs_self _
      have hexp_sub : |Real.exp (x - t) - 1| ≤ Real.exp |x| + 1 := by
        have := (Real.exp_pos (x - t)).le
        have := Real.exp_le_exp.2 hxt_le
        cases abs_cases (Real.exp (x - t) - 1) <;> linarith
      have := mul_le_mul_of_nonneg_left hexp_sub (abs_nonneg y)
      linarith
    have hg1 : |q * t * y * Real.exp (x - t)| ≤ B := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht_abs (abs_nonneg q)) (abs_nonneg y))
        (Real.exp_le_exp.2 hxt_le) (by positivity) (by positivity)
    have hfac : |(r ! : ℝ)| = (r ! : ℝ) := abs_of_nonneg (Nat.cast_nonneg r !)
    rw [hf_eq, abs_mul, abs_div, abs_pow, hfac]
    exact mul_le_mul hg0 (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hg1 r)
      (by positivity)) (by positivity) (by dsimp [C₀]; positivity)
  have hmaj : Summable fun r : ℕ ↦ C₀ * (B ^ r / (r ! : ℝ)) :=
    ((Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp B :
      HasSum (fun r : ℕ ↦ B ^ r / (r ! : ℝ)) (Real.exp B)).summable).mul_left C₀
  have hC0B : ∀ r : ℕ, 0 ≤ C₀ * (B ^ r / (r ! : ℝ)) := fun r ↦ by dsimp [C₀, B]; positivity
  have hnorm_sum : Summable fun r : ℕ ↦ ‖(f r).restrict K‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun r ↦ (ContinuousMap.norm_le ((f r).restrict K) (hC0B r)).2 fun ⟨t, ht⟩ ↦ by
        rw [Real.norm_eq_abs]; exact hf_bound r t ht)
      hmaj
  have hint_eq : ∀ r : ℕ, (∫ t in (0 : ℝ)..x, f r t) = sliceIntegralAux r x y * q ^ r :=
    fun r ↦ by
    change (∫ t in (0 : ℝ)..x, (q ^ r / (r ! : ℝ)) * _) = _
    rw [intervalIntegral.integral_const_mul]
    dsimp [sliceIntegralAux]
    ring
  have hhasSum := (intervalIntegral.hasSum_intervalIntegral_of_summable_norm hnorm_sum).congr_fun
    fun r ↦ (hint_eq r).symm
  have hint_rhs : (∫ t in (0 : ℝ)..x, ∑' r : ℕ, f r t) =
      ∫ t in (0 : ℝ)..x, y * Real.exp (x - t + (1 + q * t) * y * Real.exp (x - t) - y) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      have hexp_t : HasSum (fun r : ℕ ↦ (q * t * y * Real.exp (x - t)) ^ r / (r ! : ℝ))
          (Real.exp (q * t * y * Real.exp (x - t))) :=
        Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp _
      rw [((hexp_t.mul_left (y * Real.exp (y * (Real.exp (x - t) - 1) + (x - t)))).congr_fun
        fun r ↦ hf_eq r t).tsum_eq, mul_assoc, ← Real.exp_add]
      congr 2
      ring
  rw [hint_rhs] at hhasSum
  exact ⟨Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun r ↦ by
    rw [← hint_eq r, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      simpa [Real.norm_eq_abs] using hf_bound r t (Set.uIoc_subset_uIcc ht))
    (hmaj.mul_right |x - 0|), hhasSum⟩

/-- Explicit integral formula for the fixed-point slice generating function $R_m(x, y)$ for every
$m \ge 1$:
$R_m(x, y) = \frac{1}{(m-1)!} \int_0^x y^m t^{m-1} e^{y(e^{x-t}-1) + m(x-t)} \, dt -
\frac{1}{m!} \int_0^x y^{m+1} t^m e^{y(e^{x-t}-1) + (m+1)(x-t)} \, dt$. -/
theorem egfFixedPointsSlice_eq_sub_integral {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    egfFixedPointsSlice m x y =
      (1 / ((m - 1)! : ℝ)) *
        (∫ t in (0 : ℝ)..x,
          y ^ m * t ^ (m - 1) *
            Real.exp (y * (Real.exp (x - t) - 1) + (m : ℝ) * (x - t))) -
      (1 / (m ! : ℝ)) *
        (∫ t in (0 : ℝ)..x,
          y ^ (m + 1) * t ^ m *
            Real.exp (y * (Real.exp (x - t) - 1) + ((m : ℝ) + 1) * (x - t))) := by
  let c : ℕ → ℝ := fun k ↦
    if k = 0 then 1 else sliceIntegralAux (k - 1) x y - sliceIntegralAux k x y
  have hc0_eq : 1 + sliceIntegralAux 0 x y = Real.exp (y * (Real.exp x - 1)) := by
    have h0 := egfFixedPoints_eq_exp_add_integral x y 0
    rw [egfFixedPoints_zero_right] at h0
    have hint0 : (∫ t in (0 : ℝ)..x,
        ((0 : ℝ) - 1) * y * Real.exp (x - t + (1 + 0 * t) * y * Real.exp (x - t) - y)) =
        -sliceIntegralAux 0 x y := by
      dsimp [sliceIntegralAux]
      rw [Nat.cast_one, div_one, one_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [pow_one, pow_zero, mul_one, Nat.cast_zero, zero_add, one_mul, neg_mul_eq_neg_mul]
      congr 1
      · ring
      · congr 1; ring
    linarith
  have hc_hasSum : ∀ q : ℝ, HasSum (fun k : ℕ ↦ c k * q ^ k) (egfFixedPoints x y q) := fun q ↦ by
    obtain ⟨_, hI⟩ := hasSum_sliceIntegralAux x y q
    set Iq := ∫ t in (0 : ℝ)..x, y * Real.exp (x - t + (1 + q * t) * y * Real.exp (x - t) - y)
    have hI' : HasSum (fun k : ℕ ↦ sliceIntegralAux k x y * q ^ k)
        ((Iq - sliceIntegralAux 0 x y) +
          ∑ i ∈ Finset.range 1, sliceIntegralAux i x y * q ^ i) := by
      simpa [Finset.sum_range_one] using hI
    have hshift1 := (hasSum_nat_add_iff (f := fun k ↦ sliceIntegralAux k x y * q ^ k) 1).2 hI'
    have hmul_q : HasSum (fun r : ℕ ↦ sliceIntegralAux r x y * q ^ (r + 1)) (q * Iq) :=
      (hI.mul_left q).congr_fun fun r ↦ by rw [pow_succ]; ring
    have hdiff : HasSum (fun k : ℕ ↦ c (k + 1) * q ^ (k + 1))
        (q * Iq - (Iq - sliceIntegralAux 0 x y)) :=
      (hmul_q.sub hshift1).congr_fun fun r ↦ by simp [c, sub_mul]
    have hfull := (hasSum_nat_add_iff (f := fun k ↦ c k * q ^ k) 1).1 hdiff
    simp only [Finset.sum_range_one, pow_zero, mul_one, c, ↓reduceIte] at hfull
    have hval : q * Iq - (Iq - sliceIntegralAux 0 x y) + 1 = egfFixedPoints x y q := by
      rw [egfFixedPoints_eq_exp_add_integral, show (∫ t in (0 : ℝ)..x,
          (q - 1) * y * Real.exp (x - t + (1 + q * t) * y * Real.exp (x - t) - y)) =
          (q - 1) * Iq by
        dsimp [Iq]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
      linarith
    exact hval ▸ hfull
  have hc_abs : Summable fun k : ℕ ↦ |c k| := by
    have h1 : Summable fun r : ℕ ↦ |sliceIntegralAux r x y| := by
      simpa using (hasSum_sliceIntegralAux x y 1).1
    exact (summable_nat_add_iff 1).1 <| Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun r ↦ abs_sub _ _) (h1.add ((summable_nat_add_iff 1).2 h1))
  have hR_abs : Summable fun k : ℕ ↦ |egfFixedPointsSlice k x y| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      ((hasSum_egfFixedPointsSlice |x| |y| 1).summable)
    simp only [one_pow, mul_one, egfFixedPointsSlice_eq_tsum_rgs, ← Real.norm_eq_abs]
    have hsn := (summable_egfFixedPointsSlice k x y).norm
    refine (norm_tsum_le_tsum_norm hsn).trans
      (hsn.tsum_le_tsum (fun n ↦ ?_) (summable_egfFixedPointsSlice k |x| |y|))
    have hfac : |(n ! : ℝ)| = (n ! : ℝ) := abs_of_nonneg (Nat.cast_nonneg n !)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfac]
    exact mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_pow])) (by positivity)
  let d : ℕ → ℝ := fun k ↦ egfFixedPointsSlice k x y - c k
  have hdm := eq_zero_of_hasSum_pow_zero
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_sub _ _) (hR_abs.add hc_abs))
    (fun q _ _ ↦ by
      simpa [d, sub_mul] using (hasSum_egfFixedPointsSlice x y q).sub (hc_hasSum q))
    m
  have heq_m :
      egfFixedPointsSlice m x y = sliceIntegralAux (m - 1) x y - sliceIntegralAux m x y := by
    dsimp [d, c] at hdm
    simp only [show m ≠ 0 by omega, ↓reduceIte] at hdm
    linarith
  rw [heq_m]
  dsimp [sliceIntegralAux]
  have hm_sub : m - 1 + 1 = m := by omega
  rw [hm_sub, show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast hm_sub]

end Papers.arxiv_2012_06891
