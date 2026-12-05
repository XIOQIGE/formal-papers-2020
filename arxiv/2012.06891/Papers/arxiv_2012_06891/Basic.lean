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

public import PaperLib.Combinatorics.Enumerative.RestrictedGrowth
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Basic Definitions for Fixed Points of Random Restricted Growth Sequences

This module formalizes the foundational combinatorial, probabilistic, and generating-function
definitions from Section 1 of Toufik Mansour and Reza Rastegar, *Fixed points of a random
restricted growth sequence* (`arXiv:2012.06891v1`):

1. Fixed points $\mathcal{F}_\pi$ of a restricted growth sequence $\pi \in \mathcal{R}_n$ and
   their characterization as the length of the maximal record prefix of $\pi$.
2. The block-count slices $\mathcal{R}_{n,k}$, the uniform probability distributions on
   $\mathcal{R}_{n,k}$ and $\mathcal{R}_n$, the induced law of $\mathcal{F}_n$, and its
   expectation $E(\mathcal{F}_n)$.
3. The ordinary generating functions $Q_k(X; q)$ and $Q(X, Y; q)$, the bivariate exponential
   generating function $R(x, y; q)$, the total fixed-points exponential generating function
   $T(x) = \partial_q R(x, 1; q)|_{q=1}$, and the shifted Bell series $\Theta_n(t)$.

## Main declarations

- `Papers.arxiv_2012_06891.IsFixedPoint`, `Papers.arxiv_2012_06891.fixedPoints`,
  `Papers.arxiv_2012_06891.numFixedPoints`, `Papers.arxiv_2012_06891.maxRecordPrefixLen`,
  `Papers.arxiv_2012_06891.numFixedPoints_eq_maxRecordPrefixLen`: fixed points and record-prefix
  length of a restricted growth sequence.
- `Papers.arxiv_2012_06891.rgsWithBlocks`, `Papers.arxiv_2012_06891.uniformRGSBlockPMF`,
  `Papers.arxiv_2012_06891.uniformRGSPMF`, `Papers.arxiv_2012_06891.fixedPointCountPMF`,
  `Papers.arxiv_2012_06891.expectedFixedPoints`: $\mathcal{R}_{n,k}$, uniform sampling laws,
  and $E(\mathcal{F}_n)$.
- `Papers.arxiv_2012_06891.condExpPowFixedPoints`,
  `Papers.arxiv_2012_06891.condExpPowFixedPoints_eq_expectation`,
  `Papers.arxiv_2012_06891.condExpPowFixedPoints_eq_cond_uniformRGSPMF`,
  `Papers.arxiv_2012_06891.ogfFixedPointsBlock`,
  `Papers.arxiv_2012_06891.ogfFixedPointsBlockSeries`,
  `Papers.arxiv_2012_06891.ogfFixedPointsBivariate`,
  `Papers.arxiv_2012_06891.ogfFixedPointsCoeffX`,
  `Papers.arxiv_2012_06891.hasSum_coeff_ogfFixedPointsBivariate`: $Q_k(x; q)$ and $Q(x, y; q)$.
- `Papers.arxiv_2012_06891.egfFixedPoints`, `Papers.arxiv_2012_06891.egfFixedPointsComplex`,
  `Papers.arxiv_2012_06891.egfTotalFixedPoints`: $R(x, y; q)$ and $T(x)$.
- `Papers.arxiv_2012_06891.thetaBell`, `Papers.arxiv_2012_06891.thetaBell_eq_sum_choose_bell`:
  shifted Dobiński series $\Theta_n(t)$ and its explicit Bell-polynomial expansion.

## Source correspondence

Source file: `main.tex` (`arXiv:2012.06891v1`):
- Lines 176–213: fixed points $\mathcal{F}_\pi$, record-prefix identity, $\mathcal{R}_n$,
  $\mathcal{R}_{n,k}$, uniform laws $\pi_{(n,k)}$ and $\pi_{(n)}$, and $\mathcal{F}_n$.
- Lines 229–240: $Q_k(x; q)$, $Q(x, y; q)$, and $R(x, y; q)$.
- Lines 262–265: $T(x)$.
- Lines 278–287: $\Theta_n(t)$ and shifted Bell sum identity.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2012_06891/Errata.lean`:
- In Equation `\eqref{R_def}` (`main.tex:236`), `egfFixedPoints` formalizes the primary Borel
  definition $\sum_{n \ge 0} ([x^n] Q(x, y; q)) x^n / n!$ used in Theorem 1.1; the secondary
  display on the right-hand side of `main.tex:236` omits $q^{\mathcal{F}_n}$, writes $B_n$ in place
  of $S_{n,k}$, and drops the $k = 0$ term.
-/

public section

open scoped Finset Nat ENNReal

namespace Papers.arxiv_2012_06891

open Combinatorics

/-! ### Fixed Points and Record Prefixes of Restricted Growth Sequences -/

section FixedPoints
variable {n : ℕ}

/-- Position `i : Fin n` is a fixed point of `π` if its $1$-based value `π.oneBased i` equals its
$1$-based position `i.1 + 1` (equivalently, `π i = i.1`). -/
def IsFixedPoint (π : RestrictedGrowthSeq n) (i : Fin n) : Prop :=
  π.oneBased i = i.1 + 1

theorem isFixedPoint_def (π : RestrictedGrowthSeq n) (i : Fin n) :
    IsFixedPoint π i ↔ π.oneBased i = i.1 + 1 := by
  rfl

@[simp]
theorem isFixedPoint_iff (π : RestrictedGrowthSeq n) (i : Fin n) :
    IsFixedPoint π i ↔ π i = i.1 := by
  rw [isFixedPoint_def, RestrictedGrowthSeq.oneBased_apply, add_right_cancel_iff]

instance instDecidablePredIsFixedPoint (π : RestrictedGrowthSeq n) :
    DecidablePred (IsFixedPoint π) :=
  fun i ↦ decidable_of_iff (π i = i.1) (isFixedPoint_iff π i).symm

/-- The finite set of fixed positions of a restricted growth sequence `π`. -/
def fixedPoints (π : RestrictedGrowthSeq n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ π i = i.1

theorem fixedPoints_def (π : RestrictedGrowthSeq n) :
    fixedPoints π = Finset.univ.filter fun i ↦ π i = i.1 := by
  rfl

@[simp]
theorem mem_fixedPoints {π : RestrictedGrowthSeq n} {i : Fin n} :
    i ∈ fixedPoints π ↔ π i = i.1 := by
  simp [fixedPoints_def]

theorem mem_fixedPoints_iff_isFixedPoint {π : RestrictedGrowthSeq n} {i : Fin n} :
    i ∈ fixedPoints π ↔ IsFixedPoint π i := by
  rw [mem_fixedPoints, isFixedPoint_iff]

/-- The number of fixed points $\mathcal{F}_\pi$ of a restricted growth sequence `π`. -/
def numFixedPoints (π : RestrictedGrowthSeq n) : ℕ :=
  #(fixedPoints π)

theorem numFixedPoints_def (π : RestrictedGrowthSeq n) :
    numFixedPoints π = #(fixedPoints π) := by
  rfl

@[simp]
theorem numFixedPoints_zero (π : RestrictedGrowthSeq 0) : numFixedPoints π = 0 := by
  simp [numFixedPoints_def, fixedPoints_def]

/-- The fixed positions of `π` form the initial segment `{i : Fin n | i.1 < numFixedPoints π}`. -/
theorem fixedPoints_eq_filter_lt (π : RestrictedGrowthSeq n) :
    fixedPoints π = Finset.univ.filter fun i : Fin n ↦ i.1 < numFixedPoints π := by
  rcases (fixedPoints π).eq_empty_or_nonempty with hemp | hne
  · have h0 : numFixedPoints π = 0 := by rw [numFixedPoints_def, hemp, Finset.card_empty]
    rw [hemp, h0]
    ext i
    simp
  · obtain ⟨i₀, hi₀, hi₀max⟩ := (fixedPoints π).exists_max_image (fun i : Fin n ↦ i.1) hne
    have hi₀_eq : π i₀ = i₀.1 := mem_fixedPoints.1 hi₀
    have hset : fixedPoints π = Finset.univ.filter fun i : Fin n ↦ i.1 ≤ i₀.1 := by
      ext i
      simp only [mem_fixedPoints, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        exact hi₀max i (mem_fixedPoints.2 hi)
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Fin.ext heq ▸ hi₀_eq
        · exact π.eq_coe_of_lt_of_eq_coe hi₀_eq (Fin.lt_def.2 hlt)
    have hcard : numFixedPoints π = i₀.1 + 1 := by
      rw [numFixedPoints_def, hset]
      have hbij : #(Finset.univ.filter fun i : Fin n ↦ i.1 ≤ i₀.1) =
          #(Finset.range (i₀.1 + 1)) := by
        refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hi).2)
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro k hk
          have hk_le : k ≤ i₀.1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          exact ⟨⟨k, hk_le.trans_lt i₀.isLt⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hk_le⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hset, hcard]
    ext i
    simp

/-- An index `i : Fin n` is a fixed point of `π` if and only if `i.1 < numFixedPoints π`. -/
theorem apply_eq_coe_iff_lt_numFixedPoints (π : RestrictedGrowthSeq n) (i : Fin n) :
    π i = i.1 ↔ i.1 < numFixedPoints π := by
  rw [← mem_fixedPoints, fixedPoints_eq_filter_lt]
  simp

/-- Every restricted growth sequence of length `n ≥ 1` has at least `1` fixed point
(at index `0`). -/
theorem one_le_numFixedPoints (hn : 1 ≤ n) (π : RestrictedGrowthSeq n) :
    1 ≤ numFixedPoints π := by
  have h0 : π ⟨0, hn⟩ = (⟨0, hn⟩ : Fin n).1 := π.apply_zero hn
  have hlt := (apply_eq_coe_iff_lt_numFixedPoints π ⟨0, hn⟩).1 h0
  omega

/-- The number of fixed points is at most `π.numBlocks`. -/
theorem numFixedPoints_le_numBlocks (π : RestrictedGrowthSeq n) :
    numFixedPoints π ≤ π.numBlocks := by
  rcases Nat.eq_zero_or_pos (numFixedPoints π) with h0 | hpos
  · omega
  · have hle_n : numFixedPoints π ≤ n := by
      rw [numFixedPoints_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    let imax : Fin n := ⟨numFixedPoints π - 1, by omega⟩
    have himax : π imax = imax.1 :=
      (apply_eq_coe_iff_lt_numFixedPoints π imax).2 (by simp [imax]; omega)
    have hlt := π.apply_lt_numBlocks imax
    rw [himax] at hlt
    dsimp [imax] at hlt
    omega

/-- The number of fixed points is at most `n`. -/
theorem numFixedPoints_le (π : RestrictedGrowthSeq n) : numFixedPoints π ≤ n :=
  (numFixedPoints_le_numBlocks π).trans π.numBlocks_le

/-- A restricted growth sequence has a positive number of fixed points iff `0 < n`. -/
theorem numFixedPoints_pos_iff (π : RestrictedGrowthSeq n) :
    0 < numFixedPoints π ↔ 0 < n :=
  ⟨fun h ↦ by have := numFixedPoints_le π; omega, fun hn ↦ one_le_numFixedPoints hn π⟩

/-- Decidability of `RestrictedGrowthSeq.IsRecord` at each position. -/
local instance instDecidablePredIsRecord (π : RestrictedGrowthSeq n) :
    DecidablePred π.IsRecord :=
  fun i ↦ decidable_of_iff (∀ j : Fin n, j < i → π j < π i) (π.isRecord_def i).symm

/-- The length of the maximal prefix of `π` whose elements are all records of `π`. -/
def maxRecordPrefixLen (π : RestrictedGrowthSeq n) : ℕ :=
  ((Finset.range (n + 1)).filter fun m ↦ ∀ i : Fin n, i.1 < m → π.IsRecord i).sup id

theorem maxRecordPrefixLen_def (π : RestrictedGrowthSeq n) :
    maxRecordPrefixLen π =
      ((Finset.range (n + 1)).filter fun m ↦ ∀ i : Fin n, i.1 < m → π.IsRecord i).sup id := by
  rfl

/-- `numFixedPoints π` equals the length of the maximal prefix of `π` consisting of records. -/
theorem numFixedPoints_eq_maxRecordPrefixLen (π : RestrictedGrowthSeq n) :
    numFixedPoints π = maxRecordPrefixLen π := by
  rw [maxRecordPrefixLen_def]
  refine le_antisymm ?_ ?_
  · have hmem : numFixedPoints π ∈
        (Finset.range (n + 1)).filter fun m ↦ ∀ i : Fin n, i.1 < m → π.IsRecord i := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (numFixedPoints_le π)), ?_⟩
      intro i hi
      exact π.isRecord_of_eq_coe ((apply_eq_coe_iff_lt_numFixedPoints π i).2 hi)
    exact Finset.le_sup (f := id) hmem
  · refine Finset.sup_le fun m hm ↦ ?_
    obtain ⟨hm_range, hm_rec⟩ := Finset.mem_filter.1 hm
    have hm_le : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm_range)
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact Nat.zero_le _
    · let im : Fin n := ⟨m - 1, by omega⟩
      have him_eq : π im = im.1 := by
        rw [π.eq_coe_iff_forall_le_isRecord]
        intro j hj
        exact hm_rec j (by have := Fin.le_def.1 hj; dsimp [im] at this; omega)
      have hlt := (apply_eq_coe_iff_lt_numFixedPoints π im).1 him_eq
      dsimp [im] at hlt ⊢
      omega

end FixedPoints

/-! ### Block Slices $\mathcal{R}_{n,k}$ and Uniform Sampling Distributions -/

/-- The constant-zero restricted growth sequence of length `n` (single block for `n ≥ 1`). -/
def constZeroRGS (n : ℕ) : RestrictedGrowthSeq n :=
  ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _⟩

@[simp]
theorem constZeroRGS_apply (n : ℕ) (i : Fin n) : constZeroRGS n i = 0 := by
  rfl

local instance instNonemptyRestrictedGrowthSeq (n : ℕ) : Nonempty (RestrictedGrowthSeq n) :=
  ⟨constZeroRGS n⟩

/-- Every Bell number `n.bell` is strictly positive. -/
theorem bell_pos (n : ℕ) : 0 < n.bell := by
  rw [← RestrictedGrowthSeq.card_eq_bell]
  exact Fintype.card_pos

/-- The canonical identity restricted growth sequence `i ↦ i.1` of length `n`, having `n` fixed
points and `n` blocks. -/
def identityRGS (n : ℕ) : RestrictedGrowthSeq n where
  toFun i := i.1
  isRestrictedGrowth' i := by
    dsimp only
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · omega
    · let prev : Fin n := ⟨i.1 - 1, by omega⟩
      have hmem : prev ∈ Finset.univ.filter (· < i) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Fin.lt_def]; dsimp [prev]; omega⟩
      have hle := Finset.le_sup (f := fun j : Fin n ↦ j.1 + 1) hmem
      dsimp [prev] at hle
      omega

@[simp]
theorem identityRGS_apply (n : ℕ) (i : Fin n) : identityRGS n i = i.1 := by
  rfl

@[simp]
theorem numFixedPoints_identityRGS (n : ℕ) : numFixedPoints (identityRGS n) = n := by
  simp [numFixedPoints_def, fixedPoints_def]

@[simp]
theorem numBlocks_identityRGS (n : ℕ) : (identityRGS n).numBlocks = n :=
  le_antisymm (identityRGS n).numBlocks_le
    (by simpa using numFixedPoints_le_numBlocks (identityRGS n))

/-- The finite subset $\mathcal{R}_{n,k}$ of restricted growth sequences of length `n` with
`k` blocks. -/
noncomputable def rgsWithBlocks (n k : ℕ) : Finset (RestrictedGrowthSeq n) :=
  Finset.univ.filter fun π ↦ π.numBlocks = k

theorem rgsWithBlocks_def (n k : ℕ) :
    rgsWithBlocks n k = Finset.univ.filter fun π ↦ π.numBlocks = k := by
  rfl

@[simp]
theorem mem_rgsWithBlocks {n k : ℕ} {π : RestrictedGrowthSeq n} :
    π ∈ rgsWithBlocks n k ↔ π.numBlocks = k := by
  simp [rgsWithBlocks_def]

@[simp]
theorem card_rgsWithBlocks (n k : ℕ) : #(rgsWithBlocks n k) = n.stirlingSecond k :=
  RestrictedGrowthSeq.card_filter_numBlocks_eq_stirlingSecond n k

theorem rgsWithBlocks_eq_empty_of_lt {n k : ℕ} (h : n < k) : rgsWithBlocks n k = ∅ := by
  rw [← Finset.card_eq_zero, card_rgsWithBlocks]
  exact Nat.stirlingSecond_eq_zero_of_lt h

theorem rgsWithBlocks_zero_right_of_pos {n : ℕ} (hn : 1 ≤ n) : rgsWithBlocks n 0 = ∅ := by
  ext π
  simp only [mem_rgsWithBlocks, Finset.notMem_empty, iff_false]
  exact ((π.numBlocks_pos_iff).2 hn).ne'

/-- Uniform probability distribution $\pi_{(n,k)}$ on $\mathcal{R}_{n,k}$. -/
noncomputable def uniformRGSBlockPMF (n k : ℕ) (h : (rgsWithBlocks n k).Nonempty) :
    PMF (RestrictedGrowthSeq n) :=
  PMF.ofFinset
    (fun π ↦ if π ∈ rgsWithBlocks n k then ((n.stirlingSecond k : ℝ≥0∞))⁻¹ else 0)
    (rgsWithBlocks n k)
    (by
      have hcard_ne : (n.stirlingSecond k : ℝ≥0∞) ≠ 0 := by
        rw [← card_rgsWithBlocks]
        exact Nat.cast_ne_zero.2 h.card_pos.ne'
      have hsum : ∑ π ∈ rgsWithBlocks n k,
          (if π ∈ rgsWithBlocks n k then ((n.stirlingSecond k : ℝ≥0∞))⁻¹ else 0) =
          #(rgsWithBlocks n k) • ((n.stirlingSecond k : ℝ≥0∞))⁻¹ := by
        rw [← Finset.sum_const]
        exact Finset.sum_congr rfl fun π hπ ↦ by simp [hπ]
      rw [hsum, card_rgsWithBlocks, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel hcard_ne (ENNReal.natCast_ne_top _))
    (fun π hπ ↦ by simp [hπ])

theorem uniformRGSBlockPMF_apply (n k : ℕ) (h : (rgsWithBlocks n k).Nonempty)
    (π : RestrictedGrowthSeq n) :
    uniformRGSBlockPMF n k h π =
      if π ∈ rgsWithBlocks n k then ((n.stirlingSecond k : ℝ≥0∞))⁻¹ else 0 := by
  rfl

theorem toReal_uniformRGSBlockPMF_of_mem {n k : ℕ} (h : (rgsWithBlocks n k).Nonempty)
    {π : RestrictedGrowthSeq n} (hπ : π ∈ rgsWithBlocks n k) :
    (uniformRGSBlockPMF n k h π).toReal = 1 / (n.stirlingSecond k : ℝ) := by
  rw [uniformRGSBlockPMF_apply]
  simp only [hπ, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Uniform probability distribution $\pi_{(n)}$ on $\mathcal{R}_n$. -/
noncomputable def uniformRGSPMF (n : ℕ) : PMF (RestrictedGrowthSeq n) :=
  PMF.ofFintype (fun _ ↦ ((n.bell : ℝ≥0∞))⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, RestrictedGrowthSeq.card_eq_bell, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.2 (bell_pos n).ne') (ENNReal.natCast_ne_top _))

@[simp]
theorem uniformRGSPMF_apply (n : ℕ) (π : RestrictedGrowthSeq n) :
    uniformRGSPMF n π = ((n.bell : ℝ≥0∞))⁻¹ := by
  rfl

/-- Pointwise real probability `1 / B_n` under `uniformRGSPMF n`. -/
theorem toReal_uniformRGSPMF_apply (n : ℕ) (π : RestrictedGrowthSeq n) :
    (uniformRGSPMF n π).toReal = 1 / (n.bell : ℝ) := by
  rw [uniformRGSPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Probability distribution of $\mathcal{F}_n := \mathcal{F}_{\pi_{(n)}}$ for a uniformly random
restricted growth sequence of length `n`. -/
noncomputable def fixedPointCountPMF (n : ℕ) : PMF ℕ :=
  (uniformRGSPMF n).map numFixedPoints

theorem fixedPointCountPMF_def (n : ℕ) :
    fixedPointCountPMF n = (uniformRGSPMF n).map numFixedPoints := by
  rfl

/-- Explicit probability mass
$P(\mathcal{F}_n = j) = |\{\pi \in \mathcal{R}_n : \mathcal{F}_\pi = j\}| / B_n$. -/
theorem toReal_fixedPointCountPMF_apply (n j : ℕ) :
    (fixedPointCountPMF n j).toReal =
      (#(Finset.univ.filter fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = j) : ℝ) /
        (n.bell : ℝ) := by
  rw [fixedPointCountPMF_def, PMF.map_apply, tsum_fintype]
  trans ((#(Finset.univ.filter fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = j) : ℝ≥0∞) *
    ((n.bell : ℝ≥0∞))⁻¹).toReal
  · congr 1
    simp only [uniformRGSPMF_apply]
    rw [← Finset.sum_filter]
    have hflt : (Finset.univ.filter fun π : RestrictedGrowthSeq n ↦ j = numFixedPoints π) =
        Finset.univ.filter fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = j := by
      ext π; simp [eq_comm]
    rw [hflt, Finset.sum_const, nsmul_eq_mul]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv]

theorem toReal_fixedPointCountPMF_eq_zero_of_gt {n j : ℕ} (hj : n < j) :
    (fixedPointCountPMF n j).toReal = 0 := by
  rw [toReal_fixedPointCountPMF_apply]
  have hemp : (Finset.univ.filter fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = j) = ∅ := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := numFixedPoints_le π
    omega
  simp [hemp]

theorem toReal_fixedPointCountPMF_zero_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (fixedPointCountPMF n 0).toReal = 0 := by
  rw [toReal_fixedPointCountPMF_apply]
  have hemp : (Finset.univ.filter fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = 0) = ∅ := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := one_le_numFixedPoints hn π
    omega
  simp [hemp]

/-- Expected number of fixed points $E(\mathcal{F}_n)$ in a uniformly random restricted growth
sequence of length `n`. -/
noncomputable def expectedFixedPoints (n : ℕ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * (fixedPointCountPMF n j).toReal

theorem expectedFixedPoints_def (n : ℕ) :
    expectedFixedPoints n = ∑' j : ℕ, (j : ℝ) * (fixedPointCountPMF n j).toReal := by
  rfl

/-- Finite-sum form of $E(\mathcal{F}_n)$ over `j ∈ {0, ..., n}`. -/
theorem expectedFixedPoints_eq_sum_range (n : ℕ) :
    expectedFixedPoints n =
      ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (fixedPointCountPMF n j).toReal := by
  rw [expectedFixedPoints_def]
  refine tsum_eq_sum fun j hj ↦ ?_
  have hgt : n < j := by simp only [Finset.mem_range, not_lt] at hj; omega
  rw [toReal_fixedPointCountPMF_eq_zero_of_gt hgt, mul_zero]

/-- Combinatorial average form
$E(\mathcal{F}_n) = \frac{1}{B_n} \sum_{\pi \in \mathcal{R}_n} \mathcal{F}_\pi$. -/
theorem expectedFixedPoints_eq_sum_rgs (n : ℕ) :
    expectedFixedPoints n =
      (∑ π : RestrictedGrowthSeq n, (numFixedPoints π : ℝ)) / (n.bell : ℝ) := by
  rw [expectedFixedPoints_eq_sum_range]
  simp_rw [toReal_fixedPointCountPMF_apply, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  have hpart : (∑ π : RestrictedGrowthSeq n, (numFixedPoints π : ℝ)) =
      ∑ j ∈ Finset.range (n + 1),
        ∑ π ∈ Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = j),
          (numFixedPoints π : ℝ) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to
      (fun π _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (numFixedPoints_le π))) _
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∑ π ∈ Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = j),
      (numFixedPoints π : ℝ) =
      ∑ _π ∈ Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ numFixedPoints π = j), (j : ℝ) :=
    Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.1 hπ).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Generating Functions $Q_k$, $Q$, $R$, $R_m$, $T$, and $\Theta_n(t)$ -/

/-- Conditional expectation $E(q^{\mathcal{F}_n} \mid \pi_{(n)} \in \mathcal{R}_{n,k})$,
defaulting to `0` when $\mathcal{R}_{n,k} = \emptyset$. -/
noncomputable def condExpPowFixedPoints (n k : ℕ) (q : ℂ) : ℂ :=
  if (rgsWithBlocks n k).Nonempty then
    (∑ π ∈ rgsWithBlocks n k, q ^ numFixedPoints π) / (n.stirlingSecond k : ℂ)
  else 0

theorem condExpPowFixedPoints_def (n k : ℕ) (q : ℂ) :
    condExpPowFixedPoints n k q =
      if (rgsWithBlocks n k).Nonempty then
        (∑ π ∈ rgsWithBlocks n k, q ^ numFixedPoints π) / (n.stirlingSecond k : ℂ)
      else 0 := by
  rfl

theorem stirling_mul_condExpPowFixedPoints (n k : ℕ) (q : ℂ) :
    (n.stirlingSecond k : ℂ) * condExpPowFixedPoints n k q =
      ∑ π ∈ rgsWithBlocks n k, q ^ numFixedPoints π := by
  rw [condExpPowFixedPoints_def]
  split_ifs with hne
  · have hpos : (n.stirlingSecond k : ℂ) ≠ 0 := by
      rw [← card_rgsWithBlocks]
      exact Nat.cast_ne_zero.2 hne.card_pos.ne'
    exact mul_div_cancel₀ _ hpos
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hs0 : n.stirlingSecond k = 0 := by rw [← card_rgsWithBlocks, hne, Finset.card_empty]
    simp [hne, hs0]

/-- When $\mathcal{R}_{n,k}$ is nonempty, `condExpPowFixedPoints n k q` equals the expectation
$E(q^{\mathcal{F}_\pi})$ under the uniform law `uniformRGSBlockPMF n k h`. -/
theorem condExpPowFixedPoints_eq_expectation {n k : ℕ} (h : (rgsWithBlocks n k).Nonempty)
    (q : ℂ) :
    condExpPowFixedPoints n k q =
      ∑ π : RestrictedGrowthSeq n,
        ((uniformRGSBlockPMF n k h π).toReal : ℂ) * q ^ numFixedPoints π := by
  rw [condExpPowFixedPoints_def, ite_eq_left_iff.2 fun hne ↦ absurd h hne,
    Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ (rgsWithBlocks n k))]
  · refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [toReal_uniformRGSBlockPMF_of_mem h hπ, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, one_div, inv_mul_eq_div]
  · intro π _ hπ
    rw [uniformRGSBlockPMF_apply, ite_eq_right_iff.2 fun hmem ↦ absurd hmem hπ]
    simp

/-- When $\mathcal{R}_{n,k}$ is nonempty, `condExpPowFixedPoints n k q` equals the conditional
expectation $E(q^{\mathcal{F}_n} \mid \pi_{(n)} \in \mathcal{R}_{n,k})$ under `uniformRGSPMF`. -/
theorem condExpPowFixedPoints_eq_cond_uniformRGSPMF {n k : ℕ} (h : (rgsWithBlocks n k).Nonempty)
    (q : ℂ) :
    condExpPowFixedPoints n k q =
      (∑ π ∈ rgsWithBlocks n k, ((uniformRGSPMF n π).toReal : ℂ) * q ^ numFixedPoints π) /
        (∑ π ∈ rgsWithBlocks n k, ((uniformRGSPMF n π).toReal : ℂ)) := by
  rw [condExpPowFixedPoints_def, ite_eq_left_iff.2 fun hne ↦ absurd h hne]
  simp_rw [toReal_uniformRGSPMF_apply, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast, ← Finset.mul_sum, Finset.sum_const, card_rgsWithBlocks, nsmul_eq_mul]
  have hb : (n.bell : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (bell_pos n).ne'
  have hs : (n.stirlingSecond k : ℂ) ≠ 0 := by
    rw [← card_rgsWithBlocks]
    exact Nat.cast_ne_zero.2 h.card_pos.ne'
  field_simp [hb, hs]

/-- Formal ordinary generating function
$Q_k(X; q) = \sum_{n=k}^\infty \sum_{\pi \in \mathcal{R}_{n,k}} q^{\mathcal{F}_\pi} X^n$ in
`PowerSeries ℂ`. -/
noncomputable def ogfFixedPointsBlock (k : ℕ) (q : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ ∑ π ∈ rgsWithBlocks n k, q ^ numFixedPoints π

@[simp]
theorem coeff_ogfFixedPointsBlock (k n : ℕ) (q : ℂ) :
    PowerSeries.coeff n (ogfFixedPointsBlock k q) =
      ∑ π ∈ rgsWithBlocks n k, q ^ numFixedPoints π :=
  PowerSeries.coeff_mk n _

theorem coeff_ogfFixedPointsBlock_of_lt {k n : ℕ} (h : n < k) (q : ℂ) :
    PowerSeries.coeff n (ogfFixedPointsBlock k q) = 0 := by
  rw [coeff_ogfFixedPointsBlock, rgsWithBlocks_eq_empty_of_lt h, Finset.sum_empty]

theorem coeff_ogfFixedPointsBlock_eq_stirling_mul_condExp (k n : ℕ) (q : ℂ) :
    PowerSeries.coeff n (ogfFixedPointsBlock k q) =
      (n.stirlingSecond k : ℂ) * condExpPowFixedPoints n k q := by
  rw [coeff_ogfFixedPointsBlock, stirling_mul_condExpPowFixedPoints]

/-- Analytic series
$Q_k(x, q) = \sum_{n=0}^\infty (\sum_{\pi \in \mathcal{R}_{n,k}} q^{\mathcal{F}_\pi}) x^n$
evaluated on $\mathbb{C}$. -/
noncomputable def ogfFixedPointsBlockSeries (k : ℕ) (x q : ℂ) : ℂ :=
  ∑' n : ℕ, (∑ π ∈ rgsWithBlocks n k, q ^ numFixedPoints π) * x ^ n

theorem ogfFixedPointsBlockSeries_def (k : ℕ) (x q : ℂ) :
    ogfFixedPointsBlockSeries k x q =
      ∑' n : ℕ, (∑ π ∈ rgsWithBlocks n k, q ^ numFixedPoints π) * x ^ n := by
  rfl

/-- Bivariate formal ordinary generating function $Q(X, Y; q) = \sum_{k \ge 0} Q_k(X; q) Y^k$
in `MvPowerSeries (Fin 2) ℂ`, with variable `0` for `X` and variable `1` for `Y`. -/
noncomputable def ogfFixedPointsBivariate (q : ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d ↦ PowerSeries.coeff (d 0) (ogfFixedPointsBlock (d 1) q)

@[simp]
theorem coeff_ogfFixedPointsBivariate (q : ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (ogfFixedPointsBivariate q) =
      ∑ π ∈ rgsWithBlocks (d 0) (d 1), q ^ numFixedPoints π := by
  change PowerSeries.coeff (d 0) (ogfFixedPointsBlock (d 1) q) = _
  rw [coeff_ogfFixedPointsBlock]

/-- Coefficient $[x^n] Q(x, y; q) = \sum_{k=0}^n ([x^n] Q_k(x; q)) y^k$ evaluated at `(y, q)`. -/
noncomputable def ogfFixedPointsCoeffX (n : ℕ) (y q : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (ogfFixedPointsBlock k q) * y ^ k

theorem ogfFixedPointsCoeffX_def (n : ℕ) (y q : ℂ) :
    ogfFixedPointsCoeffX n y q =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (ogfFixedPointsBlock k q) * y ^ k := by
  rfl

/-- Infinite-sum representation $[X^n] Q(X, y; q) = \sum_{k=0}^\infty ([X^n Y^k] Q) y^k$. -/
theorem hasSum_coeff_ogfFixedPointsBivariate (n : ℕ) (y q : ℂ) :
    HasSum
      (fun k : ℕ ↦
        MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k)
          (ogfFixedPointsBivariate q) * y ^ k)
      (ogfFixedPointsCoeffX n y q) := by
  have h0 : ∀ k : ℕ, ((Finsupp.single 0 n + Finsupp.single 1 k : Fin 2 →₀ ℕ) 0) = n := fun _ ↦ by
    simp
  have h1 : ∀ k : ℕ, ((Finsupp.single 0 n + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1) = k := fun _ ↦ by
    simp
  have hsum : HasSum
      (fun k : ℕ ↦
        MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k)
          (ogfFixedPointsBivariate q) * y ^ k)
      (∑ k ∈ Finset.range (n + 1),
        MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k)
          (ogfFixedPointsBivariate q) * y ^ k) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [coeff_ogfFixedPointsBivariate, h0, h1, rgsWithBlocks_eq_empty_of_lt hk]
    simp
  have heq : (∑ k ∈ Finset.range (n + 1),
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k)
        (ogfFixedPointsBivariate q) * y ^ k) = ogfFixedPointsCoeffX n y q := by
    rw [ogfFixedPointsCoeffX_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_ogfFixedPointsBivariate, coeff_ogfFixedPointsBlock, h0, h1]
  exact heq ▸ hsum

theorem ogfFixedPointsCoeffX_eq_sum_rgs (n : ℕ) (y q : ℂ) :
    ogfFixedPointsCoeffX n y q =
      ∑ π : RestrictedGrowthSeq n, y ^ π.numBlocks * q ^ numFixedPoints π := by
  rw [ogfFixedPointsCoeffX_def]
  simp_rw [coeff_ogfFixedPointsBlock, Finset.sum_mul, rgsWithBlocks_def]
  have hpart : (∑ π : RestrictedGrowthSeq n, y ^ π.numBlocks * q ^ numFixedPoints π) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ π ∈ Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ π.numBlocks = k),
          y ^ π.numBlocks * q ^ numFixedPoints π := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun π _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le π.numBlocks_le)) _
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun π hπ ↦ ?_
  rw [(Finset.mem_filter.1 hπ).2, mul_comm]

private lemma hasSum_real_exp (z : ℝ) :
    HasSum (fun n : ℕ ↦ z ^ n / (n ! : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

/-- Unconditional summability of the Bell exponential generating series
$\sum_{n=0}^\infty B_n \frac{r^n}{n!}$ for every `r : ℝ`. -/
theorem summable_bell_mul_pow_div_factorial (r : ℝ) :
    Summable fun n : ℕ ↦ (n.bell : ℝ) * r ^ n / (n ! : ℝ) := by
  suffices hnn : ∀ s : ℝ, 0 ≤ s → Summable fun n : ℕ ↦ (n.bell : ℝ) * s ^ n / (n ! : ℝ) by
    refine Summable.of_norm_bounded (hnn |r| (abs_nonneg r)) fun n ↦ ?_
    have hb0 : (0 : ℝ) ≤ (n.bell : ℝ) := Nat.cast_nonneg n.bell
    have hf0 : (0 : ℝ) ≤ (n ! : ℝ) := Nat.cast_nonneg n !
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hb0, abs_pow, abs_of_nonneg hf0]
  intro s hs
  let f : ℕ → ℕ → ℝ := fun n m ↦
    Real.exp (-1) * ((m : ℝ) ^ n / (m ! : ℝ)) * (s ^ n / (n ! : ℝ))
  have hf_nn : ∀ n m, 0 ≤ f n m := fun n m ↦
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity)) (by positivity)
  have hrow : ∀ n : ℕ, HasSum (fun m : ℕ ↦ f n m) ((n.bell : ℝ) * s ^ n / (n ! : ℝ)) := by
    intro n
    have hd := ((Real.hasSum_pow_div_factorial_bell n).mul_left (Real.exp (-1))).mul_right
      (s ^ n / (n ! : ℝ))
    have hval : Real.exp (-1) * (Real.exp 1 * (n.bell : ℝ)) * (s ^ n / (n ! : ℝ)) =
        (n.bell : ℝ) * s ^ n / (n ! : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_div_assoc]
    rw [hval] at hd
    exact hd.congr_fun fun m ↦ by dsimp [f]
  have hcol : ∀ m : ℕ, HasSum (fun n : ℕ ↦ f n m)
      (Real.exp (-1) * (Real.exp (m * s) / (m ! : ℝ))) := by
    intro m
    have hm := (hasSum_real_exp ((m : ℝ) * s)).mul_left (Real.exp (-1) / (m ! : ℝ))
    have hval : Real.exp (-1) / (m ! : ℝ) * Real.exp ((m : ℝ) * s) =
        Real.exp (-1) * (Real.exp ((m : ℝ) * s) / (m ! : ℝ)) := by ring
    rw [hval] at hm
    exact hm.congr_fun fun n ↦ by dsimp [f]; rw [mul_pow]; ring
  have houter : Summable fun m : ℕ ↦ Real.exp (-1) * (Real.exp (m * s) / (m ! : ℝ)) := by
    refine ((hasSum_real_exp (Real.exp s)).mul_left (Real.exp (-1))).summable.congr fun m ↦ ?_
    rw [Real.exp_nat_mul]
  have htsum_ne_top :
      (∑' n : ℕ, ENNReal.ofReal ((n.bell : ℝ) * s ^ n / (n ! : ℝ))) ≠ ⊤ := by
    have h1 : (∑' n : ℕ, ENNReal.ofReal ((n.bell : ℝ) * s ^ n / (n ! : ℝ))) =
        ∑' n : ℕ, ∑' m : ℕ, ENNReal.ofReal (f n m) := by
      refine tsum_congr fun n ↦ ?_
      rw [← (hrow n).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hf_nn n) (hrow n).summable]
    rw [h1, tsum_comm]
    have h2 : (∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (f n m)) =
        ∑' m : ℕ, ENNReal.ofReal (Real.exp (-1) * (Real.exp (m * s) / (m ! : ℝ))) := by
      refine tsum_congr fun m ↦ ?_
      rw [← (hcol m).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nn n m) (hcol m).summable]
    rw [h2, ← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (Real.exp_nonneg _) (by positivity)) houter]
    exact ENNReal.ofReal_ne_top
  have htoReal := ENNReal.summable_toReal htsum_ne_top
  refine htoReal.congr fun n ↦ ?_
  exact ENNReal.toReal_ofReal (by positivity)

/-- Real bivariate exponential generating function
$R(x, y; q) = \sum_{n \ge 0} ([x^n] Q(x, y; q)) \frac{x^n}{n!}$. -/
noncomputable def egfFixedPoints (x y q : ℝ) : ℝ :=
  ∑' n : ℕ,
    (∑ k ∈ Finset.range (n + 1), (∑ π ∈ rgsWithBlocks n k, q ^ numFixedPoints π) * y ^ k) *
      (x ^ n / (n ! : ℝ))

theorem egfFixedPoints_def (x y q : ℝ) :
    egfFixedPoints x y q =
      ∑' n : ℕ,
        (∑ k ∈ Finset.range (n + 1), (∑ π ∈ rgsWithBlocks n k, q ^ numFixedPoints π) * y ^ k) *
          (x ^ n / (n ! : ℝ)) := by
  rfl

/-- Complex bivariate exponential generating function
$R(x, y; q) = \sum_{n \ge 0} ([x^n] Q(x, y; q)) \frac{x^n}{n!}$. -/
noncomputable def egfFixedPointsComplex (x y q : ℂ) : ℂ :=
  ∑' n : ℕ, ogfFixedPointsCoeffX n y q * (x ^ n / (n ! : ℂ))

theorem egfFixedPointsComplex_def (x y q : ℂ) :
    egfFixedPointsComplex x y q = ∑' n : ℕ, ogfFixedPointsCoeffX n y q * (x ^ n / (n ! : ℂ)) := by
  rfl

theorem summable_egfFixedPointsComplex (x y q : ℂ) :
    Summable fun n : ℕ ↦ ogfFixedPointsCoeffX n y q * (x ^ n / (n ! : ℂ)) := by
  let M : ℝ := max 1 ‖y‖ * max 1 ‖q‖
  refine Summable.of_norm_bounded
    (summable_bell_mul_pow_div_factorial (M * ‖x‖)) fun n ↦ ?_
  rw [ogfFixedPointsCoeffX_eq_sum_rgs, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  have hsum_le : ‖∑ π : RestrictedGrowthSeq n, y ^ π.numBlocks * q ^ numFixedPoints π‖ ≤
      (n.bell : ℝ) * M ^ n := by
    calc
      ‖∑ π : RestrictedGrowthSeq n, y ^ π.numBlocks * q ^ numFixedPoints π‖
          ≤ ∑ π : RestrictedGrowthSeq n, ‖y ^ π.numBlocks * q ^ numFixedPoints π‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _π : RestrictedGrowthSeq n, M ^ n := by
        refine Finset.sum_le_sum fun π _ ↦ ?_
        rw [norm_mul, norm_pow, norm_pow, mul_pow]
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact (pow_le_pow_left₀ (norm_nonneg y) (le_max_right 1 ‖y‖) _).trans
            (pow_le_pow_right₀ (le_max_left 1 ‖y‖) π.numBlocks_le)
        · exact (pow_le_pow_left₀ (norm_nonneg q) (le_max_right 1 ‖q‖) _).trans
            (pow_le_pow_right₀ (le_max_left 1 ‖q‖) (numFixedPoints_le π))
      _ = (n.bell : ℝ) * M ^ n := by
        rw [Finset.sum_const, Finset.card_univ, RestrictedGrowthSeq.card_eq_bell, nsmul_eq_mul]
  calc
    ‖∑ π : RestrictedGrowthSeq n, y ^ π.numBlocks * q ^ numFixedPoints π‖ * (‖x‖ ^ n / (n ! : ℝ))
        ≤ ((n.bell : ℝ) * M ^ n) * (‖x‖ ^ n / (n ! : ℝ)) :=
      mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ = (n.bell : ℝ) * (M * ‖x‖) ^ n / (n ! : ℝ) := by rw [mul_pow]; ring

theorem egfFixedPoints_eq_tsum_rgs (x y q : ℝ) :
    egfFixedPoints x y q =
      ∑' n : ℕ,
        (∑ π : RestrictedGrowthSeq n, y ^ π.numBlocks * q ^ numFixedPoints π) *
          (x ^ n / (n ! : ℝ)) := by
  rw [egfFixedPoints_def]
  refine tsum_congr fun n ↦ ?_
  congr 1
  simp_rw [Finset.sum_mul, rgsWithBlocks_def]
  have hpart : (∑ π : RestrictedGrowthSeq n, y ^ π.numBlocks * q ^ numFixedPoints π) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ π ∈ Finset.univ.filter (fun π : RestrictedGrowthSeq n ↦ π.numBlocks = k),
          y ^ π.numBlocks * q ^ numFixedPoints π := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun π _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le π.numBlocks_le)) _
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun π hπ ↦ ?_
  rw [(Finset.mem_filter.1 hπ).2, mul_comm]

theorem summable_egfFixedPoints (x y q : ℝ) :
    Summable fun n : ℕ ↦
      (∑ π : RestrictedGrowthSeq n, y ^ π.numBlocks * q ^ numFixedPoints π) *
        (x ^ n / (n ! : ℝ)) := by
  have hc := summable_egfFixedPointsComplex (x : ℂ) (y : ℂ) (q : ℂ)
  have hre : Summable fun n : ℕ ↦ (ogfFixedPointsCoeffX n (y : ℂ) (q : ℂ) *
      ((x : ℂ) ^ n / (n ! : ℂ))).re := Complex.reCLM.summable hc
  refine hre.congr fun n ↦ ?_
  rw [ogfFixedPointsCoeffX_eq_sum_rgs]
  norm_cast

theorem egfFixedPointsComplex_ofReal (x y q : ℝ) :
    egfFixedPointsComplex (x : ℂ) (y : ℂ) (q : ℂ) = (egfFixedPoints x y q : ℂ) := by
  rw [egfFixedPointsComplex_def, egfFixedPoints_eq_tsum_rgs, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [ogfFixedPointsCoeffX_eq_sum_rgs]
  push_cast
  rfl

/-- Exponential generating function $T(x) := \frac{\partial}{\partial q} R(x, 1; q)\big|_{q=1}$
for the total number of fixed points in $\mathcal{R}_n$. -/
noncomputable def egfTotalFixedPoints (x : ℝ) : ℝ :=
  deriv (fun q : ℝ ↦ egfFixedPoints x 1 q) 1

theorem egfTotalFixedPoints_def (x : ℝ) :
    egfTotalFixedPoints x = deriv (fun q : ℝ ↦ egfFixedPoints x 1 q) 1 := by
  rfl

/-- Shifted Dobiński Bell function
$\Theta_n(t) := \frac{1}{e} \sum_{m=t}^\infty \frac{m^n}{(m - t)!}$. -/
noncomputable def thetaBell (n t : ℕ) : ℝ :=
  Real.exp (-1) * ∑' m : ℕ, if m < t then (0 : ℝ) else (m : ℝ) ^ n / ((m - t).factorial : ℝ)

theorem thetaBell_def (n t : ℕ) :
    thetaBell n t =
      Real.exp (-1) * ∑' m : ℕ,
        if m < t then (0 : ℝ) else (m : ℝ) ^ n / ((m - t).factorial : ℝ) := by
  rfl

/-- Reindexed series form $\Theta_n(t) = \frac{1}{e} \sum_{k=0}^\infty \frac{(k + t)^n}{k!}$. -/
theorem thetaBell_eq_exp_neg_one_mul_tsum_shifted (n t : ℕ) :
    thetaBell n t = Real.exp (-1) * ∑' k : ℕ, ((k + t : ℕ) : ℝ) ^ n / (k ! : ℝ) := by
  rw [thetaBell_def, (Real.hasSum_sub_factorial_pow_bell n t).tsum_eq,
    (Real.hasSum_shifted_pow_div_factorial_bell n t).tsum_eq]

/-- Explicit Bell-polynomial expansion
$\Theta_n(t) = \sum_{\ell=0}^n \binom{n}{\ell} t^{n - \ell} B_\ell$. -/
theorem thetaBell_eq_sum_choose_bell (n t : ℕ) :
    thetaBell n t =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (t : ℝ) ^ (n - l) * (l.bell : ℝ) := by
  rw [thetaBell_def, (Real.hasSum_sub_factorial_pow_bell n t).tsum_eq, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

@[simp]
theorem thetaBell_zero_right (n : ℕ) : thetaBell n 0 = (n.bell : ℝ) := by
  rw [thetaBell_eq_sum_choose_bell, Finset.sum_eq_single n]
  · simp
  · intro l hl hne
    have hlt : l < n := by have := Finset.mem_range.1 hl; omega
    have hsub : n - l ≠ 0 := by omega
    simp [zero_pow hsub]
  · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) hn

/-- At `t = 1`, $\Theta_n(1) = \sum_{\ell=0}^n \binom{n}{\ell} B_\ell = B_{n+1}$. -/
@[simp]
theorem thetaBell_one_right (n : ℕ) : thetaBell n 1 = ((n + 1).bell : ℝ) := by
  rw [thetaBell_eq_sum_choose_bell]
  have hbell : ((n + 1).bell : ℝ) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((n - i).bell : ℝ) := by
    rw [Nat.bell_succ, Nat.range_succ_eq_Iic]
    push_cast
    rfl
  rw [hbell, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hle, Nat.choose_symm hle]
  push_cast
  ring

end Papers.arxiv_2012_06891
