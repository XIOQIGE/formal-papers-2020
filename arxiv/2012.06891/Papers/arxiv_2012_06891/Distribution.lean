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
public import Papers.arxiv_2012_06891.StamUrn
public import Papers.arxiv_2012_06891.ExpectedFixedPoints

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Distribution of Fixed Points via Stam's Urn Model

This module formalizes Theorem 1.3, all Section 3 proof
cases from Stam's urn model, and the final remark combinatorial identity from
Toufik Mansour and Reza Rastegar, *Fixed points of a random restricted growth sequence*
(`arXiv:2012.06891v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_06891.condProbFixedPoints`,
  `Papers.arxiv_2012_06891.fixedPointCountPMF_eq_map_stamAlgorithmPMF`,
  `Papers.arxiv_2012_06891.hasSum_stamBoxWeight_mul_condProbFixedPoints`: bridge between
  `fixedPointCountPMF` and Stam's conditional urn probabilities $P_m(\mathcal{J} = j)$.
- `Papers.arxiv_2012_06891.condProbFixedPoints_one_eq_one_div_boxes`,
  `Papers.arxiv_2012_06891.hasSum_stamBoxWeight_mul_inv`,
  `Papers.arxiv_2012_06891.toReal_fixedPointCountPMF_one`: case $j = 1$ (`\eqref{rcase1}`).
- `Papers.arxiv_2012_06891.condProbFixedPoints_eq_condProbOccupiedJoint`,
  `Papers.arxiv_2012_06891.condProbFixedPoints_eq_zero_of_lt`,
  `Papers.arxiv_2012_06891.condProbFixedPoints_eq_prod_of_le`,
  `Papers.arxiv_2012_06891.toReal_fixedPointCountPMF_of_lt`: case $1 < j < n$
  (`\eqref{rcase2}`).
- `Papers.arxiv_2012_06891.condProbFixedPoints_self`,
  `Papers.arxiv_2012_06891.toReal_fixedPointCountPMF_self`: case $j = n$ (`\eqref{rcase3}`).
- `Papers.arxiv_2012_06891.toReal_fixedPointCountPMF_eq`,
  `Papers.arxiv_2012_06891.expectedFixedPoints_eq_thetaBell_sum`,
  `Papers.arxiv_2012_06891.sum_choose_thetaBell_eq_alternating_sum_sub`: Theorem 1.3 and the
  final remark combinatorial identity.

## Source correspondence & errata

Source file: `main.tex` (`arXiv:2012.06891v1`):
- Lines 289–304: closed-form distribution of
  $\mathcal{F}_n$ and shifted-Bell expectation formula for $E(\mathcal{F}_n)$.
- Lines 308–312: combinatorial identity equating the two formulas for $E(\mathcal{F}_n)$.
- Lines 453–487 (`\label{pr2}`, `\eqref{rcase1}`–`\eqref{rcase3}`): Section 3 case analysis.
Source discrepancies: None in these sections.
-/

public section

open scoped Finset Nat ENNReal

namespace Papers.arxiv_2012_06891

open Combinatorics

/-! ### Bridge from Stam's Urn Model to `fixedPointCountPMF` -/

/-- Conditional probability $P_m(\mathcal{J} = j) = P_m(\mathcal{F}_{\mathrm{stam}(X)} = j)$
under uniform placement of `n` balls into `m` boxes (`ballPlacementPMF`). -/
noncomputable def condProbFixedPoints (n m j : ℕ) : ℝ :=
  (#(Finset.univ.filter fun ω : Fin n → Fin m ↦ numFixedPoints (stamRGS ω) = j) : ℝ) /
    (m : ℝ) ^ n

/-- Definitional unfolding of `condProbFixedPoints`. -/
theorem condProbFixedPoints_def (n m j : ℕ) :
    condProbFixedPoints n m j =
      (#(Finset.univ.filter fun ω : Fin n → Fin m ↦ numFixedPoints (stamRGS ω) = j) : ℝ) /
        (m : ℝ) ^ n := by
  rfl

/-- Nonnegativity of `condProbFixedPoints`. -/
theorem condProbFixedPoints_nonneg (n m j : ℕ) : 0 ≤ condProbFixedPoints n m j := by
  rw [condProbFixedPoints_def]
  positivity

/-- For `1 ≤ m`, `condProbFixedPoints n m j` is at most `1`. -/
theorem condProbFixedPoints_le_one {n m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    condProbFixedPoints n m j ≤ 1 := by
  rw [condProbFixedPoints_def, div_le_one (by positivity)]
  have hcard : #(Finset.univ.filter fun ω : Fin n → Fin m ↦
      numFixedPoints (stamRGS ω) = j) ≤ m ^ n := by
    calc
      #(Finset.univ.filter fun ω : Fin n → Fin m ↦ numFixedPoints (stamRGS ω) = j)
          ≤ #(Finset.univ : Finset (Fin n → Fin m)) := Finset.card_filter_le _ _
      _ = m ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact_mod_cast hcard

private lemma map_ballPlacementPMF_numFixedPoints_apply {n m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (ballPlacementPMF n m hm).map (fun ω ↦ numFixedPoints (stamRGS ω)) j =
      (#(Finset.univ.filter fun ω : Fin n → Fin m ↦
        numFixedPoints (stamRGS ω) = j) : ℝ≥0∞) * (((m ^ n : ℕ) : ℝ≥0∞))⁻¹ := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [ballPlacementPMF_apply]
  rw [← Finset.sum_filter]
  have hflt : (Finset.univ.filter fun ω : Fin n → Fin m ↦ j = numFixedPoints (stamRGS ω)) =
      Finset.univ.filter fun ω : Fin n → Fin m ↦ numFixedPoints (stamRGS ω) = j := by
    ext ω; simp [eq_comm]
  rw [hflt, Finset.sum_const, nsmul_eq_mul]

/-- `condProbFixedPoints n m j` agrees with the pushforward probability mass of
`numFixedPoints ∘ stamRGS` under `ballPlacementPMF n m hm`. -/
theorem condProbFixedPoints_eq_toReal_map {n m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    condProbFixedPoints n m j =
      ((ballPlacementPMF n m hm).map (fun ω ↦ numFixedPoints (stamRGS ω)) j).toReal := by
  rw [condProbFixedPoints_def, map_ballPlacementPMF_numFixedPoints_apply hm j,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_pow, div_eq_mul_inv]

/-- For `1 ≤ n`, `fixedPointCountPMF n` equals the pushforward of `stamAlgorithmPMF n hn`
under `numFixedPoints`. -/
theorem fixedPointCountPMF_eq_map_stamAlgorithmPMF {n : ℕ} (hn : 1 ≤ n) :
    fixedPointCountPMF n = (stamAlgorithmPMF n hn).map numFixedPoints := by
  rw [fixedPointCountPMF_def, stamAlgorithmPMF_eq_uniformRGSPMF n hn]

/-- Total-probability identity
$P(\mathcal{F}_n = j) = \sum_{m=0}^\infty \mu_n(m) P_m(\mathcal{J} = j)$ for `1 ≤ n` and
`j : ℕ`, where the `m = 0` term vanishes since `stamBoxWeight n 0 = 0`. -/
theorem hasSum_stamBoxWeight_mul_condProbFixedPoints {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    HasSum (fun m : ℕ ↦ stamBoxWeight n m * condProbFixedPoints n m j)
      (fixedPointCountPMF n j).toReal := by
  let g : ℕ → ℝ := fun m ↦ stamBoxWeight n m * condProbFixedPoints n m j
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := fun m ↦
    mul_nonneg (stamBoxWeight_nonneg n m) (condProbFixedPoints_nonneg n m j)
  have hg_le : ∀ m : ℕ, g m ≤ stamBoxWeight n m := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp [g, stamBoxWeight_zero_of_pos hn]
    · exact mul_le_of_le_one_right (stamBoxWeight_nonneg n m)
        (condProbFixedPoints_le_one hm_pos j)
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le hg_nonneg hg_le (hasSum_stamBoxWeight n).summable
  have hpmf : fixedPointCountPMF n j = ENNReal.ofReal (∑' m : ℕ, g m) := by
    rw [fixedPointCountPMF_eq_map_stamAlgorithmPMF hn, stamAlgorithmPMF_def,
      PMF.map_bind, PMF.bind_apply, ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_sum]
    refine tsum_congr fun m ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp [g, hn]
    · have hm1 : 1 ≤ m := hm_pos
      simp only [hm1, ↓reduceDIte, PMF.map_comp]
      have hmap : (ballPlacementPMF n m hm1).map (numFixedPoints ∘ stamRGS) j =
          ENNReal.ofReal (condProbFixedPoints n m j) := by
        change (ballPlacementPMF n m hm1).map (fun ω ↦ numFixedPoints (stamRGS ω)) j = _
        rw [map_ballPlacementPMF_numFixedPoints_apply hm1 j, condProbFixedPoints_def,
          ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
          ← Nat.cast_pow, ENNReal.ofReal_natCast, div_eq_mul_inv]
      rw [stamBoxPMF_apply, hmap, ← ENNReal.ofReal_mul (stamBoxWeight_nonneg n m)]
  rw [hpmf, ENNReal.toReal_ofReal (tsum_nonneg hg_nonneg)]
  exact hg_sum.hasSum

/-! ### Case $j = 1$ (`\eqref{rcase1}`) -/

/-- For `2 ≤ n` and `1 ≤ m`, $P_m(\mathcal{J} = 1) = P_m(N_1 = 1, N_2 = 1)$. -/
theorem condProbFixedPoints_one_eq_condProbOccupiedJoint {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    condProbFixedPoints n m 1 = condProbOccupiedJoint n m 1 1 2 1 := by
  rw [condProbFixedPoints_eq_toReal_map hm, condProbOccupiedJoint_eq_toReal_map hm]
  congr 1
  simp only [PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  have hiff : (1 = numFixedPoints (stamRGS ω)) ↔
      ((1, 1) = (stamOccupiedCount ω 1, stamOccupiedCount ω 2)) := by
    rw [Prod.mk.injEq, eq_comm, eq_comm (a := 1), eq_comm (a := 1),
      numFixedPoints_stamRGS_eq_iff_of_lt le_rfl (by omega : 1 < n)]
  split_ifs with h1 h2 h2' <;>
    first | rfl | exact absurd (hiff.1 h1) h2 | exact absurd (hiff.2 h2') h1

/-- For `2 ≤ n` and `1 ≤ m`, $P_m(\mathcal{J} = 1) = \frac{1}{m}$. -/
theorem condProbFixedPoints_one_eq_one_div_boxes {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    condProbFixedPoints n m 1 = 1 / (m : ℝ) := by
  rw [condProbFixedPoints_one_eq_condProbOccupiedJoint hn hm,
    condProbOccupiedJoint_one_two (by omega : 1 < n) hm]

/-- For `2 ≤ n`, $E(1/M) = \sum_{m=1}^\infty \frac{m^{n-1}}{m! \, e B_n} = \frac{B_{n-1}}{B_n}$
under Stam's box-count distribution. -/
theorem hasSum_stamBoxWeight_mul_inv {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun m : ℕ ↦ stamBoxWeight n m * (1 / (m : ℝ)))
      (((n - 1).bell : ℝ) / (n.bell : ℝ)) := by
  have hd := (Real.hasSum_pow_div_factorial_bell (n - 1)).div_const (Real.exp 1 * (n.bell : ℝ))
  have hexp_bell :
      (Real.exp 1 * ((n - 1).bell : ℝ)) / (Real.exp 1 * (n.bell : ℝ)) =
        ((n - 1).bell : ℝ) / (n.bell : ℝ) := by
    rw [mul_div_mul_left _ _ (Real.exp_ne_zero 1)]
  rw [hexp_bell] at hd
  refine hd.congr_fun fun m ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hsub : n - 1 ≠ 0 := by omega
    simp [stamBoxWeight_def, zero_pow (by omega : n ≠ 0), zero_pow hsub]
  · rw [stamBoxWeight_def]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
    have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    have hbell : (n.bell : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (bell_pos n).ne'
    have hpow : (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) * (m : ℝ) := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
    rw [hpow]
    field_simp [hm0, hfac, Real.exp_ne_zero 1, hbell]

/-- Case `j = 1` of Theorem 1.3: $P(\mathcal{F}_n = 1) = \frac{B_{n-1}}{B_n}$ for all
`1 ≤ n`. -/
theorem toReal_fixedPointCountPMF_one {n : ℕ} (hn : 1 ≤ n) :
    (fixedPointCountPMF n 1).toReal = ((n - 1).bell : ℝ) / (n.bell : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hflt : (Finset.univ.filter fun π : RestrictedGrowthSeq 1 ↦ numFixedPoints π = 1) =
        Finset.univ := by
      ext π
      have h1 := one_le_numFixedPoints le_rfl π
      have h2 := numFixedPoints_le π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [toReal_fixedPointCountPMF_apply, hflt, Finset.card_univ, RestrictedGrowthSeq.card_eq_bell]
    simp
  · have hsum_pmf := hasSum_stamBoxWeight_mul_condProbFixedPoints hn 1
    have hsum_eq : HasSum (fun m : ℕ ↦ stamBoxWeight n m * (1 / (m : ℝ)))
        (fixedPointCountPMF n 1).toReal := by
      refine hsum_pmf.congr_fun fun m ↦ ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [stamBoxWeight_zero_of_pos hn]
      · rw [condProbFixedPoints_one_eq_one_div_boxes hn2 hm_pos]
    exact hsum_eq.unique (hasSum_stamBoxWeight_mul_inv hn2)

/-! ### Case $1 < j < n$ (`\eqref{rcase2}`) -/

/-- For `1 ≤ j < n` and `1 ≤ m`, $P_m(\mathcal{J} = j) = P_m(N_j = j, N_{j+1} = j)$. -/
theorem condProbFixedPoints_eq_condProbOccupiedJoint {n m j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (hm : 1 ≤ m) :
    condProbFixedPoints n m j = condProbOccupiedJoint n m j j (j + 1) j := by
  rw [condProbFixedPoints_eq_toReal_map hm, condProbOccupiedJoint_eq_toReal_map hm]
  congr 1
  simp only [PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  have hiff : (j = numFixedPoints (stamRGS ω)) ↔
      ((j, j) = (stamOccupiedCount ω j, stamOccupiedCount ω (j + 1))) := by
    rw [Prod.mk.injEq, eq_comm, eq_comm (a := j), eq_comm (a := j),
      numFixedPoints_stamRGS_eq_iff_of_lt hj1 hjn]
  split_ifs with h1 h2 h2' <;>
    first | rfl | exact absurd (hiff.1 h1) h2 | exact absurd (hiff.2 h2') h1

/-- Subcase `m < j` of `\eqref{rcase2}`: when `1 ≤ j < n`, `1 ≤ m`, and `m < j`,
$P_m(\mathcal{J} = j) = 0$. -/
theorem condProbFixedPoints_eq_zero_of_lt {n m j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (hm : 1 ≤ m) (hmj : m < j) :
    condProbFixedPoints n m j = 0 := by
  rw [condProbFixedPoints_eq_condProbOccupiedJoint hj1 hjn hm,
    condProbOccupiedJoint_eq_zero_of_lt hj1 hjn hm hmj]

/-- Subcase `j ≤ m` of `\eqref{rcase2}` in transition-product form:
$P_m(\mathcal{J} = j) = \frac{j}{m} \prod_{s=1}^{j-1} \frac{m - s}{m}$ for `1 ≤ j < n` and
`j ≤ m`. -/
theorem condProbFixedPoints_eq_prod_of_le {n m j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (hjm : j ≤ m) :
    condProbFixedPoints n m j =
      ((j : ℝ) / (m : ℝ)) * ∏ s ∈ Finset.Ico 1 j, (((m : ℝ) - (s : ℝ)) / (m : ℝ)) := by
  rw [condProbFixedPoints_eq_condProbOccupiedJoint hj1 hjn (hj1.trans hjm),
    condProbOccupiedJoint_eq_prod hj1 hjn hjm]

/-- Subcase `j ≤ m` of `\eqref{rcase2}` in factorial form:
$P_m(\mathcal{J} = j) = \frac{j \, m!}{(m - j)! \, m^{j+1}}$ for `1 ≤ j < n` and `j ≤ m`. -/
theorem condProbFixedPoints_eq_factorial_div_of_le {n m j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (hjm : j ≤ m) :
    condProbFixedPoints n m j =
      (j : ℝ) * (m ! : ℝ) / (((m - j).factorial : ℝ) * (m : ℝ) ^ (j + 1)) := by
  rw [condProbFixedPoints_eq_condProbOccupiedJoint hj1 hjn (hj1.trans hjm),
    condProbOccupiedJoint_eq_factorial_div hj1 hjn hjm]

/-- Case `1 < j < n` of Theorem 1.3:
$P(\mathcal{F}_n = j) = \frac{j \, \Theta_{n-j-1}(j)}{B_n}$. -/
theorem toReal_fixedPointCountPMF_of_lt {n j : ℕ} (hj1 : 1 < j) (hjn : j < n) :
    (fixedPointCountPMF n j).toReal = (j : ℝ) * thetaBell (n - j - 1) j / (n.bell : ℝ) := by
  have hn : 1 ≤ n := by omega
  have hj_pos : 1 ≤ j := by omega
  have hsum_pmf := hasSum_stamBoxWeight_mul_condProbFixedPoints hn j
  have htheta := ((Real.hasSum_sub_factorial_pow_bell (n - j - 1) j).summable.hasSum).mul_left
    ((j : ℝ) * Real.exp (-1) / (n.bell : ℝ))
  have hrhs : ((j : ℝ) * Real.exp (-1) / (n.bell : ℝ)) *
      ∑' m : ℕ, (if m < j then (0 : ℝ) else (m : ℝ) ^ (n - j - 1) / ((m - j).factorial : ℝ)) =
      (j : ℝ) * thetaBell (n - j - 1) j / (n.bell : ℝ) := by
    rw [thetaBell_def]; ring
  rw [hrhs] at htheta
  have hmatch : (fun m : ℕ ↦ ((j : ℝ) * Real.exp (-1) / (n.bell : ℝ)) *
      if m < j then (0 : ℝ) else (m : ℝ) ^ (n - j - 1) / ((m - j).factorial : ℝ)) =
      fun m : ℕ ↦ stamBoxWeight n m * condProbFixedPoints n m j := by
    ext m
    split_ifs with hmj
    · rw [mul_zero]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [stamBoxWeight_zero_of_pos hn, zero_mul]
      · rw [condProbFixedPoints_eq_zero_of_lt hj_pos hjn hm_pos hmj, mul_zero]
    · have hjm : j ≤ m := not_lt.1 hmj
      have hm_pos : 1 ≤ m := hj_pos.trans hjm
      rw [stamBoxWeight_def, condProbFixedPoints_eq_factorial_div_of_le hj_pos hjn hjm,
        Real.exp_neg]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      have hsub_fac : ((m - j).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hbell : (n.bell : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (bell_pos n).ne'
      have hpow : (m : ℝ) ^ n = (m : ℝ) ^ (n - j - 1) * (m : ℝ) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      field_simp [hm0, hfac, hsub_fac, Real.exp_ne_zero 1, hbell]
  rw [hmatch] at htheta
  exact hsum_pmf.unique htheta

/-! ### Case $j = n$ (`\eqref{rcase3}`) -/

/-- For `1 ≤ m`, $P_m(\mathcal{J} = n) = P_m(N_n = n)$. -/
theorem condProbFixedPoints_self {n m : ℕ} (hm : 1 ≤ m) :
    condProbFixedPoints n m n = condProbOccupied n m n n := by
  rw [condProbFixedPoints_eq_toReal_map hm, condProbOccupied_eq_toReal_map hm]
  congr 1
  simp only [PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  have hiff : (n = numFixedPoints (stamRGS ω)) ↔ (n = stamOccupiedCount ω n) := by
    rw [eq_comm, eq_comm (a := n), numFixedPoints_stamRGS_eq_self_iff]
  split_ifs with h1 h2 h2' <;>
    first | rfl | exact absurd (hiff.1 h1) h2 | exact absurd (hiff.2 h2') h1

/-- When `m < n`, $P_m(\mathcal{J} = n) = 0$. -/
theorem condProbFixedPoints_self_of_lt {n m : ℕ} (hmn : m < n) :
    condProbFixedPoints n m n = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [condProbFixedPoints_def, Nat.cast_zero, zero_pow (by omega : n ≠ 0), div_zero]
  · rw [condProbFixedPoints_self hm_pos, condProbOccupied_self_of_lt hmn]

/-- When `1 ≤ n` and `n ≤ m`, $P_m(\mathcal{J} = n) = \frac{m!}{(m - n)! \, m^n}$. -/
theorem condProbFixedPoints_self_of_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    condProbFixedPoints n m n = (m ! : ℝ) / (((m - n).factorial : ℝ) * (m : ℝ) ^ n) := by
  rw [condProbFixedPoints_self (hn.trans hnm), condProbOccupied_self_of_le hn hnm]

/-- Case `j = n` of Theorem 1.3: $P(\mathcal{F}_n = n) = \frac{1}{B_n}$ for all `1 ≤ n`. -/
theorem toReal_fixedPointCountPMF_self {n : ℕ} (hn : 1 ≤ n) :
    (fixedPointCountPMF n n).toReal = 1 / (n.bell : ℝ) := by
  have hsum_pmf := hasSum_stamBoxWeight_mul_condProbFixedPoints hn n
  have hbell := (Real.hasSum_sub_factorial_pow_bell 0 n).div_const (Real.exp 1 * (n.bell : ℝ))
  have hrhs : (Real.exp 1 * ∑ l ∈ Finset.range (0 + 1),
      (Nat.choose 0 l : ℝ) * (n : ℝ) ^ (0 - l) * (l.bell : ℝ)) /
        (Real.exp 1 * (n.bell : ℝ)) = 1 / (n.bell : ℝ) := by
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
      Nat.cast_one, tsub_self, pow_zero, mul_one, Nat.bell_zero]
    rw [div_mul_cancel_left₀ (Real.exp_ne_zero 1), one_div]
  rw [hrhs] at hbell
  have hmatch : (fun m : ℕ ↦ (if m < n then (0 : ℝ) else
      (m : ℝ) ^ 0 / ((m - n).factorial : ℝ)) / (Real.exp 1 * (n.bell : ℝ))) =
      fun m : ℕ ↦ stamBoxWeight n m * condProbFixedPoints n m n := by
    ext m
    split_ifs with hmn
    · rw [zero_div, condProbFixedPoints_self_of_lt hmn, mul_zero]
    · have hnm : n ≤ m := not_lt.1 hmn
      have hm_pos : 1 ≤ m := hn.trans hnm
      rw [stamBoxWeight_def, condProbFixedPoints_self_of_le hn hnm, pow_zero]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      have hsub_fac : ((m - n).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hbell0 : (n.bell : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (bell_pos n).ne'
      field_simp [hm0, hfac, hsub_fac, Real.exp_ne_zero 1, hbell0]
  rw [hmatch] at hbell
  exact hsum_pmf.unique hbell

/-! ### Theorem 1.3 and Final Remark Identity -/

/-- Complete distribution formula of Theorem 1.3: for `1 ≤ n` and `j : ℕ`,
$P(\mathcal{F}_n = j)$ equals $B_{n-1} / B_n$ for `j = 1`, $j \Theta_{n-j-1}(j) / B_n$ for
`1 < j < n`, $1 / B_n$ for `j = n`, and `0` otherwise. -/
theorem toReal_fixedPointCountPMF_eq {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (fixedPointCountPMF n j).toReal =
      if j = 1 then ((n - 1).bell : ℝ) / (n.bell : ℝ)
      else if 1 < j ∧ j < n then (j : ℝ) * thetaBell (n - j - 1) j / (n.bell : ℝ)
      else if j = n then 1 / (n.bell : ℝ)
      else 0 := by
  split_ifs with h1 hmid hself
  · subst h1; exact toReal_fixedPointCountPMF_one hn
  · exact toReal_fixedPointCountPMF_of_lt hmid.1 hmid.2
  · subst hself; exact toReal_fixedPointCountPMF_self hn
  · rcases eq_or_ne j 0 with rfl | hj0
    · exact toReal_fixedPointCountPMF_zero_of_pos hn
    · exact toReal_fixedPointCountPMF_eq_zero_of_gt (by omega)

/-- Equation `\eqref{Ef_n_prob}` of Theorem 1.3: for `2 ≤ n`,
$E(\mathcal{F}_n) = \frac{n + \sum_{j=1}^{n-1} j^2 \Theta_{n-j-1}(j)}{B_n}$. -/
theorem expectedFixedPoints_eq_thetaBell_sum {n : ℕ} (hn : 2 ≤ n) :
    expectedFixedPoints n =
      ((n : ℝ) + ∑ j ∈ Finset.Ico 1 n, (j : ℝ) ^ 2 * thetaBell (n - j - 1) j) /
        (n.bell : ℝ) := by
  rw [expectedFixedPoints_eq_sum_range, Finset.sum_range_succ,
    toReal_fixedPointCountPMF_self (by omega : 1 ≤ n),
    show Finset.range n = insert 0 (Finset.Ico 1 n) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_add]
  have hsum_ico :
      (∑ j ∈ Finset.Ico 1 n, (j : ℝ) * (fixedPointCountPMF n j).toReal) =
        ∑ j ∈ Finset.Ico 1 n, ((j : ℝ) ^ 2 * thetaBell (n - j - 1) j) / (n.bell : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.1 hj
    rcases eq_or_lt_of_le hj1 with rfl | hj_gt
    · rw [toReal_fixedPointCountPMF_one (by omega : 1 ≤ n), thetaBell_one_right,
        show n - 1 - 1 + 1 = n - 1 by omega]
      simp
    · rw [toReal_fixedPointCountPMF_of_lt hj_gt hjn]
      ring
  rw [hsum_ico, ← Finset.sum_div, mul_one_div, add_comm, ← add_div]

/-- Final remark identity (`main.tex:308-312`): for `2 ≤ n`, equating `\eqref{Ef_n_gen}` and
`\eqref{Ef_n_prob}` yields
$\sum_{j=1}^{n-1} \sum_{\ell=0}^{n-j-1} \binom{n-j-1}{\ell} j^{n-j+1-\ell} B_\ell =
\sum_{i=1}^n \sum_{j=1}^i \sum_{\ell=j}^i
\frac{(-1)^{\ell-i} \ell^{n-j}}{(\ell-j)!(i-\ell)!} - n$. -/
theorem sum_choose_thetaBell_eq_alternating_sum_sub {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Ico 1 n, ∑ l ∈ Finset.range (n - j),
      ((n - j - 1).choose l : ℝ) * (j : ℝ) ^ (n - j + 1 - l) * (l.bell : ℝ)) =
      (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc j i,
        (-1 : ℝ) ^ ((l : ℤ) - (i : ℤ)) * (l : ℝ) ^ (n - j) /
          (((l - j).factorial : ℝ) * ((i - l).factorial : ℝ))) - (n : ℝ) := by
  have heq := (expectedFixedPoints_eq_thetaBell_sum hn).symm.trans
    (expectedFixedPoints_eq_alternating_sum n)
  have hbell0 : (n.bell : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (bell_pos n).ne'
  have hcleared :
      (n : ℝ) + ∑ j ∈ Finset.Ico 1 n, (j : ℝ) ^ 2 * thetaBell (n - j - 1) j =
        ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc j i,
          (-1 : ℝ) ^ ((l : ℤ) - (i : ℤ)) * (l : ℝ) ^ (n - j) /
            (((l - j).factorial : ℝ) * ((i - l).factorial : ℝ)) := by
    have hmul := congrArg (fun x : ℝ ↦ (n.bell : ℝ) * x) heq
    rw [mul_div_cancel₀ _ hbell0, ← mul_assoc, mul_one_div_cancel hbell0, one_mul] at hmul
    exact hmul
  have hlhs :
      (∑ j ∈ Finset.Ico 1 n, (j : ℝ) ^ 2 * thetaBell (n - j - 1) j) =
        ∑ j ∈ Finset.Ico 1 n, ∑ l ∈ Finset.range (n - j),
          ((n - j - 1).choose l : ℝ) * (j : ℝ) ^ (n - j + 1 - l) * (l.bell : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := (Finset.mem_Ico.1 hj).2
    rw [thetaBell_eq_sum_choose_bell, show n - j - 1 + 1 = n - j by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt : l < n - j := Finset.mem_range.1 hl
    have hpow : (j : ℝ) ^ 2 * (j : ℝ) ^ (n - j - 1 - l) = (j : ℝ) ^ (n - j + 1 - l) := by
      rw [← pow_add]
      congr 1
      omega
    rw [← hpow]
    ring
  rw [← hlhs]
  linarith [hcleared]

end Papers.arxiv_2012_06891
